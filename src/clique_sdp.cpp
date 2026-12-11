#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

void gen_partitions(int rem, int max_v, vector<int>& cur, vector<vector<int>>& out) {
    if (rem == 0) { out.push_back(cur); return; }
    for (int v = min(rem, max_v); v >= 1; --v) {
        cur.push_back(v);
        gen_partitions(rem - v, v, cur, out);
        cur.pop_back();
    }
}

struct SYT { vector<int> row_of, col_of; };

void gen_syt_rec(int val, int n, const vector<int>& mu, vector<int>& cur_len,
                 vector<int>& r_of, vector<int>& c_of, vector<SYT>& out) {
    if (val == n) { out.push_back({r_of, c_of}); return; }
    for (int r = 0; r < (int)mu.size(); ++r) {
        if (cur_len[r] < mu[r] && (r == 0 || cur_len[r] < cur_len[r - 1])) {
            r_of[val] = r; c_of[val] = cur_len[r];
            cur_len[r]++;
            gen_syt_rec(val + 1, n, mu, cur_len, r_of, c_of, out);
            cur_len[r]--;
        }
    }
}

struct AdjTransOp { vector<double> diag, off; vector<int> partner; };
struct Irrep { vector<int> shape; int dim; vector<AdjTransOp> s_ops; };

Irrep build_irrep(int n, const vector<int>& mu) {
    vector<SYT> syts;
    vector<int> cur_len(mu.size(), 0), r_of(n), c_of(n);
    gen_syt_rec(0, n, mu, cur_len, r_of, c_of, syts);
    int d = (int)syts.size();
    map<vector<int>, int> syt_idx;
    for (int t = 0; t < d; ++t) syt_idx[syts[t].row_of] = t;
    Irrep ir{mu, d, vector<AdjTransOp>(n - 1)};
    for (int i = 0; i < n - 1; ++i) {
        auto& op = ir.s_ops[i];
        op.diag.assign(d, 0.0); op.partner.assign(d, -1); op.off.assign(d, 0.0);
        for (int t = 0; t < d; ++t) {
            int r1 = syts[t].row_of[i], c1 = syts[t].col_of[i];
            int r2 = syts[t].row_of[i + 1], c2 = syts[t].col_of[i + 1];
            int axial = (c2 - r2) - (c1 - r1);
            op.diag[t] = 1.0 / (double)axial;
            if (r1 != r2 && c1 != c2) {
                vector<int> sw = syts[t].row_of;
                swap(sw[i], sw[i + 1]);
                op.partner[t] = syt_idx.at(sw);
                op.off[t] = sqrt(1.0 - 1.0 / ((double)axial * (double)axial));
            }
        }
    }
    return ir;
}

inline void apply_s_left(const AdjTransOp& op, int d, double* M) {
    for (int t = 0; t < d; ++t) {
        int u = op.partner[t];
        if (u == -1) {
            if (op.diag[t] < 0) {
                double* rt = M + t * d;
                for (int k = 0; k < d; ++k) rt[k] = -rt[k];
            }
        } else if (u > t) {
            double a = op.diag[t], b = op.off[t];
            double* rt = M + t * d;
            double* ru = M + u * d;
            for (int k = 0; k < d; ++k) {
                double xt = rt[k], xu = ru[k];
                rt[k] = a * xt + b * xu;
                ru[k] = b * xt - a * xu;
            }
        }
    }
}

vector<int> perm_to_adj_trans(const uint8_t* p, int n) {
    uint8_t inv[16];
    for (int i = 0; i < n; ++i) inv[p[i]] = i;
    vector<int> ops;
    for (int pass = 0; pass < n; ++pass)
        for (int j = 0; j < n - 1 - pass; ++j)
            if (inv[j] > inv[j + 1]) { swap(inv[j], inv[j + 1]); ops.push_back(j); }
    return ops;
}

inline int lis_len(const uint8_t* p, int n) {
    uint8_t tails[16]; int len = 0;
    for (int i = 0; i < n; ++i) {
        uint8_t x = p[i]; int l = 0, r = len;
        while (l < r) { int m = (l + r) >> 1; if (tails[m] < x) l = m + 1; else r = m; }
        tails[l] = x; if (l == len) ++len;
    }
    return len;
}

inline int lcs_perm(const uint8_t* inv_a, const uint8_t* b, int n) {
    uint8_t tails[16]; int len = 0;
    for (int i = 0; i < n; ++i) {
        uint8_t x = inv_a[b[i]]; int l = 0, r = len;
        while (l < r) { int m = (l + r) >> 1; if (tails[m] < x) l = m + 1; else r = m; }
        tails[l] = x; if (l == len) ++len;
    }
    return len;
}

double proj_psd(double* A, int d) {
    if (d == 1) { double v = A[0]; if (A[0] < 0.0) A[0] = 0.0; return v; }
    for (int i = 0; i < d; ++i)
        for (int j = i + 1; j < d; ++j) {
            double s = 0.5 * (A[i * d + j] + A[j * d + i]);
            A[i * d + j] = A[j * d + i] = s;
        }
    char jobz = 'V', uplo = 'U';
    __LAPACK_int N = d, lda = d, info = 0;
    vector<double> w(d);
    double work_q = 0; __LAPACK_int lwork = -1;
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), &work_q, &lwork, &info);
    lwork = (__LAPACK_int)work_q; vector<double> work(lwork);
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), work.data(), &lwork, &info);
    double min_ev = w[0];
    vector<double> V(A, A + d * d), VS(d * d, 0.0);
    int k_pos = 0;
    for (int col = 0; col < d; ++col) {
        if (w[col] > 0.0) {
            double ev = w[col];
            for (int row = 0; row < d; ++row) VS[k_pos * d + row] = V[col * d + row] * ev;
            if (k_pos != col) for (int row = 0; row < d; ++row) V[k_pos * d + row] = V[col * d + row];
            k_pos++;
        }
    }
    if (k_pos == 0) fill(A, A + d * d, 0.0);
    else cblas_dgemm(CblasColMajor, CblasNoTrans, CblasTrans, d, d, k_pos, 1.0, VS.data(), d, V.data(), d, 0.0, A, d);
    return min_ev;
}

// Clique-Enhanced Fourier SDP via Primal-Dual ADMM / Dual Subgradient with dynamic clique separation!
// Wait: let's make it SUPER clean and 100% rigorous!
// We solve the DUAL directly or primal-dual with cuts:
//   Primal: max sum_{tau} x(tau)
//     s.t. x(e) = 1, x(tau) = 0 for d_U < d, x(tau) >= 0 for d_U >= d,
//          Q*x in PSD_blocks,
//          sum_{tau in T_j} x(tau) <= alpha_j   for each cut j = 1..M!
// Look at ADMM with an extra slack/split or Augmented Lagrangian / Dual Ascent on cuts:
// Even cleaner: introduce cut weights c_j >= 0 (Lagrangian multipliers for cuts T_j)!
// Wait: for FIXED c_j >= 0, define modified objective vector:
//   obj(tau) = 1 - sum_{j: tau in T_j} c_j   (for non-edges tau)!
// Wait: look at the inner problem for fixed c >= 0:
//   L(c) = sum_j c_j * alpha_j  +  max_{x in Schrijver_cone} sum_{tau} obj(tau) * x(tau) !
// BY WEAK DUALITY, FOR *ANY* c >= 0 AND *ANY* DUAL-FEASIBLE f FOR THAT WEIGHTED OBJECTIVE:
//   f(tau) <= sum_{j: tau in T_j} c_j   for all non-edges tau,
//   AND A_U(n, d) <= N * (f(e) + sum_j c_j * alpha_j)  (when sum_tau f(tau) = 1)!!
//Wait: check scaling! In our derivation:
//   if sum_tau f(tau) = 1 and f(tau) <= sum_{j: tau in T_j} c_j for all non-edges,
//   then 1/N * |C| <= f(e) + sum_j c_j * alpha_j => |C| <= N * (f(e) + sum_j c_j * alpha_j)!
// Notice if we rescale c_j -> c_j / N, then f_new(tau) = N*f(tau) has sum f_new = N,
//   f_new(tau) <= sum_{j: tau in T_j} c_j, and |C| <= f_new(e) + sum_j c_j * alpha_j!
// AND IN ADMM WE CAN JOINTLY UPDATE x, Z, AND CUT MULTIPLIERS c_j SIMULTANEOUSLY!
// Let's do:
//   At each ADMM iteration:
//   - x minimizes (rho/2)||x - v_x||^2 - (1 - A^T c)^T x  =>  x_tau = max(0, v_x[tau] + (1 - (A^T c)_tau) / rho)
//   - Z = Proj_PSD(Q x + U)
//   - U = U + Q x - Z
//   - c_j = max(0, c_j + eta_c * (sum_{tau in T_j} x[tau] - alpha_j))  (dual ascent on cut violation!)
//   - Periodically run a greedy weighted-clique separator on current x(tau) to discover NEW violated cliques
//     with sum_{tau in K} x(tau) > 1.02 and add them to the cut pool!!
//   - Every 400 iters, extract a 100% RIGOROUS DUAL BOUND directly from (S = Proj_PSD(-rho*U) + ..., c)!
// WAIT A SECOND! CHECK THE DUAL EXTRACTION WITH CUTS c_j >= 0:
//   In the x-update, objective is (1 - g_tau) where g_tau = sum_{j: tau in T_j} c_j >= 0.
//   So at convergence, (Q^T Y_tilde)_tau <= -(1 - g_tau) = -1 + g_tau for all non-edges tau!
//   Define S = Proj_PSD(-rho * U) + sqrt(N) * e_triv, and f = Q^T S.
//   Then f(tau) = (Q^T Y_tilde)_tau + 1 <= g_tau = sum_{j: tau in T_j} c_j !!
//   Check max violation: delta = max_{non-edge tau} max(0, f(tau) - g_tau) >= 0.
//   Repair f_exact(tau) = f(tau) - delta (for tau != e), f_exact(e) = f(e):
//   Then:
//     1. f_exact(tau) <= g_tau for ALL non-edges tau!
//     2. f_hat_exact(mu != triv) = Y_mu + delta*I >= 0!
//     3. sum_tau f_exact(tau) = sum_tau f(tau) - delta*(N - 1) =: E_sum!
//     4. For ANY code C:
//        (|C|^2 / N) * E_sum <= |C| * (f(e) + sum_j c_j * alpha_j)
//        =>  |C| <= N * (f(e) + sum_j c_j * alpha_j) / E_sum !!
//   100% RIGOROUS!! ZERO APPROXIMATION!! WORKS FOR ANY c_j >= 0 AND ANY VALID CUTS (T_j, alpha_j)!!

struct Cut {
    vector<int> members;
    double alpha;
    double c = 0.0;
};

void run_clique_sdp(int n, int d_min, int iters, double rho, int known_prev_d, int known_prev2_d, bool add_cliques) {
    auto t0 = chrono::steady_clock::now();
    int N = 1; for (int i = 2; i <= n; ++i) N *= i;

    vector<vector<int>> parts; vector<int> cur;
    gen_partitions(n, n, cur, parts);
    vector<Irrep> irreps;
    for (auto& mu : parts) irreps.push_back(build_irrep(n, mu));
    int num_ir = (int)irreps.size();

    vector<array<uint8_t, 8>> perms(N), invs(N);
    vector<int> dists(N), inv_idx(N), rev_conj_idx(N);
    map<array<uint8_t, 8>, int> pmap;
    {
        array<uint8_t, 8> p{};
        for (int i = 0; i < n; ++i) p[i] = i;
        int idx = 0;
        do {
            perms[idx] = p;
            for (int i = 0; i < n; ++i) invs[idx][p[i]] = i;
            dists[idx] = n - lis_len(p.data(), n);
            pmap[p] = idx;
            ++idx;
        } while (next_permutation(p.begin(), p.begin() + n));
        for (int i = 0; i < N; ++i) {
            inv_idx[i] = pmap[invs[i]];
            array<uint8_t, 8> rcr{};
            for (int k = 0; k < n; ++k) rcr[k] = (uint8_t)(n - 1 - perms[i][n - 1 - k]);
            rev_conj_idx[i] = pmap[rcr];
        }
    }

    vector<int> block_off(num_ir + 1, 0);
    for (int m = 0; m < num_ir; ++m) block_off[m + 1] = block_off[m] + irreps[m].dim * irreps[m].dim;

    vector<double> Q((size_t)N * N, 0.0);
    vector<double> M;
    for (int tau = 0; tau < N; ++tau) {
        auto ops = perm_to_adj_trans(perms[tau].data(), n);
        for (int m = 0; m < num_ir; ++m) {
            int d = irreps[m].dim;
            double scale = sqrt((double)d / (double)N);
            M.assign(d * d, 0.0);
            for (int i = 0; i < d; ++i) M[i * d + i] = 1.0;
            for (int k = (int)ops.size() - 1; k >= 0; --k)
                apply_s_left(irreps[m].s_ops[ops[k]], d, M.data());
            int off = block_off[m];
            for (int idx = 0; idx < d * d; ++idx) Q[(size_t)(off + idx) * N + tau] = scale * M[idx];
        }
    }

    // Build initial valid cuts!
    vector<Cut> cuts;
    int max_lcs = n - d_min;
    int k_sub = max_lcs + 1;

    // 1. Shortening cuts on first & last element (if known_prev_d > 0)
    if (known_prev_d > 0) {
        for (int a = 0; a < n; ++a) {
            Cut c_first, c_last;
            c_first.alpha = (a == 0) ? (known_prev_d - 1) : known_prev_d;
            c_last.alpha = (a == n - 1) ? (known_prev_d - 1) : known_prev_d;
            for (int tau = 1; tau < N; ++tau) {
                if (dists[tau] >= d_min) {
                    if (perms[tau][0] == a) c_first.members.push_back(tau);
                    if (perms[tau][n - 1] == a) c_last.members.push_back(tau);
                }
            }
            if (!c_first.members.empty()) cuts.push_back(move(c_first));
            if (!c_last.members.empty()) cuts.push_back(move(c_last));
        }
    }
    if (known_prev2_d > 0) {
        for (int a = 0; a < n; ++a) {
            for (int b = 0; b < n; ++b) {
                if (a == b) continue;
                Cut c_fl;
                c_fl.alpha = (a == 0 && b == n - 1) ? (known_prev2_d - 1) : known_prev2_d;
                for (int tau = 1; tau < N; ++tau) {
                    if (dists[tau] >= d_min && perms[tau][0] == a && perms[tau][n - 1] == b)
                        c_fl.members.push_back(tau);
                }
                if (!c_fl.members.empty()) cuts.push_back(move(c_fl));
            }
        }
    }

    // Helper: verify clique in Gamma_U(n, d_min), i.e., every pair in K has LCS > max_lcs (distance < d_min)
    auto is_valid_clique = [&](const vector<int>& K) {
        for (size_t i = 0; i < K.size(); ++i)
            for (size_t j = i + 1; j < K.size(); ++j)
                if (lcs_perm(invs[K[i]].data(), perms[K[j]].data(), n) <= max_lcs) return false;
        return true;
    };

    // Helper: add symmetry orbit of a clique (tau, tau^-1, r*tau*r, r*tau^-1*r)
    // Wait: does tau -> tau^-1 preserve pairwise Ulam distance?
    // CAREFUL!! Earlier we proved tau -> tau^-1 does NOT preserve pairwise Ulam distance!!
    // ONLY r-conjugation (tau -> r*tau*r) preserves pairwise Ulam distance:
    //   d_U(r*a*r, r*b*r) = n - LIS(r*a^{-1}*b*r) = n - LIS(a^{-1}*b) = d_U(a, b)!!
    // THANK GOODNESS WE CAUGHT THAT!! Only verify every cut explicitly with is_valid_clique()!
    auto add_clique_with_sym = [&](const vector<int>& K) {
        if (K.size() < 2) return;
        if (is_valid_clique(K)) {
            cuts.push_back({K, 1.0, 0.0});
        }
        vector<int> Kr;
        for (int v : K) Kr.push_back(rev_conj_idx[v]);
        sort(Kr.begin(), Kr.end());
        if (Kr != K && is_valid_clique(Kr)) {
            cuts.push_back({Kr, 1.0, 0.0});
        }
    };

    // Non-edge list for fast separation
    vector<int> nonedges;
    for (int tau = 1; tau < N; ++tau) if (dists[tau] >= d_min) nonedges.push_back(tau);

    vector<double> x(N, 0.0), Z(N, 0.0), U(N, 0.0), Qx(N, 0.0), V(N, 0.0), tmp_x(N, 0.0), g(N, 0.0);
    x[0] = 1.0;

    double best_rig_ub = 1e30;
    double last_pobj = 0.0;
    mt19937_64 rng(12345);

    for (int it = 1; it <= iters; ++it) {
        // Compute g[tau] = sum_{j: tau in T_j} c_j
        fill(g.begin(), g.end(), 0.0);
        for (const auto& cut : cuts) {
            if (cut.c > 0.0) {
                for (int tau : cut.members) g[tau] += cut.c;
            }
        }

        // 1. x-update
        for (int i = 0; i < N; ++i) V[i] = Z[i] - U[i];
        cblas_dgemv(CblasRowMajor, CblasTrans, N, N, 1.0, Q.data(), N, V.data(), 1, 0.0, tmp_x.data(), 1);
        double inv_rho = 1.0 / rho;
        x[0] = 1.0;
        for (int tau = 1; tau < N; ++tau) {
            if (dists[tau] < d_min) x[tau] = 0.0;
            else {
                double val = tmp_x[tau] + (1.0 - g[tau]) * inv_rho;
                x[tau] = (val > 0.0) ? val : 0.0;
            }
        }
        // Symmetrize x (Wait: x(tau) = x(tau^-1) = x(r*tau*r) holds for ALL valid code autocorrelations!)
        for (int tau = 1; tau < N; ++tau) {
            int i1 = inv_idx[tau], i2 = rev_conj_idx[tau], i3 = inv_idx[i2];
            if (tau <= i1 && tau <= i2 && tau <= i3) {
                double avg = 0.25 * (x[tau] + x[i1] + x[i2] + x[i3]);
                x[tau] = x[i1] = x[i2] = x[i3] = avg;
            }
        }

        // 2. Z-update
        cblas_dgemv(CblasRowMajor, CblasNoTrans, N, N, 1.0, Q.data(), N, x.data(), 1, 0.0, Qx.data(), 1);
        for (int i = 0; i < N; ++i) { V[i] = Qx[i] + U[i]; Z[i] = V[i]; }
        for (int m = 0; m < num_ir; ++m) proj_psd(Z.data() + block_off[m], irreps[m].dim);

        // 3. U-update
        for (int i = 0; i < N; ++i) U[i] = V[i] - Z[i];

        // 4. Cut dual ascent (with gentle step size)
        double eta_c = 0.15 / sqrt(1.0 + 0.005 * it);
        for (auto& cut : cuts) {
            double s = 0.0;
            for (int tau : cut.members) s += x[tau];
            cut.c = max(0.0, cut.c + eta_c * (s - cut.alpha));
        }

        // 5. Dynamic clique separation! Find violated cliques K in non-edges with sum_{tau in K} x(tau) > 1.02!
        if (add_cliques && it >= 400 && it % 200 == 0 && (int)cuts.size() < 4000) {
            // Sort top non-edge vertices by x[tau]
            vector<int> cand;
            for (int tau : nonedges) if (x[tau] > 1e-4) cand.push_back(tau);
            sort(cand.begin(), cand.end(), [&](int a, int b) { return x[a] > x[b]; });
            int lim = min((int)cand.size(), 400);
            int added_cnt = 0;
            for (int seed_i = 0; seed_i < min(lim, 60) && added_cnt < 40; ++seed_i) {
                int s0 = cand[seed_i];
                vector<int> K = {s0};
                double wsum = x[s0];
                // Greedily add highest-weight non-edge that conflicts with ALL in K (forms a clique in Gamma_U!)
                for (int j = 0; j < lim; ++j) {
                    int v = cand[j];
                    if (v == s0) continue;
                    bool ok = true;
                    for (int u : K) {
                        if (lcs_perm(invs[u].data(), perms[v].data(), n) <= max_lcs) { ok = false; break; }
                    }
                    if (ok) { K.push_back(v); wsum += x[v]; }
                }
                if (wsum > 1.015) {
                    sort(K.begin(), K.end());
                    add_clique_with_sym(K);
                    added_cnt++;
                }
            }
            // Also try random weighted clique sampling around top vertices
            for (int trial = 0; trial < 80 && added_cnt < 80 && lim > 5; ++trial) {
                int s0 = cand[rng() % min(lim, 150)];
                vector<int> K = {s0};
                double wsum = x[s0];
                for (int j = 0; j < lim; ++j) {
                    int v = cand[j];
                    if (v == s0) continue;
                    if ((rng() & 3) == 0) continue; // randomize order
                    bool ok = true;
                    for (int u : K) {
                        if (lcs_perm(invs[u].data(), perms[v].data(), n) <= max_lcs) { ok = false; break; }
                    }
                    if (ok) { K.push_back(v); wsum += x[v]; }
                }
                if (wsum > 1.015) {
                    sort(K.begin(), K.end());
                    add_clique_with_sym(K);
                    added_cnt++;
                }
            }
        }

        // 6. Rigorous dual bound evaluation
        if (it % 400 == 0 || it == iters) {
            double pobj = 0.0;
            for (int tau = 0; tau < N; ++tau) pobj += x[tau];
            last_pobj = pobj;

            // Recompute g from current c
            fill(g.begin(), g.end(), 0.0);
            double cut_term = 0.0;
            for (const auto& cut : cuts) {
                if (cut.c > 0.0) {
                    cut_term += cut.c * cut.alpha;
                    for (int tau : cut.members) g[tau] += cut.c;
                }
            }

            vector<double> S(N);
            for (int i = 0; i < N; ++i) S[i] = -rho * U[i];
            for (int m = 0; m < num_ir; ++m) proj_psd(S.data() + block_off[m], irreps[m].dim);
            S[0] += sqrt((double)N);

            vector<double> f(N);
            cblas_dgemv(CblasRowMajor, CblasTrans, N, N, 1.0, Q.data(), N, S.data(), 1, 0.0, f.data(), 1);
            // Symmetrize check: S is symmetric in every block => f(tau) == f(tau^-1)!
            double sum_f = 0.0;
            for (int tau = 0; tau < N; ++tau) sum_f += f[tau];
            double max_viol = 0.0;
            for (int tau = 1; tau < N; ++tau) {
                if (dists[tau] >= d_min) {
                    double v = f[tau] - g[tau];
                    if (v > max_viol) max_viol = v;
                }
            }
            double eff_sum = sum_f - max_viol * (double)(N - 1);
            if (eff_sum > 1e-12) {
                double rig_ub = (double)N * (f[0] + cut_term) / eff_sum;
                if (rig_ub < best_rig_ub) best_rig_ub = rig_ub;
            }
            if (it % 1200 == 0 || it == iters) {
                cout << "    it=" << it << " cuts=" << cuts.size()
                     << " primal=" << fixed << setprecision(4) << pobj
                     << " rig_ub=" << best_rig_ub
                     << " max_viol=" << scientific << setprecision(2) << max_viol << fixed << "\n" << flush;
            }
        }
    }
    auto te = chrono::steady_clock::now();
    cout << "SUMMARY (n=" << n << ", d=" << d_min << ", cliques=" << add_cliques
         << "): RIGOROUS UB <= " << fixed << setprecision(4) << best_rig_ub
         << " (floor=" << (long long)floor(best_rig_ub + 1e-9) << ") ["
         << setprecision(2) << chrono::duration<double>(te - t0).count() << "s]\n\n" << flush;
}

int main() {
    cout << "=== TEST 1: (5, 3) true=4, Schrijver=5 ===\n";
    run_clique_sdp(5, 3, 2400, 1.0, 2, 0, true);

    cout << "=== TEST 2: (7, 4) true=12, Schrijver=18.3 ===\n";
    run_clique_sdp(7, 4, 3600, 2.0, 4, 2, true);

    cout << "=== TEST 3: (7, 3) pure Schrijver converged ===\n";
    run_clique_sdp(7, 3, 4800, 5.0, 0, 0, false);

    cout << "=== TEST 4: (7, 3) with Shortening + Dynamic Cliques ===\n";
    run_clique_sdp(7, 3, 4800, 5.0, 24, 4, true);
    return 0;
}
