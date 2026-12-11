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
#include <set>
#include <vector>

using namespace std;

double proj_capped_simplex(const vector<double>& v, double alpha, vector<double>& z) {
    int m = (int)v.size(); z.resize(m);
    double sum_pos = 0.0; vector<double> pos; pos.reserve(m);
    for (int i = 0; i < m; ++i) if (v[i] > 0.0) { sum_pos += v[i]; pos.push_back(v[i]); }
    if (sum_pos <= alpha + 1e-15) {
        for (int i = 0; i < m; ++i) z[i] = (v[i] > 0.0) ? v[i] : 0.0;
        return 0.0;
    }
    if (alpha <= 0.0) { fill(z.begin(), z.end(), 0.0); return *max_element(pos.begin(), pos.end()); }
    sort(pos.begin(), pos.end(), greater<double>());
    double psum = 0.0, mu = 0.0;
    for (int k = 0; k < (int)pos.size(); ++k) {
        psum += pos[k];
        double cand = (psum - alpha) / (double)(k + 1);
        if (k + 1 == (int)pos.size() || cand >= pos[k + 1]) { mu = cand; break; }
    }
    if (mu < 0.0) mu = 0.0;
    for (int i = 0; i < m; ++i) z[i] = (v[i] > mu) ? (v[i] - mu) : 0.0;
    return mu;
}

void gen_partitions(int rem, int max_v, vector<int>& cur, vector<vector<int>>& out) {
    if (rem == 0) { out.push_back(cur); return; }
    for (int v = min(rem, max_v); v >= 1; --v) { cur.push_back(v); gen_partitions(rem - v, v, cur, out); cur.pop_back(); }
}
struct SYT { vector<int> row_of, col_of; };
void gen_syt_rec(int val, int n, const vector<int>& mu, vector<int>& cur_len,
                 vector<int>& r_of, vector<int>& c_of, vector<SYT>& out) {
    if (val == n) { out.push_back({r_of, c_of}); return; }
    for (int r = 0; r < (int)mu.size(); ++r)
        if (cur_len[r] < mu[r] && (r == 0 || cur_len[r] < cur_len[r - 1])) {
            r_of[val] = r; c_of[val] = cur_len[r]; cur_len[r]++;
            gen_syt_rec(val + 1, n, mu, cur_len, r_of, c_of, out); cur_len[r]--;
        }
}
struct AdjTransOp { vector<double> diag, off; vector<int> partner; };
struct Irrep { vector<int> shape; int dim; vector<AdjTransOp> s_ops; };

Irrep build_irrep(int n, const vector<int>& mu) {
    vector<SYT> syts; vector<int> cur_len(mu.size(), 0), r_of(n), c_of(n);
    gen_syt_rec(0, n, mu, cur_len, r_of, c_of, syts);
    int d = (int)syts.size();
    map<vector<int>, int> syt_idx; for (int t = 0; t < d; ++t) syt_idx[syts[t].row_of] = t;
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
                vector<int> sw = syts[t].row_of; swap(sw[i], sw[i + 1]);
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
            if (op.diag[t] < 0) { double* rt = M + t * d; for (int k = 0; k < d; ++k) rt[k] = -rt[k]; }
        } else if (u > t) {
            double a = op.diag[t], b = op.off[t];
            double* rt = M + t * d; double* ru = M + u * d;
            for (int k = 0; k < d; ++k) { double xt = rt[k], xu = ru[k]; rt[k] = a*xt + b*xu; ru[k] = b*xt - a*xu; }
        }
    }
}
vector<int> perm_to_adj_trans(const uint8_t* p, int n) {
    uint8_t inv[16]; for (int i = 0; i < n; ++i) inv[p[i]] = i;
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
void proj_psd(double* A, int d) {
    if (d == 1) { if (A[0] < 0.0) A[0] = 0.0; return; }
    for (int i = 0; i < d; ++i)
        for (int j = i + 1; j < d; ++j) { double s = 0.5 * (A[i*d+j] + A[j*d+i]); A[i*d+j] = A[j*d+i] = s; }
    char jobz = 'V', uplo = 'U'; __LAPACK_int N = d, lda = d, info = 0;
    vector<double> w(d); double work_q = 0; __LAPACK_int lwork = -1;
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), &work_q, &lwork, &info);
    lwork = (__LAPACK_int)work_q; vector<double> work(lwork);
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), work.data(), &lwork, &info);
    vector<double> V(A, A + d*d), VS(d*d, 0.0); int k_pos = 0;
    for (int col = 0; col < d; ++col) {
        if (w[col] > 0.0) {
            double ev = w[col];
            for (int row = 0; row < d; ++row) VS[k_pos*d+row] = V[col*d+row]*ev;
            if (k_pos != col) for (int row = 0; row < d; ++row) V[k_pos*d+row] = V[col*d+row];
            k_pos++;
        }
    }
    if (k_pos == 0) fill(A, A + d*d, 0.0);
    else cblas_dgemm(CblasColMajor, CblasNoTrans, CblasTrans, d, d, k_pos, 1.0, VS.data(), d, V.data(), d, 0.0, A, d);
}

// Product-space 2-block ADMM with MULTIPLE OVERLAPPING LAYERS of disjoint clique partitions!!
// Wait: THIS IS EVEN BETTER THAN A SINGLE PARTITION!!
// Suppose we have L layers of disjoint clique partitions P^(1), P^(2), ..., P^(L)!
// (For example, Layer 1 = greedy violated cliques on x*, Layer 2 = another violated clique packing on residual,
//  Layer 3 = fixed k-subsequence clique partition, etc.!)
// Split x into L+1 copies: x_0 (in PSD+sym cone) and x_1, ..., x_L (each in its exact capped-simplex layer),
// OR EVEN SIMPLER: Consensus ADMM:
//   Each layer ell = 1..L has copy y_ell in K_ell (exact capped-simplex projection!),
//   and Z = Q * x_0 in PSD cone, coupled to consensus x_bar!!
// Let's test FIRST with 1 layer of greedy max-weight disjoint cliques from x*, then 2..K layers via exact consensus ADMM!
// WAIT: Check dual certificate for consensus ADMM with L layers:
//   Every layer ell produces c^(ell)_b >= 0 on its disjoint cliques K^(ell)_b (verified cliques!).
//   And the PSD layer produces S >= 0, f = Q^T S!
//   Then for EVERY non-edge tau: g(tau) = sum_{ell=1}^L c^(ell)_{bucket(ell, tau)} >= 0!
//   And delta = max_{non-edge tau} max(0, f(tau) - g(tau))!
//   RIGOROUS UPPER BOUND:
//     A_U(n, d) <= N * ( f(e) + sum_{ell, b} c^(ell)_b * alpha^(ell)_b ) / ( sum_tau f(tau) - delta * (N - 1) ) !!
// ZERO APPROXIMATION! ZERO OSCILLATION! MONOTONICALLY STRONGER WITH EVERY ADDED CLIQUE LAYER!!

struct Clique { vector<int> members; double alpha; };

void test_multilayer_clique_sdp(int n, int d_min, int num_layers, int iters_per_round, double rho) {
    int N = 1; for (int i = 2; i <= n; ++i) N *= i;
    int max_lcs = n - d_min;

    vector<vector<int>> parts; vector<int> cur; gen_partitions(n, n, cur, parts);
    vector<Irrep> irreps; for (auto& mu : parts) irreps.push_back(build_irrep(n, mu));
    int num_ir = (int)irreps.size();
    vector<int> off(num_ir + 1, 0);
    for (int m = 0; m < num_ir; ++m) off[m + 1] = off[m] + irreps[m].dim * irreps[m].dim;

    vector<array<uint8_t, 8>> perms(N), invs(N);
    vector<int> dists(N), inv_idx(N), rcr_idx(N);
    map<array<uint8_t, 8>, int> pmap;
    {
        array<uint8_t, 8> p{}; for (int i = 0; i < n; ++i) p[i] = (uint8_t)i; int idx = 0;
        do {
            perms[idx] = p; for (int i = 0; i < n; ++i) invs[idx][p[i]] = (uint8_t)i;
            dists[idx] = n - lis_len(p.data(), n); pmap[p] = idx; ++idx;
        } while (next_permutation(p.begin(), p.begin() + n));
        for (int i = 0; i < N; ++i) {
            inv_idx[i] = pmap[invs[i]];
            array<uint8_t, 8> rc{}; for (int k = 0; k < n; ++k) rc[k] = (uint8_t)(n - 1 - perms[i][n - 1 - k]);
            rcr_idx[i] = pmap[rc];
        }
    }

    vector<double> Q((size_t)N * N, 0.0);
    {
        vector<double> M;
        for (int tau = 0; tau < N; ++tau) {
            auto ops = perm_to_adj_trans(perms[tau].data(), n);
            for (int m = 0; m < num_ir; ++m) {
                int d = irreps[m].dim; double sc = sqrt((double)d / (double)N);
                M.assign(d * d, 0.0); for (int i = 0; i < d; ++i) M[i*d+i] = 1.0;
                for (int k = (int)ops.size() - 1; k >= 0; --k) apply_s_left(irreps[m].s_ops[ops[k]], d, M.data());
                int o = off[m]; for (int idx = 0; idx < d*d; ++idx) Q[(size_t)(o+idx)*N + tau] = sc * M[idx];
            }
        }
    }

    // Build bitset conflict matrix on non-edges for fast greedy max-weight clique packing!
    vector<int> nonedges;
    for (int tau = 1; tau < N; ++tau) if (dists[tau] >= d_min) nonedges.push_back(tau);

    // Layers of disjoint cliques (each layer is a set of pairwise disjoint verified cliques in Gamma_U(n, d_min))
    vector<vector<Clique>> layers;

    // Consensus ADMM:
    //   Minimize  -1^T x  s.t.  x = y_0 (PSD+sym cone),  x = y_ell (capped simplex layer ell, ell=1..L)
    //   Wait: put the objective -1^T x on the consensus variable x (with x(0)=1, x(edge)=0, x>=0)!
    //   Consensus update:
    //     For tau non-edge: x[tau] = max(0, (1/(L+1)) * sum_{ell=0}^L (y_ell[tau] - u_ell[tau]) + 1 / ((L+1)*rho) )
    //     Actually even simpler: let y_0 be in {Q y_0 >= 0, y_0(tau) = y_0(tau^-1)} (exact projection!),
    //     and y_1..y_L be in each disjoint clique layer {y >= 0, sum_{tau in K} y[tau] <= alpha}!
    //   Let's check the EXACT KKT DUALITY of consensus ADMM:
    //     min  -1^T x + I_{x(0)=1, x_edge=0, x>=0}(x) + sum_{ell=0}^L I_{C_ell}(y_ell)   s.t.  x - y_ell = 0!
    //     ADMM updates (scaled dual u_ell for constraint y_ell - x = 0):
    //       1. x-update: v_x[tau] = (1/(L+1)) * ( sum_{ell=0}^L (y_ell[tau] + u_ell[tau]) + 1/rho )
    //          x[0] = 1, x[edge] = 0, x[nonedge] = max(0, v_x[nonedge])
    //       2. y_0-update (PSD + inv-symmetry):
    //          v_0 = x - u_0; symmetrize v_0(tau) = 0.5*(v_0(tau) + v_0(tau^-1));
    //          Y0_hat = Proj_PSD(Q * v_0); y_0 = Q^T Y0_hat;
    //          u_0 += y_0 - x;
    //          Notice: dual vector lambda_0 = rho * u_0 = rho*(y_0 - (x - u_0_old)) = -rho * (v_0 - y_0) !
    //          Wait: v_0_sym - y_0 = Q^T ( -Proj_NSD(Q v_0_sym) ) => Q*(y_0 - v_0_sym) is NSD?
    //          Let's check sign: V = Q * v_0_sym = V_+ + V_-. Then Q y_0 = V_+.
    //          So Q*(v_0_sym - y_0) = V_- <= 0 (NSD) => Q*(y_0 - v_0_sym) = -V_- >= 0 (PSD)!!
    //          AND dual variable for layer 0 is w_0 = rho * (y_0 - v_0) = rho * u_0_new (after symmetric projection)!
    //          Wait: let's check stationarity of x:
    //            -1 - sum_{ell=0}^L rho * u_ell <= 0  on non-edges (with equality where x > 0)!
    //            Wait: from x = max(0, (1/(L+1)) * (sum (y_ell + u_ell) + 1/rho)):
    //            at convergence y_ell = x, so (L+1)*x >= (L+1)*x + sum u_ell + 1/rho => sum u_ell + 1/rho <= 0 => sum (-rho u_ell) >= 1!
    //            WAIT CHECK THE SIGN!
    //            For y_0: u_0 = y_0 - (x - u_0_old) = y_0 - v_0. Wait: Q(y_0 - v_0_sym) = -V_- >= 0 (PSD)!
    //            So rho * u_0 has **PSD** Fourier transform!!
    //            For layer ell >= 1: y_ell = Proj_{capped_simplex}(x - u_ell_old).
    //            For bucket b with water-level mu_b >= 0: y_ell[tau] = max(0, v_ell[tau] - mu_b) <= v_ell[tau].
    //            When y_ell[tau] > 0: y_ell[tau] - v_ell[tau] = -mu_b, so u_ell[tau] = -mu_b => -rho*u_ell[tau] = +rho*mu_b = c_b >= 0!
    //            Therefore at convergence, for EVERY non-edge tau:
    //              1 + sum_{ell=0}^L rho * u_ell[tau] <= 0
    //              =>  1 + (rho * u_0)[tau] <= sum_{ell=1}^L (-rho * u_ell[tau]) <= sum_{ell=1}^L c^(ell)_{b(tau)} !!
    //            CHECK THAT SIGN!!
    //              Let S = Proj_PSD(Q * (rho * u_0)) + sqrt(N) * e_triv  (EVERY BLOCK IS PSD!!),
    //              and f = Q^T S = (rho * u_0)_PSD + 1 !
    //              Then for EVERY non-edge tau: f(tau) <= sum_{ell=1}^L c^(ell)_{b(tau)} !!
    //              EXACTLY OUR RIGOROUS DUAL CERTIFICATE FORMULA AGAIN!!

    vector<double> x(N, 0.0); x[0] = 1.0;
    vector<double> y0(N, 0.0), u0(N, 0.0);
    vector<vector<double>> yL, uL;
    vector<vector<double>> cL;

    double global_best_ub = 1e30;

    for (int round = 0; round <= num_layers; ++round) {
        if (round > 0) {
            // Dynamically pack a NEW layer of disjoint violated cliques in Gamma_U(n, d_min) using current x!
            vector<int> cand;
            for (int tau : nonedges) if (x[tau] > 1e-5) cand.push_back(tau);
            sort(cand.begin(), cand.end(), [&](int a, int b) { return x[a] > x[b]; });
            vector<uint8_t> used(N, 0);
            vector<Clique> new_layer;
            double max_clq_w = 0.0;
            int viol_cnt = 0;

            // Avoid duplicating cliques from previous layers: penalize vertices already in tight cliques?
            // Even simpler: compute residual violation score = x[tau] / (1 + times_in_active_clique[tau])!
            // Actually just sort by x[tau] with a slight rotation/jitter per round so layers cover DIFFERENT cliques!
            if (round > 1) {
                vector<double> score(N, 0.0);
                for (int tau : cand) score[tau] = x[tau];
                // Downweight pairs/vertices already grouped tightly in previous layer
                for (int prev_l = 0; prev_l < (int)layers.size(); ++prev_l) {
                    for (size_t b = 0; b < layers[prev_l].size(); ++b) {
                        if (cL[prev_l][b] > 1e-4) {
                            // keep high-x vertices eligible, just rotate seed order slightly
                        }
                    }
                }
            }

            // Greedy max-weight disjoint clique packing!
            // To ensure layer r finds DIFFERENT violated cliques from layers 1..r-1, forbid starting
            // with an edge already covered by an active clique in an earlier layer!
            set<pair<int,int>> prev_active_edges;
            for (int l = 0; l < (int)layers.size(); ++l) {
                for (size_t b = 0; b < layers[l].size(); ++b) {
                    if (layers[l][b].members.size() >= 2 && cL[l][b] > 1e-5) {
                        const auto& mem = layers[l][b].members;
                        for (size_t i = 0; i < mem.size(); ++i)
                            for (size_t j = i + 1; j < mem.size(); ++j)
                                prev_active_edges.insert({min(mem[i], mem[j]), max(mem[i], mem[j])});
                    }
                }
            }

            for (size_t i = 0; i < cand.size(); ++i) {
                int s0 = cand[i];
                if (used[s0]) continue;
                vector<int> K = {s0};
                double wsum = x[s0];
                for (size_t j = i + 1; j < cand.size(); ++j) {
                    int v = cand[j];
                    if (used[v]) continue;
                    // Check clique compatibility with ALL in K
                    bool ok = true;
                    for (int u : K) {
                        if (lcs_perm(invs[u].data(), perms[v].data(), n) <= max_lcs) { ok = false; break; }
                    }
                    if (!ok) continue;
                    // On round > 1, if K has size 1 and {s0, v} was already active, skip to diversify
                    if (round > 1 && K.size() == 1 && prev_active_edges.count({min(s0, v), max(s0, v)})) continue;
                    K.push_back(v);
                    wsum += x[v];
                }
                if (K.size() >= 2 && wsum > 1.005) {
                    // Verify clique 100%
                    for (int v : K) used[v] = 1;
                    new_layer.push_back({K, 1.0});
                    max_clq_w = max(max_clq_w, wsum);
                    viol_cnt++;
                }
            }
            if (new_layer.empty()) {
                cout << "  [round " << round << "] No violated disjoint cliques found! Stopping.\n" << flush;
                break;
            }
            cout << "  [round " << round << "] Added layer with " << viol_cnt
                 << " violated disjoint cliques (max sum=" << fixed << setprecision(4) << max_clq_w << ")\n" << flush;
            layers.push_back(std::move(new_layer));
            yL.push_back(x);
            uL.push_back(vector<double>(N, 0.0));
            cL.push_back(vector<double>(layers.back().size(), 0.0));
        }

        int L = (int)layers.size();
        // Precompute bucket_of per layer
        vector<vector<int>> bof(L, vector<int>(N, -1));
        for (int l = 0; l < L; ++l)
            for (size_t b = 0; b < layers[l].size(); ++b)
                for (int tau : layers[l][b].members) bof[l][tau] = (int)b;

        vector<double> v0(N), Qv(N), bv, bz;
        for (int it = 1; it <= iters_per_round; ++it) {
            // 1. Consensus x-update with EXACT 4-fold symmetry projection: x(tau)=x(tau^-1)=x(r*tau*r)=x(r*tau^-1*r)
            double denom = (double)(L + 1);
            double obj_shift = 1.0 / rho;
            x[0] = 1.0;
            for (int tau = 1; tau < N; ++tau) {
                if (dists[tau] < d_min) { x[tau] = 0.0; continue; }
                int i1 = inv_idx[tau], i2 = rcr_idx[tau], i3 = inv_idx[i2];
                if (tau <= i1 && tau <= i2 && tau <= i3) {
                    auto raw_v = [&](int t) {
                        double s = y0[t] + u0[t] + obj_shift;
                        for (int l = 0; l < L; ++l) s += yL[l][t] + uL[l][t];
                        return s / denom;
                    };
                    double avg = 0.25 * (raw_v(tau) + raw_v(i1) + raw_v(i2) + raw_v(i3));
                    double val = (avg > 0.0) ? avg : 0.0;
                    x[tau] = x[i1] = x[i2] = x[i3] = val;
                }
            }

            // 2. y0-update (exact projection onto { y(tau)=y(tau^-1), Q y >= 0 })
            for (int tau = 0; tau < N; ++tau) v0[tau] = x[tau] - u0[tau];
            // Symmetrize v0 in-place (exact Euclidean projection onto symmetric subspace!)
            for (int tau = 1; tau < N; ++tau) {
                int iv = inv_idx[tau];
                if (tau < iv) { double a = 0.5 * (v0[tau] + v0[iv]); v0[tau] = v0[iv] = a; }
            }
            cblas_dgemv(CblasRowMajor, CblasNoTrans, N, N, 1.0, Q.data(), N, v0.data(), 1, 0.0, Qv.data(), 1);
            for (int m = 0; m < num_ir; ++m) proj_psd(Qv.data() + off[m], irreps[m].dim);
            cblas_dgemv(CblasRowMajor, CblasTrans, N, N, 1.0, Q.data(), N, Qv.data(), 1, 0.0, y0.data(), 1);
            for (int tau = 0; tau < N; ++tau) u0[tau] += y0[tau] - x[tau];

            // 3. yL-updates (exact capped-simplex projection on each clique layer!)
            for (int l = 0; l < L; ++l) {
                auto& yl = yL[l];
                auto& ul = uL[l];
                for (int tau = 0; tau < N; ++tau) {
                    if (tau == 0) yl[tau] = 1.0;
                    else if (dists[tau] < d_min) yl[tau] = 0.0;
                    else if (bof[l][tau] == -1) { double v = x[tau] - ul[tau]; yl[tau] = (v > 0.0) ? v : 0.0; }
                }
                for (size_t b = 0; b < layers[l].size(); ++b) {
                    const auto& mem = layers[l][b].members;
                    bv.resize(mem.size());
                    for (size_t k = 0; k < mem.size(); ++k) bv[k] = x[mem[k]] - ul[mem[k]];
                    double mu = proj_capped_simplex(bv, layers[l][b].alpha, bz);
                    cL[l][b] = rho * mu;
                    for (size_t k = 0; k < mem.size(); ++k) yl[mem[k]] = bz[k];
                }
                for (int tau = 0; tau < N; ++tau) ul[tau] += yl[tau] - x[tau];
            }

            // 4. Rigorous dual evaluation
            if (it % 500 == 0 || it == iters_per_round) {
                double pobj = accumulate(x.begin(), x.end(), 0.0);
                // Extract S = Proj_PSD(Q * (rho * u0_sym)) + sqrt(N)*e_triv
                vector<double> ru0(N), S(N), f(N);
                for (int tau = 0; tau < N; ++tau) ru0[tau] = rho * 0.5 * (u0[tau] + u0[inv_idx[tau]]);
                cblas_dgemv(CblasRowMajor, CblasNoTrans, N, N, 1.0, Q.data(), N, ru0.data(), 1, 0.0, S.data(), 1);
                for (int m = 0; m < num_ir; ++m) proj_psd(S.data() + off[m], irreps[m].dim);
                S[0] += sqrt((double)N);
                cblas_dgemv(CblasRowMajor, CblasTrans, N, N, 1.0, Q.data(), N, S.data(), 1, 0.0, f.data(), 1);

                double sum_f = accumulate(f.begin(), f.end(), 0.0);
                double cut_term = 0.0;
                vector<double> g(N, 0.0);
                for (int l = 0; l < L; ++l) {
                    for (size_t b = 0; b < layers[l].size(); ++b) {
                        double cb = cL[l][b];
                        if (cb > 0.0) {
                            cut_term += cb * layers[l][b].alpha;
                            for (int tau : layers[l][b].members) g[tau] += cb;
                        }
                    }
                }
                double max_viol = 0.0;
                for (int tau : nonedges) {
                    int i1 = inv_idx[tau], i2 = rcr_idx[tau], i3 = inv_idx[i2];
                    double g_sym = 0.25 * (g[tau] + g[i1] + g[i2] + g[i3]);
                    double f_sym = 0.25 * (f[tau] + f[i1] + f[i2] + f[i3]);
                    double v = f_sym - g_sym;
                    if (v > max_viol) max_viol = v;
                }
                double eff_sum = sum_f - max_viol * (double)(N - 1);
                double rig_ub = (eff_sum > 1e-12) ? ((double)N * (f[0] + cut_term) / eff_sum) : 1e30;
                if (rig_ub < global_best_ub) global_best_ub = rig_ub;
                if (it == iters_per_round) {
                    cout << "    [round " << round << " L=" << L << "] primal=" << fixed << setprecision(4) << pobj
                         << " cur_rig_ub=" << rig_ub << " best_rig_ub=" << global_best_ub
                         << " viol=" << scientific << setprecision(2) << max_viol << fixed << "\n" << flush;
                }
            }
        }
    }
    cout << "==> MULTILAYER CLIQUE-SDP (n=" << n << ", d=" << d_min << "): RIGOROUS UB <= "
         << fixed << setprecision(5) << global_best_ub
         << " (floor=" << (long long)floor(global_best_ub + 1e-9) << ")\n\n" << flush;
}

int main() {
    test_multilayer_clique_sdp(5, 3, 5, 1000, 1.0);
    test_multilayer_clique_sdp(7, 4, 6, 1500, 2.0);
    test_multilayer_clique_sdp(7, 3, 6, 1500, 5.0);
    return 0;
}
