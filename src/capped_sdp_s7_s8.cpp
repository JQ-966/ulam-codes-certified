#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using namespace std;

// Exact Euclidean projection onto capped simplex: { z >= 0 : sum_i z_i <= alpha }
// Returns water-level mu >= 0 such that z_i = max(0, v_i - mu) (and mu = 0 if sum max(0, v_i) <= alpha).
double proj_capped_simplex(const vector<double>& v, double alpha, vector<double>& z) {
    int m = (int)v.size();
    z.resize(m);
    double sum_pos = 0.0;
    vector<double> pos;
    pos.reserve(m);
    for (int i = 0; i < m; ++i) {
        if (v[i] > 0.0) {
            sum_pos += v[i];
            pos.push_back(v[i]);
        }
    }
    if (sum_pos <= alpha + 1e-15) {
        for (int i = 0; i < m; ++i) z[i] = (v[i] > 0.0) ? v[i] : 0.0;
        return 0.0;
    }
    if (alpha <= 0.0) {
        fill(z.begin(), z.end(), 0.0);
        return *max_element(pos.begin(), pos.end());
    }
    sort(pos.begin(), pos.end(), greater<double>());
    double psum = 0.0;
    double mu = 0.0;
    for (int k = 0; k < (int)pos.size(); ++k) {
        psum += pos[k];
        double cand = (psum - alpha) / (double)(k + 1);
        if (k + 1 == (int)pos.size() || cand >= pos[k + 1]) {
            mu = cand;
            break;
        }
    }
    if (mu < 0.0) mu = 0.0;
    for (int i = 0; i < m; ++i) z[i] = (v[i] > mu) ? (v[i] - mu) : 0.0;
    return mu;
}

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
struct Irrep {
    vector<int> shape; int dim; vector<SYT> syts; vector<AdjTransOp> s_ops;
    vector<tuple<int, int, int>> branches;
};

Irrep build_irrep_branching(int n, const vector<int>& mu, const map<vector<int>, int>* sub_part_idx = nullptr,
                            const vector<Irrep>* sub_irreps = nullptr) {
    vector<SYT> syts; vector<int> cur_len(mu.size(), 0), r_of(n), c_of(n);
    gen_syt_rec(0, n, mu, cur_len, r_of, c_of, syts);
    vector<tuple<int, int, int>> branches;
    if (sub_part_idx && sub_irreps) {
        vector<SYT> ordered;
        for (int r = 0; r < (int)mu.size(); ++r) {
            if (r + 1 == (int)mu.size() || mu[r] > mu[r + 1]) {
                vector<int> nu = mu; nu[r]--; if (nu[r] == 0) nu.pop_back();
                int nu_idx = sub_part_idx->at(nu);
                int start = (int)ordered.size();
                for (const auto& s : (*sub_irreps)[nu_idx].syts) {
                    SYT big; big.row_of = s.row_of; big.row_of.push_back(r);
                    big.col_of = s.col_of; big.col_of.push_back(mu[r] - 1);
                    ordered.push_back(std::move(big));
                }
                branches.push_back({nu_idx, start, (int)(*sub_irreps)[nu_idx].syts.size()});
            }
        }
        syts = std::move(ordered);
    }
    int d = (int)syts.size();
    map<vector<int>, int> syt_idx;
    for (int t = 0; t < d; ++t) syt_idx[syts[t].row_of] = t;
    Irrep ir{mu, d, syts, vector<AdjTransOp>(n - 1), branches};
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
            for (int k = 0; k < d; ++k) {
                double xt = rt[k], xu = ru[k];
                rt[k] = a * xt + b * xu; ru[k] = b * xt - a * xu;
            }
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

void proj_psd(double* A, int d) {
    if (d == 1) { if (A[0] < 0.0) A[0] = 0.0; return; }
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
}

// Generic EXACT ADMM solver with DISJOINT bucket cap constraints (exact capped-simplex projection!)
// Buckets partition the non-edges into disjoint sets B_b with cap alpha_b >= 0!
// Dual certificate extraction:
//   In x-update, for bucket b, x_i = max(0, (Q^T(Z - U))_i + 1/rho - mu_b)
//   So c_b = rho * mu_b >= 0!
//   Then S = Proj_PSD(-rho * U) + sqrt(N)*e_triv, f = Q^T S.
//   Let delta = max_{non-edge tau in bucket b} max(0, f(tau) - c_b).
//   RIGOROUS UPPER BOUND:
//     A_U(n, d) <= N * ( f(e) + sum_b c_b * alpha_b ) / ( sum_tau f(tau) - delta * (N - 1) ) !!
// ZERO OSCILLATION, EXACTLY CONVERGENT 2-BLOCK CONVEX ADMM!!
struct Bucket {
    vector<int> idx;
    double alpha;
};

template <typename FwdFn, typename InvFn>
double solve_capped_admm(int N, int e_idx, const vector<int>& dists, int d_min,
                         const vector<int>& inv_idx, const vector<int>& rev_conj_idx,
                         const vector<Irrep>& irreps, const vector<int>& block_off,
                         FwdFn forward_fft, InvFn inverse_fft,
                         const vector<Bucket>& buckets, int iters, double rho, const string& label,
                         const string& save_cert_path = "") {
    auto ts = chrono::steady_clock::now();
    int num_ir = (int)irreps.size();
    vector<double> x(N, 0.0), Z(N, 0.0), U(N, 0.0), Qx(N, 0.0), V(N, 0.0), tmp_x(N, 0.0);
    x[e_idx] = 1.0;

    int B = (int)buckets.size();
    vector<int> bucket_of(N, -1);
    for (int b = 0; b < B; ++b)
        for (int tau : buckets[b].idx) bucket_of[tau] = b;
    vector<double> mu_b(B, 0.0);

    double best_rig = 1e30;
    vector<double> best_S, best_c;
    double best_viol = 1e30;

    vector<double> bv, bz;
    for (int it = 1; it <= iters; ++it) {
        for (int i = 0; i < N; ++i) V[i] = Z[i] - U[i];
        inverse_fft(V, tmp_x);
        double inv_rho = 1.0 / rho;

        // Exact projection onto { x(e)=1, x(edge)=0, x>=0, sum_{i in B_b} x_i <= alpha_b }!
        fill(x.begin(), x.end(), 0.0);
        x[e_idx] = 1.0;
        if (B == 0) {
            for (int tau = 0; tau < N; ++tau) {
                if (tau != e_idx && dists[tau] >= d_min) {
                    double val = tmp_x[tau] + inv_rho;
                    x[tau] = (val > 0.0) ? val : 0.0;
                }
            }
        } else {
            // Unbucketed non-edges (if any)
            for (int tau = 0; tau < N; ++tau) {
                if (tau != e_idx && dists[tau] >= d_min && bucket_of[tau] == -1) {
                    double val = tmp_x[tau] + inv_rho;
                    x[tau] = (val > 0.0) ? val : 0.0;
                }
            }
            for (int b = 0; b < B; ++b) {
                const auto& idxs = buckets[b].idx;
                bv.resize(idxs.size());
                for (size_t k = 0; k < idxs.size(); ++k) bv[k] = tmp_x[idxs[k]] + inv_rho;
                mu_b[b] = proj_capped_simplex(bv, buckets[b].alpha, bz);
                for (size_t k = 0; k < idxs.size(); ++k) x[idxs[k]] = bz[k];
            }
        }
        // NOTE: Do NOT break bucket feasibility by forcing non-bucket-preserving symmetry!
        // Only apply r-conjugation if buckets are r-closed, or skip manual symmetrization
        // (ADMM naturally stays symmetric in expectation and exact dual extraction needs NO symmetry assumption!).
        if (B == 0) {
            for (int tau = 0; tau < N; ++tau) {
                if (tau == e_idx) continue;
                int i1 = inv_idx[tau], i2 = rev_conj_idx[tau], i3 = inv_idx[i2];
                if (tau <= i1 && tau <= i2 && tau <= i3) {
                    double avg = 0.25 * (x[tau] + x[i1] + x[i2] + x[i3]);
                    x[tau] = x[i1] = x[i2] = x[i3] = avg;
                }
            }
        }

        forward_fft(x, Qx);
        for (int i = 0; i < N; ++i) { V[i] = Qx[i] + U[i]; Z[i] = V[i]; }
        for (int m = 0; m < num_ir; ++m) proj_psd(Z.data() + block_off[m], irreps[m].dim);
        for (int i = 0; i < N; ++i) U[i] = V[i] - Z[i];

        if (it % 500 == 0 || it == iters) {
            double pobj = accumulate(x.begin(), x.end(), 0.0);
            vector<double> S(N), f(N);
            for (int i = 0; i < N; ++i) S[i] = -rho * U[i];
            for (int m = 0; m < num_ir; ++m) proj_psd(S.data() + block_off[m], irreps[m].dim);
            S[0] += sqrt((double)N);
            inverse_fft(S, f);
            double sum_f = accumulate(f.begin(), f.end(), 0.0);

            double cut_term = 0.0;
            for (int b = 0; b < B; ++b) cut_term += (rho * mu_b[b]) * buckets[b].alpha;

            double max_viol = 0.0;
            for (int tau = 0; tau < N; ++tau) {
                if (tau != e_idx && dists[tau] >= d_min) {
                    double cb = (bucket_of[tau] >= 0) ? (rho * mu_b[bucket_of[tau]]) : 0.0;
                    double v = f[tau] - cb;
                    if (v > max_viol) max_viol = v;
                }
            }
            double eff_sum = sum_f - max_viol * (double)(N - 1);
            if (eff_sum > 1e-12) {
                double rig = (double)N * (f[e_idx] + cut_term) / eff_sum;
                if (rig < best_rig) {
                    best_rig = rig;
                    best_viol = max_viol;
                    if (!save_cert_path.empty()) {
                        best_S = S;
                        best_c.resize(B);
                        for (int b = 0; b < B; ++b) best_c[b] = rho * mu_b[b];
                    }
                }
            }
            if (it % 1000 == 0 || it == iters) {
                cout << "  [" << label << " it=" << it << "] primal=" << fixed << setprecision(4) << pobj
                     << " rig_ub=" << best_rig << " viol=" << scientific << setprecision(2) << max_viol << fixed << "\n" << flush;
            }
        }
    }
    auto te = chrono::steady_clock::now();
    cout << "==> " << label << ": RIGOROUS UB <= " << fixed << setprecision(5) << best_rig
         << " (floor=" << (long long)floor(best_rig + 1e-9) << ") ["
         << setprecision(1) << chrono::duration<double>(te - ts).count() << "s]\n\n" << flush;
    return best_rig;
}

int main() {
    // 1. Build S_7 and S_8 Clausen FFT machinery
    const int N7 = 5040, N8 = 40320;
    vector<vector<int>> parts7, parts8; vector<int> cur;
    gen_partitions(7, 7, cur, parts7);
    gen_partitions(8, 8, cur, parts8);
    vector<Irrep> ir7, ir8; map<vector<int>, int> p7_idx;
    for (int i = 0; i < (int)parts7.size(); ++i) { p7_idx[parts7[i]] = i; ir7.push_back(build_irrep_branching(7, parts7[i])); }
    for (auto& mu : parts8) ir8.push_back(build_irrep_branching(8, mu, &p7_idx, &ir7));
    int num7 = (int)ir7.size(), num8 = (int)ir8.size();
    vector<int> off7(num7 + 1, 0), off8(num8 + 1, 0);
    for (int m = 0; m < num7; ++m) off7[m + 1] = off7[m] + ir7[m].dim * ir7[m].dim;
    for (int m = 0; m < num8; ++m) off8[m + 1] = off8[m] + ir8[m].dim * ir8[m].dim;

    vector<array<uint8_t, 7>> perms7(N7); map<array<uint8_t, 7>, int> p7_map;
    vector<int> dists7(N7), inv7(N7), rcr7(N7);
    {
        array<uint8_t, 7> p = {0,1,2,3,4,5,6}; int idx = 0;
        do { perms7[idx] = p; p7_map[p] = idx; dists7[idx] = 7 - lis_len(p.data(), 7); ++idx; }
        while (next_permutation(p.begin(), p.end()));
        for (int i = 0; i < N7; ++i) {
            array<uint8_t, 7> iv, rc;
            for (int k = 0; k < 7; ++k) iv[perms7[i][k]] = (uint8_t)k;
            for (int k = 0; k < 7; ++k) rc[k] = (uint8_t)(6 - perms7[i][6 - k]);
            inv7[i] = p7_map[iv]; rcr7[i] = p7_map[rc];
        }
    }
    vector<double> Q7((size_t)N7 * N7, 0.0);
    {
        vector<double> M;
        for (int tau = 0; tau < N7; ++tau) {
            auto ops = perm_to_adj_trans(perms7[tau].data(), 7);
            for (int m = 0; m < num7; ++m) {
                int d = ir7[m].dim; double sc = sqrt((double)d / (double)N7);
                M.assign(d * d, 0.0); for (int i = 0; i < d; ++i) M[i * d + i] = 1.0;
                for (int k = (int)ops.size() - 1; k >= 0; --k) apply_s_left(ir7[m].s_ops[ops[k]], d, M.data());
                int off = off7[m];
                for (int idx = 0; idx < d * d; ++idx) Q7[(size_t)(off + idx) * N7 + tau] = sc * M[idx];
            }
        }
    }
    auto fwd7 = [&](const vector<double>& x, vector<double>& X) {
        cblas_dgemv(CblasRowMajor, CblasNoTrans, N7, N7, 1.0, Q7.data(), N7, x.data(), 1, 0.0, X.data(), 1);
    };
    auto inv7_fn = [&](const vector<double>& X, vector<double>& x) {
        cblas_dgemv(CblasRowMajor, CblasTrans, N7, N7, 1.0, Q7.data(), N7, X.data(), 1, 0.0, x.data(), 1);
    };

    // Build S_8 structures
    const int e8 = 7 * N7;
    vector<array<uint8_t, 8>> perms8(N8);
    vector<int> dists8(N8), inv8(N8), rcr8(N8);
    {
        auto p8_idx = [&](const array<uint8_t, 8>& p) {
            int j = p[7]; array<uint8_t, 7> pi;
            for (int k = 0; k < 7; ++k) pi[k] = (p[k] > j) ? (uint8_t)(p[k] - 1) : p[k];
            return j * N7 + p7_map.at(pi);
        };
        for (int j = 0; j < 8; ++j)
            for (int pi_i = 0; pi_i < N7; ++pi_i) {
                int idx = j * N7 + pi_i; array<uint8_t, 8> p;
                for (int k = 0; k < 7; ++k) { uint8_t v = perms7[pi_i][k]; p[k] = (v >= j) ? (uint8_t)(v + 1) : v; }
                p[7] = (uint8_t)j; perms8[idx] = p; dists8[idx] = 8 - lis_len(p.data(), 8);
            }
        for (int i = 0; i < N8; ++i) {
            array<uint8_t, 8> iv, rc;
            for (int k = 0; k < 8; ++k) iv[perms8[i][k]] = (uint8_t)k;
            for (int k = 0; k < 8; ++k) rc[k] = (uint8_t)(7 - perms8[i][7 - k]);
            inv8[i] = p8_idx(iv); rcr8[i] = p8_idx(rc);
        }
    }
    vector<double> Y_buf((size_t)8 * N7, 0.0), tmp_block(90 * 90, 0.0);
    auto fwd8 = [&](const vector<double>& x, vector<double>& X) {
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, 8, N7, N7, 1.0, x.data(), N7, Q7.data(), N7, 0.0, Y_buf.data(), N7);
        fill(X.begin(), X.end(), 0.0);
        for (int m = 0; m < num8; ++m) {
            int dm = ir8[m].dim; double* Xm = X.data() + off8[m];
            for (int j = 0; j < 8; ++j) {
                fill(tmp_block.begin(), tmp_block.begin() + dm * dm, 0.0);
                const double* Yj = Y_buf.data() + (size_t)j * N7;
                for (const auto& [nu_idx, start, dnu] : ir8[m].branches) {
                    double sc = sqrt((double)dm / (8.0 * (double)dnu));
                    const double* Yj_nu = Yj + off7[nu_idx];
                    for (int r = 0; r < dnu; ++r) {
                        double* dst = tmp_block.data() + (start + r) * dm + start;
                        const double* src = Yj_nu + r * dnu;
                        for (int c = 0; c < dnu; ++c) dst[c] = sc * src[c];
                    }
                }
                for (int s = 6; s >= j; --s) apply_s_left(ir8[m].s_ops[s], dm, tmp_block.data());
                for (int i = 0; i < dm * dm; ++i) Xm[i] += tmp_block[i];
            }
        }
    };
    auto inv8_fn = [&](const vector<double>& X, vector<double>& x) {
        fill(Y_buf.begin(), Y_buf.end(), 0.0);
        for (int m = 0; m < num8; ++m) {
            int dm = ir8[m].dim; const double* Xm = X.data() + off8[m];
            for (int j = 0; j < 8; ++j) {
                copy(Xm, Xm + dm * dm, tmp_block.begin());
                for (int s = j; s <= 6; ++s) apply_s_left(ir8[m].s_ops[s], dm, tmp_block.data());
                double* Yj = Y_buf.data() + (size_t)j * N7;
                for (const auto& [nu_idx, start, dnu] : ir8[m].branches) {
                    double sc = sqrt((double)dm / (8.0 * (double)dnu));
                    double* Yj_nu = Yj + off7[nu_idx];
                    for (int r = 0; r < dnu; ++r) {
                        const double* src = tmp_block.data() + (start + r) * dm + start;
                        double* dst = Yj_nu + r * dnu;
                        for (int c = 0; c < dnu; ++c) dst[c] += sc * src[c];
                    }
                }
            }
        }
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, 8, N7, N7, 1.0, Y_buf.data(), N7, Q7.data(), N7, 0.0, x.data(), N7);
    };

    // Helper to build first-symbol OR first+last-symbol buckets
    auto make_first_buckets = [](int n, int N, int e_idx, const auto& perms, const vector<int>& dists, int d_min, int cap_prev) {
        vector<Bucket> bs(n);
        for (int a = 0; a < n; ++a) bs[a].alpha = (a == 0) ? (cap_prev - 1) : cap_prev;
        for (int tau = 0; tau < N; ++tau)
            if (tau != e_idx && dists[tau] >= d_min) bs[perms[tau][0]].idx.push_back(tau);
        return bs;
    };
    auto make_first_last_buckets = [](int n, int N, int e_idx, const auto& perms, const vector<int>& dists, int d_min, int cap_prev2) {
        vector<Bucket> bs;
        map<pair<int,int>, int> bid;
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < n; ++b)
                if (a != b) {
                    bid[{a, b}] = (int)bs.size();
                    bs.push_back({{}, (a == 0 && b == n - 1) ? (double)(cap_prev2 - 1) : (double)cap_prev2});
                }
        for (int tau = 0; tau < N; ++tau)
            if (tau != e_idx && dists[tau] >= d_min) bs[bid[{perms[tau][0], perms[tau][n - 1]}]].idx.push_back(tau);
        return bs;
    };

    // TEST A: S_7, d=4 with first-symbol cap A_U(6,4)=4 and first+last cap A_U(5,4)=2
    solve_capped_admm(N7, 0, dists7, 4, inv7, rcr7, ir7, off7, fwd7, inv7_fn,
                      make_first_buckets(7, N7, 0, perms7, dists7, 4, 4), 3000, 2.0, "S7 d=4 first-cap(4)");
    solve_capped_admm(N7, 0, dists7, 4, inv7, rcr7, ir7, off7, fwd7, inv7_fn,
                      make_first_last_buckets(7, N7, 0, perms7, dists7, 4, 2), 3000, 2.0, "S7 d=4 fl-cap(2)");

    // TEST B: S_7, d=3 with first+last cap A_U(5,3)=4 (tight!)
    solve_capped_admm(N7, 0, dists7, 3, inv7, rcr7, ir7, off7, fwd7, inv7_fn,
                      make_first_last_buckets(7, N7, 0, perms7, dists7, 3, 4), 4000, 5.0, "S7 d=3 fl-cap(4)");

    // TEST C: S_8, d=5 with first-symbol cap A_U(7,5)=4 and first+last cap A_U(6,5)=2
    solve_capped_admm(N8, e8, dists8, 5, inv8, rcr8, ir8, off8, fwd8, inv8_fn,
                      make_first_buckets(8, N8, e8, perms8, dists8, 5, 4), 2500, 2.0, "S8 d=5 first-cap(4)");

    // TEST D: S_8, d=4 with first-symbol cap A_U(7,4)=12 (PURE SHORTENING GIVES 96; WHAT DOES COMBINED GIVE?!)
    solve_capped_admm(N8, e8, dists8, 4, inv8, rcr8, ir8, off8, fwd8, inv8_fn,
                      make_first_buckets(8, N8, e8, perms8, dists8, 4, 12), 3000, 4.0, "S8 d=4 first-cap(12)");

    // TEST E: S_8, d=3 CONVERGED PURE SCHRIJVER (CAN WE BREAK BELOW SINGLETON 720?!)
    solve_capped_admm(N8, e8, dists8, 3, inv8, rcr8, ir8, off8, fwd8, inv8_fn,
                      {}, 5000, 25.0, "S8 d=3 PURE Schrijver (rho=25)");

    return 0;
}
