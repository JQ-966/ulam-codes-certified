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
#include <vector>

using namespace std;

// Clausen Branching FFT on S_8 (40320 = 8 * 5040) for EXACT Schrijver theta'(Gamma_U(8, d))!
// Decomposition: every tau in S_8 is uniquely tau = c_j * pi where pi in S_7 (fixes 7),
// and c_j is the coset rep moving 7 -> j: specifically c_j = s_j s_{j+1} ... s_6 (for j = 0..6), c_7 = id!
// Check: c_j(7) = j, and c_j preserves the relative order of 0..6 (maps 0..j-1 -> 0..j-1, j..6 -> j+1..7).
// Therefore for any tau in S_8:
//   j = tau(7), and pi = c_j^{-1} * tau fixes 7 (so pi in S_7)!
// Now look at Young's Orthogonal Form for irrep mu of S_8:
//   The SYTs of shape mu are ordered by WHICH corner box contains the largest entry '7'!
//   Grouping SYTs by the box containing '7', the restriction rho_mu|_{S_7} is **EXACTLY BLOCK-DIAGONAL**:
//   rho_mu(pi) = diag( rho_{nu_1}(pi), rho_{nu_2}(pi), ..., rho_{nu_k}(pi) )
//   where nu_1, ..., nu_k are the partitions of 7 obtained by removing one corner box from mu!
//   THEREFORE:
//     sum_{tau in S_8} x(tau) rho_mu(tau)
//       = sum_{j=0}^7 rho_mu(c_j) * diag_{nu < mu} ( sum_{pi in S_7} x(c_j * pi) rho_nu(pi) ) !!
//   AND THE INVERSE TRANSFORM (ADJOINT) IS IDENTICAL IN REVERSE:
//     For each j=0..7 and nu |- 7:
//       Y_j(nu) = sum_{mu > nu} (d_mu / (8 * d_nu)) * [ rho_mu(c_j)^T * X_mu ]_{nu-block}
//     (with unitary scaling sqrt(d_mu / 8!) vs sqrt(d_nu / 7!), the factor is simply sqrt(d_mu / (8 * d_nu))!!).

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
    vector<int> shape;
    int dim;
    vector<SYT> syts;
    vector<AdjTransOp> s_ops;
    // Branching info for n -> n-1: list of (sub_irrep_idx, start_offset_in_mu, sub_dim)
    vector<tuple<int, int, int>> branches;
};

// Build irrep with SYTs sorted FIRST by the row containing (n-1), so that restriction to S_{n-1} is contiguous blocks!
Irrep build_irrep_branching(int n, const vector<int>& mu, const map<vector<int>, int>* sub_part_idx = nullptr,
                            const vector<Irrep>* sub_irreps = nullptr) {
    vector<SYT> syts;
    vector<int> cur_len(mu.size(), 0), r_of(n), c_of(n);
    gen_syt_rec(0, n, mu, cur_len, r_of, c_of, syts);

    vector<tuple<int, int, int>> branches;
    if (sub_part_idx && sub_irreps) {
        // Order SYTs explicitly to match the exact order of SYTs inside each sub-irrep nu < mu!
        vector<SYT> ordered;
        for (int r = 0; r < (int)mu.size(); ++r) {
            if (r + 1 == (int)mu.size() || mu[r] > mu[r + 1]) {
                // Removing box at (r, mu[r]-1) yields valid partition nu of n-1
                vector<int> nu = mu;
                nu[r]--;
                if (nu[r] == 0) nu.pop_back();
                int nu_idx = sub_part_idx->at(nu);
                int start = (int)ordered.size();
                const auto& sub_syts = (*sub_irreps)[nu_idx].syts;
                for (const auto& s : sub_syts) {
                    SYT big;
                    big.row_of = s.row_of; big.row_of.push_back(r);
                    big.col_of = s.col_of; big.col_of.push_back(mu[r] - 1);
                    ordered.push_back(std::move(big));
                }
                branches.push_back({nu_idx, start, (int)sub_syts.size()});
            }
        }
        syts = std::move(ordered);
    }

    int d = (int)syts.size();
    map<vector<int>, int> syt_idx;
    for (int t = 0; t < d; ++t) syt_idx[syts[t].row_of] = t;

    Irrep ir;
    ir.shape = mu; ir.dim = d; ir.syts = syts; ir.branches = branches;
    ir.s_ops.resize(n - 1);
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

int main() {
    auto t0 = chrono::steady_clock::now();
    const int n = 8, n7 = 7;
    const int N7 = 5040, N8 = 40320;

    // 1. Build irreps of S_7 and S_8 with exact branching alignment
    vector<vector<int>> parts7, parts8; vector<int> cur;
    gen_partitions(n7, n7, cur, parts7);
    gen_partitions(n, n, cur, parts8);

    vector<Irrep> ir7;
    map<vector<int>, int> p7_idx;
    for (int i = 0; i < (int)parts7.size(); ++i) {
        p7_idx[parts7[i]] = i;
        ir7.push_back(build_irrep_branching(n7, parts7[i]));
    }
    vector<Irrep> ir8;
    for (auto& mu : parts8) ir8.push_back(build_irrep_branching(n, mu, &p7_idx, &ir7));

    int num7 = (int)ir7.size(), num8 = (int)ir8.size();
    vector<int> off7(num7 + 1, 0), off8(num8 + 1, 0);
    for (int m = 0; m < num7; ++m) off7[m + 1] = off7[m] + ir7[m].dim * ir7[m].dim;
    for (int m = 0; m < num8; ++m) off8[m + 1] = off8[m] + ir8[m].dim * ir8[m].dim;
    cout << "S_7 irreps=" << num7 << " (sum d^2=" << off7[num7]
         << "), S_8 irreps=" << num8 << " (sum d^2=" << off8[num8] << ")\n" << flush;

    // 2. Build unitary Fourier matrix Q7 (5040 x 5040) for S_7
    vector<array<uint8_t, 7>> perms7(N7);
    map<array<uint8_t, 7>, int> p7_map;
    {
        array<uint8_t, 7> p = {0,1,2,3,4,5,6};
        int idx = 0;
        do { perms7[idx] = p; p7_map[p] = idx; ++idx; } while (next_permutation(p.begin(), p.end()));
    }
    vector<double> Q7((size_t)N7 * N7, 0.0);
    {
        vector<double> M;
        for (int tau = 0; tau < N7; ++tau) {
            auto ops = perm_to_adj_trans(perms7[tau].data(), n7);
            for (int m = 0; m < num7; ++m) {
                int d = ir7[m].dim;
                double sc = sqrt((double)d / (double)N7);
                M.assign(d * d, 0.0);
                for (int i = 0; i < d; ++i) M[i * d + i] = 1.0;
                for (int k = (int)ops.size() - 1; k >= 0; --k) apply_s_left(ir7[m].s_ops[ops[k]], d, M.data());
                int off = off7[m];
                for (int idx = 0; idx < d * d; ++idx) Q7[(size_t)(off + idx) * N7 + tau] = sc * M[idx];
            }
        }
    }

    // 3. Indexing of S_8 as (j in 0..7, pi_idx in 0..5039) representing tau = c_j * pi
    // where c_j = s_j s_{j+1} ... s_6 (moves 7 -> j, shifts j..6 up by 1)!
    // Check: c_7 = id, c_6 = s_6, c_5 = s_5 s_6, ..., c_0 = s_0 s_1 ... s_6!
    // Apply c_j on values: c_j(7) = j; for k < j, c_j(k) = k; for j <= k <= 6, c_j(k) = k+1!
    // Verify: s_5(s_6(7)) = s_5(6) = 5; s_5(s_6(6)) = s_5(7) = 7; s_5(s_6(5)) = s_5(5) = 6. EXACT!!
    // So tau = c_j * pi satisfies: tau(k) = c_j(pi(k)) for k < 7, and tau(7) = j!
    // And identity is (j = 7, pi_idx = 0) => index 7*5040 + 0 = 35280!
    // Wait: let's store (j = 7 - j_raw) or keep e_idx = 7*N7 + 0 so it's crystal clear!
    const int e_idx = 7 * N7 + 0;
    vector<int> dists(N8), inv_idx(N8), rev_conj_idx(N8);
    vector<array<uint8_t, 8>> perms8(N8);
    {
        auto perm8_to_idx = [&](const array<uint8_t, 8>& p) {
            int j = p[7];
            array<uint8_t, 7> pi;
            for (int k = 0; k < 7; ++k) pi[k] = (p[k] > j) ? (uint8_t)(p[k] - 1) : p[k];
            return j * N7 + p7_map.at(pi);
        };
        for (int j = 0; j < 8; ++j) {
            for (int pi_i = 0; pi_i < N7; ++pi_i) {
                int idx = j * N7 + pi_i;
                array<uint8_t, 8> p;
                for (int k = 0; k < 7; ++k) {
                    uint8_t v = perms7[pi_i][k];
                    p[k] = (v >= j) ? (uint8_t)(v + 1) : v;
                }
                p[7] = (uint8_t)j;
                perms8[idx] = p;
                dists[idx] = n - lis_len(p.data(), n);
            }
        }
        for (int idx = 0; idx < N8; ++idx) {
            array<uint8_t, 8> invp, rcr;
            for (int k = 0; k < 8; ++k) invp[perms8[idx][k]] = (uint8_t)k;
            inv_idx[idx] = perm8_to_idx(invp);
            for (int k = 0; k < 8; ++k) rcr[k] = (uint8_t)(7 - perms8[idx][7 - k]);
            rev_conj_idx[idx] = perm8_to_idx(rcr);
        }
    }

    // Unitary Forward FFT on S_8: F8(x) -> X (size N8)
    // Remember unitary scaling:
    //   X_mu = sqrt(d_mu / N8) * sum_{j=0}^7 rho_mu(c_j) * diag_{nu < mu}( sum_{pi} x(j, pi) rho_nu(pi) )
    //   And from Q7 * x_j, we get Y_j(nu) = sqrt(d_nu / N7) * sum_{pi} x(j, pi) rho_nu(pi)
    //   So sum_{pi} x(j, pi) rho_nu(pi) = sqrt(N7 / d_nu) * Y_j(nu)
    //   Thus the scaling factor from Y_j(nu) into X_mu is:
    //     sqrt(d_mu / N8) * sqrt(N7 / d_nu) = sqrt( d_mu / (8 * d_nu) ) !!
    vector<double> Y_buf((size_t)8 * N7, 0.0);
    vector<double> tmp_block(90 * 90, 0.0);

    auto forward_fft8 = [&](const vector<double>& x, vector<double>& X) {
        // 1. Batched S_7 FFT: Y_buf (8 x N7) = x (8 x N7) * Q7^T!
        // Note: x is 8 rows of length N7 (row j is x[j*N7 .. (j+1)*N7-1]).
        // For each j, we want Y_j = Q7 * x_j.
        // Using CblasRowMajor: Y_buf(8 x N7) = x(8 x N7) * Q7^T(N7 x N7) => SINGLE BLAS-3 DGEMM!!
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, 8, N7, N7, 1.0, x.data(), N7, Q7.data(), N7, 0.0, Y_buf.data(), N7);

        fill(X.begin(), X.end(), 0.0);
        // 2. For each irrep mu of S_8 and coset j = 0..7, assemble diag block and apply c_j = s_j ... s_6 on the left!
        for (int m = 0; m < num8; ++m) {
            int dm = ir8[m].dim;
            double* Xm = X.data() + off8[m];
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
                // Apply c_j = s_j * s_{j+1} * ... * s_6 on left => apply s_6, s_5, ..., s_j!
                for (int s = 6; s >= j; --s) apply_s_left(ir8[m].s_ops[s], dm, tmp_block.data());
                for (int i = 0; i < dm * dm; ++i) Xm[i] += tmp_block[i];
            }
        }
    };

    // Exact Adjoint / Inverse FFT on S_8: F8^T(X) -> x (size N8)
    auto inverse_fft8 = [&](const vector<double>& X, vector<double>& x) {
        fill(Y_buf.begin(), Y_buf.end(), 0.0);
        for (int m = 0; m < num8; ++m) {
            int dm = ir8[m].dim;
            const double* Xm = X.data() + off8[m];
            // Apply c_j^T = s_6 * ... * s_j incrementally as j goes from 7 down to 0!
            // WAIT A SECOND!! c_7^T = I; c_6^T = s_6; c_5^T = s_6 s_5 ... NO:
            // c_j = s_j s_{j+1} ... s_6 => c_j^T = s_6 ... s_{j+1} s_j !
            // If we want c_j^T * Xm for j = 7, 6, ..., 0:
            //   j=7: Xm
            //   j=6: s_6 * Xm
            //   j=5: s_6 * s_5 * Xm  (Wait: NOT s_5 * (s_6 * Xm)! It's applied on the right of s_6!)
            // So apply s_j, s_{j+1}, ..., s_6 on the left of Xm! (Fast: <= 7 sparse ops!)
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
        // Batched inverse S_7 FFT: x(8 x N7) = Y_buf(8 x N7) * Q7(N7 x N7)!
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, 8, N7, N7, 1.0, Y_buf.data(), N7, Q7.data(), N7, 0.0, x.data(), N7);
    };

    auto t_init = chrono::steady_clock::now();
    cout << "Clausen S_8 FFT initialized in " << chrono::duration<double>(t_init - t0).count() << "s\n" << flush;

    // Verify exact Plancherel unitarity F8^T * F8 = I on random vector AND verify trivial irrep!
    {
        vector<double> v(N8), fv(N8), back(N8);
        for (int i = 0; i < N8; ++i) v[i] = sin(i * 0.731 + 0.1);
        auto tf0 = chrono::steady_clock::now();
        forward_fft8(v, fv);
        inverse_fft8(fv, back);
        auto tf1 = chrono::steady_clock::now();
        double err = 0.0;
        for (int i = 0; i < N8; ++i) err = max(err, fabs(v[i] - back[i]));
        // Check trivial irrep (index 0): fv[0] should equal sum(v)/sqrt(N8)
        double sv = accumulate(v.begin(), v.end(), 0.0) / sqrt((double)N8);
        cout << "S_8 Plancherel unitarity err = " << scientific << err
             << " | triv err = " << fabs(fv[0] - sv)
             << " | fwd+inv time = " << fixed << setprecision(4)
             << chrono::duration<double>(tf1 - tf0).count() << "s\n" << flush;
    }

    // Solve EXACT Schrijver theta'(Gamma_U(8, d)) for d = 6, 5, 4, 3!
    vector<pair<int, pair<int, double>>> tasks = {
        {6, {1200, 1.0}},
        {5, {2000, 2.0}},
        {4, {2400, 4.0}},
        {3, {2400, 8.0}}
    };

    for (auto [d_min, cfg] : tasks) {
        int iters = cfg.first;
        double rho = cfg.second;
        auto ts = chrono::steady_clock::now();
        vector<double> x(N8, 0.0), Z(N8, 0.0), U(N8, 0.0), Qx(N8, 0.0), V(N8, 0.0), tmp_x(N8, 0.0);
        x[e_idx] = 1.0;
        double best_rig = 1e30, last_p = 0.0;

        for (int it = 1; it <= iters; ++it) {
            for (int i = 0; i < N8; ++i) V[i] = Z[i] - U[i];
            inverse_fft8(V, tmp_x);
            double inv_rho = 1.0 / rho;
            for (int tau = 0; tau < N8; ++tau) {
                if (tau == e_idx) x[tau] = 1.0;
                else if (dists[tau] < d_min) x[tau] = 0.0;
                else {
                    double val = tmp_x[tau] + inv_rho;
                    x[tau] = (val > 0.0) ? val : 0.0;
                }
            }
            // Enforce symmetry x(tau) = x(tau^-1) = x(r*tau*r)
            for (int tau = 0; tau < N8; ++tau) {
                if (tau == e_idx) continue;
                int i1 = inv_idx[tau], i2 = rev_conj_idx[tau], i3 = inv_idx[i2];
                if (tau <= i1 && tau <= i2 && tau <= i3) {
                    double avg = 0.25 * (x[tau] + x[i1] + x[i2] + x[i3]);
                    x[tau] = x[i1] = x[i2] = x[i3] = avg;
                }
            }

            forward_fft8(x, Qx);
            for (int i = 0; i < N8; ++i) { V[i] = Qx[i] + U[i]; Z[i] = V[i]; }
            for (int m = 0; m < num8; ++m) proj_psd(Z.data() + off8[m], ir8[m].dim);
            for (int i = 0; i < N8; ++i) U[i] = V[i] - Z[i];

            if (it % 400 == 0 || it == iters) {
                double pobj = accumulate(x.begin(), x.end(), 0.0);
                last_p = pobj;
                vector<double> S(N8), f(N8);
                for (int i = 0; i < N8; ++i) S[i] = -rho * U[i];
                for (int m = 0; m < num8; ++m) proj_psd(S.data() + off8[m], ir8[m].dim);
                S[0] += sqrt((double)N8);
                inverse_fft8(S, f);
                double sum_f = accumulate(f.begin(), f.end(), 0.0);
                double max_viol = 0.0;
                for (int tau = 0; tau < N8; ++tau) {
                    if (tau != e_idx && dists[tau] >= d_min && f[tau] > max_viol) max_viol = f[tau];
                }
                double eff_sum = sum_f - max_viol * (double)(N8 - 1);
                if (eff_sum > 1e-12) {
                    double rig = (double)N8 * f[e_idx] / eff_sum;
                    if (rig < best_rig) best_rig = rig;
                }
                cout << "  [S8 d=" << d_min << " it=" << it << "] primal=" << fixed << setprecision(4) << pobj
                     << " rig_ub=" << best_rig << " viol=" << scientific << setprecision(2) << max_viol << fixed << "\n" << flush;
            }
        }
        auto te = chrono::steady_clock::now();
        cout << "==> EXACT SCHRIJVER th'(Gamma_U(8, " << d_min << ")) <= " << fixed << setprecision(4) << best_rig
             << " (floor=" << (long long)floor(best_rig + 1e-9) << ") ["
             << setprecision(1) << chrono::duration<double>(te - ts).count() << "s]\n\n" << flush;
    }
    return 0;
}
