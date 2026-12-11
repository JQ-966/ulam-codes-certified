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

struct AdjTransOp {
    vector<double> diag;
    vector<int> partner;
    vector<double> off;
};

struct Irrep {
    vector<int> shape;
    int dim;
    vector<AdjTransOp> s_ops;
};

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

// Project symmetric d x d matrix onto PSD cone (in-place), returns min original eigenvalue
double proj_psd(double* A, int d) {
    if (d == 1) {
        double v = A[0];
        if (A[0] < 0.0) A[0] = 0.0;
        return v;
    }
    // Symmetrize first
    for (int i = 0; i < d; ++i)
        for (int j = i + 1; j < d; ++j) {
            double s = 0.5 * (A[i * d + j] + A[j * d + i]);
            A[i * d + j] = A[j * d + i] = s;
        }
    char jobz = 'V', uplo = 'U';
    __LAPACK_int N = d, lda = d, info = 0;
    vector<double> w(d);
    double work_q = 0;
    __LAPACK_int lwork = -1;
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), &work_q, &lwork, &info);
    lwork = (__LAPACK_int)work_q;
    vector<double> work(lwork);
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), work.data(), &lwork, &info);
    double min_ev = w[0];
    if (min_ev >= 0.0) {
        // Reconstruct original? Wait: dsyev_ overwrote A with eigenvectors!
        // Reconstruct A = V * diag(w) * V^T
        vector<double> V(A, A + d * d);
        vector<double> VS(d * d);
        for (int col = 0; col < d; ++col) {
            double ev = w[col];
            for (int row = 0; row < d; ++row) VS[col * d + row] = V[col * d + row] * ev;
        }
        // Columns of V are eigenvectors (Fortran layout): A = V * diag(w) * V^T
        // In C row-major, V[col*d + row] is V_row_col, so V_mat (col-major) * VS_mat^T:
        cblas_dgemm(CblasColMajor, CblasNoTrans, CblasTrans, d, d, d, 1.0, VS.data(), d, V.data(), d, 0.0, A, d);
        return min_ev;
    }
    vector<double> V(A, A + d * d);
    vector<double> VS(d * d, 0.0);
    int k_pos = 0;
    for (int col = 0; col < d; ++col) {
        if (w[col] > 0.0) {
            double ev = w[col];
            for (int row = 0; row < d; ++row) VS[k_pos * d + row] = V[col * d + row] * ev;
            if (k_pos != col) {
                for (int row = 0; row < d; ++row) V[k_pos * d + row] = V[col * d + row];
            }
            k_pos++;
        }
    }
    if (k_pos == 0) {
        fill(A, A + d * d, 0.0);
    } else {
        cblas_dgemm(CblasColMajor, CblasNoTrans, CblasTrans, d, d, k_pos, 1.0, VS.data(), d, V.data(), d, 0.0, A, d);
    }
    return min_ev;
}

void solve_schrijver_sn(int n, const vector<int>& d_list, bool nonneg_primal, int max_iters, double rho) {
    auto t0 = chrono::steady_clock::now();
    int N = 1; for (int i = 2; i <= n; ++i) N *= i;

    vector<vector<int>> parts; vector<int> cur;
    gen_partitions(n, n, cur, parts);
    vector<Irrep> irreps;
    for (auto& mu : parts) irreps.push_back(build_irrep(n, mu));
    int num_ir = (int)irreps.size();

    // Generate all perms of S_n, their distance d_U(id, p), and store flattened orthogonal Fourier matrix Q of size N x N!
    // Wait: Q[(ir, i, j), tau] = sqrt(d_mu / N) * rho_mu(tau)_{i,j}!
    // For n=5: N=120 => Q is 120x120 (0.1 MB).
    // For n=6: N=720 => Q is 720x720 (4 MB).
    // For n=7: N=5040 => Q is 5040x5040 (203 MB! Fits easily in 16 GB RAM and ONE dgemv takes ~1 ms via Apple AMX BLAS!!).
    // EVEN BETTER: restrict to SYMMETRIC functions x(tau) = x(tau^{-1}) and x(r*tau*r) = x(tau)!!
    // Actually, for N <= 5040, even full Q with cblas_dgemv is ~1.5 ms per iteration!
    // Wait: let's check symmetry orbits first! Using {tau, tau^{-1}, r*tau*r, r*tau^{-1}*r}, orbits cut N by ~4x!
    // Let's keep it crystal clean & bug-free first: full orthogonal Q (size N x N)!
    // Check: if Q[row, tau] = sqrt(d_mu / N) * rho_mu(tau)_{i, j}, then Q * Q^T = I_N and Q^T * Q = I_N!
    vector<array<uint8_t, 8>> perms(N);
    vector<int> dists(N);
    vector<int> inv_idx(N), rev_conj_idx(N);
    map<array<uint8_t, 8>, int> pmap;
    {
        array<uint8_t, 8> p{};
        for (int i = 0; i < n; ++i) p[i] = i;
        int idx = 0;
        do {
            perms[idx] = p;
            dists[idx] = n - lis_len(p.data(), n);
            pmap[p] = idx;
            ++idx;
        } while (next_permutation(p.begin(), p.begin() + n));
        for (int idx2 = 0; idx2 < N; ++idx2) {
            array<uint8_t, 8> invp{}, rcr{};
            for (int i = 0; i < n; ++i) invp[perms[idx2][i]] = i;
            inv_idx[idx2] = pmap[invp];
            // (r * p * r)(i) = n-1 - p[n-1 - i]
            for (int i = 0; i < n; ++i) rcr[i] = (uint8_t)(n - 1 - perms[idx2][n - 1 - i]);
            rev_conj_idx[idx2] = pmap[rcr];
        }
    }

    // Build Q in row-major: row r = Fourier basis element (mu, i, j), col = tau
    // Wait: we want fast F(x) = Q * x and F^{-1}(X) = Q^T * X!
    // Also remember: if x(tau) = x(tau^{-1}), then X_mu is AUTOMATICALLY symmetric!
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
            for (int idx = 0; idx < d * d; ++idx) {
                Q[(size_t)(off + idx) * N + tau] = scale * M[idx];
            }
        }
    }
    auto t_q = chrono::steady_clock::now();
    cout << "=== S_" << n << " (N=" << N << ") Fourier unitary Q built in "
         << chrono::duration<double>(t_q - t0).count() << "s ===\n" << flush;

    // Quick unitarity sanity check on random vector
    {
        vector<double> v(N), fv(N), back(N);
        for (int i = 0; i < N; ++i) v[i] = sin(i * 1.2345);
        cblas_dgemv(CblasRowMajor, CblasNoTrans, N, N, 1.0, Q.data(), N, v.data(), 1, 0.0, fv.data(), 1);
        cblas_dgemv(CblasRowMajor, CblasTrans, N, N, 1.0, Q.data(), N, fv.data(), 1, 0.0, back.data(), 1);
        double err = 0;
        for (int i = 0; i < N; ++i) err = max(err, fabs(v[i] - back[i]));
        cout << "  Plancherel unitarity max err = " << err << "\n" << flush;
    }

    for (int d_min : d_list) {
        auto ts = chrono::steady_clock::now();
        // ADMM for Primal:
        //   min  -sum(x) + I_K(x) + I_PSD(Z)   s.t.  Q*x - Z = 0
        // Let's write standard scaled ADMM:
        //   x^{k+1} = argmin_{x in K}  -c^T x + (rho/2) || Q x - (Z^k - U^k) ||^2
        //           = argmin_{x in K}  (rho/2) || x - (Q^T (Z^k - U^k) + c/rho) ||^2   (by Q^T Q = I !!)
        //   Z^{k+1} = Proj_PSD( Q x^{k+1} + U^k )
        //   U^{k+1} = U^k + Q x^{k+1} - Z^{k+1}
        // Notice: Dual variable for Q x = Z is Lambda = rho * U!
        // Look at optimality conditions:
        //   Z >= 0 (PSD), -Lambda = rho*(Z - Qx - U_prev) ? Wait:
        //   In Z-update: Z = Proj_PSD(V) where V = Q x + U_old.
        //   Then V - Z = -(Z - V) lies in the NORMAL CONE to PSD at Z, i.e., Z - V = U_new? Wait:
        //   U_new = V - Z = -Proj_NSD(V)  =>  -U_new >= 0 (PSD)!!
        //   Let W = -rho * U_new (PSD in every Fourier block!!).
        //   Check stationarity of x-update:
        //     -c + rho * Q^T (Q x - Z + U) in -N_K(x)
        //     Wait: let g_dual = Q^T W = -rho * Q^T U_new!
        //     At convergence: for all non-edges tau (where x(tau) >= 0),
        //       -1 + (Q^T (rho U))_tau >= 0  (when x_tau >= 0, wait: let's check sign!)
        //     At optimum of min -1^T x s.t. x(e)=1, x_edge=0, x_nonedge>=0, Qx in PSD:
        //     Lagrangian L(x, Z, Y) = -1^T x + <Y, Z - Qx> (Wait: if Z >= 0, inf_{Z>=0} <Y, Z> = 0 iff Y >= 0!).
        //     Then dual function:
        //       inf_{x in K} (-1^T x - <Q^T Y, x>)
        //       = -(1 + (Q^T Y)_e)  provided  -(1 + (Q^T Y)_tau) >= 0 for all non-edges tau (if nonneg_primal),
        //         or == 0 for all non-edges tau (if Lovasz theta)!
        //     Let Y_raw = -rho * U (each block PSD? Wait: U_new = V - Proj_PSD(V) is NEGATIVE SEMIDEFINITE!!).
        //     YES!! Since V = V_+ + V_- with V_+ >= 0, V_- <= 0:
        //       Z = V_+, so U_new = V - Z = V_- <= 0 (NSD)!!
        //       Therefore Y_tilde := -rho * U_new = -rho * V_- >= 0 (STRICTLY PSD IN EVERY BLOCK!!)!
        //     Now define f_dual(tau) := (Q^T Y_tilde)_tau + 1? Wait:
        //     Let's check! Our Fourier theorem says:
        //       If f(tau) = (Q^T S)_tau where EVERY block S_mu >= 0 (PSD), and S_triv = sqrt(N)*1 (so sum f = 1),
        //       and f(tau) <= 0 for all non-edges tau, then A_U <= N * f(e)!
        //     Look at Y_tilde = -rho * U_new >= 0! What is (Q^T Y_tilde)_tau?
        //       From x-stationarity at convergence: Q^T (rho U) = c - mu_K, so Q^T Y_tilde = -c + mu_K!
        //       Wait: for non-edges tau with x_tau >= 0, normal cone condition gives:
        //         -1 + (Q^T (-Y_tilde))_tau >= 0  =>  (Q^T Y_tilde)_tau <= -1 !!
        //       WAIT A SECOND!! Add +1 to (Q^T Y_tilde)_tau!!
        //       Adding +1 to EVERY tau in space corresponds to adding +sqrt(N) to the TRIVIAL block of Y_tilde!!
        //       Let S_mu := Y_tilde_mu for mu != triv, and S_triv := Y_tilde_triv + sqrt(N) >= sqrt(N) > 0!!
        //       Then (Q^T S)_tau = (Q^T Y_tilde)_tau + 1 <= 0 for ALL non-edges tau!!
        //       AND sum_tau (Q^T S)_tau = sqrt(N) * S_triv = N + sqrt(N) * Y_tilde_triv !!
        //       Wait: what is (Q^T S)_e? It's (Q^T Y_tilde)_e + 1!
        //       Divide S by (sum_tau (Q^T S)_tau) = sqrt(N) * S_triv:
        //       Bound = N * (Q^T S)_e / (sqrt(N) * S_triv) = sqrt(N) * ((Q^T Y_tilde)_e + 1) / (Y_tilde_triv + sqrt(N))!!
        //     HOLD EVERYTHING!! WE CAN VERIFY THAT BOUND DIRECTLY AT EVERY CHECKPOINT USING OUR RIGOROUS DUAL REPAIR!!

        vector<double> x(N, 0.0), Z(N, 0.0), U(N, 0.0), Qx(N, 0.0), V(N, 0.0), tmp_x(N, 0.0);
        x[0] = 1.0;

        double best_rigorous_ub = 1e30;
        double last_primal = 0.0;

        for (int it = 1; it <= max_iters; ++it) {
            // 1. x-update: v_x = Q^T (Z - U) + 1/rho
            for (int i = 0; i < N; ++i) V[i] = Z[i] - U[i];
            cblas_dgemv(CblasRowMajor, CblasTrans, N, N, 1.0, Q.data(), N, V.data(), 1, 0.0, tmp_x.data(), 1);
            double inv_rho = 1.0 / rho;
            x[0] = 1.0;
            for (int tau = 1; tau < N; ++tau) {
                if (dists[tau] < d_min) {
                    x[tau] = 0.0;
                } else {
                    double val = tmp_x[tau] + inv_rho;
                    x[tau] = (nonneg_primal && val < 0.0) ? 0.0 : val;
                }
            }
            // Enforce exact symmetry x(tau) = x(tau^-1) = x(r*tau*r)
            for (int tau = 1; tau < N; ++tau) {
                int i1 = inv_idx[tau], i2 = rev_conj_idx[tau], i3 = inv_idx[i2];
                if (tau <= i1 && tau <= i2 && tau <= i3) {
                    double avg = 0.25 * (x[tau] + x[i1] + x[i2] + x[i3]);
                    x[tau] = x[i1] = x[i2] = x[i3] = avg;
                }
            }

            // 2. Z-update: V = Q*x + U, Z = Proj_PSD(V)
            cblas_dgemv(CblasRowMajor, CblasNoTrans, N, N, 1.0, Q.data(), N, x.data(), 1, 0.0, Qx.data(), 1);
            for (int i = 0; i < N; ++i) { V[i] = Qx[i] + U[i]; Z[i] = V[i]; }
            for (int m = 0; m < num_ir; ++m) {
                proj_psd(Z.data() + block_off[m], irreps[m].dim);
            }

            // 3. U-update: U = V - Z (note: U is NSD in every block!)
            for (int i = 0; i < N; ++i) U[i] = V[i] - Z[i];

            if (it % 200 == 0 || it == max_iters) {
                // Compute primal objective
                double pobj = 0.0;
                for (int tau = 0; tau < N; ++tau) pobj += x[tau];
                last_primal = pobj;

                // Extract RIGOROUS dual certificate from S = Proj_PSD(-rho * U) + sqrt(N)*e_triv!
                vector<double> S(N);
                for (int i = 0; i < N; ++i) S[i] = -rho * U[i];
                for (int m = 0; m < num_ir; ++m) proj_psd(S.data() + block_off[m], irreps[m].dim);
                S[0] += sqrt((double)N); // trivial irrep is at index 0!
                // Wait: verify Q[0, tau] == 1/sqrt(N) for all tau (trivial irrep!)
                // Compute f = Q^T S
                vector<double> f(N);
                cblas_dgemv(CblasRowMajor, CblasTrans, N, N, 1.0, Q.data(), N, S.data(), 1, 0.0, f.data(), 1);
                // Symmetrize f (doesn't hurt PSD because S is symmetric and Q is invariant; wait - check exact!)
                // Wait: f_hat(mu) = sqrt(N/d_mu) * S_mu >= 0!
                // Check exact sum_tau f(tau) = sqrt(N) * S[0]!
                double sum_f = 0.0;
                for (int tau = 0; tau < N; ++tau) sum_f += f[tau];
                // Max violation on non-edges (d_U >= d_min)
                double max_viol = 0.0;
                for (int tau = 1; tau < N; ++tau) {
                    if (dists[tau] >= d_min && f[tau] > max_viol) max_viol = f[tau];
                }
                // Apply exact dual repair: subtract max_viol from all tau != 0
                // New f_hat(mu != 0) = old + max_viol * I >= 0!
                // New sum_f = sum_f - max_viol * (N - 1)
                double eff_sum = sum_f - max_viol * (double)(N - 1);
                if (eff_sum > 1e-12) {
                    double rig_ub = (double)N * f[0] / eff_sum;
                    if (rig_ub < best_rigorous_ub) best_rigorous_ub = rig_ub;
                }
            }
        }
        auto te = chrono::steady_clock::now();
        cout << "  [" << (nonneg_primal ? "Schrijver th'" : "Lovasz th   ")
             << "] (n=" << n << ", d=" << d_min << "): primal=" << fixed << setprecision(4) << last_primal
             << " | RIGOROUS UB <= " << best_rigorous_ub
             << " (floor=" << (long long)floor(best_rigorous_ub + 1e-9) << ")"
             << " [" << setprecision(2) << chrono::duration<double>(te - ts).count() << "s]\n" << flush;
    }
}

int main() {
    solve_schrijver_sn(5, {3, 4}, true, 1200, 1.0);
    solve_schrijver_sn(6, {3, 4}, true, 1200, 1.0);
    solve_schrijver_sn(7, {3, 4, 5}, true, 1200, 2.0);
    return 0;
}
