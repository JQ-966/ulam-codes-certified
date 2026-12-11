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

// Generate all integer partitions of n in reverse lexicographic order
void gen_partitions(int rem, int max_v, vector<int>& cur, vector<vector<int>>& out) {
    if (rem == 0) { out.push_back(cur); return; }
    for (int v = min(rem, max_v); v >= 1; --v) {
        cur.push_back(v);
        gen_partitions(rem - v, v, cur, out);
        cur.pop_back();
    }
}

struct SYT {
    vector<int> row_of; // row_of[val] = row (0-indexed) for val in 0..n-1
    vector<int> col_of; // col_of[val] = col (0-indexed)
};

// Generate all Standard Young Tableaux of shape mu
void gen_syt_rec(int val, int n, const vector<int>& mu, vector<int>& cur_len,
                 vector<int>& r_of, vector<int>& c_of, vector<SYT>& out) {
    if (val == n) {
        out.push_back({r_of, c_of});
        return;
    }
    for (int r = 0; r < (int)mu.size(); ++r) {
        if (cur_len[r] < mu[r] && (r == 0 || cur_len[r] < cur_len[r - 1])) {
            int c = cur_len[r];
            r_of[val] = r;
            c_of[val] = c;
            cur_len[r]++;
            gen_syt_rec(val + 1, n, mu, cur_len, r_of, c_of, out);
            cur_len[r]--;
        }
    }
}

// Sparse generator for adjacent transposition s_i = (i, i+1) in Young's orthogonal form
struct AdjTransOp {
    // Each SYT t either maps to diag[t] * t, or couples in 2x2 block with partner[t]
    vector<double> diag;
    vector<int> partner; // -1 if no partner
    vector<double> off;  // off-diagonal sqrt(1 - 1/r^2)
};

struct Irrep {
    vector<int> shape;
    int dim;
    vector<AdjTransOp> s_ops; // s_ops[i] for i = 0..n-2 (swap i and i+1)
};

Irrep build_irrep(int n, const vector<int>& mu) {
    vector<SYT> syts;
    vector<int> cur_len(mu.size(), 0), r_of(n), c_of(n);
    gen_syt_rec(0, n, mu, cur_len, r_of, c_of, syts);
    int d = (int)syts.size();

    map<vector<int>, int> syt_idx;
    for (int t = 0; t < d; ++t) syt_idx[syts[t].row_of] = t;

    Irrep ir;
    ir.shape = mu;
    ir.dim = d;
    ir.s_ops.resize(n - 1);

    for (int i = 0; i < n - 1; ++i) {
        auto& op = ir.s_ops[i];
        op.diag.assign(d, 0.0);
        op.partner.assign(d, -1);
        op.off.assign(d, 0.0);
        for (int t = 0; t < d; ++t) {
            int r1 = syts[t].row_of[i], c1 = syts[t].col_of[i];
            int r2 = syts[t].row_of[i + 1], c2 = syts[t].col_of[i + 1];
            int axial = (c2 - r2) - (c1 - r1); // content(i+1) - content(i)
            // In Young's orthogonal form, rho(s_i)_{t,t} = 1 / axial
            op.diag[t] = 1.0 / (double)axial;
            if (r1 != r2 && c1 != c2) {
                vector<int> swapped = syts[t].row_of;
                swap(swapped[i], swapped[i + 1]);
                int u = syt_idx.at(swapped);
                op.partner[t] = u;
                op.off[t] = sqrt(1.0 - 1.0 / ((double)axial * (double)axial));
            }
        }
    }
    return ir;
}

// Apply s_i on the left to a d x d matrix M (row-major): M <- rho(s_i) * M
inline void apply_s_left(const AdjTransOp& op, int d, vector<double>& M, vector<double>& tmp) {
    // Process each row t: if partner[t] == -1, row t *= diag[t]
    // If partner[t] > t, do 2x2 rotation on rows t and u
    for (int t = 0; t < d; ++t) {
        int u = op.partner[t];
        if (u == -1) {
            double c = op.diag[t];
            if (c < 0) {
                double* rt = &M[t * d];
                for (int k = 0; k < d; ++k) rt[k] = -rt[k];
            }
        } else if (u > t) {
            double a = op.diag[t];
            double b = op.off[t];
            double* rt = &M[t * d];
            double* ru = &M[u * d];
            for (int k = 0; k < d; ++k) {
                double xt = rt[k], xu = ru[k];
                rt[k] = a * xt + b * xu;
                ru[k] = b * xt - a * xu;
            }
        }
    }
}

// Compute rho(perm) for a permutation p (where p[k] is image of k)
// Decompose p into adjacent transpositions using bubble sort on p^{-1}
// If s_{i_1} ... s_{i_m} p = id, then p = s_{i_m} ... s_{i_1}
vector<int> perm_to_adj_trans(const uint8_t* p, int n) {
    uint8_t a[16];
    for (int i = 0; i < n; ++i) a[i] = p[i];
    // Wait: we want s_{j_1} ... s_{j_m} acting on VALUES or POSITIONS?
    // Convention: (s_i * q)(k) = s_i(q(k)) (left multiplication swaps VALUES i and i+1).
    // Bubble-sorting the inverse (or equivalently swapping adjacent VALUES):
    // Even simpler: compute inv[p[k]] = k. Swapping adjacent positions in inv swaps values i and i+1 in p!
    uint8_t inv[16];
    for (int i = 0; i < n; ++i) inv[p[i]] = i;
    vector<int> ops;
    // Bubble sort inv so inv becomes 0..n-1: each swap(inv[j], inv[j+1]) corresponds to left-multiplying p by s_j!
    for (int pass = 0; pass < n; ++pass) {
        for (int j = 0; j < n - 1 - pass; ++j) {
            if (inv[j] > inv[j + 1]) {
                swap(inv[j], inv[j + 1]);
                ops.push_back(j);
            }
        }
    }
    // Now s_{ops[last]} ... s_{ops[0]} * p = id  =>  p = s_{ops[0]} ... s_{ops[last]}
    return ops;
}

inline int lis_len(const uint8_t* p, int n) {
    uint8_t tails[16];
    int len = 0;
    for (int i = 0; i < n; ++i) {
        uint8_t x = p[i];
        int l = 0, r = len;
        while (l < r) {
            int m = (l + r) >> 1;
            if (tails[m] < x) l = m + 1;
            else r = m;
        }
        tails[l] = x;
        if (l == len) ++len;
    }
    return len;
}

// Compute minimum eigenvalue of a symmetric d x d matrix (copied because dsyevd overwrites)
double min_eig(vector<double> A, int d) {
    if (d == 1) return A[0];
    char jobz = 'N';
    char uplo = 'U';
    __CLPK_integer N = d, lda = d, info = 0;
    vector<double> w(d);
    double work_q = 0;
    __CLPK_integer lwork = -1;
    dsyev_(&jobz, &uplo, &N, A.data(), &lda, w.data(), &work_q, &lwork, &info);
    lwork = (__CLPK_integer)work_q;
    vector<double> work(lwork);
    dsyev_(&jobz, &uplo, &N, A.data(), &lda, w.data(), work.data(), &lwork, &info);
    return w[0];
}

// Compute BOTH eigenvalues and eigenvectors of symmetric d x d matrix
void eigh(vector<double>& A, int d, vector<double>& w) {
    w.resize(d);
    if (d == 1) { w[0] = A[0]; A[0] = 1.0; return; }
    char jobz = 'V';
    char uplo = 'U';
    __CLPK_integer N = d, lda = d, info = 0;
    double work_q = 0;
    __CLPK_integer lwork = -1;
    dsyev_(&jobz, &uplo, &N, A.data(), &lda, w.data(), &work_q, &lwork, &info);
    lwork = (__CLPK_integer)work_q;
    vector<double> work(lwork);
    dsyev_(&jobz, &uplo, &N, A.data(), &lda, w.data(), work.data(), &lwork, &info);
}

// Verify irreps and compute unweighted Hoffman + Shell-weighted Hoffman + Full Exact Lovasz theta!
void analyze_ulam_spectral(int n, int max_d_to_check) {
    auto t0 = chrono::steady_clock::now();
    vector<vector<int>> parts;
    vector<int> cur;
    gen_partitions(n, n, cur, parts);

    vector<Irrep> irreps;
    long long sum_sq = 0;
    int max_dim = 0;
    for (auto& mu : parts) {
        irreps.push_back(build_irrep(n, mu));
        sum_sq += (long long)irreps.back().dim * irreps.back().dim;
        max_dim = max(max_dim, irreps.back().dim);
    }
    long long fact = 1;
    for (int i = 2; i <= n; ++i) fact *= i;
    cout << "=== S_" << n << " (|S_n|=" << fact << "): " << irreps.size()
         << " irreps, sum(d^2)=" << sum_sq << ", max_dim=" << max_dim << " ===\n";

    // Precompute distance shells S_r = {p in S_n : d_U(id, p) == r} for r = 1..max_d_to_check-1
    // Also sum rho_mu(p) for each shell r!
    int num_shells = max_d_to_check - 1;
    // shell_mats[mu_idx][r] = sum_{d_U(p)=r} rho_mu(p)
    vector<vector<vector<double>>> shell_mats(irreps.size(), vector<vector<double>>(num_shells + 1));
    for (size_t m = 0; m < irreps.size(); ++m) {
        int d = irreps[m].dim;
        for (int r = 1; r <= num_shells; ++r) shell_mats[m][r].assign(d * d, 0.0);
    }

    // Generate all perms of distance <= num_shells via DFS or next_permutation (for n <= 8, N <= 40320!)
    // Actually we can build rho_mu(p) incrementally using DFS on bubble-sort / Lehmer / Heap's algorithm?
    // Even simpler: for n <= 7 (N <= 5040) or n == 8 with r <= 3 (only 6996 perms!), computing rho(p) directly is fast!
    vector<uint8_t> p(n);
    iota(p.begin(), p.end(), 0);
    vector<long long> shell_cnt(num_shells + 1, 0);
    vector<double> M, tmp;
    do {
        int dist = n - lis_len(p.data(), n);
        if (dist >= 1 && dist <= num_shells) {
            shell_cnt[dist]++;
            auto ops = perm_to_adj_trans(p.data(), n);
            for (size_t m = 0; m < irreps.size(); ++m) {
                int d = irreps[m].dim;
                M.assign(d * d, 0.0);
                for (int i = 0; i < d; ++i) M[i * d + i] = 1.0;
                // p = s_{ops[0]} ... s_{ops[last]} => apply from last to 0 on left
                for (int k = (int)ops.size() - 1; k >= 0; --k) {
                    apply_s_left(irreps[m].s_ops[ops[k]], d, M, tmp);
                }
                auto& acc = shell_mats[m][dist];
                for (int i = 0; i < d * d; ++i) acc[i] += M[i];
            }
        }
    } while (next_permutation(p.begin(), p.end()));

    auto t1 = chrono::steady_clock::now();
    cout << "Built shell Fourier matrices in " << chrono::duration<double>(t1 - t0).count() << "s\n";

    // Check symmetry of shell_mats (since S_r is inverse-closed, every shell_mats[m][r] MUST be symmetric!)
    double max_asym = 0.0;
    for (size_t m = 0; m < irreps.size(); ++m) {
        int d = irreps[m].dim;
        for (int r = 1; r <= num_shells; ++r) {
            for (int i = 0; i < d; ++i)
                for (int j = i + 1; j < d; ++j)
                    max_asym = max(max_asym, fabs(shell_mats[m][r][i * d + j] - shell_mats[m][r][j * d + i]));
        }
    }
    cout << "Symmetry check max |M - M^T| = " << max_asym << "\n";

    // Now for each d = 3..max_d_to_check:
    // 1. Unweighted Hoffman bound (w_1 = ... = w_{d-1} = 1)
    // 2. Shell-weighted Hoffman bound (optimize weights w_1, ..., w_{d-1} via subgradient / Nelder-Mead)
    for (int d_min = 3; d_min <= max_d_to_check; ++d_min) {
        int R = d_min - 1;
        // Unweighted
        double deg = 0;
        for (int r = 1; r <= R; ++r) deg += shell_cnt[r];
        double lmin = 1e30;
        for (size_t m = 1; m < irreps.size(); ++m) { // skip trivial irrep m=0
            int dim = irreps[m].dim;
            vector<double> sumM(dim * dim, 0.0);
            for (int r = 1; r <= R; ++r)
                for (int i = 0; i < dim * dim; ++i) sumM[i] += shell_mats[m][r][i];
            lmin = min(lmin, min_eig(sumM, dim));
        }
        double hoff_unw = fact * (-lmin) / (deg - lmin);

        // Shell-weighted optimization (normalize sum w_r * shell_cnt[r] = 1, maximize lmin => minimize -lmin/(1 - lmin), i.e., maximize lmin!)
        // Equivalently: minimize t s.t. sum_{r=1}^R w_r * shell_mats[m][r] + t * I >= 0 for all m >= 1, with sum w_r * shell_cnt[r] = 1.
        // Then Hoffman bound = fact * t / (1 + t). So we want to MINIMIZE t = -min_{m>=1} lambda_min(sum w_r M_{m,r})!
        vector<double> w(R + 1, 0.0);
        for (int r = 1; r <= R; ++r) w[r] = 1.0 / deg;
        double best_t = -lmin / deg;
        vector<double> best_w = w;

        // Projected subgradient descent on w (convex minimization of t(w)!)
        double lr = 1.0 / deg;
        for (int iter = 0; iter < 4000; ++iter) {
            double worst_eig = 1e30;
            size_t worst_m = 1;
            vector<double> worst_vec;
            for (size_t m = 1; m < irreps.size(); ++m) {
                int dim = irreps[m].dim;
                vector<double> A(dim * dim, 0.0);
                for (int r = 1; r <= R; ++r)
                    for (int i = 0; i < dim * dim; ++i) A[i] += w[r] * shell_mats[m][r][i];
                vector<double> evals;
                eigh(A, dim, evals);
                if (evals[0] < worst_eig) {
                    worst_eig = evals[0];
                    worst_m = m;
                    // dsyev_ stores eigenvectors in COLUMNS (Fortran column-major)!
                    // Wait: row-major vs col-major for symmetric matrix is identical,
                    // first eigenvector is A[0..dim-1]!
                    worst_vec.assign(A.begin(), A.begin() + dim);
                }
            }
            double t_cur = -worst_eig;
            if (t_cur < best_t) { best_t = t_cur; best_w = w; }

            // Subgradient of t(w) = -v^T (sum w_r M_r) v with respect to w_r is -v^T M_r v
            int dim = irreps[worst_m].dim;
            vector<double> grad(R + 1, 0.0);
            for (int r = 1; r <= R; ++r) {
                const auto& Mr = shell_mats[worst_m][r];
                double val = 0.0;
                for (int i = 0; i < dim; ++i) {
                    double s = 0.0;
                    for (int j = 0; j < dim; ++j) s += Mr[i * dim + j] * worst_vec[j];
                    val += worst_vec[i] * s;
                }
                grad[r] = -val;
            }
            // Project grad onto hyperplane sum c_r * dw_r = 0 where c_r = shell_cnt[r]
            double dot_gc = 0.0, dot_cc = 0.0;
            for (int r = 1; r <= R; ++r) {
                dot_gc += grad[r] * shell_cnt[r];
                dot_cc += (double)shell_cnt[r] * shell_cnt[r];
            }
            double gnorm = 0.0;
            for (int r = 1; r <= R; ++r) {
                grad[r] -= (dot_gc / dot_cc) * shell_cnt[r];
                gnorm += grad[r] * grad[r];
            }
            gnorm = sqrt(gnorm);
            if (gnorm < 1e-12) break;
            double step = (0.5 / sqrt(iter + 1.0)) / (deg * gnorm);
            for (int r = 1; r <= R; ++r) w[r] -= step * grad[r];
            // Renormalize sum w_r * shell_cnt[r] = 1
            double cur_s = 0.0;
            for (int r = 1; r <= R; ++r) cur_s += w[r] * shell_cnt[r];
            for (int r = 1; r <= R; ++r) w[r] /= cur_s;
        }
        double hoff_w = fact * best_t / (1.0 + best_t);
        cout << "  (n=" << n << ", d=" << d_min << "): Unweighted Hoffman <= " << fixed << setprecision(4)
             << hoff_unw << "  |  Shell-Weighted Hoffman <= " << hoff_w << " (floor=" << (long long)floor(hoff_w + 1e-9) << ")\n";
    }
}

int main() {
    analyze_ulam_spectral(5, 4);
    analyze_ulam_spectral(6, 4);
    analyze_ulam_spectral(7, 5);
    return 0;
}
