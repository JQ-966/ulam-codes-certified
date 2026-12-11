#pragma STDC FP_CONTRACT OFF
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <vector>

using namespace std;

// ============================================================================
// 100% Portable, Zero-Dependency Verifier for:
//   (1) Exhaustive all-pairs check of code_10_3_PGL2_9.txt (66,349,440 pairs)
//   (2) Rigorous IEEE-754 Outward-Rounded Interval-Arithmetic + Depth-<=28
//       Branching Tree + Interval Cholesky (Alefeld-Mayer / Rump) certification
//       of S_8 Fourier-Clique dual certificates (ZERO LAPACK, ZERO heuristics!)
// Compile: g++/clang++ -O2 -std=c++17 -fno-fast-math -ffp-contract=off -pthread
// ============================================================================

inline double down1(double x) {
    return std::nextafter(x, -std::numeric_limits<double>::infinity());
}
inline double up1(double x) {
    return std::nextafter(x, std::numeric_limits<double>::infinity());
}

struct Ival {
    double lo, hi;
    Ival() : lo(0.0), hi(0.0) {}
    explicit Ival(double x) : lo(x), hi(x) {}
    Ival(double l, double h) : lo(l), hi(h) {}
};

inline Ival operator+(const Ival& a, const Ival& b) {
    return Ival(down1(a.lo + b.lo), up1(a.hi + b.hi));
}
inline Ival operator-(const Ival& a, const Ival& b) {
    return Ival(down1(a.lo - b.hi), up1(a.hi - b.lo));
}
inline Ival operator-(const Ival& a) {
    return Ival(-a.hi, -a.lo);
}
inline Ival operator*(const Ival& a, const Ival& b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    return Ival(down1(min(min(p1, p2), min(p3, p4))), up1(max(max(p1, p2), max(p3, p4))));
}
inline Ival mul_exact_scalar(const Ival& a, double s) {
    if (s == 0.0) return Ival(0.0);
    if (s > 0.0) return Ival(down1(a.lo * s), up1(a.hi * s));
    return Ival(down1(a.hi * s), up1(a.lo * s));
}
inline Ival sqr_iv(const Ival& a) {
    if (a.lo <= 0.0 && a.hi >= 0.0) {
        double m = max(-a.lo, a.hi);
        return Ival(0.0, up1(m * m));
    }
    double p1 = a.lo * a.lo, p2 = a.hi * a.hi;
    return Ival(max(0.0, down1(min(p1, p2))), up1(max(p1, p2)));
}
inline Ival operator/(const Ival& a, const Ival& b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        cerr << "FATAL: interval division spanning zero!\n";
        exit(1);
    }
    double q1 = a.lo / b.lo, q2 = a.lo / b.hi, q3 = a.hi / b.lo, q4 = a.hi / b.hi;
    return Ival(down1(min(min(q1, q2), min(q3, q4))), up1(max(max(q1, q2), max(q3, q4))));
}
inline Ival isqrt(const Ival& a) {
    if (a.lo < 0.0) {
        cerr << "FATAL: interval sqrt of negative value!\n";
        exit(1);
    }
    double l = (a.lo == 0.0) ? 0.0 : max(0.0, down1(std::sqrt(a.lo)));
    double h = (a.hi == 0.0) ? 0.0 : up1(std::sqrt(a.hi));
    return Ival(l, h);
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

string resolve_data_dir(const char* argv0) {
    vector<string> candidates = {"./data", "../data"};
    if (argv0) {
        string s(argv0);
        size_t pos = s.find_last_of("/\\");
        if (pos != string::npos) candidates.insert(candidates.begin(), s.substr(0, pos) + "/../data");
    }
    for (const auto& dir : candidates) {
        ifstream test(dir + "/cert_8_6.txt");
        if (test.good()) return dir;
    }
    cerr << "FATAL: Cannot locate data/ directory (run from repo root or verify/)\n";
    exit(1);
}

// 1. Exhaustive all-pairs verification of code_10_3_PGL2_9.txt (with strict permutation + uniqueness validation!)
void verify_code_10_3(const string& data_dir) {
    auto t0 = chrono::steady_clock::now();
    string path = data_dir + "/code_10_3_PGL2_9.txt";
    ifstream fin(path);
    if (!fin) { cerr << "FATAL: cannot open " << path << "\n"; exit(1); }
    vector<array<uint8_t, 10>> rows, invs;
    set<array<uint8_t, 10>> seen_rows;
    while (true) {
        array<uint8_t, 10> p{};
        int x0;
        if (!(fin >> x0)) break;
        bool seen_sym[10] = {false};
        for (int k = 0; k < 10; ++k) {
            int x = (k == 0) ? x0 : -1;
            if (k > 0 && !(fin >> x)) { cerr << "FATAL: truncated row in code_10_3\n"; exit(1); }
            if (x < 0 || x >= 10 || seen_sym[x]) { cerr << "FATAL: invalid permutation in code_10_3\n"; exit(1); }
            seen_sym[x] = true;
            p[k] = (uint8_t)x;
        }
        if (!seen_rows.insert(p).second) { cerr << "FATAL: duplicate codeword in code_10_3\n"; exit(1); }
        array<uint8_t, 10> inv{};
        for (int k = 0; k < 10; ++k) inv[p[k]] = (uint8_t)k;
        rows.push_back(p);
        invs.push_back(inv);
    }
    int M = (int)rows.size();
    if (M != 11520) { cerr << "FATAL: unexpected size M=" << M << "\n"; exit(1); }
    atomic<int> min_d{10};
    atomic<long long> bad_cnt{0};
    atomic<int> next_i{0};
    unsigned nthreads = max(1u, min(8u, thread::hardware_concurrency()));
    vector<thread> ths;
    for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back([&]() {
        int local_min = 10; long long local_bad = 0;
        while (true) {
            int i = next_i.fetch_add(1); if (i >= M) break;
            const uint8_t* inv_i = invs[i].data();
            for (int j = i + 1; j < M; ++j) {
                int dd = 10 - lcs_perm(inv_i, rows[j].data(), 10);
                if (dd < local_min) local_min = dd;
                if (dd < 3) local_bad++;
            }
        }
        int cur = min_d.load(); while (local_min < cur && !min_d.compare_exchange_weak(cur, local_min));
        bad_cnt.fetch_add(local_bad);
    });
    for (auto& th : ths) th.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    long long pairs = (long long)M * (M - 1) / 2;
    cout << "[PASS-ALL-PAIRS] code_10_3_PGL2_9.txt: M=" << M << ", pairs=" << pairs
         << ", exact_min_d=" << min_d.load() << ", bad=" << bad_cnt.load()
         << " [" << fixed << setprecision(2) << dt << "s]\n" << flush;
    if (bad_cnt.load() != 0 || min_d.load() < 3) exit(1);
}

// 2. Young's orthogonal irreps in rigorous interval arithmetic + depth-<=28 branching tree + Interval Cholesky
void gen_partitions(int rem, int max_v, vector<int>& cur, vector<vector<int>>& out) {
    if (rem == 0) { out.push_back(cur); return; }
    for (int v = min(rem, max_v); v >= 1; --v) {
        cur.push_back(v); gen_partitions(rem - v, v, cur, out); cur.pop_back();
    }
}
struct SYT { vector<int> r, c; };
void gen_syt(int val, int n, const vector<int>& mu, vector<int>& cl, vector<int>& ro, vector<int>& co, vector<SYT>& out) {
    if (val == n) { out.push_back({ro, co}); return; }
    for (int r = 0; r < (int)mu.size(); ++r)
        if (cl[r] < mu[r] && (r == 0 || cl[r] < cl[r - 1])) {
            ro[val] = r; co[val] = cl[r]; cl[r]++;
            gen_syt(val + 1, n, mu, cl, ro, co, out);
            cl[r]--;
        }
}

struct IvPair { int t, u; Ival a, b; }; // 2x2 symmetric orthogonal block [[a, b], [b, -a]]
struct IvOp {
    vector<int> neg_singles; // diagonal -1 entries
    vector<IvPair> pairs;    // pairs with t < u
};
struct IvIr { vector<int> mu; int d; vector<IvOp> s_ops; };

IvIr build_iv_ir(int n, const vector<int>& mu) {
    vector<SYT> syts; vector<int> cl(mu.size(), 0), ro(n), co(n);
    gen_syt(0, n, mu, cl, ro, co, syts);
    int d = (int)syts.size();
    map<vector<int>, int> idx;
    for (int t = 0; t < d; ++t) idx[syts[t].r] = t;
    IvIr ir{mu, d, vector<IvOp>(n - 1)};
    for (int i = 0; i < n - 1; ++i) {
        auto& op = ir.s_ops[i];
        for (int t = 0; t < d; ++t) {
            int r1 = syts[t].r[i], c1 = syts[t].c[i], r2 = syts[t].r[i + 1], c2 = syts[t].c[i + 1];
            int ax = (c2 - r2) - (c1 - r1);
            if (r1 == r2 || c1 == c2) {
                if (ax == -1) op.neg_singles.push_back(t);
                else if (ax != 1) { cerr << "FATAL: unexpected single axial " << ax << "\n"; exit(1); }
            } else {
                vector<int> sw = syts[t].r; swap(sw[i], sw[i + 1]);
                int u = idx.at(sw);
                if (t < u) {
                    Ival a = Ival(1.0) / Ival((double)ax);
                    Ival b = isqrt(Ival((double)(ax * ax - 1)) / Ival((double)(ax * ax)));
                    op.pairs.push_back({t, u, a, b});
                }
            }
        }
    }
    return ir;
}

inline void apply_right_iv(const IvOp& op, int d, Ival* M) {
    for (int t : op.neg_singles) {
        for (int r = 0; r < d; ++r) M[r * d + t] = -M[r * d + t];
    }
    for (const auto& pr : op.pairs) {
        int t = pr.t, u = pr.u;
        const Ival& a = pr.a;
        const Ival& b = pr.b;
        for (int r = 0; r < d; ++r) {
            Ival xt = M[r * d + t], xu = M[r * d + u];
            M[r * d + t] = a * xt + b * xu;
            M[r * d + u] = b * xt - a * xu;
        }
    }
}

// Rigorous Rump-Gershgorin Verified Cholesky (Rump 2006):
// Returns true ONLY IF every symmetric real matrix M in [A] + delta*I is STRICTLY POSITIVE DEFINITE!
// Proof: For ANY real lower-triangular matrix L, L*L^T >= 0. Writing M + delta*I = L*L^T + R where
// R = (M + delta*I) - L*L^T lies in the rigorous interval enclosure [R], if every row i satisfies
// [R]_{ii}.lo > sum_{j != i} max(|[R]_{ij}.lo|, |[R]_{ij}.hi|), then R is strictly diagonally dominant
// with positive diagonal, hence R > 0 by Gershgorin's Circle Theorem, hence M + delta*I > 0!
// ZERO trust in the floating-point Cholesky computation of L; ZERO interval wrapping effect!
bool rump_verified_pd(int d, const vector<Ival>& A, double delta) {
    // Try cushions leaving ~alpha*I inside R = (A + delta*I) - L*L^T (works for delta == 0 too!)
    vector<double> alphas;
    if (delta > 0.0) {
        alphas = {0.5 * delta, 0.1 * delta, 1e-5, 1e-6};
    } else {
        alphas = {1e-5, 1e-6, 1e-7, 1e-4};
    }
    for (double alpha : alphas) {
        double shift = delta - alpha;
        // 1. Untrusted approximate point Cholesky of mid(A) + shift*I
        vector<double> L(d * d, 0.0);
        bool chol_ok = true;
        for (int j = 0; j < d; ++j) {
            double s = 0.5 * (A[j * d + j].lo + A[j * d + j].hi) + shift;
            for (int k = 0; k < j; ++k) s -= L[j * d + k] * L[j * d + k];
            if (!(s > 0.0)) { chol_ok = false; break; }
            double ljj = std::sqrt(s);
            L[j * d + j] = ljj;
            for (int i = j + 1; i < d; ++i) {
                double t = 0.5 * (A[i * d + j].lo + A[i * d + j].hi);
                for (int k = 0; k < j; ++k) t -= L[i * d + k] * L[j * d + k];
                L[i * d + j] = t / ljj;
            }
        }
        if (!chol_ok) continue;

        // 2. Rigorously enclose R = (A + delta*I) - L*L^T and check strict diagonal dominance (Gershgorin!)
        bool gersh_ok = true;
        for (int i = 0; i < d && gersh_ok; ++i) {
            // Diagonal entry R[i, i] = A[i, i] + delta - sum_{k <= i} L[i, k]^2
            Ival rii = A[i * d + i] + Ival(delta);
            for (int k = 0; k <= i; ++k) {
                Ival lik(L[i * d + k]);
                rii = rii - (lik * lik);
            }
            if (!(rii.lo > 0.0)) { gersh_ok = false; break; }

            // Rigorous upper bound on off-diagonal row sum sum_{j != i} |R[i, j]|
            double off_sum_hi = 0.0;
            for (int j = 0; j < d; ++j) {
                if (j == i) continue;
                int lim = min(i, j);
                Ival rij = A[i * d + j];
                for (int k = 0; k <= lim; ++k) {
                    rij = rij - (Ival(L[i * d + k]) * Ival(L[j * d + k]));
                }
                double mag = max(std::fabs(rij.lo), std::fabs(rij.hi));
                off_sum_hi = up1(off_sum_hi + mag);
            }
            if (!(rii.lo > off_sum_hi)) { gersh_ok = false; break; }
        }
        if (gersh_ok) return true;
    }
    return false;
}

// Compute rigorous interval enclosure of f_hat(mu) via depth-<=28 branching tree (ZERO 40320-step drift!)
void compute_fhat_branching(const IvIr& ir, const vector<double>& f,
                            const vector<int>& perm_to_idx,
                            vector<Ival>& acc_sym, double& max_rad_out) {
    int d = ir.d;
    vector<Ival> acc(d * d, Ival(0.0));
    // Pre-allocate recursion stack of depth 8 matrices (only ~1MB for d=90!)
    vector<vector<Ival>> stack_M(9, vector<Ival>(d * d, Ival(0.0)));
    for (int i = 0; i < d; ++i) stack_M[1][i * d + i] = Ival(1.0);

    array<uint8_t, 8> p0 = {0, 1, 2, 3, 4, 5, 6, 7};
    int visited = 0;

    // Lehmer-code lookup for fast permutation index: convert p to factorial rank in O(8)
    auto fact_rank = [](const array<uint8_t, 8>& p) -> int {
        static const int fact[8] = {5040, 720, 120, 24, 6, 2, 1, 1};
        int rank = 0;
        for (int i = 0; i < 8; ++i) {
            int cnt = 0;
            for (int j = i + 1; j < 8; ++j) if (p[j] < p[i]) ++cnt;
            rank += cnt * fact[i];
        }
        return rank;
    };

    auto dfs = [&](auto&& self, int m, array<uint8_t, 8> p) -> void {
        if (m == 9) {
            int tau = perm_to_idx[fact_rank(p)];
            double wt = f[tau];
            if (wt != 0.0) {
                const Ival* M = stack_M[8].data();
                for (int k = 0; k < d * d; ++k) {
                    acc[k] = acc[k] + mul_exact_scalar(M[k], wt);
                }
            }
            ++visited;
            return;
        }
        // Copy stack_M[m-1] -> stack_M[m]
        stack_M[m] = stack_M[m - 1];
        self(self, m + 1, p);
        for (int sw = m - 2; sw >= 0; --sw) {
            swap(p[sw], p[sw + 1]);
            apply_right_iv(ir.s_ops[sw], d, stack_M[m].data());
            self(self, m + 1, p);
        }
    };

    dfs(dfs, 2, p0);
    if (visited != 40320) { cerr << "FATAL: branching tree visited " << visited << " != 40320\n"; exit(1); }

    // Symmetrize by exact intersection: since true f_hat(mu) IS symmetric (f(tau)=f(tau^-1)),
    // exact entry M_ij = M_ji must lie in acc[i,j] AND in acc[j,i] -> intersect both!
    acc_sym.resize(d * d);
    double max_rad = 0.0;
    for (int i = 0; i < d; ++i) {
        acc_sym[i * d + i] = acc[i * d + i];
        max_rad = max(max_rad, 0.5 * (acc[i * d + i].hi - acc[i * d + i].lo));
        for (int j = i + 1; j < d; ++j) {
            double lo = max(acc[i * d + j].lo, acc[j * d + i].lo);
            double hi = min(acc[i * d + j].hi, acc[j * d + i].hi);
            if (lo > hi) {
                cerr << "FATAL: disjoint symmetry intervals in irrep d=" << d << " (" << lo << " > " << hi << ")\n";
                exit(1);
            }
            acc_sym[i * d + j] = acc_sym[j * d + i] = Ival(lo, hi);
            max_rad = max(max_rad, 0.5 * (hi - lo));
        }
    }
    max_rad_out = max_rad;
}

void verify_s8_cert(const string& cert_path) {
    auto t0 = chrono::steady_clock::now();
    ifstream fin(cert_path);
    if (!fin) { cerr << "FATAL: cannot open " << cert_path << "\n"; exit(1); }
    int n, d_min, N, e_idx; double rep_ub, rep_viol;
    fin >> n >> d_min >> N >> e_idx >> rep_ub >> rep_viol;
    if (n != 8 || N != 40320) { cerr << "FATAL: expected S_8 cert\n"; exit(1); }
    int num_cuts; fin >> num_cuts;
    struct Cut { double c, alpha; vector<int> mem; };
    vector<Cut> cuts(num_cuts);
    for (int i = 0; i < num_cuts; ++i) {
        int sz; fin >> cuts[i].c >> cuts[i].alpha >> sz;
        if (cuts[i].c < 0.0 || sz < 0) { cerr << "FATAL: invalid cut header\n"; exit(1); }
        cuts[i].mem.resize(sz);
        for (int k = 0; k < sz; ++k) {
            if (!(fin >> cuts[i].mem[k])) { cerr << "FATAL: truncated cut\n"; exit(1); }
        }
    }
    vector<double> f_raw(N);
    for (int i = 0; i < N; ++i) {
        if (!(fin >> f_raw[i])) { cerr << "FATAL: truncated f vector\n"; exit(1); }
    }

    // Reconstruct exact S_8 indexing (j*5040 + pi_idx where j = p[7])
    vector<array<uint8_t, 7>> perms7(5040);
    map<array<uint8_t, 7>, int> p7_map;
    {
        array<uint8_t, 7> p = {0, 1, 2, 3, 4, 5, 6}; int idx = 0;
        do { perms7[idx] = p; p7_map[p] = idx++; } while (next_permutation(p.begin(), p.end()));
    }
    vector<array<uint8_t, 8>> perms8(N), invs8(N);
    vector<int> dists8(N), inv8(N), rcr8(N), perm_to_idx(N, -1);
    auto p8_idx = [&](const array<uint8_t, 8>& p) {
        int j = p[7]; array<uint8_t, 7> pi;
        for (int k = 0; k < 7; ++k) pi[k] = (p[k] > j) ? (uint8_t)(p[k] - 1) : p[k];
        return j * 5040 + p7_map.at(pi);
    };
    auto fact_rank = [](const array<uint8_t, 8>& p) -> int {
        static const int fact[8] = {5040, 720, 120, 24, 6, 2, 1, 1};
        int rank = 0;
        for (int i = 0; i < 8; ++i) {
            int cnt = 0;
            for (int j = i + 1; j < 8; ++j) if (p[j] < p[i]) ++cnt;
            rank += cnt * fact[i];
        }
        return rank;
    };
    for (int j = 0; j < 8; ++j) {
        for (int pi_i = 0; pi_i < 5040; ++pi_i) {
            int idx = j * 5040 + pi_i; array<uint8_t, 8> p;
            for (int k = 0; k < 7; ++k) { uint8_t v = perms7[pi_i][k]; p[k] = (v >= j) ? (uint8_t)(v + 1) : v; }
            p[7] = (uint8_t)j;
            perms8[idx] = p;
            perm_to_idx[fact_rank(p)] = idx;
            for (int k = 0; k < 8; ++k) invs8[idx][p[k]] = (uint8_t)k;
            dists8[idx] = 8 - lis_len(p.data(), 8);
        }
    }
    // Verify identity index matches e_idx
    array<uint8_t, 8> id8 = {0, 1, 2, 3, 4, 5, 6, 7};
    if (p8_idx(id8) != e_idx) { cerr << "FATAL: e_idx mismatch\n"; exit(1); }
    for (int i = 0; i < N; ++i) {
        inv8[i] = p8_idx(invs8[i]);
        array<uint8_t, 8> rc; for (int k = 0; k < 8; ++k) rc[k] = (uint8_t)(7 - perms8[i][7 - k]);
        rcr8[i] = p8_idx(rc);
    }

    // Construct BIT-FOR-BIT EXACT 4-fold symmetric dyadic rational function f: S_8 -> Q
    vector<double> f(N, 0.0);
    for (int tau = 0; tau < N; ++tau) {
        int i1 = inv8[tau], i2 = rcr8[tau], i3 = inv8[i2];
        int canon = min(min(tau, i1), min(i2, i3));
        if (tau == canon) {
            double val = 0.25 * (f_raw[tau] + f_raw[i1] + f_raw[i2] + f_raw[i3]);
            f[tau] = f[i1] = f[i2] = f[i3] = val;
        }
    }
    for (int tau = 0; tau < N; ++tau) {
        if (f[tau] != f[inv8[tau]] || f[tau] != f[rcr8[tau]]) {
            cerr << "FATAL: f 4-fold symmetry failed!\n"; exit(1);
        }
    }

    // Strictly validate EVERY active cut (duplicates, bounds, non-edge, clique OR shortening bucket + alpha)
    vector<Ival> g(N, Ival(0.0));
    Ival cut_term(0.0);
    int max_lcs = 8 - d_min;
    vector<uint8_t> seen_cut(N, 0);
    for (const auto& cut : cuts) {
        if (cut.c == 0.0) continue;
        // Validate every member: in range, no duplicates, non-identity, non-edge!
        for (int u : cut.mem) {
            if (u < 0 || u >= N || u == e_idx || dists8[u] < d_min || seen_cut[u]) {
                cerr << "FATAL: invalid/duplicate/edge member " << u << " in cut!\n"; exit(1);
            }
            seen_cut[u] = 1;
        }
        for (int u : cut.mem) seen_cut[u] = 0;

        if (cut.mem.size() <= 100) {
            // Must be a verified clique with alpha >= 1!
            if (cut.alpha < 1.0) { cerr << "FATAL: clique alpha < 1\n"; exit(1); }
            for (size_t a = 0; a < cut.mem.size(); ++a) {
                int u = cut.mem[a];
                for (size_t b = a + 1; b < cut.mem.size(); ++b) {
                    int v = cut.mem[b];
                    int lcs = lcs_perm(invs8[u].data(), perms8[v].data(), 8);
                    if (lcs <= max_lcs) { cerr << "FATAL: INVALID CLIQUE CUT!\n"; exit(1); }
                }
            }
        } else {
            // Must be a verified first- or last-symbol shortening bucket (Theorem 4.1(b))!
            int f0 = perms8[cut.mem[0]][0], l7 = perms8[cut.mem[0]][7];
            bool all_f = true, all_l = true;
            for (int u : cut.mem) {
                if (perms8[u][0] != f0) all_f = false;
                if (perms8[u][7] != l7) all_l = false;
            }
            if (!(all_f || all_l)) { cerr << "FATAL: invalid large cut (not a shortening bucket)!\n"; exit(1); }
            if (d_min == 4) {
                double expected = ((all_f && f0 == 0) || (all_l && l7 == 7)) ? 11.0 : 12.0; // A_U(7,4)=12
                if (cut.alpha < expected) { cerr << "FATAL: shortening alpha too small!\n"; exit(1); }
            } else {
                cerr << "FATAL: unsupported shortening cut for d_min=" << d_min << "\n"; exit(1);
            }
        }
        cut_term = cut_term + Ival(cut.c) * Ival(cut.alpha);
        for (int u : cut.mem) g[u] = g[u] + Ival(cut.c);
    }

    // Rigorous upper bound on spatial violation delta_space >= max_{tau in N_{8,d}} (f(tau) - g_sym(tau))
    double delta_space = 0.0;
    for (int tau = 0; tau < N; ++tau) {
        if (tau != e_idx && dists8[tau] >= d_min) {
            int i1 = inv8[tau], i2 = rcr8[tau], i3 = inv8[i2];
            Ival g_sym = mul_exact_scalar(g[tau] + g[i1] + g[i2] + g[i3], 0.25);
            Ival viol = Ival(f[tau]) - g_sym;
            if (viol.hi > delta_space) delta_space = viol.hi;
        }
    }

    // Build ALL 22 irreps of S_8 and verify Peter-Weyl sum(d^2) = 40320
    vector<vector<int>> parts; vector<int> cur; gen_partitions(8, 8, cur, parts);
    vector<IvIr> irreps;
    long long dim_sq_sum = 0;
    for (auto& mu : parts) {
        irreps.push_back(build_iv_ir(8, mu));
        dim_sq_sum += (long long)irreps.back().d * irreps.back().d;
    }
    if (dim_sq_sum != N) { cerr << "FATAL: Peter-Weyl sum(d^2)=" << dim_sq_sum << " != 40320\n"; exit(1); }

    // Compute rigorous interval enclosures A_mu = [f_hat(mu)] for all 21 nontrivial irreps in parallel
    int num_ir = (int)irreps.size();
    vector<vector<Ival>> A_mats(num_ir);
    vector<double> max_rads(num_ir, 0.0);
    atomic<int> next_m{1};
    unsigned nthreads = max(1u, min(8u, thread::hardware_concurrency()));
    vector<thread> ths;
    for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back([&]() {
        while (true) {
            int m = next_m.fetch_add(1);
            if (m >= num_ir) break;
            compute_fhat_branching(irreps[m], f, perm_to_idx, A_mats[m], max_rads[m]);
        }
    });
    for (auto& th : ths) th.join();

    double overall_max_rad = 0.0;
    for (int m = 1; m < num_ir; ++m) overall_max_rad = max(overall_max_rad, max_rads[m]);

    // Find minimal delta >= delta_space such that ALL 21 nontrivial irreps pass RIGOROUS Rump-Gershgorin SPD!
    auto all_pd = [&](double del) -> bool {
        for (int m = 1; m < num_ir; ++m) {
            if (!rump_verified_pd(irreps[m].d, A_mats[m], del)) return false;
        }
        return true;
    };

    double delta = delta_space;
    if (!all_pd(delta)) {
        double lo = delta, hi = max(1e-12, delta == 0.0 ? 1e-12 : delta * 2.0);
        while (!all_pd(hi)) {
            lo = hi; hi *= 2.0;
            if (hi > 1e6) { cerr << "FATAL: Interval Cholesky never became PD!\n"; exit(1); }
        }
        for (int it = 0; it < 40; ++it) {
            double mid = 0.5 * (lo + hi);
            if (all_pd(mid)) hi = mid; else lo = mid;
        }
        delta = hi;
    }
    // Final explicit assertion on chosen delta!
    if (!all_pd(delta)) { cerr << "FATAL: final Interval Cholesky check failed!\n"; exit(1); }

    // Compute rigorous outward-rounded interval upper bound!
    Ival sum_f(0.0);
    for (int i = 0; i < N; ++i) sum_f = sum_f + Ival(f[i]);
    Ival eff_sum = sum_f - Ival(delta) * Ival((double)(N - 1));
    if (!(eff_sum.lo > 0.0)) { cerr << "FATAL: E_sum interval not strictly positive!\n"; exit(1); }
    Ival ub_iv = (Ival((double)N) * (Ival(f[e_idx]) + cut_term)) / eff_sum;
    long long cert_floor = (long long)std::floor(ub_iv.hi);

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    double ub_ceil6 = std::ceil(ub_iv.hi * 1e6) / 1e6;
    cout << "[S8-RUMP-GERSHGORIN PASS] " << cert_path << " (d=" << d_min << "): "
         << "A_U(8," << d_min << ") <= " << fixed << setprecision(6) << ub_ceil6
         << " (CERTIFIED FLOOR=" << cert_floor << ")"
         << " | max_iv_rad=" << scientific << setprecision(2) << overall_max_rad
         << " delta=" << delta << " [" << fixed << setprecision(2) << dt << "s]\n" << flush;
}

// 3. Rigorous Primal Feasibility Certification on S_8 (Proves LOWER BOUNDS on theta' and shortened theta'!)
void verify_s8_primal(const string& primal_path) {
    auto t0 = chrono::steady_clock::now();
    ifstream fin(primal_path);
    if (!fin) { cerr << "FATAL: cannot open " << primal_path << "\n"; exit(1); }
    int n, d_min, N, e_idx, num_layers; double rep_mass;
    fin >> n >> d_min >> N >> e_idx >> num_layers >> rep_mass;
    if (n != 8 || N != 40320) { cerr << "FATAL: expected S_8 primal cert\n"; exit(1); }
    vector<double> x(N);
    for (int i = 0; i < N; ++i) {
        if (!(fin >> x[i])) { cerr << "FATAL: truncated primal vector\n"; exit(1); }
    }

    // Reconstruct exact S_8 indexing
    vector<array<uint8_t, 7>> perms7(5040);
    map<array<uint8_t, 7>, int> p7_map;
    {
        array<uint8_t, 7> p = {0, 1, 2, 3, 4, 5, 6}; int idx = 0;
        do { perms7[idx] = p; p7_map[p] = idx++; } while (next_permutation(p.begin(), p.end()));
    }
    vector<array<uint8_t, 8>> perms8(N), invs8(N);
    vector<int> dists8(N), inv8(N), perm_to_idx(N, -1);
    auto p8_idx = [&](const array<uint8_t, 8>& p) {
        int j = p[7]; array<uint8_t, 7> pi;
        for (int k = 0; k < 7; ++k) pi[k] = (p[k] > j) ? (uint8_t)(p[k] - 1) : p[k];
        return j * 5040 + p7_map.at(pi);
    };
    auto fact_rank = [](const array<uint8_t, 8>& p) -> int {
        static const int fact[8] = {5040, 720, 120, 24, 6, 2, 1, 1};
        int rank = 0;
        for (int i = 0; i < 8; ++i) {
            int cnt = 0;
            for (int j = i + 1; j < 8; ++j) if (p[j] < p[i]) ++cnt;
            rank += cnt * fact[i];
        }
        return rank;
    };
    for (int j = 0; j < 8; ++j) {
        for (int pi_i = 0; pi_i < 5040; ++pi_i) {
            int idx = j * 5040 + pi_i; array<uint8_t, 8> p;
            for (int k = 0; k < 7; ++k) { uint8_t v = perms7[pi_i][k]; p[k] = (v >= j) ? (uint8_t)(v + 1) : v; }
            p[7] = (uint8_t)j; perms8[idx] = p;
            perm_to_idx[fact_rank(p)] = idx;
            for (int k = 0; k < 8; ++k) invs8[idx][p[k]] = (uint8_t)k;
            dists8[idx] = 8 - lis_len(p.data(), 8);
        }
    }
    array<uint8_t, 8> id8 = {0, 1, 2, 3, 4, 5, 6, 7};
    if (p8_idx(id8) != e_idx) { cerr << "FATAL: primal e_idx mismatch\n"; exit(1); }
    for (int i = 0; i < N; ++i) inv8[i] = p8_idx(invs8[i]);

    // 1. Check exact primal spatial feasibility: x(id)=1, x(edge)=0, x>=0, x(tau)==x(tau^-1)
    if (x[e_idx] != 1.0) { cerr << "FATAL: primal x(id) != 1\n"; exit(1); }
    for (int tau = 0; tau < N; ++tau) {
        if (x[tau] != x[inv8[tau]]) { cerr << "FATAL: primal inverse asymmetry\n"; exit(1); }
        if (tau != e_idx) {
            if (dists8[tau] < d_min) {
                if (x[tau] != 0.0) { cerr << "FATAL: primal nonzero on edge\n"; exit(1); }
            } else {
                if (!(x[tau] >= 0.0)) { cerr << "FATAL: primal negative entry\n"; exit(1); }
            }
        }
    }

    // 2. If shortening-capped (d=4, num_layers==2), verify ALL 16 first/last bucket caps in interval arithmetic!
    if (num_layers == 2 && d_min == 4) {
        vector<Ival> s_first(8, Ival(0.0)), s_last(8, Ival(0.0));
        for (int tau = 0; tau < N; ++tau) {
            if (tau != e_idx && dists8[tau] >= 4) {
                s_first[perms8[tau][0]] = s_first[perms8[tau][0]] + Ival(x[tau]);
                s_last[perms8[tau][7]] = s_last[perms8[tau][7]] + Ival(x[tau]);
            }
        }
        for (int a = 0; a < 8; ++a) {
            double lim_f = (a == 0) ? 11.0 : 12.0;
            double lim_l = (a == 7) ? 11.0 : 12.0;
            if (!(s_first[a].hi <= lim_f) || !(s_last[a].hi <= lim_l)) {
                cerr << "FATAL: primal shortening bucket cap violated!\n"; exit(1);
            }
        }
    } else if (num_layers != 0) {
        cerr << "FATAL: unsupported primal num_layers=" << num_layers << "\n"; exit(1);
    }

    // 3. Rigorously certify x_hat(mu) > 0 for ALL 21 nontrivial irreps (delta = 0.0, ZERO shift!)
    vector<vector<int>> parts; vector<int> cur; gen_partitions(8, 8, cur, parts);
    vector<IvIr> irreps;
    for (auto& mu : parts) irreps.push_back(build_iv_ir(8, mu));
    int num_ir = (int)irreps.size();
    vector<vector<Ival>> A_mats(num_ir);
    vector<double> max_rads(num_ir, 0.0);
    atomic<int> next_m{1};
    unsigned nthreads = max(1u, min(8u, thread::hardware_concurrency()));
    vector<thread> ths;
    for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back([&]() {
        while (true) {
            int m = next_m.fetch_add(1);
            if (m >= num_ir) break;
            compute_fhat_branching(irreps[m], x, perm_to_idx, A_mats[m], max_rads[m]);
        }
    });
    for (auto& th : ths) th.join();

    double overall_max_rad = 0.0;
    for (int m = 1; m < num_ir; ++m) {
        overall_max_rad = max(overall_max_rad, max_rads[m]);
        if (!rump_verified_pd(irreps[m].d, A_mats[m], 0.0)) {
            cerr << "FATAL: primal irrep " << m << " (d=" << irreps[m].d << ") failed Rump-Gershgorin SPD!\n";
            exit(1);
        }
    }

    // 4. Rigorous lower bound on primal objective sum_{tau in S_8} x(tau)
    Ival mass_iv(0.0);
    for (int i = 0; i < N; ++i) mass_iv = mass_iv + Ival(x[i]);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    string label = (num_layers == 0) ? "theta'(Gamma_U(8," + to_string(d_min) + "))"
                                     : "theta'_short(Gamma_U(8," + to_string(d_min) + "))";
    double lb_floor6 = std::floor(mass_iv.lo * 1e6) / 1e6;
    cout << "[S8-PRIMAL-SPD PASS] " << primal_path << ": "
         << label << " >= " << fixed << setprecision(6) << lb_floor6
         << " | ALL 21 nontrivial irreps STRICTLY PD (delta=0), max_iv_rad="
         << scientific << setprecision(2) << overall_max_rad
         << " [" << fixed << setprecision(2) << dt << "s]\n" << flush;
}

int main(int argc, char** argv) {
    // Sanity-check IEEE-754 outward rounding behavior at runtime
    if (!(up1(1.0) > 1.0 && down1(1.0) < 1.0 && up1(0.0) > 0.0 && down1(0.0) < 0.0)) {
        cerr << "FATAL: IEEE-754 nextafter sanity check failed!\n";
        return 1;
    }
    string data_dir = resolve_data_dir(argc > 0 ? argv[0] : nullptr);
    verify_code_10_3(data_dir);
    verify_s8_cert(data_dir + "/cert_8_6.txt");
    verify_s8_cert(data_dir + "/cert_8_4.txt");
    verify_s8_cert(data_dir + "/cert_8_3.txt");
    verify_s8_primal(data_dir + "/primal_8_3.txt");
    verify_s8_primal(data_dir + "/primal_8_4.txt");
    cout << "\nALL S_8 RIGOROUS DUAL + PRIMAL RUMP-GERSHGORIN PROOFS & S_10 PAIRWISE CHECKS PASSED 100%!\n";
    return 0;
}
