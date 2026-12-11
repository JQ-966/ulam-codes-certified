#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <thread>
#include <vector>

using namespace std;

// Fast Simulated Annealing / Tabu search for PSCA(9, 3, lambda) for lambda = 2 (12 rows) and lambda = 3 (18 rows)!
// Total ordered triples of distinct elements from {0..8}: 9 * 8 * 7 = 504!
// Each row is a permutation of 0..8, contributing C(9, 3) = 84 triples.
// Total triple hits = M * 84 = (6*lambda) * 84 = 504 * lambda.
// Energy E = sum_{t=0}^{503} (cnt[t] - lambda)^2.  E == 0 <=> EXACT PSCA(9, 3, lambda)!!
// Move: pick a row r and swap two positions (i, j) (or adjacent swap i, i+1 -> changes ONLY 7 triples out of 84!!).
// Wait: an adjacent swap (i, i+1) in row r swaps a=row[i] and b=row[i+1]:
//   ONLY triples containing BOTH a and b change! There are ONLY n-2 = 7 such triples!
//   Specifically, for each k < i: (c, a, b) -> (c, b, a)
//                 for each k > i+1: (a, b, c) -> (b, a, c)
//   Updating E for an adjacent swap takes ONLY 7 O(1) operations = ~20 NANOSECONDS!!
//   That's 50 MILLION moves per second per core = 400 MILLION moves/sec across 8 cores!!

static constexpr int N = 9;
static inline int tidx(int a, int b, int c) { return a * 81 + b * 9 + c; }

bool solve_psca93(int lambda, int n_threads, double time_limit_sec) {
    int M = 6 * lambda; // 12 for lambda=2, 18 for lambda=3
    atomic<bool> found{false};
    atomic<int> global_best_E{1000000};
    mutex mtx;
    vector<array<uint8_t, N>> best_rows;

    auto t_start = chrono::steady_clock::now();
    cout << "=== Searching PSCA(9, 3, " << lambda << ") [M=" << M << " rows] for " << time_limit_sec << "s ===\n" << flush;

    auto worker = [&](int tid) {
        mt19937_64 rng(987654321ULL * (tid + 1) + 131 * lambda);
        vector<array<uint8_t, N>> rows(M);
        array<int, 729> cnt;

        while (!found.load(memory_order_relaxed)) {
            double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
            if (elapsed >= time_limit_sec) break;

            // Random initialization (optionally paired with reversals if tid is even!)
            bool paired_rev = (tid % 2 == 0);
            cnt.fill(0);
            for (int r = 0; r < M; ++r) {
                if (paired_rev && (r % 2 == 1)) {
                    for (int k = 0; k < N; ++k) rows[r][k] = rows[r - 1][N - 1 - k];
                } else {
                    for (int k = 0; k < N; ++k) rows[r][k] = (uint8_t)k;
                    if (r > 0) shuffle(rows[r].begin(), rows[r].end(), rng);
                }
                for (int i = 0; i < N; ++i)
                    for (int j = i + 1; j < N; ++j)
                        for (int k = j + 1; k < N; ++k)
                            cnt[tidx(rows[r][i], rows[r][j], rows[r][k])]++;
            }
            int E = 0;
            for (int a = 0; a < N; ++a)
                for (int b = 0; b < N; ++b) if (b != a)
                    for (int c = 0; c < N; ++c) if (c != a && c != b) {
                        int diff = cnt[tidx(a, b, c)] - lambda;
                        E += diff * diff;
                    }

            double T0 = 4.0, T1 = 0.08;
            int steps = 2500000;
            for (int st = 0; st < steps && !found.load(memory_order_relaxed); ++st) {
                if ((st & 65535) == 0) {
                    if (chrono::duration<double>(chrono::steady_clock::now() - t_start).count() >= time_limit_sec) break;
                }
                double frac = (double)st / (double)steps;
                double T = T0 * pow(T1 / T0, frac);

                if (paired_rev) {
                    // Swap adjacent in row 2*p and symmetrically in its reversal 2*p+1!
                    int p_idx = 1 + (int)(rng() % (M / 2 - 1)); // keep row 0,1 fixed as id & rev!
                    int r1 = 2 * p_idx, r2 = r1 + 1;
                    int pos = (int)(rng() % (N - 1));
                    int pos2 = N - 2 - pos;
                    auto& A = rows[r1];
                    auto& B = rows[r2];
                    int a = A[pos], b = A[pos + 1];
                    // Changes in A: for k < pos: (A[k], a, b) -> (A[k], b, a)
                    //               for k > pos+1: (a, b, A[k]) -> (b, a, A[k])
                    // Changes in B (reverse of A!): B[pos2]=b, B[pos2+1]=a!
                    //   for k < pos: (b, a, A[k]) -> (a, b, A[k])  [exact reverses!]
                    //   for k > pos+1: (A[k], b, a) -> (A[k], a, b)!
                    int dE = 0;
                    // Apply delta tentatively
                    int old_t[14], new_t[14];
                    int m = 0;
                    for (int k = 0; k < pos; ++k) {
                        int c = A[k];
                        old_t[m] = tidx(c, a, b); new_t[m] = tidx(c, b, a); ++m;
                        old_t[m] = tidx(b, a, c); new_t[m] = tidx(a, b, c); ++m;
                    }
                    for (int k = pos + 2; k < N; ++k) {
                        int c = A[k];
                        old_t[m] = tidx(a, b, c); new_t[m] = tidx(b, a, c); ++m;
                        old_t[m] = tidx(c, b, a); new_t[m] = tidx(c, a, b); ++m;
                    }
                    for (int idx = 0; idx < m; ++idx) {
                        int co = cnt[old_t[idx]] - lambda;
                        int cn = cnt[new_t[idx]] - lambda;
                        dE += (1 - 2 * co) + (1 + 2 * cn);
                    }
                    if (dE <= 0 || exp(-dE / T) > (double)(rng() & 0xFFFFFF) / (double)0x1000000) {
                        for (int idx = 0; idx < m; ++idx) { cnt[old_t[idx]]--; cnt[new_t[idx]]++; }
                        swap(A[pos], A[pos + 1]);
                        swap(B[pos2], B[pos2 + 1]);
                        E += dE;
                        if (E < global_best_E.load(memory_order_relaxed)) {
                            lock_guard<mutex> lk(mtx);
                            if (E < global_best_E.load()) {
                                global_best_E.store(E);
                                best_rows = rows;
                                cout << "  [lambda=" << lambda << " T" << tid << " rev] E = " << E << "\n" << flush;
                                if (E == 0) found.store(true);
                            }
                        }
                    }
                } else {
                    // Free unpaired row adjacent swap (keep row 0 = id fixed)
                    int r = 1 + (int)(rng() % (M - 1));
                    int pos = (int)(rng() % (N - 1));
                    auto& A = rows[r];
                    int a = A[pos], b = A[pos + 1];
                    int dE = 0;
                    int old_t[7], new_t[7]; int m = 0;
                    for (int k = 0; k < pos; ++k) { int c = A[k]; old_t[m] = tidx(c, a, b); new_t[m] = tidx(c, b, a); ++m; }
                    for (int k = pos + 2; k < N; ++k) { int c = A[k]; old_t[m] = tidx(a, b, c); new_t[m] = tidx(b, a, c); ++m; }
                    for (int idx = 0; idx < m; ++idx) {
                        int co = cnt[old_t[idx]] - lambda;
                        int cn = cnt[new_t[idx]] - lambda;
                        dE += (1 - 2 * co) + (1 + 2 * cn);
                    }
                    if (dE <= 0 || exp(-dE / T) > (double)(rng() & 0xFFFFFF) / (double)0x1000000) {
                        for (int idx = 0; idx < m; ++idx) { cnt[old_t[idx]]--; cnt[new_t[idx]]++; }
                        swap(A[pos], A[pos + 1]);
                        E += dE;
                        if (E < global_best_E.load(memory_order_relaxed)) {
                            lock_guard<mutex> lk(mtx);
                            if (E < global_best_E.load()) {
                                global_best_E.store(E);
                                best_rows = rows;
                                cout << "  [lambda=" << lambda << " T" << tid << " free] E = " << E << "\n" << flush;
                                if (E == 0) found.store(true);
                            }
                        }
                    }
                }
            }
        }
    };

    vector<thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    if (found.load()) {
        // Independently verify!
        array<int, 729> vcnt{}; vcnt.fill(0);
        for (const auto& r : best_rows)
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j)
                    for (int k = j + 1; k < N; ++k) vcnt[tidx(r[i], r[j], r[k])]++;
        bool ok = true;
        for (int a = 0; a < N; ++a)
            for (int b = 0; b < N; ++b) if (b != a)
                for (int c = 0; c < N; ++c) if (c != a && c != b)
                    if (vcnt[tidx(a, b, c)] != lambda) ok = false;
        cout << "!!! CRACKED PSCA(9, 3, " << lambda << ") !!! verified=" << ok << "\n" << flush;
        if (ok) {
            ofstream fout("data/psca_9_3_" + to_string(lambda) + ".txt");
            for (const auto& r : best_rows)
                for (int k = 0; k < N; ++k) fout << (int)r[k] << (k == N - 1 ? '\n' : ' ');
        }
        return ok;
    }
    cout << "Finished lambda=" << lambda << " best_E=" << global_best_E.load() << "\n\n" << flush;
    return false;
}

int main() {
    solve_psca93(3, 8, 25.0);
    solve_psca93(2, 8, 25.0);
    return 0;
}
