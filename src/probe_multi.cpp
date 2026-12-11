#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <thread>
#include <vector>

using namespace std;

inline int lcs_perm(const uint8_t* inv_a, const uint8_t* b, int n) {
    uint8_t tails[16];
    int len = 0;
    for (int i = 0; i < n; ++i) {
        uint8_t x = inv_a[b[i]];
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

// Probe exact or heuristic MIS on S_n for (n, d) where N = n! is manageable (n <= 8)
void probe_small(int n, int d, int n_threads, int restarts_per_thread, int steps_per_restart) {
    int max_lcs = n - d;
    int N = 1;
    for (int i = 2; i <= n; ++i) N *= i;

    vector<array<uint8_t, 9>> perms(N), invs(N);
    {
        array<uint8_t, 9> p{};
        for (int i = 0; i < n; ++i) p[i] = i;
        int idx = 0;
        do {
            perms[idx] = p;
            for (int i = 0; i < n; ++i) invs[idx][p[i]] = i;
            ++idx;
        } while (next_permutation(p.begin(), p.begin() + n));
    }

    // For n <= 7 (N <= 5040) build full bitset + adj list.
    // For n == 8 (N == 40320), build adj list ONLY if degree is small (d <= 3 => deg=890),
    // or use on-the-fly / compact list for d >= 4!
    // Wait: for n=8, d=3: deg=890 => 40320*890*4 bytes = 143 MB (totally fits in 16GB RAM!).
    // For n=8, d=4: deg=6995 => 40320*6995*4 bytes = 1.1 GB (fits, or even simpler: bitset is 40320*630*8 = 203 MB!!).
    // WAIT: 40320 * 630 * 8 = 203 MB for full bitset of S_8!! That's TINY on 16GB RAM!!
    const int W = (N + 63) / 64;
    auto t0 = chrono::steady_clock::now();

    // Actually for n=8 we can compute distance table from identity (only N=40320 values!)
    // and use group multiplication, OR build bitset in parallel in ~0.8 seconds!
    // Let's build bitset in parallel for N <= 40320!
    vector<uint64_t> conf_flat((size_t)N * W, 0ULL);
    vector<int> deg(N, 0);

    // Parallel graph construction
    {
        vector<thread> threads;
        atomic<int> next_i{0};
        for (int t = 0; t < n_threads; ++t) {
            threads.emplace_back([&]() {
                while (true) {
                    int i = next_i.fetch_add(1);
                    if (i >= N) break;
                    uint64_t* row = &conf_flat[(size_t)i * W];
                    int cnt = 0;
                    const uint8_t* inv_i = invs[i].data();
                    for (int j = 0; j < N; ++j) {
                        if (j == i) continue;
                        if (lcs_perm(inv_i, perms[j].data(), n) > max_lcs) {
                            row[j >> 6] |= (1ULL << (j & 63));
                            ++cnt;
                        }
                    }
                    deg[i] = cnt;
                }
            });
        }
        for (auto& th : threads) th.join();
    }

    auto t_build = chrono::steady_clock::now();
    cout << "=== (n=" << n << ", d=" << d << ", LCS<=" << max_lcs << ") N=" << N
         << " deg=" << deg[0] << " build="
         << chrono::duration<double>(t_build - t0).count() << "s ===\n" << flush;

    // Build adjacency list if deg <= 1000
    bool use_adj = (deg[0] <= 1200);
    vector<vector<int>> adj;
    if (use_adj) {
        adj.resize(N);
        for (int i = 0; i < N; ++i) {
            adj[i].reserve(deg[i]);
            const uint64_t* row = &conf_flat[(size_t)i * W];
            for (int w = 0; w < W; ++w) {
                uint64_t m = row[w];
                while (m) {
                    int b = __builtin_ctzll(m);
                    adj[i].push_back((w << 6) + b);
                    m &= m - 1;
                }
            }
        }
    }

    atomic<int> global_best{0};
    mutex best_mtx;
    vector<int> best_code;

    auto worker = [&](int tid) {
        mt19937_64 rng(1000003ULL * (tid + 1) + 7919ULL * n + 131ULL * d);
        vector<int> deg_in(N, 0);
        vector<uint8_t> in_c(N, 0);
        vector<int> pos_in(N, -1);
        vector<int> order(N);
        iota(order.begin(), order.end(), 0);
        vector<int> code;
        code.reserve(1024);

        // Track unique blocker sum: blocker_xor[v] stores XOR of code vertices blocking v!
        // When deg_in[v] == 1, blocker_xor[v] IS the exact unique blocker vertex in O(1)!!
        vector<int> blocker_xor(N, 0);

        auto add_v = [&](int v) {
            in_c[v] = 1;
            pos_in[v] = (int)code.size();
            code.push_back(v);
            if (use_adj) {
                for (int u : adj[v]) {
                    deg_in[u]++;
                    blocker_xor[u] ^= v;
                }
            } else {
                const uint64_t* row = &conf_flat[(size_t)v * W];
                for (int w = 0; w < W; ++w) {
                    uint64_t m = row[w];
                    while (m) {
                        int u = (w << 6) + __builtin_ctzll(m);
                        deg_in[u]++;
                        blocker_xor[u] ^= v;
                        m &= m - 1;
                    }
                }
            }
        };

        auto rem_v = [&](int idx) {
            int v = code[idx];
            int last = code.back();
            code[idx] = last;
            pos_in[last] = idx;
            code.pop_back();
            in_c[v] = 0;
            pos_in[v] = -1;
            if (use_adj) {
                for (int u : adj[v]) {
                    deg_in[u]--;
                    blocker_xor[u] ^= v;
                }
            } else {
                const uint64_t* row = &conf_flat[(size_t)v * W];
                for (int w = 0; w < W; ++w) {
                    uint64_t m = row[w];
                    while (m) {
                        int u = (w << 6) + __builtin_ctzll(m);
                        deg_in[u]--;
                        blocker_xor[u] ^= v;
                        m &= m - 1;
                    }
                }
            }
        };

        vector<vector<int>> tight_by_b;
        vector<pair<int,int>> swaps;
        vector<int> free_list;

        for (int r = 0; r < restarts_per_thread; ++r) {
            fill(deg_in.begin(), deg_in.end(), 0);
            fill(in_c.begin(), in_c.end(), 0);
            fill(pos_in.begin(), pos_in.end(), -1);
            fill(blocker_xor.begin(), blocker_xor.end(), 0);
            code.clear();

            add_v(0);
            shuffle(order.begin(), order.end(), rng);
            for (int v : order) {
                if (!in_c[v] && deg_in[v] == 0) add_v(v);
            }

            int no_imp = 0;
            int local_best = (int)code.size();
            for (int step = 0; step < steps_per_restart && no_imp < 600; ++step) {
                // Collect free and tight vertices in single pass
                free_list.clear();
                int cs = (int)code.size();
                if ((int)tight_by_b.size() < cs) tight_by_b.resize(cs);
                for (int i = 0; i < cs; ++i) tight_by_b[i].clear();
                swaps.clear();

                int imp_b = -1, imp_u1 = -1, imp_u2 = -1;
                for (int v = 0; v < N; ++v) {
                    if (in_c[v]) continue;
                    int d_in = deg_in[v];
                    if (d_in == 0) {
                        free_list.push_back(v);
                    } else if (d_in == 1 && imp_b < 0) {
                        int b = blocker_xor[v];
                        int bpos = pos_in[b];
                        const uint64_t* row_v = &conf_flat[(size_t)v * W];
                        for (int prev : tight_by_b[bpos]) {
                            if (!((row_v[prev >> 6] >> (prev & 63)) & 1ULL)) {
                                imp_b = bpos;
                                imp_u1 = prev;
                                imp_u2 = v;
                                break;
                            }
                        }
                        tight_by_b[bpos].push_back(v);
                        swaps.push_back({bpos, v});
                    }
                }

                if (!free_list.empty()) {
                    // Add a random free vertex (or greedy min-degree-in-free)
                    int v = free_list[rng() % free_list.size()];
                    add_v(v);
                    no_imp = 0;
                } else if (imp_b >= 0) {
                    rem_v(imp_b);
                    add_v(imp_u1);
                    add_v(imp_u2);
                    no_imp = 0;
                } else if (!swaps.empty()) {
                    auto [bpos, v] = swaps[rng() % swaps.size()];
                    rem_v(bpos);
                    add_v(v);
                    no_imp++;
                } else {
                    // Kick: remove 2 or 3 random codewords and refill
                    int k = min((int)code.size() - 1, (int)(2 + (rng() % 2)));
                    for (int t = 0; t < k; ++t) rem_v(rng() % code.size());
                    shuffle(order.begin(), order.end(), rng);
                    for (int v : order) {
                        if (!in_c[v] && deg_in[v] == 0) add_v(v);
                    }
                    no_imp += 15;
                }

                if ((int)code.size() > local_best) {
                    local_best = (int)code.size();
                    if (local_best > global_best.load(memory_order_relaxed)) {
                        lock_guard<mutex> lk(best_mtx);
                        if (local_best > global_best.load()) {
                            global_best.store(local_best);
                            best_code = code;
                            cout << "  [T" << tid << " r=" << r << "] NEW BEST A_U(" << n << "," << d << ") >= " << local_best << "\n" << flush;
                        }
                    }
                }
            }
        }
    };

    vector<thread> threads;
    for (int t = 0; t < n_threads; ++t) threads.emplace_back(worker, t);
    for (auto& th : threads) th.join();

    // Verify
    bool ok = true;
    int min_d = n;
    for (int i = 0; i < (int)best_code.size(); ++i) {
        for (int j = i + 1; j < (int)best_code.size(); ++j) {
            int dd = n - lcs_perm(invs[best_code[i]].data(), perms[best_code[j]].data(), n);
            if (dd < min_d) min_d = dd;
            if (dd < d) ok = false;
        }
    }
    auto t1 = chrono::steady_clock::now();
    cout << "RESULT A_U(" << n << "," << d << ") >= " << best_code.size()
         << " (min_d=" << min_d << ", verified=" << ok << ", time="
         << chrono::duration<double>(t1 - t0).count() << "s)\n\n" << flush;
}

int main() {
    // Baseline checks
    probe_small(6, 3, 4, 20, 1000);
    probe_small(7, 4, 8, 40, 2000);
    // Open targets!
    probe_small(7, 3, 8, 120, 3000);
    probe_small(8, 6, 8, 20, 1000);
    probe_small(8, 5, 8, 30, 1500);
    probe_small(8, 4, 8, 15, 1000);
    probe_small(8, 3, 8, 10, 800);
    return 0;
}
