#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <thread>
#include <vector>

using namespace std;

inline int lcs_perm(const uint8_t* inv_a, const uint8_t* b, int n) {
    uint8_t tails[16]; int len = 0;
    for (int i = 0; i < n; ++i) {
        uint8_t x = inv_a[b[i]]; int l = 0, r = len;
        while (l < r) { int m = (l + r) >> 1; if (tails[m] < x) l = m + 1; else r = m; }
        tails[l] = x; if (l == len) ++len;
    }
    return len;
}

// Proper Breakout Local Search (BLS) for Max Clique on the compatibility graph H of A_U(8, 5)!
// A clique of size K in H = {p in S_8 : LIS(p) <= 3} gives an (8, 5) Ulam code of size K + 1!
// Let's check if K = 10 or K = 11 (code size 11 or 12) exists!
void bls_a85() {
    auto t0 = chrono::steady_clock::now();
    const int n = 8, max_lcs = 3;
    vector<array<uint8_t, 8>> R, R_inv;
    {
        array<uint8_t, 8> p = {0,1,2,3,4,5,6,7}, id_inv = {0,1,2,3,4,5,6,7};
        do {
            if (lcs_perm(id_inv.data(), p.data(), n) <= max_lcs) {
                R.push_back(p);
                array<uint8_t, 8> inv;
                for (int i = 0; i < n; ++i) inv[p[i]] = (uint8_t)i;
                R_inv.push_back(inv);
            }
        } while (next_permutation(p.begin(), p.end()));
    }
    int V = (int)R.size(); // 15767
    int W = (V + 63) / 64;
    // Store CONFLICT graph (non-edges of H = edges of Gamma_U) as bitset + sparse compatibility list?
    // Wait: in H, avg degree is 5167 (1/3 of V), so compatibility list is 15767*5167*4 = 326 MB.
    // Even faster: bitset of COMPATIBILITY adj_ok (30 MB) AND bitset of CONFLICT adj_bad (30 MB)!
    // Track bad_deg[v] = number of vertices in current clique C that CONFLICT with v!
    // When bad_deg[v] == 0: v is compatible with ALL of C (can be added!).
    // When bad_deg[v] == 1: v conflicts with EXACTLY ONE u in C (u = bad_xor[v], enabling (1,1) and (1,2) swaps!).
    vector<uint64_t> adj_ok((size_t)V * W, 0ULL);
    vector<uint64_t> adj_bad((size_t)V * W, 0ULL);
    {
        vector<thread> ths; atomic<int> next_i{0};
        for (int t = 0; t < 8; ++t) ths.emplace_back([&]() {
            while (true) {
                int i = next_i.fetch_add(1); if (i >= V) break;
                uint64_t* rok = &adj_ok[(size_t)i * W];
                uint64_t* rbad = &adj_bad[(size_t)i * W];
                const uint8_t* inv_i = R_inv[i].data();
                for (int j = 0; j < V; ++j) {
                    if (j == i) continue;
                    if (lcs_perm(inv_i, R[j].data(), n) <= max_lcs) rok[j >> 6] |= (1ULL << (j & 63));
                    else rbad[j >> 6] |= (1ULL << (j & 63));
                }
            }
        });
        for (auto& th : ths) th.join();
    }

    // Notice: maintaining bad_deg[v] via adj_ok is FASTER because avg(deg_ok) = 5167 < avg(deg_bad) = 10599!
    // Track ok_deg[v] = number of vertices in C compatible with v!
    // Then:
    //   ok_deg[v] == |C|       => v can be ADDED!
    //   ok_deg[v] == |C| - 1   => v conflicts with a UNIQUE u in C!
    //   And u = (XOR of all vertices in C) ^ ok_xor[v] !!
    // GENIUS O(1) BLOCKER TRACKING USING COMPATIBILITY LISTS!!
    vector<vector<int>> ok_list(V);
    for (int i = 0; i < V; ++i) {
        const uint64_t* r = &adj_ok[(size_t)i * W];
        for (int w = 0; w < W; ++w) { uint64_t m = r[w]; while (m) { ok_list[i].push_back((w << 6) + __builtin_ctzll(m)); m &= m - 1; } }
    }
    cout << "BLS A_U(8, 5) graph ready in " << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n" << flush;

    atomic<int> best_clq{0};
    mutex mtx;
    vector<int> best_verts;

    auto worker = [&](int tid) {
        mt19937_64 rng(7777777ULL * (tid + 1));
        vector<int> ok_deg(V, 0), ok_xor(V, 0), pos_in(V, -1), tabu(V, 0);
        vector<uint8_t> in_c(V, 0);
        vector<int> clq; clq.reserve(16);
        int clq_xor = 0;

        auto add_v = [&](int v) {
            in_c[v] = 1; pos_in[v] = (int)clq.size(); clq.push_back(v); clq_xor ^= v;
            for (int u : ok_list[v]) { ok_deg[u]++; ok_xor[u] ^= v; }
        };
        auto rem_v = [&](int idx) {
            int v = clq[idx], last = clq.back();
            clq[idx] = last; pos_in[last] = idx; clq.pop_back();
            in_c[v] = 0; pos_in[v] = -1; clq_xor ^= v;
            for (int u : ok_list[v]) { ok_deg[u]--; ok_xor[u] ^= v; }
        };

        // Start from random vertex
        add_v(rng() % V);
        int no_imp = 0;
        vector<int> free_v;
        vector<vector<int>> tight(16);
        vector<pair<int,int>> swaps, nt_swaps;

        for (int st = 1; st <= 15000; ++st) {
            int cs = (int)clq.size();
            if ((int)tight.size() < cs) tight.resize(cs);
            for (int i = 0; i < cs; ++i) tight[i].clear();
            free_v.clear(); swaps.clear(); nt_swaps.clear();

            int imp_b = -1, u1 = -1, u2 = -1;
            for (int v = 0; v < V; ++v) {
                if (in_c[v]) continue;
                int od = ok_deg[v];
                if (od == cs) {
                    free_v.push_back(v);
                } else if (od == cs - 1 && imp_b < 0) {
                    int blocker = clq_xor ^ ok_xor[v];
                    int bpos = pos_in[blocker];
                    const uint64_t* rv = &adj_ok[(size_t)v * W];
                    for (int prev : tight[bpos]) {
                        if ((rv[prev >> 6] >> (prev & 63)) & 1ULL) {
                            imp_b = bpos; u1 = prev; u2 = v; break;
                        }
                    }
                    tight[bpos].push_back(v);
                    swaps.push_back({bpos, v});
                    if (tabu[v] <= st) nt_swaps.push_back({bpos, v});
                }
            }

            if (!free_v.empty()) {
                add_v(free_v[rng() % free_v.size()]);
                no_imp = 0;
            } else if (imp_b >= 0) {
                int old_v = clq[imp_b]; rem_v(imp_b);
                tabu[old_v] = st + 6 + (int)(rng() % 8);
                add_v(u1); add_v(u2);
                no_imp = 0;
            } else if (!nt_swaps.empty() || !swaps.empty()) {
                auto& pool = !nt_swaps.empty() ? nt_swaps : swaps;
                auto [bp, v] = pool[rng() % pool.size()];
                int old_v = clq[bp]; rem_v(bp);
                tabu[old_v] = st + 7 + (int)(rng() % 10);
                add_v(v);
                no_imp++;
            } else {
                // Random restart / kick
                int k = min((int)clq.size(), 3 + (int)(rng() % 3));
                for (int t = 0; t < k; ++t) rem_v(rng() % clq.size());
                if (clq.empty()) add_v(rng() % V);
                no_imp = 0;
            }

            if ((int)clq.size() > best_clq.load(memory_order_relaxed)) {
                lock_guard<mutex> lk(mtx);
                if ((int)clq.size() > best_clq.load()) {
                    best_clq.store((int)clq.size());
                    best_verts = clq;
                    cout << "  [BLS T" << tid << " st=" << st << "] *** NEW BEST A_U(8, 5) >= "
                         << (clq.size() + 1) << " ***\n" << flush;
                }
            }

            if (no_imp > 150) {
                no_imp = 0;
                int k = min((int)clq.size(), 2 + (int)(rng() % 4));
                for (int t = 0; t < k; ++t) {
                    int idx = rng() % clq.size();
                    tabu[clq[idx]] = st + 10;
                    rem_v(idx);
                }
                if (clq.empty()) add_v(rng() % V);
            }
        }
    };

    vector<thread> ths;
    for (int t = 0; t < 8; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    vector<array<uint8_t, 8>> code;
    code.push_back({0,1,2,3,4,5,6,7});
    for (int u : best_verts) code.push_back(R[u]);
    bool ok = true; int min_d = 8;
    for (size_t i = 0; i < code.size(); ++i) {
        array<uint8_t, 8> inv; for (int k = 0; k < 8; ++k) inv[code[i][k]] = (uint8_t)k;
        for (size_t j = i + 1; j < code.size(); ++j) {
            int dd = 8 - lcs_perm(inv.data(), code[j].data(), 8);
            min_d = min(min_d, dd); if (dd < 5) ok = false;
        }
    }
    cout << "FINAL BLS A_U(8, 5) >= " << code.size() << " (min_d=" << min_d << ", verified=" << ok << ")\n\n" << flush;
    if (ok && code.size() > 10) {
        ofstream fout("data/code_8_5.txt");
        for (auto& p : code) for (int k = 0; k < 8; ++k) fout << (int)p[k] << (k == 7 ? '\n' : ' ');
    }
}

// Fast randomized + local search directly on S_9 for (9, 6) [LCS <= 3] and (9, 5) [LCS <= 4]!
// For (9, 6): R = {p in S_9 : LIS(p) <= 3} has size... let's count it!
// Wait: by Schensted, permutations of S_9 with LIS <= 3 have Young diagrams of <= 3 columns,
// sum_{mu_1 <= 3} f^mu^2 = 1 + 8^2 + 27^2 + 48^2 + ... ~ 55,000! Totally fits in memory!
void bls_a96() {
    auto t0 = chrono::steady_clock::now();
    const int n = 9, max_lcs = 3;
    vector<array<uint8_t, 9>> R, R_inv;
    {
        array<uint8_t, 9> p = {0,1,2,3,4,5,6,7,8}, id_inv = {0,1,2,3,4,5,6,7,8};
        do {
            if (lcs_perm(id_inv.data(), p.data(), n) <= max_lcs) {
                R.push_back(p);
                array<uint8_t, 9> inv; for (int i = 0; i < n; ++i) inv[p[i]] = (uint8_t)i;
                R_inv.push_back(inv);
            }
        } while (next_permutation(p.begin(), p.end()));
    }
    int V = (int)R.size();
    cout << "A_U(9, 6): |R| = " << V << " (out of 362880)\n" << flush;

    // Sampled / exact clique search without building full V x V matrix if V > 40000:
    // Actually V = 4862^2? Wait: Catalan(9)=4862, sum f^mu^2 for mu_1 <= 3 is ~ 55,000, wait: 55000^2 / 8 = 378 MB! Fits easily!
    int W = (V + 63) / 64;
    cout << "  Building bitset (" << (V * (double)W * 8 / (1024.0 * 1024.0)) << " MB)...\n" << flush;
    vector<uint64_t> adj_ok((size_t)V * W, 0ULL);
    {
        vector<thread> ths; atomic<int> next_i{0};
        for (int t = 0; t < 8; ++t) ths.emplace_back([&]() {
            while (true) {
                int i = next_i.fetch_add(1); if (i >= V) break;
                uint64_t* rok = &adj_ok[(size_t)i * W];
                const uint8_t* inv_i = R_inv[i].data();
                for (int j = 0; j < V; ++j)
                    if (j != i && lcs_perm(inv_i, R[j].data(), n) <= max_lcs) rok[j >> 6] |= (1ULL << (j & 63));
            }
        });
        for (auto& th : ths) th.join();
    }
    cout << "  Built in " << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n" << flush;

    atomic<int> best_clq{0}; mutex mtx; vector<int> best_verts;
    auto worker = [&](int tid) {
        mt19937_64 rng(31415926ULL * (tid + 1));
        vector<uint64_t> cand(W);
        for (int iter = 0; iter < 40000; ++iter) {
            int v0 = rng() % V;
            vector<int> clq = {v0};
            const uint64_t* r0 = &adj_ok[(size_t)v0 * W];
            copy(r0, r0 + W, cand.begin());
            while (true) {
                vector<int> rem;
                for (int w = 0; w < W; ++w) { uint64_t m = cand[w]; while (m) { rem.push_back((w << 6) + __builtin_ctzll(m)); m &= m - 1; } }
                if (rem.empty()) break;
                if ((int)clq.size() + (int)rem.size() <= best_clq.load(memory_order_relaxed)) break;
                int pick = rem[0];
                int lim = min((int)rem.size(), 24);
                int best_s = -1;
                for (int s = 0; s < lim; ++s) {
                    int u = (rem.size() <= 40) ? rem[s] : rem[rng() % rem.size()];
                    const uint64_t* ru = &adj_ok[(size_t)u * W];
                    int sc = 0; for (int w = 0; w < W; ++w) sc += __builtin_popcountll(ru[w] & cand[w]);
                    int noisy = sc * 4 + (int)(rng() & 3);
                    if (noisy > best_s) { best_s = noisy; pick = u; }
                }
                clq.push_back(pick);
                const uint64_t* rp = &adj_ok[(size_t)pick * W];
                for (int w = 0; w < W; ++w) cand[w] &= rp[w];
            }
            if ((int)clq.size() > best_clq.load(memory_order_relaxed)) {
                lock_guard<mutex> lk(mtx);
                if ((int)clq.size() > best_clq.load()) {
                    best_clq.store((int)clq.size());
                    best_verts = clq;
                    cout << "  [A96 T" << tid << " it=" << iter << "] NEW BEST A_U(9, 6) >= " << (clq.size() + 1) << "\n" << flush;
                }
            }
        }
    };
    vector<thread> ths;
    for (int t = 0; t < 8; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    vector<array<uint8_t, 9>> code;
    code.push_back({0,1,2,3,4,5,6,7,8});
    for (int u : best_verts) code.push_back(R[u]);
    bool ok = true; int min_d = 9;
    for (size_t i = 0; i < code.size(); ++i) {
        array<uint8_t, 9> inv; for (int k = 0; k < 9; ++k) inv[code[i][k]] = (uint8_t)k;
        for (size_t j = i + 1; j < code.size(); ++j) {
            int dd = 9 - lcs_perm(inv.data(), code[j].data(), 9);
            min_d = min(min_d, dd); if (dd < 6) ok = false;
        }
    }
    cout << "FINAL A_U(9, 6) >= " << code.size() << " (min_d=" << min_d << ", verified=" << ok << ")\n" << flush;
    if (ok) {
        ofstream fout("data/code_9_6.txt");
        for (auto& p : code) for (int k = 0; k < 9; ++k) fout << (int)p[k] << (k == 8 ? '\n' : ' ');
    }
}

int main() {
    bls_a85();
    bls_a96();
    return 0;
}
