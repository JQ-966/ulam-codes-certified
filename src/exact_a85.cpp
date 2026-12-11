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

// Fast deep search + exact residual analysis for A_U(8, 5) (LCS <= 3, currently 10 <= A_U(8,5) <= 12)
// Notice: by left-invariance, w.l.o.g. identity e is in C!
// All other codewords lie in R = { p in S_8 : LIS(p) <= 3 }!
// Wait: |R| = 40320 - 24553 = 15767!!
// Even better: R is preserved by r-conjugation (p -> r*p*r) AND inversion? (Careful: inversion preserves LIS(p), NOT pairwise LCS!)
// Wait: r-conjugation preserves BOTH LIS(p) AND pairwise LCS!
// Let's build the COMPATIBILITY graph H on R (edges iff LCS(u, v) <= 3) using bitsets (15767 x 247 words = 31 MB!!)!
// A code of size M in S_8 with e in C is a CLIQUE of size M-1 in H!

int main() {
    auto t0 = chrono::steady_clock::now();
    const int n = 8, d_min = 5, max_lcs = 3;
    vector<array<uint8_t, 8>> R, R_inv;
    {
        array<uint8_t, 8> p = {0,1,2,3,4,5,6,7};
        array<uint8_t, 8> id_inv = {0,1,2,3,4,5,6,7};
        do {
            if (lcs_perm(id_inv.data(), p.data(), n) <= max_lcs) {
                R.push_back(p);
                array<uint8_t, 8> inv;
                for (int i = 0; i < n; ++i) inv[p[i]] = (uint8_t)i;
                R_inv.push_back(inv);
            }
        } while (next_permutation(p.begin(), p.end()));
    }
    int V = (int)R.size();
    int W = (V + 63) / 64;
    cout << "A_U(8, 5): |R| = " << V << " (W=" << W << " words, " << (V * W * 8 / (1024.0*1024.0)) << " MB)\n" << flush;

    // Build compatibility bitset adj_ok[u] in parallel across 8 threads
    vector<uint64_t> adj_ok((size_t)V * W, 0ULL);
    vector<int> deg(V, 0);
    {
        vector<thread> ths;
        atomic<int> next_i{0};
        for (int t = 0; t < 8; ++t) {
            ths.emplace_back([&]() {
                while (true) {
                    int i = next_i.fetch_add(1);
                    if (i >= V) break;
                    uint64_t* row = &adj_ok[(size_t)i * W];
                    const uint8_t* inv_i = R_inv[i].data();
                    int cnt = 0;
                    for (int j = 0; j < V; ++j) {
                        if (j == i) continue;
                        if (lcs_perm(inv_i, R[j].data(), n) <= max_lcs) {
                            row[j >> 6] |= (1ULL << (j & 63));
                            ++cnt;
                        }
                    }
                    deg[i] = cnt;
                }
            });
        }
        for (auto& th : ths) th.join();
    }
    auto t1 = chrono::steady_clock::now();
    int min_deg = *min_element(deg.begin(), deg.end());
    int max_deg = *max_element(deg.begin(), deg.end());
    double avg_deg = accumulate(deg.begin(), deg.end(), 0.0) / V;
    cout << "Built compatibility graph in " << chrono::duration<double>(t1 - t0).count()
         << "s. deg min=" << min_deg << " avg=" << avg_deg << " max=" << max_deg << "\n" << flush;

    // Fast randomized maximum clique search in H (looking for clique of size 10 or 11 => code size 11 or 12!)
    // Also measure average common-neighbor size of edges and triangles to see if EXACT B&B is feasible!
    {
        mt19937_64 rng(42);
        long long sum_cn2 = 0, cnt2 = 0;
        for (int trial = 0; trial < 2000; ++trial) {
            int u = rng() % V;
            // pick a random neighbor v of u
            const uint64_t* ru = &adj_ok[(size_t)u * W];
            vector<int> nbrs;
            for (int w = 0; w < W; ++w) {
                uint64_t m = ru[w];
                while (m) { nbrs.push_back((w << 6) + __builtin_ctzll(m)); m &= m - 1; }
            }
            if (nbrs.empty()) continue;
            int v = nbrs[rng() % nbrs.size()];
            const uint64_t* rv = &adj_ok[(size_t)v * W];
            int cn = 0;
            for (int w = 0; w < W; ++w) cn += __builtin_popcountll(ru[w] & rv[w]);
            sum_cn2 += cn; cnt2++;
        }
        cout << "Average common neighbors of a compatible pair (c1=e, c2=u, c3=v): "
             << (double)sum_cn2 / max(1LL, cnt2) << "\n" << flush;
    }

    // Parallel intensive clique search on H (finding largest clique in H, so code size = clique + 1)
    atomic<int> best_clq{0};
    mutex mtx;
    vector<int> best_verts;

    auto search_worker = [&](int tid) {
        mt19937_64 rng(1234567ULL * (tid + 1));
        vector<uint64_t> cand(W);
        for (int iter = 0; iter < 50000; ++iter) {
            int v0 = rng() % V;
            vector<int> clq = {v0};
            const uint64_t* r0 = &adj_ok[(size_t)v0 * W];
            copy(r0, r0 + W, cand.begin());

            while (true) {
                // Collect remaining candidates and pick one biased toward highest internal degree
                vector<int> rem;
                for (int w = 0; w < W; ++w) {
                    uint64_t m = cand[w];
                    while (m) { rem.push_back((w << 6) + __builtin_ctzll(m)); m &= m - 1; }
                }
                if (rem.empty()) break;
                if ((int)clq.size() + (int)rem.size() <= best_clq.load(memory_order_relaxed)) break;

                int pick = rem[0];
                if (rem.size() <= 80) {
                    // Exact internal degree scoring + small noise
                    int best_s = -1;
                    for (int u : rem) {
                        const uint64_t* ru = &adj_ok[(size_t)u * W];
                        int sc = 0;
                        for (int w = 0; w < W; ++w) sc += __builtin_popcountll(ru[w] & cand[w]);
                        int noisy = sc * 4 + (int)(rng() & 7);
                        if (noisy > best_s) { best_s = noisy; pick = u; }
                    }
                } else {
                    // Sample 24 candidates and pick best internal degree
                    int best_s = -1;
                    for (int s = 0; s < 24; ++s) {
                        int u = rem[rng() % rem.size()];
                        const uint64_t* ru = &adj_ok[(size_t)u * W];
                        int sc = 0;
                        for (int w = 0; w < W; ++w) sc += __builtin_popcountll(ru[w] & cand[w]);
                        if (sc > best_s) { best_s = sc; pick = u; }
                    }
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
                    cout << "  [T" << tid << " it=" << iter << "] NEW BEST A_U(8, 5) >= " << (clq.size() + 1) << "\n" << flush;
                }
            }
        }
    };

    vector<thread> ths;
    for (int t = 0; t < 8; ++t) ths.emplace_back(search_worker, t);
    for (auto& th : ths) th.join();

    // Verify!
    vector<array<uint8_t, 8>> code;
    code.push_back({0,1,2,3,4,5,6,7});
    for (int u : best_verts) code.push_back(R[u]);
    bool ok = true;
    int min_d = 8;
    for (size_t i = 0; i < code.size(); ++i) {
        array<uint8_t, 8> inv;
        for (int k = 0; k < 8; ++k) inv[code[i][k]] = (uint8_t)k;
        for (size_t j = i + 1; j < code.size(); ++j) {
            int dd = 8 - lcs_perm(inv.data(), code[j].data(), 8);
            min_d = min(min_d, dd);
            if (dd < 5) ok = false;
        }
    }
    cout << "FINAL A_U(8, 5) >= " << code.size() << " (min_d=" << min_d << ", verified=" << ok << ")\n";
    if (ok) {
        ofstream fout("data/code_8_5.txt");
        for (auto& p : code) {
            for (int k = 0; k < 8; ++k) fout << (int)p[k] << (k == 7 ? '\n' : ' ');
        }
    }
    return 0;
}
