#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

// Compute LIS of a permutation of length n (n <= 12) in O(n log n) or O(n^2) ultra-fast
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

// Compute LCS(a, b) = LIS(a^{-1} o b) where a, b are permutations of 0..n-1
// Specifically, inv_a[a[i]] = i, then sequence seq[i] = inv_a[b[i]] has LIS = LCS(a, b).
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

// Check ball sizes in Ulam metric for n = 4..9
void print_ball_sizes(int n) {
    vector<uint8_t> p(n);
    iota(p.begin(), p.end(), 0);
    vector<long long> cnt(n, 0);
    long long total = 0;
    do {
        int d = n - lis_len(p.data(), n);
        cnt[d]++;
        total++;
    } while (next_permutation(p.begin(), p.end()));
    cout << "n=" << n << " (|S_n|=" << total << "): dist counts:";
    long long cum = 0;
    for (int d = 0; d < n; ++d) {
        cum += cnt[d];
        cout << " d=" << d << ":" << cnt[d] << "(B=" << cum << ")";
    }
    cout << "\n";
}

// Fast exact / heuristic max independent set probe for small S_n (n <= 7)
void probe_ulam_n7_d3() {
    const int n = 7;
    const int N = 5040;
    const int max_lcs = 4; // d >= 3 <=> LCS <= 4

    vector<array<uint8_t, 7>> perms(N);
    vector<array<uint8_t, 7>> invs(N);
    {
        array<uint8_t, 7> p = {0,1,2,3,4,5,6};
        int idx = 0;
        do {
            perms[idx] = p;
            for (int i = 0; i < n; ++i) invs[idx][p[i]] = i;
            ++idx;
        } while (next_permutation(p.begin(), p.end()));
    }

    // Build bitset adjacency of conflict graph (conflict iff LCS >= 5, i.e. d_U <= 2)
    // Wait: degree of d_U <= 2 in S_7! Let's compute it.
    const int W = (N + 63) / 64; // 79 words
    vector<vector<uint64_t>> conf(N, vector<uint64_t>(W, 0));
    vector<vector<int>> adj(N);
    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            if (lcs_perm(invs[i].data(), perms[j].data(), n) > max_lcs) {
                conf[i][j >> 6] |= (1ULL << (j & 63));
                conf[j][i >> 6] |= (1ULL << (i & 63));
                adj[i].push_back(j);
                adj[j].push_back(i);
            }
        }
    }
    cout << "\nS_7, d=3 (LCS<=4): N=" << N << ", degree=" << adj[0].size() << "\n";

    // Fast randomized iterated local search (1-swap + 2-for-1 swap / plateau moves)
    mt19937_64 rng(42);
    int best_sz = 0;
    vector<int> best_code;

    auto t0 = chrono::steady_clock::now();
    for (int restart = 0; restart < 200; ++restart) {
        // Greedy start with random tie-breaking, always include vertex 0 by vertex-transitivity
        vector<int> deg_in_code(N, 0);
        vector<uint8_t> in_code(N, 0);
        vector<int> code;
        auto add_v = [&](int v) {
            in_code[v] = 1;
            code.push_back(v);
            for (int u : adj[v]) deg_in_code[u]++;
        };
        auto rem_v = [&](int idx_in_code) {
            int v = code[idx_in_code];
            in_code[v] = 0;
            code[idx_in_code] = code.back();
            code.pop_back();
            for (int u : adj[v]) deg_in_code[u]--;
        };

        add_v(0);
        vector<int> order(N);
        iota(order.begin(), order.end(), 0);
        shuffle(order.begin(), order.end(), rng);
        for (int v : order) {
            if (!in_code[v] && deg_in_code[v] == 0) add_v(v);
        }

        // Plateau + 1-out, 2-in local search
        int no_imp = 0;
        for (int step = 0; step < 4000 && no_imp < 800; ++step) {
            // Find any free vertex
            bool added = false;
            for (int v = 0; v < N; ++v) {
                if (!in_code[v] && deg_in_code[v] == 0) {
                    add_v(v);
                    added = true;
                    no_imp = 0;
                }
            }
            if (added) continue;

            // Find all vertices with deg_in_code == 1 (tight vertices), grouped by their unique blocker
            vector<vector<int>> tight_by_blocker(code.size());
            // map vertex -> pos in code
            // Since code.size() ~ 70, faster to iterate tight vertices directly
            vector<int> pos_in_code(N, -1);
            for (int i = 0; i < (int)code.size(); ++i) pos_in_code[code[i]] = i;

            int found_imp = -1;
            int imp_u1 = -1, imp_u2 = -1;
            vector<pair<int,int>> swaps; // (blocker_pos, tight_v)
            for (int v = 0; v < N; ++v) {
                if (!in_code[v] && deg_in_code[v] == 1) {
                    // Find unique blocker in code
                    int bpos = -1;
                    for (int u : adj[v]) {
                        if (in_code[u]) { bpos = pos_in_code[u]; break; }
                    }
                    if (bpos >= 0) {
                        for (int prev : tight_by_blocker[bpos]) {
                            // Check if prev and v are non-adjacent
                            if (!((conf[prev][v >> 6] >> (v & 63)) & 1ULL)) {
                                found_imp = bpos;
                                imp_u1 = prev;
                                imp_u2 = v;
                                break;
                            }
                        }
                        if (found_imp >= 0) break;
                        tight_by_blocker[bpos].push_back(v);
                        swaps.push_back({bpos, v});
                    }
                }
            }
            if (found_imp >= 0) {
                rem_v(found_imp);
                add_v(imp_u1);
                add_v(imp_u2);
                no_imp = 0;
            } else if (!swaps.empty()) {
                // Random plateau (1,1) swap
                auto [bpos, v] = swaps[rng() % swaps.size()];
                rem_v(bpos);
                add_v(v);
                no_imp++;
            } else {
                // Perturb: drop 2 random codewords and greedily refill
                if (code.size() > 2) {
                    rem_v(rng() % code.size());
                    rem_v(rng() % code.size());
                    shuffle(order.begin(), order.end(), rng);
                    for (int v : order) {
                        if (!in_code[v] && deg_in_code[v] == 0) add_v(v);
                    }
                }
                no_imp += 10;
            }
        }
        if ((int)code.size() > best_sz) {
            best_sz = (int)code.size();
            best_code = code;
            cout << "  [restart " << restart << "] NEW BEST A_U(7,3) >= " << best_sz << "\n" << flush;
        }
    }
    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    // Independently verify best_code
    bool ok = true;
    for (int i = 0; i < (int)best_code.size(); ++i) {
        for (int j = i + 1; j < (int)best_code.size(); ++j) {
            if (lcs_perm(invs[best_code[i]].data(), perms[best_code[j]].data(), n) > max_lcs) ok = false;
        }
    }
    cout << "Probe finished in " << sec << "s. Best A_U(7,3) >= " << best_sz << " (verified=" << ok << ")\n";
}

int main() {
    for (int n = 4; n <= 8; ++n) print_ball_sizes(n);
    probe_ulam_n7_d3();
    return 0;
}
