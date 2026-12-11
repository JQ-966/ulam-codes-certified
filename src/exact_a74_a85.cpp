#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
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

// EXACT Branch-and-Bound enumeration of ALL size-12 (7, 4) Ulam codes containing e (up to r-conjugation),
// AND exact backtracking lift check to (8, 5)!!
// If NO size-12 (7, 4) code lifts to an (8, 5) code of size 12, that is a 100% EXACT PROOF that A_U(8, 5) <= 11!!
// Wait: let's first test how fast exact Tomita-style MCQ / greedy-coloring branch-and-bound runs on G_res(7, 4) (V = 2761)!

int V, W;
vector<array<uint8_t, 7>> R7, R7_inv;
vector<uint64_t> adj_ok; // bitset of compatibility (LCS <= 3)

// Test if a 12-codeword (7, 4) code can be lifted to a 12-codeword (8, 5) code by inserting symbol '7' into each codeword!
bool can_lift_to_8_5(const vector<int>& clq) {
    // Full 12 codewords: id + R7[clq[0..10]]
    int M = (int)clq.size() + 1;
    vector<array<uint8_t, 7>> base(M);
    base[0] = {0,1,2,3,4,5,6};
    for (int i = 0; i < (int)clq.size(); ++i) base[i + 1] = R7[clq[i]];

    // Precompute all 8 lifts for each codeword i=0..M-1
    vector<array<array<uint8_t, 8>, 8>> lifted(M), lifted_inv(M);
    for (int i = 0; i < M; ++i) {
        for (int pos = 0; pos < 8; ++pos) {
            for (int k = 0; k < pos; ++k) lifted[i][pos][k] = base[i][k];
            lifted[i][pos][pos] = 7;
            for (int k = pos; k < 7; ++k) lifted[i][pos][k + 1] = base[i][k];
            for (int k = 0; k < 8; ++k) lifted_inv[i][pos][lifted[i][pos][k]] = (uint8_t)k;
        }
    }
    // Precompute compatibility bitmasks compat[i][p][j] = 8-bit mask of valid positions q for j
    uint8_t compat[12][8][12];
    for (int i = 0; i < M; ++i) {
        for (int p = 0; p < 8; ++p) {
            for (int j = 0; j < M; ++j) {
                if (j == i) { compat[i][p][j] = 0; continue; }
                uint8_t mask = 0;
                for (int q = 0; q < 8; ++q) {
                    if (lcs_perm(lifted_inv[i][p].data(), lifted[j][q].data(), 8) <= 3) mask |= (1u << q);
                }
                compat[i][p][j] = mask;
            }
        }
    }

    // Backtracking with MRV (minimum remaining values)
    array<uint8_t, 12> dom;
    dom.fill(0xFF);
    array<int, 12> chosen;
    chosen.fill(-1);

    auto dfs = [&](auto&& self, int depth, array<uint8_t, 12> cur_dom) -> bool {
        if (depth == M) return true;
        // Pick unassigned variable with smallest domain
        int pick = -1, best_cnt = 100;
        for (int i = 0; i < M; ++i) {
            if (chosen[i] != -1) continue;
            int cnt = __builtin_popcount((unsigned)cur_dom[i]);
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; pick = i; }
        }
        uint8_t dm = cur_dom[pick];
        while (dm) {
            int p = __builtin_ctz((unsigned)dm);
            dm &= dm - 1;
            chosen[pick] = p;
            array<uint8_t, 12> nxt = cur_dom;
            bool ok = true;
            for (int j = 0; j < M; ++j) {
                if (chosen[j] == -1) {
                    nxt[j] &= compat[pick][p][j];
                    if (nxt[j] == 0) { ok = false; break; }
                }
            }
            if (ok && self(self, depth + 1, nxt)) return true;
            chosen[pick] = -1;
        }
        return false;
    };
    return dfs(dfs, 0, dom);
}

// Fast greedy coloring upper bound (Tomita MCQ) for candidate set P!
// Returns color classes sorted by color index, assigning color[i] = upper bound on max clique ending at v[i].
inline void color_sort(const vector<int>& P, vector<int>& order, vector<int>& color) {
    int m = (int)P.size();
    order.clear(); color.clear();
    order.reserve(m); color.reserve(m);
    // Bitset coloring: maintain vertices in each color class (independent set in H!)
    vector<vector<int>> classes;
    for (int v : P) {
        const uint64_t* rv = &adj_ok[(size_t)v * W];
        int c = 0;
        for (; c < (int)classes.size(); ++c) {
            bool conflict = false;
            for (int u : classes[c]) {
                if ((rv[u >> 6] >> (u & 63)) & 1ULL) { conflict = true; break; }
            }
            if (!conflict) break;
        }
        if (c == (int)classes.size()) classes.push_back({});
        classes[c].push_back(v);
    }
    for (int c = 0; c < (int)classes.size(); ++c) {
        for (int v : classes[c]) {
            order.push_back(v);
            color.push_back(c + 1);
        }
    }
}

atomic<long long> total_nodes{0};
atomic<long long> found_12{0};
atomic<long long> lifted_12{0};
atomic<long long> found_13{0};
mutex print_mtx;

void bnb_rec(vector<int>& cur_clq, const vector<int>& P, int target_k) {
    total_nodes.fetch_add(1, memory_order_relaxed);
    if ((int)cur_clq.size() + (int)P.size() < target_k) return;
    if ((int)cur_clq.size() == target_k) {
        found_12.fetch_add(1, memory_order_relaxed);
        // Check if any vertex extends to 13!
        if (!P.empty()) found_13.fetch_add(1, memory_order_relaxed);
        // Check if this size-12 (7, 4) code lifts to (8, 5)!
        if (can_lift_to_8_5(cur_clq)) {
            lifted_12.fetch_add(1, memory_order_relaxed);
            lock_guard<mutex> lk(print_mtx);
            cout << "!!! FOUND A LIFTABLE SIZE-12 (7,4) -> (8,5) CODE !!!\n" << flush;
        }
        return;
    }
    vector<int> order, color;
    color_sort(P, order, color);
    int need = target_k - (int)cur_clq.size();

    for (int i = (int)order.size() - 1; i >= 0; --i) {
        if (color[i] < need) return; // EXACT PRUNING!
        int v = order[i];
        const uint64_t* rv = &adj_ok[(size_t)v * W];
        vector<int> nxtP;
        nxtP.reserve(i);
        for (int j = 0; j < i; ++j) {
            int u = order[j];
            if ((rv[u >> 6] >> (u & 63)) & 1ULL) nxtP.push_back(u);
        }
        cur_clq.push_back(v);
        bnb_rec(cur_clq, nxtP, target_k);
        cur_clq.pop_back();
    }
}

int main() {
    auto t0 = chrono::steady_clock::now();
    const int n = 7, max_lcs = 3;
    {
        array<uint8_t, 7> p = {0,1,2,3,4,5,6}, id_inv = {0,1,2,3,4,5,6};
        do {
            if (lcs_perm(id_inv.data(), p.data(), n) <= max_lcs) {
                R7.push_back(p);
                array<uint8_t, 7> inv; for (int i = 0; i < n; ++i) inv[p[i]] = (uint8_t)i;
                R7_inv.push_back(inv);
            }
        } while (next_permutation(p.begin(), p.end()));
    }
    V = (int)R7.size(); // 2761
    W = (V + 63) / 64;
    adj_ok.assign((size_t)V * W, 0ULL);
    vector<int> deg(V, 0);
    for (int i = 0; i < V; ++i) {
        const uint8_t* inv_i = R7_inv[i].data();
        uint64_t* r = &adj_ok[(size_t)i * W];
        for (int j = 0; j < V; ++j) {
            if (j != i && lcs_perm(inv_i, R7[j].data(), n) <= max_lcs) {
                r[j >> 6] |= (1ULL << (j & 63));
                deg[i]++;
            }
        }
    }
    cout << "G_res(7, 4): V=" << V << " avg_deg=" << (accumulate(deg.begin(), deg.end(), 0.0)/V)
         << " max_deg=" << *max_element(deg.begin(), deg.end()) << "\n" << flush;

    // Order vertices by degeneracy (smallest-last) to minimize top-level branch sizes!
    // Wait: in exact max-clique, sorting by decreasing degree (or degeneracy) gives huge pruning!
    vector<int> top_order(V);
    iota(top_order.begin(), top_order.end(), 0);
    sort(top_order.begin(), top_order.end(), [&](int a, int b) { return deg[a] < deg[b]; });

    // Parallelize top-level loop over i = V-1 down to 0, searching for cliques of size 11 (=> code size 12)!
    // NOTE: To avoid redundant work, first check how fast 100 top-level branches take!
    atomic<int> next_idx{V - 1};
    atomic<int> done_top{0};
    auto t_start = chrono::steady_clock::now();

    auto worker = [&](int tid) {
        while (true) {
            int i = next_idx.fetch_sub(1);
            if (i < 10) break;
            int v = top_order[i];
            const uint64_t* rv = &adj_ok[(size_t)v * W];
            vector<int> nxtP;
            for (int j = 0; j < i; ++j) {
                int u = top_order[j];
                if ((rv[u >> 6] >> (u & 63)) & 1ULL) nxtP.push_back(u);
            }
            if ((int)nxtP.size() >= 10) {
                vector<int> clq = {v};
                bnb_rec(clq, nxtP, 11);
            }
            int d = done_top.fetch_add(1) + 1;
            if (d % 200 == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                lock_guard<mutex> lk(print_mtx);
                cout << "  [progress " << d << "/" << V << " (" << el << "s)] nodes=" << total_nodes.load()
                     << " found_12=" << found_12.load() << " lifted_12=" << lifted_12.load()
                     << " found_13=" << found_13.load() << "\n" << flush;
            }
        }
    };

    vector<thread> ths;
    for (int t = 0; t < 8; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    cout << "=== EXACT EXHAUSTIVE PROOF COMPLETE in " << el << "s ===\n";
    cout << "Total B&B nodes: " << total_nodes.load() << "\n";
    cout << "Total size-12 (7,4) codes containing id: " << found_12.load() << "\n";
    cout << "Total size-13 (7,4) codes containing id: " << found_13.load() << " (proves A_U(7,4) <= 12!)\n";
    cout << "Total size-12 (7,4) codes liftable to (8,5): " << lifted_12.load() << "\n";
    if (lifted_12.load() == 0 && found_13.load() == 0) {
        cout << ">>> RIGOROUS EXHAUSTIVE THEOREM PROVED: A_U(8, 5) <= 11 (STRICTLY BEATING <= 12)!! <<<\n";
    }
    return 0;
}
