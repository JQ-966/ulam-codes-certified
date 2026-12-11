#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <vector>

using namespace std;
using Perm = vector<uint8_t>;

inline Perm compose(const Perm& a, const Perm& b) {
    int n = (int)a.size(); Perm c(n);
    for (int i = 0; i < n; ++i) c[i] = a[b[i]];
    return c;
}
inline Perm invert(const Perm& a) {
    int n = (int)a.size(); Perm inv(n);
    for (int i = 0; i < n; ++i) inv[a[i]] = (uint8_t)i;
    return inv;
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
vector<Perm> gen_subgroup(int n, const vector<Perm>& gens) {
    Perm id(n); iota(id.begin(), id.end(), 0);
    set<Perm> seen; queue<Perm> q; seen.insert(id); q.push(id);
    while (!q.empty()) {
        Perm cur = q.front(); q.pop();
        for (const auto& g : gens) {
            Perm nxt = compose(g, cur);
            if (seen.insert(nxt).second) q.push(nxt);
        }
    }
    return vector<Perm>(seen.begin(), seen.end());
}
Perm from_cycles(int n, const vector<vector<int>>& cycs) {
    Perm p(n); iota(p.begin(), p.end(), 0);
    for (const auto& c : cycs)
        for (size_t i = 0; i < c.size(); ++i) p[c[i]] = (uint8_t)c[(i + 1) % c.size()];
    return p;
}

// 1. Seeded + Unfrozen Breakout Local Search (BLS) on FULL S_n graph for (7, 3), (8, 4), (8, 3), (8, 5)!
// First finds the best coset code for a given subgroup H, then UNFREEZES it on the FULL graph S_n
// with tabu-guided (1,2)-swaps, plateau walks, and perturbation kicks!
vector<Perm> build_coset_seed(int n, int d_min, const vector<Perm>& H, int restarts = 120, int steps = 3000) {
    int max_lcs = n - d_min, m = (int)H.size();
    int N = 1; for (int i = 2; i <= n; ++i) N *= i;
    vector<int> fact(n + 1, 1); for (int i = 2; i <= n; ++i) fact[i] = fact[i - 1] * i;
    auto perm_rank = [&](const Perm& p) {
        int r = 0;
        for (int i = 0; i < n; ++i) { int sm = 0; for (int j = i + 1; j < n; ++j) if (p[j] < p[i]) sm++; r += sm * fact[n - 1 - i]; }
        return r;
    };
    vector<uint8_t> vis(N, 0);
    vector<Perm> reps, rep_invs;
    Perm p(n); iota(p.begin(), p.end(), 0);
    int r_idx = 0;
    do {
        if (!vis[r_idx]) {
            Perm inv_p = invert(p); bool ok = true;
            for (const auto& h : H) {
                Perm hp = compose(h, p); vis[perm_rank(hp)] = 1;
                if (ok && hp != p && lcs_perm(inv_p.data(), hp.data(), n) > max_lcs) ok = false;
            }
            if (ok) { reps.push_back(p); rep_invs.push_back(inv_p); }
        }
        ++r_idx;
    } while (next_permutation(p.begin(), p.end()));
    int V = (int)reps.size();
    if (V == 0) return {};
    vector<vector<Perm>> orbits(V);
    for (int i = 0; i < V; ++i) for (const auto& h : H) orbits[i].push_back(compose(h, reps[i]));
    int W = (V + 63) / 64;
    vector<uint64_t> conf((size_t)V * W, 0ULL);
    vector<vector<int>> adj(V);
    for (int i = 0; i < V; ++i) {
        const uint8_t* inv_i = rep_invs[i].data();
        for (int j = i + 1; j < V; ++j) {
            bool conflict = false;
            for (int k = 0; k < m; ++k) if (lcs_perm(inv_i, orbits[j][k].data(), n) > max_lcs) { conflict = true; break; }
            if (conflict) {
                conf[(size_t)i * W + (j >> 6)] |= (1ULL << (j & 63));
                conf[(size_t)j * W + (i >> 6)] |= (1ULL << (i & 63));
                adj[i].push_back(j); adj[j].push_back(i);
            }
        }
    }
    mt19937_64 rng(54321ULL + 131 * n + 17 * d_min + m);
    vector<int> deg_in(V), pos_in(V), bxor(V), order(V);
    vector<uint8_t> in_c(V);
    iota(order.begin(), order.end(), 0);
    int best_r = 0; vector<int> best_sel;
    for (int r = 0; r < restarts; ++r) {
        fill(deg_in.begin(), deg_in.end(), 0); fill(in_c.begin(), in_c.end(), 0);
        fill(pos_in.begin(), pos_in.end(), -1); fill(bxor.begin(), bxor.end(), 0);
        vector<int> sel;
        auto add_v = [&](int v) { in_c[v]=1; pos_in[v]=(int)sel.size(); sel.push_back(v); for (int u:adj[v]){deg_in[u]++; bxor[u]^=v;} };
        auto rem_v = [&](int idx) { int v=sel[idx], last=sel.back(); sel[idx]=last; pos_in[last]=idx; sel.pop_back(); in_c[v]=0; pos_in[v]=-1; for (int u:adj[v]){deg_in[u]--; bxor[u]^=v;} };
        shuffle(order.begin(), order.end(), rng);
        for (int v : order) if (!in_c[v] && deg_in[v] == 0) add_v(v);
        int no_imp = 0;
        for (int st = 0; st < steps && no_imp < 500; ++st) {
            vector<int> free_v; int cs = (int)sel.size();
            vector<vector<int>> tight(cs); vector<pair<int,int>> swaps;
            int imp_b = -1, u1 = -1, u2 = -1;
            for (int v = 0; v < V; ++v) {
                if (in_c[v]) continue;
                if (deg_in[v] == 0) free_v.push_back(v);
                else if (deg_in[v] == 1 && imp_b < 0) {
                    int bpos = pos_in[bxor[v]]; const uint64_t* rv = &conf[(size_t)v * W];
                    for (int prev : tight[bpos]) if (!((rv[prev >> 6] >> (prev & 63)) & 1ULL)) { imp_b = bpos; u1 = prev; u2 = v; break; }
                    tight[bpos].push_back(v); swaps.push_back({bpos, v});
                }
            }
            if (!free_v.empty()) { add_v(free_v[rng() % free_v.size()]); no_imp = 0; }
            else if (imp_b >= 0) { rem_v(imp_b); add_v(u1); add_v(u2); no_imp = 0; }
            else if (!swaps.empty()) { auto [bp, v] = swaps[rng() % swaps.size()]; rem_v(bp); add_v(v); no_imp++; }
            else {
                if (sel.size() > 1) {
                    rem_v(rng() % sel.size()); if (sel.size() > 1) rem_v(rng() % sel.size());
                    shuffle(order.begin(), order.end(), rng);
                    for (int v : order) if (!in_c[v] && deg_in[v] == 0) add_v(v);
                }
                no_imp += 15;
            }
            if ((int)sel.size() > best_r) { best_r = (int)sel.size(); best_sel = sel; }
        }
    }
    vector<Perm> code;
    for (int idx : best_sel) for (const auto& q : orbits[idx]) code.push_back(q);
    return code;
}

void unfreeze_and_polish(int n, int d_min, const vector<Perm>& seed, int n_threads, int max_steps, const string& out_file) {
    int max_lcs = n - d_min;
    int N = 1; for (int i = 2; i <= n; ++i) N *= i;
    vector<array<uint8_t, 8>> perms(N), invs(N);
    vector<int> fact(n + 1, 1); for (int i = 2; i <= n; ++i) fact[i] = fact[i - 1] * i;
    auto perm_rank = [&](const Perm& p) {
        int r = 0;
        for (int i = 0; i < n; ++i) { int sm = 0; for (int j = i + 1; j < n; ++j) if (p[j] < p[i]) sm++; r += sm * fact[n - 1 - i]; }
        return r;
    };
    {
        array<uint8_t, 8> p{}; for (int i = 0; i < n; ++i) p[i] = (uint8_t)i;
        int idx = 0;
        do {
            perms[idx] = p; for (int i = 0; i < n; ++i) invs[idx][p[i]] = (uint8_t)i; ++idx;
        } while (next_permutation(p.begin(), p.begin() + n));
    }

    int W = (N + 63) / 64;
    vector<uint64_t> conf((size_t)N * W, 0ULL);
    vector<int> deg(N, 0);
    {
        vector<thread> ths; atomic<int> next_i{0};
        for (int t = 0; t < n_threads; ++t) ths.emplace_back([&]() {
            while (true) {
                int i = next_i.fetch_add(1); if (i >= N) break;
                uint64_t* row = &conf[(size_t)i * W]; const uint8_t* inv_i = invs[i].data(); int cnt = 0;
                for (int j = 0; j < N; ++j) if (j != i && lcs_perm(inv_i, perms[j].data(), n) > max_lcs) { row[j >> 6] |= (1ULL << (j & 63)); ++cnt; }
                deg[i] = cnt;
            }
        });
        for (auto& th : ths) th.join();
    }
    bool use_adj = (deg[0] <= 1200);
    vector<vector<int>> adj;
    if (use_adj) {
        adj.resize(N);
        for (int i = 0; i < N; ++i) {
            adj[i].reserve(deg[i]); const uint64_t* row = &conf[(size_t)i * W];
            for (int w = 0; w < W; ++w) { uint64_t m = row[w]; while (m) { adj[i].push_back((w << 6) + __builtin_ctzll(m)); m &= m - 1; } }
        }
    }

    vector<int> seed_idx;
    for (const auto& q : seed) seed_idx.push_back(perm_rank(q));

    atomic<int> best_sz{(int)seed_idx.size()};
    mutex mtx;
    vector<int> best_code = seed_idx;
    cout << "=== UNFREEZE (" << n << "," << d_min << ") starting from seed size=" << seed_idx.size() << " ===\n" << flush;

    auto worker = [&](int tid) {
        mt19937_64 rng(998244353ULL * (tid + 1) + 17 * n + 31 * d_min);
        vector<int> deg_in(N, 0), pos_in(N, -1), bxor(N, 0), tabu(N, 0), order(N);
        vector<uint8_t> in_c(N, 0);
        iota(order.begin(), order.end(), 0);
        vector<int> code; code.reserve(1024);

        auto add_v = [&](int v) {
            in_c[v] = 1; pos_in[v] = (int)code.size(); code.push_back(v);
            if (use_adj) { for (int u : adj[v]) { deg_in[u]++; bxor[u] ^= v; } }
            else {
                const uint64_t* r = &conf[(size_t)v * W];
                for (int w = 0; w < W; ++w) { uint64_t m = r[w]; while (m) { int u = (w << 6) + __builtin_ctzll(m); deg_in[u]++; bxor[u] ^= v; m &= m - 1; } }
            }
        };
        auto rem_v = [&](int idx) {
            int v = code[idx], last = code.back(); code[idx] = last; pos_in[last] = idx; code.pop_back();
            in_c[v] = 0; pos_in[v] = -1;
            if (use_adj) { for (int u : adj[v]) { deg_in[u]--; bxor[u] ^= v; } }
            else {
                const uint64_t* r = &conf[(size_t)v * W];
                for (int w = 0; w < W; ++w) { uint64_t m = r[w]; while (m) { int u = (w << 6) + __builtin_ctzll(m); deg_in[u]--; bxor[u] ^= v; m &= m - 1; } }
            }
        };

        // Load seed
        for (int v : seed_idx) add_v(v);
        // Check if any free vertices exist immediately!
        for (int v = 0; v < N; ++v) if (!in_c[v] && deg_in[v] == 0) add_v(v);

        int no_imp = 0;
        vector<vector<int>> tight;
        vector<pair<int,int>> swaps, non_tabu_swaps;
        vector<int> free_v;

        for (int st = 1; st <= max_steps; ++st) {
            free_v.clear(); swaps.clear(); non_tabu_swaps.clear();
            int cs = (int)code.size();
            if ((int)tight.size() < cs) tight.resize(cs);
            for (int i = 0; i < cs; ++i) tight[i].clear();

            int imp_b = -1, u1 = -1, u2 = -1;
            for (int v = 0; v < N; ++v) {
                if (in_c[v]) continue;
                int di = deg_in[v];
                if (di == 0) free_v.push_back(v);
                else if (di == 1 && imp_b < 0) {
                    int bpos = pos_in[bxor[v]];
                    const uint64_t* rv = &conf[(size_t)v * W];
                    for (int prev : tight[bpos]) {
                        if (!((rv[prev >> 6] >> (prev & 63)) & 1ULL)) { imp_b = bpos; u1 = prev; u2 = v; break; }
                    }
                    tight[bpos].push_back(v);
                    swaps.push_back({bpos, v});
                    if (tabu[v] <= st) non_tabu_swaps.push_back({bpos, v});
                }
            }

            if (!free_v.empty()) {
                add_v(free_v[rng() % free_v.size()]);
                no_imp = 0;
            } else if (imp_b >= 0) {
                int old_v = code[imp_b];
                rem_v(imp_b);
                tabu[old_v] = st + 7 + (int)(rng() % 10);
                add_v(u1); add_v(u2);
                no_imp = 0;
            } else if (!non_tabu_swaps.empty() || !swaps.empty()) {
                auto& pool = !non_tabu_swaps.empty() ? non_tabu_swaps : swaps;
                auto [bp, v] = pool[rng() % pool.size()];
                int old_v = code[bp];
                rem_v(bp);
                tabu[old_v] = st + 10 + (int)(rng() % 15);
                add_v(v);
                no_imp++;
            } else {
                // Perturb: kick k codewords and refill
                int k = 2 + (int)(rng() % 4);
                for (int t = 0; t < k && code.size() > 2; ++t) {
                    int idx = rng() % code.size();
                    tabu[code[idx]] = st + 12;
                    rem_v(idx);
                }
                shuffle(order.begin(), order.end(), rng);
                for (int v : order) if (!in_c[v] && deg_in[v] == 0) add_v(v);
                no_imp += 20;
            }

            if ((int)code.size() > best_sz.load(memory_order_relaxed)) {
                lock_guard<mutex> lk(mtx);
                if ((int)code.size() > best_sz.load()) {
                    best_sz.store((int)code.size());
                    best_code = code;
                    cout << "  [T" << tid << " st=" << st << "] *** NEW RECORD A_U(" << n << "," << d_min
                         << ") >= " << code.size() << " ***\n" << flush;
                }
            }

            // Breakout perturbation if stuck on plateau for a while
            if (no_imp > 300) {
                no_imp = 0;
                // Occasionally reload global best and kick 3..6 vertices
                if ((rng() & 3) == 0) {
                    vector<int> snap;
                    { lock_guard<mutex> lk(mtx); snap = best_code; }
                    while (!code.empty()) rem_v((int)code.size() - 1);
                    for (int v : snap) add_v(v);
                }
                int k = 3 + (int)(rng() % 4);
                for (int t = 0; t < k && code.size() > 3; ++t) {
                    int idx = rng() % code.size();
                    tabu[code[idx]] = st + 15;
                    rem_v(idx);
                }
                shuffle(order.begin(), order.end(), rng);
                for (int v : order) if (!in_c[v] && deg_in[v] == 0) add_v(v);
            }
        }
    };

    vector<thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    // Verify & save!
    bool ok = true; int min_d = n;
    for (size_t i = 0; i < best_code.size(); ++i)
        for (size_t j = i + 1; j < best_code.size(); ++j) {
            int dd = n - lcs_perm(invs[best_code[i]].data(), perms[best_code[j]].data(), n);
            min_d = min(min_d, dd);
            if (dd < d_min) ok = false;
        }
    cout << "FINAL POLISHED A_U(" << n << "," << d_min << ") >= " << best_code.size()
         << " (min_d=" << min_d << ", verified=" << ok << ")\n\n" << flush;
    if (ok && !out_file.empty()) {
        ofstream fout(out_file);
        for (int v : best_code) {
            for (int k = 0; k < n; ++k) fout << (int)perms[v][k] << (k == n - 1 ? '\n' : ' ');
        }
    }
}

int main() {
    // 1. Seed & Polish A_U(7, 3) from A4_6 (size 72!)
    auto A4_6 = gen_subgroup(7, {from_cycles(7, {{0,1,2},{3,4,5}}), from_cycles(7, {{0,3},{1,4}})});
    auto seed73 = build_coset_seed(7, 3, A4_6, 100, 2000);
    unfreeze_and_polish(7, 3, seed73, 8, 12000, "data/code_7_3.txt");

    // 2. Seed & Polish A_U(8, 4) from D8 (size 48!)
    auto D8 = gen_subgroup(8, {from_cycles(8, {{0,1,2,3,4,5,6,7}}), from_cycles(8, {{0,7},{1,6},{2,5},{3,4}})});
    auto seed84 = build_coset_seed(8, 4, D8, 80, 2000);
    unfreeze_and_polish(8, 4, seed84, 8, 4000, "data/code_8_4.txt");

    // 3. Seed & Polish A_U(8, 3) from HolC8 (size 384!)
    auto HolC8 = gen_subgroup(8, {from_cycles(8, {{0,1,2,3,4,5,6,7}}), from_cycles(8, {{1,3},{5,7}}), from_cycles(8, {{1,5},{3,7}})});
    auto seed83 = build_coset_seed(8, 3, HolC8, 80, 2000);
    unfreeze_and_polish(8, 3, seed83, 8, 3000, "data/code_8_3.txt");
    return 0;
}
