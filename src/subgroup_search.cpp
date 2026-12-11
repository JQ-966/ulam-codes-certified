#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <vector>

using namespace std;

using Perm = vector<uint8_t>;

inline Perm compose(const Perm& a, const Perm& b) {
    int n = (int)a.size();
    Perm c(n);
    for (int i = 0; i < n; ++i) c[i] = a[b[i]];
    return c;
}

inline Perm invert(const Perm& a) {
    int n = (int)a.size();
    Perm inv(n);
    for (int i = 0; i < n; ++i) inv[a[i]] = (uint8_t)i;
    return inv;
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

// Generate subgroup from generators via BFS
vector<Perm> gen_subgroup(int n, const vector<Perm>& gens) {
    Perm id(n); iota(id.begin(), id.end(), 0);
    set<Perm> seen;
    queue<Perm> q;
    seen.insert(id);
    q.push(id);
    while (!q.empty()) {
        Perm cur = q.front(); q.pop();
        for (const auto& g : gens) {
            Perm nxt = compose(g, cur);
            if (seen.insert(nxt).second) q.push(nxt);
        }
    }
    return vector<Perm>(seen.begin(), seen.end());
}

// Build subgroup from cycle notation string (e.g., {{0,1,2},{3,4}})
Perm from_cycles(int n, const vector<vector<int>>& cycs) {
    Perm p(n); iota(p.begin(), p.end(), 0);
    for (const auto& c : cycs) {
        for (size_t i = 0; i < c.size(); ++i)
            p[c[i]] = (uint8_t)c[(i + 1) % c.size()];
    }
    return p;
}

// Search maximum independent set in right-coset quotient graph S_n / H (for left action of H!)
// Every selected coset H*g contributes |H| codewords.
int search_coset_quotient(int n, int d_min, const string& name, const vector<Perm>& H,
                          int restarts = 80, int steps = 2000) {
    int max_lcs = n - d_min;
    int m = (int)H.size();
    int N = 1; for (int i = 2; i <= n; ++i) N *= i;

    // Enumerate all right cosets H*g: pick canonical representative = lex-smallest element in H*g
    // Actually faster: mark visited permutations using Lehmer rank!
    vector<int> fact(n + 1, 1);
    for (int i = 2; i <= n; ++i) fact[i] = fact[i - 1] * i;
    auto perm_rank = [&](const Perm& p) {
        int r = 0;
        for (int i = 0; i < n; ++i) {
            int smaller = 0;
            for (int j = i + 1; j < n; ++j) if (p[j] < p[i]) smaller++;
            r += smaller * fact[n - 1 - i];
        }
        return r;
    };

    vector<uint8_t> vis(N, 0);
    vector<Perm> reps;
    vector<Perm> rep_invs;

    Perm p(n); iota(p.begin(), p.end(), 0);
    int r_idx = 0;
    do {
        if (!vis[r_idx]) {
            // Mark entire right coset H * p, and simultaneously check internal distance!
            // Internal distance of H*p is min_{h != id in H} d_U(p, h*p) = min_{h != id} (n - LCS(p, h*p))
            Perm inv_p = invert(p);
            bool ok = true;
            for (const auto& h : H) {
                Perm hp = compose(h, p);
                vis[perm_rank(hp)] = 1;
                if (ok && hp != p) {
                    if (lcs_perm(inv_p.data(), hp.data(), n) > max_lcs) ok = false;
                }
            }
            if (ok) {
                reps.push_back(p);
                rep_invs.push_back(inv_p);
            }
        }
        ++r_idx;
    } while (next_permutation(p.begin(), p.end()));

    int V = (int)reps.size();
    if (V == 0) return 0;

    // If V is huge (> 6000), skip dense bitset build or only do quick greedy
    if (V > 6000) {
        cout << "  [" << name << " |H|=" << m << "] adm_cosets=" << V << " (skipping dense build)\n";
        return 0;
    }

    // Precompute H * reps[j] for fast pairwise coset compatibility check!
    // Two cosets H*g_i and H*g_j conflict iff exists h in H with LCS(g_i, h*g_j) > max_lcs!
    vector<vector<Perm>> orbits(V);
    for (int i = 0; i < V; ++i) {
        orbits[i].reserve(m);
        for (const auto& h : H) orbits[i].push_back(compose(h, reps[i]));
    }

    int W = (V + 63) / 64;
    vector<uint64_t> conf((size_t)V * W, 0ULL);
    vector<vector<int>> adj(V);
    for (int i = 0; i < V; ++i) {
        const uint8_t* inv_i = rep_invs[i].data();
        for (int j = i + 1; j < V; ++j) {
            bool conflict = false;
            for (int k = 0; k < m; ++k) {
                if (lcs_perm(inv_i, orbits[j][k].data(), n) > max_lcs) {
                    conflict = true; break;
                }
            }
            if (conflict) {
                conf[(size_t)i * W + (j >> 6)] |= (1ULL << (j & 63));
                conf[(size_t)j * W + (i >> 6)] |= (1ULL << (i & 63));
                adj[i].push_back(j);
                adj[j].push_back(i);
            }
        }
    }

    // Local search (1,2)-swap + plateau moves on quotient graph!
    mt19937_64 rng(99991ULL + 131 * n + 17 * d_min + m);
    vector<int> deg_in(V), pos_in(V), bxor(V), order(V);
    vector<uint8_t> in_c(V);
    iota(order.begin(), order.end(), 0);
    int best_r = 0;
    vector<int> best_sel;

    for (int r = 0; r < restarts; ++r) {
        fill(deg_in.begin(), deg_in.end(), 0);
        fill(in_c.begin(), in_c.end(), 0);
        fill(pos_in.begin(), pos_in.end(), -1);
        fill(bxor.begin(), bxor.end(), 0);
        vector<int> sel;
        auto add_v = [&](int v) {
            in_c[v] = 1; pos_in[v] = (int)sel.size(); sel.push_back(v);
            for (int u : adj[v]) { deg_in[u]++; bxor[u] ^= v; }
        };
        auto rem_v = [&](int idx) {
            int v = sel[idx], last = sel.back();
            sel[idx] = last; pos_in[last] = idx; sel.pop_back();
            in_c[v] = 0; pos_in[v] = -1;
            for (int u : adj[v]) { deg_in[u]--; bxor[u] ^= v; }
        };

        shuffle(order.begin(), order.end(), rng);
        for (int v : order) if (!in_c[v] && deg_in[v] == 0) add_v(v);

        int no_imp = 0;
        for (int st = 0; st < steps && no_imp < 350; ++st) {
            vector<int> free_v;
            int cs = (int)sel.size();
            vector<vector<int>> tight(cs);
            vector<pair<int,int>> swaps;
            int imp_b = -1, u1 = -1, u2 = -1;
            for (int v = 0; v < V; ++v) {
                if (in_c[v]) continue;
                if (deg_in[v] == 0) free_v.push_back(v);
                else if (deg_in[v] == 1 && imp_b < 0) {
                    int bpos = pos_in[bxor[v]];
                    const uint64_t* rv = &conf[(size_t)v * W];
                    for (int prev : tight[bpos]) {
                        if (!((rv[prev >> 6] >> (prev & 63)) & 1ULL)) {
                            imp_b = bpos; u1 = prev; u2 = v; break;
                        }
                    }
                    tight[bpos].push_back(v);
                    swaps.push_back({bpos, v});
                }
            }
            if (!free_v.empty()) { add_v(free_v[rng() % free_v.size()]); no_imp = 0; }
            else if (imp_b >= 0) { rem_v(imp_b); add_v(u1); add_v(u2); no_imp = 0; }
            else if (!swaps.empty()) { auto [bp, v] = swaps[rng() % swaps.size()]; rem_v(bp); add_v(v); no_imp++; }
            else {
                if (sel.size() > 1) {
                    rem_v(rng() % sel.size());
                    if (sel.size() > 1) rem_v(rng() % sel.size());
                    shuffle(order.begin(), order.end(), rng);
                    for (int v : order) if (!in_c[v] && deg_in[v] == 0) add_v(v);
                }
                no_imp += 15;
            }
            if ((int)sel.size() > best_r) { best_r = (int)sel.size(); best_sel = sel; }
        }
    }

    int total_sz = best_r * m;
    cout << "  [" << name << " |H|=" << m << "] adm=" << V
         << " best_cosets=" << best_r << " => CODE SIZE = " << total_sz << "\n" << flush;
    return total_sz;
}

int main() {
    cout << "================ S_7 (d=3, target > 65) ================\n";
    {
        int n = 7;
        vector<pair<string, vector<Perm>>> subs = {
            {"C2_(2,2,2)", gen_subgroup(n, {from_cycles(n, {{0,1},{2,3},{4,5}})})},
            {"C3_(3,3)",   gen_subgroup(n, {from_cycles(n, {{0,1,2},{3,4,5}})})},
            {"C4_(4,2)",   gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5}})})},
            {"C5",         gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4}})})},
            {"C6_(6)",     gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5}})})},
            {"C6_(3,2)",   gen_subgroup(n, {from_cycles(n, {{0,1,2},{3,4}})})},
            {"C7",         gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6}})})},
            {"V4_fixed3",  gen_subgroup(n, {from_cycles(n, {{0,1},{2,3}}), from_cycles(n, {{0,2},{1,3}})})},
            {"V4_reg6",    gen_subgroup(n, {from_cycles(n, {{0,1},{2,3},{4,5}}), from_cycles(n, {{0,2},{1,3}})})},
            {"S3_reg",     gen_subgroup(n, {from_cycles(n, {{0,1,2},{3,4,5}}), from_cycles(n, {{0,3},{1,5},{2,4}})})},
            {"D4_6",       gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5}}), from_cycles(n, {{0,3},{1,2},{4,5}})})},
            {"D5",         gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4}}), from_cycles(n, {{1,4},{2,3},{5,6}})})},
            {"D7",         gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6}}), from_cycles(n, {{1,6},{2,5},{3,4}})})},
            {"A4_6",       gen_subgroup(n, {from_cycles(n, {{0,1,2},{3,4,5}}), from_cycles(n, {{0,3},{1,4}})})},
            {"F21",        gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6}}), from_cycles(n, {{1,2,4},{3,6,5}})})},
            {"F42",        gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6}}), from_cycles(n, {{1,3,2,6,4,5}})})},
            {"C3xC2_7",    gen_subgroup(n, {from_cycles(n, {{0,1,2},{3,4,5}}), from_cycles(n, {{0,3},{1,4},{2,5}})})},
            {"S4_on6",     gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5}}), from_cycles(n, {{0,4,1},{2,5,3}})})},
        };
        for (auto& [nm, H] : subs) search_coset_quotient(7, 3, nm, H, 100, 2500);
    }

    cout << "\n================ S_8 (d=5, target >= 10..12) ================\n";
    {
        int n = 8;
        vector<pair<string, vector<Perm>>> subs = {
            {"C2_(2,2,2,2)", gen_subgroup(n, {from_cycles(n, {{0,1},{2,3},{4,5},{6,7}})})},
            {"C3_(3,3)",     gen_subgroup(n, {from_cycles(n, {{0,1,2},{3,4,5}})})},
            {"C4_(4,4)",     gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5,6,7}})})},
            {"V4_reg8",      gen_subgroup(n, {from_cycles(n, {{0,1},{2,3},{4,5},{6,7}}), from_cycles(n, {{0,2},{1,3},{4,6},{5,7}})})},
            {"C2^3_reg8",    gen_subgroup(n, {from_cycles(n, {{0,1},{2,3},{4,5},{6,7}}), from_cycles(n, {{0,2},{1,3},{4,6},{5,7}}), from_cycles(n, {{0,4},{1,5},{2,6},{3,7}})})},
            {"Q8",           gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5,6,7}}), from_cycles(n, {{0,4,2,6},{1,7,3,5}})})},
            {"D4_reg8",      gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5,6,7}}), from_cycles(n, {{0,4},{1,7},{2,6},{3,5}})})},
            {"C6_(6,2)",     gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5},{6,7}})})},
            {"C8",           gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6,7}})})},
            {"D8",           gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6,7}}), from_cycles(n, {{0,7},{1,6},{2,5},{3,4}})})},
            {"A4_on8",       gen_subgroup(n, {from_cycles(n, {{0,1},{2,3},{4,5},{6,7}}), from_cycles(n, {{0,2},{1,3},{4,6},{5,7}}), from_cycles(n, {{1,2,3},{5,6,7}})})},
            {"C5_(5,3)",     gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4},{5,6,7}})})},
            {"C7",           gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6}})})},
            {"D7",           gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6}}), from_cycles(n, {{1,6},{2,5},{3,4}})})},
            {"F21",          gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6}}), from_cycles(n, {{1,2,4},{3,6,5}})})},
        };
        for (auto& [nm, H] : subs) search_coset_quotient(8, 5, nm, H, 80, 1500);

        cout << "\n================ S_8 (d=4, target > 41) ================\n";
        for (auto& [nm, H] : subs) search_coset_quotient(8, 4, nm, H, 60, 1500);

        cout << "\n================ S_8 (d=3, target > 292) ================\n";
        for (auto& [nm, H] : subs) {
            if (H.size() >= 7) search_coset_quotient(8, 3, nm, H, 50, 1500);
        }
    }
    return 0;
}
