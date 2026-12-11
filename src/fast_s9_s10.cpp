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
vector<Perm> gen_subgroup(int n, const vector<Perm>& gens, int max_order = 2000) {
    Perm id(n); iota(id.begin(), id.end(), 0);
    set<Perm> seen; queue<Perm> q; seen.insert(id); q.push(id);
    while (!q.empty()) {
        Perm cur = q.front(); q.pop();
        for (const auto& g : gens) {
            Perm nxt = compose(g, cur);
            if (seen.insert(nxt).second) { if ((int)seen.size() > max_order) return {}; q.push(nxt); }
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
void save_code(const string& path, const vector<Perm>& code) {
    ofstream fout(path);
    for (const auto& p : code)
        for (size_t k = 0; k < p.size(); ++k) fout << (int)p[k] << (k + 1 == p.size() ? '\n' : ' ');
}

pair<int, vector<Perm>> search_cosets_fast(int n, int d_min, const string& name, const vector<Perm>& H,
                                           int restarts = 50, int steps = 1500) {
    int max_lcs = n - d_min, m = (int)H.size();
    if (m == 0) return {0, {}};
    long long N = 1; for (int i = 2; i <= n; ++i) N *= i;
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
    if (V == 0) return {0, {}};
    if (V == 1) {
        vector<Perm> code; for (const auto& h : H) code.push_back(compose(h, reps[0]));
        cout << "  [" << name << " |H|=" << m << "] adm=1 cosets=1 => SIZE = " << m << "\n" << flush;
        return {m, code};
    }

    // Use parallel dense build ONLY when V * V * m <= 2e9; otherwise fast parallel greedy!
    long long work_est = (long long)V * V * m;
    if (work_est > 800000000LL || V > 3500) {
        // 8-thread parallel randomized greedy!
        atomic<int> best_r{0}; mutex mtx; vector<int> best_sel;
        auto worker = [&](int tid) {
            mt19937_64 rng(1234567ULL * (tid + 1) + m + 31 * n + 17 * d_min);
            vector<int> order(V); iota(order.begin(), order.end(), 0);
            for (int trial = 0; trial < 4; ++trial) {
                shuffle(order.begin(), order.end(), rng);
                vector<int> sel; vector<vector<Perm>> sel_orbs;
                for (int idx : order) {
                    const uint8_t* inv_i = rep_invs[idx].data();
                    bool conflict = false;
                    for (const auto& orb : sel_orbs) {
                        for (int k = 0; k < m; ++k) if (lcs_perm(inv_i, orb[k].data(), n) > max_lcs) { conflict = true; break; }
                        if (conflict) break;
                    }
                    if (!conflict) {
                        sel.push_back(idx);
                        vector<Perm> orb; orb.reserve(m);
                        for (const auto& h : H) orb.push_back(compose(h, reps[idx]));
                        sel_orbs.push_back(std::move(orb));
                    }
                }
                if ((int)sel.size() > best_r.load(memory_order_relaxed)) {
                    lock_guard<mutex> lk(mtx);
                    if ((int)sel.size() > best_r.load()) { best_r.store((int)sel.size()); best_sel = sel; }
                }
            }
        };
        vector<thread> ths; for (int t = 0; t < 8; ++t) ths.emplace_back(worker, t);
        for (auto& th : ths) th.join();
        vector<Perm> code;
        for (int idx : best_sel) for (const auto& h : H) code.push_back(compose(h, reps[idx]));
        cout << "  [" << name << " |H|=" << m << "] adm=" << V << " (par-greedy) cosets=" << best_r.load()
             << " => SIZE = " << code.size() << "\n" << flush;
        return {(int)code.size(), code};
    }

    // 8-thread parallel dense conflict graph build!
    vector<vector<Perm>> orbits(V);
    for (int i = 0; i < V; ++i) { orbits[i].reserve(m); for (const auto& h : H) orbits[i].push_back(compose(h, reps[i])); }
    int W = (V + 63) / 64;
    vector<uint64_t> conf((size_t)V * W, 0ULL);
    {
        vector<thread> ths; atomic<int> next_i{0};
        for (int t = 0; t < 8; ++t) ths.emplace_back([&]() {
            while (true) {
                int i = next_i.fetch_add(1); if (i >= V) break;
                const uint8_t* inv_i = rep_invs[i].data();
                uint64_t* row = &conf[(size_t)i * W];
                for (int j = 0; j < V; ++j) {
                    if (j == i) continue;
                    for (int k = 0; k < m; ++k) if (lcs_perm(inv_i, orbits[j][k].data(), n) > max_lcs) { row[j >> 6] |= (1ULL << (j & 63)); break; }
                }
            }
        });
        for (auto& th : ths) th.join();
    }
    vector<vector<int>> adj(V);
    for (int i = 0; i < V; ++i) {
        const uint64_t* r = &conf[(size_t)i * W];
        for (int w = 0; w < W; ++w) { uint64_t bm = r[w]; while (bm) { adj[i].push_back((w << 6) + __builtin_ctzll(bm)); bm &= bm - 1; } }
    }

    mt19937_64 rng(77777ULL + 131 * n + 17 * d_min + m);
    vector<int> deg_in(V), pos_in(V), bxor(V), order(V); vector<uint8_t> in_c(V);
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
        for (int st = 0; st < steps && no_imp < 300; ++st) {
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
    cout << "  [" << name << " |H|=" << m << "] adm=" << V
         << " cosets=" << best_r << " => SIZE = " << code.size() << "\n" << flush;
    return {(int)code.size(), code};
}

vector<Perm> build_proj_gf9(const string& which) {
    auto add9 = [](int a, int b) { return ((a%3 + b%3)%3) + 3*((a/3 + b/3)%3); };
    auto mul9 = [](int a, int b) {
        int a0=a%3, a1=a/3, b0=b%3, b1=b/3;
        return ((a0*b0 - a1*b1)%3 + 3)%3 + 3*((a0*b1 + a1*b0)%3);
    };
    int inv9[9] = {0};
    for (int a = 1; a < 9; ++a) for (int b = 1; b < 9; ++b) if (mul9(a, b) == 1) inv9[a] = b;
    auto frob = [](int x) { return (x == 9) ? 9 : ((x%3) + 3*((3 - x/3)%3)); };
    Perm t1(10), t2(10), m_sq(10), m_prim(10), inv_m(10), frob_m(10), m10_g(10);
    for (int x = 0; x < 9; ++x) {
        t1[x] = (uint8_t)add9(x, 1); t2[x] = (uint8_t)add9(x, 3);
        m_sq[x] = (uint8_t)mul9(6, x); m_prim[x] = (uint8_t)mul9(4, x);
        inv_m[x] = (x == 0) ? 9 : (uint8_t)mul9(2, inv9[x]);
        frob_m[x] = (uint8_t)frob(x); m10_g[x] = (uint8_t)mul9(4, frob(x));
    }
    t1[9]=t2[9]=m_sq[9]=m_prim[9]=frob_m[9]=m10_g[9]=9; inv_m[9]=0;
    if (which == "PSL2_9") return gen_subgroup(10, {t1, t2, m_sq, inv_m}, 1600);
    if (which == "PGL2_9") return gen_subgroup(10, {t1, t2, m_prim, inv_m}, 1600);
    if (which == "M10")    return gen_subgroup(10, {t1, t2, m_sq, inv_m, m10_g}, 1600);
    return gen_subgroup(10, {t1, t2, m_prim, inv_m, frob_m}, 1600);
}

int main() {
    cout << "=== 1. S_9 (d=5, beat 26? and d=6, beat 8?) ===\n";
    {
        auto enc = [](int x, int y) { return ((x%3+3)%3) + 3*((y%3+3)%3); };
        auto aff = [&](int a, int b, int c, int d, int tx, int ty) {
            Perm p(9);
            for (int x = 0; x < 3; ++x) for (int y = 0; y < 3; ++y) p[enc(x, y)] = (uint8_t)enc(a*x+b*y+tx, c*x+d*y+ty);
            return p;
        };
        Perm tx = aff(1,0,0,1,1,0), ty = aff(1,0,0,1,0,1);
        auto C9 = gen_subgroup(9, {from_cycles(9, {{0,1,2,3,4,5,6,7,8}})});
        auto D9 = gen_subgroup(9, {from_cycles(9, {{0,1,2,3,4,5,6,7,8}}), from_cycles(9, {{1,8},{2,7},{3,6},{4,5}})});
        auto C3xC3 = gen_subgroup(9, {tx, ty});
        auto C32_C2 = gen_subgroup(9, {tx, ty, aff(2,0,0,2,0,0)}); // order 18
        auto C32_C4 = gen_subgroup(9, {tx, ty, aff(0,2,1,0,0,0)}); // order 36
        auto C32_S3 = gen_subgroup(9, {tx, ty, aff(1,1,0,1,0,0), aff(2,0,0,1,0,0)}); // order 54
        auto F54 = gen_subgroup(9, {from_cycles(9, {{0,1,2,3,4,5,6,7,8}}), from_cycles(9, {{1,2,4,8,7,5},{3,6}})});
        auto C8_9 = gen_subgroup(9, {from_cycles(9, {{0,1,2,3,4,5,6,7}})});
        auto D8_9 = gen_subgroup(9, {from_cycles(9, {{0,1,2,3,4,5,6,7}}), from_cycles(9, {{0,7},{1,6},{2,5},{3,4}})});
        // GL(2, 3) on 8 + fixed 8! (order 48)
        auto vec_id = [](int x, int y) { x=(x%3+3)%3; y=(y%3+3)%3; int tbl[3][3]={{-1,2,3},{0,4,6},{1,7,5}}; return tbl[x][y]; };
        auto mp9 = [&](int a, int b, int c, int d) {
            int xs[8]={1,2,0,0,1,2,1,2}, ys[8]={0,0,1,2,1,2,2,1}; Perm p(9);
            for (int i=0;i<8;++i) p[i]=(uint8_t)vec_id(a*xs[i]+b*ys[i], c*xs[i]+d*ys[i]); p[8]=8; return p;
        };
        auto GL2_3_9 = gen_subgroup(9, {mp9(1,1,0,1), mp9(0,1,1,1)});
        auto SL2_3_9 = gen_subgroup(9, {mp9(1,1,0,1), mp9(0,2,1,0)});

        int best95 = 26;
        for (auto& [nm, H] : vector<pair<string, vector<Perm>>>{
            {"C9", C9}, {"D9", D9}, {"C3xC3", C3xC3}, {"C32_C2", C32_C2}, {"C32_C4", C32_C4},
            {"C32_S3", C32_S3}, {"F54", F54}, {"D8_9", D8_9}, {"GL2_3_9", GL2_3_9}, {"SL2_3_9", SL2_3_9}
        }) {
            auto [s5, c5] = search_cosets_fast(9, 5, nm + "_d5", H, 50, 1500);
            if (s5 > best95) { best95 = s5; save_code("data/code_9_5.txt", c5); cout << "  *** NEW BEST A_U(9,5) >= " << best95 << " ***\n" << flush; }
            search_cosets_fast(9, 6, nm + "_d6", H, 40, 1200);
        }
    }

    cout << "\n=== 2. S_10 (d=3, 4, 5, 6, 7): Fast Parallel Sweep ===\n";
    {
        auto PSL2_9 = build_proj_gf9("PSL2_9");
        auto PGL2_9 = build_proj_gf9("PGL2_9");
        auto M10 = build_proj_gf9("M10");
        auto PGammaL2_9 = build_proj_gf9("PGammaL2_9");
        vector<pair<int,int>> pairs;
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) pairs.push_back({i, j});
        auto lift_s5 = [&](const Perm& s5) {
            Perm p(10);
            for (int k = 0; k < 10; ++k) {
                int a = s5[pairs[k].first], b = s5[pairs[k].second]; if (a > b) swap(a, b);
                p[k] = (uint8_t)(find(pairs.begin(), pairs.end(), make_pair(a, b)) - pairs.begin());
            }
            return p;
        };
        auto S5_10 = gen_subgroup(10, {lift_s5({1,2,3,4,0}), lift_s5({1,0,2,3,4})});
        auto A5_10 = gen_subgroup(10, {lift_s5({1,2,3,4,0}), lift_s5({1,2,0,3,4})});
        auto F20wC2 = gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4}}), from_cycles(10, {{1,2,4,3}}), from_cycles(10, {{0,5},{1,6},{2,7},{3,8},{4,9}})});
        auto D5wC2 = gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4}}), from_cycles(10, {{1,4},{2,3}}), from_cycles(10, {{0,5},{1,6},{2,7},{3,8},{4,9}})});
        auto C5wC2 = gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4}}), from_cycles(10, {{0,5},{1,6},{2,7},{3,8},{4,9}})});
        auto D10 = gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4,5,6,7,8,9}}), from_cycles(10, {{0,9},{1,8},{2,7},{3,6},{4,5}})});
        auto HolC10 = gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4,5,6,7,8,9}}), Perm{0,3,6,9,2,5,8,1,4,7}});

        map<int, int> best10;
        for (auto& [nm, H] : vector<pair<string, vector<Perm>>>{
            {"PGL2_9", PGL2_9}, {"M10", M10}, {"PGammaL2_9", PGammaL2_9},
            {"S5_10", S5_10}, {"A5_10", A5_10}, {"F20wC2", F20wC2}, {"D5wC2", D5wC2},
            {"C5wC2", C5wC2}, {"D10", D10}, {"HolC10", HolC10}
        }) {
            for (int d : {3, 4, 5, 6, 7}) {
                auto [sz, code] = search_cosets_fast(10, d, nm + "_d" + to_string(d), H, 40, 1200);
                if (sz > best10[d]) {
                    best10[d] = sz;
                    save_code("data/code_10_" + to_string(d) + ".txt", code);
                    cout << "  *** NEW BEST A_U(10," << d << ") >= " << sz << " ***\n" << flush;
                }
            }
        }
    }
    return 0;
}
