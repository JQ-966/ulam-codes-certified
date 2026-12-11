#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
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
            if (seen.insert(nxt).second) {
                if ((int)seen.size() > max_order) return {};
                q.push(nxt);
            }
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
        for (size_t k = 0; k < p.size(); ++k)
            fout << (int)p[k] << (k + 1 == p.size() ? '\n' : ' ');
}

// Search coset quotient for n <= 9 (exact full enumeration) OR n == 10 (for large subgroups |H| >= 50 via coset sampling/enum!)
pair<int, vector<Perm>> search_cosets_general(int n, int d_min, const string& name, const vector<Perm>& H,
                                              int restarts = 80, int steps = 2000, bool quiet_zero = false) {
    int max_lcs = n - d_min, m = (int)H.size();
    if (m == 0) return {0, {}};
    long long N = 1; for (int i = 2; i <= n; ++i) N *= i;

    vector<Perm> reps, rep_invs;
    if (n <= 9) {
        vector<int> fact(n + 1, 1); for (int i = 2; i <= n; ++i) fact[i] = fact[i - 1] * i;
        auto perm_rank = [&](const Perm& p) {
            int r = 0;
            for (int i = 0; i < n; ++i) { int sm = 0; for (int j = i + 1; j < n; ++j) if (p[j] < p[i]) sm++; r += sm * fact[n - 1 - i]; }
            return r;
        };
        vector<uint8_t> vis(N, 0);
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
    } else {
        // n == 10: N = 3,628,800 (3.6 MB visited bitset! Still fits easily!)
        vector<int> fact(n + 1, 1); for (int i = 2; i <= n; ++i) fact[i] = fact[i - 1] * i;
        auto perm_rank = [&](const Perm& p) {
            int r = 0;
            for (int i = 0; i < n; ++i) { int sm = 0; for (int j = i + 1; j < n; ++j) if (p[j] < p[i]) sm++; r += sm * fact[n - 1 - i]; }
            return r;
        };
        vector<uint8_t> vis(N, 0);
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
    }

    int V = (int)reps.size();
    if (V == 0) {
        if (!quiet_zero) cout << "  [" << name << " |H|=" << m << "] adm=0\n" << flush;
        return {0, {}};
    }
    if (V == 1) {
        vector<Perm> code;
        for (const auto& h : H) code.push_back(compose(h, reps[0]));
        cout << "  [" << name << " |H|=" << m << "] adm=1 cosets=1 => SIZE = " << m << "\n" << flush;
        return {m, code};
    }
    if (V > 6500) {
        // Fast greedy on large adm set (sample 4000 random reps or greedy pass!)
        mt19937_64 rng(12345 + m + n * 31 + d_min);
        vector<int> order(V); iota(order.begin(), order.end(), 0);
        int best_r = 0; vector<int> best_sel;
        for (int trial = 0; trial < 8; ++trial) {
            shuffle(order.begin(), order.end(), rng);
            vector<int> sel;
            vector<vector<Perm>> sel_orbs;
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
            if ((int)sel.size() > best_r) { best_r = (int)sel.size(); best_sel = sel; }
        }
        vector<Perm> code;
        for (int idx : best_sel) for (const auto& h : H) code.push_back(compose(h, reps[idx]));
        cout << "  [" << name << " |H|=" << m << "] adm=" << V << " (greedy) cosets=" << best_r
             << " => SIZE = " << code.size() << "\n" << flush;
        return {(int)code.size(), code};
    }

    vector<vector<Perm>> orbits(V);
    for (int i = 0; i < V; ++i) { orbits[i].reserve(m); for (const auto& h : H) orbits[i].push_back(compose(h, reps[i])); }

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
        for (int st = 0; st < steps && no_imp < 350; ++st) {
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

// Build PGL(2, 9) (order 720), PSL(2, 9) (360), M10 (720), PGammaL(2, 9) (1440) on 10 points = GF(9) U {inf}!
vector<Perm> build_proj_gf9(const string& which) {
    // GF(9) = F_3[i]/(i^2 + 1), element a = a0 + 3*a1 (0..8), 9 = inf
    auto add9 = [](int a, int b) { return ((a%3 + b%3)%3) + 3*((a/3 + b/3)%3); };
    auto mul9 = [](int a, int b) {
        int a0=a%3, a1=a/3, b0=b%3, b1=b/3;
        return ((a0*b0 - a1*b1)%3 + 3)%3 + 3*((a0*b1 + a1*b0)%3);
    };
    int inv9[9] = {0};
    for (int a = 1; a < 9; ++a) for (int b = 1; b < 9; ++b) if (mul9(a, b) == 1) inv9[a] = b;
    auto frob = [](int x) { return (x == 9) ? 9 : ((x%3) + 3*((3 - x/3)%3)); }; // x -> x^3 = conjugate!

    // Generators:
    // t1: x -> x + 1, t2: x -> x + i
    // m_sq: x -> (1+i)^2 * x = 2i * x (square in GF(9)*, order 4, in PSL(2,9)!)
    // m_prim: x -> (1+i) * x (non-square, order 8, in PGL(2,9)!)
    // inv_map: x -> -1/x (det = 1, in PSL(2,9)!)
    // frob_map: x -> x^3 (order 2)
    // m10_gen: x -> (1+i) * x^3 (twisted semilinear, generates M10 with PSL(2,9)!)
    Perm t1(10), t2(10), m_sq(10), m_prim(10), inv_m(10), frob_m(10), m10_g(10);
    for (int x = 0; x < 9; ++x) {
        t1[x] = (uint8_t)add9(x, 1);
        t2[x] = (uint8_t)add9(x, 3);
        m_sq[x] = (uint8_t)mul9(6, x);     // 2i = 6
        m_prim[x] = (uint8_t)mul9(4, x);   // 1+i = 4
        inv_m[x] = (x == 0) ? 9 : (uint8_t)mul9(2, inv9[x]); // -1/x = 2/x
        frob_m[x] = (uint8_t)frob(x);
        m10_g[x] = (uint8_t)mul9(4, frob(x));
    }
    t1[9]=t2[9]=m_sq[9]=m_prim[9]=frob_m[9]=m10_g[9]=9;
    inv_m[9]=0;

    if (which == "PSL2_9") return gen_subgroup(10, {t1, t2, m_sq, inv_m}, 1600);
    if (which == "PGL2_9") return gen_subgroup(10, {t1, t2, m_prim, inv_m}, 1600);
    if (which == "M10")    return gen_subgroup(10, {t1, t2, m_sq, inv_m, m10_g}, 1600);
    return gen_subgroup(10, {t1, t2, m_prim, inv_m, frob_m}, 1600);
}

int main() {
    cout << "=== 1. S_7 (d=3): Systematic Rich Subgroups (beat 72?) ===\n";
    {
        int n = 7;
        // True A4 on 6 (rotations of octahedron: pairs (0,1),(2,3),(4,5)!)
        auto A4_oct = gen_subgroup(n, {from_cycles(n, {{0,2,4},{1,3,5}}), from_cycles(n, {{0,1},{2,3}})});
        // S4 on 6 (full octahedron rotations = S4, order 24!)
        auto S4_oct = gen_subgroup(n, {from_cycles(n, {{0,2,4},{1,3,5}}), from_cycles(n, {{0,2,1,3},{4,5}})});
        // A4 on 4 + C2 on 2 (order 24)
        auto A4xC2_42 = gen_subgroup(n, {from_cycles(n, {{0,1,2}}), from_cycles(n, {{0,1},{2,3}}), from_cycles(n, {{4,5}})});
        // A4 diagonal on 4 + C3 on 3 (order 12, NO fixed points!)
        auto A4_diag7 = gen_subgroup(n, {from_cycles(n, {{0,1,2},{4,5,6}}), from_cycles(n, {{0,1},{2,3}})});
        // S3 x C2 on 3+2+2 (order 12, NO fixed points!)
        auto S3xC2_7 = gen_subgroup(n, {from_cycles(n, {{0,1,2}}), from_cycles(n, {{0,1},{3,4},{5,6}}), from_cycles(n, {{3,5},{4,6}})});
        // D6 on 6 (reg) + fixed 6: order 12
        auto D6_6 = gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5}}), from_cycles(n, {{0,5},{1,4},{2,3}})});
        // C3 x C3 on 6 (order 9!)
        auto C3xC3 = gen_subgroup(n, {from_cycles(n, {{0,1,2}}), from_cycles(n, {{3,4,5}})});
        // D4 on 4 + C2 (order 16)
        auto D4_7a = gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5}}), from_cycles(n, {{0,3},{1,2}})});
        // S3 on 3 + C4 on 4 (order 24)
        auto S3_C4_diag = gen_subgroup(n, {from_cycles(n, {{0,1,2}}), from_cycles(n, {{0,1},{3,4,5,6}})});
        // C6_(3,2,2) order 6 no fixed pts!
        auto C6_7 = gen_subgroup(n, {from_cycles(n, {{0,1,2},{3,4},{5,6}})});
        // C4_(4,3) order 12 no fixed pts!
        auto C12_7 = gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5,6}})});
        // C10_(5,2) order 10 no fixed pts!
        auto C10_7 = gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4},{5,6}})});
        // F20 on 5 + C2 on 2 (order 20)
        auto F20_7 = gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4}}), from_cycles(n, {{1,2,4,3},{5,6}})});
        // D5 on 5 + C2 on 2 (order 20)
        auto D5xC2 = gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4}}), from_cycles(n, {{1,4},{2,3}}), from_cycles(n, {{5,6}})});
        // S3_6 = <(012)(345), (03)(14)(25)> (order 6)
        // A4 on 4 + C2 on 3? (4+3=7)
        auto S4_43 = gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5}}), from_cycles(n, {{0,1,2},{4,5,6}})});

        int best73 = 72;
        for (auto& [nm, H] : vector<pair<string, vector<Perm>>>{
            {"A4_oct", A4_oct}, {"S4_oct", S4_oct}, {"A4xC2_42", A4xC2_42}, {"A4_diag7", A4_diag7},
            {"S3xC2_7", S3xC2_7}, {"D6_6", D6_6}, {"C3xC3", C3xC3}, {"D4_7a", D4_7a},
            {"S3_C4_diag", S3_C4_diag}, {"C6_7", C6_7}, {"C12_7", C12_7}, {"C10_7", C10_7},
            {"F20_7", F20_7}, {"D5xC2", D5xC2}, {"S4_43", S4_43}
        }) {
            auto [sz, code] = search_cosets_general(7, 3, nm, H, 100, 2500);
            if (sz > best73) {
                best73 = sz;
                save_code("data/code_7_3.txt", code);
                cout << "  *** UPDATED BEST A_U(7,3) >= " << best73 << " ***\n" << flush;
            }
        }
    }

    cout << "\n=== 2. S_8 (d=3, d=4, d=5): Rich 2-groups, Wreath, Linear Subgroups ===\n";
    {
        int n = 8;
        // Sylow-2 of S_8 (order 128 = C2 wr D4!)
        auto Syl2 = gen_subgroup(n, {from_cycles(n, {{0,1}}), from_cycles(n, {{0,2},{1,3}}), from_cycles(n, {{0,4},{1,5},{2,6},{3,7}})});
        // C2 wr C4 (order 64)
        auto C2wC4 = gen_subgroup(n, {from_cycles(n, {{0,1}}), from_cycles(n, {{0,2,4,6},{1,3,5,7}})});
        // C2^3 : S3 (order 48, transitive on 8!)
        auto C23_S3 = gen_subgroup(n, {
            from_cycles(n, {{0,1},{2,3},{4,5},{6,7}}),
            from_cycles(n, {{0,2},{1,3},{4,6},{5,7}}),
            from_cycles(n, {{0,4},{1,5},{2,6},{3,7}}),
            from_cycles(n, {{1,2,4},{3,6,5}}),
            from_cycles(n, {{1,2},{5,6}})
        });
        // C2^3 : A4 (order 96, transitive on 8!)
        auto C23_A4 = gen_subgroup(n, {
            from_cycles(n, {{0,1},{2,3},{4,5},{6,7}}),
            from_cycles(n, {{0,2},{1,3},{4,6},{5,7}}),
            from_cycles(n, {{0,4},{1,5},{2,6},{3,7}}),
            from_cycles(n, {{1,2,4},{3,6,5}}),
            from_cycles(n, {{1,2},{3,0},{5,6},{7,4}}) // wait check order
        });
        // B4 = C2 wr S4 (order 384!)
        auto B4 = gen_subgroup(n, {from_cycles(n, {{0,1}}), from_cycles(n, {{0,2,4,6},{1,3,5,7}}), from_cycles(n, {{0,2},{1,3}})});
        // C2 wr A4 (order 192!)
        auto C2wA4 = gen_subgroup(n, {from_cycles(n, {{0,1}}), from_cycles(n, {{0,2,4},{1,3,5}}), from_cycles(n, {{0,2},{1,3},{4,6},{5,7}})});
        // C4 wr C2 (order 32)
        auto C4wC2 = gen_subgroup(n, {from_cycles(n, {{0,1,2,3}}), from_cycles(n, {{0,4},{1,5},{2,6},{3,7}})});
        // D4 wr C2 (order 128 -> same as Syl2), try S4 x C2 on 4+4 (order 48)
        auto S4xC2_diag = gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5,6,7}}), from_cycles(n, {{0,1},{4,5}}), from_cycles(n, {{0,4},{1,5},{2,6},{3,7}})});
        // GL(2, 3) acting on 8 nonzero vectors of F_3^2 (order 48!)
        // Nonzero vectors of F_3^2: 0=(1,0), 1=(2,0), 2=(0,1), 3=(0,2), 4=(1,1), 5=(2,2), 6=(1,2), 7=(2,1)
        // Matrices [[1,1],[0,1]] (order 3) and [[0,1],[1,1]] (order 8) generate GL(2,3) of order 48!
        auto vec_id = [](int x, int y) {
            x = (x % 3 + 3) % 3; y = (y % 3 + 3) % 3;
            int tbl[3][3] = {{-1, 2, 3}, {0, 4, 6}, {1, 7, 5}};
            return tbl[x][y];
        };
        auto mat_perm = [&](int a, int b, int c, int d) {
            int xs[8] = {1,2,0,0,1,2,1,2}, ys[8] = {0,0,1,2,1,2,2,1};
            Perm p(8);
            for (int i = 0; i < 8; ++i) p[i] = (uint8_t)vec_id(a*xs[i]+b*ys[i], c*xs[i]+d*ys[i]);
            return p;
        };
        auto GL2_3 = gen_subgroup(8, {mat_perm(1,1,0,1), mat_perm(0,1,1,1)});
        auto SL2_3 = gen_subgroup(8, {mat_perm(1,1,0,1), mat_perm(0,2,1,0)});
        // Hol(C8) actual order 32: <(01234567), x->3x, x->5x>
        auto HolC8_32 = gen_subgroup(8, {
            from_cycles(8, {{0,1,2,3,4,5,6,7}}),
            Perm{0,3,6,1,4,7,2,5},
            Perm{0,5,2,7,4,1,6,3}
        });
        // C2^2 x C4 (order 16)
        auto D4xC2_8 = gen_subgroup(8, {from_cycles(8, {{0,1,2,3},{4,5,6,7}}), from_cycles(8, {{0,3},{1,2}}), from_cycles(8, {{0,4},{1,5},{2,6},{3,7}})});

        int best83 = 384, best84 = 48;
        for (auto& [nm, H] : vector<pair<string, vector<Perm>>>{
            {"Syl2", Syl2}, {"C2wC4", C2wC4}, {"C23_S3", C23_S3}, {"C23_A4", C23_A4},
            {"B4", B4}, {"C2wA4", C2wA4}, {"C4wC2", C4wC2}, {"S4xC2_diag", S4xC2_diag},
            {"GL2_3", GL2_3}, {"SL2_3", SL2_3}, {"HolC8_32", HolC8_32}, {"D4xC2_8", D4xC2_8}
        }) {
            auto [s3, c3] = search_cosets_general(8, 3, nm + "_d3", H, 80, 2000, true);
            if (s3 > best83) { best83 = s3; save_code("data/code_8_3.txt", c3); cout << "  *** NEW BEST A_U(8,3) >= " << best83 << " ***\n" << flush; }
            auto [s4, c4] = search_cosets_general(8, 4, nm + "_d4", H, 80, 2000, true);
            if (s4 > best84) { best84 = s4; save_code("data/code_8_4.txt", c4); cout << "  *** NEW BEST A_U(8,4) >= " << best84 << " ***\n" << flush; }
        }
    }

    cout << "\n=== 3. S_9 (d=3, d=4, d=5, d=6): Affine / Linear / Wreath Subgroups ===\n";
    {
        // Build AGL(2, 3) (order 432), ASL(2, 3) (216), C3^2 : D4 (72), C3^2 : Q8 (72), C3^2 : C4 (36), C3 wr C3 (81), S3 x S3 (36), AGammaL(1, 9) (144)
        auto enc = [](int x, int y) { return ((x%3+3)%3) + 3*((y%3+3)%3); };
        auto aff = [&](int a, int b, int c, int d, int tx, int ty) {
            Perm p(9);
            for (int x = 0; x < 3; ++x)
                for (int y = 0; y < 3; ++y)
                    p[enc(x, y)] = (uint8_t)enc(a*x + b*y + tx, c*x + d*y + ty);
            return p;
        };
        Perm tx = aff(1,0,0,1,1,0), ty = aff(1,0,0,1,0,1);
        auto ASL2_3 = gen_subgroup(9, {tx, ty, aff(1,1,0,1,0,0), aff(0,2,1,0,0,0)});
        auto AGL2_3 = gen_subgroup(9, {tx, ty, aff(1,1,0,1,0,0), aff(0,1,1,1,0,0)});
        auto AGammaL1_9 = gen_subgroup(9, {tx, ty, aff(1,2,1,1,0,0), aff(1,0,0,2,0,0)}); // mul by (1+i) & conj!
        auto C32_Q8 = gen_subgroup(9, {tx, ty, aff(0,2,1,0,0,0), aff(1,1,1,2,0,0)});
        auto C32_D4 = gen_subgroup(9, {tx, ty, aff(0,2,1,0,0,0), aff(1,0,0,2,0,0)});
        auto C32_C4 = gen_subgroup(9, {tx, ty, aff(0,2,1,0,0,0)});
        auto C3wC3 = gen_subgroup(9, {from_cycles(9, {{0,1,2}}), from_cycles(9, {{0,3,6},{1,4,7},{2,5,8}})});
        auto S3xS3 = gen_subgroup(9, {from_cycles(9, {{0,1,2},{3,4,5},{6,7,8}}), from_cycles(9, {{0,1},{3,4},{6,7}}), from_cycles(9, {{0,3,6},{1,4,7},{2,5,8}}), from_cycles(9, {{0,3},{1,4},{2,5}})});
        auto C3wS3 = gen_subgroup(9, {from_cycles(9, {{0,1,2}}), from_cycles(9, {{0,3,6},{1,4,7},{2,5,8}}), from_cycles(9, {{0,3},{1,4},{2,5}})});

        int best93 = 1848, best94 = 144, best95 = 26;
        for (auto& [nm, H] : vector<pair<string, vector<Perm>>>{
            {"ASL2_3", ASL2_3}, {"AGL2_3", AGL2_3}, {"AGammaL1_9", AGammaL1_9},
            {"C32_Q8", C32_Q8}, {"C32_D4", C32_D4}, {"C32_C4", C32_C4},
            {"C3wC3", C3wC3}, {"S3xS3", S3xS3}, {"C3wS3", C3wS3}
        }) {
            auto [s3, c3] = search_cosets_general(9, 3, nm + "_d3", H, 50, 1500, true);
            if (s3 > best93) { best93 = s3; save_code("data/code_9_3.txt", c3); cout << "  *** NEW BEST A_U(9,3) >= " << best93 << " ***\n" << flush; }
            auto [s4, c4] = search_cosets_general(9, 4, nm + "_d4", H, 60, 1500, true);
            if (s4 > best94) { best94 = s4; save_code("data/code_9_4.txt", c4); cout << "  *** NEW BEST A_U(9,4) >= " << best94 << " ***\n" << flush; }
            auto [s5, c5] = search_cosets_general(9, 5, nm + "_d5", H, 60, 1500, true);
            if (s5 > best95) { best95 = s5; save_code("data/code_9_5.txt", c5); cout << "  *** NEW BEST A_U(9,5) >= " << best95 << " ***\n" << flush; }
        }
    }

    cout << "\n=== 4. S_10 (d=3, d=4, d=5, d=6): Projective / Mathieu M10 / Wreath Subgroups ===\n";
    {
        auto PSL2_9 = build_proj_gf9("PSL2_9");
        auto PGL2_9 = build_proj_gf9("PGL2_9");
        auto M10 = build_proj_gf9("M10");
        auto PGammaL2_9 = build_proj_gf9("PGammaL2_9");
        // S_5 acting on 10 pairs of {0..4} (order 120)
        vector<pair<int,int>> pairs;
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) pairs.push_back({i, j});
        auto lift_s5 = [&](const Perm& s5) {
            Perm p(10);
            for (int k = 0; k < 10; ++k) {
                int a = s5[pairs[k].first], b = s5[pairs[k].second];
                if (a > b) swap(a, b);
                p[k] = (uint8_t)(find(pairs.begin(), pairs.end(), make_pair(a, b)) - pairs.begin());
            }
            return p;
        };
        auto S5_10 = gen_subgroup(10, {lift_s5({1,2,3,4,0}), lift_s5({1,0,2,3,4})});
        auto F20wC2 = gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4}}), from_cycles(10, {{1,2,4,3}}), from_cycles(10, {{0,5},{1,6},{2,7},{3,8},{4,9}})});

        for (auto& [nm, H] : vector<pair<string, vector<Perm>>>{
            {"PSL2_9", PSL2_9}, {"PGL2_9", PGL2_9}, {"M10", M10}, {"PGammaL2_9", PGammaL2_9},
            {"S5_10", S5_10}, {"F20wC2", F20wC2}
        }) {
            for (int d : {3, 4, 5, 6}) {
                auto [sz, code] = search_cosets_general(10, d, nm + "_d" + to_string(d), H, 40, 1200, true);
                if (sz > 0) {
                    save_code("data/code_10_" + to_string(d) + "_" + nm + ".txt", code);
                }
            }
        }
    }
    return 0;
}
