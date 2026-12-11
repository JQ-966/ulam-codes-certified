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
    set<Perm> seen; queue<Perm> q;
    seen.insert(id); q.push(id);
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

// Build PGL(2, q) acting on PG(1, q) = {0..q-1, q=inf} for prime q
vector<Perm> build_pgl2_prime(int q, bool psl_only = false) {
    int n = q + 1;
    vector<Perm> out;
    set<Perm> seen;
    auto modinv = [&](int x) {
        x = ((x % q) + q) % q;
        for (int y = 1; y < q; ++y) if ((x * y) % q == 1) return y;
        return 0;
    };
    set<int> squares;
    for (int x = 1; x < q; ++x) squares.insert((x * x) % q);

    for (int a = 0; a < q; ++a)
    for (int b = 0; b < q; ++b)
    for (int c = 0; c < q; ++c)
    for (int d = 0; d < q; ++d) {
        int det = ((a * d - b * c) % q + q) % q;
        if (det == 0) continue;
        if (psl_only && !squares.count(det)) continue;
        Perm p(n);
        for (int x = 0; x < q; ++x) {
            int num = (a * x + b) % q;
            int den = (c * x + d) % q;
            if (den == 0) p[x] = (uint8_t)q;
            else p[x] = (uint8_t)((num * modinv(den)) % q);
        }
        // x = inf -> a/c
        if (c == 0) p[q] = (uint8_t)q;
        else p[q] = (uint8_t)((a * modinv(c)) % q);
        if (seen.insert(p).second) out.push_back(p);
    }
    return out;
}

// Build AGL(1, 8) (order 56) and AGammaL(1, 8) (order 168) over GF(8) = F_2[x]/(x^3+x+1)
vector<Perm> build_agl1_8(bool include_frob) {
    auto mul8 = [](int a, int b) {
        int r = 0;
        for (int i = 0; i < 3; ++i) {
            if ((b >> i) & 1) r ^= (a << i);
        }
        for (int i = 4; i >= 3; --i) {
            if ((r >> i) & 1) r ^= (0b1011 << (i - 3));
        }
        return r;
    };
    vector<Perm> gens;
    // x -> x + 1, x -> x + 2, x -> x + 4
    for (int b : {1, 2, 4}) {
        Perm p(8); for (int x = 0; x < 8; ++x) p[x] = (uint8_t)(x ^ b);
        gens.push_back(p);
    }
    // x -> alpha * x (alpha = 2)
    { Perm p(8); for (int x = 0; x < 8; ++x) p[x] = (uint8_t)mul8(2, x); gens.push_back(p); }
    if (include_frob) {
        Perm p(8); for (int x = 0; x < 8; ++x) p[x] = (uint8_t)mul8(x, x);
        gens.push_back(p);
    }
    return gen_subgroup(8, gens);
}

// Build PGL(2, 8) (order 504) and PGammaL(2, 8) (order 1512) acting on PG(1, 8) (9 points)
vector<Perm> build_pgl2_8(bool include_frob) {
    auto mul8 = [](int a, int b) {
        int r = 0;
        for (int i = 0; i < 3; ++i) if ((b >> i) & 1) r ^= (a << i);
        for (int i = 4; i >= 3; --i) if ((r >> i) & 1) r ^= (0b1011 << (i - 3));
        return r;
    };
    int inv8[8] = {0};
    for (int a = 1; a < 8; ++a)
        for (int b = 1; b < 8; ++b)
            if (mul8(a, b) == 1) inv8[a] = b;
    vector<Perm> gens;
    // x -> x + 1, x -> alpha*x, x -> 1/x
    { Perm p(9); for (int x = 0; x < 8; ++x) p[x] = (uint8_t)(x ^ 1); p[8] = 8; gens.push_back(p); }
    { Perm p(9); for (int x = 0; x < 8; ++x) p[x] = (uint8_t)mul8(2, x); p[8] = 8; gens.push_back(p); }
    { Perm p(9); p[0] = 8; p[8] = 0; for (int x = 1; x < 8; ++x) p[x] = (uint8_t)inv8[x]; gens.push_back(p); }
    if (include_frob) {
        Perm p(9); for (int x = 0; x < 8; ++x) p[x] = (uint8_t)mul8(x, x); p[8] = 8; gens.push_back(p);
    }
    return gen_subgroup(9, gens);
}

// Build AGL(1, 9) (order 72) and AGL(2, 3) (order 432) over GF(9) = F_3[i]/(i^2+1)
vector<Perm> build_agl1_9() {
    auto add9 = [](int a, int b) {
        int a0 = a % 3, a1 = a / 3, b0 = b % 3, b1 = b / 3;
        return ((a0 + b0) % 3) + 3 * ((a1 + b1) % 3);
    };
    auto mul9 = [](int a, int b) {
        int a0 = a % 3, a1 = a / 3, b0 = b % 3, b1 = b / 3;
        int c0 = ((a0 * b0 - a1 * b1) % 3 + 3) % 3;
        int c1 = (a0 * b1 + a1 * b0) % 3;
        return c0 + 3 * c1;
    };
    // primitive root in F_9: 1 + i = 4 (4^2 = 2i=6, 4^4 = -1=2, order 8!)
    vector<Perm> gens;
    { Perm p(9); for (int x = 0; x < 9; ++x) p[x] = (uint8_t)add9(x, 1); gens.push_back(p); }
    { Perm p(9); for (int x = 0; x < 9; ++x) p[x] = (uint8_t)add9(x, 3); gens.push_back(p); }
    { Perm p(9); for (int x = 0; x < 9; ++x) p[x] = (uint8_t)mul9(4, x); gens.push_back(p); }
    return gen_subgroup(9, gens);
}

// Evaluate right-coset quotient S_n / H for any n <= 9 (using Lehmer rank array of size n! <= 362880)
pair<int, vector<Perm>> search_cosets(int n, int d_min, const string& name, const vector<Perm>& H,
                                      int restarts = 80, int steps = 2000) {
    int max_lcs = n - d_min;
    int m = (int)H.size();
    int N = 1; for (int i = 2; i <= n; ++i) N *= i;

    vector<int> fact(n + 1, 1);
    for (int i = 2; i <= n; ++i) fact[i] = fact[i - 1] * i;
    auto perm_rank = [&](const Perm& p) {
        int r = 0;
        for (int i = 0; i < n; ++i) {
            int sm = 0;
            for (int j = i + 1; j < n; ++j) if (p[j] < p[i]) sm++;
            r += sm * fact[n - 1 - i];
        }
        return r;
    };

    vector<uint8_t> vis(N, 0);
    vector<Perm> reps, rep_invs;
    Perm p(n); iota(p.begin(), p.end(), 0);
    int r_idx = 0;
    do {
        if (!vis[r_idx]) {
            Perm inv_p = invert(p);
            bool ok = true;
            for (const auto& h : H) {
                Perm hp = compose(h, p);
                vis[perm_rank(hp)] = 1;
                if (ok && hp != p && lcs_perm(inv_p.data(), hp.data(), n) > max_lcs) ok = false;
            }
            if (ok) { reps.push_back(p); rep_invs.push_back(inv_p); }
        }
        ++r_idx;
    } while (next_permutation(p.begin(), p.end()));

    int V = (int)reps.size();
    if (V == 0) {
        cout << "  [" << name << " |H|=" << m << "] adm=0\n" << flush;
        return {0, {}};
    }
    if (V > 6500) {
        cout << "  [" << name << " |H|=" << m << "] adm=" << V << " (skipping dense)\n" << flush;
        return {0, {}};
    }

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
                if (lcs_perm(inv_i, orbits[j][k].data(), n) > max_lcs) { conflict = true; break; }
            }
            if (conflict) {
                conf[(size_t)i * W + (j >> 6)] |= (1ULL << (j & 63));
                conf[(size_t)j * W + (i >> 6)] |= (1ULL << (i & 63));
                adj[i].push_back(j);
                adj[j].push_back(i);
            }
        }
    }

    mt19937_64 rng(77777ULL + 131 * n + 17 * d_min + m);
    vector<int> deg_in(V), pos_in(V), bxor(V), order(V);
    vector<uint8_t> in_c(V);
    iota(order.begin(), order.end(), 0);
    int best_r = 0; vector<int> best_sel;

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
                        if (!((rv[prev >> 6] >> (prev & 63)) & 1ULL)) { imp_b = bpos; u1 = prev; u2 = v; break; }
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

    vector<Perm> full_code;
    for (int idx : best_sel)
        for (const auto& q : orbits[idx]) full_code.push_back(q);
    cout << "  [" << name << " |H|=" << m << "] adm=" << V
         << " cosets=" << best_r << " => SIZE = " << full_code.size() << "\n" << flush;
    return {(int)full_code.size(), full_code};
}

// Check single-coset best Ulam distance of a large subgroup H <= S_n
void check_single_coset_max_dist(int n, const string& name, const vector<Perm>& H) {
    // Check ALL d_min = 2..n-2: how many admissible cosets exist?
    int m = (int)H.size();
    int N = 1; for (int i = 2; i <= n; ++i) N *= i;
    vector<int> fact(n + 1, 1); for (int i = 2; i <= n; ++i) fact[i] = fact[i - 1] * i;
    auto perm_rank = [&](const Perm& p) {
        int r = 0;
        for (int i = 0; i < n; ++i) {
            int sm = 0; for (int j = i + 1; j < n; ++j) if (p[j] < p[i]) sm++;
            r += sm * fact[n - 1 - i];
        }
        return r;
    };
    vector<uint8_t> vis(N, 0);
    vector<int> adm_by_d(n + 1, 0);
    Perm p(n); iota(p.begin(), p.end(), 0);
    int r_idx = 0;
    do {
        if (!vis[r_idx]) {
            Perm inv_p = invert(p);
            int min_d = n;
            for (const auto& h : H) {
                Perm hp = compose(h, p);
                vis[perm_rank(hp)] = 1;
                if (hp != p) {
                    int dd = n - lcs_perm(inv_p.data(), hp.data(), n);
                    if (dd < min_d) min_d = dd;
                }
            }
            for (int d = 1; d <= min_d; ++d) adm_by_d[d]++;
        }
        ++r_idx;
    } while (next_permutation(p.begin(), p.end()));
    cout << "  SINGLE-COSET SPECTRUM [" << name << " |H|=" << m << " on S_" << n << "]:";
    for (int d = 2; d <= n - 1; ++d) if (adm_by_d[d] > 0) cout << " d>=" << d << ":" << adm_by_d[d] << "cosets";
    cout << "\n" << flush;
}

int main() {
    cout << "=== 1. Extended Subgroups of S_7 (d=3) ===\n";
    {
        int n = 7;
        // B3 = C2 wr S3 on 6 points (order 48)
        auto B3 = gen_subgroup(n, {from_cycles(n, {{0,1}}), from_cycles(n, {{0,2},{1,3}}), from_cycles(n, {{0,4},{1,5}})});
        // S3 wr C2 on 6 points (order 72)
        auto S3wC2 = gen_subgroup(n, {from_cycles(n, {{0,1,2}}), from_cycles(n, {{0,1}}), from_cycles(n, {{0,3},{1,4},{2,5}})});
        // C3 x S3 on 6 points (order 18)
        auto C3xS3 = gen_subgroup(n, {from_cycles(n, {{0,1,2}}), from_cycles(n, {{3,4,5}}), from_cycles(n, {{3,4}})});
        // S3 x C2 on 5+2 (order 12)
        auto S3xC2_5 = gen_subgroup(n, {from_cycles(n, {{0,1,2}}), from_cycles(n, {{0,1},{3,4}}), from_cycles(n, {{5,6}})});
        // C4 x C2 on 6 (order 8)
        auto C4xC2 = gen_subgroup(n, {from_cycles(n, {{0,1,2,3}}), from_cycles(n, {{4,5}})});
        // D4_on6 = < (0123), (02)(45) > (order 8)
        auto D4_6b = gen_subgroup(n, {from_cycles(n, {{0,1,2,3},{4,5}}), from_cycles(n, {{0,2},{4,5}})});
        // A4 on 4 + C3 on 3 (order 36)
        auto A4xC3 = gen_subgroup(n, {from_cycles(n, {{0,1,2}}), from_cycles(n, {{0,1},{2,3}}), from_cycles(n, {{4,5,6}})});
        // S4 on 4 + C3 on 3 (order 72)
        auto S4_diag3 = gen_subgroup(n, {from_cycles(n, {{0,1,2},{4,5,6}}), from_cycles(n, {{0,1},{2,3}}), from_cycles(n, {{0,2},{4,5}})});
        // A5 on 5 (order 60) and on 6 via PSL(2,5) (order 60)
        auto PSL2_5 = build_pgl2_prime(5, true);
        for (auto& p : PSL2_5) p.push_back(6);
        auto PGL2_5 = build_pgl2_prime(5, false);
        for (auto& p : PGL2_5) p.push_back(6);
        // A4xC2 on 6 (order 24)
        auto A4xC2_6 = gen_subgroup(n, {from_cycles(n, {{0,1,2},{3,4,5}}), from_cycles(n, {{0,3},{1,4}}), from_cycles(n, {{0,3},{1,4},{2,5}})});
        // S4 acting on 6 edges of K4 (24) — wait let's check both S4_6 and PGL(2,5) and PSL(2,7)!
        auto PSL2_7_on7 = gen_subgroup(n, {from_cycles(n, {{0,1,2,3,4,5,6}}), from_cycles(n, {{1,2,4},{3,6,5}}), from_cycles(n, {{0,1},{2,4}})});
        // Wait check order of PSL2_7_on7!

        for (auto& [nm, H] : vector<pair<string, vector<Perm>>>{
            {"B3", B3}, {"S3wC2", S3wC2}, {"C3xS3", C3xS3}, {"S3xC2_5", S3xC2_5},
            {"C4xC2", C4xC2}, {"D4_6b", D4_6b}, {"A4xC3", A4xC3}, {"S4_diag3", S4_diag3},
            {"PSL2_5_on6", PSL2_5}, {"PGL2_5_on6", PGL2_5}, {"A4xC2_6", A4xC2_6}, {"PSL2_7_on7", PSL2_7_on7}
        }) {
            if (H.size() <= 500) check_single_coset_max_dist(7, nm, H);
            if (H.size() <= 168) search_cosets(7, 3, nm, H, 80, 2000);
        }
    }

    cout << "\n=== 2. Projective / Affine / Transitive Subgroups of S_8 ===\n";
    {
        auto PSL2_7 = build_pgl2_prime(7, true);
        auto PGL2_7 = build_pgl2_prime(7, false);
        auto AGL1_8 = build_agl1_8(false);
        auto AGammaL1_8 = build_agl1_8(true);
        // S4 acting regularly/transitively on 8 points (e.g. vertices of cube = C2 x S4? No, order 24 transitive on 8: GL(2,3) has 48, SL(2,3) has 24!)
        auto SL2_3 = gen_subgroup(8, {from_cycles(8, {{0,1,2,3},{4,5,6,7}}), from_cycles(8, {{0,4,2,6},{1,7,3,5}}), from_cycles(8, {{1,4,5},{3,6,7}})});
        auto S4_on8_a = gen_subgroup(8, {from_cycles(8, {{0,1,2,3},{4,5,6,7}}), from_cycles(8, {{0,4,1},{2,5,3},{6,7}})});
        // C2^3 : S3 (order 48) / C2 wr A4 (order 96) / AGL(3,2) too big (1344)
        // Hol(C8) = C8 : C2^2 (order 32)
        auto HolC8 = gen_subgroup(8, {from_cycles(8, {{0,1,2,3,4,5,6,7}}), from_cycles(8, {{1,3},{5,7}}), from_cycles(8, {{1,5},{3,7}})});
        // F42 on 7 + fixed 8
        auto F42_8 = gen_subgroup(8, {from_cycles(8, {{0,1,2,3,4,5,6}}), from_cycles(8, {{1,3,2,6,4,5}})});
        // PGL(2,5) on 6 + swap(6,7) or fixed
        auto PGL2_5_8 = build_pgl2_prime(5, false);
        for (auto& p : PGL2_5_8) { p.push_back(6); p.push_back(7); }

        for (auto& [nm, H] : vector<pair<string, vector<Perm>>>{
            {"PSL2_7", PSL2_7}, {"PGL2_7", PGL2_7}, {"AGL1_8", AGL1_8}, {"AGammaL1_8", AGammaL1_8},
            {"SL2_3_try", SL2_3}, {"HolC8", HolC8}, {"F42_8", F42_8}, {"PGL2_5_8", PGL2_5_8}
        }) {
            if (H.size() <= 400) check_single_coset_max_dist(8, nm, H);
            if (H.size() <= 400) {
                search_cosets(8, 3, nm + "_d3", H, 80, 2000);
                search_cosets(8, 4, nm + "_d4", H, 80, 2000);
                search_cosets(8, 5, nm + "_d5", H, 80, 2000);
            }
        }
    }

    cout << "\n=== 3. Projective / Affine Subgroups of S_9 ===\n";
    {
        auto AGL1_9 = build_agl1_9();
        auto PGL2_8 = build_pgl2_8(false);
        auto PGammaL2_8 = build_pgl2_8(true);
        auto PSL2_7_9 = build_pgl2_prime(7, true);
        for (auto& p : PSL2_7_9) p.push_back(8);
        auto PGL2_7_9 = build_pgl2_prime(7, false);
        for (auto& p : PGL2_7_9) p.push_back(8);

        for (auto& [nm, H] : vector<pair<string, vector<Perm>>>{
            {"AGL1_9", AGL1_9}, {"PGL2_8", PGL2_8}, {"PGammaL2_8", PGammaL2_8},
            {"PSL2_7_9", PSL2_7_9}, {"PGL2_7_9", PGL2_7_9}
        }) {
            check_single_coset_max_dist(9, nm, H);
            for (int d : {3, 4, 5, 6}) {
                search_cosets(9, d, nm + "_d" + to_string(d), H, 60, 1500);
            }
        }
    }
    return 0;
}
