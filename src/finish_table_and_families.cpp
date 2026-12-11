#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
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
inline int lis_len(const uint8_t* p, int n) {
    uint8_t tails[32]; int len = 0;
    for (int i = 0; i < n; ++i) {
        uint8_t x = p[i]; int l = 0, r = len;
        while (l < r) { int m = (l + r) >> 1; if (tails[m] < x) l = m + 1; else r = m; }
        tails[l] = x; if (l == len) ++len;
    }
    return len;
}
inline int lcs_perm(const uint8_t* inv_a, const uint8_t* b, int n) {
    uint8_t tails[32]; int len = 0;
    for (int i = 0; i < n; ++i) {
        uint8_t x = inv_a[b[i]]; int l = 0, r = len;
        while (l < r) { int m = (l + r) >> 1; if (tails[m] < x) l = m + 1; else r = m; }
        tails[l] = x; if (l == len) ++len;
    }
    return len;
}
vector<Perm> gen_subgroup(int n, const vector<Perm>& gens, int max_order = 3000) {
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

// 1. Save exact C9 coset for A_U(9, 6) >= 9!
void build_code_9_6() {
    auto C9 = gen_subgroup(9, {from_cycles(9, {{0,1,2,3,4,5,6,7,8}})});
    Perm p(9); iota(p.begin(), p.end(), 0);
    do {
        Perm inv_p = invert(p);
        int md = 9;
        for (const auto& h : C9) {
            Perm hp = compose(h, p);
            if (hp != p) md = min(md, 9 - lcs_perm(inv_p.data(), hp.data(), 9));
        }
        if (md >= 6) {
            vector<Perm> code;
            for (const auto& h : C9) code.push_back(compose(h, p));
            save_code("data/code_9_6.txt", code);
            cout << "Saved A_U(9, 6) >= 9 (single C9 coset, min_d=" << md << ")\n";
            return;
        }
    } while (next_permutation(p.begin(), p.end()));
}

// 2. Fast randomized greedy + local search for A_U(10, 6), A_U(10, 7), A_U(10, 8)!
// Also lift our best n=9 codes (code_9_5 size 32 -> (10,6); code_9_6 size 9 -> (10,7)) AND search directly on S_10!
void search_s10_high_d(int d_min, int n_restarts, const string& out_path) {
    int n = 10, max_lcs = n - d_min;
    mt19937_64 rng(777111ULL + 131 * d_min);
    vector<Perm> best_code;

    // Strategy A: random greedy directly on S_10 (for large d_min >= 6, codes are small <= 40 so random sampling is super fast!)
    for (int r = 0; r < n_restarts; ++r) {
        vector<Perm> code, invs;
        Perm id(n); iota(id.begin(), id.end(), 0);
        code.push_back(id); invs.push_back(id);

        Perm cand(n); iota(cand.begin(), cand.end(), 0);
        int fails = 0;
        int max_fails = (d_min == 6) ? 12000 : ((d_min == 7) ? 25000 : 15000);
        while (fails < max_fails) {
            shuffle(cand.begin(), cand.end(), rng);
            bool ok = true;
            for (size_t i = 0; i < code.size(); ++i) {
                if (lcs_perm(invs[i].data(), cand.data(), n) > max_lcs) { ok = false; break; }
            }
            if (ok) {
                code.push_back(cand);
                invs.push_back(invert(cand));
                fails = 0;
            } else {
                fails++;
            }
        }
        if (code.size() > best_code.size()) {
            best_code = code;
            cout << "  [S10 d=" << d_min << " r=" << r << "] NEW BEST >= " << best_code.size() << "\n" << flush;
        }
    }

    // Strategy B: Also try subgroup cosets of C10, D10, C5xC2, D5, C8, C9, F20, A4 in S_10 for d=6, 7!
    vector<pair<string, vector<Perm>>> subs = {
        {"C10", gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4,5,6,7,8,9}})})},
        {"D10", gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4,5,6,7,8,9}}), from_cycles(10, {{0,9},{1,8},{2,7},{3,6},{4,5}})})},
        {"C9_10", gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4,5,6,7,8}})})},
        {"F20_55", gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4},{5,6,7,8,9}}), from_cycles(10, {{1,2,4,3},{6,7,9,8}})})},
        {"D8_10", gen_subgroup(10, {from_cycles(10, {{0,1,2,3,4,5,6,7}}), from_cycles(10, {{0,7},{1,6},{2,5},{3,4},{8,9}})})},
    };
    for (auto& [nm, H] : subs) {
        int m = (int)H.size();
        // Sample 200,000 random coset reps to find admissible cosets, then greedily pack them!
        vector<Perm> adm_reps, adm_invs;
        vector<vector<Perm>> adm_orbs;
        Perm p(10); iota(p.begin(), p.end(), 0);
        for (int t = 0; t < 150000 && adm_reps.size() < 200; ++t) {
            shuffle(p.begin(), p.end(), rng);
            Perm inv_p = invert(p);
            bool ok = true;
            for (const auto& h : H) {
                Perm hp = compose(h, p);
                if (hp != p && lcs_perm(inv_p.data(), hp.data(), 10) > max_lcs) { ok = false; break; }
            }
            if (ok) {
                // Check compatibility with already selected cosets
                bool compat = true;
                for (const auto& orb : adm_orbs) {
                    for (int k = 0; k < m; ++k) if (lcs_perm(inv_p.data(), orb[k].data(), 10) > max_lcs) { compat = false; break; }
                    if (!compat) break;
                }
                if (compat) {
                    adm_reps.push_back(p); adm_invs.push_back(inv_p);
                    vector<Perm> orb; for (const auto& h : H) orb.push_back(compose(h, p));
                    adm_orbs.push_back(std::move(orb));
                }
            }
        }
        int sz = (int)adm_orbs.size() * m;
        if (sz > (int)best_code.size()) {
            best_code.clear();
            for (const auto& orb : adm_orbs) for (const auto& q : orb) best_code.push_back(q);
            cout << "  [S10 d=" << d_min << " sub=" << nm << "] NEW BEST >= " << best_code.size() << "\n" << flush;
        }
    }

    // Verify & save!
    bool ok = true; int md = n;
    for (size_t i = 0; i < best_code.size(); ++i) {
        Perm inv = invert(best_code[i]);
        for (size_t j = i + 1; j < best_code.size(); ++j) {
            int dd = n - lcs_perm(inv.data(), best_code[j].data(), n);
            md = min(md, dd); if (dd < d_min) ok = false;
        }
    }
    cout << "RESULT A_U(10, " << d_min << ") >= " << best_code.size() << " (min_d=" << md << ", ok=" << ok << ")\n" << flush;
    if (ok) save_code(out_path, best_code);
}

// 3. Optimize single-coset ordering g in S_n for a subgroup H <= S_n to maximize min_{h != id} d_U(g, h*g) = n - max_{h != id} LIS(g^-1 h g)!
void optimize_group_ordering(int n, const string& name, const vector<Perm>& H, int restarts, int steps) {
    // Exclude identity
    vector<Perm> H_nz;
    Perm id(n); iota(id.begin(), id.end(), 0);
    for (const auto& h : H) if (h != id) H_nz.push_back(h);

    auto eval_g = [&](const Perm& g) -> pair<int, int> {
        // Compute max LIS(g^{-1} h g) AND count of elements achieving max LIS (smooth tie-breaker!)
        Perm inv_g = invert(g);
        int max_lis = 0, cnt_max = 0;
        uint8_t buf[32];
        for (const auto& h : H_nz) {
            for (int i = 0; i < n; ++i) buf[i] = inv_g[h[g[i]]];
            int L = lis_len(buf, n);
            if (L > max_lis) { max_lis = L; cnt_max = 1; }
            else if (L == max_lis) cnt_max++;
        }
        return {max_lis, cnt_max};
    };

    mt19937_64 rng(999123ULL + n * 17 + H.size());
    int best_lis = n, best_cnt = (int)H.size();
    Perm best_g = id;

    for (int r = 0; r < restarts; ++r) {
        Perm g = id; shuffle(g.begin(), g.end(), rng);
        auto [cur_l, cur_c] = eval_g(g);
        for (int st = 0; st < steps; ++st) {
            int i = rng() % n, j = rng() % n;
            if (i == j) continue;
            swap(g[i], g[j]);
            auto [nl, nc] = eval_g(g);
            if (nl < cur_l || (nl == cur_l && nc <= cur_c)) {
                cur_l = nl; cur_c = nc;
                if (cur_l < best_lis || (cur_l == best_lis && cur_c < best_cnt)) {
                    best_lis = cur_l; best_cnt = cur_c; best_g = g;
                }
            } else {
                swap(g[i], g[j]);
            }
        }
    }
    int best_d = n - best_lis;
    cout << "SINGLE-GROUP OPT [" << name << " on S_" << n << ", |H|=" << H.size()
         << "]: min_d >= " << best_d << " (max_LIS=" << best_lis << ", count=" << best_cnt << ")\n" << flush;
    // Save ordering g
    cout << "  best_g = [";
    for (int i = 0; i < n; ++i) cout << (int)best_g[i] << (i + 1 == n ? "]\n" : ",");
}

int main() {
    build_code_9_6();
    search_s10_high_d(6, 40, "data/code_10_6.txt");
    search_s10_high_d(7, 40, "data/code_10_7.txt");
    search_s10_high_d(8, 30, "data/code_10_8.txt");

    // Test Johnson edge-action S_6 and A_6 on C(6,2)=15 points!
    {
        vector<pair<int,int>> pairs;
        for (int i = 0; i < 6; ++i) for (int j = i + 1; j < 6; ++j) pairs.push_back({i, j});
        auto lift_s6 = [&](const Perm& s6) {
            Perm p(15);
            for (int k = 0; k < 15; ++k) {
                int a = s6[pairs[k].first], b = s6[pairs[k].second]; if (a > b) swap(a, b);
                p[k] = (uint8_t)(find(pairs.begin(), pairs.end(), make_pair(a, b)) - pairs.begin());
            }
            return p;
        };
        auto S6_15 = gen_subgroup(15, {lift_s6({1,2,3,4,5,0}), lift_s6({1,0,2,3,4,5})}, 1000);
        auto A6_15 = gen_subgroup(15, {lift_s6({1,2,3,4,5,0}), lift_s6({1,2,0,3,4,5})}, 1000);
        optimize_group_ordering(15, "S6_on_edges(15)", S6_15, 25, 300);
        optimize_group_ordering(15, "A6_on_edges(15)", A6_15, 25, 300);
    }

    // Test PGL(2, 11) (order 1320) and PSL(2, 11) (order 660) on PG(1, 11) (n = 12)!
    {
        int q = 11, n = 12;
        auto modinv = [&](int x) { x=(x%q+q)%q; for(int y=1;y<q;++y) if((x*y)%q==1) return y; return 0; };
        set<int> sq; for(int x=1;x<q;++x) sq.insert((x*x)%q);
        vector<Perm> PGL11, PSL11;
        set<Perm> s_pgl, s_psl;
        for (int a=0;a<q;++a) for (int b=0;b<q;++b) for (int c=0;c<q;++c) for (int d=0;d<q;++d) {
            int det = ((a*d - b*c)%q + q)%q; if (det == 0) continue;
            Perm p(n);
            for (int x=0;x<q;++x) { int num=(a*x+b)%q, den=(c*x+d)%q; p[x] = (den==0)?11:(uint8_t)((num*modinv(den))%q); }
            p[11] = (c==0)?11:(uint8_t)((a*modinv(c))%q);
            if (s_pgl.insert(p).second) PGL11.push_back(p);
            if (sq.count(det) && s_psl.insert(p).second) PSL11.push_back(p);
        }
        optimize_group_ordering(12, "PSL(2,11)_on_12", PSL11, 25, 250);
        optimize_group_ordering(12, "PGL(2,11)_on_12", PGL11, 25, 250);
    }
    return 0;
}
