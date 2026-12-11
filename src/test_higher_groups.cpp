#include <algorithm>
#include <chrono>
#include <cstdint>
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
vector<Perm> gen_subgroup(int n, const vector<Perm>& gens, int max_order = 6000) {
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

void optimize_group_ordering(int n, const string& name, const vector<Perm>& H, int restarts, int steps) {
    vector<Perm> H_nz;
    Perm id(n); iota(id.begin(), id.end(), 0);
    for (const auto& h : H) if (h != id) H_nz.push_back(h);

    auto eval_g = [&](const Perm& g) -> pair<int, int> {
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

    mt19937_64 rng(777333ULL + n * 17 + H.size());
    int best_lis = n, best_cnt = (int)H.size();
    Perm best_g = id;

    for (int r = 0; r < restarts; ++r) {
        Perm g = id; shuffle(g.begin(), g.end(), rng);
        auto [cur_l, cur_c] = eval_g(g);
        for (int st = 0; st < steps; ++st) {
            int i = rng() % n, j = rng() % n; if (i == j) continue;
            swap(g[i], g[j]);
            auto [nl, nc] = eval_g(g);
            if (nl < cur_l || (nl == cur_l && nc <= cur_c)) {
                cur_l = nl; cur_c = nc;
                if (cur_l < best_lis || (cur_l == best_lis && cur_c < best_cnt)) {
                    best_lis = cur_l; best_cnt = cur_c; best_g = g;
                }
            } else swap(g[i], g[j]);
        }
    }
    cout << "SINGLE-GROUP OPT [" << name << " on S_" << n << ", |H|=" << H.size()
         << "]: min_d >= " << (n - best_lis) << " (max_LIS=" << best_lis << ", count=" << best_cnt << ")\n" << flush;
    cout << "  best_g = [";
    for (int i = 0; i < n; ++i) cout << (int)best_g[i] << (i + 1 == n ? "]\n" : ",");
}

int main() {
    // 1. True A_6 (order 360) on C(6,2)=15 edges!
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
        // Even generators of A_6: (01234)(5) and (012)(345)? No: (012) and (12345) generate A_6!
        auto A6_15 = gen_subgroup(15, {lift_s6({0,2,3,4,5,1}), lift_s6({1,2,0,3,4,5})}, 1000);
        optimize_group_ordering(15, "A6_on_edges(15)", A6_15, 30, 400);
    }

    // 2. PGL(2, 13) (order 2184) and PSL(2, 13) (order 1092) on PG(1, 13) (n = 14)!
    {
        int q = 13, n = 14;
        auto modinv = [&](int x) { x=(x%q+q)%q; for(int y=1;y<q;++y) if((x*y)%q==1) return y; return 0; };
        set<int> sq; for(int x=1;x<q;++x) sq.insert((x*x)%q);
        vector<Perm> PGL13, PSL13; set<Perm> sp, ss;
        for (int a=0;a<q;++a) for (int b=0;b<q;++b) for (int c=0;c<q;++c) for (int d=0;d<q;++d) {
            int det = ((a*d - b*c)%q + q)%q; if (det == 0) continue;
            Perm p(n);
            for (int x=0;x<q;++x) { int num=(a*x+b)%q, den=(c*x+d)%q; p[x]=(den==0)?13:(uint8_t)((num*modinv(den))%q); }
            p[13]=(c==0)?13:(uint8_t)((a*modinv(c))%q);
            if (sp.insert(p).second) PGL13.push_back(p);
            if (sq.count(det) && ss.insert(p).second) PSL13.push_back(p);
        }
        optimize_group_ordering(14, "PSL(2,13)_on_14", PSL13, 20, 250);
        optimize_group_ordering(14, "PGL(2,13)_on_14", PGL13, 20, 250);
    }

    // 3. M_11 (Mathieu group, order 7920, sharply 4-transitive on 11 points!) — test just its subgroup or M_11 itself?
    // Wait: M_11 has order 7920 on 11 points (NO non-id element fixes >= 4 points)!
    // Generators of M_11 on {0..10}: a=(0,1,2,3,4,5,6,7,8,9,10), b=(2,6,10,7)(3,9,4,5) -> wait check order!
    // Standard generators of M_11: (0,1,2,3,4,5,6,7,8,9,10) and (3,7,11,8)(4,10,5,6) (1-indexed -> 0-indexed: (2,6,10,7)(3,9,4,5))!
    {
        auto gen1 = Perm{1,2,3,4,5,6,7,8,9,10,0};
        Perm gen2(11); iota(gen2.begin(), gen2.end(), 0);
        // (2,6,10,7)(3,9,4,5)
        gen2[2]=6; gen2[6]=10; gen2[10]=7; gen2[7]=2;
        gen2[3]=9; gen2[9]=4; gen2[4]=5; gen2[5]=3;
        auto M11 = gen_subgroup(11, {gen1, gen2}, 8500);
        if (M11.size() == 7920) {
            optimize_group_ordering(11, "Mathieu_M11_on_11", M11, 12, 150);
        } else {
            cout << "M11 generator check gave order " << M11.size() << "\n";
        }
    }
    return 0;
}
