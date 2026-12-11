#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>

using namespace std;
using Perm = vector<uint8_t>;

inline int lcs_perm(const uint8_t* inv_a, const uint8_t* b, int n) {
    uint8_t tails[16]; int len = 0;
    for (int i = 0; i < n; ++i) {
        uint8_t x = inv_a[b[i]]; int l = 0, r = len;
        while (l < r) { int m = (l + r) >> 1; if (tails[m] < x) l = m + 1; else r = m; }
        tails[l] = x; if (l == len) ++len;
    }
    return len;
}

// Levenshtein's (n, 2) Ulam code of EXACT size (n-1)!:
// Wait: recall Levenshtein (1992) proved A_U(n, 2) = (n-1)! using the VT-code on the Lehmer/inversion/signature binary string!
// Specifically: map pi in S_n to binary string b_i = [pi[i] < pi[i+1]] for i=0..n-2 (length n-1),
// or simpler: sum_{i=0}^{n-2} (i+1) * [pi[i] > pi[i+1]] == c (mod n) !!
// WAIT: Check if sum_{i=1}^{n-1} i * [pi[i-1] > pi[i]] == 0 (mod n) gives an EXACT (n, 2)-Ulam code of size (n-1)!
// Let's verify!! If you delete 1 element from pi, how does the VT syndrome change?
// Actually Levenshtein's exact formula uses the binary signature y(pi) of length n-1 where y_i = 1 iff pi[i] > pi[i+1],
// wait: deleting one element from pi deletes one bit or merges two bits in y(pi), which is a single-deletion in y(pi)!
// Specifically, Levenshtein (1992): { pi in S_n : sum_{i=1}^{n-1} i * y_i == a (mod n) } has size (n-1)! and d_U >= 2!
// Let's verify it right here!
vector<Perm> levenshtein_d2(int n, int residue = 0) {
    vector<Perm> code;
    Perm p(n); iota(p.begin(), p.end(), 0);
    do {
        int s = 0;
        for (int i = 0; i < n - 1; ++i) if (p[i] > p[i + 1]) s += (i + 1);
        if (s % n == residue) code.push_back(p);
    } while (next_permutation(p.begin(), p.end()));
    return code;
}

// Alternative (n, 2) code: cyclic shift / VT on inverse permutation!
vector<Perm> levenshtein_d2_inv(int n, int residue = 0) {
    vector<Perm> code;
    Perm p(n); iota(p.begin(), p.end(), 0);
    do {
        Perm inv(n); for (int i = 0; i < n; ++i) inv[p[i]] = (uint8_t)i;
        int s = 0;
        for (int i = 0; i < n - 1; ++i) if (inv[i] > inv[i + 1]) s += (i + 1);
        if (s % n == residue) code.push_back(p);
    } while (next_permutation(p.begin(), p.end()));
    return code;
}

// Lift a base (n-1, d-1)-code B into an (n, d)-code by inserting symbol (n-1) at a chosen position p in {0..n-1}
// for a subset of codewords in B! (At most 1 lifted codeword per base codeword, since two lifts of the same base
// codeword have LCS = n-1 => d_U = 1 < d!)
// Candidate graph has V = |B| * n vertices!
vector<Perm> lift_code(int n, int d_min, const vector<Perm>& base, const string& label,
                       int restarts = 80, int steps = 4000) {
    int max_lcs = n - d_min;
    int M = (int)base.size();
    int V = M * n;
    vector<Perm> cands(V), cand_invs(V);
    for (int i = 0; i < M; ++i) {
        for (int pos = 0; pos < n; ++pos) {
            int v = i * n + pos;
            Perm q; q.reserve(n);
            for (int k = 0; k < pos; ++k) q.push_back(base[i][k]);
            q.push_back((uint8_t)(n - 1));
            for (int k = pos; k < n - 1; ++k) q.push_back(base[i][k]);
            Perm inv(n); for (int k = 0; k < n; ++k) inv[q[k]] = (uint8_t)k;
            cands[v] = std::move(q);
            cand_invs[v] = std::move(inv);
        }
    }

    int W = (V + 63) / 64;
    vector<uint64_t> conf((size_t)V * W, 0ULL);
    vector<vector<int>> adj(V);
    for (int i = 0; i < V; ++i) {
        const uint8_t* inv_i = cand_invs[i].data();
        int bi = i / n;
        for (int j = i + 1; j < V; ++j) {
            bool bad = (j / n == bi); // same base codeword => always d_U = 1 < d_min
            if (!bad && lcs_perm(inv_i, cands[j].data(), n) > max_lcs) bad = true;
            if (bad) {
                conf[(size_t)i * W + (j >> 6)] |= (1ULL << (j & 63));
                conf[(size_t)j * W + (i >> 6)] |= (1ULL << (i & 63));
                adj[i].push_back(j);
                adj[j].push_back(i);
            }
        }
    }

    mt19937_64 rng(424242ULL + 131 * n + 17 * d_min);
    vector<int> deg_in(V), pos_in(V), bxor(V), order(V);
    vector<uint8_t> in_c(V);
    iota(order.begin(), order.end(), 0);
    int best_sz = 0; vector<int> best_sel;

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
                if (sel.size() > 2) {
                    rem_v(rng() % sel.size()); rem_v(rng() % sel.size());
                    shuffle(order.begin(), order.end(), rng);
                    for (int v : order) if (!in_c[v] && deg_in[v] == 0) add_v(v);
                }
                no_imp += 15;
            }
            if ((int)sel.size() > best_sz) { best_sz = (int)sel.size(); best_sel = sel; }
        }
    }

    vector<Perm> res;
    for (int v : best_sel) res.push_back(cands[v]);
    // Verify!
    bool ok = true; int md = n;
    for (size_t i = 0; i < res.size(); ++i) {
        Perm inv(n); for (int k = 0; k < n; ++k) inv[res[i][k]] = (uint8_t)k;
        for (size_t j = i + 1; j < res.size(); ++j) {
            int dd = n - lcs_perm(inv.data(), res[j].data(), n);
            md = min(md, dd); if (dd < d_min) ok = false;
        }
    }
    cout << "LIFT [" << label << "] base=" << M << " -> (n=" << n << ", d=" << d_min
         << ") SIZE = " << res.size() << " (min_d=" << md << ", ok=" << ok << ")\n" << flush;
    return res;
}

vector<Perm> load_code(const string& path, int n) {
    ifstream fin(path);
    vector<Perm> res;
    while (true) {
        Perm p(n);
        bool good = true;
        for (int i = 0; i < n; ++i) { int x; if (!(fin >> x)) { good = false; break; } p[i] = (uint8_t)x; }
        if (!good) break;
        res.push_back(p);
    }
    return res;
}

int main() {
    // Verify Levenshtein (6, 2) code first!
    for (int r = 0; r < 6; ++r) {
        auto L6 = levenshtein_d2(6, r);
        bool ok = true;
        for (size_t i = 0; i < L6.size() && ok; ++i) {
            Perm inv(6); for (int k = 0; k < 6; ++k) inv[L6[i][k]] = (uint8_t)k;
            for (size_t j = i + 1; j < L6.size(); ++j)
                if (6 - lcs_perm(inv.data(), L6[j].data(), 6) < 2) { ok = false; break; }
        }
        if (r == 0) cout << "Levenshtein(6,2) r=0 size=" << L6.size() << " verified=" << ok << "\n";
        if (ok) {
            auto lifted = lift_code(7, 3, L6, "Lev(6,2) r=" + to_string(r), 100, 3000);
            if (lifted.size() > 72) {
                ofstream fout("data/code_7_3_lifted.txt");
                for (auto& p : lifted) for (int k = 0; k < 7; ++k) fout << (int)p[k] << (k == 6 ? '\n' : ' ');
            }
        }
    }

    // Also test Levenshtein_inv(6,2) -> (7,3)!
    for (int r = 0; r < 3; ++r) {
        auto L6i = levenshtein_d2_inv(6, r);
        bool ok = true;
        for (size_t i = 0; i < L6i.size() && ok; ++i) {
            Perm inv(6); for (int k = 0; k < 6; ++k) inv[L6i[i][k]] = (uint8_t)k;
            for (size_t j = i + 1; j < L6i.size(); ++j)
                if (6 - lcs_perm(inv.data(), L6i[j].data(), 6) < 2) { ok = false; break; }
        }
        cout << "LevInv(6,2) r=" << r << " size=" << L6i.size() << " verified=" << ok << "\n";
        if (ok) lift_code(7, 3, L6i, "LevInv(6,2) r=" + to_string(r), 100, 3000);
    }

    // Also lift our 72-codeword (7, 3) code -> (8, 4)!
    auto c73 = load_code("data/code_7_3.txt", 7);
    auto lifted84 = lift_code(8, 4, c73, "code_7_3(72) -> (8,4)", 120, 4000);
    if (lifted84.size() > 48) {
        ofstream fout("data/code_8_4_lifted.txt");
        for (auto& p : lifted84) for (int k = 0; k < 8; ++k) fout << (int)p[k] << (k == 7 ? '\n' : ' ');
    }

    // Lift Levenshtein(7, 2) (size 720!) -> (8, 3)! (V = 5760 vertices!)
    for (int r : {0, 1, 2}) {
        auto L7 = levenshtein_d2(7, r);
        auto lifted83 = lift_code(8, 3, L7, "Lev(7,2) r=" + to_string(r) + " -> (8,3)", 25, 2500);
        if (lifted83.size() > 384) {
            ofstream fout("data/code_8_3_lifted.txt");
            for (auto& p : lifted83) for (int k = 0; k < 8; ++k) fout << (int)p[k] << (k == 7 ? '\n' : ' ');
        }
    }

    // Lift our 384-codeword (8, 3) code -> (9, 4)! (V = 384*9 = 3456 vertices!)
    auto c83 = load_code("data/code_8_3.txt", 8);
    auto lifted94 = lift_code(9, 4, c83, "code_8_3(384) -> (9,4)", 40, 2500);
    if (lifted94.size() > 144) {
        ofstream fout("data/code_9_4.txt");
        for (auto& p : lifted94) for (int k = 0; k < 9; ++k) fout << (int)p[k] << (k == 8 ? '\n' : ' ');
    }

    // Lift our 48-codeword (8, 4) code -> (9, 5)! (V = 48*9 = 432 vertices!)
    auto c84 = load_code("data/code_8_4.txt", 8);
    auto lifted95 = lift_code(9, 5, c84, "code_8_4(48) -> (9,5)", 120, 4000);
    if (!lifted95.empty()) {
        ofstream fout("data/code_9_5.txt");
        for (auto& p : lifted95) for (int k = 0; k < 9; ++k) fout << (int)p[k] << (k == 8 ? '\n' : ' ');
    }
    return 0;
}
