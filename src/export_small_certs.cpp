#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using namespace std;

// Export certificates for (5,3) [MultiClique <= 4.89], (6,4) [PureSchrijver <= 4.71], (7,5) [PureSchrijver <= 4.40]
double proj_capped_simplex(const vector<double>& v, double alpha, vector<double>& z) {
    int m = (int)v.size(); z.resize(m);
    double sum_pos = 0.0; vector<double> pos; pos.reserve(m);
    for (int i = 0; i < m; ++i) if (v[i] > 0.0) { sum_pos += v[i]; pos.push_back(v[i]); }
    if (sum_pos <= alpha + 1e-15) { for (int i = 0; i < m; ++i) z[i] = (v[i] > 0.0) ? v[i] : 0.0; return 0.0; }
    sort(pos.begin(), pos.end(), greater<double>());
    double psum = 0.0, mu = 0.0;
    for (int k = 0; k < (int)pos.size(); ++k) {
        psum += pos[k]; double cand = (psum - alpha) / (double)(k + 1);
        if (k + 1 == (int)pos.size() || cand >= pos[k + 1]) { mu = cand; break; }
    }
    if (mu < 0.0) mu = 0.0;
    for (int i = 0; i < m; ++i) z[i] = (v[i] > mu) ? (v[i] - mu) : 0.0;
    return mu;
}
void gen_partitions(int rem, int max_v, vector<int>& cur, vector<vector<int>>& out) {
    if (rem == 0) { out.push_back(cur); return; }
    for (int v = min(rem, max_v); v >= 1; --v) { cur.push_back(v); gen_partitions(rem - v, v, cur, out); cur.pop_back(); }
}
struct SYT { vector<int> row_of, col_of; };
void gen_syt_rec(int val, int n, const vector<int>& mu, vector<int>& cur_len, vector<int>& r_of, vector<int>& c_of, vector<SYT>& out) {
    if (val == n) { out.push_back({r_of, c_of}); return; }
    for (int r = 0; r < (int)mu.size(); ++r)
        if (cur_len[r] < mu[r] && (r == 0 || cur_len[r] < cur_len[r - 1])) {
            r_of[val] = r; c_of[val] = cur_len[r]; cur_len[r]++;
            gen_syt_rec(val + 1, n, mu, cur_len, r_of, c_of, out); cur_len[r]--;
        }
}
struct AdjTransOp { vector<double> diag, off; vector<int> partner; };
struct Irrep { vector<int> shape; int dim; vector<AdjTransOp> s_ops; };
Irrep build_irrep(int n, const vector<int>& mu) {
    vector<SYT> syts; vector<int> cur_len(mu.size(), 0), r_of(n), c_of(n);
    gen_syt_rec(0, n, mu, cur_len, r_of, c_of, syts);
    int d = (int)syts.size();
    map<vector<int>, int> syt_idx; for (int t = 0; t < d; ++t) syt_idx[syts[t].row_of] = t;
    Irrep ir{mu, d, vector<AdjTransOp>(n - 1)};
    for (int i = 0; i < n - 1; ++i) {
        auto& op = ir.s_ops[i]; op.diag.assign(d, 0.0); op.partner.assign(d, -1); op.off.assign(d, 0.0);
        for (int t = 0; t < d; ++t) {
            int r1 = syts[t].row_of[i], c1 = syts[t].col_of[i], r2 = syts[t].row_of[i+1], c2 = syts[t].col_of[i+1];
            int axial = (c2 - r2) - (c1 - r1);
            op.diag[t] = 1.0 / (double)axial;
            if (r1 != r2 && c1 != c2) {
                vector<int> sw = syts[t].row_of; swap(sw[i], sw[i+1]);
                op.partner[t] = syt_idx.at(sw);
                op.off[t] = sqrt(1.0 - 1.0 / ((double)axial * (double)axial));
            }
        }
    }
    return ir;
}
inline void apply_s_left(const AdjTransOp& op, int d, double* M) {
    for (int t = 0; t < d; ++t) {
        int u = op.partner[t];
        if (u == -1) { if (op.diag[t] < 0) { double* rt = M + t*d; for (int k = 0; k < d; ++k) rt[k] = -rt[k]; } }
        else if (u > t) {
            double a = op.diag[t], b = op.off[t]; double* rt = M + t*d; double* ru = M + u*d;
            for (int k = 0; k < d; ++k) { double xt = rt[k], xu = ru[k]; rt[k] = a*xt + b*xu; ru[k] = b*xt - a*xu; }
        }
    }
}
vector<int> perm_to_adj_trans(const uint8_t* p, int n) {
    uint8_t inv[16]; for (int i = 0; i < n; ++i) inv[p[i]] = i;
    vector<int> ops;
    for (int pass = 0; pass < n; ++pass)
        for (int j = 0; j < n - 1 - pass; ++j)
            if (inv[j] > inv[j+1]) { swap(inv[j], inv[j+1]); ops.push_back(j); }
    return ops;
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
void proj_psd(double* A, int d) {
    if (d == 1) { if (A[0] < 0.0) A[0] = 0.0; return; }
    for (int i = 0; i < d; ++i) for (int j = i+1; j < d; ++j) { double s = 0.5*(A[i*d+j]+A[j*d+i]); A[i*d+j]=A[j*d+i]=s; }
    char jobz = 'V', uplo = 'U'; __LAPACK_int N = d, lda = d, info = 0;
    vector<double> w(d); double work_q = 0; __LAPACK_int lwork = -1;
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), &work_q, &lwork, &info);
    lwork = (__LAPACK_int)work_q; vector<double> work(lwork);
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), work.data(), &lwork, &info);
    vector<double> V(A, A + d*d), VS(d*d, 0.0); int k_pos = 0;
    for (int col = 0; col < d; ++col) if (w[col] > 0.0) {
        double ev = w[col];
        for (int row = 0; row < d; ++row) VS[k_pos*d+row] = V[col*d+row]*ev;
        if (k_pos != col) for (int row = 0; row < d; ++row) V[k_pos*d+row] = V[col*d+row];
        k_pos++;
    }
    if (k_pos == 0) fill(A, A + d*d, 0.0);
    else cblas_dgemm(CblasColMajor, CblasNoTrans, CblasTrans, d, d, k_pos, 1.0, VS.data(), d, V.data(), d, 0.0, A, d);
}

struct Clique { vector<int> members; double alpha; };

void export_cert(int n, int d_min, int rounds, int iters, double rho, const string& cert_path) {
    int N = 1; for (int i = 2; i <= n; ++i) N *= i;
    int max_lcs = n - d_min;
    vector<vector<int>> parts; vector<int> cur; gen_partitions(n, n, cur, parts);
    vector<Irrep> irreps; for (auto& mu : parts) irreps.push_back(build_irrep(n, mu));
    int num_ir = (int)irreps.size();
    vector<int> off(num_ir + 1, 0); for (int m = 0; m < num_ir; ++m) off[m+1] = off[m] + irreps[m].dim * irreps[m].dim;

    vector<array<uint8_t, 8>> perms(N), invs(N);
    vector<int> dists(N), inv_idx(N), rcr_idx(N);
    map<array<uint8_t, 8>, int> pmap;
    {
        array<uint8_t, 8> p{}; for (int i = 0; i < n; ++i) p[i] = (uint8_t)i; int idx = 0;
        do {
            perms[idx] = p; for (int k = 0; k < n; ++k) invs[idx][p[k]] = (uint8_t)k;
            dists[idx] = n - lis_len(p.data(), n); pmap[p] = idx; ++idx;
        } while (next_permutation(p.begin(), p.begin() + n));
        for (int i = 0; i < N; ++i) {
            inv_idx[i] = pmap[invs[i]];
            array<uint8_t, 8> rc{}; for (int k = 0; k < n; ++k) rc[k] = (uint8_t)(n - 1 - perms[i][n - 1 - k]);
            rcr_idx[i] = pmap[rc];
        }
    }
    vector<double> Q((size_t)N * N, 0.0);
    {
        vector<double> M;
        for (int tau = 0; tau < N; ++tau) {
            auto ops = perm_to_adj_trans(perms[tau].data(), n);
            for (int m = 0; m < num_ir; ++m) {
                int d = irreps[m].dim; double sc = sqrt((double)d / (double)N);
                M.assign(d*d, 0.0); for (int i = 0; i < d; ++i) M[i*d+i] = 1.0;
                for (int k = (int)ops.size() - 1; k >= 0; --k) apply_s_left(irreps[m].s_ops[ops[k]], d, M.data());
                int o = off[m]; for (int idx = 0; idx < d*d; ++idx) Q[(size_t)(o+idx)*N + tau] = sc * M[idx];
            }
        }
    }
    vector<int> nonedges; for (int tau = 1; tau < N; ++tau) if (dists[tau] >= d_min) nonedges.push_back(tau);

    vector<vector<Clique>> layers;
    vector<double> x(N, 0.0), y0(N, 0.0), u0(N, 0.0); x[0] = 1.0;
    vector<vector<double>> yL, uL, cL;
    double best_ub = 1e30, best_viol = 1e30;
    vector<double> best_f; vector<vector<Clique>> best_layers; vector<vector<double>> best_cL;

    for (int r = 0; r <= rounds; ++r) {
        if (r > 0) {
            vector<int> cand; for (int tau : nonedges) if (x[tau] > 1e-4) cand.push_back(tau);
            sort(cand.begin(), cand.end(), [&](int a, int b) { return x[a] > x[b]; });
            vector<uint8_t> used(N, 0);
            set<pair<int,int>> prev_e;
            for (size_t l = 0; l < layers.size(); ++l)
                for (size_t b = 0; b < layers[l].size(); ++b)
                    if (cL[l][b] > 1e-5) {
                        const auto& m = layers[l][b].members;
                        for (size_t i = 0; i < m.size(); ++i) for (size_t j = i+1; j < m.size(); ++j)
                            prev_e.insert({min(m[i],m[j]), max(m[i],m[j])});
                    }
            vector<Clique> nl;
            for (size_t i = 0; i < cand.size(); ++i) {
                int s0 = cand[i]; if (used[s0]) continue;
                vector<int> K = {s0}; double ws = x[s0];
                for (size_t j = i+1; j < cand.size(); ++j) {
                    int v = cand[j]; if (used[v]) continue;
                    bool ok = true; for (int u : K) if (lcs_perm(invs[u].data(), perms[v].data(), n) <= max_lcs) { ok = false; break; }
                    if (!ok) continue;
                    if (r > 1 && K.size() == 1 && prev_e.count({min(s0,v), max(s0,v)})) continue;
                    K.push_back(v); ws += x[v];
                }
                if (K.size() >= 2 && ws > 1.005) { for (int v : K) used[v] = 1; nl.push_back({K, 1.0}); }
            }
            if (nl.empty()) break;
            layers.push_back(std::move(nl)); yL.push_back(x); uL.push_back(vector<double>(N, 0.0)); cL.push_back(vector<double>(layers.back().size(), 0.0));
        }
        int L = (int)layers.size();
        vector<vector<int>> bof(L, vector<int>(N, -1));
        for (int l = 0; l < L; ++l) for (size_t b = 0; b < layers[l].size(); ++b) for (int tau : layers[l][b].members) bof[l][tau] = (int)b;
        vector<double> v0(N), Qv(N), bv, bz;
        for (int it = 1; it <= iters; ++it) {
            double denom = (double)(L + 1), obj_shift = 1.0 / rho;
            x[0] = 1.0;
            for (int tau = 1; tau < N; ++tau) {
                if (dists[tau] < d_min) { x[tau] = 0.0; continue; }
                int i1 = inv_idx[tau], i2 = rcr_idx[tau], i3 = inv_idx[i2];
                if (tau <= i1 && tau <= i2 && tau <= i3) {
                    auto rv = [&](int t) { double s = y0[t]+u0[t]+obj_shift; for (int l=0;l<L;++l) s+=yL[l][t]+uL[l][t]; return s/denom; };
                    double val = max(0.0, 0.25*(rv(tau)+rv(i1)+rv(i2)+rv(i3)));
                    x[tau]=x[i1]=x[i2]=x[i3]=val;
                }
            }
            for (int tau = 0; tau < N; ++tau) v0[tau] = x[tau] - u0[tau];
            for (int tau = 1; tau < N; ++tau) { int iv = inv_idx[tau]; if (tau < iv) { double a = 0.5*(v0[tau]+v0[iv]); v0[tau]=v0[iv]=a; } }
            cblas_dgemv(CblasRowMajor, CblasNoTrans, N, N, 1.0, Q.data(), N, v0.data(), 1, 0.0, Qv.data(), 1);
            for (int m = 0; m < num_ir; ++m) proj_psd(Qv.data() + off[m], irreps[m].dim);
            cblas_dgemv(CblasRowMajor, CblasTrans, N, N, 1.0, Q.data(), N, Qv.data(), 1, 0.0, y0.data(), 1);
            for (int tau = 0; tau < N; ++tau) u0[tau] += y0[tau] - x[tau];
            for (int l = 0; l < L; ++l) {
                auto& yl = yL[l]; auto& ul = uL[l];
                fill(yl.begin(), yl.end(), 0.0); yl[0] = 1.0;
                for (int tau : nonedges) if (bof[l][tau] == -1) yl[tau] = max(0.0, x[tau] - ul[tau]);
                for (size_t b = 0; b < layers[l].size(); ++b) {
                    const auto& mem = layers[l][b].members; bv.resize(mem.size());
                    for (size_t k = 0; k < mem.size(); ++k) bv[k] = x[mem[k]] - ul[mem[k]];
                    double mu = proj_capped_simplex(bv, layers[l][b].alpha, bz); cL[l][b] = rho * mu;
                    for (size_t k = 0; k < mem.size(); ++k) yl[mem[k]] = bz[k];
                }
                for (int tau = 0; tau < N; ++tau) ul[tau] += yl[tau] - x[tau];
            }
            if (it == iters) {
                vector<double> ru0(N), S(N), f(N);
                for (int tau = 0; tau < N; ++tau) { int i1=inv_idx[tau], i2=rcr_idx[tau], i3=inv_idx[i2]; ru0[tau] = rho*0.25*(u0[tau]+u0[i1]+u0[i2]+u0[i3]); }
                cblas_dgemv(CblasRowMajor, CblasNoTrans, N, N, 1.0, Q.data(), N, ru0.data(), 1, 0.0, S.data(), 1);
                for (int m = 0; m < num_ir; ++m) proj_psd(S.data() + off[m], irreps[m].dim);
                S[0] += sqrt((double)N);
                cblas_dgemv(CblasRowMajor, CblasTrans, N, N, 1.0, Q.data(), N, S.data(), 1, 0.0, f.data(), 1);
                double sum_f = accumulate(f.begin(), f.end(), 0.0), cut_term = 0.0;
                vector<double> g(N, 0.0);
                for (int l = 0; l < L; ++l) for (size_t b = 0; b < layers[l].size(); ++b) if (cL[l][b] > 0.0) {
                    cut_term += cL[l][b] * layers[l][b].alpha; for (int tau : layers[l][b].members) g[tau] += cL[l][b];
                }
                double mv = 0.0;
                for (int tau : nonedges) {
                    int i1=inv_idx[tau], i2=rcr_idx[tau], i3=inv_idx[i2];
                    double v = 0.25*(f[tau]+f[i1]+f[i2]+f[i3]) - 0.25*(g[tau]+g[i1]+g[i2]+g[i3]);
                    if (v > mv) mv = v;
                }
                double rig = (double)N * (f[0] + cut_term) / (sum_f - mv*(N-1));
                if (rig < best_ub) { best_ub = rig; best_viol = mv; best_f = f; best_layers = layers; best_cL = cL; }
            }
        }
    }
    cout << "Exported " << cert_path << ": UB <= " << fixed << setprecision(5) << best_ub << " (floor=" << (long long)floor(best_ub+1e-9) << ")\n";
    ofstream fout(cert_path);
    fout << setprecision(17);
    fout << n << " " << d_min << " " << N << " 0 " << best_ub << " " << best_viol << "\n";
    int ac = 0;
    for (size_t l = 0; l < best_layers.size(); ++l) for (size_t b = 0; b < best_layers[l].size(); ++b) if (best_cL[l][b] > 1e-12) ac++;
    fout << ac << "\n";
    for (size_t l = 0; l < best_layers.size(); ++l) for (size_t b = 0; b < best_layers[l].size(); ++b) if (best_cL[l][b] > 1e-12) {
        fout << best_cL[l][b] << " " << best_layers[l][b].alpha << " " << best_layers[l][b].members.size();
        for (int tau : best_layers[l][b].members) fout << " " << tau;
        fout << "\n";
    }
    for (int tau = 0; tau < N; ++tau) fout << best_f[tau] << "\n";
}

int main() {
    export_cert(5, 3, 5, 1200, 1.0, "data/cert_5_3.txt");
    export_cert(6, 4, 0, 1200, 1.0, "data/cert_6_4.txt");
    export_cert(7, 5, 0, 1200, 2.0, "data/cert_7_5.txt");
    export_cert(7, 4, 0, 1500, 2.0, "data/cert_7_4.txt");
    return 0;
}
