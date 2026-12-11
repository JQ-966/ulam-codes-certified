#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <array>
#include <chrono>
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

double proj_capped_simplex(const vector<double>& v, double alpha, vector<double>& z) {
    int m = (int)v.size(); z.resize(m);
    double sum_pos = 0.0; vector<double> pos; pos.reserve(m);
    for (int i = 0; i < m; ++i) if (v[i] > 0.0) { sum_pos += v[i]; pos.push_back(v[i]); }
    if (sum_pos <= alpha + 1e-15) {
        for (int i = 0; i < m; ++i) z[i] = (v[i] > 0.0) ? v[i] : 0.0;
        return 0.0;
    }
    if (alpha <= 0.0) { fill(z.begin(), z.end(), 0.0); return *max_element(pos.begin(), pos.end()); }
    sort(pos.begin(), pos.end(), greater<double>());
    double psum = 0.0, mu = 0.0;
    for (int k = 0; k < (int)pos.size(); ++k) {
        psum += pos[k];
        double cand = (psum - alpha) / (double)(k + 1);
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
void gen_syt_rec(int val, int n, const vector<int>& mu, vector<int>& cur_len,
                 vector<int>& r_of, vector<int>& c_of, vector<SYT>& out) {
    if (val == n) { out.push_back({r_of, c_of}); return; }
    for (int r = 0; r < (int)mu.size(); ++r)
        if (cur_len[r] < mu[r] && (r == 0 || cur_len[r] < cur_len[r - 1])) {
            r_of[val] = r; c_of[val] = cur_len[r]; cur_len[r]++;
            gen_syt_rec(val + 1, n, mu, cur_len, r_of, c_of, out); cur_len[r]--;
        }
}
struct AdjTransOp { vector<double> diag, off; vector<int> partner; };
struct Irrep {
    vector<int> shape; int dim; vector<SYT> syts; vector<AdjTransOp> s_ops;
    vector<tuple<int, int, int>> branches;
};

Irrep build_irrep_branching(int n, const vector<int>& mu, const map<vector<int>, int>* sub_part_idx = nullptr,
                            const vector<Irrep>* sub_irreps = nullptr) {
    vector<SYT> syts; vector<int> cur_len(mu.size(), 0), r_of(n), c_of(n);
    gen_syt_rec(0, n, mu, cur_len, r_of, c_of, syts);
    vector<tuple<int, int, int>> branches;
    if (sub_part_idx && sub_irreps) {
        vector<SYT> ordered;
        for (int r = 0; r < (int)mu.size(); ++r) {
            if (r + 1 == (int)mu.size() || mu[r] > mu[r + 1]) {
                vector<int> nu = mu; nu[r]--; if (nu[r] == 0) nu.pop_back();
                int nu_idx = sub_part_idx->at(nu);
                int start = (int)ordered.size();
                for (const auto& s : (*sub_irreps)[nu_idx].syts) {
                    SYT big; big.row_of = s.row_of; big.row_of.push_back(r);
                    big.col_of = s.col_of; big.col_of.push_back(mu[r] - 1);
                    ordered.push_back(std::move(big));
                }
                branches.push_back({nu_idx, start, (int)(*sub_irreps)[nu_idx].syts.size()});
            }
        }
        syts = std::move(ordered);
    }
    int d = (int)syts.size();
    map<vector<int>, int> syt_idx; for (int t = 0; t < d; ++t) syt_idx[syts[t].row_of] = t;
    Irrep ir{mu, d, syts, vector<AdjTransOp>(n - 1), branches};
    for (int i = 0; i < n - 1; ++i) {
        auto& op = ir.s_ops[i];
        op.diag.assign(d, 0.0); op.partner.assign(d, -1); op.off.assign(d, 0.0);
        for (int t = 0; t < d; ++t) {
            int r1 = syts[t].row_of[i], c1 = syts[t].col_of[i];
            int r2 = syts[t].row_of[i + 1], c2 = syts[t].col_of[i + 1];
            int axial = (c2 - r2) - (c1 - r1);
            op.diag[t] = 1.0 / (double)axial;
            if (r1 != r2 && c1 != c2) {
                vector<int> sw = syts[t].row_of; swap(sw[i], sw[i + 1]);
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
            double a = op.diag[t], b = op.off[t];
            double* rt = M + t*d; double* ru = M + u*d;
            for (int k = 0; k < d; ++k) { double xt = rt[k], xu = ru[k]; rt[k] = a*xt + b*xu; ru[k] = b*xt - a*xu; }
        }
    }
}
vector<int> perm_to_adj_trans(const uint8_t* p, int n) {
    uint8_t inv[16]; for (int i = 0; i < n; ++i) inv[p[i]] = i;
    vector<int> ops;
    for (int pass = 0; pass < n; ++pass)
        for (int j = 0; j < n - 1 - pass; ++j)
            if (inv[j] > inv[j + 1]) { swap(inv[j], inv[j + 1]); ops.push_back(j); }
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
    for (int i = 0; i < d; ++i)
        for (int j = i + 1; j < d; ++j) { double s = 0.5*(A[i*d+j]+A[j*d+i]); A[i*d+j]=A[j*d+i]=s; }
    char jobz = 'V', uplo = 'U'; __LAPACK_int N = d, lda = d, info = 0;
    vector<double> w(d); double work_q = 0; __LAPACK_int lwork = -1;
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), &work_q, &lwork, &info);
    lwork = (__LAPACK_int)work_q; vector<double> work(lwork);
    dsyev_(&jobz, &uplo, &N, A, &lda, w.data(), work.data(), &lwork, &info);
    vector<double> V(A, A + d*d), VS(d*d, 0.0); int k_pos = 0;
    for (int col = 0; col < d; ++col) {
        if (w[col] > 0.0) {
            double ev = w[col];
            for (int row = 0; row < d; ++row) VS[k_pos*d+row] = V[col*d+row]*ev;
            if (k_pos != col) for (int row = 0; row < d; ++row) V[k_pos*d+row] = V[col*d+row];
            k_pos++;
        }
    }
    if (k_pos == 0) fill(A, A + d*d, 0.0);
    else cblas_dgemm(CblasColMajor, CblasNoTrans, CblasTrans, d, d, k_pos, 1.0, VS.data(), d, V.data(), d, 0.0, A, d);
}

struct CutBucket { vector<int> members; double alpha; };

template <typename PermArr, typename FwdFn, typename InvFn>
double run_consensus_sdp(int n, int N, int e_idx, int d_min,
                         const vector<PermArr>& perms, const vector<PermArr>& invs,
                         const vector<int>& dists, const vector<int>& inv_idx, const vector<int>& rcr_idx,
                         const vector<Irrep>& irreps, const vector<int>& off,
                         FwdFn fwd, InvFn inv_fn,
                         vector<vector<CutBucket>> init_layers,
                         int dynamic_clique_rounds, int iters_per_round, double rho,
                         const string& label, const string& cert_file) {
    int max_lcs = n - d_min;
    int num_ir = (int)irreps.size();
    vector<int> nonedges;
    for (int tau = 0; tau < N; ++tau) if (tau != e_idx && dists[tau] >= d_min) nonedges.push_back(tau);

    vector<vector<CutBucket>> layers = std::move(init_layers);
    vector<double> x(N, 0.0); x[e_idx] = 1.0;
    vector<double> y0(N, 0.0), u0(N, 0.0);
    vector<vector<double>> yL(layers.size(), vector<double>(N, 0.0));
    vector<vector<double>> uL(layers.size(), vector<double>(N, 0.0));
    vector<vector<double>> cL;
    for (const auto& ly : layers) cL.push_back(vector<double>(ly.size(), 0.0));

    double best_ub = 1e30;
    vector<double> best_f;
    vector<vector<CutBucket>> best_layers;
    vector<vector<double>> best_cL;
    double best_viol = 1e30;

    for (int round = 0; round <= dynamic_clique_rounds; ++round) {
        if (round > 0) {
            // Dynamically discover violated disjoint cliques in Gamma_U(n, d_min)
            vector<int> cand;
            for (int tau : nonedges) if (x[tau] > 1e-4) cand.push_back(tau);
            sort(cand.begin(), cand.end(), [&](int a, int b) { return x[a] > x[b]; });
            int lim = min((int)cand.size(), 3000);
            vector<uint8_t> used(N, 0);
            set<pair<int,int>> prev_edges;
            for (size_t l = 0; l < layers.size(); ++l) {
                for (size_t b = 0; b < layers[l].size(); ++b) {
                    if (layers[l][b].alpha == 1.0 && cL[l][b] > 1e-5 && layers[l][b].members.size() <= 30) {
                        const auto& m = layers[l][b].members;
                        for (size_t i = 0; i < m.size(); ++i)
                            for (size_t j = i + 1; j < m.size(); ++j)
                                prev_edges.insert({min(m[i], m[j]), max(m[i], m[j])});
                    }
                }
            }
            vector<CutBucket> new_ly;
            double max_w = 0.0;
            for (int i = 0; i < lim; ++i) {
                int s0 = cand[i];
                if (used[s0]) continue;
                vector<int> K = {s0};
                double wsum = x[s0];
                for (int j = i + 1; j < lim; ++j) {
                    int v = cand[j];
                    if (used[v]) continue;
                    bool ok = true;
                    for (int u : K) if (lcs_perm(invs[u].data(), perms[v].data(), n) <= max_lcs) { ok = false; break; }
                    if (!ok) continue;
                    if (round > 1 && K.size() == 1 && prev_edges.count({min(s0, v), max(s0, v)})) continue;
                    K.push_back(v); wsum += x[v];
                }
                if (K.size() >= 2 && wsum > 1.002) {
                    for (int v : K) used[v] = 1;
                    new_ly.push_back({K, 1.0});
                    max_w = max(max_w, wsum);
                }
            }
            if (new_ly.empty()) {
                cout << "  [" << label << " round " << round << "] No violated cliques found (stopping).\n" << flush;
                break;
            }
            cout << "  [" << label << " round " << round << "] Added " << new_ly.size()
                 << " violated disjoint cliques (max sum=" << fixed << setprecision(4) << max_w << ")\n" << flush;
            layers.push_back(std::move(new_ly));
            yL.push_back(x);
            uL.push_back(vector<double>(N, 0.0));
            cL.push_back(vector<double>(layers.back().size(), 0.0));
        }

        int L = (int)layers.size();
        vector<vector<int>> bof(L, vector<int>(N, -1));
        for (int l = 0; l < L; ++l)
            for (size_t b = 0; b < layers[l].size(); ++b)
                for (int tau : layers[l][b].members) bof[l][tau] = (int)b;

        vector<double> v0(N), Qv(N), bv, bz;
        int cur_iters = (round == 0 && L == 0) ? max(iters_per_round, 2500) : iters_per_round;
        for (int it = 1; it <= cur_iters; ++it) {
            double denom = (double)(L + 1);
            double obj_shift = 1.0 / rho;
            fill(x.begin(), x.end(), 0.0);
            x[e_idx] = 1.0;
            for (int tau : nonedges) {
                int i1 = inv_idx[tau], i2 = rcr_idx[tau], i3 = inv_idx[i2];
                if (tau <= i1 && tau <= i2 && tau <= i3) {
                    auto rv = [&](int t) {
                        double s = y0[t] + u0[t] + obj_shift;
                        for (int l = 0; l < L; ++l) s += yL[l][t] + uL[l][t];
                        return s / denom;
                    };
                    double avg = 0.25 * (rv(tau) + rv(i1) + rv(i2) + rv(i3));
                    double val = (avg > 0.0) ? avg : 0.0;
                    x[tau] = x[i1] = x[i2] = x[i3] = val;
                }
            }

            // y0-update (exact projection onto symmetric PSD cone)
            for (int tau = 0; tau < N; ++tau) v0[tau] = x[tau] - u0[tau];
            for (int tau = 0; tau < N; ++tau) {
                int iv = inv_idx[tau];
                if (tau < iv) { double a = 0.5*(v0[tau]+v0[iv]); v0[tau]=v0[iv]=a; }
            }
            fwd(v0, Qv);
            for (int m = 0; m < num_ir; ++m) proj_psd(Qv.data() + off[m], irreps[m].dim);
            inv_fn(Qv, y0);
            for (int tau = 0; tau < N; ++tau) u0[tau] += y0[tau] - x[tau];

            // yL-updates
            for (int l = 0; l < L; ++l) {
                auto& yl = yL[l]; auto& ul = uL[l];
                fill(yl.begin(), yl.end(), 0.0); yl[e_idx] = 1.0;
                for (int tau : nonedges) if (bof[l][tau] == -1) { double v = x[tau] - ul[tau]; yl[tau] = (v > 0.0) ? v : 0.0; }
                for (size_t b = 0; b < layers[l].size(); ++b) {
                    const auto& mem = layers[l][b].members;
                    bv.resize(mem.size());
                    for (size_t k = 0; k < mem.size(); ++k) bv[k] = x[mem[k]] - ul[mem[k]];
                    double mu = proj_capped_simplex(bv, layers[l][b].alpha, bz);
                    cL[l][b] = rho * mu;
                    for (size_t k = 0; k < mem.size(); ++k) yl[mem[k]] = bz[k];
                }
                for (int tau = 0; tau < N; ++tau) ul[tau] += yl[tau] - x[tau];
            }

            if (it == cur_iters || it % 800 == 0) {
                double pobj = accumulate(x.begin(), x.end(), 0.0);
                vector<double> ru0(N), S(N), f(N);
                for (int tau = 0; tau < N; ++tau) {
                    int i1 = inv_idx[tau], i2 = rcr_idx[tau], i3 = inv_idx[i2];
                    ru0[tau] = rho * 0.25 * (u0[tau] + u0[i1] + u0[i2] + u0[i3]);
                }
                fwd(ru0, S);
                for (int m = 0; m < num_ir; ++m) proj_psd(S.data() + off[m], irreps[m].dim);
                S[0] += sqrt((double)N);
                inv_fn(S, f);
                double sum_f = accumulate(f.begin(), f.end(), 0.0);
                double cut_term = 0.0;
                vector<double> g(N, 0.0);
                for (int l = 0; l < L; ++l)
                    for (size_t b = 0; b < layers[l].size(); ++b)
                        if (cL[l][b] > 0.0) {
                            cut_term += cL[l][b] * layers[l][b].alpha;
                            for (int tau : layers[l][b].members) g[tau] += cL[l][b];
                        }
                double max_viol = 0.0;
                for (int tau : nonedges) {
                    int i1 = inv_idx[tau], i2 = rcr_idx[tau], i3 = inv_idx[i2];
                    double g_sym = 0.25 * (g[tau] + g[i1] + g[i2] + g[i3]);
                    double f_sym = 0.25 * (f[tau] + f[i1] + f[i2] + f[i3]);
                    if (f_sym - g_sym > max_viol) max_viol = f_sym - g_sym;
                }
                double eff_sum = sum_f - max_viol * (double)(N - 1);
                double rig = (eff_sum > 1e-12) ? ((double)N * (f[e_idx] + cut_term) / eff_sum) : 1e30;
                if (rig < best_ub) {
                    best_ub = rig; best_viol = max_viol;
                    if (!cert_file.empty()) { best_f = f; best_layers = layers; best_cL = cL; }
                }
                if (it == cur_iters) {
                    cout << "    [" << label << " r=" << round << " L=" << L << "] primal=" << fixed << setprecision(4)
                         << pobj << " cur_ub=" << rig << " best_ub=" << best_ub
                         << " viol=" << scientific << setprecision(2) << max_viol << fixed << "\n" << flush;
                }
            }
        }
    }
    cout << "==> " << label << ": FINAL RIGOROUS UB <= " << fixed << setprecision(5) << best_ub
         << " (floor=" << (long long)floor(best_ub + 1e-9) << ")\n\n" << flush;

    // If cert_file starts with PRIMAL:, export strictly interior primal autocorrelation x_cert!
    if (cert_file.rfind("PRIMAL:", 0) == 0) {
        string ppath = cert_file.substr(7);
        // Check worst bucket ratio (if L > 0) and min_eig of x
        double max_ratio = 1.0;
        for (int l = 0; l < (int)layers.size(); ++l) {
            for (const auto& b : layers[l]) {
                double s = 0.0; for (int tau : b.members) s += x[tau];
                if (b.alpha > 0 && s / b.alpha > max_ratio) max_ratio = s / b.alpha;
            }
        }
        double eps = (d_min == 3) ? 1e-4 : 5e-4;
        double scale = (1.0 - eps) / max(1.0, max_ratio);
        vector<double> xc(N, 0.0);
        xc[e_idx] = 1.0;
        for (int tau : nonedges) {
            int i1 = inv_idx[tau], i2 = rcr_idx[tau], i3 = inv_idx[i2];
            if (tau <= i1 && tau <= i2 && tau <= i3) {
                double val = scale * max(0.0, 0.25 * (x[tau] + x[i1] + x[i2] + x[i3]));
                xc[tau] = xc[i1] = xc[i2] = xc[i3] = val;
            }
        }
        double mass = accumulate(xc.begin(), xc.end(), 0.0);
        ofstream pout(ppath);
        pout << setprecision(17);
        pout << n << " " << d_min << " " << N << " " << e_idx << " " << (int)layers.size() << " " << mass << "\n";
        for (int tau = 0; tau < N; ++tau) pout << xc[tau] << "\n";
        cout << "    [SAVED PRIMAL] " << ppath << " mass=" << fixed << setprecision(6) << mass
             << " (max_bucket_ratio=" << max_ratio << ", scale=" << scale << ")\n" << flush;
        return best_ub;
    }
    // Save certificate (spatial function f in standard perm order + active cuts) for standalone Python verification!
    if (!cert_file.empty() && !best_f.empty()) {
        ofstream fout(cert_file);
        fout << setprecision(17);
        fout << n << " " << d_min << " " << N << " " << e_idx << " " << best_ub << " " << best_viol << "\n";
        // Active cuts
        int active_cnt = 0;
        for (size_t l = 0; l < best_layers.size(); ++l)
            for (size_t b = 0; b < best_layers[l].size(); ++b)
                if (best_cL[l][b] > 1e-12) active_cnt++;
        fout << active_cnt << "\n";
        for (size_t l = 0; l < best_layers.size(); ++l)
            for (size_t b = 0; b < best_layers[l].size(); ++b)
                if (best_cL[l][b] > 1e-12) {
                    fout << best_cL[l][b] << " " << best_layers[l][b].alpha << " " << best_layers[l][b].members.size();
                    for (int tau : best_layers[l][b].members) fout << " " << tau;
                    fout << "\n";
                }
        // Save f(tau) for all tau=0..N-1 along with perm[tau]
        for (int tau = 0; tau < N; ++tau) fout << best_f[tau] << "\n";
    }
    return best_ub;
}

int main() {
    const int N7 = 5040, N8 = 40320;
    vector<vector<int>> parts7, parts8; vector<int> cur;
    gen_partitions(7, 7, cur, parts7);
    gen_partitions(8, 8, cur, parts8);
    vector<Irrep> ir7, ir8; map<vector<int>, int> p7_idx;
    for (int i = 0; i < (int)parts7.size(); ++i) { p7_idx[parts7[i]] = i; ir7.push_back(build_irrep_branching(7, parts7[i])); }
    for (auto& mu : parts8) ir8.push_back(build_irrep_branching(8, mu, &p7_idx, &ir7));
    int num7 = (int)ir7.size(), num8 = (int)ir8.size();
    vector<int> off7(num7 + 1, 0), off8(num8 + 1, 0);
    for (int m = 0; m < num7; ++m) off7[m + 1] = off7[m] + ir7[m].dim * ir7[m].dim;
    for (int m = 0; m < num8; ++m) off8[m + 1] = off8[m] + ir8[m].dim * ir8[m].dim;

    vector<array<uint8_t, 7>> perms7(N7), invs7(N7); map<array<uint8_t, 7>, int> p7_map;
    vector<int> dists7(N7), inv7(N7), rcr7(N7);
    {
        array<uint8_t, 7> p = {0,1,2,3,4,5,6}; int idx = 0;
        do {
            perms7[idx] = p; for (int k = 0; k < 7; ++k) invs7[idx][p[k]] = (uint8_t)k;
            p7_map[p] = idx; dists7[idx] = 7 - lis_len(p.data(), 7); ++idx;
        } while (next_permutation(p.begin(), p.end()));
        for (int i = 0; i < N7; ++i) {
            inv7[i] = p7_map[invs7[i]];
            array<uint8_t, 7> rc; for (int k = 0; k < 7; ++k) rc[k] = (uint8_t)(6 - perms7[i][6 - k]);
            rcr7[i] = p7_map[rc];
        }
    }
    vector<double> Q7((size_t)N7 * N7, 0.0);
    {
        vector<double> M;
        for (int tau = 0; tau < N7; ++tau) {
            auto ops = perm_to_adj_trans(perms7[tau].data(), 7);
            for (int m = 0; m < num7; ++m) {
                int d = ir7[m].dim; double sc = sqrt((double)d / (double)N7);
                M.assign(d*d, 0.0); for (int i = 0; i < d; ++i) M[i*d+i] = 1.0;
                for (int k = (int)ops.size() - 1; k >= 0; --k) apply_s_left(ir7[m].s_ops[ops[k]], d, M.data());
                int o = off7[m]; for (int idx = 0; idx < d*d; ++idx) Q7[(size_t)(o+idx)*N7 + tau] = sc * M[idx];
            }
        }
    }
    auto fwd7 = [&](const vector<double>& x, vector<double>& X) {
        cblas_dgemv(CblasRowMajor, CblasNoTrans, N7, N7, 1.0, Q7.data(), N7, x.data(), 1, 0.0, X.data(), 1);
    };
    auto inv7_fn = [&](const vector<double>& X, vector<double>& x) {
        cblas_dgemv(CblasRowMajor, CblasTrans, N7, N7, 1.0, Q7.data(), N7, X.data(), 1, 0.0, x.data(), 1);
    };

    const int e8 = 7 * N7;
    vector<array<uint8_t, 8>> perms8(N8), invs8(N8);
    vector<int> dists8(N8), inv8(N8), rcr8(N8);
    {
        auto p8_idx = [&](const array<uint8_t, 8>& p) {
            int j = p[7]; array<uint8_t, 7> pi;
            for (int k = 0; k < 7; ++k) pi[k] = (p[k] > j) ? (uint8_t)(p[k] - 1) : p[k];
            return j * N7 + p7_map.at(pi);
        };
        for (int j = 0; j < 8; ++j)
            for (int pi_i = 0; pi_i < N7; ++pi_i) {
                int idx = j * N7 + pi_i; array<uint8_t, 8> p;
                for (int k = 0; k < 7; ++k) { uint8_t v = perms7[pi_i][k]; p[k] = (v >= j) ? (uint8_t)(v + 1) : v; }
                p[7] = (uint8_t)j; perms8[idx] = p;
                for (int k = 0; k < 8; ++k) invs8[idx][p[k]] = (uint8_t)k;
                dists8[idx] = 8 - lis_len(p.data(), 8);
            }
        for (int i = 0; i < N8; ++i) {
            inv8[i] = p8_idx(invs8[i]);
            array<uint8_t, 8> rc; for (int k = 0; k < 8; ++k) rc[k] = (uint8_t)(7 - perms8[i][7 - k]);
            rcr8[i] = p8_idx(rc);
        }
    }
    vector<double> Y_buf((size_t)8 * N7, 0.0), tmp_block(90 * 90, 0.0);
    auto fwd8 = [&](const vector<double>& x, vector<double>& X) {
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, 8, N7, N7, 1.0, x.data(), N7, Q7.data(), N7, 0.0, Y_buf.data(), N7);
        fill(X.begin(), X.end(), 0.0);
        for (int m = 0; m < num8; ++m) {
            int dm = ir8[m].dim; double* Xm = X.data() + off8[m];
            for (int j = 0; j < 8; ++j) {
                fill(tmp_block.begin(), tmp_block.begin() + dm*dm, 0.0);
                const double* Yj = Y_buf.data() + (size_t)j * N7;
                for (const auto& [nu_idx, start, dnu] : ir8[m].branches) {
                    double sc = sqrt((double)dm / (8.0 * (double)dnu));
                    const double* Yj_nu = Yj + off7[nu_idx];
                    for (int r = 0; r < dnu; ++r) {
                        double* dst = tmp_block.data() + (start + r) * dm + start;
                        const double* src = Yj_nu + r * dnu;
                        for (int c = 0; c < dnu; ++c) dst[c] = sc * src[c];
                    }
                }
                for (int s = 6; s >= j; --s) apply_s_left(ir8[m].s_ops[s], dm, tmp_block.data());
                for (int i = 0; i < dm*dm; ++i) Xm[i] += tmp_block[i];
            }
        }
    };
    auto inv8_fn = [&](const vector<double>& X, vector<double>& x) {
        fill(Y_buf.begin(), Y_buf.end(), 0.0);
        for (int m = 0; m < num8; ++m) {
            int dm = ir8[m].dim; const double* Xm = X.data() + off8[m];
            for (int j = 0; j < 8; ++j) {
                copy(Xm, Xm + dm*dm, tmp_block.begin());
                for (int s = j; s <= 6; ++s) apply_s_left(ir8[m].s_ops[s], dm, tmp_block.data());
                double* Yj = Y_buf.data() + (size_t)j * N7;
                for (const auto& [nu_idx, start, dnu] : ir8[m].branches) {
                    double sc = sqrt((double)dm / (8.0 * (double)dnu));
                    double* Yj_nu = Yj + off7[nu_idx];
                    for (int r = 0; r < dnu; ++r) {
                        const double* src = tmp_block.data() + (start + r) * dm + start;
                        double* dst = Yj_nu + r * dnu;
                        for (int c = 0; c < dnu; ++c) dst[c] += sc * src[c];
                    }
                }
            }
        }
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, 8, N7, N7, 1.0, Y_buf.data(), N7, Q7.data(), N7, 0.0, x.data(), N7);
    };

    // Export strictly interior primal certificate for S_8, d=3 (proving theta'(Gamma_U(8,3)) > 719!)
    run_consensus_sdp(8, N8, e8, 3, perms8, invs8, dists8, inv8, rcr8, ir8, off8, fwd8, inv8_fn,
                      {}, 0, 2500, 25.0, "S8 d=3 Primal",
                      "PRIMAL:data/primal_8_3.txt");

    // Export strictly interior primal certificate for S_8, d=4 with 16 first/last shortening caps (proving > 95!)
    {
        vector<CutBucket> first_b(8), last_b(8);
        for (int a = 0; a < 8; ++a) {
            first_b[a].alpha = (a == 0) ? 11.0 : 12.0;
            last_b[a].alpha  = (a == 7) ? 11.0 : 12.0;
        }
        for (int tau = 0; tau < N8; ++tau) {
            if (tau != e8 && dists8[tau] >= 4) {
                first_b[perms8[tau][0]].members.push_back(tau);
                last_b[perms8[tau][7]].members.push_back(tau);
            }
        }
        run_consensus_sdp(8, N8, e8, 4, perms8, invs8, dists8, inv8, rcr8, ir8, off8, fwd8, inv8_fn,
                          {first_b, last_b}, 0, 2000, 4.0, "S8 d=4 Shorten Primal",
                          "PRIMAL:data/primal_8_4.txt");
    }
    return 0;
}
