#!/usr/bin/env python3
"""
100% EXACT RATIONAL (Q) VERIFIER FOR NON-ABELIAN FOURIER-CLIQUE DUAL CERTIFICATES.
Uses ONLY Python standard library (`fractions.Fraction` + arbitrary-precision integers).
ZERO floating-point arithmetic anywhere in the proof path!

Mathematical theorem verified (Theorems 3.1 and 3.2):
  Given n, d_min, an exact rational function f: S_n -> Q (4-fold symmetrized:
  f(tau) = f(tau^-1) = f(r*tau*r) = f(r*tau^-1*r)), and exact rational nonnegative
  weights c_b >= 0 on verified cliques K_b in Gamma_U(n, d_min) (with alpha_b = 1):
    1. Every clique K_b is independently verified: distinct vertices, no identity,
       all in N_{n,d}, and d_U(u, v) < d_min for all distinct u, v in K_b.
    2. For every nontrivial irrep mu |- n, Young's seminormal operators rho_mu^semi(s_i)
       and closed-form diagonal metric P_mu in Q_{>0}^{d_mu} are constructed from scratch
       and verified over Q for:
         - full Coxeter relations on ALL basis vectors (s_i^2 = I, braid, far commutation),
         - exact P_mu-metric preservation rho(s_i)^T P_mu rho(s_i) = P_mu,
         - Peter-Weyl dimension completeness sum_{mu |- n} d_mu^2 = n!.
    3. Exact M_mu = P_mu * f_hat^semi(mu) in Q^{d_mu x d_mu} is computed via exact
       integer-scaled Steinhaus-Johnson-Trotter traversal (asserting exact divisibility
       at every single step) and checked for exact symmetry M_mu = M_mu^T.
    4. Exact rational delta >= 0 is verified to satisfy:
         (a) f(tau) - delta <= g_sym(tau) for every non-edge tau (d_U(e, tau) >= d_min),
         (b) M_mu + delta * P_mu is STRICTLY POSITIVE DEFINITE over Q for every mu != (n),
             certified by exact rational LDL^T factorization with all pivots D_ii > 0,
         (c) E_sum = sum_{tau in S_n} f(tau) - delta * (n! - 1) > 0.
    5. Then for EVERY nonempty (n, d_min) Ulam code C <= S_n:
         |C| <= n! * (f(e) + sum_b c_b * alpha_b) / E_sum.
"""
import bisect
from fractions import Fraction
from itertools import permutations
import math
import os
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(SCRIPT_DIR, "..", "data")


def quantize_exact(token_str, denom):
    """Parse decimal string directly into Fraction and round to nearest k/denom over exact Q."""
    q = Fraction(token_str)
    # Round q * denom to nearest integer purely in exact integer arithmetic (round half up)
    scaled = q * denom
    num, den = scaled.numerator, scaled.denominator
    if num >= 0:
        k = (2 * num + den) // (2 * den)
    else:
        k = -((2 * (-num) + den) // (2 * den))
    return Fraction(k, denom)


def gen_partitions(n, max_v=None):
    if max_v is None:
        max_v = n
    if n == 0:
        return [()]
    res = []
    for v in range(min(n, max_v), 0, -1):
        for tail in gen_partitions(n - v, v):
            res.append((v,) + tail)
    return res


def gen_syts(mu):
    n = sum(mu)
    res = []
    cur = [0] * len(mu)
    r_of = [0] * n
    c_of = [0] * n

    def rec(val):
        if val == n:
            res.append((tuple(r_of), tuple(c_of)))
            return
        for r in range(len(mu)):
            if cur[r] < mu[r] and (r == 0 or cur[r] < cur[r - 1]):
                r_of[val] = r
                c_of[val] = cur[r]
                cur[r] += 1
                rec(val + 1)
                cur[r] -= 1

    rec(0)
    return res


def build_seminormal_irrep(n, mu):
    """
    Construct Young's exact rational seminormal representation rho_mu^semi(s_i)
    and exact closed-form diagonal metric P_mu in Q_{>0}^d, and verify ALL Coxeter
    relations (involution, braid, far-commutation) on ALL d basis vectors plus exact
    P_mu-metric preservation over Q.
    """
    syts = gen_syts(mu)
    d = len(syts)
    idx_of = {s[0]: t for t, s in enumerate(syts)}

    # Explicit closed-form positive rational metric P_mu (Theorem 3.2):
    # p_T = prod_{0 <= a < b < n : row_T(b) < row_T(a), col_T(b) > col_T(a)} (1 - 1/(c_T(b)-c_T(a))^2)
    P = []
    for ro, co in syts:
        val = Fraction(1)
        for a in range(n):
            for b in range(a + 1, n):
                if ro[b] < ro[a] and co[b] > co[a]:
                    ax = (co[b] - ro[b]) - (co[a] - ro[a])
                    assert ax >= 2
                    val *= Fraction(ax * ax - 1, ax * ax)
        assert val > 0
        P.append(val)

    semi_ops = []
    for i in range(n - 1):
        diag = [Fraction(0)] * d
        partner = [-1] * d
        off = [Fraction(0)] * d
        for t in range(d):
            r1, c1 = syts[t][0][i], syts[t][1][i]
            r2, c2 = syts[t][0][i + 1], syts[t][1][i + 1]
            ax = (c2 - r2) - (c1 - r1)
            diag[t] = Fraction(1, ax)
            if r1 != r2 and c1 != c2:
                sw = list(syts[t][0])
                sw[i], sw[i + 1] = sw[i + 1], sw[i]
                u = idx_of[tuple(sw)]
                partner[t] = u
                off[t] = Fraction(ax * ax - 1, ax * ax) if ax < 0 else Fraction(1)
        # Verify exact P-symmetry (S_i^T P = P S_i) and involution (S_i^2 = I)
        for t in range(d):
            u = partner[t]
            if u == -1:
                assert diag[t] * diag[t] == 1, "Diagonal involution failed!"
            else:
                assert partner[u] == t, "Partner symmetry failed!"
                assert P[t] * off[t] == P[u] * off[u], "P-metric symmetry failed!"
                assert diag[t] + diag[u] == 0, "Trace-zero 2x2 block failed!"
                assert diag[t] * diag[t] + off[t] * off[u] == 1, "Involution S_i^2 = I failed!"
        semi_ops.append((diag, partner, off))

    def apply_vec(op, v):
        diag, partner, off = op
        out = [Fraction(0)] * d
        for t in range(d):
            u = partner[t]
            if u == -1:
                out[t] = diag[t] * v[t]
            else:
                out[t] = diag[t] * v[t] + off[t] * v[u]
        return out

    # Verify FULL Coxeter presentation on ALL d basis vectors e_0, ..., e_{d-1}:
    basis = [[Fraction(1 if k == j else 0) for k in range(d)] for j in range(d)]
    # 1. Braid relations: s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}
    for i in range(n - 2):
        for ej in basis:
            lhs = apply_vec(semi_ops[i], apply_vec(semi_ops[i + 1], apply_vec(semi_ops[i], ej)))
            rhs = apply_vec(semi_ops[i + 1], apply_vec(semi_ops[i], apply_vec(semi_ops[i + 1], ej)))
            assert lhs == rhs, f"Braid relation failed for {mu}, i={i}"
    # 2. Far-commutation relations: s_i s_j = s_j s_i for |i - j| >= 2
    for i in range(n - 1):
        for j in range(i + 2, n - 1):
            for ej in basis:
                lhs = apply_vec(semi_ops[i], apply_vec(semi_ops[j], ej))
                rhs = apply_vec(semi_ops[j], apply_vec(semi_ops[i], ej))
                assert lhs == rhs, f"Far-commutation failed for {mu}, ({i},{j})"

    return d, P, semi_ops


def lis_len(seq):
    tails = []
    for x in seq:
        i = bisect.bisect_left(tails, x)
        if i == len(tails):
            tails.append(x)
        else:
            tails[i] = x
    return len(tails)


def exact_ldlt_pd(M):
    """
    Exact rational LDL^T check over Q (fractions.Fraction).
    Returns (True, min_pivot) iff symmetric rational matrix M is STRICTLY POSITIVE DEFINITE.
    """
    d = len(M)
    for i in range(d):
        for j in range(i + 1, d):
            assert M[i][j] == M[j][i], f"Asymmetry at ({i},{j}): {M[i][j]} vs {M[j][i]}"
    L = [[Fraction(0)] * d for _ in range(d)]
    D = [Fraction(0)] * d
    for j in range(d):
        s = M[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False, s
        D[j] = s
        L[j][j] = Fraction(1)
        inv_dj = Fraction(1) / s
        for i in range(j + 1, d):
            t = M[i][j]
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t * inv_dj
    return True, min(D)


def sjt_swaps(n):
    """Steinhaus-Johnson-Trotter generator yielding (perm, right_swap_pos)."""
    p = list(range(n))
    dirs = [-1] * n
    yield tuple(p), None
    while True:
        mobile = -1
        m_pos = -1
        for i in range(n):
            ni = i + dirs[i]
            if 0 <= ni < n and p[i] > p[ni]:
                if p[i] > mobile:
                    mobile = p[i]
                    m_pos = i
        if m_pos == -1:
            break
        n_pos = m_pos + dirs[m_pos]
        swap_idx = min(m_pos, n_pos)
        p[m_pos], p[n_pos] = p[n_pos], p[m_pos]
        dirs[m_pos], dirs[n_pos] = dirs[n_pos], dirs[m_pos]
        for i in range(n):
            if p[i] > mobile:
                dirs[i] = -dirs[i]
        yield tuple(p), swap_idx


def verify_cert_exact_Q(cert_fname, round_denom=100000):
    t0 = time.time()
    path = os.path.join(DATA, cert_fname)
    with open(path) as fp:
        hdr = fp.readline().split()
        n, d_min, N, e_idx = int(hdr[0]), int(hdr[1]), int(hdr[2]), int(hdr[3])
        num_cuts = int(fp.readline().strip())
        cuts = []
        for _ in range(num_cuts):
            toks = fp.readline().split()
            cb = quantize_exact(toks[0], round_denom)
            alpha = Fraction(toks[1])
            sz = int(toks[2])
            mems = [int(x) for x in toks[3:]]
            assert len(mems) == sz, f"Cut length mismatch in {cert_fname}: {len(mems)} != {sz}"
            assert cb >= 0, f"Negative cut weight in {cert_fname}"
            if cb > 0:
                cuts.append((cb, alpha, mems))
        f_tokens = [fp.readline().strip() for _ in range(N)]

    assert N == math.factorial(n) and e_idx == 0

    perms = list(permutations(range(n)))
    pmap = {p: i for i, p in enumerate(perms)}
    invs = []
    inv_idx = [0] * N
    rcr_idx = [0] * N
    dists = [0] * N
    for i, p in enumerate(perms):
        inv = [0] * n
        for k, v in enumerate(p):
            inv[v] = k
        invs.append(inv)
        inv_idx[i] = pmap[tuple(inv)]
        rcr = tuple(n - 1 - p[n - 1 - k] for k in range(n))
        rcr_idx[i] = pmap[rcr]
        dists[i] = n - lis_len(p)

    # 1. Independently verify EVERY active clique cut (strictly distinct, valid indices, non-edges, pairwise clique)
    max_lcs = n - d_min
    g = [Fraction(0)] * N
    cut_term = Fraction(0)
    for cb, alpha, mems in cuts:
        assert alpha == 1, "Only alpha=1 cliques supported in this verifier"
        assert len(set(mems)) == len(mems), f"Duplicate vertex in clique of {cert_fname}!"
        for i in range(len(mems)):
            u = mems[i]
            assert 1 <= u < N and dists[u] >= d_min, f"Cut member {u} is identity, out of range, or edge"
            for j in range(i + 1, len(mems)):
                v = mems[j]
                lcs = lis_len([invs[u][x] for x in perms[v]])
                assert lcs > max_lcs, f"INVALID CLIQUE in {cert_fname}: ({u},{v}) has LCS={lcs} <= {max_lcs}"
        cut_term += cb * alpha
        for u in mems:
            g[u] += cb

    # 2. Quantize f directly in exact Q & 4-fold symmetrize
    f_raw = [quantize_exact(tok, round_denom) for tok in f_tokens]
    f = [Fraction(0)] * N
    for tau in range(N):
        i1, i2 = inv_idx[tau], rcr_idx[tau]
        i3 = inv_idx[i2]
        f[tau] = (f_raw[tau] + f_raw[i1] + f_raw[i2] + f_raw[i3]) / 4

    # Compute exact spatial violation delta_space >= 0
    delta_space = Fraction(0)
    for tau in range(1, N):
        if dists[tau] >= d_min:
            i1, i2 = inv_idx[tau], rcr_idx[tau]
            i3 = inv_idx[i2]
            g_sym = (g[tau] + g[i1] + g[i2] + g[i3]) / 4
            viol = f[tau] - g_sym
            if viol > delta_space:
                delta_space = viol

    # 3. Verify Peter-Weyl completeness and exact M_mu + delta*P_mu > 0 for all nontrivial irreps
    parts = gen_partitions(n)
    D_f = 4 * round_denom
    f_int = [int(f[tau] * D_f) for tau in range(N)]
    for tau in range(N):
        assert Fraction(f_int[tau], D_f) == f[tau]

    sjt_seq = [(pmap[p], sw) for p, sw in sjt_swaps(n)]
    assert len(sjt_seq) == N and len({idx for idx, _ in sjt_seq}) == N

    sum_f = sum(f)
    delta = delta_space
    dim_sq_sum = 1  # trivial irrep (n,) has d = 1

    for mu in parts:
        if mu == (n,):
            continue
        d, P, semi_ops = build_seminormal_irrep(n, mu)
        dim_sq_sum += d * d
        L_ir = math.factorial(n) ** 2
        while True:
            M = [[L_ir if i == j else 0 for j in range(d)] for i in range(d)]
            acc = [[0] * d for _ in range(d)]
            exact_ok = True
            op_int = []
            for diag, partner, off in semi_ops:
                pairs_list = []
                singles = []
                for t in range(d):
                    u = partner[t]
                    if u == -1:
                        singles.append((t, int(diag[t])))
                    elif t < u:
                        ax = diag[t].denominator * (1 if diag[t] > 0 else -1)
                        ot_n, ot_d = off[t].numerator, off[t].denominator
                        ou_n, ou_d = off[u].numerator, off[u].denominator
                        pairs_list.append((t, u, ax, ot_n, ot_d, ou_n, ou_d))
                op_int.append((singles, pairs_list))

            for tau_idx, sw in sjt_seq:
                if sw is not None:
                    singles, pairs_list = op_int[sw]
                    for t, sgn in singles:
                        if sgn == -1:
                            for r in range(d):
                                M[r][t] = -M[r][t]
                    for t, u, ax, ot_n, ot_d, ou_n, ou_d in pairs_list:
                        ax2 = ax * ax
                        for r in range(d):
                            xt, xu = M[r][t], M[r][u]
                            nt_num = xt * ax + xu * (ou_n * (ax2 // ou_d))
                            nu_num = xt * (ot_n * (ax2 // ot_d)) - xu * ax
                            if nt_num % ax2 != 0 or nu_num % ax2 != 0:
                                exact_ok = False
                                break
                            M[r][t] = nt_num // ax2
                            M[r][u] = nu_num // ax2
                        if not exact_ok:
                            break
                    if not exact_ok:
                        break
                wt = f_int[tau_idx]
                if wt != 0:
                    for r in range(d):
                        ar = acc[r]
                        mr = M[r]
                        for c in range(d):
                            ar[c] += wt * mr[c]
            if exact_ok:
                break
            L_ir *= 60

        denom_all = D_f * L_ir
        M_mat = [[P[r] * Fraction(acc[r][c], denom_all) for c in range(d)] for r in range(d)]

        for r in range(d):
            for c in range(r + 1, d):
                assert M_mat[r][c] == M_mat[c][r], f"M_mu asymmetry in {mu}!"

        # Increasing delta preserves PD of all earlier irreps (since P_mu > 0) and spatial feasibility
        while True:
            M_shift = [[M_mat[r][c] + (delta * P[r] if r == c else 0) for c in range(d)] for r in range(d)]
            ok_pd, _ = exact_ldlt_pd(M_shift)
            if ok_pd:
                break
            delta = max(delta * 2, delta + Fraction(1, 100000))

    assert dim_sq_sum == N, f"Peter-Weyl sum(d^2)={dim_sq_sum} != {N}"

    eff_sum = sum_f - delta * (N - 1)
    assert eff_sum > 0, "Effective sum became non-positive!"
    exact_ub = Fraction(N) * (f[0] + cut_term) / eff_sum
    exact_floor = exact_ub.numerator // exact_ub.denominator
    # Exact upward-rounded 6-decimal-place upper bound (pure integer ceiling!)
    scaled6 = exact_ub * 1000000
    ceil6 = (scaled6.numerator + scaled6.denominator - 1) // scaled6.denominator
    ub_ceil_str = f"{ceil6 // 1000000}.{ceil6 % 1000000:06d}"
    dt = time.time() - t0
    print(f"[EXACT Q-PROOF PASS] {cert_fname:14s} (n={n}, d={d_min}): "
          f"A_U({n},{d_min}) <= {exact_ub.numerator}/{exact_ub.denominator} <= {ub_ceil_str} => FLOOR = {exact_floor} "
          f"| cuts={len(cuts)}, delta={float(delta):.2e}, irreps={len(parts)-1} ALL Q-LDL^T PD [{dt:.2f}s]")
    return exact_ub, exact_floor


def main():
    print("=== 100% EXACT RATIONAL (Q) SEMINORMAL LDL^T VERIFICATION ===")
    for fn, denom in [
        ("cert_5_3.txt", 10000),
        ("cert_6_4.txt", 10000),
        ("cert_7_5.txt", 10000),
        ("cert_7_4.txt", 10000),
        ("cert_7_3.txt", 100000),
    ]:
        verify_cert_exact_Q(fn, round_denom=denom)
    print("\nALL EXACT RATIONAL (Q) UPPER-BOUND PROOFS VERIFIED WITH ZERO FLOATING-POINT DEPENDENCE!")


if __name__ == "__main__":
    main()
