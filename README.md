# Certified Non-Abelian Fourier–Clique Upper Bounds, Lexicographic-Product Families, and Algebraic Subgroup Constructions for Permutation Codes in the Ulam Metric

Complete, self-contained, independently machine-verifiable research package accompanying the manuscript [`manuscript/ulam_codes_paper.tex`](manuscript/ulam_codes_paper.tex).

## Headline Verified Results

| Result | Certified Value / Formula | Verification Method |
| :--- | :--- | :--- |
| **$A_U(7, 3)$ upper bound** | $\le \dfrac{19{,}733{,}696{,}640}{167{,}892{,}499} \le 117.537691 \implies \mathbf{117}$ | **100% exact rational $\mathbb{Q}$** Young seminormal $LDL^T$ (`verify_rational_certs.py`) |
| **$A_U(7, 3)$ lower bound** | $\ge \mathbf{72}$ ($+14.3\%$ vs. Dawson–Skillicorn–Seberry 1984 `63`; $+22\%$ vs. Göloğlu et al. 2015 `59`) | Exhaustive pairwise check of all $2{,}556$ pairs (`code_7_3.txt`) |
| **Exact $\mathbb{Q}$ proofs for $n \le 7$** | $A_U(5,3) \le 4$ (`2968320/599519`), $A_U(6,4) \le 4$, $A_U(7,5) \le 4$, $A_U(7,4) \le 18$ | **100% exact rational $\mathbb{Q}$** (`verify_rational_certs.py`) |
| **Infinite diagonal upper bound** | $A_U(k+4, k) \le \mathbf{96}$ for all $k \ge 4$ ($-20\%$ vs. Singleton $120$) | Prefix direct-sum & boundary shortening (Theorem 4.1, Corollary 4.2) |
| **$\mathbb{S}_8$ strict Schrijver integrality gap** | $719 < \mathbf{719.920031} \le \vartheta'(\Gamma_U(8,3)) \le 720$ (vs. $A_U(8,3) \le 719$, Mathon–van Trung 1999) | Two-sided IEEE-754 interval Rump–Gershgorin verified Cholesky (`verify_s8_and_large_code.cpp`) |
| **$\mathbb{S}_8$ shortening-SDP barrier** | $95 < \mathbf{95.951344} \le \vartheta'_{\mathrm{short}}(\Gamma_U(8,4)) \le 96$ | Two-sided IEEE-754 interval Rump–Gershgorin verified Cholesky |
| **$\mathbb{S}_8$ independent proof of $A_U(8,6)=4$** | $A_U(8,6) \le 4.347638 \implies \mathbf{4}$ | Dual IEEE-754 interval Rump–Gershgorin verified Cholesky |
| **Explicit subgroup-coset & single-group codes** | $A_U(8,3)\ge 384$, $A_U(8,4)\ge 48$ ($\mathrm{GL}(2,3)$), $A_U(8,5)\ge 10$ (equidistant), $A_U(9,3)\ge 1944$, $A_U(9,4)\ge 288$, $A_U(10,3)\ge 11{,}520$, plus $\mathrm{PGL}(2,q)$ ($q\in\{7,9,11,13,17\}$) and $\mathbb{S}_m \curvearrowright \binom{[m]}{2}$ ($m\in\{4,5,6,7\}$) | Exhaustive pairwise check (including all $66{,}349{,}440$ pairs of `code_10_3_PGL2_9.txt`) & proved subgroup closure |

> **Scope & Transparency Note:** This work was developed through human-directed, AI-assisted mathematical and algorithmic exploration, followed by adversarial peer-review auditing and 100% independent, zero-external-dependency verification scripts. Full numerical tables of Bereg, Miah, and Islam (CALDAM 2026, LNCS 16445) were not accessible at release time; accordingly, explicit subgroup-coset lower bounds for $n \ge 8$ are provided as independently verified algebraic constructions pending table comparison with CALDAM 2026. Feedback, independent verification, and literature pointers are warmly welcomed.

## One-Command Independent Verification (~60 seconds)

Requires **only Python 3 and a C++17 compiler** (`clang++` or `g++`) — **zero** third-party libraries (no NumPy, SciPy, LAPACK, GMP, or BLAS required for verification):

```bash
bash verify/run_all_verifications.sh
```

What `run_all_verifications.sh` checks from scratch:
1. **`verify/verify_all_codes.py`**:
   - Exhaustively checks all 15 saved Ulam codes in `data/` (`code_7_3.txt` through `code_10_8.txt`, including both the $3$-coset $D_8$ and single-coset $\mathrm{GL}(2,3)$ realizations of size $48$ at $(8,4)$).
   - Verifies the signed-lexicographic construction for $L \in \{2,3,4\}$ ($n \in \{8,27,64\}$).
   - Reconstructs from explicit generators, proves full subgroup closure, and verifies exact minimum Ulam distance for all 15 single-coset algebraic codes in Table III — plus an exhaustive $720$-ordering proof that $\max_g d_U(\mathrm{PGL}(2,5)g) = 1$.
2. **`verify/verify_rational_certs.py`**:
   - **Zero floating-point operations in the proof path** (pure Python `fractions.Fraction` and arbitrary-precision integers).
   - Constructs Young's seminormal representations and the explicit closed-form diagonal metric $P_\mu$, checks full Coxeter relations on every basis vector, validates active clique cuts, and certifies strict positive definiteness via exact rational $LDL^T$ factorization for all 5 certificates (`cert_5_3`, `cert_6_4`, `cert_7_5`, `cert_7_4`, `cert_7_3`).
3. **`verify/verify_s8_and_large_code.cpp`**:
   - Exhaustively verifies all $66{,}349{,}440$ pairs of `data/code_10_3_PGL2_9.txt` ($M = 11{,}520$, $n = 10$, $d_U = 3$).
   - Certifies 3 dual upper-bound certificates (`cert_8_6`, `cert_8_4`, `cert_8_3`) and 2 strictly interior primal lower-bound certificates (`primal_8_3`, `primal_8_4`) on $\mathbb{S}_8$ ($40{,}320$ permutations) using outward-rounded IEEE-754 interval arithmetic (`-fno-fast-math -ffp-contract=off`), a depth-$\le 28$ subgroup branching tree, and Rump–Gershgorin verified Cholesky factorization (Rump 2006).

## Repository Layout

- `manuscript/ulam_codes_paper.tex` — LaTeX manuscript (27 verified references).
- `verify/` — Zero-dependency standalone verification suite (`run_all_verifications.sh`, `verify_all_codes.py`, `verify_rational_certs.py`, `verify_s8_and_large_code.cpp`).
- `data/` — 15 verified Ulam permutation codes (`code_*.txt`), 8 dual SDP certificates (`cert_*.txt`), and 2 $\mathbb{S}_8$ primal SDP certificates (`primal_*.txt`).
- `src/` — C++ solver and search source code (Clausen FFT ADMM, multi-layer clique ADMM, subgroup-coset quotient search, primal exporter, breakout local search).

## License

MIT License (see [`LICENSE`](LICENSE)).
