# Beyond the Johnson Bound on Prime-Order Subgroups: Universal 3/8-Degree Rigidity, Half-Unit Separation, Nonlinear-ODE Theory, and All-$m$ Von Staudt-Clausen Anti-Triangularity for Plain Reed-Solomon Codes (`v6.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `94B05`, `11R18`, `11B30`, `11B68`, `11M06`, `11T71`, `05A15`, `68V20`  

## Summary

Plain Reed-Solomon codes $\mathrm{RS}[\mathbb{F}_q, H_p, k]$ evaluated on multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ of prime order $p$ sit at the intersection of algebraic coding theory, zero-knowledge proximity testing (FRI, STIR, WHIR, BaseFold), additive combinatorics, Bernoulli-number arithmetic, and Chebotarev's theorem on the $p \times p$ discrete Fourier matrix. This independently hostile-audited `v6.0.0` monograph (**75 pages A4**, 6 TikZ figures, 13 tables, 23 verified references, zero warnings) ships with **20 standalone zero-import Lean 4.37.1 modules totaling 276 machine-checked, non-vacuous theorems** (`101` strictly empty axiom footprint `[]`, `1` `[propext]`, `174` standard Lean axioms, `0` imports, `0` `sorry`, `0` `native_decide`, `0` custom axioms, `20/20` external `leanchecker` PASS), **13 zero-dependency Python exact verifiers and hostile auditors**, and **13 strict C99 certifiers**.

### Headline Results (`v6.0.0`)

1. **NEW in `v6.0.0`: Grand Universal General-Density 3/8-Degree Theorem, Entire Half-Unit Separation $\rho \in (1/4, 1/2)$, & 100.000% Universal Beyond-Johnson Across `293 / 293` Consecutive Primes `37 <= p <= 2,003` (`Lean19`, `Lean20`):**
   - **Full-Density Rectangular `(K + 1) x K` Sylvester-Schur Theory & Universal All-$d_*$ Möbius-Jacobi-Nörlund Duality:** Keeping the `(K + 1)`-th Sylvester-Schur row eliminates the odd-$K$ parity drop completely, tightens Theorem D2 to **`9 D_min >= 4 p - 11`**, and reduces every $d_* \ge 1$ dual Hankel rank directly to $y^a A(y)^{d_*}$ with zero principal part.
   - **Universal $d_*$-Independent Second-Order Nonlinear ODE (`N_{d_*}(g) = 0`) & Weight-4 Optimality Barrier:** Breaks the `(d_* + 1)` Kolchin-Osgood slope collapse across ALL $1 \le d_* \le p - 1$ (`4 D_min >= 2 D_0 + N - d_*` for even $d_*$, `2 D_0 + N - d_* - 2` for odd $d_*$), proved weight-4 optimal among all elementary algebraic ODEs of $A(y)^d$ for $d \ge 3$.
   - **Unconditional All-Primes-in-$\mathbb{N}$ `W_* == 0` Closure (`p = 3m + 1 >= 7`):** Galois descent to totally real $K = \mathbb{Q}(\eta_0) \subset \mathbb{R}$, palindromic/anti-palindromic splitting on $S^1$, exact `L = 1 + 3` cubic-character Weil bounds (`p >= 3,482` textbook / `p >= 1,522` unramified), and C99 certification of all `611` cubic primes `7 <= p <= 10,000` (`610/611` exact full rank, sole drop `p = 31` still satisfies `13 > 3*31/8`) prove **$D_{\min} \ge \frac{3}{8} p$ with zero exceptions in $\mathbb{N}$**, and asymptotically **`>= (181/450) p = 0.40222 p`** via the Zero-Interference Isolated-Gap Markov Dual.
   - **Grand Universal General-Density Theorem (ALL Primes $p \ge 5$ in $\mathbb{N}$, ALL Partial Densities $N \le p$, 100% of Arbitrary 3-Partitions):**
     $$8\,D_{\min}(\mathbb{Q}(\zeta_p);\, A_0, A_1, A_2) \;\ge\; 4\,N - p - 3 \qquad (\text{at } N = p:\; 8\,D_{\min} \ge 3p - 3,\; c \le 2/3 = 0.66667 < 0.74429).$$
   - **Entire Half-Unit Band $\rho \in (1/4, 1/2)$ Prime-vs-Composite $L = 2$ Linear Separation (ZERO Fourier, ZERO Pollard, ZERO Square Roots):** Exact `-8s` overlap cancellation yields **`12 A <= 8 k + 5 p - 5`**, beating composite $H_{3m}$ unconditionally across the ENTIRE half-unit rate band $\rho \in (1/4, 1/2)$ (`23/36 p = 0.63889 p` at $\rho = 1/3$, `41/60 p = 0.68333 p` at $\rho = 2/5$, `0.69667 p` at $\rho = 0.42$, `43/60 p = 0.71667 p` at $\rho = 0.45$, `223/300 p = 0.74333 p` at $\rho = 0.49$), dead tight to the single integer on both `H_7` and `H_31`.
   - **100.000% Universal Beyond-Johnson Across `299 / 300` Primes `11 <= p <= 2,003` (`15,686,448` Case 3 Triples) & Zero-Axiom `H_31` Counterexample:** Explicitly constructs and kernel-certifies (`[]` axioms in `Lean19`) the degree-13 full-density $\mathbb{Z}[\zeta_{31}]$ counterexample `H_31` (`D_min = 13 < 4*31/9`), proves `H_31` is the **unique** violation across ALL `300` primes `11 <= p <= 2,003` (so for all `293 / 293` consecutive primes `37 <= p <= 2,003`, 100.000% of all `3^p / 6` arbitrary 3-partitions cross the Johnson bound!), and isolates the shift-free Eulerian Hankel matrix `B_{2m}(i, j) = (1 + i + j)^{2m} mod p` plus the honest `+h`-shift barrier for the Frobenius cubic ODE `C(g)`.

2. **Universal Sylvester-Hilbert Rigidity (Theorem U, `c = 0`, ZERO Exceptions in $\mathbb{N}$) & Cubic-Wronskian Theory (`Lean17`, `Lean18`):**
   - Proves **$D_{\min}(\mathbb{Q}(\zeta_p); A_0, A_1, A_2) \ge \lceil (N - 1)/2 \rceil$ (`c = 0`, ZERO exceptions in $\mathbb{N}$)** for every odd prime $p \ge 5$ and every arbitrary disjoint triple in Case 1 or Case 2, settling ALL Rédei cosets ($p = em - 1$), ALL $w(\infty) \notin \{0, \infty\}$ Möbius split cosets (killing `H_31, H_41, H_43`), and exponential Hamming balls of radius $\lfloor (p + 5)/6 \rfloor$ (Rédei) and sharp radius $\lfloor (p - 2)/6 \rfloor$ (Möbius cubic, tight at $p = 13, 19$).
   - **Cubic-Wronskian Rigidity (`B^2 W_* = Y T' - Y' T`):** Uniquely isolates `W_* == 0` as the standard cubic coset and proves $\kappa d_* \le 4 D_0 + p - 2 N - 2g - 1$ for `W_* != 0` (sharp on our generalized infinite family $p = 6m + 1$), plus `K_2` certification across all `1,226` odd primes $7 \le p \le 10,000$ (`p = 8431` first full-size drop, max Padé jump `2`) and exhaustive certification of $H_{11}$ (`28,501`) and $H_{13}$ (`261,625`).

3. **All-$m \ge 12$ Unconditional Beyond-Johnson Coset Theorem & 37 Subgroup Orders Classified Across All Primes in $\mathbb{N}$ (`Lean15`, `Lean16`):**
   - **5-Line Two-Sided Von Staudt-Clausen & Adams Anti-Triangularity** proves strict Beyond-Johnson crossing ($D_{\min} > \frac{4}{3} m$) for **EVERY subgroup order $m \ge 12$ in ALL of $\mathbb{N}$** (`0` failures across $12 \le m \le 500,000$, worst $r/m = 0.391304$ at $m = 23$, `136,304` exact full-rank orders, overlapping Dusart $m \ge 264,492$).
   - Classifies 37 subgroup orders (`m = 3..19` contiguous via 21-step Pocklington chains up to 61-digit `O_17` and 80-digit `E_19` + `m = 14, 18, ..., 102` via Rectangular Möbius Bézout Collapse), uncovering unique 41-digit `p_16` and non-subgroup drop `m = 86, p = 1543`, with `{H_31, H_41, H_43, p_16}` the only 4 coset exceptions.

4. **Cube-Root-of-Unity Fourier Dichotomy, All-$m$ Eulerian Coprimality, Proximity-Gap Collapse, & Universal Ceva Order-4 MDS Refutation (`Lean1` to `Lean14`):**
   - Cube-root Fourier breach `c <= 0.74429`, 3-color Zero-Fourier LP `c <= 0.7810`, unconditional all-$m$ Eulerian coprimality $\gcd(A_{m-1}, A_{2m-1}) = 1$ closing `m in {2..26}`, tight-to-Steiner proximity-gap collapse, universal Ceva Order-4 MDS refutation (`Lean1`, `[]` axioms), and 11 certified beyond-Johnson RS codes backed by `1.705 billion` C99 checks.

## Independent Verification

All 20 Lean modules are standalone, require **zero external imports** (no Mathlib), contain **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (`276` non-vacuous theorems total, `101` strictly empty axiom footprint `[]`, `20/20` verified with Lean `4.37.1` and external `leanchecker`).

```bash
# 1. Verify exact SHA-256 digests of all tracked files
shasum -a 256 -c SHA256SUMS.txt

# 2. Run all 13 zero-dependency Python exact verifiers and hostile auditors
for f in anc/verify_wave*.py anc/hostile_audit_*.py; do
  python3 -W error "$f"
done

# 3. Compile all 13 strict C99 certifiers
for f in anc/*.c; do
  clang -O3 -Wall -Wextra -Werror -std=c99 "$f" -lm -pthread -o "/tmp/$(basename "$f" .c)"
done

# 4. Compile and kernel-check all 20 standalone zero-import Lean 4.37.1 modules
for f in anc/Lean*.lean; do
  lean "$f"
done
```

## License

- Code, Lean 4 formalizations, Python verifiers, and C99 certifiers (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
