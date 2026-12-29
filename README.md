# Beyond the Johnson Bound on Prime-Order Subgroups: Universal 3/8-Degree Rigidity, Half-Unit Separation, `C_6` Tropical Automata, Nonlinear-ODE Theory, and All-$m$ Von Staudt-Clausen Anti-Triangularity for Plain Reed-Solomon Codes (`v7.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `94B05`, `11R18`, `11B30`, `11B68`, `11M06`, `11T71`, `05A15`, `68V20`  

## Summary

Plain Reed-Solomon codes $\mathrm{RS}[\mathbb{F}_q, H_p, k]$ evaluated on multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ of prime order $p$ sit at the intersection of algebraic coding theory, zero-knowledge proximity testing (FRI, STIR, WHIR, BaseFold), additive combinatorics, Bernoulli-number arithmetic, and Chebotarev's theorem on the $p \times p$ discrete Fourier matrix. This independently hostile-audited `v7.0.0` monograph (**80 pages A4**, 7 TikZ figures, 14 tables, 23 verified references, zero warnings) ships with **22 standalone zero-import Lean 4.37.1 modules totaling 309 machine-checked, non-vacuous theorems** (`113` strictly empty axiom footprint `[]`, `1` `[propext]`, `195` standard Lean axioms, `0` imports, `0` `sorry`, `0` `native_decide`, `0` custom axioms, `22/22` external `leanchecker` PASS), **16 zero-dependency Python exact verifiers and hostile auditors**, and **16 strict C99 certifiers**.

### Headline Results (`v7.0.0`)

1. **NEW in `v7.0.0`: Universal Complex-to-Real `C_6` Sign-Tuple Walk, 6-State Tropical Automaton (`11/27 p`), Exact Bad-Run Block Identity, & `B_{2m}` Complementary Hankel `D_h` (`Lean21`, `Lean22`):**
   - **Universal Complex-to-Real `C_6` Walk (Zero Galois Descent Needed):** Proves `3 D_min(C; A_0, A_1, A_2) >= W_{C_6} >= p + O_tot / 2` for every arbitrary 3-partition of $H_p$ over $\mathbb{C}$ (hitting **dead-tight equality `13 == 13`** on the unique Beyond-Johnson counterexample `H_31`, certified `[]` in `Lean21`).
   - **Exact 6-State Tropical Automaton & Bad-Run Block Identity:** Proves `W_{D_dom}(c) = N + (1/2) B_runs(c) + (1/2) B_odd_blocks(c)` for ALL non-monochromatic 3-colorings (verified across all `29,490` colorings `L = 3..9` plus `370` adversarial cyclic wraparounds), giving a 3-line proof of exact stationary rate `lambda_{C_6} = 11/9` (**`D_min >= (11/27) p = 0.40741 p`** with explicit polynomial Parseval-Weil error rates `delta_cub = 0.2123 > 1/5` on cubic cosets and `delta_sex = 0.1558 > 1/7` on the `p = 6m + 1` sextic extremal family!).
   - **Pure-`C_6` All-Primes-in-$\mathbb{N}$ Closures (Zero Hankel Matrices) & Slashed Weil Thresholds:** Nonnegative window-4 `B_1 + B_2` cuts the unramified cubic Weil threshold down to **`p_0 = 971`** (first sub-1,000 closure, closing ALL `0 <= U <= (p+7)/12` with zero `L = 5` rescues) and cuts the full-density sextic threshold to `p_0 = 45,658` textbook / `36,067` unramified (certified across all `4,338` primes `p = 6m + 1 <= 90,000`), closing BOTH `W_* == 0` AND the `p = 6m + 1` sextic extremal family above `3/8 p` purely via `C_6` topology!
   - **`B_{2m}` Complementary Hankel `D_h`, Universal Residue-Calculus Vanishing (`d_{p - e} == 0 mod p`), Centrosymmetry, & Corrected `20,000`-Prime True-CF Certification:** Proves `rank(B_{2m}) = m + rank(D_h)`, proves `d_{p - e} == 0 mod p` for all even `e in [(p+1)/2, p-3]`, proves centrosymmetric splitting `B_{2m} = B^{(+)} (+) B^{(-)}`, proves `s = 8` impossibility across all odd primes $p \ge 3$ (including exhaustive `F_3` and `F_5` certs in `Lean22`), and certifies the corrected rational function `(z - 1)^{2m+1} / (z A_{2m}(z))` across all **`1,124` cubic primes `p <= 20,000`** (**`1,123 / 1,124` have `mid_dq == 1`**, sole drop `p = 31` with `mid_dq = 5, drop = 2`, `max_pq(d >= 10, p != 31) = 2`).
   - **Three Sharp Proved Obstructions Isolated:** Exact `C_6` real-circle ceiling `11/27 = 0.40741 < 4/9`, generic `1/p` `dq = 2` minor vanishing on `D_h`, and linear-degree `deg(W_*)` perturbations along `2 d_* = 4 D_0 - p` on `W_* != 0`.

2. **Grand Universal General-Density 3/8-Degree Theorem, Entire Half-Unit Separation $\rho \in (1/4, 1/2)$, Nonlinear-ODE Theory, & `299 / 300` Primes `<= 2,003` 100% Beyond-Johnson (`Lean19`, `Lean20`):**
   - Proves **$8 D_{\min}(\mathbb{Q}(\zeta_p); A_0, A_1, A_2) \ge 4 N - p - 3$** across ALL partial densities $N \le p$ and ALL primes $p \ge 5$ in $\mathbb{N}$ (at $N = p$: `c <= 2/3 = 0.66667`, smashing `0.74429`).
   - Exact `-8s` overlap cancellation proves **`12 A <= 8 k + 5 p - 5`**, separating prime from composite RS codes unconditionally across the **entire half-unit rate band $\rho \in (1/4, 1/2)$** (zero Fourier, zero Pollard, dead tight on `H_7` and `H_31`).
   - Certifies **100.000% Universal Beyond-Johnson (`D_min > 4p/9`) across `299 / 300` primes `11 <= p <= 2,003`** (`293 / 293` consecutive primes `37 <= p <= 2,003`, `15,686,448` Case 3 triples) with explicit zero-axiom $\mathbb{Z}[\zeta_{31}]$ counterexample `H_31` (`D_min = 13`) proved unique.

3. **Universal Sylvester-Hilbert Rigidity (Theorem U, `c = 0`), Cubic-Wronskian Theory, & All-$m \ge 12$ Beyond-Johnson Coset Theorem (`Lean15` to `Lean18`):**
   - Proves **$D_{\min} \ge \lceil (N - 1)/2 \rceil$ (`c = 0`, ZERO exceptions in $\mathbb{N}$)** for all Case 1 and Case 2 arbitrary subsets, all Rédei cosets, all $w(\infty) \notin \{0, \infty\}$ Möbius split cosets (killing `H_31, H_41, H_43`), and exponential Hamming balls.
   - Proves strict Beyond-Johnson crossing for **EVERY subgroup order $m \ge 12$ in ALL of $\mathbb{N}$** via Two-Sided Von Staudt-Clausen & Adams Anti-Triangularity (`0` failures on $12 \le m \le 500,000$, overlapping Dusart $m \ge 264,492$), classifying **37 subgroup orders (`m = 3..19` + `14..102`)** across all primes in $\mathbb{N}$ with `{H_31, H_41, H_43, p_16}` the only 4 coset exceptions, plus `K_2` certification up to `p = 10,000` (`p = 8431` discovery).

4. **Cube-Root Fourier Dichotomy, All-$m$ Eulerian Coprimality, Proximity-Gap Collapse, & Ceva Order-4 MDS Refutation (`Lean1` to `Lean14`):**
   - Cube-root Fourier breach `c <= 0.74429`, 3-color Zero-Fourier LP `c <= 0.7810`, unconditional all-$m$ Eulerian coprimality $\gcd(A_{m-1}, A_{2m-1}) = 1$ closing `m in {2..26}`, tight-to-Steiner proximity-gap collapse, universal Ceva Order-4 MDS refutation (`Lean1`, `[]` axioms), and 11 certified beyond-Johnson RS codes backed by `1.705 billion` C99 checks.

## Independent Verification

All 22 Lean modules are standalone, require **zero external imports** (no Mathlib), contain **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (`309` non-vacuous theorems total, `113` strictly empty axiom footprint `[]`, `22/22` verified with Lean `4.37.1` and external `leanchecker`).

```bash
# 1. Verify exact SHA-256 digests of all tracked files
shasum -a 256 -c SHA256SUMS.txt

# 2. Run all 16 zero-dependency Python exact verifiers and hostile auditors
for f in anc/verify_wave*.py anc/hostile_audit_*.py; do
  python3 -W error "$f"
done

# 3. Compile all 16 strict C99 certifiers
for f in anc/*.c; do
  clang -O3 -Wall -Wextra -Werror -std=c99 "$f" -lm -pthread -o "/tmp/$(basename "$f" .c)"
done

# 4. Compile and kernel-check all 22 standalone zero-import Lean 4.37.1 modules
for f in anc/Lean*.lean; do
  lean "$f"
done
```

## License

- Code, Lean 4 formalizations, Python verifiers, and C99 certifiers (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
