# Beyond the Johnson Bound on Prime-Order Subgroups: Universal Degree Rigidity Past 3/8, Sign-Tuple Walks, and Hankel Structure for Plain Reed-Solomon Codes (`v8.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `94B05`, `11R18`, `11B30`, `11B68`, `11M06`, `11T71`, `05A15`, `68V20`  

## Summary

Plain Reed-Solomon codes $\mathrm{RS}[\mathbb{F}_q, H_p, k]$ evaluated on multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ of prime order $p$ sit at the intersection of algebraic coding theory, zero-knowledge proximity testing (FRI, STIR, WHIR, BaseFold), additive combinatorics, Bernoulli-number arithmetic, and Chebotarev's theorem on the $p \times p$ discrete Fourier matrix. This independently audited `v8.0.0` monograph (**88 pages A4**, pure classic black ink, 8 TikZ figures, 15 tables, 23 verified references, zero compile warnings, zero overfull boxes, blank PDF metadata) ships with **23 standalone zero-import Lean 4.37.1 modules totaling 327 machine-checked, non-vacuous theorems** (`121` strictly empty axiom footprint `[]`, `1` `[propext]`, `205` standard Lean axioms, `0` imports, `0` `sorry`, `0` `native_decide`, `0` custom axioms, `23/23` external `leanchecker` PASS), **18 zero-dependency pure-Fraction Python verifiers and auditors**, and **19 strict C99 certifiers**.

### Headline Results (`v8.0.0`)

1. **NEW in `v8.0.0`: Unconditional All-Primes Breach Past `3/8` (`172 D_min >= 65 p - 70`, `c <= 42/65 < 2/3`) Across Every Prime `p >= 5` in $\mathbb{N}$ With Zero Exceptions (`Lean24`):**
   - **Cubic-Discriminant Divisibility & Reduced Sextic Wronskian (`Lean24` Thms. 1 to 5, Certs. 11 to 13 `[]`):** Eliminating the cubic discriminant proves `M = L Q`, collapsing the entire `3p/8` danger segment to the single corner `(1/3, 1/6, 0, 0, 0)`. Passing to the reduced sextic Wronskian proves `172 D_min >= 81 N - 16 p - 70` across all 12 Case A branches (`172 D_min >= 65 p - 70` at `N = p`), `108 D_min >= 41 p - 47 U - 48` on all 12 Case B separation failures, zero Case B solutions for every `p = 6m + 5`, and `20 D_min >= 4 W_{D_dom}(S_sex) + 3 p - 5` for every `p = 6m + 1` via the 1-point recoloring Lipschitz lemma.
   - **Degenerate Cubic Closure for Arbitrary Recolorings (`g >= 2`, All `r >= 0`) & Complementary Branches (`Lean24` Thms. 6 to 8, Certs. 14, 15 `[]`):** Galois-averaged window-5 (`81`-term unramified $\mathbb{Q}(\omega)$ DFT, main term `95/81`, hit slope `-49/81`, zero independence assumptions) closes `W_* == 0` for all `r >= 0` with `438 D_min >= 167 p - 288 sqrt(p) - 488` (TB, `p_0 = 38,825`) and `876 D_min >= 334 p - 357 sqrt(p) - 1195` (UR, `p_0 = 15,394`), slope `167/438 > 65/172`, paired with strict C99 certification of all `2,556` primes `p = 6m + 1 <= 50,000` (`0/2,556` failures across all `r >= 0`) and all `14,959` cubic/sextic primes `p = 6m + 1 <= 350,000` (`0/14,959` failures). Complementary `D_min >= N - max_j |A_j|` branches give `36 D_min >= 17 p - 11` (Case B) and `2 D_min >= p` (`W_* == 0`).
   - **Sharp Partial-Density Dominance on `0 <= u < 1/12`:** All 9 exhaustive strata strictly beat `(4N - p)/8` throughout `0 <= u < 1/12` (exact Case I crossover `u = 1/12`), while unrestricted triple overlap `s >= 0` can still meet `(2/3) rho + 5/12` once `u >= 1/12`.
   - **Sharp `11/27` Smooth-Realizability Obstruction on $S^1$ (`Lean24` Cert. 16 `[]`):** Proves existence of an $S_3$-equivariant balanced optimal `C_6` walk `W*` with `max(Z_j)/p -> 11/27` (strictly scoped to $S^1$ smooth triples and dihedral symmetry), backed by a structural edge-by-edge kernel `C_6` walk checker on all 6 walks for `p in {31, 37, 43}`.
   - **Characteristic-0 Galois Splitting to `H_chi` (All Ranks `r <= q`), Even-Series Formula for `B_{2m}`, & `35,000`-Prime True-CF Certification (`Lean24` Thms. 9, 10, Certs. 17, 18 `[]`):** General-rank Sherman-Morrison splitting proves `D_min >= rank_{Q(omega)}(H_chi)` for every rank `r <= q` (dead tight `13 == 13` over `F_4` on `H_31`), proves `H(u) == 2 / ((4 - u^2)^{h+1} E_m(u^2)) mod u^p`, refutes rational hypergeometric continued fractions (`42`-digit denominator at `n = 10`), and certifies all `1,851` cubic primes `p <= 35,000` (`20,333,345` steps at `d >= 10`, `1,850/1,851` `mid_dq == 1`, sole drop `p = 31`, `0` jumps `dq >= 3`).

2. **Universal Complex-to-Real `C_6` Topology (`11/27 p`), Exact Bad-Run Block Identity, & `B_{2m}` Complementary Hankel (`Lean21`, `Lean22`):**
   - `3 D_min(C) >= W_{C_6} >= p + O_tot/2` (dead tight `13 == 13` on `H_31`), Exact Bad-Run Block Identity `W_{D_dom}(c) = N + (1/2) B_runs + (1/2) B_odd_blocks`, polynomial Parseval-Weil closure at `11p/27`, slashed window-4 closures (`p_0 = 971` cubic, `36,067` sextic), complementary Hankel `D_h`, and universal residue vanishing `d_{p-e} == 0 mod p`.

3. **Grand Universal General-Density Theorem, Entire Half-Unit Separation $\rho \in (1/4, 1/2)$, & `299 / 300` Primes `<= 2,003` 100% Beyond-Johnson (`Lean19`, `Lean20`):**
   - `8 D_min >= 4N - p - 3` across all `N <= p` and `p >= 5`, `12 A <= 8k + 5p - 5` separating prime from composite RS codes across $\rho \in (1/4, 1/2)$, and exhaustive certification of `299/300` primes `11 <= p <= 2,003` (`15.69M` triples, unique exception `H_31`).

4. **Universal Sylvester-Hilbert Rigidity (Theorem U, `c = 0`), All-$m \ge 12$ Beyond-Johnson Coset Theorem, Cube-Root Fourier (`c <= 0.7443`), Eulerian Coprimality (`m = 2..26`), & Ceva Order-4 Refutation (`Lean1` to `Lean18`):**
   - Zero-slack rigidity `D_min >= ceil((N-1)/2)` for Cases 1 and 2, all Redei and split Mobius cosets, and Hamming balls; two-sided Von Staudt-Clausen anti-triangularity pushing every `m >= 12` past Johnson (`37` orders classified across all primes); unconditional `gcd(A_{m-1}, A_{2m-1}) = 1`; three-monomial proximity-gap collapse; and universal Ceva Order-4 MDS refutation.

## Independent Verification

All 23 Lean modules are standalone, require **zero external imports** (no Mathlib), contain **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (`327` non-vacuous theorems total, `121` strictly empty axiom footprint `[]`, `23/23` verified with Lean `4.37.1` and external `leanchecker`).

```bash
# 1. Verify exact SHA-256 digests of all tracked files
shasum -a 256 -c SHA256SUMS.txt

# 2. Run all 18 zero-dependency Python exact verifiers and auditors
for f in anc/verify_wave*.py anc/hostile_audit_*.py; do
  python3 -W error "$f"
done

# 3. Compile all 19 strict C99 certifiers
for f in anc/*.c; do
  clang -O3 -Wall -Wextra -Werror -std=c99 "$f" -lm -pthread -o "/tmp/$(basename "$f" .c)"
done

# 4. Compile and kernel-check all 23 standalone zero-import Lean 4.37.1 modules
for f in anc/Lean*.lean; do
  mod="$(basename "$f" .lean)"
  lean -R anc -o "/tmp/${mod}.olean" "$f" && LEAN_PATH=/tmp leanchecker "$mod"
done
```

## License

- Code, Lean 4 formalizations, Python verifiers, and C99 certifiers (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
