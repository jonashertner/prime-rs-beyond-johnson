# Beyond the Johnson Bound on Prime-Order Subgroups: Universal 11/28 Rigidity, Quantitative Finitary Capacity, and Hankel Structure for Plain Reed-Solomon Codes (`v9.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))
**Date:** December 2026
**MSC 2020:** `94B05`, `11R18`, `11B30`, `11B68`, `11M06`, `11T71`, `05A15`, `68V20`

## Summary

Plain Reed-Solomon codes `RS[F_q, H_p, k]` evaluated on multiplicative subgroups `H_p subset F_q^*` of prime order `p` sit at the intersection of algebraic coding theory, zero-knowledge proximity testing (FRI, STIR, WHIR, BaseFold), additive combinatorics, Bernoulli-number arithmetic, and Chebotarev's theorem on the `p x p` discrete Fourier matrix. This independently audited `v9.0.0` monograph (**98 pages A4**, pure classic black ink, 9 monochrome TikZ figures, 16 tables, 27 references, zero warnings, zero overfull/underfull hboxes) ships with:

- **24 standalone zero-import Lean 4.37.1 modules** totaling **342 machine-checked, non-vacuous theorems and finite kernel certificates** (`125` genuinely zero-axiom `[]`, `1` `[propext]`, `216` standard Lean core; `0` imports, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` custom axioms, `24/24` external `leanchecker` PASS), plus `anc/NonVacuityAudit_Lean25.lean`;
- **19 zero-dependency Python exact verifiers and hostile auditors** (`python3 -W error`, `0` violations);
- **20 strict C99 certifiers** (`clang -O3 -Wall -Wextra -Werror -std=c99 -lm -pthread`, `20/20` zero warnings).

### Headline Results (`v9.0.0`)

1. **Universal All-Primes `11/28` Rigidity & High-Density Partial Band (`Lean25` Thms. 3 to 10, Certs. 13 to 15 `[]`):**
   - Proves **`28 D_min(Q(zeta_p); A_0, A_1, A_2) >= 11p - 4`** (`D_min/p >= 11/28 = 0.392857`, `c <= 6/11 = 0.545455`) for **every prime `p >= 5` with zero exceptions**, and uniformly **`84 D_min >= 33p - 41U - 12`** across `0 <= 11U <= p` (`0 <= u <= 1/11`).
   - Built from 27 literal nonnegative-integer Farkas dual certificates (`Lean25` Cert. 15 `[]`), standalone infeasibility of `Case 2B[F_N3]` (`Lean25` Thm. 6), decoupled `U < g` and `2d + 2e < p` (`Lean25` Thm. 7), `C_0 u C_3` Galois propagation on `S_sex`, complementary `(2p - 2)/3` branches, `729`-point cubic (`Lean25` Cert. 13 `[]`) and `46,656`-point `6`-coset-averaged unramified `L = 6` sextic Weil bounds (`p_0 = 598,500` TB / `246,500` UR), and strict 16-thread C99 certification of all **`26,372` primes `p = 6m + 1 <= 650,000`** (`anc/cert_wave200a_cubic_sextic_650k.c`, `0` failures).
2. **All-Primes Arbitrary-Density `18 D_min >= 8N - p - 3` (`p >= 11`) & Unrestricted-Overlap `L = 2` RS Upgrade (`Lean25` Thm. 1, Certs. 12 to 14 `[]`):**
   - Collapses arbitrary-density `18 D_min >= 8N - p - 3` from `p >= 9 * 10^{14}` down to **every prime `p >= 11`** with **exact unique exception `p = 7, N = 6, D = 2`** kernel-certified `[]` in `Z[zeta_7]` (hence `18 D_min >= 8N - p - 5` for all `p >= 5`).
   - Upgrades unrestricted-overlap `L = 2` list decoding over `Q(zeta_p)` and split `F_q` (`q > 2^{k^2(p-1)/3}`) to **`30A <= 13p + 18k + 3`**, strictly beating `(2/3)k + (5/12)p` across all `4k > p + 6`.
3. **Fourth Centered Diagonal `c_4 != 0` (`2/5` Slope) & `p = 11` Census (`Lean25` Thm. 2):**
   - Proves `5g <= p + 8` (`10 D_min >= 4p - 8`, slope `2/5`) for all `p >= 11`, explicitly discharging `p = 13` pure cubic (`3g <= 13 => g <= 4 => 5g <= 20 < 21`; for `p >= 19` pure cubic has `c_4 = 0`).
   - Exhaustive `p = 11` census over all `1,701` orbits with `1 <= |A_j| <= 5` (including all `525` balanced `{4, 4, 3}` orbits) finds `0/1,701` reduced pairs with `d <= 4, r >= 2, c_2 = c_3 = 0`.
4. **Quantitative Finitary Capacity Rates (Engine 1) & Exact Step-4 Obstruction (`Lean25` Thm. 11):**
   - Finitary Popov-Jensen-Marton pipeline (weighted Jensen radius `R_2 = ceil(120 log(100/eta))`, Hoeffding tail `< exp(-R_2/98) < eta/100`) proves **`D_min(S_cub), D_min(S_sex) >= (1/2 - O((log log p)^{3/2} / sqrt(log p))) * p`** and **`O((log log log p)^{3/2} / sqrt(log log p))`** for `U^{2 R_1}`-uniform colorings (`||f - f_bar||_{U^s} <= C^s p^{-c/2^s}`), while isolating the exact Step-4 nilpotent-descent wall and proving finite-window LP lower bounds `N(3, 5/62) >= 16` and `R(eta) >= Omega(1/eta)`.
5. **Retained Foundations (`Lean1` to `Lean24`):**
   - Sharp `11/27` smooth-realizability obstruction on `S^1`, general-rank `H_chi` Galois splitting, `1,851`-prime true-CF certification (`p <= 35,000`), `299/300` primes `<= 2,003` past `4p/9`, Theorem U (`c = 0`), All-`m >= 12` VSC Beyond-Johnson cosets, `m = 2..26` Eulerian coprimality, proximity-gap collapse, and universal Ceva Order-4 MDS refutation.

## Independent Verification

```bash
# 1. Verify exact SHA-256 digests of all tracked files
shasum -a 256 -c SHA256SUMS.txt

# 2. Run all 19 zero-dependency Python exact verifiers and hostile auditors
for f in anc/verify_wave*.py anc/hostile_audit_*.py; do
  python3 -W error "$f"
done

# 3. Compile all 20 strict C99 certifiers
for f in anc/*.c; do
  clang -O3 -Wall -Wextra -Werror -std=c99 "$f" -lm -pthread -o "/tmp/$(basename "$f" .c)"
done

# 4. Compile and leanchecker-verify all 24 standalone zero-import Lean 4.37.1 modules + NonVacuityAudit_Lean25
for f in anc/Lean*.lean; do
  m=$(basename "$f" .lean)
  lean -R anc -o "/tmp/$m.olean" "$f" && LEAN_PATH=/tmp leanchecker "$m"
done
LEAN_PATH=/tmp lean anc/NonVacuityAudit_Lean25.lean
```

## License

- Code, Lean 4 formalizations, Python verifiers, and C99 certifiers (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/plain-rs-beyond-johnson-prime-subgroups.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
