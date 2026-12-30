# Beyond the Johnson Bound on Prime-Order Subgroups: Universal 35/88 Rigidity, Asymmetric Jet Contact, Capacity, and Hankel Structure for Plain Reed-Solomon Codes (`v10.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))
**Date:** 30 December 2026
**MSC 2020:** `94B05`, `11R18`, `11B30`, `11B68`, `11M06`, `11T71`, `05A15`, `68V20`

## Summary

Plain Reed-Solomon codes `RS[F_q, H_p, k]` evaluated on multiplicative subgroups `H_p subset F_q^*` of prime order `p` sit at the intersection of algebraic coding theory, zero-knowledge proximity testing (FRI, STIR, WHIR, BaseFold), additive combinatorics, Bernoulli-number arithmetic, and Chebotarev's theorem on the `p x p` discrete Fourier matrix. This independently audited `v10.0.0` monograph (**106 pages A4**, pure classic black ink, 10 monochrome TikZ figures, 18 tables, 27 references, zero warnings, zero overfull/underfull hboxes) ships with:

- **25 standalone zero-import Lean 4.37.1 modules** totaling **357 machine-checked, non-vacuous theorems and finite kernel certificates** (`126` genuinely empty-axiom `[]`, `1` `[propext]`, `230` standard Lean core; `0` imports, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` custom axioms, `25/25` external `leanchecker` PASS), plus `anc/NonVacuityAudit_Lean25.lean` and `anc/NonVacuityAudit_Lean26.lean`;
- **20 zero-dependency Python exact verifiers and hostile auditors** (`python3 -W error`, `0` violations) plus **3 exact JSON certificate files** (`anc/asym_6_10_4_w18.json`, `anc/asym_6_10_4_w20.json`, `anc/asym_6_10_4_exceptional_closures.json`) and **1 CSV small-prime table** (`anc/small_prime_bounds_5_to_4999.csv`);
- **21 strict C99 certifiers** (`clang -O3 -Wall -Wextra -Werror -std=c99 -lm -pthread`, `21/21` zero warnings).

### Headline Results (`v10.0.0`)

1. **Universal All-Primes `35/88` Rigidity & High-Density Partial Bands (`Lean26` Thms. 1 to 9, Certs. 9 to 14):**
   - Proves **`88 D_min(Q(zeta_p); A_0, A_1, A_2) >= 35p - 106`** (`D_min/p >= 35/88 = 0.397727`, universal excess slope `c <= 18/35 = 0.514286`, cutting `68.2%` of the remaining gap from `11/28` to `2/5`) for **every prime `p >= 5` with zero exceptions**, extending to **`88 D_min >= 35p - 40U - 106`** on `0 <= 11U <= p` (`0 <= u <= 1/11`) and **`88 D_min >= 35p - 39U - 106`** on `0 <= 16U <= p` (`0 <= u <= 1/16`).
   - Built from asymmetric `(6, 10, 4)` jet contact forms (`2g <= 4H + r + 10` for all `p > 5,000`, `1 <= r <= p - 2`) with exact `Z[r]` witness forms at `w = 18` (`122` entries) and `w = 20` (`191` entries) plus zero-factoring composite-ring `(9, 15, 6, w = 28)` closures modulo `rem_{B_0}` and `rem_{B_1}`; all 27 non-exceptional branches (`Case 2B[F_N3]` algebraically infeasible); all `667` small primes `5 <= p <= 4,999` kernel-checked strictly `[]` (`Lean26` Cert. 12); `L = 7` sextic (`279,936`-pt coset-averaged DFT: `p >= 3,250,810` UR / `p >= 6,497,402` TB) and `L = 8` cubic (`6,561`-pt DFT: `p >= 381,925` UR / `p >= 792,101` TB) Weil bounds; and strict C99 certification of all **`222,256` distinct sextic primes `p = 6m + 1 <= 6,500,000`** (`0` failures, closing past **Textbook Weil** as well as Unramified Weil) and all **`31,918` cubic primes `p = 6m + 1 <= 800,000`** (`0` failures) in `anc/certify_cubic_sextic_6500000_c99.c`.
2. **Zero-Exception Arbitrary-Density Bounds & Joint Unrestricted-Overlap `L = 2` RS Upgrade (`Lean26` Thms. 1 & 8, Cert. 12 `[]`):**
   - Proves **`48 D_min >= 22N - 3p - 57`** and **`96 D_min >= 40N - 3p - 51`** (`-33` for `p > 5,000`, with pure-cubic trigger verified for all `p >= 70`) for **every prime `p >= 5` and every `0 <= N <= p` with zero exceptions** (eliminating even the prior `(p = 7, N = 6, D = 2)` exception of `18 D_min >= 8N - p - 3`).
   - Upgrades unrestricted-overlap `L = 2` list decoding over `Q(zeta_p)` and split `F_q` (`q > 2^{k^2(p-1)/3}`) to **`26A <= 16k + 11p + 19`** (reaching `A/p <= 19/26 = 0.730769` at `k = p/2`, beating `30A` on `k/p < 2/3` and beating `56A` on `k/p < 17/32 = 0.53125`) paired with **`56A <= 32k + 25p + 17`** (beating `30A` on `11/24 < k/p < 1`), whose joint minimum strictly beats `30A <= 13p + 18k + 3` everywhere on `1/4 < k/p < 1` with zero exceptions for `p >= 5`.
3. **Structural Walls Separating `35/88` from `2/5` and `11/27` (`Lean26` Thm. 5 & Python Suite 5):**
   - Proves the exact 3-term `N * W_6_tilde` polynomial ring identity over `Z` (`sigma_3 = 0` caps at `43/108 = 0.398148 < 2/5`), isolates the sharp small-degree `3a + b >= 7c` wall (`> 300` C99 configs up to `a = 15`), and proves via exact integer DP that `(P) + (S)` pigeonhole crosses `2/5` at `m = 80` (`a = 148, b = 264, c = 105, w = 2,662 => D/p = 456/1133 = 0.402471 > 2/5`) and `11/27` at `m = 150`.
4. **Retained Foundations (`Lean1` to `Lean25`):**
   - Quantitative finitary Popov-Jensen-Marton capacity rates `1/2 - O((log log p)^{3/2}/sqrt(log p))` on `S_cub`, `S_sex` and `O((log log log p)^{3/2}/sqrt(log log p))` for `U^s`-uniform colorings (isolating the Step-4 wall); fourth-diagonal `c_4 != 0` (`5g <= p + 8`, all `p >= 11`); `28 D_min >= 11p - 4` and `18 D_min >= 8N - p - 3`; sharp `11/27` smooth-realizability obstruction on `S^1`; general-rank `H_chi` Galois splitting; `1,851`-prime true-CF certification (`p <= 35,000`); `299/300` primes `<= 2,003` past `4p/9`; Theorem U (`c = 0`); All-`m >= 12` VSC Beyond-Johnson cosets; `m = 2..26` Eulerian coprimality; proximity-gap collapse; and universal Ceva Order-4 MDS refutation.

## Independent Verification

```bash
# 1. Verify exact SHA-256 digests of all tracked files
shasum -a 256 -c SHA256SUMS.txt

# 2. Run all 20 zero-dependency Python exact verifiers and hostile auditors
for f in anc/verify_*_exact.py anc/hostile_audit_*.py; do
  python3 -W error "$f"
done

# 3. Compile all 21 strict C99 certifiers
for f in anc/*.c; do
  clang -O3 -Wall -Wextra -Werror -std=c99 "$f" -lm -pthread -o "/tmp/$(basename "$f" .c)"
done

# 4. Compile and leanchecker-verify all 25 standalone zero-import Lean 4.37.1 modules + audits
for f in anc/Lean*.lean; do
  m=$(basename "$f" .lean)
  lean -R anc -o "/tmp/$m.olean" "$f" && LEAN_PATH=/tmp leanchecker "$m"
done
LEAN_PATH=/tmp lean anc/NonVacuityAudit_Lean25.lean
LEAN_PATH=/tmp lean anc/NonVacuityAudit_Lean26.lean
```

## License

- Code, Lean 4 formalizations, Python verifiers, JSON/CSV certificates, and C99 certifiers (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/plain-rs-beyond-johnson-prime-subgroups.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
