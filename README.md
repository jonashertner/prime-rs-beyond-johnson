# Beyond the Johnson Bound on Prime-Order Subgroups: Proximity-Gap Collapse, Real-Circle Galois-Pollard Rigidity, Cyclotomic-Eulerian Structure, and Sporadic Obstructions for Plain Reed-Solomon Codes (`v2.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `94B05`, `11R18`, `11M06`, `11T71`, `11B30`, `05A15`, `68V20`  

## Summary

Plain Reed-Solomon codes $\mathrm{RS}[\mathbb{F}_q, H_p, k]$ evaluated on multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ of prime order $p$ sit at the intersection of algebraic coding theory, zero-knowledge proximity testing (FRI, STIR, WHIR, BaseFold), additive combinatorics, and Chebotarev's theorem on the $p \times p$ discrete Fourier matrix. This `v2.0.0` monograph (39 pages A4, 4 TikZ figures, 8 tables, independently hostile-audited) combines real algebraic geometry on $S^1$, Galois dilations, Pollard's theorem in $\mathbb{Z}/p\mathbb{Z}$, Dirichlet $L$-values, Eulerian polynomials, and 8 standalone zero-import Lean 4.37.1 modules (**75 machine-checked, non-vacuous theorems**, zero `sorry`, zero `native_decide`, zero custom axioms, `8/8` external `leanchecker` verified).

### Headline Results

1. **First Unconditional Linear Separation of Prime vs. Composite Plain RS Codes Beyond the $L = 2$ Combinatorial MDS Limit (`Lean6`, `Lean7`):**
   - By Hermitian self-reciprocity, every characteristic-0 $L = 2$ Sylvester syzygy kernel over $\mathbb{Q}(\zeta_p)$ yields a real-valued rational map $R : S^1 \to \mathbb{RP}^1$ of degree $D \le k' - 1$ whose every Galois conjugate $R_r = \sigma_r(R)$ ($r \in \mathbb{F}_p^*$) simultaneously maps $r A_0 \to 0$, $r A_1 \to \infty$, and $r A_2 \to 1$ (with exact GCD cancellation tightening the contradiction when common factors vanish on $A_j$).
   - Pairing real-circle surplus and backtrack bounds ($B_{\mathrm{simple}}(c) \le 2 Z$) with a zero-import formalization of **Pollard's Theorem (1974)** in $\mathbb{Z}/p\mathbb{Z}$ and exact Galois double-counting proves unconditionally for every odd prime $p$ and all disjoint $A_0, A_1, A_2 \subset H_p$:
     $$(4 N - 3 p)_+^2 \le 24(p - 1)(3 k' - 3 - N) + 9,$$
     breaking Kummer's `c = 1` ceiling unconditionally down to **`25 exc + 50 <= 22 k'`** (`c = 22/25 = 0.88 < 1`) at $N = p$.
   - Over explicit finite fields $\mathbb{F}_q$ ($q \equiv 1 \pmod p$, $q > Q_0(p, k) = 2^{k^2(p-1)/3}$), this proves unconditional $(2, A)$-list decoding for plain RS codes on **every prime subgroup $H_p$** across all rates $\rho \in (1/4, (4 - \sqrt{3})/6) \approx (0.25, 0.3780)$ at $A/p = 1/3 + \sqrt{8\rho - 1}/4 + O(1/p)$, strictly beating the composite $H_{3m}$ combinatorial $L = 2$ MDS limit $A = 2m = (2/3)n = k + n/3 - 1$ by an explicit linear margin **$> p / 95$** at $\rho = 1/3$ (formalized for all $p \ge 500$, $285 A \ge 187 p$).
   - **Sharp Three-Barrier Obstruction Map:** Certifies via $H_{199}$ cubic cosets ($z_{\mathrm{dp}}(r S) = 38$, $\alpha = 0.1919 < 1/3$ identically across all $198$ dilations, `rfl`-proved with `[]` axioms in `Lean7`) that purely topological circle-order arguments cannot cross the Johnson threshold $c < 1/4$ ($\alpha > 1/3$), complementing the Blaschke-Cayley $S^1$ and $\mathbb{F}_p[u]$ local barriers.

2. **Proximity-Gap Collapse and Universal Order-4 MDS Refutation (`Lean1`, `Lean5`):**
   - An explicit Zero-Sum 3-Monomial line matches the universal Steiner $(k+1)$-packing bound up to $(p - k - 1)/p$ and saturates `2,347 / 2,347` (`100.000%`) of $\mathbb{F}_{2347}$ on $\mathrm{RS}[\mathbb{F}_{2347}, H_{23}, 6]$ at $A = 8 < 11.75 = A_J$.
   - A one-line polynomial Ceva identity in $\mathbb{Z}[w]$ (`Lean1`, empty axiom set `[]`) refutes Order-4 MDS ($L = 3$) on every multiplicative subgroup $H_n$ ($n \ge 7$) and every geometric progression over every integral domain.

3. **Cyclotomic-Eulerian Rigidity, Algebraic-Unit Integrality, All-$m$ Half-Circle Rigidity, and Complete All-Primes Closure of $M_H(x)$ for Every $m \in \{2, \dots, 18\}$ (`Lean2`, `Lean3`, `Lean4`, `Lean8`):**
   - **Dirichlet $L$-Value Cyclotomic-Root Exhaustion:** Proves unconditionally for all primes $p > 3$ and $e \ge 3$ that every root of unity dividing $M_H(x) = \gcd_j(V_{C_j} - V_{C_0})$ lies in $U(x) = x(x+1)^2(x^2+1)(x^2-x+1)(x^2+x+1)$ with exact multiplicities, uniquely classifying `(31, 10)` ($\mathrm{exc} = +4$), `(41, 8)` ($\mathrm{exc} = +2$), and `(43, 7)` ($\mathrm{exc} = +1$) over all primes $p \in \mathbb{N}$ (global coset ceiling $\mathrm{exc} \le +4$).
   - **Eulerian Congruence:** Proves $(V_{C_j}(x) - V_{C_0}(x)) / (\zeta_p - 1)^m \equiv -\frac{m}{m!}(c_j^m - c_0^m)\,x\,A_{m-1}(x) \pmod{(\zeta_p - 1)}$, forcing $M_H(x) \mid x A_{m-1}(x) \pmod p$ unconditionally.
   - **Monic Algebraic-Unit Integrality & All-$m$ Half-Circle Rigidity (`Lean8`):** Proves $M_H(x) \in \mathbb{Z}[x]$ is monic with constant term of $M_H(x)/x$ equal to $\pm 1$ (eliminating all non-cyclotomic unit-circle roots via Kronecker's theorem), proves $M_H(x) = x$ identically for every $m \ge 2$ and every prime $p \equiv 1 \pmod m$ above an explicit Half-Circle Rigidity threshold $B(m)$, and closes Open Problem 1 completely for every subgroup order $m \in \{2, \dots, 18\}$ across all primes $p \in \mathbb{N}$ (`0` non-cyclotomic roots, exactly `24` nontrivial $M_H \ne x$ pairs in all of $\mathbb{N}$, all dividing $U(x)$).
   - **11 Certified Beyond-Johnson Plain RS Codes:** Backed by `1.705 billion` exhaustive C99 checks (`0` non-coset instances of $\mathrm{exc} \ge +1$), certifies 11 unconditional beyond-Johnson plain RS codes on $H_{13}, H_{17}, H_{19}$.

## Repository Contents

| Path | Description |
| - | - |
| `paper/main.pdf` | Camera-ready 39-page A4 manuscript (`4` TikZ figures, `8` tables, `0` compilation warnings) |
| `paper/main.tex` | Self-contained LaTeX source (`tectonic -X compile paper/main.tex`) |
| `anc/Lean1_CevaOrder4MDS.lean` | Universal Ceva identity and Order-4 MDS refutation (`6` theorems, `[]` axioms) |
| `anc/Lean2_PrimeL2AlgebraicCore.lean` | Chebotarev-Sylvester, Hermitian reciprocity, Hadamard transfer, Kummer rigidity, $c = 1/4$ threshold (`10` theorems) |
| `anc/Lean3_SporadicClassification31_41_43.lean` | All-primes classification of `(31, 10)`, `(41, 8)`, `(43, 7)` (`4` theorems) |
| `anc/Lean4_ExactCyclotomicCertificates.lean` | Kernel `rfl` char-0 cyclotomic and Eulerian certificates (`20` theorems) |
| `anc/Lean5_ZeroSumSteinerAndGram.lean` | Zero-Sum 3-Monomial identity, Steiner ratio, Johnson-scheme Gram trace (`4` theorems) |
| `anc/Lean6_PollardTheoremFp.lean` | First-principles Pollard's Theorem (1974) in $\mathbb{Z}/p\mathbb{Z}$, Galois double-counting, `c = 0.88` breach, and prime-vs-composite separation (`8` theorems) |
| `anc/Lean7_RealCircleSurplusAndBacktracks.lean` | Real-circle surplus and backtrack bounds (`B <= 2Z`, `B <= Z + Q`, IVT) and $H_{199}$ topological ceiling (`11` theorems/certs) |
| `anc/Lean8_MH_UnitIntegralityAndHalfCircle.lean` | Monic algebraic-unit integrality, `m = 2..6` algebraic closure, and all-$m$ Half-Circle Rigidity (`12` theorems/certs) |
| `anc/verify_wave137_exact.py` | Zero-dependency Python exact verifier for Eulerian congruence, Hermitian reciprocity, and 11 beyond-Johnson codes |
| `anc/verify_wave140_exact.py` | Zero-dependency Python exact verifier for Pollard-Galois bounds and all `552/552` exact $\mathbb{Z}[x]$ GCD checks (`m = 2..18`) |
| `anc/certify_target2_c99.c` | Strict C99 `__int128` Bareiss norm enumerator for `m = 7..16, 18` (`0` warnings) |
| `anc/certify_m17_c99.c` | Strict C99 `__int128` Bareiss norm enumerator for `m = 17` (`0` warnings) |
| `SHA256SUMS.txt` | Cryptographic SHA-256 digests of all 14 manuscript and verification artifacts |

## Independent Verification

All 8 Lean modules are standalone, require **zero external imports** (no Mathlib), contain **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (`75` non-vacuous theorems total, verified with Lean `4.37.1` and external `leanchecker`).

```bash
# 1. Verify exact SHA-256 digests
shasum -a 256 -c SHA256SUMS.txt

# 2. Run both zero-dependency Python exact verifiers
python3 -W error anc/verify_wave137_exact.py
python3 -W error anc/verify_wave140_exact.py

# 3. Compile and run both strict C99 __int128 Bareiss certifiers
clang -O3 -Wall -Wextra -Werror -std=c99 anc/certify_target2_c99.c -lm -o /tmp/certify_target2
clang -O3 -Wall -Wextra -Werror -std=c99 anc/certify_m17_c99.c -lm -o /tmp/certify_m17
/tmp/certify_target2 && /tmp/certify_m17

# 4. Compile and kernel-check all 8 standalone zero-import Lean 4.37.1 modules
for f in anc/Lean*.lean; do
  lean "$f"
done

# 5. Recompile the 39-page manuscript from source (optional)
tectonic -X compile paper/main.tex
```

## License

- Code, Lean 4 formalizations, Python verifiers, and C99 certifiers (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
