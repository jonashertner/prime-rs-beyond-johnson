# Beyond the Johnson Bound on Prime-Order Subgroups: Proximity-Gap Collapse, Real-Circle Galois-Pollard & Fourier Odd-Gap Rigidity, Cyclotomic-Eulerian Towers, and Sporadic Obstructions for Plain Reed-Solomon Codes (`v3.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `94B05`, `11R18`, `11M06`, `11T71`, `11B30`, `05A15`, `68V20`  

## Summary

Plain Reed-Solomon codes $\mathrm{RS}[\mathbb{F}_q, H_p, k]$ evaluated on multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ of prime order $p$ sit at the intersection of algebraic coding theory, zero-knowledge proximity testing (FRI, STIR, WHIR, BaseFold), additive combinatorics, and Chebotarev's theorem on the $p \times p$ discrete Fourier matrix. This independently hostile-audited `v3.0.0` monograph (49 pages A4, 4 TikZ figures, 8 tables, zero warnings) combines real algebraic geometry on $S^1$, Galois dilations, Fourier odd-gap parity, Pollard's theorem in $\mathbb{Z}/p\mathbb{Z}$, Dirichlet $L$-values, Eulerian polynomial towers, and **10 standalone zero-import Lean 4.37.1 modules totaling 102 machine-checked, non-vacuous theorems** (`0` imports, `0` `sorry`, `0` `native_decide`, `0` custom axioms, `10/10` external `leanchecker` PASS).

### Headline Results (`v3.0.0`)

1. **Hermitian Odd-Gap Fourier Dichotomy & Unconditional Prime-vs-Composite RS Separation Beyond $L = 2$ MDS (`Lean6`, `Lean7`, `Lean9`):**
   - **Hermitian Odd-Gap Parity & Exact Half-Circle Fourier Lemma:** An 8-line IVT proof on $Q_0(e^{i\theta}) = \mathrm{Re}(F_1 \overline{F_2})$ proves $O_0(rS) + O_1(rS) + O_2(rS) \le 2(3D - N)$ across every Galois dilation $r \in \mathbb{F}_p^*$, paired with the exact Half-Circle Fourier-Discrepancy Lemma ($C_p = 1$ identically for all odd primes $p$): $|\hat{A}_j(r)| \le O_j((2r)S) + 1 + U$, the exact Zero-Sum Cubic Norm Identity ($K = 1/3$), and GCD-cancellation rescue (`Lean9.gcd_cancellation_rescue_fourier`).
   - **Unconditional Breach to `c = 3/4 = 0.75` (`2.18x` stronger than `v2.0.0`'s `c = 0.88`):** Proves `4*exc + 10 <= 3*k'` (`11*(3k' - 3 - p) >= p - 3`, $\alpha = 1/11$) for every odd prime $p$ and all disjoint $A_0, A_1, A_2 \subset H_p$ at full density $N = p$.
   - **Expanded Beyond-$L=2$-MDS Linear Separation of Prime vs. Composite RS Codes:** Over explicit $\mathbb{F}_q$ ($q \equiv 1 \pmod p$, $q > Q_0(p, k) = 2^{k^2(p-1)/3}$), proves unconditional $(2, A)$-list decoding for plain RS codes on every prime subgroup $H_p$ across all rates $\rho \in (0.25, 0.420)$ (CS-sharp; `(0.25, 0.4142)` pure-poly Lean-verified), strictly beating composite $H_{3m}$ ($A = 2m = (2/3)n = k + n/3 - 1$ at $\rho = 1/3$):
     - At $\rho = 1/3$: improves `v2.0.0`'s `p/95` by `+36%` to **`0.6522 p`** (`> p/69` CS-sharp; `327/500 p = 0.6540 p`, margin `> p/79` formalized in `Lean9`).
     - At $\rho = 2/5 = 0.40$ (where `v2.0.0` gave zero separation): **NEW** unconditional separation at **`349/500 p = 0.6980 p < 7/10 p = A_MDS`** formalized in `Lean9`.
   - **Pick-Loewner Off-Diagonal Rank & Sharp Four-Barrier Obstruction Map:** Shows exact $\mathbb{F}_q$ Pick-Loewner rank refutes $D = 90$ on $H_{199}$ (`rank = 98`, uncovering universal $m \equiv 2 \pmod 4$ deficit 1), and isolates the four structural barriers before the Johnson threshold $c < 1/4$: Blaschke-Cayley $S^1$, $\mathbb{F}_p[u]$ reduction, $H_{p^2}$ primality necessity ($y = x^p$), and the 3-gram/odd-gap randomness ceilings ($\alpha = 1/9$ / $c = 7/10$ for $B_{\mathrm{simple}}$ and $\alpha = 1/5$ / $c = 1/2$ for $O_0 + O_1 + O_2$, alongside $H_{199}$'s $z_{\mathrm{dp}} = 38$).

2. **All-$m$ Eulerian Tower, Unconditional Three-Polynomial Eulerian Coprimality, & All-Primes Closure of $M_H(x)$ for 22 Orders `m in {2..22} U {24}` (`Lean3`, `Lean4`, `Lean8`, `Lean10`):**
   - **Unconditional All-$m$ Eulerian Tower Theorem:** Proves purely algebraically in $\mathbb{Z}[\zeta_p]/(p) = \mathbb{F}_p[\pi]/(\pi^{p-1})$ that for every $m \ge 2$ and every prime $p \equiv 1 \pmod m$ ($e \ge 3$), $M_H(x)/x \mid G_{H,p}(x) := \gcd_{s=1}^{e-1} A_{sm-1}(x)$ in $\mathbb{F}_p[x]$, with universal reciprocality, $M_H(1) \ne 0 \pmod p$, and polynomial-time Degree-Sandwich certification.
   - **Unconditional Three-Polynomial Eulerian Coprimality (`Lean10`):** Via Mittag-Leffler partial fractions, Frobenius negative-real roots, Vieta $\alpha < m \log 2$, elementary binomial tail ($M \ge 4$), and double-angle contradiction, proves unconditionally for **every $m \ge 2$** that $\gcd_{\mathbb{Q}[x]}(A_{m-1}, A_{m^2-1}, A_{2m^2-1}) = 1$ (and $\gcd_{\mathbb{Q}[x]}(A_{m-1}, A_{2m-1}) = 1$ for $2 \le m \le 92$), giving a second independent analytic-algebraic proof that $M_H(x) = x$ for all but finitely many primes $p \equiv 1 \pmod m$.
   - **Expanded Unconditional Closure (`m in {2..22} U {24}` + `p <= 3,000` + Cubic `p <= 12,000`):** Exhaustive `__int128` Bareiss + exact $\mathbb{Z}[x]$ / $\mathbb{F}_p[x]$ certification closes ALL primes $p \in \mathbb{N}$ for all **22** subgroup orders $m \in \{2, \dots, 22\} \cup \{24\}$ (`0` non-cyclotomic roots, `0` unresolved across `137,011` new candidates in $m \in \{19..22, 24\}$), plus polynomial-time Eulerian Tower certification across **all `4,250` pairs ($p \le 3,000$, $m \le 998$)** and **all `711` cubic primes ($p \le 12,000$, $m \le 3,996$)** with `0` mismatches and 10 zero-axiom `[]` Lean 4.37.1 certificates in `Lean10`.

3. **Proximity-Gap Collapse, Universal Ceva Order-4 MDS Refutation, Dirichlet $L$-Value Exhaustion, & 11 Certified Beyond-Johnson RS Codes (`Lean1`, `Lean2`, `Lean3`, `Lean5`):**
   - Tight-to-Steiner Zero-Sum 3-Monomial proximity-gap collapse (`2,347/2,347 = 100%` saturation on $H_{23}, k = 6$), universal Ceva Order-4 MDS refutation over every integral domain (`Lean1`, `[]` axioms), Dirichlet $L$-value exhaustion uniquely classifying `(31, 10)` (`+4`), `(41, 8)` (`+2`), `(43, 7)` (`+1`) with global coset ceiling $\mathrm{exc} \le +4$, and 11 unconditional beyond-Johnson plain RS codes on $H_{13}, H_{17}, H_{19}$ backed by `1.705 billion` C99 checks.

## Repository Contents

| Path | Description |
| - | - |
| `paper/main.pdf` | Camera-ready 49-page A4 manuscript (`4` TikZ figures, `8` tables, `0` warnings) |
| `paper/main.tex` | Self-contained LaTeX source (`tectonic -X compile paper/main.tex`) |
| `anc/Lean1_CevaOrder4MDS.lean` | Universal Ceva identity and Order-4 MDS refutation (`6` thms, all `[]`) |
| `anc/Lean2_PrimeL2AlgebraicCore.lean` | Chebotarev-Sylvester, Hermitian reciprocity, Hadamard transfer, Kummer rigidity, $c = 1/4$ (`10` thms) |
| `anc/Lean3_SporadicClassification31_41_43.lean` | All-primes classification of `(31, 10)`, `(41, 8)`, `(43, 7)` (`4` thms) |
| `anc/Lean4_ExactCyclotomicCertificates.lean` | Kernel `rfl` char-0 cyclotomic and Eulerian certificates (`20` certs) |
| `anc/Lean5_ZeroSumSteinerAndGram.lean` | Zero-Sum 3-Monomial identity, Steiner ratio, Johnson-scheme Gram trace (`4` thms) |
| `anc/Lean6_PollardTheoremFp.lean` | First-principles Pollard's Theorem (1974) in $\mathbb{Z}/p\mathbb{Z}$, Galois double-counting, `c = 0.88` breach (`8` thms) |
| `anc/Lean7_RealCircleSurplusAndBacktracks.lean` | Real-circle surplus/backtrack bounds and $H_{199}$ topological ceiling (`11` thms/certs) |
| `anc/Lean8_MH_UnitIntegralityAndHalfCircle.lean` | Monic algebraic-unit integrality, `m = 2..6` closure, all-$m$ Half-Circle Rigidity (`12` thms/certs) |
| `anc/Lean9_FourierOddGapBreach.lean` | Half-circle Fourier Lemma ($C_p = 1$), cubic norm identity, GCD rescue, `c = 3/4` breach, `rho = 1/3` (`p/79`) and `rho = 2/5` separation (`11` thms) |
| `anc/Lean10_EulerianTowerAndReciprocality.lean` | Eulerian Tower, reciprocality, double-angle contradiction, and 10 zero-axiom `[]` `Q2` & Bezout certificates (`16` thms/certs) |
| `anc/verify_wave137_exact.py` | Zero-dependency Python verifier (`0` violations) |
| `anc/verify_wave140_exact.py` | Zero-dependency Python verifier for Pollard-Galois and `552/552` exact `Z[x]` GCD checks |
| `anc/verify_wave145_exact.py` | Zero-dependency Python verifier for Odd-Gap Fourier Dichotomy and Eulerian Coprimality |
| `anc/certify_target2_c99.c` | Strict C99 `__int128` Bareiss enumerator (`m = 7..16, 18`) |
| `anc/certify_m17_c99.c` | Strict C99 `__int128` Bareiss enumerator (`m = 17`) |
| `anc/certify_summit2_allprimes_m19_24_c99.c` | Strict C99 `__int128` all-primes certifier (`m in {19..22, 24}`, `137,011` candidates) |
| `anc/certify_summit2_eulerian_c99.c` | Strict C99 polynomial-time Eulerian Tower certifier (`p <= 3,000` & cubic `p <= 12,000`) |
| `SHA256SUMS.txt` | Cryptographic SHA-256 digests of all 19 manuscript and verification artifacts |

## Independent Verification

All 10 Lean modules are standalone, require **zero external imports** (no Mathlib), contain **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (`102` non-vacuous theorems total, `10/10` verified with Lean `4.37.1` and external `leanchecker`).

```bash
# 1. Verify exact SHA-256 digests
shasum -a 256 -c SHA256SUMS.txt

# 2. Run all 3 zero-dependency Python exact verifiers
for f in anc/verify_wave*.py; do
  python3 -W error "$f"
done

# 3. Compile and run all 4 strict C99 certifiers
for f in anc/certify_*.c; do
  clang -O3 -Wall -Wextra -Werror -std=c99 "$f" -lm -o "/tmp/$(basename "$f" .c)"
done

# 4. Compile and kernel-check all 10 standalone zero-import Lean 4.37.1 modules
for f in anc/Lean*.lean; do
  lean "$f"
done
```

## License

- Code, Lean 4 formalizations, Python verifiers, and C99 certifiers (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
