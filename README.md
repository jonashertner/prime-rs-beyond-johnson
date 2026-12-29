# Beyond the Johnson Bound on Prime-Order Subgroups: Proximity-Gap Collapse, Cyclotomic-Eulerian Rigidity, and Sporadic Obstructions for Plain Reed-Solomon Codes

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `94B05`, `11R18`, `11M06`, `11T71`, `05A15`, `68V20`  

## Summary

Plain Reed-Solomon codes $\mathrm{RS}[\mathbb{F}_q, H_p, k]$ evaluated on multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ of prime order $p$ sit at the intersection of algebraic coding theory, zero-knowledge proximity testing (FRI, STIR, WHIR, BaseFold), and Chebotarev's theorem on the $p \times p$ discrete Fourier matrix. Because $H_p$ has no proper subgroups and every square minor of its Fourier matrix is nonzero in characteristic $0$, it is natural to ask whether plain Reed-Solomon codes on $H_p$ behave generically beyond the Johnson bound $\sqrt{k p}$ for both affine proximity gaps and higher-order MDS list decoding.

This paper proves that the truth splits sharply across three regimes:

1. **Proximity-Gap Collapse and Universal Order-4 MDS Refutation:**
   - Proximity gaps at any constant additive distance above capacity collapse over polynomial-size fields. An explicit Zero-Sum 3-Monomial line achieves $|S(u, v; k+2)| \ge \frac{1}{p}\binom{p}{k+2}$ on every prime subgroup $H_p$, matching the universal Steiner $(k+1)$-packing bound up to the exact factor $(p - k - 1)/p$ and saturating `2,347 / 2,347` (`100.000%`) of $\mathbb{F}_{2347}$ on $\mathrm{RS}[\mathbb{F}_{2347}, H_{23}, 6]$ at agreement $A = 8 < 11.75 = A_J$.
   - A one-line polynomial Ceva identity in $\mathbb{Z}[w]$ refutes Order-4 MDS ($L = 3$ list decoding) on every multiplicative subgroup $H_n$ ($n \ge 7$) and every geometric progression over every integral domain.
2. **Five Unconditional All-Primes Theorems for $L = 2$ (Order-3 MDS) on Prime $H_p$:**
   - **Chebotarev-Sylvester $z = 1$ Transfer Law** connecting Sylvester determinant valuations to prime-order cyclotomic arithmetic.
   - **Kummer Cyclotomic-Unit Rigidity** resolving all $(a_0, k'-1, k'-1)$ partitions and all excess $\mathrm{exc} \ge k' - 4$.
   - **Hermitian Self-Reciprocity, Unit-Circle Root Rigidity, and Explicit Uniform Transfer:** proves $|\sigma(c)| = 1$ in every Galois embedding for every $(a_0, m, m+1)$ syzygy, proves $q^2$-divisibility for every rectangular minor, and establishes the explicit uniform finite-field transfer threshold $Q_0(p, k) = 2^{k^2(p-1)/3}$.
   - **Dirichlet $L$-Value Cyclotomic-Root Exhaustion Theorem:** proves unconditionally via $L(1, \chi) \ne 0$ and $L(2, \psi) \ne 0$ that every root of unity dividing $M_H(x) = \gcd_j(V_{C_j} - V_{C_0})$ lies in $U(x) = x(x+1)^2(x^2+1)(x^2-x+1)(x^2+x+1)$ with exact bi-directional multiplicities, proving over all primes $p \in \mathbb{N}$ that `(31, 10)` ($\mathrm{exc} = +4$), `(41, 8)` ($\mathrm{exc} = +2$), and `(43, 7)` ($\mathrm{exc} = +1$) are the unique three positive-excess cyclotomic coset subgroups (global coset ceiling $\mathrm{exc} \le +4$).
   - **Eulerian Congruence Theorem:** proves $(V_{C_j}(x) - V_{C_0}(x)) / (\zeta_p - 1)^m \equiv -\frac{m}{m!}(c_j^m - c_0^m)\,x\,A_{m-1}(x) \pmod{(\zeta_p - 1)}$ in $\mathbb{F}_p[x]$, forcing $M_H(x) \mid x A_{m-1}(x) \pmod p$ unconditionally.
3. **Exhaustive Falsification, 11 Certified Beyond-Johnson Codes, and the Sharp Open Frontier:**
   - Exhaustive C99 verification across `1.705 billion` configurations finds zero non-coset instances of $\mathrm{exc} \ge +1$ and certifies **11 unconditional beyond-Johnson plain Reed-Solomon codes** on $H_{13}$ ($k = 5, 8$), $H_{17}$ ($k = 6, 9, 10, 12$), and $H_{19}$ ($k = 8, 9, 11, 12, 14$).
   - Proves via Blaschke-Cayley $S^1$ maps and $\mathbb{F}_p[u]$ subgroup polynomials that beating the Johnson bound asymptotically requires proving $\mathrm{exc} \le c k'$ with $c < 1/4$ using genuine prime-order $\mathbb{Q}(\zeta_p)$ arithmetic.

## Repository Contents

| Path | Description |
| - | - |
| `paper/main.pdf` | Camera-ready 26-page A4 manuscript (`3` TikZ figures, `7` tables, `0` compilation warnings) |
| `paper/main.tex` | Self-contained LaTeX source (`tectonic -X compile paper/main.tex`) |
| `anc/Lean1_CevaOrder4MDS.lean` | Standalone zero-import Lean 4.37.1 proof of the universal Ceva identity and Order-4 MDS refutation (`6` theorems, `[]` axioms) |
| `anc/Lean2_PrimeL2AlgebraicCore.lean` | Standalone zero-import Lean 4.37.1 proof of Chebotarev-Sylvester, Hermitian reciprocity, Hadamard transfer, Kummer rigidity, and $c = 1/4$ threshold (`10` theorems) |
| `anc/Lean3_SporadicClassification31_41_43.lean` | Standalone zero-import Lean 4.37.1 proof classifying `(31, 10)`, `(41, 8)`, `(43, 7)` over all $p, m \in \mathbb{N}$ (`4` theorems) |
| `anc/Lean4_ExactCyclotomicCertificates.lean` | Standalone zero-import Lean 4.37.1 kernel `rfl` cyclotomic and Eulerian certificates (`20` theorems, zero `native_decide`) |
| `anc/Lean5_ZeroSumSteinerAndGram.lean` | Standalone zero-import Lean 4.37.1 proof of the Zero-Sum 3-Monomial identity, Steiner ratio, and Johnson-scheme Gram trace (`4` theorems) |
| `anc/verify_wave137_exact.py` | Zero-dependency Python exact-arithmetic verifier (`0` violations) |
| `SHA256SUMS.txt` | Cryptographic SHA-256 digests of all manuscript and verification artifacts |

## Independent Verification

All five Lean modules are standalone, require **zero external imports** (no Mathlib), contain **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (`44` theorems total, verified with Lean `4.37.1` and `leanchecker`).

```bash
# 1. Verify exact SHA-256 digests
shasum -a 256 -c SHA256SUMS.txt

# 2. Run the zero-dependency Python exact verifier
python3 -W error anc/verify_wave137_exact.py

# 3. Compile and kernel-check all 5 standalone Lean 4.37.1 modules
for f in anc/Lean*.lean; do
  lean "$f"
done

# 4. Recompile the 26-page manuscript from source (optional)
tectonic -X compile paper/main.tex
```

## License

- Code and Lean 4 formalizations (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
