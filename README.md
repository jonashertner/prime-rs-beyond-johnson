# Beyond the Johnson Bound on Prime-Order Subgroups: Proximity-Gap Collapse, Cube-Root Fourier & Galois-Dilation Separation, Universal Stirling-Bernoulli Hankel Rigidity, and All-$m$ Eulerian Coprimality for Plain Reed-Solomon Codes (`v4.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `94B05`, `11R18`, `11M06`, `11T71`, `11B30`, `11B68`, `05A15`, `68V20`  

## Summary

Plain Reed-Solomon codes $\mathrm{RS}[\mathbb{F}_q, H_p, k]$ evaluated on multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ of prime order $p$ sit at the intersection of algebraic coding theory, zero-knowledge proximity testing (FRI, STIR, WHIR, BaseFold), additive combinatorics, Bernoulli-number arithmetic, and Chebotarev's theorem on the $p \times p$ discrete Fourier matrix. This independently hostile-audited `v4.0.0` monograph (59 pages A4, 4 TikZ figures, 9 tables, zero warnings) ships with **14 standalone zero-import Lean 4.37.1 modules totaling 168 machine-checked, non-vacuous theorems** (`61` empty axiom set `[]`, `0` imports, `0` `sorry`, `0` `native_decide`, `0` custom axioms, `14/14` external `leanchecker` PASS), **6 zero-dependency Python exact verifiers**, and **7 strict C99 certifiers**.

### Headline Results (`v4.0.0`)

1. **Cube-Root-of-Unity Fourier Dichotomy & Unconditional Prime-vs-Composite RS Separation Past $L = 2$ MDS (`Lean6`, `Lean7`, `Lean9`, `Lean11`, `Lean13`, `Lean14`):**
   - **Cube-Root-of-Unity Fourier Discrepancy Theorem:** Encoding all three colors simultaneously as $f(x) = \omega^{c(x)}$ yields a sharp $\sqrt{3}/2$ cut ($|\hat{f}(r)| \le \frac{\sqrt{3}}{2}(O_{\mathrm{tot}}((2r)S) + 4)$), Predecessor-Coloring Lemma, and unrestricted GCD-cancellation rescue (`Lean14`).
   - **Unconditional Breach Strictly Below `c = 3/4 = 0.75`:** Proves $\alpha \ge 1/(9 + \sqrt{3}) = 0.093179$ and **`c <= (7 + sqrt(3))/(10 + sqrt(3)) = 0.744290 < 3/4`** (`163/219` in `Lean14`) for every odd prime $p \ge 5$ and all arbitrary disjoint $A_0, A_1, A_2 \subset H_p$ at full density $N = p$.
   - **Pure-Polynomial Prime-vs-Composite Separation Across $\rho \in (0.25, 0.42369)$ (Exact Cutoff `0.423699`):** Over explicit $\mathbb{F}_q$ ($q \equiv 1 \pmod p$, $q > Q_0(p, k) = 2^{k^2(p-1)/3}$), beats composite $H_{3m}$ ($A = 2m = (2/3)n$ at $\rho = 1/3$) unconditionally at:
     - $\rho = 1/3$: **`163/250 p = 0.6520 p`** (`Lean14`),
     - $\rho = 2/5 = 0.40$: **`1393/2000 p = 0.6965 p < 0.7000 p`** (`Lean14`),
     - **NEW $\rho = 21/50 = 0.42$:** **`1419/2000 p = 0.7095 p < 0.7100 p`** (`Lean14`).
   - **3-Color Joint Zero-Fourier Galois Dilation LP (`Lean13`, ZERO Fourier, ZERO Pollard):** Proves `c <= 7/9 = 0.7778` (`W = 8`) and unconditional all-simplex breach **`127 Y >= 10 p`** (`c <= 107/137 = 0.7810`) for all $p \ge 5$ and all unbalanced partitions.
   - **Schur-Complement Pick-Loewner, General Unequal-Size Level Crossings, & Additive $\pi = 0$ Rank Lift (`Lean11`, `Lean14`):** Proves $D_{\min} = m + \mathrm{rank}(L_\phi)$, $X_{01} + X_{12} + X_{20} \le 2 Y$ for arbitrary $(a_0, a_1, a_2)$, and $D_{\min} \ge \min(a_0, a_1) + \mathrm{rank}_{\mathbb{F}_p}(L_{\mathrm{add}})$.

2. **Universal General-Index `e >= 3` Stirling-Bernoulli Hankel Matrix Over $\mathbb{Q}$, Skew-Symmetric Congruence, & All-Primes-in-$\mathbb{N}$ Classification for `m = 3..14` (`Lean13`, `Lean14`):**
   - Proves for **every** index $e \ge 3$, both even and odd $m \ge 3$, and any 3 distinct cosets $(C_0, C_1, C_2)$ that $\mathrm{rank}_{\mathbb{Q}(\zeta_p)}(L_\phi) \ge \mathrm{rank}_{\mathbb{F}_p}(H(G_m) \bmod p)$, where $\gamma_{m, k} = \frac{1}{k!} \sum_{1 \le d \le k, d \equiv m \pmod 2} \frac{B_{m+d}}{m+d} s(k, d) \in \mathbb{Q}$ is a **single fixed rational matrix over $\mathbb{Q}$** independent of $p$, $e$, and coset choice, satisfying exact skew-symmetry $H(G_m) U = S_m = -S_m^T$ for all even $m$ (explaining the $m \equiv 2 \pmod 4$ deficit 1 in 3 lines).
   - **Complete All-Primes-in-$\mathbb{N}$ Classification for All 12 Consecutive Orders `m = 3..14` (`12/12` zero-axiom `[]` adjugate certificates in `Lean14` + full Lucas primitive-root proof for `m = 14`'s 25-digit prime factor):** Proves `{H_31, H_41, H_43}` are the exact, complete list of coset exceptions across all $3 \le m \le 14$ and all infinitely many primes in $\mathbb{N}$ (with $m = 12, 13, 14$ unconditionally crossing the Johnson bound on all infinitely many primes $p \equiv 1 \pmod{12}, \pmod{26}, \pmod{14}$).
   - **Deterministic $O(m^2)$ C99 Certification:** Certifies all `2,416` subgroups $p \le 2,000$ (`2,411/2,416` full generic rank, exact 5 drops `(29,7), (31,10), (41,8), (43,7), (199,9)`) and all **`1,124` cubic primes `7 <= p <= 19,993`** (`1,123/1,124` exact full rank, all `171` irregular primes pass, **`H_31` unique up to `p = 20,000`**).

3. **Unconditional All-$m$ Two-Polynomial Eulerian Coprimality & Unbroken Contiguous Closure `m in {2..26}` (`Lean3`, `Lean4`, `Lean8`, `Lean10`, `Lean12`):**
   - Proves unconditionally for **every** $m \ge 2$ that $\gcd_{\mathbb{Q}[x]}(A_{m-1}(x), A_{2m-1}(x)) = 1$ via a 10-line Two-Regime Poisson-Duality + 2-Neighbor Leibniz + degree-3 Bernoulli proof (`Lean12`), paired with the All-$m$ Eulerian Tower Theorem $M_H(x)/x \mid \gcd_{s=1}^{e-1} A_{sm-1}(x)$ in $\mathbb{F}_p[x]$.
   - Closes ALL primes $p \in \mathbb{N}$ across the unbroken contiguous block **`m in {2, 3, ..., 26}`** (25 consecutive subgroup orders, including `1,694,432` new candidates certified for `m = 23, 25, 26`, `0` non-cyclotomic roots), plus all `4,250` pairs $p \le 3,000$ and all `711` cubic primes $p \le 12,000$.

4. **Proximity-Gap Collapse, Universal Ceva Order-4 MDS Refutation, Dirichlet $L$-Value Exhaustion, & 11 Certified Beyond-Johnson RS Codes (`Lean1`, `Lean2`, `Lean3`, `Lean5`):**
   - Tight-to-Steiner Zero-Sum 3-Monomial proximity-gap collapse (`2,347/2,347 = 100%` on $H_{23}, k = 6$), universal Ceva Order-4 MDS refutation over every integral domain (`Lean1`, `[]` axioms), Dirichlet $L$-value exhaustion uniquely classifying `(31, 10)` (`+4`), `(41, 8)` (`+2`), `(43, 7)` (`+1`), and 11 unconditional beyond-Johnson plain RS codes on $H_{13}, H_{17}, H_{19}$ backed by `1.705 billion` C99 checks.

## Independent Verification

All 14 Lean modules are standalone, require **zero external imports** (no Mathlib), contain **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (`168` non-vacuous theorems total, `61` empty axiom set `[]`, `14/14` verified with Lean `4.37.1` and external `leanchecker`).

```bash
# 1. Verify exact SHA-256 digests of all 29 artifacts
shasum -a 256 -c SHA256SUMS.txt

# 2. Run all 6 zero-dependency Python exact verifiers
for f in anc/verify_wave*.py; do
  python3 -W error "$f"
done

# 3. Compile all 7 strict C99 certifiers
for f in anc/*.c; do
  clang -O3 -Wall -Wextra -Werror -std=c99 "$f" -lm -pthread -o "/tmp/$(basename "$f" .c)"
done

# 4. Compile and kernel-check all 14 standalone zero-import Lean 4.37.1 modules
for f in anc/Lean*.lean; do
  lean "$f"
done
```

## License

- Code, Lean 4 formalizations, Python verifiers, and C99 certifiers (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
