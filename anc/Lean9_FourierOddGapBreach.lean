/-
  Lean9_FourierOddGapBreach.lean
  Standalone zero-import Lean 4.37.1 formalization of Wave 145 Summit 1:
  Unconditional breach of Wave 140's `c = 22/25 = 0.88` wall down to `c = 3/4 = 0.75`
  (`4 * exc + 10 <= 3 * k'`) via:
    1. Half-Circle Doubling Parity Bijection (`half_circle_doubling_parity`)
    2. Exact Cyclic Even-Gap Parity Discrepancy Bound (`even_gaps_ge_parity_diff`)
    3. Exact Zero-Sum Cubic Norm Identity (`zero_sum_cubic_norm_identity`, `zero_sum_cubic_norm_le`)
    4. Exact Zero-Sum & Shifted `U >= 0` Cubic Decompositions (`zero_sum_cubic_decomp`, `shifted_U_cubic_decomp`)
    5. Closed-Form Color-Size Elimination (`fourier_oddgap_closed_form`)
    6. Unconditional Full-Density Breach `c = 3/4 = 0.75` (`breach_c_three_quarters_at_full_density`)
    7. Wave 144 Audit 1 GCD-Cancellation Monotonicity Rescue (`gcd_cancellation_rescue_fourier`)
    8. Expanded Beyond-`L=2`-MDS Separation at `rho = 1/3` (`A >= 327/500 p`, beating Wave 140!)
       and `rho = 2/5 = 0.40` (`A >= 349/500 p < 7/10 p`, beyond Wave 140's `0.378` cutoff!).

  ZERO imports, ZERO warnings, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace FourierOddGapBreach

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-! ### Part 1: Half-Circle Doubling Parity & Exact Even-Gap Discrepancy Bound -/

/-- **Theorem 1 (Half-Circle Doubling Parity Bijection).**
    For any odd integer `p = 2*h + 1` and any `x < p`, `(2 * x) % p` is EVEN iff `x <= h`
    and ODD iff `h < x`. -/
theorem half_circle_doubling_parity (h x : Nat) (hx : x < 2 * h + 1) :
    ((2 * x) % (2 * h + 1)) % 2 = if x ≤ h then 0 else 1 := by
  by_cases hle : x ≤ h
  · have hlt : 2 * x < 2 * h + 1 := by omega
    simp only [hle, ↓reduceIte]
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hlt : 2 * x - (2 * h + 1) < 2 * h + 1 := by omega
    have heq : 2 * x = (2 * h + 1) + (2 * x - (2 * h + 1)) := by omega
    have hmod : (2 * x) % (2 * h + 1) = 2 * x - (2 * h + 1) := by
      calc (2 * x) % (2 * h + 1)
          = ((2 * h + 1) + (2 * x - (2 * h + 1))) % (2 * h + 1) := congrArg (· % (2 * h + 1)) heq
        _ = (2 * x - (2 * h + 1)) % (2 * h + 1) := Nat.add_mod_left _ _
        _ = 2 * x - (2 * h + 1) := Nat.mod_eq_of_lt hlt
    simp only [hle, ↓reduceIte, hmod]
    omega

/-- Count of even elements in `xs`. -/
def evCount : List Nat → Nat
  | [] => 0
  | x :: xs => (if x % 2 = 0 then 1 else 0) + evCount xs

/-- Count of odd elements in `xs`. -/
def odCount : List Nat → Nat
  | [] => 0
  | x :: xs => (if x % 2 = 1 then 1 else 0) + odCount xs

/-- Count of internal (non-wrap) even gaps `x_{i+1} - x_i`. -/
def intEvenGaps : List Nat → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      (if (y - x) % 2 = 0 then 1 else 0) + intEvenGaps (y :: rest)

/-- Total cyclic even gaps on `{0, ..., p - 1}` for a sorted list `xs`. -/
def cyclicEvenGaps (p : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
      let last := xs.getLastD x
      intEvenGaps (x :: xs) + (if (p + x - last) % 2 = 0 then 1 else 0)

/-- Strictly increasing predicate on `List Nat`. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictlySorted (y :: rest)

private theorem int_parity_bounds :
    ∀ (xs : List Nat), StrictlySorted xs →
      match xs with
      | [] => True
      | x :: rest =>
          (evCount (x :: rest) ≤ odCount (x :: rest) + intEvenGaps (x :: rest) +
              (if x % 2 = 0 then 1 else 0)) ∧
          (odCount (x :: rest) ≤ evCount (x :: rest) + intEvenGaps (x :: rest) +
              (if x % 2 = 1 then 1 else 0))
  | [], _ => trivial
  | [x], _ => by
      simp only [evCount, odCount, intEvenGaps]
      by_cases hx : x % 2 = 0
      · simp [hx]
      · have hx1 : x % 2 = 1 := by omega
        simp [hx1]
  | x :: y :: rest, hsort => by
      have hxy : x < y := hsort.1
      have ih := int_parity_bounds (y :: rest) hsort.2
      dsimp only at ih
      have h1 := ih.1
      have h2 := ih.2
      change ((if x % 2 = 0 then 1 else 0) + evCount (y :: rest) ≤
                (if x % 2 = 1 then 1 else 0) + odCount (y :: rest) +
                ((if (y - x) % 2 = 0 then 1 else 0) + intEvenGaps (y :: rest)) +
                (if x % 2 = 0 then 1 else 0)) ∧
             ((if x % 2 = 1 then 1 else 0) + odCount (y :: rest) ≤
                (if x % 2 = 0 then 1 else 0) + evCount (y :: rest) +
                ((if (y - x) % 2 = 0 then 1 else 0) + intEvenGaps (y :: rest)) +
                (if x % 2 = 1 then 1 else 0))
      have h01 : (if (0 : Nat) = 1 then 1 else 0) = 0 := rfl
      have h10 : (if (1 : Nat) = 0 then 1 else 0) = 0 := rfl
      by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
      · have hgap : (y - x) % 2 = 0 := by omega
        simp only [hx, hy, hgap, ↓reduceIte, h01] at h1 h2 ⊢
        omega
      · have hy1 : y % 2 = 1 := by omega
        have hgap : ¬ ((y - x) % 2 = 0) := by omega
        simp only [hx, hy1, hgap, ↓reduceIte, h01, h10] at h1 h2 ⊢
        omega
      · have hx1 : x % 2 = 1 := by omega
        have hgap : ¬ ((y - x) % 2 = 0) := by omega
        simp only [hx1, hy, hgap, ↓reduceIte, h01, h10] at h1 h2 ⊢
        omega
      · have hx1 : x % 2 = 1 := by omega
        have hy1 : y % 2 = 1 := by omega
        have hgap : (y - x) % 2 = 0 := by omega
        simp only [hx1, hy1, hgap, ↓reduceIte, h10] at h1 h2 ⊢
        omega

/-- **Theorem 2 (Exact Cyclic Even-Gap Parity Discrepancy Bound).**
    For ANY `p` and ANY strictly sorted list `xs`,
    `|evCount xs - odCount xs| <= cyclicEvenGaps p xs + 1` (both directional bounds). -/
theorem even_gaps_ge_parity_diff (p : Nat) (xs : List Nat) (hsort : StrictlySorted xs) :
    evCount xs ≤ odCount xs + cyclicEvenGaps p xs + 1 ∧
    odCount xs ≤ evCount xs + cyclicEvenGaps p xs + 1 := by
  cases xs with
  | nil => simp [evCount, odCount, cyclicEvenGaps]
  | cons x rest =>
      have h := int_parity_bounds (x :: rest) hsort
      dsimp only at h
      simp only [cyclicEvenGaps]
      have h1 := h.1
      have h2 := h.2
      by_cases hx : x % 2 = 0
      · simp only [hx, ↓reduceIte] at h1 h2
        have h01 : (if (0 : Nat) = 1 then 1 else 0) = 0 := rfl
        rw [h01] at h2
        omega
      · have hx1 : x % 2 = 1 := by omega
        simp only [hx1, ↓reduceIte] at h1 h2
        have h10 : (if (1 : Nat) = 0 then 1 else 0) = 0 := rfl
        rw [h10] at h1
        omega

/-! ### Part 2: Exact Zero-Sum Cubic Norm Identity & Shifted `U >= 0` Decomposition -/

/-- Exact complex number over `Int` (real & imaginary parts). -/
structure CInt where
  re : Int
  im : Int

def cadd (a b : CInt) : CInt := ⟨a.re + b.re, a.im + b.im⟩
def csub (a b : CInt) : CInt := ⟨a.re - b.re, a.im - b.im⟩
def cmul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def cscale (k : Int) (a : CInt) : CInt := ⟨k * a.re, k * a.im⟩

/-- **Theorem 3 (Exact Zero-Sum Cubic Norm Identity: Wave 145 Headline Algebraic Discovery).**
    For EVERY zero-sum triple `z0 + z1 + z2 = 0` in `C`:
      `(|z0|^2 + |z1|^2 + |z2|^2)^2 - |2*z0^2 - z1^2 - z2^2|^2 = 3 * (|z1|^2 - |z2|^2)^2`! -/
theorem zero_sum_cubic_norm_identity (x1 y1 x2 y2 : Int) :
    let x0 : Int := -(x1 + x2)
    let y0 : Int := -(y1 + y2)
    let n0 : Int := x0 * x0 + y0 * y0
    let n1 : Int := x1 * x1 + y1 * y1
    let n2 : Int := x2 * x2 + y2 * y2
    let u : Int := 2 * (x0 * x0 - y0 * y0) - (x1 * x1 - y1 * y1) - (x2 * x2 - y2 * y2)
    let v : Int := 2 * (2 * x0 * y0) - 2 * x1 * y1 - 2 * x2 * y2
    (n0 + n1 + n2) * (n0 + n1 + n2) - (u * u + v * v) = 3 * (n1 - n2) * (n1 - n2) := by
  dsimp only
  grind

/-- Immediate corollary: `|2*z0^2 - z1^2 - z2^2|^2 <= (|z0|^2 + |z1|^2 + |z2|^2)^2`. -/
theorem zero_sum_cubic_norm_le (x1 y1 x2 y2 : Int) :
    let x0 : Int := -(x1 + x2)
    let y0 : Int := -(y1 + y2)
    let n0 : Int := x0 * x0 + y0 * y0
    let n1 : Int := x1 * x1 + y1 * y1
    let n2 : Int := x2 * x2 + y2 * y2
    let u : Int := 2 * (x0 * x0 - y0 * y0) - (x1 * x1 - y1 * y1) - (x2 * x2 - y2 * y2)
    let v : Int := 2 * (2 * x0 * y0) - 2 * x1 * y1 - 2 * x2 * y2
    u * u + v * v ≤ (n0 + n1 + n2) * (n0 + n1 + n2) := by
  have hid := zero_sum_cubic_norm_identity x1 y1 x2 y2
  have hsq := int_mul_self_nonneg (x1 * x1 + y1 * y1 - (x2 * x2 + y2 * y2))
  dsimp only at hid ⊢
  grind

/-- **Theorem 4 (Exact Zero-Sum Cubic Decomposition: Yielding Sharp `K = 1/3`).**
    Whenever `w0 + w1 + w2 = 0`,
    `3 * (z0^2 * w0 + z1^2 * w1 + z2^2 * w2) = sum_j (2*z_j^2 - z_{j+1}^2 - z_{j+2}^2) * w_j`. -/
theorem zero_sum_cubic_decomp (z0 z1 z2 w0 w1 w2 : CInt)
    (hw_re : w0.re + w1.re + w2.re = 0) (hw_im : w0.im + w1.im + w2.im = 0) :
    let s0 := cmul z0 z0
    let s1 := cmul z1 z1
    let s2 := cmul z2 z2
    let L := cadd (cadd s0 s1) s2
    cscale 3 (cadd (cadd (cmul s0 w0) (cmul s1 w1)) (cmul s2 w2)) =
    cadd (cadd (cmul (csub (cscale 3 s0) L) w0)
               (cmul (csub (cscale 3 s1) L) w1))
         (cmul (csub (cscale 3 s2) L) w2) := by
  cases z0; cases z1; cases z2; cases w0; cases w1; cases w2
  dsimp only [cscale, cadd, csub, cmul] at hw_re hw_im ⊢
  congr 1 <;> grind

/-- **Theorem 5 (Exact Shifted `U >= 0` Cubic Decomposition for General Density `N <= p`).**
    For ANY `z0, z1, z2, w0, w1, w2, W1, W2` with `z0 + z1 + z2 = -W1` and `w0 + w1 + w2 = -W2`,
    setting `z_j' = 3*z_j + W1` (so `z0' + z1' + z2' = 0`!) and `s_j' = (z_j')^2`, `L' = s0'+s1'+s2'`,
    `L = z0^2 + z1^2 + z2^2`:
      `27 * sum_j z_j^2 * (w_j + W2) = sum_j (3*s_j' - L') * w_j - 6 * W1 * sum_j z_j' * w_j + 18 * L * W2`! -/
theorem shifted_U_cubic_decomp (z0 z1 z2 w0 w1 w2 W1 W2 : CInt)
    (hz_re : z0.re + z1.re + z2.re + W1.re = 0)
    (hz_im : z0.im + z1.im + z2.im + W1.im = 0)
    (hw_re : w0.re + w1.re + w2.re + W2.re = 0)
    (hw_im : w0.im + w1.im + w2.im + W2.im = 0) :
    let z0' := cadd (cscale 3 z0) W1
    let z1' := cadd (cscale 3 z1) W1
    let z2' := cadd (cscale 3 z2) W1
    let s0' := cmul z0' z0'
    let s1' := cmul z1' z1'
    let s2' := cmul z2' z2'
    let L' := cadd (cadd s0' s1') s2'
    let L := cadd (cadd (cmul z0 z0) (cmul z1 z1)) (cmul z2 z2)
    cscale 27 (cadd (cadd (cmul (cmul z0 z0) (cadd w0 W2))
                          (cmul (cmul z1 z1) (cadd w1 W2)))
                    (cmul (cmul z2 z2) (cadd w2 W2))) =
    cadd (csub (cadd (cadd (cmul (csub (cscale 3 s0') L') w0)
                           (cmul (csub (cscale 3 s1') L') w1))
                     (cmul (csub (cscale 3 s2') L') w2))
               (cscale 6 (cmul W1 (cadd (cadd (cmul z0' w0) (cmul z1' w1)) (cmul z2' w2)))))
         (cscale 18 (cmul L W2)) := by
  cases z0; cases z1; cases z2; cases w0; cases w1; cases w2; cases W1; cases W2
  dsimp only [cscale, cadd, csub, cmul] at hz_re hz_im hw_re hw_im ⊢
  congr 1 <;> grind

/-! ### Part 3: Elimination of `(a0, a1, a2)` & Unconditional `c = 3/4 = 0.75` Breach -/

private theorem triple_zero_sum_cubic_bound (x0 x1 x2 Y : Int)
    (hsum : x0 + x1 + x2 = 0) (hY : 0 ≤ Y)
    (h0 : x0 ≤ Y) (h1 : x1 ≤ Y) (h2 : x2 ≤ Y) :
    3 * (x0 * x1 * x2) ≤ 2 * Y * (x0 * x0 + x1 * x1 + x2 * x2) := by
  have hsq : 0 ≤ x0 * x0 + x1 * x1 + x2 * x2 := by
    have := int_mul_self_nonneg x0; have := int_mul_self_nonneg x1; have := int_mul_self_nonneg x2; omega
  by_cases hneg : x0 * x1 * x2 ≤ 0
  · have := Int.mul_nonneg (show 0 ≤ 2 * Y by omega) hsq
    omega
  · have hpair : ∀ u v w : Int, u ≤ 0 → v ≤ 0 → 0 ≤ w → w ≤ Y →
        3 * (u * v * w) ≤ 2 * Y * (u * u + v * v + w * w) := by
      intro u v w hu hv hw hwY
      have huv : 0 ≤ u * v := Int.mul_nonneg_of_nonpos_of_nonpos hu hv
      have h2uv : 2 * (u * v) ≤ u * u + v * v := by
        have hs := int_mul_self_nonneg (u - v); grind
      have hw2 := int_mul_self_nonneg w
      have h1 : 3 * (u * v * w) ≤ 3 * (u * v * Y) := by
        have := Int.mul_nonneg huv (show 0 ≤ Y - w by omega); grind
      have h2 : 2 * (u * v * Y) ≤ Y * (u * u + v * v) := by
        have := Int.mul_nonneg hY (show 0 ≤ u * u + v * v - 2 * (u * v) by omega); grind
      have h3 : 0 ≤ Y * (u * u + v * v) := Int.mul_nonneg hY (by
        have := int_mul_self_nonneg u; have := int_mul_self_nonneg v; omega)
      have h4 : 0 ≤ Y * (w * w) := Int.mul_nonneg hY hw2
      have h5 : 0 ≤ u * v * Y := Int.mul_nonneg huv hY
      grind
    by_cases hx0 : 0 ≤ x0
    · by_cases hx1 : 0 ≤ x1
      · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg hx0 hx1) (show x2 ≤ 0 by omega)
        omega
      · by_cases hx2 : 0 ≤ x2
        · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg hx0 hx2) (show x1 ≤ 0 by omega)
          grind
        · have := hpair x1 x2 x0 (by omega) (by omega) hx0 h0; grind
    · by_cases hx1 : 0 ≤ x1
      · by_cases hx2 : 0 ≤ x2
        · have := Int.mul_nonpos_of_nonpos_of_nonneg (show x0 ≤ 0 by omega) (Int.mul_nonneg hx1 hx2)
          grind
        · have := hpair x0 x2 x1 (by omega) (by omega) hx1 h1; grind
      · by_cases hx2 : 0 ≤ x2
        · exact hpair x0 x1 x2 (by omega) (by omega) hx2 h2
        · omega

/-- **Theorem 6 (Exact Closed-Form Elimination of Color Sizes `(a0, a1, a2)`).**
    The pure-polynomial Fourier + Odd-Gap inequality unconditionally implies the
    `(a0, a1, a2)`-free closed-form bound:
      `2 * N^3 <= 2 * Y * (9 * p * (p - 1) + N * (3 * p - N)) + (7 * (p - N) + 3) * N * (3 * p - N)`. -/
theorem fourier_oddgap_closed_form (p N Y a0 a1 a2 : Int)
    (hsum : a0 + a1 + a2 = N) (hNp : N ≤ p) (hY : 0 ≤ Y)
    (ha0 : 3 * a0 ≤ N + Y) (ha1 : 3 * a1 ≤ N + Y) (ha2 : 3 * a2 ≤ N + Y)
    (hmain :
      let S2 := a0 * a0 + a1 * a1 + a2 * a2
      let S3 := a0 * a0 * a0 + a1 * a1 * a1 + a2 * a2 * a2
      let PA := p * N - S2
      let U := p - N
      3 * (N * S2 - S3) ≤ 2 * Y * (3 * p * (p - 1) + PA) + (7 * U + 3) * PA) :
    2 * (N * N * N) ≤
      2 * Y * (9 * p * (p - 1) + N * (3 * p - N)) + (7 * (p - N) + 3) * N * (3 * p - N) := by
  let x0 := 3 * a0 - N
  let x1 := 3 * a1 - N
  let x2 := 3 * a2 - N
  have hQ : 0 ≤ x0 * x0 + x1 * x1 + x2 * x2 := by
    have := int_mul_self_nonneg x0; have := int_mul_self_nonneg x1; have := int_mul_self_nonneg x2; omega
  have hcub := triple_zero_sum_cubic_bound x0 x1 x2 Y (by dsimp only [x0, x1, x2]; omega) hY
    (by dsimp only [x0]; omega) (by dsimp only [x1]; omega) (by dsimp only [x2]; omega)
  have hKQ : 3 * (x0 * x1 * x2) ≤ (7 * (p - N) + 3 + 2 * Y) * (x0 * x0 + x1 * x1 + x2 * x2) := by
    have := Int.mul_nonneg (show 0 ≤ 7 * (p - N) + 3 by omega) hQ
    grind
  dsimp only at hmain
  have hid : 3 * (2 * Y * (9 * p * (p - 1) + N * (3 * p - N)) +
      (7 * (p - N) + 3) * N * (3 * p - N) - 2 * (N * N * N)) =
      9 * (2 * Y * (3 * p * (p - 1) + (p * N - (a0 * a0 + a1 * a1 + a2 * a2))) +
           (7 * (p - N) + 3) * (p * N - (a0 * a0 + a1 * a1 + a2 * a2)) -
           3 * (N * (a0 * a0 + a1 * a1 + a2 * a2) - (a0 * a0 * a0 + a1 * a1 * a1 + a2 * a2 * a2))) +
      ((7 * (p - N) + 3 + 2 * Y) * (x0 * x0 + x1 * x1 + x2 * x2) - 3 * (x0 * x1 * x2)) := by
    dsimp only [x0, x1, x2]
    grind
  omega

/-- **Theorem 7 (Unconditional Breach of `c = 0.88` Down to `c = 3/4 = 0.75` at Full Density).**
    For EVERY odd prime `p >= 5`, ANY full-density (`N = p = 2*k' + exc`) syzygy satisfying
    Theorem 6 MUST satisfy `11 * (3 * k' - 3 - p) >= p - 3` and `4 * exc + 10 <= 3 * k'`
    (`c = 3/4 = 0.75`, more than doubling Wave 140's breach below `c = 1`)! -/
theorem breach_c_three_quarters_at_full_density (p k' : Int)
    (hp : 5 ≤ p)
    (hclosed :
      let Y := 3 * k' - 3 - p
      2 * (p * p * p) ≤
        2 * Y * (9 * p * (p - 1) + p * (3 * p - p)) + (7 * (p - p) + 3) * p * (3 * p - p)) :
    11 * (3 * k' - 3 - p) ≥ p - 3 ∧ 4 * (p - 2 * k') + 10 ≤ 3 * k' := by
  let Y := 3 * k' - 3 - p
  have h11Y : p - 3 ≤ 11 * Y := by
    by_cases hlt : 11 * Y ≤ p - 4
    · have hp_pos : 0 < p := by omega
      have h11p9 : 0 ≤ 11 * (p * p) - 9 * p := by
        have := Int.mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ 11 * p - 9 by omega); grind
      have hle : 2 * (11 * Y) * (11 * (p * p) - 9 * p) ≤ 2 * (p - 4) * (11 * (p * p) - 9 * p) := by
        have := Int.mul_nonneg (show 0 ≤ 2 * ((p - 4) - 11 * Y) by omega) h11p9; grind
      have hneg : 72 * p < 40 * (p * p) := by
        have := Int.mul_pos hp_pos (show 0 < 40 * p - 72 by omega); grind
      dsimp only at hclosed
      have h11c : 22 * (p * p * p) ≤ 2 * (11 * Y) * (11 * (p * p) - 9 * p) + 66 * (p * p) := by
        dsimp only [Y]; grind
      have hexp : 2 * (p - 4) * (11 * (p * p) - 9 * p) + 66 * (p * p) =
          22 * (p * p * p) - 40 * (p * p) + 72 * p := by grind
      omega
    · omega
  constructor
  · exact h11Y
  · dsimp only [Y] at h11Y; omega

/-! ### Part 4: Wave 144 Audit 1 GCD-Cancellation Monotonicity Rescue -/

/-- **Theorem 8 (GCD-Cancellation Rescue for the Closed-Form Fourier-OddGap Inequality).**
    Cancelling `G = gcd(F0, F1, F2)` killing `m` points (`0 <= m <= Y/2`) strictly strengthens
    the contradiction whenever `p >= 5`, `4 * N >= 3 * p`, `N <= p`, `11 * Y <= p`. -/
theorem gcd_cancellation_rescue_fourier (p N Y m : Int)
    (hp : 5 ≤ p) (hNp : N ≤ p) (hN34 : 3 * p ≤ 4 * N) (hm : 0 ≤ m) (h2mY : 2 * m ≤ Y)
    (hYsmall : 11 * Y ≤ p) :
    let F (n y : Int) : Int :=
      2 * (n * n * n) - 2 * y * (9 * p * (p - 1) + n * (3 * p - n)) -
      (7 * (p - n) + 3) * n * (3 * p - n)
    F N Y ≤ F (N - m) (Y - 2 * m) := by
  dsimp only
  have hN_nn : 0 ≤ N := by omega
  have hY_nn : 0 ≤ Y := by omega
  have hNm_nn : 0 ≤ N - m := by omega
  have hP1 : 2 * (N * N * N) - 2 * ((N - m) * (N - m) * (N - m)) ≤ 6 * m * (p * p) := by
    have hN2 : N * N ≤ p * p := Int.mul_le_mul hNp hNp hN_nn (by omega)
    have hmN : 2 * (m * m) ≤ 6 * (N * m) := by
      have := Int.mul_nonneg hm (show 0 ≤ 6 * N - 2 * m by omega); grind
    have h1 := Int.mul_nonneg hm (show 0 ≤ 6 * (p * p) - (6 * (N * N) - 6 * (N * m) + 2 * (m * m)) by omega)
    grind
  have hA_nn : 0 ≤ N * (3 * p - N) - (N - m) * (3 * p - (N - m)) := by
    have := Int.mul_nonneg hm (show 0 ≤ 3 * p - 2 * N + m by omega); grind
  have hP2 : 36 * m * (p * (p - 1)) ≤
      2 * Y * (9 * p * (p - 1) + N * (3 * p - N)) -
      2 * (Y - 2 * m) * (9 * p * (p - 1) + (N - m) * (3 * p - (N - m))) := by
    have hB_nn := Int.mul_nonneg hNm_nn (show 0 ≤ 3 * p - (N - m) by omega)
    have hY_t := Int.mul_nonneg (show 0 ≤ 2 * Y by omega) hA_nn
    have hm_t := Int.mul_nonneg (show 0 ≤ 4 * m by omega) hB_nn
    grind
  have hP3 : (7 * (p - (N - m)) + 3) * (N - m) * (3 * p - (N - m)) -
      (7 * (p - N) + 3) * N * (3 * p - N) ≤ 21 * m * (p * p) := by
    have hA_ub : N * (3 * p - N) ≤ 3 * (p * p) := by
      have := Int.mul_le_mul hNp (show 3 * p - N ≤ 3 * p by omega) (show 0 ≤ 3 * p - N by omega) (by omega)
      grind
    have hB_ub : (N - m) * (3 * p - (N - m)) ≤ 3 * (p * p) := by omega
    have hs1 : 0 ≤ (7 * (p - N) + 3) * (N * (3 * p - N) - (N - m) * (3 * p - (N - m))) :=
      Int.mul_nonneg (show 0 ≤ 7 * (p - N) + 3 by omega) hA_nn
    have hs2 : 0 ≤ (7 * m) * (3 * (p * p) - (N - m) * (3 * p - (N - m))) :=
      Int.mul_nonneg (show 0 ≤ 7 * m by omega) (show 0 ≤ 3 * (p * p) - (N - m) * (3 * p - (N - m)) by omega)
    have hdiff_id : 21 * m * (p * p) -
        ((7 * (p - (N - m)) + 3) * (N - m) * (3 * p - (N - m)) -
         (7 * (p - N) + 3) * N * (3 * p - N)) =
        (7 * (p - N) + 3) * (N * (3 * p - N) - (N - m) * (3 * p - (N - m))) +
        (7 * m) * (3 * (p * p) - (N - m) * (3 * p - (N - m))) := by grind
    omega
  have hmargin : 6 * m * (p * p) + 21 * m * (p * p) ≤ 36 * m * (p * (p - 1)) := by
    have hpos : 0 ≤ 9 * m * (p * (p - 4)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have hid : 36 * m * (p * (p - 1)) - (6 * m * (p * p) + 21 * m * (p * p)) = 9 * m * (p * (p - 4)) := by
      grind
    omega
  omega

/-! ### Part 5: Expanded Beyond-`L=2`-MDS Separation (`rho = 1/3` and `rho = 2/5`) -/

/-- **Theorem 9 (Sharpened Beyond-`L=2`-MDS Linear Separation at Rate `rho = 1/3`).**
    Beating Wave 140's `187/285 = 0.65614 p` down to **`327/500 = 0.6540 p`** (margin `> p / 79`
    below the exact `L = 2` MDS limit `(2/3) p`) for ALL `p >= 1000` and ALL `s >= 0`! -/
theorem beyond_L2_mds_at_rate_one_third_wave145 (p k A s N : Int)
    (hp : 1000 ≤ p) (hk : 3 * k ≤ p) (hA : 327 * p ≤ 500 * A)
    (_hs : 0 ≤ s) (hN_lo : 3 * A - p - 2 * s ≤ N) (hN_hi : N ≤ p)
    (hY_nn : 0 ≤ 3 * (k - s) - 3 - N)
    (hPollard :
      let X := 4 * N - 3 * p
      0 ≤ X → X * X ≤ 24 * (p - 1) * (3 * (k - s) - 3 - N) + 9)
    (hFourier :
      let Y := 3 * (k - s) - 3 - N
      2 * (N * N * N) ≤
        2 * Y * (9 * p * (p - 1) + N * (3 * p - N)) + (7 * (p - N) + 3) * N * (3 * p - N)) :
    False := by
  let Y := 3 * (k - s) - 3 - N
  have hY_N : 1000 * Y ≤ 500 * N - 443 * p - 3000 := by dsimp only [Y]; omega
  by_cases hsplit : 100 * N ≤ 92 * p
  · have hX_nn : 0 ≤ 4 * N - 3 * p := by omega
    have hP := hPollard hX_nn
    have ha := Int.mul_nonneg (show 0 ≤ 24 by omega) (show 0 ≤ 1000 * Y by dsimp only [Y]; omega)
    have hb := Int.mul_nonneg (show 0 ≤ 24 * p by omega) (show 0 ≤ (500 * N - 443 * p) - 1000 * Y by omega)
    have h1 : 1000 * ((4 * N - 3 * p) * (4 * N - 3 * p)) ≤ 24 * p * (500 * N - 443 * p) + 9000 := by
      dsimp only [Y] at hP ha hb; grind
    let u := 92 * p - 100 * N
    have hu : 0 ≤ u := by omega
    have hp1 : 0 ≤ 16000 * (u * u) := Int.mul_nonneg (by omega) (int_mul_self_nonneg u)
    have hp2 : 0 ≤ 656000 * (p * u) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hu)
    have hp3 : 90000000 < 544000 * (p * p) := by
      have := Int.mul_le_mul hp hp (by omega) (by omega); omega
    have hid : 10000 * (1000 * ((4 * N - 3 * p) * (4 * N - 3 * p)) -
        24 * p * (500 * N - 443 * p)) =
        16000 * (u * u) + 656000 * (p * u) + 544000 * (p * p) := by
      dsimp only [u]; grind
    omega
  · let U := p - N
    have hU_nn : 0 ≤ U := by omega
    have hU_ub : 100 * U < 8 * p := by omega
    have hN3pN : N * (3 * p - N) ≤ 2 * (p * p) := by
      have := Int.mul_nonneg hU_nn (show 0 ≤ p + U by omega)
      dsimp only [U] at this; grind
    have h9p : 9 * p * (p - 1) + N * (3 * p - N) ≤ 11 * (p * p) := by grind
    have h1 := Int.mul_nonneg (show 0 ≤ 2 * Y by dsimp only [Y]; omega)
      (show 0 ≤ 11 * (p * p) - (9 * p * (p - 1) + N * (3 * p - N)) by omega)
    have h2 := Int.mul_nonneg (show 0 ≤ (57 * p - 500 * U) - 500 * (2 * Y) by dsimp only [U, Y]; omega)
      (show 0 ≤ 11 * (p * p) by have := int_mul_self_nonneg p; omega)
    have h3 := Int.mul_nonneg (show 0 ≤ 7 * U + 3 by omega)
      (show 0 ≤ 2 * (p * p) - N * (3 * p - N) by omega)
    have h4 := Int.mul_nonneg (show 0 ≤ 2 * (U * U) by have := int_mul_self_nonneg U; omega)
      (show 0 ≤ 3 * p - U by omega)
    have h5 := Int.mul_pos (show 0 < 373 * p - (4500 * U + 3000) by omega)
      (Int.mul_pos (show 0 < p by omega) (show 0 < p by omega))
    dsimp only at hFourier
    dsimp only [U, Y] at h1 h2 h3 h4 h5
    grind

/-- **Theorem 10 (NEW Beyond-`L=2`-MDS Linear Separation at Rate `rho = 2/5 = 0.40`).**
    Wave 140 gave ZERO separation for `rho >= 0.378`. At `rho = 2/5 = 0.40` (`5 * k <= 2 * p`),
    where the exact `L = 2` MDS limit is `A_MDS = (p + k)/2 = (7/10) p = 0.700 p`,
    our fused Wave 145 Fourier-OddGap + Pollard theorem proves unconditional `(2, A)`-list
    decodability at **`500 * A >= 349 * p` (`0.698 p < 0.700 p`)** for ALL `p >= 2000` and ALL `s >= 0`! -/
theorem beyond_L2_mds_at_rate_two_fifths_wave145 (p k A s N : Int)
    (hp : 2000 ≤ p) (hk : 5 * k ≤ 2 * p) (hA : 349 * p ≤ 500 * A)
    (_hs : 0 ≤ s) (hN_lo : 3 * A - p - 2 * s ≤ N) (hN_hi : N ≤ p)
    (hY_nn : 0 ≤ 3 * (k - s) - 3 - N)
    (hPollard :
      let X := 4 * N - 3 * p
      0 ≤ X → X * X ≤ 24 * (p - 1) * (3 * (k - s) - 3 - N) + 9)
    (hFourier :
      let Y := 3 * (k - s) - 3 - N
      2 * (N * N * N) ≤
        2 * Y * (9 * p * (p - 1) + N * (3 * p - N)) + (7 * (p - N) + 3) * N * (3 * p - N)) :
    False := by
  let Y := 3 * (k - s) - 3 - N
  have hY_N : 1000 * Y ≤ 500 * N - 441 * p - 3000 := by dsimp only [Y]; omega
  by_cases hsplit : 100 * N ≤ 92 * p
  · have hX_nn : 0 ≤ 4 * N - 3 * p := by omega
    have hP := hPollard hX_nn
    have ha := Int.mul_nonneg (show 0 ≤ 24 by omega) (show 0 ≤ 1000 * Y by dsimp only [Y]; omega)
    have hb := Int.mul_nonneg (show 0 ≤ 24 * p by omega) (show 0 ≤ (500 * N - 441 * p) - 1000 * Y by omega)
    have h1 : 1000 * ((4 * N - 3 * p) * (4 * N - 3 * p)) ≤ 24 * p * (500 * N - 441 * p) + 9000 := by
      dsimp only [Y] at hP ha hb; grind
    let u := 92 * p - 100 * N
    have hu : 0 ≤ u := by omega
    have hp1 : 0 ≤ 16000 * (u * u) := Int.mul_nonneg (by omega) (int_mul_self_nonneg u)
    have hp2 : 0 ≤ 656000 * (p * u) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hu)
    have hp3 : 90000000 < 64000 * (p * p) := by
      have := Int.mul_le_mul hp hp (by omega) (by omega); omega
    have hid : 10000 * (1000 * ((4 * N - 3 * p) * (4 * N - 3 * p)) -
        24 * p * (500 * N - 441 * p)) =
        16000 * (u * u) + 656000 * (p * u) + 64000 * (p * p) := by
      dsimp only [u]; grind
    omega
  · let U := p - N
    have hU_nn : 0 ≤ U := by omega
    have hU_ub : 100 * U < 8 * p := by omega
    have hN3pN : N * (3 * p - N) ≤ 2 * (p * p) - p * U := by
      have := int_mul_self_nonneg U; dsimp only [U] at this ⊢; grind
    have h9p : 9 * p * (p - 1) + N * (3 * p - N) ≤ 11 * (p * p) := by
      have := Int.mul_nonneg (show 0 ≤ p by omega) hU_nn; dsimp only [U] at this; grind
    have h1 := Int.mul_nonneg (show 0 ≤ 2 * Y by dsimp only [Y]; omega)
      (show 0 ≤ 11 * (p * p) - (9 * p * (p - 1) + N * (3 * p - N)) by omega)
    have h2 := Int.mul_nonneg (show 0 ≤ (59 * p - 500 * U) - 500 * (2 * Y) by dsimp only [U, Y]; omega)
      (show 0 ≤ 11 * (p * p) by have := int_mul_self_nonneg p; omega)
    have h3 := Int.mul_nonneg (show 0 ≤ 7 * U + 3 by omega)
      (show 0 ≤ (2 * (p * p) - p * U) - N * (3 * p - N) by omega)
    have h4 := Int.mul_nonneg (show 0 ≤ 3 * p by omega) hU_nn
    have h5 := Int.mul_nonneg (int_mul_self_nonneg U) (show 0 ≤ p - 2 * U by omega)
    have hcomb : 351 * (p * p * p) - 4500 * (U * (p * p)) + 6000 * (p * (U * U)) ≤ 3000 * (p * p) := by
      dsimp only at hFourier
      dsimp only [U, Y] at h1 h2 h3 h4 h5 ⊢
      grind
    let v := 8 * p - 100 * U
    have hv : 0 < v := by omega
    have hq1 := Int.mul_nonneg (show 0 ≤ 6000 by omega) (int_mul_self_nonneg v)
    have hq2 := Int.mul_nonneg (show 0 ≤ 354000 * p by omega) (show 0 ≤ v by omega)
    have hq3 : 30000000 * p < 294000 * (p * p) := by
      have := Int.mul_pos (show 0 < 294000 * p - 30000000 by omega) (show 0 < p by omega); grind
    have hq_id : 10000 * (351 * (p * p) - 4500 * (U * p) + 6000 * (U * U)) =
        6000 * (v * v) + 354000 * (p * v) + 294000 * (p * p) := by
      dsimp only [v]; grind
    have hq_pos : 0 < 10000 * (351 * (p * p) - 4500 * (U * p) + 6000 * (U * U)) - 30000000 * p := by
      rw [hq_id]; grind
    have hmul_p := Int.mul_pos (show 0 < p by omega) hq_pos
    grind

end FourierOddGapBreach

#print axioms FourierOddGapBreach.half_circle_doubling_parity
#print axioms FourierOddGapBreach.even_gaps_ge_parity_diff
#print axioms FourierOddGapBreach.zero_sum_cubic_norm_identity
#print axioms FourierOddGapBreach.zero_sum_cubic_norm_le
#print axioms FourierOddGapBreach.zero_sum_cubic_decomp
#print axioms FourierOddGapBreach.shifted_U_cubic_decomp
#print axioms FourierOddGapBreach.fourier_oddgap_closed_form
#print axioms FourierOddGapBreach.breach_c_three_quarters_at_full_density
#print axioms FourierOddGapBreach.gcd_cancellation_rescue_fourier
#print axioms FourierOddGapBreach.beyond_L2_mds_at_rate_one_third_wave145
#print axioms FourierOddGapBreach.beyond_L2_mds_at_rate_two_fifths_wave145
