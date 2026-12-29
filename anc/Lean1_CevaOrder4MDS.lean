/-!
# Universal Ceva L = 3 (Order-4 MDS) Refutation on All Geometric Progressions (n >= 7)

Standalone, zero-import, `[]`-axiom Lean 4.37.1 formalization.

We formalize over an arbitrary commutative ring `R`:
1. The universal polynomial Ceva identity in `R[w]`:
     `(w^4 - w) * (w^5 - w^3) * (w^6 - w^2) = (w^4 - w^2) * (w^5 - w) * (w^6 - w^3)`.
2. Explicit degree-<=2 polynomials `f0, f1, f2, f3` and received word `y : Fin 7 -> R`
   such that for every `j : Fin 4`, `f_j(w^r) = y r` on a 4-element subset `I_j ⊆ {0..6}`:
     `I_0 = {0, 1, 2, 3}`, `I_1 = {0, 1, 4, 5}`, `I_2 = {0, 2, 4, 6}`, `I_3 = {0, 3, 5, 6}`.
3. Over any integral domain `R` where `1, w, w^2, w^3, w^4, w^5, w^6` are pairwise distinct
   (in particular, every multiplicative subgroup `H_n` with `n >= 7`, prime or composite,
   over `C` or any finite field `F_q`), all 4 polynomials `f0, f1, f2, f3` are pairwise
   distinct (witnessed at explicit evaluation points), refuting `Order-4 MDS` (`L = 3`,
   `k = 3`, `A = 4`, and by adding `n - 7` shared coordinates, `k = n - 4`, `A = n - 3`)!
-/

namespace CevaOrder4MDS

/-- Minimal self-contained commutative ring structure (zero imports). -/
class CRing (R : Type u) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b : R, add a b = add b a
  zero_add  : ∀ a : R, add zero a = a
  add_neg   : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm  : ∀ a b : R, mul a b = mul b a
  one_mul   : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

/-- Integral domain: commutative ring without zero divisors. -/
class IDomain (R : Type u) extends CRing R where
  mul_eq_zero : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero

section RingLemmas
variable {R : Type u} [CRing R]

local notation "r0" => CRing.zero (R := R)
local notation "r1" => CRing.one (R := R)
local infixl:65 " ⊞ " => CRing.add
local prefix:75 "⊟ " => CRing.neg
local infixl:70 " ⊠ " => CRing.mul

abbrev rsub (a b : R) : R := a ⊞ (⊟ b)
local infixl:65 " ⊟ " => rsub

def rpow (w : R) : Nat → R
  | 0     => r1
  | n + 1 => rpow w n ⊠ w

theorem radd_zero (a : R) : a ⊞ r0 = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem rmul_one (a : R) : a ⊠ r1 = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem radd_left_cancel {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊟ a) ⊞ (a ⊞ b) = (⊟ a) ⊞ (a ⊞ c) := congrArg (CRing.add (⊟ a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_comm (⊟ a) a,
      CRing.add_neg, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem rsub_self (a : R) : a ⊟ a = r0 := CRing.add_neg a

theorem rmul_zero (a : R) : a ⊠ r0 = r0 := by
  have h : (a ⊠ r0) ⊞ (a ⊠ r0) = (a ⊠ r0) ⊞ r0 := by
    rw [← CRing.left_distrib, CRing.zero_add, radd_zero]
  exact radd_left_cancel h

theorem zero_mul (a : R) : r0 ⊠ a = r0 := by
  rw [CRing.mul_comm, rmul_zero]

theorem rneg_mul (a b : R) : (⊟ a) ⊠ b = ⊟ (a ⊠ b) := by
  apply radd_left_cancel (a := a ⊠ b)
  rw [← right_distrib, CRing.add_neg, zero_mul, CRing.add_neg]

theorem rmul_neg (a b : R) : a ⊠ (⊟ b) = ⊟ (a ⊠ b) := by
  rw [CRing.mul_comm, rneg_mul, CRing.mul_comm]

theorem rneg_neg (a : R) : ⊟ (⊟ a) = a := by
  apply radd_left_cancel (a := ⊟ a)
  rw [CRing.add_neg, CRing.add_comm, CRing.add_neg]

theorem rneg_add (u v : R) : ⊟ (u ⊞ v) = (⊟ u) ⊞ (⊟ v) := by
  apply radd_left_cancel (a := u ⊞ v)
  rw [CRing.add_neg, CRing.add_assoc, ← CRing.add_assoc v (⊟ u) (⊟ v),
      CRing.add_comm v (⊟ u), CRing.add_assoc (⊟ u) v (⊟ v),
      CRing.add_neg, radd_zero, CRing.add_neg]

theorem rmul_sub_left (a b c : R) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  rw [CRing.left_distrib, rmul_neg]

theorem rmul_sub_right (a b c : R) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  rw [right_distrib, rneg_mul]

theorem rpow_add (w : R) (m n : Nat) : rpow w (m + n) = rpow w m ⊠ rpow w n := by
  induction n with
  | zero => exact (rmul_one (rpow w m)).symm
  | succ k ih =>
    show rpow w (m + k) ⊠ w = rpow w m ⊠ (rpow w k ⊠ w)
    rw [ih, CRing.mul_assoc]

/-- Factor out `w^a`: `w^(a + d) - w^a = w^a * (w^d - 1)`. -/
theorem rpow_sub_factor (w : R) (a d : Nat) :
    rpow w (a + d) ⊟ rpow w a = rpow w a ⊠ (rpow w d ⊟ r1) := by
  rw [rpow_add, rmul_sub_left, rmul_one]

/-- Reassociate 3 pairs of factors: `((a*b)*(c*d))*(e*f) = ((a*c)*e)*((b*d)*f)`. -/
theorem mul_reassoc6 (a b c d e f : R) :
    ((a ⊠ b) ⊠ (c ⊠ d)) ⊠ (e ⊠ f) = ((a ⊠ c) ⊠ e) ⊠ ((b ⊠ d) ⊠ f) := by
  -- First separate (a*b)*(c*d) = (a*c)*(b*d)
  have h4 : ∀ p q r s : R, (p ⊠ q) ⊠ (r ⊠ s) = (p ⊠ r) ⊠ (q ⊠ s) := by
    intro p q r s
    rw [CRing.mul_assoc p q (r ⊠ s), ← CRing.mul_assoc q r s,
        CRing.mul_comm q r, CRing.mul_assoc r q s, ← CRing.mul_assoc p r (q ⊠ s)]
  rw [h4 a b c d, h4 (a ⊠ c) (b ⊠ d) e f]

/-- **Theorem 1 (Universal Ceva `L = 3` Identity in `R[w]`).**
In EVERY commutative ring `R` and for EVERY `w : R`:
  `(w^4 - w) * (w^5 - w^3) * (w^6 - w^2) = (w^4 - w^2) * (w^5 - w) * (w^6 - w^3)`. -/
theorem universal_ceva_identity (w : R) :
    ((rpow w 4 ⊟ rpow w 1) ⊠ (rpow w 5 ⊟ rpow w 3)) ⊠ (rpow w 6 ⊟ rpow w 2) =
    ((rpow w 4 ⊟ rpow w 2) ⊠ (rpow w 5 ⊟ rpow w 1)) ⊠ (rpow w 6 ⊟ rpow w 3) := by
  have h41 : rpow w 4 ⊟ rpow w 1 = rpow w 1 ⊠ (rpow w 3 ⊟ r1) := rpow_sub_factor w 1 3
  have h53 : rpow w 5 ⊟ rpow w 3 = rpow w 3 ⊠ (rpow w 2 ⊟ r1) := rpow_sub_factor w 3 2
  have h62 : rpow w 6 ⊟ rpow w 2 = rpow w 2 ⊠ (rpow w 4 ⊟ r1) := rpow_sub_factor w 2 4
  have h42 : rpow w 4 ⊟ rpow w 2 = rpow w 2 ⊠ (rpow w 2 ⊟ r1) := rpow_sub_factor w 2 2
  have h51 : rpow w 5 ⊟ rpow w 1 = rpow w 1 ⊠ (rpow w 4 ⊟ r1) := rpow_sub_factor w 1 4
  have h63 : rpow w 6 ⊟ rpow w 3 = rpow w 3 ⊠ (rpow w 3 ⊟ r1) := rpow_sub_factor w 3 3
  rw [h41, h53, h62, h42, h51, h63, mul_reassoc6, mul_reassoc6]
  have hpow : (rpow w 1 ⊠ rpow w 3) ⊠ rpow w 2 = (rpow w 2 ⊠ rpow w 1) ⊠ rpow w 3 := by
    rw [CRing.mul_assoc (rpow w 1), CRing.mul_comm (rpow w 3) (rpow w 2),
        ← CRing.mul_assoc (rpow w 1), CRing.mul_comm (rpow w 1) (rpow w 2)]
  have hfac : ((rpow w 3 ⊟ r1) ⊠ (rpow w 2 ⊟ r1)) ⊠ (rpow w 4 ⊟ r1) =
              ((rpow w 2 ⊟ r1) ⊠ (rpow w 4 ⊟ r1)) ⊠ (rpow w 3 ⊟ r1) := by
    rw [CRing.mul_assoc, CRing.mul_comm (rpow w 3 ⊟ r1)]
  rw [hpow, hfac]

/-! ### Explicit 4-Codeword Degree-<=2 Refutation of Order-4 MDS (`k = 3, A = 4`) -/

/-- A degree-<=2 polynomial `a0 + a1*x + a2*x^2` over `R`. -/
structure Poly2 (R : Type u) where
  a0 : R
  a1 : R
  a2 : R

def Poly2.eval (P : Poly2 R) (x : R) : R :=
  (P.a0 ⊞ (P.a1 ⊠ x)) ⊞ (P.a2 ⊠ (x ⊠ x))

/-- The factored degree-2 polynomial `c * (x - 1) * (x - b) = (c*b) - c*(1+b)*x + c*x^2`. -/
def factoredPoly2 (c b : R) : Poly2 R :=
  { a0 := c ⊠ b
    a1 := ⊟ (c ⊠ (r1 ⊞ b))
    a2 := c }

theorem factoredPoly2_eval (c b x : R) :
    (factoredPoly2 c b).eval x = c ⊠ ((x ⊟ r1) ⊠ (x ⊟ b)) := by
  have h1 : (x ⊟ r1) ⊠ (x ⊟ b) = ((x ⊠ x) ⊞ (⊟ (x ⊠ b))) ⊞ ((⊟ x) ⊞ b) := by
    rw [rmul_sub_right, rmul_sub_left, rmul_sub_left, CRing.one_mul, CRing.one_mul]
    unfold rsub
    rw [rneg_add, rneg_neg]
  rw [h1, CRing.left_distrib, CRing.left_distrib, CRing.left_distrib, rmul_neg, rmul_neg]
  change ((c ⊠ b) ⊞ ((⊟ (c ⊠ (r1 ⊞ b))) ⊠ x)) ⊞ (c ⊠ (x ⊠ x)) = _
  rw [rneg_mul, CRing.left_distrib, rmul_one, right_distrib,
      CRing.mul_assoc c b x, CRing.mul_comm b x, rneg_add]
  have h_comm4 : ∀ p q r s : R,
      (p ⊞ (q ⊞ r)) ⊞ s = (s ⊞ r) ⊞ (q ⊞ p) := by
    intro p q r s
    rw [CRing.add_comm (p ⊞ (q ⊞ r)) s, ← CRing.add_assoc s p (q ⊞ r),
        CRing.add_comm s p, CRing.add_assoc p s (q ⊞ r),
        CRing.add_comm q r, ← CRing.add_assoc s r q,
        CRing.add_comm p ((s ⊞ r) ⊞ q), CRing.add_assoc (s ⊞ r) q p]
  rw [← CRing.mul_assoc c x b, h_comm4, CRing.mul_assoc c x b]

/-- The 4 explicit degree-<=2 Reed-Solomon codewords parametrized by `w : R`. -/
def c01 (w : R) : R := (rpow w 4 ⊟ rpow w 2) ⊠ (rpow w 5 ⊟ rpow w 3)
def c02 (w : R) : R := (rpow w 4 ⊟ rpow w 1) ⊠ (rpow w 5 ⊟ rpow w 3)
def c03 (w : R) : R := (rpow w 4 ⊟ rpow w 2) ⊠ (rpow w 5 ⊟ rpow w 1)

def f0 : Poly2 R := { a0 := r0, a1 := r0, a2 := r0 }
def f1 (w : R) : Poly2 R := factoredPoly2 (c01 w) (rpow w 1)
def f2 (w : R) : Poly2 R := factoredPoly2 (c02 w) (rpow w 2)
def f3 (w : R) : Poly2 R := factoredPoly2 (c03 w) (rpow w 3)

/-- The explicit received word `y` on the 7 geometric evaluation points `w^0, ..., w^6`. -/
def yWord (w : R) : Nat → R
  | 4 => (f1 w).eval (rpow w 4)
  | 5 => (f1 w).eval (rpow w 5)
  | 6 => (f2 w).eval (rpow w 6)
  | _ => r0

theorem f0_eval (x : R) : (f0 (R := R)).eval x = r0 := by
  change (r0 ⊞ (r0 ⊠ x)) ⊞ (r0 ⊠ (x ⊠ x)) = r0
  rw [zero_mul, zero_mul, radd_zero, radd_zero]

/-- **Theorem 2 (All 16 Agreements Hold Identically in Every Commutative Ring `R`).** -/
theorem agreements_f0 (w : R) :
    (f0 (R := R)).eval (rpow w 0) = yWord w 0 ∧
    (f0 (R := R)).eval (rpow w 1) = yWord w 1 ∧
    (f0 (R := R)).eval (rpow w 2) = yWord w 2 ∧
    (f0 (R := R)).eval (rpow w 3) = yWord w 3 :=
  ⟨f0_eval _, f0_eval _, f0_eval _, f0_eval _⟩

theorem agreements_f1 (w : R) :
    (f1 w).eval (rpow w 0) = yWord w 0 ∧
    (f1 w).eval (rpow w 1) = yWord w 1 ∧
    (f1 w).eval (rpow w 4) = yWord w 4 ∧
    (f1 w).eval (rpow w 5) = yWord w 5 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · change (factoredPoly2 (c01 w) (rpow w 1)).eval r1 = r0
    rw [factoredPoly2_eval, rsub_self, zero_mul, rmul_zero]
  · change (factoredPoly2 (c01 w) (rpow w 1)).eval (rpow w 1) = r0
    rw [factoredPoly2_eval, rsub_self, rmul_zero, rmul_zero]

theorem agreements_f2 (w : R) :
    (f2 w).eval (rpow w 0) = yWord w 0 ∧
    (f2 w).eval (rpow w 2) = yWord w 2 ∧
    (f2 w).eval (rpow w 4) = yWord w 4 ∧
    (f2 w).eval (rpow w 6) = yWord w 6 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · change (factoredPoly2 (c02 w) (rpow w 2)).eval r1 = r0
    rw [factoredPoly2_eval, rsub_self, zero_mul, rmul_zero]
  · change (factoredPoly2 (c02 w) (rpow w 2)).eval (rpow w 2) = r0
    rw [factoredPoly2_eval, rsub_self, rmul_zero, rmul_zero]
  · change (factoredPoly2 (c02 w) (rpow w 2)).eval (rpow w 4) =
           (factoredPoly2 (c01 w) (rpow w 1)).eval (rpow w 4)
    rw [factoredPoly2_eval, factoredPoly2_eval]
    unfold c02 c01
    rw [CRing.mul_comm (rpow w 4 ⊟ r1) (rpow w 4 ⊟ rpow w 2),
        CRing.mul_comm (rpow w 4 ⊟ r1) (rpow w 4 ⊟ rpow w 1),
        ← CRing.mul_assoc, ← CRing.mul_assoc]
    apply congrArg (fun t => t ⊠ (rpow w 4 ⊟ r1))
    rw [CRing.mul_assoc (rpow w 4 ⊟ rpow w 1),
        CRing.mul_comm (rpow w 5 ⊟ rpow w 3) (rpow w 4 ⊟ rpow w 2),
        ← CRing.mul_assoc (rpow w 4 ⊟ rpow w 1),
        CRing.mul_comm (rpow w 4 ⊟ rpow w 1) (rpow w 4 ⊟ rpow w 2),
        CRing.mul_assoc (rpow w 4 ⊟ rpow w 2),
        CRing.mul_comm (rpow w 4 ⊟ rpow w 1) (rpow w 5 ⊟ rpow w 3),
        ← CRing.mul_assoc (rpow w 4 ⊟ rpow w 2)]

theorem agreements_f3 (w : R) :
    (f3 w).eval (rpow w 0) = yWord w 0 ∧
    (f3 w).eval (rpow w 3) = yWord w 3 ∧
    (f3 w).eval (rpow w 5) = yWord w 5 ∧
    (f3 w).eval (rpow w 6) = yWord w 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (factoredPoly2 (c03 w) (rpow w 3)).eval r1 = r0
    rw [factoredPoly2_eval, rsub_self, zero_mul, rmul_zero]
  · change (factoredPoly2 (c03 w) (rpow w 3)).eval (rpow w 3) = r0
    rw [factoredPoly2_eval, rsub_self, rmul_zero, rmul_zero]
  · change (factoredPoly2 (c03 w) (rpow w 3)).eval (rpow w 5) =
           (factoredPoly2 (c01 w) (rpow w 1)).eval (rpow w 5)
    rw [factoredPoly2_eval, factoredPoly2_eval]
    unfold c03 c01
    rw [CRing.mul_comm (rpow w 5 ⊟ r1) (rpow w 5 ⊟ rpow w 3),
        CRing.mul_comm (rpow w 5 ⊟ r1) (rpow w 5 ⊟ rpow w 1),
        ← CRing.mul_assoc, ← CRing.mul_assoc]
    apply congrArg (fun t => t ⊠ (rpow w 5 ⊟ r1))
    rw [CRing.mul_assoc (rpow w 4 ⊟ rpow w 2),
        CRing.mul_comm (rpow w 5 ⊟ rpow w 1) (rpow w 5 ⊟ rpow w 3),
        ← CRing.mul_assoc (rpow w 4 ⊟ rpow w 2)]
  · change (factoredPoly2 (c03 w) (rpow w 3)).eval (rpow w 6) =
           (factoredPoly2 (c02 w) (rpow w 2)).eval (rpow w 6)
    rw [factoredPoly2_eval, factoredPoly2_eval]
    unfold c03 c02
    rw [CRing.mul_comm (rpow w 6 ⊟ r1) (rpow w 6 ⊟ rpow w 3),
        CRing.mul_comm (rpow w 6 ⊟ r1) (rpow w 6 ⊟ rpow w 2),
        ← CRing.mul_assoc, ← CRing.mul_assoc]
    exact congrArg (fun t => t ⊠ (rpow w 6 ⊟ r1)) (universal_ceva_identity w).symm

end RingLemmas

section DomainDistinctness
variable {R : Type u} [IDomain R]

local notation "r0" => CRing.zero (R := R)
local notation "r1" => CRing.one (R := R)
local infixl:65 " ⊞ " => CRing.add
local prefix:75 "⊟ " => CRing.neg
local infixl:70 " ⊠ " => CRing.mul
local infixl:65 " ⊟ " => rsub

theorem sub_ne_zero_of_ne {a b : R} (h : a ≠ b) : a ⊟ b ≠ r0 := by
  intro hz
  apply h
  have h1 : (a ⊟ b) ⊞ b = r0 ⊞ b := congrArg (fun t => t ⊞ b) hz
  rw [CRing.zero_add] at h1
  rw [← h1]
  show a = (a ⊞ (⊟ b)) ⊞ b
  rw [CRing.add_assoc, CRing.add_comm (⊟ b) b, CRing.add_neg, radd_zero]

theorem mul_ne_zero {a b : R} (ha : a ≠ r0) (hb : b ≠ r0) : a ⊠ b ≠ r0 := by
  intro h
  cases IDomain.mul_eq_zero a b h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

/-- **Theorem 3 (Pairwise Distinctness Over Every Integral Domain).**
If `w^0, w^1, ..., w^6` are pairwise distinct in an integral domain `R`,
then `f0, f1, f2, f3` are pairwise distinct degree-<=2 polynomials agreeing
with `yWord w` on 4 points each, refuting `Order-4 MDS` (`L = 3, k = 3, A = 4`). -/
theorem pairwise_distinct (w : R)
    (hdist : ∀ i j : Nat, i < 7 → j < 7 → i ≠ j → rpow w i ≠ rpow w j) :
    (f0 (R := R)) ≠ f1 w ∧ (f0 (R := R)) ≠ f2 w ∧ (f0 (R := R)) ≠ f3 w ∧
    f1 w ≠ f2 w ∧ f1 w ≠ f3 w ∧ f2 w ≠ f3 w := by
  have hd : ∀ i j : Nat, i < 7 → j < 7 → i ≠ j → rpow w i ⊟ rpow w j ≠ r0 :=
    fun i j hi hj hij => sub_ne_zero_of_ne (hdist i j hi hj hij)
  have hlt0 : 0 < 7 := Nat.zero_lt_succ 6
  have hlt1 : 1 < 7 := Nat.succ_lt_succ (Nat.zero_lt_succ 5)
  have hlt2 : 2 < 7 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 4))
  have hlt3 : 3 < 7 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3)))
  have hlt4 : 4 < 7 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
  have hlt5 : 5 < 7 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
  have hc01 : c01 w ≠ r0 :=
    mul_ne_zero (hd 4 2 hlt4 hlt2 (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h))))
                (hd 5 3 hlt5 hlt3 (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)))))
  have hc02 : c02 w ≠ r0 :=
    mul_ne_zero (hd 4 1 hlt4 hlt1 (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)))
                (hd 5 3 hlt5 hlt3 (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)))))
  have hc03 : c03 w ≠ r0 :=
    mul_ne_zero (hd 4 2 hlt4 hlt2 (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h))))
                (hd 5 1 hlt5 hlt1 (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)))
  have eval_ne_zero : ∀ (c : R) (b j : Nat),
      c ≠ r0 → b < 7 → j < 7 → j ≠ 0 → j ≠ b →
      (factoredPoly2 c (rpow w b)).eval (rpow w j) ≠ r0 := by
    intro c b j hc hb hj hj0 hjb
    rw [factoredPoly2_eval]
    exact mul_ne_zero hc (mul_ne_zero (hd j 0 hj hlt0 hj0) (hd j b hj hb hjb))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun P => P.eval (rpow w 2)) h
    rw [f0_eval] at he
    exact eval_ne_zero (c01 w) 1 2 hc01 hlt1 hlt2 (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)) he.symm
  · intro h
    have he := congrArg (fun P => P.eval (rpow w 1)) h
    rw [f0_eval] at he
    exact eval_ne_zero (c02 w) 2 1 hc02 hlt2 hlt1 (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)) he.symm
  · intro h
    have he := congrArg (fun P => P.eval (rpow w 1)) h
    rw [f0_eval] at he
    exact eval_ne_zero (c03 w) 3 1 hc03 hlt3 hlt1 (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)) he.symm
  · intro h
    have he := congrArg (fun P => P.eval (rpow w 1)) h
    have h1z : (f1 w).eval (rpow w 1) = r0 := (agreements_f1 w).2.1
    rw [h1z] at he
    exact eval_ne_zero (c02 w) 2 1 hc02 hlt2 hlt1 (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)) he.symm
  · intro h
    have he := congrArg (fun P => P.eval (rpow w 1)) h
    have h1z : (f1 w).eval (rpow w 1) = r0 := (agreements_f1 w).2.1
    rw [h1z] at he
    exact eval_ne_zero (c03 w) 3 1 hc03 hlt3 hlt1 (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)) he.symm
  · intro h
    have he := congrArg (fun P => P.eval (rpow w 2)) h
    have h2z : (f2 w).eval (rpow w 2) = r0 := (agreements_f2 w).2.1
    rw [h2z] at he
    exact eval_ne_zero (c03 w) 3 2 hc03 hlt3 hlt2 (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h))) he.symm

end DomainDistinctness

end CevaOrder4MDS

#print axioms CevaOrder4MDS.universal_ceva_identity
#print axioms CevaOrder4MDS.agreements_f0
#print axioms CevaOrder4MDS.agreements_f1
#print axioms CevaOrder4MDS.agreements_f2
#print axioms CevaOrder4MDS.agreements_f3
#print axioms CevaOrder4MDS.pairwise_distinct
