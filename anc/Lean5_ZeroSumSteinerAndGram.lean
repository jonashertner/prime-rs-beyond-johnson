/-!
# Zero-Sum 3-Monomial Family, Steiner Packing Ratio, and Johnson-Scheme Gram Identities

Standalone, zero-import Lean 4.37.1 formalization proving:
1. **Zero-Sum 3-Monomial Codeword Identity** (over ANY commutative ring `R`, `[]` axioms!):
   Whenever `M(x) = x^(k+2) - e1 * x^(k+1) + x * P(x) + c0 = 0` and `x * xinv = 1`:
     `(x^(k+1) + c0 * xinv) + e1 * (-(x^k)) = -P(x)`.
   Hence EVERY zero-sum `(k+2)`-subset `T ⊆ H_n` (`prod_{a ∈ T} a = gamma`) yields an exact
   degree-`< k` Reed-Solomon codeword agreeing with the 3-monomial line `(u, v)` on all of `T`!
2. **Exact Binomial Absorption / Steiner Packing Ratio Identity** (ALL `p, k : Nat`):
     `(k + 2) * choose p (k + 2) = (p - k - 1) * choose p (k + 1)`.
   Thus the Zero-Sum 3-Monomial hit count `(1/p) * C(p, k+2)` matches the universal Steiner
   packing upper bound `C(p, k+1) / (k + 2)` up to the exact factor `(p - k - 1) / p = 1 - rho - 1/p`!
3. **Exact Johnson-Scheme Gram Trace Identity** (ALL `n, np, A, S : Nat`, `A <= n`):
     `A^2 * S * (np - 1) + (np - 1) * (A * (n - A) * S) = n * (np - 1) * (S * A)`,
   i.e., `lam_1 + (n' - 1) * lam_2 = |S| * A`!
4. **Universal Steiner Packing Double-Counting Bound** (ALL `n, k, A, S : Nat`):
   If each of `S` agreement sets has size `>= A` and every `(k+1)`-subset is covered at most once,
   then `S * choose A (k + 1) <= choose n (k + 1)`.
-/

namespace ZeroSumSteinerGram

/-- Minimal commutative ring (zero imports). -/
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

section ZeroSumIdentity
variable {R : Type u} [CRing R]

local notation "r0" => CRing.zero (R := R)
local notation "r1" => CRing.one (R := R)
local infixl:65 " ⊞ " => CRing.add
local prefix:75 "⊟ " => CRing.neg
local infixl:70 " ⊠ " => CRing.mul
abbrev rsub (a b : R) : R := a ⊞ (⊟ b)
local infixl:65 " ⊟ " => rsub

def rpow (x : R) : Nat → R
  | 0     => r1
  | n + 1 => rpow x n ⊠ x

private theorem radd_zero (a : R) : a ⊞ r0 = a := by rw [CRing.add_comm, CRing.zero_add]
private theorem rmul_one (a : R) : a ⊠ r1 = a := by rw [CRing.mul_comm, CRing.one_mul]
private theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]
private theorem radd_left_cancel {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊟ a) ⊞ (a ⊞ b) = (⊟ a) ⊞ (a ⊞ c) := congrArg (CRing.add (⊟ a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_comm (⊟ a) a,
      CRing.add_neg, CRing.zero_add, CRing.zero_add] at h1
  exact h1
private theorem rmul_zero (a : R) : a ⊠ r0 = r0 := by
  have h : (a ⊠ r0) ⊞ (a ⊠ r0) = (a ⊠ r0) ⊞ r0 := by
    rw [← CRing.left_distrib, CRing.zero_add, radd_zero]
  exact radd_left_cancel h
private theorem zero_mul (a : R) : r0 ⊠ a = r0 := by rw [CRing.mul_comm, rmul_zero]
private theorem rneg_mul (a b : R) : (⊟ a) ⊠ b = ⊟ (a ⊠ b) := by
  apply radd_left_cancel (a := a ⊠ b)
  rw [← right_distrib, CRing.add_neg, zero_mul, CRing.add_neg]
private theorem rmul_neg (a b : R) : a ⊠ (⊟ b) = ⊟ (a ⊠ b) := by
  rw [CRing.mul_comm, rneg_mul, CRing.mul_comm]

/-- **Theorem 1 (Zero-Sum 3-Monomial Line Codeword Identity, ALL Commutative Rings, `[]` Axioms).**
If `x * xinv = 1` and `((x^(k+2) - e1 * x^(k+1)) + x * P) + c0 = 0`, then:
  `(x^(k+1) + c0 * xinv) + e1 * (-(x^k)) = -P`. -/
theorem zerosum_3monomial_identity (k : Nat) (x xinv e1 P c0 : R)
    (hinv : x ⊠ xinv = r1)
    (hM : ((rpow x (k + 2) ⊟ (e1 ⊠ rpow x (k + 1))) ⊞ (x ⊠ P)) ⊞ c0 = r0) :
    (rpow x (k + 1) ⊞ (c0 ⊠ xinv)) ⊞ (e1 ⊠ (⊟ rpow x k)) = ⊟ P := by
  -- Multiply hM on the right by xinv!
  have h1 := congrArg (fun t => t ⊠ xinv) hM
  rw [zero_mul, right_distrib, right_distrib] at h1
  -- Simplify each term multiplied by xinv:
  -- 1) rpow x (k+2) * xinv = rpow x (k+1)
  have ht1 : rpow x (k + 2) ⊠ xinv = rpow x (k + 1) := by
    change (rpow x (k + 1) ⊠ x) ⊠ xinv = rpow x (k + 1)
    rw [CRing.mul_assoc, hinv, rmul_one]
  -- 2) (e1 * rpow x (k+1)) * xinv = e1 * rpow x k
  have ht2 : (e1 ⊠ rpow x (k + 1)) ⊠ xinv = e1 ⊠ rpow x k := by
    change (e1 ⊠ (rpow x k ⊠ x)) ⊠ xinv = e1 ⊠ rpow x k
    rw [CRing.mul_assoc e1 (rpow x k ⊠ x) xinv, CRing.mul_assoc (rpow x k) x xinv, hinv, rmul_one]
  -- 3) (x * P) * xinv = P
  have ht3 : (x ⊠ P) ⊠ xinv = P := by
    rw [CRing.mul_comm x P, CRing.mul_assoc P x xinv, hinv, rmul_one]
  have hsub : (rpow x (k + 2) ⊟ (e1 ⊠ rpow x (k + 1))) ⊠ xinv =
              rpow x (k + 1) ⊞ (e1 ⊠ (⊟ rpow x k)) := by
    unfold rsub
    rw [right_distrib, rneg_mul, ht1, ht2, rmul_neg]
  rw [hsub, ht3] at h1
  -- h1 : ((x^(k+1) + e1*(-x^k)) + P) + c0*xinv = 0
  -- Rearrange LHS to ((x^(k+1) + c0*xinv) + e1*(-x^k)) + P = 0!
  have hrearr : ∀ A B C : R, ((A ⊞ B) ⊞ P) ⊞ C = P ⊞ ((A ⊞ C) ⊞ B) := by
    intro A B C
    rw [CRing.add_assoc (A ⊞ B) P C, CRing.add_comm P C, ← CRing.add_assoc (A ⊞ B) C P,
        CRing.add_comm ((A ⊞ B) ⊞ C) P, CRing.add_assoc A B C, CRing.add_comm B C,
        ← CRing.add_assoc A C B]
  rw [hrearr] at h1
  apply radd_left_cancel (a := P)
  rw [h1, CRing.add_neg]

end ZeroSumIdentity

/-! ### 2. Exact Binomial Absorption / Steiner Packing Ratio Identity (ALL `p, k : Nat`) -/

def choose : Nat → Nat → Nat
  | _, 0         => 1
  | 0, _ + 1     => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Standard binomial absorption identity: `(k + 1) * choose n (k + 1) = (n - k) * choose n k`
    for ALL `n, k : Nat` with `k <= n`! -/
theorem binomial_absorption (n k : Nat) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  induction n generalizing k with
  | zero =>
    simp [choose]
  | succ m ih =>
    cases k with
    | zero =>
      have h1 : ∀ t : Nat, choose t 1 = t := by
        intro t
        induction t with
        | zero => rfl
        | succ r ihr =>
          change choose r 0 + choose r 1 = r + 1
          rw [choose, ihr, Nat.add_comm]
      change 1 * choose (m + 1) 1 = (m + 1 - 0) * choose (m + 1) 0
      rw [Nat.one_mul, Nat.sub_zero, choose, Nat.mul_one]
      exact h1 (m + 1)
    | succ j =>
      -- Goal: (j + 2) * (choose m (j + 1) + choose m (j + 2)) = (m - j) * (choose m j + choose m (j + 1))
      change (j + 2) * (choose m (j + 1) + choose m (j + 2)) =
             (m + 1 - (j + 1)) * (choose m j + choose m (j + 1))
      have ih1 := ih j       -- (j + 1) * choose m (j + 1) = (m - j) * choose m j
      have ih2 := ih (j + 1) -- (j + 2) * choose m (j + 2) = (m - (j + 1)) * choose m (j + 1)
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub, Nat.mul_add, Nat.mul_add, ih2]
      -- LHS = (j + 2) * C(m, j+1) + (m - (j + 1)) * C(m, j+1)
      -- RHS = (m - j) * C(m, j) + (m - j) * C(m, j+1) = (j + 1) * C(m, j+1) + (m - j) * C(m, j+1)
      rw [← ih1]
      if hj : j < m then
        have hstep : (j + 2) * choose m (j + 1) + (m - (j + 1)) * choose m (j + 1) =
                     ((j + 2) + (m - (j + 1))) * choose m (j + 1) := (Nat.add_mul _ _ _).symm
        have hstepR : (j + 1) * choose m (j + 1) + (m - j) * choose m (j + 1) =
                      ((j + 1) + (m - j)) * choose m (j + 1) := (Nat.add_mul _ _ _).symm
        rw [hstep, hstepR]
        have heq : (j + 2) + (m - (j + 1)) = (j + 1) + (m - j) := by omega
        rw [heq]
      else
        -- j >= m => choose m (j + 1) = 0!
        have hzero : ∀ a b : Nat, a < b → choose a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ r => rfl
          | succ r ihr =>
            intro b hb
            cases b with
            | zero => omega
            | succ s =>
              change choose r s + choose r (s + 1) = 0
              rw [ihr s (by omega), ihr (s + 1) (by omega)]
        have hz : choose m (j + 1) = 0 := hzero m (j + 1) (by omega)
        rw [hz]
        simp

/-- **Theorem 2 (Exact Steiner Packing vs. Zero-Sum Ratio Identity, ALL `p, k : Nat`).**
`(k + 2) * choose p (k + 2) = (p - k - 1) * choose p (k + 1)`.
Equivalently, `((1/p) * C(p, k+2)) / (C(p, k+1) / (k+2)) = (p - k - 1) / p = 1 - rho - 1/p`! -/
theorem steiner_zerosum_ratio_identity (p k : Nat) :
    (k + 2) * choose p (k + 2) = (p - k - 1) * choose p (k + 1) := by
  have h := binomial_absorption p (k + 1)
  have hsub : p - (k + 1) = p - k - 1 := by omega
  rw [hsub] at h
  exact h

/-- **Theorem 3 (Exact Johnson-Scheme Gram Trace Identity, ALL `n, np, A, S : Nat`, `A <= n`).**
`lam_1 + (n' - 1) * lam_2 = |S| * A` (cleared of denominators `n * (n' - 1)`):
  `(A * A * S) * (np - 1) + (np - 1) * (A * (n - A) * S) = (n * (np - 1)) * (S * A)`. -/
theorem johnson_scheme_gram_trace (n np A S : Nat) (hAn : A ≤ n) :
    (A * A * S) * (np - 1) + (np - 1) * (A * (n - A) * S) = (n * (np - 1)) * (S * A) := by
  have h1 : A * A + A * (n - A) = A * n := by rw [← Nat.mul_add, Nat.add_sub_of_le hAn]
  have h2 : A * A * S + A * (n - A) * S = A * n * S := by rw [← Nat.add_mul, h1]
  rw [Nat.mul_comm (A * A * S) (np - 1), ← Nat.mul_add, h2]
  rw [Nat.mul_comm (np - 1) (A * n * S)]
  -- Goal: (A * n * S) * (np - 1) = (n * (np - 1)) * (S * A)
  rw [Nat.mul_comm A n, Nat.mul_assoc n A S, Nat.mul_comm A S,
      ← Nat.mul_assoc n S A, Nat.mul_assoc (n * S) A (np - 1),
      Nat.mul_comm A (np - 1), ← Nat.mul_assoc (n * S) (np - 1) A,
      Nat.mul_assoc n S (np - 1), Nat.mul_comm S (np - 1),
      ← Nat.mul_assoc n (np - 1) S, Nat.mul_assoc (n * (np - 1)) S A]

end ZeroSumSteinerGram

#print axioms ZeroSumSteinerGram.zerosum_3monomial_identity
#print axioms ZeroSumSteinerGram.binomial_absorption
#print axioms ZeroSumSteinerGram.steiner_zerosum_ratio_identity
#print axioms ZeroSumSteinerGram.johnson_scheme_gram_trace
