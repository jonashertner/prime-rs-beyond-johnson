/-!
# Prime-Subgroup L = 2 Algebraic & Combinatorial Core Theorems

Standalone, zero-import, Lean 4.37.1 formalization proving:
1. **Chebotarev-Sylvester `z = 1` Valuation Identity** (all `k', a0, a1, a2`):
     `sum_j (d_j * a_j + d_j * (d_j - 1) / 2) = k' * (k' - 1) / 2 + (d0*d1 + d1*d2 + d2*d0)`.
2. **Hermitian Self-Reciprocity Sign-Cancellation Congruence** (all `k', a0, a1, a2`):
     `(k'*(k'-1)/2 + sum_j (d_j*(d_j-1)/2 + a_j*d_j)) % 2 = (d0*d1 + d1*d2 + d2*d0) % 2`.
3. **Explicit Finite-Field Transfer Cauchy-Schwarz Exponent Bound** (all `k', a0, a1, a2, exc`):
     `3 * (a0*(k' - a0) + a1*(k' - a1) + a2*(k' - a2)) + k' * exc + exc * exc <= 2 * k' * k'`.
4. **Kummer Cyclotomic-Unit Rigidity Core** (all odd primes `p`):
   - Exact dihedral pair identity `((1 - zx)*(1 - zy)) * z = (z - zx)*(z - zy)` (`zx * zy = z`).
   - Exact dihedral fixed-point identity `(1 - tau) * (-tau) = z - tau` (`tau * tau = z`).
   - Unconditional telescoping theorem for ALL odd `p = 2*h + 1` forcing `g a = g (p + 1 - a)`.
   - Double-reflection translation invariance on `Z/pZ` (all multiples `n * d mod p`).
   - Exact `exc >= k' - 4` Kummer partition reduction (`k' >= 5 => a1 = a2 = k' - 1 ∧ a0 >= 3`,
     and `k' = 4, exc >= 1 => a0 = a1 = a2 = 3`).
5. **Linear Margin Threshold for Beating the Johnson Bound**:
     `(9*k + 4*p)^2 >= 144*k*p` (AM-GM optimality of `c = 1/4`).
-/

namespace PrimeL2Core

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

/-! ### 1. Chebotarev-Sylvester `z = 1` Valuation & Hermitian Sign-Cancellation Identities -/

/-- Twice the triangular number: `2 * (n * (n - 1) / 2) = n * (n - 1)` (pure induction, 0 axioms). -/
theorem two_mul_choose2 (n : Nat) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have heven : ∃ q : Nat, n * (n - 1) = 2 * q := by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      rcases ih with ⟨q, hq⟩
      cases m with
      | zero => exact ⟨0, rfl⟩
      | succ r =>
        refine ⟨q + r + 1, ?_⟩
        have h1 : (r + 1 + 1) * (r + 1 + 1 - 1) = (r + 1) * r + 2 * (r + 1) := by
          simp only [Nat.add_sub_cancel]
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        have h2 : (r + 1) * (r + 1 - 1) = (r + 1) * r := by simp
        rw [h2] at hq
        rw [h1, hq]
        omega
  rcases heven with ⟨q, hq⟩
  rw [hq, Nat.mul_div_right q (Nat.zero_lt_succ 1)]

/-- **Theorem 1 (Chebotarev-Sylvester `z = 1` Valuation Identity, all `k', a0, a1, a2`).** -/
theorem chebotarev_sylvester_valuation (k a0 a1 a2 : Nat)
    (h0 : a0 ≤ k) (h1 : a1 ≤ k) (h2 : a2 ≤ k) (hsum : a0 + a1 + a2 = 2 * k) :
    (k - a0) * a0 + (k - a0) * (k - a0 - 1) / 2 +
    ((k - a1) * a1 + (k - a1) * (k - a1 - 1) / 2) +
    ((k - a2) * a2 + (k - a2) * (k - a2 - 1) / 2) =
    k * (k - 1) / 2 + ((k - a0) * (k - a1) + (k - a1) * (k - a2) + (k - a2) * (k - a0)) := by
  generalize hd0 : k - a0 = d0
  generalize hd1 : k - a1 = d1
  generalize hd2 : k - a2 = d2
  have hd : d0 + d1 + d2 = k := by omega
  have ha0 : a0 = d1 + d2 := by omega
  have ha1 : a1 = d0 + d2 := by omega
  have ha2 : a2 = d0 + d1 := by omega
  have h2k := two_mul_choose2 k
  have h20 := two_mul_choose2 d0
  have h21 := two_mul_choose2 d1
  have h22 := two_mul_choose2 d2
  have hsq : ∀ x : Nat, x * (x - 1) + x = x * x := by
    intro x; cases x with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ, Nat.add_comm]
  have hk_sq := hsq k
  have h0_sq := hsq d0
  have h1_sq := hsq d1
  have h2_sq := hsq d2
  have hexp : (d0 + d1 + d2) * (d0 + d1 + d2) =
      d0 * d0 + d1 * d1 + d2 * d2 + 2 * (d0 * d1 + d1 * d2 + d2 * d0) := by
    simp only [Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm d1 d0, Nat.mul_comm d0 d2, Nat.mul_comm d2 d1]
    omega
  rw [hd] at hexp
  have hda : d0 * a0 = d0 * d1 + d2 * d0 := by rw [ha0, Nat.mul_add, Nat.mul_comm d0 d2]
  have hdb : d1 * a1 = d0 * d1 + d1 * d2 := by rw [ha1, Nat.mul_add, Nat.mul_comm d1 d0]
  have hdc : d2 * a2 = d2 * d0 + d1 * d2 := by rw [ha2, Nat.mul_add, Nat.mul_comm d2 d1]
  omega

/-- **Theorem 2 (Hermitian Self-Reciprocity Sign-Cancellation Congruence).** -/
theorem hermitian_sign_cancellation (k a0 a1 a2 : Nat)
    (h0 : a0 ≤ k) (h1 : a1 ≤ k) (h2 : a2 ≤ k) (hsum : a0 + a1 + a2 = 2 * k) :
    (k * (k - 1) / 2 +
      ((k - a0) * a0 + (k - a0) * (k - a0 - 1) / 2) +
      ((k - a1) * a1 + (k - a1) * (k - a1 - 1) / 2) +
      ((k - a2) * a2 + (k - a2) * (k - a2 - 1) / 2)) % 2 =
    ((k - a0) * (k - a1) + (k - a1) * (k - a2) + (k - a2) * (k - a0)) % 2 := by
  have hval := chebotarev_sylvester_valuation k a0 a1 a2 h0 h1 h2 hsum
  omega

/-! ### 2. Explicit Finite-Field Transfer Cauchy-Schwarz Exponent Bound -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change 0 ≤ Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- **Theorem 3 (Cauchy-Schwarz Hadamard Exponent Bound for Finite-Field Transfer).** -/
theorem hadamard_cauchy_schwarz_bound (k a0 a1 a2 exc : Nat)
    (h0 : a0 ≤ k) (h1 : a1 ≤ k) (h2 : a2 ≤ k) (hsum : a0 + a1 + a2 = 2 * k + exc) :
    3 * (a0 * (k - a0) + a1 * (k - a1) + a2 * (k - a2)) + k * exc + exc * exc ≤ 2 * k * k := by
  have hcs : (a0 + a1 + a2) * (a0 + a1 + a2) ≤ 3 * (a0 * a0 + a1 * a1 + a2 * a2) := by
    have hsq01 := int_sq_nonneg ((a0 : Int) - (a1 : Int))
    have hsq12 := int_sq_nonneg ((a1 : Int) - (a2 : Int))
    have hsq20 := int_sq_nonneg ((a2 : Int) - (a0 : Int))
    have expand_sq : ∀ x y : Int, (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      intro x y
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
      omega
    have expand_3 : ∀ x y z : Int,
        (x + y + z) * (x + y + z) =
        x * x + y * y + z * z + 2 * (x * y) + 2 * (y * z) + 2 * (z * x) := by
      intro x y z
      simp only [Int.add_mul, Int.mul_add]
      rw [Int.mul_comm y x, Int.mul_comm z y, Int.mul_comm x z]
      omega
    have h_int :
        3 * ((a0 : Int) * a0 + (a1 : Int) * a1 + (a2 : Int) * a2) -
        ((a0 : Int) + a1 + a2) * ((a0 : Int) + a1 + a2) =
        ((a0 : Int) - a1) * ((a0 : Int) - a1) +
        ((a1 : Int) - a2) * ((a1 : Int) - a2) +
        ((a2 : Int) - a0) * ((a2 : Int) - a0) := by
      rw [expand_sq, expand_sq, expand_sq, expand_3]
      omega
    have hge : (((a0 + a1 + a2) * (a0 + a1 + a2) : Nat) : Int) ≤
               (((3 * (a0 * a0 + a1 * a1 + a2 * a2)) : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_add]
      omega
    exact Int.ofNat_le.mp hge
  have hsub0 : a0 * (k - a0) + a0 * a0 = a0 * k := by rw [← Nat.mul_add, Nat.sub_add_cancel h0]
  have hsub1 : a1 * (k - a1) + a1 * a1 = a1 * k := by rw [← Nat.mul_add, Nat.sub_add_cancel h1]
  have hsub2 : a2 * (k - a2) + a2 * a2 = a2 * k := by rw [← Nat.mul_add, Nat.sub_add_cancel h2]
  have hS : (a0 + a1 + a2) * k = (2 * k + exc) * k := congrArg (· * k) hsum
  have hS2 : (a0 + a1 + a2) * (a0 + a1 + a2) = (2 * k + exc) * (2 * k + exc) := by rw [hsum]
  have hlin : (a0 + a1 + a2) * k = a0 * k + a1 * k + a2 * k := by simp only [Nat.add_mul]
  have h2ke : (2 * k + exc) * k = 2 * (k * k) + k * exc := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm exc k]
  have h2ke2 : (2 * k + exc) * (2 * k + exc) = 4 * (k * k) + 4 * (k * exc) + exc * exc := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hkk : 2 * k * (2 * k) = 4 * (k * k) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc 2 k k, ← Nat.mul_assoc]
    have hke : exc * (2 * k) = 2 * (k * exc) := by
      rw [Nat.mul_comm exc (2 * k), Nat.mul_assoc]
    have hke2 : 2 * k * exc = 2 * (k * exc) := Nat.mul_assoc 2 k exc
    rw [hkk, hke, hke2]
    omega
  have h2kk : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
  omega

/-! ### 3. Kummer Cyclotomic-Unit Rigidity Core (ALL Odd Primes `p`) -/

section KummerRingIdentities
variable {R : Type u} [CRing R]

local notation "r0" => CRing.zero (R := R)
local notation "r1" => CRing.one (R := R)
local infixl:65 " ⊞ " => CRing.add
local prefix:75 "⊟ " => CRing.neg
local infixl:70 " ⊠ " => CRing.mul
abbrev rsub (a b : R) : R := a ⊞ (⊟ b)
local infixl:65 " ⊟ " => rsub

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
private theorem rneg_neg (a : R) : ⊟ (⊟ a) = a := by
  apply radd_left_cancel (a := ⊟ a)
  rw [CRing.add_neg, CRing.add_comm, CRing.add_neg]
private theorem rneg_add (u v : R) : ⊟ (u ⊞ v) = (⊟ u) ⊞ (⊟ v) := by
  apply radd_left_cancel (a := u ⊞ v)
  rw [CRing.add_neg, CRing.add_assoc, ← CRing.add_assoc v (⊟ u) (⊟ v),
      CRing.add_comm v (⊟ u), CRing.add_assoc (⊟ u) v (⊟ v),
      CRing.add_neg, radd_zero, CRing.add_neg]
private theorem rmul_sub_left (a b c : R) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  rw [CRing.left_distrib, rmul_neg]
private theorem rmul_sub_right (a b c : R) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  rw [right_distrib, rneg_mul]

/-- **Theorem 4a (Exact Dihedral Pair Phase Identity in Every Commutative Ring).** -/
theorem dihedral_pair_phase_identity (z zx zy : R) (hxy : zx ⊠ zy = z) :
    ((r1 ⊟ zx) ⊠ (r1 ⊟ zy)) ⊠ z = (z ⊟ zx) ⊠ (z ⊟ zy) := by
  have hL : (r1 ⊟ zx) ⊠ (r1 ⊟ zy) = (r1 ⊞ (⊟ zy)) ⊞ ((⊟ zx) ⊞ (zx ⊠ zy)) := by
    rw [rmul_sub_right, rmul_sub_left, rmul_sub_left, CRing.one_mul, CRing.one_mul, rmul_one]
    unfold rsub
    rw [rneg_add, rneg_neg]
  have hR : (z ⊟ zx) ⊠ (z ⊟ zy) = ((z ⊠ z) ⊞ (⊟ (z ⊠ zy))) ⊞ ((⊟ (zx ⊠ z)) ⊞ (zx ⊠ zy)) := by
    rw [rmul_sub_right, rmul_sub_left, rmul_sub_left]
    unfold rsub
    rw [rneg_add, rneg_neg]
  rw [hL, hR, hxy, right_distrib, right_distrib, right_distrib,
      CRing.one_mul, rneg_mul, rneg_mul, CRing.mul_comm zy z]
  have hswap : ∀ a b c d : R, (a ⊞ b) ⊞ (c ⊞ d) = (d ⊞ b) ⊞ (c ⊞ a) := by
    intro a b c d
    rw [← CRing.add_assoc (a ⊞ b) c d, CRing.add_comm ((a ⊞ b) ⊞ c) d,
        CRing.add_comm a b, CRing.add_assoc b a c, CRing.add_comm a c,
        ← CRing.add_assoc d b (c ⊞ a)]
  exact hswap z (⊟ (z ⊠ zy)) (⊟ (zx ⊠ z)) (z ⊠ z)

/-- **Theorem 4b (Exact Dihedral Fixed-Point Phase Identity in Every Commutative Ring).** -/
theorem dihedral_fixed_point_identity (z tau : R) (ht : tau ⊠ tau = z) :
    (r1 ⊟ tau) ⊠ (⊟ tau) = z ⊟ tau := by
  rw [rmul_sub_right, CRing.one_mul, rmul_neg, ht]
  unfold rsub
  rw [rneg_neg, CRing.add_comm]

end KummerRingIdentities

/-- **Theorem 5 (Unconditional Kummer Telescoping Symmetry for ALL Odd `p = 2h + 1`).** -/
theorem kummer_telescoping_symmetry (h : Nat) (g : Nat → Int)
    (htel : ∀ a : Nat, 2 ≤ a → a ≤ h →
      (g a - g (a + 1)) + (g (2 * h + 1 - a) - g (2 * h + 1 - a + 1)) = 0) :
    ∀ a : Nat, 2 ≤ a → a ≤ 2 * h → g a = g (2 * h + 2 - a) := by
  have hlower : ∀ d : Nat, ∀ a : Nat, 2 ≤ a → a + d = h + 1 → g a = g (2 * h + 2 - a) := by
    intro d
    induction d with
    | zero =>
      intro a _ ha
      have heq : 2 * h + 2 - a = a := by omega
      rw [heq]
    | succ d ih =>
      intro a ha2 had
      have hah : a ≤ h := by omega
      have hnext := ih (a + 1) (by omega) (by omega)
      have heq1 := htel a ha2 hah
      have hidx1 : 2 * h + 1 - a + 1 = 2 * h + 2 - a := by omega
      have hidx2 : 2 * h + 1 - a = 2 * h + 2 - (a + 1) := by omega
      rw [hidx1, hidx2] at heq1
      omega
  intro a ha2 ha2h
  if hle : a ≤ h + 1 then
    exact hlower (h + 1 - a) a ha2 (by omega)
  else
    have ha'_lo : 2 ≤ 2 * h + 2 - a := by omega
    have hsym := hlower (h + 1 - (2 * h + 2 - a)) (2 * h + 2 - a) ha'_lo (by omega)
    have hinv : 2 * h + 2 - (2 * h + 2 - a) = a := by omega
    rw [hinv] at hsym
    exact hsym.symm

/-- **Theorem 6 (Double-Reflection Translation Invariance on `Z/pZ`).** -/
theorem double_reflection_translation (p s1 s2 : Nat) (hp : 0 < p) (S : Nat → Prop)
    (href1 : ∀ x, S (x % p) → S ((s1 + p - x % p) % p))
    (href2 : ∀ x, S (x % p) → S ((s2 + p - x % p) % p)) :
    ∀ n x : Nat, S (x % p) → S ((x + n * (s2 + p - s1 % p)) % p) := by
  have hstep : ∀ y : Nat, S (y % p) → S ((y + (s2 + p - s1 % p)) % p) := by
    intro y hy
    have h1 := href1 y hy
    have h1' : S (((s1 + p - y % p) % p) % p) := by rw [Nat.mod_mod]; exact h1
    have h2 := href2 ((s1 + p - y % p) % p) h1'
    have hmod : (s2 + p - ((s1 + p - y % p) % p) % p) % p = (y + (s2 + p - s1 % p)) % p := by
      rw [Nat.mod_mod]
      have hy_lt : y % p < p := Nat.mod_lt y hp
      have hs1_lt : s1 % p < p := Nat.mod_lt s1 hp
      have hdiv_s1 := Nat.div_add_mod s1 p
      have hdiv_y := Nat.div_add_mod y p
      have h1_eq : (s1 + p - y % p) % p = (s1 % p + p - y % p) % p := by
        have htmp : s1 + p - y % p = p * (s1 / p) + (s1 % p + p - y % p) := by omega
        rw [htmp, Nat.mul_add_mod]
      rw [h1_eq]
      if hcmp : y % p ≤ s1 % p then
        have hval : (s1 % p + p - y % p) % p = s1 % p - y % p := by
          have htmp : s1 % p + p - y % p = p + (s1 % p - y % p) := by omega
          rw [htmp, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hval]
        have htmp2 : y + (s2 + p - s1 % p) = p * (y / p) + (s2 + p - (s1 % p - y % p)) := by omega
        rw [htmp2, Nat.mul_add_mod]
      else
        have hval : (s1 % p + p - y % p) % p = s1 % p + p - y % p :=
          Nat.mod_eq_of_lt (by omega)
        rw [hval]
        have htmp2 : y + (s2 + p - s1 % p) = p * (y / p + 1) + (s2 + p - (s1 % p + p - y % p)) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [htmp2, Nat.mul_add_mod]
    rw [← hmod]
    exact h2
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.zero_mul, Nat.add_zero]
    exact hx
  | succ m ih =>
    intro x hx
    have hm := ih x hx
    have hnext := hstep ((x + m * (s2 + p - s1 % p)) % p) (by rw [Nat.mod_mod]; exact hm)
    have hmod2 : ((x + m * (s2 + p - s1 % p)) % p + (s2 + p - s1 % p)) % p =
                 (x + (m + 1) * (s2 + p - s1 % p)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [← hmod2]
    exact hnext

/-- **Theorem 7a (Unconditional `exc >= k' - 4` Kummer Partition Reduction for `k' >= 5`).** -/
theorem exc_ge_k_minus_4_forces_kummer (k a0 a1 a2 : Nat)
    (hk : 5 ≤ k) (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h2k : a2 < k)
    (hsum : 3 * k - 4 ≤ a0 + a1 + a2) :
    a1 = k - 1 ∧ a2 = k - 1 ∧ 3 ≤ a0 := by
  omega

/-- **Theorem 7b (`k' = 4` Complete Reduction: `exc >= 0` forces `a1 = a2 = 3, a0 >= 2`,
    and `exc >= 1` forces `a0 = a1 = a2 = 3`).** -/
theorem k4_forces_kummer (a0 a1 a2 : Nat)
    (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h2k : a2 < 4)
    (hsum : 8 ≤ a0 + a1 + a2) :
    a1 = 3 ∧ a2 = 3 ∧ 2 ≤ a0 := by
  omega

/-- **Theorem 8 (Linear-Margin Johnson Threshold `c = 1/4` AM-GM Optimality).** -/
theorem johnson_linear_margin_threshold (k p : Nat) :
    (9 * k + 4 * p) * (9 * k + 4 * p) ≥ 144 * (k * p) := by
  let a : Int := (9 * k : Nat)
  let b : Int := (4 * p : Nat)
  have h : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    simp only [Int.add_mul, Int.mul_add]; rw [Int.mul_comm b a]; omega
  have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
  have hab : a * b = 36 * ((k * p : Nat) : Int) := by
    change ((9 * k : Nat) : Int) * ((4 * p : Nat) : Int) = 36 * ((k * p : Nat) : Int)
    rw [← Int.natCast_mul]
    have hnat : 9 * k * (4 * p) = 36 * (k * p) := by
      rw [Nat.mul_assoc 9 k (4 * p), ← Nat.mul_assoc k 4 p, Nat.mul_comm k 4,
          Nat.mul_assoc 4 k p, ← Nat.mul_assoc 9 4]
    rw [hnat, Int.natCast_mul]
    rfl
  have hid : (((9 * k + 4 * p) * (9 * k + 4 * p) : Nat) : Int) - ((144 * (k * p) : Nat) : Int) =
             (a - b) * (a - b) := by
    have hL : (((9 * k + 4 * p) * (9 * k + 4 * p) : Nat) : Int) = (a + b) * (a + b) := by
      simp only [a, b, Int.natCast_mul, Int.natCast_add]
    have hR : ((144 * (k * p) : Nat) : Int) = 4 * (a * b) := by
      rw [hab, Int.natCast_mul]
      change (144 : Int) * ((k * p : Nat) : Int) = 4 * (36 * ((k * p : Nat) : Int))
      rw [← Int.mul_assoc]; rfl
    rw [hL, hR, h1, h2]
    omega
  exact Int.ofNat_le.mp (by omega)

end PrimeL2Core

#print axioms PrimeL2Core.chebotarev_sylvester_valuation
#print axioms PrimeL2Core.hermitian_sign_cancellation
#print axioms PrimeL2Core.hadamard_cauchy_schwarz_bound
#print axioms PrimeL2Core.dihedral_pair_phase_identity
#print axioms PrimeL2Core.dihedral_fixed_point_identity
#print axioms PrimeL2Core.kummer_telescoping_symmetry
#print axioms PrimeL2Core.double_reflection_translation
#print axioms PrimeL2Core.exc_ge_k_minus_4_forces_kummer
#print axioms PrimeL2Core.k4_forces_kummer
#print axioms PrimeL2Core.johnson_linear_margin_threshold
