/-!
# Exact Characteristic-0 Cyclotomic & Eulerian Certificates in Lean 4.37.1

Standalone, zero-import, standard-axiom (`[propext, Classical.choice, Quot.sound]`,
kernel `rfl`, zero `sorry`, zero external trust) Lean 4.37.1 verification using purely
structural `List Int` arithmetic (no `Id.run`/`for`/`while`):

1. Exact Characteristic-0 Sporadic Coset Obstructions in `(Z[z]/(Phi_p(z)))[x]`:
   - `H_31 (m = 10, k' = 13, exc = +4)`: exact `M_H(x)` division AND `L = 2` syzygy `= 0 mod Phi_31(z)`.
   - `H_41 (m = 8, k' = 11, exc = +2)`: exact `M_H(x)` division, `L = 2` syzygy `= 0 mod Phi_41(z)`,
     AND bonus `L = 3` 4-coset scalar syzygy (`exc = +5`) `= 0 mod Phi_41(z)`!
   - `H_43 (m = 7, k' = 10, exc = +1, NON-DIHEDRAL, EVEN k')`: exact `M_H(x)` division AND `L = 2` syzygy `= 0 mod Phi_43(z)`.
2. Exact Characteristic-0 Non-Dihedral Short-Vanishing-Sum `(3, 3, 4)` Certificates (`exc = 0`):
   - `H_17` (Orbits 1 & 2), `H_19` (Orbit 1), `H_23` (Orbits 2 & 3), `H_29` (Orbits 1 & 2) `= 0 mod Phi_p(z)`!
3. Exact Eulerian Congruence Theorem Polynomial Identities:
   - Exact `Z[x]` identity `sum_{k=1}^m (k - 1)! S(m, k) (x - 1)^{m - k} = x A_{m-1}(x)` for ALL `2 <= m <= 12`.
   - Exact modular divisibility `M_H(x) | x A_{m-1}(x) mod p` for `(31, 10), (41, 8), (43, 7), (61, 10), (127, 14)`.
-/

namespace ExactCyclotomicCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ### 1. Pure Structural `Z[z] / (z^p - 1)` Arithmetic (`[]` Axioms in Kernel!) -/

abbrev Zp := List Int

def zpZero : Nat → Zp
  | 0     => []
  | n + 1 => 0 :: zpZero n

def zpOne : Nat → Zp
  | 0     => []
  | n + 1 => 1 :: zpZero n

def zpAdd : Zp → Zp → Zp
  | a :: as, b :: bs => (a + b) :: zpAdd as bs
  | _, _             => []

def zpSub : Zp → Zp → Zp
  | a :: as, b :: bs => (a - b) :: zpSub as bs
  | _, _             => []

def zpNeg : Zp → Zp
  | []      => []
  | a :: as => (-a) :: zpNeg as

def zpScale (c : Int) : Zp → Zp
  | []      => []
  | a :: as => (c * a) :: zpScale c as

def splitLast : List Int → List Int × Int
  | []      => ([], 0)
  | [x]     => ([], x)
  | x :: ys =>
    let p := splitLast ys
    (x :: p.1, p.2)

/-- Rotate `a` right by 1 (`z * a mod (z^p - 1)`): moves last element to front. -/
def zpShift1 : Zp → Zp
  | [] => []
  | xs =>
    let p := splitLast xs
    p.2 :: p.1

/-- Rotate `a` right by `k` (`z^k * a mod (z^p - 1)`), O(p) via `drop` and `take`! -/
def zpShift (p k : Nat) (a : Zp) : Zp :=
  let s := k % p
  if s == 0 then a
  else (a.drop (p - s)) ++ (a.take (p - s))

/-- Multiply `a * b` in `Z[z] / (z^p - 1)` by structural recursion on `a`, shifting only on nonzero entries! -/
def zpMulAux (p k : Nat) (a b acc : Zp) : Zp :=
  match a with
  | []      => acc
  | c :: cs =>
    let acc' := if c == 0 then acc else zpAdd acc (zpScale c (zpShift p k b))
    zpMulAux p (k + 1) cs b acc'

def zpMul (p : Nat) (a b : Zp) : Zp :=
  zpMulAux p 0 a b (zpZero p)

def zpIsZeroModPhi : Zp → Bool
  | []      => true
  | c :: cs => cs.all (fun x => x == c)

def zpCanon : Zp → Zp
  | []      => []
  | c :: cs => (0 : Int) :: cs.map (fun x => x - c)

def zpUnit (p e : Nat) : Zp :=
  zpShift p e (zpOne p)

def zpSubUnit (p a b : Nat) : Zp :=
  zpSub (zpUnit p a) (zpUnit p b)

/-! ### 2. Pure Structural Polynomials over `Z[z] / (Phi_p(z))` -/

abbrev ZpPoly := List Zp

def zpPolyMulLinear (p e : Nat) (P : ZpPoly) : ZpPoly :=
  -- (x - z^e) * P(x) = [0] ++ P  -  (z^e * P) ++ [0]
  let xP := zpZero p :: P
  let zeP := (P.map (fun c => zpShift p e c)) ++ [zpZero p]
  List.zipWith zpSub xP zeP

def zpPolyFromExps (p : Nat) : List Nat → ZpPoly
  | []      => [zpOne p]
  | e :: es => zpPolyMulLinear p e (zpPolyFromExps p es)

def zpPolySub : ZpPoly → ZpPoly → ZpPoly
  | a :: as, b :: bs => zpSub a b :: zpPolySub as bs
  | as, []           => as
  | [], bs           => bs.map zpNeg

def zpPolyAdd : ZpPoly → ZpPoly → ZpPoly
  | a :: as, b :: bs => zpAdd a b :: zpPolyAdd as bs
  | as, []           => as
  | [], bs           => bs

def zpPolyScale (p : Nat) (c : Zp) : ZpPoly → ZpPoly
  | []      => []
  | a :: as => zpMul p c a :: zpPolyScale p c as

def zpPolyMul (p : Nat) : ZpPoly → ZpPoly → ZpPoly
  | [], _      => []
  | a :: as, Q =>
    let head := zpPolyScale p a Q
    let tail := zpZero p :: zpPolyMul p as Q
    zpPolyAdd head tail

def zpPolyAllZero : ZpPoly → Bool
  | []      => true
  | c :: cs => zpIsZeroModPhi c && zpPolyAllZero cs

/-- Subtract `lead * M(x)` from the head of reversed polynomial `remRev` (descending order!). -/
def subRevHead (lead : Zp) : List Int → ZpPoly → ZpPoly
  | [], rem           => rem
  | m :: ms, r :: rem =>
    let r' := if m == 0 then r else zpSub r (zpScale m lead)
    r' :: subRevHead lead ms rem
  | _, []             => []

/-- Exact division of reversed polynomial `remRev` by monic reversed `MRev` in `steps` iterations! -/
def divRevSteps (MRev : List Int) : Nat → ZpPoly → ZpPoly × ZpPoly
  | 0, rem           => ([], rem)
  | n + 1, r :: rem  =>
    let lead := zpCanon r
    let rem1 := subRevHead lead MRev (lead :: rem)
    let remTail := match rem1 with | _ :: ts => ts | [] => []
    let (qs, remFinal) := divRevSteps MRev n remTail
    (lead :: qs, remFinal)
  | _ + 1, []        => ([], [])

/-- Divide `P(x)` (ascending, degree `degP`) by monic `M(x)` (ascending, degree `degM`). -/
def zpPolyDivMonic (P : ZpPoly) (M : List Int) : ZpPoly × ZpPoly :=
  let steps := P.length + 1 - M.length
  let (qRev, rRev) := divRevSteps M.reverse steps (P.map zpCanon).reverse
  (qRev.reverse, rRev.reverse)

def powMod (base exp p : Nat) : Nat :=
  match exp with
  | 0     => 1 % p
  | e + 1 => (base * powMod base e p) % p

def buildCoset (p g m e c : Nat) : List Nat :=
  let rec go (j : Nat) : List Nat :=
    match j with
    | 0     => []
    | k + 1 => powMod g (c + k * e) p :: go k
  go m

/-- Strip leading zero-mod-Phi coefficients from ascending `ZpPoly`. -/
def stripZerosRev : ZpPoly → ZpPoly
  | []      => []
  | c :: cs => if zpIsZeroModPhi c then stripZerosRev cs else c :: cs

def stripTopZeros (P : ZpPoly) : ZpPoly :=
  (stripZerosRev P.reverse).reverse

/-- Verify exact `M_H(x)` divisibility and exact `L = 2` syzygy `V0*(D1-D2) + V1*D2 - V2*D1 = 0 mod Phi_p`! -/
def verifyCosetL2 (p g m e : Nat) (M : List Int) (kpExpected : Nat) : Bool :=
  let V0 := zpPolyFromExps p (buildCoset p g m e 0)
  let V1 := zpPolyFromExps p (buildCoset p g m e 1)
  let V2 := zpPolyFromExps p (buildCoset p g m e 2)
  let diff1 := stripTopZeros (zpPolySub V1 V0)
  let diff2 := stripTopZeros (zpPolySub V2 V0)
  let (D1, rem1) := zpPolyDivMonic diff1 M
  let (D2, rem2) := zpPolyDivMonic diff2 M
  let q0 := zpPolySub D1 D2
  let q1 := D2
  let q2 := D1.map zpNeg
  let syz := zpPolyAdd (zpPolyAdd (zpPolyMul p V0 q0) (zpPolyMul p V1 q1)) (zpPolyMul p V2 q2)
  zpPolyAllZero rem1 && zpPolyAllZero rem2 &&
  !(zpPolyAllZero q0) && !(zpPolyAllZero q1) && !(zpPolyAllZero q2) &&
  (syz.length == kpExpected) && zpPolyAllZero syz

/-- Verify bonus `H_41` `L = 3` 4-coset scalar syzygy (`exc = +5`)! -/
def verifyH41CosetL3 : Bool :=
  let p := 41; let g := 6; let m := 8; let e := 5
  let M : List Int := [0, 1, 0, 1, 0, 1]
  let V0 := zpPolyFromExps p (buildCoset p g m e 0)
  let V1 := zpPolyFromExps p (buildCoset p g m e 1)
  let V2 := zpPolyFromExps p (buildCoset p g m e 2)
  let V3 := zpPolyFromExps p (buildCoset p g m e 3)
  let (D1, r1) := zpPolyDivMonic (stripTopZeros (zpPolySub V1 V0)) M
  let (D2, r2) := zpPolyDivMonic (stripTopZeros (zpPolySub V2 V0)) M
  let (D3, r3) := zpPolyDivMonic (stripTopZeros (zpPolySub V3 V0)) M
  match D1, D2, D3 with
  | [a1, b1, d1], [a2, b2, d2], [a3, b3, d3] =>
    let pal := zpIsZeroModPhi (zpSub a1 d1) && zpIsZeroModPhi (zpSub a2 d2) && zpIsZeroModPhi (zpSub a3 d3)
    let c1 := zpSub (zpMul p a2 b3) (zpMul p b2 a3)
    let c2 := zpSub (zpMul p a3 b1) (zpMul p b3 a1)
    let c3 := zpSub (zpMul p a1 b2) (zpMul p b1 a2)
    let c0 := zpNeg (zpAdd (zpAdd c1 c2) c3)
    let nz := !(zpIsZeroModPhi c0) && !(zpIsZeroModPhi c1) && !(zpIsZeroModPhi c2) && !(zpIsZeroModPhi c3)
    let syz := zpPolyAdd (zpPolyAdd (zpPolyScale p c0 V0) (zpPolyScale p c1 V1))
                         (zpPolyAdd (zpPolyScale p c2 V2) (zpPolyScale p c3 V3))
    zpPolyAllZero r1 && zpPolyAllZero r2 && zpPolyAllZero r3 && pal && nz && zpPolyAllZero syz
  | _, _, _ => false

theorem cert_H31_exc4_char0 :
    verifyCosetL2 31 3 10 3 [0, 1, 1, 1, 2, 1, 1, 1] 13 = true := rfl

theorem cert_H41_exc2_char0 :
    verifyCosetL2 41 6 8 5 [0, 1, 0, 1, 0, 1] 11 = true := rfl

theorem cert_H43_exc1_nondih_evenk_char0 :
    verifyCosetL2 43 3 7 6 [0, 1, 0, 0, 1] 10 = true := rfl

theorem cert_H41_L3_exc5_char0 :
    verifyH41CosetL3 = true := rfl

/-! ### 3. Exact Non-Dihedral Short-Vanishing-Sum `(3, 3, 4)` Certificates in `Z[z]/(Phi_p)` -/

def evalVAt (p : Nat) (E : List Nat) (e0 : Nat) : Zp :=
  E.foldl (fun acc e => zpMul p acc (zpSubUnit p e0 e)) (zpOne p)

def verify334Char0 (p : Nat) (u0 u1 u2 : Nat) (E1 E2 : List Nat) : Bool :=
  let t0 := zpMul p (zpMul p (zpSubUnit p u1 u2) (evalVAt p E2 u0))
                    (zpMul p (evalVAt p E1 u1) (evalVAt p E1 u2))
  let t1 := zpMul p (zpMul p (zpSubUnit p u2 u0) (evalVAt p E2 u1))
                    (zpMul p (evalVAt p E1 u2) (evalVAt p E1 u0))
  let t2 := zpMul p (zpMul p (zpSubUnit p u0 u1) (evalVAt p E2 u2))
                    (zpMul p (evalVAt p E1 u0) (evalVAt p E1 u1))
  zpIsZeroModPhi (zpAdd (zpAdd t0 t1) t2)

theorem cert_H17_334_orb1_char0 : verify334Char0 17 0 1 2 [5, 6, 7] [4, 8, 10, 12] = true := rfl
theorem cert_H17_334_orb2_char0 : verify334Char0 17 0 2 3 [5, 6, 8] [1, 4, 9, 10]  = true := rfl
theorem cert_H19_334_orb1_char0 : verify334Char0 19 0 1 3 [6, 8, 16] [5, 13, 15, 18] = true := rfl
theorem cert_H23_334_orb2_char0 : verify334Char0 23 0 1 4 [6, 7, 9] [5, 10, 14, 18] = true := rfl
theorem cert_H23_334_orb3_char0 : verify334Char0 23 0 2 5 [7, 12, 13] [6, 14, 20, 22] = true := rfl
theorem cert_H29_334_orb1_char0 : verify334Char0 29 0 1 4 [3, 24, 25] [5, 7, 13, 17] = true := rfl
theorem cert_H29_334_orb2_char0 : verify334Char0 29 0 1 4 [5, 13, 22] [6, 7, 15, 26] = true := rfl
-- New Wave 137 non-dihedral even-k' (3,4,5) and odd-k' (3,5,6) char-0 hits on H_19 & H_23!
theorem cert_H19_345_hit1_char0 : verify334Char0 19 0 1 3 [2, 12, 14, 15] [4, 5, 6, 7, 8] = true := rfl
theorem cert_H19_356_hit1_char0 : verify334Char0 19 0 1 2 [4, 5, 7, 9, 15] [3, 6, 8, 14, 17, 18] = true := rfl
theorem cert_H23_345_hit1_char0 : verify334Char0 23 0 1 2 [5, 6, 7, 17] [4, 10, 11, 12, 14] = true := rfl

/-! ### 4. Exact Eulerian Congruence Polynomial Identity & Divisibility Certificates -/

def polyAddZ : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: polyAddZ as bs
  | as, []           => as
  | [], bs           => bs

def polyScaleZ (c : Int) : List Int → List Int
  | []      => []
  | a :: as => (c * a) :: polyScaleZ c as

def polyMulZ : List Int → List Int → List Int
  | [], _      => []
  | a :: as, Q => polyAddZ (polyScaleZ a Q) (0 :: polyMulZ as Q)

def polyPowZ (P : List Int) : Nat → List Int
  | 0     => [1]
  | n + 1 => polyMulZ (polyPowZ P n) P

def eulerianNext (m : Nat) (row : List Int) : List Int :=
  let rec go (k : Nat) (prev : Int) : List Int → List Int
    | []      => [prev] -- (m - k) * prev when k = m - 1 gives 1 * prev
    | r :: rs =>
      let cur := ((k + 1 : Nat) : Int) * r + ((m - k : Nat) : Int) * prev
      cur :: go (k + 1) r rs
  go 0 0 row

def eulerianCoeffs : Nat → List Int
  | 0     => [1]
  | 1     => [1]
  | n + 1 => eulerianNext (n + 1) (eulerianCoeffs n)

def stirling2 : Nat → Nat → Nat
  | 0, 0         => 1
  | 0, _ + 1     => 0
  | _ + 1, 0     => 0
  | m + 1, k + 1 => (k + 1) * stirling2 m (k + 1) + stirling2 m k

def factNat : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * factNat n

def stirlingEulerianSum (m : Nat) : Nat → List Int
  | 0     => []
  | k + 1 =>
    let coeff : Int := (factNat k * stirling2 m (k + 1) : Nat)
    let term := polyScaleZ coeff (polyPowZ [-1, 1] (m - (k + 1)))
    polyAddZ (stirlingEulerianSum m k) term

def xEulerianRHS (m : Nat) : List Int :=
  0 :: eulerianCoeffs (m - 1)

def verifyEulerianIdentity (m : Nat) : Bool :=
  stirlingEulerianSum m m == xEulerianRHS m

/-- Exact `Z[x]` identity `sum_{k=1}^m (k-1)! S(m, k) (x-1)^{m-k} = x A_{m-1}(x)` for `2 <= m <= 12`! -/
theorem cert_eulerian_stirling_2_to_12 :
    verifyEulerianIdentity 2 && verifyEulerianIdentity 3 && verifyEulerianIdentity 4 &&
    verifyEulerianIdentity 5 && verifyEulerianIdentity 6 && verifyEulerianIdentity 7 &&
    verifyEulerianIdentity 8 && verifyEulerianIdentity 9 && verifyEulerianIdentity 10 &&
    verifyEulerianIdentity 11 && verifyEulerianIdentity 12 = true := rfl

/-- Exact divisibility of `A(x)` by monic `M(x)` modulo prime `p` (structural recursion)! -/
def normMod (p : Nat) (x : Int) : Int :=
  ((x % (p : Int)) + (p : Int)) % (p : Int)

def subModHead (p : Nat) (lead : Int) : List Int → List Int → List Int
  | [], rem           => rem
  | m :: ms, r :: rem => normMod p (r - lead * m) :: subModHead p lead ms rem
  | _, []             => []

def divModSteps (p : Nat) (MRev : List Int) : Nat → List Int → List Int
  | 0, rem          => rem
  | n + 1, r :: rem =>
    let lead := normMod p r
    let rem1 := subModHead p lead MRev (lead :: rem)
    let remTail := match rem1 with | _ :: ts => ts | [] => []
    divModSteps p MRev n remTail
  | _ + 1, []       => []

def polyDividesModP (p : Nat) (A M : List Int) : Bool :=
  let steps := A.length + 1 - M.length
  let rem := divModSteps p M.reverse steps (A.map (normMod p)).reverse
  rem.all (fun c => c == 0)

theorem cert_eulerian_div_H31  : polyDividesModP 31  (xEulerianRHS 10) [0, 1, 1, 1, 2, 1, 1, 1] = true := rfl
theorem cert_eulerian_div_H41  : polyDividesModP 41  (xEulerianRHS 8)  [0, 1, 0, 1, 0, 1] = true := rfl
theorem cert_eulerian_div_H43  : polyDividesModP 43  (xEulerianRHS 7)  [0, 1, 0, 0, 1] = true := rfl
theorem cert_eulerian_div_H61  : polyDividesModP 61  (xEulerianRHS 10) [0, 1, 0, 1, 0, 1] = true := rfl
theorem cert_eulerian_div_H127 : polyDividesModP 127 (xEulerianRHS 14) [0, 1, 1, 1, 2, 1, 1, 1] = true := rfl

end ExactCyclotomicCertificates

#print axioms ExactCyclotomicCertificates.cert_H31_exc4_char0
#print axioms ExactCyclotomicCertificates.cert_H41_exc2_char0
#print axioms ExactCyclotomicCertificates.cert_H43_exc1_nondih_evenk_char0
#print axioms ExactCyclotomicCertificates.cert_H41_L3_exc5_char0
#print axioms ExactCyclotomicCertificates.cert_H17_334_orb1_char0
#print axioms ExactCyclotomicCertificates.cert_H17_334_orb2_char0
#print axioms ExactCyclotomicCertificates.cert_H19_334_orb1_char0
#print axioms ExactCyclotomicCertificates.cert_H23_334_orb2_char0
#print axioms ExactCyclotomicCertificates.cert_H23_334_orb3_char0
#print axioms ExactCyclotomicCertificates.cert_H29_334_orb1_char0
#print axioms ExactCyclotomicCertificates.cert_H29_334_orb2_char0
#print axioms ExactCyclotomicCertificates.cert_H19_345_hit1_char0
#print axioms ExactCyclotomicCertificates.cert_H19_356_hit1_char0
#print axioms ExactCyclotomicCertificates.cert_H23_345_hit1_char0
#print axioms ExactCyclotomicCertificates.cert_eulerian_stirling_2_to_12
#print axioms ExactCyclotomicCertificates.cert_eulerian_div_H31
#print axioms ExactCyclotomicCertificates.cert_eulerian_div_H41
#print axioms ExactCyclotomicCertificates.cert_eulerian_div_H43
#print axioms ExactCyclotomicCertificates.cert_eulerian_div_H61
#print axioms ExactCyclotomicCertificates.cert_eulerian_div_H127
