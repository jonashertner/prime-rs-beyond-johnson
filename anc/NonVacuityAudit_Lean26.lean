/-
  NonVacuityAudit_Lean26.lean
  Concrete non-vacuity instantiation of ALL 15 public theorems & certificates (9 general theorems + 6 kernel certificates)
  in Lean26_AllPrimes35_88.lean + exact #print axioms verification.
-/
import Lean26_AllPrimes35_88

open AllPrimes35Over88

-- 1. Non-vacuity of Theorem 1 (asym jet contact + 48*D >= 22*n - 3*p - 57 + L=2 RS)
example := asym_jet_contact_and_arbitrary_density_48D_L2_upgrade 5003 5003 2000 1667 800 333 0 1003
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- 2. Non-vacuity of Theorem 2 (Case 0, 1A, 2-I, 2-IIa)
example := case0_case1A_case2I_case2IIa_exact_35_over_88_bounds 5003 0 2100 1700 800 400 0
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- 3. Non-vacuity of Theorem 3 (Case 2A all 12 branches)
example := case2A_all_12_branches_exact_88D_ge_35p_minus_39U_minus_106 5003 0 2050 1700 800 350 0
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- 4. Non-vacuity of Theorem 4 (Case 2B all 11 failure branches)
example := case2B_all_11_failure_branches_exact_domination_35_88 5003 0 2050 1700 800 350 0
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- 5. Non-vacuity of Theorem 5 (exact 3-term N*W_6_tilde identity & sigma_3 = 0)
example := exact_3term_N_W6_tilde_identity_and_sigma3_zero_43_108 1 0 0 1 1 0 0 0 0 0 0 0 0 0
  (by decide) (by decide) (by decide)

-- 6. Non-vacuity of Theorem 6 (Sextic & Cubic Galois propagation trigger)
example := sextic_and_cubic_galois_propagation_universal_35_88 5011 0 1990 1670 320 0
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- 7. Non-vacuity of Theorem 7 (Monotonic L=7 Sextic & L=8 Cubic Weil thresholds)
example := l7_sextic_and_l8_cubic_weil_thresholds_monotonic_35_88 6500000 2550
  (by decide) (by decide) (by decide)

-- 8. Non-vacuity of Theorem 8 (Grand universal all-primes assembly)
example := grand_universal_88D_ge_35p_minus_106_all_primes_assembly 5003 0 2000
  (by decide) (by decide) (by decide)
  (fun h => False.elim (by omega))
  (fun _ => Or.inl ⟨by decide, fun _ => by decide⟩)
  (by decide)

-- 9. Non-vacuity of Theorem 9 (Polynomial uniqueness over Int)
example := poly_zero_of_consecutive_int_roots 2 [0, 0] 0 (by decide)
  (fun k hk => match k, hk with | 0, _ => rfl | 1, _ => rfl)

-- 10..15. Non-vacuity of all 6 computational kernel certificates (Cert 12 strictly []; Certs 9, 10, 11, 13, 14 standard core axioms)
example := cert_asym_6_10_4_w18_exact_Zr_P_S_D18_G18
example := cert_asym_6_10_4_w20_exact_Zr_P_S_D20_G20
example := cert_bezout_B0_B1_and_composite_ring_root_identities
example := cert_all_667_small_primes_5_to_4999_bounds_csv
example := cert_all_27_branches_duals_and_l7_cubic_2187_dft
example := cert_pointwise_L7_badrun_all_2187_cyclic_words

#print axioms AllPrimes35Over88.asym_jet_contact_and_arbitrary_density_48D_L2_upgrade
#print axioms AllPrimes35Over88.case0_case1A_case2I_case2IIa_exact_35_over_88_bounds
#print axioms AllPrimes35Over88.case2A_all_12_branches_exact_88D_ge_35p_minus_39U_minus_106
#print axioms AllPrimes35Over88.case2B_all_11_failure_branches_exact_domination_35_88
#print axioms AllPrimes35Over88.exact_3term_N_W6_tilde_identity_and_sigma3_zero_43_108
#print axioms AllPrimes35Over88.sextic_and_cubic_galois_propagation_universal_35_88
#print axioms AllPrimes35Over88.l7_sextic_and_l8_cubic_weil_thresholds_monotonic_35_88
#print axioms AllPrimes35Over88.grand_universal_88D_ge_35p_minus_106_all_primes_assembly
#print axioms AllPrimes35Over88.poly_zero_of_consecutive_int_roots
#print axioms AllPrimes35Over88.cert_asym_6_10_4_w18_exact_Zr_P_S_D18_G18
#print axioms AllPrimes35Over88.cert_asym_6_10_4_w20_exact_Zr_P_S_D20_G20
#print axioms AllPrimes35Over88.cert_bezout_B0_B1_and_composite_ring_root_identities
#print axioms AllPrimes35Over88.cert_all_667_small_primes_5_to_4999_bounds_csv
#print axioms AllPrimes35Over88.cert_all_27_branches_duals_and_l7_cubic_2187_dft
#print axioms AllPrimes35Over88.cert_pointwise_L7_badrun_all_2187_cyclic_words
