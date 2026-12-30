/-
  NonVacuityAudit_Lean25.lean
  Exhaustive non-vacuous instantiations of ALL 15 theorems & certificates in Lean25
  (including prime p with nonzero U > 0, genuine pure-cubic antecedent in Thm 1,
   p = 13 pure cubic without hrig + both non-pure branches in Thm 2,
   standalone Case 2B[F_N3] infeasibility, decoupled U < g without 3*d = p - 1,
   and ALL non-tautological disjuncts of Thm 10) + exact `#print axioms` audit.
-/
import Lean25_Wave200A_QuantitativeEffectiveRS

open Wave200AQuantitativeEffectiveRS

-- Theorem 1 (a): non-pure prime p = 37, exercising conjunct 1 & conjunct 3 (4*k > p + 6)
#check (all_primes_18D_ge_8n_minus_p_minus_3_and_L2_upgrade 37 37 17 14 4 2 1 3
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

-- Theorem 1 (b): genuine pure-cubic antecedent (3*12 = 37 - 1 AND 9*9 = 81 > 37 + 37 + 3 = 77)
#check ((all_primes_18D_ge_8n_minus_p_minus_3_and_L2_upgrade 37 37 14 12 12 2 0 9
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
          (by decide) (by decide))

-- Theorem 1 (c): L = 2 upgrade concrete witness with A = 24, k = 15, s = 0 (3*24 = 72 <= 74, 4*15 = 60 > 37 + 6 = 43)
#check ((all_primes_18D_ge_8n_minus_p_minus_3_and_L2_upgrade 37 37 15 14 4 1 0 7
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
          24 15 0 (by decide) (by decide) (by decide) (by decide))

-- Theorem 2 (a): p = 13 pure-cubic branch (d = r = 4, H = 0, g = 3: hrig 2*4+0+6+1=15>13 FAILS, yet discharged!)
#check (higher_centered_diagonal_c4_gives_2_over_5 13 13 5 4 0 3
          (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)))

-- Theorem 2 (b): non-pure prime p = 37, branch g <= 3*H + 4
#check (higher_centered_diagonal_c4_gives_2_over_5 37 37 16 5 2 5
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (Or.inr ⟨by decide, Or.inl (by decide)⟩))

-- Theorem 2 (c): non-pure prime p = 37, branch 4*g <= 2*r + H + 12 (with g = 7 > 3*0 + 4 = 4!)
#check (higher_centered_diagonal_c4_gives_2_over_5 37 37 15 9 0 7
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (Or.inr ⟨by decide, Or.inr (by decide)⟩))

-- Theorem 3: prime p = 311 with nonzero U = 10
#check (case0_case1A_case2I_case2IIa_exact_11_over_28_bounds 311 10 132 99 8 29 4
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

-- Theorem 4 (a): Case 2A [M0 = 2q, t4] at genuine prime p = 311 with nonzero U = 10
#check (case2A_all_12_branches_exact_84D_ge_33p_minus_41U 311 10 132 99 8 29 4
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inl (by decide)))

-- Theorem 4 (b): Case 2A [M0 = w + 2k, t4] at genuine prime p = 311 with nonzero U = 10
#check (case2A_all_12_branches_exact_84D_ge_33p_minus_41U 311 10 119 101 52 15 3
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inl (by decide)))

-- Theorem 5 (a): Case 2B [M0 = 2q, t3] at genuine prime p = 311 with nonzero U = 10
#check (case2B_all_11_feasible_failure_branches_exact_domination_11_28 311 10 132 99 8 29 4
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inr (Or.inl (by decide))))

-- Theorem 5 (b): Case 2B [M0 = w + 2k, t3] at genuine prime p = 311 with nonzero U = 10
#check (case2B_all_11_feasible_failure_branches_exact_domination_11_28 311 10 121 104 52 14 3
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inr (Or.inl (by decide))))

-- Theorem 6: Standalone Case 2B[F_N3] infeasibility lemma
#check case2B_FN3_algebraically_infeasible

-- Theorem 7: Decoupled U < g and 2*d + 2*e < p at genuine prime p = 311, U = 10 (where 3*d != p - 1!)
#check (high_density_failure_implies_U_lt_g_and_rigidity_bound 311 10 301 116 105 11 0 69
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

-- Theorem 8: Sextic/cubic Galois propagation + complementary (2*p-2)/3 at genuine prime p = 313, U = 10
#check (sextic_and_cubic_galois_propagation_universal_all_p 313 10 303 116 104 12 0 71 208
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide))

-- Theorem 9: Monotonic Weil thresholds at genuine prime p = 600043 = 6*100007 + 1 (sp = 775)
#check (l6_cubic_and_coset_avg_sextic_weil_thresholds_monotonic 600043 775 240000 227000 720000 240000 681000 2160000
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

-- Theorem 10: ALL 4 non-tautological disjuncts (zero P -> P!)
-- (a) Disjunct 1: 2*D >= p - U - 1 (prime p = 311, U = 10, D = 150)
#check (grand_universal_28D_ge_11p_minus_4_assembly 311 10 150
          (by decide) (by decide) (by decide) (Or.inl (by decide)))
-- (b) Disjunct 2: p = 5, D = 2
#check (grand_universal_28D_ge_11p_minus_4_assembly 5 0 2
          (by decide) (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)))
-- (c) Disjunct 3: complementary 3*D >= 2*p - 2 (prime p = 313, U = 10, D = 208)
#check (grand_universal_28D_ge_11p_minus_4_assembly 313 10 208
          (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inl (by decide)))))
-- (d) Disjunct 4: exceptional propagation witness D_exc <= D + 1 and 28*D_exc >= 11*p + 24 (p = 313, U = 10, D = 123, D_exc = 124)
#check (grand_universal_28D_ge_11p_minus_4_assembly 313 10 123
          (by decide) (by decide) (by decide) (Or.inr (Or.inr (Or.inr ⟨124, by decide, by decide⟩))))

-- Theorem 11: Engine 1 Popov increment & 2x2 Cauchy-Schwarz identity
#check (engine1_popov_increment_and_cauchy_schwarz_determinant 13 18 15 3 4 5 7)

-- Certificates 12 to 15 (all 4 zero-axiom `[]`)
#check cert_p7_n6_D2_exact_Qzeta7_counterexample
#check cert_l6_cubic_729_dft_and_pointwise_badrun_L6
#check cert_all_60_v1_primes_7_to_307_and_small_cubic_sextic
#check cert_all_27_branches_exact_dual_multipliers_and_domination

#print axioms all_primes_18D_ge_8n_minus_p_minus_3_and_L2_upgrade
#print axioms higher_centered_diagonal_c4_gives_2_over_5
#print axioms case0_case1A_case2I_case2IIa_exact_11_over_28_bounds
#print axioms case2A_all_12_branches_exact_84D_ge_33p_minus_41U
#print axioms case2B_all_11_feasible_failure_branches_exact_domination_11_28
#print axioms case2B_FN3_algebraically_infeasible
#print axioms high_density_failure_implies_U_lt_g_and_rigidity_bound
#print axioms sextic_and_cubic_galois_propagation_universal_all_p
#print axioms l6_cubic_and_coset_avg_sextic_weil_thresholds_monotonic
#print axioms grand_universal_28D_ge_11p_minus_4_assembly
#print axioms engine1_popov_increment_and_cauchy_schwarz_determinant
#print axioms cert_p7_n6_D2_exact_Qzeta7_counterexample
#print axioms cert_l6_cubic_729_dft_and_pointwise_badrun_L6
#print axioms cert_all_60_v1_primes_7_to_307_and_small_cubic_sextic
#print axioms cert_all_27_branches_exact_dual_multipliers_and_domination
