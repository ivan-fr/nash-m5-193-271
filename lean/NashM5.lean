import NashM5.Basic
import NashM5.Krawczyk
import NashM5.Cert193
import NashM5.Mu3Lower
import NashM5.UpperBound271
import NashM5.VandermondeLift
import NashM5.Q5Model
import NashM5.CaseK2
import NashM5.CaseK3
import NashM5.CaseK4
import NashM5.MasterBound

/-!
# Root Module and Axiom Audit (`NashM5`)

Imports all eleven modules establishing:
1. `lower_bound_193` / `lower_bound_193_nash`: `193 ≤ μ₅` via certified dyadic Krawczyk boxes
   and `O(N)` linear-projection pairwise separation on `T193`.
2. `lower_bound_mu3_9` & `mu3_le_nine`: self-contained formal proof of `μ₃ = 9`.
3. Complete 3-face classification, universal & Pareto charges, Type-A/Type-B coupling
   (`parallel_triple_coupling_le_sum_slack`, `maxCouplingBonus_le_sum_slack`), and all six
   nonconstant-player regimes `k ∈ {0, 1, 2, 3, 4, 5}` (`CaseK2`, `CaseK3`, `CaseK4`, `MasterBound`).
4. Unified end-to-end master theorems `q5_coupled_defect_ge_31`, `q5_valid_defect_ge_36`,
   `mu5_le_271_master`, and `vandermonde_lift_from_valid_q5` (`μ₅ ≤ 271, μ₆ ≤ 1827, μ₇ ≤ 13387,
   μ₈ ≤ 108851, μ₉ ≤ 984629, μ₁₀ ≤ 9859909`, and all `m ≥ 5`).
-/

#print axioms NashM5.lower_bound_193
#print axioms NashM5.lower_bound_193_nash
#print axioms NashM5.lower_bound_mu3_9
#print axioms NashM5.q3_all_4096_verified
#print axioms NashM5.q3_typeA_typeB_counts
#print axioms NashM5.sMinQ3_le_slack
#print axioms NashM5.q3_universal_charge_and_mod4
#print axioms NashM5.mu3_le_nine
#print axioms NashM5.typeB_missing_negative_squares
#print axioms NashM5.typeA_valid_slack
#print axioms NashM5.typeA_all_six_double_typeB_ge_12
#print axioms NashM5.typeA_all_six_single_typeB_ge_6
#print axioms NashM5.q5_defect_identity
#print axioms NashM5.defect_ge_31_imp_mu5_le_271
#print axioms NashM5.case_k2_03_vertex_excess_pair
#print axioms NashM5.W2_univ_edge_identity
#print axioms NashM5.W2_univ_dichotomy
#print axioms NashM5.case_k5_defect_ge_31
#print axioms NashM5.case_k0_vertex_excess_05_14
#print axioms NashM5.case_k1_04_vertex_excess
#print axioms NashM5.case_k1_13_defect_ge_31
#print axioms NashM5.case_k1_22_defect_ge_31
#print axioms NashM5.parallel_triple_coupling_le_sum_slack
#print axioms NashM5.maxCouplingBonus_le_sum_slack
#print axioms NashM5.case_k2_12_defect_ge_31
#print axioms NashM5.case_k2_03_defect_ge_31
#print axioms NashM5.case_k3_11_defect_ge_31
#print axioms NashM5.case_k3_20_defect_ge_31
#print axioms NashM5.case_k4_10_defect_ge_31
#print axioms NashM5.q5_coupled_defect_ge_31
#print axioms NashM5.q5_valid_defect_ge_36
#print axioms NashM5.mu5_le_271_master
#print axioms NashM5.em_nonneg
#print axioms NashM5.vandermonde_defect_lift
#print axioms NashM5.vandermonde_lift_from_valid_q5
#print axioms NashM5.vandermonde_delta_even
#print axioms NashM5.vandermonde_delta_odd
#print axioms NashM5.concrete_upper_bounds
