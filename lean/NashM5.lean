import NashM5.Basic
import NashM5.Krawczyk
import NashM5.Cert193
import NashM5.UpperBound271
import NashM5.VandermondeLift

/-!
# Root Module and Axiom Audit (`NashM5`)

Imports all five modules establishing:
1. `lower_bound_193` / `lower_bound_193_nash`: `193 ≤ μ₅` via certified dyadic Krawczyk boxes
   and `O(N)` linear-projection pairwise separation on `T193`.
2. `q3_all_4096_verified`, `q3_typeA_typeB_counts`, `sMinQ3_le_slack`, `q3_universal_charge_and_mod4`,
   `mu3_le_nine`, `typeB_missing_negative_squares`, `typeA_valid_slack`,
   `typeA_all_six_double_typeB_ge_12`, `typeA_all_six_single_typeB_ge_6`,
   `q5_defect_identity`, `defect_ge_31_imp_mu5_le_271`, `case_k2_03_vertex_excess_pair`,
   `W2_univ_edge_identity`, `W2_univ_dichotomy`, `case_k5_defect_ge_31`,
   `case_k0_vertex_excess_05_14`, `case_k1_04_vertex_excess`, `case_k1_13_defect_ge_31`,
   `case_k1_22_defect_ge_31`.
3. `em_nonneg`, `vandermonde_defect_lift`, `vandermonde_delta_even`,
   `vandermonde_delta_odd`, `concrete_upper_bounds` (`μ₅ ≤ 271, μ₆ ≤ 1827, μ₇ ≤ 13387, μ₈ ≤ 108851,
   μ₉ ≤ 984629, μ₁₀ ≤ 9859909`).
-/

#print axioms NashM5.lower_bound_193
#print axioms NashM5.lower_bound_193_nash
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
#print axioms NashM5.em_nonneg
#print axioms NashM5.vandermonde_defect_lift
#print axioms NashM5.vandermonde_delta_even
#print axioms NashM5.vandermonde_delta_odd
#print axioms NashM5.concrete_upper_bounds
