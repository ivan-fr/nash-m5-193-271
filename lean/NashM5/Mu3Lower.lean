import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Self-Contained Lower Bound `9 ≤ μ_3` via Explicit Rational Game `T_9`

Together with `mu3_le_nine` in `UpperBound271.lean`, this gives a completely self-contained
formal proof of `μ_3 = 9`: the symmetric 3-player binary game with corner payoff differences
`(-2, 3, 3, -4)` for every player has 9 distinct exact rational regular Nash equilibria:
- 4 pure equilibria: `(0,0,0), (0,1,1), (1,0,1), (1,1,0)`;
- 3 two-mixers: `(1, 3/7, 3/7), (3/7, 1, 3/7), (3/7, 3/7, 1)`;
- 2 completely mixed equilibria: `(1/3, 1/3, 1/3), (1/2, 1/2, 1/2)`.
-/

namespace NashM5

abbrev Table3 := Fin 3 → Fin 4 → ℤ

def oppIdx3 (i : Fin 3) (b : Fin 2) : Fin 3 :=
  if b.val < i.val then ⟨b.val, by omega⟩ else ⟨b.val + 1, by omega⟩

def delta3 (T : Table3) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  let a := x (oppIdx3 i 0)
  let b := x (oppIdx3 i 1)
  (T i 0 : ℝ) * (1 - a) * (1 - b) + (T i 1 : ℝ) * (1 - a) * b +
  (T i 2 : ℝ) * a * (1 - b) + (T i 3 : ℝ) * a * b

def dDelta3 (T : Table3) (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  if j = oppIdx3 i 0 then
    let b := x (oppIdx3 i 1)
    ((T i 2 : ℝ) - (T i 0 : ℝ)) * (1 - b) + ((T i 3 : ℝ) - (T i 1 : ℝ)) * b
  else if j = oppIdx3 i 1 then
    let a := x (oppIdx3 i 0)
    ((T i 1 : ℝ) - (T i 0 : ℝ)) * (1 - a) + ((T i 3 : ℝ) - (T i 2 : ℝ)) * a
  else 0

def activeJacobian3 (T : Table3) {k : ℕ} (S : Fin k → Fin 3) (x : Fin 3 → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun r c => dDelta3 T (S r) (S c) x

def IsRegularNashEq3 (T : Table3) {k : ℕ} (S : Fin k → Fin 3) (x : Fin 3 → ℝ) : Prop :=
  Function.Injective S ∧
  (∀ r : Fin k, 0 < x (S r) ∧ x (S r) < 1 ∧ delta3 T (S r) x = 0) ∧
  (∀ i : Fin 3, (∀ r : Fin k, S r ≠ i) →
    (x i = 0 ∧ delta3 T i x < 0) ∨ (x i = 1 ∧ 0 < delta3 T i x)) ∧
  Matrix.det (activeJacobian3 T S x) ≠ 0

/-- Symmetric 3-player binary game `T_9 = (-2, 3, 3, -4)` attaining `9` regular Nash equilibria. -/
def T9 : Table3 := fun _ u =>
  match u.val with
  | 0 => -2
  | 1 => 3
  | 2 => 3
  | _ => -4

private def p3 (x0 x1 x2 : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2

private noncomputable def eq9 : Fin 9 → (Fin 3 → ℝ)
  | ⟨0, _⟩ => p3 0 0 0
  | ⟨1, _⟩ => p3 0 1 1
  | ⟨2, _⟩ => p3 1 0 1
  | ⟨3, _⟩ => p3 1 1 0
  | ⟨4, _⟩ => p3 1 (3 / 7) (3 / 7)
  | ⟨5, _⟩ => p3 (3 / 7) 1 (3 / 7)
  | ⟨6, _⟩ => p3 (3 / 7) (3 / 7) 1
  | ⟨7, _⟩ => p3 (1 / 3) (1 / 3) (1 / 3)
  | ⟨8, _⟩ => p3 (1 / 2) (1 / 2) (1 / 2)

private lemma eq9_injective : Function.Injective eq9 := by
  intro i j h
  have h0 : eq9 i 0 = eq9 j 0 := congrFun h 0
  have h1 : eq9 i 1 = eq9 j 1 := congrFun h 1
  have h2 : eq9 i 2 = eq9 j 2 := congrFun h 2
  fin_cases i <;> fin_cases j <;>
    simp only [eq9, p3] at h0 h1 h2 <;>
    first | rfl | (exfalso; first | norm_num at h0 | norm_num at h1 | norm_num at h2)

private def supp0 : Fin 0 → Fin 3 := Fin.elim0
private def supp12 : Fin 2 → Fin 3 | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2
private def supp02 : Fin 2 → Fin 3 | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2
private def supp01 : Fin 2 → Fin 3 | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
private def supp012 : Fin 3 → Fin 3 := id

private lemma det_ne_zero_of_mul_eq_one {k : ℕ} (M Minv : Matrix (Fin k) (Fin k) ℝ)
    (h : M * Minv = 1) : Matrix.det M ≠ 0 := by
  intro hz
  have h1 : Matrix.det (M * Minv) = 1 := by rw [h, Matrix.det_one]
  rw [Matrix.det_mul, hz, zero_mul] at h1
  norm_num at h1

private lemma eq9_has_regular (k : Fin 9) :
    ∃ (m : ℕ) (S : Fin m → Fin 3), IsRegularNashEq3 T9 S (eq9 k) := by
  have hinv0 : ∀ (M : Matrix (Fin 0) (Fin 0) ℝ), Matrix.det M ≠ 0 := fun M =>
    det_ne_zero_of_mul_eq_one M 1 (by ext i; exact Fin.elim0 i)
  fin_cases k
  · refine ⟨0, supp0, fun r => Fin.elim0 r, fun r => Fin.elim0 r, ?_, hinv0 _⟩
    intro i _; left; fin_cases i <;> simp [eq9, p3, delta3, oppIdx3, T9] <;> try norm_num
  · refine ⟨0, supp0, fun r => Fin.elim0 r, fun r => Fin.elim0 r, ?_, hinv0 _⟩
    intro i _; fin_cases i
    · left; simp [eq9, p3, delta3, oppIdx3, T9]; try norm_num
    · right; simp [eq9, p3, delta3, oppIdx3, T9]; try norm_num
    · right; simp [eq9, p3, delta3, oppIdx3, T9]; try norm_num
  · refine ⟨0, supp0, fun r => Fin.elim0 r, fun r => Fin.elim0 r, ?_, hinv0 _⟩
    intro i _; fin_cases i
    · right; simp [eq9, p3, delta3, oppIdx3, T9]; try norm_num
    · left; simp [eq9, p3, delta3, oppIdx3, T9]; try norm_num
    · right; simp [eq9, p3, delta3, oppIdx3, T9]; try norm_num
  · refine ⟨0, supp0, fun r => Fin.elim0 r, fun r => Fin.elim0 r, ?_, hinv0 _⟩
    intro i _; fin_cases i
    · right; simp [eq9, p3, delta3, oppIdx3, T9]; try norm_num
    · right; simp [eq9, p3, delta3, oppIdx3, T9]; try norm_num
    · left; simp [eq9, p3, delta3, oppIdx3, T9]; try norm_num
  · refine ⟨2, supp12, by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [supp12], ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [supp12, eq9, p3, delta3, oppIdx3, T9] <;> norm_num
    · intro i hi; fin_cases i
      · right; simp [eq9, p3, delta3, oppIdx3, T9]; norm_num
      · exact absurd rfl (hi 0)
      · exact absurd rfl (hi 1)
    · apply det_ne_zero_of_mul_eq_one _ (show Matrix (Fin 2) (Fin 2) ℝ from fun r c => if r = c then 0 else -(1 / 7 : ℝ))
      ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.one_apply, activeJacobian3, supp12, dDelta3, oppIdx3, eq9, p3, T9] <;>
        norm_num
  · refine ⟨2, supp02, by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [supp02], ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [supp02, eq9, p3, delta3, oppIdx3, T9] <;> norm_num
    · intro i hi; fin_cases i
      · exact absurd rfl (hi 0)
      · right; simp [eq9, p3, delta3, oppIdx3, T9]; norm_num
      · exact absurd rfl (hi 1)
    · apply det_ne_zero_of_mul_eq_one _ (show Matrix (Fin 2) (Fin 2) ℝ from fun r c => if r = c then 0 else -(1 / 7 : ℝ))
      ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.one_apply, activeJacobian3, supp02, dDelta3, oppIdx3, eq9, p3, T9] <;>
        norm_num
  · refine ⟨2, supp01, by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [supp01], ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [supp01, eq9, p3, delta3, oppIdx3, T9] <;> norm_num
    · intro i hi; fin_cases i
      · exact absurd rfl (hi 0)
      · exact absurd rfl (hi 1)
      · right; simp [eq9, p3, delta3, oppIdx3, T9]; norm_num
    · apply det_ne_zero_of_mul_eq_one _ (show Matrix (Fin 2) (Fin 2) ℝ from fun r c => if r = c then 0 else -(1 / 7 : ℝ))
      ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.one_apply, activeJacobian3, supp01, dDelta3, oppIdx3, eq9, p3, T9] <;>
        norm_num
  · refine ⟨3, supp012, Function.injective_id, ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [supp012, eq9, p3, delta3, oppIdx3, T9] <;> norm_num
    · intro i hi; exact absurd rfl (hi i)
    · apply det_ne_zero_of_mul_eq_one _ (show Matrix (Fin 3) (Fin 3) ℝ from fun r c => if r = c then -(1 / 2 : ℝ) else (1 / 2 : ℝ))
      ext r c; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.one_apply, activeJacobian3, supp012, dDelta3, oppIdx3, eq9, p3, T9] <;>
        norm_num
  · refine ⟨3, supp012, Function.injective_id, ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [supp012, eq9, p3, delta3, oppIdx3, T9] <;> norm_num
    · intro i hi; exact absurd rfl (hi i)
    · apply det_ne_zero_of_mul_eq_one _ (show Matrix (Fin 3) (Fin 3) ℝ from fun r c => if r = c then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
      ext r c; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.one_apply, activeJacobian3, supp012, dDelta3, oppIdx3, eq9, p3, T9] <;>
        norm_num

/-- **Self-contained lower bound `9 ≤ μ_3`:** `T_9` has 9 distinct regular Nash equilibria. -/
theorem lower_bound_mu3_9 :
    ∃ E : Finset (Fin 3 → ℝ), E.card = 9 ∧
      ∀ x ∈ E, ∃ (m : ℕ) (S : Fin m → Fin 3), IsRegularNashEq3 T9 S x := by
  refine ⟨Finset.univ.image eq9, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ eq9_injective]
    simp
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact eq9_has_regular k

end NashM5
