import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Vandermonde 5-Face Defect Lifting Theorem for All `m ≥ 5`

Formalizes the exact algebraic lifting theorem:
Given the 5-cube defect lower bound `D_5 ≥ 36` on every 5-dimensional face of `Q_m`,
summing over all `2^(m-5) * C(m, 5)` five-faces of `Q_m` cancels the cubic term
`C(d, 3) * C(m-3, 2)` identically via Vandermonde's identity:
  `E_5(m, d) = 2 * C(m, 5) - d * C(m-1, 4) + C(d, 3) * C(m-3, 2) - 6 * C(d, 5)`.
The nonlinear remainder `-6 * C(d, 5) + 2*(m-2)*C(m-3, 2)*1_{d=m}` is non-positive
for EVERY `m ≥ 5` and `0 ≤ d ≤ m`, yielding an exact closed-form strict improvement
over the 3-face incidence bound `U_m` for EVERY `m ≥ 5`:
  - `m = 5`:  `L_5 ≤ 138`,    `μ_5 ≤ 271`     (vs 275)
  - `m = 6`:  `L_6 ≤ 494`,    `μ_6 ≤ 1827`    (vs 1845)
  - `m = 7`:  `L_7 ≤ 1607`,   `μ_7 ≤ 13387`   (vs 13427)
  - `m = 8`:  `L_8 ≤ 4883`,   `μ_8 ≤ 108851`  (vs 108961)
  - `m = 9`:  `L_9 ≤ 14092`,  `μ_9 ≤ 984629`  (vs 984873)
  - `m = 10`: `L_10 ≤ 39072`, `μ_10 ≤ 9859909` (vs 9860517)
-/

namespace NashM5

open Finset BigOperators

/-- The 5-cube vertex indegree excess `e_5(j) = C(j, 3) - 6 * 1_{j=5} - (j - 2)` on `j ∈ {0..5}`. -/
def e5Lift (j : ℕ) : ℤ :=
  (Nat.choose j 3 : ℤ) - (if j = 5 then 6 else 0) - ((j : ℤ) - 2)

/-- Exact polynomial form of `e_5(j)` for `0 ≤ j ≤ 5`. -/
lemma e5Lift_eq_poly (j : ℕ) (hj : j ≤ 5) :
    e5Lift j = 2 - (j : ℤ) + (Nat.choose j 3 : ℤ) - 6 * (Nat.choose j 5 : ℤ) := by
  interval_cases j <;> decide

/-- Hypergeometric sum `E_5(m, d) = ∑_{j=0..5} C(d, j) * C(m-d, 5-j) * e_5(j)`. -/
def E5 (m d : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 6, (Nat.choose d j : ℤ) * (Nat.choose (m - d) (5 - j) : ℤ) * e5Lift j

/-- Vandermonde identity on `Finset.range (n + 1)`:
    `∑ j ∈ range (n + 1), C(a, j) * C(b, n - j) = C(a + b, n)`. -/
lemma vandermonde_range (a b n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), Nat.choose a j * Nat.choose b (n - j) = Nat.choose (a + b) n := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)]

/-- Absorption identity: `C(d, j) * C(j, r) = C(d, r) * C(d - r, j - r)` for `r ≤ j`. -/
lemma choose_absorb (d j r : ℕ) (hrj : r ≤ j) :
    Nat.choose d j * Nat.choose j r = Nat.choose d r * Nat.choose (d - r) (j - r) :=
  Nat.choose_mul (n := d) hrj

/-- Hypergeometric binomial-moment identity:
    `∑_{j=0..5} C(d, j) * C(m-d, 5-j) * C(j, r) = C(d, r) * C(m-r, 5-r)` for `r ≤ 5, d ≤ m`. -/
lemma sum_hyp_choose (m d r : ℕ) (hd : d ≤ m) (hr : r ≤ 5) :
    ∑ j ∈ Finset.range 6, Nat.choose d j * Nat.choose (m - d) (5 - j) * Nat.choose j r =
      Nat.choose d r * Nat.choose (m - r) (5 - r) := by
  by_cases hrd : r ≤ d
  · have hsplit : Finset.range 6 = (Finset.range 6).filter (fun j => r ≤ j) ∪
        (Finset.range 6).filter (fun j => ¬ r ≤ j) := (Finset.filter_union_filter_not_eq _ _).symm
    have hdisj : Disjoint ((Finset.range 6).filter (fun j => r ≤ j))
        ((Finset.range 6).filter (fun j => ¬ r ≤ j)) := Finset.disjoint_filter_filter_not _ _ _
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ j ∈ (Finset.range 6).filter (fun j => ¬ r ≤ j),
        Nat.choose d j * Nat.choose (m - d) (5 - j) * Nat.choose j r = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_filter] at hj
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj.2), mul_zero]
    rw [hzero, add_zero]
    have hbij : ∑ j ∈ (Finset.range 6).filter (fun j => r ≤ j),
        Nat.choose d j * Nat.choose (m - d) (5 - j) * Nat.choose j r =
        Nat.choose d r * ∑ t ∈ Finset.range (5 - r + 1),
          Nat.choose (d - r) t * Nat.choose (m - d) ((5 - r) - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_filter] at hj1 hj2; omega
      · intro t ht
        refine ⟨t + r, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter] at hj
        have habs := choose_absorb d j r hj.2
        have hsub : 5 - j = 5 - r - (j - r) := by omega
        rw [hsub]
        calc d.choose j * (m - d).choose (5 - r - (j - r)) * j.choose r
            = (d.choose j * j.choose r) * (m - d).choose (5 - r - (j - r)) := by ring
          _ = (d.choose r * (d - r).choose (j - r)) * (m - d).choose (5 - r - (j - r)) := by rw [habs]
          _ = d.choose r * ((d - r).choose (j - r) * (m - d).choose (5 - r - (j - r))) := by ring
    rw [hbij, vandermonde_range (d - r) (m - d) (5 - r)]
    have hadd : d - r + (m - d) = m - r := by omega
    rw [hadd]
  · have h0 : d.choose r = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrd)
    rw [h0, zero_mul]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hjd : j ≤ d
    · rw [Nat.choose_eq_zero_of_lt (by omega : j < r), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjd), zero_mul, zero_mul]

/-- Exact closed form of `E_5(m, d)` via Vandermonde's identity for all `d ≤ m`. -/
theorem E5_closed_form (m d : ℕ) (hd : d ≤ m) :
    E5 m d = 2 * (Nat.choose m 5 : ℤ) - (d : ℤ) * (Nat.choose (m - 1) 4 : ℤ) +
      (Nat.choose d 3 : ℤ) * (Nat.choose (m - 3) 2 : ℤ) - 6 * (Nat.choose d 5 : ℤ) := by
  unfold E5
  have hrew : ∀ j ∈ Finset.range 6,
      (Nat.choose d j : ℤ) * (Nat.choose (m - d) (5 - j) : ℤ) * e5Lift j =
        2 * ((Nat.choose d j * Nat.choose (m - d) (5 - j) * Nat.choose j 0 : ℕ) : ℤ) -
        ((Nat.choose d j * Nat.choose (m - d) (5 - j) * Nat.choose j 1 : ℕ) : ℤ) +
        ((Nat.choose d j * Nat.choose (m - d) (5 - j) * Nat.choose j 3 : ℕ) : ℤ) -
        6 * ((Nat.choose d j * Nat.choose (m - d) (5 - j) * Nat.choose j 5 : ℕ) : ℤ) := by
    intro j hj
    have hj5 : j ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [e5Lift_eq_poly j hj5]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_mul, mul_one]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  rw [sum_hyp_choose m d 0 hd (by omega),
      sum_hyp_choose m d 1 hd (by omega),
      sum_hyp_choose m d 3 hd (by omega),
      sum_hyp_choose m d 5 hd (by omega)]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_self,
             Nat.choose_zero_right, one_mul, mul_one, Nat.cast_mul]

/-- The `m`-cube vertex indegree excess `e_m(d)` relative to the supporting line `ℓ_m(d)`. -/
def em (m d : ℕ) : ℤ :=
  let k := m / 2
  (Nat.choose d 3 : ℤ) - (if d = m then 2 * ((m : ℤ) - 2) else 0) -
    ((Nat.choose k 3 : ℤ) + ((d : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ))

private lemma six_mul_choose_three (n : ℕ) :
    6 * (Nat.choose n 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        have h := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
        have hdesc : Nat.descFactorial (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) := by
          simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
        have hf : Nat.factorial 3 = 6 := by decide
        rw [hdesc, hf] at h
        have hZ : (6 : ℤ) * (Nat.choose (n + 3) 3 : ℤ) =
            ((n + 3 : ℕ) : ℤ) * ((n + 2 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) := by
          exact_mod_cast h.symm
        push_cast at hZ ⊢
        linarith

private lemma two_mul_choose_two (n : ℕ) :
    2 * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
      have hdesc : Nat.descFactorial (n + 2) 2 = (n + 2) * (n + 1) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      have hf : Nat.factorial 2 = 2 := by decide
      rw [hdesc, hf] at h
      have hZ : (2 : ℤ) * (Nat.choose (n + 2) 2 : ℤ) =
          ((n + 2 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) := by
        exact_mod_cast h.symm
      push_cast at hZ ⊢
      linarith

/-- Self-contained proof that the vertex indegree excess `e_m(d) ≥ 0` for all `m ≥ 5` and `d ≤ m`. -/
theorem em_nonneg (m d : ℕ) (hm : 5 ≤ m) (hd : d ≤ m) : 0 ≤ em m d := by
  unfold em
  set k : ℕ := m / 2
  have hk2 : 2 ≤ k := by omega
  have h6d := six_mul_choose_three d
  have h6k := six_mul_choose_three k
  have h2k := two_mul_choose_two k
  suffices h6 : (0 : ℤ) ≤ 6 * ((Nat.choose d 3 : ℤ) - (if d = m then 2 * ((m : ℤ) - 2) else 0) -
      ((Nat.choose k 3 : ℤ) + ((d : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ))) by linarith
  by_cases hdm : d = m
  · subst hdm
    simp only [↓reduceIte]
    have hpoly : 6 * ((Nat.choose d 3 : ℤ) - 2 * ((d : ℤ) - 2) -
        ((Nat.choose k 3 : ℤ) + ((d : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ))) =
        ((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) - 1) * ((d : ℤ) + 2 * (k : ℤ) - 2) -
          12 * ((d : ℤ) - 2) := by
      have h1 : 6 * (Nat.choose d 3 : ℤ) = (d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) - 2) := h6d
      have h2 : 6 * (Nat.choose k 3 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := h6k
      have h3 : 6 * ((d : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ) =
          3 * ((d : ℤ) - (k : ℤ)) * ((k : ℤ) * ((k : ℤ) - 1)) := by
        calc 6 * ((d : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ)
            = 3 * ((d : ℤ) - (k : ℤ)) * (2 * (Nat.choose k 2 : ℤ)) := by ring
          _ = 3 * ((d : ℤ) - (k : ℤ)) * ((k : ℤ) * ((k : ℤ) - 1)) := by rw [h2k]
      linarith [show (d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) - 2) -
          (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) -
          3 * ((d : ℤ) - (k : ℤ)) * ((k : ℤ) * ((k : ℤ) - 1)) =
          ((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) - 1) * ((d : ℤ) + 2 * (k : ℤ) - 2) by ring]
    rw [hpoly]
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hk_eq : (k : ℤ) = (r : ℤ) := by omega
      have hd_eq : (d : ℤ) = 2 * (r : ℤ) := by omega
      have hr3 : (3 : ℤ) ≤ (r : ℤ) := by omega
      rw [hk_eq, hd_eq]
      nlinarith [sq_nonneg ((r : ℤ) - 3)]
    · have hk_eq : (k : ℤ) = (r : ℤ) := by omega
      have hd_eq : (d : ℤ) = 2 * (r : ℤ) + 1 := by omega
      have hr2 : (2 : ℤ) ≤ (r : ℤ) := by omega
      rw [hk_eq, hd_eq]
      set t : ℤ := (r : ℤ) - 2
      have ht : 0 ≤ t := by omega
      have hrew : (2 * (r : ℤ) + 1 - (r : ℤ)) * (2 * (r : ℤ) + 1 - (r : ℤ) - 1) *
          (2 * (r : ℤ) + 1 + 2 * (r : ℤ) - 2) - 12 * (2 * (r : ℤ) + 1 - 2) =
          4 * (t * t * t) + 27 * (t * t) + 35 * t + 6 := by
        dsimp [t]; ring
      rw [hrew]
      have ht2 : 0 ≤ t * t := mul_nonneg ht ht
      have ht3 : 0 ≤ t * t * t := mul_nonneg ht2 ht
      linarith
  · simp only [hdm, ↓reduceIte, sub_zero]
    have hpoly : 6 * ((Nat.choose d 3 : ℤ) -
        ((Nat.choose k 3 : ℤ) + ((d : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ))) =
        ((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) - 1) * ((d : ℤ) + 2 * (k : ℤ) - 2) := by
      have h3 : 6 * ((d : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ) =
          3 * ((d : ℤ) - (k : ℤ)) * ((k : ℤ) * ((k : ℤ) - 1)) := by
        calc 6 * ((d : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ)
            = 3 * ((d : ℤ) - (k : ℤ)) * (2 * (Nat.choose k 2 : ℤ)) := by ring
          _ = 3 * ((d : ℤ) - (k : ℤ)) * ((k : ℤ) * ((k : ℤ) - 1)) := by rw [h2k]
      linarith [show (d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) - 2) -
          (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) -
          3 * ((d : ℤ) - (k : ℤ)) * ((k : ℤ) * ((k : ℤ) - 1)) =
          ((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) - 1) * ((d : ℤ) + 2 * (k : ℤ) - 2) by ring]
    rw [hpoly]
    have hprod : (0 : ℤ) ≤ ((d : ℤ) - (k : ℤ)) * ((d : ℤ) - (k : ℤ) - 1) := by
      by_cases h : (d : ℤ) ≤ (k : ℤ)
      · nlinarith
      · have h1 : (k : ℤ) + 1 ≤ (d : ℤ) := by omega
        nlinarith
    have hpos : (0 : ℤ) ≤ (d : ℤ) + 2 * (k : ℤ) - 2 := by omega
    exact mul_nonneg hprod hpos

/-- Linear upper bound on `E_5(m, d) - C(m-3, 2) * e_m(d)`! -/
def linBound (m d : ℕ) : ℤ :=
  let k := m / 2
  2 * (Nat.choose m 5 : ℤ) - (d : ℤ) * (Nat.choose (m - 1) 4 : ℤ) +
    (Nat.choose (m - 3) 2 : ℤ) * ((Nat.choose k 3 : ℤ) + ((d : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ))

/-- Key identity: `60 * C(m, 5) = m * (m - 1) * (m - 2) * C(m - 3, 2)` for `m ≥ 5`! -/
lemma sixty_mul_choose_five (m : ℕ) (_hm : 5 ≤ m) :
    60 * Nat.choose m 5 = m * (m - 1) * (m - 2) * Nat.choose (m - 3) 2 := by
  have h1 : Nat.choose m 5 * 120 = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose m 5
    have hdesc : Nat.descFactorial m 5 = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    have hf5 : Nat.factorial 5 = 120 := by decide
    rw [hdesc, hf5] at h
    linarith
  have h2 : Nat.choose (m - 3) 2 * 2 = (m - 3) * (m - 4) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (m - 3) 2
    have hdesc : Nat.descFactorial (m - 3) 2 = (m - 3) * (m - 4) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_sub]
      ring
    have hf2 : Nat.factorial 2 = 2 := by decide
    rw [hdesc, hf2] at h
    linarith
  have h3 : 2 * (60 * Nat.choose m 5) = 2 * (m * (m - 1) * (m - 2) * Nat.choose (m - 3) 2) := by
    calc 2 * (60 * Nat.choose m 5) = Nat.choose m 5 * 120 := by ring
      _ = m * (m - 1) * (m - 2) * ((m - 3) * (m - 4)) := by rw [h1]; ring
      _ = m * (m - 1) * (m - 2) * (Nat.choose (m - 3) 2 * 2) := by rw [← h2]
      _ = 2 * (m * (m - 1) * (m - 2) * Nat.choose (m - 3) 2) := by ring
  omega

/-- Nonlinear remainder is non-positive for ALL `m ≥ 5` and `0 ≤ d ≤ m`! -/
theorem E5_sub_em_le_linBound (m d : ℕ) (hm : 5 ≤ m) (hd : d ≤ m) :
    E5 m d - (Nat.choose (m - 3) 2 : ℤ) * em m d ≤ linBound m d := by
  rw [E5_closed_form m d hd]
  unfold em linBound
  by_cases hdm : d = m
  · subst d
    simp only [↓reduceIte]
    -- Goal reduces to: 2 * (m - 2) * C(m-3, 2) ≤ 6 * C(m, 5)
    -- Multiply by 10: 20 * (m - 2) * C(m-3, 2) ≤ 60 * C(m, 5) = m*(m-1)*(m-2)*C(m-3, 2)!
    -- True because m * (m - 1) ≥ 5 * 4 = 20!!
    have h60 := sixty_mul_choose_five m hm
    have hm20 : 20 ≤ m * (m - 1) := by
      have h4 : 4 ≤ m - 1 := by omega
      exact Nat.mul_le_mul hm h4
    have hnat : 20 * (m - 2) * Nat.choose (m - 3) 2 ≤ 60 * Nat.choose m 5 := by
      rw [h60]
      have : 20 * ((m - 2) * Nat.choose (m - 3) 2) ≤ (m * (m - 1)) * ((m - 2) * Nat.choose (m - 3) 2) :=
        Nat.mul_le_mul_right _ hm20
      linarith
    have hint : (20 : ℤ) * ((m : ℤ) - 2) * (Nat.choose (m - 3) 2 : ℤ) ≤ 60 * (Nat.choose m 5 : ℤ) := by
      have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
      have hcast := Int.ofNat_le.mpr hnat
      push_cast at hcast
      rw [hm2] at hcast
      linarith
    linarith
  · simp only [hdm, ↓reduceIte, sub_zero]
    have hnonneg : (0 : ℤ) ≤ (Nat.choose d 5 : ℤ) := Nat.cast_nonneg _
    linarith

/-- Key identity: `5 * C(m, 5) = m * C(m - 1, 4)` for `m ≥ 1`. -/
lemma five_mul_choose_five (m : ℕ) (hm : 1 ≤ m) :
    5 * Nat.choose m 5 = m * Nat.choose (m - 1) 4 := by
  cases m with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h := Nat.add_one_mul_choose_eq n 4
    linarith

/--
**Vandermonde 5-Face Defect Lifting Theorem (for every `m ≥ 5`).**

Let `sum_s_m` and `sum_e_m` be the total 3-face slack and vertex excess on `Q_m`
(so `sum_s_m + sum_e_m = 2*(m-2)*(U_m - L_m)`), and suppose every 5-face `H` of `Q_m`
has defect at least `36`, so that summing over all `2^(m-5) * C(m, 5)` five-faces gives
`C(m-3, 2) * sum_s_m + ∑_{v ∈ Q_m} E_5(m, d_v) ≥ 36 * 2^(m-5) * C(m, 5)`,
where `∑_{v ∈ Q_m} d_v = m * 2^(m-1)`.

Then `C(m-3, 2) * (sum_s_m + sum_e_m)` is bounded below by the exact closed-form defect
`2^(m-5) * (52 * C(m, 5) - 32 * C(m-3, 2) * a_m)`, giving a strict drop `Δ_m` below `U_m`
for EVERY `m ≥ 5`!
-/
theorem vandermonde_defect_lift {V : Type*} [Fintype V] (m : ℕ) (hm : 5 ≤ m)
    (d : V → ℕ) (hd_le : ∀ v, d v ≤ m)
    (hcard : Fintype.card V = 2 ^ m)
    (hsum_d : (∑ v : V, (d v : ℤ)) = (m : ℤ) * (2 ^ (m - 1) : ℤ))
    (sum_s_m : ℤ)
    (h5face : (Nat.choose (m - 3) 2 : ℤ) * sum_s_m + (∑ v : V, E5 m (d v)) ≥
              36 * (2 ^ (m - 5) : ℤ) * (Nat.choose m 5 : ℤ)) :
    let k := m / 2
    let sum_e_m : ℤ := ∑ v : V, em m (d v)
    2 * (Nat.choose (m - 3) 2 : ℤ) * (sum_s_m + sum_e_m) ≥
      (2 ^ (m - 5) : ℤ) * (104 * (Nat.choose m 5 : ℤ) -
        64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
        32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ)) := by
  intro k sum_e_m
  -- Step 1: Sum the pointwise inequality E_5(m, d_v) - C(m-3,2) * e_m(d_v) ≤ linBound(m, d_v)
  have hpt : ∑ v : V, (E5 m (d v) - (Nat.choose (m - 3) 2 : ℤ) * em m (d v)) ≤
      ∑ v : V, linBound m (d v) :=
    Finset.sum_le_sum (fun v _ => E5_sub_em_le_linBound m (d v) hm (hd_le v))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hpt
  -- Step 2: Evaluate ∑ v, linBound m (d v) exactly using hcard and hsum_d!
  have hlin : 2 * (∑ v : V, linBound m (d v)) =
      (2 ^ m : ℤ) * (-(Nat.choose m 5 : ℤ) +
        2 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) +
        ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ)) := by
    have hpow : (2 : ℤ) * (2 ^ (m - 1) : ℤ) = (2 ^ m : ℤ) := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    have h5c : (5 : ℤ) * (Nat.choose m 5 : ℤ) = (m : ℤ) * (Nat.choose (m - 1) 4 : ℤ) := by
      have h := five_mul_choose_five m (by omega)
      exact_mod_cast h
    have hexpand : ∑ v : V, linBound m (d v) =
        (Fintype.card V : ℤ) * (2 * (Nat.choose m 5 : ℤ) +
          (Nat.choose (m - 3) 2 : ℤ) * ((Nat.choose k 3 : ℤ) - (k : ℤ) * (Nat.choose k 2 : ℤ))) +
        ((Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ) - (Nat.choose (m - 1) 4 : ℤ)) *
          (∑ v : V, (d v : ℤ)) := by
      unfold linBound
      dsimp only
      have hrew : ∀ v : V,
          2 * (Nat.choose m 5 : ℤ) - (d v : ℤ) * (Nat.choose (m - 1) 4 : ℤ) +
            (Nat.choose (m - 3) 2 : ℤ) * ((Nat.choose k 3 : ℤ) + ((d v : ℤ) - (k : ℤ)) * (Nat.choose k 2 : ℤ)) =
          (2 * (Nat.choose m 5 : ℤ) +
            (Nat.choose (m - 3) 2 : ℤ) * ((Nat.choose k 3 : ℤ) - (k : ℤ) * (Nat.choose k 2 : ℤ))) +
          ((Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ) - (Nat.choose (m - 1) 4 : ℤ)) * (d v : ℤ) := by
        intro v; ring
      rw [Finset.sum_congr rfl (fun v _ => hrew v)]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                 ← Finset.mul_sum]
      ring
    rw [hexpand, hcard, hsum_d]
    have hpow2 : 2 * (((Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ) - (Nat.choose (m - 1) 4 : ℤ)) *
        ((m : ℤ) * (2 ^ (m - 1) : ℤ))) =
        (2 ^ m : ℤ) * ((m : ℤ) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ) -
          (m : ℤ) * (Nat.choose (m - 1) 4 : ℤ)) := by
      rw [← hpow]; ring
    calc 2 * ((2 ^ m : ℤ) * (2 * (Nat.choose m 5 : ℤ) +
              (Nat.choose (m - 3) 2 : ℤ) * ((Nat.choose k 3 : ℤ) - (k : ℤ) * (Nat.choose k 2 : ℤ))) +
            ((Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ) - (Nat.choose (m - 1) 4 : ℤ)) *
              ((m : ℤ) * (2 ^ (m - 1) : ℤ)))
        = (2 ^ m : ℤ) * (4 * (Nat.choose m 5 : ℤ) +
            2 * (Nat.choose (m - 3) 2 : ℤ) * ((Nat.choose k 3 : ℤ) - (k : ℤ) * (Nat.choose k 2 : ℤ))) +
          (2 ^ m : ℤ) * ((m : ℤ) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ) -
            (m : ℤ) * (Nat.choose (m - 1) 4 : ℤ)) := by
            rw [mul_add, hpow2]; ring
      _ = (2 ^ m : ℤ) * (4 * (Nat.choose m 5 : ℤ) - 5 * (Nat.choose m 5 : ℤ) +
            2 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) +
            ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ)) := by
            rw [← h5c]; ring
      _ = _ := by ring
  -- Step 3: Combine h5face, hpt, and hlin!
  have hpow5 : (2 ^ m : ℤ) = 32 * (2 ^ (m - 5) : ℤ) := by
    have : m = (m - 5) + 5 := by omega
    conv_lhs => rw [this, pow_add]
    norm_num; ring
  rw [hpow5] at hlin
  linarith

/-- Closed-form strict drop for EVERY even `m ≥ 6`:
    `10 * (U_m - L_m) ≥ 2^(m - 5) * m * (m + 9)`, equivalently
    `5 * (U_m - L_m) ≥ 2^(m - 6) * m * (m + 9)`. -/
theorem vandermonde_delta_even {V : Type*} [Fintype V] (m : ℕ) (hm : 6 ≤ m) (heven : m % 2 = 0)
    (d : V → ℕ) (hd_le : ∀ v, d v ≤ m)
    (hcard : Fintype.card V = 2 ^ m)
    (hsum_d : (∑ v : V, (d v : ℤ)) = (m : ℤ) * (2 ^ (m - 1) : ℤ))
    (sum_s_m delta : ℤ)
    (hgap : sum_s_m + (∑ v : V, em m (d v)) = 2 * ((m : ℤ) - 2) * delta)
    (h5face : (Nat.choose (m - 3) 2 : ℤ) * sum_s_m + (∑ v : V, E5 m (d v)) ≥
              36 * (2 ^ (m - 5) : ℤ) * (Nat.choose m 5 : ℤ)) :
    10 * delta ≥ (2 ^ (m - 5) : ℤ) * (m : ℤ) * ((m : ℤ) + 9) := by
  have hlift := vandermonde_defect_lift m (by omega) d hd_le hcard hsum_d sum_s_m h5face
  dsimp only at hlift
  rw [hgap] at hlift
  set k := m / 2
  have hmk : (m : ℤ) = 2 * (k : ℤ) := by omega
  have hk3 : 3 ≤ k := by omega
  have hchoose_k3 : (6 : ℤ) * (Nat.choose k 3 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose k 3
    have hdesc : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]; ring
    rw [hdesc] at h
    have hcast : ((k * (k - 1) * (k - 2) : ℕ) : ℤ) = ((Nat.factorial 3 * Nat.choose k 3 : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at hcast
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    rw [hk1, hk2] at hcast
    have hf3 : (Nat.factorial 3 : ℤ) = 6 := by decide
    rw [hf3] at hcast
    linarith
  have h60 : (60 : ℤ) * (Nat.choose m 5 : ℤ) =
      (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (Nat.choose (m - 3) 2 : ℤ) := by
    have h := sixty_mul_choose_five m (by omega)
    have hcast : ((60 * Nat.choose m 5 : ℕ) : ℤ) =
        ((m * (m - 1) * (m - 2) * Nat.choose (m - 3) 2 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hcast
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hm1, hm2] at hcast
    linarith
  have hc_pos : (0 : ℤ) < (Nat.choose (m - 3) 2 : ℤ) := by
    have : 1 ≤ Nat.choose (m - 3) 2 := by
      have : 2 ≤ m - 3 := by omega
      exact Nat.choose_pos this
    omega
  have hm2_pos : (0 : ℤ) < (m : ℤ) - 2 := by omega
  have h15 : 15 * (2 * (Nat.choose (m - 3) 2 : ℤ) * (2 * ((m : ℤ) - 2) * delta)) ≥
      15 * ((2 ^ (m - 5) : ℤ) * (104 * (Nat.choose m 5 : ℤ) -
        64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
        32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))) := by
    linarith
  have hrhs : 15 * (104 * (Nat.choose m 5 : ℤ) -
      64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
      32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ)) =
      6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2) * ((m : ℤ) * ((m : ℤ) + 9)) := by
    have h1 : 15 * (104 * (Nat.choose m 5 : ℤ)) = 26 * (60 * (Nat.choose m 5 : ℤ)) := by ring
    have h2 : 15 * (64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ)) =
        160 * (Nat.choose (m - 3) 2 : ℤ) * (6 * (Nat.choose k 3 : ℤ)) := by ring
    calc 15 * (104 * (Nat.choose m 5 : ℤ) -
            64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
            32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))
        = 26 * (60 * (Nat.choose m 5 : ℤ)) -
          160 * (Nat.choose (m - 3) 2 : ℤ) * (6 * (Nat.choose k 3 : ℤ)) -
          480 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ) := by ring
      _ = 26 * ((m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (Nat.choose (m - 3) 2 : ℤ)) -
          160 * (Nat.choose (m - 3) 2 : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2)) -
          480 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ) := by
          rw [h60, hchoose_k3]
      _ = 6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2) * ((m : ℤ) * ((m : ℤ) + 9)) := by
          rw [hmk]; ring
  have hmul : (6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2)) * (10 * delta) ≥
      (6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2)) * ((2 ^ (m - 5) : ℤ) * (m : ℤ) * ((m : ℤ) + 9)) := by
    have hrew1 : 15 * (2 * (Nat.choose (m - 3) 2 : ℤ) * (2 * ((m : ℤ) - 2) * delta)) =
        (6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2)) * (10 * delta) := by ring
    have hrew2 : 15 * ((2 ^ (m - 5) : ℤ) * (104 * (Nat.choose m 5 : ℤ) -
        64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
        32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))) =
        (6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2)) * ((2 ^ (m - 5) : ℤ) * (m : ℤ) * ((m : ℤ) + 9)) := by
      have : 15 * ((2 ^ (m - 5) : ℤ) * (104 * (Nat.choose m 5 : ℤ) -
          64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
          32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))) =
          (2 ^ (m - 5) : ℤ) * (15 * (104 * (Nat.choose m 5 : ℤ) -
          64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
          32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))) := by ring
      rw [this, hrhs]; ring
    linarith
  have hfac_pos : (0 : ℤ) < 6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2) := by positivity
  nlinarith

/-- Closed-form strict drop for EVERY odd `m ≥ 5`:
    `10 * (U_m - L_m) ≥ 2^(m - 5) * (m - 1) * (m + 10)`.
    In particular, at `m = 5` this yields `U_5 - L_5 ≥ 6` (`L_5 ≤ 138`). -/
theorem vandermonde_delta_odd {V : Type*} [Fintype V] (m : ℕ) (hm : 5 ≤ m) (hodd : m % 2 = 1)
    (d : V → ℕ) (hd_le : ∀ v, d v ≤ m)
    (hcard : Fintype.card V = 2 ^ m)
    (hsum_d : (∑ v : V, (d v : ℤ)) = (m : ℤ) * (2 ^ (m - 1) : ℤ))
    (sum_s_m delta : ℤ)
    (hgap : sum_s_m + (∑ v : V, em m (d v)) = 2 * ((m : ℤ) - 2) * delta)
    (h5face : (Nat.choose (m - 3) 2 : ℤ) * sum_s_m + (∑ v : V, E5 m (d v)) ≥
              36 * (2 ^ (m - 5) : ℤ) * (Nat.choose m 5 : ℤ)) :
    10 * delta ≥ (2 ^ (m - 5) : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) + 10) := by
  have hlift := vandermonde_defect_lift m hm d hd_le hcard hsum_d sum_s_m h5face
  dsimp only at hlift
  rw [hgap] at hlift
  set k := m / 2
  have hmk : (m : ℤ) = 2 * (k : ℤ) + 1 := by omega
  have hk2 : 2 ≤ k := by omega
  have hchoose_k2 : (2 : ℤ) * (Nat.choose k 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose k 2
    have hdesc : k.descFactorial 2 = k * (k - 1) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]; ring
    rw [hdesc] at h
    have hcast : ((k * (k - 1) : ℕ) : ℤ) = ((Nat.factorial 2 * Nat.choose k 2 : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at hcast
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hk1] at hcast
    have hf2 : (Nat.factorial 2 : ℤ) = 2 := by decide
    rw [hf2] at hcast
    linarith
  have hchoose_k3 : (6 : ℤ) * (Nat.choose k 3 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
    by_cases hk2eq : k = 2
    · rw [hk2eq]; decide
    · have hk3 : 3 ≤ k := by omega
      have h := Nat.descFactorial_eq_factorial_mul_choose k 3
      have hdesc : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]; ring
      rw [hdesc] at h
      have hcast : ((k * (k - 1) * (k - 2) : ℕ) : ℤ) = ((Nat.factorial 3 * Nat.choose k 3 : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at hcast
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hk2' : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      rw [hk1, hk2'] at hcast
      have hf3 : (Nat.factorial 3 : ℤ) = 6 := by decide
      rw [hf3] at hcast
      linarith
  have h60 : (60 : ℤ) * (Nat.choose m 5 : ℤ) =
      (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (Nat.choose (m - 3) 2 : ℤ) := by
    have h := sixty_mul_choose_five m hm
    have hcast : ((60 * Nat.choose m 5 : ℕ) : ℤ) =
        ((m * (m - 1) * (m - 2) * Nat.choose (m - 3) 2 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hcast
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hm1, hm2] at hcast
    linarith
  have hc_pos : (0 : ℤ) < (Nat.choose (m - 3) 2 : ℤ) := by
    have : 1 ≤ Nat.choose (m - 3) 2 := by
      have : 2 ≤ m - 3 := by omega
      exact Nat.choose_pos this
    omega
  have hm2_pos : (0 : ℤ) < (m : ℤ) - 2 := by omega
  have h15 : 15 * (2 * (Nat.choose (m - 3) 2 : ℤ) * (2 * ((m : ℤ) - 2) * delta)) ≥
      15 * ((2 ^ (m - 5) : ℤ) * (104 * (Nat.choose m 5 : ℤ) -
        64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
        32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))) := by
    linarith
  have hrhs : 15 * (104 * (Nat.choose m 5 : ℤ) -
      64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
      32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ)) =
      6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2) * (((m : ℤ) - 1) * ((m : ℤ) + 10)) := by
    calc 15 * (104 * (Nat.choose m 5 : ℤ) -
            64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
            32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))
        = 26 * (60 * (Nat.choose m 5 : ℤ)) -
          160 * (Nat.choose (m - 3) 2 : ℤ) * (6 * (Nat.choose k 3 : ℤ)) -
          240 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (2 * (Nat.choose k 2 : ℤ)) := by ring
      _ = 26 * ((m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (Nat.choose (m - 3) 2 : ℤ)) -
          160 * (Nat.choose (m - 3) 2 : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2)) -
          240 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) := by
          rw [h60, hchoose_k3, hchoose_k2]
      _ = 6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2) * (((m : ℤ) - 1) * ((m : ℤ) + 10)) := by
          rw [hmk]; ring
  have hmul : (6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2)) * (10 * delta) ≥
      (6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2)) * ((2 ^ (m - 5) : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) + 10)) := by
    have hrew1 : 15 * (2 * (Nat.choose (m - 3) 2 : ℤ) * (2 * ((m : ℤ) - 2) * delta)) =
        (6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2)) * (10 * delta) := by ring
    have hrew2 : 15 * ((2 ^ (m - 5) : ℤ) * (104 * (Nat.choose m 5 : ℤ) -
        64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
        32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))) =
        (6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2)) * ((2 ^ (m - 5) : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) + 10)) := by
      have : 15 * ((2 ^ (m - 5) : ℤ) * (104 * (Nat.choose m 5 : ℤ) -
          64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
          32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))) =
          (2 ^ (m - 5) : ℤ) * (15 * (104 * (Nat.choose m 5 : ℤ) -
          64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
          32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ))) := by ring
      rw [this, hrhs]; ring
    linarith
  have hfac_pos : (0 : ℤ) < 6 * (Nat.choose (m - 3) 2 : ℤ) * ((m : ℤ) - 2) := by positivity
  nlinarith

/-- Concrete verified upper-bound improvements from the Vandermonde lifting theorem for `m = 5..10`. -/
def derangement : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (derangement (n + 1) + derangement n)

/-- Improved upper bound `μ_m_bound m` from our Vandermonde 5-face defect lifting theorem. -/
def muUpperBound (m : ℕ) : ℕ :=
  let k := m / 2
  let Fm := 2 ^ (m - 3) * Nat.choose m 3
  -- 2 * (m - 2) * U_m = 2 * (2m + 1) * Fm - 2^m * (C(k, 3) + (m/2 - k) * C(k, 2))
  let two_am := 2 * Nat.choose k 3 + (m - 2 * k) * Nat.choose k 2
  let Um := (2 * (2 * m + 1) * Fm - 2 ^ (m - 1) * two_am) / (2 * (m - 2))
  let delta_m :=
    if m = 5 then 6
    else if m % 2 = 0 then (2 ^ (m - 6) * m * (m + 9) + 4) / 5
    else (2 ^ (m - 6) * (m - 1) * (m + 10) + 4) / 5
  let Lm := Um - delta_m
  let higher := ∑ j ∈ Finset.Icc 4 m, 2 ^ (m - j) * Nat.choose m j * derangement j
  let raw := Lm + higher
  if raw % 2 = 0 then raw - 1 else raw

theorem concrete_upper_bounds :
    muUpperBound 5 = 271 ∧
    muUpperBound 6 = 1827 ∧
    muUpperBound 7 = 13387 ∧
    muUpperBound 8 = 108851 ∧
    muUpperBound 9 = 984629 ∧
    muUpperBound 10 = 9859909 := by
  decide

end NashM5
