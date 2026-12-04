import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for Five-Player Binary-Action Normal-Form Games

Defines a 5-player binary-action game via its corner payoff-difference table `T : Fin 5 → Fin 16 → ℤ`,
the exact multilinear payoff-difference functions `delta T i x`, their exact partial derivatives
`dDelta` and `d2Delta`, regular Nash equilibria (`IsRegularNashEq`), and the integer game `T193`.
-/

namespace NashM5

/-- The `b`-th opponent of player `i` in strictly increasing order (`Fin 4 → Fin 5`). -/
def oppIdx (i : Fin 5) (b : Fin 4) : Fin 5 :=
  if b.val < i.val then ⟨b.val, by omega⟩ else ⟨b.val + 1, by omega⟩

lemma oppIdx_ne (i : Fin 5) (b : Fin 4) : oppIdx i b ≠ i := by
  revert i b; decide

lemma oppIdx_injective (i : Fin 5) : Function.Injective (oppIdx i) := by
  intro b1 b2 h
  revert i b1 b2 h; decide

/-- Bit `b` (MSB = `b = 0`, LSB = `b = 3`) of a 4-bit corner mask `m : Fin 16`. -/
def maskBit (m : Fin 16) (b : Fin 4) : Bool :=
  (m.val >>> (3 - b.val)) &&& 1 == 1

/-- Corner payoff-difference table for a 5-player binary normal-form game. -/
abbrev Table5 := Fin 5 → Fin 16 → ℤ

/-- Multilinear basis weight for opponent profile `m : Fin 16` at strategy profile `x : Fin 5 → ℝ`. -/
def basisWeight (i : Fin 5) (m : Fin 16) (x : Fin 5 → ℝ) : ℝ :=
  ∏ b : Fin 4, if maskBit m b then x (oppIdx i b) else (1 - x (oppIdx i b))

/-- Exact multilinear payoff difference `Δ_i(x)` (payoff of action 1 minus action 0). -/
def delta (T : Table5) (i : Fin 5) (x : Fin 5 → ℝ) : ℝ :=
  ∑ m : Fin 16, (T i m : ℝ) * basisWeight i m x

/-- Exact first partial derivative `∂Δ_i / ∂x_a` at `x`. -/
def dDelta (T : Table5) (i a : Fin 5) (x : Fin 5 → ℝ) : ℝ :=
  ∑ m : Fin 16, (T i m : ℝ) *
    ∑ b : Fin 4, if oppIdx i b = a then
      (if maskBit m b then (1 : ℝ) else -1) *
        ∏ b' ∈ Finset.univ.erase b,
          (if maskBit m b' then x (oppIdx i b') else (1 - x (oppIdx i b')))
    else 0

/-- Exact second partial derivative `∂²Δ_i / (∂x_a ∂x_b)` at `x`. -/
def d2Delta (T : Table5) (i a c : Fin 5) (x : Fin 5 → ℝ) : ℝ :=
  ∑ m : Fin 16, (T i m : ℝ) *
    ∑ b1 : Fin 4, ∑ b2 ∈ Finset.univ.erase b1,
      if oppIdx i b1 = a ∧ oppIdx i b2 = c then
        (if maskBit m b1 then (1 : ℝ) else -1) *
        (if maskBit m b2 then (1 : ℝ) else -1) *
          ∏ b' ∈ (Finset.univ.erase b1).erase b2,
            (if maskBit m b' then x (oppIdx i b') else (1 - x (oppIdx i b')))
      else 0

/-- Active Jacobian matrix `J_S(x) = (∂Δ_{S_r} / ∂x_{S_c})_{r, c}` on active support `S`. -/
def activeJacobian (T : Table5) {k : ℕ} (S : Fin k → Fin 5) (x : Fin 5 → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun r c => dDelta T (S r) (S c) x

/-- Standard Nash equilibrium condition for a 5-player binary game. -/
def IsNashEq (T : Table5) (x : Fin 5 → ℝ) : Prop :=
  (∀ i : Fin 5, 0 ≤ x i ∧ x i ≤ 1) ∧
  (∀ i : Fin 5, (0 < x i → 0 ≤ delta T i x) ∧ (x i < 1 → delta T i x ≤ 0))

/--
Regular Nash equilibrium supported on active players `S : Fin k → Fin 5`:
- `S` is injective (distinct active players);
- every active player strictly mixes (`0 < x_i < 1`) and is indifferent (`Δ_i(x) = 0`);
- every inactive player plays a pure action (`0` or `1`) with a STRICT best-response margin;
- the active Jacobian `J_S(x)` is nonsingular (`Matrix.det (activeJacobian T S x) ≠ 0`).
-/
def IsRegularNashEq (T : Table5) {k : ℕ} (S : Fin k → Fin 5) (x : Fin 5 → ℝ) : Prop :=
  Function.Injective S ∧
  (∀ r : Fin k, 0 < x (S r) ∧ x (S r) < 1 ∧ delta T (S r) x = 0) ∧
  (∀ i : Fin 5, (∀ r : Fin k, S r ≠ i) →
    (x i = 0 ∧ delta T i x < 0) ∨ (x i = 1 ∧ 0 < delta T i x)) ∧
  Matrix.det (activeJacobian T S x) ≠ 0

theorem IsRegularNashEq.isNashEq {T : Table5} {k : ℕ} {S : Fin k → Fin 5} {x : Fin 5 → ℝ}
    (h : IsRegularNashEq T S x) : IsNashEq T x := by
  rcases h with ⟨_, hact, hinact, _⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : ∃ r : Fin k, S r = i
    · rcases hi with ⟨r, rfl⟩
      have hr := hact r
      exact ⟨le_of_lt hr.1, le_of_lt hr.2.1⟩
    · have hi' : ∀ r : Fin k, S r ≠ i := fun r hr => hi ⟨r, hr⟩
      rcases hinact i hi' with ⟨h0, _⟩ | ⟨h1, _⟩
      · rw [h0]; exact ⟨le_refl 0, zero_le_one⟩
      · rw [h1]; exact ⟨zero_le_one, le_refl 1⟩
  · by_cases hi : ∃ r : Fin k, S r = i
    · rcases hi with ⟨r, rfl⟩
      have hr := hact r
      exact ⟨fun _ => le_of_eq hr.2.2.symm, fun _ => le_of_eq hr.2.2⟩
    · have hi' : ∀ r : Fin k, S r ≠ i := fun r hr => hi ⟨r, hr⟩
      rcases hinact i hi' with ⟨h0, hneg⟩ | ⟨h1, hpos⟩
      · rw [h0]; exact ⟨fun hc => absurd hc (lt_irrefl 0), fun _ => le_of_lt hneg⟩
      · rw [h1]; exact ⟨fun _ => le_of_lt hpos, fun hc => absurd hc (lt_irrefl 1)⟩

/-- Helper: derivative of a single factor `if flag then t else (1 - t)` along coordinate `a`. -/
lemma hasDerivAt_coordFactor (flag : Bool) (i a : Fin 5) (b : Fin 4) (x : Fin 5 → ℝ) :
    HasDerivAt (fun t : ℝ => if flag then Function.update x a t (oppIdx i b)
                             else 1 - Function.update x a t (oppIdx i b))
      (if oppIdx i b = a then (if flag then (1 : ℝ) else -1) else 0) (x a) := by
  by_cases hba : oppIdx i b = a
  · subst hba
    simp only [Function.update_self, ↓reduceIte]
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := (hasDerivAt_const (x (oppIdx i b)) (1 : ℝ)).fun_sub (hasDerivAt_id (x (oppIdx i b)))
      simpa using h
    · simp only [↓reduceIte]
      exact hasDerivAt_id (x (oppIdx i b))
  · simp only [Function.update_of_ne hba, hba, ↓reduceIte]
    exact hasDerivAt_const (x a) _

/-- Product rule over a Finset for real functions. -/
lemma hasDerivAt_finsetProd {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction with
  | empty =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have hf_a : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, HasDerivAt (f i) (f' i) x :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod := hf_a.mul (ih hf_s)
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = (fun t => f a t * ∏ i ∈ s, f i t) := by
      ext t; exact Finset.prod_insert ha
    rw [hfun]
    convert hprod using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

/-- `dDelta T i a x` is the genuine calculus partial derivative `∂Δ_i / ∂x_a` at `x`. -/
lemma hasDerivAt_delta (T : Table5) (i a : Fin 5) (x : Fin 5 → ℝ) :
    HasDerivAt (fun t : ℝ => delta T i (Function.update x a t)) (dDelta T i a x) (x a) := by
  unfold delta dDelta basisWeight
  apply HasDerivAt.fun_sum
  intro m _
  apply HasDerivAt.const_mul
  have hprod := hasDerivAt_finsetProd (Finset.univ : Finset (Fin 4))
    (fun b t => if maskBit m b then Function.update x a t (oppIdx i b)
                else 1 - Function.update x a t (oppIdx i b))
    (fun b => if oppIdx i b = a then (if maskBit m b then (1 : ℝ) else -1) else 0)
    (x a)
    (fun b _ => hasDerivAt_coordFactor (maskBit m b) i a b x)
  convert hprod using 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hba : oppIdx i b = a
  · simp only [hba, ↓reduceIte, Function.update_eq_self]
  · simp only [hba, ↓reduceIte, zero_mul]

/-- `d2Delta T i a c x` is the genuine calculus partial derivative `∂(dDelta T i a) / ∂x_c` at `x`. -/
lemma hasDerivAt_dDelta (T : Table5) (i a c : Fin 5) (x : Fin 5 → ℝ) :
    HasDerivAt (fun t : ℝ => dDelta T i a (Function.update x c t)) (d2Delta T i a c x) (x c) := by
  unfold dDelta d2Delta
  apply HasDerivAt.fun_sum
  intro m _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro b1 _
  by_cases hb1 : oppIdx i b1 = a
  · simp only [hb1, ↓reduceIte, true_and]
    have hprod := (hasDerivAt_finsetProd (Finset.univ.erase b1)
      (fun b2 t => if maskBit m b2 then Function.update x c t (oppIdx i b2)
                   else 1 - Function.update x c t (oppIdx i b2))
      (fun b2 => if oppIdx i b2 = c then (if maskBit m b2 then (1 : ℝ) else -1) else 0)
      (x c)
      (fun b2 _ => hasDerivAt_coordFactor (maskBit m b2) i c b2 x)).const_mul
      (if maskBit m b1 then (1 : ℝ) else -1)
    convert hprod using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b2 _
    by_cases hb2 : oppIdx i b2 = c
    · simp only [hb2, ↓reduceIte, Function.update_eq_self]
      ring
    · simp only [hb2, ↓reduceIte, zero_mul, mul_zero]
  · simp only [hb1, ↓reduceIte, false_and, Finset.sum_const_zero]
    exact hasDerivAt_const (x c) 0

/-- Exact integer payoff-difference table `T_193` attaining 193 regular Nash equilibria. -/
def T193_rows : Vector (Vector ℤ 16) 5 :=
  #v[
    #v[30793, -326024, -94449, 1000000, -1666, 17640, 5110, -54107,
       -4769, 50493, 14628, -154875, 258, -2732, -791, 8380],
    #v[11945, -5939, -3965, 1971, -147759, 73460, 49047, -24384,
       -80844, 40192, 26835, -13341, 1000000, -497158, -331940, 165027],
    #v[26476, -34848, -27610, 21464, -691, 253, 239, -429,
       -1000000, 584139, 366299, -384778, 3216, -7577, -2202, 2730],
    #v[4902, -431, -11030, 189, -621752, 4156, 988499, -2584,
       -7754, 96, 18818, -854, 1000000, -12146, -728406, 748],
    #v[1091, -34570, -423, 18454, -23994, 1000000, 2080, -136693,
       -43, 26201, 61, -2842, 4541, -219319, -306, 19189]
  ]

def T193 : Table5 := fun i m => (T193_rows.get i).get m

end NashM5
