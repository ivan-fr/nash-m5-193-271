import NashM5.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# General-Dimension `ℓ_∞` Krawczyk–Banach Engine for Five-Player Binary Games

Self-contained, pure-Mathlib proof of the `k`-dimensional `ℓ_∞` Krawczyk contraction
theorem (`0 ≤ k ≤ 5`) for multilinear payoff-difference systems on `[0, 1]^5`, together
with a sound pure-`Int` dyadic box certifier (`C = 36`, `R = 28`, `E = 32`).

Strictly Mathlib-only, verified by pure kernel reduction and standard foundations.
-/

open Set

namespace NashM5

/-! ### 1. Active-Coordinate Embedding and Box Geometry -/

/-- Embed active coordinates `u : Fin k → ℝ` into a full 5-player profile `Fin 5 → ℝ`,
    keeping inactive players fixed at `c`. -/
def embed (c : Fin 5 → ℝ) {k : ℕ} (S : Fin k → Fin 5) (u : Fin k → ℝ) : Fin 5 → ℝ :=
  fun i =>
    match (List.finRange k).find? (fun r => decide (S r = i)) with
    | some r => u r
    | none => c i

lemma embed_active (c : Fin 5 → ℝ) {k : ℕ} {S : Fin k → Fin 5} (hS : Function.Injective S)
    (u : Fin k → ℝ) (r : Fin k) :
    embed c S u (S r) = u r := by
  unfold embed
  cases hfind : (List.finRange k).find? (fun r' => decide (S r' = S r)) with
  | none =>
    have hmem : r ∈ List.finRange k := List.mem_finRange r
    have hfalse := List.find?_eq_none.mp hfind r hmem
    simp at hfalse
  | some r' =>
    have hpred := List.find?_some hfind
    have heq : S r' = S r := of_decide_eq_true hpred
    rw [hS heq]

lemma embed_inactive (c : Fin 5 → ℝ) {k : ℕ} {S : Fin k → Fin 5}
    (u : Fin k → ℝ) {i : Fin 5} (hi : ∀ r : Fin k, S r ≠ i) :
    embed c S u i = c i := by
  unfold embed
  have hnone : (List.finRange k).find? (fun r => decide (S r = i)) = none := by
    rw [List.find?_eq_none]
    intro r _
    simp [hi r]
  rw [hnone]

lemma embed_update (c : Fin 5 → ℝ) {k : ℕ} {S : Fin k → Fin 5} (hS : Function.Injective S)
    (u : Fin k → ℝ) (r : Fin k) (t : ℝ) :
    embed c S (Function.update u r t) = Function.update (embed c S u) (S r) t := by
  ext i
  by_cases hi : ∃ r' : Fin k, S r' = i
  · rcases hi with ⟨r', rfl⟩
    rw [embed_active c hS]
    by_cases hrr' : r' = r
    · subst hrr'
      simp [Function.update_self]
    · have hne : S r' ≠ S r := fun h => hrr' (hS h)
      rw [Function.update_of_ne hrr', Function.update_of_ne hne, embed_active c hS]
  · have hi' : ∀ r' : Fin k, S r' ≠ i := fun r' h => hi ⟨r', h⟩
    rw [embed_inactive c _ hi', Function.update_of_ne (hi' r).symm, embed_inactive c _ hi']

/-- Closed `ℓ_∞` box in `Fin k → ℝ` centered at `u0` of radius `δ`. -/
def closedBox {k : ℕ} (u0 : Fin k → ℝ) (δ : ℝ) : Set (Fin k → ℝ) :=
  {u | ∀ r : Fin k, |u r - u0 r| ≤ δ}

lemma closedBox_isClosed {k : ℕ} (u0 : Fin k → ℝ) (δ : ℝ) :
    IsClosed (closedBox u0 δ) := by
  have heq : closedBox u0 δ = ⋂ r : Fin k, {u : Fin k → ℝ | |u r - u0 r| ≤ δ} := by
    ext u; simp [closedBox]
  rw [heq]
  exact isClosed_iInter (fun r =>
    isClosed_le ((continuous_apply r).sub continuous_const).abs continuous_const)

lemma mem_closedBox_center {k : ℕ} (u0 : Fin k → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    u0 ∈ closedBox u0 δ := by
  intro r; simp [hδ]

lemma dist_le_of_coord {k : ℕ} (u v : Fin k → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r : Fin k, |u r - v r| ≤ M) :
    dist u v ≤ M := by
  rw [dist_pi_le_iff hM]
  intro r
  simpa [Real.dist_eq] using h r

lemma coord_abs_le_dist {k : ℕ} (u v : Fin k → ℝ) (r : Fin k) :
    |u r - v r| ≤ dist u v := by
  simpa [Real.dist_eq] using dist_le_pi_dist u v r

/-! ### 2. Coordinate-by-Coordinate Mean Value Theorem on Boxes -/

/-- 1D MVT along a single coordinate inside a closed interval `[c0 - δ, c0 + δ]`. -/
lemma mvt_1d_box {g g' : ℝ → ℝ} {a b c0 δ M : ℝ}
    (ha : |a - c0| ≤ δ) (hb : |b - c0| ≤ δ)
    (hderiv : ∀ t, |t - c0| ≤ δ → HasDerivAt g (g' t) t)
    (hbound : ∀ t, |t - c0| ≤ δ → |g' t| ≤ M) :
    |g b - g a| ≤ M * |b - a| := by
  have hconv : Convex ℝ {t : ℝ | |t - c0| ≤ δ} := by
    have heq : {t : ℝ | |t - c0| ≤ δ} = Set.Icc (c0 - δ) (c0 + δ) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith
    rw [heq]
    exact convex_Icc _ _
  have hsub : ∀ t ∈ {t : ℝ | |t - c0| ≤ δ}, HasDerivWithinAt g (g' t) {t : ℝ | |t - c0| ≤ δ} t :=
    fun t ht => (hderiv t ht).hasDerivWithinAt
  have hnorm : ∀ t ∈ {t : ℝ | |t - c0| ≤ δ}, ‖g' t‖ ≤ M := fun t ht => by
    simpa [Real.norm_eq_abs] using hbound t ht
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hsub hnorm ha hb
  simpa [Real.norm_eq_abs] using h

/-- Coordinate-by-coordinate MVT on `closedBox u0 δ`:
    if `|∂g/∂u_r(w)| ≤ M r` on the box, then `|g v - g u| ≤ (∑ r, M r) * dist v u`. -/
lemma lipschitz_on_box {k : ℕ} {u0 : Fin k → ℝ} {δ : ℝ}
    (g : (Fin k → ℝ) → ℝ) {dg : Fin k → (Fin k → ℝ) → ℝ} {M : Fin k → ℝ}
    (hderiv : ∀ w ∈ closedBox u0 δ, ∀ r : Fin k,
      HasDerivAt (fun t => g (Function.update w r t)) (dg r w) (w r))
    (hbound : ∀ w ∈ closedBox u0 δ, ∀ r : Fin k, |dg r w| ≤ M r)
    {u v : Fin k → ℝ} (hu : u ∈ closedBox u0 δ) (hv : v ∈ closedBox u0 δ) :
    |g v - g u| ≤ (∑ r : Fin k, M r) * dist v u := by
  -- Prefix interpolation w j r = if r.val < j then v r else u r
  let w : ℕ → (Fin k → ℝ) := fun j r => if r.val < j then v r else u r
  have hw_mem : ∀ j, w j ∈ closedBox u0 δ := by
    intro j r
    dsimp only [w]
    split_ifs
    · exact hv r
    · exact hu r
  have hw_step : ∀ j (hj : j < k),
      |g (w (j + 1)) - g (w j)| ≤ M ⟨j, hj⟩ * dist v u := by
    intro j hj
    let r : Fin k := ⟨j, hj⟩
    have hupd : w (j + 1) = Function.update (w j) r (v r) := by
      ext s
      dsimp only [w, r]
      by_cases hsr : s = ⟨j, hj⟩
      · subst hsr; simp
      · have hne : s.val ≠ j := fun h => hsr (Fin.ext h)
        rw [Function.update_of_ne hsr]
        by_cases hlt : s.val < j
        · have hlt' : s.val < j + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ s.val < j + 1 := by omega
          simp [hlt, hlt']
    have hwjr : w j r = u r := by simp [w, r]
    have h1d : ∀ t, |t - u0 r| ≤ δ →
        HasDerivAt (fun s => g (Function.update (w j) r s))
          (dg r (Function.update (w j) r t)) t := by
      intro t ht
      have hw'_mem : Function.update (w j) r t ∈ closedBox u0 δ := by
        intro s
        by_cases hsr : s = r
        · subst hsr; simpa [Function.update_self] using ht
        · rw [Function.update_of_ne hsr]; exact hw_mem j s
      have hd := hderiv (Function.update (w j) r t) hw'_mem r
      simpa [Function.update_idem, Function.update_self] using hd
    have h1d_b : ∀ t, |t - u0 r| ≤ δ → |dg r (Function.update (w j) r t)| ≤ M r := by
      intro t ht
      have hw'_mem : Function.update (w j) r t ∈ closedBox u0 δ := by
        intro s
        by_cases hsr : s = r
        · subst hsr; simpa [Function.update_self] using ht
        · rw [Function.update_of_ne hsr]; exact hw_mem j s
      exact hbound _ hw'_mem r
    have hmvt := mvt_1d_box (hu r) (hv r) h1d h1d_b
    have hupd_u : Function.update (w j) r (u r) = w j := by
      rw [← hwjr]; exact Function.update_eq_self r (w j)
    have hstep_eq : g (w (j + 1)) - g (w j) =
        g (Function.update (w j) r (v r)) - g (Function.update (w j) r (u r)) := by
      rw [hupd, hupd_u]
    rw [hstep_eq]
    have hMr_nn : 0 ≤ M r := le_trans (abs_nonneg _) (h1d_b (u r) (hu r))
    calc |g (Function.update (w j) r (v r)) - g (Function.update (w j) r (u r))|
        ≤ M r * |v r - u r| := hmvt
      _ ≤ M r * dist v u := mul_le_mul_of_nonneg_left (coord_abs_le_dist v u r) hMr_nn
  -- Telescope from j = 0 to j = k
  have htel : ∀ n (hn : n ≤ k),
      |g (w n) - g (w 0)| ≤ (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < n), M r) * dist v u := by
    intro n
    induction n with
    | zero =>
      intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < k := by omega
      have htri : |g (w (n + 1)) - g (w 0)| ≤
          |g (w (n + 1)) - g (w n)| + |g (w n) - g (w 0)| := by
        have : g (w (n + 1)) - g (w 0) = (g (w (n + 1)) - g (w n)) + (g (w n) - g (w 0)) := by ring
        rw [this]; exact abs_add_le _ _
      have hset : Finset.univ.filter (fun r : Fin k => r.val < n + 1) =
          insert ⟨n, hlt⟩ (Finset.univ.filter (fun r : Fin k => r.val < n)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨n, hlt⟩ : Fin k) ∉ Finset.univ.filter (fun r : Fin k => r.val < n) := by
        simp
      rw [hset, Finset.sum_insert hnotmem, add_mul]
      exact le_trans htri (add_le_add (hw_step n hlt) (ih (by omega)))
  have hwk : w k = v := by
    ext r; simp [w, r.isLt]
  have hw0 : w 0 = u := by
    ext r; simp [w]
  have hfilt : Finset.univ.filter (fun r : Fin k => r.val < k) = Finset.univ := by
    ext r; simp
  have hres := htel k (le_refl k)
  rw [hwk, hw0, hfilt] at hres
  exact hres

/-! ### 3. Elementary Corner Bounds on `dDelta` and `d2Delta` over `[0, 1]^5` -/

/-- Sum of absolute corner entries `S_abs T i = ∑_m |T i m|`. -/
def sumAbsRow (T : Table5) (i : Fin 5) : ℤ :=
  ∑ m : Fin 16, |T i m|

lemma abs_coordFactor_le_one (flag : Bool) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    |if flag then y else 1 - y| ≤ 1 := by
  cases flag
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]; linarith
  · simp only [↓reduceIte]
    rw [abs_of_nonneg h0]; exact h1

lemma abs_prod_coordFactors_le_one (i : Fin 5) (m : Fin 16) (s : Finset (Fin 4))
    (x : Fin 5 → ℝ) (hx : ∀ j : Fin 5, 0 ≤ x j ∧ x j ≤ 1) :
    |∏ b ∈ s, (if maskBit m b then x (oppIdx i b) else 1 - x (oppIdx i b))| ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := abs_coordFactor_le_one (maskBit m a) (hx (oppIdx i a)).1 (hx (oppIdx i a)).2
    calc |if maskBit m a then x (oppIdx i a) else 1 - x (oppIdx i a)| * |∏ b ∈ s, _|
        ≤ 1 * 1 := mul_le_mul h1 ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Uniform bound `|dDelta T i a x| ≤ sumAbsRow T i` for all `x ∈ [0, 1]^5`. -/
lemma abs_dDelta_le_sumAbsRow (T : Table5) (i a : Fin 5)
    (x : Fin 5 → ℝ) (hx : ∀ j : Fin 5, 0 ≤ x j ∧ x j ≤ 1) :
    |dDelta T i a x| ≤ (sumAbsRow T i : ℝ) := by
  unfold dDelta sumAbsRow
  push_cast
  calc |∑ m : Fin 16, (T i m : ℝ) *
        ∑ b : Fin 4, if oppIdx i b = a then
          (if maskBit m b then (1 : ℝ) else -1) *
            ∏ b' ∈ Finset.univ.erase b,
              (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
        else 0|
      ≤ ∑ m : Fin 16, |(T i m : ℝ) *
        ∑ b : Fin 4, if oppIdx i b = a then
          (if maskBit m b then (1 : ℝ) else -1) *
            ∏ b' ∈ Finset.univ.erase b,
              (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
        else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin 16, |(T i m : ℝ)| := by
        apply Finset.sum_le_sum
        intro m _
        rw [abs_mul]
        have hinner : |∑ b : Fin 4, if oppIdx i b = a then
            (if maskBit m b then (1 : ℝ) else -1) *
              ∏ b' ∈ Finset.univ.erase b,
                (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
            else 0| ≤ 1 := by
          by_cases hex : ∃ b0 : Fin 4, oppIdx i b0 = a
          · rcases hex with ⟨b0, hb0⟩
            have hsum_single : (∑ b : Fin 4, if oppIdx i b = a then
                (if maskBit m b then (1 : ℝ) else -1) *
                  ∏ b' ∈ Finset.univ.erase b,
                    (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
                else 0) =
                (if maskBit m b0 then (1 : ℝ) else -1) *
                  ∏ b' ∈ Finset.univ.erase b0,
                    (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b')) := by
              rw [Finset.sum_eq_single b0]
              · simp [hb0]
              · intro b _ hne
                have : oppIdx i b ≠ a := fun h => hne (oppIdx_injective i (h.trans hb0.symm))
                simp [this]
              · intro h; exact absurd (Finset.mem_univ b0) h
            rw [hsum_single, abs_mul]
            have hsgn : |if maskBit m b0 then (1 : ℝ) else -1| = 1 := by
              cases maskBit m b0 <;> norm_num
            rw [hsgn, one_mul]
            exact abs_prod_coordFactors_le_one i m _ x hx
          · have hzero : (∑ b : Fin 4, if oppIdx i b = a then
                (if maskBit m b then (1 : ℝ) else -1) *
                  ∏ b' ∈ Finset.univ.erase b,
                    (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
                else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro b _
              have : oppIdx i b ≠ a := fun h => hex ⟨b, h⟩
              simp [this]
            rw [hzero, abs_zero]; norm_num
        calc |(T i m : ℝ)| * |∑ b : Fin 4, _| ≤ |(T i m : ℝ)| * 1 :=
              mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
          _ = |(T i m : ℝ)| := mul_one _

/-- Uniform bound `|d2Delta T i a c x| ≤ sumAbsRow T i` for all `x ∈ [0, 1]^5`. -/
lemma abs_d2Delta_le_sumAbsRow (T : Table5) (i a c : Fin 5)
    (x : Fin 5 → ℝ) (hx : ∀ j : Fin 5, 0 ≤ x j ∧ x j ≤ 1) :
    |d2Delta T i a c x| ≤ (sumAbsRow T i : ℝ) := by
  unfold d2Delta sumAbsRow
  push_cast
  calc |∑ m : Fin 16, (T i m : ℝ) *
        ∑ b1 : Fin 4, ∑ b2 ∈ Finset.univ.erase b1,
          if oppIdx i b1 = a ∧ oppIdx i b2 = c then
            (if maskBit m b1 then (1 : ℝ) else -1) *
            (if maskBit m b2 then (1 : ℝ) else -1) *
              ∏ b' ∈ (Finset.univ.erase b1).erase b2,
                (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
          else 0|
      ≤ ∑ m : Fin 16, |(T i m : ℝ) *
        ∑ b1 : Fin 4, ∑ b2 ∈ Finset.univ.erase b1,
          if oppIdx i b1 = a ∧ oppIdx i b2 = c then
            (if maskBit m b1 then (1 : ℝ) else -1) *
            (if maskBit m b2 then (1 : ℝ) else -1) *
              ∏ b' ∈ (Finset.univ.erase b1).erase b2,
                (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin 16, |(T i m : ℝ)| := by
        apply Finset.sum_le_sum
        intro m _
        rw [abs_mul]
        have hinner : |∑ b1 : Fin 4, ∑ b2 ∈ Finset.univ.erase b1,
            if oppIdx i b1 = a ∧ oppIdx i b2 = c then
              (if maskBit m b1 then (1 : ℝ) else -1) *
              (if maskBit m b2 then (1 : ℝ) else -1) *
                ∏ b' ∈ (Finset.univ.erase b1).erase b2,
                  (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
            else 0| ≤ 1 := by
          by_cases hex : ∃ b1 : Fin 4, ∃ b2 ∈ Finset.univ.erase b1, oppIdx i b1 = a ∧ oppIdx i b2 = c
          · rcases hex with ⟨b1, b2, hb2_mem, hb1, hb2⟩
            have h1 : (∑ b1' : Fin 4, ∑ b2' ∈ Finset.univ.erase b1',
                if oppIdx i b1' = a ∧ oppIdx i b2' = c then
                  (if maskBit m b1' then (1 : ℝ) else -1) *
                  (if maskBit m b2' then (1 : ℝ) else -1) *
                    ∏ b' ∈ (Finset.univ.erase b1').erase b2',
                      (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
                else 0) =
                (if maskBit m b1 then (1 : ℝ) else -1) *
                (if maskBit m b2 then (1 : ℝ) else -1) *
                  ∏ b' ∈ (Finset.univ.erase b1).erase b2,
                    (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b')) := by
              rw [Finset.sum_eq_single b1]
              · rw [Finset.sum_eq_single b2]
                · simp [hb1, hb2]
                · intro b2' _ hne
                  have : oppIdx i b2' ≠ c := fun h => hne (oppIdx_injective i (h.trans hb2.symm))
                  simp [this]
                · intro h; exact absurd hb2_mem h
              · intro b1' _ hne
                apply Finset.sum_eq_zero
                intro b2' _
                have : oppIdx i b1' ≠ a := fun h => hne (oppIdx_injective i (h.trans hb1.symm))
                simp [this]
              · intro h; exact absurd (Finset.mem_univ b1) h
            rw [h1, abs_mul, abs_mul]
            have hs1 : |if maskBit m b1 then (1 : ℝ) else -1| = 1 := by
              cases maskBit m b1 <;> norm_num
            have hs2 : |if maskBit m b2 then (1 : ℝ) else -1| = 1 := by
              cases maskBit m b2 <;> norm_num
            rw [hs1, hs2, one_mul, one_mul]
            exact abs_prod_coordFactors_le_one i m _ x hx
          · have hzero : (∑ b1 : Fin 4, ∑ b2 ∈ Finset.univ.erase b1,
                if oppIdx i b1 = a ∧ oppIdx i b2 = c then
                  (if maskBit m b1 then (1 : ℝ) else -1) *
                  (if maskBit m b2 then (1 : ℝ) else -1) *
                    ∏ b' ∈ (Finset.univ.erase b1).erase b2,
                      (if maskBit m b' then x (oppIdx i b') else 1 - x (oppIdx i b'))
                else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro b1 _
              apply Finset.sum_eq_zero
              intro b2 hb2
              have : ¬ (oppIdx i b1 = a ∧ oppIdx i b2 = c) := fun h => hex ⟨b1, b2, hb2, h⟩
              simp [this]
            rw [hzero, abs_zero]; norm_num
        calc |(T i m : ℝ)| * |∑ b1 : Fin 4, _| ≤ |(T i m : ℝ)| * 1 :=
              mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
          _ = |(T i m : ℝ)| := mul_one _

/-! ### 4. Nonsingularity from `ℓ_∞` Diagonal Dominance -/

/-- If `‖I - B * J‖_∞ ≤ 1 / 2`, then both `B` and `J` are nonsingular (`det ≠ 0`). -/
lemma det_ne_zero_of_infNorm_sub_le_half {k : ℕ} (B J : Matrix (Fin k) (Fin k) ℝ)
    (hdom : ∀ p : Fin k, ∑ q : Fin k, |(1 - B * J) p q| ≤ (1 : ℝ) / 2) :
    Matrix.det B ≠ 0 ∧ Matrix.det J ≠ 0 := by
  have hBJ_inj : Function.Injective (Matrix.mulVec (B * J)) := by
    intro v1 v2 h
    have hv : (B * J).mulVec (v1 - v2) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    have hzero : v1 - v2 = 0 := by
      by_contra hne
      have hpos : 0 < dist (v1 - v2) 0 := dist_pos.mpr hne
      have hcoord : ∀ p : Fin k, |(v1 - v2) p| ≤ ((1 : ℝ) / 2) * dist (v1 - v2) 0 := by
        intro p
        have heq : (v1 - v2) p = ((1 - B * J).mulVec (v1 - v2)) p := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
        rw [heq]
        dsimp only [Matrix.mulVec, dotProduct]
        calc |∑ q : Fin k, (1 - B * J) p q * (v1 - v2) q|
            ≤ ∑ q : Fin k, |(1 - B * J) p q * (v1 - v2) q| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q : Fin k, |(1 - B * J) p q| * dist (v1 - v2) 0 := by
              apply Finset.sum_le_sum
              intro q _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (by simpa [Real.dist_eq] using coord_abs_le_dist (v1 - v2) 0 q) (abs_nonneg _)
          _ = (∑ q : Fin k, |(1 - B * J) p q|) * dist (v1 - v2) 0 := (Finset.sum_mul ..).symm
          _ ≤ ((1 : ℝ) / 2) * dist (v1 - v2) 0 :=
              mul_le_mul_of_nonneg_right (hdom p) (le_of_lt hpos)
      have hdist : dist (v1 - v2) 0 ≤ ((1 : ℝ) / 2) * dist (v1 - v2) 0 := by
        apply dist_le_of_coord (v1 - v2) 0 (by positivity)
        intro p; simpa using hcoord p
      linarith
    exact sub_eq_zero.mp hzero
  have hBJ_det : Matrix.det (B * J) ≠ 0 := by
    have hlin : Function.Injective (Matrix.toLin' (B * J)) := hBJ_inj
    have hbij : Function.Bijective (Matrix.toLin' (B * J)) :=
      ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
    have hmat : IsUnit (Matrix.toLin' (B * J)) :=
      (Module.End.isUnit_iff (Matrix.toLin' (B * J))).mpr hbij
    have hunit : IsUnit (B * J) := by
      have : (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin k)).symm (Matrix.toLin' (B * J)) = B * J :=
        AlgEquiv.symm_apply_apply _ (B * J)
      rw [← this]
      exact hmat.map (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin k)).symm.toMonoidHom
    exact ((Matrix.isUnit_iff_isUnit_det (B * J)).mp hunit).ne_zero
  rw [Matrix.det_mul] at hBJ_det
  exact mul_ne_zero_iff.mp hBJ_det

/-- If `det B ≠ 0` and `B *ᵥ v = 0`, then `v = 0`. -/
lemma eq_zero_of_mulVec_eq_zero {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hB : Matrix.det B ≠ 0) {v : Fin k → ℝ} (hv : B.mulVec v = 0) : v = 0 := by
  have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  calc v = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (B⁻¹ * B).mulVec v := by rw [hinv]
    _ = B⁻¹.mulVec (B.mulVec v) := (Matrix.mulVec_mulVec v B⁻¹ B).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-! ### 5. `k`-Dimensional Krawczyk–Banach Contraction Theorem -/

private lemma sum_div_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma jacobian_var_on_box (T : Table5) {k : ℕ} (S : Fin k → Fin 5)
    (hS : Function.Injective S) (c : Fin 5 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hbox_in01 : ∀ u ∈ closedBox (fun r => c (S r)) δ, ∀ j : Fin 5,
      0 ≤ embed c S u j ∧ embed c S u j ≤ 1)
    {w : Fin k → ℝ} (hw : w ∈ closedBox (fun r => c (S r)) δ) (s q : Fin k) :
    |activeJacobian T S (embed c S w) s q - activeJacobian T S c s q| ≤
      (k : ℝ) * δ * (sumAbsRow T (S s) : ℝ) := by
  let u0 : Fin k → ℝ := fun r => c (S r)
  have hembed_u0 : embed c S u0 = c := by
    ext i
    by_cases hi : ∃ r : Fin k, S r = i
    · rcases hi with ⟨r, rfl⟩; rw [embed_active c hS]
    · exact embed_inactive c u0 (fun r hr => hi ⟨r, hr⟩)
  have hderiv_J : ∀ z ∈ closedBox u0 δ, ∀ r : Fin k,
      HasDerivAt (fun t => activeJacobian T S (embed c S (Function.update z r t)) s q)
        (d2Delta T (S s) (S q) (S r) (embed c S z)) (z r) := by
    intro z _ r
    have heq : (fun t => activeJacobian T S (embed c S (Function.update z r t)) s q) =
               (fun t => dDelta T (S s) (S q) (Function.update (embed c S z) (S r) t)) := by
      ext t; simp only [activeJacobian, embed_update c hS]
    rw [heq]
    have hzr : embed c S z (S r) = z r := embed_active c hS z r
    simpa [hzr] using hasDerivAt_dDelta T (S s) (S q) (S r) (embed c S z)
  have hbound_J : ∀ z ∈ closedBox u0 δ, ∀ r : Fin k,
      |d2Delta T (S s) (S q) (S r) (embed c S z)| ≤ (sumAbsRow T (S s) : ℝ) :=
    fun z hz r => abs_d2Delta_le_sumAbsRow T (S s) (S q) (S r) (embed c S z) (hbox_in01 z hz)
  have hlip := lipschitz_on_box (fun z => activeJacobian T S (embed c S z) s q)
    hderiv_J hbound_J (mem_closedBox_center u0 (le_of_lt hδ)) hw
  rw [hembed_u0] at hlip
  have hsum_const : (∑ _r : Fin k, (sumAbsRow T (S s) : ℝ)) = (k : ℝ) * (sumAbsRow T (S s) : ℝ) := by
    simp [Finset.sum_const]
  have hdist_le : dist w u0 ≤ δ := dist_le_of_coord w u0 (le_of_lt hδ) hw
  have hS_nn : (0 : ℝ) ≤ (sumAbsRow T (S s) : ℝ) := by
    unfold sumAbsRow; push_cast; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc |activeJacobian T S (embed c S w) s q - activeJacobian T S c s q|
      ≤ ((k : ℝ) * (sumAbsRow T (S s) : ℝ)) * dist w u0 := by rwa [hsum_const] at hlip
    _ ≤ ((k : ℝ) * (sumAbsRow T (S s) : ℝ)) * δ :=
        mul_le_mul_of_nonneg_left hdist_le (by positivity)
    _ = (k : ℝ) * δ * (sumAbsRow T (S s) : ℝ) := by ring

private lemma delta_var_on_box (T : Table5) {k : ℕ} (S : Fin k → Fin 5)
    (hS : Function.Injective S) (c : Fin 5 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hbox_in01 : ∀ u ∈ closedBox (fun r => c (S r)) δ, ∀ j : Fin 5,
      0 ≤ embed c S u j ∧ embed c S u j ≤ 1)
    {w : Fin k → ℝ} (hw : w ∈ closedBox (fun r => c (S r)) δ) (i : Fin 5) :
    |delta T i (embed c S w) - delta T i c| ≤ (k : ℝ) * δ * (sumAbsRow T i : ℝ) := by
  let u0 : Fin k → ℝ := fun r => c (S r)
  have hembed_u0 : embed c S u0 = c := by
    ext j
    by_cases hj : ∃ r : Fin k, S r = j
    · rcases hj with ⟨r, rfl⟩; rw [embed_active c hS]
    · exact embed_inactive c u0 (fun r hr => hj ⟨r, hr⟩)
  have hderiv_d : ∀ z ∈ closedBox u0 δ, ∀ r : Fin k,
      HasDerivAt (fun t => delta T i (embed c S (Function.update z r t)))
        (dDelta T i (S r) (embed c S z)) (z r) := by
    intro z _ r
    have heq : (fun t => delta T i (embed c S (Function.update z r t))) =
               (fun t => delta T i (Function.update (embed c S z) (S r) t)) := by
      ext t; rw [embed_update c hS]
    rw [heq]
    have hzr : embed c S z (S r) = z r := embed_active c hS z r
    simpa [hzr] using hasDerivAt_delta T i (S r) (embed c S z)
  have hbound_d : ∀ z ∈ closedBox u0 δ, ∀ r : Fin k,
      |dDelta T i (S r) (embed c S z)| ≤ (sumAbsRow T i : ℝ) :=
    fun z hz r => abs_dDelta_le_sumAbsRow T i (S r) (embed c S z) (hbox_in01 z hz)
  have hlip := lipschitz_on_box (fun z => delta T i (embed c S z))
    hderiv_d hbound_d (mem_closedBox_center u0 (le_of_lt hδ)) hw
  rw [hembed_u0] at hlip
  have hsum_const : (∑ _r : Fin k, (sumAbsRow T i : ℝ)) = (k : ℝ) * (sumAbsRow T i : ℝ) := by
    simp [Finset.sum_const]
  have hdist_le : dist w u0 ≤ δ := dist_le_of_coord w u0 (le_of_lt hδ) hw
  have hS_nn : (0 : ℝ) ≤ (sumAbsRow T i : ℝ) := by
    unfold sumAbsRow; push_cast; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc |delta T i (embed c S w) - delta T i c|
      ≤ ((k : ℝ) * (sumAbsRow T i : ℝ)) * dist w u0 := by rwa [hsum_const] at hlip
    _ ≤ ((k : ℝ) * (sumAbsRow T i : ℝ)) * δ :=
        mul_le_mul_of_nonneg_left hdist_le (by positivity)
    _ = (k : ℝ) * δ * (sumAbsRow T i : ℝ) := by ring

/--
**Krawczyk–Banach Existence & Regularity Theorem (any `k ≤ 5`).**

Given a center `c : Fin 5 → ℝ`, injective active support `S : Fin k → Fin 5`, radius `δ > 0`,
and approximate inverse `B : Matrix (Fin k) (Fin k) ℝ`, if:
1. every active coordinate stays strictly inside `(0, 1)` on the box `[c_i - δ, c_i + δ]`;
2. every inactive player plays `0` or `1` with strict best-response margin exceeding
   `k * δ * sumAbsRow T i`;
3. `‖B f(c)‖_∞ ≤ δ / 2`;
4. `∀ p, ∑ q, |(I - B J(c))_{p,q}| + ∑ s, |B_{p,s}| * k^2 * δ * sumAbsRow T (S s) ≤ 1 / 2`;

then there exists `x*` in the box around `c` (matching `c` on inactive coordinates and
within `δ` on active coordinates) such that `IsRegularNashEq T S x*`.
-/
theorem krawczyk_exists_regular_nash (T : Table5) {k : ℕ} (S : Fin k → Fin 5)
    (hS : Function.Injective S) (c : Fin 5 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (B : Matrix (Fin k) (Fin k) ℝ)
    (hact_in : ∀ r : Fin k, δ < c (S r) ∧ c (S r) + δ < 1)
    (hinact_margin : ∀ i : Fin 5, (∀ r : Fin k, S r ≠ i) →
      (c i = 0 ∧ delta T i c + (k : ℝ) * δ * (sumAbsRow T i : ℝ) < 0) ∨
      (c i = 1 ∧ (k : ℝ) * δ * (sumAbsRow T i : ℝ) < delta T i c))
    (hself : ∀ p : Fin k,
      |∑ s : Fin k, B p s * delta T (S s) c| ≤ δ / 2)
    (hcontract : ∀ p : Fin k,
      (∑ q : Fin k, |(1 - B * activeJacobian T S c) p q|) +
      (∑ s : Fin k, |B p s| * ((k : ℝ) * (k : ℝ) * δ * (sumAbsRow T (S s) : ℝ))) ≤ (1 : ℝ) / 2) :
    ∃ x : Fin 5 → ℝ,
      (∀ i : Fin 5, |x i - c i| ≤ δ) ∧
      IsRegularNashEq T S x := by
  let u0 : Fin k → ℝ := fun r => c (S r)
  have hembed_u0 : embed c S u0 = c := by
    ext i
    by_cases hi : ∃ r : Fin k, S r = i
    · rcases hi with ⟨r, rfl⟩
      rw [embed_active c hS]
    · exact embed_inactive c u0 (fun r hr => hi ⟨r, hr⟩)
  -- Every point u in closedBox u0 δ embeds into [0, 1]^5
  have hbox_in01 : ∀ u ∈ closedBox u0 δ, ∀ j : Fin 5,
      0 ≤ embed c S u j ∧ embed c S u j ≤ 1 := by
    intro u hu j
    by_cases hj : ∃ r : Fin k, S r = j
    · rcases hj with ⟨r, rfl⟩
      rw [embed_active c hS]
      have h1 := hu r
      have h2 := hact_in r
      rw [abs_le] at h1
      exact ⟨by linarith, by linarith⟩
    · have hj' : ∀ r : Fin k, S r ≠ j := fun r hr => hj ⟨r, hr⟩
      rw [embed_inactive c u hj']
      rcases hinact_margin j hj' with ⟨h0, _⟩ | ⟨h1, _⟩
      · rw [h0]; exact ⟨le_refl 0, zero_le_one⟩
      · rw [h1]; exact ⟨zero_le_one, le_refl 1⟩
  -- Krawczyk operator K(u) = u - B * f(embed c S u)
  let K : (Fin k → ℝ) → (Fin k → ℝ) :=
    fun u p => u p - ∑ s : Fin k, B p s * delta T (S s) (embed c S u)
  -- Partial derivative of K_p along u_q at w is (I - B * J(embed c S w))_{p, q}
  have hK_deriv : ∀ w ∈ closedBox u0 δ, ∀ p q : Fin k,
      HasDerivAt (fun t => K (Function.update w q t) p)
        ((1 - B * activeJacobian T S (embed c S w)) p q) (w q) := by
    intro w _ p q
    have hd_coord : HasDerivAt (fun t => Function.update w q t p) (if p = q then (1 : ℝ) else 0) (w q) := by
      by_cases hpq : p = q
      · subst hpq; simpa [Function.update_self] using hasDerivAt_id' (w p)
      · simpa [hpq, Function.update_of_ne hpq] using hasDerivAt_const (w q) (w p)
    have hd_sum : HasDerivAt
        (fun t => ∑ s : Fin k, B p s * delta T (S s) (embed c S (Function.update w q t)))
        (∑ s : Fin k, B p s * dDelta T (S s) (S q) (embed c S w)) (w q) := by
      apply HasDerivAt.fun_sum
      intro s _
      apply HasDerivAt.const_mul
      have heq : (fun t => delta T (S s) (embed c S (Function.update w q t))) =
                 (fun t => delta T (S s) (Function.update (embed c S w) (S q) t)) := by
        ext t; rw [embed_update c hS]
      rw [heq]
      have hwq : embed c S w (S q) = w q := embed_active c hS w q
      simpa [hwq] using hasDerivAt_delta T (S s) (S q) (embed c S w)
    have hsub := hd_coord.sub hd_sum
    convert hsub using 1
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, activeJacobian]
  -- Bound on Jacobian variation inside closedBox u0 δ
  have hJ_var : ∀ w ∈ closedBox u0 δ, ∀ s q : Fin k,
      |activeJacobian T S (embed c S w) s q - activeJacobian T S c s q| ≤
        (k : ℝ) * δ * (sumAbsRow T (S s) : ℝ) :=
    fun w hw s q => jacobian_var_on_box T S hS c δ hδ hbox_in01 hw s q
  -- Pointwise entry bound on |I - B * J(w)|_{p, q}
  have hentry_bound : ∀ w ∈ closedBox u0 δ, ∀ p q : Fin k,
      |(1 - B * activeJacobian T S (embed c S w)) p q| ≤
        |(1 - B * activeJacobian T S c) p q| +
        ∑ s : Fin k, |B p s| * ((k : ℝ) * δ * (sumAbsRow T (S s) : ℝ)) := by
    intro w hw p q
    have hdecomp : (1 - B * activeJacobian T S (embed c S w)) p q =
        (1 - B * activeJacobian T S c) p q -
        ∑ s : Fin k, B p s * (activeJacobian T S (embed c S w) s q - activeJacobian T S c s q) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdecomp]
    calc |(1 - B * activeJacobian T S c) p q -
            ∑ s : Fin k, B p s * (activeJacobian T S (embed c S w) s q - activeJacobian T S c s q)|
        ≤ |(1 - B * activeJacobian T S c) p q| +
          |∑ s : Fin k, B p s * (activeJacobian T S (embed c S w) s q - activeJacobian T S c s q)| :=
          abs_sub _ _
      _ ≤ |(1 - B * activeJacobian T S c) p q| +
          ∑ s : Fin k, |B p s * (activeJacobian T S (embed c S w) s q - activeJacobian T S c s q)| :=
          add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ |(1 - B * activeJacobian T S c) p q| +
          ∑ s : Fin k, |B p s| * ((k : ℝ) * δ * (sumAbsRow T (S s) : ℝ)) := by
          apply add_le_add (le_refl _)
          apply Finset.sum_le_sum
          intro s _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hJ_var w hw s q) (abs_nonneg _)
  -- Row-sum contraction bound on ‖I - B * J(embed c S w)‖_∞ ≤ 1 / 2 for ALL w ∈ closedBox u0 δ
  have hrow_dom : ∀ w ∈ closedBox u0 δ, ∀ p : Fin k,
      ∑ q : Fin k, |(1 - B * activeJacobian T S (embed c S w)) p q| ≤ (1 : ℝ) / 2 := by
    intro w hw p
    calc ∑ q : Fin k, |(1 - B * activeJacobian T S (embed c S w)) p q|
        ≤ ∑ q : Fin k, (|(1 - B * activeJacobian T S c) p q| +
            ∑ s : Fin k, |B p s| * ((k : ℝ) * δ * (sumAbsRow T (S s) : ℝ))) :=
          Finset.sum_le_sum (fun q _ => hentry_bound w hw p q)
      _ = (∑ q : Fin k, |(1 - B * activeJacobian T S c) p q|) +
          (k : ℝ) * (∑ s : Fin k, |B p s| * ((k : ℝ) * δ * (sumAbsRow T (S s) : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ q : Fin k, |(1 - B * activeJacobian T S c) p q|) +
          (∑ s : Fin k, |B p s| * ((k : ℝ) * (k : ℝ) * δ * (sumAbsRow T (S s) : ℝ))) := by
          rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro s _; ring
      _ ≤ (1 : ℝ) / 2 := hcontract p
  -- K is a (1/2)-Lipschitz contraction on closedBox u0 δ
  have hK_lip : ∀ u ∈ closedBox u0 δ, ∀ v ∈ closedBox u0 δ,
      dist (K v) (K u) ≤ ((1 : ℝ) / 2) * dist v u := by
    intro u hu v hv
    apply dist_le_of_coord (K v) (K u) (by positivity)
    intro p
    let M : Fin k → ℝ := fun q =>
      |(1 - B * activeJacobian T S c) p q| +
      ∑ s : Fin k, |B p s| * ((k : ℝ) * δ * (sumAbsRow T (S s) : ℝ))
    have hsumM : ∑ q : Fin k, M q ≤ (1 : ℝ) / 2 := by
      dsimp only [M]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
      have hrew : (∑ s : Fin k, (k : ℝ) * (|B p s| * ((k : ℝ) * δ * (sumAbsRow T (S s) : ℝ)))) =
          ∑ s : Fin k, |B p s| * ((k : ℝ) * (k : ℝ) * δ * (sumAbsRow T (S s) : ℝ)) := by
        apply Finset.sum_congr rfl; intro s _; ring
      rw [hrew]
      exact hcontract p
    have hlip_p := lipschitz_on_box (fun z => K z p)
      (fun w hw q => hK_deriv w hw p q) (fun w hw q => hentry_bound w hw p q) hu hv
    exact le_trans hlip_p (mul_le_mul_of_nonneg_right hsumM dist_nonneg)
  -- Self-map: K maps closedBox u0 δ into itself
  have hK_maps : ∀ u ∈ closedBox u0 δ, K u ∈ closedBox u0 δ := by
    intro u hu r
    have hstep1 : |K u r - K u0 r| ≤ ((1 : ℝ) / 2) * δ := by
      have h1 := coord_abs_le_dist (K u) (K u0) r
      have h2 := hK_lip u0 (mem_closedBox_center u0 (le_of_lt hδ)) u hu
      have h3 : dist u u0 ≤ δ := dist_le_of_coord u u0 (le_of_lt hδ) hu
      linarith
    have hstep2 : |K u0 r - u0 r| ≤ δ / 2 := by
      have : K u0 r - u0 r = -(∑ s : Fin k, B r s * delta T (S s) c) := by
        dsimp only [K]; rw [hembed_u0]; ring
      rw [this, abs_neg]
      exact hself r
    have htri : |K u r - u0 r| ≤ |K u r - K u0 r| + |K u0 r - u0 r| := by
      have : K u r - u0 r = (K u r - K u0 r) + (K u0 r - u0 r) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  -- Apply Banach Fixed-Point Theorem on the complete metric subtype closedBox u0 δ!
  have : CompleteSpace (closedBox u0 δ) :=
    (closedBox_isClosed u0 δ).completeSpace_coe
  let Ksub : closedBox u0 δ → closedBox u0 δ := fun u => ⟨K u.1, hK_maps u.1 u.2⟩
  let qK : NNReal := ⟨(1 : ℝ) / 2, by norm_num⟩
  have hqK : qK < 1 := by
    change ((1 : ℝ) / 2) < 1; norm_num
  have hK_contr : ContractingWith qK Ksub := by
    refine ⟨hqK, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro v u
    exact hK_lip u.1 u.2 v.1 v.2
  let u0sub : closedBox u0 δ := ⟨u0, mem_closedBox_center u0 (le_of_lt hδ)⟩
  obtain ⟨uStar, hfixed, _, _⟩ := hK_contr.exists_fixedPoint u0sub (by simp)
  let xStar : Fin 5 → ℝ := embed c S uStar.1
  refine ⟨xStar, ?_, ?_⟩
  · -- |xStar i - c i| ≤ δ for all i : Fin 5
    intro i
    by_cases hi : ∃ r : Fin k, S r = i
    · rcases hi with ⟨r, rfl⟩
      dsimp only [xStar]
      rw [embed_active c hS]
      exact uStar.2 r
    · dsimp only [xStar]
      rw [embed_inactive c uStar.1 (fun r hr => hi ⟨r, hr⟩)]
      simp [le_of_lt hδ]
  · -- IsRegularNashEq T S xStar
    have hdet_pair := det_ne_zero_of_infNorm_sub_le_half B (activeJacobian T S xStar)
      (hrow_dom uStar.1 uStar.2)
    have hB_det : Matrix.det B ≠ 0 := hdet_pair.1
    have hJ_det : Matrix.det (activeJacobian T S xStar) ≠ 0 := hdet_pair.2
    -- From K(uStar) = uStar we get B * f(xStar) = 0, hence f(xStar) = 0 since det B ≠ 0
    have hf_zero : ∀ r : Fin k, delta T (S r) xStar = 0 := by
      let fv : Fin k → ℝ := fun s => delta T (S s) xStar
      have hBfv : B.mulVec fv = 0 := by
        ext p
        have hp : uStar.1 p - B.mulVec fv p = uStar.1 p := congrFun (congrArg Subtype.val hfixed) p
        rw [Pi.zero_apply]
        linarith
      have hfv0 : fv = 0 := eq_zero_of_mulVec_eq_zero B hB_det hBfv
      intro r
      exact congrFun hfv0 r
    refine ⟨hS, ?_, ?_, hJ_det⟩
    · -- Active players strictly in (0, 1) and indifferent
      intro r
      have h1 := uStar.2 r
      have h2 := hact_in r
      rw [abs_le] at h1
      dsimp only [xStar]
      rw [embed_active c hS]
      exact ⟨by linarith, by linarith, hf_zero r⟩
    · -- Inactive players pure 0 or 1 with strict best-response margin
      intro i hi
      have hxi : xStar i = c i := embed_inactive c uStar.1 hi
      have hdelta_var : |delta T i xStar - delta T i c| ≤ (k : ℝ) * δ * (sumAbsRow T i : ℝ) :=
        delta_var_on_box T S hS c δ hδ hbox_in01 uStar.2 i
      rw [abs_le] at hdelta_var
      rcases hinact_margin i hi with ⟨hc0, hneg⟩ | ⟨hc1, hpos⟩
      · left; exact ⟨hxi.trans hc0, by linarith⟩
      · right; exact ⟨hxi.trans hc1, by linarith⟩

/-! ### 6. Pure-`Int` Dyadic Box Certifier (`C = 36`, `R = 28`, `E = 32`) -/

def DC_int : ℤ := 2 ^ 36
def DR_int : ℤ := 2 ^ 28
def DE_int : ℤ := 2 ^ 32
def RAD_step : ℤ := 2 ^ 8   -- DC_int / DR_int = 256

/-- Exact integer evaluation `DC_int^4 * delta T i (c_num / DC_int)`. -/
def deltaInt (T : Table5) (i : Fin 5) (c_num : Fin 5 → ℤ) : ℤ :=
  ∑ m : Fin 16, T i m *
    ∏ b : Fin 4, if maskBit m b then c_num (oppIdx i b) else (DC_int - c_num (oppIdx i b))

/-- Exact integer evaluation `DC_int^3 * dDelta T i a (c_num / DC_int)`. -/
def dDeltaInt (T : Table5) (i a : Fin 5) (c_num : Fin 5 → ℤ) : ℤ :=
  ∑ m : Fin 16, T i m *
    ∑ b : Fin 4, if oppIdx i b = a then
      (if maskBit m b then (1 : ℤ) else -1) *
        ∏ b' ∈ Finset.univ.erase b,
          (if maskBit m b' then c_num (oppIdx i b') else (DC_int - c_num (oppIdx i b')))
    else 0

lemma deltaInt_eq (T : Table5) (i : Fin 5) (c_num : Fin 5 → ℤ) :
    (deltaInt T i c_num : ℝ) = (DC_int : ℝ) ^ 4 * delta T i (fun j => (c_num j : ℝ) / (DC_int : ℝ)) := by
  unfold deltaInt delta basisWeight
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro m _
  have hDC : (DC_int : ℝ) ≠ 0 := by unfold DC_int; norm_num
  have hprod : (∏ b : Fin 4, if maskBit m b then (c_num (oppIdx i b) : ℝ)
        else ((DC_int : ℝ) - (c_num (oppIdx i b) : ℝ))) =
      (DC_int : ℝ) ^ 4 * ∏ b : Fin 4,
        (if maskBit m b then (c_num (oppIdx i b) : ℝ) / (DC_int : ℝ)
         else 1 - (c_num (oppIdx i b) : ℝ) / (DC_int : ℝ)) := by
    have hpow : (DC_int : ℝ) ^ 4 = ∏ _b : Fin 4, (DC_int : ℝ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    cases maskBit m b
    · simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hDC]
    · simp only [↓reduceIte]; field_simp [hDC]
  rw [hprod]; ring

lemma dDeltaInt_eq (T : Table5) (i a : Fin 5) (c_num : Fin 5 → ℤ) :
    (dDeltaInt T i a c_num : ℝ) =
      (DC_int : ℝ) ^ 3 * dDelta T i a (fun j => (c_num j : ℝ) / (DC_int : ℝ)) := by
  unfold dDeltaInt dDelta
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro m _
  rw [← mul_assoc, mul_comm ((DC_int : ℝ) ^ 3), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hba : oppIdx i b = a
  · simp only [hba, ↓reduceIte]
    have hDC : (DC_int : ℝ) ≠ 0 := by unfold DC_int; norm_num
    have hcard : (Finset.univ.erase b : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    have hprod : (∏ b' ∈ Finset.univ.erase b,
          if maskBit m b' then (c_num (oppIdx i b') : ℝ)
          else ((DC_int : ℝ) - (c_num (oppIdx i b') : ℝ))) =
        (DC_int : ℝ) ^ 3 * ∏ b' ∈ Finset.univ.erase b,
          (if maskBit m b' then (c_num (oppIdx i b') : ℝ) / (DC_int : ℝ)
           else 1 - (c_num (oppIdx i b') : ℝ) / (DC_int : ℝ)) := by
      have hpow : (DC_int : ℝ) ^ 3 = ∏ _b' ∈ Finset.univ.erase b, (DC_int : ℝ) := by
        rw [Finset.prod_const, hcard]
      rw [hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro b' _
      cases maskBit m b'
      · simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hDC]
      · simp only [↓reduceIte]; field_simp [hDC]
    rw [hprod]; ring
  · simp [hba]

/-- A single certified dyadic box record (compact `Int` representation, zero rationals). -/
structure BoxCert where
  k : ℕ
  active : Fin k → Fin 5
  c_num : Fin 5 → ℤ
  B_num : Fin k → Fin k → ℤ

/-- Decidable pure-`Int` Krawczyk box verifier. -/
def checkBoxInt (T : Table5) (box : BoxCert) : Bool :=
  let k := box.k
  let S := box.active
  let c := box.c_num
  let B := box.B_num
  -- 1. S strictly increasing (implies injective)
  let hS_ok := (List.finRange k).all (fun r1 =>
    (List.finRange k).all (fun r2 => decide (r1 ≠ r2 → S r1 ≠ S r2)))
  -- 2. Active coords strictly inside (RAD_step, DC_int - RAD_step)
  let hact_ok := (List.finRange k).all (fun r =>
    decide (RAD_step < c (S r) ∧ c (S r) + RAD_step < DC_int))
  -- 3. Inactive coords pure 0 or DC_int with strict best-response margin
  let DC4 : ℤ := DC_int ^ 4
  let hinact_ok := (List.finRange 5).all (fun i =>
    if (List.finRange k).any (fun r => decide (S r = i)) then true
    else
      let dI := deltaInt T i c
      let sI := sumAbsRow T i
      decide ((c i = 0 ∧ dI * DR_int + (k : ℤ) * sI * DC4 < 0) ∨
              (c i = DC_int ∧ (k : ℤ) * sI * DC4 < dI * DR_int)))
  -- 4. Self-map: 2 * DR_int * |∑ s, B p s * deltaInt T (S s) c| ≤ DE_int * DC4
  let fvec : Fin k → ℤ := fun s => deltaInt T (S s) c
  let hself_ok := (List.finRange k).all (fun p =>
    let val := ∑ s : Fin k, B p s * fvec s
    decide (2 * DR_int * |val| ≤ DE_int * DC4))
  -- 5. Contraction: 2 * DR_int * ∑ q |(I - B J(c))_int p q| + 2 * k^2 * DC^3 * ∑ s |B p s| * sumAbsRow(S s) ≤ DE * DC^3 * DR
  let DC3 : ℤ := DC_int ^ 3
  let Jmat : Fin k → Fin k → ℤ := fun s q => dDeltaInt T (S s) (S q) c
  let hcontr_ok := (List.finRange k).all (fun p =>
    let rowSum := ∑ q : Fin k,
      |(if p = q then DE_int * DC3 else 0) - ∑ s : Fin k, B p s * Jmat s q|
    let lipSum := ∑ s : Fin k, |B p s| * sumAbsRow T (S s)
    decide (2 * DR_int * rowSum + 2 * (k : ℤ) * (k : ℤ) * DC3 * lipSum ≤ DE_int * DC3 * DR_int))
  hS_ok && hact_ok && hinact_ok && hself_ok && hcontr_ok

/-- Soundness theorem: `checkBoxInt T box = true` implies a genuine regular Nash equilibrium
    lies in the dyadic box `[c_num / 2^36 - 2^-28, c_num / 2^36 + 2^-28]^5`. -/
theorem checkBoxInt_sound (T : Table5) (box : BoxCert) (hok : checkBoxInt T box = true) :
    ∃ x : Fin 5 → ℝ,
      (∀ i : Fin 5, |x i - (box.c_num i : ℝ) / (DC_int : ℝ)| ≤ 1 / (DR_int : ℝ)) ∧
      IsRegularNashEq T box.active x := by
  unfold checkBoxInt at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨hS_ok, hact_ok⟩, hinact_ok⟩, hself_ok⟩, hcontr_ok⟩
  have hDC_pos : (0 : ℝ) < (DC_int : ℝ) := by unfold DC_int; norm_num
  have hDR_pos : (0 : ℝ) < (DR_int : ℝ) := by unfold DR_int; norm_num
  have hDE_pos : (0 : ℝ) < (DE_int : ℝ) := by unfold DE_int; norm_num
  have hRad : (RAD_step : ℝ) / (DC_int : ℝ) = 1 / (DR_int : ℝ) := by
    unfold RAD_step DC_int DR_int; norm_num
  let cR : Fin 5 → ℝ := fun i => (box.c_num i : ℝ) / (DC_int : ℝ)
  let BR : Matrix (Fin box.k) (Fin box.k) ℝ := fun p s => (box.B_num p s : ℝ) / (DE_int : ℝ)
  have hS : Function.Injective box.active := by
    intro r1 r2 heq
    by_contra hne
    have h := of_decide_eq_true (hS_ok r1 (List.mem_finRange r1) r2 (List.mem_finRange r2))
    exact h hne heq
  apply krawczyk_exists_regular_nash T box.active hS cR (1 / (DR_int : ℝ)) (by positivity) BR
  · -- Active coordinates strictly inside (δ, 1 - δ)
    intro r
    have h := of_decide_eq_true (hact_ok r (List.mem_finRange r))
    have h1 : (RAD_step : ℝ) < (box.c_num (box.active r) : ℝ) := by exact_mod_cast h.1
    have h2 : (box.c_num (box.active r) : ℝ) + (RAD_step : ℝ) < (DC_int : ℝ) := by exact_mod_cast h.2
    dsimp only [cR]
    rw [← hRad]
    constructor
    · exact div_lt_div_of_pos_right h1 hDC_pos
    · rw [← add_div, div_lt_one hDC_pos]; linarith
  · -- Inactive strict best-response margins
    intro i hi
    have hraw := hinact_ok i (List.mem_finRange i)
    have hnotany : (List.finRange box.k).any (fun r => decide (box.active r = i)) = false := by
      rw [List.any_eq_false]
      intro r _; simp [hi r]
    rw [hnotany] at hraw
    simp only [Bool.false_eq_true, ↓reduceIte] at hraw
    have h := of_decide_eq_true hraw
    have hdI := deltaInt_eq T i box.c_num
    have hDC4_pos : (0 : ℝ) < (DC_int : ℝ) ^ 4 := by positivity
    rcases h with ⟨hc0, hlt⟩ | ⟨hc1, hgt⟩
    · left
      refine ⟨by simp [cR, hc0], ?_⟩
      have hR : (deltaInt T i box.c_num : ℝ) * (DR_int : ℝ) +
          (box.k : ℝ) * (sumAbsRow T i : ℝ) * (DC_int : ℝ) ^ 4 < 0 := by exact_mod_cast hlt
      rw [hdI] at hR
      have hmul : (DC_int : ℝ) ^ 4 * (DR_int : ℝ) *
          (delta T i cR + (box.k : ℝ) * (1 / (DR_int : ℝ)) * (sumAbsRow T i : ℝ)) < 0 := by
        have : (DC_int : ℝ) ^ 4 * (DR_int : ℝ) *
            (delta T i cR + (box.k : ℝ) * (1 / (DR_int : ℝ)) * (sumAbsRow T i : ℝ)) =
            (DC_int : ℝ) ^ 4 * delta T i cR * (DR_int : ℝ) +
            (box.k : ℝ) * (sumAbsRow T i : ℝ) * (DC_int : ℝ) ^ 4 := by
          field_simp [ne_of_gt hDR_pos]
        rw [this]; exact hR
      have hden_pos : (0 : ℝ) < (DC_int : ℝ) ^ 4 * (DR_int : ℝ) := by positivity
      nlinarith
    · right
      refine ⟨by dsimp only [cR]; rw [hc1, div_self (ne_of_gt hDC_pos)], ?_⟩
      have hR : (box.k : ℝ) * (sumAbsRow T i : ℝ) * (DC_int : ℝ) ^ 4 <
          (deltaInt T i box.c_num : ℝ) * (DR_int : ℝ) := by exact_mod_cast hgt
      rw [hdI] at hR
      have hmul : (DC_int : ℝ) ^ 4 * (DR_int : ℝ) *
          ((box.k : ℝ) * (1 / (DR_int : ℝ)) * (sumAbsRow T i : ℝ)) <
          (DC_int : ℝ) ^ 4 * (DR_int : ℝ) * delta T i cR := by
        have : (DC_int : ℝ) ^ 4 * (DR_int : ℝ) *
            ((box.k : ℝ) * (1 / (DR_int : ℝ)) * (sumAbsRow T i : ℝ)) =
            (box.k : ℝ) * (sumAbsRow T i : ℝ) * (DC_int : ℝ) ^ 4 := by
          field_simp [ne_of_gt hDR_pos]
        rw [this]; linarith
      have hden_pos : (0 : ℝ) < (DC_int : ℝ) ^ 4 * (DR_int : ℝ) := by positivity
      nlinarith
  · -- Self-map ‖B f(c)‖_∞ ≤ δ / 2
    intro p
    have h := of_decide_eq_true (hself_ok p (List.mem_finRange p))
    have hR : 2 * (DR_int : ℝ) *
        |(∑ s : Fin box.k, (box.B_num p s : ℝ) * (deltaInt T (box.active s) box.c_num : ℝ))| ≤
        (DE_int : ℝ) * (DC_int : ℝ) ^ 4 := by
      have hcast := Int.cast_le (R := ℝ).mpr h
      simpa using hcast
    have hsum_eq : ∑ s : Fin box.k, BR p s * delta T (box.active s) cR =
        (∑ s : Fin box.k, (box.B_num p s : ℝ) * (deltaInt T (box.active s) box.c_num : ℝ)) /
        ((DE_int : ℝ) * (DC_int : ℝ) ^ 4) := by
      rw [sum_div_real]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [BR]
      rw [deltaInt_eq]
      field_simp [ne_of_gt hDE_pos, ne_of_gt hDC_pos]; ring
    rw [hsum_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (DE_int : ℝ) * (DC_int : ℝ) ^ 4)]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · -- Contraction ≤ 1 / 2
    intro p
    have h := of_decide_eq_true (hcontr_ok p (List.mem_finRange p))
    have hR : 2 * (DR_int : ℝ) *
        (∑ q : Fin box.k, |(if p = q then (DE_int : ℝ) * (DC_int : ℝ) ^ 3 else 0) -
          ∑ s : Fin box.k, (box.B_num p s : ℝ) *
            (dDeltaInt T (box.active s) (box.active q) box.c_num : ℝ)|) +
        2 * (box.k : ℝ) * (box.k : ℝ) * (DC_int : ℝ) ^ 3 *
          (∑ s : Fin box.k, |(box.B_num p s : ℝ)| * (sumAbsRow T (box.active s) : ℝ)) ≤
        (DE_int : ℝ) * (DC_int : ℝ) ^ 3 * (DR_int : ℝ) := by
      have hcast := Int.cast_le (R := ℝ).mpr h
      simpa [apply_ite] using hcast
    have hden_pos : (0 : ℝ) < (DE_int : ℝ) * (DC_int : ℝ) ^ 3 := by positivity
    have hrow_eq : ∀ q : Fin box.k,
        |(1 - BR * activeJacobian T box.active cR) p q| =
        |(if p = q then (DE_int : ℝ) * (DC_int : ℝ) ^ 3 else 0) -
          ∑ s : Fin box.k, (box.B_num p s : ℝ) *
            (dDeltaInt T (box.active s) (box.active q) box.c_num : ℝ)| /
        ((DE_int : ℝ) * (DC_int : ℝ) ^ 3) := by
      intro q
      rw [← abs_of_pos hden_pos, ← abs_div]
      congr 1
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, activeJacobian]
      dsimp only [BR]
      rw [sub_div, sum_div_real]
      congr 1
      · split_ifs
        · rw [abs_of_pos hden_pos]; field_simp [ne_of_gt hDE_pos, ne_of_gt hDC_pos]
        · simp
      · apply Finset.sum_congr rfl
        intro s _
        rw [dDeltaInt_eq]
        field_simp [ne_of_gt hDE_pos, ne_of_gt hDC_pos]; ring
    have hterm1 : ∑ q : Fin box.k, |(1 - BR * activeJacobian T box.active cR) p q| =
        (∑ q : Fin box.k, |(if p = q then (DE_int : ℝ) * (DC_int : ℝ) ^ 3 else 0) -
          ∑ s : Fin box.k, (box.B_num p s : ℝ) *
            (dDeltaInt T (box.active s) (box.active q) box.c_num : ℝ)|) /
        ((DE_int : ℝ) * (DC_int : ℝ) ^ 3) := by
      rw [sum_div_real]
      exact Finset.sum_congr rfl (fun q _ => hrow_eq q)
    have hterm2 : ∑ s : Fin box.k, |BR p s| * ((box.k : ℝ) * (box.k : ℝ) * (1 / (DR_int : ℝ)) *
          (sumAbsRow T (box.active s) : ℝ)) =
        ((box.k : ℝ) * (box.k : ℝ) * (DC_int : ℝ) ^ 3 *
          ∑ s : Fin box.k, |(box.B_num p s : ℝ)| * (sumAbsRow T (box.active s) : ℝ)) /
        ((DE_int : ℝ) * (DC_int : ℝ) ^ 3 * (DR_int : ℝ)) := by
      rw [Finset.mul_sum, sum_div_real]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [BR]
      rw [abs_div, abs_of_pos hDE_pos]
      field_simp [ne_of_gt hDE_pos, ne_of_gt hDC_pos, ne_of_gt hDR_pos]
    rw [hterm1, hterm2]
    have hmul : (2 * (DE_int : ℝ) * (DC_int : ℝ) ^ 3 * (DR_int : ℝ)) *
        ((∑ q : Fin box.k, |(if p = q then (DE_int : ℝ) * (DC_int : ℝ) ^ 3 else 0) -
            ∑ s : Fin box.k, (box.B_num p s : ℝ) *
              (dDeltaInt T (box.active s) (box.active q) box.c_num : ℝ)|) /
          ((DE_int : ℝ) * (DC_int : ℝ) ^ 3) +
        ((box.k : ℝ) * (box.k : ℝ) * (DC_int : ℝ) ^ 3 *
          ∑ s : Fin box.k, |(box.B_num p s : ℝ)| * (sumAbsRow T (box.active s) : ℝ)) /
        ((DE_int : ℝ) * (DC_int : ℝ) ^ 3 * (DR_int : ℝ))) ≤
        (2 * (DE_int : ℝ) * (DC_int : ℝ) ^ 3 * (DR_int : ℝ)) * ((1 : ℝ) / 2) := by
      have hlhs : (2 * (DE_int : ℝ) * (DC_int : ℝ) ^ 3 * (DR_int : ℝ)) *
          ((∑ q : Fin box.k, |(if p = q then (DE_int : ℝ) * (DC_int : ℝ) ^ 3 else 0) -
              ∑ s : Fin box.k, (box.B_num p s : ℝ) *
                (dDeltaInt T (box.active s) (box.active q) box.c_num : ℝ)|) /
            ((DE_int : ℝ) * (DC_int : ℝ) ^ 3) +
          ((box.k : ℝ) * (box.k : ℝ) * (DC_int : ℝ) ^ 3 *
            ∑ s : Fin box.k, |(box.B_num p s : ℝ)| * (sumAbsRow T (box.active s) : ℝ)) /
          ((DE_int : ℝ) * (DC_int : ℝ) ^ 3 * (DR_int : ℝ))) =
          2 * (DR_int : ℝ) *
            (∑ q : Fin box.k, |(if p = q then (DE_int : ℝ) * (DC_int : ℝ) ^ 3 else 0) -
              ∑ s : Fin box.k, (box.B_num p s : ℝ) *
                (dDeltaInt T (box.active s) (box.active q) box.c_num : ℝ)|) +
          2 * (box.k : ℝ) * (box.k : ℝ) * (DC_int : ℝ) ^ 3 *
            (∑ s : Fin box.k, |(box.B_num p s : ℝ)| * (sumAbsRow T (box.active s) : ℝ)) := by
        field_simp [ne_of_gt hDE_pos, ne_of_gt hDC_pos, ne_of_gt hDR_pos]
      rw [hlhs]
      linarith
    have hfac_pos : (0 : ℝ) < 2 * (DE_int : ℝ) * (DC_int : ℝ) ^ 3 * (DR_int : ℝ) := by positivity
    nlinarith

/-! ### 7. Pure-`Int` Pairwise Box Disjointness -/

/-- Decidable check that two boxes are strictly separated on at least one coordinate. -/
def boxesDisjointInt (b1 b2 : BoxCert) : Bool :=
  (List.finRange 5).any (fun j => decide (2 * RAD_step < |b1.c_num j - b2.c_num j|))

lemma boxesDisjointInt_sound {b1 b2 : BoxCert} (hsep : boxesDisjointInt b1 b2 = true)
    {x1 x2 : Fin 5 → ℝ}
    (hx1 : ∀ i : Fin 5, |x1 i - (b1.c_num i : ℝ) / (DC_int : ℝ)| ≤ 1 / (DR_int : ℝ))
    (hx2 : ∀ i : Fin 5, |x2 i - (b2.c_num i : ℝ) / (DC_int : ℝ)| ≤ 1 / (DR_int : ℝ)) :
    x1 ≠ x2 := by
  intro heq
  subst heq
  unfold boxesDisjointInt at hsep
  rw [List.any_eq_true] at hsep
  rcases hsep with ⟨j, _, hj⟩
  have hlt : (2 * RAD_step : ℝ) < |(b1.c_num j : ℝ) - (b2.c_num j : ℝ)| := by
    have h := of_decide_eq_true hj
    have hcast := Int.cast_lt (R := ℝ).mpr h
    simpa using hcast
  have hDC_pos : (0 : ℝ) < (DC_int : ℝ) := by unfold DC_int; norm_num
  have hRad : (RAD_step : ℝ) / (DC_int : ℝ) = 1 / (DR_int : ℝ) := by
    unfold RAD_step DC_int DR_int; norm_num
  have h1 := hx1 j
  have h2 := hx2 j
  have htri : |(b1.c_num j : ℝ) / (DC_int : ℝ) - (b2.c_num j : ℝ) / (DC_int : ℝ)| ≤
      |x1 j - (b1.c_num j : ℝ) / (DC_int : ℝ)| + |x1 j - (b2.c_num j : ℝ) / (DC_int : ℝ)| := by
    have : (b1.c_num j : ℝ) / (DC_int : ℝ) - (b2.c_num j : ℝ) / (DC_int : ℝ) =
        ((b1.c_num j : ℝ) / (DC_int : ℝ) - x1 j) + (x1 j - (b2.c_num j : ℝ) / (DC_int : ℝ)) := by ring
    rw [this, abs_sub_comm (x1 j)]
    exact abs_add_le _ _
  have hdiv : |(b1.c_num j : ℝ) - (b2.c_num j : ℝ)| / (DC_int : ℝ) ≤ 2 / (DR_int : ℝ) := by
    have : |(b1.c_num j : ℝ) - (b2.c_num j : ℝ)| / (DC_int : ℝ) =
        |(b1.c_num j : ℝ) / (DC_int : ℝ) - (b2.c_num j : ℝ) / (DC_int : ℝ)| := by
      rw [← sub_div, abs_div, abs_of_pos hDC_pos]
    have h2r : 1 / (DR_int : ℝ) + 1 / (DR_int : ℝ) = 2 / (DR_int : ℝ) := by ring
    rw [this]; linarith
  have hlt_div : 2 / (DR_int : ℝ) < |(b1.c_num j : ℝ) - (b2.c_num j : ℝ)| / (DC_int : ℝ) := by
    have : (2 * RAD_step : ℝ) / (DC_int : ℝ) = 2 / (DR_int : ℝ) := by
      rw [mul_div_assoc, hRad]; ring
    rw [← this]
    exact div_lt_div_of_pos_right hlt hDC_pos
  linarith

/-- Master theorem: given a finite list of `N` certified, pairwise disjoint boxes,
    `T` has at least `N` distinct regular Nash equilibria! -/
theorem certified_boxes_card (T : Table5) {N : ℕ} (boxes : Fin N → BoxCert)
    (hboxes : ∀ a : Fin N, checkBoxInt T (boxes a) = true)
    (hdisj : ∀ a b : Fin N, a ≠ b → boxesDisjointInt (boxes a) (boxes b) = true) :
    ∃ E : Finset (Fin 5 → ℝ),
      E.card = N ∧
      ∀ x ∈ E, ∃ (k : ℕ) (S : Fin k → Fin 5), IsRegularNashEq T S x := by
  have hex : ∀ a : Fin N, ∃ x : Fin 5 → ℝ,
      (∀ i : Fin 5, |x i - ((boxes a).c_num i : ℝ) / (DC_int : ℝ)| ≤ 1 / (DR_int : ℝ)) ∧
      IsRegularNashEq T (boxes a).active x :=
    fun a => checkBoxInt_sound T (boxes a) (hboxes a)
  choose sol hbox hreg using hex
  have hinj : Function.Injective sol := by
    intro a b heq
    by_contra hne
    exact boxesDisjointInt_sound (hdisj a b hne) (hbox a) (hbox b) heq
  refine ⟨Finset.univ.image sol, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact ⟨(boxes a).k, (boxes a).active, hreg a⟩

/-- Fixed positive integer weights `(1, 3, 7, 17, 37)` (sum = 65) for `O(N)` sorted-projection
    pairwise box separation. -/
def projWeight : Fin 5 → ℤ
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | 3 => 17
  | 4 => 37

def boxProjInt (b : BoxCert) : ℤ :=
  ∑ j : Fin 5, projWeight j * b.c_num j

/-- `O(N)` master certification theorem: if `boxes : Fin N → BoxCert` are sorted by `boxProjInt`
    with consecutive gap `> 2 * 65 * RAD_step`, then all `N` equilibria are strictly distinct! -/
theorem certified_boxes_card_proj (T : Table5) {N : ℕ} (boxes : Fin N → BoxCert)
    (hboxes : ∀ a : Fin N, checkBoxInt T (boxes a) = true)
    (hsorted : ∀ i : ℕ, (hi : i + 1 < N) →
      boxProjInt (boxes ⟨i, by omega⟩) + 130 * RAD_step < boxProjInt (boxes ⟨i + 1, hi⟩)) :
    ∃ E : Finset (Fin 5 → ℝ),
      E.card = N ∧
      ∀ x ∈ E, ∃ (k : ℕ) (S : Fin k → Fin 5), IsRegularNashEq T S x := by
  -- From consecutive gap > 130 * RAD_step, deduce strict gap for all a < b by induction
  have hgap : ∀ a b : Fin N, a.val < b.val →
      boxProjInt (boxes a) + 130 * RAD_step < boxProjInt (boxes b) := by
    intro a b hab
    have hrad_pos : (0 : ℤ) < 130 * RAD_step := by unfold RAD_step; norm_num
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    induction d generalizing b with
    | zero =>
      have hbeq : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [hbeq]
      exact hsorted a.val (by omega)
    | succ d ih =>
      let prev : Fin N := ⟨a.val + d + 1, by omega⟩
      have h1 : boxProjInt (boxes a) + 130 * RAD_step < boxProjInt (boxes prev) :=
        ih prev (by dsimp [prev]; omega) (by dsimp [prev])
      have h2 := hsorted (a.val + d + 1) (by omega)
      have hbeq : b = ⟨a.val + d + 1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hbeq]
      have hprev_eq : (⟨a.val + d + 1, by omega⟩ : Fin N) = prev := rfl
      rw [hprev_eq] at h2
      omega
  have hex : ∀ a : Fin N, ∃ x : Fin 5 → ℝ,
      (∀ i : Fin 5, |x i - ((boxes a).c_num i : ℝ) / (DC_int : ℝ)| ≤ 1 / (DR_int : ℝ)) ∧
      IsRegularNashEq T (boxes a).active x :=
    fun a => checkBoxInt_sound T (boxes a) (hboxes a)
  choose sol hbox hreg using hex
  have hproj_dist : ∀ a : Fin N,
      |(∑ j : Fin 5, (projWeight j : ℝ) * sol a j) - (boxProjInt (boxes a) : ℝ) / (DC_int : ℝ)| ≤
        65 / (DR_int : ℝ) := by
    intro a
    have hDC_pos : (0 : ℝ) < (DC_int : ℝ) := by unfold DC_int; norm_num
    have hrew : (∑ j : Fin 5, (projWeight j : ℝ) * sol a j) - (boxProjInt (boxes a) : ℝ) / (DC_int : ℝ) =
        ∑ j : Fin 5, (projWeight j : ℝ) * (sol a j - ((boxes a).c_num j : ℝ) / (DC_int : ℝ)) := by
      unfold boxProjInt
      push_cast
      rw [sum_div_real, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hrew]
    calc |∑ j : Fin 5, (projWeight j : ℝ) * (sol a j - ((boxes a).c_num j : ℝ) / (DC_int : ℝ))|
        ≤ ∑ j : Fin 5, |(projWeight j : ℝ) * (sol a j - ((boxes a).c_num j : ℝ) / (DC_int : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 5, |(projWeight j : ℝ)| * (1 / (DR_int : ℝ)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbox a j) (abs_nonneg _)
      _ = (∑ j : Fin 5, |(projWeight j : ℝ)|) * (1 / (DR_int : ℝ)) := (Finset.sum_mul ..).symm
      _ = 65 / (DR_int : ℝ) := by
          have hsum : (∑ j : Fin 5, |(projWeight j : ℝ)|) = 65 := by
            simp [Fin.sum_univ_five, projWeight]; norm_num
          rw [hsum]; ring
  have hlt_imp_ne : ∀ a b : Fin N, a.val < b.val → sol a ≠ sol b := by
    intro a b hab heq
    have hDC_pos : (0 : ℝ) < (DC_int : ℝ) := by unfold DC_int; norm_num
    have hRad : (RAD_step : ℝ) / (DC_int : ℝ) = 1 / (DR_int : ℝ) := by
      unfold RAD_step DC_int DR_int; norm_num
    have hg : (boxProjInt (boxes a) : ℝ) + 130 * (RAD_step : ℝ) < (boxProjInt (boxes b) : ℝ) := by
      exact_mod_cast hgap a b hab
    have hg_div : (boxProjInt (boxes a) : ℝ) / (DC_int : ℝ) + 130 / (DR_int : ℝ) <
        (boxProjInt (boxes b) : ℝ) / (DC_int : ℝ) := by
      have h1 := div_lt_div_of_pos_right hg hDC_pos
      rw [add_div, mul_div_assoc, hRad] at h1
      have h130 : 130 * (1 / (DR_int : ℝ)) = 130 / (DR_int : ℝ) := by ring
      linarith
    have ha := hproj_dist a
    have hb := hproj_dist b
    rw [heq] at ha
    rw [abs_le] at ha hb
    have h65 : 65 / (DR_int : ℝ) + 65 / (DR_int : ℝ) = 130 / (DR_int : ℝ) := by ring
    linarith
  have hinj : Function.Injective sol := by
    intro a b heq
    by_contra hne
    have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · exact hlt_imp_ne a b hlt heq
    · exact hlt_imp_ne b a hgt heq.symm
  refine ⟨Finset.univ.image sol, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact ⟨(boxes a).k, (boxes a).active, hreg a⟩

/-! ### 8. Fast Kernel Evaluator (Zero `Finset`/`Multiset` Overhead, Pure `decide`) -/

def sumFin16 (f : Fin 16 → ℤ) : ℤ :=
  (((((((((((((((f 0 + f 1) + f 2) + f 3) + f 4) + f 5) + f 6) + f 7) +
    f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15)

lemma sum_fin16_eq (f : Fin 16 → ℤ) : (∑ m : Fin 16, f m) = sumFin16 f := by
  have h : (∑ m : Fin 16, f m) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
      (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + 0))))))))))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl
  rw [h]; unfold sumFin16; ring

def prodFin4 (f : Fin 4 → ℤ) : ℤ :=
  ((f 0 * f 1) * f 2) * f 3

lemma prod_fin4_eq (f : Fin 4 → ℤ) : (∏ b : Fin 4, f b) = prodFin4 f := by
  simp only [Fin.prod_univ_four, prodFin4]

def prodErase4 (f : Fin 4 → ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => (f 1 * f 2) * f 3
  | ⟨1, _⟩ => (f 0 * f 2) * f 3
  | ⟨2, _⟩ => (f 0 * f 1) * f 3
  | ⟨3, _⟩ => (f 0 * f 1) * f 2

lemma prod_erase4_eq (f : Fin 4 → ℤ) (b : Fin 4) :
    (∏ b' ∈ Finset.univ.erase b, f b') = prodErase4 f b := by
  fin_cases b
  · change (∏ b' ∈ Finset.univ.erase (0 : Fin 4), f b') = prodErase4 f 0
    have h : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [h]; simp [prodErase4]; ring
  · change (∏ b' ∈ Finset.univ.erase (1 : Fin 4), f b') = prodErase4 f 1
    have h : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    rw [h]; simp [prodErase4]; ring
  · change (∏ b' ∈ Finset.univ.erase (2 : Fin 4), f b') = prodErase4 f 2
    have h : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    rw [h]; simp [prodErase4]; ring
  · change (∏ b' ∈ Finset.univ.erase (3 : Fin 4), f b') = prodErase4 f 3
    have h : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [h]; simp [prodErase4]; ring

def sumFinAux {k : ℕ} (f : Fin k → ℤ) : (n : ℕ) → n ≤ k → ℤ
  | 0, _ => 0
  | n + 1, hn => sumFinAux f n (Nat.le_of_succ_le hn) + f ⟨n, hn⟩

def sumFinK {k : ℕ} (f : Fin k → ℤ) : ℤ :=
  sumFinAux f k (le_refl k)

lemma sumFinAux_eq {k : ℕ} (f : Fin k → ℤ) :
    ∀ n (hn : n ≤ k), sumFinAux f n hn = ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < n), f i
  | 0, _ => by simp [sumFinAux]
  | n + 1, hn => by
    have ih := sumFinAux_eq f n (Nat.le_of_succ_le hn)
    dsimp only [sumFinAux]
    rw [ih]
    have hset : Finset.univ.filter (fun i : Fin k => i.val < n + 1) =
        insert ⟨n, hn⟩ (Finset.univ.filter (fun i : Fin k => i.val < n)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨n, hn⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k => i.val < n) := by simp
    rw [hset, Finset.sum_insert hnot, add_comm]

lemma sumFinK_eq {k : ℕ} (f : Fin k → ℤ) : sumFinK f = ∑ i : Fin k, f i := by
  unfold sumFinK
  rw [sumFinAux_eq f k (le_refl k)]
  have hfilt : Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ := by
    ext i; simp
  rw [hfilt]

def allFinAux (k : ℕ) (p : Fin k → Bool) : (n : ℕ) → n ≤ k → Bool
  | 0, _ => true
  | n + 1, hn => allFinAux k p n (Nat.le_of_succ_le hn) && p ⟨n, hn⟩

def allFin (k : ℕ) (p : Fin k → Bool) : Bool :=
  allFinAux k p k (le_refl k)

lemma allFinAux_eq_true (k : ℕ) (p : Fin k → Bool) :
    ∀ n (hn : n ≤ k), allFinAux k p n hn = true ↔ ∀ i : Fin k, i.val < n → p i = true
  | 0, _ => by simp [allFinAux]
  | n + 1, hn => by
    simp only [allFinAux, Bool.and_eq_true, allFinAux_eq_true k p n (Nat.le_of_succ_le hn)]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hlt : i.val < n
      · exact h1 i hlt
      · have heq : i = ⟨n, hn⟩ := Fin.ext (show i.val = n by omega)
        rw [heq]; exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h ⟨n, hn⟩ (show n < n + 1 by omega)⟩

lemma allFin_eq_true (k : ℕ) (p : Fin k → Bool) :
    allFin k p = true ↔ ∀ i : Fin k, p i = true := by
  unfold allFin
  rw [allFinAux_eq_true]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

def sumAbsRowFast (T : Table5) (i : Fin 5) : ℤ :=
  sumFin16 (fun m => |T i m|)

lemma sumAbsRowFast_eq (T : Table5) (i : Fin 5) : sumAbsRowFast T i = sumAbsRow T i :=
  (sum_fin16_eq _).symm

def deltaFast (T : Table5) (i : Fin 5) (c : Fin 5 → ℤ) : ℤ :=
  sumFin16 (fun m => T i m * prodFin4 (fun b => if maskBit m b then c (oppIdx i b) else DC_int - c (oppIdx i b)))

lemma deltaFast_eq (T : Table5) (i : Fin 5) (c : Fin 5 → ℤ) : deltaFast T i c = deltaInt T i c := by
  unfold deltaFast deltaInt
  rw [← sum_fin16_eq]
  apply Finset.sum_congr rfl
  intro m _; rw [← prod_fin4_eq]

def dDeltaFast (T : Table5) (i a : Fin 5) (c : Fin 5 → ℤ) : ℤ :=
  sumFin16 (fun m => T i m *
    let g : Fin 4 → ℤ := fun b =>
      if oppIdx i b = a then
        (if maskBit m b then (1 : ℤ) else -1) *
          prodErase4 (fun b' => if maskBit m b' then c (oppIdx i b') else DC_int - c (oppIdx i b')) b
      else 0
    ((g 0 + g 1) + g 2) + g 3)

lemma dDeltaFast_eq (T : Table5) (i a : Fin 5) (c : Fin 5 → ℤ) : dDeltaFast T i a c = dDeltaInt T i a c := by
  unfold dDeltaFast dDeltaInt
  rw [← sum_fin16_eq]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  simp only [Fin.sum_univ_four]
  have h0 := prod_erase4_eq (fun b' => if maskBit m b' then c (oppIdx i b') else DC_int - c (oppIdx i b')) 0
  have h1 := prod_erase4_eq (fun b' => if maskBit m b' then c (oppIdx i b') else DC_int - c (oppIdx i b')) 1
  have h2 := prod_erase4_eq (fun b' => if maskBit m b' then c (oppIdx i b') else DC_int - c (oppIdx i b')) 2
  have h3 := prod_erase4_eq (fun b' => if maskBit m b' then c (oppIdx i b') else DC_int - c (oppIdx i b')) 3
  rw [← h0, ← h1, ← h2, ← h3]

/-- Fast zero-Finset kernel checker provably equivalent to `checkBoxInt`. -/
def checkBoxFast (T : Table5) (box : BoxCert) : Bool :=
  let k := box.k
  let S := box.active
  let c := box.c_num
  let B := box.B_num
  let hS_ok := allFin k (fun r1 => allFin k (fun r2 => decide (r1 ≠ r2 → S r1 ≠ S r2)))
  let hact_ok := allFin k (fun r => decide (RAD_step < c (S r) ∧ c (S r) + RAD_step < DC_int))
  let DC4 : ℤ := DC_int ^ 4
  let hinact_ok := allFin 5 (fun i =>
    if !(allFin k (fun r => decide (S r ≠ i))) then true
    else
      let dI := deltaFast T i c
      let sI := sumAbsRowFast T i
      decide ((c i = 0 ∧ dI * DR_int + (k : ℤ) * sI * DC4 < 0) ∨
              (c i = DC_int ∧ (k : ℤ) * sI * DC4 < dI * DR_int)))
  let hself_ok := allFin k (fun p =>
    let val := sumFinK (fun s => B p s * deltaFast T (S s) c)
    decide (2 * DR_int * |val| ≤ DE_int * DC4))
  let DC3 : ℤ := DC_int ^ 3
  let hcontr_ok := allFin k (fun p =>
    let rowSum := sumFinK (fun q =>
      |(if p = q then DE_int * DC3 else 0) - sumFinK (fun s => B p s * dDeltaFast T (S s) (S q) c)|)
    let lipSum := sumFinK (fun s => |B p s| * sumAbsRowFast T (S s))
    decide (2 * DR_int * rowSum + 2 * (k : ℤ) * (k : ℤ) * DC3 * lipSum ≤ DE_int * DC3 * DR_int))
  hS_ok && hact_ok && hinact_ok && hself_ok && hcontr_ok

lemma checkBoxFast_imp_checkBoxInt (T : Table5) (box : BoxCert) (h : checkBoxFast T box = true) :
    checkBoxInt T box = true := by
  unfold checkBoxFast at h
  unfold checkBoxInt
  simp only [Bool.and_eq_true, allFin_eq_true, List.all_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨⟨⟨⟨fun r1 _ r2 _ => h1 r1 r2, fun r _ => h2 r⟩, fun i _ => ?_⟩, fun p _ => ?_⟩, fun p _ => ?_⟩
  · have hi := h3 i
    by_cases hex : ∃ r : Fin box.k, box.active r = i
    · have hany : (List.finRange box.k).any (fun r => decide (box.active r = i)) = true := by
        rw [List.any_eq_true]
        rcases hex with ⟨r, hr⟩
        exact ⟨r, List.mem_finRange r, by simp [hr]⟩
      simp [hany]
    · have hnotany : (List.finRange box.k).any (fun r => decide (box.active r = i)) = false := by
        rw [List.any_eq_false]
        intro r _
        have hne : box.active r ≠ i := fun hr => hex ⟨r, hr⟩
        simp [hne]
      have hall : allFin box.k (fun r => decide (box.active r ≠ i)) = true := by
        rw [allFin_eq_true]
        intro r
        have hne : box.active r ≠ i := fun hr => hex ⟨r, hr⟩
        simp [hne]
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hi
      simp only [hnotany, Bool.false_eq_true, ↓reduceIte]
      simpa [deltaFast_eq, sumAbsRowFast_eq] using hi
  · simpa [sumFinK_eq, deltaFast_eq] using h4 p
  · simpa [sumFinK_eq, dDeltaFast_eq, sumAbsRowFast_eq] using h5 p

def boxProjFast (b : BoxCert) : ℤ :=
  b.c_num 0 + 3 * b.c_num 1 + 7 * b.c_num 2 + 17 * b.c_num 3 + 37 * b.c_num 4

lemma boxProjFast_eq (b : BoxCert) : boxProjFast b = boxProjInt b := by
  unfold boxProjFast boxProjInt
  simp only [Fin.sum_univ_five, projWeight]
  ring

/-- Linear-pass boolean check that consecutive boxes in a list are strictly separated in `boxProjFast`. -/
def listSortedProj : List BoxCert → Bool
  | [] => true
  | [_] => true
  | b1 :: b2 :: rest => decide (boxProjFast b1 + 130 * RAD_step < boxProjFast b2) && listSortedProj (b2 :: rest)

lemma listSortedProj_get (L : List BoxCert) (h : listSortedProj L = true) :
    ∀ i : ℕ, (hi : i + 1 < L.length) →
      boxProjInt (L.get ⟨i, by omega⟩) + 130 * RAD_step < boxProjInt (L.get ⟨i + 1, hi⟩) := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons b1 rest ih =>
    cases rest with
    | nil => intro i hi; simp at hi
    | cons b2 tl =>
      simp only [listSortedProj, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i hi
      cases i with
      | zero =>
        simpa [boxProjFast_eq] using h.1
      | succ j =>
        exact ih h.2 j (by simpa using hi)

/-- Linear-pass master theorem on a `List BoxCert` of length `N`. -/
theorem certified_list_card_proj (T : Table5) {N : ℕ} (L : List BoxCert)
    (hlen : L.length = N)
    (hall : L.all (checkBoxFast T) = true)
    (hsort : listSortedProj L = true) :
    ∃ E : Finset (Fin 5 → ℝ),
      E.card = N ∧
      ∀ x ∈ E, ∃ (k : ℕ) (S : Fin k → Fin 5), IsRegularNashEq T S x := by
  let boxes : Fin N → BoxCert := fun a => L.get ⟨a.val, by omega⟩
  apply certified_boxes_card_proj T boxes
  · intro a
    apply checkBoxFast_imp_checkBoxInt
    rw [List.all_eq_true] at hall
    exact hall (L.get ⟨a.val, by omega⟩) (List.get_mem L ⟨a.val, by omega⟩)
  · intro i hi
    exact listSortedProj_get L hsort i (by omega)

end NashM5
