import NashM5.CaseK2
import NashM5.CaseK3
import NashM5.CaseK4
import NashM5.VandermondeLift

/-!
# Unified Master Upper-Bound Theorems (`μ_5 ≤ 271` and All-`m` Vandermonde Lifting)

Combines all six nonconstant-player regimes `k ∈ {0, 1, 2, 3, 4, 5}` via exact `B_5`
hypercube normalization to prove:
1. `q5_coupled_defect_ge_31`: `31 ≤ totalCoupledDefect G` for ALL `2^80` sign tables `G`.
2. `q5_valid_defect_ge_36`: `36 ≤ (∑ F, sF F) + totalE5 G ∧ L_5 ≤ 138` for any `ValidQ5Game`.
3. `mu5_le_271_master`: `L_5 + n_4 + n_5 ≤ 271` for any `ValidQ5Game` with `n_4 ≤ 90, n_5 ≤ 44`
   and odd total equilibrium count.
4. `vandermonde_lift_from_valid_q5`: chains `q5_valid_defect_ge_36` on every 5-face of `Q_m`
   directly into `VandermondeLift.vandermonde_defect_lift` for all `m ≥ 5`.

Pure kernel verification only.
-/

namespace NashM5
set_option maxRecDepth 16000

/-! ### 1. Opponent-Swap Invariance of `W` for `k = 3, 4` -/

lemma k3_11_W_swapOpp01 (g : Bits16) : k3_11_W (swapOpp01 g) = k3_11_W g := by
  unfold k3_11_W k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 swapOpp01
  rw [sqUniv2_swap12 g.q0.a g.q1.a g.q2.a g.q3.a, sqUniv2_swap12 g.q0.c g.q1.c g.q2.c g.q3.c, sqUniv2_swap12 g.q0.b g.q1.b g.q2.b g.q3.b, sqUniv2_swap12 g.q0.d g.q1.d g.q2.d g.q3.d]
  generalize sq1c = _f_sq1c, sq2cDiff2 = _f_sq2cDiff2, sqUniv2 = _f_sqUniv2
  ring
lemma k3_20_W_swapOpp01 (g : Bits16) : k3_20_W (swapOpp01 g) = k3_20_W g := by
  unfold k3_20_W k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 swapOpp01
  rw [sqUniv2_swap12 g.q0.a g.q1.a g.q2.a g.q3.a, sqUniv2_swap12 g.q0.c g.q1.c g.q2.c g.q3.c, sqUniv2_swap12 g.q0.b g.q1.b g.q2.b g.q3.b, sqUniv2_swap12 g.q0.d g.q1.d g.q2.d g.q3.d]
  generalize sq1c = _f_sq1c, sq2cSame2 = _f_sq2cSame2, sqUniv2 = _f_sqUniv2
  ring
lemma k4_10_W_swapOpp01 (g : Bits16) : k4_10_W (swapOpp01 g) = k4_10_W g := by
  unfold k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 swapOpp01
  rw [sqUniv2_swap12 g.q0.a g.q1.a g.q2.a g.q3.a, sqUniv2_swap12 g.q0.c g.q1.c g.q2.c g.q3.c, sqUniv2_swap12 g.q0.b g.q1.b g.q2.b g.q3.b, sqUniv2_swap12 g.q0.d g.q1.d g.q2.d g.q3.d]
  generalize sq1c = _f_sq1c, sqUniv2 = _f_sqUniv2
  ring
lemma k4_10_W_swapOpp12 (g : Bits16) : k4_10_W (swapOpp12 g) = k4_10_W g := by
  unfold k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 swapOpp12
  rw [sqUniv2_swap12 g.q0.a g.q0.c g.q1.a g.q1.c, sqUniv2_swap12 g.q2.a g.q2.c g.q3.a g.q3.c, sqUniv2_swap12 g.q0.b g.q0.d g.q1.b g.q1.d, sqUniv2_swap12 g.q2.b g.q2.d g.q3.b g.q3.d]
  generalize sq1c = _f_sq1c, sqUniv2 = _f_sqUniv2
  ring

/-! ### 2. Case `k = 0` (`0+5`, `1+4`, `2+3`) -/

private lemma checkSingleK0 (g0 g1 g2 g3 g4 : Bits16)
    (h : (let s := totalSMin5 g0 g1 g2 g3 g4; let e := totalE5_5 g0 g1 g2 g3 g4;
      Nat.ble 31 (s + e) || Nat.ble 31 (s + e + maxCouplingBonus (mkG5 g0 g1 g2 g3 g4))) = true) :
    31 ≤ totalCoupledDefect (mkG5 g0 g1 g2 g3 g4) := by
  have hs : totalSMin5 g0 g1 g2 g3 g4 = totalSMin (mkG5 g0 g1 g2 g3 g4) := by
    simpa [mkG5] using totalSMin5_eq (mkG5 g0 g1 g2 g3 g4)
  have he : totalE5_5 g0 g1 g2 g3 g4 = totalE5 (mkG5 g0 g1 g2 g3 g4) := by
    simpa [mkG5] using totalE5_5_eq (mkG5 g0 g1 g2 g3 g4)
  try dsimp only at h
  simp only [Bool.or_eq_true, Nat.ble_eq] at h
  unfold totalCoupledDefect
  rcases h with h1 | h2 <;> omega

lemma case_k0_05_defect_ge_31 : 31 ≤ totalCoupledDefect (mkG5 constTrue16 constTrue16 constTrue16 constTrue16 constTrue16) :=
  checkSingleK0 _ _ _ _ _ (by decide)
lemma case_k0_14_defect_ge_31 : 31 ≤ totalCoupledDefect (mkG5 constTrue16 constTrue16 constTrue16 constTrue16 constFalse16) :=
  checkSingleK0 _ _ _ _ _ (by decide)
lemma case_k0_23_defect_ge_31 : 31 ≤ totalCoupledDefect (mkG5 constTrue16 constTrue16 constTrue16 constFalse16 constFalse16) :=
  checkSingleK0 _ _ _ _ _ (by decide)

/-! ### 3. Case `k = 1` (`0+4`, `1+3`, `2+2`) Directly on `totalCoupledDefect` -/

set_option maxHeartbeats 600000 in
theorem case_k1_04_Q5 (G : Fin 5 → Bits16)
    (hc1 : G 1 = constTrue16) (hc2 : G 2 = constTrue16)
    (hc3 : G 3 = constTrue16) (hc4 : G 4 = constTrue16) :
    31 ≤ totalCoupledDefect G := by
  have hve : 48 = totalE5 G := by
    unfold totalE5; rw [sum_fin32]
    unfold vertexDeg; dsimp only
    simp only [ite_bool_eq_toNat]
    simp only [hc1, hc2, hc3, hc4, constTrue16, Bits16.toRaw, N4.xorPar, xF, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.not_true, Bool.not_false, Bool.not_not, Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.zero_add]
    have hpair : ∀ a : Bool, e5 (!a).toNat + e5 (a.toNat + 1 + 1 + 1 + 1) = 3 := by
      intro a; cases a <;> decide
    have hu0 := hpair (G 0).q0.a
    have hu1 := hpair (G 0).q0.b
    have hu2 := hpair (G 0).q0.c
    have hu3 := hpair (G 0).q0.d
    have hu4 := hpair (G 0).q1.a
    have hu5 := hpair (G 0).q1.b
    have hu6 := hpair (G 0).q1.c
    have hu7 := hpair (G 0).q1.d
    have hu8 := hpair (G 0).q2.a
    have hu9 := hpair (G 0).q2.b
    have hu10 := hpair (G 0).q2.c
    have hu11 := hpair (G 0).q2.d
    have hu12 := hpair (G 0).q3.a
    have hu13 := hpair (G 0).q3.b
    have hu14 := hpair (G 0).q3.c
    have hu15 := hpair (G 0).q3.d
    linarith
  unfold totalCoupledDefect; omega

def k1_13_ws0 (q0 : N4) : ℕ :=
  sq2cDiff2 q0.a q0.b q0.c q0.d
def k1_13_ws1 (q0 q1 : N4) : ℕ :=
  sq2cSame2 true q0.a q0.c q1.a q1.c + sq2cSame2 true q0.b q0.d q1.b q1.d + sq2cDiff2 q0.a q0.b q1.a q1.b + sq2cDiff2 q0.c q0.d q1.c q1.d + sq2cDiff2 q1.a q1.b q1.c q1.d
def k1_13_ws2 (q0 q2 : N4) : ℕ :=
  sq2cSame2 true q0.a q0.c q2.a q2.c + sq2cSame2 true q0.b q0.d q2.b q2.d + sq2cDiff2 q0.a q0.b q2.a q2.b + sq2cDiff2 q0.c q0.d q2.c q2.d + sq2cDiff2 q2.a q2.b q2.c q2.d
def k1_13_ws3 (q0 q1 q2 q3 : N4) : ℕ :=
  sq2cSame2 true q0.a q1.a q2.a q3.a + sq2cSame2 true q0.c q1.c q2.c q3.c + sq2cSame2 true q0.b q1.b q2.b q3.b + sq2cSame2 true q0.d q1.d q2.d q3.d + sq2cSame2 true q1.a q1.c q3.a q3.c + sq2cSame2 true q1.b q1.d q3.b q3.d + sq2cDiff2 q1.a q1.b q3.a q3.b + sq2cDiff2 q1.c q1.d q3.c q3.d + sq2cSame2 true q2.a q2.c q3.a q3.c + sq2cSame2 true q2.b q2.d q3.b q3.d + sq2cDiff2 q2.a q2.b q3.a q3.b + sq2cDiff2 q2.c q2.d q3.c q3.d + sq2cDiff2 q3.a q3.b q3.c q3.d
def k1_13_W (g : Bits16) : ℕ :=
  k1_13_ws0 g.q0 + k1_13_ws1 g.q0 g.q1 + k1_13_ws2 g.q0 g.q2 + k1_13_ws3 g.q0 g.q1 g.q2 g.q3

lemma k1_13_W_flipBit0 (g : Bits16) : k1_13_W (flipBit0 g) = k1_13_W g := by
  unfold k1_13_W k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 flipBit0
  rw [sq2cSame2_flipV true g.q0.a g.q1.a g.q2.a g.q3.a, sq2cSame2_flipV true g.q0.c g.q1.c g.q2.c g.q3.c, sq2cSame2_flipV true g.q0.b g.q1.b g.q2.b g.q3.b, sq2cSame2_flipV true g.q0.d g.q1.d g.q2.d g.q3.d, sq2cSame2_flipV true g.q0.a g.q0.c g.q2.a g.q2.c, sq2cSame2_flipV true g.q1.a g.q1.c g.q3.a g.q3.c, sq2cSame2_flipV true g.q0.b g.q0.d g.q2.b g.q2.d, sq2cSame2_flipV true g.q1.b g.q1.d g.q3.b g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.b g.q2.a g.q2.b, sq2cDiff2_flipV g.q1.a g.q1.b g.q3.a g.q3.b, sq2cDiff2_flipV g.q0.c g.q0.d g.q2.c g.q2.d, sq2cDiff2_flipV g.q1.c g.q1.d g.q3.c g.q3.d]
  generalize sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring
lemma k1_13_W_flipBit1 (g : Bits16) : k1_13_W (flipBit1 g) = k1_13_W g := by
  unfold k1_13_W k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 flipBit1
  rw [sq2cSame2_flipH true g.q0.a g.q1.a g.q2.a g.q3.a, sq2cSame2_flipH true g.q0.c g.q1.c g.q2.c g.q3.c, sq2cSame2_flipH true g.q0.b g.q1.b g.q2.b g.q3.b, sq2cSame2_flipH true g.q0.d g.q1.d g.q2.d g.q3.d, sq2cSame2_flipV true g.q0.a g.q0.c g.q1.a g.q1.c, sq2cSame2_flipV true g.q2.a g.q2.c g.q3.a g.q3.c, sq2cSame2_flipV true g.q0.b g.q0.d g.q1.b g.q1.d, sq2cSame2_flipV true g.q2.b g.q2.d g.q3.b g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.b g.q1.a g.q1.b, sq2cDiff2_flipV g.q2.a g.q2.b g.q3.a g.q3.b, sq2cDiff2_flipV g.q0.c g.q0.d g.q1.c g.q1.d, sq2cDiff2_flipV g.q2.c g.q2.d g.q3.c g.q3.d]
  generalize sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring
lemma k1_13_W_flipBit2 (g : Bits16) : k1_13_W (flipBit2 g) = k1_13_W g := by
  unfold k1_13_W k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 flipBit2
  rw [sq2cSame2_flipH true g.q0.a g.q0.c g.q2.a g.q2.c, sq2cSame2_flipH true g.q1.a g.q1.c g.q3.a g.q3.c, sq2cSame2_flipH true g.q0.b g.q0.d g.q2.b g.q2.d, sq2cSame2_flipH true g.q1.b g.q1.d g.q3.b g.q3.d, sq2cSame2_flipH true g.q0.a g.q0.c g.q1.a g.q1.c, sq2cSame2_flipH true g.q2.a g.q2.c g.q3.a g.q3.c, sq2cSame2_flipH true g.q0.b g.q0.d g.q1.b g.q1.d, sq2cSame2_flipH true g.q2.b g.q2.d g.q3.b g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.b g.q0.c g.q0.d, sq2cDiff2_flipV g.q2.a g.q2.b g.q2.c g.q2.d, sq2cDiff2_flipV g.q1.a g.q1.b g.q1.c g.q1.d, sq2cDiff2_flipV g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring
lemma k1_13_W_flipBit3 (g : Bits16) : k1_13_W (flipBit3 g) = k1_13_W g := by
  unfold k1_13_W k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 flipBit3
  rw [sq2cDiff2_flipH g.q0.a g.q0.b g.q2.a g.q2.b, sq2cDiff2_flipH g.q1.a g.q1.b g.q3.a g.q3.b, sq2cDiff2_flipH g.q0.c g.q0.d g.q2.c g.q2.d, sq2cDiff2_flipH g.q1.c g.q1.d g.q3.c g.q3.d, sq2cDiff2_flipH g.q0.a g.q0.b g.q1.a g.q1.b, sq2cDiff2_flipH g.q2.a g.q2.b g.q3.a g.q3.b, sq2cDiff2_flipH g.q0.c g.q0.d g.q1.c g.q1.d, sq2cDiff2_flipH g.q2.c g.q2.d g.q3.c g.q3.d, sq2cDiff2_flipH g.q0.a g.q0.b g.q0.c g.q0.d, sq2cDiff2_flipH g.q2.a g.q2.b g.q2.c g.q2.d, sq2cDiff2_flipH g.q1.a g.q1.b g.q1.c g.q1.d, sq2cDiff2_flipH g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring

def k1_13_faceCharge5 (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq2cSame2 true g0.q0.a g0.q1.a g0.q2.a g0.q3.a
  | 1 => sq2cSame2 true g0.q0.c g0.q1.c g0.q2.c g0.q3.c
  | 2 => sq2cSame2 true g0.q0.b g0.q1.b g0.q2.b g0.q3.b
  | 3 => sq2cSame2 true g0.q0.d g0.q1.d g0.q2.d g0.q3.d
  | 4 => sq2cSame2 true g0.q0.a g0.q0.c g0.q2.a g0.q2.c
  | 5 => sq2cSame2 true g0.q1.a g0.q1.c g0.q3.a g0.q3.c
  | 6 => sq2cSame2 true g0.q0.b g0.q0.d g0.q2.b g0.q2.d
  | 7 => sq2cSame2 true g0.q1.b g0.q1.d g0.q3.b g0.q3.d
  | 8 => sq2cDiff2 g0.q0.a g0.q0.b g0.q2.a g0.q2.b
  | 9 => sq2cDiff2 g0.q1.a g0.q1.b g0.q3.a g0.q3.b
  | 10 => sq2cDiff2 g0.q0.c g0.q0.d g0.q2.c g0.q2.d
  | 11 => sq2cDiff2 g0.q1.c g0.q1.d g0.q3.c g0.q3.d
  | 12 => sq2cSame2 true g0.q0.a g0.q0.c g0.q1.a g0.q1.c
  | 13 => sq2cSame2 true g0.q2.a g0.q2.c g0.q3.a g0.q3.c
  | 14 => sq2cSame2 true g0.q0.b g0.q0.d g0.q1.b g0.q1.d
  | 15 => sq2cSame2 true g0.q2.b g0.q2.d g0.q3.b g0.q3.d
  | 16 => sq2cDiff2 g0.q0.a g0.q0.b g0.q1.a g0.q1.b
  | 17 => sq2cDiff2 g0.q2.a g0.q2.b g0.q3.a g0.q3.b
  | 18 => sq2cDiff2 g0.q0.c g0.q0.d g0.q1.c g0.q1.d
  | 19 => sq2cDiff2 g0.q2.c g0.q2.d g0.q3.c g0.q3.d
  | 20 => sq2cDiff2 g0.q0.a g0.q0.b g0.q0.c g0.q0.d
  | 21 => sq2cDiff2 g0.q2.a g0.q2.b g0.q2.c g0.q2.d
  | 22 => sq2cDiff2 g0.q1.a g0.q1.b g0.q1.c g0.q1.d
  | 23 => sq2cDiff2 g0.q3.a g0.q3.b g0.q3.c g0.q3.d
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0

lemma k1_13_faceCharge_le (G : Fin 5 → Bits16) (hc1 : G 1 = constTrue16) (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16) (F : Fin 40) :
    k1_13_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F ≤ 2 * faceSMin G F := by
  fin_cases F
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc1, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_13_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]
  · simp [k1_13_faceCharge5]

private def k1_13_fcP0 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq2cSame2 true g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sq2cSame2 true g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sq2cSame2 true g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sq2cSame2 true g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sq2cSame2 true g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sq2cSame2 true g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sq2cSame2 true g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sq2cSame2 true g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sq2cDiff2 g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sq2cDiff2 g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sq2cDiff2 g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sq2cDiff2 g.q1.c g.q1.d g.q3.c g.q3.d
  | 12 => sq2cSame2 true g.q0.a g.q0.c g.q1.a g.q1.c
  | 13 => sq2cSame2 true g.q2.a g.q2.c g.q3.a g.q3.c
  | 14 => sq2cSame2 true g.q0.b g.q0.d g.q1.b g.q1.d
  | 15 => sq2cSame2 true g.q2.b g.q2.d g.q3.b g.q3.d
  | 16 => sq2cDiff2 g.q0.a g.q0.b g.q1.a g.q1.b
  | 17 => sq2cDiff2 g.q2.a g.q2.b g.q3.a g.q3.b
  | 18 => sq2cDiff2 g.q0.c g.q0.d g.q1.c g.q1.d
  | 19 => sq2cDiff2 g.q2.c g.q2.d g.q3.c g.q3.d
  | 20 => sq2cDiff2 g.q0.a g.q0.b g.q0.c g.q0.d
  | 21 => sq2cDiff2 g.q2.a g.q2.b g.q2.c g.q2.d
  | 22 => sq2cDiff2 g.q1.a g.q1.b g.q1.c g.q1.d
  | 23 => sq2cDiff2 g.q3.a g.q3.b g.q3.c g.q3.d
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0
set_option maxHeartbeats 600000 in
private lemma k1_13_faceCharge5_split (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) :
    k1_13_faceCharge5 g0 g1 g2 g3 g4 F = k1_13_fcP0 g0 F := by
  fin_cases F <;> simp only [k1_13_faceCharge5, k1_13_fcP0, Nat.add_zero, Nat.zero_add]

private lemma k1_13_sum_fcP0 (g : Bits16) :
    (∑ F : Fin 40, k1_13_fcP0 g F) = k1_13_W g := by
  rw [sum_fin40]
  unfold k1_13_fcP0 k1_13_W k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
lemma k1_13_sum_faceCharge (G : Fin 5 → Bits16) :
    (∑ F : Fin 40, k1_13_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) = k1_13_W (G 0) := by
  simp only [k1_13_faceCharge5_split, k1_13_sum_fcP0]

lemma k1_13_W_sum_le (G : Fin 5 → Bits16) (hc1 : G 1 = constTrue16) (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16) :
    k1_13_W (G 0) ≤ 2 * totalSMin G := by
  rw [← k1_13_sum_faceCharge G]; unfold totalSMin; rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun F _ => k1_13_faceCharge_le G hc1 hc2 hc3 hc4 F)

def k1_13_cands : List (ℕ × Bits16) := [
  (30,⟨x1,x0,x0,x0⟩), (30,⟨x2,x0,x0,x0⟩), (30,⟨x4,x0,x0,x0⟩), (30,⟨x8,x0,x0,x0⟩), (30,⟨x0,x1,x0,x0⟩), (30,⟨x0,x2,x0,x0⟩), (30,⟨x0,x4,x0,x0⟩), (30,⟨x0,x8,x0,x0⟩),
  (30,⟨x0,x0,x1,x0⟩), (30,⟨x0,x0,x2,x0⟩), (30,⟨x0,x0,x4,x0⟩), (30,⟨x0,x0,x8,x0⟩), (30,⟨x0,x0,x0,x1⟩), (30,⟨x0,x0,x0,x2⟩), (30,⟨x0,x0,x0,x4⟩), (30,⟨x0,x0,x0,x8⟩),
  (36,⟨x3,x0,x0,x0⟩), (36,⟨xC,x0,x0,x0⟩), (36,⟨x0,x3,x0,x0⟩), (36,⟨x0,xC,x0,x0⟩), (36,⟨x0,x0,x3,x0⟩), (36,⟨x0,x0,xC,x0⟩), (36,⟨x0,x0,x0,x3⟩), (36,⟨x0,x0,x0,xC⟩),
  (42,⟨xF,xF,xF,x7⟩), (42,⟨xF,xF,xF,xB⟩), (42,⟨xF,xF,xF,xD⟩), (42,⟨xF,xF,xF,xE⟩), (42,⟨xF,xF,x7,xF⟩), (42,⟨xF,xF,xB,xF⟩), (42,⟨xF,xF,xD,xF⟩), (42,⟨xF,xF,xE,xF⟩),
  (42,⟨xF,x7,xF,xF⟩), (42,⟨xF,xB,xF,xF⟩), (42,⟨xF,xD,xF,xF⟩), (42,⟨xF,xE,xF,xF⟩), (42,⟨x7,xF,xF,xF⟩), (42,⟨xB,xF,xF,xF⟩), (42,⟨xD,xF,xF,xF⟩), (42,⟨xE,xF,xF,xF⟩),
  (52,⟨x5,x0,x0,x0⟩), (52,⟨xA,x0,x0,x0⟩), (52,⟨x1,x1,x0,x0⟩), (52,⟨x2,x2,x0,x0⟩), (52,⟨x4,x4,x0,x0⟩), (52,⟨x0,x5,x0,x0⟩), (52,⟨x8,x8,x0,x0⟩), (52,⟨x0,xA,x0,x0⟩),
  (52,⟨x1,x0,x1,x0⟩), (52,⟨x2,x0,x2,x0⟩), (52,⟨x4,x0,x4,x0⟩), (52,⟨x0,x0,x5,x0⟩), (52,⟨x8,x0,x8,x0⟩), (52,⟨x0,x0,xA,x0⟩), (52,⟨x0,x1,x0,x1⟩), (52,⟨x0,x0,x1,x1⟩),
  (52,⟨x0,x2,x0,x2⟩), (52,⟨x0,x0,x2,x2⟩), (52,⟨x0,x4,x0,x4⟩), (52,⟨x0,x0,x4,x4⟩), (52,⟨x0,x0,x0,x5⟩), (52,⟨x0,x8,x0,x8⟩), (52,⟨x0,x0,x8,x8⟩), (52,⟨x0,x0,x0,xA⟩),
  (56,⟨x6,x0,x0,x0⟩), (56,⟨x9,x0,x0,x0⟩), (56,⟨xF,x0,x0,x0⟩), (56,⟨x2,x1,x0,x0⟩), (56,⟨x1,x2,x0,x0⟩), (56,⟨x3,x3,x0,x0⟩), (56,⟨x8,x4,x0,x0⟩), (56,⟨x0,x6,x0,x0⟩),
  (56,⟨x4,x8,x0,x0⟩), (56,⟨x0,x9,x0,x0⟩), (56,⟨xC,xC,x0,x0⟩), (56,⟨x0,xF,x0,x0⟩), (56,⟨x2,x0,x1,x0⟩), (56,⟨x1,x0,x2,x0⟩), (56,⟨x3,x0,x3,x0⟩), (56,⟨x8,x0,x4,x0⟩),
  (56,⟨x0,x0,x6,x0⟩), (56,⟨x4,x0,x8,x0⟩), (56,⟨x0,x0,x9,x0⟩), (56,⟨xC,x0,xC,x0⟩), (56,⟨x0,x0,xF,x0⟩), (56,⟨x0,x2,x0,x1⟩), (56,⟨x0,x0,x2,x1⟩), (56,⟨x0,x1,x0,x2⟩),
  (56,⟨x0,x0,x1,x2⟩), (56,⟨x0,x3,x0,x3⟩), (56,⟨x0,x0,x3,x3⟩), (56,⟨x0,x8,x0,x4⟩), (56,⟨x0,x0,x8,x4⟩), (56,⟨x0,x0,x0,x6⟩), (56,⟨x0,x4,x0,x8⟩), (56,⟨x0,x0,x4,x8⟩),
  (56,⟨x0,x0,x0,x9⟩), (56,⟨x0,xC,x0,xC⟩), (56,⟨x0,x0,xC,xC⟩), (56,⟨x0,x0,x0,xF⟩), (58,⟨x7,x0,x0,x0⟩), (58,⟨xB,x0,x0,x0⟩), (58,⟨xD,x0,x0,x0⟩), (58,⟨xE,x0,x0,x0⟩),
  (58,⟨x3,x1,x0,x0⟩), (58,⟨x3,x2,x0,x0⟩), (58,⟨x1,x3,x0,x0⟩), (58,⟨x2,x3,x0,x0⟩), (58,⟨xC,x4,x0,x0⟩), (58,⟨x0,x7,x0,x0⟩), (58,⟨xC,x8,x0,x0⟩), (58,⟨x0,xB,x0,x0⟩),
  (58,⟨x4,xC,x0,x0⟩), (58,⟨x8,xC,x0,x0⟩), (58,⟨x0,xD,x0,x0⟩), (58,⟨x0,xE,x0,x0⟩), (58,⟨x3,x0,x1,x0⟩), (58,⟨x3,x0,x2,x0⟩), (58,⟨x1,x0,x3,x0⟩), (58,⟨x2,x0,x3,x0⟩),
  (58,⟨xC,x0,x4,x0⟩), (58,⟨x0,x0,x7,x0⟩), (58,⟨xC,x0,x8,x0⟩), (58,⟨x0,x0,xB,x0⟩), (58,⟨x4,x0,xC,x0⟩), (58,⟨x8,x0,xC,x0⟩), (58,⟨x0,x0,xD,x0⟩), (58,⟨x0,x0,xE,x0⟩),
  (58,⟨x0,x3,x0,x1⟩), (58,⟨x0,x0,x3,x1⟩), (58,⟨x0,x3,x0,x2⟩), (58,⟨x0,x0,x3,x2⟩), (58,⟨x0,x1,x0,x3⟩), (58,⟨x0,x2,x0,x3⟩), (58,⟨x0,x0,x1,x3⟩), (58,⟨x0,x0,x2,x3⟩),
  (58,⟨x0,xC,x0,x4⟩), (58,⟨x0,x0,xC,x4⟩), (58,⟨x0,x0,x0,x7⟩), (58,⟨x0,xC,x0,x8⟩), (58,⟨x0,x0,xC,x8⟩), (58,⟨x0,x0,x0,xB⟩), (58,⟨x0,x4,x0,xC⟩), (58,⟨x0,x8,x0,xC⟩),
  (58,⟨x0,x0,x4,xC⟩), (58,⟨x0,x0,x8,xC⟩), (58,⟨x0,x0,x0,xD⟩), (58,⟨x0,x0,x0,xE⟩), (60,⟨x8,x1,x0,x0⟩), (60,⟨x4,x2,x0,x0⟩), (60,⟨x2,x4,x0,x0⟩), (60,⟨x1,x8,x0,x0⟩),
  (60,⟨x8,x0,x1,x0⟩), (60,⟨x0,x2,x1,x0⟩), (60,⟨x0,x4,x1,x0⟩), (60,⟨x0,x8,x1,x0⟩), (60,⟨x4,x0,x2,x0⟩), (60,⟨x0,x1,x2,x0⟩), (60,⟨x0,x4,x2,x0⟩), (60,⟨x0,x8,x2,x0⟩),
  (60,⟨x2,x0,x4,x0⟩), (60,⟨x0,x1,x4,x0⟩), (60,⟨x0,x2,x4,x0⟩), (60,⟨x0,x8,x4,x0⟩), (60,⟨x1,x0,x8,x0⟩), (60,⟨x0,x1,x8,x0⟩), (60,⟨x0,x2,x8,x0⟩), (60,⟨x0,x4,x8,x0⟩),
  (60,⟨x2,x0,x0,x1⟩), (60,⟨x4,x0,x0,x1⟩), (60,⟨x8,x0,x0,x1⟩), (60,⟨x0,x8,x0,x1⟩), (60,⟨x0,x0,x8,x1⟩), (60,⟨x1,x0,x0,x2⟩), (60,⟨x4,x0,x0,x2⟩), (60,⟨x8,x0,x0,x2⟩),
  (60,⟨x0,x4,x0,x2⟩), (60,⟨x0,x0,x4,x2⟩), (60,⟨xF,xF,xF,x3⟩), (60,⟨x1,x0,x0,x4⟩), (60,⟨x2,x0,x0,x4⟩), (60,⟨x8,x0,x0,x4⟩), (60,⟨x0,x2,x0,x4⟩), (60,⟨x0,x0,x2,x4⟩),
  (60,⟨xF,xF,xF,x5⟩), (60,⟨xF,xF,x7,x7⟩), (60,⟨xF,x7,xF,x7⟩), (60,⟨x1,x0,x0,x8⟩), (60,⟨x2,x0,x0,x8⟩), (60,⟨x4,x0,x0,x8⟩), (60,⟨x0,x1,x0,x8⟩), (60,⟨x0,x0,x1,x8⟩),
  (60,⟨xF,xF,xF,xA⟩), (60,⟨xF,xF,xB,xB⟩), (60,⟨xF,xB,xF,xB⟩), (60,⟨xF,xF,xF,xC⟩), (60,⟨xF,xF,xD,xD⟩), (60,⟨xF,xD,xF,xD⟩), (60,⟨xF,xF,xE,xE⟩), (60,⟨xF,xE,xF,xE⟩),
  (60,⟨xF,xF,x3,xF⟩), (60,⟨xF,xF,x5,xF⟩), (60,⟨x7,xF,x7,xF⟩), (60,⟨xF,xF,xA,xF⟩), (60,⟨xB,xF,xB,xF⟩), (60,⟨xF,xF,xC,xF⟩), (60,⟨xD,xF,xD,xF⟩), (60,⟨xE,xF,xE,xF⟩),
  (60,⟨xF,x3,xF,xF⟩), (60,⟨xF,x5,xF,xF⟩), (60,⟨x7,x7,xF,xF⟩), (60,⟨xF,xA,xF,xF⟩), (60,⟨xB,xB,xF,xF⟩), (60,⟨xF,xC,xF,xF⟩), (60,⟨xD,xD,xF,xF⟩), (60,⟨xE,xE,xF,xF⟩),
  (60,⟨x3,xF,xF,xF⟩), (60,⟨x5,xF,xF,xF⟩), (60,⟨xA,xF,xF,xF⟩), (60,⟨xC,xF,xF,xF⟩)
]

def k1_13_trie : Trie16 := Trie16.ofList k1_13_cands
private lemma k1_13_bb_0 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x0 = true := by decide
private lemma k1_13_bb_1 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x1 = true := by decide
private lemma k1_13_bb_2 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x2 = true := by decide
private lemma k1_13_bb_3 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x3 = true := by decide
private lemma k1_13_bb_4 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x4 = true := by decide
private lemma k1_13_bb_5 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x5 = true := by decide
private lemma k1_13_bb_6 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x6 = true := by decide
private lemma k1_13_bb_7 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x7 = true := by decide
private lemma k1_13_bb_8 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x8 = true := by decide
private lemma k1_13_bb_9 : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie x9 = true := by decide
private lemma k1_13_bb_A : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie xA = true := by decide
private lemma k1_13_bb_B : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie xB = true := by decide
private lemma k1_13_bb_C : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie xC = true := by decide
private lemma k1_13_bb_D : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie xD = true := by decide
private lemma k1_13_bb_E : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie xE = true := by decide
private lemma k1_13_bb_F : bbCheckQ0 k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_trie xF = true := by decide
lemma k1_13_cands_complete (g : Bits16) (hnc : isConst16 g = false) (hle : k1_13_W g ≤ 60) :
    ∃ w, (w, g) ∈ k1_13_cands := by
  apply bbCheckQ0_sound k1_13_ws0 k1_13_ws1 k1_13_ws2 k1_13_ws3 60 k1_13_cands ?_ g hnc hle
  intro q0; rcases q0 with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact k1_13_bb_0
  · exact k1_13_bb_8
  · exact k1_13_bb_4
  · exact k1_13_bb_C
  · exact k1_13_bb_2
  · exact k1_13_bb_A
  · exact k1_13_bb_6
  · exact k1_13_bb_E
  · exact k1_13_bb_1
  · exact k1_13_bb_9
  · exact k1_13_bb_5
  · exact k1_13_bb_D
  · exact k1_13_bb_3
  · exact k1_13_bb_B
  · exact k1_13_bb_7
  · exact k1_13_bb_F
lemma k1_13_cands_sorted : isSortedCand k1_13_cands = true := by decide
lemma k1_13_cands_W_ok : k1_13_cands.all (fun p => p.1 == k1_13_W p.2) = true := by decide
lemma k1_13_cands_mem_W {w : ℕ} {g : Bits16} (h : (w, g) ∈ k1_13_cands) : w = k1_13_W g := by
  have := List.all_eq_true.mp k1_13_cands_W_ok (w, g) h; simpa [beq_iff_eq] using this

set_option maxHeartbeats 1000000 in
private lemma k1_13_cands_coupled_ok :
    k1_13_cands.all (fun p =>
      let s := totalSMin5 p.2 constTrue16 constTrue16 constTrue16 constFalse16
      let e := totalE5_5 p.2 constTrue16 constTrue16 constTrue16 constFalse16
      Nat.ble 31 (s + e) || Nat.ble 31 (s + e + maxCouplingBonus (mkG5 p.2 constTrue16 constTrue16 constTrue16 constFalse16))) = true := by
  decide
theorem case_k1_13_Q5 (G : Fin 5 → Bits16) (h0 : isConst16 (G 0) = false)
    (hc1 : G 1 = constTrue16) (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16) :
    31 ≤ totalCoupledDefect G := by
  have hsum := k1_13_W_sum_le G hc1 hc2 hc3 hc4
  by_cases hbig : 61 ≤ k1_13_W (G 0)
  · unfold totalCoupledDefect; omega
  · rcases k1_13_cands_complete (G 0) h0 (by omega) with ⟨w, hmem⟩
    have hok := List.all_eq_true.mp k1_13_cands_coupled_ok (w, G 0) hmem
    rw [← mkG5_eta G, hc1, hc2, hc3, hc4]
    exact checkSingleK0 (G 0) constTrue16 constTrue16 constTrue16 constFalse16 hok

def k1_22_ws0 (q0 : N4) : ℕ :=
  sq2cSame2 false q0.a q0.b q0.c q0.d
def k1_22_ws1 (q0 q1 : N4) : ℕ :=
  sq2cDiff2 q0.a q0.c q1.a q1.c + sq2cDiff2 q0.b q0.d q1.b q1.d + sq2cDiff2 q0.a q0.b q1.a q1.b + sq2cDiff2 q0.c q0.d q1.c q1.d + sq2cSame2 false q1.a q1.b q1.c q1.d
def k1_22_ws2 (q0 q2 : N4) : ℕ :=
  sq2cDiff2 q0.a q0.c q2.a q2.c + sq2cDiff2 q0.b q0.d q2.b q2.d + sq2cDiff2 q0.a q0.b q2.a q2.b + sq2cDiff2 q0.c q0.d q2.c q2.d + sq2cSame2 false q2.a q2.b q2.c q2.d
def k1_22_ws3 (q0 q1 q2 q3 : N4) : ℕ :=
  sq2cSame2 true q0.a q1.a q2.a q3.a + sq2cSame2 true q0.c q1.c q2.c q3.c + sq2cSame2 true q0.b q1.b q2.b q3.b + sq2cSame2 true q0.d q1.d q2.d q3.d + sq2cDiff2 q1.a q1.c q3.a q3.c + sq2cDiff2 q1.b q1.d q3.b q3.d + sq2cDiff2 q1.a q1.b q3.a q3.b + sq2cDiff2 q1.c q1.d q3.c q3.d + sq2cDiff2 q2.a q2.c q3.a q3.c + sq2cDiff2 q2.b q2.d q3.b q3.d + sq2cDiff2 q2.a q2.b q3.a q3.b + sq2cDiff2 q2.c q2.d q3.c q3.d + sq2cSame2 false q3.a q3.b q3.c q3.d
def k1_22_W (g : Bits16) : ℕ :=
  k1_22_ws0 g.q0 + k1_22_ws1 g.q0 g.q1 + k1_22_ws2 g.q0 g.q2 + k1_22_ws3 g.q0 g.q1 g.q2 g.q3

lemma k1_22_W_flipBit0 (g : Bits16) : k1_22_W (flipBit0 g) = k1_22_W g := by
  unfold k1_22_W k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 flipBit0
  rw [sq2cSame2_flipV true g.q0.a g.q1.a g.q2.a g.q3.a, sq2cSame2_flipV true g.q0.c g.q1.c g.q2.c g.q3.c, sq2cSame2_flipV true g.q0.b g.q1.b g.q2.b g.q3.b, sq2cSame2_flipV true g.q0.d g.q1.d g.q2.d g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.c g.q2.a g.q2.c, sq2cDiff2_flipV g.q1.a g.q1.c g.q3.a g.q3.c, sq2cDiff2_flipV g.q0.b g.q0.d g.q2.b g.q2.d, sq2cDiff2_flipV g.q1.b g.q1.d g.q3.b g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.b g.q2.a g.q2.b, sq2cDiff2_flipV g.q1.a g.q1.b g.q3.a g.q3.b, sq2cDiff2_flipV g.q0.c g.q0.d g.q2.c g.q2.d, sq2cDiff2_flipV g.q1.c g.q1.d g.q3.c g.q3.d]
  generalize sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring
lemma k1_22_W_flipBit1 (g : Bits16) : k1_22_W (flipBit1 g) = k1_22_W g := by
  unfold k1_22_W k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 flipBit1
  rw [sq2cSame2_flipH true g.q0.a g.q1.a g.q2.a g.q3.a, sq2cSame2_flipH true g.q0.c g.q1.c g.q2.c g.q3.c, sq2cSame2_flipH true g.q0.b g.q1.b g.q2.b g.q3.b, sq2cSame2_flipH true g.q0.d g.q1.d g.q2.d g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.c g.q1.a g.q1.c, sq2cDiff2_flipV g.q2.a g.q2.c g.q3.a g.q3.c, sq2cDiff2_flipV g.q0.b g.q0.d g.q1.b g.q1.d, sq2cDiff2_flipV g.q2.b g.q2.d g.q3.b g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.b g.q1.a g.q1.b, sq2cDiff2_flipV g.q2.a g.q2.b g.q3.a g.q3.b, sq2cDiff2_flipV g.q0.c g.q0.d g.q1.c g.q1.d, sq2cDiff2_flipV g.q2.c g.q2.d g.q3.c g.q3.d]
  generalize sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring
lemma k1_22_W_flipBit2 (g : Bits16) : k1_22_W (flipBit2 g) = k1_22_W g := by
  unfold k1_22_W k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 flipBit2
  rw [sq2cDiff2_flipH g.q0.a g.q0.c g.q2.a g.q2.c, sq2cDiff2_flipH g.q1.a g.q1.c g.q3.a g.q3.c, sq2cDiff2_flipH g.q0.b g.q0.d g.q2.b g.q2.d, sq2cDiff2_flipH g.q1.b g.q1.d g.q3.b g.q3.d, sq2cDiff2_flipH g.q0.a g.q0.c g.q1.a g.q1.c, sq2cDiff2_flipH g.q2.a g.q2.c g.q3.a g.q3.c, sq2cDiff2_flipH g.q0.b g.q0.d g.q1.b g.q1.d, sq2cDiff2_flipH g.q2.b g.q2.d g.q3.b g.q3.d, sq2cSame2_flipV false g.q0.a g.q0.b g.q0.c g.q0.d, sq2cSame2_flipV false g.q2.a g.q2.b g.q2.c g.q2.d, sq2cSame2_flipV false g.q1.a g.q1.b g.q1.c g.q1.d, sq2cSame2_flipV false g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring
lemma k1_22_W_flipBit3 (g : Bits16) : k1_22_W (flipBit3 g) = k1_22_W g := by
  unfold k1_22_W k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 flipBit3
  rw [sq2cDiff2_flipH g.q0.a g.q0.b g.q2.a g.q2.b, sq2cDiff2_flipH g.q1.a g.q1.b g.q3.a g.q3.b, sq2cDiff2_flipH g.q0.c g.q0.d g.q2.c g.q2.d, sq2cDiff2_flipH g.q1.c g.q1.d g.q3.c g.q3.d, sq2cDiff2_flipH g.q0.a g.q0.b g.q1.a g.q1.b, sq2cDiff2_flipH g.q2.a g.q2.b g.q3.a g.q3.b, sq2cDiff2_flipH g.q0.c g.q0.d g.q1.c g.q1.d, sq2cDiff2_flipH g.q2.c g.q2.d g.q3.c g.q3.d, sq2cSame2_flipH false g.q0.a g.q0.b g.q0.c g.q0.d, sq2cSame2_flipH false g.q2.a g.q2.b g.q2.c g.q2.d, sq2cSame2_flipH false g.q1.a g.q1.b g.q1.c g.q1.d, sq2cSame2_flipH false g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring

def k1_22_faceCharge5 (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq2cSame2 true g0.q0.a g0.q1.a g0.q2.a g0.q3.a
  | 1 => sq2cSame2 true g0.q0.c g0.q1.c g0.q2.c g0.q3.c
  | 2 => sq2cSame2 true g0.q0.b g0.q1.b g0.q2.b g0.q3.b
  | 3 => sq2cSame2 true g0.q0.d g0.q1.d g0.q2.d g0.q3.d
  | 4 => sq2cDiff2 g0.q0.a g0.q0.c g0.q2.a g0.q2.c
  | 5 => sq2cDiff2 g0.q1.a g0.q1.c g0.q3.a g0.q3.c
  | 6 => sq2cDiff2 g0.q0.b g0.q0.d g0.q2.b g0.q2.d
  | 7 => sq2cDiff2 g0.q1.b g0.q1.d g0.q3.b g0.q3.d
  | 8 => sq2cDiff2 g0.q0.a g0.q0.b g0.q2.a g0.q2.b
  | 9 => sq2cDiff2 g0.q1.a g0.q1.b g0.q3.a g0.q3.b
  | 10 => sq2cDiff2 g0.q0.c g0.q0.d g0.q2.c g0.q2.d
  | 11 => sq2cDiff2 g0.q1.c g0.q1.d g0.q3.c g0.q3.d
  | 12 => sq2cDiff2 g0.q0.a g0.q0.c g0.q1.a g0.q1.c
  | 13 => sq2cDiff2 g0.q2.a g0.q2.c g0.q3.a g0.q3.c
  | 14 => sq2cDiff2 g0.q0.b g0.q0.d g0.q1.b g0.q1.d
  | 15 => sq2cDiff2 g0.q2.b g0.q2.d g0.q3.b g0.q3.d
  | 16 => sq2cDiff2 g0.q0.a g0.q0.b g0.q1.a g0.q1.b
  | 17 => sq2cDiff2 g0.q2.a g0.q2.b g0.q3.a g0.q3.b
  | 18 => sq2cDiff2 g0.q0.c g0.q0.d g0.q1.c g0.q1.d
  | 19 => sq2cDiff2 g0.q2.c g0.q2.d g0.q3.c g0.q3.d
  | 20 => sq2cSame2 false g0.q0.a g0.q0.b g0.q0.c g0.q0.d
  | 21 => sq2cSame2 false g0.q2.a g0.q2.b g0.q2.c g0.q2.d
  | 22 => sq2cSame2 false g0.q1.a g0.q1.b g0.q1.c g0.q1.d
  | 23 => sq2cSame2 false g0.q3.a g0.q3.b g0.q3.c g0.q3.d
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0

lemma k1_22_faceCharge_le (G : Fin 5 → Bits16) (hc1 : G 1 = constTrue16) (hc2 : G 2 = constTrue16) (hc3 : G 3 = constFalse16) (hc4 : G 4 = constFalse16) (F : Fin 40) :
    k1_22_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F ≤ 2 * faceSMin G F := by
  fin_cases F
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc1, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_neg_even ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_neg_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_neg_odd ..
  · simp only [k1_22_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_neg_even ..
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]
  · simp [k1_22_faceCharge5]

private def k1_22_fcP0 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq2cSame2 true g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sq2cSame2 true g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sq2cSame2 true g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sq2cSame2 true g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sq2cDiff2 g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sq2cDiff2 g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sq2cDiff2 g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sq2cDiff2 g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sq2cDiff2 g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sq2cDiff2 g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sq2cDiff2 g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sq2cDiff2 g.q1.c g.q1.d g.q3.c g.q3.d
  | 12 => sq2cDiff2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 13 => sq2cDiff2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 14 => sq2cDiff2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 15 => sq2cDiff2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 16 => sq2cDiff2 g.q0.a g.q0.b g.q1.a g.q1.b
  | 17 => sq2cDiff2 g.q2.a g.q2.b g.q3.a g.q3.b
  | 18 => sq2cDiff2 g.q0.c g.q0.d g.q1.c g.q1.d
  | 19 => sq2cDiff2 g.q2.c g.q2.d g.q3.c g.q3.d
  | 20 => sq2cSame2 false g.q0.a g.q0.b g.q0.c g.q0.d
  | 21 => sq2cSame2 false g.q2.a g.q2.b g.q2.c g.q2.d
  | 22 => sq2cSame2 false g.q1.a g.q1.b g.q1.c g.q1.d
  | 23 => sq2cSame2 false g.q3.a g.q3.b g.q3.c g.q3.d
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0
set_option maxHeartbeats 600000 in
private lemma k1_22_faceCharge5_split (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) :
    k1_22_faceCharge5 g0 g1 g2 g3 g4 F = k1_22_fcP0 g0 F := by
  fin_cases F <;> simp only [k1_22_faceCharge5, k1_22_fcP0, Nat.add_zero, Nat.zero_add]

private lemma k1_22_sum_fcP0 (g : Bits16) :
    (∑ F : Fin 40, k1_22_fcP0 g F) = k1_22_W g := by
  rw [sum_fin40]
  unfold k1_22_fcP0 k1_22_W k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
lemma k1_22_sum_faceCharge (G : Fin 5 → Bits16) :
    (∑ F : Fin 40, k1_22_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) = k1_22_W (G 0) := by
  simp only [k1_22_faceCharge5_split, k1_22_sum_fcP0]

lemma k1_22_W_sum_le (G : Fin 5 → Bits16) (hc1 : G 1 = constTrue16) (hc2 : G 2 = constTrue16) (hc3 : G 3 = constFalse16) (hc4 : G 4 = constFalse16) :
    k1_22_W (G 0) ≤ 2 * totalSMin G := by
  rw [← k1_22_sum_faceCharge G]; unfold totalSMin; rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun F _ => k1_22_faceCharge_le G hc1 hc2 hc3 hc4 F)

def k1_22_cands : List (ℕ × Bits16) := [
  (40,⟨x1,x0,x0,x0⟩), (40,⟨x2,x0,x0,x0⟩), (40,⟨x4,x0,x0,x0⟩), (40,⟨x8,x0,x0,x0⟩), (40,⟨x0,x1,x0,x0⟩), (40,⟨x0,x2,x0,x0⟩), (40,⟨x0,x4,x0,x0⟩), (40,⟨x0,x8,x0,x0⟩),
  (40,⟨x0,x0,x1,x0⟩), (40,⟨x0,x0,x2,x0⟩), (40,⟨x0,x0,x4,x0⟩), (40,⟨x0,x0,x8,x0⟩), (40,⟨x0,x0,x0,x1⟩), (40,⟨x0,x0,x0,x2⟩), (40,⟨x0,x0,x0,x4⟩), (40,⟨xF,xF,xF,x7⟩),
  (40,⟨x0,x0,x0,x8⟩), (40,⟨xF,xF,xF,xB⟩), (40,⟨xF,xF,xF,xD⟩), (40,⟨xF,xF,xF,xE⟩), (40,⟨xF,xF,x7,xF⟩), (40,⟨xF,xF,xB,xF⟩), (40,⟨xF,xF,xD,xF⟩), (40,⟨xF,xF,xE,xF⟩),
  (40,⟨xF,x7,xF,xF⟩), (40,⟨xF,xB,xF,xF⟩), (40,⟨xF,xD,xF,xF⟩), (40,⟨xF,xE,xF,xF⟩), (40,⟨x7,xF,xF,xF⟩), (40,⟨xB,xF,xF,xF⟩), (40,⟨xD,xF,xF,xF⟩), (40,⟨xE,xF,xF,xF⟩),
  (56,⟨x3,x0,x0,x0⟩), (56,⟨x5,x0,x0,x0⟩), (56,⟨xA,x0,x0,x0⟩), (56,⟨xC,x0,x0,x0⟩), (56,⟨x0,x3,x0,x0⟩), (56,⟨x0,x5,x0,x0⟩), (56,⟨x0,xA,x0,x0⟩), (56,⟨x0,xC,x0,x0⟩),
  (56,⟨x0,x0,x3,x0⟩), (56,⟨x0,x0,x5,x0⟩), (56,⟨x0,x0,xA,x0⟩), (56,⟨x0,x0,xC,x0⟩), (56,⟨x0,x0,x0,x3⟩), (56,⟨x0,x0,x0,x5⟩), (56,⟨xF,xF,x7,x7⟩), (56,⟨xF,x7,xF,x7⟩),
  (56,⟨x0,x0,x0,xA⟩), (56,⟨xF,xF,xB,xB⟩), (56,⟨xF,xB,xF,xB⟩), (56,⟨x0,x0,x0,xC⟩), (56,⟨xF,xF,xD,xD⟩), (56,⟨xF,xD,xF,xD⟩), (56,⟨xF,xF,xE,xE⟩), (56,⟨xF,xE,xF,xE⟩),
  (56,⟨x7,xF,x7,xF⟩), (56,⟨xB,xF,xB,xF⟩), (56,⟨xD,xF,xD,xF⟩), (56,⟨xE,xF,xE,xF⟩), (56,⟨x7,x7,xF,xF⟩), (56,⟨xB,xB,xF,xF⟩), (56,⟨xD,xD,xF,xF⟩), (56,⟨xE,xE,xF,xF⟩)
]

def k1_22_trie : Trie16 := Trie16.ofList k1_22_cands
private lemma k1_22_bb_0 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x0 = true := by decide
private lemma k1_22_bb_1 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x1 = true := by decide
private lemma k1_22_bb_2 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x2 = true := by decide
private lemma k1_22_bb_3 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x3 = true := by decide
private lemma k1_22_bb_4 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x4 = true := by decide
private lemma k1_22_bb_5 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x5 = true := by decide
private lemma k1_22_bb_6 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x6 = true := by decide
private lemma k1_22_bb_7 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x7 = true := by decide
private lemma k1_22_bb_8 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x8 = true := by decide
private lemma k1_22_bb_9 : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie x9 = true := by decide
private lemma k1_22_bb_A : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie xA = true := by decide
private lemma k1_22_bb_B : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie xB = true := by decide
private lemma k1_22_bb_C : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie xC = true := by decide
private lemma k1_22_bb_D : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie xD = true := by decide
private lemma k1_22_bb_E : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie xE = true := by decide
private lemma k1_22_bb_F : bbCheckQ0 k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_trie xF = true := by decide
lemma k1_22_cands_complete (g : Bits16) (hnc : isConst16 g = false) (hle : k1_22_W g ≤ 60) :
    ∃ w, (w, g) ∈ k1_22_cands := by
  apply bbCheckQ0_sound k1_22_ws0 k1_22_ws1 k1_22_ws2 k1_22_ws3 60 k1_22_cands ?_ g hnc hle
  intro q0; rcases q0 with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact k1_22_bb_0
  · exact k1_22_bb_8
  · exact k1_22_bb_4
  · exact k1_22_bb_C
  · exact k1_22_bb_2
  · exact k1_22_bb_A
  · exact k1_22_bb_6
  · exact k1_22_bb_E
  · exact k1_22_bb_1
  · exact k1_22_bb_9
  · exact k1_22_bb_5
  · exact k1_22_bb_D
  · exact k1_22_bb_3
  · exact k1_22_bb_B
  · exact k1_22_bb_7
  · exact k1_22_bb_F
lemma k1_22_cands_sorted : isSortedCand k1_22_cands = true := by decide
lemma k1_22_cands_W_ok : k1_22_cands.all (fun p => p.1 == k1_22_W p.2) = true := by decide
lemma k1_22_cands_mem_W {w : ℕ} {g : Bits16} (h : (w, g) ∈ k1_22_cands) : w = k1_22_W g := by
  have := List.all_eq_true.mp k1_22_cands_W_ok (w, g) h; simpa [beq_iff_eq] using this

set_option maxHeartbeats 1000000 in
private lemma k1_22_cands_coupled_ok :
    k1_22_cands.all (fun p =>
      let s := totalSMin5 p.2 constTrue16 constTrue16 constFalse16 constFalse16
      let e := totalE5_5 p.2 constTrue16 constTrue16 constFalse16 constFalse16
      Nat.ble 31 (s + e) || Nat.ble 31 (s + e + maxCouplingBonus (mkG5 p.2 constTrue16 constTrue16 constFalse16 constFalse16))) = true := by
  decide
theorem case_k1_22_Q5 (G : Fin 5 → Bits16) (h0 : isConst16 (G 0) = false)
    (hc1 : G 1 = constTrue16) (hc2 : G 2 = constTrue16) (hc3 : G 3 = constFalse16) (hc4 : G 4 = constFalse16) :
    31 ≤ totalCoupledDefect G := by
  have hsum := k1_22_W_sum_le G hc1 hc2 hc3 hc4
  by_cases hbig : 61 ≤ k1_22_W (G 0)
  · unfold totalCoupledDefect; omega
  · rcases k1_22_cands_complete (G 0) h0 (by omega) with ⟨w, hmem⟩
    have hok := List.all_eq_true.mp k1_22_cands_coupled_ok (w, G 0) hmem
    rw [← mkG5_eta G, hc1, hc2, hc3, hc4]
    exact checkSingleK0 (G 0) constTrue16 constTrue16 constFalse16 constFalse16 hok

/-! ### 4. Case `k = 5` Wired Directly to `case_k5_defect_ge_31` -/

def facePatBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : ℕ :=
  (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
  8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
  64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) + 256 * (if b8 then 1 else 0) +
  512 * (if b9 then 1 else 0) + 1024 * (if b10 then 1 else 0) + 2048 * (if b11 then 1 else 0)

set_option maxHeartbeats 1000000 in
private lemma facePatBits_props_ok :
    allQ12 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =>
      let p := facePatBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
      Nat.ble p 4095 &&
      (sMinQ3 p == bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) &&
      (hFQ3 p == hFQ3Bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) &&
      (cUniv2Pat p == sqUniv2 b0 (!b1) (!b2) b3 + sqUniv2 b4 (!b5) (!b6) b7 + sqUniv2 b8 (!b9) (!b10) b11)) = true := by
  decide

lemma facePatBits_lt (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    facePatBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 < 4096 := by
  have h := allQ12_ok facePatBits_props_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega

def facePat (G : Fin 5 → Bits16) (F : Fin 40) : Fin 4096 :=
  let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := faceRawBits G F
  ⟨facePatBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11, facePatBits_lt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11⟩

lemma facePat_sMin_eq (G : Fin 5 → Bits16) (F : Fin 40) : sMinQ3 (facePat G F).val = faceSMin G F := by
  unfold facePat faceSMin
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, hrb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11, faceRawBits G F = (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := ⟨_,_,_,_,_,_,_,_,_,_,_,_, rfl⟩
  rw [hrb]; dsimp only; have h := allQ12_ok facePatBits_props_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2

lemma facePat_hF_eq (G : Fin 5 → Bits16) (F : Fin 40) : hFQ3 (facePat G F).val = faceHF G F := by
  unfold facePat faceHF
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, hrb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11, faceRawBits G F = (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := ⟨_,_,_,_,_,_,_,_,_,_,_,_, rfl⟩
  rw [hrb]; dsimp only; have h := allQ12_ok facePatBits_props_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

lemma facePat_cUniv2_eq (G : Fin 5 → Bits16) (F : Fin 40) :
    cUniv2Pat (facePat G F).val =
      let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := faceRawBits G F
      sqUniv2 b0 (!b1) (!b2) b3 + sqUniv2 b4 (!b5) (!b6) b7 + sqUniv2 b8 (!b9) (!b10) b11 := by
  unfold facePat
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, hrb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11, faceRawBits G F = (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := ⟨_,_,_,_,_,_,_,_,_,_,_,_, rfl⟩
  rw [hrb]; dsimp only; have h := allQ12_ok facePatBits_props_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2

private def cUniv2_fcP0 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sqUniv2 g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sqUniv2 g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sqUniv2 g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sqUniv2 g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sqUniv2 g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sqUniv2 g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sqUniv2 g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sqUniv2 g.q1.c g.q1.d g.q3.c g.q3.d
  | 12 => sqUniv2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 13 => sqUniv2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 14 => sqUniv2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 15 => sqUniv2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 16 => sqUniv2 g.q0.a g.q0.b g.q1.a g.q1.b
  | 17 => sqUniv2 g.q2.a g.q2.b g.q3.a g.q3.b
  | 18 => sqUniv2 g.q0.c g.q0.d g.q1.c g.q1.d
  | 19 => sqUniv2 g.q2.c g.q2.d g.q3.c g.q3.d
  | 20 => sqUniv2 g.q0.a g.q0.b g.q0.c g.q0.d
  | 21 => sqUniv2 g.q2.a g.q2.b g.q2.c g.q2.d
  | 22 => sqUniv2 g.q1.a g.q1.b g.q1.c g.q1.d
  | 23 => sqUniv2 g.q3.a g.q3.b g.q3.c g.q3.d
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0
private def cUniv2_fcP1 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sqUniv2 g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sqUniv2 g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sqUniv2 g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sqUniv2 g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sqUniv2 g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sqUniv2 g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sqUniv2 g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sqUniv2 g.q1.c g.q1.d g.q3.c g.q3.d
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => sqUniv2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sqUniv2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sqUniv2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sqUniv2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sqUniv2 g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sqUniv2 g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sqUniv2 g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sqUniv2 g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => sqUniv2 g.q0.a g.q0.b g.q0.c g.q0.d
  | 33 => sqUniv2 g.q2.a g.q2.b g.q2.c g.q2.d
  | 34 => sqUniv2 g.q1.a g.q1.b g.q1.c g.q1.d
  | 35 => sqUniv2 g.q3.a g.q3.b g.q3.c g.q3.d
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0
private def cUniv2_fcP2 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => sqUniv2 g.q0.a g.q0.c g.q2.a g.q2.c
  | 13 => sqUniv2 g.q1.a g.q1.c g.q3.a g.q3.c
  | 14 => sqUniv2 g.q0.b g.q0.d g.q2.b g.q2.d
  | 15 => sqUniv2 g.q1.b g.q1.d g.q3.b g.q3.d
  | 16 => sqUniv2 g.q0.a g.q0.b g.q2.a g.q2.b
  | 17 => sqUniv2 g.q1.a g.q1.b g.q3.a g.q3.b
  | 18 => sqUniv2 g.q0.c g.q0.d g.q2.c g.q2.d
  | 19 => sqUniv2 g.q1.c g.q1.d g.q3.c g.q3.d
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => sqUniv2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sqUniv2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sqUniv2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sqUniv2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sqUniv2 g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sqUniv2 g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sqUniv2 g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sqUniv2 g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => sqUniv2 g.q0.a g.q0.b g.q0.c g.q0.d
  | 37 => sqUniv2 g.q2.a g.q2.b g.q2.c g.q2.d
  | 38 => sqUniv2 g.q1.a g.q1.b g.q1.c g.q1.d
  | _ => sqUniv2 g.q3.a g.q3.b g.q3.c g.q3.d
private def cUniv2_fcP3 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 5 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 6 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 7 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => sqUniv2 g.q0.a g.q0.c g.q2.a g.q2.c
  | 13 => sqUniv2 g.q1.a g.q1.c g.q3.a g.q3.c
  | 14 => sqUniv2 g.q0.b g.q0.d g.q2.b g.q2.d
  | 15 => sqUniv2 g.q1.b g.q1.d g.q3.b g.q3.d
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => sqUniv2 g.q0.a g.q0.b g.q2.a g.q2.b
  | 21 => sqUniv2 g.q1.a g.q1.b g.q3.a g.q3.b
  | 22 => sqUniv2 g.q0.c g.q0.d g.q2.c g.q2.d
  | 23 => sqUniv2 g.q1.c g.q1.d g.q3.c g.q3.d
  | 24 => sqUniv2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sqUniv2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sqUniv2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sqUniv2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => sqUniv2 g.q0.a g.q0.b g.q1.a g.q1.b
  | 33 => sqUniv2 g.q2.a g.q2.b g.q3.a g.q3.b
  | 34 => sqUniv2 g.q0.c g.q0.d g.q1.c g.q1.d
  | 35 => sqUniv2 g.q2.c g.q2.d g.q3.c g.q3.d
  | 36 => sqUniv2 g.q0.a g.q0.b g.q0.c g.q0.d
  | 37 => sqUniv2 g.q2.a g.q2.b g.q2.c g.q2.d
  | 38 => sqUniv2 g.q1.a g.q1.b g.q1.c g.q1.d
  | _ => sqUniv2 g.q3.a g.q3.b g.q3.c g.q3.d
private def cUniv2_fcP4 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 9 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 10 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 11 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => sqUniv2 g.q0.a g.q0.c g.q2.a g.q2.c
  | 17 => sqUniv2 g.q1.a g.q1.c g.q3.a g.q3.c
  | 18 => sqUniv2 g.q0.b g.q0.d g.q2.b g.q2.d
  | 19 => sqUniv2 g.q1.b g.q1.d g.q3.b g.q3.d
  | 20 => sqUniv2 g.q0.a g.q0.b g.q2.a g.q2.b
  | 21 => sqUniv2 g.q1.a g.q1.b g.q3.a g.q3.b
  | 22 => sqUniv2 g.q0.c g.q0.d g.q2.c g.q2.d
  | 23 => sqUniv2 g.q1.c g.q1.d g.q3.c g.q3.d
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => sqUniv2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 29 => sqUniv2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 30 => sqUniv2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 31 => sqUniv2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 32 => sqUniv2 g.q0.a g.q0.b g.q1.a g.q1.b
  | 33 => sqUniv2 g.q2.a g.q2.b g.q3.a g.q3.b
  | 34 => sqUniv2 g.q0.c g.q0.d g.q1.c g.q1.d
  | 35 => sqUniv2 g.q2.c g.q2.d g.q3.c g.q3.d
  | 36 => sqUniv2 g.q0.a g.q0.b g.q0.c g.q0.d
  | 37 => sqUniv2 g.q2.a g.q2.b g.q2.c g.q2.d
  | 38 => sqUniv2 g.q1.a g.q1.b g.q1.c g.q1.d
  | _ => sqUniv2 g.q3.a g.q3.b g.q3.c g.q3.d

set_option maxHeartbeats 800000 in
private lemma cUniv2_face_split (G : Fin 5 → Bits16) (F : Fin 40) :
    cUniv2Pat (facePat G F).val =
      cUniv2_fcP0 (G 0) F + cUniv2_fcP1 (G 1) F + cUniv2_fcP2 (G 2) F + cUniv2_fcP3 (G 3) F + cUniv2_fcP4 (G 4) F := by
  rw [facePat_cUniv2_eq]
  fin_cases F <;> (
    simp only [faceRawBits, cUniv2_fcP0, cUniv2_fcP1, cUniv2_fcP2, cUniv2_fcP3, cUniv2_fcP4,
      Bits16.toRaw, N4.xorPar, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.not_not, sqUniv2_not, Nat.add_zero, Nat.zero_add]
  )

private lemma cUniv2_sum_fcP0 (g : Bits16) :
    (∑ F : Fin 40, cUniv2_fcP0 g F) = W2_univ g.get := by
  rw [sum_fin40]
  unfold cUniv2_fcP0 W2_univ sumSq24
  dsimp only
  simp only [Bits16.get_0, Bits16.get_1, Bits16.get_2, Bits16.get_3,
    Bits16.get_4, Bits16.get_5, Bits16.get_6, Bits16.get_7,
    Bits16.get_8, Bits16.get_9, Bits16.get_10, Bits16.get_11,
    Bits16.get_12, Bits16.get_13, Bits16.get_14, Bits16.get_15,
    Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma cUniv2_sum_fcP1 (g : Bits16) :
    (∑ F : Fin 40, cUniv2_fcP1 g F) = W2_univ g.get := by
  rw [sum_fin40]
  unfold cUniv2_fcP1 W2_univ sumSq24
  dsimp only
  simp only [Bits16.get_0, Bits16.get_1, Bits16.get_2, Bits16.get_3,
    Bits16.get_4, Bits16.get_5, Bits16.get_6, Bits16.get_7,
    Bits16.get_8, Bits16.get_9, Bits16.get_10, Bits16.get_11,
    Bits16.get_12, Bits16.get_13, Bits16.get_14, Bits16.get_15,
    Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma cUniv2_sum_fcP2 (g : Bits16) :
    (∑ F : Fin 40, cUniv2_fcP2 g F) = W2_univ g.get := by
  rw [sum_fin40]
  unfold cUniv2_fcP2 W2_univ sumSq24
  dsimp only
  simp only [Bits16.get_0, Bits16.get_1, Bits16.get_2, Bits16.get_3,
    Bits16.get_4, Bits16.get_5, Bits16.get_6, Bits16.get_7,
    Bits16.get_8, Bits16.get_9, Bits16.get_10, Bits16.get_11,
    Bits16.get_12, Bits16.get_13, Bits16.get_14, Bits16.get_15,
    Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma cUniv2_sum_fcP3 (g : Bits16) :
    (∑ F : Fin 40, cUniv2_fcP3 g F) = W2_univ g.get := by
  rw [sum_fin40]
  unfold cUniv2_fcP3 W2_univ sumSq24
  dsimp only
  simp only [Bits16.get_0, Bits16.get_1, Bits16.get_2, Bits16.get_3,
    Bits16.get_4, Bits16.get_5, Bits16.get_6, Bits16.get_7,
    Bits16.get_8, Bits16.get_9, Bits16.get_10, Bits16.get_11,
    Bits16.get_12, Bits16.get_13, Bits16.get_14, Bits16.get_15,
    Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma cUniv2_sum_fcP4 (g : Bits16) :
    (∑ F : Fin 40, cUniv2_fcP4 g F) = W2_univ g.get := by
  rw [sum_fin40]
  unfold cUniv2_fcP4 W2_univ sumSq24
  dsimp only
  simp only [Bits16.get_0, Bits16.get_1, Bits16.get_2, Bits16.get_3,
    Bits16.get_4, Bits16.get_5, Bits16.get_6, Bits16.get_7,
    Bits16.get_8, Bits16.get_9, Bits16.get_10, Bits16.get_11,
    Bits16.get_12, Bits16.get_13, Bits16.get_14, Bits16.get_15,
    Nat.add_zero, Nat.zero_add]
  ac_rfl

lemma sum_cUniv2_eq_sum_W2_univ (G : Fin 5 → Bits16) :
    (∑ F : Fin 40, cUniv2Pat (facePat G F).val) = ∑ p : Fin 5, W2_univ (G p).get := by
  rw [sum_fin5]
  simp only [cUniv2_face_split, Finset.sum_add_distrib,
    cUniv2_sum_fcP0, cUniv2_sum_fcP1, cUniv2_sum_fcP2, cUniv2_sum_fcP3, cUniv2_sum_fcP4]
  rfl

theorem case_k5_Q5 (G : Fin 5 → Bits16) (hnc : ∀ p : Fin 5, isConst16 (G p) = false) :
    31 ≤ totalCoupledDefect G := by
  have h := case_k5_defect_ge_31 (fun p => (G p).get)
    (fun p => (isConst16_false_iff_pop (G p)).mp (hnc p))
    (facePat G) (faceSMin G) (fun F => by rw [facePat_sMin_eq])
    (sum_cUniv2_eq_sum_W2_univ G)
    (vertexDeg G) (vertexDeg_le_five G) (sum_vertexDeg_eq_80 G)
    (by simp only [facePat_hF_eq]; exact sum_faceHF_eq_sum_choose G)
  unfold totalCoupledDefect totalSMin totalE5; omega

/-! ### 5. Exact `B_5` Normalization and Unconditional `31 ≤ totalCoupledDefect G` -/

lemma isConst16_true_iff (g : Bits16) : isConst16 g = true ↔ g = constFalse16 ∨ g = constTrue16 := by
  unfold isConst16; simp [Bool.or_eq_true, beq_iff_eq]

lemma swapOpp01_constTrue : swapOpp01 constTrue16 = constTrue16 := rfl
lemma swapOpp01_constFalse : swapOpp01 constFalse16 = constFalse16 := rfl
lemma swapOpp12_constTrue : swapOpp12 constTrue16 = constTrue16 := rfl
lemma swapOpp12_constFalse : swapOpp12 constFalse16 = constFalse16 := rfl
lemma swapOpp23_constTrue : swapOpp23 constTrue16 = constTrue16 := rfl
lemma swapOpp23_constFalse : swapOpp23 constFalse16 = constFalse16 := rfl
lemma neg_constTrue : constTrue16.neg = constFalse16 := rfl
lemma neg_constFalse : constFalse16.neg = constTrue16 := rfl

private def ncSwap01 (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  if isConst16 (G 0) && !isConst16 (G 1) then b5Swap01 G else G
private def ncSwap12 (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  if isConst16 (G 1) && !isConst16 (G 2) then b5Swap12 G else G
private def ncSwap23 (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  if isConst16 (G 2) && !isConst16 (G 3) then b5Swap23 G else G
private def ncSwap34 (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  if isConst16 (G 3) && !isConst16 (G 4) then b5Swap34 G else G

private def ncVec (G : Fin 5 → Bits16) : Bool × Bool × Bool × Bool × Bool :=
  (isConst16 (G 0), isConst16 (G 1), isConst16 (G 2), isConst16 (G 3), isConst16 (G 4))

private def bSwap (a b : Bool) : Bool × Bool := if a && !b then (b, a) else (a, b)
private def bv01 : Bool × Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool × Bool
  | (a,b,c,d,e) => let (a',b') := bSwap a b; (a',b',c,d,e)
private def bv12 : Bool × Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool × Bool
  | (a,b,c,d,e) => let (b',c') := bSwap b c; (a,b',c',d,e)
private def bv23 : Bool × Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool × Bool
  | (a,b,c,d,e) => let (c',d') := bSwap c d; (a,b,c',d',e)
private def bv34 : Bool × Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool × Bool
  | (a,b,c,d,e) => let (d',e') := bSwap d e; (a,b,c,d',e')

private lemma totalCoupledDefect_ncSwap01 (G : Fin 5 → Bits16) : totalCoupledDefect (ncSwap01 G) = totalCoupledDefect G := by
  unfold ncSwap01; split_ifs
  · exact totalCoupledDefect_b5Swap01 G
  · rfl
private lemma ncVec_ncSwap01 (G : Fin 5 → Bits16) : ncVec (ncSwap01 G) = bv01 (ncVec G) := by
  by_cases h : (isConst16 (G 0) && !isConst16 (G 1)) = true
  · simp only [ncVec, ncSwap01, bv01, bSwap, h, ↓reduceIte, b5Swap01, isConst16_swapOpp01, isConst16_swapOpp12, isConst16_swapOpp23]
  · simp only [ncVec, ncSwap01, bv01, bSwap, h, Bool.false_eq_true, ↓reduceIte]
private lemma totalCoupledDefect_ncSwap12 (G : Fin 5 → Bits16) : totalCoupledDefect (ncSwap12 G) = totalCoupledDefect G := by
  unfold ncSwap12; split_ifs
  · exact totalCoupledDefect_b5Swap12 G
  · rfl
private lemma ncVec_ncSwap12 (G : Fin 5 → Bits16) : ncVec (ncSwap12 G) = bv12 (ncVec G) := by
  by_cases h : (isConst16 (G 1) && !isConst16 (G 2)) = true
  · simp only [ncVec, ncSwap12, bv12, bSwap, h, ↓reduceIte, b5Swap12, isConst16_swapOpp01, isConst16_swapOpp12, isConst16_swapOpp23]
  · simp only [ncVec, ncSwap12, bv12, bSwap, h, Bool.false_eq_true, ↓reduceIte]
private lemma totalCoupledDefect_ncSwap23 (G : Fin 5 → Bits16) : totalCoupledDefect (ncSwap23 G) = totalCoupledDefect G := by
  unfold ncSwap23; split_ifs
  · exact totalCoupledDefect_b5Swap23 G
  · rfl
private lemma ncVec_ncSwap23 (G : Fin 5 → Bits16) : ncVec (ncSwap23 G) = bv23 (ncVec G) := by
  by_cases h : (isConst16 (G 2) && !isConst16 (G 3)) = true
  · simp only [ncVec, ncSwap23, bv23, bSwap, h, ↓reduceIte, b5Swap23, isConst16_swapOpp01, isConst16_swapOpp12, isConst16_swapOpp23]
  · simp only [ncVec, ncSwap23, bv23, bSwap, h, Bool.false_eq_true, ↓reduceIte]
private lemma totalCoupledDefect_ncSwap34 (G : Fin 5 → Bits16) : totalCoupledDefect (ncSwap34 G) = totalCoupledDefect G := by
  unfold ncSwap34; split_ifs
  · exact totalCoupledDefect_b5Swap34 G
  · rfl
private lemma ncVec_ncSwap34 (G : Fin 5 → Bits16) : ncVec (ncSwap34 G) = bv34 (ncVec G) := by
  by_cases h : (isConst16 (G 3) && !isConst16 (G 4)) = true
  · simp only [ncVec, ncSwap34, bv34, bSwap, h, ↓reduceIte, b5Swap34, isConst16_swapOpp01, isConst16_swapOpp12, isConst16_swapOpp23]
  · simp only [ncVec, ncSwap34, bv34, bSwap, h, Bool.false_eq_true, ↓reduceIte]

private def ncSort (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  ncSwap01 (ncSwap12 (ncSwap01 (ncSwap23 (ncSwap12 (ncSwap01 (ncSwap34 (ncSwap23 (ncSwap12 (ncSwap01 G)))))))))
private def bvSort (v : Bool × Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool × Bool :=
  bv01 (bv12 (bv01 (bv23 (bv12 (bv01 (bv34 (bv23 (bv12 (bv01 v)))))))))
private lemma totalCoupledDefect_ncSort (G : Fin 5 → Bits16) : totalCoupledDefect (ncSort G) = totalCoupledDefect G := by
  unfold ncSort; simp only [totalCoupledDefect_ncSwap01, totalCoupledDefect_ncSwap12, totalCoupledDefect_ncSwap23, totalCoupledDefect_ncSwap34]
private lemma ncVec_ncSort (G : Fin 5 → Bits16) : ncVec (ncSort G) = bvSort (ncVec G) := by
  unfold ncSort bvSort; simp only [ncVec_ncSwap01, ncVec_ncSwap12, ncVec_ncSwap23, ncVec_ncSwap34]
private lemma bvSort_cases (v : Bool × Bool × Bool × Bool × Bool) :
    bvSort v = (true, true, true, true, true) ∨
    bvSort v = (false, true, true, true, true) ∨
    bvSort v = (false, false, true, true, true) ∨
    bvSort v = (false, false, false, true, true) ∨
    bvSort v = (false, false, false, false, true) ∨
    bvSort v = (false, false, false, false, false) := by
  rcases v with ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private lemma case_k2_unsorted (G : Fin 5 → Bits16)
    (h0 : isConst16 (G 0) = false) (h1 : isConst16 (G 1) = false)
    (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16 ∨ G 4 = constTrue16) :
    31 ≤ totalCoupledDefect G := by
  rcases hc4 with hc4 | hc4
  · by_cases hle : k2_12_W (G 0) ≤ k2_12_W (G 1)
    · exact case_k2_12_defect_ge_31 G h0 h1 hc2 hc3 hc4 hle
    · rw [← totalCoupledDefect_b5Swap01 G]
      exact case_k2_12_defect_ge_31 (b5Swap01 G) h1 h0 (by simp [b5Swap01, hc2, swapOpp01_constTrue])
        (by simp [b5Swap01, hc3, swapOpp01_constTrue]) (by simp [b5Swap01, hc4, swapOpp01_constFalse]) (by simp [b5Swap01]; omega)
  · by_cases hle : k2_03_W (G 0) ≤ k2_03_W (G 1)
    · exact case_k2_03_defect_ge_31 G h0 h1 hc2 hc3 hc4 hle
    · rw [← totalCoupledDefect_b5Swap01 G]
      exact case_k2_03_defect_ge_31 (b5Swap01 G) h1 h0 (by simp [b5Swap01, hc2, swapOpp01_constTrue])
        (by simp [b5Swap01, hc3, swapOpp01_constTrue]) (by simp [b5Swap01, hc4, swapOpp01_constTrue]) (by simp [b5Swap01]; omega)

private lemma sort3_W (W : Bits16 → ℕ) (hsw : ∀ g, W (swapOpp01 g) = W g)
    (G : Fin 5 → Bits16) (c3 c4 : Bits16)
    (hc3_01 : swapOpp01 c3 = c3) (hc3_12 : swapOpp12 c3 = c3)
    (hc4_01 : swapOpp01 c4 = c4) (hc4_12 : swapOpp12 c4 = c4)
    (h0 : isConst16 (G 0) = false) (h1 : isConst16 (G 1) = false) (h2 : isConst16 (G 2) = false)
    (hc3 : G 3 = c3) (hc4 : G 4 = c4) :
    ∃ G' : Fin 5 → Bits16, totalCoupledDefect G' = totalCoupledDefect G ∧
      isConst16 (G' 0) = false ∧ isConst16 (G' 1) = false ∧ isConst16 (G' 2) = false ∧
      G' 3 = c3 ∧ G' 4 = c4 ∧ W (G' 0) ≤ W (G' 1) ∧ W (G' 1) ≤ W (G' 2) := by
  let s01 (H : Fin 5 → Bits16) := if W (H 0) ≤ W (H 1) then H else b5Swap01 H
  let s12 (H : Fin 5 → Bits16) := if W (H 1) ≤ W (H 2) then H else b5Swap12 H
  have hs01 : ∀ H, isConst16 (H 0) = false → isConst16 (H 1) = false → isConst16 (H 2) = false → H 3 = c3 → H 4 = c4 →
      totalCoupledDefect (s01 H) = totalCoupledDefect H ∧
      isConst16 (s01 H 0) = false ∧ isConst16 (s01 H 1) = false ∧ isConst16 (s01 H 2) = false ∧
      s01 H 3 = c3 ∧ s01 H 4 = c4 ∧ W (s01 H 0) ≤ W (s01 H 1) ∧
      W (s01 H 0) = min (W (H 0)) (W (H 1)) ∧ W (s01 H 1) = max (W (H 0)) (W (H 1)) ∧ W (s01 H 2) = W (H 2) := by
    intro H a0 a1 a2 a3 a4; dsimp only [s01]; split_ifs with h
    · exact ⟨rfl, a0, a1, a2, a3, a4, h, (min_eq_left h).symm, (max_eq_right h).symm, rfl⟩
    · refine ⟨totalCoupledDefect_b5Swap01 H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (simp [b5Swap01, a0, a1, a2, a3, a4, isConst16_swapOpp01, hc3_01, hc4_01, hsw]; try omega)
  have hs12 : ∀ H, isConst16 (H 0) = false → isConst16 (H 1) = false → isConst16 (H 2) = false → H 3 = c3 → H 4 = c4 →
      totalCoupledDefect (s12 H) = totalCoupledDefect H ∧
      isConst16 (s12 H 0) = false ∧ isConst16 (s12 H 1) = false ∧ isConst16 (s12 H 2) = false ∧
      s12 H 3 = c3 ∧ s12 H 4 = c4 ∧ W (s12 H 1) ≤ W (s12 H 2) ∧
      W (s12 H 0) = W (H 0) ∧ W (s12 H 1) = min (W (H 1)) (W (H 2)) ∧ W (s12 H 2) = max (W (H 1)) (W (H 2)) := by
    intro H a0 a1 a2 a3 a4; dsimp only [s12]; split_ifs with h
    · exact ⟨rfl, a0, a1, a2, a3, a4, h, rfl, (min_eq_left h).symm, (max_eq_right h).symm⟩
    · refine ⟨totalCoupledDefect_b5Swap12 H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (simp [b5Swap12, a0, a1, a2, a3, a4, isConst16_swapOpp01, hc3_12, hc4_12, hsw]; try omega)
  have p1 := hs01 G h0 h1 h2 hc3 hc4
  have p2 := hs12 (s01 G) p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2.1
  have p3 := hs01 (s12 (s01 G)) p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2.1
  refine ⟨s01 (s12 (s01 G)), by omega, p3.2.1, p3.2.2.1, p3.2.2.2.1, p3.2.2.2.2.1, p3.2.2.2.2.2.1, p3.2.2.2.2.2.2.1, ?_⟩
  omega

private lemma sort4_W (G : Fin 5 → Bits16)
    (h0 : isConst16 (G 0) = false) (h1 : isConst16 (G 1) = false)
    (h2 : isConst16 (G 2) = false) (h3 : isConst16 (G 3) = false) (hc4 : G 4 = constTrue16) :
    ∃ G' : Fin 5 → Bits16, totalCoupledDefect G' = totalCoupledDefect G ∧
      isConst16 (G' 0) = false ∧ isConst16 (G' 1) = false ∧
      isConst16 (G' 2) = false ∧ isConst16 (G' 3) = false ∧ G' 4 = constTrue16 ∧
      k4_10_W (G' 0) ≤ k4_10_W (G' 1) ∧ k4_10_W (G' 1) ≤ k4_10_W (G' 2) ∧ k4_10_W (G' 2) ≤ k4_10_W (G' 3) := by
  let s01 (H : Fin 5 → Bits16) := if k4_10_W (H 0) ≤ k4_10_W (H 1) then H else b5Swap01 H
  let s12 (H : Fin 5 → Bits16) := if k4_10_W (H 1) ≤ k4_10_W (H 2) then H else b5Swap12 H
  let s23 (H : Fin 5 → Bits16) := if k4_10_W (H 2) ≤ k4_10_W (H 3) then H else b5Swap23 H
  have hs01 : ∀ H, isConst16 (H 0) = false → isConst16 (H 1) = false → isConst16 (H 2) = false → isConst16 (H 3) = false → H 4 = constTrue16 →
      totalCoupledDefect (s01 H) = totalCoupledDefect H ∧
      isConst16 (s01 H 0) = false ∧ isConst16 (s01 H 1) = false ∧ isConst16 (s01 H 2) = false ∧ isConst16 (s01 H 3) = false ∧ s01 H 4 = constTrue16 ∧
      k4_10_W (s01 H 0) = min (k4_10_W (H 0)) (k4_10_W (H 1)) ∧ k4_10_W (s01 H 1) = max (k4_10_W (H 0)) (k4_10_W (H 1)) ∧ k4_10_W (s01 H 2) = k4_10_W (H 2) ∧ k4_10_W (s01 H 3) = k4_10_W (H 3) := by
    intro H a0 a1 a2 a3 a4; dsimp only [s01]; split_ifs with h
    · exact ⟨rfl, a0, a1, a2, a3, a4, (min_eq_left h).symm, (max_eq_right h).symm, rfl, rfl⟩
    · refine ⟨totalCoupledDefect_b5Swap01 H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (simp [b5Swap01, a0, a1, a2, a3, a4, isConst16_swapOpp01, swapOpp01_constTrue, k4_10_W_swapOpp01]; try omega)
  have hs12 : ∀ H, isConst16 (H 0) = false → isConst16 (H 1) = false → isConst16 (H 2) = false → isConst16 (H 3) = false → H 4 = constTrue16 →
      totalCoupledDefect (s12 H) = totalCoupledDefect H ∧
      isConst16 (s12 H 0) = false ∧ isConst16 (s12 H 1) = false ∧ isConst16 (s12 H 2) = false ∧ isConst16 (s12 H 3) = false ∧ s12 H 4 = constTrue16 ∧
      k4_10_W (s12 H 0) = k4_10_W (H 0) ∧ k4_10_W (s12 H 1) = min (k4_10_W (H 1)) (k4_10_W (H 2)) ∧ k4_10_W (s12 H 2) = max (k4_10_W (H 1)) (k4_10_W (H 2)) ∧ k4_10_W (s12 H 3) = k4_10_W (H 3) := by
    intro H a0 a1 a2 a3 a4; dsimp only [s12]; split_ifs with h
    · exact ⟨rfl, a0, a1, a2, a3, a4, rfl, (min_eq_left h).symm, (max_eq_right h).symm, rfl⟩
    · refine ⟨totalCoupledDefect_b5Swap12 H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (simp [b5Swap12, a0, a1, a2, a3, a4, isConst16_swapOpp01, isConst16_swapOpp12, swapOpp12_constTrue, k4_10_W_swapOpp01, k4_10_W_swapOpp12]; try omega)
  have hs23 : ∀ H, isConst16 (H 0) = false → isConst16 (H 1) = false → isConst16 (H 2) = false → isConst16 (H 3) = false → H 4 = constTrue16 →
      totalCoupledDefect (s23 H) = totalCoupledDefect H ∧
      isConst16 (s23 H 0) = false ∧ isConst16 (s23 H 1) = false ∧ isConst16 (s23 H 2) = false ∧ isConst16 (s23 H 3) = false ∧ s23 H 4 = constTrue16 ∧
      k4_10_W (s23 H 0) = k4_10_W (H 0) ∧ k4_10_W (s23 H 1) = k4_10_W (H 1) ∧ k4_10_W (s23 H 2) = min (k4_10_W (H 2)) (k4_10_W (H 3)) ∧ k4_10_W (s23 H 3) = max (k4_10_W (H 2)) (k4_10_W (H 3)) := by
    intro H a0 a1 a2 a3 a4; dsimp only [s23]; split_ifs with h
    · exact ⟨rfl, a0, a1, a2, a3, a4, rfl, rfl, (min_eq_left h).symm, (max_eq_right h).symm⟩
    · refine ⟨totalCoupledDefect_b5Swap23 H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (simp [b5Swap23, a0, a1, a2, a3, a4, isConst16_swapOpp12, swapOpp23_constTrue, k4_10_W_swapOpp12]; try omega)
  have p1 := hs01 G h0 h1 h2 h3 hc4
  have p2 := hs12 _ p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2.1
  have p3 := hs23 _ p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2.1
  have p4 := hs01 _ p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1 p3.2.2.2.2.2.1
  have p5 := hs12 _ p4.2.1 p4.2.2.1 p4.2.2.2.1 p4.2.2.2.2.1 p4.2.2.2.2.2.1
  have p6 := hs01 _ p5.2.1 p5.2.2.1 p5.2.2.2.1 p5.2.2.2.2.1 p5.2.2.2.2.2.1
  refine ⟨_, by omega, p6.2.1, p6.2.2.1, p6.2.2.2.1, p6.2.2.2.2.1, p6.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

private def cSwap01 (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  if G 0 == constFalse16 && G 1 == constTrue16 then b5Swap01 G else G
private def cSwap12 (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  if G 1 == constFalse16 && G 2 == constTrue16 then b5Swap12 G else G
private def cSwap23 (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  if G 2 == constFalse16 && G 3 == constTrue16 then b5Swap23 G else G
private def cSwap34 (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  if G 3 == constFalse16 && G 4 == constTrue16 then b5Swap34 G else G

private lemma b5Flip0_const (g : Bits16) :
    ((flipBit0 constTrue16).neg = constFalse16) ∧ ((flipBit0 constFalse16).neg = constTrue16) ∧
    (isConst16 (flipBit0 g).neg = isConst16 g) := by
  refine ⟨rfl, rfl, ?_⟩; rw [isConst16_neg, isConst16_flipBit0]

set_option maxHeartbeats 1200000 in
/-- **Unconditional `Q_5` Coupled-Defect Theorem:**
    For EVERY 5-player parity-twisted sign table `G : Fin 5 → Bits16` (all `2^80` sign tables),
    `totalSMin G + totalE5 G + maxCouplingBonus G ≥ 31`. -/
theorem q5_coupled_defect_ge_31 (G : Fin 5 → Bits16) : 31 ≤ totalCoupledDefect G := by
  rw [← totalCoupledDefect_ncSort G]
  have hv := bvSort_cases (ncVec G)
  rw [← ncVec_ncSort G] at hv
  generalize ncSort G = H at hv ⊢
  unfold ncVec at hv
  simp only [Prod.mk.injEq] at hv
  rcases hv with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · -- Case k = 0: all 5 players constant (32 combinations, all reduce to 0+5, 1+4, or 2+3)
    have hconst : ∀ g : Bits16, isConst16 g = true → ∃ b : Bool, g = if b then constTrue16 else constFalse16 := by
      intro g h
      rcases (isConst16_true_iff g).mp h with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have h32 : ∀ a b c d e : Bool,
        31 ≤ totalCoupledDefect (mkG5 (if a then constTrue16 else constFalse16)
          (if b then constTrue16 else constFalse16) (if c then constTrue16 else constFalse16)
          (if d then constTrue16 else constFalse16) (if e then constTrue16 else constFalse16)) := by
      have hok : allQ5 (fun a b c d e =>
          let g0 := if a then constTrue16 else constFalse16
          let g1 := if b then constTrue16 else constFalse16
          let g2 := if c then constTrue16 else constFalse16
          let g3 := if d then constTrue16 else constFalse16
          let g4 := if e then constTrue16 else constFalse16
          let s := totalSMin5 g0 g1 g2 g3 g4
          let e5v := totalE5_5 g0 g1 g2 g3 g4
          Nat.ble 31 (s + e5v) || Nat.ble 31 (s + e5v + maxCouplingBonus (mkG5 g0 g1 g2 g3 g4))) = true := by decide
      intro a b c d e; exact checkSingleK0 _ _ _ _ _ (allQ5_ok hok a b c d e)
    rcases hconst (H 0) h0 with ⟨a, ha⟩; rcases hconst (H 1) h1 with ⟨b, hb⟩
    rcases hconst (H 2) h2 with ⟨c, hc⟩; rcases hconst (H 3) h3 with ⟨d, hd⟩
    rcases hconst (H 4) h4 with ⟨e, he⟩
    rw [← mkG5_eta H, ha, hb, hc, hd, he]
    exact h32 a b c d e
  · -- Case k = 1: 1 nonconstant (slot 0), 4 constant (slots 1..4)
    -- Helper to reduce any permutation of (T,T,T,T), (T,T,T,F), (T,T,F,F), (T,F,F,F), (F,F,F,F) in slots 1..4:
    have hswap12 : ∀ (X : Fin 5 → Bits16) (a b c d : Bits16),
        isConst16 (X 0) = false → X 1 = a → X 2 = b → X 3 = c → X 4 = d →
        (c = constTrue16 ∨ c = constFalse16) → (d = constTrue16 ∨ d = constFalse16) →
        totalCoupledDefect (b5Swap12 X) = totalCoupledDefect X ∧
        isConst16 (b5Swap12 X 0) = false ∧ b5Swap12 X 1 = b ∧ b5Swap12 X 2 = a ∧ b5Swap12 X 3 = c ∧ b5Swap12 X 4 = d := by
      intro X a b c d x0 x1 x2 x3 x4 hc hd
      refine ⟨totalCoupledDefect_b5Swap12 X, by simp [b5Swap12, isConst16_swapOpp01, x0], by simp [b5Swap12, x2], by simp [b5Swap12, x1], ?_, ?_⟩
      · rcases hc with rfl | rfl <;> simp [b5Swap12, x3, swapOpp12_constTrue, swapOpp12_constFalse]
      · rcases hd with rfl | rfl <;> simp [b5Swap12, x4, swapOpp12_constTrue, swapOpp12_constFalse]
    have hswap23 : ∀ (X : Fin 5 → Bits16) (a b c d : Bits16),
        isConst16 (X 0) = false → X 1 = a → X 2 = b → X 3 = c → X 4 = d →
        (a = constTrue16 ∨ a = constFalse16) → (d = constTrue16 ∨ d = constFalse16) →
        totalCoupledDefect (b5Swap23 X) = totalCoupledDefect X ∧
        isConst16 (b5Swap23 X 0) = false ∧ b5Swap23 X 1 = a ∧ b5Swap23 X 2 = c ∧ b5Swap23 X 3 = b ∧ b5Swap23 X 4 = d := by
      intro X a b c d x0 x1 x2 x3 x4 ha hd
      refine ⟨totalCoupledDefect_b5Swap23 X, by simp [b5Swap23, isConst16_swapOpp12, x0], ?_, by simp [b5Swap23, x3], by simp [b5Swap23, x2], ?_⟩
      · rcases ha with rfl | rfl <;> simp [b5Swap23, x1, swapOpp12_constTrue, swapOpp12_constFalse]
      · rcases hd with rfl | rfl <;> simp [b5Swap23, x4, swapOpp23_constTrue, swapOpp23_constFalse]
    have hswap34 : ∀ (X : Fin 5 → Bits16) (a b c d : Bits16),
        isConst16 (X 0) = false → X 1 = a → X 2 = b → X 3 = c → X 4 = d →
        (a = constTrue16 ∨ a = constFalse16) → (b = constTrue16 ∨ b = constFalse16) →
        totalCoupledDefect (b5Swap34 X) = totalCoupledDefect X ∧
        isConst16 (b5Swap34 X 0) = false ∧ b5Swap34 X 1 = a ∧ b5Swap34 X 2 = b ∧ b5Swap34 X 3 = d ∧ b5Swap34 X 4 = c := by
      intro X a b c d x0 x1 x2 x3 x4 ha hb
      refine ⟨totalCoupledDefect_b5Swap34 X, by simp [b5Swap34, isConst16_swapOpp23, x0], ?_, ?_, by simp [b5Swap34, x4], by simp [b5Swap34, x3]⟩
      · rcases ha with rfl | rfl <;> simp [b5Swap34, x1, swapOpp23_constTrue, swapOpp23_constFalse]
      · rcases hb with rfl | rfl <;> simp [b5Swap34, x2, swapOpp23_constTrue, swapOpp23_constFalse]
    have hflip : ∀ (X : Fin 5 → Bits16) (a b c d : Bool),
        isConst16 (X 0) = false →
        X 1 = (if a then constTrue16 else constFalse16) → X 2 = (if b then constTrue16 else constFalse16) →
        X 3 = (if c then constTrue16 else constFalse16) → X 4 = (if d then constTrue16 else constFalse16) →
        totalCoupledDefect (b5Flip0 X) = totalCoupledDefect X ∧
        isConst16 (b5Flip0 X 0) = false ∧
        b5Flip0 X 1 = (if !a then constTrue16 else constFalse16) ∧ b5Flip0 X 2 = (if !b then constTrue16 else constFalse16) ∧
        b5Flip0 X 3 = (if !c then constTrue16 else constFalse16) ∧ b5Flip0 X 4 = (if !d then constTrue16 else constFalse16) := by
      intro X a b c d x0 x1 x2 x3 x4
      refine ⟨totalCoupledDefect_b5Flip0 X, by simp [b5Flip0, isConst16_neg, x0], ?_, ?_, ?_, ?_⟩
      · cases a <;> simp [b5Flip0, x1, flipBit0_constTrue, flipBit0_constFalse, neg_constTrue, neg_constFalse]
      · cases b <;> simp [b5Flip0, x2, flipBit0_constTrue, flipBit0_constFalse, neg_constTrue, neg_constFalse]
      · cases c <;> simp [b5Flip0, x3, flipBit0_constTrue, flipBit0_constFalse, neg_constTrue, neg_constFalse]
      · cases d <;> simp [b5Flip0, x4, flipBit0_constTrue, flipBit0_constFalse, neg_constTrue, neg_constFalse]
    have hk1_all : ∀ (b1 b2 b3 b4 : Bool) (X : Fin 5 → Bits16),
        isConst16 (X 0) = false →
        X 1 = (if b1 then constTrue16 else constFalse16) → X 2 = (if b2 then constTrue16 else constFalse16) →
        X 3 = (if b3 then constTrue16 else constFalse16) → X 4 = (if b4 then constTrue16 else constFalse16) →
        31 ≤ totalCoupledDefect X := by
      intro b1 b2 b3 b4
      -- First handle any case with at least 2 trues by sorting trues to the front:
      have hbase : ∀ (a1 a2 a3 a4 : Bool) (X : Fin 5 → Bits16),
          isConst16 (X 0) = false →
          X 1 = (if a1 then constTrue16 else constFalse16) → X 2 = (if a2 then constTrue16 else constFalse16) →
          X 3 = (if a3 then constTrue16 else constFalse16) → X 4 = (if a4 then constTrue16 else constFalse16) →
          (if a1 then 1 else 0) + (if a2 then 1 else 0) + (if a3 then 1 else 0) + (if a4 then 1 else 0) ≥ 2 →
          31 ≤ totalCoupledDefect X := by
        intro a1 a2 a3 a4 X x0 x1 x2 x3 x4 hge2
        cases a1 <;> cases a2 <;> cases a3 <;> cases a4
        · simp at hge2
        · simp at hge2
        · simp at hge2
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          obtain ⟨heq0, y0_0, y1_0, y2_0, y3_0, y4_0⟩ := hswap23 X _ _ _ _ x0 x1 x2 x3 x4 (by right; rfl) (by left; rfl)
          rw [← heq0]
          obtain ⟨heq1, y0_1, y1_1, y2_1, y3_1, y4_1⟩ := hswap34 (b5Swap23 X) _ _ _ _ y0_0 y1_0 y2_0 y3_0 y4_0 (by right; rfl) (by left; rfl)
          rw [← heq1]
          obtain ⟨heq2, y0_2, y1_2, y2_2, y3_2, y4_2⟩ := hswap12 (b5Swap34 (b5Swap23 X)) _ _ _ _ y0_1 y1_1 y2_1 y3_1 y4_1 (by left; rfl) (by right; rfl)
          rw [← heq2]
          obtain ⟨heq3, y0_3, y1_3, y2_3, y3_3, y4_3⟩ := hswap23 (b5Swap12 (b5Swap34 (b5Swap23 X))) _ _ _ _ y0_2 y1_2 y2_2 y3_2 y4_2 (by left; rfl) (by right; rfl)
          rw [← heq3]
          exact case_k1_22_Q5 (b5Swap23 (b5Swap12 (b5Swap34 (b5Swap23 X)))) y0_3 y1_3 y2_3 y3_3 y4_3
        · simp at hge2
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          obtain ⟨heq0, y0_0, y1_0, y2_0, y3_0, y4_0⟩ := hswap34 X _ _ _ _ x0 x1 x2 x3 x4 (by right; rfl) (by left; rfl)
          rw [← heq0]
          obtain ⟨heq1, y0_1, y1_1, y2_1, y3_1, y4_1⟩ := hswap12 (b5Swap34 X) _ _ _ _ y0_0 y1_0 y2_0 y3_0 y4_0 (by left; rfl) (by right; rfl)
          rw [← heq1]
          obtain ⟨heq2, y0_2, y1_2, y2_2, y3_2, y4_2⟩ := hswap23 (b5Swap12 (b5Swap34 X)) _ _ _ _ y0_1 y1_1 y2_1 y3_1 y4_1 (by left; rfl) (by right; rfl)
          rw [← heq2]
          exact case_k1_22_Q5 (b5Swap23 (b5Swap12 (b5Swap34 X))) y0_2 y1_2 y2_2 y3_2 y4_2
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          obtain ⟨heq0, y0_0, y1_0, y2_0, y3_0, y4_0⟩ := hswap12 X _ _ _ _ x0 x1 x2 x3 x4 (by left; rfl) (by right; rfl)
          rw [← heq0]
          obtain ⟨heq1, y0_1, y1_1, y2_1, y3_1, y4_1⟩ := hswap23 (b5Swap12 X) _ _ _ _ y0_0 y1_0 y2_0 y3_0 y4_0 (by left; rfl) (by right; rfl)
          rw [← heq1]
          exact case_k1_22_Q5 (b5Swap23 (b5Swap12 X)) y0_1 y1_1 y2_1 y3_1 y4_1
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          obtain ⟨heq0, y0_0, y1_0, y2_0, y3_0, y4_0⟩ := hswap12 X _ _ _ _ x0 x1 x2 x3 x4 (by left; rfl) (by left; rfl)
          rw [← heq0]
          obtain ⟨heq1, y0_1, y1_1, y2_1, y3_1, y4_1⟩ := hswap23 (b5Swap12 X) _ _ _ _ y0_0 y1_0 y2_0 y3_0 y4_0 (by left; rfl) (by left; rfl)
          rw [← heq1]
          obtain ⟨heq2, y0_2, y1_2, y2_2, y3_2, y4_2⟩ := hswap34 (b5Swap23 (b5Swap12 X)) _ _ _ _ y0_1 y1_1 y2_1 y3_1 y4_1 (by left; rfl) (by left; rfl)
          rw [← heq2]
          exact case_k1_13_Q5 (b5Swap34 (b5Swap23 (b5Swap12 X))) y0_2 y1_2 y2_2 y3_2 y4_2
        · simp at hge2
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          obtain ⟨heq0, y0_0, y1_0, y2_0, y3_0, y4_0⟩ := hswap34 X _ _ _ _ x0 x1 x2 x3 x4 (by left; rfl) (by right; rfl)
          rw [← heq0]
          obtain ⟨heq1, y0_1, y1_1, y2_1, y3_1, y4_1⟩ := hswap23 (b5Swap34 X) _ _ _ _ y0_0 y1_0 y2_0 y3_0 y4_0 (by left; rfl) (by right; rfl)
          rw [← heq1]
          exact case_k1_22_Q5 (b5Swap23 (b5Swap34 X)) y0_1 y1_1 y2_1 y3_1 y4_1
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          obtain ⟨heq0, y0_0, y1_0, y2_0, y3_0, y4_0⟩ := hswap23 X _ _ _ _ x0 x1 x2 x3 x4 (by left; rfl) (by right; rfl)
          rw [← heq0]
          exact case_k1_22_Q5 (b5Swap23 X) y0_0 y1_0 y2_0 y3_0 y4_0
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          obtain ⟨heq0, y0_0, y1_0, y2_0, y3_0, y4_0⟩ := hswap23 X _ _ _ _ x0 x1 x2 x3 x4 (by left; rfl) (by left; rfl)
          rw [← heq0]
          obtain ⟨heq1, y0_1, y1_1, y2_1, y3_1, y4_1⟩ := hswap34 (b5Swap23 X) _ _ _ _ y0_0 y1_0 y2_0 y3_0 y4_0 (by left; rfl) (by left; rfl)
          rw [← heq1]
          exact case_k1_13_Q5 (b5Swap34 (b5Swap23 X)) y0_1 y1_1 y2_1 y3_1 y4_1
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          exact case_k1_22_Q5 X x0 x1 x2 x3 x4
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          obtain ⟨heq0, y0_0, y1_0, y2_0, y3_0, y4_0⟩ := hswap34 X _ _ _ _ x0 x1 x2 x3 x4 (by left; rfl) (by left; rfl)
          rw [← heq0]
          exact case_k1_13_Q5 (b5Swap34 X) y0_0 y1_0 y2_0 y3_0 y4_0
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          exact case_k1_13_Q5 X x0 x1 x2 x3 x4
        · simp only [Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4
          exact case_k1_04_Q5 X x1 x2 x3 x4
      intro X x0 x1 x2 x3 x4
      by_cases hc : (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) ≥ 2
      · exact hbase b1 b2 b3 b4 X x0 x1 x2 x3 x4 hc
      · obtain ⟨heq, y0, y1, y2, y3, y4⟩ := hflip X b1 b2 b3 b4 x0 x1 x2 x3 x4
        rw [← heq]
        exact hbase (!b1) (!b2) (!b3) (!b4) (b5Flip0 X) y0 y1 y2 y3 y4 (by revert hc; cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide)
    have hconst : ∀ g : Bits16, isConst16 g = true → ∃ b : Bool, g = if b then constTrue16 else constFalse16 := by
      intro g h
      rcases (isConst16_true_iff g).mp h with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    rcases hconst (H 1) h1 with ⟨b1, hb1⟩; rcases hconst (H 2) h2 with ⟨b2, hb2⟩
    rcases hconst (H 3) h3 with ⟨b3, hb3⟩; rcases hconst (H 4) h4 with ⟨b4, hb4⟩
    exact hk1_all b1 b2 b3 b4 H h0 hb1 hb2 hb3 hb4
  · -- Case k = 2: 2 nonconstant (slots 0, 1), 3 constant (slots 2, 3, 4)
    rw [isConst16_true_iff] at h2 h3 h4
    have hk2_base : ∀ (X : Fin 5 → Bits16), isConst16 (X 0) = false → isConst16 (X 1) = false →
        ((X 2 = constTrue16 ∧ X 3 = constTrue16 ∧ (X 4 = constFalse16 ∨ X 4 = constTrue16)) ∨
         (X 2 = constTrue16 ∧ X 3 = constFalse16 ∧ X 4 = constTrue16) ∨
         (X 2 = constFalse16 ∧ X 3 = constTrue16 ∧ X 4 = constTrue16)) → 31 ≤ totalCoupledDefect X := by
      intro X x0 x1 hpat
      rcases hpat with ⟨c2, c3, c4⟩ | ⟨c2, c3, c4⟩ | ⟨c2, c3, c4⟩
      · exact case_k2_unsorted X x0 x1 c2 c3 c4
      · rw [← totalCoupledDefect_b5Swap34 X]
        exact case_k2_unsorted (b5Swap34 X) (by simp [b5Swap34, isConst16_swapOpp23, x0]) (by simp [b5Swap34, isConst16_swapOpp23, x1])
          (by simp [b5Swap34, c2, swapOpp23_constTrue]) (by simp [b5Swap34, c4]) (Or.inl (by simp [b5Swap34, c3]))
      · rw [← totalCoupledDefect_b5Swap23 X, ← totalCoupledDefect_b5Swap34 (b5Swap23 X)]
        exact case_k2_unsorted (b5Swap34 (b5Swap23 X))
          (by simp [b5Swap34, b5Swap23, isConst16_swapOpp23, isConst16_swapOpp12, x0])
          (by simp [b5Swap34, b5Swap23, isConst16_swapOpp23, isConst16_swapOpp12, x1])
          (by simp [b5Swap34, b5Swap23, c3, swapOpp23_constTrue])
          (by simp [b5Swap34, b5Swap23, c4, swapOpp23_constTrue])
          (Or.inl (by simp [b5Swap34, b5Swap23, c2]))
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    · rw [← totalCoupledDefect_b5Flip0 H]
      exact hk2_base (b5Flip0 H) (by simp [b5Flip0, isConst16_neg, h0]) (by simp [b5Flip0, b5Flip0_const, h1]) (Or.inl ⟨by simp [b5Flip0, h2, flipBit0_constFalse, neg_constFalse], by simp [b5Flip0, h3, flipBit0_constFalse, neg_constFalse], Or.inr (by simp [b5Flip0, h4, flipBit0_constFalse, neg_constFalse])⟩)
    · rw [← totalCoupledDefect_b5Flip0 H]
      exact hk2_base (b5Flip0 H) (by simp [b5Flip0, isConst16_neg, h0]) (by simp [b5Flip0, b5Flip0_const, h1]) (Or.inl ⟨by simp [b5Flip0, h2, flipBit0_constFalse, neg_constFalse], by simp [b5Flip0, h3, flipBit0_constFalse, neg_constFalse], Or.inl (by simp [b5Flip0, h4, flipBit0_constTrue, neg_constTrue])⟩)
    · rw [← totalCoupledDefect_b5Flip0 H]
      exact hk2_base (b5Flip0 H) (by simp [b5Flip0, isConst16_neg, h0]) (by simp [b5Flip0, b5Flip0_const, h1]) (Or.inr (Or.inl ⟨by simp [b5Flip0, h2, flipBit0_constFalse, neg_constFalse], by simp [b5Flip0, h3, flipBit0_constTrue, neg_constTrue], by simp [b5Flip0, h4, flipBit0_constFalse, neg_constFalse]⟩))
    · exact hk2_base H h0 h1 (Or.inr (Or.inr ⟨h2, h3, h4⟩))
    · rw [← totalCoupledDefect_b5Flip0 H]
      exact hk2_base (b5Flip0 H) (by simp [b5Flip0, isConst16_neg, h0]) (by simp [b5Flip0, b5Flip0_const, h1]) (Or.inr (Or.inr ⟨by simp [b5Flip0, h2, flipBit0_constTrue, neg_constTrue], by simp [b5Flip0, h3, flipBit0_constFalse, neg_constFalse], by simp [b5Flip0, h4, flipBit0_constFalse, neg_constFalse]⟩))
    · exact hk2_base H h0 h1 (Or.inr (Or.inl ⟨h2, h3, h4⟩))
    · exact hk2_base H h0 h1 (Or.inl ⟨h2, h3, Or.inl h4⟩)
    · exact hk2_base H h0 h1 (Or.inl ⟨h2, h3, Or.inr h4⟩)
  · -- Case k = 3: 3 nonconstant (slots 0, 1, 2), 2 constant (slots 3, 4)
    rw [isConst16_true_iff] at h3 h4
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    · rw [← totalCoupledDefect_b5Flip0 H]
      obtain ⟨H', heq, a0, a1, a2, a3, a4, w01, w12⟩ := sort3_W k3_20_W k3_20_W_swapOpp01 (b5Flip0 H) constTrue16 constTrue16 rfl rfl rfl rfl
        (by simp [b5Flip0, isConst16_neg, h0]) (by simp [b5Flip0, b5Flip0_const, h1]) (by simp [b5Flip0, b5Flip0_const, h2])
        (by simp [b5Flip0, h3, flipBit0_constFalse, neg_constFalse]) (by simp [b5Flip0, h4, flipBit0_constFalse, neg_constFalse])
      rw [← heq]; exact case_k3_20_defect_ge_31 H' a0 a1 a2 a3 a4 w01 w12
    · rw [← totalCoupledDefect_b5Swap34 H]
      obtain ⟨H', heq, a0, a1, a2, a3, a4, w01, w12⟩ := sort3_W k3_11_W k3_11_W_swapOpp01 (b5Swap34 H) constTrue16 constFalse16 rfl rfl rfl rfl
        (by simp [b5Swap34, isConst16_swapOpp23, h0]) (by simp [b5Swap34, isConst16_swapOpp23, h1]) (by simp [b5Swap34, isConst16_swapOpp23, h2])
        (by simp [b5Swap34, h4]) (by simp [b5Swap34, h3])
      rw [← heq]; exact case_k3_11_defect_ge_31 H' a0 a1 a2 a3 a4 w01 w12
    · obtain ⟨H', heq, a0, a1, a2, a3, a4, w01, w12⟩ := sort3_W k3_11_W k3_11_W_swapOpp01 H constTrue16 constFalse16 rfl rfl rfl rfl h0 h1 h2 h3 h4
      rw [← heq]; exact case_k3_11_defect_ge_31 H' a0 a1 a2 a3 a4 w01 w12
    · obtain ⟨H', heq, a0, a1, a2, a3, a4, w01, w12⟩ := sort3_W k3_20_W k3_20_W_swapOpp01 H constTrue16 constTrue16 rfl rfl rfl rfl h0 h1 h2 h3 h4
      rw [← heq]; exact case_k3_20_defect_ge_31 H' a0 a1 a2 a3 a4 w01 w12
  · -- Case k = 4: 4 nonconstant (slots 0..3), 1 constant (slot 4)
    rw [isConst16_true_iff] at h4
    rcases h4 with h4 | h4
    · rw [← totalCoupledDefect_b5Flip0 H]
      obtain ⟨H', heq, a0, a1, a2, a3, a4, w01, w12, w23⟩ := sort4_W (b5Flip0 H)
        (by simp [b5Flip0, isConst16_neg, h0]) (by simp [b5Flip0, b5Flip0_const, h1])
        (by simp [b5Flip0, b5Flip0_const, h2]) (by simp [b5Flip0, b5Flip0_const, h3])
        (by simp [b5Flip0, h4, flipBit0_constFalse, neg_constFalse])
      rw [← heq]; exact case_k4_10_defect_ge_31 H' a0 a1 a2 a3 a4 w01 w12 w23
    · obtain ⟨H', heq, a0, a1, a2, a3, a4, w01, w12, w23⟩ := sort4_W H h0 h1 h2 h3 h4
      rw [← heq]; exact case_k4_10_defect_ge_31 H' a0 a1 a2 a3 a4 w01 w12 w23
  · -- Case k = 5: all 5 players nonconstant
    exact case_k5_Q5 H (fun p => by fin_cases p <;> assumption)

/-! ### 6. Master Game-Theoretic Bounds (`L_5 ≤ 138`, `μ_5 ≤ 271`, and All-`m` Lifting) -/

/-- Number of pure Nash equilibria (vertices of `Q_5` with best-response degree `5`). -/
def pureCount (G : Fin 5 → Bits16) : ℕ :=
  ∑ v : Fin 32, if vertexDeg G v = 5 then 1 else 0

/-- **Unified `Q_5` Defect & Low-Support Master Theorem:**
    For ANY 5-player binary sign table `G` and ANY valid game realization `ValidQ5Game G has2M n3F sF`,
    the total 5-cube defect is at least `36` and the low-support count `L_5 = n_0 + n_2 + n_3 ≤ 138`. -/
theorem q5_valid_defect_ge_36 (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (n3F sF : Fin 40 → ℕ)
    (hvalid : ValidQ5Game G has2M n3F sF) :
    36 ≤ (∑ F : Fin 40, sF F) + totalE5 G ∧
    pureCount G + totalN2 has2M + (∑ F : Fin 40, n3F F) ≤ 138 := by
  have h31 := q5_coupled_defect_ge_31 G
  have hcp := maxCouplingBonus_le_sum_slack G has2M n3F sF hvalid
  have hdef31 : 31 ≤ (∑ F : Fin 40, sF F) + totalE5 G := by unfold totalCoupledDefect at h31; omega
  have hid := q5_defect_identity (vertexDeg G) (vertexDeg_le_five G) (sum_vertexDeg_eq_80 G)
    (faceHF G) (faceN2 has2M) n3F sF
    (pureCount G) (totalN2 has2M) (∑ F : Fin 40, n3F F)
    (by unfold pureCount; rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> rfl)
    (by exact_mod_cast sum_faceHF_eq_sum_choose G)
    (sum_faceN2_eq_three_n2 has2M)
    (by push_cast; rfl)
    (fun F => by exact_mod_cast hvalid.slack_eq F)
  have hsum_s : ((∑ F : Fin 40, sF F : ℕ) : ℤ) = ∑ F : Fin 40, (sF F : ℤ) := by push_cast; rfl
  have hsum_e : ((totalE5 G : ℕ) : ℤ) = ∑ v : Fin 32, (e5 (vertexDeg G v) : ℤ) := by unfold totalE5; push_cast; rfl
  have h31z : (31 : ℤ) ≤ (∑ F : Fin 40, (sF F : ℤ)) + (∑ v : Fin 32, (e5 (vertexDeg G v) : ℤ)) := by
    rw [← hsum_s, ← hsum_e]; exact_mod_cast hdef31
  omega

/-- **Complete End-to-End Master Theorem `μ_5 ≤ 271`:**
    Directly from any 5-player sign table `G` and `ValidQ5Game G has2M n3F sF` plus the Bézout
    bounds `n_4 ≤ 90`, `n_5 ≤ 44` and parity of nondegenerate Nash equilibria, proves `N ≤ 271`. -/
theorem mu5_le_271_master (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (n3F sF : Fin 40 → ℕ)
    (n4 n5 : ℕ) (hvalid : ValidQ5Game G has2M n3F sF)
    (hn4 : n4 ≤ 90) (hn5 : n5 ≤ 44)
    (hodd : (pureCount G + totalN2 has2M + (∑ F : Fin 40, n3F F) + n4 + n5) % 2 = 1) :
    36 ≤ (∑ F : Fin 40, sF F) + totalE5 G ∧
    pureCount G + totalN2 has2M + (∑ F : Fin 40, n3F F) ≤ 138 ∧
    pureCount G + totalN2 has2M + (∑ F : Fin 40, n3F F) + n4 + n5 ≤ 271 := by
  have ⟨h36, h138⟩ := q5_valid_defect_ge_36 G has2M n3F sF hvalid
  exact ⟨h36, h138, by omega⟩

/-- **Complete End-to-End All-`m` Vandermonde Lifting from `ValidQ5Game` on Every 5-Face of `Q_m`:**
    Given any `m ≥ 5` and a family of `C(m, 5) * 2^(m - 5)` 5-faces each realizing a `ValidQ5Game`,
    automatically invokes `q5_valid_defect_ge_36` on every 5-face and chains directly into
    `VandermondeLift.vandermonde_defect_lift` without assuming `36 ≤ D_F` as a hypothesis. -/
theorem vandermonde_lift_from_valid_q5 {V F5 : Type*} [Fintype V] [Fintype F5] (m : ℕ) (hm : 5 ≤ m)
    (d : V → ℕ) (hd_le : ∀ v, d v ≤ m)
    (hcardV : Fintype.card V = 2 ^ m)
    (hcardF5 : Fintype.card F5 = 2 ^ (m - 5) * Nat.choose m 5)
    (hsum_d : (∑ v : V, (d v : ℤ)) = (m : ℤ) * (2 ^ (m - 1) : ℤ))
    (G5 : F5 → Fin 5 → Bits16) (has2M5 : F5 → Fin 80 → Bool) (n3F5 sF5 : F5 → Fin 40 → ℕ)
    (hvalid5 : ∀ Q : F5, ValidQ5Game (G5 Q) (has2M5 Q) (n3F5 Q) (sF5 Q))
    (sum_s_m : ℤ)
    (hdouble : (Nat.choose (m - 3) 2 : ℤ) * sum_s_m + (∑ v : V, E5 m (d v)) =
      ∑ Q : F5, (((∑ F : Fin 40, sF5 Q F) + totalE5 (G5 Q) : ℕ) : ℤ)) :
    let k := m / 2
    let sum_e_m : ℤ := ∑ v : V, em m (d v)
    2 * (Nat.choose (m - 3) 2 : ℤ) * (sum_s_m + sum_e_m) ≥
      (2 ^ (m - 5) : ℤ) * (104 * (Nat.choose m 5 : ℤ) -
        64 * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 3 : ℤ) -
        32 * ((m : ℤ) - 2 * (k : ℤ)) * (Nat.choose (m - 3) 2 : ℤ) * (Nat.choose k 2 : ℤ)) := by
  have h5face : (Nat.choose (m - 3) 2 : ℤ) * sum_s_m + (∑ v : V, E5 m (d v)) ≥
      36 * (2 ^ (m - 5) : ℤ) * (Nat.choose m 5 : ℤ) := by
    rw [hdouble]
    have hge : ∑ _Q : F5, (36 : ℤ) ≤ ∑ Q : F5, (((∑ F : Fin 40, sF5 Q F) + totalE5 (G5 Q) : ℕ) : ℤ) := by
      apply Finset.sum_le_sum; intro Q _
      exact_mod_cast (q5_valid_defect_ge_36 (G5 Q) (has2M5 Q) (n3F5 Q) (sF5 Q) (hvalid5 Q)).1
    simp only [Finset.sum_const, Finset.card_univ, hcardF5, nsmul_eq_mul] at hge
    push_cast at hge ⊢
    linarith
  exact vandermonde_defect_lift m hm d hd_le hcardV hsum_d sum_s_m h5face

end NashM5
