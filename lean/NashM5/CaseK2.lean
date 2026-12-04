import NashM5.Q5Model

/-!
# Case `k = 2` (Subcases `1+2` and `0+3`) in Pure Lean 4

Proves `31 ≤ totalCoupledDefect G` for every 5-player sign table `G` with exactly
two nonconstant players (slots `0, 1`) and three constant players (slots `2, 3, 4`).
Pure kernel verification only.
-/

namespace NashM5
set_option maxRecDepth 16000

def checkPairK2 (c2 c3 c4 g0 g1 : Bits16) : Bool :=
  let s := totalSMin5 g0 g1 c2 c3 c4
  let e := totalE5_5 g0 g1 c2 c3 c4
  Nat.ble 31 (s + e) || Nat.ble 31 (s + e + maxCouplingBonus (mkG5 g0 g1 c2 c3 c4))

lemma checkPairK2_sound (c2 c3 c4 g0 g1 : Bits16)
    (h : checkPairK2 c2 c3 c4 g0 g1 = true) :
    31 ≤ totalCoupledDefect (mkG5 g0 g1 c2 c3 c4) := by
  unfold checkPairK2 at h
  simp only [Bool.or_eq_true, Nat.ble_eq] at h
  have hs : totalSMin5 g0 g1 c2 c3 c4 = totalSMin (mkG5 g0 g1 c2 c3 c4) := by
    simpa [mkG5] using totalSMin5_eq (mkG5 g0 g1 c2 c3 c4)
  have he : totalE5_5 g0 g1 c2 c3 c4 = totalE5 (mkG5 g0 g1 c2 c3 c4) := by
    simpa [mkG5] using totalE5_5_eq (mkG5 g0 g1 c2 c3 c4)
  unfold totalCoupledDefect
  rcases h with h1 | h2 <;> omega

/-! ### Subcase `k2_12` -/

def k2_12_ws0 (q0 : N4) : ℕ :=
  sq2cDiff2 q0.a q0.b q0.c q0.d
def k2_12_ws1 (q0 q1 : N4) : ℕ :=
  sq2cSame2 true q0.a q0.c q1.a q1.c + sq2cSame2 true q0.b q0.d q1.b q1.d + sq2cDiff2 q0.a q0.b q1.a q1.b + sq2cDiff2 q0.c q0.d q1.c q1.d + sq2cDiff2 q1.a q1.b q1.c q1.d
def k2_12_ws2 (q0 q2 : N4) : ℕ :=
  sq1c true q0.a q0.c q2.a q2.c + sq1c true q0.b q0.d q2.b q2.d + sq1c false q0.a q0.b q2.a q2.b + sq1c false q0.c q0.d q2.c q2.d + sq2cDiff2 q2.a q2.b q2.c q2.d
def k2_12_ws3 (q0 q1 q2 q3 : N4) : ℕ :=
  sq1c true q0.a q1.a q2.a q3.a + sq1c true q0.c q1.c q2.c q3.c + sq1c true q0.b q1.b q2.b q3.b + sq1c true q0.d q1.d q2.d q3.d + sq1c true q1.a q1.c q3.a q3.c + sq1c true q1.b q1.d q3.b q3.d + sq1c false q1.a q1.b q3.a q3.b + sq1c false q1.c q1.d q3.c q3.d + sq2cSame2 true q2.a q2.c q3.a q3.c + sq2cSame2 true q2.b q2.d q3.b q3.d + sq2cDiff2 q2.a q2.b q3.a q3.b + sq2cDiff2 q2.c q2.d q3.c q3.d + sq2cDiff2 q3.a q3.b q3.c q3.d
def k2_12_W (g : Bits16) : ℕ :=
  k2_12_ws0 g.q0 + k2_12_ws1 g.q0 g.q1 + k2_12_ws2 g.q0 g.q2 + k2_12_ws3 g.q0 g.q1 g.q2 g.q3

lemma k2_12_W_flipBit0 (g : Bits16) : k2_12_W (flipBit0 g) = k2_12_W g := by
  unfold k2_12_W k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 flipBit0
  rw [sq1c_flipV true g.q0.a g.q1.a g.q2.a g.q3.a, sq1c_flipV true g.q0.c g.q1.c g.q2.c g.q3.c, sq1c_flipV true g.q0.b g.q1.b g.q2.b g.q3.b, sq1c_flipV true g.q0.d g.q1.d g.q2.d g.q3.d, sq1c_flipV true g.q0.a g.q0.c g.q2.a g.q2.c, sq1c_flipV true g.q1.a g.q1.c g.q3.a g.q3.c, sq1c_flipV true g.q0.b g.q0.d g.q2.b g.q2.d, sq1c_flipV true g.q1.b g.q1.d g.q3.b g.q3.d, sq1c_flipV false g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipV false g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipV false g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipV false g.q1.c g.q1.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring
lemma k2_12_W_flipBit1 (g : Bits16) : k2_12_W (flipBit1 g) = k2_12_W g := by
  unfold k2_12_W k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 flipBit1
  rw [sq1c_flipH true g.q0.a g.q1.a g.q2.a g.q3.a, sq1c_flipH true g.q0.c g.q1.c g.q2.c g.q3.c, sq1c_flipH true g.q0.b g.q1.b g.q2.b g.q3.b, sq1c_flipH true g.q0.d g.q1.d g.q2.d g.q3.d, sq2cSame2_flipV true g.q0.a g.q0.c g.q1.a g.q1.c, sq2cSame2_flipV true g.q2.a g.q2.c g.q3.a g.q3.c, sq2cSame2_flipV true g.q0.b g.q0.d g.q1.b g.q1.d, sq2cSame2_flipV true g.q2.b g.q2.d g.q3.b g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.b g.q1.a g.q1.b, sq2cDiff2_flipV g.q2.a g.q2.b g.q3.a g.q3.b, sq2cDiff2_flipV g.q0.c g.q0.d g.q1.c g.q1.d, sq2cDiff2_flipV g.q2.c g.q2.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring
lemma k2_12_W_flipBit2 (g : Bits16) : k2_12_W (flipBit2 g) = k2_12_W g := by
  unfold k2_12_W k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 flipBit2
  rw [sq1c_flipH true g.q0.a g.q0.c g.q2.a g.q2.c, sq1c_flipH true g.q1.a g.q1.c g.q3.a g.q3.c, sq1c_flipH true g.q0.b g.q0.d g.q2.b g.q2.d, sq1c_flipH true g.q1.b g.q1.d g.q3.b g.q3.d, sq2cSame2_flipH true g.q0.a g.q0.c g.q1.a g.q1.c, sq2cSame2_flipH true g.q2.a g.q2.c g.q3.a g.q3.c, sq2cSame2_flipH true g.q0.b g.q0.d g.q1.b g.q1.d, sq2cSame2_flipH true g.q2.b g.q2.d g.q3.b g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.b g.q0.c g.q0.d, sq2cDiff2_flipV g.q2.a g.q2.b g.q2.c g.q2.d, sq2cDiff2_flipV g.q1.a g.q1.b g.q1.c g.q1.d, sq2cDiff2_flipV g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring
lemma k2_12_W_flipBit3 (g : Bits16) : k2_12_W (flipBit3 g) = k2_12_W g := by
  unfold k2_12_W k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 flipBit3
  rw [sq1c_flipH false g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipH false g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipH false g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipH false g.q1.c g.q1.d g.q3.c g.q3.d, sq2cDiff2_flipH g.q0.a g.q0.b g.q1.a g.q1.b, sq2cDiff2_flipH g.q2.a g.q2.b g.q3.a g.q3.b, sq2cDiff2_flipH g.q0.c g.q0.d g.q1.c g.q1.d, sq2cDiff2_flipH g.q2.c g.q2.d g.q3.c g.q3.d, sq2cDiff2_flipH g.q0.a g.q0.b g.q0.c g.q0.d, sq2cDiff2_flipH g.q2.a g.q2.b g.q2.c g.q2.d, sq2cDiff2_flipH g.q1.a g.q1.b g.q1.c g.q1.d, sq2cDiff2_flipH g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cDiff2 = _f_sq2cDiff2, sq2cSame2 = _f_sq2cSame2
  ring

def k2_12_faceCharge5 (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq1c true g0.q0.a g0.q1.a g0.q2.a g0.q3.a + sq1c true g1.q0.a g1.q1.a g1.q2.a g1.q3.a
  | 1 => sq1c true g0.q0.c g0.q1.c g0.q2.c g0.q3.c + sq1c true g1.q0.c g1.q1.c g1.q2.c g1.q3.c
  | 2 => sq1c true g0.q0.b g0.q1.b g0.q2.b g0.q3.b + sq1c true g1.q0.b g1.q1.b g1.q2.b g1.q3.b
  | 3 => sq1c true g0.q0.d g0.q1.d g0.q2.d g0.q3.d + sq1c true g1.q0.d g1.q1.d g1.q2.d g1.q3.d
  | 4 => sq1c true g0.q0.a g0.q0.c g0.q2.a g0.q2.c + sq1c true g1.q0.a g1.q0.c g1.q2.a g1.q2.c
  | 5 => sq1c true g0.q1.a g0.q1.c g0.q3.a g0.q3.c + sq1c true g1.q1.a g1.q1.c g1.q3.a g1.q3.c
  | 6 => sq1c true g0.q0.b g0.q0.d g0.q2.b g0.q2.d + sq1c true g1.q0.b g1.q0.d g1.q2.b g1.q2.d
  | 7 => sq1c true g0.q1.b g0.q1.d g0.q3.b g0.q3.d + sq1c true g1.q1.b g1.q1.d g1.q3.b g1.q3.d
  | 8 => sq1c false g0.q0.a g0.q0.b g0.q2.a g0.q2.b + sq1c false g1.q0.a g1.q0.b g1.q2.a g1.q2.b
  | 9 => sq1c false g0.q1.a g0.q1.b g0.q3.a g0.q3.b + sq1c false g1.q1.a g1.q1.b g1.q3.a g1.q3.b
  | 10 => sq1c false g0.q0.c g0.q0.d g0.q2.c g0.q2.d + sq1c false g1.q0.c g1.q0.d g1.q2.c g1.q2.d
  | 11 => sq1c false g0.q1.c g0.q1.d g0.q3.c g0.q3.d + sq1c false g1.q1.c g1.q1.d g1.q3.c g1.q3.d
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
  | 24 => sq2cSame2 true g1.q0.a g1.q0.c g1.q1.a g1.q1.c
  | 25 => sq2cSame2 true g1.q2.a g1.q2.c g1.q3.a g1.q3.c
  | 26 => sq2cSame2 true g1.q0.b g1.q0.d g1.q1.b g1.q1.d
  | 27 => sq2cSame2 true g1.q2.b g1.q2.d g1.q3.b g1.q3.d
  | 28 => sq2cDiff2 g1.q0.a g1.q0.b g1.q1.a g1.q1.b
  | 29 => sq2cDiff2 g1.q2.a g1.q2.b g1.q3.a g1.q3.b
  | 30 => sq2cDiff2 g1.q0.c g1.q0.d g1.q1.c g1.q1.d
  | 31 => sq2cDiff2 g1.q2.c g1.q2.d g1.q3.c g1.q3.d
  | 32 => sq2cDiff2 g1.q0.a g1.q0.b g1.q0.c g1.q0.d
  | 33 => sq2cDiff2 g1.q2.a g1.q2.b g1.q2.c g1.q2.d
  | 34 => sq2cDiff2 g1.q1.a g1.q1.b g1.q1.c g1.q1.d
  | 35 => sq2cDiff2 g1.q3.a g1.q3.b g1.q3.c g1.q3.d
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0

lemma k2_12_faceCharge_le (G : Fin 5 → Bits16) (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16) (F : Fin 40) :
    k2_12_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F ≤ 2 * faceSMin G F := by
  fin_cases F
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q1.a (G 0).q2.a (G 0).q3.a, ← sq1c_swap12 true (G 1).q0.a (G 1).q1.a (G 1).q2.a (G 1).q3.a]; exact q3_1c_bound_pos_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.c (G 0).q1.c (G 0).q2.c (G 0).q3.c, ← sq1c_swap12 true (G 1).q0.c (G 1).q1.c (G 1).q2.c (G 1).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.b (G 0).q1.b (G 0).q2.b (G 0).q3.b, ← sq1c_swap12 true (G 1).q0.b (G 1).q1.b (G 1).q2.b (G 1).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.d (G 0).q1.d (G 0).q2.d (G 0).q3.d, ← sq1c_swap12 true (G 1).q0.d (G 1).q1.d (G 1).q2.d (G 1).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.c (G 0).q2.a (G 0).q2.c, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.c (G 1).q2.a (G 1).q2.c]; exact q3_1c_bound_pos_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.a (G 0).q1.c (G 0).q3.a (G 0).q3.c, ← sq1c_swap12 true (G 1).q1.a (G 1).q1.c (G 1).q3.a (G 1).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.b (G 0).q0.d (G 0).q2.b (G 0).q2.d, ← sq1c_swap12 true (G 1).q0.b (G 1).q0.d (G 1).q2.b (G 1).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.b (G 0).q1.d (G 0).q3.b (G 0).q3.d, ← sq1c_swap12 true (G 1).q1.b (G 1).q1.d (G 1).q3.b (G 1).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q0.a (G 0).q0.b (G 0).q2.a (G 0).q2.b, ← sq1c_swap12 false (G 1).q0.a (G 1).q0.b (G 1).q2.a (G 1).q2.b]; exact q3_1c_bound_neg_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q1.a (G 0).q1.b (G 0).q3.a (G 0).q3.b, ← sq1c_swap12 false (G 1).q1.a (G 1).q1.b (G 1).q3.a (G 1).q3.b]; exact q3_1c_bound_neg_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q0.c (G 0).q0.d (G 0).q2.c (G 0).q2.d, ← sq1c_swap12 false (G 1).q0.c (G 1).q0.d (G 1).q2.c (G 1).q2.d]; exact q3_1c_bound_neg_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q1.c (G 0).q1.d (G 0).q3.c (G 0).q3.d, ← sq1c_swap12 false (G 1).q1.c (G 1).q1.d (G 1).q3.c (G 1).q3.d]; exact q3_1c_bound_neg_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k2_12_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp [k2_12_faceCharge5]
  · simp [k2_12_faceCharge5]
  · simp [k2_12_faceCharge5]
  · simp [k2_12_faceCharge5]

private def k2_12_fcP0 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq1c true g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sq1c true g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sq1c true g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sq1c true g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sq1c true g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sq1c true g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sq1c true g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sq1c true g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sq1c false g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sq1c false g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sq1c false g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sq1c false g.q1.c g.q1.d g.q3.c g.q3.d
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
private def k2_12_fcP1 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq1c true g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sq1c true g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sq1c true g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sq1c true g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sq1c true g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sq1c true g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sq1c true g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sq1c true g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sq1c false g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sq1c false g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sq1c false g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sq1c false g.q1.c g.q1.d g.q3.c g.q3.d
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
  | 24 => sq2cSame2 true g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sq2cSame2 true g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sq2cSame2 true g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sq2cSame2 true g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sq2cDiff2 g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sq2cDiff2 g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sq2cDiff2 g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sq2cDiff2 g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => sq2cDiff2 g.q0.a g.q0.b g.q0.c g.q0.d
  | 33 => sq2cDiff2 g.q2.a g.q2.b g.q2.c g.q2.d
  | 34 => sq2cDiff2 g.q1.a g.q1.b g.q1.c g.q1.d
  | 35 => sq2cDiff2 g.q3.a g.q3.b g.q3.c g.q3.d
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0
private lemma k2_12_faceCharge5_split (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) :
    k2_12_faceCharge5 g0 g1 g2 g3 g4 F = k2_12_fcP0 g0 F + k2_12_fcP1 g1 F := by
  fin_cases F <;> simp only [k2_12_faceCharge5, k2_12_fcP0, k2_12_fcP1, Nat.add_zero, Nat.zero_add]

private lemma k2_12_sum_fcP0 (g : Bits16) :
    (∑ F : Fin 40, k2_12_fcP0 g F) = k2_12_W g := by
  rw [sum_fin40]
  unfold k2_12_fcP0 k2_12_W k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma k2_12_sum_fcP1 (g : Bits16) :
    (∑ F : Fin 40, k2_12_fcP1 g F) = k2_12_W g := by
  rw [sum_fin40]
  unfold k2_12_fcP1 k2_12_W k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
lemma k2_12_sum_faceCharge (G : Fin 5 → Bits16) :
    (∑ F : Fin 40, k2_12_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) = k2_12_W (G 0) + k2_12_W (G 1) := by
  simp only [k2_12_faceCharge5_split, Finset.sum_add_distrib, k2_12_sum_fcP0, k2_12_sum_fcP1]

lemma k2_12_W_sum_le (G : Fin 5 → Bits16) (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16) :
    k2_12_W (G 0) + k2_12_W (G 1) ≤ 2 * totalSMin G := by
  rw [← k2_12_sum_faceCharge G]; unfold totalSMin; rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun F _ => k2_12_faceCharge_le G hc2 hc3 hc4 F)

def k2_12_cands : List (ℕ × Bits16) := [
  (12,⟨xF,xF,x0,x0⟩), (12,⟨x0,x0,xF,xF⟩), (25,⟨x1,x0,x0,x0⟩), (25,⟨x2,x0,x0,x0⟩), (25,⟨x4,x0,x0,x0⟩), (25,⟨x8,x0,x0,x0⟩), (25,⟨x0,x1,x0,x0⟩), (25,⟨x0,x2,x0,x0⟩),
  (25,⟨x0,x4,x0,x0⟩), (25,⟨x0,x8,x0,x0⟩), (25,⟨x0,x0,x1,x0⟩), (25,⟨x0,x0,x2,x0⟩), (25,⟨x0,x0,x4,x0⟩), (25,⟨x0,x0,x8,x0⟩), (25,⟨x0,x0,x0,x1⟩), (25,⟨x0,x0,x0,x2⟩),
  (25,⟨x0,x0,x0,x4⟩), (25,⟨x0,x0,x0,x8⟩), (29,⟨x3,x0,x0,x0⟩), (29,⟨xC,x0,x0,x0⟩), (29,⟨x0,x3,x0,x0⟩), (29,⟨x0,xC,x0,x0⟩), (29,⟨x0,x0,x3,x0⟩), (29,⟨x0,x0,xC,x0⟩),
  (29,⟨x0,x0,x0,x3⟩), (29,⟨x0,x0,x0,xC⟩), (30,⟨xF,xF,xF,x7⟩), (30,⟨xF,xF,xF,xB⟩), (30,⟨xF,xF,xF,xD⟩), (30,⟨xF,xF,xF,xE⟩), (30,⟨xF,xF,x7,xF⟩), (30,⟨xF,xF,xB,xF⟩),
  (30,⟨xF,xF,xD,xF⟩), (30,⟨xF,xF,xE,xF⟩), (30,⟨xF,x7,xF,xF⟩), (30,⟨xF,xB,xF,xF⟩), (30,⟨xF,xD,xF,xF⟩), (30,⟨xF,xE,xF,xF⟩), (30,⟨x7,xF,xF,xF⟩), (30,⟨xB,xF,xF,xF⟩),
  (30,⟨xD,xF,xF,xF⟩), (30,⟨xE,xF,xF,xF⟩), (35,⟨xF,xF,x1,x0⟩), (35,⟨xF,xF,x2,x0⟩), (35,⟨xF,xF,x4,x0⟩), (35,⟨xF,xF,x8,x0⟩), (35,⟨xF,xF,x0,x1⟩), (35,⟨xF,xF,x0,x2⟩),
  (35,⟨xF,xF,x0,x4⟩), (35,⟨xF,xF,x0,x8⟩), (35,⟨x1,x0,xF,xF⟩), (35,⟨x2,x0,xF,xF⟩), (35,⟨x4,x0,xF,xF⟩), (35,⟨x8,x0,xF,xF⟩), (35,⟨x0,x1,xF,xF⟩), (35,⟨x0,x2,xF,xF⟩),
  (35,⟨x0,x4,xF,xF⟩), (35,⟨x0,x8,xF,xF⟩), (36,⟨xF,x0,x0,x0⟩), (36,⟨x3,x3,x0,x0⟩), (36,⟨xC,xC,x0,x0⟩), (36,⟨x0,xF,x0,x0⟩), (36,⟨x0,x0,xF,x0⟩), (36,⟨x0,x0,x3,x3⟩),
  (36,⟨x0,x0,xC,xC⟩), (36,⟨x0,x0,x0,xF⟩), (38,⟨xF,x7,x0,x0⟩), (38,⟨xF,xB,x0,x0⟩), (38,⟨xF,xD,x0,x0⟩), (38,⟨xF,xE,x0,x0⟩), (38,⟨x7,xF,x0,x0⟩), (38,⟨xB,xF,x0,x0⟩),
  (38,⟨xD,xF,x0,x0⟩), (38,⟨xE,xF,x0,x0⟩), (38,⟨x0,x0,xF,x7⟩), (38,⟨x0,x0,xF,xB⟩), (38,⟨x0,x0,xF,xD⟩), (38,⟨x0,x0,xF,xE⟩), (38,⟨x0,x0,x7,xF⟩), (38,⟨x0,x0,xB,xF⟩),
  (38,⟨x0,x0,xD,xF⟩), (38,⟨x0,x0,xE,xF⟩), (39,⟨x5,x0,x0,x0⟩), (39,⟨xA,x0,x0,x0⟩), (39,⟨x1,x1,x0,x0⟩), (39,⟨x2,x2,x0,x0⟩), (39,⟨x4,x4,x0,x0⟩), (39,⟨x0,x5,x0,x0⟩),
  (39,⟨x8,x8,x0,x0⟩), (39,⟨x0,xA,x0,x0⟩), (39,⟨x1,x0,x1,x0⟩), (39,⟨x2,x0,x2,x0⟩), (39,⟨xF,xF,x3,x0⟩), (39,⟨x4,x0,x4,x0⟩), (39,⟨x0,x0,x5,x0⟩), (39,⟨x8,x0,x8,x0⟩),
  (39,⟨x0,x0,xA,x0⟩), (39,⟨xF,xF,xC,x0⟩), (39,⟨x0,x1,x0,x1⟩), (39,⟨x0,x0,x1,x1⟩), (39,⟨x0,x2,x0,x2⟩), (39,⟨x0,x0,x2,x2⟩), (39,⟨xF,xF,x0,x3⟩), (39,⟨x0,x4,x0,x4⟩),
  (39,⟨x0,x0,x4,x4⟩), (39,⟨x0,x0,x0,x5⟩), (39,⟨xF,xF,xF,x5⟩), (39,⟨xF,xF,x7,x7⟩), (39,⟨x0,x8,x0,x8⟩), (39,⟨x0,x0,x8,x8⟩), (39,⟨x0,x0,x0,xA⟩), (39,⟨xF,xF,xF,xA⟩),
  (39,⟨xF,xF,xB,xB⟩), (39,⟨xF,xF,x0,xC⟩), (39,⟨xF,xF,xD,xD⟩), (39,⟨xF,xF,xE,xE⟩), (39,⟨xF,xF,x5,xF⟩), (39,⟨xF,xF,xA,xF⟩), (39,⟨x3,x0,xF,xF⟩), (39,⟨xC,x0,xF,xF⟩),
  (39,⟨x0,x3,xF,xF⟩), (39,⟨xF,x5,xF,xF⟩), (39,⟨x7,x7,xF,xF⟩), (39,⟨xF,xA,xF,xF⟩), (39,⟨xB,xB,xF,xF⟩), (39,⟨x0,xC,xF,xF⟩), (39,⟨xD,xD,xF,xF⟩), (39,⟨xE,xE,xF,xF⟩),
  (39,⟨x5,xF,xF,xF⟩), (39,⟨xA,xF,xF,xF⟩), (40,⟨xF,xF,xF,x0⟩), (40,⟨xF,xF,x3,x3⟩), (40,⟨xF,xF,xC,xC⟩), (40,⟨xF,xF,x0,xF⟩), (40,⟨xF,x0,xF,xF⟩), (40,⟨x3,x3,xF,xF⟩),
  (40,⟨xC,xC,xF,xF⟩), (40,⟨x0,xF,xF,xF⟩), (41,⟨xF,xF,xF,x3⟩), (41,⟨xF,xF,xF,xC⟩), (41,⟨xF,xF,x3,xF⟩), (41,⟨xF,xF,xC,xF⟩), (41,⟨xF,x3,xF,xF⟩), (41,⟨xF,xC,xF,xF⟩),
  (41,⟨x3,xF,xF,xF⟩), (41,⟨xC,xF,xF,xF⟩), (43,⟨x7,x0,x0,x0⟩), (43,⟨xB,x0,x0,x0⟩), (43,⟨xD,x0,x0,x0⟩), (43,⟨xE,x0,x0,x0⟩), (43,⟨x3,x1,x0,x0⟩), (43,⟨x3,x2,x0,x0⟩),
  (43,⟨x1,x3,x0,x0⟩), (43,⟨x2,x3,x0,x0⟩), (43,⟨xF,x3,x0,x0⟩), (43,⟨xC,x4,x0,x0⟩), (43,⟨x0,x7,x0,x0⟩), (43,⟨xC,x8,x0,x0⟩), (43,⟨x0,xB,x0,x0⟩), (43,⟨x4,xC,x0,x0⟩),
  (43,⟨x8,xC,x0,x0⟩), (43,⟨xF,xC,x0,x0⟩), (43,⟨x0,xD,x0,x0⟩), (43,⟨x0,xE,x0,x0⟩), (43,⟨x3,xF,x0,x0⟩), (43,⟨xC,xF,x0,x0⟩), (43,⟨x0,x0,x7,x0⟩), (43,⟨x0,x0,xB,x0⟩),
  (43,⟨x0,x0,xD,x0⟩), (43,⟨x0,x0,xE,x0⟩), (43,⟨x0,x0,x3,x1⟩), (43,⟨x0,x0,x3,x2⟩), (43,⟨x0,x0,x1,x3⟩), (43,⟨x0,x0,x2,x3⟩), (43,⟨x0,x0,xF,x3⟩), (43,⟨x0,x0,xC,x4⟩),
  (43,⟨x0,x0,x0,x7⟩), (43,⟨x0,x0,xC,x8⟩), (43,⟨x0,x0,x0,xB⟩), (43,⟨x0,x0,x4,xC⟩), (43,⟨x0,x0,x8,xC⟩), (43,⟨x0,x0,xF,xC⟩), (43,⟨x0,x0,x0,xD⟩), (43,⟨x0,x0,x0,xE⟩),
  (43,⟨x0,x0,x3,xF⟩), (43,⟨x0,x0,xC,xF⟩), (44,⟨x3,x0,x3,x0⟩), (44,⟨xC,x0,xC,x0⟩), (44,⟨x0,x3,x0,x3⟩), (44,⟨xF,xF,x5,x5⟩), (44,⟨xF,xF,xA,xA⟩), (44,⟨x0,xC,x0,xC⟩),
  (44,⟨x5,x5,xF,xF⟩), (44,⟨xA,xA,xF,xF⟩), (45,⟨xF,x5,x0,x0⟩), (45,⟨x7,x7,x0,x0⟩), (45,⟨xF,xA,x0,x0⟩), (45,⟨xB,xB,x0,x0⟩), (45,⟨xD,xD,x0,x0⟩), (45,⟨xE,xE,x0,x0⟩),
  (45,⟨x5,xF,x0,x0⟩), (45,⟨xA,xF,x0,x0⟩), (45,⟨xF,xF,x5,x0⟩), (45,⟨xF,xF,xA,x0⟩), (45,⟨xF,xF,x1,x1⟩), (45,⟨xF,xF,x2,x2⟩), (45,⟨xF,xF,x4,x4⟩), (45,⟨xF,xF,x0,x5⟩),
  (45,⟨x0,x0,xF,x5⟩), (45,⟨x0,x0,x7,x7⟩), (45,⟨xF,xF,x8,x8⟩), (45,⟨xF,xF,x0,xA⟩), (45,⟨x0,x0,xF,xA⟩), (45,⟨x0,x0,xB,xB⟩), (45,⟨x0,x0,xD,xD⟩), (45,⟨x0,x0,xE,xE⟩),
  (45,⟨x0,x0,x5,xF⟩), (45,⟨x0,x0,xA,xF⟩), (45,⟨x5,x0,xF,xF⟩), (45,⟨xA,x0,xF,xF⟩), (45,⟨x1,x1,xF,xF⟩), (45,⟨x2,x2,xF,xF⟩), (45,⟨x4,x4,xF,xF⟩), (45,⟨x0,x5,xF,xF⟩),
  (45,⟨x8,x8,xF,xF⟩), (45,⟨x0,xA,xF,xF⟩), (46,⟨x6,x0,x0,x0⟩), (46,⟨x9,x0,x0,x0⟩), (46,⟨x2,x1,x0,x0⟩), (46,⟨x1,x2,x0,x0⟩), (46,⟨x8,x4,x0,x0⟩), (46,⟨x0,x6,x0,x0⟩),
  (46,⟨x4,x8,x0,x0⟩), (46,⟨x0,x9,x0,x0⟩), (46,⟨x3,x0,x1,x0⟩), (46,⟨x3,x0,x2,x0⟩), (46,⟨x1,x0,x3,x0⟩), (46,⟨x2,x0,x3,x0⟩), (46,⟨xC,x0,x4,x0⟩), (46,⟨x0,x0,x6,x0⟩),
  (46,⟨xC,x0,x8,x0⟩), (46,⟨x0,x0,x9,x0⟩), (46,⟨x4,x0,xC,x0⟩), (46,⟨x8,x0,xC,x0⟩), (46,⟨x0,x3,x0,x1⟩), (46,⟨x0,x0,x2,x1⟩), (46,⟨x0,x3,x0,x2⟩), (46,⟨x0,x0,x1,x2⟩),
  (46,⟨x0,x1,x0,x3⟩), (46,⟨x0,x2,x0,x3⟩), (46,⟨x0,xC,x0,x4⟩), (46,⟨x0,x0,x8,x4⟩), (46,⟨x0,x0,x0,x6⟩), (46,⟨x0,xC,x0,x8⟩), (46,⟨x0,x0,x4,x8⟩), (46,⟨x0,x0,x0,x9⟩),
  (46,⟨x0,x4,x0,xC⟩), (46,⟨x0,x8,x0,xC⟩), (47,⟨xF,x7,xF,x7⟩), (47,⟨xF,xB,xF,xB⟩), (47,⟨xF,xD,xF,xD⟩), (47,⟨xF,xE,xF,xE⟩), (47,⟨x7,xF,x7,xF⟩), (47,⟨xB,xF,xB,xF⟩),
  (47,⟨xD,xF,xD,xF⟩), (47,⟨xE,xF,xE,xF⟩), (48,⟨x5,x5,x0,x0⟩), (48,⟨xA,xA,x0,x0⟩), (48,⟨x0,x0,x5,x5⟩), (48,⟨xF,xF,x7,x5⟩), (48,⟨xF,xF,xD,x5⟩), (48,⟨xF,xF,x5,x7⟩),
  (48,⟨x0,x0,xA,xA⟩), (48,⟨xF,xF,xB,xA⟩), (48,⟨xF,xF,xE,xA⟩), (48,⟨xF,xF,xA,xB⟩), (48,⟨xF,xF,x5,xD⟩), (48,⟨xF,xF,xA,xE⟩), (48,⟨x7,x5,xF,xF⟩), (48,⟨xD,x5,xF,xF⟩),
  (48,⟨x5,x7,xF,xF⟩), (48,⟨xB,xA,xF,xF⟩), (48,⟨xE,xA,xF,xF⟩), (48,⟨xA,xB,xF,xF⟩), (48,⟨x5,xD,xF,xF⟩), (48,⟨xA,xE,xF,xF⟩)
]

def k2_12_trie : Trie16 := Trie16.ofList k2_12_cands
private lemma k2_12_bb_0 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x0 = true := by decide
private lemma k2_12_bb_1 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x1 = true := by decide
private lemma k2_12_bb_2 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x2 = true := by decide
private lemma k2_12_bb_3 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x3 = true := by decide
private lemma k2_12_bb_4 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x4 = true := by decide
private lemma k2_12_bb_5 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x5 = true := by decide
private lemma k2_12_bb_6 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x6 = true := by decide
private lemma k2_12_bb_7 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x7 = true := by decide
private lemma k2_12_bb_8 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x8 = true := by decide
private lemma k2_12_bb_9 : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie x9 = true := by decide
private lemma k2_12_bb_A : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie xA = true := by decide
private lemma k2_12_bb_B : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie xB = true := by decide
private lemma k2_12_bb_C : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie xC = true := by decide
private lemma k2_12_bb_D : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie xD = true := by decide
private lemma k2_12_bb_E : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie xE = true := by decide
private lemma k2_12_bb_F : bbCheckQ0 k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_trie xF = true := by decide
lemma k2_12_cands_complete (g : Bits16) (hnc : isConst16 g = false) (hle : k2_12_W g ≤ 48) :
    ∃ w, (w, g) ∈ k2_12_cands := by
  apply bbCheckQ0_sound k2_12_ws0 k2_12_ws1 k2_12_ws2 k2_12_ws3 48 k2_12_cands ?_ g hnc hle
  intro q0; rcases q0 with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact k2_12_bb_0
  · exact k2_12_bb_8
  · exact k2_12_bb_4
  · exact k2_12_bb_C
  · exact k2_12_bb_2
  · exact k2_12_bb_A
  · exact k2_12_bb_6
  · exact k2_12_bb_E
  · exact k2_12_bb_1
  · exact k2_12_bb_9
  · exact k2_12_bb_5
  · exact k2_12_bb_D
  · exact k2_12_bb_3
  · exact k2_12_bb_B
  · exact k2_12_bb_7
  · exact k2_12_bb_F
lemma k2_12_cands_sorted : isSortedCand k2_12_cands = true := by decide
lemma k2_12_cands_W_ok : k2_12_cands.all (fun p => p.1 == k2_12_W p.2) = true := by decide
lemma k2_12_cands_mem_W {w : ℕ} {g : Bits16} (h : (w, g) ∈ k2_12_cands) : w = k2_12_W g := by
  have := List.all_eq_true.mp k2_12_cands_W_ok (w, g) h; simpa [beq_iff_eq] using this

def k2_12_reps : List Bits16 := [⟨xF,xF,x0,x0⟩, ⟨x1,x0,x0,x0⟩, ⟨x3,x0,x0,x0⟩, ⟨xF,xF,xF,x7⟩]
def k2_12_inRepsZ2 (g : Bits16) : Bool :=
  allQ4 fun f0 f1 f2 f3 =>
    let g1 := if f0 then flipBit0 g else g
    let g2 := if f1 then flipBit1 g1 else g1
    let g3 := if f2 then flipBit2 g2 else g2
    let g4 := if f3 then flipBit3 g3 else g3
    !(k2_12_reps.contains g4)
private lemma k2_12_z2_ok : checkAllSorted 30 (fun p => !(k2_12_inRepsZ2 p.2)) k2_12_cands = true := by decide
lemma k2_12_exists_z2_rep (g : Bits16) (hnc : isConst16 g = false) (hle : k2_12_W g ≤ 30) :
    ∃ f0 f1 f2 f3 : Bool,
      (let g1 := if f0 then flipBit0 g else g;
       let g2 := if f1 then flipBit1 g1 else g1;
       let g3 := if f2 then flipBit2 g2 else g2;
       if f3 then flipBit3 g3 else g3) ∈ k2_12_reps := by
  rcases k2_12_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k2_12_cands_mem_W hmem
  have hchk := checkAllSorted_sound k2_12_cands_sorted k2_12_z2_ok hmem (by dsimp; omega)
  simp only [Bool.not_eq_true'] at hchk
  by_contra hnone
  have hall : k2_12_inRepsZ2 g = true := by
    unfold k2_12_inRepsZ2
    have h4 : ∀ (P : Bool → Bool → Bool → Bool → Bool), (∀ a b c d, P a b c d = true) → allQ4 P = true := by
      intro P h; unfold allQ4 allQ3 allQ2 allQ1; simp only [h, Bool.and_self]
    exact h4 _ (fun f0 f1 f2 f3 => by
      dsimp only
      cases hc : k2_12_reps.contains _
      · rfl
      · exfalso; exact hnone ⟨f0, f1, f2, f3, List.contains_iff_mem.mp hc⟩)
  rw [hall] at hchk; cases hchk

private lemma k2_12_cands_ge_min : k2_12_cands.all (fun p => Nat.ble 12 p.1) = true := by decide
lemma k2_12_min_W (g : Bits16) (hnc : isConst16 g = false) (hle : k2_12_W g ≤ 30) : 12 ≤ k2_12_W g := by
  rcases k2_12_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k2_12_cands_mem_W hmem
  have hge := List.all_eq_true.mp k2_12_cands_ge_min (w, g) hmem
  simp only [Nat.ble_eq] at hge; omega

private lemma k2_12_rep_0_ok :
    checkAllSorted 48 (fun p1 => !Nat.ble 12 p1.1 || checkPairK2 constTrue16 constTrue16 constFalse16 ⟨xF,xF,x0,x0⟩ p1.2) k2_12_cands = true := by
  decide
private lemma k2_12_rep_1_ok :
    checkAllSorted 35 (fun p1 => !Nat.ble 25 p1.1 || checkPairK2 constTrue16 constTrue16 constFalse16 ⟨x1,x0,x0,x0⟩ p1.2) k2_12_cands = true := by
  decide
private lemma k2_12_rep_2_ok :
    checkAllSorted 31 (fun p1 => !Nat.ble 29 p1.1 || checkPairK2 constTrue16 constTrue16 constFalse16 ⟨x3,x0,x0,x0⟩ p1.2) k2_12_cands = true := by
  decide
private lemma k2_12_rep_3_ok :
    checkAllSorted 30 (fun p1 => !Nat.ble 30 p1.1 || checkPairK2 constTrue16 constTrue16 constFalse16 ⟨xF,xF,xF,x7⟩ p1.2) k2_12_cands = true := by
  decide

theorem case_k2_12_defect_ge_31 (G : Fin 5 → Bits16)
    (h0 : isConst16 (G 0) = false) (h1 : isConst16 (G 1) = false)
    (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16)
    (hord : k2_12_W (G 0) ≤ k2_12_W (G 1)) :
    31 ≤ totalCoupledDefect G := by
  have hsum := k2_12_W_sum_le G hc2 hc3 hc4
  by_cases hbig : 61 ≤ k2_12_W (G 0) + k2_12_W (G 1)
  · unfold totalCoupledDefect; omega
  · have hle0 : k2_12_W (G 0) ≤ 30 := by omega
    rcases k2_12_exists_z2_rep (G 0) h0 hle0 with ⟨f0, f1, f2, f3, hrep⟩
    set G' := applyZ2 f0 f1 f2 f3 G
    rw [← totalCoupledDefect_applyZ2 f0 f1 f2 f3 G]
    change 31 ≤ totalCoupledDefect G'
    have hW_inv : ∀ p : Fin 5, k2_12_W (G' p) = k2_12_W (G p) :=
      applyZ2_inv f0 f1 f2 f3 G k2_12_W k2_12_W_flipBit0 k2_12_W_flipBit1 k2_12_W_flipBit2 k2_12_W_flipBit3
    have hnc_inv : ∀ p : Fin 5, isConst16 (G' p) = isConst16 (G p) :=
      applyZ2_inv f0 f1 f2 f3 G isConst16 isConst16_flipBit0 isConst16_flipBit1 isConst16_flipBit2 isConst16_flipBit3
    have hc2' : G' 2 = constTrue16 := applyZ2_constTrue f0 f1 f2 f3 G 2 hc2
    have hc3' : G' 3 = constTrue16 := applyZ2_constTrue f0 f1 f2 f3 G 3 hc3
    have hc4' : G' 4 = constFalse16 := applyZ2_constFalse f0 f1 f2 f3 G 4 hc4
    have hG'0 : G' 0 ∈ k2_12_reps := by dsimp only [G']; rw [applyZ2_zero]; exact hrep
    have hmin0 : 12 ≤ k2_12_W (G' 0) := by rw [hW_inv 0]; exact k2_12_min_W (G 0) h0 hle0
    have hle1 : k2_12_W (G' 1) ≤ 48 := by rw [hW_inv 1]; have := hW_inv 0; omega
    have hnc1' : isConst16 (G' 1) = false := by rw [hnc_inv 1]; exact h1
    rcases k2_12_cands_complete (G' 1) hnc1' hle1 with ⟨w1, hmem1⟩
    have hw1 := k2_12_cands_mem_W hmem1
    have hW0_le_W1 : k2_12_W (G' 0) ≤ k2_12_W (G' 1) := by rw [hW_inv 0, hW_inv 1]; exact hord
    have hW_sum_le : k2_12_W (G' 0) + k2_12_W (G' 1) ≤ 60 := by rw [hW_inv 0, hW_inv 1]; omega
    rw [← mkG5_eta G', hc2', hc3', hc4']
    simp only [k2_12_reps, List.mem_cons, List.not_mem_nil, or_false] at hG'0
    rcases hG'0 with hG'0 | hG'0 | hG'0 | hG'0
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_12_W ⟨xF,xF,x0,x0⟩ = 12 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_12_cands_sorted k2_12_rep_0_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constFalse16 ⟨xF,xF,x0,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_12_W ⟨x1,x0,x0,x0⟩ = 25 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_12_cands_sorted k2_12_rep_1_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 25 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constFalse16 ⟨x1,x0,x0,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_12_W ⟨x3,x0,x0,x0⟩ = 29 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_12_cands_sorted k2_12_rep_2_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 29 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constFalse16 ⟨x3,x0,x0,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_12_W ⟨xF,xF,xF,x7⟩ = 30 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_12_cands_sorted k2_12_rep_3_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 30 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constFalse16 ⟨xF,xF,xF,x7⟩ (G' 1) hok

/-! ### Subcase `k2_03` -/

def k2_03_ws0 (q0 : N4) : ℕ :=
  3 * popN4 q0 + sq2cSame2 true q0.a q0.b q0.c q0.d
def k2_03_ws1 (q0 q1 : N4) : ℕ :=
  3 * popN4 q1 + sq2cSame2 true q0.a q0.c q1.a q1.c + sq2cSame2 true q0.b q0.d q1.b q1.d + sq2cSame2 true q0.a q0.b q1.a q1.b + sq2cSame2 true q0.c q0.d q1.c q1.d + sq2cSame2 true q1.a q1.b q1.c q1.d
def k2_03_ws2 (q0 q2 : N4) : ℕ :=
  3 * popN4 q2 + sq1c true q0.a q0.c q2.a q2.c + sq1c true q0.b q0.d q2.b q2.d + sq1c true q0.a q0.b q2.a q2.b + sq1c true q0.c q0.d q2.c q2.d + sq2cSame2 true q2.a q2.b q2.c q2.d
def k2_03_ws3 (q0 q1 q2 q3 : N4) : ℕ :=
  3 * popN4 q3 + sq1c true q0.a q1.a q2.a q3.a + sq1c true q0.c q1.c q2.c q3.c + sq1c true q0.b q1.b q2.b q3.b + sq1c true q0.d q1.d q2.d q3.d + sq1c true q1.a q1.c q3.a q3.c + sq1c true q1.b q1.d q3.b q3.d + sq1c true q1.a q1.b q3.a q3.b + sq1c true q1.c q1.d q3.c q3.d + sq2cSame2 true q2.a q2.c q3.a q3.c + sq2cSame2 true q2.b q2.d q3.b q3.d + sq2cSame2 true q2.a q2.b q3.a q3.b + sq2cSame2 true q2.c q2.d q3.c q3.d + sq2cSame2 true q3.a q3.b q3.c q3.d
def k2_03_W (g : Bits16) : ℕ :=
  k2_03_ws0 g.q0 + k2_03_ws1 g.q0 g.q1 + k2_03_ws2 g.q0 g.q2 + k2_03_ws3 g.q0 g.q1 g.q2 g.q3

lemma k2_03_W_flipBit0 (g : Bits16) : k2_03_W (flipBit0 g) = k2_03_W g := by
  unfold k2_03_W k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 flipBit0 popN4
  simp only [ite_bool_eq_toNat]
  rw [sq1c_flipV true g.q0.a g.q1.a g.q2.a g.q3.a, sq1c_flipV true g.q0.c g.q1.c g.q2.c g.q3.c, sq1c_flipV true g.q0.b g.q1.b g.q2.b g.q3.b, sq1c_flipV true g.q0.d g.q1.d g.q2.d g.q3.d, sq1c_flipV true g.q0.a g.q0.c g.q2.a g.q2.c, sq1c_flipV true g.q1.a g.q1.c g.q3.a g.q3.c, sq1c_flipV true g.q0.b g.q0.d g.q2.b g.q2.d, sq1c_flipV true g.q1.b g.q1.d g.q3.b g.q3.d, sq1c_flipV true g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipV true g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipV true g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipV true g.q1.c g.q1.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cSame2 = _f_sq2cSame2
  ring
lemma k2_03_W_flipBit1 (g : Bits16) : k2_03_W (flipBit1 g) = k2_03_W g := by
  unfold k2_03_W k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 flipBit1 popN4
  simp only [ite_bool_eq_toNat]
  rw [sq1c_flipH true g.q0.a g.q1.a g.q2.a g.q3.a, sq1c_flipH true g.q0.c g.q1.c g.q2.c g.q3.c, sq1c_flipH true g.q0.b g.q1.b g.q2.b g.q3.b, sq1c_flipH true g.q0.d g.q1.d g.q2.d g.q3.d, sq2cSame2_flipV true g.q0.a g.q0.c g.q1.a g.q1.c, sq2cSame2_flipV true g.q2.a g.q2.c g.q3.a g.q3.c, sq2cSame2_flipV true g.q0.b g.q0.d g.q1.b g.q1.d, sq2cSame2_flipV true g.q2.b g.q2.d g.q3.b g.q3.d, sq2cSame2_flipV true g.q0.a g.q0.b g.q1.a g.q1.b, sq2cSame2_flipV true g.q2.a g.q2.b g.q3.a g.q3.b, sq2cSame2_flipV true g.q0.c g.q0.d g.q1.c g.q1.d, sq2cSame2_flipV true g.q2.c g.q2.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cSame2 = _f_sq2cSame2
  ring
lemma k2_03_W_flipBit2 (g : Bits16) : k2_03_W (flipBit2 g) = k2_03_W g := by
  unfold k2_03_W k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 flipBit2 popN4
  simp only [ite_bool_eq_toNat]
  rw [sq1c_flipH true g.q0.a g.q0.c g.q2.a g.q2.c, sq1c_flipH true g.q1.a g.q1.c g.q3.a g.q3.c, sq1c_flipH true g.q0.b g.q0.d g.q2.b g.q2.d, sq1c_flipH true g.q1.b g.q1.d g.q3.b g.q3.d, sq2cSame2_flipH true g.q0.a g.q0.c g.q1.a g.q1.c, sq2cSame2_flipH true g.q2.a g.q2.c g.q3.a g.q3.c, sq2cSame2_flipH true g.q0.b g.q0.d g.q1.b g.q1.d, sq2cSame2_flipH true g.q2.b g.q2.d g.q3.b g.q3.d, sq2cSame2_flipV true g.q0.a g.q0.b g.q0.c g.q0.d, sq2cSame2_flipV true g.q2.a g.q2.b g.q2.c g.q2.d, sq2cSame2_flipV true g.q1.a g.q1.b g.q1.c g.q1.d, sq2cSame2_flipV true g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cSame2 = _f_sq2cSame2
  ring
lemma k2_03_W_flipBit3 (g : Bits16) : k2_03_W (flipBit3 g) = k2_03_W g := by
  unfold k2_03_W k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 flipBit3 popN4
  simp only [ite_bool_eq_toNat]
  rw [sq1c_flipH true g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipH true g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipH true g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipH true g.q1.c g.q1.d g.q3.c g.q3.d, sq2cSame2_flipH true g.q0.a g.q0.b g.q1.a g.q1.b, sq2cSame2_flipH true g.q2.a g.q2.b g.q3.a g.q3.b, sq2cSame2_flipH true g.q0.c g.q0.d g.q1.c g.q1.d, sq2cSame2_flipH true g.q2.c g.q2.d g.q3.c g.q3.d, sq2cSame2_flipH true g.q0.a g.q0.b g.q0.c g.q0.d, sq2cSame2_flipH true g.q2.a g.q2.b g.q2.c g.q2.d, sq2cSame2_flipH true g.q1.a g.q1.b g.q1.c g.q1.d, sq2cSame2_flipH true g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cSame2 = _f_sq2cSame2
  ring

def k2_03_faceCharge5 (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq1c true g0.q0.a g0.q1.a g0.q2.a g0.q3.a + sq1c true g1.q0.a g1.q1.a g1.q2.a g1.q3.a
  | 1 => sq1c true g0.q0.c g0.q1.c g0.q2.c g0.q3.c + sq1c true g1.q0.c g1.q1.c g1.q2.c g1.q3.c
  | 2 => sq1c true g0.q0.b g0.q1.b g0.q2.b g0.q3.b + sq1c true g1.q0.b g1.q1.b g1.q2.b g1.q3.b
  | 3 => sq1c true g0.q0.d g0.q1.d g0.q2.d g0.q3.d + sq1c true g1.q0.d g1.q1.d g1.q2.d g1.q3.d
  | 4 => sq1c true g0.q0.a g0.q0.c g0.q2.a g0.q2.c + sq1c true g1.q0.a g1.q0.c g1.q2.a g1.q2.c
  | 5 => sq1c true g0.q1.a g0.q1.c g0.q3.a g0.q3.c + sq1c true g1.q1.a g1.q1.c g1.q3.a g1.q3.c
  | 6 => sq1c true g0.q0.b g0.q0.d g0.q2.b g0.q2.d + sq1c true g1.q0.b g1.q0.d g1.q2.b g1.q2.d
  | 7 => sq1c true g0.q1.b g0.q1.d g0.q3.b g0.q3.d + sq1c true g1.q1.b g1.q1.d g1.q3.b g1.q3.d
  | 8 => sq1c true g0.q0.a g0.q0.b g0.q2.a g0.q2.b + sq1c true g1.q0.a g1.q0.b g1.q2.a g1.q2.b
  | 9 => sq1c true g0.q1.a g0.q1.b g0.q3.a g0.q3.b + sq1c true g1.q1.a g1.q1.b g1.q3.a g1.q3.b
  | 10 => sq1c true g0.q0.c g0.q0.d g0.q2.c g0.q2.d + sq1c true g1.q0.c g1.q0.d g1.q2.c g1.q2.d
  | 11 => sq1c true g0.q1.c g0.q1.d g0.q3.c g0.q3.d + sq1c true g1.q1.c g1.q1.d g1.q3.c g1.q3.d
  | 12 => sq2cSame2 true g0.q0.a g0.q0.c g0.q1.a g0.q1.c
  | 13 => sq2cSame2 true g0.q2.a g0.q2.c g0.q3.a g0.q3.c
  | 14 => sq2cSame2 true g0.q0.b g0.q0.d g0.q1.b g0.q1.d
  | 15 => sq2cSame2 true g0.q2.b g0.q2.d g0.q3.b g0.q3.d
  | 16 => sq2cSame2 true g0.q0.a g0.q0.b g0.q1.a g0.q1.b
  | 17 => sq2cSame2 true g0.q2.a g0.q2.b g0.q3.a g0.q3.b
  | 18 => sq2cSame2 true g0.q0.c g0.q0.d g0.q1.c g0.q1.d
  | 19 => sq2cSame2 true g0.q2.c g0.q2.d g0.q3.c g0.q3.d
  | 20 => sq2cSame2 true g0.q0.a g0.q0.b g0.q0.c g0.q0.d
  | 21 => sq2cSame2 true g0.q2.a g0.q2.b g0.q2.c g0.q2.d
  | 22 => sq2cSame2 true g0.q1.a g0.q1.b g0.q1.c g0.q1.d
  | 23 => sq2cSame2 true g0.q3.a g0.q3.b g0.q3.c g0.q3.d
  | 24 => sq2cSame2 true g1.q0.a g1.q0.c g1.q1.a g1.q1.c
  | 25 => sq2cSame2 true g1.q2.a g1.q2.c g1.q3.a g1.q3.c
  | 26 => sq2cSame2 true g1.q0.b g1.q0.d g1.q1.b g1.q1.d
  | 27 => sq2cSame2 true g1.q2.b g1.q2.d g1.q3.b g1.q3.d
  | 28 => sq2cSame2 true g1.q0.a g1.q0.b g1.q1.a g1.q1.b
  | 29 => sq2cSame2 true g1.q2.a g1.q2.b g1.q3.a g1.q3.b
  | 30 => sq2cSame2 true g1.q0.c g1.q0.d g1.q1.c g1.q1.d
  | 31 => sq2cSame2 true g1.q2.c g1.q2.d g1.q3.c g1.q3.d
  | 32 => sq2cSame2 true g1.q0.a g1.q0.b g1.q0.c g1.q0.d
  | 33 => sq2cSame2 true g1.q2.a g1.q2.b g1.q2.c g1.q2.d
  | 34 => sq2cSame2 true g1.q1.a g1.q1.b g1.q1.c g1.q1.d
  | 35 => sq2cSame2 true g1.q3.a g1.q3.b g1.q3.c g1.q3.d
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0

lemma k2_03_faceCharge_le (G : Fin 5 → Bits16) (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constTrue16) (F : Fin 40) :
    k2_03_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F ≤ 2 * faceSMin G F := by
  fin_cases F
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q1.a (G 0).q2.a (G 0).q3.a, ← sq1c_swap12 true (G 1).q0.a (G 1).q1.a (G 1).q2.a (G 1).q3.a]; exact q3_1c_bound_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.c (G 0).q1.c (G 0).q2.c (G 0).q3.c, ← sq1c_swap12 true (G 1).q0.c (G 1).q1.c (G 1).q2.c (G 1).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.b (G 0).q1.b (G 0).q2.b (G 0).q3.b, ← sq1c_swap12 true (G 1).q0.b (G 1).q1.b (G 1).q2.b (G 1).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.d (G 0).q1.d (G 0).q2.d (G 0).q3.d, ← sq1c_swap12 true (G 1).q0.d (G 1).q1.d (G 1).q2.d (G 1).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.c (G 0).q2.a (G 0).q2.c, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.c (G 1).q2.a (G 1).q2.c]; exact q3_1c_bound_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.a (G 0).q1.c (G 0).q3.a (G 0).q3.c, ← sq1c_swap12 true (G 1).q1.a (G 1).q1.c (G 1).q3.a (G 1).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.b (G 0).q0.d (G 0).q2.b (G 0).q2.d, ← sq1c_swap12 true (G 1).q0.b (G 1).q0.d (G 1).q2.b (G 1).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.b (G 0).q1.d (G 0).q3.b (G 0).q3.d, ← sq1c_swap12 true (G 1).q1.b (G 1).q1.d (G 1).q3.b (G 1).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.b (G 0).q2.a (G 0).q2.b, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.b (G 1).q2.a (G 1).q2.b]; exact q3_1c_bound_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.a (G 0).q1.b (G 0).q3.a (G 0).q3.b, ← sq1c_swap12 true (G 1).q1.a (G 1).q1.b (G 1).q3.a (G 1).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.c (G 0).q0.d (G 0).q2.c (G 0).q2.d, ← sq1c_swap12 true (G 1).q0.c (G 1).q0.d (G 1).q2.c (G 1).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.c (G 0).q1.d (G 0).q3.c (G 0).q3.d, ← sq1c_swap12 true (G 1).q1.c (G 1).q1.d (G 1).q3.c (G 1).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc2, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k2_03_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp [k2_03_faceCharge5]
  · simp [k2_03_faceCharge5]
  · simp [k2_03_faceCharge5]
  · simp [k2_03_faceCharge5]

private def k2_03_fcP0 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq1c true g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sq1c true g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sq1c true g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sq1c true g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sq1c true g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sq1c true g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sq1c true g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sq1c true g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sq1c true g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sq1c true g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sq1c true g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sq1c true g.q1.c g.q1.d g.q3.c g.q3.d
  | 12 => sq2cSame2 true g.q0.a g.q0.c g.q1.a g.q1.c
  | 13 => sq2cSame2 true g.q2.a g.q2.c g.q3.a g.q3.c
  | 14 => sq2cSame2 true g.q0.b g.q0.d g.q1.b g.q1.d
  | 15 => sq2cSame2 true g.q2.b g.q2.d g.q3.b g.q3.d
  | 16 => sq2cSame2 true g.q0.a g.q0.b g.q1.a g.q1.b
  | 17 => sq2cSame2 true g.q2.a g.q2.b g.q3.a g.q3.b
  | 18 => sq2cSame2 true g.q0.c g.q0.d g.q1.c g.q1.d
  | 19 => sq2cSame2 true g.q2.c g.q2.d g.q3.c g.q3.d
  | 20 => sq2cSame2 true g.q0.a g.q0.b g.q0.c g.q0.d
  | 21 => sq2cSame2 true g.q2.a g.q2.b g.q2.c g.q2.d
  | 22 => sq2cSame2 true g.q1.a g.q1.b g.q1.c g.q1.d
  | 23 => sq2cSame2 true g.q3.a g.q3.b g.q3.c g.q3.d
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
private def k2_03_fcP1 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sq1c true g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sq1c true g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sq1c true g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sq1c true g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sq1c true g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sq1c true g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sq1c true g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sq1c true g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sq1c true g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sq1c true g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sq1c true g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sq1c true g.q1.c g.q1.d g.q3.c g.q3.d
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
  | 24 => sq2cSame2 true g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sq2cSame2 true g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sq2cSame2 true g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sq2cSame2 true g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sq2cSame2 true g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sq2cSame2 true g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sq2cSame2 true g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sq2cSame2 true g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => sq2cSame2 true g.q0.a g.q0.b g.q0.c g.q0.d
  | 33 => sq2cSame2 true g.q2.a g.q2.b g.q2.c g.q2.d
  | 34 => sq2cSame2 true g.q1.a g.q1.b g.q1.c g.q1.d
  | 35 => sq2cSame2 true g.q3.a g.q3.b g.q3.c g.q3.d
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0
private lemma k2_03_faceCharge5_split (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) :
    k2_03_faceCharge5 g0 g1 g2 g3 g4 F = k2_03_fcP0 g0 F + k2_03_fcP1 g1 F := by
  fin_cases F <;> simp only [k2_03_faceCharge5, k2_03_fcP0, k2_03_fcP1, Nat.add_zero, Nat.zero_add]

private lemma k2_03_sum_fcP0 (g : Bits16) :
    (∑ F : Fin 40, k2_03_fcP0 g F) + 3 * pop16 g = k2_03_W g := by
  rw [sum_fin40]
  unfold k2_03_fcP0 k2_03_W k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 pop16
  dsimp only
  simp only [Nat.mul_add, Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma k2_03_sum_fcP1 (g : Bits16) :
    (∑ F : Fin 40, k2_03_fcP1 g F) + 3 * pop16 g = k2_03_W g := by
  rw [sum_fin40]
  unfold k2_03_fcP1 k2_03_W k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 pop16
  dsimp only
  simp only [Nat.mul_add, Nat.add_zero, Nat.zero_add]
  ac_rfl

set_option maxHeartbeats 800000 in
lemma k2_03_sum_charge_and_e5 (G : Fin 5 → Bits16)
    (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constTrue16) :
    k2_03_W (G 0) + k2_03_W (G 1) ≤ (∑ F : Fin 40, k2_03_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) + 2 * totalE5 G := by
  have hve : 3 * (pop16 (G 0) + pop16 (G 1)) ≤ 2 * totalE5 G := by
    unfold totalE5; rw [sum_fin32]
    unfold vertexDeg pop16 popN4; dsimp only
    simp only [ite_bool_eq_toNat]
    simp only [hc2, hc3, hc4, constTrue16, Bits16.toRaw, N4.xorPar, xF, Bool.false_eq_true, ↓reduceIte]
    dsimp only
    simp only [Bool.not_true, Bool.not_false, Bool.not_not, Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.zero_add]
    have hodd : ∀ a b : Bool, a.toNat + b.toNat ≤ 2 * e5 (a.toNat + b.toNat + 1 + 1 + 1) := by intro a b; cases a <;> cases b <;> decide
    have heven : ∀ a b : Bool, 2 * (a.toNat + b.toNat) ≤ 2 * e5 ((!a).toNat + (!b).toNat) := by intro a b; cases a <;> cases b <;> decide
    have hv0 := heven (G 0).q0.a (G 1).q0.a
    have hv1 := hodd (G 0).q0.b (G 1).q0.b
    have hv2 := hodd (G 0).q0.c (G 1).q0.c
    have hv3 := heven (G 0).q0.d (G 1).q0.d
    have hv4 := hodd (G 0).q1.a (G 1).q1.a
    have hv5 := heven (G 0).q1.b (G 1).q1.b
    have hv6 := heven (G 0).q1.c (G 1).q1.c
    have hv7 := hodd (G 0).q1.d (G 1).q1.d
    have hv8 := hodd (G 0).q2.a (G 1).q0.a
    have hv9 := heven (G 0).q2.b (G 1).q0.b
    have hv10 := heven (G 0).q2.c (G 1).q0.c
    have hv11 := hodd (G 0).q2.d (G 1).q0.d
    have hv12 := heven (G 0).q3.a (G 1).q1.a
    have hv13 := hodd (G 0).q3.b (G 1).q1.b
    have hv14 := hodd (G 0).q3.c (G 1).q1.c
    have hv15 := heven (G 0).q3.d (G 1).q1.d
    have hv16 := hodd (G 0).q0.a (G 1).q2.a
    have hv17 := heven (G 0).q0.b (G 1).q2.b
    have hv18 := heven (G 0).q0.c (G 1).q2.c
    have hv19 := hodd (G 0).q0.d (G 1).q2.d
    have hv20 := heven (G 0).q1.a (G 1).q3.a
    have hv21 := hodd (G 0).q1.b (G 1).q3.b
    have hv22 := hodd (G 0).q1.c (G 1).q3.c
    have hv23 := heven (G 0).q1.d (G 1).q3.d
    have hv24 := heven (G 0).q2.a (G 1).q2.a
    have hv25 := hodd (G 0).q2.b (G 1).q2.b
    have hv26 := hodd (G 0).q2.c (G 1).q2.c
    have hv27 := heven (G 0).q2.d (G 1).q2.d
    have hv28 := hodd (G 0).q3.a (G 1).q3.a
    have hv29 := heven (G 0).q3.b (G 1).q3.b
    have hv30 := heven (G 0).q3.c (G 1).q3.c
    have hv31 := hodd (G 0).q3.d (G 1).q3.d
    linarith
  have hfc : (∑ F : Fin 40, k2_03_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) + 3 * (pop16 (G 0) + pop16 (G 1)) = k2_03_W (G 0) + k2_03_W (G 1) := by
    have h0 := k2_03_sum_fcP0 (G 0)
    have h1 := k2_03_sum_fcP1 (G 1)
    have hsp : (∑ F : Fin 40, k2_03_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) =
        (∑ F : Fin 40, k2_03_fcP0 (G 0) F) + (∑ F : Fin 40, k2_03_fcP1 (G 1) F) := by
      simp only [k2_03_faceCharge5_split, Finset.sum_add_distrib]
    omega
  omega

lemma k2_03_W_sum_le (G : Fin 5 → Bits16)
    (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constTrue16) :
    k2_03_W (G 0) + k2_03_W (G 1) ≤ 2 * (totalSMin G + totalE5 G) := by
  have h1 := k2_03_sum_charge_and_e5 G hc2 hc3 hc4
  have h2 : (∑ F : Fin 40, k2_03_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) ≤ 2 * totalSMin G := by
    unfold totalSMin; rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun F _ => k2_03_faceCharge_le G hc2 hc3 hc4 F)
  omega

def k2_03_cands : List (ℕ × Bits16) := [
  (15,⟨x1,x0,x0,x0⟩), (15,⟨x2,x0,x0,x0⟩), (15,⟨x4,x0,x0,x0⟩), (15,⟨x8,x0,x0,x0⟩), (15,⟨x0,x1,x0,x0⟩), (15,⟨x0,x2,x0,x0⟩), (15,⟨x0,x4,x0,x0⟩), (15,⟨x0,x8,x0,x0⟩),
  (15,⟨x0,x0,x1,x0⟩), (15,⟨x0,x0,x2,x0⟩), (15,⟨x0,x0,x4,x0⟩), (15,⟨x0,x0,x8,x0⟩), (15,⟨x0,x0,x0,x1⟩), (15,⟨x0,x0,x0,x2⟩), (15,⟨x0,x0,x0,x4⟩), (15,⟨x0,x0,x0,x8⟩),
  (21,⟨x1,x0,x1,x0⟩), (21,⟨x2,x0,x2,x0⟩), (21,⟨x4,x0,x4,x0⟩), (21,⟨x8,x0,x8,x0⟩), (21,⟨x0,x1,x0,x1⟩), (21,⟨x0,x2,x0,x2⟩), (21,⟨x0,x4,x0,x4⟩), (21,⟨x0,x8,x0,x8⟩),
  (27,⟨x3,x0,x0,x0⟩), (27,⟨x5,x0,x0,x0⟩), (27,⟨xA,x0,x0,x0⟩), (27,⟨xC,x0,x0,x0⟩), (27,⟨x1,x1,x0,x0⟩), (27,⟨x2,x2,x0,x0⟩), (27,⟨x0,x3,x0,x0⟩), (27,⟨x4,x4,x0,x0⟩),
  (27,⟨x0,x5,x0,x0⟩), (27,⟨x8,x8,x0,x0⟩), (27,⟨x0,xA,x0,x0⟩), (27,⟨x0,xC,x0,x0⟩), (27,⟨x0,x0,x3,x0⟩), (27,⟨x0,x0,x5,x0⟩), (27,⟨x0,x0,xA,x0⟩), (27,⟨x0,x0,xC,x0⟩),
  (27,⟨x0,x0,x1,x1⟩), (27,⟨x0,x0,x2,x2⟩), (27,⟨x0,x0,x0,x3⟩), (27,⟨x0,x0,x4,x4⟩), (27,⟨x0,x0,x0,x5⟩), (27,⟨x0,x0,x8,x8⟩), (27,⟨x0,x0,x0,xA⟩), (27,⟨x0,x0,x0,xC⟩),
  (30,⟨x8,x1,x0,x0⟩), (30,⟨x4,x2,x0,x0⟩), (30,⟨x2,x4,x0,x0⟩), (30,⟨x1,x8,x0,x0⟩), (30,⟨x8,x0,x1,x0⟩), (30,⟨x0,x2,x1,x0⟩), (30,⟨x0,x4,x1,x0⟩), (30,⟨x0,x8,x1,x0⟩),
  (30,⟨x4,x0,x2,x0⟩), (30,⟨x0,x1,x2,x0⟩), (30,⟨x0,x4,x2,x0⟩), (30,⟨x0,x8,x2,x0⟩), (30,⟨x2,x0,x4,x0⟩), (30,⟨x0,x1,x4,x0⟩), (30,⟨x0,x2,x4,x0⟩), (30,⟨x0,x8,x4,x0⟩),
  (30,⟨x1,x0,x8,x0⟩), (30,⟨x0,x1,x8,x0⟩), (30,⟨x0,x2,x8,x0⟩), (30,⟨x0,x4,x8,x0⟩), (30,⟨x2,x0,x0,x1⟩), (30,⟨x4,x0,x0,x1⟩), (30,⟨x8,x0,x0,x1⟩), (30,⟨x0,x8,x0,x1⟩),
  (30,⟨x0,x0,x8,x1⟩), (30,⟨x1,x0,x0,x2⟩), (30,⟨x4,x0,x0,x2⟩), (30,⟨x8,x0,x0,x2⟩), (30,⟨x0,x4,x0,x2⟩), (30,⟨x0,x0,x4,x2⟩), (30,⟨x1,x0,x0,x4⟩), (30,⟨x2,x0,x0,x4⟩),
  (30,⟨x8,x0,x0,x4⟩), (30,⟨x0,x2,x0,x4⟩), (30,⟨x0,x0,x2,x4⟩), (30,⟨x1,x0,x0,x8⟩), (30,⟨x2,x0,x0,x8⟩), (30,⟨x4,x0,x0,x8⟩), (30,⟨x0,x1,x0,x8⟩), (30,⟨x0,x0,x1,x8⟩),
  (35,⟨x2,x0,x1,x0⟩), (35,⟨x4,x0,x1,x0⟩), (35,⟨x0,x1,x1,x0⟩), (35,⟨x1,x0,x2,x0⟩), (35,⟨x8,x0,x2,x0⟩), (35,⟨x0,x2,x2,x0⟩), (35,⟨x1,x0,x4,x0⟩), (35,⟨x8,x0,x4,x0⟩),
  (35,⟨x0,x4,x4,x0⟩), (35,⟨x2,x0,x8,x0⟩), (35,⟨x4,x0,x8,x0⟩), (35,⟨x0,x8,x8,x0⟩), (35,⟨x1,x0,x0,x1⟩), (35,⟨x0,x2,x0,x1⟩), (35,⟨x0,x4,x0,x1⟩), (35,⟨x2,x0,x0,x2⟩),
  (35,⟨x0,x1,x0,x2⟩), (35,⟨x0,x8,x0,x2⟩), (35,⟨x4,x0,x0,x4⟩), (35,⟨x0,x1,x0,x4⟩), (35,⟨x0,x8,x0,x4⟩), (35,⟨x8,x0,x0,x8⟩), (35,⟨x0,x2,x0,x8⟩), (35,⟨x0,x4,x0,x8⟩),
  (36,⟨xF,xF,x0,x0⟩), (36,⟨x3,x0,x1,x0⟩), (36,⟨x5,x0,x1,x0⟩), (36,⟨x1,x1,x1,x0⟩), (36,⟨x1,x8,x1,x0⟩), (36,⟨x3,x0,x2,x0⟩), (36,⟨xA,x0,x2,x0⟩), (36,⟨x2,x2,x2,x0⟩),
  (36,⟨x2,x4,x2,x0⟩), (36,⟨x1,x0,x3,x0⟩), (36,⟨x2,x0,x3,x0⟩), (36,⟨x5,x0,x4,x0⟩), (36,⟨xC,x0,x4,x0⟩), (36,⟨x4,x2,x4,x0⟩), (36,⟨x4,x4,x4,x0⟩), (36,⟨x1,x0,x5,x0⟩),
  (36,⟨x4,x0,x5,x0⟩), (36,⟨xA,x0,x8,x0⟩), (36,⟨xC,x0,x8,x0⟩), (36,⟨x8,x1,x8,x0⟩), (36,⟨x8,x8,x8,x0⟩), (36,⟨x2,x0,xA,x0⟩), (36,⟨x8,x0,xA,x0⟩), (36,⟨x4,x0,xC,x0⟩),
  (36,⟨x8,x0,xC,x0⟩), (36,⟨x1,x1,x0,x1⟩), (36,⟨x8,x1,x0,x1⟩), (36,⟨x0,x3,x0,x1⟩), (36,⟨x0,x5,x0,x1⟩), (36,⟨x1,x0,x1,x1⟩), (36,⟨x0,x1,x1,x1⟩), (36,⟨x8,x0,x8,x1⟩),
  (36,⟨x0,x1,x8,x1⟩), (36,⟨x2,x2,x0,x2⟩), (36,⟨x4,x2,x0,x2⟩), (36,⟨x0,x3,x0,x2⟩), (36,⟨x0,xA,x0,x2⟩), (36,⟨x2,x0,x2,x2⟩), (36,⟨x0,x2,x2,x2⟩), (36,⟨x4,x0,x4,x2⟩),
  (36,⟨x0,x2,x4,x2⟩), (36,⟨x0,x1,x0,x3⟩), (36,⟨x0,x2,x0,x3⟩), (36,⟨x2,x4,x0,x4⟩), (36,⟨x4,x4,x0,x4⟩), (36,⟨x0,x5,x0,x4⟩), (36,⟨x0,xC,x0,x4⟩), (36,⟨x2,x0,x2,x4⟩),
  (36,⟨x0,x4,x2,x4⟩), (36,⟨x4,x0,x4,x4⟩), (36,⟨x0,x4,x4,x4⟩), (36,⟨x0,x1,x0,x5⟩), (36,⟨x0,x4,x0,x5⟩), (36,⟨x1,x8,x0,x8⟩), (36,⟨x8,x8,x0,x8⟩), (36,⟨x0,xA,x0,x8⟩),
  (36,⟨x0,xC,x0,x8⟩), (36,⟨x1,x0,x1,x8⟩), (36,⟨x0,x8,x1,x8⟩), (36,⟨x8,x0,x8,x8⟩), (36,⟨x0,x8,x8,x8⟩), (36,⟨x0,x2,x0,xA⟩), (36,⟨x0,x8,x0,xA⟩), (36,⟨x0,x4,x0,xC⟩),
  (36,⟨x0,x8,x0,xC⟩), (36,⟨x0,x0,xF,xF⟩), (38,⟨x6,x0,x0,x0⟩), (38,⟨x9,x0,x0,x0⟩), (38,⟨x2,x1,x0,x0⟩), (38,⟨x4,x1,x0,x0⟩), (38,⟨x1,x2,x0,x0⟩), (38,⟨x8,x2,x0,x0⟩),
  (38,⟨x1,x4,x0,x0⟩), (38,⟨x8,x4,x0,x0⟩), (38,⟨x0,x6,x0,x0⟩), (38,⟨x2,x8,x0,x0⟩), (38,⟨x4,x8,x0,x0⟩), (38,⟨x0,x9,x0,x0⟩), (38,⟨x0,x0,x6,x0⟩), (38,⟨x0,x0,x9,x0⟩),
  (38,⟨x0,x0,x2,x1⟩), (38,⟨x0,x0,x4,x1⟩), (38,⟨x0,x0,x1,x2⟩), (38,⟨x0,x0,x8,x2⟩), (38,⟨x0,x0,x1,x4⟩), (38,⟨x0,x0,x8,x4⟩), (38,⟨x0,x0,x0,x6⟩), (38,⟨x0,x0,x2,x8⟩),
  (38,⟨x0,x0,x4,x8⟩), (38,⟨x0,x0,x0,x9⟩), (39,⟨x7,x0,x0,x0⟩), (39,⟨xB,x0,x0,x0⟩), (39,⟨xD,x0,x0,x0⟩), (39,⟨xE,x0,x0,x0⟩), (39,⟨x3,x1,x0,x0⟩), (39,⟨x5,x1,x0,x0⟩),
  (39,⟨x3,x2,x0,x0⟩), (39,⟨xA,x2,x0,x0⟩), (39,⟨x1,x3,x0,x0⟩), (39,⟨x2,x3,x0,x0⟩), (39,⟨x5,x4,x0,x0⟩), (39,⟨xC,x4,x0,x0⟩), (39,⟨x1,x5,x0,x0⟩), (39,⟨x4,x5,x0,x0⟩),
  (39,⟨x0,x7,x0,x0⟩), (39,⟨xA,x8,x0,x0⟩), (39,⟨xC,x8,x0,x0⟩), (39,⟨x2,xA,x0,x0⟩), (39,⟨x8,xA,x0,x0⟩), (39,⟨x0,xB,x0,x0⟩), (39,⟨x4,xC,x0,x0⟩), (39,⟨x8,xC,x0,x0⟩),
  (39,⟨x0,xD,x0,x0⟩), (39,⟨x0,xE,x0,x0⟩), (39,⟨x0,x0,x7,x0⟩), (39,⟨x0,x0,xB,x0⟩), (39,⟨x0,x0,xD,x0⟩), (39,⟨x0,x0,xE,x0⟩), (39,⟨x0,x0,x3,x1⟩), (39,⟨x0,x0,x5,x1⟩),
  (39,⟨x0,x0,x3,x2⟩), (39,⟨x0,x0,xA,x2⟩), (39,⟨x0,x0,x1,x3⟩), (39,⟨x0,x0,x2,x3⟩), (39,⟨x0,x0,x5,x4⟩), (39,⟨x0,x0,xC,x4⟩), (39,⟨x0,x0,x1,x5⟩), (39,⟨x0,x0,x4,x5⟩),
  (39,⟨x0,x0,x0,x7⟩), (39,⟨x0,x0,xA,x8⟩), (39,⟨x0,x0,xC,x8⟩), (39,⟨x0,x0,x2,xA⟩), (39,⟨x0,x0,x8,xA⟩), (39,⟨x0,x0,x0,xB⟩), (39,⟨x0,x0,x4,xC⟩), (39,⟨x0,x0,x8,xC⟩),
  (39,⟨x0,x0,x0,xD⟩), (39,⟨x0,x0,x0,xE⟩), (40,⟨xF,x0,x0,x0⟩), (40,⟨x3,x3,x0,x0⟩), (40,⟨x5,x5,x0,x0⟩), (40,⟨xA,xA,x0,x0⟩), (40,⟨xC,xC,x0,x0⟩), (40,⟨x0,xF,x0,x0⟩),
  (40,⟨x3,x0,x3,x0⟩), (40,⟨x5,x0,x5,x0⟩), (40,⟨xA,x0,xA,x0⟩), (40,⟨xC,x0,xC,x0⟩), (40,⟨x0,x0,xF,x0⟩), (40,⟨x1,x1,x1,x1⟩), (40,⟨x2,x2,x2,x2⟩), (40,⟨x0,x3,x0,x3⟩),
  (40,⟨x0,x0,x3,x3⟩), (40,⟨x4,x4,x4,x4⟩), (40,⟨x0,x5,x0,x5⟩), (40,⟨x0,x0,x5,x5⟩), (40,⟨x8,x8,x8,x8⟩), (40,⟨x0,xA,x0,xA⟩), (40,⟨x0,x0,xA,xA⟩), (40,⟨x0,xC,x0,xC⟩),
  (40,⟨x0,x0,xC,xC⟩), (40,⟨x0,x0,x0,xF⟩), (42,⟨x8,x8,x1,x0⟩), (42,⟨x0,xA,x1,x0⟩), (42,⟨x0,xC,x1,x0⟩), (42,⟨x4,x4,x2,x0⟩), (42,⟨x0,x5,x2,x0⟩), (42,⟨x0,xC,x2,x0⟩),
  (42,⟨x0,x4,x3,x0⟩), (42,⟨x0,x8,x3,x0⟩), (42,⟨x2,x2,x4,x0⟩), (42,⟨x0,x3,x4,x0⟩), (42,⟨x0,xA,x4,x0⟩), (42,⟨x0,x2,x5,x0⟩), (42,⟨x0,x8,x5,x0⟩), (42,⟨x1,x1,x8,x0⟩),
  (42,⟨x0,x3,x8,x0⟩), (42,⟨x0,x5,x8,x0⟩), (42,⟨x0,x1,xA,x0⟩), (42,⟨x0,x4,xA,x0⟩), (42,⟨x0,x1,xC,x0⟩), (42,⟨x0,x2,xC,x0⟩), (42,⟨xA,x0,x0,x1⟩), (42,⟨xC,x0,x0,x1⟩),
  (42,⟨x8,x8,x0,x1⟩), (42,⟨x8,x0,x1,x1⟩), (42,⟨x0,x8,x1,x1⟩), (42,⟨x8,x1,x8,x1⟩), (42,⟨x5,x0,x0,x2⟩), (42,⟨xC,x0,x0,x2⟩), (42,⟨x4,x4,x0,x2⟩), (42,⟨x4,x0,x2,x2⟩),
  (42,⟨x0,x4,x2,x2⟩), (42,⟨x4,x2,x4,x2⟩), (42,⟨x4,x0,x0,x3⟩), (42,⟨x8,x0,x0,x3⟩), (42,⟨x3,x0,x0,x4⟩), (42,⟨xA,x0,x0,x4⟩), (42,⟨x2,x2,x0,x4⟩), (42,⟨x2,x4,x2,x4⟩),
  (42,⟨x2,x0,x4,x4⟩), (42,⟨x0,x2,x4,x4⟩), (42,⟨x2,x0,x0,x5⟩), (42,⟨x8,x0,x0,x5⟩), (42,⟨x3,x0,x0,x8⟩), (42,⟨x5,x0,x0,x8⟩), (42,⟨x1,x1,x0,x8⟩), (42,⟨x1,x8,x1,x8⟩),
  (42,⟨x1,x0,x8,x8⟩), (42,⟨x0,x1,x8,x8⟩), (42,⟨x1,x0,x0,xA⟩), (42,⟨x4,x0,x0,xA⟩), (42,⟨x1,x0,x0,xC⟩), (42,⟨x2,x0,x0,xC⟩), (44,⟨x9,x0,x1,x0⟩), (44,⟨x1,x2,x1,x0⟩),
  (44,⟨x1,x4,x1,x0⟩), (44,⟨x6,x0,x2,x0⟩), (44,⟨x2,x1,x2,x0⟩), (44,⟨x2,x8,x2,x0⟩), (44,⟨x6,x0,x4,x0⟩), (44,⟨x4,x1,x4,x0⟩), (44,⟨x4,x8,x4,x0⟩), (44,⟨x2,x0,x6,x0⟩),
  (44,⟨x4,x0,x6,x0⟩), (44,⟨x9,x0,x8,x0⟩), (44,⟨x8,x2,x8,x0⟩), (44,⟨x8,x4,x8,x0⟩), (44,⟨x1,x0,x9,x0⟩), (44,⟨x8,x0,x9,x0⟩), (44,⟨x2,x1,x0,x1⟩), (44,⟨x4,x1,x0,x1⟩),
  (44,⟨x0,x9,x0,x1⟩), (44,⟨x2,x0,x2,x1⟩), (44,⟨x0,x1,x2,x1⟩), (44,⟨x4,x0,x4,x1⟩), (44,⟨x0,x1,x4,x1⟩), (44,⟨x1,x2,x0,x2⟩), (44,⟨x8,x2,x0,x2⟩), (44,⟨x0,x6,x0,x2⟩),
  (44,⟨x1,x0,x1,x2⟩), (44,⟨x0,x2,x1,x2⟩), (44,⟨x8,x0,x8,x2⟩), (44,⟨x0,x2,x8,x2⟩), (44,⟨x1,x4,x0,x4⟩), (44,⟨x8,x4,x0,x4⟩), (44,⟨x0,x6,x0,x4⟩), (44,⟨x1,x0,x1,x4⟩),
  (44,⟨x0,x4,x1,x4⟩), (44,⟨x8,x0,x8,x4⟩), (44,⟨x0,x4,x8,x4⟩), (44,⟨x0,x2,x0,x6⟩), (44,⟨x0,x4,x0,x6⟩), (44,⟨x2,x8,x0,x8⟩), (44,⟨x4,x8,x0,x8⟩), (44,⟨x0,x9,x0,x8⟩),
  (44,⟨x2,x0,x2,x8⟩), (44,⟨x0,x8,x2,x8⟩), (44,⟨x4,x0,x4,x8⟩), (44,⟨x0,x8,x4,x8⟩), (44,⟨x0,x1,x0,x9⟩), (44,⟨x0,x8,x0,x9⟩)
]

def k2_03_trie : Trie16 := Trie16.ofList k2_03_cands
private lemma k2_03_bb_0 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x0 = true := by decide
private lemma k2_03_bb_1 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x1 = true := by decide
private lemma k2_03_bb_2 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x2 = true := by decide
private lemma k2_03_bb_3 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x3 = true := by decide
private lemma k2_03_bb_4 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x4 = true := by decide
private lemma k2_03_bb_5 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x5 = true := by decide
private lemma k2_03_bb_6 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x6 = true := by decide
private lemma k2_03_bb_7 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x7 = true := by decide
private lemma k2_03_bb_8 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x8 = true := by decide
private lemma k2_03_bb_9 : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie x9 = true := by decide
private lemma k2_03_bb_A : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie xA = true := by decide
private lemma k2_03_bb_B : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie xB = true := by decide
private lemma k2_03_bb_C : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie xC = true := by decide
private lemma k2_03_bb_D : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie xD = true := by decide
private lemma k2_03_bb_E : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie xE = true := by decide
private lemma k2_03_bb_F : bbCheckQ0 k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_trie xF = true := by decide
lemma k2_03_cands_complete (g : Bits16) (hnc : isConst16 g = false) (hle : k2_03_W g ≤ 45) :
    ∃ w, (w, g) ∈ k2_03_cands := by
  apply bbCheckQ0_sound k2_03_ws0 k2_03_ws1 k2_03_ws2 k2_03_ws3 45 k2_03_cands ?_ g hnc hle
  intro q0; rcases q0 with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact k2_03_bb_0
  · exact k2_03_bb_8
  · exact k2_03_bb_4
  · exact k2_03_bb_C
  · exact k2_03_bb_2
  · exact k2_03_bb_A
  · exact k2_03_bb_6
  · exact k2_03_bb_E
  · exact k2_03_bb_1
  · exact k2_03_bb_9
  · exact k2_03_bb_5
  · exact k2_03_bb_D
  · exact k2_03_bb_3
  · exact k2_03_bb_B
  · exact k2_03_bb_7
  · exact k2_03_bb_F
lemma k2_03_cands_sorted : isSortedCand k2_03_cands = true := by decide
lemma k2_03_cands_W_ok : k2_03_cands.all (fun p => p.1 == k2_03_W p.2) = true := by decide
lemma k2_03_cands_mem_W {w : ℕ} {g : Bits16} (h : (w, g) ∈ k2_03_cands) : w = k2_03_W g := by
  have := List.all_eq_true.mp k2_03_cands_W_ok (w, g) h; simpa [beq_iff_eq] using this

def k2_03_reps : List Bits16 := [⟨x1,x0,x0,x0⟩, ⟨x1,x0,x1,x0⟩, ⟨x3,x0,x0,x0⟩, ⟨x5,x0,x0,x0⟩, ⟨x1,x1,x0,x0⟩, ⟨x8,x1,x0,x0⟩, ⟨x8,x0,x1,x0⟩, ⟨x0,x2,x1,x0⟩, ⟨x0,x4,x1,x0⟩, ⟨x0,x8,x1,x0⟩]
def k2_03_inRepsZ2 (g : Bits16) : Bool :=
  allQ4 fun f0 f1 f2 f3 =>
    let g1 := if f0 then flipBit0 g else g
    let g2 := if f1 then flipBit1 g1 else g1
    let g3 := if f2 then flipBit2 g2 else g2
    let g4 := if f3 then flipBit3 g3 else g3
    !(k2_03_reps.contains g4)
private lemma k2_03_z2_ok : checkAllSorted 30 (fun p => !(k2_03_inRepsZ2 p.2)) k2_03_cands = true := by decide
lemma k2_03_exists_z2_rep (g : Bits16) (hnc : isConst16 g = false) (hle : k2_03_W g ≤ 30) :
    ∃ f0 f1 f2 f3 : Bool,
      (let g1 := if f0 then flipBit0 g else g;
       let g2 := if f1 then flipBit1 g1 else g1;
       let g3 := if f2 then flipBit2 g2 else g2;
       if f3 then flipBit3 g3 else g3) ∈ k2_03_reps := by
  rcases k2_03_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k2_03_cands_mem_W hmem
  have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_z2_ok hmem (by dsimp; omega)
  simp only [Bool.not_eq_true'] at hchk
  by_contra hnone
  have hall : k2_03_inRepsZ2 g = true := by
    unfold k2_03_inRepsZ2
    have h4 : ∀ (P : Bool → Bool → Bool → Bool → Bool), (∀ a b c d, P a b c d = true) → allQ4 P = true := by
      intro P h; unfold allQ4 allQ3 allQ2 allQ1; simp only [h, Bool.and_self]
    exact h4 _ (fun f0 f1 f2 f3 => by
      dsimp only
      cases hc : k2_03_reps.contains _
      · rfl
      · exfalso; exact hnone ⟨f0, f1, f2, f3, List.contains_iff_mem.mp hc⟩)
  rw [hall] at hchk; cases hchk

private lemma k2_03_cands_ge_min : k2_03_cands.all (fun p => Nat.ble 15 p.1) = true := by decide
lemma k2_03_min_W (g : Bits16) (hnc : isConst16 g = false) (hle : k2_03_W g ≤ 30) : 15 ≤ k2_03_W g := by
  rcases k2_03_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k2_03_cands_mem_W hmem
  have hge := List.all_eq_true.mp k2_03_cands_ge_min (w, g) hmem
  simp only [Nat.ble_eq] at hge; omega

private lemma k2_03_rep_0_ok :
    checkAllSorted 45 (fun p1 => !Nat.ble 15 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x1,x0,x0,x0⟩ p1.2) k2_03_cands = true := by
  decide
private lemma k2_03_rep_1_ok :
    checkAllSorted 39 (fun p1 => !Nat.ble 21 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x1,x0,x1,x0⟩ p1.2) k2_03_cands = true := by
  decide
private lemma k2_03_rep_2_ok :
    checkAllSorted 33 (fun p1 => !Nat.ble 27 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x3,x0,x0,x0⟩ p1.2) k2_03_cands = true := by
  decide
private lemma k2_03_rep_3_ok :
    checkAllSorted 33 (fun p1 => !Nat.ble 27 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x5,x0,x0,x0⟩ p1.2) k2_03_cands = true := by
  decide
private lemma k2_03_rep_4_ok :
    checkAllSorted 33 (fun p1 => !Nat.ble 27 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x1,x1,x0,x0⟩ p1.2) k2_03_cands = true := by
  decide
private lemma k2_03_rep_5_ok :
    checkAllSorted 30 (fun p1 => !Nat.ble 30 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x8,x1,x0,x0⟩ p1.2) k2_03_cands = true := by
  decide
private lemma k2_03_rep_6_ok :
    checkAllSorted 30 (fun p1 => !Nat.ble 30 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x8,x0,x1,x0⟩ p1.2) k2_03_cands = true := by
  decide
private lemma k2_03_rep_7_ok :
    checkAllSorted 30 (fun p1 => !Nat.ble 30 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x0,x2,x1,x0⟩ p1.2) k2_03_cands = true := by
  decide
private lemma k2_03_rep_8_ok :
    checkAllSorted 30 (fun p1 => !Nat.ble 30 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x0,x4,x1,x0⟩ p1.2) k2_03_cands = true := by
  decide
private lemma k2_03_rep_9_ok :
    checkAllSorted 30 (fun p1 => !Nat.ble 30 p1.1 || checkPairK2 constTrue16 constTrue16 constTrue16 ⟨x0,x8,x1,x0⟩ p1.2) k2_03_cands = true := by
  decide

theorem case_k2_03_defect_ge_31 (G : Fin 5 → Bits16)
    (h0 : isConst16 (G 0) = false) (h1 : isConst16 (G 1) = false)
    (hc2 : G 2 = constTrue16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constTrue16)
    (hord : k2_03_W (G 0) ≤ k2_03_W (G 1)) :
    31 ≤ totalCoupledDefect G := by
  have hsum := k2_03_W_sum_le G hc2 hc3 hc4
  by_cases hbig : 61 ≤ k2_03_W (G 0) + k2_03_W (G 1)
  · unfold totalCoupledDefect; omega
  · have hle0 : k2_03_W (G 0) ≤ 30 := by omega
    rcases k2_03_exists_z2_rep (G 0) h0 hle0 with ⟨f0, f1, f2, f3, hrep⟩
    set G' := applyZ2 f0 f1 f2 f3 G
    rw [← totalCoupledDefect_applyZ2 f0 f1 f2 f3 G]
    change 31 ≤ totalCoupledDefect G'
    have hW_inv : ∀ p : Fin 5, k2_03_W (G' p) = k2_03_W (G p) :=
      applyZ2_inv f0 f1 f2 f3 G k2_03_W k2_03_W_flipBit0 k2_03_W_flipBit1 k2_03_W_flipBit2 k2_03_W_flipBit3
    have hnc_inv : ∀ p : Fin 5, isConst16 (G' p) = isConst16 (G p) :=
      applyZ2_inv f0 f1 f2 f3 G isConst16 isConst16_flipBit0 isConst16_flipBit1 isConst16_flipBit2 isConst16_flipBit3
    have hc2' : G' 2 = constTrue16 := applyZ2_constTrue f0 f1 f2 f3 G 2 hc2
    have hc3' : G' 3 = constTrue16 := applyZ2_constTrue f0 f1 f2 f3 G 3 hc3
    have hc4' : G' 4 = constTrue16 := applyZ2_constTrue f0 f1 f2 f3 G 4 hc4
    have hG'0 : G' 0 ∈ k2_03_reps := by dsimp only [G']; rw [applyZ2_zero]; exact hrep
    have hmin0 : 15 ≤ k2_03_W (G' 0) := by rw [hW_inv 0]; exact k2_03_min_W (G 0) h0 hle0
    have hle1 : k2_03_W (G' 1) ≤ 45 := by rw [hW_inv 1]; have := hW_inv 0; omega
    have hnc1' : isConst16 (G' 1) = false := by rw [hnc_inv 1]; exact h1
    rcases k2_03_cands_complete (G' 1) hnc1' hle1 with ⟨w1, hmem1⟩
    have hw1 := k2_03_cands_mem_W hmem1
    have hW0_le_W1 : k2_03_W (G' 0) ≤ k2_03_W (G' 1) := by rw [hW_inv 0, hW_inv 1]; exact hord
    have hW_sum_le : k2_03_W (G' 0) + k2_03_W (G' 1) ≤ 60 := by rw [hW_inv 0, hW_inv 1]; omega
    rw [← mkG5_eta G', hc2', hc3', hc4']
    simp only [k2_03_reps, List.mem_cons, List.not_mem_nil, or_false] at hG'0
    rcases hG'0 with hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x1,x0,x0,x0⟩ = 15 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_0_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 15 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x1,x0,x0,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x1,x0,x1,x0⟩ = 21 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_1_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 21 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x1,x0,x1,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x3,x0,x0,x0⟩ = 27 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_2_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 27 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x3,x0,x0,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x5,x0,x0,x0⟩ = 27 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_3_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 27 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x5,x0,x0,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x1,x1,x0,x0⟩ = 27 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_4_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 27 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x1,x1,x0,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x8,x1,x0,x0⟩ = 30 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_5_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 30 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x8,x1,x0,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x8,x0,x1,x0⟩ = 30 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_6_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 30 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x8,x0,x1,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x0,x2,x1,x0⟩ = 30 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_7_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 30 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x0,x2,x1,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x0,x4,x1,x0⟩ = 30 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_8_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 30 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x0,x4,x1,x0⟩ (G' 1) hok
    · rw [hG'0] at hW0_le_W1 hW_sum_le ⊢
      have hw0_val : k2_03_W ⟨x0,x8,x1,x0⟩ = 30 := by decide
      rw [hw0_val] at hW0_le_W1 hW_sum_le
      have hchk := checkAllSorted_sound k2_03_cands_sorted k2_03_rep_9_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hok
      · exfalso; dsimp only at hlt; have hle_t : Nat.ble 30 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt; cases hlt
      · exact checkPairK2_sound constTrue16 constTrue16 constTrue16 ⟨x0,x8,x1,x0⟩ (G' 1) hok

end NashM5
