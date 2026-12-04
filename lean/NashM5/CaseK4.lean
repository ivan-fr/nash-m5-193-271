import NashM5.Q5Model

/-!
# Case `k = 4` (Subcase `1+0`) in Pure Lean 4

Proves `31 ≤ totalCoupledDefect G` for every 5-player sign table `G` with exactly
four nonconstant players (slots `0, 1, 2, 3`) and one constant player (`G 4 = constTrue16`).
Uses two-level pre-pruning on `{0,1,4}` and `{0,1,2}/{0,2,4}/{1,2,4}` plus `accSurplusTo`.
Pure kernel verification only.
-/

namespace NashM5
set_option maxRecDepth 16000

def k4_10_ws0 (q0 : N4) : ℕ :=
  sq1c true q0.a q0.b q0.c q0.d
def k4_10_ws1 (q0 q1 : N4) : ℕ :=
  sqUniv2 q0.a q0.c q1.a q1.c + sqUniv2 q0.b q0.d q1.b q1.d + sq1c true q0.a q0.b q1.a q1.b + sq1c true q0.c q0.d q1.c q1.d + sq1c true q1.a q1.b q1.c q1.d
def k4_10_ws2 (q0 q2 : N4) : ℕ :=
  sqUniv2 q0.a q0.c q2.a q2.c + sqUniv2 q0.b q0.d q2.b q2.d + sq1c true q0.a q0.b q2.a q2.b + sq1c true q0.c q0.d q2.c q2.d + sq1c true q2.a q2.b q2.c q2.d
def k4_10_ws3 (q0 q1 q2 q3 : N4) : ℕ :=
  sqUniv2 q0.a q1.a q2.a q3.a + sqUniv2 q0.c q1.c q2.c q3.c + sqUniv2 q0.b q1.b q2.b q3.b + sqUniv2 q0.d q1.d q2.d q3.d + sqUniv2 q1.a q1.c q3.a q3.c + sqUniv2 q1.b q1.d q3.b q3.d + sq1c true q1.a q1.b q3.a q3.b + sq1c true q1.c q1.d q3.c q3.d + sqUniv2 q2.a q2.c q3.a q3.c + sqUniv2 q2.b q2.d q3.b q3.d + sq1c true q2.a q2.b q3.a q3.b + sq1c true q2.c q2.d q3.c q3.d + sq1c true q3.a q3.b q3.c q3.d
def k4_10_W (g : Bits16) : ℕ :=
  k4_10_ws0 g.q0 + k4_10_ws1 g.q0 g.q1 + k4_10_ws2 g.q0 g.q2 + k4_10_ws3 g.q0 g.q1 g.q2 g.q3

lemma k4_10_W_flipBit0 (g : Bits16) : k4_10_W (flipBit0 g) = k4_10_W g := by
  unfold k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 flipBit0
  rw [sqUniv2_flipV g.q0.a g.q1.a g.q2.a g.q3.a, sqUniv2_flipV g.q0.c g.q1.c g.q2.c g.q3.c, sqUniv2_flipV g.q0.b g.q1.b g.q2.b g.q3.b, sqUniv2_flipV g.q0.d g.q1.d g.q2.d g.q3.d, sqUniv2_flipV g.q0.a g.q0.c g.q2.a g.q2.c, sqUniv2_flipV g.q1.a g.q1.c g.q3.a g.q3.c, sqUniv2_flipV g.q0.b g.q0.d g.q2.b g.q2.d, sqUniv2_flipV g.q1.b g.q1.d g.q3.b g.q3.d, sq1c_flipV true g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipV true g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipV true g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipV true g.q1.c g.q1.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sqUniv2 = _f_sqUniv2
  ring
lemma k4_10_W_flipBit1 (g : Bits16) : k4_10_W (flipBit1 g) = k4_10_W g := by
  unfold k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 flipBit1
  rw [sqUniv2_flipH g.q0.a g.q1.a g.q2.a g.q3.a, sqUniv2_flipH g.q0.c g.q1.c g.q2.c g.q3.c, sqUniv2_flipH g.q0.b g.q1.b g.q2.b g.q3.b, sqUniv2_flipH g.q0.d g.q1.d g.q2.d g.q3.d, sqUniv2_flipV g.q0.a g.q0.c g.q1.a g.q1.c, sqUniv2_flipV g.q2.a g.q2.c g.q3.a g.q3.c, sqUniv2_flipV g.q0.b g.q0.d g.q1.b g.q1.d, sqUniv2_flipV g.q2.b g.q2.d g.q3.b g.q3.d, sq1c_flipV true g.q0.a g.q0.b g.q1.a g.q1.b, sq1c_flipV true g.q2.a g.q2.b g.q3.a g.q3.b, sq1c_flipV true g.q0.c g.q0.d g.q1.c g.q1.d, sq1c_flipV true g.q2.c g.q2.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sqUniv2 = _f_sqUniv2
  ring
lemma k4_10_W_flipBit2 (g : Bits16) : k4_10_W (flipBit2 g) = k4_10_W g := by
  unfold k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 flipBit2
  rw [sqUniv2_flipH g.q0.a g.q0.c g.q2.a g.q2.c, sqUniv2_flipH g.q1.a g.q1.c g.q3.a g.q3.c, sqUniv2_flipH g.q0.b g.q0.d g.q2.b g.q2.d, sqUniv2_flipH g.q1.b g.q1.d g.q3.b g.q3.d, sqUniv2_flipH g.q0.a g.q0.c g.q1.a g.q1.c, sqUniv2_flipH g.q2.a g.q2.c g.q3.a g.q3.c, sqUniv2_flipH g.q0.b g.q0.d g.q1.b g.q1.d, sqUniv2_flipH g.q2.b g.q2.d g.q3.b g.q3.d, sq1c_flipV true g.q0.a g.q0.b g.q0.c g.q0.d, sq1c_flipV true g.q2.a g.q2.b g.q2.c g.q2.d, sq1c_flipV true g.q1.a g.q1.b g.q1.c g.q1.d, sq1c_flipV true g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sqUniv2 = _f_sqUniv2
  ring
lemma k4_10_W_flipBit3 (g : Bits16) : k4_10_W (flipBit3 g) = k4_10_W g := by
  unfold k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 flipBit3
  rw [sq1c_flipH true g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipH true g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipH true g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipH true g.q1.c g.q1.d g.q3.c g.q3.d, sq1c_flipH true g.q0.a g.q0.b g.q1.a g.q1.b, sq1c_flipH true g.q2.a g.q2.b g.q3.a g.q3.b, sq1c_flipH true g.q0.c g.q0.d g.q1.c g.q1.d, sq1c_flipH true g.q2.c g.q2.d g.q3.c g.q3.d, sq1c_flipH true g.q0.a g.q0.b g.q0.c g.q0.d, sq1c_flipH true g.q2.a g.q2.b g.q2.c g.q2.d, sq1c_flipH true g.q1.a g.q1.b g.q1.c g.q1.d, sq1c_flipH true g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sqUniv2 = _f_sqUniv2
  ring

def k4_10_faceCharge5 (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g0.q0.a g0.q1.a g0.q2.a g0.q3.a + sqUniv2 g1.q0.a g1.q1.a g1.q2.a g1.q3.a + sqUniv2 g2.q0.a g2.q1.a g2.q2.a g2.q3.a
  | 1 => sqUniv2 g0.q0.c g0.q1.c g0.q2.c g0.q3.c + sqUniv2 g1.q0.c g1.q1.c g1.q2.c g1.q3.c + sqUniv2 g2.q0.c g2.q1.c g2.q2.c g2.q3.c
  | 2 => sqUniv2 g0.q0.b g0.q1.b g0.q2.b g0.q3.b + sqUniv2 g1.q0.b g1.q1.b g1.q2.b g1.q3.b + sqUniv2 g2.q0.b g2.q1.b g2.q2.b g2.q3.b
  | 3 => sqUniv2 g0.q0.d g0.q1.d g0.q2.d g0.q3.d + sqUniv2 g1.q0.d g1.q1.d g1.q2.d g1.q3.d + sqUniv2 g2.q0.d g2.q1.d g2.q2.d g2.q3.d
  | 4 => sqUniv2 g0.q0.a g0.q0.c g0.q2.a g0.q2.c + sqUniv2 g1.q0.a g1.q0.c g1.q2.a g1.q2.c + sqUniv2 g3.q0.a g3.q1.a g3.q2.a g3.q3.a
  | 5 => sqUniv2 g0.q1.a g0.q1.c g0.q3.a g0.q3.c + sqUniv2 g1.q1.a g1.q1.c g1.q3.a g1.q3.c + sqUniv2 g3.q0.c g3.q1.c g3.q2.c g3.q3.c
  | 6 => sqUniv2 g0.q0.b g0.q0.d g0.q2.b g0.q2.d + sqUniv2 g1.q0.b g1.q0.d g1.q2.b g1.q2.d + sqUniv2 g3.q0.b g3.q1.b g3.q2.b g3.q3.b
  | 7 => sqUniv2 g0.q1.b g0.q1.d g0.q3.b g0.q3.d + sqUniv2 g1.q1.b g1.q1.d g1.q3.b g1.q3.d + sqUniv2 g3.q0.d g3.q1.d g3.q2.d g3.q3.d
  | 8 => sq1c true g0.q0.a g0.q0.b g0.q2.a g0.q2.b + sq1c true g1.q0.a g1.q0.b g1.q2.a g1.q2.b
  | 9 => sq1c true g0.q1.a g0.q1.b g0.q3.a g0.q3.b + sq1c true g1.q1.a g1.q1.b g1.q3.a g1.q3.b
  | 10 => sq1c true g0.q0.c g0.q0.d g0.q2.c g0.q2.d + sq1c true g1.q0.c g1.q0.d g1.q2.c g1.q2.d
  | 11 => sq1c true g0.q1.c g0.q1.d g0.q3.c g0.q3.d + sq1c true g1.q1.c g1.q1.d g1.q3.c g1.q3.d
  | 12 => sqUniv2 g0.q0.a g0.q0.c g0.q1.a g0.q1.c + sqUniv2 g2.q0.a g2.q0.c g2.q2.a g2.q2.c + sqUniv2 g3.q0.a g3.q0.c g3.q2.a g3.q2.c
  | 13 => sqUniv2 g0.q2.a g0.q2.c g0.q3.a g0.q3.c + sqUniv2 g2.q1.a g2.q1.c g2.q3.a g2.q3.c + sqUniv2 g3.q1.a g3.q1.c g3.q3.a g3.q3.c
  | 14 => sqUniv2 g0.q0.b g0.q0.d g0.q1.b g0.q1.d + sqUniv2 g2.q0.b g2.q0.d g2.q2.b g2.q2.d + sqUniv2 g3.q0.b g3.q0.d g3.q2.b g3.q2.d
  | 15 => sqUniv2 g0.q2.b g0.q2.d g0.q3.b g0.q3.d + sqUniv2 g2.q1.b g2.q1.d g2.q3.b g2.q3.d + sqUniv2 g3.q1.b g3.q1.d g3.q3.b g3.q3.d
  | 16 => sq1c true g0.q0.a g0.q0.b g0.q1.a g0.q1.b + sq1c true g2.q0.a g2.q0.b g2.q2.a g2.q2.b
  | 17 => sq1c true g0.q2.a g0.q2.b g0.q3.a g0.q3.b + sq1c true g2.q1.a g2.q1.b g2.q3.a g2.q3.b
  | 18 => sq1c true g0.q0.c g0.q0.d g0.q1.c g0.q1.d + sq1c true g2.q0.c g2.q0.d g2.q2.c g2.q2.d
  | 19 => sq1c true g0.q2.c g0.q2.d g0.q3.c g0.q3.d + sq1c true g2.q1.c g2.q1.d g2.q3.c g2.q3.d
  | 20 => sq1c true g0.q0.a g0.q0.b g0.q0.c g0.q0.d + sq1c true g3.q0.a g3.q0.b g3.q2.a g3.q2.b
  | 21 => sq1c true g0.q2.a g0.q2.b g0.q2.c g0.q2.d + sq1c true g3.q1.a g3.q1.b g3.q3.a g3.q3.b
  | 22 => sq1c true g0.q1.a g0.q1.b g0.q1.c g0.q1.d + sq1c true g3.q0.c g3.q0.d g3.q2.c g3.q2.d
  | 23 => sq1c true g0.q3.a g0.q3.b g0.q3.c g0.q3.d + sq1c true g3.q1.c g3.q1.d g3.q3.c g3.q3.d
  | 24 => sqUniv2 g1.q0.a g1.q0.c g1.q1.a g1.q1.c + sqUniv2 g2.q0.a g2.q0.c g2.q1.a g2.q1.c + sqUniv2 g3.q0.a g3.q0.c g3.q1.a g3.q1.c
  | 25 => sqUniv2 g1.q2.a g1.q2.c g1.q3.a g1.q3.c + sqUniv2 g2.q2.a g2.q2.c g2.q3.a g2.q3.c + sqUniv2 g3.q2.a g3.q2.c g3.q3.a g3.q3.c
  | 26 => sqUniv2 g1.q0.b g1.q0.d g1.q1.b g1.q1.d + sqUniv2 g2.q0.b g2.q0.d g2.q1.b g2.q1.d + sqUniv2 g3.q0.b g3.q0.d g3.q1.b g3.q1.d
  | 27 => sqUniv2 g1.q2.b g1.q2.d g1.q3.b g1.q3.d + sqUniv2 g2.q2.b g2.q2.d g2.q3.b g2.q3.d + sqUniv2 g3.q2.b g3.q2.d g3.q3.b g3.q3.d
  | 28 => sq1c true g1.q0.a g1.q0.b g1.q1.a g1.q1.b + sq1c true g2.q0.a g2.q0.b g2.q1.a g2.q1.b
  | 29 => sq1c true g1.q2.a g1.q2.b g1.q3.a g1.q3.b + sq1c true g2.q2.a g2.q2.b g2.q3.a g2.q3.b
  | 30 => sq1c true g1.q0.c g1.q0.d g1.q1.c g1.q1.d + sq1c true g2.q0.c g2.q0.d g2.q1.c g2.q1.d
  | 31 => sq1c true g1.q2.c g1.q2.d g1.q3.c g1.q3.d + sq1c true g2.q2.c g2.q2.d g2.q3.c g2.q3.d
  | 32 => sq1c true g1.q0.a g1.q0.b g1.q0.c g1.q0.d + sq1c true g3.q0.a g3.q0.b g3.q1.a g3.q1.b
  | 33 => sq1c true g1.q2.a g1.q2.b g1.q2.c g1.q2.d + sq1c true g3.q2.a g3.q2.b g3.q3.a g3.q3.b
  | 34 => sq1c true g1.q1.a g1.q1.b g1.q1.c g1.q1.d + sq1c true g3.q0.c g3.q0.d g3.q1.c g3.q1.d
  | 35 => sq1c true g1.q3.a g1.q3.b g1.q3.c g1.q3.d + sq1c true g3.q2.c g3.q2.d g3.q3.c g3.q3.d
  | 36 => sq1c true g2.q0.a g2.q0.b g2.q0.c g2.q0.d + sq1c true g3.q0.a g3.q0.b g3.q0.c g3.q0.d
  | 37 => sq1c true g2.q2.a g2.q2.b g2.q2.c g2.q2.d + sq1c true g3.q2.a g3.q2.b g3.q2.c g3.q2.d
  | 38 => sq1c true g2.q1.a g2.q1.b g2.q1.c g2.q1.d + sq1c true g3.q1.a g3.q1.b g3.q1.c g3.q1.d
  | _ => sq1c true g2.q3.a g2.q3.b g2.q3.c g2.q3.d + sq1c true g3.q3.a g3.q3.b g3.q3.c g3.q3.d

lemma k4_10_faceCharge_le (G : Fin 5 → Bits16) (hc4 : G 4 = constTrue16) (F : Fin 40) :
    k4_10_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F ≤ 2 * faceSMin G F := by
  fin_cases F
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.b (G 0).q2.a (G 0).q2.b, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.b (G 1).q2.a (G 1).q2.b]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.a (G 0).q1.b (G 0).q3.a (G 0).q3.b, ← sq1c_swap12 true (G 1).q1.a (G 1).q1.b (G 1).q3.a (G 1).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.c (G 0).q0.d (G 0).q2.c (G 0).q2.d, ← sq1c_swap12 true (G 1).q0.c (G 1).q0.d (G 1).q2.c (G 1).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.c (G 0).q1.d (G 0).q3.c (G 0).q3.d, ← sq1c_swap12 true (G 1).q1.c (G 1).q1.d (G 1).q3.c (G 1).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.b (G 0).q1.a (G 0).q1.b, ← sq1c_swap12 true (G 2).q0.a (G 2).q0.b (G 2).q2.a (G 2).q2.b]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q2.a (G 0).q2.b (G 0).q3.a (G 0).q3.b, ← sq1c_swap12 true (G 2).q1.a (G 2).q1.b (G 2).q3.a (G 2).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.c (G 0).q0.d (G 0).q1.c (G 0).q1.d, ← sq1c_swap12 true (G 2).q0.c (G 2).q0.d (G 2).q2.c (G 2).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q2.c (G 0).q2.d (G 0).q3.c (G 0).q3.d, ← sq1c_swap12 true (G 2).q1.c (G 2).q1.d (G 2).q3.c (G 2).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.b (G 0).q0.c (G 0).q0.d, ← sq1c_swap12 true (G 3).q0.a (G 3).q0.b (G 3).q2.a (G 3).q2.b]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q2.a (G 0).q2.b (G 0).q2.c (G 0).q2.d, ← sq1c_swap12 true (G 3).q1.a (G 3).q1.b (G 3).q3.a (G 3).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.a (G 0).q1.b (G 0).q1.c (G 0).q1.d, ← sq1c_swap12 true (G 3).q0.c (G 3).q0.d (G 3).q2.c (G 3).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q3.a (G 0).q3.b (G 0).q3.c (G 0).q3.d, ← sq1c_swap12 true (G 3).q1.c (G 3).q1.d (G 3).q3.c (G 3).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.b (G 1).q1.a (G 1).q1.b, ← sq1c_swap12 true (G 2).q0.a (G 2).q0.b (G 2).q1.a (G 2).q1.b]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q2.a (G 1).q2.b (G 1).q3.a (G 1).q3.b, ← sq1c_swap12 true (G 2).q2.a (G 2).q2.b (G 2).q3.a (G 2).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q0.c (G 1).q0.d (G 1).q1.c (G 1).q1.d, ← sq1c_swap12 true (G 2).q0.c (G 2).q0.d (G 2).q1.c (G 2).q1.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q2.c (G 1).q2.d (G 1).q3.c (G 1).q3.d, ← sq1c_swap12 true (G 2).q2.c (G 2).q2.d (G 2).q3.c (G 2).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.b (G 1).q0.c (G 1).q0.d, ← sq1c_swap12 true (G 3).q0.a (G 3).q0.b (G 3).q1.a (G 3).q1.b]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q2.a (G 1).q2.b (G 1).q2.c (G 1).q2.d, ← sq1c_swap12 true (G 3).q2.a (G 3).q2.b (G 3).q3.a (G 3).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q1.a (G 1).q1.b (G 1).q1.c (G 1).q1.d, ← sq1c_swap12 true (G 3).q0.c (G 3).q0.d (G 3).q1.c (G 3).q1.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q3.a (G 1).q3.b (G 1).q3.c (G 1).q3.d, ← sq1c_swap12 true (G 3).q2.c (G 3).q2.d (G 3).q3.c (G 3).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 2).q0.a (G 2).q0.b (G 2).q0.c (G 2).q0.d, ← sq1c_swap12 true (G 3).q0.a (G 3).q0.b (G 3).q0.c (G 3).q0.d]; exact q3_1c_bound_pos_even ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 2).q2.a (G 2).q2.b (G 2).q2.c (G 2).q2.d, ← sq1c_swap12 true (G 3).q2.a (G 3).q2.b (G 3).q2.c (G 3).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 2).q1.a (G 2).q1.b (G 2).q1.c (G 2).q1.d, ← sq1c_swap12 true (G 3).q1.a (G 3).q1.b (G 3).q1.c (G 3).q1.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k4_10_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 2).q3.a (G 2).q3.b (G 2).q3.c (G 2).q3.d, ← sq1c_swap12 true (G 3).q3.a (G 3).q3.b (G 3).q3.c (G 3).q3.d]; exact q3_1c_bound_pos_even ..

private def k4_10_fcP0 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sqUniv2 g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sqUniv2 g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sqUniv2 g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sqUniv2 g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sq1c true g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sq1c true g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sq1c true g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sq1c true g.q1.c g.q1.d g.q3.c g.q3.d
  | 12 => sqUniv2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 13 => sqUniv2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 14 => sqUniv2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 15 => sqUniv2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 16 => sq1c true g.q0.a g.q0.b g.q1.a g.q1.b
  | 17 => sq1c true g.q2.a g.q2.b g.q3.a g.q3.b
  | 18 => sq1c true g.q0.c g.q0.d g.q1.c g.q1.d
  | 19 => sq1c true g.q2.c g.q2.d g.q3.c g.q3.d
  | 20 => sq1c true g.q0.a g.q0.b g.q0.c g.q0.d
  | 21 => sq1c true g.q2.a g.q2.b g.q2.c g.q2.d
  | 22 => sq1c true g.q1.a g.q1.b g.q1.c g.q1.d
  | 23 => sq1c true g.q3.a g.q3.b g.q3.c g.q3.d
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
private def k4_10_fcP1 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sqUniv2 g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sqUniv2 g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sqUniv2 g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sqUniv2 g.q1.b g.q1.d g.q3.b g.q3.d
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
  | 24 => sqUniv2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sqUniv2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sqUniv2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sqUniv2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sq1c true g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sq1c true g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sq1c true g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sq1c true g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => sq1c true g.q0.a g.q0.b g.q0.c g.q0.d
  | 33 => sq1c true g.q2.a g.q2.b g.q2.c g.q2.d
  | 34 => sq1c true g.q1.a g.q1.b g.q1.c g.q1.d
  | 35 => sq1c true g.q3.a g.q3.b g.q3.c g.q3.d
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0
private def k4_10_fcP2 (g : Bits16) (F : Fin 40) : ℕ :=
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
  | 16 => sq1c true g.q0.a g.q0.b g.q2.a g.q2.b
  | 17 => sq1c true g.q1.a g.q1.b g.q3.a g.q3.b
  | 18 => sq1c true g.q0.c g.q0.d g.q2.c g.q2.d
  | 19 => sq1c true g.q1.c g.q1.d g.q3.c g.q3.d
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => sqUniv2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sqUniv2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sqUniv2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sqUniv2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sq1c true g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sq1c true g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sq1c true g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sq1c true g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => sq1c true g.q0.a g.q0.b g.q0.c g.q0.d
  | 37 => sq1c true g.q2.a g.q2.b g.q2.c g.q2.d
  | 38 => sq1c true g.q1.a g.q1.b g.q1.c g.q1.d
  | _ => sq1c true g.q3.a g.q3.b g.q3.c g.q3.d
private def k4_10_fcP3 (g : Bits16) (F : Fin 40) : ℕ :=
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
  | 20 => sq1c true g.q0.a g.q0.b g.q2.a g.q2.b
  | 21 => sq1c true g.q1.a g.q1.b g.q3.a g.q3.b
  | 22 => sq1c true g.q0.c g.q0.d g.q2.c g.q2.d
  | 23 => sq1c true g.q1.c g.q1.d g.q3.c g.q3.d
  | 24 => sqUniv2 g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sqUniv2 g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sqUniv2 g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sqUniv2 g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => sq1c true g.q0.a g.q0.b g.q1.a g.q1.b
  | 33 => sq1c true g.q2.a g.q2.b g.q3.a g.q3.b
  | 34 => sq1c true g.q0.c g.q0.d g.q1.c g.q1.d
  | 35 => sq1c true g.q2.c g.q2.d g.q3.c g.q3.d
  | 36 => sq1c true g.q0.a g.q0.b g.q0.c g.q0.d
  | 37 => sq1c true g.q2.a g.q2.b g.q2.c g.q2.d
  | 38 => sq1c true g.q1.a g.q1.b g.q1.c g.q1.d
  | _ => sq1c true g.q3.a g.q3.b g.q3.c g.q3.d
private lemma k4_10_faceCharge5_split (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) :
    k4_10_faceCharge5 g0 g1 g2 g3 g4 F = k4_10_fcP0 g0 F + k4_10_fcP1 g1 F + k4_10_fcP2 g2 F + k4_10_fcP3 g3 F := by
  fin_cases F <;> simp only [k4_10_faceCharge5, k4_10_fcP0, k4_10_fcP1, k4_10_fcP2, k4_10_fcP3, Nat.add_zero, Nat.zero_add]

private lemma k4_10_sum_fcP0 (g : Bits16) :
    (∑ F : Fin 40, k4_10_fcP0 g F) = k4_10_W g := by
  rw [sum_fin40]
  unfold k4_10_fcP0 k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma k4_10_sum_fcP1 (g : Bits16) :
    (∑ F : Fin 40, k4_10_fcP1 g F) = k4_10_W g := by
  rw [sum_fin40]
  unfold k4_10_fcP1 k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma k4_10_sum_fcP2 (g : Bits16) :
    (∑ F : Fin 40, k4_10_fcP2 g F) = k4_10_W g := by
  rw [sum_fin40]
  unfold k4_10_fcP2 k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma k4_10_sum_fcP3 (g : Bits16) :
    (∑ F : Fin 40, k4_10_fcP3 g F) = k4_10_W g := by
  rw [sum_fin40]
  unfold k4_10_fcP3 k4_10_W k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
lemma k4_10_sum_faceCharge (G : Fin 5 → Bits16) :
    (∑ F : Fin 40, k4_10_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) = k4_10_W (G 0) + k4_10_W (G 1) + k4_10_W (G 2) + k4_10_W (G 3) := by
  simp only [k4_10_faceCharge5_split, Finset.sum_add_distrib, k4_10_sum_fcP0, k4_10_sum_fcP1, k4_10_sum_fcP2, k4_10_sum_fcP3]

lemma k4_10_W_sum_le (G : Fin 5 → Bits16) (hc4 : G 4 = constTrue16) :
    k4_10_W (G 0) + k4_10_W (G 1) + k4_10_W (G 2) + k4_10_W (G 3) ≤ 2 * totalSMin G := by
  rw [← k4_10_sum_faceCharge G]; unfold totalSMin; rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun F _ => k4_10_faceCharge_le G hc4 F)

def k4_10_cands : List (ℕ × Bits16) := [
  (12,⟨x1,x0,x0,x0⟩), (12,⟨x2,x0,x0,x0⟩), (12,⟨x4,x0,x0,x0⟩), (12,⟨x8,x0,x0,x0⟩), (12,⟨x0,x1,x0,x0⟩), (12,⟨x0,x2,x0,x0⟩), (12,⟨x0,x4,x0,x0⟩), (12,⟨x0,x8,x0,x0⟩),
  (12,⟨xF,xF,x0,x0⟩), (12,⟨x0,x0,x1,x0⟩), (12,⟨x0,x0,x2,x0⟩), (12,⟨x0,x0,x4,x0⟩), (12,⟨x0,x0,x8,x0⟩), (12,⟨xF,x0,xF,x0⟩), (12,⟨x0,x0,x0,x1⟩), (12,⟨x0,x0,x0,x2⟩),
  (12,⟨x3,x3,x3,x3⟩), (12,⟨x0,x0,x0,x4⟩), (12,⟨x5,x5,x5,x5⟩), (12,⟨x0,x0,x0,x8⟩), (12,⟨xA,xA,xA,xA⟩), (12,⟨xC,xC,xC,xC⟩), (12,⟨x0,xF,x0,xF⟩), (12,⟨x0,x0,xF,xF⟩),
  (15,⟨x3,x0,x0,x0⟩), (15,⟨x5,x0,x0,x0⟩), (15,⟨xA,x0,x0,x0⟩), (15,⟨xC,x0,x0,x0⟩), (15,⟨x1,x1,x0,x0⟩), (15,⟨x2,x2,x0,x0⟩), (15,⟨x0,x3,x0,x0⟩), (15,⟨x4,x4,x0,x0⟩),
  (15,⟨x0,x5,x0,x0⟩), (15,⟨x8,x8,x0,x0⟩), (15,⟨x0,xA,x0,x0⟩), (15,⟨x0,xC,x0,x0⟩), (15,⟨x1,x0,x1,x0⟩), (15,⟨x2,x0,x2,x0⟩), (15,⟨x0,x0,x3,x0⟩), (15,⟨x4,x0,x4,x0⟩),
  (15,⟨x0,x0,x5,x0⟩), (15,⟨x8,x0,x8,x0⟩), (15,⟨x0,x0,xA,x0⟩), (15,⟨x0,x0,xC,x0⟩), (15,⟨x0,x1,x0,x1⟩), (15,⟨x0,x0,x1,x1⟩), (15,⟨x0,x2,x0,x2⟩), (15,⟨x0,x0,x2,x2⟩),
  (15,⟨x0,x0,x0,x3⟩), (15,⟨xF,xF,xF,x3⟩), (15,⟨x0,x4,x0,x4⟩), (15,⟨x0,x0,x4,x4⟩), (15,⟨x0,x0,x0,x5⟩), (15,⟨xF,xF,xF,x7⟩), (15,⟨x0,x8,x0,x8⟩), (15,⟨x0,x0,x8,x8⟩),
  (15,⟨x0,x0,x0,xA⟩), (15,⟨xF,xF,xF,xB⟩), (15,⟨x0,x0,x0,xC⟩), (15,⟨xF,xF,xF,xC⟩), (15,⟨xF,xF,xF,xD⟩), (15,⟨xF,xF,xF,xE⟩), (15,⟨xF,xF,x3,xF⟩), (15,⟨xF,xF,x7,xF⟩),
  (15,⟨xF,xF,xB,xF⟩), (15,⟨xF,xF,xC,xF⟩), (15,⟨xF,xF,xD,xF⟩), (15,⟨xF,xF,xE,xF⟩), (15,⟨xF,x3,xF,xF⟩), (15,⟨xF,x7,xF,xF⟩), (15,⟨xF,xB,xF,xF⟩), (15,⟨xF,xC,xF,xF⟩),
  (15,⟨xF,xD,xF,xF⟩), (15,⟨xF,xE,xF,xF⟩), (15,⟨x3,xF,xF,xF⟩), (15,⟨x7,xF,xF,xF⟩), (15,⟨xB,xF,xF,xF⟩), (15,⟨xC,xF,xF,xF⟩), (15,⟨xD,xF,xF,xF⟩), (15,⟨xE,xF,xF,xF⟩),
  (16,⟨xF,x0,x0,x0⟩), (16,⟨x3,x3,x0,x0⟩), (16,⟨x5,x5,x0,x0⟩), (16,⟨xA,xA,x0,x0⟩), (16,⟨xC,xC,x0,x0⟩), (16,⟨x0,xF,x0,x0⟩), (16,⟨x3,x0,x3,x0⟩), (16,⟨x5,x0,x5,x0⟩),
  (16,⟨xA,x0,xA,x0⟩), (16,⟨xC,x0,xC,x0⟩), (16,⟨x0,x0,xF,x0⟩), (16,⟨xF,xF,xF,x0⟩), (16,⟨x1,x1,x1,x1⟩), (16,⟨x2,x2,x2,x2⟩), (16,⟨x0,x3,x0,x3⟩), (16,⟨x0,x0,x3,x3⟩),
  (16,⟨xF,xF,x3,x3⟩), (16,⟨xF,x3,xF,x3⟩), (16,⟨x4,x4,x4,x4⟩), (16,⟨x0,x5,x0,x5⟩), (16,⟨x0,x0,x5,x5⟩), (16,⟨x8,x8,x8,x8⟩), (16,⟨x0,xA,x0,xA⟩), (16,⟨x0,x0,xA,xA⟩),
  (16,⟨x0,xC,x0,xC⟩), (16,⟨x0,x0,xC,xC⟩), (16,⟨xF,xF,xC,xC⟩), (16,⟨xF,xC,xF,xC⟩), (16,⟨x0,x0,x0,xF⟩), (16,⟨xF,xF,x0,xF⟩), (16,⟨x3,xF,x3,xF⟩), (16,⟨xC,xF,xC,xF⟩),
  (16,⟨xF,x0,xF,xF⟩), (16,⟨x3,x3,xF,xF⟩), (16,⟨xC,xC,xF,xF⟩), (16,⟨x0,xF,xF,xF⟩), (19,⟨xF,xF,xF,x5⟩), (19,⟨xF,xF,x7,x7⟩), (19,⟨xF,x7,xF,x7⟩), (19,⟨xF,xF,xF,xA⟩),
  (19,⟨xF,xF,xB,xB⟩), (19,⟨xF,xB,xF,xB⟩), (19,⟨xF,xF,xD,xD⟩), (19,⟨xF,xD,xF,xD⟩), (19,⟨xF,xF,xE,xE⟩), (19,⟨xF,xE,xF,xE⟩), (19,⟨xF,xF,x5,xF⟩), (19,⟨x7,xF,x7,xF⟩),
  (19,⟨xF,xF,xA,xF⟩), (19,⟨xB,xF,xB,xF⟩), (19,⟨xD,xF,xD,xF⟩), (19,⟨xE,xF,xE,xF⟩), (19,⟨xF,x5,xF,xF⟩), (19,⟨x7,x7,xF,xF⟩), (19,⟨xF,xA,xF,xF⟩), (19,⟨xB,xB,xF,xF⟩),
  (19,⟨xD,xD,xF,xF⟩), (19,⟨xE,xE,xF,xF⟩), (19,⟨x5,xF,xF,xF⟩), (19,⟨xA,xF,xF,xF⟩), (20,⟨x5,x1,x0,x0⟩), (20,⟨xA,x2,x0,x0⟩), (20,⟨x5,x4,x0,x0⟩), (20,⟨x1,x5,x0,x0⟩),
  (20,⟨x4,x5,x0,x0⟩), (20,⟨xA,x8,x0,x0⟩), (20,⟨x2,xA,x0,x0⟩), (20,⟨x8,xA,x0,x0⟩), (20,⟨x5,x0,x1,x0⟩), (20,⟨x1,x1,x1,x0⟩), (20,⟨xA,x0,x2,x0⟩), (20,⟨x2,x2,x2,x0⟩),
  (20,⟨x5,x0,x4,x0⟩), (20,⟨x4,x4,x4,x0⟩), (20,⟨x1,x0,x5,x0⟩), (20,⟨x4,x0,x5,x0⟩), (20,⟨xA,x0,x8,x0⟩), (20,⟨x8,x8,x8,x0⟩), (20,⟨x2,x0,xA,x0⟩), (20,⟨x8,x0,xA,x0⟩),
  (20,⟨x1,x1,x0,x1⟩), (20,⟨x0,x5,x0,x1⟩), (20,⟨x1,x0,x1,x1⟩), (20,⟨x0,x1,x1,x1⟩), (20,⟨x0,x0,x5,x1⟩), (20,⟨x2,x2,x0,x2⟩), (20,⟨x0,xA,x0,x2⟩), (20,⟨x2,x0,x2,x2⟩),
  (20,⟨x0,x2,x2,x2⟩), (20,⟨x0,x0,xA,x2⟩), (20,⟨x4,x4,x0,x4⟩), (20,⟨x0,x5,x0,x4⟩), (20,⟨x4,x0,x4,x4⟩), (20,⟨x0,x4,x4,x4⟩), (20,⟨x0,x0,x5,x4⟩), (20,⟨x0,x1,x0,x5⟩),
  (20,⟨x0,x4,x0,x5⟩), (20,⟨x0,x0,x1,x5⟩), (20,⟨x0,x0,x4,x5⟩), (20,⟨xF,xF,x5,x5⟩), (20,⟨xF,x5,xF,x5⟩), (20,⟨x7,x7,x7,x7⟩), (20,⟨x8,x8,x0,x8⟩), (20,⟨x0,xA,x0,x8⟩),
  (20,⟨x8,x0,x8,x8⟩), (20,⟨x0,x8,x8,x8⟩), (20,⟨x0,x0,xA,x8⟩), (20,⟨x0,x2,x0,xA⟩), (20,⟨x0,x8,x0,xA⟩), (20,⟨x0,x0,x2,xA⟩), (20,⟨x0,x0,x8,xA⟩), (20,⟨xF,xF,xA,xA⟩),
  (20,⟨xF,xA,xF,xA⟩), (20,⟨xB,xB,xB,xB⟩), (20,⟨xD,xD,xD,xD⟩), (20,⟨xE,xE,xE,xE⟩), (20,⟨x5,xF,x5,xF⟩), (20,⟨xA,xF,xA,xF⟩), (20,⟨x5,x5,xF,xF⟩), (20,⟨xA,xA,xF,xF⟩),
  (21,⟨x7,x0,x0,x0⟩), (21,⟨xB,x0,x0,x0⟩), (21,⟨xD,x0,x0,x0⟩), (21,⟨xE,x0,x0,x0⟩), (21,⟨x3,x1,x0,x0⟩), (21,⟨x3,x2,x0,x0⟩), (21,⟨x1,x3,x0,x0⟩), (21,⟨x2,x3,x0,x0⟩),
  (21,⟨xF,x3,x0,x0⟩), (21,⟨xC,x4,x0,x0⟩), (21,⟨x0,x7,x0,x0⟩), (21,⟨xC,x8,x0,x0⟩), (21,⟨x0,xB,x0,x0⟩), (21,⟨x4,xC,x0,x0⟩), (21,⟨x8,xC,x0,x0⟩), (21,⟨xF,xC,x0,x0⟩),
  (21,⟨x0,xD,x0,x0⟩), (21,⟨x0,xE,x0,x0⟩), (21,⟨x3,xF,x0,x0⟩), (21,⟨xC,xF,x0,x0⟩), (21,⟨x3,x0,x1,x0⟩), (21,⟨x3,x0,x2,x0⟩), (21,⟨x1,x0,x3,x0⟩), (21,⟨x2,x0,x3,x0⟩),
  (21,⟨xF,x0,x3,x0⟩), (21,⟨x3,x3,x3,x0⟩), (21,⟨xF,xF,x3,x0⟩), (21,⟨xC,x0,x4,x0⟩), (21,⟨x5,x5,x5,x0⟩), (21,⟨x0,x0,x7,x0⟩), (21,⟨xC,x0,x8,x0⟩), (21,⟨xA,xA,xA,x0⟩),
  (21,⟨x0,x0,xB,x0⟩), (21,⟨x4,x0,xC,x0⟩), (21,⟨x8,x0,xC,x0⟩), (21,⟨xF,x0,xC,x0⟩), (21,⟨xC,xC,xC,x0⟩), (21,⟨xF,xF,xC,x0⟩), (21,⟨x0,x0,xD,x0⟩), (21,⟨x0,x0,xE,x0⟩),
  (21,⟨x3,x0,xF,x0⟩), (21,⟨xC,x0,xF,x0⟩), (21,⟨xF,x3,xF,x0⟩), (21,⟨xF,xC,xF,x0⟩), (21,⟨x0,x3,x0,x1⟩), (21,⟨x5,x5,x1,x1⟩), (21,⟨x0,x0,x3,x1⟩), (21,⟨x5,x1,x5,x1⟩),
  (21,⟨x5,x5,x5,x1⟩), (21,⟨x0,x3,x0,x2⟩), (21,⟨xA,xA,x2,x2⟩), (21,⟨x0,x0,x3,x2⟩), (21,⟨xA,x2,xA,x2⟩), (21,⟨xA,xA,xA,x2⟩), (21,⟨x0,x1,x0,x3⟩), (21,⟨x0,x2,x0,x3⟩),
  (21,⟨x3,x3,x0,x3⟩), (21,⟨x0,xF,x0,x3⟩), (21,⟨xF,xF,x0,x3⟩), (21,⟨x0,x0,x1,x3⟩), (21,⟨x0,x0,x2,x3⟩), (21,⟨x3,x0,x3,x3⟩), (21,⟨x0,x3,x3,x3⟩), (21,⟨xF,x3,x3,x3⟩),
  (21,⟨x3,xF,x3,x3⟩), (21,⟨x0,x0,xF,x3⟩), (21,⟨xF,x0,xF,x3⟩), (21,⟨x3,x3,xF,x3⟩), (21,⟨x0,xC,x0,x4⟩), (21,⟨x5,x5,x4,x4⟩), (21,⟨x5,x4,x5,x4⟩), (21,⟨x5,x5,x5,x4⟩),
  (21,⟨x0,x0,xC,x4⟩), (21,⟨x5,x5,x0,x5⟩), (21,⟨x1,x5,x1,x5⟩), (21,⟨x5,x5,x1,x5⟩), (21,⟨x4,x5,x4,x5⟩), (21,⟨x5,x5,x4,x5⟩), (21,⟨x5,x0,x5,x5⟩), (21,⟨x1,x1,x5,x5⟩),
  (21,⟨x5,x1,x5,x5⟩), (21,⟨x4,x4,x5,x5⟩), (21,⟨x5,x4,x5,x5⟩), (21,⟨x0,x5,x5,x5⟩), (21,⟨x1,x5,x5,x5⟩), (21,⟨x4,x5,x5,x5⟩), (21,⟨x0,x0,x0,x7⟩), (21,⟨x0,xC,x0,x8⟩),
  (21,⟨xA,xA,x8,x8⟩), (21,⟨xA,x8,xA,x8⟩), (21,⟨xA,xA,xA,x8⟩), (21,⟨x0,x0,xC,x8⟩), (21,⟨xA,xA,x0,xA⟩), (21,⟨x2,xA,x2,xA⟩), (21,⟨xA,xA,x2,xA⟩), (21,⟨x8,xA,x8,xA⟩),
  (21,⟨xA,xA,x8,xA⟩), (21,⟨xA,x0,xA,xA⟩), (21,⟨x2,x2,xA,xA⟩), (21,⟨xA,x2,xA,xA⟩), (21,⟨x8,x8,xA,xA⟩), (21,⟨xA,x8,xA,xA⟩), (21,⟨x0,xA,xA,xA⟩), (21,⟨x2,xA,xA,xA⟩),
  (21,⟨x8,xA,xA,xA⟩), (21,⟨x0,x0,x0,xB⟩), (21,⟨x0,x4,x0,xC⟩), (21,⟨x0,x8,x0,xC⟩), (21,⟨xC,xC,x0,xC⟩), (21,⟨x0,xF,x0,xC⟩), (21,⟨xF,xF,x0,xC⟩), (21,⟨x0,x0,x4,xC⟩),
  (21,⟨x0,x0,x8,xC⟩), (21,⟨xC,x0,xC,xC⟩), (21,⟨x0,xC,xC,xC⟩), (21,⟨xF,xC,xC,xC⟩), (21,⟨xC,xF,xC,xC⟩), (21,⟨x0,x0,xF,xC⟩), (21,⟨xF,x0,xF,xC⟩), (21,⟨xC,xC,xF,xC⟩),
  (21,⟨x0,x0,x0,xD⟩), (21,⟨x0,x0,x0,xE⟩), (21,⟨x0,x3,x0,xF⟩), (21,⟨x0,xC,x0,xF⟩), (21,⟨x3,xF,x0,xF⟩), (21,⟨xC,xF,x0,xF⟩), (21,⟨x0,x0,x3,xF⟩), (21,⟨x3,x3,x3,xF⟩),
  (21,⟨x0,xF,x3,xF⟩), (21,⟨x0,x0,xC,xF⟩), (21,⟨xC,xC,xC,xF⟩), (21,⟨x0,xF,xC,xF⟩), (21,⟨x3,x0,xF,xF⟩), (21,⟨xC,x0,xF,xF⟩), (21,⟨x0,x3,xF,xF⟩), (21,⟨x0,xC,xF,xF⟩),
  (22,⟨xF,xF,x1,x0⟩), (22,⟨xF,xF,x2,x0⟩), (22,⟨xF,xF,x4,x0⟩), (22,⟨xF,xF,x8,x0⟩), (22,⟨xF,x1,xF,x0⟩), (22,⟨xF,x2,xF,x0⟩), (22,⟨xF,x4,xF,x0⟩), (22,⟨xF,x8,xF,x0⟩),
  (22,⟨xF,xF,x0,x1⟩), (22,⟨xF,x0,xF,x1⟩), (22,⟨xF,xF,xF,x1⟩), (22,⟨xF,xF,x0,x2⟩), (22,⟨xF,x0,xF,x2⟩), (22,⟨xF,xF,xF,x2⟩), (22,⟨x7,x3,x3,x3⟩), (22,⟨xB,x3,x3,x3⟩),
  (22,⟨x3,x7,x3,x3⟩), (22,⟨x3,xB,x3,x3⟩), (22,⟨x3,x3,x7,x3⟩), (22,⟨xF,xF,x7,x3⟩), (22,⟨x3,x3,xB,x3⟩), (22,⟨xF,xF,xB,x3⟩), (22,⟨xF,x7,xF,x3⟩), (22,⟨xF,xB,xF,x3⟩),
  (22,⟨xF,xF,x0,x4⟩), (22,⟨xF,x0,xF,x4⟩), (22,⟨xF,xF,xF,x4⟩), (22,⟨x3,x3,x3,x7⟩), (22,⟨xF,xF,x3,x7⟩), (22,⟨xF,x3,xF,x7⟩), (22,⟨xF,xF,x0,x8⟩), (22,⟨xF,x0,xF,x8⟩),
  (22,⟨xF,xF,xF,x8⟩), (22,⟨x3,x3,x3,xB⟩), (22,⟨xF,xF,x3,xB⟩), (22,⟨xF,x3,xF,xB⟩), (22,⟨xD,xC,xC,xC⟩), (22,⟨xE,xC,xC,xC⟩), (22,⟨xC,xD,xC,xC⟩), (22,⟨xC,xE,xC,xC⟩),
  (22,⟨xC,xC,xD,xC⟩), (22,⟨xF,xF,xD,xC⟩), (22,⟨xC,xC,xE,xC⟩), (22,⟨xF,xF,xE,xC⟩), (22,⟨xF,xD,xF,xC⟩), (22,⟨xF,xE,xF,xC⟩), (22,⟨xC,xC,xC,xD⟩), (22,⟨xF,xF,xC,xD⟩),
  (22,⟨xF,xC,xF,xD⟩), (22,⟨xC,xC,xC,xE⟩), (22,⟨xF,xF,xC,xE⟩), (22,⟨xF,xC,xF,xE⟩), (22,⟨x1,xF,x0,xF⟩), (22,⟨x2,xF,x0,xF⟩), (22,⟨x4,xF,x0,xF⟩), (22,⟨x8,xF,x0,xF⟩),
  (22,⟨x0,xF,x1,xF⟩), (22,⟨xF,xF,x1,xF⟩), (22,⟨x0,xF,x2,xF⟩), (22,⟨xF,xF,x2,xF⟩), (22,⟨x7,xF,x3,xF⟩), (22,⟨xB,xF,x3,xF⟩), (22,⟨x0,xF,x4,xF⟩), (22,⟨xF,xF,x4,xF⟩),
  (22,⟨x3,xF,x7,xF⟩), (22,⟨x0,xF,x8,xF⟩), (22,⟨xF,xF,x8,xF⟩), (22,⟨x3,xF,xB,xF⟩), (22,⟨xD,xF,xC,xF⟩), (22,⟨xE,xF,xC,xF⟩), (22,⟨xC,xF,xD,xF⟩), (22,⟨xC,xF,xE,xF⟩),
  (22,⟨x1,x0,xF,xF⟩), (22,⟨x2,x0,xF,xF⟩), (22,⟨x4,x0,xF,xF⟩), (22,⟨x8,x0,xF,xF⟩), (22,⟨x0,x1,xF,xF⟩), (22,⟨xF,x1,xF,xF⟩), (22,⟨x0,x2,xF,xF⟩), (22,⟨xF,x2,xF,xF⟩),
  (22,⟨x7,x3,xF,xF⟩), (22,⟨xB,x3,xF,xF⟩), (22,⟨x0,x4,xF,xF⟩), (22,⟨xF,x4,xF,xF⟩), (22,⟨x3,x7,xF,xF⟩), (22,⟨x0,x8,xF,xF⟩), (22,⟨xF,x8,xF,xF⟩), (22,⟨x3,xB,xF,xF⟩),
  (22,⟨xD,xC,xF,xF⟩), (22,⟨xE,xC,xF,xF⟩), (22,⟨xC,xD,xF,xF⟩), (22,⟨xC,xE,xF,xF⟩), (22,⟨x1,xF,xF,xF⟩), (22,⟨x2,xF,xF,xF⟩), (22,⟨x4,xF,xF,xF⟩), (22,⟨x8,xF,xF,xF⟩),
  (23,⟨xF,x5,x0,x0⟩), (23,⟨x7,x7,x0,x0⟩), (23,⟨xF,x7,x0,x0⟩), (23,⟨xF,xA,x0,x0⟩), (23,⟨xB,xB,x0,x0⟩), (23,⟨xF,xB,x0,x0⟩), (23,⟨xD,xD,x0,x0⟩), (23,⟨xF,xD,x0,x0⟩),
  (23,⟨xE,xE,x0,x0⟩), (23,⟨xF,xE,x0,x0⟩), (23,⟨x5,xF,x0,x0⟩), (23,⟨x7,xF,x0,x0⟩), (23,⟨xA,xF,x0,x0⟩), (23,⟨xB,xF,x0,x0⟩), (23,⟨xD,xF,x0,x0⟩), (23,⟨xE,xF,x0,x0⟩),
  (23,⟨x5,x5,x1,x0⟩), (23,⟨xA,xA,x2,x0⟩), (23,⟨x5,x5,x4,x0⟩), (23,⟨xF,x0,x5,x0⟩), (23,⟨x5,x1,x5,x0⟩), (23,⟨x5,x4,x5,x0⟩), (23,⟨xF,xF,x5,x0⟩), (23,⟨x7,x0,x7,x0⟩),
  (23,⟨xF,x0,x7,x0⟩), (23,⟨xA,xA,x8,x0⟩), (23,⟨xF,x0,xA,x0⟩), (23,⟨xA,x2,xA,x0⟩), (23,⟨xA,x8,xA,x0⟩), (23,⟨xF,xF,xA,x0⟩), (23,⟨xB,x0,xB,x0⟩), (23,⟨xF,x0,xB,x0⟩),
  (23,⟨xD,x0,xD,x0⟩), (23,⟨xF,x0,xD,x0⟩), (23,⟨xE,x0,xE,x0⟩), (23,⟨xF,x0,xE,x0⟩), (23,⟨x5,x0,xF,x0⟩), (23,⟨x7,x0,xF,x0⟩), (23,⟨xA,x0,xF,x0⟩), (23,⟨xB,x0,xF,x0⟩),
  (23,⟨xD,x0,xF,x0⟩), (23,⟨xE,x0,xF,x0⟩), (23,⟨xF,x5,xF,x0⟩), (23,⟨xF,xA,xF,x0⟩), (23,⟨x5,x5,x0,x1⟩), (23,⟨x5,x1,x1,x1⟩), (23,⟨x3,x3,x1,x1⟩), (23,⟨x1,x5,x1,x1⟩),
  (23,⟨xF,xF,x1,x1⟩), (23,⟨x3,x1,x3,x1⟩), (23,⟨x3,x3,x3,x1⟩), (23,⟨x5,x0,x5,x1⟩), (23,⟨x1,x1,x5,x1⟩), (23,⟨xF,x1,xF,x1⟩), (23,⟨xA,xA,x0,x2⟩), (23,⟨xA,x2,x2,x2⟩),
  (23,⟨x3,x3,x2,x2⟩), (23,⟨x2,xA,x2,x2⟩), (23,⟨xF,xF,x2,x2⟩), (23,⟨x3,x2,x3,x2⟩), (23,⟨x3,x3,x3,x2⟩), (23,⟨xA,x0,xA,x2⟩), (23,⟨x2,x2,xA,x2⟩), (23,⟨xF,x2,xF,x2⟩),
  (23,⟨x1,x3,x1,x3⟩), (23,⟨x3,x3,x1,x3⟩), (23,⟨x2,x3,x2,x3⟩), (23,⟨x3,x3,x2,x3⟩), (23,⟨x1,x1,x3,x3⟩), (23,⟨x3,x1,x3,x3⟩), (23,⟨x2,x2,x3,x3⟩), (23,⟨x3,x2,x3,x3⟩),
  (23,⟨x1,x3,x3,x3⟩), (23,⟨x2,x3,x3,x3⟩), (23,⟨x7,x7,x3,x3⟩), (23,⟨xB,xB,x3,x3⟩), (23,⟨x7,x3,x7,x3⟩), (23,⟨xB,x3,xB,x3⟩), (23,⟨x5,x5,x0,x4⟩), (23,⟨x5,x4,x4,x4⟩),
  (23,⟨x4,x5,x4,x4⟩), (23,⟨xC,xC,x4,x4⟩), (23,⟨xF,xF,x4,x4⟩), (23,⟨x5,x0,x5,x4⟩), (23,⟨x4,x4,x5,x4⟩), (23,⟨xC,x4,xC,x4⟩), (23,⟨xC,xC,xC,x4⟩), (23,⟨xF,x4,xF,x4⟩),
  (23,⟨x1,x5,x0,x5⟩), (23,⟨x4,x5,x0,x5⟩), (23,⟨x0,xF,x0,x5⟩), (23,⟨xF,xF,x0,x5⟩), (23,⟨x1,x1,x1,x5⟩), (23,⟨x0,x5,x1,x5⟩), (23,⟨x4,x4,x4,x5⟩), (23,⟨x0,x5,x4,x5⟩),
  (23,⟨x1,x0,x5,x5⟩), (23,⟨x4,x0,x5,x5⟩), (23,⟨x0,x1,x5,x5⟩), (23,⟨x0,x4,x5,x5⟩), (23,⟨x0,x0,xF,x5⟩), (23,⟨xF,x0,xF,x5⟩), (23,⟨x0,x7,x0,x7⟩), (23,⟨x0,xF,x0,x7⟩),
  (23,⟨x3,x7,x3,x7⟩), (23,⟨x0,x0,x7,x7⟩), (23,⟨x3,x3,x7,x7⟩), (23,⟨x0,x0,xF,x7⟩), (23,⟨xA,xA,x0,x8⟩), (23,⟨xA,x8,x8,x8⟩), (23,⟨x8,xA,x8,x8⟩), (23,⟨xC,xC,x8,x8⟩),
  (23,⟨xF,xF,x8,x8⟩), (23,⟨xA,x0,xA,x8⟩), (23,⟨x8,x8,xA,x8⟩), (23,⟨xC,x8,xC,x8⟩), (23,⟨xC,xC,xC,x8⟩), (23,⟨xF,x8,xF,x8⟩), (23,⟨x2,xA,x0,xA⟩), (23,⟨x8,xA,x0,xA⟩),
  (23,⟨x0,xF,x0,xA⟩), (23,⟨xF,xF,x0,xA⟩), (23,⟨x2,x2,x2,xA⟩), (23,⟨x0,xA,x2,xA⟩), (23,⟨x8,x8,x8,xA⟩), (23,⟨x0,xA,x8,xA⟩), (23,⟨x2,x0,xA,xA⟩), (23,⟨x8,x0,xA,xA⟩),
  (23,⟨x0,x2,xA,xA⟩), (23,⟨x0,x8,xA,xA⟩), (23,⟨x0,x0,xF,xA⟩), (23,⟨xF,x0,xF,xA⟩), (23,⟨x0,xB,x0,xB⟩), (23,⟨x0,xF,x0,xB⟩), (23,⟨x3,xB,x3,xB⟩), (23,⟨x0,x0,xB,xB⟩),
  (23,⟨x3,x3,xB,xB⟩), (23,⟨x0,x0,xF,xB⟩), (23,⟨x4,xC,x4,xC⟩), (23,⟨xC,xC,x4,xC⟩), (23,⟨x8,xC,x8,xC⟩), (23,⟨xC,xC,x8,xC⟩), (23,⟨x4,x4,xC,xC⟩), (23,⟨xC,x4,xC,xC⟩),
  (23,⟨x8,x8,xC,xC⟩), (23,⟨xC,x8,xC,xC⟩), (23,⟨x4,xC,xC,xC⟩), (23,⟨x8,xC,xC,xC⟩), (23,⟨xD,xD,xC,xC⟩), (23,⟨xE,xE,xC,xC⟩), (23,⟨xD,xC,xD,xC⟩), (23,⟨xE,xC,xE,xC⟩),
  (23,⟨x0,xD,x0,xD⟩), (23,⟨x0,xF,x0,xD⟩), (23,⟨xC,xD,xC,xD⟩), (23,⟨x0,x0,xD,xD⟩), (23,⟨xC,xC,xD,xD⟩), (23,⟨x0,x0,xF,xD⟩), (23,⟨x0,xE,x0,xE⟩), (23,⟨x0,xF,x0,xE⟩),
  (23,⟨xC,xE,xC,xE⟩), (23,⟨x0,x0,xE,xE⟩), (23,⟨xC,xC,xE,xE⟩), (23,⟨x0,x0,xF,xE⟩), (23,⟨x0,x5,x0,xF⟩), (23,⟨x0,x7,x0,xF⟩), (23,⟨x0,xA,x0,xF⟩), (23,⟨x0,xB,x0,xF⟩),
  (23,⟨x0,xD,x0,xF⟩), (23,⟨x0,xE,x0,xF⟩), (23,⟨x5,xF,x0,xF⟩), (23,⟨xA,xF,x0,xF⟩), (23,⟨x1,xF,x1,xF⟩), (23,⟨x2,xF,x2,xF⟩), (23,⟨x4,xF,x4,xF⟩), (23,⟨x0,x0,x5,xF⟩),
  (23,⟨x0,xF,x5,xF⟩), (23,⟨x0,x0,x7,xF⟩), (23,⟨x8,xF,x8,xF⟩), (23,⟨x0,x0,xA,xF⟩), (23,⟨x0,xF,xA,xF⟩), (23,⟨x0,x0,xB,xF⟩), (23,⟨x0,x0,xD,xF⟩), (23,⟨x0,x0,xE,xF⟩),
  (23,⟨x5,x0,xF,xF⟩), (23,⟨xA,x0,xF,xF⟩), (23,⟨x1,x1,xF,xF⟩), (23,⟨x2,x2,xF,xF⟩), (23,⟨x4,x4,xF,xF⟩), (23,⟨x0,x5,xF,xF⟩), (23,⟨x8,x8,xF,xF⟩), (23,⟨x0,xA,xF,xF⟩),
  (24,⟨x8,x1,x0,x0⟩), (24,⟨xF,x1,x0,x0⟩), (24,⟨x4,x2,x0,x0⟩), (24,⟨xF,x2,x0,x0⟩), (24,⟨x7,x3,x0,x0⟩), (24,⟨xB,x3,x0,x0⟩), (24,⟨x2,x4,x0,x0⟩), (24,⟨xF,x4,x0,x0⟩),
  (24,⟨x3,x7,x0,x0⟩), (24,⟨x1,x8,x0,x0⟩), (24,⟨xF,x8,x0,x0⟩), (24,⟨x3,xB,x0,x0⟩), (24,⟨xD,xC,x0,x0⟩), (24,⟨xE,xC,x0,x0⟩), (24,⟨xC,xD,x0,x0⟩), (24,⟨xC,xE,x0,x0⟩),
  (24,⟨x1,xF,x0,x0⟩), (24,⟨x2,xF,x0,x0⟩), (24,⟨x4,xF,x0,x0⟩), (24,⟨x8,xF,x0,x0⟩), (24,⟨x8,x0,x1,x0⟩), (24,⟨xF,x0,x1,x0⟩), (24,⟨x0,x2,x1,x0⟩), (24,⟨x3,x3,x1,x0⟩),
  (24,⟨x0,x4,x1,x0⟩), (24,⟨x0,x8,x1,x0⟩), (24,⟨x4,x0,x2,x0⟩), (24,⟨xF,x0,x2,x0⟩), (24,⟨x0,x1,x2,x0⟩), (24,⟨x3,x3,x2,x0⟩), (24,⟨x0,x4,x2,x0⟩), (24,⟨x0,x8,x2,x0⟩),
  (24,⟨x7,x0,x3,x0⟩), (24,⟨xB,x0,x3,x0⟩), (24,⟨x3,x1,x3,x0⟩), (24,⟨x3,x2,x3,x0⟩), (24,⟨x2,x0,x4,x0⟩), (24,⟨xF,x0,x4,x0⟩), (24,⟨x0,x1,x4,x0⟩), (24,⟨x0,x2,x4,x0⟩),
  (24,⟨x0,x8,x4,x0⟩), (24,⟨xC,xC,x4,x0⟩), (24,⟨x3,x0,x7,x0⟩), (24,⟨x1,x0,x8,x0⟩), (24,⟨xF,x0,x8,x0⟩), (24,⟨x0,x1,x8,x0⟩), (24,⟨x0,x2,x8,x0⟩), (24,⟨x0,x4,x8,x0⟩),
  (24,⟨xC,xC,x8,x0⟩), (24,⟨x3,x0,xB,x0⟩), (24,⟨xD,x0,xC,x0⟩), (24,⟨xE,x0,xC,x0⟩), (24,⟨xC,x4,xC,x0⟩), (24,⟨xC,x8,xC,x0⟩), (24,⟨xC,x0,xD,x0⟩), (24,⟨xC,x0,xE,x0⟩),
  (24,⟨x1,x0,xF,x0⟩), (24,⟨x2,x0,xF,x0⟩), (24,⟨x4,x0,xF,x0⟩), (24,⟨x8,x0,xF,x0⟩), (24,⟨x2,x0,x0,x1⟩), (24,⟨x4,x0,x0,x1⟩), (24,⟨x8,x0,x0,x1⟩), (24,⟨x3,x3,x0,x1⟩),
  (24,⟨x0,x8,x0,x1⟩), (24,⟨x0,xF,x0,x1⟩), (24,⟨x3,x0,x3,x1⟩), (24,⟨x0,x0,x8,x1⟩), (24,⟨x0,x0,xF,x1⟩), (24,⟨x1,x0,x0,x2⟩), (24,⟨x4,x0,x0,x2⟩), (24,⟨x8,x0,x0,x2⟩),
  (24,⟨x3,x3,x0,x2⟩), (24,⟨x0,x4,x0,x2⟩), (24,⟨x0,xF,x0,x2⟩), (24,⟨x3,x0,x3,x2⟩), (24,⟨x0,x0,x4,x2⟩), (24,⟨x0,x0,xF,x2⟩), (24,⟨x1,x3,x0,x3⟩), (24,⟨x2,x3,x0,x3⟩),
  (24,⟨x0,x7,x0,x3⟩), (24,⟨x0,xB,x0,x3⟩), (24,⟨x0,x3,x1,x3⟩), (24,⟨x0,x3,x2,x3⟩), (24,⟨x1,x0,x3,x3⟩), (24,⟨x2,x0,x3,x3⟩), (24,⟨x0,x1,x3,x3⟩), (24,⟨x0,x2,x3,x3⟩),
  (24,⟨x0,x0,x7,x3⟩), (24,⟨x0,x0,xB,x3⟩), (24,⟨x1,x0,x0,x4⟩), (24,⟨x2,x0,x0,x4⟩), (24,⟨x8,x0,x0,x4⟩), (24,⟨x0,x2,x0,x4⟩), (24,⟨xC,xC,x0,x4⟩), (24,⟨x0,xF,x0,x4⟩),
  (24,⟨x0,x0,x2,x4⟩), (24,⟨xC,x0,xC,x4⟩), (24,⟨x0,x0,xF,x4⟩), (24,⟨x7,x5,x5,x5⟩), (24,⟨xD,x5,x5,x5⟩), (24,⟨x5,x7,x5,x5⟩), (24,⟨x5,xD,x5,x5⟩), (24,⟨x5,x5,x7,x5⟩),
  (24,⟨x5,x5,xD,x5⟩), (24,⟨x0,x3,x0,x7⟩), (24,⟨x0,x0,x3,x7⟩), (24,⟨x5,x5,x5,x7⟩), (24,⟨x1,x0,x0,x8⟩), (24,⟨x2,x0,x0,x8⟩), (24,⟨x4,x0,x0,x8⟩), (24,⟨x0,x1,x0,x8⟩),
  (24,⟨xC,xC,x0,x8⟩), (24,⟨x0,xF,x0,x8⟩), (24,⟨x0,x0,x1,x8⟩), (24,⟨xC,x0,xC,x8⟩), (24,⟨x0,x0,xF,x8⟩), (24,⟨xB,xA,xA,xA⟩), (24,⟨xE,xA,xA,xA⟩), (24,⟨xA,xB,xA,xA⟩),
  (24,⟨xA,xE,xA,xA⟩), (24,⟨xA,xA,xB,xA⟩), (24,⟨xA,xA,xE,xA⟩), (24,⟨x0,x3,x0,xB⟩), (24,⟨x0,x0,x3,xB⟩), (24,⟨xA,xA,xA,xB⟩), (24,⟨x4,xC,x0,xC⟩), (24,⟨x8,xC,x0,xC⟩),
  (24,⟨x0,xD,x0,xC⟩), (24,⟨x0,xE,x0,xC⟩), (24,⟨x0,xC,x4,xC⟩), (24,⟨x0,xC,x8,xC⟩), (24,⟨x4,x0,xC,xC⟩), (24,⟨x8,x0,xC,xC⟩), (24,⟨x0,x4,xC,xC⟩), (24,⟨x0,x8,xC,xC⟩),
  (24,⟨x0,x0,xD,xC⟩), (24,⟨x0,x0,xE,xC⟩), (24,⟨x0,xC,x0,xD⟩), (24,⟨x5,x5,x5,xD⟩), (24,⟨x0,x0,xC,xD⟩), (24,⟨x0,xC,x0,xE⟩), (24,⟨xA,xA,xA,xE⟩), (24,⟨x0,x0,xC,xE⟩),
  (24,⟨x0,x1,x0,xF⟩), (24,⟨x0,x2,x0,xF⟩), (24,⟨x0,x4,x0,xF⟩), (24,⟨x0,x8,x0,xF⟩), (24,⟨x0,x0,x1,xF⟩), (24,⟨x0,x0,x2,xF⟩), (24,⟨x0,x0,x4,xF⟩), (24,⟨x0,x0,x8,xF⟩)
]

def k4_10_trie : Trie16 := Trie16.ofList k4_10_cands
private lemma k4_10_bb_0 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x0 = true := by decide
private lemma k4_10_bb_1 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x1 = true := by decide
private lemma k4_10_bb_2 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x2 = true := by decide
private lemma k4_10_bb_3 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x3 = true := by decide
private lemma k4_10_bb_4 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x4 = true := by decide
private lemma k4_10_bb_5 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x5 = true := by decide
private lemma k4_10_bb_6 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x6 = true := by decide
private lemma k4_10_bb_7 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x7 = true := by decide
private lemma k4_10_bb_8 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x8 = true := by decide
private lemma k4_10_bb_9 : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie x9 = true := by decide
private lemma k4_10_bb_A : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie xA = true := by decide
private lemma k4_10_bb_B : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie xB = true := by decide
private lemma k4_10_bb_C : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie xC = true := by decide
private lemma k4_10_bb_D : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie xD = true := by decide
private lemma k4_10_bb_E : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie xE = true := by decide
private lemma k4_10_bb_F : bbCheckQ0 k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_trie xF = true := by decide
lemma k4_10_cands_complete (g : Bits16) (hnc : isConst16 g = false) (hle : k4_10_W g ≤ 24) :
    ∃ w, (w, g) ∈ k4_10_cands := by
  apply bbCheckQ0_sound k4_10_ws0 k4_10_ws1 k4_10_ws2 k4_10_ws3 24 k4_10_cands ?_ g hnc hle
  intro q0; rcases q0 with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact k4_10_bb_0
  · exact k4_10_bb_8
  · exact k4_10_bb_4
  · exact k4_10_bb_C
  · exact k4_10_bb_2
  · exact k4_10_bb_A
  · exact k4_10_bb_6
  · exact k4_10_bb_E
  · exact k4_10_bb_1
  · exact k4_10_bb_9
  · exact k4_10_bb_5
  · exact k4_10_bb_D
  · exact k4_10_bb_3
  · exact k4_10_bb_B
  · exact k4_10_bb_7
  · exact k4_10_bb_F
lemma k4_10_cands_sorted : isSortedCand k4_10_cands = true := by decide
lemma k4_10_cands_W_ok : k4_10_cands.all (fun p => p.1 == k4_10_W p.2) = true := by decide
lemma k4_10_cands_mem_W {w : ℕ} {g : Bits16} (h : (w, g) ∈ k4_10_cands) : w = k4_10_W g := by
  have := List.all_eq_true.mp k4_10_cands_W_ok (w, g) h; simpa [beq_iff_eq] using this

def k4_10_reps : List Bits16 := [⟨x1,x0,x0,x0⟩, ⟨xF,xF,x0,x0⟩, ⟨xF,x0,xF,x0⟩, ⟨x3,x3,x3,x3⟩, ⟨x5,x5,x5,x5⟩, ⟨x3,x0,x0,x0⟩, ⟨x5,x0,x0,x0⟩, ⟨x1,x1,x0,x0⟩, ⟨x1,x0,x1,x0⟩, ⟨xF,xF,xF,x3⟩, ⟨xF,xF,xF,x7⟩]
def k4_10_inRepsZ2 (g : Bits16) : Bool :=
  allQ4 fun f0 f1 f2 f3 =>
    let g1 := if f0 then flipBit0 g else g
    let g2 := if f1 then flipBit1 g1 else g1
    let g3 := if f2 then flipBit2 g2 else g2
    let g4 := if f3 then flipBit3 g3 else g3
    !(k4_10_reps.contains g4)
private lemma k4_10_z2_ok : checkAllSorted 15 (fun p => !(k4_10_inRepsZ2 p.2)) k4_10_cands = true := by decide
lemma k4_10_exists_z2_rep (g : Bits16) (hnc : isConst16 g = false) (hle : k4_10_W g ≤ 15) :
    ∃ f0 f1 f2 f3 : Bool,
      (let g1 := if f0 then flipBit0 g else g;
       let g2 := if f1 then flipBit1 g1 else g1;
       let g3 := if f2 then flipBit2 g2 else g2;
       if f3 then flipBit3 g3 else g3) ∈ k4_10_reps := by
  rcases k4_10_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k4_10_cands_mem_W hmem
  have hchk := checkAllSorted_sound k4_10_cands_sorted k4_10_z2_ok hmem (by dsimp; omega)
  simp only [Bool.not_eq_true'] at hchk
  by_contra hnone
  have hall : k4_10_inRepsZ2 g = true := by
    unfold k4_10_inRepsZ2
    have h4 : ∀ (P : Bool → Bool → Bool → Bool → Bool), (∀ a b c d, P a b c d = true) → allQ4 P = true := by
      intro P h; unfold allQ4 allQ3 allQ2 allQ1; simp only [h, Bool.and_self]
    exact h4 _ (fun f0 f1 f2 f3 => by
      dsimp only
      cases hc : k4_10_reps.contains _
      · rfl
      · exfalso; exact hnone ⟨f0, f1, f2, f3, List.contains_iff_mem.mp hc⟩)
  rw [hall] at hchk; cases hchk

private lemma k4_10_cands_ge_min : k4_10_cands.all (fun p => Nat.ble 12 p.1) = true := by decide
lemma k4_10_min_W (g : Bits16) (hnc : isConst16 g = false) (hle : k4_10_W g ≤ 15) : 12 ≤ k4_10_W g := by
  rcases k4_10_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k4_10_cands_mem_W hmem
  have hge := List.all_eq_true.mp k4_10_cands_ge_min (w, g) hmem
  simp only [Nat.ble_eq] at hge; omega

def k4F01 : List (Fin 40) := [⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩]
def k4F012 : List (Fin 40) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨16, by omega⟩, ⟨17, by omega⟩, ⟨18, by omega⟩, ⟨19, by omega⟩, ⟨28, by omega⟩, ⟨29, by omega⟩, ⟨30, by omega⟩, ⟨31, by omega⟩]
def k4RestFaces : List (Fin 40) := [
  ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩, ⟨24, by omega⟩, ⟨25, by omega⟩, ⟨26, by omega⟩, ⟨27, by omega⟩,
  ⟨20, by omega⟩, ⟨21, by omega⟩, ⟨22, by omega⟩, ⟨23, by omega⟩, ⟨32, by omega⟩, ⟨33, by omega⟩, ⟨34, by omega⟩, ⟨35, by omega⟩, ⟨36, by omega⟩, ⟨37, by omega⟩, ⟨38, by omega⟩, ⟨39, by omega⟩
]
private lemma k4AllFaces_nodup : (k4F01 ++ k4F012 ++ k4RestFaces).Nodup := by decide

def k4_surp (g0 g1 g2 g3 : Bits16) (F : Fin 40) : ℕ :=
  2 * faceSMin5 g0 g1 g2 g3 constTrue16 F - k4_10_faceCharge5 g0 g1 g2 g3 constTrue16 F

lemma k4_surp_f01_eq (g0 g1 g2 g3 : Bits16) :
    (k4F01.map (k4_surp g0 g1 constFalse16 constFalse16)).sum = (k4F01.map (k4_surp g0 g1 g2 g3)).sum := by
  simp only [k4F01, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k4_surp, faceSMin5, k4_10_faceCharge5]

lemma k4_surp_f012_eq (g0 g1 g2 g3 : Bits16) :
    (k4F012.map (k4_surp g0 g1 g2 constFalse16)).sum = (k4F012.map (k4_surp g0 g1 g2 g3)).sum := by
  simp only [k4F012, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k4_surp, faceSMin5, k4_10_faceCharge5]

lemma k4_10_lb_le (g0 g1 g2 g3 : Bits16) :
    k4_10_W g0 + k4_10_W g1 + k4_10_W g2 + k4_10_W g3 +
      (k4F01.map (k4_surp g0 g1 constFalse16 constFalse16)).sum +
      (k4F012.map (k4_surp g0 g1 g2 constFalse16)).sum +
      (k4RestFaces.map (k4_surp g0 g1 g2 g3)).sum ≤
      2 * totalSMin (mkG5 g0 g1 g2 g3 constTrue16) := by
  set G := mkG5 g0 g1 g2 g3 constTrue16
  have hfc_sum := k4_10_sum_faceCharge G
  have hfc_le : ∀ F : Fin 40, k4_10_faceCharge5 g0 g1 g2 g3 constTrue16 F ≤ 2 * faceSMin5 g0 g1 g2 g3 constTrue16 F := by
    intro F; rw [show faceSMin5 g0 g1 g2 g3 constTrue16 F = faceSMin G F from faceSMin5_eq G F]
    exact k4_10_faceCharge_le G rfl F
  have hlist : ((k4F01 ++ k4F012 ++ k4RestFaces).map (k4_surp g0 g1 g2 g3)).sum ≤ ∑ F : Fin 40, k4_surp g0 g1 g2 g3 F :=
    list_sum_le_finset_sum k4AllFaces_nodup
  simp only [List.map_append, List.sum_append] at hlist
  rw [k4_surp_f01_eq g0 g1 g2 g3, k4_surp_f012_eq g0 g1 g2 g3]
  have h3 : (∑ F : Fin 40, k4_10_faceCharge5 g0 g1 g2 g3 constTrue16 F) + (∑ F : Fin 40, k4_surp g0 g1 g2 g3 F) = 2 * totalSMin G := by
    rw [← Finset.sum_add_distrib]; unfold totalSMin; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro F _
    have hle := hfc_le F; dsimp only [k4_surp]; rw [← faceSMin5_eq G F]; dsimp only [G, mkG5]; omega
  dsimp only [G, mkG5] at hfc_sum; omega

def k4_10_checkQuad (g0 g1 g2 g3 : Bits16) (lb0 : ℕ) : Bool :=
  let lb := accSurplusTo 61 (k4_surp g0 g1 g2 g3) k4RestFaces lb0
  Nat.ble 61 lb || Nat.ble 61 (lb + 2 * totalE5_5 g0 g1 g2 g3 constTrue16)

lemma k4_10_checkQuad_sound (g0 g1 g2 g3 : Bits16) (lb0 : ℕ)
    (hlb : lb0 ≤ k4_10_W g0 + k4_10_W g1 + k4_10_W g2 + k4_10_W g3 +
      (k4F01.map (k4_surp g0 g1 constFalse16 constFalse16)).sum +
      (k4F012.map (k4_surp g0 g1 g2 constFalse16)).sum)
    (h : k4_10_checkQuad g0 g1 g2 g3 lb0 = true) :
    31 ≤ totalCoupledDefect (mkG5 g0 g1 g2 g3 constTrue16) := by
  set G := mkG5 g0 g1 g2 g3 constTrue16
  have hacc := accSurplusTo_le 61 (k4_surp g0 g1 g2 g3) k4RestFaces lb0
  have hle : k4_10_W g0 + k4_10_W g1 + k4_10_W g2 + k4_10_W g3 + (k4F01.map (k4_surp g0 g1 constFalse16 constFalse16)).sum + (k4F012.map (k4_surp g0 g1 g2 constFalse16)).sum + (k4RestFaces.map (k4_surp g0 g1 g2 g3)).sum ≤ 2 * totalSMin G := k4_10_lb_le g0 g1 g2 g3
  have he5 : totalE5_5 g0 g1 g2 g3 constTrue16 = totalE5 G := by
    simpa [G, mkG5] using totalE5_5_eq G
  unfold k4_10_checkQuad at h; simp only [Bool.or_eq_true, Nat.ble_eq] at h
  unfold totalCoupledDefect
  rcases h with h1 | h2 <;> omega

set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_0_ok :
    checkAllSorted 16 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x1,x0,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x1,x0,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x1,x0,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_1_c0 :
    checkAllSortedIdx 16 0 8 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,xF,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_1_c1 :
    checkAllSortedIdx 16 8 9 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,xF,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_1_c2 :
    checkAllSortedIdx 16 9 23 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,xF,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_1_c3 :
    checkAllSortedIdx 16 23 24 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,xF,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_1_c4 :
    checkAllSortedIdx 16 24 776 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,xF,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
private lemma k4_10_rep_1_ok :
    checkAllSorted 16 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,xF,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,xF,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  refine checkAllSorted_of_idx (start := 0) (hi := 776) (by decide) ?_
  exact checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (k4_10_rep_1_c0) k4_10_rep_1_c1 (by omega) (by omega)) k4_10_rep_1_c2 (by omega) (by omega)) k4_10_rep_1_c3 (by omega) (by omega)) k4_10_rep_1_c4 (by omega) (by omega)
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_2_c0 :
    checkAllSortedIdx 16 0 12 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,x0,xF,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_2_c1 :
    checkAllSortedIdx 16 12 21 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,x0,xF,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_2_c2 :
    checkAllSortedIdx 16 21 110 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,x0,xF,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_2_c3 :
    checkAllSortedIdx 16 110 776 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,x0,xF,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
private lemma k4_10_rep_2_ok :
    checkAllSorted 16 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,x0,xF,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,x0,xF,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  refine checkAllSorted_of_idx (start := 0) (hi := 776) (by decide) ?_
  exact checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (k4_10_rep_2_c0) k4_10_rep_2_c1 (by omega) (by omega)) k4_10_rep_2_c2 (by omega) (by omega)) k4_10_rep_2_c3 (by omega) (by omega)
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_3_c0 :
    checkAllSortedIdx 16 0 4 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_3_c1 :
    checkAllSortedIdx 16 4 9 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_3_c2 :
    checkAllSortedIdx 16 9 13 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_3_c3 :
    checkAllSortedIdx 16 13 15 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_3_c4 :
    checkAllSortedIdx 16 15 16 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_3_c5 :
    checkAllSortedIdx 16 16 17 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_3_c6 :
    checkAllSortedIdx 16 17 22 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_3_c7 :
    checkAllSortedIdx 16 22 61 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_3_c8 :
    checkAllSortedIdx 16 61 776 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) 0 k4_10_cands = true := by
  decide
private lemma k4_10_rep_3_ok :
    checkAllSorted 16 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x3,x3,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x3,x3,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  refine checkAllSorted_of_idx (start := 0) (hi := 776) (by decide) ?_
  exact checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (k4_10_rep_3_c0) k4_10_rep_3_c1 (by omega) (by omega)) k4_10_rep_3_c2 (by omega) (by omega)) k4_10_rep_3_c3 (by omega) (by omega)) k4_10_rep_3_c4 (by omega) (by omega)) k4_10_rep_3_c5 (by omega) (by omega)) k4_10_rep_3_c6 (by omega) (by omega)) k4_10_rep_3_c7 (by omega) (by omega)) k4_10_rep_3_c8 (by omega) (by omega)
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_4_ok :
    checkAllSorted 16 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x5,x5,x5,x5⟩ p1.2 constFalse16 constFalse16) k4F01 (12 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x5,x5,x5,x5⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x5,x5,x5,x5⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_5_ok :
    checkAllSorted 15 (fun p1 => !Nat.ble 15 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x3,x0,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (15 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x3,x0,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x3,x0,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_6_ok :
    checkAllSorted 15 (fun p1 => !Nat.ble 15 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x5,x0,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (15 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x5,x0,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x5,x0,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_7_ok :
    checkAllSorted 15 (fun p1 => !Nat.ble 15 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x1,x1,x0,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (15 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x1,x1,x0,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x1,x1,x0,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_8_ok :
    checkAllSorted 15 (fun p1 => !Nat.ble 15 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨x1,x0,x1,x0⟩ p1.2 constFalse16 constFalse16) k4F01 (15 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨x1,x0,x1,x0⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨x1,x0,x1,x0⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_9_ok :
    checkAllSorted 15 (fun p1 => !Nat.ble 15 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,xF,xF,x3⟩ p1.2 constFalse16 constFalse16) k4F01 (15 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,xF,xF,x3⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,xF,xF,x3⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k4_10_rep_10_ok :
    checkAllSorted 15 (fun p1 => !Nat.ble 15 p1.1 || (let lb2 := accSurplusTo (61 - 2 * p1.1) (k4_surp ⟨xF,xF,xF,x7⟩ p1.2 constFalse16 constFalse16) k4F01 (15 + p1.1); Nat.ble 61 (lb2 + 2 * p1.1) || checkAllSorted ((60 - lb2) / 2) (fun p2 => !Nat.ble p1.1 p2.1 || (let lb3 := accSurplusTo (61 - p2.1) (k4_surp ⟨xF,xF,xF,x7⟩ p1.2 p2.2 constFalse16) k4F012 (lb2 + p2.1); Nat.ble 61 (lb3 + p2.1) || checkAllSorted (60 - lb3) (fun p3 => !Nat.ble p2.1 p3.1 || k4_10_checkQuad ⟨xF,xF,xF,x7⟩ p1.2 p2.2 p3.2 (lb3 + p3.1)) k4_10_cands)) k4_10_cands)) k4_10_cands = true := by
  decide

theorem case_k4_10_defect_ge_31 (G : Fin 5 → Bits16)
    (h0 : isConst16 (G 0) = false) (h1 : isConst16 (G 1) = false)
    (h2 : isConst16 (G 2) = false) (h3 : isConst16 (G 3) = false)
    (hc4 : G 4 = constTrue16)
    (h01 : k4_10_W (G 0) ≤ k4_10_W (G 1)) (h12 : k4_10_W (G 1) ≤ k4_10_W (G 2))
    (h23 : k4_10_W (G 2) ≤ k4_10_W (G 3)) :
    31 ≤ totalCoupledDefect G := by
  have hsum := k4_10_W_sum_le G hc4
  by_cases hbig : 61 ≤ k4_10_W (G 0) + k4_10_W (G 1) + k4_10_W (G 2) + k4_10_W (G 3)
  · unfold totalCoupledDefect; omega
  · have hle0 : k4_10_W (G 0) ≤ 15 := by omega
    rcases k4_10_exists_z2_rep (G 0) h0 hle0 with ⟨f0, f1, f2, f3, hrep⟩
    set G' := applyZ2 f0 f1 f2 f3 G
    rw [← totalCoupledDefect_applyZ2 f0 f1 f2 f3 G]
    change 31 ≤ totalCoupledDefect G'
    have hW_inv : ∀ p : Fin 5, k4_10_W (G' p) = k4_10_W (G p) :=
      applyZ2_inv f0 f1 f2 f3 G k4_10_W k4_10_W_flipBit0 k4_10_W_flipBit1 k4_10_W_flipBit2 k4_10_W_flipBit3
    have hnc_inv : ∀ p : Fin 5, isConst16 (G' p) = isConst16 (G p) :=
      applyZ2_inv f0 f1 f2 f3 G isConst16 isConst16_flipBit0 isConst16_flipBit1 isConst16_flipBit2 isConst16_flipBit3
    have hc4' : G' 4 = constTrue16 := applyZ2_constTrue f0 f1 f2 f3 G 4 hc4
    have hG'0 : G' 0 ∈ k4_10_reps := by dsimp only [G']; rw [applyZ2_zero]; exact hrep
    have hmin0 : 12 ≤ k4_10_W (G' 0) := by rw [hW_inv 0]; exact k4_10_min_W (G 0) h0 hle0
    have h01' : k4_10_W (G' 0) ≤ k4_10_W (G' 1) := by rw [hW_inv 0, hW_inv 1]; exact h01
    have h12' : k4_10_W (G' 1) ≤ k4_10_W (G' 2) := by rw [hW_inv 1, hW_inv 2]; exact h12
    have h23' : k4_10_W (G' 2) ≤ k4_10_W (G' 3) := by rw [hW_inv 2, hW_inv 3]; exact h23
    have hsum' : k4_10_W (G' 0) + k4_10_W (G' 1) + k4_10_W (G' 2) + k4_10_W (G' 3) ≤ 60 := by
      rw [hW_inv 0, hW_inv 1, hW_inv 2, hW_inv 3]; omega
    have hnc1' : isConst16 (G' 1) = false := by rw [hnc_inv 1]; exact h1
    have hnc2' : isConst16 (G' 2) = false := by rw [hnc_inv 2]; exact h2
    have hnc3' : isConst16 (G' 3) = false := by rw [hnc_inv 3]; exact h3
    rcases k4_10_cands_complete (G' 1) hnc1' (by omega) with ⟨w1, hmem1⟩
    have hw1 := k4_10_cands_mem_W hmem1
    rcases k4_10_cands_complete (G' 2) hnc2' (by omega) with ⟨w2, hmem2⟩
    have hw2 := k4_10_cands_mem_W hmem2
    rcases k4_10_cands_complete (G' 3) hnc3' (by omega) with ⟨w3, hmem3⟩
    have hw3 := k4_10_cands_mem_W hmem3
    rw [← mkG5_eta G', hc4']
    simp only [k4_10_reps, List.mem_cons, List.not_mem_nil, or_false] at hG'0
    rcases hG'0 with hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨x1,x0,x0,x0⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_0_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨x1,x0,x0,x0⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨x1,x0,x0,x0⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨x1,x0,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨x1,x0,x0,x0⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨x1,x0,x0,x0⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨x1,x0,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨x1,x0,x0,x0⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨xF,xF,x0,x0⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_1_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨xF,xF,x0,x0⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨xF,xF,x0,x0⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨xF,xF,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨xF,xF,x0,x0⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨xF,xF,x0,x0⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨xF,xF,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨xF,xF,x0,x0⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨xF,x0,xF,x0⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_2_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨xF,x0,xF,x0⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨xF,x0,xF,x0⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨xF,x0,xF,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨xF,x0,xF,x0⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨xF,x0,xF,x0⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨xF,x0,xF,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨xF,x0,xF,x0⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨x3,x3,x3,x3⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_3_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨x3,x3,x3,x3⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨x3,x3,x3,x3⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨x3,x3,x3,x3⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨x3,x3,x3,x3⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨x3,x3,x3,x3⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨x3,x3,x3,x3⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨x3,x3,x3,x3⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨x3,x3,x3,x3⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨x3,x3,x3,x3⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨x3,x3,x3,x3⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨x3,x3,x3,x3⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨x5,x5,x5,x5⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_4_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨x5,x5,x5,x5⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨x5,x5,x5,x5⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨x5,x5,x5,x5⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨x5,x5,x5,x5⟩ (G' 1) constFalse16 constFalse16) k4F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨x5,x5,x5,x5⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨x5,x5,x5,x5⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨x5,x5,x5,x5⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨x5,x5,x5,x5⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨x5,x5,x5,x5⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨x5,x5,x5,x5⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨x5,x5,x5,x5⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨x3,x0,x0,x0⟩ = 15 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_5_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 15 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨x3,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨x3,x0,x0,x0⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨x3,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨x3,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨x3,x0,x0,x0⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨x3,x0,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨x3,x0,x0,x0⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨x3,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨x3,x0,x0,x0⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨x3,x0,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨x3,x0,x0,x0⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨x5,x0,x0,x0⟩ = 15 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_6_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 15 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨x5,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨x5,x0,x0,x0⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨x5,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨x5,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨x5,x0,x0,x0⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨x5,x0,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨x5,x0,x0,x0⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨x5,x0,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨x5,x0,x0,x0⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨x5,x0,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨x5,x0,x0,x0⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨x1,x1,x0,x0⟩ = 15 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_7_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 15 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨x1,x1,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨x1,x1,x0,x0⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨x1,x1,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨x1,x1,x0,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨x1,x1,x0,x0⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨x1,x1,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨x1,x1,x0,x0⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨x1,x1,x0,x0⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨x1,x1,x0,x0⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨x1,x1,x0,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨x1,x1,x0,x0⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨x1,x0,x1,x0⟩ = 15 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_8_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 15 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨x1,x0,x1,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨x1,x0,x1,x0⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨x1,x0,x1,x0⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨x1,x0,x1,x0⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨x1,x0,x1,x0⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨x1,x0,x1,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨x1,x0,x1,x0⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨x1,x0,x1,x0⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨x1,x0,x1,x0⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨x1,x0,x1,x0⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨x1,x0,x1,x0⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨xF,xF,xF,x3⟩ = 15 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_9_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 15 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨xF,xF,xF,x3⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨xF,xF,xF,x3⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨xF,xF,xF,x3⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨xF,xF,xF,x3⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨xF,xF,xF,x3⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨xF,xF,xF,x3⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨xF,xF,xF,x3⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨xF,xF,xF,x3⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨xF,xF,xF,x3⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨xF,xF,xF,x3⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨xF,xF,xF,x3⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k4_10_W ⟨xF,xF,xF,x7⟩ = 15 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k4_10_cands_sorted k4_10_rep_10_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 15 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - 2 * w1) (k4_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1)
        have hlb2_le : lb2 ≤ k4_10_W ⟨xF,xF,xF,x7⟩ + k4_10_W (G' 1) + (k4F01.map (k4_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16 constFalse16)).sum := by
          have := accSurplusTo_le (61 - 2 * w1) (k4_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16 constFalse16) k4F01 (15 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k4_10_lb_le ⟨xF,xF,xF,x7⟩ (G' 1) (G' 2) (G' 3)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + 2 * w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k4_10_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · set lb3 := accSurplusTo (61 - w2) (k4_surp ⟨xF,xF,xF,x7⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2)
              have hlb3_le : lb3 ≤ k4_10_W ⟨xF,xF,xF,x7⟩ + k4_10_W (G' 1) + k4_10_W (G' 2) + (k4F01.map (k4_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16 constFalse16)).sum + (k4F012.map (k4_surp ⟨xF,xF,xF,x7⟩ (G' 1) (G' 2) constFalse16)).sum := by
                have := accSurplusTo_le (61 - w2) (k4_surp ⟨xF,xF,xF,x7⟩ (G' 1) (G' 2) constFalse16) k4F012 (lb2 + w2); omega
              simp only [Bool.or_eq_true, Nat.ble_eq] at hok3
              rcases hok3 with hpre2 | hok4
              · unfold totalCoupledDefect; omega
              · by_cases hbig3 : 61 ≤ lb3 + w3
                · unfold totalCoupledDefect; omega
                · have hchk3 := checkAllSorted_sound k4_10_cands_sorted hok4 hmem3 (by dsimp; omega)
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk3
                  rcases hchk3 with hlt3 | hok5
                  · exfalso; dsimp only at hlt3; have hle_t : Nat.ble w2 w3 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt3; cases hlt3
                  · exact k4_10_checkQuad_sound ⟨xF,xF,xF,x7⟩ (G' 1) (G' 2) (G' 3) (lb3 + w3) (by omega) hok5

end NashM5
