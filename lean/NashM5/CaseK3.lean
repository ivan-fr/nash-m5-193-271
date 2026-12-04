import NashM5.Q5Model

/-!
# Case `k = 3` (Subcases `1+1` and `2+0`) in Pure Lean 4

Proves `31 ≤ totalCoupledDefect G` for every 5-player sign table `G` with exactly
three nonconstant players (slots `0, 1, 2`) and two constant players (slots `3, 4`).
Uses pre-`g2` surplus pruning on `{0,1,3}/{0,1,4}` plus early-exit `accSurplusTo`.
Pure kernel verification only.
-/

namespace NashM5
set_option maxRecDepth 16000

def k3F01 : List (Fin 40) := [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩]
def k3RestFaces : List (Fin 40) := [
  ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩, ⟨16, by omega⟩, ⟨17, by omega⟩, ⟨18, by omega⟩, ⟨19, by omega⟩,
  ⟨24, by omega⟩, ⟨25, by omega⟩, ⟨26, by omega⟩, ⟨27, by omega⟩, ⟨28, by omega⟩, ⟨29, by omega⟩, ⟨30, by omega⟩, ⟨31, by omega⟩, ⟨20, by omega⟩, ⟨21, by omega⟩, ⟨22, by omega⟩, ⟨23, by omega⟩,
  ⟨32, by omega⟩, ⟨33, by omega⟩, ⟨34, by omega⟩, ⟨35, by omega⟩, ⟨36, by omega⟩, ⟨37, by omega⟩, ⟨38, by omega⟩, ⟨39, by omega⟩
]
private lemma k3AllFaces_nodup : (k3F01 ++ k3RestFaces).Nodup := by decide

/-! ### Subcase `k3_11` -/

def k3_11_ws0 (q0 : N4) : ℕ :=
  sq2cDiff2 q0.a q0.b q0.c q0.d
def k3_11_ws1 (q0 q1 : N4) : ℕ :=
  sq1c true q0.a q0.c q1.a q1.c + sq1c true q0.b q0.d q1.b q1.d + sq1c false q0.a q0.b q1.a q1.b + sq1c false q0.c q0.d q1.c q1.d + sq2cDiff2 q1.a q1.b q1.c q1.d
def k3_11_ws2 (q0 q2 : N4) : ℕ :=
  sq1c true q0.a q0.c q2.a q2.c + sq1c true q0.b q0.d q2.b q2.d + sq1c false q0.a q0.b q2.a q2.b + sq1c false q0.c q0.d q2.c q2.d + sq2cDiff2 q2.a q2.b q2.c q2.d
def k3_11_ws3 (q0 q1 q2 q3 : N4) : ℕ :=
  sqUniv2 q0.a q1.a q2.a q3.a + sqUniv2 q0.c q1.c q2.c q3.c + sqUniv2 q0.b q1.b q2.b q3.b + sqUniv2 q0.d q1.d q2.d q3.d + sq1c true q1.a q1.c q3.a q3.c + sq1c true q1.b q1.d q3.b q3.d + sq1c false q1.a q1.b q3.a q3.b + sq1c false q1.c q1.d q3.c q3.d + sq1c true q2.a q2.c q3.a q3.c + sq1c true q2.b q2.d q3.b q3.d + sq1c false q2.a q2.b q3.a q3.b + sq1c false q2.c q2.d q3.c q3.d + sq2cDiff2 q3.a q3.b q3.c q3.d
def k3_11_W (g : Bits16) : ℕ :=
  k3_11_ws0 g.q0 + k3_11_ws1 g.q0 g.q1 + k3_11_ws2 g.q0 g.q2 + k3_11_ws3 g.q0 g.q1 g.q2 g.q3

lemma k3_11_W_flipBit0 (g : Bits16) : k3_11_W (flipBit0 g) = k3_11_W g := by
  unfold k3_11_W k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 flipBit0
  rw [sqUniv2_flipV g.q0.a g.q1.a g.q2.a g.q3.a, sqUniv2_flipV g.q0.c g.q1.c g.q2.c g.q3.c, sqUniv2_flipV g.q0.b g.q1.b g.q2.b g.q3.b, sqUniv2_flipV g.q0.d g.q1.d g.q2.d g.q3.d, sq1c_flipV true g.q0.a g.q0.c g.q2.a g.q2.c, sq1c_flipV true g.q1.a g.q1.c g.q3.a g.q3.c, sq1c_flipV true g.q0.b g.q0.d g.q2.b g.q2.d, sq1c_flipV true g.q1.b g.q1.d g.q3.b g.q3.d, sq1c_flipV false g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipV false g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipV false g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipV false g.q1.c g.q1.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cDiff2 = _f_sq2cDiff2, sqUniv2 = _f_sqUniv2
  ring
lemma k3_11_W_flipBit1 (g : Bits16) : k3_11_W (flipBit1 g) = k3_11_W g := by
  unfold k3_11_W k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 flipBit1
  rw [sqUniv2_flipH g.q0.a g.q1.a g.q2.a g.q3.a, sqUniv2_flipH g.q0.c g.q1.c g.q2.c g.q3.c, sqUniv2_flipH g.q0.b g.q1.b g.q2.b g.q3.b, sqUniv2_flipH g.q0.d g.q1.d g.q2.d g.q3.d, sq1c_flipV true g.q0.a g.q0.c g.q1.a g.q1.c, sq1c_flipV true g.q2.a g.q2.c g.q3.a g.q3.c, sq1c_flipV true g.q0.b g.q0.d g.q1.b g.q1.d, sq1c_flipV true g.q2.b g.q2.d g.q3.b g.q3.d, sq1c_flipV false g.q0.a g.q0.b g.q1.a g.q1.b, sq1c_flipV false g.q2.a g.q2.b g.q3.a g.q3.b, sq1c_flipV false g.q0.c g.q0.d g.q1.c g.q1.d, sq1c_flipV false g.q2.c g.q2.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cDiff2 = _f_sq2cDiff2, sqUniv2 = _f_sqUniv2
  ring
lemma k3_11_W_flipBit2 (g : Bits16) : k3_11_W (flipBit2 g) = k3_11_W g := by
  unfold k3_11_W k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 flipBit2
  rw [sq1c_flipH true g.q0.a g.q0.c g.q2.a g.q2.c, sq1c_flipH true g.q1.a g.q1.c g.q3.a g.q3.c, sq1c_flipH true g.q0.b g.q0.d g.q2.b g.q2.d, sq1c_flipH true g.q1.b g.q1.d g.q3.b g.q3.d, sq1c_flipH true g.q0.a g.q0.c g.q1.a g.q1.c, sq1c_flipH true g.q2.a g.q2.c g.q3.a g.q3.c, sq1c_flipH true g.q0.b g.q0.d g.q1.b g.q1.d, sq1c_flipH true g.q2.b g.q2.d g.q3.b g.q3.d, sq2cDiff2_flipV g.q0.a g.q0.b g.q0.c g.q0.d, sq2cDiff2_flipV g.q2.a g.q2.b g.q2.c g.q2.d, sq2cDiff2_flipV g.q1.a g.q1.b g.q1.c g.q1.d, sq2cDiff2_flipV g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cDiff2 = _f_sq2cDiff2, sqUniv2 = _f_sqUniv2
  ring
lemma k3_11_W_flipBit3 (g : Bits16) : k3_11_W (flipBit3 g) = k3_11_W g := by
  unfold k3_11_W k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 flipBit3
  rw [sq1c_flipH false g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipH false g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipH false g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipH false g.q1.c g.q1.d g.q3.c g.q3.d, sq1c_flipH false g.q0.a g.q0.b g.q1.a g.q1.b, sq1c_flipH false g.q2.a g.q2.b g.q3.a g.q3.b, sq1c_flipH false g.q0.c g.q0.d g.q1.c g.q1.d, sq1c_flipH false g.q2.c g.q2.d g.q3.c g.q3.d, sq2cDiff2_flipH g.q0.a g.q0.b g.q0.c g.q0.d, sq2cDiff2_flipH g.q2.a g.q2.b g.q2.c g.q2.d, sq2cDiff2_flipH g.q1.a g.q1.b g.q1.c g.q1.d, sq2cDiff2_flipH g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cDiff2 = _f_sq2cDiff2, sqUniv2 = _f_sqUniv2
  ring

def k3_11_faceCharge5 (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g0.q0.a g0.q1.a g0.q2.a g0.q3.a + sqUniv2 g1.q0.a g1.q1.a g1.q2.a g1.q3.a + sqUniv2 g2.q0.a g2.q1.a g2.q2.a g2.q3.a
  | 1 => sqUniv2 g0.q0.c g0.q1.c g0.q2.c g0.q3.c + sqUniv2 g1.q0.c g1.q1.c g1.q2.c g1.q3.c + sqUniv2 g2.q0.c g2.q1.c g2.q2.c g2.q3.c
  | 2 => sqUniv2 g0.q0.b g0.q1.b g0.q2.b g0.q3.b + sqUniv2 g1.q0.b g1.q1.b g1.q2.b g1.q3.b + sqUniv2 g2.q0.b g2.q1.b g2.q2.b g2.q3.b
  | 3 => sqUniv2 g0.q0.d g0.q1.d g0.q2.d g0.q3.d + sqUniv2 g1.q0.d g1.q1.d g1.q2.d g1.q3.d + sqUniv2 g2.q0.d g2.q1.d g2.q2.d g2.q3.d
  | 4 => sq1c true g0.q0.a g0.q0.c g0.q2.a g0.q2.c + sq1c true g1.q0.a g1.q0.c g1.q2.a g1.q2.c
  | 5 => sq1c true g0.q1.a g0.q1.c g0.q3.a g0.q3.c + sq1c true g1.q1.a g1.q1.c g1.q3.a g1.q3.c
  | 6 => sq1c true g0.q0.b g0.q0.d g0.q2.b g0.q2.d + sq1c true g1.q0.b g1.q0.d g1.q2.b g1.q2.d
  | 7 => sq1c true g0.q1.b g0.q1.d g0.q3.b g0.q3.d + sq1c true g1.q1.b g1.q1.d g1.q3.b g1.q3.d
  | 8 => sq1c false g0.q0.a g0.q0.b g0.q2.a g0.q2.b + sq1c false g1.q0.a g1.q0.b g1.q2.a g1.q2.b
  | 9 => sq1c false g0.q1.a g0.q1.b g0.q3.a g0.q3.b + sq1c false g1.q1.a g1.q1.b g1.q3.a g1.q3.b
  | 10 => sq1c false g0.q0.c g0.q0.d g0.q2.c g0.q2.d + sq1c false g1.q0.c g1.q0.d g1.q2.c g1.q2.d
  | 11 => sq1c false g0.q1.c g0.q1.d g0.q3.c g0.q3.d + sq1c false g1.q1.c g1.q1.d g1.q3.c g1.q3.d
  | 12 => sq1c true g0.q0.a g0.q0.c g0.q1.a g0.q1.c + sq1c true g2.q0.a g2.q0.c g2.q2.a g2.q2.c
  | 13 => sq1c true g0.q2.a g0.q2.c g0.q3.a g0.q3.c + sq1c true g2.q1.a g2.q1.c g2.q3.a g2.q3.c
  | 14 => sq1c true g0.q0.b g0.q0.d g0.q1.b g0.q1.d + sq1c true g2.q0.b g2.q0.d g2.q2.b g2.q2.d
  | 15 => sq1c true g0.q2.b g0.q2.d g0.q3.b g0.q3.d + sq1c true g2.q1.b g2.q1.d g2.q3.b g2.q3.d
  | 16 => sq1c false g0.q0.a g0.q0.b g0.q1.a g0.q1.b + sq1c false g2.q0.a g2.q0.b g2.q2.a g2.q2.b
  | 17 => sq1c false g0.q2.a g0.q2.b g0.q3.a g0.q3.b + sq1c false g2.q1.a g2.q1.b g2.q3.a g2.q3.b
  | 18 => sq1c false g0.q0.c g0.q0.d g0.q1.c g0.q1.d + sq1c false g2.q0.c g2.q0.d g2.q2.c g2.q2.d
  | 19 => sq1c false g0.q2.c g0.q2.d g0.q3.c g0.q3.d + sq1c false g2.q1.c g2.q1.d g2.q3.c g2.q3.d
  | 20 => sq2cDiff2 g0.q0.a g0.q0.b g0.q0.c g0.q0.d
  | 21 => sq2cDiff2 g0.q2.a g0.q2.b g0.q2.c g0.q2.d
  | 22 => sq2cDiff2 g0.q1.a g0.q1.b g0.q1.c g0.q1.d
  | 23 => sq2cDiff2 g0.q3.a g0.q3.b g0.q3.c g0.q3.d
  | 24 => sq1c true g1.q0.a g1.q0.c g1.q1.a g1.q1.c + sq1c true g2.q0.a g2.q0.c g2.q1.a g2.q1.c
  | 25 => sq1c true g1.q2.a g1.q2.c g1.q3.a g1.q3.c + sq1c true g2.q2.a g2.q2.c g2.q3.a g2.q3.c
  | 26 => sq1c true g1.q0.b g1.q0.d g1.q1.b g1.q1.d + sq1c true g2.q0.b g2.q0.d g2.q1.b g2.q1.d
  | 27 => sq1c true g1.q2.b g1.q2.d g1.q3.b g1.q3.d + sq1c true g2.q2.b g2.q2.d g2.q3.b g2.q3.d
  | 28 => sq1c false g1.q0.a g1.q0.b g1.q1.a g1.q1.b + sq1c false g2.q0.a g2.q0.b g2.q1.a g2.q1.b
  | 29 => sq1c false g1.q2.a g1.q2.b g1.q3.a g1.q3.b + sq1c false g2.q2.a g2.q2.b g2.q3.a g2.q3.b
  | 30 => sq1c false g1.q0.c g1.q0.d g1.q1.c g1.q1.d + sq1c false g2.q0.c g2.q0.d g2.q1.c g2.q1.d
  | 31 => sq1c false g1.q2.c g1.q2.d g1.q3.c g1.q3.d + sq1c false g2.q2.c g2.q2.d g2.q3.c g2.q3.d
  | 32 => sq2cDiff2 g1.q0.a g1.q0.b g1.q0.c g1.q0.d
  | 33 => sq2cDiff2 g1.q2.a g1.q2.b g1.q2.c g1.q2.d
  | 34 => sq2cDiff2 g1.q1.a g1.q1.b g1.q1.c g1.q1.d
  | 35 => sq2cDiff2 g1.q3.a g1.q3.b g1.q3.c g1.q3.d
  | 36 => sq2cDiff2 g2.q0.a g2.q0.b g2.q0.c g2.q0.d
  | 37 => sq2cDiff2 g2.q2.a g2.q2.b g2.q2.c g2.q2.d
  | 38 => sq2cDiff2 g2.q1.a g2.q1.b g2.q1.c g2.q1.d
  | _ => sq2cDiff2 g2.q3.a g2.q3.b g2.q3.c g2.q3.d

lemma k3_11_faceCharge_le (G : Fin 5 → Bits16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16) (F : Fin 40) :
    k3_11_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F ≤ 2 * faceSMin G F := by
  fin_cases F
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.c (G 0).q2.a (G 0).q2.c, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.c (G 1).q2.a (G 1).q2.c]; exact q3_1c_bound_pos_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.a (G 0).q1.c (G 0).q3.a (G 0).q3.c, ← sq1c_swap12 true (G 1).q1.a (G 1).q1.c (G 1).q3.a (G 1).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.b (G 0).q0.d (G 0).q2.b (G 0).q2.d, ← sq1c_swap12 true (G 1).q0.b (G 1).q0.d (G 1).q2.b (G 1).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.b (G 0).q1.d (G 0).q3.b (G 0).q3.d, ← sq1c_swap12 true (G 1).q1.b (G 1).q1.d (G 1).q3.b (G 1).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q0.a (G 0).q0.b (G 0).q2.a (G 0).q2.b, ← sq1c_swap12 false (G 1).q0.a (G 1).q0.b (G 1).q2.a (G 1).q2.b]; exact q3_1c_bound_neg_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q1.a (G 0).q1.b (G 0).q3.a (G 0).q3.b, ← sq1c_swap12 false (G 1).q1.a (G 1).q1.b (G 1).q3.a (G 1).q3.b]; exact q3_1c_bound_neg_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q0.c (G 0).q0.d (G 0).q2.c (G 0).q2.d, ← sq1c_swap12 false (G 1).q0.c (G 1).q0.d (G 1).q2.c (G 1).q2.d]; exact q3_1c_bound_neg_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q1.c (G 0).q1.d (G 0).q3.c (G 0).q3.d, ← sq1c_swap12 false (G 1).q1.c (G 1).q1.d (G 1).q3.c (G 1).q3.d]; exact q3_1c_bound_neg_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.c (G 0).q1.a (G 0).q1.c, ← sq1c_swap12 true (G 2).q0.a (G 2).q0.c (G 2).q2.a (G 2).q2.c]; exact q3_1c_bound_pos_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q2.a (G 0).q2.c (G 0).q3.a (G 0).q3.c, ← sq1c_swap12 true (G 2).q1.a (G 2).q1.c (G 2).q3.a (G 2).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.b (G 0).q0.d (G 0).q1.b (G 0).q1.d, ← sq1c_swap12 true (G 2).q0.b (G 2).q0.d (G 2).q2.b (G 2).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q2.b (G 0).q2.d (G 0).q3.b (G 0).q3.d, ← sq1c_swap12 true (G 2).q1.b (G 2).q1.d (G 2).q3.b (G 2).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q0.a (G 0).q0.b (G 0).q1.a (G 0).q1.b, ← sq1c_swap12 false (G 2).q0.a (G 2).q0.b (G 2).q2.a (G 2).q2.b]; exact q3_1c_bound_neg_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q2.a (G 0).q2.b (G 0).q3.a (G 0).q3.b, ← sq1c_swap12 false (G 2).q1.a (G 2).q1.b (G 2).q3.a (G 2).q3.b]; exact q3_1c_bound_neg_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q0.c (G 0).q0.d (G 0).q1.c (G 0).q1.d, ← sq1c_swap12 false (G 2).q0.c (G 2).q0.d (G 2).q2.c (G 2).q2.d]; exact q3_1c_bound_neg_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 0).q2.c (G 0).q2.d (G 0).q3.c (G 0).q3.d, ← sq1c_swap12 false (G 2).q1.c (G 2).q1.d (G 2).q3.c (G 2).q3.d]; exact q3_1c_bound_neg_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.c (G 1).q1.a (G 1).q1.c, ← sq1c_swap12 true (G 2).q0.a (G 2).q0.c (G 2).q1.a (G 2).q1.c]; exact q3_1c_bound_pos_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q2.a (G 1).q2.c (G 1).q3.a (G 1).q3.c, ← sq1c_swap12 true (G 2).q2.a (G 2).q2.c (G 2).q3.a (G 2).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q0.b (G 1).q0.d (G 1).q1.b (G 1).q1.d, ← sq1c_swap12 true (G 2).q0.b (G 2).q0.d (G 2).q1.b (G 2).q1.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q2.b (G 1).q2.d (G 1).q3.b (G 1).q3.d, ← sq1c_swap12 true (G 2).q2.b (G 2).q2.d (G 2).q3.b (G 2).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 1).q0.a (G 1).q0.b (G 1).q1.a (G 1).q1.b, ← sq1c_swap12 false (G 2).q0.a (G 2).q0.b (G 2).q1.a (G 2).q1.b]; exact q3_1c_bound_neg_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 1).q2.a (G 1).q2.b (G 1).q3.a (G 1).q3.b, ← sq1c_swap12 false (G 2).q2.a (G 2).q2.b (G 2).q3.a (G 2).q3.b]; exact q3_1c_bound_neg_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 1).q0.c (G 1).q0.d (G 1).q1.c (G 1).q1.d, ← sq1c_swap12 false (G 2).q0.c (G 2).q0.d (G 2).q1.c (G 2).q1.d]; exact q3_1c_bound_neg_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 false (G 1).q2.c (G 1).q2.d (G 1).q3.c (G 1).q3.d, ← sq1c_swap12 false (G 2).q2.c (G 2).q2.d (G 2).q3.c (G 2).q3.d]; exact q3_1c_bound_neg_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_odd ..
  · simp only [k3_11_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_diff_even ..

private def k3_11_fcP0 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sq1c true g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sq1c true g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sq1c true g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sq1c true g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sq1c false g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sq1c false g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sq1c false g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sq1c false g.q1.c g.q1.d g.q3.c g.q3.d
  | 12 => sq1c true g.q0.a g.q0.c g.q1.a g.q1.c
  | 13 => sq1c true g.q2.a g.q2.c g.q3.a g.q3.c
  | 14 => sq1c true g.q0.b g.q0.d g.q1.b g.q1.d
  | 15 => sq1c true g.q2.b g.q2.d g.q3.b g.q3.d
  | 16 => sq1c false g.q0.a g.q0.b g.q1.a g.q1.b
  | 17 => sq1c false g.q2.a g.q2.b g.q3.a g.q3.b
  | 18 => sq1c false g.q0.c g.q0.d g.q1.c g.q1.d
  | 19 => sq1c false g.q2.c g.q2.d g.q3.c g.q3.d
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
private def k3_11_fcP1 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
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
  | 24 => sq1c true g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sq1c true g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sq1c true g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sq1c true g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sq1c false g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sq1c false g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sq1c false g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sq1c false g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => sq2cDiff2 g.q0.a g.q0.b g.q0.c g.q0.d
  | 33 => sq2cDiff2 g.q2.a g.q2.b g.q2.c g.q2.d
  | 34 => sq2cDiff2 g.q1.a g.q1.b g.q1.c g.q1.d
  | 35 => sq2cDiff2 g.q3.a g.q3.b g.q3.c g.q3.d
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0
private def k3_11_fcP2 (g : Bits16) (F : Fin 40) : ℕ :=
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
  | 12 => sq1c true g.q0.a g.q0.c g.q2.a g.q2.c
  | 13 => sq1c true g.q1.a g.q1.c g.q3.a g.q3.c
  | 14 => sq1c true g.q0.b g.q0.d g.q2.b g.q2.d
  | 15 => sq1c true g.q1.b g.q1.d g.q3.b g.q3.d
  | 16 => sq1c false g.q0.a g.q0.b g.q2.a g.q2.b
  | 17 => sq1c false g.q1.a g.q1.b g.q3.a g.q3.b
  | 18 => sq1c false g.q0.c g.q0.d g.q2.c g.q2.d
  | 19 => sq1c false g.q1.c g.q1.d g.q3.c g.q3.d
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => sq1c true g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sq1c true g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sq1c true g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sq1c true g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sq1c false g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sq1c false g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sq1c false g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sq1c false g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => sq2cDiff2 g.q0.a g.q0.b g.q0.c g.q0.d
  | 37 => sq2cDiff2 g.q2.a g.q2.b g.q2.c g.q2.d
  | 38 => sq2cDiff2 g.q1.a g.q1.b g.q1.c g.q1.d
  | _ => sq2cDiff2 g.q3.a g.q3.b g.q3.c g.q3.d
private lemma k3_11_faceCharge5_split (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) :
    k3_11_faceCharge5 g0 g1 g2 g3 g4 F = k3_11_fcP0 g0 F + k3_11_fcP1 g1 F + k3_11_fcP2 g2 F := by
  fin_cases F <;> simp only [k3_11_faceCharge5, k3_11_fcP0, k3_11_fcP1, k3_11_fcP2, Nat.add_zero, Nat.zero_add]

private lemma k3_11_sum_fcP0 (g : Bits16) :
    (∑ F : Fin 40, k3_11_fcP0 g F) = k3_11_W g := by
  rw [sum_fin40]
  unfold k3_11_fcP0 k3_11_W k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma k3_11_sum_fcP1 (g : Bits16) :
    (∑ F : Fin 40, k3_11_fcP1 g F) = k3_11_W g := by
  rw [sum_fin40]
  unfold k3_11_fcP1 k3_11_W k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma k3_11_sum_fcP2 (g : Bits16) :
    (∑ F : Fin 40, k3_11_fcP2 g F) = k3_11_W g := by
  rw [sum_fin40]
  unfold k3_11_fcP2 k3_11_W k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
lemma k3_11_sum_faceCharge (G : Fin 5 → Bits16) :
    (∑ F : Fin 40, k3_11_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) = k3_11_W (G 0) + k3_11_W (G 1) + k3_11_W (G 2) := by
  simp only [k3_11_faceCharge5_split, Finset.sum_add_distrib, k3_11_sum_fcP0, k3_11_sum_fcP1, k3_11_sum_fcP2]

lemma k3_11_W_sum_le (G : Fin 5 → Bits16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16) :
    k3_11_W (G 0) + k3_11_W (G 1) + k3_11_W (G 2) ≤ 2 * totalSMin G := by
  rw [← k3_11_sum_faceCharge G]; unfold totalSMin; rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun F _ => k3_11_faceCharge_le G hc3 hc4 F)

def k3_11_cands : List (ℕ × Bits16) := [
  (12,⟨xF,xF,x0,x0⟩), (12,⟨xF,x0,xF,x0⟩), (12,⟨x0,xF,x0,xF⟩), (12,⟨x0,x0,xF,xF⟩), (16,⟨xF,x0,x0,x0⟩), (16,⟨x0,xF,x0,x0⟩), (16,⟨x0,x0,xF,x0⟩), (16,⟨xF,xF,xF,x0⟩),
  (16,⟨x0,x0,x0,xF⟩), (16,⟨xF,xF,x0,xF⟩), (16,⟨xF,x0,xF,xF⟩), (16,⟨x0,xF,xF,xF⟩), (20,⟨x1,x0,x0,x0⟩), (20,⟨x2,x0,x0,x0⟩), (20,⟨x4,x0,x0,x0⟩), (20,⟨x8,x0,x0,x0⟩),
  (20,⟨x0,x1,x0,x0⟩), (20,⟨x0,x2,x0,x0⟩), (20,⟨x0,x4,x0,x0⟩), (20,⟨x0,x8,x0,x0⟩), (20,⟨x0,x0,x1,x0⟩), (20,⟨x0,x0,x2,x0⟩), (20,⟨x0,x0,x4,x0⟩), (20,⟨x0,x0,x8,x0⟩),
  (20,⟨x0,x0,x0,x1⟩), (20,⟨x0,x0,x0,x2⟩), (20,⟨x0,x0,x0,x4⟩), (20,⟨xF,xF,xF,x7⟩), (20,⟨x0,x0,x0,x8⟩), (20,⟨xF,xF,xF,xB⟩), (20,⟨xF,xF,xF,xD⟩), (20,⟨xF,xF,xF,xE⟩),
  (20,⟨xF,xF,x7,xF⟩), (20,⟨xF,xF,xB,xF⟩), (20,⟨xF,xF,xD,xF⟩), (20,⟨xF,xF,xE,xF⟩), (20,⟨xF,x7,xF,xF⟩), (20,⟨xF,xB,xF,xF⟩), (20,⟨xF,xD,xF,xF⟩), (20,⟨xF,xE,xF,xF⟩),
  (20,⟨x7,xF,xF,xF⟩), (20,⟨xB,xF,xF,xF⟩), (20,⟨xD,xF,xF,xF⟩), (20,⟨xE,xF,xF,xF⟩), (22,⟨x3,x0,x0,x0⟩), (22,⟨xC,x0,x0,x0⟩), (22,⟨x0,x3,x0,x0⟩), (22,⟨x0,xC,x0,x0⟩),
  (22,⟨x0,x0,x3,x0⟩), (22,⟨x0,x0,xC,x0⟩), (22,⟨x0,x0,x0,x3⟩), (22,⟨xF,xF,xF,x5⟩), (22,⟨xF,xF,xF,xA⟩), (22,⟨x0,x0,x0,xC⟩), (22,⟨xF,xF,x5,xF⟩), (22,⟨xF,xF,xA,xF⟩),
  (22,⟨xF,x5,xF,xF⟩), (22,⟨xF,xA,xF,xF⟩), (22,⟨x5,xF,xF,xF⟩), (22,⟨xA,xF,xF,xF⟩), (26,⟨x5,x0,x0,x0⟩), (26,⟨xA,x0,x0,x0⟩), (26,⟨x0,x5,x0,x0⟩), (26,⟨x0,xA,x0,x0⟩),
  (26,⟨x0,x0,x5,x0⟩), (26,⟨x0,x0,xA,x0⟩), (26,⟨xF,xF,xF,x3⟩), (26,⟨x0,x0,x0,x5⟩), (26,⟨x0,x0,x0,xA⟩), (26,⟨xF,xF,xF,xC⟩), (26,⟨xF,xF,x3,xF⟩), (26,⟨xF,xF,xC,xF⟩),
  (26,⟨xF,x3,xF,xF⟩), (26,⟨xF,xC,xF,xF⟩), (26,⟨x3,xF,xF,xF⟩), (26,⟨xC,xF,xF,xF⟩), (28,⟨x7,x0,x0,x0⟩), (28,⟨xB,x0,x0,x0⟩), (28,⟨xD,x0,x0,x0⟩), (28,⟨xE,x0,x0,x0⟩),
  (28,⟨x0,x7,x0,x0⟩), (28,⟨x0,xB,x0,x0⟩), (28,⟨x0,xD,x0,x0⟩), (28,⟨x0,xE,x0,x0⟩), (28,⟨x0,x0,x7,x0⟩), (28,⟨x0,x0,xB,x0⟩), (28,⟨x0,x0,xD,x0⟩), (28,⟨x0,x0,xE,x0⟩),
  (28,⟨xF,xF,xF,x1⟩), (28,⟨xF,xF,xF,x2⟩), (28,⟨xF,xF,xF,x4⟩), (28,⟨x0,x0,x0,x7⟩), (28,⟨xF,xF,xF,x8⟩), (28,⟨x0,x0,x0,xB⟩), (28,⟨x0,x0,x0,xD⟩), (28,⟨x0,x0,x0,xE⟩),
  (28,⟨xF,xF,x1,xF⟩), (28,⟨xF,xF,x2,xF⟩), (28,⟨xF,xF,x4,xF⟩), (28,⟨xF,xF,x8,xF⟩), (28,⟨xF,x1,xF,xF⟩), (28,⟨xF,x2,xF,xF⟩), (28,⟨xF,x4,xF,xF⟩), (28,⟨xF,x8,xF,xF⟩),
  (28,⟨x1,xF,xF,xF⟩), (28,⟨x2,xF,xF,xF⟩), (28,⟨x4,xF,xF,xF⟩), (28,⟨x8,xF,xF,xF⟩), (29,⟨x1,x1,x0,x0⟩), (29,⟨x2,x2,x0,x0⟩), (29,⟨x4,x4,x0,x0⟩), (29,⟨xF,x7,x0,x0⟩),
  (29,⟨x8,x8,x0,x0⟩), (29,⟨xF,xB,x0,x0⟩), (29,⟨xF,xD,x0,x0⟩), (29,⟨xF,xE,x0,x0⟩), (29,⟨x7,xF,x0,x0⟩), (29,⟨xB,xF,x0,x0⟩), (29,⟨xD,xF,x0,x0⟩), (29,⟨xE,xF,x0,x0⟩),
  (29,⟨x1,x0,x1,x0⟩), (29,⟨xF,xF,x1,x0⟩), (29,⟨x2,x0,x2,x0⟩), (29,⟨xF,xF,x2,x0⟩), (29,⟨x4,x0,x4,x0⟩), (29,⟨xF,xF,x4,x0⟩), (29,⟨xF,x0,x7,x0⟩), (29,⟨x8,x0,x8,x0⟩),
  (29,⟨xF,xF,x8,x0⟩), (29,⟨xF,x0,xB,x0⟩), (29,⟨xF,x0,xD,x0⟩), (29,⟨xF,x0,xE,x0⟩), (29,⟨x7,x0,xF,x0⟩), (29,⟨xB,x0,xF,x0⟩), (29,⟨xD,x0,xF,x0⟩), (29,⟨xE,x0,xF,x0⟩),
  (29,⟨xF,x1,xF,x0⟩), (29,⟨xF,x2,xF,x0⟩), (29,⟨xF,x4,xF,x0⟩), (29,⟨xF,x8,xF,x0⟩), (29,⟨x0,x1,x0,x1⟩), (29,⟨xF,xF,x0,x1⟩), (29,⟨x0,x0,x1,x1⟩), (29,⟨xF,x0,xF,x1⟩),
  (29,⟨x0,x2,x0,x2⟩), (29,⟨xF,xF,x0,x2⟩), (29,⟨x0,x0,x2,x2⟩), (29,⟨xF,x0,xF,x2⟩), (29,⟨x0,x4,x0,x4⟩), (29,⟨xF,xF,x0,x4⟩), (29,⟨x0,x0,x4,x4⟩), (29,⟨xF,x0,xF,x4⟩),
  (29,⟨x0,xF,x0,x7⟩), (29,⟨xF,xF,x7,x7⟩), (29,⟨x0,x0,xF,x7⟩), (29,⟨xF,x7,xF,x7⟩), (29,⟨x0,x8,x0,x8⟩), (29,⟨xF,xF,x0,x8⟩), (29,⟨x0,x0,x8,x8⟩), (29,⟨xF,x0,xF,x8⟩),
  (29,⟨x0,xF,x0,xB⟩), (29,⟨xF,xF,xB,xB⟩), (29,⟨x0,x0,xF,xB⟩), (29,⟨xF,xB,xF,xB⟩), (29,⟨x0,xF,x0,xD⟩), (29,⟨xF,xF,xD,xD⟩), (29,⟨x0,x0,xF,xD⟩), (29,⟨xF,xD,xF,xD⟩),
  (29,⟨x0,xF,x0,xE⟩), (29,⟨xF,xF,xE,xE⟩), (29,⟨x0,x0,xF,xE⟩), (29,⟨xF,xE,xF,xE⟩), (29,⟨x0,x7,x0,xF⟩), (29,⟨x0,xB,x0,xF⟩), (29,⟨x0,xD,x0,xF⟩), (29,⟨x0,xE,x0,xF⟩),
  (29,⟨x1,xF,x0,xF⟩), (29,⟨x2,xF,x0,xF⟩), (29,⟨x4,xF,x0,xF⟩), (29,⟨x8,xF,x0,xF⟩), (29,⟨x0,xF,x1,xF⟩), (29,⟨x0,xF,x2,xF⟩), (29,⟨x0,xF,x4,xF⟩), (29,⟨x0,x0,x7,xF⟩),
  (29,⟨x7,xF,x7,xF⟩), (29,⟨x0,xF,x8,xF⟩), (29,⟨x0,x0,xB,xF⟩), (29,⟨xB,xF,xB,xF⟩), (29,⟨x0,x0,xD,xF⟩), (29,⟨xD,xF,xD,xF⟩), (29,⟨x0,x0,xE,xF⟩), (29,⟨xE,xF,xE,xF⟩),
  (29,⟨x1,x0,xF,xF⟩), (29,⟨x2,x0,xF,xF⟩), (29,⟨x4,x0,xF,xF⟩), (29,⟨x8,x0,xF,xF⟩), (29,⟨x0,x1,xF,xF⟩), (29,⟨x0,x2,xF,xF⟩), (29,⟨x0,x4,xF,xF⟩), (29,⟨x7,x7,xF,xF⟩),
  (29,⟨x0,x8,xF,xF⟩), (29,⟨xB,xB,xF,xF⟩), (29,⟨xD,xD,xF,xF⟩), (29,⟨xE,xE,xF,xF⟩), (30,⟨x3,x3,x0,x0⟩), (30,⟨xF,x3,x0,x0⟩), (30,⟨xF,x5,x0,x0⟩), (30,⟨xF,xA,x0,x0⟩),
  (30,⟨xC,xC,x0,x0⟩), (30,⟨xF,xC,x0,x0⟩), (30,⟨x3,xF,x0,x0⟩), (30,⟨x5,xF,x0,x0⟩), (30,⟨xA,xF,x0,x0⟩), (30,⟨xC,xF,x0,x0⟩), (30,⟨x3,x0,x3,x0⟩), (30,⟨xF,x0,x3,x0⟩),
  (30,⟨xF,xF,x3,x0⟩), (30,⟨xF,x0,x5,x0⟩), (30,⟨xF,xF,x5,x0⟩), (30,⟨xF,x0,xA,x0⟩), (30,⟨xF,xF,xA,x0⟩), (30,⟨xC,x0,xC,x0⟩), (30,⟨xF,x0,xC,x0⟩), (30,⟨xF,xF,xC,x0⟩),
  (30,⟨x3,x0,xF,x0⟩), (30,⟨x5,x0,xF,x0⟩), (30,⟨xA,x0,xF,x0⟩), (30,⟨xC,x0,xF,x0⟩), (30,⟨xF,x3,xF,x0⟩), (30,⟨xF,x5,xF,x0⟩), (30,⟨xF,xA,xF,x0⟩), (30,⟨xF,xC,xF,x0⟩),
  (30,⟨x0,x3,x0,x3⟩), (30,⟨x0,xF,x0,x3⟩), (30,⟨xF,xF,x0,x3⟩), (30,⟨x0,x0,x3,x3⟩), (30,⟨x0,x0,xF,x3⟩), (30,⟨xF,x0,xF,x3⟩), (30,⟨x0,xF,x0,x5⟩), (30,⟨xF,xF,x0,x5⟩),
  (30,⟨xF,xF,x5,x5⟩), (30,⟨x0,x0,xF,x5⟩), (30,⟨xF,x0,xF,x5⟩), (30,⟨xF,x5,xF,x5⟩), (30,⟨x0,xF,x0,xA⟩), (30,⟨xF,xF,x0,xA⟩), (30,⟨xF,xF,xA,xA⟩), (30,⟨x0,x0,xF,xA⟩),
  (30,⟨xF,x0,xF,xA⟩), (30,⟨xF,xA,xF,xA⟩), (30,⟨x0,xC,x0,xC⟩), (30,⟨x0,xF,x0,xC⟩), (30,⟨xF,xF,x0,xC⟩), (30,⟨x0,x0,xC,xC⟩), (30,⟨x0,x0,xF,xC⟩), (30,⟨xF,x0,xF,xC⟩),
  (30,⟨x0,x3,x0,xF⟩), (30,⟨x0,x5,x0,xF⟩), (30,⟨x0,xA,x0,xF⟩), (30,⟨x0,xC,x0,xF⟩), (30,⟨x3,xF,x0,xF⟩), (30,⟨x5,xF,x0,xF⟩), (30,⟨xA,xF,x0,xF⟩), (30,⟨xC,xF,x0,xF⟩),
  (30,⟨x0,x0,x3,xF⟩), (30,⟨x0,xF,x3,xF⟩), (30,⟨x0,x0,x5,xF⟩), (30,⟨x0,xF,x5,xF⟩), (30,⟨x5,xF,x5,xF⟩), (30,⟨x0,x0,xA,xF⟩), (30,⟨x0,xF,xA,xF⟩), (30,⟨xA,xF,xA,xF⟩),
  (30,⟨x0,x0,xC,xF⟩), (30,⟨x0,xF,xC,xF⟩), (30,⟨x3,x0,xF,xF⟩), (30,⟨x5,x0,xF,xF⟩), (30,⟨xA,x0,xF,xF⟩), (30,⟨xC,x0,xF,xF⟩), (30,⟨x0,x3,xF,xF⟩), (30,⟨x0,x5,xF,xF⟩),
  (30,⟨x5,x5,xF,xF⟩), (30,⟨x0,xA,xF,xF⟩), (30,⟨xA,xA,xF,xF⟩), (30,⟨x0,xC,xF,xF⟩), (31,⟨xF,x1,x0,x0⟩), (31,⟨xF,x2,x0,x0⟩), (31,⟨xF,x4,x0,x0⟩), (31,⟨xF,x8,x0,x0⟩),
  (31,⟨x1,xF,x0,x0⟩), (31,⟨x2,xF,x0,x0⟩), (31,⟨x4,xF,x0,x0⟩), (31,⟨x8,xF,x0,x0⟩), (31,⟨xF,x0,x1,x0⟩), (31,⟨xF,x0,x2,x0⟩), (31,⟨xF,x0,x4,x0⟩), (31,⟨xF,xF,x7,x0⟩),
  (31,⟨xF,x0,x8,x0⟩), (31,⟨xF,xF,xB,x0⟩), (31,⟨xF,xF,xD,x0⟩), (31,⟨xF,xF,xE,x0⟩), (31,⟨x1,x0,xF,x0⟩), (31,⟨x2,x0,xF,x0⟩), (31,⟨x4,x0,xF,x0⟩), (31,⟨x8,x0,xF,x0⟩),
  (31,⟨xF,x7,xF,x0⟩), (31,⟨xF,xB,xF,x0⟩), (31,⟨xF,xD,xF,x0⟩), (31,⟨xF,xE,xF,x0⟩), (31,⟨x0,xF,x0,x1⟩), (31,⟨x0,x0,xF,x1⟩), (31,⟨x0,xF,x0,x2⟩), (31,⟨x0,x0,xF,x2⟩),
  (31,⟨x0,xF,x0,x4⟩), (31,⟨x0,x0,xF,x4⟩), (31,⟨xF,xF,x0,x7⟩), (31,⟨xF,x0,xF,x7⟩), (31,⟨x0,xF,x0,x8⟩), (31,⟨x0,x0,xF,x8⟩), (31,⟨xF,xF,x0,xB⟩), (31,⟨xF,x0,xF,xB⟩),
  (31,⟨xF,xF,x0,xD⟩), (31,⟨xF,x0,xF,xD⟩), (31,⟨xF,xF,x0,xE⟩), (31,⟨xF,x0,xF,xE⟩), (31,⟨x0,x1,x0,xF⟩), (31,⟨x0,x2,x0,xF⟩), (31,⟨x0,x4,x0,xF⟩), (31,⟨x0,x8,x0,xF⟩),
  (31,⟨x7,xF,x0,xF⟩), (31,⟨xB,xF,x0,xF⟩), (31,⟨xD,xF,x0,xF⟩), (31,⟨xE,xF,x0,xF⟩), (31,⟨x0,x0,x1,xF⟩), (31,⟨x0,x0,x2,xF⟩), (31,⟨x0,x0,x4,xF⟩), (31,⟨x0,xF,x7,xF⟩),
  (31,⟨x0,x0,x8,xF⟩), (31,⟨x0,xF,xB,xF⟩), (31,⟨x0,xF,xD,xF⟩), (31,⟨x0,xF,xE,xF⟩), (31,⟨x7,x0,xF,xF⟩), (31,⟨xB,x0,xF,xF⟩), (31,⟨xD,x0,xF,xF⟩), (31,⟨xE,x0,xF,xF⟩),
  (31,⟨x0,x7,xF,xF⟩), (31,⟨x0,xB,xF,xF⟩), (31,⟨x0,xD,xF,xF⟩), (31,⟨x0,xE,xF,xF⟩), (34,⟨x3,x1,x0,x0⟩), (34,⟨x3,x2,x0,x0⟩), (34,⟨x1,x3,x0,x0⟩), (34,⟨x2,x3,x0,x0⟩),
  (34,⟨xC,x4,x0,x0⟩), (34,⟨x5,x5,x0,x0⟩), (34,⟨xC,x8,x0,x0⟩), (34,⟨xA,xA,x0,x0⟩), (34,⟨x4,xC,x0,x0⟩), (34,⟨x8,xC,x0,x0⟩), (34,⟨x3,x0,x1,x0⟩), (34,⟨x3,x0,x2,x0⟩),
  (34,⟨x1,x0,x3,x0⟩), (34,⟨x2,x0,x3,x0⟩), (34,⟨xC,x0,x4,x0⟩), (34,⟨x5,x0,x5,x0⟩), (34,⟨xC,x0,x8,x0⟩), (34,⟨xA,x0,xA,x0⟩), (34,⟨x4,x0,xC,x0⟩), (34,⟨x8,x0,xC,x0⟩),
  (34,⟨x0,x3,x0,x1⟩), (34,⟨x0,x0,x3,x1⟩), (34,⟨x0,x3,x0,x2⟩), (34,⟨x0,x0,x3,x2⟩), (34,⟨x0,x1,x0,x3⟩), (34,⟨x0,x2,x0,x3⟩), (34,⟨x0,x0,x1,x3⟩), (34,⟨x0,x0,x2,x3⟩),
  (34,⟨xF,xF,x3,x3⟩), (34,⟨xF,x3,xF,x3⟩), (34,⟨x0,xC,x0,x4⟩), (34,⟨x0,x0,xC,x4⟩), (34,⟨x0,x5,x0,x5⟩), (34,⟨x0,x0,x5,x5⟩), (34,⟨xF,xF,x7,x5⟩), (34,⟨xF,xF,xD,x5⟩),
  (34,⟨xF,x7,xF,x5⟩), (34,⟨xF,xD,xF,x5⟩), (34,⟨xF,xF,x5,x7⟩), (34,⟨xF,x5,xF,x7⟩), (34,⟨x0,xC,x0,x8⟩), (34,⟨x0,x0,xC,x8⟩), (34,⟨x0,xA,x0,xA⟩), (34,⟨x0,x0,xA,xA⟩),
  (34,⟨xF,xF,xB,xA⟩), (34,⟨xF,xF,xE,xA⟩), (34,⟨xF,xB,xF,xA⟩), (34,⟨xF,xE,xF,xA⟩), (34,⟨xF,xF,xA,xB⟩), (34,⟨xF,xA,xF,xB⟩), (34,⟨x0,x4,x0,xC⟩), (34,⟨x0,x8,x0,xC⟩),
  (34,⟨x0,x0,x4,xC⟩), (34,⟨x0,x0,x8,xC⟩), (34,⟨xF,xF,xC,xC⟩), (34,⟨xF,xC,xF,xC⟩), (34,⟨xF,xF,x5,xD⟩), (34,⟨xF,x5,xF,xD⟩), (34,⟨xF,xF,xA,xE⟩), (34,⟨xF,xA,xF,xE⟩),
  (34,⟨x3,xF,x3,xF⟩), (34,⟨x7,xF,x5,xF⟩), (34,⟨xD,xF,x5,xF⟩), (34,⟨x5,xF,x7,xF⟩), (34,⟨xB,xF,xA,xF⟩), (34,⟨xE,xF,xA,xF⟩), (34,⟨xA,xF,xB,xF⟩), (34,⟨xC,xF,xC,xF⟩),
  (34,⟨x5,xF,xD,xF⟩), (34,⟨xA,xF,xE,xF⟩), (34,⟨x3,x3,xF,xF⟩), (34,⟨x7,x5,xF,xF⟩), (34,⟨xD,x5,xF,xF⟩), (34,⟨x5,x7,xF,xF⟩), (34,⟨xB,xA,xF,xF⟩), (34,⟨xE,xA,xF,xF⟩),
  (34,⟨xA,xB,xF,xF⟩), (34,⟨xC,xC,xF,xF⟩), (34,⟨x5,xD,xF,xF⟩), (34,⟨xA,xE,xF,xF⟩), (35,⟨x7,x7,x0,x0⟩), (35,⟨xB,xB,x0,x0⟩), (35,⟨xD,xD,x0,x0⟩), (35,⟨xE,xE,x0,x0⟩),
  (35,⟨x7,x0,x7,x0⟩), (35,⟨xB,x0,xB,x0⟩), (35,⟨xD,x0,xD,x0⟩), (35,⟨xE,x0,xE,x0⟩), (35,⟨xF,xF,x1,x1⟩), (35,⟨xF,x1,xF,x1⟩), (35,⟨xF,xF,x2,x2⟩), (35,⟨xF,x2,xF,x2⟩),
  (35,⟨xF,xF,x4,x4⟩), (35,⟨xF,x4,xF,x4⟩), (35,⟨x0,x7,x0,x7⟩), (35,⟨x0,x0,x7,x7⟩), (35,⟨xF,xF,x8,x8⟩), (35,⟨xF,x8,xF,x8⟩), (35,⟨x0,xB,x0,xB⟩), (35,⟨x0,x0,xB,xB⟩),
  (35,⟨x0,xD,x0,xD⟩), (35,⟨x0,x0,xD,xD⟩), (35,⟨x0,xE,x0,xE⟩), (35,⟨x0,x0,xE,xE⟩), (35,⟨x1,xF,x1,xF⟩), (35,⟨x2,xF,x2,xF⟩), (35,⟨x4,xF,x4,xF⟩), (35,⟨x8,xF,x8,xF⟩),
  (35,⟨x1,x1,xF,xF⟩), (35,⟨x2,x2,xF,xF⟩), (35,⟨x4,x4,xF,xF⟩), (35,⟨x8,x8,xF,xF⟩), (36,⟨x6,x0,x0,x0⟩), (36,⟨x9,x0,x0,x0⟩), (36,⟨x0,x6,x0,x0⟩), (36,⟨x0,x9,x0,x0⟩),
  (36,⟨x0,x0,x6,x0⟩), (36,⟨x0,x0,x9,x0⟩), (36,⟨x0,x0,x0,x6⟩), (36,⟨xF,xF,xF,x6⟩), (36,⟨x0,x0,x0,x9⟩), (36,⟨xF,xF,xF,x9⟩), (36,⟨xF,xF,x6,xF⟩), (36,⟨xF,xF,x9,xF⟩),
  (36,⟨xF,x6,xF,xF⟩), (36,⟨xF,x9,xF,xF⟩), (36,⟨x6,xF,xF,xF⟩), (36,⟨x9,xF,xF,xF⟩)
]

def k3_11_trie : Trie16 := Trie16.ofList k3_11_cands
private lemma k3_11_bb_0 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x0 = true := by decide
private lemma k3_11_bb_1 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x1 = true := by decide
private lemma k3_11_bb_2 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x2 = true := by decide
private lemma k3_11_bb_3 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x3 = true := by decide
private lemma k3_11_bb_4 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x4 = true := by decide
private lemma k3_11_bb_5 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x5 = true := by decide
private lemma k3_11_bb_6 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x6 = true := by decide
private lemma k3_11_bb_7 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x7 = true := by decide
private lemma k3_11_bb_8 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x8 = true := by decide
private lemma k3_11_bb_9 : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie x9 = true := by decide
private lemma k3_11_bb_A : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie xA = true := by decide
private lemma k3_11_bb_B : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie xB = true := by decide
private lemma k3_11_bb_C : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie xC = true := by decide
private lemma k3_11_bb_D : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie xD = true := by decide
private lemma k3_11_bb_E : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie xE = true := by decide
private lemma k3_11_bb_F : bbCheckQ0 k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_trie xF = true := by decide
lemma k3_11_cands_complete (g : Bits16) (hnc : isConst16 g = false) (hle : k3_11_W g ≤ 36) :
    ∃ w, (w, g) ∈ k3_11_cands := by
  apply bbCheckQ0_sound k3_11_ws0 k3_11_ws1 k3_11_ws2 k3_11_ws3 36 k3_11_cands ?_ g hnc hle
  intro q0; rcases q0 with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact k3_11_bb_0
  · exact k3_11_bb_8
  · exact k3_11_bb_4
  · exact k3_11_bb_C
  · exact k3_11_bb_2
  · exact k3_11_bb_A
  · exact k3_11_bb_6
  · exact k3_11_bb_E
  · exact k3_11_bb_1
  · exact k3_11_bb_9
  · exact k3_11_bb_5
  · exact k3_11_bb_D
  · exact k3_11_bb_3
  · exact k3_11_bb_B
  · exact k3_11_bb_7
  · exact k3_11_bb_F
lemma k3_11_cands_sorted : isSortedCand k3_11_cands = true := by decide
lemma k3_11_cands_W_ok : k3_11_cands.all (fun p => p.1 == k3_11_W p.2) = true := by decide
lemma k3_11_cands_mem_W {w : ℕ} {g : Bits16} (h : (w, g) ∈ k3_11_cands) : w = k3_11_W g := by
  have := List.all_eq_true.mp k3_11_cands_W_ok (w, g) h; simpa [beq_iff_eq] using this

def k3_11_reps : List Bits16 := [⟨xF,xF,x0,x0⟩, ⟨xF,x0,xF,x0⟩, ⟨xF,x0,x0,x0⟩, ⟨xF,xF,xF,x0⟩, ⟨x1,x0,x0,x0⟩, ⟨xF,xF,xF,x7⟩]
def k3_11_inRepsZ2 (g : Bits16) : Bool :=
  allQ4 fun f0 f1 f2 f3 =>
    let g1 := if f0 then flipBit0 g else g
    let g2 := if f1 then flipBit1 g1 else g1
    let g3 := if f2 then flipBit2 g2 else g2
    let g4 := if f3 then flipBit3 g3 else g3
    !(k3_11_reps.contains g4)
private lemma k3_11_z2_ok : checkAllSorted 20 (fun p => !(k3_11_inRepsZ2 p.2)) k3_11_cands = true := by decide
lemma k3_11_exists_z2_rep (g : Bits16) (hnc : isConst16 g = false) (hle : k3_11_W g ≤ 20) :
    ∃ f0 f1 f2 f3 : Bool,
      (let g1 := if f0 then flipBit0 g else g;
       let g2 := if f1 then flipBit1 g1 else g1;
       let g3 := if f2 then flipBit2 g2 else g2;
       if f3 then flipBit3 g3 else g3) ∈ k3_11_reps := by
  rcases k3_11_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k3_11_cands_mem_W hmem
  have hchk := checkAllSorted_sound k3_11_cands_sorted k3_11_z2_ok hmem (by dsimp; omega)
  simp only [Bool.not_eq_true'] at hchk
  by_contra hnone
  have hall : k3_11_inRepsZ2 g = true := by
    unfold k3_11_inRepsZ2
    have h4 : ∀ (P : Bool → Bool → Bool → Bool → Bool), (∀ a b c d, P a b c d = true) → allQ4 P = true := by
      intro P h; unfold allQ4 allQ3 allQ2 allQ1; simp only [h, Bool.and_self]
    exact h4 _ (fun f0 f1 f2 f3 => by
      dsimp only
      cases hc : k3_11_reps.contains _
      · rfl
      · exfalso; exact hnone ⟨f0, f1, f2, f3, List.contains_iff_mem.mp hc⟩)
  rw [hall] at hchk; cases hchk

private lemma k3_11_cands_ge_min : k3_11_cands.all (fun p => Nat.ble 12 p.1) = true := by decide
lemma k3_11_min_W (g : Bits16) (hnc : isConst16 g = false) (hle : k3_11_W g ≤ 20) : 12 ≤ k3_11_W g := by
  rcases k3_11_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k3_11_cands_mem_W hmem
  have hge := List.all_eq_true.mp k3_11_cands_ge_min (w, g) hmem
  simp only [Nat.ble_eq] at hge; omega

def k3_11_surp (g0 g1 g2 : Bits16) (F : Fin 40) : ℕ :=
  2 * faceSMin5 g0 g1 g2 constTrue16 constFalse16 F - k3_11_faceCharge5 g0 g1 g2 constTrue16 constFalse16 F

lemma k3_11_surp_f01_eq (g0 g1 g2 : Bits16) :
    (k3F01.map (k3_11_surp g0 g1 constFalse16)).sum = (k3F01.map (k3_11_surp g0 g1 g2)).sum := by
  simp only [k3F01, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k3_11_surp, faceSMin5, k3_11_faceCharge5]

lemma k3_11_lb_le (g0 g1 g2 : Bits16) :
    k3_11_W g0 + k3_11_W g1 + k3_11_W g2 +
      (k3F01.map (k3_11_surp g0 g1 constFalse16)).sum +
      (k3RestFaces.map (k3_11_surp g0 g1 g2)).sum ≤
      2 * totalSMin (mkG5 g0 g1 g2 constTrue16 constFalse16) := by
  set G := mkG5 g0 g1 g2 constTrue16 constFalse16
  have hfc_sum := k3_11_sum_faceCharge G
  have hfc_le : ∀ F : Fin 40, k3_11_faceCharge5 g0 g1 g2 constTrue16 constFalse16 F ≤ 2 * faceSMin5 g0 g1 g2 constTrue16 constFalse16 F := by
    intro F; rw [show faceSMin5 g0 g1 g2 constTrue16 constFalse16 F = faceSMin G F from faceSMin5_eq G F]
    exact k3_11_faceCharge_le G rfl rfl F
  have hlist : ((k3F01 ++ k3RestFaces).map (k3_11_surp g0 g1 g2)).sum ≤ ∑ F : Fin 40, k3_11_surp g0 g1 g2 F :=
    list_sum_le_finset_sum k3AllFaces_nodup
  rw [List.map_append, List.sum_append] at hlist
  rw [k3_11_surp_f01_eq g0 g1 g2]
  have h3 : (∑ F : Fin 40, k3_11_faceCharge5 g0 g1 g2 constTrue16 constFalse16 F) + (∑ F : Fin 40, k3_11_surp g0 g1 g2 F) = 2 * totalSMin G := by
    rw [← Finset.sum_add_distrib]; unfold totalSMin; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro F _
    have hle := hfc_le F; dsimp only [k3_11_surp]; rw [← faceSMin5_eq G F]; dsimp only [G, mkG5]; omega
  dsimp only [G, mkG5] at hfc_sum; omega

def k3_11_checkTriple (g0 g1 g2 : Bits16) (lb0 : ℕ) : Bool :=
  let lb := accSurplusTo 61 (k3_11_surp g0 g1 g2) k3RestFaces lb0
  Nat.ble 61 lb || Nat.ble 61 (lb + 2 * totalE5_5 g0 g1 g2 constTrue16 constFalse16)

lemma k3_11_checkTriple_sound (g0 g1 g2 : Bits16) (lb0 : ℕ)
    (hlb : lb0 ≤ k3_11_W g0 + k3_11_W g1 + k3_11_W g2 + (k3F01.map (k3_11_surp g0 g1 constFalse16)).sum)
    (h : k3_11_checkTriple g0 g1 g2 lb0 = true) :
    31 ≤ totalCoupledDefect (mkG5 g0 g1 g2 constTrue16 constFalse16) := by
  set G := mkG5 g0 g1 g2 constTrue16 constFalse16
  have hacc := accSurplusTo_le 61 (k3_11_surp g0 g1 g2) k3RestFaces lb0
  have hle : k3_11_W g0 + k3_11_W g1 + k3_11_W g2 + (k3F01.map (k3_11_surp g0 g1 constFalse16)).sum + (k3RestFaces.map (k3_11_surp g0 g1 g2)).sum ≤ 2 * totalSMin G := k3_11_lb_le g0 g1 g2
  have he5 : totalE5_5 g0 g1 g2 constTrue16 constFalse16 = totalE5 G := by
    simpa [G, mkG5] using totalE5_5_eq G
  unfold k3_11_checkTriple at h; simp only [Bool.or_eq_true, Nat.ble_eq] at h
  unfold totalCoupledDefect
  rcases h with h1 | h2 <;> omega

set_option maxHeartbeats 1000000 in
private lemma k3_11_rep_0_ok :
    checkAllSorted 24 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_11_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_11_checkTriple ⟨xF,xF,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_11_cands)) k3_11_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_11_rep_1_ok :
    checkAllSorted 24 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_11_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_11_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_11_cands)) k3_11_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_11_rep_2_ok :
    checkAllSorted 22 (fun p1 => !Nat.ble 16 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_11_surp ⟨xF,x0,x0,x0⟩ p1.2 constFalse16) k3F01 (16 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_11_checkTriple ⟨xF,x0,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_11_cands)) k3_11_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_11_rep_3_ok :
    checkAllSorted 22 (fun p1 => !Nat.ble 16 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_11_surp ⟨xF,xF,xF,x0⟩ p1.2 constFalse16) k3F01 (16 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_11_checkTriple ⟨xF,xF,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_11_cands)) k3_11_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_11_rep_4_ok :
    checkAllSorted 20 (fun p1 => !Nat.ble 20 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_11_surp ⟨x1,x0,x0,x0⟩ p1.2 constFalse16) k3F01 (20 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_11_checkTriple ⟨x1,x0,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_11_cands)) k3_11_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_11_rep_5_ok :
    checkAllSorted 20 (fun p1 => !Nat.ble 20 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_11_surp ⟨xF,xF,xF,x7⟩ p1.2 constFalse16) k3F01 (20 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_11_checkTriple ⟨xF,xF,xF,x7⟩ p1.2 p2.2 (lb2 + p2.1)) k3_11_cands)) k3_11_cands = true := by
  decide

theorem case_k3_11_defect_ge_31 (G : Fin 5 → Bits16)
    (h0 : isConst16 (G 0) = false) (h1 : isConst16 (G 1) = false) (h2 : isConst16 (G 2) = false)
    (hc3 : G 3 = constTrue16) (hc4 : G 4 = constFalse16)
    (h01 : k3_11_W (G 0) ≤ k3_11_W (G 1)) (h12 : k3_11_W (G 1) ≤ k3_11_W (G 2)) :
    31 ≤ totalCoupledDefect G := by
  have hsum := k3_11_W_sum_le G hc3 hc4
  by_cases hbig : 61 ≤ k3_11_W (G 0) + k3_11_W (G 1) + k3_11_W (G 2)
  · unfold totalCoupledDefect; omega
  · have hle0 : k3_11_W (G 0) ≤ 20 := by omega
    rcases k3_11_exists_z2_rep (G 0) h0 hle0 with ⟨f0, f1, f2, f3, hrep⟩
    set G' := applyZ2 f0 f1 f2 f3 G
    rw [← totalCoupledDefect_applyZ2 f0 f1 f2 f3 G]
    change 31 ≤ totalCoupledDefect G'
    have hW_inv : ∀ p : Fin 5, k3_11_W (G' p) = k3_11_W (G p) :=
      applyZ2_inv f0 f1 f2 f3 G k3_11_W k3_11_W_flipBit0 k3_11_W_flipBit1 k3_11_W_flipBit2 k3_11_W_flipBit3
    have hnc_inv : ∀ p : Fin 5, isConst16 (G' p) = isConst16 (G p) :=
      applyZ2_inv f0 f1 f2 f3 G isConst16 isConst16_flipBit0 isConst16_flipBit1 isConst16_flipBit2 isConst16_flipBit3
    have hc3' : G' 3 = constTrue16 := applyZ2_constTrue f0 f1 f2 f3 G 3 hc3
    have hc4' : G' 4 = constFalse16 := applyZ2_constFalse f0 f1 f2 f3 G 4 hc4
    have hG'0 : G' 0 ∈ k3_11_reps := by dsimp only [G']; rw [applyZ2_zero]; exact hrep
    have hmin0 : 12 ≤ k3_11_W (G' 0) := by rw [hW_inv 0]; exact k3_11_min_W (G 0) h0 hle0
    have h01' : k3_11_W (G' 0) ≤ k3_11_W (G' 1) := by rw [hW_inv 0, hW_inv 1]; exact h01
    have h12' : k3_11_W (G' 1) ≤ k3_11_W (G' 2) := by rw [hW_inv 1, hW_inv 2]; exact h12
    have hsum' : k3_11_W (G' 0) + k3_11_W (G' 1) + k3_11_W (G' 2) ≤ 60 := by rw [hW_inv 0, hW_inv 1, hW_inv 2]; omega
    have hnc1' : isConst16 (G' 1) = false := by rw [hnc_inv 1]; exact h1
    have hnc2' : isConst16 (G' 2) = false := by rw [hnc_inv 2]; exact h2
    rcases k3_11_cands_complete (G' 1) hnc1' (by omega) with ⟨w1, hmem1⟩
    have hw1 := k3_11_cands_mem_W hmem1
    rcases k3_11_cands_complete (G' 2) hnc2' (by omega) with ⟨w2, hmem2⟩
    have hw2 := k3_11_cands_mem_W hmem2
    rw [← mkG5_eta G', hc3', hc4']
    simp only [k3_11_reps, List.mem_cons, List.not_mem_nil, or_false] at hG'0
    rcases hG'0 with hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_11_W ⟨xF,xF,x0,x0⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_11_cands_sorted k3_11_rep_0_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_11_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1)
        have hlb2_le : lb2 ≤ k3_11_W ⟨xF,xF,x0,x0⟩ + k3_11_W (G' 1) + (k3F01.map (k3_11_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_11_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_11_lb_le ⟨xF,xF,x0,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_11_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_11_checkTriple_sound ⟨xF,xF,x0,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_11_W ⟨xF,x0,xF,x0⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_11_cands_sorted k3_11_rep_1_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_11_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1)
        have hlb2_le : lb2 ≤ k3_11_W ⟨xF,x0,xF,x0⟩ + k3_11_W (G' 1) + (k3F01.map (k3_11_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_11_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_11_lb_le ⟨xF,x0,xF,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_11_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_11_checkTriple_sound ⟨xF,x0,xF,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_11_W ⟨xF,x0,x0,x0⟩ = 16 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_11_cands_sorted k3_11_rep_2_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 16 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_11_surp ⟨xF,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (16 + w1)
        have hlb2_le : lb2 ≤ k3_11_W ⟨xF,x0,x0,x0⟩ + k3_11_W (G' 1) + (k3F01.map (k3_11_surp ⟨xF,x0,x0,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_11_surp ⟨xF,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (16 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_11_lb_le ⟨xF,x0,x0,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_11_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_11_checkTriple_sound ⟨xF,x0,x0,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_11_W ⟨xF,xF,xF,x0⟩ = 16 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_11_cands_sorted k3_11_rep_3_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 16 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_11_surp ⟨xF,xF,xF,x0⟩ (G' 1) constFalse16) k3F01 (16 + w1)
        have hlb2_le : lb2 ≤ k3_11_W ⟨xF,xF,xF,x0⟩ + k3_11_W (G' 1) + (k3F01.map (k3_11_surp ⟨xF,xF,xF,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_11_surp ⟨xF,xF,xF,x0⟩ (G' 1) constFalse16) k3F01 (16 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_11_lb_le ⟨xF,xF,xF,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_11_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_11_checkTriple_sound ⟨xF,xF,xF,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_11_W ⟨x1,x0,x0,x0⟩ = 20 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_11_cands_sorted k3_11_rep_4_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 20 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_11_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (20 + w1)
        have hlb2_le : lb2 ≤ k3_11_W ⟨x1,x0,x0,x0⟩ + k3_11_W (G' 1) + (k3F01.map (k3_11_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_11_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (20 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_11_lb_le ⟨x1,x0,x0,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_11_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_11_checkTriple_sound ⟨x1,x0,x0,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_11_W ⟨xF,xF,xF,x7⟩ = 20 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_11_cands_sorted k3_11_rep_5_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 20 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_11_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16) k3F01 (20 + w1)
        have hlb2_le : lb2 ≤ k3_11_W ⟨xF,xF,xF,x7⟩ + k3_11_W (G' 1) + (k3F01.map (k3_11_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_11_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16) k3F01 (20 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_11_lb_le ⟨xF,xF,xF,x7⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_11_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_11_checkTriple_sound ⟨xF,xF,xF,x7⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3

/-! ### Subcase `k3_20` -/

def k3_20_ws0 (q0 : N4) : ℕ :=
  sq2cSame2 true q0.a q0.b q0.c q0.d
def k3_20_ws1 (q0 q1 : N4) : ℕ :=
  sq1c true q0.a q0.c q1.a q1.c + sq1c true q0.b q0.d q1.b q1.d + sq1c true q0.a q0.b q1.a q1.b + sq1c true q0.c q0.d q1.c q1.d + sq2cSame2 true q1.a q1.b q1.c q1.d
def k3_20_ws2 (q0 q2 : N4) : ℕ :=
  sq1c true q0.a q0.c q2.a q2.c + sq1c true q0.b q0.d q2.b q2.d + sq1c true q0.a q0.b q2.a q2.b + sq1c true q0.c q0.d q2.c q2.d + sq2cSame2 true q2.a q2.b q2.c q2.d
def k3_20_ws3 (q0 q1 q2 q3 : N4) : ℕ :=
  sqUniv2 q0.a q1.a q2.a q3.a + sqUniv2 q0.c q1.c q2.c q3.c + sqUniv2 q0.b q1.b q2.b q3.b + sqUniv2 q0.d q1.d q2.d q3.d + sq1c true q1.a q1.c q3.a q3.c + sq1c true q1.b q1.d q3.b q3.d + sq1c true q1.a q1.b q3.a q3.b + sq1c true q1.c q1.d q3.c q3.d + sq1c true q2.a q2.c q3.a q3.c + sq1c true q2.b q2.d q3.b q3.d + sq1c true q2.a q2.b q3.a q3.b + sq1c true q2.c q2.d q3.c q3.d + sq2cSame2 true q3.a q3.b q3.c q3.d
def k3_20_W (g : Bits16) : ℕ :=
  k3_20_ws0 g.q0 + k3_20_ws1 g.q0 g.q1 + k3_20_ws2 g.q0 g.q2 + k3_20_ws3 g.q0 g.q1 g.q2 g.q3

lemma k3_20_W_flipBit0 (g : Bits16) : k3_20_W (flipBit0 g) = k3_20_W g := by
  unfold k3_20_W k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 flipBit0
  rw [sqUniv2_flipV g.q0.a g.q1.a g.q2.a g.q3.a, sqUniv2_flipV g.q0.c g.q1.c g.q2.c g.q3.c, sqUniv2_flipV g.q0.b g.q1.b g.q2.b g.q3.b, sqUniv2_flipV g.q0.d g.q1.d g.q2.d g.q3.d, sq1c_flipV true g.q0.a g.q0.c g.q2.a g.q2.c, sq1c_flipV true g.q1.a g.q1.c g.q3.a g.q3.c, sq1c_flipV true g.q0.b g.q0.d g.q2.b g.q2.d, sq1c_flipV true g.q1.b g.q1.d g.q3.b g.q3.d, sq1c_flipV true g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipV true g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipV true g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipV true g.q1.c g.q1.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cSame2 = _f_sq2cSame2, sqUniv2 = _f_sqUniv2
  ring
lemma k3_20_W_flipBit1 (g : Bits16) : k3_20_W (flipBit1 g) = k3_20_W g := by
  unfold k3_20_W k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 flipBit1
  rw [sqUniv2_flipH g.q0.a g.q1.a g.q2.a g.q3.a, sqUniv2_flipH g.q0.c g.q1.c g.q2.c g.q3.c, sqUniv2_flipH g.q0.b g.q1.b g.q2.b g.q3.b, sqUniv2_flipH g.q0.d g.q1.d g.q2.d g.q3.d, sq1c_flipV true g.q0.a g.q0.c g.q1.a g.q1.c, sq1c_flipV true g.q2.a g.q2.c g.q3.a g.q3.c, sq1c_flipV true g.q0.b g.q0.d g.q1.b g.q1.d, sq1c_flipV true g.q2.b g.q2.d g.q3.b g.q3.d, sq1c_flipV true g.q0.a g.q0.b g.q1.a g.q1.b, sq1c_flipV true g.q2.a g.q2.b g.q3.a g.q3.b, sq1c_flipV true g.q0.c g.q0.d g.q1.c g.q1.d, sq1c_flipV true g.q2.c g.q2.d g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cSame2 = _f_sq2cSame2, sqUniv2 = _f_sqUniv2
  ring
lemma k3_20_W_flipBit2 (g : Bits16) : k3_20_W (flipBit2 g) = k3_20_W g := by
  unfold k3_20_W k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 flipBit2
  rw [sq1c_flipH true g.q0.a g.q0.c g.q2.a g.q2.c, sq1c_flipH true g.q1.a g.q1.c g.q3.a g.q3.c, sq1c_flipH true g.q0.b g.q0.d g.q2.b g.q2.d, sq1c_flipH true g.q1.b g.q1.d g.q3.b g.q3.d, sq1c_flipH true g.q0.a g.q0.c g.q1.a g.q1.c, sq1c_flipH true g.q2.a g.q2.c g.q3.a g.q3.c, sq1c_flipH true g.q0.b g.q0.d g.q1.b g.q1.d, sq1c_flipH true g.q2.b g.q2.d g.q3.b g.q3.d, sq2cSame2_flipV true g.q0.a g.q0.b g.q0.c g.q0.d, sq2cSame2_flipV true g.q2.a g.q2.b g.q2.c g.q2.d, sq2cSame2_flipV true g.q1.a g.q1.b g.q1.c g.q1.d, sq2cSame2_flipV true g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cSame2 = _f_sq2cSame2, sqUniv2 = _f_sqUniv2
  ring
lemma k3_20_W_flipBit3 (g : Bits16) : k3_20_W (flipBit3 g) = k3_20_W g := by
  unfold k3_20_W k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 flipBit3
  rw [sq1c_flipH true g.q0.a g.q0.b g.q2.a g.q2.b, sq1c_flipH true g.q1.a g.q1.b g.q3.a g.q3.b, sq1c_flipH true g.q0.c g.q0.d g.q2.c g.q2.d, sq1c_flipH true g.q1.c g.q1.d g.q3.c g.q3.d, sq1c_flipH true g.q0.a g.q0.b g.q1.a g.q1.b, sq1c_flipH true g.q2.a g.q2.b g.q3.a g.q3.b, sq1c_flipH true g.q0.c g.q0.d g.q1.c g.q1.d, sq1c_flipH true g.q2.c g.q2.d g.q3.c g.q3.d, sq2cSame2_flipH true g.q0.a g.q0.b g.q0.c g.q0.d, sq2cSame2_flipH true g.q2.a g.q2.b g.q2.c g.q2.d, sq2cSame2_flipH true g.q1.a g.q1.b g.q1.c g.q1.d, sq2cSame2_flipH true g.q3.a g.q3.b g.q3.c g.q3.d]
  generalize sq1c = _f_sq1c, sq2cSame2 = _f_sq2cSame2, sqUniv2 = _f_sqUniv2
  ring

def k3_20_faceCharge5 (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g0.q0.a g0.q1.a g0.q2.a g0.q3.a + sqUniv2 g1.q0.a g1.q1.a g1.q2.a g1.q3.a + sqUniv2 g2.q0.a g2.q1.a g2.q2.a g2.q3.a
  | 1 => sqUniv2 g0.q0.c g0.q1.c g0.q2.c g0.q3.c + sqUniv2 g1.q0.c g1.q1.c g1.q2.c g1.q3.c + sqUniv2 g2.q0.c g2.q1.c g2.q2.c g2.q3.c
  | 2 => sqUniv2 g0.q0.b g0.q1.b g0.q2.b g0.q3.b + sqUniv2 g1.q0.b g1.q1.b g1.q2.b g1.q3.b + sqUniv2 g2.q0.b g2.q1.b g2.q2.b g2.q3.b
  | 3 => sqUniv2 g0.q0.d g0.q1.d g0.q2.d g0.q3.d + sqUniv2 g1.q0.d g1.q1.d g1.q2.d g1.q3.d + sqUniv2 g2.q0.d g2.q1.d g2.q2.d g2.q3.d
  | 4 => sq1c true g0.q0.a g0.q0.c g0.q2.a g0.q2.c + sq1c true g1.q0.a g1.q0.c g1.q2.a g1.q2.c
  | 5 => sq1c true g0.q1.a g0.q1.c g0.q3.a g0.q3.c + sq1c true g1.q1.a g1.q1.c g1.q3.a g1.q3.c
  | 6 => sq1c true g0.q0.b g0.q0.d g0.q2.b g0.q2.d + sq1c true g1.q0.b g1.q0.d g1.q2.b g1.q2.d
  | 7 => sq1c true g0.q1.b g0.q1.d g0.q3.b g0.q3.d + sq1c true g1.q1.b g1.q1.d g1.q3.b g1.q3.d
  | 8 => sq1c true g0.q0.a g0.q0.b g0.q2.a g0.q2.b + sq1c true g1.q0.a g1.q0.b g1.q2.a g1.q2.b
  | 9 => sq1c true g0.q1.a g0.q1.b g0.q3.a g0.q3.b + sq1c true g1.q1.a g1.q1.b g1.q3.a g1.q3.b
  | 10 => sq1c true g0.q0.c g0.q0.d g0.q2.c g0.q2.d + sq1c true g1.q0.c g1.q0.d g1.q2.c g1.q2.d
  | 11 => sq1c true g0.q1.c g0.q1.d g0.q3.c g0.q3.d + sq1c true g1.q1.c g1.q1.d g1.q3.c g1.q3.d
  | 12 => sq1c true g0.q0.a g0.q0.c g0.q1.a g0.q1.c + sq1c true g2.q0.a g2.q0.c g2.q2.a g2.q2.c
  | 13 => sq1c true g0.q2.a g0.q2.c g0.q3.a g0.q3.c + sq1c true g2.q1.a g2.q1.c g2.q3.a g2.q3.c
  | 14 => sq1c true g0.q0.b g0.q0.d g0.q1.b g0.q1.d + sq1c true g2.q0.b g2.q0.d g2.q2.b g2.q2.d
  | 15 => sq1c true g0.q2.b g0.q2.d g0.q3.b g0.q3.d + sq1c true g2.q1.b g2.q1.d g2.q3.b g2.q3.d
  | 16 => sq1c true g0.q0.a g0.q0.b g0.q1.a g0.q1.b + sq1c true g2.q0.a g2.q0.b g2.q2.a g2.q2.b
  | 17 => sq1c true g0.q2.a g0.q2.b g0.q3.a g0.q3.b + sq1c true g2.q1.a g2.q1.b g2.q3.a g2.q3.b
  | 18 => sq1c true g0.q0.c g0.q0.d g0.q1.c g0.q1.d + sq1c true g2.q0.c g2.q0.d g2.q2.c g2.q2.d
  | 19 => sq1c true g0.q2.c g0.q2.d g0.q3.c g0.q3.d + sq1c true g2.q1.c g2.q1.d g2.q3.c g2.q3.d
  | 20 => sq2cSame2 true g0.q0.a g0.q0.b g0.q0.c g0.q0.d
  | 21 => sq2cSame2 true g0.q2.a g0.q2.b g0.q2.c g0.q2.d
  | 22 => sq2cSame2 true g0.q1.a g0.q1.b g0.q1.c g0.q1.d
  | 23 => sq2cSame2 true g0.q3.a g0.q3.b g0.q3.c g0.q3.d
  | 24 => sq1c true g1.q0.a g1.q0.c g1.q1.a g1.q1.c + sq1c true g2.q0.a g2.q0.c g2.q1.a g2.q1.c
  | 25 => sq1c true g1.q2.a g1.q2.c g1.q3.a g1.q3.c + sq1c true g2.q2.a g2.q2.c g2.q3.a g2.q3.c
  | 26 => sq1c true g1.q0.b g1.q0.d g1.q1.b g1.q1.d + sq1c true g2.q0.b g2.q0.d g2.q1.b g2.q1.d
  | 27 => sq1c true g1.q2.b g1.q2.d g1.q3.b g1.q3.d + sq1c true g2.q2.b g2.q2.d g2.q3.b g2.q3.d
  | 28 => sq1c true g1.q0.a g1.q0.b g1.q1.a g1.q1.b + sq1c true g2.q0.a g2.q0.b g2.q1.a g2.q1.b
  | 29 => sq1c true g1.q2.a g1.q2.b g1.q3.a g1.q3.b + sq1c true g2.q2.a g2.q2.b g2.q3.a g2.q3.b
  | 30 => sq1c true g1.q0.c g1.q0.d g1.q1.c g1.q1.d + sq1c true g2.q0.c g2.q0.d g2.q1.c g2.q1.d
  | 31 => sq1c true g1.q2.c g1.q2.d g1.q3.c g1.q3.d + sq1c true g2.q2.c g2.q2.d g2.q3.c g2.q3.d
  | 32 => sq2cSame2 true g1.q0.a g1.q0.b g1.q0.c g1.q0.d
  | 33 => sq2cSame2 true g1.q2.a g1.q2.b g1.q2.c g1.q2.d
  | 34 => sq2cSame2 true g1.q1.a g1.q1.b g1.q1.c g1.q1.d
  | 35 => sq2cSame2 true g1.q3.a g1.q3.b g1.q3.c g1.q3.d
  | 36 => sq2cSame2 true g2.q0.a g2.q0.b g2.q0.c g2.q0.d
  | 37 => sq2cSame2 true g2.q2.a g2.q2.b g2.q2.c g2.q2.d
  | 38 => sq2cSame2 true g2.q1.a g2.q1.b g2.q1.c g2.q1.d
  | _ => sq2cSame2 true g2.q3.a g2.q3.b g2.q3.c g2.q3.d

lemma k3_20_faceCharge_le (G : Fin 5 → Bits16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constTrue16) (F : Fin 40) :
    k3_20_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F ≤ 2 * faceSMin G F := by
  fin_cases F
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, Bits16.toRaw, N4.xorPar]; exact q3_0c_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.c (G 0).q2.a (G 0).q2.c, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.c (G 1).q2.a (G 1).q2.c]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.a (G 0).q1.c (G 0).q3.a (G 0).q3.c, ← sq1c_swap12 true (G 1).q1.a (G 1).q1.c (G 1).q3.a (G 1).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.b (G 0).q0.d (G 0).q2.b (G 0).q2.d, ← sq1c_swap12 true (G 1).q0.b (G 1).q0.d (G 1).q2.b (G 1).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.b (G 0).q1.d (G 0).q3.b (G 0).q3.d, ← sq1c_swap12 true (G 1).q1.b (G 1).q1.d (G 1).q3.b (G 1).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.b (G 0).q2.a (G 0).q2.b, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.b (G 1).q2.a (G 1).q2.b]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.a (G 0).q1.b (G 0).q3.a (G 0).q3.b, ← sq1c_swap12 true (G 1).q1.a (G 1).q1.b (G 1).q3.a (G 1).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.c (G 0).q0.d (G 0).q2.c (G 0).q2.d, ← sq1c_swap12 true (G 1).q0.c (G 1).q0.d (G 1).q2.c (G 1).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q1.c (G 0).q1.d (G 0).q3.c (G 0).q3.d, ← sq1c_swap12 true (G 1).q1.c (G 1).q1.d (G 1).q3.c (G 1).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.c (G 0).q1.a (G 0).q1.c, ← sq1c_swap12 true (G 2).q0.a (G 2).q0.c (G 2).q2.a (G 2).q2.c]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q2.a (G 0).q2.c (G 0).q3.a (G 0).q3.c, ← sq1c_swap12 true (G 2).q1.a (G 2).q1.c (G 2).q3.a (G 2).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.b (G 0).q0.d (G 0).q1.b (G 0).q1.d, ← sq1c_swap12 true (G 2).q0.b (G 2).q0.d (G 2).q2.b (G 2).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q2.b (G 0).q2.d (G 0).q3.b (G 0).q3.d, ← sq1c_swap12 true (G 2).q1.b (G 2).q1.d (G 2).q3.b (G 2).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.a (G 0).q0.b (G 0).q1.a (G 0).q1.b, ← sq1c_swap12 true (G 2).q0.a (G 2).q0.b (G 2).q2.a (G 2).q2.b]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q2.a (G 0).q2.b (G 0).q3.a (G 0).q3.b, ← sq1c_swap12 true (G 2).q1.a (G 2).q1.b (G 2).q3.a (G 2).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q0.c (G 0).q0.d (G 0).q1.c (G 0).q1.d, ← sq1c_swap12 true (G 2).q0.c (G 2).q0.d (G 2).q2.c (G 2).q2.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 0).q2.c (G 0).q2.d (G 0).q3.c (G 0).q3.d, ← sq1c_swap12 true (G 2).q1.c (G 2).q1.d (G 2).q3.c (G 2).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.c (G 1).q1.a (G 1).q1.c, ← sq1c_swap12 true (G 2).q0.a (G 2).q0.c (G 2).q1.a (G 2).q1.c]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q2.a (G 1).q2.c (G 1).q3.a (G 1).q3.c, ← sq1c_swap12 true (G 2).q2.a (G 2).q2.c (G 2).q3.a (G 2).q3.c]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q0.b (G 1).q0.d (G 1).q1.b (G 1).q1.d, ← sq1c_swap12 true (G 2).q0.b (G 2).q0.d (G 2).q1.b (G 2).q1.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q2.b (G 1).q2.d (G 1).q3.b (G 1).q3.d, ← sq1c_swap12 true (G 2).q2.b (G 2).q2.d (G 2).q3.b (G 2).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q0.a (G 1).q0.b (G 1).q1.a (G 1).q1.b, ← sq1c_swap12 true (G 2).q0.a (G 2).q0.b (G 2).q1.a (G 2).q1.b]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q2.a (G 1).q2.b (G 1).q3.a (G 1).q3.b, ← sq1c_swap12 true (G 2).q2.a (G 2).q2.b (G 2).q3.a (G 2).q3.b]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q0.c (G 1).q0.d (G 1).q1.c (G 1).q1.d, ← sq1c_swap12 true (G 2).q0.c (G 2).q0.d (G 2).q1.c (G 2).q1.d]; exact q3_1c_bound_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap12_sMin, ← q3_swap01_sMin, ← sq1c_swap12 true (G 1).q2.c (G 1).q2.d (G 1).q3.c (G 1).q3.d, ← sq1c_swap12 true (G 2).q2.c (G 2).q2.d (G 2).q3.c (G 2).q3.d]; exact q3_1c_bound_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_odd ..
  · simp only [k3_20_faceCharge5, faceSMin, faceRawBits, hc3, hc4, constTrue16, constFalse16, Bits16.toRaw, N4.xorPar, x0, xF, Bool.not_true, Bool.not_false]; rw [← q3_swap01_sMin, ← q3_swap12_sMin]; exact q3_2c_pos_even ..

private def k3_20_fcP0 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
  | 4 => sq1c true g.q0.a g.q0.c g.q2.a g.q2.c
  | 5 => sq1c true g.q1.a g.q1.c g.q3.a g.q3.c
  | 6 => sq1c true g.q0.b g.q0.d g.q2.b g.q2.d
  | 7 => sq1c true g.q1.b g.q1.d g.q3.b g.q3.d
  | 8 => sq1c true g.q0.a g.q0.b g.q2.a g.q2.b
  | 9 => sq1c true g.q1.a g.q1.b g.q3.a g.q3.b
  | 10 => sq1c true g.q0.c g.q0.d g.q2.c g.q2.d
  | 11 => sq1c true g.q1.c g.q1.d g.q3.c g.q3.d
  | 12 => sq1c true g.q0.a g.q0.c g.q1.a g.q1.c
  | 13 => sq1c true g.q2.a g.q2.c g.q3.a g.q3.c
  | 14 => sq1c true g.q0.b g.q0.d g.q1.b g.q1.d
  | 15 => sq1c true g.q2.b g.q2.d g.q3.b g.q3.d
  | 16 => sq1c true g.q0.a g.q0.b g.q1.a g.q1.b
  | 17 => sq1c true g.q2.a g.q2.b g.q3.a g.q3.b
  | 18 => sq1c true g.q0.c g.q0.d g.q1.c g.q1.d
  | 19 => sq1c true g.q2.c g.q2.d g.q3.c g.q3.d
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
private def k3_20_fcP1 (g : Bits16) (F : Fin 40) : ℕ :=
  match F.val with
  | 0 => sqUniv2 g.q0.a g.q1.a g.q2.a g.q3.a
  | 1 => sqUniv2 g.q0.c g.q1.c g.q2.c g.q3.c
  | 2 => sqUniv2 g.q0.b g.q1.b g.q2.b g.q3.b
  | 3 => sqUniv2 g.q0.d g.q1.d g.q2.d g.q3.d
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
  | 24 => sq1c true g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sq1c true g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sq1c true g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sq1c true g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sq1c true g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sq1c true g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sq1c true g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sq1c true g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => sq2cSame2 true g.q0.a g.q0.b g.q0.c g.q0.d
  | 33 => sq2cSame2 true g.q2.a g.q2.b g.q2.c g.q2.d
  | 34 => sq2cSame2 true g.q1.a g.q1.b g.q1.c g.q1.d
  | 35 => sq2cSame2 true g.q3.a g.q3.b g.q3.c g.q3.d
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | _ => 0
private def k3_20_fcP2 (g : Bits16) (F : Fin 40) : ℕ :=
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
  | 12 => sq1c true g.q0.a g.q0.c g.q2.a g.q2.c
  | 13 => sq1c true g.q1.a g.q1.c g.q3.a g.q3.c
  | 14 => sq1c true g.q0.b g.q0.d g.q2.b g.q2.d
  | 15 => sq1c true g.q1.b g.q1.d g.q3.b g.q3.d
  | 16 => sq1c true g.q0.a g.q0.b g.q2.a g.q2.b
  | 17 => sq1c true g.q1.a g.q1.b g.q3.a g.q3.b
  | 18 => sq1c true g.q0.c g.q0.d g.q2.c g.q2.d
  | 19 => sq1c true g.q1.c g.q1.d g.q3.c g.q3.d
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => sq1c true g.q0.a g.q0.c g.q1.a g.q1.c
  | 25 => sq1c true g.q2.a g.q2.c g.q3.a g.q3.c
  | 26 => sq1c true g.q0.b g.q0.d g.q1.b g.q1.d
  | 27 => sq1c true g.q2.b g.q2.d g.q3.b g.q3.d
  | 28 => sq1c true g.q0.a g.q0.b g.q1.a g.q1.b
  | 29 => sq1c true g.q2.a g.q2.b g.q3.a g.q3.b
  | 30 => sq1c true g.q0.c g.q0.d g.q1.c g.q1.d
  | 31 => sq1c true g.q2.c g.q2.d g.q3.c g.q3.d
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => sq2cSame2 true g.q0.a g.q0.b g.q0.c g.q0.d
  | 37 => sq2cSame2 true g.q2.a g.q2.b g.q2.c g.q2.d
  | 38 => sq2cSame2 true g.q1.a g.q1.b g.q1.c g.q1.d
  | _ => sq2cSame2 true g.q3.a g.q3.b g.q3.c g.q3.d
private lemma k3_20_faceCharge5_split (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) :
    k3_20_faceCharge5 g0 g1 g2 g3 g4 F = k3_20_fcP0 g0 F + k3_20_fcP1 g1 F + k3_20_fcP2 g2 F := by
  fin_cases F <;> simp only [k3_20_faceCharge5, k3_20_fcP0, k3_20_fcP1, k3_20_fcP2, Nat.add_zero, Nat.zero_add]

private lemma k3_20_sum_fcP0 (g : Bits16) :
    (∑ F : Fin 40, k3_20_fcP0 g F) = k3_20_W g := by
  rw [sum_fin40]
  unfold k3_20_fcP0 k3_20_W k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma k3_20_sum_fcP1 (g : Bits16) :
    (∑ F : Fin 40, k3_20_fcP1 g F) = k3_20_W g := by
  rw [sum_fin40]
  unfold k3_20_fcP1 k3_20_W k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
private lemma k3_20_sum_fcP2 (g : Bits16) :
    (∑ F : Fin 40, k3_20_fcP2 g F) = k3_20_W g := by
  rw [sum_fin40]
  unfold k3_20_fcP2 k3_20_W k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3
  dsimp only
  simp only [Nat.add_zero, Nat.zero_add]
  ac_rfl
lemma k3_20_sum_faceCharge (G : Fin 5 → Bits16) :
    (∑ F : Fin 40, k3_20_faceCharge5 (G 0) (G 1) (G 2) (G 3) (G 4) F) = k3_20_W (G 0) + k3_20_W (G 1) + k3_20_W (G 2) := by
  simp only [k3_20_faceCharge5_split, Finset.sum_add_distrib, k3_20_sum_fcP0, k3_20_sum_fcP1, k3_20_sum_fcP2]

lemma k3_20_W_sum_le (G : Fin 5 → Bits16) (hc3 : G 3 = constTrue16) (hc4 : G 4 = constTrue16) :
    k3_20_W (G 0) + k3_20_W (G 1) + k3_20_W (G 2) ≤ 2 * totalSMin G := by
  rw [← k3_20_sum_faceCharge G]; unfold totalSMin; rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun F _ => k3_20_faceCharge_le G hc3 hc4 F)

def k3_20_cands : List (ℕ × Bits16) := [
  (12,⟨x1,x0,x0,x0⟩), (12,⟨x2,x0,x0,x0⟩), (12,⟨x4,x0,x0,x0⟩), (12,⟨x8,x0,x0,x0⟩), (12,⟨x0,x1,x0,x0⟩), (12,⟨x0,x2,x0,x0⟩), (12,⟨x0,x4,x0,x0⟩), (12,⟨x0,x8,x0,x0⟩),
  (12,⟨xF,xF,x0,x0⟩), (12,⟨x0,x0,x1,x0⟩), (12,⟨x0,x0,x2,x0⟩), (12,⟨x0,x0,x4,x0⟩), (12,⟨x0,x0,x8,x0⟩), (12,⟨xF,x0,xF,x0⟩), (12,⟨x0,x0,x0,x1⟩), (12,⟨x0,x0,x0,x2⟩),
  (12,⟨x0,x0,x0,x4⟩), (12,⟨x0,x0,x0,x8⟩), (12,⟨x0,xF,x0,xF⟩), (12,⟨x0,x0,xF,xF⟩), (15,⟨x1,x1,x0,x0⟩), (15,⟨x2,x2,x0,x0⟩), (15,⟨x4,x4,x0,x0⟩), (15,⟨x8,x8,x0,x0⟩),
  (15,⟨x1,x0,x1,x0⟩), (15,⟨x2,x0,x2,x0⟩), (15,⟨x4,x0,x4,x0⟩), (15,⟨x8,x0,x8,x0⟩), (15,⟨x0,x1,x0,x1⟩), (15,⟨x0,x0,x1,x1⟩), (15,⟨x0,x2,x0,x2⟩), (15,⟨x0,x0,x2,x2⟩),
  (15,⟨x0,x4,x0,x4⟩), (15,⟨x0,x0,x4,x4⟩), (15,⟨x0,x8,x0,x8⟩), (15,⟨x0,x0,x8,x8⟩), (16,⟨xF,x0,x0,x0⟩), (16,⟨x0,xF,x0,x0⟩), (16,⟨x0,x0,xF,x0⟩), (16,⟨xF,xF,xF,x0⟩),
  (16,⟨x1,x1,x1,x1⟩), (16,⟨x2,x2,x2,x2⟩), (16,⟨x4,x4,x4,x4⟩), (16,⟨x8,x8,x8,x8⟩), (16,⟨x0,x0,x0,xF⟩), (16,⟨xF,xF,x0,xF⟩), (16,⟨xF,x0,xF,xF⟩), (16,⟨x0,xF,xF,xF⟩),
  (18,⟨x3,x0,x0,x0⟩), (18,⟨x5,x0,x0,x0⟩), (18,⟨xA,x0,x0,x0⟩), (18,⟨xC,x0,x0,x0⟩), (18,⟨x0,x3,x0,x0⟩), (18,⟨x0,x5,x0,x0⟩), (18,⟨x0,xA,x0,x0⟩), (18,⟨x0,xC,x0,x0⟩),
  (18,⟨x0,x0,x3,x0⟩), (18,⟨x0,x0,x5,x0⟩), (18,⟨x0,x0,xA,x0⟩), (18,⟨x0,x0,xC,x0⟩), (18,⟨x0,x0,x0,x3⟩), (18,⟨x0,x0,x0,x5⟩), (18,⟨x0,x0,x0,xA⟩), (18,⟨x0,x0,x0,xC⟩),
  (20,⟨x1,x1,x1,x0⟩), (20,⟨x2,x2,x2,x0⟩), (20,⟨x4,x4,x4,x0⟩), (20,⟨x8,x8,x8,x0⟩), (20,⟨x1,x1,x0,x1⟩), (20,⟨x1,x0,x1,x1⟩), (20,⟨x0,x1,x1,x1⟩), (20,⟨x2,x2,x0,x2⟩),
  (20,⟨x2,x0,x2,x2⟩), (20,⟨x0,x2,x2,x2⟩), (20,⟨x4,x4,x0,x4⟩), (20,⟨x4,x0,x4,x4⟩), (20,⟨x0,x4,x4,x4⟩), (20,⟨xF,xF,xF,x7⟩), (20,⟨x8,x8,x0,x8⟩), (20,⟨x8,x0,x8,x8⟩),
  (20,⟨x0,x8,x8,x8⟩), (20,⟨xF,xF,xF,xB⟩), (20,⟨xF,xF,xF,xD⟩), (20,⟨xF,xF,xF,xE⟩), (20,⟨xF,xF,x7,xF⟩), (20,⟨xF,xF,xB,xF⟩), (20,⟨xF,xF,xD,xF⟩), (20,⟨xF,xF,xE,xF⟩),
  (20,⟨xF,x7,xF,xF⟩), (20,⟨xF,xB,xF,xF⟩), (20,⟨xF,xD,xF,xF⟩), (20,⟨xF,xE,xF,xF⟩), (20,⟨x7,xF,xF,xF⟩), (20,⟨xB,xF,xF,xF⟩), (20,⟨xD,xF,xF,xF⟩), (20,⟨xE,xF,xF,xF⟩),
  (22,⟨x3,x3,x0,x0⟩), (22,⟨x5,x5,x0,x0⟩), (22,⟨xA,xA,x0,x0⟩), (22,⟨xC,xC,x0,x0⟩), (22,⟨x3,x0,x3,x0⟩), (22,⟨x5,x0,x5,x0⟩), (22,⟨xA,x0,xA,x0⟩), (22,⟨xC,x0,xC,x0⟩),
  (22,⟨x0,x3,x0,x3⟩), (22,⟨x0,x0,x3,x3⟩), (22,⟨xF,xF,xF,x3⟩), (22,⟨x0,x5,x0,x5⟩), (22,⟨x0,x0,x5,x5⟩), (22,⟨xF,xF,xF,x5⟩), (22,⟨x0,xA,x0,xA⟩), (22,⟨x0,x0,xA,xA⟩),
  (22,⟨xF,xF,xF,xA⟩), (22,⟨x0,xC,x0,xC⟩), (22,⟨x0,x0,xC,xC⟩), (22,⟨xF,xF,xF,xC⟩), (22,⟨xF,xF,x3,xF⟩), (22,⟨xF,xF,x5,xF⟩), (22,⟨xF,xF,xA,xF⟩), (22,⟨xF,xF,xC,xF⟩),
  (22,⟨xF,x3,xF,xF⟩), (22,⟨xF,x5,xF,xF⟩), (22,⟨xF,xA,xF,xF⟩), (22,⟨xF,xC,xF,xF⟩), (22,⟨x3,xF,xF,xF⟩), (22,⟨x5,xF,xF,xF⟩), (22,⟨xA,xF,xF,xF⟩), (22,⟨xC,xF,xF,xF⟩),
  (23,⟨xF,xF,x1,x0⟩), (23,⟨xF,xF,x2,x0⟩), (23,⟨xF,xF,x4,x0⟩), (23,⟨xF,xF,x8,x0⟩), (23,⟨xF,x1,xF,x0⟩), (23,⟨xF,x2,xF,x0⟩), (23,⟨xF,x4,xF,x0⟩), (23,⟨xF,x8,xF,x0⟩),
  (23,⟨xF,xF,x0,x1⟩), (23,⟨xF,x0,xF,x1⟩), (23,⟨xF,xF,x0,x2⟩), (23,⟨xF,x0,xF,x2⟩), (23,⟨xF,xF,x0,x4⟩), (23,⟨xF,x0,xF,x4⟩), (23,⟨xF,xF,x0,x8⟩), (23,⟨xF,x0,xF,x8⟩),
  (23,⟨x1,xF,x0,xF⟩), (23,⟨x2,xF,x0,xF⟩), (23,⟨x4,xF,x0,xF⟩), (23,⟨x8,xF,x0,xF⟩), (23,⟨x0,xF,x1,xF⟩), (23,⟨x0,xF,x2,xF⟩), (23,⟨x0,xF,x4,xF⟩), (23,⟨x0,xF,x8,xF⟩),
  (23,⟨x1,x0,xF,xF⟩), (23,⟨x2,x0,xF,xF⟩), (23,⟨x4,x0,xF,xF⟩), (23,⟨x8,x0,xF,xF⟩), (23,⟨x0,x1,xF,xF⟩), (23,⟨x0,x2,xF,xF⟩), (23,⟨x0,x4,xF,xF⟩), (23,⟨x0,x8,xF,xF⟩),
  (24,⟨x7,x0,x0,x0⟩), (24,⟨xB,x0,x0,x0⟩), (24,⟨xD,x0,x0,x0⟩), (24,⟨xE,x0,x0,x0⟩), (24,⟨x3,x1,x0,x0⟩), (24,⟨x5,x1,x0,x0⟩), (24,⟨x8,x1,x0,x0⟩), (24,⟨x3,x2,x0,x0⟩),
  (24,⟨x4,x2,x0,x0⟩), (24,⟨xA,x2,x0,x0⟩), (24,⟨x1,x3,x0,x0⟩), (24,⟨x2,x3,x0,x0⟩), (24,⟨x2,x4,x0,x0⟩), (24,⟨x5,x4,x0,x0⟩), (24,⟨xC,x4,x0,x0⟩), (24,⟨x1,x5,x0,x0⟩),
  (24,⟨x4,x5,x0,x0⟩), (24,⟨x0,x7,x0,x0⟩), (24,⟨x1,x8,x0,x0⟩), (24,⟨xA,x8,x0,x0⟩), (24,⟨xC,x8,x0,x0⟩), (24,⟨x2,xA,x0,x0⟩), (24,⟨x8,xA,x0,x0⟩), (24,⟨x0,xB,x0,x0⟩),
  (24,⟨x4,xC,x0,x0⟩), (24,⟨x8,xC,x0,x0⟩), (24,⟨x0,xD,x0,x0⟩), (24,⟨x0,xE,x0,x0⟩), (24,⟨x3,x0,x1,x0⟩), (24,⟨x5,x0,x1,x0⟩), (24,⟨x8,x0,x1,x0⟩), (24,⟨x0,x2,x1,x0⟩),
  (24,⟨x0,x4,x1,x0⟩), (24,⟨x0,x8,x1,x0⟩), (24,⟨x3,x0,x2,x0⟩), (24,⟨x4,x0,x2,x0⟩), (24,⟨xA,x0,x2,x0⟩), (24,⟨x0,x1,x2,x0⟩), (24,⟨x0,x4,x2,x0⟩), (24,⟨x0,x8,x2,x0⟩),
  (24,⟨x1,x0,x3,x0⟩), (24,⟨x2,x0,x3,x0⟩), (24,⟨x2,x0,x4,x0⟩), (24,⟨x5,x0,x4,x0⟩), (24,⟨xC,x0,x4,x0⟩), (24,⟨x0,x1,x4,x0⟩), (24,⟨x0,x2,x4,x0⟩), (24,⟨x0,x8,x4,x0⟩),
  (24,⟨x1,x0,x5,x0⟩), (24,⟨x4,x0,x5,x0⟩), (24,⟨x0,x0,x7,x0⟩), (24,⟨x1,x0,x8,x0⟩), (24,⟨xA,x0,x8,x0⟩), (24,⟨xC,x0,x8,x0⟩), (24,⟨x0,x1,x8,x0⟩), (24,⟨x0,x2,x8,x0⟩),
  (24,⟨x0,x4,x8,x0⟩), (24,⟨x2,x0,xA,x0⟩), (24,⟨x8,x0,xA,x0⟩), (24,⟨x0,x0,xB,x0⟩), (24,⟨x4,x0,xC,x0⟩), (24,⟨x8,x0,xC,x0⟩), (24,⟨x0,x0,xD,x0⟩), (24,⟨x0,x0,xE,x0⟩),
  (24,⟨x2,x0,x0,x1⟩), (24,⟨x4,x0,x0,x1⟩), (24,⟨x8,x0,x0,x1⟩), (24,⟨x0,x3,x0,x1⟩), (24,⟨x0,x5,x0,x1⟩), (24,⟨x0,x8,x0,x1⟩), (24,⟨x0,x0,x3,x1⟩), (24,⟨x0,x0,x5,x1⟩),
  (24,⟨x0,x0,x8,x1⟩), (24,⟨xF,xF,xF,x1⟩), (24,⟨x1,x0,x0,x2⟩), (24,⟨x4,x0,x0,x2⟩), (24,⟨x8,x0,x0,x2⟩), (24,⟨x0,x3,x0,x2⟩), (24,⟨x0,x4,x0,x2⟩), (24,⟨x0,xA,x0,x2⟩),
  (24,⟨x0,x0,x3,x2⟩), (24,⟨x0,x0,x4,x2⟩), (24,⟨x0,x0,xA,x2⟩), (24,⟨xF,xF,xF,x2⟩), (24,⟨x0,x1,x0,x3⟩), (24,⟨x0,x2,x0,x3⟩), (24,⟨x0,x0,x1,x3⟩), (24,⟨x0,x0,x2,x3⟩),
  (24,⟨x3,x3,x3,x3⟩), (24,⟨x1,x0,x0,x4⟩), (24,⟨x2,x0,x0,x4⟩), (24,⟨x8,x0,x0,x4⟩), (24,⟨x0,x2,x0,x4⟩), (24,⟨x0,x5,x0,x4⟩), (24,⟨x0,xC,x0,x4⟩), (24,⟨x0,x0,x2,x4⟩),
  (24,⟨x0,x0,x5,x4⟩), (24,⟨x0,x0,xC,x4⟩), (24,⟨xF,xF,xF,x4⟩), (24,⟨x0,x1,x0,x5⟩), (24,⟨x0,x4,x0,x5⟩), (24,⟨x0,x0,x1,x5⟩), (24,⟨x0,x0,x4,x5⟩), (24,⟨x5,x5,x5,x5⟩),
  (24,⟨x0,x0,x0,x7⟩), (24,⟨x1,x0,x0,x8⟩), (24,⟨x2,x0,x0,x8⟩), (24,⟨x4,x0,x0,x8⟩), (24,⟨x0,x1,x0,x8⟩), (24,⟨x0,xA,x0,x8⟩), (24,⟨x0,xC,x0,x8⟩), (24,⟨x0,x0,x1,x8⟩),
  (24,⟨x0,x0,xA,x8⟩), (24,⟨x0,x0,xC,x8⟩), (24,⟨xF,xF,xF,x8⟩), (24,⟨x0,x2,x0,xA⟩), (24,⟨x0,x8,x0,xA⟩), (24,⟨x0,x0,x2,xA⟩), (24,⟨x0,x0,x8,xA⟩), (24,⟨xA,xA,xA,xA⟩),
  (24,⟨x0,x0,x0,xB⟩), (24,⟨x0,x4,x0,xC⟩), (24,⟨x0,x8,x0,xC⟩), (24,⟨x0,x0,x4,xC⟩), (24,⟨x0,x0,x8,xC⟩), (24,⟨xC,xC,xC,xC⟩), (24,⟨x0,x0,x0,xD⟩), (24,⟨x0,x0,x0,xE⟩),
  (24,⟨xF,xF,x1,xF⟩), (24,⟨xF,xF,x2,xF⟩), (24,⟨xF,xF,x4,xF⟩), (24,⟨xF,xF,x8,xF⟩), (24,⟨xF,x1,xF,xF⟩), (24,⟨xF,x2,xF,xF⟩), (24,⟨xF,x4,xF,xF⟩), (24,⟨xF,x8,xF,xF⟩),
  (24,⟨x1,xF,xF,xF⟩), (24,⟨x2,xF,xF,xF⟩), (24,⟨x4,xF,xF,xF⟩), (24,⟨x8,xF,xF,xF⟩), (25,⟨xF,x1,x0,x0⟩), (25,⟨xF,x2,x0,x0⟩), (25,⟨xF,x4,x0,x0⟩), (25,⟨xF,x8,x0,x0⟩),
  (25,⟨x1,xF,x0,x0⟩), (25,⟨x2,xF,x0,x0⟩), (25,⟨x4,xF,x0,x0⟩), (25,⟨x8,xF,x0,x0⟩), (25,⟨xF,x0,x1,x0⟩), (25,⟨xF,x0,x2,x0⟩), (25,⟨xF,x0,x4,x0⟩), (25,⟨xF,x0,x8,x0⟩),
  (25,⟨x1,x0,xF,x0⟩), (25,⟨x2,x0,xF,x0⟩), (25,⟨x4,x0,xF,x0⟩), (25,⟨x8,x0,xF,x0⟩), (25,⟨x0,xF,x0,x1⟩), (25,⟨xF,xF,x1,x1⟩), (25,⟨x0,x0,xF,x1⟩), (25,⟨xF,x1,xF,x1⟩),
  (25,⟨x0,xF,x0,x2⟩), (25,⟨xF,xF,x2,x2⟩), (25,⟨x0,x0,xF,x2⟩), (25,⟨xF,x2,xF,x2⟩), (25,⟨x0,xF,x0,x4⟩), (25,⟨xF,xF,x4,x4⟩), (25,⟨x0,x0,xF,x4⟩), (25,⟨xF,x4,xF,x4⟩),
  (25,⟨x0,xF,x0,x8⟩), (25,⟨xF,xF,x8,x8⟩), (25,⟨x0,x0,xF,x8⟩), (25,⟨xF,x8,xF,x8⟩), (25,⟨x0,x1,x0,xF⟩), (25,⟨x0,x2,x0,xF⟩), (25,⟨x0,x4,x0,xF⟩), (25,⟨x0,x8,x0,xF⟩),
  (25,⟨x0,x0,x1,xF⟩), (25,⟨x1,xF,x1,xF⟩), (25,⟨x0,x0,x2,xF⟩), (25,⟨x2,xF,x2,xF⟩), (25,⟨x0,x0,x4,xF⟩), (25,⟨x4,xF,x4,xF⟩), (25,⟨x0,x0,x8,xF⟩), (25,⟨x8,xF,x8,xF⟩),
  (25,⟨x1,x1,xF,xF⟩), (25,⟨x2,x2,xF,xF⟩), (25,⟨x4,x4,xF,xF⟩), (25,⟨x8,x8,xF,xF⟩), (26,⟨xF,x3,x0,x0⟩), (26,⟨xF,x5,x0,x0⟩), (26,⟨xF,xA,x0,x0⟩), (26,⟨xF,xC,x0,x0⟩),
  (26,⟨x3,xF,x0,x0⟩), (26,⟨x5,xF,x0,x0⟩), (26,⟨xA,xF,x0,x0⟩), (26,⟨xC,xF,x0,x0⟩), (26,⟨x0,x1,x1,x0⟩), (26,⟨x0,x2,x2,x0⟩), (26,⟨xF,x0,x3,x0⟩), (26,⟨xF,xF,x3,x0⟩),
  (26,⟨x0,x4,x4,x0⟩), (26,⟨xF,x0,x5,x0⟩), (26,⟨xF,xF,x5,x0⟩), (26,⟨x0,x8,x8,x0⟩), (26,⟨xF,x0,xA,x0⟩), (26,⟨xF,xF,xA,x0⟩), (26,⟨xF,x0,xC,x0⟩), (26,⟨xF,xF,xC,x0⟩),
  (26,⟨x3,x0,xF,x0⟩), (26,⟨x5,x0,xF,x0⟩), (26,⟨xA,x0,xF,x0⟩), (26,⟨xC,x0,xF,x0⟩), (26,⟨xF,x3,xF,x0⟩), (26,⟨xF,x5,xF,x0⟩), (26,⟨xF,xA,xF,x0⟩), (26,⟨xF,xC,xF,x0⟩),
  (26,⟨x1,x0,x0,x1⟩), (26,⟨x2,x0,x0,x2⟩), (26,⟨x0,xF,x0,x3⟩), (26,⟨xF,xF,x0,x3⟩), (26,⟨xF,xF,x3,x3⟩), (26,⟨x0,x0,xF,x3⟩), (26,⟨xF,x0,xF,x3⟩), (26,⟨xF,x3,xF,x3⟩),
  (26,⟨x4,x0,x0,x4⟩), (26,⟨x0,xF,x0,x5⟩), (26,⟨xF,xF,x0,x5⟩), (26,⟨xF,xF,x5,x5⟩), (26,⟨x0,x0,xF,x5⟩), (26,⟨xF,x0,xF,x5⟩), (26,⟨xF,x5,xF,x5⟩), (26,⟨x8,x0,x0,x8⟩),
  (26,⟨x0,xF,x0,xA⟩), (26,⟨xF,xF,x0,xA⟩), (26,⟨xF,xF,xA,xA⟩), (26,⟨x0,x0,xF,xA⟩), (26,⟨xF,x0,xF,xA⟩), (26,⟨xF,xA,xF,xA⟩), (26,⟨x0,xF,x0,xC⟩), (26,⟨xF,xF,x0,xC⟩),
  (26,⟨xF,xF,xC,xC⟩), (26,⟨x0,x0,xF,xC⟩), (26,⟨xF,x0,xF,xC⟩), (26,⟨xF,xC,xF,xC⟩), (26,⟨x0,x3,x0,xF⟩), (26,⟨x0,x5,x0,xF⟩), (26,⟨x0,xA,x0,xF⟩), (26,⟨x0,xC,x0,xF⟩),
  (26,⟨x3,xF,x0,xF⟩), (26,⟨x5,xF,x0,xF⟩), (26,⟨xA,xF,x0,xF⟩), (26,⟨xC,xF,x0,xF⟩), (26,⟨x0,x0,x3,xF⟩), (26,⟨x0,xF,x3,xF⟩), (26,⟨x3,xF,x3,xF⟩), (26,⟨x0,x0,x5,xF⟩),
  (26,⟨x0,xF,x5,xF⟩), (26,⟨x5,xF,x5,xF⟩), (26,⟨x0,x0,xA,xF⟩), (26,⟨x0,xF,xA,xF⟩), (26,⟨xA,xF,xA,xF⟩), (26,⟨x0,x0,xC,xF⟩), (26,⟨x0,xF,xC,xF⟩), (26,⟨xC,xF,xC,xF⟩),
  (26,⟨x3,x0,xF,xF⟩), (26,⟨x5,x0,xF,xF⟩), (26,⟨xA,x0,xF,xF⟩), (26,⟨xC,x0,xF,xF⟩), (26,⟨x0,x3,xF,xF⟩), (26,⟨x3,x3,xF,xF⟩), (26,⟨x0,x5,xF,xF⟩), (26,⟨x5,x5,xF,xF⟩),
  (26,⟨x0,xA,xF,xF⟩), (26,⟨xA,xA,xF,xF⟩), (26,⟨x0,xC,xF,xF⟩), (26,⟨xC,xC,xF,xF⟩), (27,⟨xF,x7,x0,x0⟩), (27,⟨xF,xB,x0,x0⟩), (27,⟨xF,xD,x0,x0⟩), (27,⟨xF,xE,x0,x0⟩),
  (27,⟨x7,xF,x0,x0⟩), (27,⟨xB,xF,x0,x0⟩), (27,⟨xD,xF,x0,x0⟩), (27,⟨xE,xF,x0,x0⟩), (27,⟨x1,x8,x1,x0⟩), (27,⟨x8,x8,x1,x0⟩), (27,⟨x2,x4,x2,x0⟩), (27,⟨x4,x4,x2,x0⟩),
  (27,⟨x2,x2,x4,x0⟩), (27,⟨x4,x2,x4,x0⟩), (27,⟨xF,x0,x7,x0⟩), (27,⟨x1,x1,x8,x0⟩), (27,⟨x8,x1,x8,x0⟩), (27,⟨xF,x0,xB,x0⟩), (27,⟨xF,x0,xD,x0⟩), (27,⟨xF,x0,xE,x0⟩),
  (27,⟨x7,x0,xF,x0⟩), (27,⟨xB,x0,xF,x0⟩), (27,⟨xD,x0,xF,x0⟩), (27,⟨xE,x0,xF,x0⟩), (27,⟨x8,x1,x0,x1⟩), (27,⟨x8,x8,x0,x1⟩), (27,⟨x8,x0,x1,x1⟩), (27,⟨x0,x8,x1,x1⟩),
  (27,⟨x8,x0,x8,x1⟩), (27,⟨x0,x1,x8,x1⟩), (27,⟨x4,x2,x0,x2⟩), (27,⟨x4,x4,x0,x2⟩), (27,⟨x4,x0,x2,x2⟩), (27,⟨x0,x4,x2,x2⟩), (27,⟨x4,x0,x4,x2⟩), (27,⟨x0,x2,x4,x2⟩),
  (27,⟨x2,x2,x0,x4⟩), (27,⟨x2,x4,x0,x4⟩), (27,⟨x2,x0,x2,x4⟩), (27,⟨x0,x4,x2,x4⟩), (27,⟨x2,x0,x4,x4⟩), (27,⟨x0,x2,x4,x4⟩), (27,⟨x0,xF,x0,x7⟩), (27,⟨xF,xF,x7,x7⟩),
  (27,⟨x0,x0,xF,x7⟩), (27,⟨xF,x7,xF,x7⟩), (27,⟨x1,x1,x0,x8⟩), (27,⟨x1,x8,x0,x8⟩), (27,⟨x1,x0,x1,x8⟩), (27,⟨x0,x8,x1,x8⟩), (27,⟨x1,x0,x8,x8⟩), (27,⟨x0,x1,x8,x8⟩),
  (27,⟨x0,xF,x0,xB⟩), (27,⟨xF,xF,xB,xB⟩), (27,⟨x0,x0,xF,xB⟩), (27,⟨xF,xB,xF,xB⟩), (27,⟨x0,xF,x0,xD⟩), (27,⟨xF,xF,xD,xD⟩), (27,⟨x0,x0,xF,xD⟩), (27,⟨xF,xD,xF,xD⟩),
  (27,⟨x0,xF,x0,xE⟩), (27,⟨xF,xF,xE,xE⟩), (27,⟨x0,x0,xF,xE⟩), (27,⟨xF,xE,xF,xE⟩), (27,⟨x0,x7,x0,xF⟩), (27,⟨x0,xB,x0,xF⟩), (27,⟨x0,xD,x0,xF⟩), (27,⟨x0,xE,x0,xF⟩),
  (27,⟨x0,x0,x7,xF⟩), (27,⟨x7,xF,x7,xF⟩), (27,⟨x0,x0,xB,xF⟩), (27,⟨xB,xF,xB,xF⟩), (27,⟨x0,x0,xD,xF⟩), (27,⟨xD,xF,xD,xF⟩), (27,⟨x0,x0,xE,xF⟩), (27,⟨xE,xF,xE,xF⟩),
  (27,⟨x7,x7,xF,xF⟩), (27,⟨xB,xB,xF,xF⟩), (27,⟨xD,xD,xF,xF⟩), (27,⟨xE,xE,xF,xF⟩), (28,⟨x3,x1,x1,x1⟩), (28,⟨x5,x1,x1,x1⟩), (28,⟨x1,x3,x1,x1⟩), (28,⟨x1,x5,x1,x1⟩),
  (28,⟨x1,x1,x3,x1⟩), (28,⟨x1,x1,x5,x1⟩), (28,⟨x3,x2,x2,x2⟩), (28,⟨xA,x2,x2,x2⟩), (28,⟨x2,x3,x2,x2⟩), (28,⟨x2,xA,x2,x2⟩), (28,⟨x2,x2,x3,x2⟩), (28,⟨x2,x2,xA,x2⟩),
  (28,⟨x1,x1,x1,x3⟩), (28,⟨x2,x2,x2,x3⟩), (28,⟨x5,x4,x4,x4⟩), (28,⟨xC,x4,x4,x4⟩), (28,⟨x4,x5,x4,x4⟩), (28,⟨x4,xC,x4,x4⟩), (28,⟨x4,x4,x5,x4⟩), (28,⟨x4,x4,xC,x4⟩),
  (28,⟨x1,x1,x1,x5⟩), (28,⟨x4,x4,x4,x5⟩), (28,⟨xA,x8,x8,x8⟩), (28,⟨xC,x8,x8,x8⟩), (28,⟨x8,xA,x8,x8⟩), (28,⟨x8,xC,x8,x8⟩), (28,⟨x8,x8,xA,x8⟩), (28,⟨x8,x8,xC,x8⟩),
  (28,⟨x2,x2,x2,xA⟩), (28,⟨x8,x8,x8,xA⟩), (28,⟨x4,x4,x4,xC⟩), (28,⟨x8,x8,x8,xC⟩), (29,⟨x2,x1,x0,x0⟩), (29,⟨x4,x1,x0,x0⟩), (29,⟨x1,x2,x0,x0⟩), (29,⟨x8,x2,x0,x0⟩),
  (29,⟨x1,x4,x0,x0⟩), (29,⟨x8,x4,x0,x0⟩), (29,⟨x7,x7,x0,x0⟩), (29,⟨x2,x8,x0,x0⟩), (29,⟨x4,x8,x0,x0⟩), (29,⟨xB,xB,x0,x0⟩), (29,⟨xD,xD,x0,x0⟩), (29,⟨xE,xE,x0,x0⟩),
  (29,⟨x2,x0,x1,x0⟩), (29,⟨x4,x0,x1,x0⟩), (29,⟨x1,x3,x1,x0⟩), (29,⟨x1,x5,x1,x0⟩), (29,⟨x1,x0,x2,x0⟩), (29,⟨x8,x0,x2,x0⟩), (29,⟨x2,x3,x2,x0⟩), (29,⟨x2,xA,x2,x0⟩),
  (29,⟨x1,x1,x3,x0⟩), (29,⟨x2,x2,x3,x0⟩), (29,⟨x1,x0,x4,x0⟩), (29,⟨x8,x0,x4,x0⟩), (29,⟨x4,x5,x4,x0⟩), (29,⟨x4,xC,x4,x0⟩), (29,⟨x1,x1,x5,x0⟩), (29,⟨x4,x4,x5,x0⟩),
  (29,⟨x7,x0,x7,x0⟩), (29,⟨xF,xF,x7,x0⟩), (29,⟨x2,x0,x8,x0⟩), (29,⟨x4,x0,x8,x0⟩), (29,⟨x8,xA,x8,x0⟩), (29,⟨x8,xC,x8,x0⟩), (29,⟨x2,x2,xA,x0⟩), (29,⟨x8,x8,xA,x0⟩),
  (29,⟨xB,x0,xB,x0⟩), (29,⟨xF,xF,xB,x0⟩), (29,⟨x4,x4,xC,x0⟩), (29,⟨x8,x8,xC,x0⟩), (29,⟨xD,x0,xD,x0⟩), (29,⟨xF,xF,xD,x0⟩), (29,⟨xE,x0,xE,x0⟩), (29,⟨xF,xF,xE,x0⟩),
  (29,⟨xF,x7,xF,x0⟩), (29,⟨xF,xB,xF,x0⟩), (29,⟨xF,xD,xF,x0⟩), (29,⟨xF,xE,xF,x0⟩), (29,⟨x3,x1,x0,x1⟩), (29,⟨x5,x1,x0,x1⟩), (29,⟨x0,x2,x0,x1⟩), (29,⟨x0,x4,x0,x1⟩),
  (29,⟨x3,x0,x1,x1⟩), (29,⟨x5,x0,x1,x1⟩), (29,⟨x0,x3,x1,x1⟩), (29,⟨x3,x3,x1,x1⟩), (29,⟨x0,x5,x1,x1⟩), (29,⟨x5,x5,x1,x1⟩), (29,⟨x0,x0,x2,x1⟩), (29,⟨x0,x1,x3,x1⟩),
  (29,⟨x3,x1,x3,x1⟩), (29,⟨x0,x0,x4,x1⟩), (29,⟨x0,x1,x5,x1⟩), (29,⟨x5,x1,x5,x1⟩), (29,⟨x0,x1,x0,x2⟩), (29,⟨x3,x2,x0,x2⟩), (29,⟨xA,x2,x0,x2⟩), (29,⟨x0,x8,x0,x2⟩),
  (29,⟨x0,x0,x1,x2⟩), (29,⟨x3,x0,x2,x2⟩), (29,⟨xA,x0,x2,x2⟩), (29,⟨x0,x3,x2,x2⟩), (29,⟨x3,x3,x2,x2⟩), (29,⟨x0,xA,x2,x2⟩), (29,⟨xA,xA,x2,x2⟩), (29,⟨x0,x2,x3,x2⟩),
  (29,⟨x3,x2,x3,x2⟩), (29,⟨x0,x0,x8,x2⟩), (29,⟨x0,x2,xA,x2⟩), (29,⟨xA,x2,xA,x2⟩), (29,⟨x1,x1,x0,x3⟩), (29,⟨x2,x2,x0,x3⟩), (29,⟨x1,x0,x1,x3⟩), (29,⟨x1,x3,x1,x3⟩),
  (29,⟨x2,x0,x2,x3⟩), (29,⟨x2,x3,x2,x3⟩), (29,⟨x1,x1,x3,x3⟩), (29,⟨x2,x2,x3,x3⟩), (29,⟨x0,x1,x0,x4⟩), (29,⟨x5,x4,x0,x4⟩), (29,⟨xC,x4,x0,x4⟩), (29,⟨x0,x8,x0,x4⟩),
  (29,⟨x0,x0,x1,x4⟩), (29,⟨x5,x0,x4,x4⟩), (29,⟨xC,x0,x4,x4⟩), (29,⟨x0,x5,x4,x4⟩), (29,⟨x5,x5,x4,x4⟩), (29,⟨x0,xC,x4,x4⟩), (29,⟨xC,xC,x4,x4⟩), (29,⟨x0,x4,x5,x4⟩),
  (29,⟨x5,x4,x5,x4⟩), (29,⟨x0,x0,x8,x4⟩), (29,⟨x0,x4,xC,x4⟩), (29,⟨xC,x4,xC,x4⟩), (29,⟨x1,x1,x0,x5⟩), (29,⟨x4,x4,x0,x5⟩), (29,⟨x1,x0,x1,x5⟩), (29,⟨x1,x5,x1,x5⟩),
  (29,⟨x4,x0,x4,x5⟩), (29,⟨x4,x5,x4,x5⟩), (29,⟨x1,x1,x5,x5⟩), (29,⟨x4,x4,x5,x5⟩), (29,⟨x0,x7,x0,x7⟩), (29,⟨xF,xF,x0,x7⟩), (29,⟨x0,x0,x7,x7⟩), (29,⟨xF,x0,xF,x7⟩),
  (29,⟨x0,x2,x0,x8⟩), (29,⟨x0,x4,x0,x8⟩), (29,⟨xA,x8,x0,x8⟩), (29,⟨xC,x8,x0,x8⟩), (29,⟨x0,x0,x2,x8⟩), (29,⟨x0,x0,x4,x8⟩), (29,⟨xA,x0,x8,x8⟩), (29,⟨xC,x0,x8,x8⟩),
  (29,⟨x0,xA,x8,x8⟩), (29,⟨xA,xA,x8,x8⟩), (29,⟨x0,xC,x8,x8⟩), (29,⟨xC,xC,x8,x8⟩), (29,⟨x0,x8,xA,x8⟩), (29,⟨xA,x8,xA,x8⟩), (29,⟨x0,x8,xC,x8⟩), (29,⟨xC,x8,xC,x8⟩),
  (29,⟨x2,x2,x0,xA⟩), (29,⟨x8,x8,x0,xA⟩), (29,⟨x2,x0,x2,xA⟩), (29,⟨x2,xA,x2,xA⟩), (29,⟨x8,x0,x8,xA⟩), (29,⟨x8,xA,x8,xA⟩), (29,⟨x2,x2,xA,xA⟩), (29,⟨x8,x8,xA,xA⟩),
  (29,⟨x0,xB,x0,xB⟩), (29,⟨xF,xF,x0,xB⟩), (29,⟨x0,x0,xB,xB⟩), (29,⟨xF,x0,xF,xB⟩), (29,⟨x4,x4,x0,xC⟩), (29,⟨x8,x8,x0,xC⟩), (29,⟨x4,x0,x4,xC⟩), (29,⟨x4,xC,x4,xC⟩),
  (29,⟨x8,x0,x8,xC⟩), (29,⟨x8,xC,x8,xC⟩), (29,⟨x4,x4,xC,xC⟩), (29,⟨x8,x8,xC,xC⟩), (29,⟨x0,xD,x0,xD⟩), (29,⟨xF,xF,x0,xD⟩), (29,⟨x0,x0,xD,xD⟩), (29,⟨xF,x0,xF,xD⟩),
  (29,⟨x0,xE,x0,xE⟩), (29,⟨xF,xF,x0,xE⟩), (29,⟨x0,x0,xE,xE⟩), (29,⟨xF,x0,xF,xE⟩), (29,⟨x7,xF,x0,xF⟩), (29,⟨xB,xF,x0,xF⟩), (29,⟨xD,xF,x0,xF⟩), (29,⟨xE,xF,x0,xF⟩),
  (29,⟨x0,xF,x7,xF⟩), (29,⟨x0,xF,xB,xF⟩), (29,⟨x0,xF,xD,xF⟩), (29,⟨x0,xF,xE,xF⟩), (29,⟨x7,x0,xF,xF⟩), (29,⟨xB,x0,xF,xF⟩), (29,⟨xD,x0,xF,xF⟩), (29,⟨xE,x0,xF,xF⟩),
  (29,⟨x0,x7,xF,xF⟩), (29,⟨x0,xB,xF,xF⟩), (29,⟨x0,xD,xF,xF⟩), (29,⟨x0,xE,xF,xF⟩), (30,⟨xB,x1,x0,x0⟩), (30,⟨xD,x1,x0,x0⟩), (30,⟨x7,x2,x0,x0⟩), (30,⟨xE,x2,x0,x0⟩),
  (30,⟨x7,x4,x0,x0⟩), (30,⟨xE,x4,x0,x0⟩), (30,⟨x2,x7,x0,x0⟩), (30,⟨x4,x7,x0,x0⟩), (30,⟨xB,x8,x0,x0⟩), (30,⟨xD,x8,x0,x0⟩), (30,⟨x1,xB,x0,x0⟩), (30,⟨x8,xB,x0,x0⟩),
  (30,⟨x1,xD,x0,x0⟩), (30,⟨x8,xD,x0,x0⟩), (30,⟨x2,xE,x0,x0⟩), (30,⟨x4,xE,x0,x0⟩), (30,⟨xB,x0,x1,x0⟩), (30,⟨xD,x0,x1,x0⟩), (30,⟨x3,x2,x1,x0⟩), (30,⟨x3,x3,x1,x0⟩),
  (30,⟨x5,x4,x1,x0⟩), (30,⟨x5,x5,x1,x0⟩), (30,⟨x0,xA,x1,x0⟩), (30,⟨x0,xC,x1,x0⟩), (30,⟨x0,xF,x1,x0⟩), (30,⟨x1,xF,x1,x0⟩), (30,⟨x7,x0,x2,x0⟩), (30,⟨xE,x0,x2,x0⟩),
  (30,⟨x3,x1,x2,x0⟩), (30,⟨x3,x3,x2,x0⟩), (30,⟨x0,x5,x2,x0⟩), (30,⟨xA,x8,x2,x0⟩), (30,⟨xA,xA,x2,x0⟩), (30,⟨x0,xC,x2,x0⟩), (30,⟨x0,xF,x2,x0⟩), (30,⟨x2,xF,x2,x0⟩),
  (30,⟨x3,x1,x3,x0⟩), (30,⟨x3,x2,x3,x0⟩), (30,⟨x3,x3,x3,x0⟩), (30,⟨x0,x4,x3,x0⟩), (30,⟨x0,x8,x3,x0⟩), (30,⟨x7,x0,x4,x0⟩), (30,⟨xE,x0,x4,x0⟩), (30,⟨x5,x1,x4,x0⟩),
  (30,⟨x0,x3,x4,x0⟩), (30,⟨x5,x5,x4,x0⟩), (30,⟨xC,x8,x4,x0⟩), (30,⟨x0,xA,x4,x0⟩), (30,⟨xC,xC,x4,x0⟩), (30,⟨x0,xF,x4,x0⟩), (30,⟨x4,xF,x4,x0⟩), (30,⟨x5,x1,x5,x0⟩),
  (30,⟨x0,x2,x5,x0⟩), (30,⟨x5,x4,x5,x0⟩), (30,⟨x5,x5,x5,x0⟩), (30,⟨x0,x8,x5,x0⟩), (30,⟨x2,x0,x7,x0⟩), (30,⟨x4,x0,x7,x0⟩), (30,⟨xB,x0,x8,x0⟩), (30,⟨xD,x0,x8,x0⟩),
  (30,⟨xA,x2,x8,x0⟩), (30,⟨x0,x3,x8,x0⟩), (30,⟨xC,x4,x8,x0⟩), (30,⟨x0,x5,x8,x0⟩), (30,⟨xA,xA,x8,x0⟩), (30,⟨xC,xC,x8,x0⟩), (30,⟨x0,xF,x8,x0⟩), (30,⟨x8,xF,x8,x0⟩),
  (30,⟨x0,x1,xA,x0⟩), (30,⟨xA,x2,xA,x0⟩), (30,⟨x0,x4,xA,x0⟩), (30,⟨xA,x8,xA,x0⟩), (30,⟨xA,xA,xA,x0⟩), (30,⟨x1,x0,xB,x0⟩), (30,⟨x8,x0,xB,x0⟩), (30,⟨x0,x1,xC,x0⟩),
  (30,⟨x0,x2,xC,x0⟩), (30,⟨xC,x4,xC,x0⟩), (30,⟨xC,x8,xC,x0⟩), (30,⟨xC,xC,xC,x0⟩), (30,⟨x1,x0,xD,x0⟩), (30,⟨x8,x0,xD,x0⟩), (30,⟨x2,x0,xE,x0⟩), (30,⟨x4,x0,xE,x0⟩),
  (30,⟨x0,x1,xF,x0⟩), (30,⟨x1,x1,xF,x0⟩), (30,⟨x0,x2,xF,x0⟩), (30,⟨x2,x2,xF,x0⟩), (30,⟨x0,x4,xF,x0⟩), (30,⟨x4,x4,xF,x0⟩), (30,⟨x0,x8,xF,x0⟩), (30,⟨x8,x8,xF,x0⟩),
  (30,⟨xA,x0,x0,x1⟩), (30,⟨xC,x0,x0,x1⟩), (30,⟨xF,x0,x0,x1⟩), (30,⟨xF,x1,x0,x1⟩), (30,⟨x2,x3,x0,x1⟩), (30,⟨x3,x3,x0,x1⟩), (30,⟨x4,x5,x0,x1⟩), (30,⟨x5,x5,x0,x1⟩),
  (30,⟨x0,xB,x0,x1⟩), (30,⟨x0,xD,x0,x1⟩), (30,⟨xF,x0,x1,x1⟩), (30,⟨x8,x8,x1,x1⟩), (30,⟨x0,xF,x1,x1⟩), (30,⟨x2,x0,x3,x1⟩), (30,⟨x3,x0,x3,x1⟩), (30,⟨x4,x0,x5,x1⟩),
  (30,⟨x5,x0,x5,x1⟩), (30,⟨x8,x1,x8,x1⟩), (30,⟨x0,x0,xB,x1⟩), (30,⟨x0,x0,xD,x1⟩), (30,⟨x0,x1,xF,x1⟩), (30,⟨x5,x0,x0,x2⟩), (30,⟨xC,x0,x0,x2⟩), (30,⟨xF,x0,x0,x2⟩),
  (30,⟨xF,x2,x0,x2⟩), (30,⟨x1,x3,x0,x2⟩), (30,⟨x3,x3,x0,x2⟩), (30,⟨x0,x7,x0,x2⟩), (30,⟨x8,xA,x0,x2⟩), (30,⟨xA,xA,x0,x2⟩), (30,⟨x0,xE,x0,x2⟩), (30,⟨xF,x0,x2,x2⟩),
  (30,⟨x4,x4,x2,x2⟩), (30,⟨x0,xF,x2,x2⟩), (30,⟨x1,x0,x3,x2⟩), (30,⟨x3,x0,x3,x2⟩), (30,⟨x4,x2,x4,x2⟩), (30,⟨x0,x0,x7,x2⟩), (30,⟨x8,x0,xA,x2⟩), (30,⟨xA,x0,xA,x2⟩),
  (30,⟨x0,x0,xE,x2⟩), (30,⟨x0,x2,xF,x2⟩), (30,⟨x4,x0,x0,x3⟩), (30,⟨x8,x0,x0,x3⟩), (30,⟨x1,x3,x0,x3⟩), (30,⟨x2,x3,x0,x3⟩), (30,⟨x3,x3,x0,x3⟩), (30,⟨x0,x2,x1,x3⟩),
  (30,⟨x0,x3,x1,x3⟩), (30,⟨x0,x1,x2,x3⟩), (30,⟨x0,x3,x2,x3⟩), (30,⟨x1,x0,x3,x3⟩), (30,⟨x2,x0,x3,x3⟩), (30,⟨x3,x0,x3,x3⟩), (30,⟨x0,x1,x3,x3⟩), (30,⟨x0,x2,x3,x3⟩),
  (30,⟨x0,x3,x3,x3⟩), (30,⟨x3,x0,x0,x4⟩), (30,⟨xA,x0,x0,x4⟩), (30,⟨xF,x0,x0,x4⟩), (30,⟨xF,x4,x0,x4⟩), (30,⟨x1,x5,x0,x4⟩), (30,⟨x5,x5,x0,x4⟩), (30,⟨x0,x7,x0,x4⟩),
  (30,⟨x8,xC,x0,x4⟩), (30,⟨xC,xC,x0,x4⟩), (30,⟨x0,xE,x0,x4⟩), (30,⟨x2,x4,x2,x4⟩), (30,⟨xF,x0,x4,x4⟩), (30,⟨x2,x2,x4,x4⟩), (30,⟨x0,xF,x4,x4⟩), (30,⟨x1,x0,x5,x4⟩),
  (30,⟨x5,x0,x5,x4⟩), (30,⟨x0,x0,x7,x4⟩), (30,⟨x8,x0,xC,x4⟩), (30,⟨xC,x0,xC,x4⟩), (30,⟨x0,x0,xE,x4⟩), (30,⟨x0,x4,xF,x4⟩), (30,⟨x2,x0,x0,x5⟩), (30,⟨x8,x0,x0,x5⟩),
  (30,⟨x1,x5,x0,x5⟩), (30,⟨x4,x5,x0,x5⟩), (30,⟨x5,x5,x0,x5⟩), (30,⟨x0,x4,x1,x5⟩), (30,⟨x0,x5,x1,x5⟩), (30,⟨x0,x1,x4,x5⟩), (30,⟨x0,x5,x4,x5⟩), (30,⟨x1,x0,x5,x5⟩),
  (30,⟨x4,x0,x5,x5⟩), (30,⟨x5,x0,x5,x5⟩), (30,⟨x0,x1,x5,x5⟩), (30,⟨x0,x4,x5,x5⟩), (30,⟨x0,x5,x5,x5⟩), (30,⟨x0,x2,x0,x7⟩), (30,⟨x0,x4,x0,x7⟩), (30,⟨x0,x0,x2,x7⟩),
  (30,⟨x0,x0,x4,x7⟩), (30,⟨x3,x0,x0,x8⟩), (30,⟨x5,x0,x0,x8⟩), (30,⟨xF,x0,x0,x8⟩), (30,⟨xF,x8,x0,x8⟩), (30,⟨x2,xA,x0,x8⟩), (30,⟨xA,xA,x0,x8⟩), (30,⟨x0,xB,x0,x8⟩),
  (30,⟨x4,xC,x0,x8⟩), (30,⟨xC,xC,x0,x8⟩), (30,⟨x0,xD,x0,x8⟩), (30,⟨x1,x8,x1,x8⟩), (30,⟨xF,x0,x8,x8⟩), (30,⟨x1,x1,x8,x8⟩), (30,⟨x0,xF,x8,x8⟩), (30,⟨x2,x0,xA,x8⟩),
  (30,⟨xA,x0,xA,x8⟩), (30,⟨x0,x0,xB,x8⟩), (30,⟨x4,x0,xC,x8⟩), (30,⟨xC,x0,xC,x8⟩), (30,⟨x0,x0,xD,x8⟩), (30,⟨x0,x8,xF,x8⟩), (30,⟨x1,x0,x0,xA⟩), (30,⟨x4,x0,x0,xA⟩),
  (30,⟨x2,xA,x0,xA⟩), (30,⟨x8,xA,x0,xA⟩), (30,⟨xA,xA,x0,xA⟩), (30,⟨x0,x8,x2,xA⟩), (30,⟨x0,xA,x2,xA⟩), (30,⟨x0,x2,x8,xA⟩), (30,⟨x0,xA,x8,xA⟩), (30,⟨x2,x0,xA,xA⟩),
  (30,⟨x8,x0,xA,xA⟩), (30,⟨xA,x0,xA,xA⟩), (30,⟨x0,x2,xA,xA⟩), (30,⟨x0,x8,xA,xA⟩), (30,⟨x0,xA,xA,xA⟩), (30,⟨x0,x1,x0,xB⟩), (30,⟨x0,x8,x0,xB⟩), (30,⟨x0,x0,x1,xB⟩),
  (30,⟨x0,x0,x8,xB⟩), (30,⟨x1,x0,x0,xC⟩), (30,⟨x2,x0,x0,xC⟩), (30,⟨x4,xC,x0,xC⟩), (30,⟨x8,xC,x0,xC⟩), (30,⟨xC,xC,x0,xC⟩), (30,⟨x0,x8,x4,xC⟩), (30,⟨x0,xC,x4,xC⟩),
  (30,⟨x0,x4,x8,xC⟩), (30,⟨x0,xC,x8,xC⟩), (30,⟨x4,x0,xC,xC⟩), (30,⟨x8,x0,xC,xC⟩), (30,⟨xC,x0,xC,xC⟩), (30,⟨x0,x4,xC,xC⟩), (30,⟨x0,x8,xC,xC⟩), (30,⟨x0,xC,xC,xC⟩),
  (30,⟨x0,x1,x0,xD⟩), (30,⟨x0,x8,x0,xD⟩), (30,⟨x0,x0,x1,xD⟩), (30,⟨x0,x0,x8,xD⟩), (30,⟨x0,x2,x0,xE⟩), (30,⟨x0,x4,x0,xE⟩), (30,⟨x0,x0,x2,xE⟩), (30,⟨x0,x0,x4,xE⟩),
  (30,⟨x1,x0,x0,xF⟩), (30,⟨x2,x0,x0,xF⟩), (30,⟨x4,x0,x0,xF⟩), (30,⟨x8,x0,x0,xF⟩), (30,⟨x1,x1,x0,xF⟩), (30,⟨x2,x2,x0,xF⟩), (30,⟨x4,x4,x0,xF⟩), (30,⟨x8,x8,x0,xF⟩),
  (30,⟨x1,x0,x1,xF⟩), (30,⟨x2,x0,x2,xF⟩), (30,⟨x4,x0,x4,xF⟩), (30,⟨x8,x0,x8,xF⟩), (31,⟨x7,x3,x0,x0⟩), (31,⟨xB,x3,x0,x0⟩), (31,⟨x7,x5,x0,x0⟩), (31,⟨xD,x5,x0,x0⟩),
  (31,⟨x3,x7,x0,x0⟩), (31,⟨x5,x7,x0,x0⟩), (31,⟨xB,xA,x0,x0⟩), (31,⟨xE,xA,x0,x0⟩), (31,⟨x3,xB,x0,x0⟩), (31,⟨xA,xB,x0,x0⟩), (31,⟨xD,xC,x0,x0⟩), (31,⟨xE,xC,x0,x0⟩),
  (31,⟨x5,xD,x0,x0⟩), (31,⟨xC,xD,x0,x0⟩), (31,⟨xA,xE,x0,x0⟩), (31,⟨xC,xE,x0,x0⟩), (31,⟨x7,x0,x3,x0⟩), (31,⟨xB,x0,x3,x0⟩), (31,⟨x7,x0,x5,x0⟩), (31,⟨xD,x0,x5,x0⟩),
  (31,⟨x3,x0,x7,x0⟩), (31,⟨x5,x0,x7,x0⟩), (31,⟨xB,x0,xA,x0⟩), (31,⟨xE,x0,xA,x0⟩), (31,⟨x3,x0,xB,x0⟩), (31,⟨xA,x0,xB,x0⟩), (31,⟨xD,x0,xC,x0⟩), (31,⟨xE,x0,xC,x0⟩),
  (31,⟨x5,x0,xD,x0⟩), (31,⟨xC,x0,xD,x0⟩), (31,⟨xA,x0,xE,x0⟩), (31,⟨xC,x0,xE,x0⟩), (31,⟨xF,xF,x3,x1⟩), (31,⟨xF,xF,x5,x1⟩), (31,⟨xF,x3,xF,x1⟩), (31,⟨xF,x5,xF,x1⟩),
  (31,⟨xF,xF,x3,x2⟩), (31,⟨xF,xF,xA,x2⟩), (31,⟨xF,x3,xF,x2⟩), (31,⟨xF,xA,xF,x2⟩), (31,⟨x0,x7,x0,x3⟩), (31,⟨x0,xB,x0,x3⟩), (31,⟨xF,xF,x1,x3⟩), (31,⟨xF,xF,x2,x3⟩),
  (31,⟨x0,x0,x7,x3⟩), (31,⟨x0,x0,xB,x3⟩), (31,⟨xF,x1,xF,x3⟩), (31,⟨xF,x2,xF,x3⟩), (31,⟨xF,xF,x5,x4⟩), (31,⟨xF,xF,xC,x4⟩), (31,⟨xF,x5,xF,x4⟩), (31,⟨xF,xC,xF,x4⟩),
  (31,⟨x0,x7,x0,x5⟩), (31,⟨x0,xD,x0,x5⟩), (31,⟨xF,xF,x1,x5⟩), (31,⟨xF,xF,x4,x5⟩), (31,⟨x0,x0,x7,x5⟩), (31,⟨x0,x0,xD,x5⟩), (31,⟨xF,x1,xF,x5⟩), (31,⟨xF,x4,xF,x5⟩),
  (31,⟨x0,x3,x0,x7⟩), (31,⟨x0,x5,x0,x7⟩), (31,⟨x0,x0,x3,x7⟩), (31,⟨x0,x0,x5,x7⟩), (31,⟨xF,xF,xA,x8⟩), (31,⟨xF,xF,xC,x8⟩), (31,⟨xF,xA,xF,x8⟩), (31,⟨xF,xC,xF,x8⟩),
  (31,⟨x0,xB,x0,xA⟩), (31,⟨x0,xE,x0,xA⟩), (31,⟨xF,xF,x2,xA⟩), (31,⟨xF,xF,x8,xA⟩), (31,⟨x0,x0,xB,xA⟩), (31,⟨x0,x0,xE,xA⟩), (31,⟨xF,x2,xF,xA⟩), (31,⟨xF,x8,xF,xA⟩),
  (31,⟨x0,x3,x0,xB⟩), (31,⟨x0,xA,x0,xB⟩), (31,⟨x0,x0,x3,xB⟩), (31,⟨x0,x0,xA,xB⟩), (31,⟨x0,xD,x0,xC⟩), (31,⟨x0,xE,x0,xC⟩), (31,⟨xF,xF,x4,xC⟩), (31,⟨xF,xF,x8,xC⟩),
  (31,⟨x0,x0,xD,xC⟩), (31,⟨x0,x0,xE,xC⟩), (31,⟨xF,x4,xF,xC⟩), (31,⟨xF,x8,xF,xC⟩), (31,⟨x0,x5,x0,xD⟩), (31,⟨x0,xC,x0,xD⟩), (31,⟨x0,x0,x5,xD⟩), (31,⟨x0,x0,xC,xD⟩),
  (31,⟨x0,xA,x0,xE⟩), (31,⟨x0,xC,x0,xE⟩), (31,⟨x0,x0,xA,xE⟩), (31,⟨x0,x0,xC,xE⟩), (31,⟨x3,xF,x1,xF⟩), (31,⟨x5,xF,x1,xF⟩), (31,⟨x3,xF,x2,xF⟩), (31,⟨xA,xF,x2,xF⟩),
  (31,⟨x1,xF,x3,xF⟩), (31,⟨x2,xF,x3,xF⟩), (31,⟨x5,xF,x4,xF⟩), (31,⟨xC,xF,x4,xF⟩), (31,⟨x1,xF,x5,xF⟩), (31,⟨x4,xF,x5,xF⟩), (31,⟨xA,xF,x8,xF⟩), (31,⟨xC,xF,x8,xF⟩),
  (31,⟨x2,xF,xA,xF⟩), (31,⟨x8,xF,xA,xF⟩), (31,⟨x4,xF,xC,xF⟩), (31,⟨x8,xF,xC,xF⟩), (31,⟨x3,x1,xF,xF⟩), (31,⟨x5,x1,xF,xF⟩), (31,⟨x3,x2,xF,xF⟩), (31,⟨xA,x2,xF,xF⟩),
  (31,⟨x1,x3,xF,xF⟩), (31,⟨x2,x3,xF,xF⟩), (31,⟨x5,x4,xF,xF⟩), (31,⟨xC,x4,xF,xF⟩), (31,⟨x1,x5,xF,xF⟩), (31,⟨x4,x5,xF,xF⟩), (31,⟨xA,x8,xF,xF⟩), (31,⟨xC,x8,xF,xF⟩),
  (31,⟨x2,xA,xF,xF⟩), (31,⟨x8,xA,xF,xF⟩), (31,⟨x4,xC,xF,xF⟩), (31,⟨x8,xC,xF,xF⟩), (32,⟨x6,x0,x0,x0⟩), (32,⟨x9,x0,x0,x0⟩), (32,⟨x0,x6,x0,x0⟩), (32,⟨x0,x9,x0,x0⟩),
  (32,⟨x3,x1,x1,x0⟩), (32,⟨x5,x1,x1,x0⟩), (32,⟨x1,x2,x1,x0⟩), (32,⟨x2,x2,x1,x0⟩), (32,⟨x0,x3,x1,x0⟩), (32,⟨x1,x4,x1,x0⟩), (32,⟨x4,x4,x1,x0⟩), (32,⟨x0,x5,x1,x0⟩),
  (32,⟨x1,x1,x2,x0⟩), (32,⟨x2,x1,x2,x0⟩), (32,⟨x3,x2,x2,x0⟩), (32,⟨xA,x2,x2,x0⟩), (32,⟨x0,x3,x2,x0⟩), (32,⟨x2,x8,x2,x0⟩), (32,⟨x8,x8,x2,x0⟩), (32,⟨x0,xA,x2,x0⟩),
  (32,⟨x0,x1,x3,x0⟩), (32,⟨x0,x2,x3,x0⟩), (32,⟨x1,x1,x4,x0⟩), (32,⟨x4,x1,x4,x0⟩), (32,⟨x5,x4,x4,x0⟩), (32,⟨xC,x4,x4,x0⟩), (32,⟨x0,x5,x4,x0⟩), (32,⟨x4,x8,x4,x0⟩),
  (32,⟨x8,x8,x4,x0⟩), (32,⟨x0,xC,x4,x0⟩), (32,⟨x0,x1,x5,x0⟩), (32,⟨x0,x4,x5,x0⟩), (32,⟨x0,x0,x6,x0⟩), (32,⟨x2,x2,x8,x0⟩), (32,⟨x8,x2,x8,x0⟩), (32,⟨x4,x4,x8,x0⟩),
  (32,⟨x8,x4,x8,x0⟩), (32,⟨xA,x8,x8,x0⟩), (32,⟨xC,x8,x8,x0⟩), (32,⟨x0,xA,x8,x0⟩), (32,⟨x0,xC,x8,x0⟩), (32,⟨x0,x0,x9,x0⟩), (32,⟨x0,x2,xA,x0⟩), (32,⟨x0,x8,xA,x0⟩),
  (32,⟨x0,x4,xC,x0⟩), (32,⟨x0,x8,xC,x0⟩), (32,⟨x3,x0,x0,x1⟩), (32,⟨x5,x0,x0,x1⟩), (32,⟨x2,x1,x0,x1⟩), (32,⟨x4,x1,x0,x1⟩), (32,⟨x2,x2,x0,x1⟩), (32,⟨x1,x3,x0,x1⟩),
  (32,⟨x4,x4,x0,x1⟩), (32,⟨x1,x5,x0,x1⟩), (32,⟨x2,x0,x1,x1⟩), (32,⟨x4,x0,x1,x1⟩), (32,⟨x8,x1,x1,x1⟩), (32,⟨xF,x1,x1,x1⟩), (32,⟨x0,x2,x1,x1⟩), (32,⟨x0,x4,x1,x1⟩),
  (32,⟨x1,x8,x1,x1⟩), (32,⟨x1,xF,x1,x1⟩), (32,⟨x2,x0,x2,x1⟩), (32,⟨x0,x1,x2,x1⟩), (32,⟨x1,x0,x3,x1⟩), (32,⟨x3,x3,x3,x1⟩), (32,⟨x4,x0,x4,x1⟩), (32,⟨x0,x1,x4,x1⟩),
  (32,⟨x1,x0,x5,x1⟩), (32,⟨x5,x5,x5,x1⟩), (32,⟨x1,x1,x8,x1⟩), (32,⟨x8,x8,x8,x1⟩), (32,⟨x1,x1,xF,x1⟩), (32,⟨x3,x0,x0,x2⟩), (32,⟨xA,x0,x0,x2⟩), (32,⟨x1,x1,x0,x2⟩),
  (32,⟨x1,x2,x0,x2⟩), (32,⟨x8,x2,x0,x2⟩), (32,⟨x2,x3,x0,x2⟩), (32,⟨x8,x8,x0,x2⟩), (32,⟨x2,xA,x0,x2⟩), (32,⟨x1,x0,x1,x2⟩), (32,⟨x0,x2,x1,x2⟩), (32,⟨x1,x0,x2,x2⟩),
  (32,⟨x8,x0,x2,x2⟩), (32,⟨x0,x1,x2,x2⟩), (32,⟨x4,x2,x2,x2⟩), (32,⟨xF,x2,x2,x2⟩), (32,⟨x2,x4,x2,x2⟩), (32,⟨x0,x8,x2,x2⟩), (32,⟨x2,xF,x2,x2⟩), (32,⟨x2,x0,x3,x2⟩),
  (32,⟨x3,x3,x3,x2⟩), (32,⟨x2,x2,x4,x2⟩), (32,⟨x4,x4,x4,x2⟩), (32,⟨x8,x0,x8,x2⟩), (32,⟨x0,x2,x8,x2⟩), (32,⟨x2,x0,xA,x2⟩), (32,⟨xA,xA,xA,x2⟩), (32,⟨x2,x2,xF,x2⟩),
  (32,⟨x1,x0,x0,x3⟩), (32,⟨x2,x0,x0,x3⟩), (32,⟨x0,x1,x1,x3⟩), (32,⟨x3,x3,x1,x3⟩), (32,⟨x0,x2,x2,x3⟩), (32,⟨x3,x3,x2,x3⟩), (32,⟨x3,x1,x3,x3⟩), (32,⟨x3,x2,x3,x3⟩),
  (32,⟨x1,x3,x3,x3⟩), (32,⟨x2,x3,x3,x3⟩), (32,⟨xF,xF,x7,x3⟩), (32,⟨xF,xF,xB,x3⟩), (32,⟨xF,x7,xF,x3⟩), (32,⟨xF,xB,xF,x3⟩), (32,⟨x5,x0,x0,x4⟩), (32,⟨xC,x0,x0,x4⟩),
  (32,⟨x1,x1,x0,x4⟩), (32,⟨x1,x4,x0,x4⟩), (32,⟨x8,x4,x0,x4⟩), (32,⟨x4,x5,x0,x4⟩), (32,⟨x8,x8,x0,x4⟩), (32,⟨x4,xC,x0,x4⟩), (32,⟨x1,x0,x1,x4⟩), (32,⟨x0,x4,x1,x4⟩),
  (32,⟨x2,x2,x2,x4⟩), (32,⟨x4,x4,x2,x4⟩), (32,⟨x1,x0,x4,x4⟩), (32,⟨x8,x0,x4,x4⟩), (32,⟨x0,x1,x4,x4⟩), (32,⟨x4,x2,x4,x4⟩), (32,⟨x2,x4,x4,x4⟩), (32,⟨xF,x4,x4,x4⟩),
  (32,⟨x0,x8,x4,x4⟩), (32,⟨x4,xF,x4,x4⟩), (32,⟨x4,x0,x5,x4⟩), (32,⟨x5,x5,x5,x4⟩), (32,⟨x8,x0,x8,x4⟩), (32,⟨x0,x4,x8,x4⟩), (32,⟨x4,x0,xC,x4⟩), (32,⟨xC,xC,xC,x4⟩),
  (32,⟨x4,x4,xF,x4⟩), (32,⟨x1,x0,x0,x5⟩), (32,⟨x4,x0,x0,x5⟩), (32,⟨x0,x1,x1,x5⟩), (32,⟨x5,x5,x1,x5⟩), (32,⟨x0,x4,x4,x5⟩), (32,⟨x5,x5,x4,x5⟩), (32,⟨x5,x1,x5,x5⟩),
  (32,⟨x5,x4,x5,x5⟩), (32,⟨x1,x5,x5,x5⟩), (32,⟨x4,x5,x5,x5⟩), (32,⟨xF,xF,x7,x5⟩), (32,⟨xF,xF,xD,x5⟩), (32,⟨xF,x7,xF,x5⟩), (32,⟨xF,xD,xF,x5⟩), (32,⟨x0,x0,x0,x6⟩),
  (32,⟨xF,xF,x3,x7⟩), (32,⟨xF,xF,x5,x7⟩), (32,⟨x7,x7,x7,x7⟩), (32,⟨xF,x3,xF,x7⟩), (32,⟨xF,x5,xF,x7⟩), (32,⟨xA,x0,x0,x8⟩), (32,⟨xC,x0,x0,x8⟩), (32,⟨x2,x2,x0,x8⟩),
  (32,⟨x4,x4,x0,x8⟩), (32,⟨x2,x8,x0,x8⟩), (32,⟨x4,x8,x0,x8⟩), (32,⟨x8,xA,x0,x8⟩), (32,⟨x8,xC,x0,x8⟩), (32,⟨x1,x1,x1,x8⟩), (32,⟨x8,x8,x1,x8⟩), (32,⟨x2,x0,x2,x8⟩),
  (32,⟨x0,x8,x2,x8⟩), (32,⟨x4,x0,x4,x8⟩), (32,⟨x0,x8,x4,x8⟩), (32,⟨x2,x0,x8,x8⟩), (32,⟨x4,x0,x8,x8⟩), (32,⟨x8,x1,x8,x8⟩), (32,⟨x0,x2,x8,x8⟩), (32,⟨x0,x4,x8,x8⟩),
  (32,⟨x1,x8,x8,x8⟩), (32,⟨xF,x8,x8,x8⟩), (32,⟨x8,xF,x8,x8⟩), (32,⟨x8,x0,xA,x8⟩), (32,⟨xA,xA,xA,x8⟩), (32,⟨x8,x0,xC,x8⟩), (32,⟨xC,xC,xC,x8⟩), (32,⟨x8,x8,xF,x8⟩),
  (32,⟨x0,x0,x0,x9⟩), (32,⟨x2,x0,x0,xA⟩), (32,⟨x8,x0,x0,xA⟩), (32,⟨x0,x2,x2,xA⟩), (32,⟨xA,xA,x2,xA⟩), (32,⟨x0,x8,x8,xA⟩), (32,⟨xA,xA,x8,xA⟩), (32,⟨xA,x2,xA,xA⟩),
  (32,⟨xA,x8,xA,xA⟩), (32,⟨x2,xA,xA,xA⟩), (32,⟨x8,xA,xA,xA⟩), (32,⟨xF,xF,xB,xA⟩), (32,⟨xF,xF,xE,xA⟩), (32,⟨xF,xB,xF,xA⟩), (32,⟨xF,xE,xF,xA⟩), (32,⟨xF,xF,x3,xB⟩),
  (32,⟨xF,xF,xA,xB⟩), (32,⟨xB,xB,xB,xB⟩), (32,⟨xF,x3,xF,xB⟩), (32,⟨xF,xA,xF,xB⟩), (32,⟨x4,x0,x0,xC⟩), (32,⟨x8,x0,x0,xC⟩), (32,⟨x0,x4,x4,xC⟩), (32,⟨xC,xC,x4,xC⟩),
  (32,⟨x0,x8,x8,xC⟩), (32,⟨xC,xC,x8,xC⟩), (32,⟨xC,x4,xC,xC⟩), (32,⟨xC,x8,xC,xC⟩), (32,⟨x4,xC,xC,xC⟩), (32,⟨x8,xC,xC,xC⟩), (32,⟨xF,xF,xD,xC⟩), (32,⟨xF,xF,xE,xC⟩),
  (32,⟨xF,xD,xF,xC⟩), (32,⟨xF,xE,xF,xC⟩), (32,⟨xF,xF,x5,xD⟩), (32,⟨xF,xF,xC,xD⟩), (32,⟨xD,xD,xD,xD⟩), (32,⟨xF,x5,xF,xD⟩), (32,⟨xF,xC,xF,xD⟩), (32,⟨xF,xF,xA,xE⟩),
  (32,⟨xF,xF,xC,xE⟩), (32,⟨xE,xE,xE,xE⟩), (32,⟨xF,xA,xF,xE⟩), (32,⟨xF,xC,xF,xE⟩), (32,⟨x1,x1,x1,xF⟩), (32,⟨x2,x2,x2,xF⟩), (32,⟨x7,xF,x3,xF⟩), (32,⟨xB,xF,x3,xF⟩),
  (32,⟨x4,x4,x4,xF⟩), (32,⟨x7,xF,x5,xF⟩), (32,⟨xD,xF,x5,xF⟩), (32,⟨x3,xF,x7,xF⟩), (32,⟨x5,xF,x7,xF⟩), (32,⟨x8,x8,x8,xF⟩), (32,⟨xB,xF,xA,xF⟩), (32,⟨xE,xF,xA,xF⟩),
  (32,⟨x3,xF,xB,xF⟩), (32,⟨xA,xF,xB,xF⟩), (32,⟨xD,xF,xC,xF⟩), (32,⟨xE,xF,xC,xF⟩), (32,⟨x5,xF,xD,xF⟩), (32,⟨xC,xF,xD,xF⟩), (32,⟨xA,xF,xE,xF⟩), (32,⟨xC,xF,xE,xF⟩),
  (32,⟨x7,x3,xF,xF⟩), (32,⟨xB,x3,xF,xF⟩), (32,⟨x7,x5,xF,xF⟩), (32,⟨xD,x5,xF,xF⟩), (32,⟨x3,x7,xF,xF⟩), (32,⟨x5,x7,xF,xF⟩), (32,⟨xB,xA,xF,xF⟩), (32,⟨xE,xA,xF,xF⟩),
  (32,⟨x3,xB,xF,xF⟩), (32,⟨xA,xB,xF,xF⟩), (32,⟨xD,xC,xF,xF⟩), (32,⟨xE,xC,xF,xF⟩), (32,⟨x5,xD,xF,xF⟩), (32,⟨xC,xD,xF,xF⟩), (32,⟨xA,xE,xF,xF⟩), (32,⟨xC,xE,xF,xF⟩),
  (33,⟨x7,x1,x0,x0⟩), (33,⟨xB,x2,x0,x0⟩), (33,⟨x5,x3,x0,x0⟩), (33,⟨xA,x3,x0,x0⟩), (33,⟨xD,x4,x0,x0⟩), (33,⟨x3,x5,x0,x0⟩), (33,⟨xC,x5,x0,x0⟩), (33,⟨x1,x7,x0,x0⟩),
  (33,⟨xE,x8,x0,x0⟩), (33,⟨x3,xA,x0,x0⟩), (33,⟨xC,xA,x0,x0⟩), (33,⟨x2,xB,x0,x0⟩), (33,⟨x5,xC,x0,x0⟩), (33,⟨xA,xC,x0,x0⟩), (33,⟨x4,xD,x0,x0⟩), (33,⟨x8,xE,x0,x0⟩),
  (33,⟨x7,x0,x1,x0⟩), (33,⟨xB,x0,x2,x0⟩), (33,⟨x5,x0,x3,x0⟩), (33,⟨xA,x0,x3,x0⟩), (33,⟨xD,x0,x4,x0⟩), (33,⟨x3,x0,x5,x0⟩), (33,⟨xC,x0,x5,x0⟩), (33,⟨x1,x0,x7,x0⟩),
  (33,⟨xE,x0,x8,x0⟩), (33,⟨x3,x0,xA,x0⟩), (33,⟨xC,x0,xA,x0⟩), (33,⟨x2,x0,xB,x0⟩), (33,⟨x5,x0,xC,x0⟩), (33,⟨xA,x0,xC,x0⟩), (33,⟨x4,x0,xD,x0⟩), (33,⟨x8,x0,xE,x0⟩),
  (33,⟨x0,x7,x0,x1⟩), (33,⟨x0,x0,x7,x1⟩), (33,⟨x0,xB,x0,x2⟩), (33,⟨x0,x0,xB,x2⟩), (33,⟨x0,x5,x0,x3⟩), (33,⟨x0,xA,x0,x3⟩), (33,⟨x0,x0,x5,x3⟩), (33,⟨x0,x0,xA,x3⟩),
  (33,⟨x0,xD,x0,x4⟩), (33,⟨x0,x0,xD,x4⟩), (33,⟨x0,x3,x0,x5⟩), (33,⟨x0,xC,x0,x5⟩), (33,⟨x0,x0,x3,x5⟩), (33,⟨x0,x0,xC,x5⟩), (33,⟨x0,x1,x0,x7⟩), (33,⟨x0,x0,x1,x7⟩),
  (33,⟨x0,xE,x0,x8⟩), (33,⟨x0,x0,xE,x8⟩), (33,⟨x0,x3,x0,xA⟩), (33,⟨x0,xC,x0,xA⟩), (33,⟨x0,x0,x3,xA⟩), (33,⟨x0,x0,xC,xA⟩), (33,⟨x0,x2,x0,xB⟩), (33,⟨x0,x0,x2,xB⟩),
  (33,⟨x0,x5,x0,xC⟩), (33,⟨x0,xA,x0,xC⟩), (33,⟨x0,x0,x5,xC⟩), (33,⟨x0,x0,xA,xC⟩), (33,⟨x0,x4,x0,xD⟩), (33,⟨x0,x0,x4,xD⟩), (33,⟨x0,x8,x0,xE⟩), (33,⟨x0,x0,x8,xE⟩),
  (34,⟨xF,x2,x1,x0⟩), (34,⟨xF,x4,x1,x0⟩), (34,⟨xF,x8,x1,x0⟩), (34,⟨x3,xF,x1,x0⟩), (34,⟨x5,xF,x1,x0⟩), (34,⟨xF,x1,x2,x0⟩), (34,⟨xF,x4,x2,x0⟩), (34,⟨xF,x8,x2,x0⟩),
  (34,⟨x3,xF,x2,x0⟩), (34,⟨xA,xF,x2,x0⟩), (34,⟨x3,xF,x3,x0⟩), (34,⟨xF,x1,x4,x0⟩), (34,⟨xF,x2,x4,x0⟩), (34,⟨xF,x8,x4,x0⟩), (34,⟨x5,xF,x4,x0⟩), (34,⟨xC,xF,x4,x0⟩),
  (34,⟨x5,xF,x5,x0⟩), (34,⟨xF,x1,x8,x0⟩), (34,⟨xF,x2,x8,x0⟩), (34,⟨xF,x4,x8,x0⟩), (34,⟨xA,xF,x8,x0⟩), (34,⟨xC,xF,x8,x0⟩), (34,⟨xA,xF,xA,x0⟩), (34,⟨xC,xF,xC,x0⟩),
  (34,⟨x3,x1,xF,x0⟩), (34,⟨x5,x1,xF,x0⟩), (34,⟨x3,x2,xF,x0⟩), (34,⟨xA,x2,xF,x0⟩), (34,⟨x3,x3,xF,x0⟩), (34,⟨x5,x4,xF,x0⟩), (34,⟨xC,x4,xF,x0⟩), (34,⟨x5,x5,xF,x0⟩),
  (34,⟨xA,x8,xF,x0⟩), (34,⟨xC,x8,xF,x0⟩), (34,⟨xA,xA,xF,x0⟩), (34,⟨xC,xC,xF,x0⟩), (34,⟨xF,x3,x0,x1⟩), (34,⟨xF,x5,x0,x1⟩), (34,⟨x2,xF,x0,x1⟩), (34,⟨x4,xF,x0,x1⟩),
  (34,⟨x8,xF,x0,x1⟩), (34,⟨xB,x1,x1,x1⟩), (34,⟨xD,x1,x1,x1⟩), (34,⟨x1,xB,x1,x1⟩), (34,⟨x1,xD,x1,x1⟩), (34,⟨xF,x0,x3,x1⟩), (34,⟨xF,x0,x5,x1⟩), (34,⟨xF,xF,x8,x1⟩),
  (34,⟨x1,x1,xB,x1⟩), (34,⟨xF,xF,xB,x1⟩), (34,⟨x1,x1,xD,x1⟩), (34,⟨xF,xF,xD,x1⟩), (34,⟨x2,x0,xF,x1⟩), (34,⟨x4,x0,xF,x1⟩), (34,⟨x8,x0,xF,x1⟩), (34,⟨xF,x8,xF,x1⟩),
  (34,⟨xF,xB,xF,x1⟩), (34,⟨xF,xD,xF,x1⟩), (34,⟨xF,x3,x0,x2⟩), (34,⟨xF,xA,x0,x2⟩), (34,⟨x1,xF,x0,x2⟩), (34,⟨x4,xF,x0,x2⟩), (34,⟨x8,xF,x0,x2⟩), (34,⟨x7,x2,x2,x2⟩),
  (34,⟨xE,x2,x2,x2⟩), (34,⟨x2,x7,x2,x2⟩), (34,⟨x2,xE,x2,x2⟩), (34,⟨xF,x0,x3,x2⟩), (34,⟨xF,xF,x4,x2⟩), (34,⟨x2,x2,x7,x2⟩), (34,⟨xF,xF,x7,x2⟩), (34,⟨xF,x0,xA,x2⟩),
  (34,⟨x2,x2,xE,x2⟩), (34,⟨xF,xF,xE,x2⟩), (34,⟨x1,x0,xF,x2⟩), (34,⟨x4,x0,xF,x2⟩), (34,⟨x8,x0,xF,x2⟩), (34,⟨xF,x4,xF,x2⟩), (34,⟨xF,x7,xF,x2⟩), (34,⟨xF,xE,xF,x2⟩),
  (34,⟨xF,x3,x0,x3⟩), (34,⟨x0,xF,x1,x3⟩), (34,⟨x0,xF,x2,x3⟩), (34,⟨xF,x0,x3,x3⟩), (34,⟨xF,x3,x3,x3⟩), (34,⟨x0,xF,x3,x3⟩), (34,⟨x3,xF,x3,x3⟩), (34,⟨x0,x1,xF,x3⟩),
  (34,⟨x0,x2,xF,x3⟩), (34,⟨x0,x3,xF,x3⟩), (34,⟨x3,x3,xF,x3⟩), (34,⟨xF,x5,x0,x4⟩), (34,⟨xF,xC,x0,x4⟩), (34,⟨x1,xF,x0,x4⟩), (34,⟨x2,xF,x0,x4⟩), (34,⟨x8,xF,x0,x4⟩),
  (34,⟨xF,xF,x2,x4⟩), (34,⟨x7,x4,x4,x4⟩), (34,⟨xE,x4,x4,x4⟩), (34,⟨x4,x7,x4,x4⟩), (34,⟨x4,xE,x4,x4⟩), (34,⟨xF,x0,x5,x4⟩), (34,⟨x4,x4,x7,x4⟩), (34,⟨xF,xF,x7,x4⟩),
  (34,⟨xF,x0,xC,x4⟩), (34,⟨x4,x4,xE,x4⟩), (34,⟨xF,xF,xE,x4⟩), (34,⟨x1,x0,xF,x4⟩), (34,⟨x2,x0,xF,x4⟩), (34,⟨x8,x0,xF,x4⟩), (34,⟨xF,x2,xF,x4⟩), (34,⟨xF,x7,xF,x4⟩),
  (34,⟨xF,xE,xF,x4⟩), (34,⟨xF,x5,x0,x5⟩), (34,⟨x0,xF,x1,x5⟩), (34,⟨x0,xF,x4,x5⟩), (34,⟨xF,x0,x5,x5⟩), (34,⟨xF,x5,x5,x5⟩), (34,⟨x0,xF,x5,x5⟩), (34,⟨x5,xF,x5,x5⟩),
  (34,⟨x0,x1,xF,x5⟩), (34,⟨x0,x4,xF,x5⟩), (34,⟨x0,x5,xF,x5⟩), (34,⟨x5,x5,xF,x5⟩), (34,⟨x2,x2,x2,x7⟩), (34,⟨xF,xF,x2,x7⟩), (34,⟨x4,x4,x4,x7⟩), (34,⟨xF,xF,x4,x7⟩),
  (34,⟨xF,x2,xF,x7⟩), (34,⟨xF,x4,xF,x7⟩), (34,⟨xF,xA,x0,x8⟩), (34,⟨xF,xC,x0,x8⟩), (34,⟨x1,xF,x0,x8⟩), (34,⟨x2,xF,x0,x8⟩), (34,⟨x4,xF,x0,x8⟩), (34,⟨xF,xF,x1,x8⟩),
  (34,⟨xB,x8,x8,x8⟩), (34,⟨xD,x8,x8,x8⟩), (34,⟨x8,xB,x8,x8⟩), (34,⟨x8,xD,x8,x8⟩), (34,⟨xF,x0,xA,x8⟩), (34,⟨x8,x8,xB,x8⟩), (34,⟨xF,xF,xB,x8⟩), (34,⟨xF,x0,xC,x8⟩),
  (34,⟨x8,x8,xD,x8⟩), (34,⟨xF,xF,xD,x8⟩), (34,⟨x1,x0,xF,x8⟩), (34,⟨x2,x0,xF,x8⟩), (34,⟨x4,x0,xF,x8⟩), (34,⟨xF,x1,xF,x8⟩), (34,⟨xF,xB,xF,x8⟩), (34,⟨xF,xD,xF,x8⟩),
  (34,⟨xF,xA,x0,xA⟩), (34,⟨x0,xF,x2,xA⟩), (34,⟨x0,xF,x8,xA⟩), (34,⟨xF,x0,xA,xA⟩), (34,⟨xF,xA,xA,xA⟩), (34,⟨x0,xF,xA,xA⟩), (34,⟨xA,xF,xA,xA⟩), (34,⟨x0,x2,xF,xA⟩),
  (34,⟨x0,x8,xF,xA⟩), (34,⟨x0,xA,xF,xA⟩), (34,⟨xA,xA,xF,xA⟩), (34,⟨x1,x1,x1,xB⟩), (34,⟨xF,xF,x1,xB⟩), (34,⟨x8,x8,x8,xB⟩), (34,⟨xF,xF,x8,xB⟩), (34,⟨xF,x1,xF,xB⟩),
  (34,⟨xF,x8,xF,xB⟩), (34,⟨xF,xC,x0,xC⟩), (34,⟨x0,xF,x4,xC⟩), (34,⟨x0,xF,x8,xC⟩), (34,⟨xF,x0,xC,xC⟩), (34,⟨xF,xC,xC,xC⟩), (34,⟨x0,xF,xC,xC⟩), (34,⟨xC,xF,xC,xC⟩),
  (34,⟨x0,x4,xF,xC⟩), (34,⟨x0,x8,xF,xC⟩), (34,⟨x0,xC,xF,xC⟩), (34,⟨xC,xC,xF,xC⟩), (34,⟨x1,x1,x1,xD⟩), (34,⟨xF,xF,x1,xD⟩), (34,⟨x8,x8,x8,xD⟩), (34,⟨xF,xF,x8,xD⟩),
  (34,⟨xF,x1,xF,xD⟩), (34,⟨xF,x8,xF,xD⟩), (34,⟨x2,x2,x2,xE⟩), (34,⟨xF,xF,x2,xE⟩), (34,⟨x4,x4,x4,xE⟩), (34,⟨xF,xF,x4,xE⟩), (34,⟨xF,x2,xF,xE⟩), (34,⟨xF,x4,xF,xE⟩),
  (34,⟨x1,x3,x0,xF⟩), (34,⟨x2,x3,x0,xF⟩), (34,⟨x3,x3,x0,xF⟩), (34,⟨x1,x5,x0,xF⟩), (34,⟨x4,x5,x0,xF⟩), (34,⟨x5,x5,x0,xF⟩), (34,⟨x2,xA,x0,xF⟩), (34,⟨x8,xA,x0,xF⟩),
  (34,⟨xA,xA,x0,xF⟩), (34,⟨x4,xC,x0,xF⟩), (34,⟨x8,xC,x0,xF⟩), (34,⟨xC,xC,x0,xF⟩), (34,⟨x0,x2,x1,xF⟩), (34,⟨x0,x4,x1,xF⟩), (34,⟨x0,x8,x1,xF⟩), (34,⟨x8,xF,x1,xF⟩),
  (34,⟨xB,xF,x1,xF⟩), (34,⟨xD,xF,x1,xF⟩), (34,⟨x0,x1,x2,xF⟩), (34,⟨x0,x4,x2,xF⟩), (34,⟨x0,x8,x2,xF⟩), (34,⟨x4,xF,x2,xF⟩), (34,⟨x7,xF,x2,xF⟩), (34,⟨xE,xF,x2,xF⟩),
  (34,⟨x1,x0,x3,xF⟩), (34,⟨x2,x0,x3,xF⟩), (34,⟨x3,x0,x3,xF⟩), (34,⟨x3,x3,x3,xF⟩), (34,⟨x0,x1,x4,xF⟩), (34,⟨x0,x2,x4,xF⟩), (34,⟨x0,x8,x4,xF⟩), (34,⟨x2,xF,x4,xF⟩),
  (34,⟨x7,xF,x4,xF⟩), (34,⟨xE,xF,x4,xF⟩), (34,⟨x1,x0,x5,xF⟩), (34,⟨x4,x0,x5,xF⟩), (34,⟨x5,x0,x5,xF⟩), (34,⟨x5,x5,x5,xF⟩), (34,⟨x2,xF,x7,xF⟩), (34,⟨x4,xF,x7,xF⟩),
  (34,⟨x0,x1,x8,xF⟩), (34,⟨x0,x2,x8,xF⟩), (34,⟨x0,x4,x8,xF⟩), (34,⟨x1,xF,x8,xF⟩), (34,⟨xB,xF,x8,xF⟩), (34,⟨xD,xF,x8,xF⟩), (34,⟨x2,x0,xA,xF⟩), (34,⟨x8,x0,xA,xF⟩),
  (34,⟨xA,x0,xA,xF⟩), (34,⟨xA,xA,xA,xF⟩), (34,⟨x1,xF,xB,xF⟩), (34,⟨x8,xF,xB,xF⟩), (34,⟨x4,x0,xC,xF⟩), (34,⟨x8,x0,xC,xF⟩), (34,⟨xC,x0,xC,xF⟩), (34,⟨xC,xC,xC,xF⟩),
  (34,⟨x1,xF,xD,xF⟩), (34,⟨x8,xF,xD,xF⟩), (34,⟨x2,xF,xE,xF⟩), (34,⟨x4,xF,xE,xF⟩), (34,⟨x8,x1,xF,xF⟩), (34,⟨xB,x1,xF,xF⟩), (34,⟨xD,x1,xF,xF⟩), (34,⟨x4,x2,xF,xF⟩),
  (34,⟨x7,x2,xF,xF⟩), (34,⟨xE,x2,xF,xF⟩), (34,⟨x2,x4,xF,xF⟩), (34,⟨x7,x4,xF,xF⟩), (34,⟨xE,x4,xF,xF⟩), (34,⟨x2,x7,xF,xF⟩), (34,⟨x4,x7,xF,xF⟩), (34,⟨x1,x8,xF,xF⟩),
  (34,⟨xB,x8,xF,xF⟩), (34,⟨xD,x8,xF,xF⟩), (34,⟨x1,xB,xF,xF⟩), (34,⟨x8,xB,xF,xF⟩), (34,⟨x1,xD,xF,xF⟩), (34,⟨x8,xD,xF,xF⟩), (34,⟨x2,xE,xF,xF⟩), (34,⟨x4,xE,xF,xF⟩),
  (35,⟨x9,x1,x0,x0⟩), (35,⟨xA,x1,x0,x0⟩), (35,⟨xC,x1,x0,x0⟩), (35,⟨x5,x2,x0,x0⟩), (35,⟨x6,x2,x0,x0⟩), (35,⟨xC,x2,x0,x0⟩), (35,⟨x4,x3,x0,x0⟩), (35,⟨x8,x3,x0,x0⟩),
  (35,⟨x3,x4,x0,x0⟩), (35,⟨x6,x4,x0,x0⟩), (35,⟨xA,x4,x0,x0⟩), (35,⟨x2,x5,x0,x0⟩), (35,⟨x8,x5,x0,x0⟩), (35,⟨x2,x6,x0,x0⟩), (35,⟨x4,x6,x0,x0⟩), (35,⟨x3,x8,x0,x0⟩),
  (35,⟨x5,x8,x0,x0⟩), (35,⟨x9,x8,x0,x0⟩), (35,⟨x1,x9,x0,x0⟩), (35,⟨x8,x9,x0,x0⟩), (35,⟨x1,xA,x0,x0⟩), (35,⟨x4,xA,x0,x0⟩), (35,⟨x1,xC,x0,x0⟩), (35,⟨x2,xC,x0,x0⟩),
  (35,⟨x9,x0,x1,x0⟩), (35,⟨xA,x0,x1,x0⟩), (35,⟨xC,x0,x1,x0⟩), (35,⟨xF,xA,x1,x0⟩), (35,⟨x1,xB,x1,x0⟩), (35,⟨xF,xC,x1,x0⟩), (35,⟨x1,xD,x1,x0⟩), (35,⟨xB,xF,x1,x0⟩),
  (35,⟨xD,xF,x1,x0⟩), (35,⟨x5,x0,x2,x0⟩), (35,⟨x6,x0,x2,x0⟩), (35,⟨xC,x0,x2,x0⟩), (35,⟨xF,x5,x2,x0⟩), (35,⟨x2,x7,x2,x0⟩), (35,⟨xF,xC,x2,x0⟩), (35,⟨x2,xE,x2,x0⟩),
  (35,⟨x7,xF,x2,x0⟩), (35,⟨xE,xF,x2,x0⟩), (35,⟨x4,x0,x3,x0⟩), (35,⟨x8,x0,x3,x0⟩), (35,⟨xF,x4,x3,x0⟩), (35,⟨xF,x8,x3,x0⟩), (35,⟨x3,x0,x4,x0⟩), (35,⟨x6,x0,x4,x0⟩),
  (35,⟨xA,x0,x4,x0⟩), (35,⟨xF,x3,x4,x0⟩), (35,⟨x4,x7,x4,x0⟩), (35,⟨xF,xA,x4,x0⟩), (35,⟨x4,xE,x4,x0⟩), (35,⟨x7,xF,x4,x0⟩), (35,⟨xE,xF,x4,x0⟩), (35,⟨x2,x0,x5,x0⟩),
  (35,⟨x8,x0,x5,x0⟩), (35,⟨xF,x2,x5,x0⟩), (35,⟨xF,x8,x5,x0⟩), (35,⟨x2,x0,x6,x0⟩), (35,⟨x4,x0,x6,x0⟩), (35,⟨x2,x2,x7,x0⟩), (35,⟨x4,x4,x7,x0⟩), (35,⟨x3,x0,x8,x0⟩),
  (35,⟨x5,x0,x8,x0⟩), (35,⟨x9,x0,x8,x0⟩), (35,⟨xF,x3,x8,x0⟩), (35,⟨xF,x5,x8,x0⟩), (35,⟨x8,xB,x8,x0⟩), (35,⟨x8,xD,x8,x0⟩), (35,⟨xB,xF,x8,x0⟩), (35,⟨xD,xF,x8,x0⟩),
  (35,⟨x1,x0,x9,x0⟩), (35,⟨x8,x0,x9,x0⟩), (35,⟨x1,x0,xA,x0⟩), (35,⟨x4,x0,xA,x0⟩), (35,⟨xF,x1,xA,x0⟩), (35,⟨xF,x4,xA,x0⟩), (35,⟨x1,x1,xB,x0⟩), (35,⟨x8,x8,xB,x0⟩),
  (35,⟨x1,x0,xC,x0⟩), (35,⟨x2,x0,xC,x0⟩), (35,⟨xF,x1,xC,x0⟩), (35,⟨xF,x2,xC,x0⟩), (35,⟨x1,x1,xD,x0⟩), (35,⟨x8,x8,xD,x0⟩), (35,⟨x2,x2,xE,x0⟩), (35,⟨x4,x4,xE,x0⟩),
  (35,⟨xB,x1,xF,x0⟩), (35,⟨xD,x1,xF,x0⟩), (35,⟨x7,x2,xF,x0⟩), (35,⟨xE,x2,xF,x0⟩), (35,⟨x7,x4,xF,x0⟩), (35,⟨xE,x4,xF,x0⟩), (35,⟨xB,x8,xF,x0⟩), (35,⟨xD,x8,xF,x0⟩),
  (35,⟨xB,x1,x0,x1⟩), (35,⟨xD,x1,x0,x1⟩), (35,⟨x0,x9,x0,x1⟩), (35,⟨x0,xA,x0,x1⟩), (35,⟨xF,xB,x0,x1⟩), (35,⟨x0,xC,x0,x1⟩), (35,⟨xF,xD,x0,x1⟩), (35,⟨xA,xF,x0,x1⟩),
  (35,⟨xC,xF,x0,x1⟩), (35,⟨xB,x0,x1,x1⟩), (35,⟨xD,x0,x1,x1⟩), (35,⟨x0,xB,x1,x1⟩), (35,⟨x0,xD,x1,x1⟩), (35,⟨x0,x0,x9,x1⟩), (35,⟨x0,x0,xA,x1⟩), (35,⟨xF,x0,xB,x1⟩),
  (35,⟨x0,x1,xB,x1⟩), (35,⟨x0,x0,xC,x1⟩), (35,⟨xF,x0,xD,x1⟩), (35,⟨x0,x1,xD,x1⟩), (35,⟨xA,x0,xF,x1⟩), (35,⟨xC,x0,xF,x1⟩), (35,⟨x7,x2,x0,x2⟩), (35,⟨xE,x2,x0,x2⟩),
  (35,⟨x0,x5,x0,x2⟩), (35,⟨x0,x6,x0,x2⟩), (35,⟨xF,x7,x0,x2⟩), (35,⟨x0,xC,x0,x2⟩), (35,⟨xF,xE,x0,x2⟩), (35,⟨x5,xF,x0,x2⟩), (35,⟨xC,xF,x0,x2⟩), (35,⟨x7,x0,x2,x2⟩),
  (35,⟨xE,x0,x2,x2⟩), (35,⟨x0,x7,x2,x2⟩), (35,⟨x0,xE,x2,x2⟩), (35,⟨x0,x0,x5,x2⟩), (35,⟨x0,x0,x6,x2⟩), (35,⟨xF,x0,x7,x2⟩), (35,⟨x0,x2,x7,x2⟩), (35,⟨x0,x0,xC,x2⟩),
  (35,⟨xF,x0,xE,x2⟩), (35,⟨x0,x2,xE,x2⟩), (35,⟨x5,x0,xF,x2⟩), (35,⟨xC,x0,xF,x2⟩), (35,⟨x0,x4,x0,x3⟩), (35,⟨x0,x8,x0,x3⟩), (35,⟨x4,xF,x0,x3⟩), (35,⟨x8,xF,x0,x3⟩),
  (35,⟨x0,x0,x4,x3⟩), (35,⟨x0,x0,x8,x3⟩), (35,⟨x4,x0,xF,x3⟩), (35,⟨x8,x0,xF,x3⟩), (35,⟨x0,x3,x0,x4⟩), (35,⟨x7,x4,x0,x4⟩), (35,⟨xE,x4,x0,x4⟩), (35,⟨x0,x6,x0,x4⟩),
  (35,⟨xF,x7,x0,x4⟩), (35,⟨x0,xA,x0,x4⟩), (35,⟨xF,xE,x0,x4⟩), (35,⟨x3,xF,x0,x4⟩), (35,⟨xA,xF,x0,x4⟩), (35,⟨x0,x0,x3,x4⟩), (35,⟨x7,x0,x4,x4⟩), (35,⟨xE,x0,x4,x4⟩),
  (35,⟨x0,x7,x4,x4⟩), (35,⟨x0,xE,x4,x4⟩), (35,⟨x0,x0,x6,x4⟩), (35,⟨xF,x0,x7,x4⟩), (35,⟨x0,x4,x7,x4⟩), (35,⟨x0,x0,xA,x4⟩), (35,⟨xF,x0,xE,x4⟩), (35,⟨x0,x4,xE,x4⟩),
  (35,⟨x3,x0,xF,x4⟩), (35,⟨xA,x0,xF,x4⟩), (35,⟨x0,x2,x0,x5⟩), (35,⟨x0,x8,x0,x5⟩), (35,⟨x2,xF,x0,x5⟩), (35,⟨x8,xF,x0,x5⟩), (35,⟨x0,x0,x2,x5⟩), (35,⟨x0,x0,x8,x5⟩),
  (35,⟨x2,x0,xF,x5⟩), (35,⟨x8,x0,xF,x5⟩), (35,⟨x0,x2,x0,x6⟩), (35,⟨x0,x4,x0,x6⟩), (35,⟨x0,x0,x2,x6⟩), (35,⟨x0,x0,x4,x6⟩), (35,⟨x2,x2,x0,x7⟩), (35,⟨x4,x4,x0,x7⟩),
  (35,⟨x2,x0,x2,x7⟩), (35,⟨x0,xF,x2,x7⟩), (35,⟨x4,x0,x4,x7⟩), (35,⟨x0,xF,x4,x7⟩), (35,⟨x0,x2,xF,x7⟩), (35,⟨x0,x4,xF,x7⟩), (35,⟨x0,x3,x0,x8⟩), (35,⟨x0,x5,x0,x8⟩),
  (35,⟨xB,x8,x0,x8⟩), (35,⟨xD,x8,x0,x8⟩), (35,⟨x0,x9,x0,x8⟩), (35,⟨xF,xB,x0,x8⟩), (35,⟨xF,xD,x0,x8⟩), (35,⟨x3,xF,x0,x8⟩), (35,⟨x5,xF,x0,x8⟩), (35,⟨x0,x0,x3,x8⟩),
  (35,⟨x0,x0,x5,x8⟩), (35,⟨xB,x0,x8,x8⟩), (35,⟨xD,x0,x8,x8⟩), (35,⟨x0,xB,x8,x8⟩), (35,⟨x0,xD,x8,x8⟩), (35,⟨x0,x0,x9,x8⟩), (35,⟨xF,x0,xB,x8⟩), (35,⟨x0,x8,xB,x8⟩),
  (35,⟨xF,x0,xD,x8⟩), (35,⟨x0,x8,xD,x8⟩), (35,⟨x3,x0,xF,x8⟩), (35,⟨x5,x0,xF,x8⟩), (35,⟨x0,x1,x0,x9⟩), (35,⟨x0,x8,x0,x9⟩), (35,⟨x0,x0,x1,x9⟩), (35,⟨x0,x0,x8,x9⟩),
  (35,⟨x0,x1,x0,xA⟩), (35,⟨x0,x4,x0,xA⟩), (35,⟨x1,xF,x0,xA⟩), (35,⟨x4,xF,x0,xA⟩), (35,⟨x0,x0,x1,xA⟩), (35,⟨x0,x0,x4,xA⟩), (35,⟨x1,x0,xF,xA⟩), (35,⟨x4,x0,xF,xA⟩),
  (35,⟨x1,x1,x0,xB⟩), (35,⟨x8,x8,x0,xB⟩), (35,⟨x1,x0,x1,xB⟩), (35,⟨x0,xF,x1,xB⟩), (35,⟨x8,x0,x8,xB⟩), (35,⟨x0,xF,x8,xB⟩), (35,⟨x0,x1,xF,xB⟩), (35,⟨x0,x8,xF,xB⟩),
  (35,⟨x0,x1,x0,xC⟩), (35,⟨x0,x2,x0,xC⟩), (35,⟨x1,xF,x0,xC⟩), (35,⟨x2,xF,x0,xC⟩), (35,⟨x0,x0,x1,xC⟩), (35,⟨x0,x0,x2,xC⟩), (35,⟨x1,x0,xF,xC⟩), (35,⟨x2,x0,xF,xC⟩),
  (35,⟨x1,x1,x0,xD⟩), (35,⟨x8,x8,x0,xD⟩), (35,⟨x1,x0,x1,xD⟩), (35,⟨x0,xF,x1,xD⟩), (35,⟨x8,x0,x8,xD⟩), (35,⟨x0,xF,x8,xD⟩), (35,⟨x0,x1,xF,xD⟩), (35,⟨x0,x8,xF,xD⟩),
  (35,⟨x2,x2,x0,xE⟩), (35,⟨x4,x4,x0,xE⟩), (35,⟨x2,x0,x2,xE⟩), (35,⟨x0,xF,x2,xE⟩), (35,⟨x4,x0,x4,xE⟩), (35,⟨x0,xF,x4,xE⟩), (35,⟨x0,x2,xF,xE⟩), (35,⟨x0,x4,xF,xE⟩),
  (35,⟨x2,x7,x0,xF⟩), (35,⟨x4,x7,x0,xF⟩), (35,⟨x1,xB,x0,xF⟩), (35,⟨x8,xB,x0,xF⟩), (35,⟨x1,xD,x0,xF⟩), (35,⟨x8,xD,x0,xF⟩), (35,⟨x2,xE,x0,xF⟩), (35,⟨x4,xE,x0,xF⟩),
  (35,⟨x0,xA,x1,xF⟩), (35,⟨x0,xC,x1,xF⟩), (35,⟨x0,x5,x2,xF⟩), (35,⟨x0,xC,x2,xF⟩), (35,⟨x0,x4,x3,xF⟩), (35,⟨x0,x8,x3,xF⟩), (35,⟨x0,x3,x4,xF⟩), (35,⟨x0,xA,x4,xF⟩),
  (35,⟨x0,x2,x5,xF⟩), (35,⟨x0,x8,x5,xF⟩), (35,⟨x2,x0,x7,xF⟩), (35,⟨x4,x0,x7,xF⟩), (35,⟨x0,x3,x8,xF⟩), (35,⟨x0,x5,x8,xF⟩), (35,⟨x0,x1,xA,xF⟩), (35,⟨x0,x4,xA,xF⟩),
  (35,⟨x1,x0,xB,xF⟩), (35,⟨x8,x0,xB,xF⟩), (35,⟨x0,x1,xC,xF⟩), (35,⟨x0,x2,xC,xF⟩), (35,⟨x1,x0,xD,xF⟩), (35,⟨x8,x0,xD,xF⟩), (35,⟨x2,x0,xE,xF⟩), (35,⟨x4,x0,xE,xF⟩),
  (36,⟨xF,x1,x1,x0⟩), (36,⟨xB,x8,x1,x0⟩), (36,⟨xD,x8,x1,x0⟩), (36,⟨x8,xA,x1,x0⟩), (36,⟨x8,xC,x1,x0⟩), (36,⟨x0,xE,x1,x0⟩), (36,⟨xF,xE,x1,x0⟩), (36,⟨xF,x2,x2,x0⟩),
  (36,⟨x7,x4,x2,x0⟩), (36,⟨xE,x4,x2,x0⟩), (36,⟨x4,x5,x2,x0⟩), (36,⟨x4,xC,x2,x0⟩), (36,⟨x0,xD,x2,x0⟩), (36,⟨xF,xD,x2,x0⟩), (36,⟨x2,x4,x3,x0⟩), (36,⟨x1,x8,x3,x0⟩),
  (36,⟨x0,xC,x3,x0⟩), (36,⟨xF,xC,x3,x0⟩), (36,⟨x7,x2,x4,x0⟩), (36,⟨xE,x2,x4,x0⟩), (36,⟨x2,x3,x4,x0⟩), (36,⟨xF,x4,x4,x0⟩), (36,⟨x2,xA,x4,x0⟩), (36,⟨x0,xB,x4,x0⟩),
  (36,⟨xF,xB,x4,x0⟩), (36,⟨x4,x2,x5,x0⟩), (36,⟨x1,x8,x5,x0⟩), (36,⟨x0,xA,x5,x0⟩), (36,⟨xF,xA,x5,x0⟩), (36,⟨x0,x8,x7,x0⟩), (36,⟨xF,x8,x7,x0⟩), (36,⟨xB,x1,x8,x0⟩),
  (36,⟨xD,x1,x8,x0⟩), (36,⟨x1,x3,x8,x0⟩), (36,⟨x1,x5,x8,x0⟩), (36,⟨x0,x7,x8,x0⟩), (36,⟨xF,x7,x8,x0⟩), (36,⟨xF,x8,x8,x0⟩), (36,⟨x8,x1,xA,x0⟩), (36,⟨x2,x4,xA,x0⟩),
  (36,⟨x0,x5,xA,x0⟩), (36,⟨xF,x5,xA,x0⟩), (36,⟨x0,x4,xB,x0⟩), (36,⟨xF,x4,xB,x0⟩), (36,⟨x8,x1,xC,x0⟩), (36,⟨x4,x2,xC,x0⟩), (36,⟨x0,x3,xC,x0⟩), (36,⟨xF,x3,xC,x0⟩),
  (36,⟨x0,x2,xD,x0⟩), (36,⟨xF,x2,xD,x0⟩), (36,⟨x0,x1,xE,x0⟩), (36,⟨xF,x1,xE,x0⟩), (36,⟨xE,x0,x0,x1⟩), (36,⟨xA,x8,x0,x1⟩), (36,⟨xC,x8,x0,x1⟩), (36,⟨x8,xB,x0,x1⟩),
  (36,⟨x8,xD,x0,x1⟩), (36,⟨x1,xF,x0,x1⟩), (36,⟨xE,xF,x0,x1⟩), (36,⟨x9,x1,x1,x1⟩), (36,⟨xF,x3,x1,x1⟩), (36,⟨xF,x5,x1,x1⟩), (36,⟨x1,x9,x1,x1⟩), (36,⟨xB,xB,x1,x1⟩),
  (36,⟨xD,xD,x1,x1⟩), (36,⟨x3,xF,x1,x1⟩), (36,⟨x5,xF,x1,x1⟩), (36,⟨xF,x1,x3,x1⟩), (36,⟨x0,x8,x3,x1⟩), (36,⟨xF,x1,x5,x1⟩), (36,⟨x0,x8,x5,x1⟩), (36,⟨xA,x0,x8,x1⟩),
  (36,⟨xC,x0,x8,x1⟩), (36,⟨x0,x3,x8,x1⟩), (36,⟨x0,x5,x8,x1⟩), (36,⟨x1,x1,x9,x1⟩), (36,⟨x8,x0,xB,x1⟩), (36,⟨xB,x1,xB,x1⟩), (36,⟨x8,x0,xD,x1⟩), (36,⟨xD,x1,xD,x1⟩),
  (36,⟨x1,x0,xF,x1⟩), (36,⟨xE,x0,xF,x1⟩), (36,⟨x3,x1,xF,x1⟩), (36,⟨x5,x1,xF,x1⟩), (36,⟨xD,x0,x0,x2⟩), (36,⟨x5,x4,x0,x2⟩), (36,⟨xC,x4,x0,x2⟩), (36,⟨x4,x7,x0,x2⟩),
  (36,⟨x4,xE,x0,x2⟩), (36,⟨x2,xF,x0,x2⟩), (36,⟨xD,xF,x0,x2⟩), (36,⟨x6,x2,x2,x2⟩), (36,⟨xF,x3,x2,x2⟩), (36,⟨x2,x6,x2,x2⟩), (36,⟨x7,x7,x2,x2⟩), (36,⟨xF,xA,x2,x2⟩),
  (36,⟨xE,xE,x2,x2⟩), (36,⟨x3,xF,x2,x2⟩), (36,⟨xA,xF,x2,x2⟩), (36,⟨xF,x2,x3,x2⟩), (36,⟨x0,x4,x3,x2⟩), (36,⟨x5,x0,x4,x2⟩), (36,⟨xC,x0,x4,x2⟩), (36,⟨x0,x3,x4,x2⟩),
  (36,⟨x0,xA,x4,x2⟩), (36,⟨x2,x2,x6,x2⟩), (36,⟨x4,x0,x7,x2⟩), (36,⟨x7,x2,x7,x2⟩), (36,⟨xF,x2,xA,x2⟩), (36,⟨x0,x4,xA,x2⟩), (36,⟨x4,x0,xE,x2⟩), (36,⟨xE,x2,xE,x2⟩),
  (36,⟨x2,x0,xF,x2⟩), (36,⟨xD,x0,xF,x2⟩), (36,⟨x3,x2,xF,x2⟩), (36,⟨xA,x2,xF,x2⟩), (36,⟨xC,x0,x0,x3⟩), (36,⟨x8,x1,x0,x3⟩), (36,⟨x4,x2,x0,x3⟩), (36,⟨xC,xF,x0,x3⟩),
  (36,⟨x8,x0,x1,x3⟩), (36,⟨x1,xF,x1,x3⟩), (36,⟨x4,x0,x2,x3⟩), (36,⟨x2,xF,x2,x3⟩), (36,⟨x7,x3,x3,x3⟩), (36,⟨xB,x3,x3,x3⟩), (36,⟨x3,x7,x3,x3⟩), (36,⟨x3,xB,x3,x3⟩),
  (36,⟨x3,x3,x7,x3⟩), (36,⟨x3,x3,xB,x3⟩), (36,⟨xC,x0,xF,x3⟩), (36,⟨x1,x1,xF,x3⟩), (36,⟨x2,x2,xF,x3⟩), (36,⟨xB,x0,x0,x4⟩), (36,⟨x3,x2,x0,x4⟩), (36,⟨xA,x2,x0,x4⟩),
  (36,⟨x2,x7,x0,x4⟩), (36,⟨x2,xE,x0,x4⟩), (36,⟨x4,xF,x0,x4⟩), (36,⟨xB,xF,x0,x4⟩), (36,⟨x3,x0,x2,x4⟩), (36,⟨xA,x0,x2,x4⟩), (36,⟨x0,x5,x2,x4⟩), (36,⟨x0,xC,x2,x4⟩),
  (36,⟨x6,x4,x4,x4⟩), (36,⟨xF,x5,x4,x4⟩), (36,⟨x4,x6,x4,x4⟩), (36,⟨x7,x7,x4,x4⟩), (36,⟨xF,xC,x4,x4⟩), (36,⟨xE,xE,x4,x4⟩), (36,⟨x5,xF,x4,x4⟩), (36,⟨xC,xF,x4,x4⟩),
  (36,⟨x0,x2,x5,x4⟩), (36,⟨xF,x4,x5,x4⟩), (36,⟨x4,x4,x6,x4⟩), (36,⟨x2,x0,x7,x4⟩), (36,⟨x7,x4,x7,x4⟩), (36,⟨x0,x2,xC,x4⟩), (36,⟨xF,x4,xC,x4⟩), (36,⟨x2,x0,xE,x4⟩),
  (36,⟨xE,x4,xE,x4⟩), (36,⟨x4,x0,xF,x4⟩), (36,⟨xB,x0,xF,x4⟩), (36,⟨x5,x4,xF,x4⟩), (36,⟨xC,x4,xF,x4⟩), (36,⟨xA,x0,x0,x5⟩), (36,⟨x8,x1,x0,x5⟩), (36,⟨x2,x4,x0,x5⟩),
  (36,⟨xA,xF,x0,x5⟩), (36,⟨x8,x0,x1,x5⟩), (36,⟨x1,xF,x1,x5⟩), (36,⟨x2,x0,x4,x5⟩), (36,⟨x4,xF,x4,x5⟩), (36,⟨x7,x5,x5,x5⟩), (36,⟨xD,x5,x5,x5⟩), (36,⟨x5,x7,x5,x5⟩),
  (36,⟨x5,xD,x5,x5⟩), (36,⟨x5,x5,x7,x5⟩), (36,⟨x5,x5,xD,x5⟩), (36,⟨xA,x0,xF,x5⟩), (36,⟨x1,x1,xF,x5⟩), (36,⟨x4,x4,xF,x5⟩), (36,⟨x2,x2,x2,x6⟩), (36,⟨x4,x4,x4,x6⟩),
  (36,⟨x8,x0,x0,x7⟩), (36,⟨x8,xF,x0,x7⟩), (36,⟨x0,x4,x2,x7⟩), (36,⟨x2,x7,x2,x7⟩), (36,⟨x3,x3,x3,x7⟩), (36,⟨x0,x2,x4,x7⟩), (36,⟨x4,x7,x4,x7⟩), (36,⟨x5,x5,x5,x7⟩),
  (36,⟨x2,x2,x7,x7⟩), (36,⟨x4,x4,x7,x7⟩), (36,⟨xF,x7,x7,x7⟩), (36,⟨x7,xF,x7,x7⟩), (36,⟨x8,x0,xF,x7⟩), (36,⟨x7,x7,xF,x7⟩), (36,⟨x7,x0,x0,x8⟩), (36,⟨x3,x1,x0,x8⟩),
  (36,⟨x5,x1,x0,x8⟩), (36,⟨x1,xB,x0,x8⟩), (36,⟨x1,xD,x0,x8⟩), (36,⟨x7,xF,x0,x8⟩), (36,⟨x8,xF,x0,x8⟩), (36,⟨x3,x0,x1,x8⟩), (36,⟨x5,x0,x1,x8⟩), (36,⟨x0,xA,x1,x8⟩),
  (36,⟨x0,xC,x1,x8⟩), (36,⟨x9,x8,x8,x8⟩), (36,⟨x8,x9,x8,x8⟩), (36,⟨xF,xA,x8,x8⟩), (36,⟨xB,xB,x8,x8⟩), (36,⟨xF,xC,x8,x8⟩), (36,⟨xD,xD,x8,x8⟩), (36,⟨xA,xF,x8,x8⟩),
  (36,⟨xC,xF,x8,x8⟩), (36,⟨x8,x8,x9,x8⟩), (36,⟨x0,x1,xA,x8⟩), (36,⟨xF,x8,xA,x8⟩), (36,⟨x1,x0,xB,x8⟩), (36,⟨xB,x8,xB,x8⟩), (36,⟨x0,x1,xC,x8⟩), (36,⟨xF,x8,xC,x8⟩),
  (36,⟨x1,x0,xD,x8⟩), (36,⟨xD,x8,xD,x8⟩), (36,⟨x7,x0,xF,x8⟩), (36,⟨x8,x0,xF,x8⟩), (36,⟨xA,x8,xF,x8⟩), (36,⟨xC,x8,xF,x8⟩), (36,⟨x1,x1,x1,x9⟩), (36,⟨x8,x8,x8,x9⟩),
  (36,⟨x5,x0,x0,xA⟩), (36,⟨x4,x2,x0,xA⟩), (36,⟨x1,x8,x0,xA⟩), (36,⟨x5,xF,x0,xA⟩), (36,⟨x4,x0,x2,xA⟩), (36,⟨x2,xF,x2,xA⟩), (36,⟨x1,x0,x8,xA⟩), (36,⟨x8,xF,x8,xA⟩),
  (36,⟨xB,xA,xA,xA⟩), (36,⟨xE,xA,xA,xA⟩), (36,⟨xA,xB,xA,xA⟩), (36,⟨xA,xE,xA,xA⟩), (36,⟨xA,xA,xB,xA⟩), (36,⟨xA,xA,xE,xA⟩), (36,⟨x5,x0,xF,xA⟩), (36,⟨x2,x2,xF,xA⟩),
  (36,⟨x8,x8,xF,xA⟩), (36,⟨x4,x0,x0,xB⟩), (36,⟨x4,xF,x0,xB⟩), (36,⟨x0,x8,x1,xB⟩), (36,⟨x1,xB,x1,xB⟩), (36,⟨x3,x3,x3,xB⟩), (36,⟨x0,x1,x8,xB⟩), (36,⟨x8,xB,x8,xB⟩),
  (36,⟨xA,xA,xA,xB⟩), (36,⟨x1,x1,xB,xB⟩), (36,⟨x8,x8,xB,xB⟩), (36,⟨xF,xB,xB,xB⟩), (36,⟨xB,xF,xB,xB⟩), (36,⟨x4,x0,xF,xB⟩), (36,⟨xB,xB,xF,xB⟩), (36,⟨x3,x0,x0,xC⟩),
  (36,⟨x2,x4,x0,xC⟩), (36,⟨x1,x8,x0,xC⟩), (36,⟨x3,xF,x0,xC⟩), (36,⟨x2,x0,x4,xC⟩), (36,⟨x4,xF,x4,xC⟩), (36,⟨x1,x0,x8,xC⟩), (36,⟨x8,xF,x8,xC⟩), (36,⟨xD,xC,xC,xC⟩),
  (36,⟨xE,xC,xC,xC⟩), (36,⟨xC,xD,xC,xC⟩), (36,⟨xC,xE,xC,xC⟩), (36,⟨xC,xC,xD,xC⟩), (36,⟨xC,xC,xE,xC⟩), (36,⟨x3,x0,xF,xC⟩), (36,⟨x4,x4,xF,xC⟩), (36,⟨x8,x8,xF,xC⟩),
  (36,⟨x2,x0,x0,xD⟩), (36,⟨x2,xF,x0,xD⟩), (36,⟨x0,x8,x1,xD⟩), (36,⟨x1,xD,x1,xD⟩), (36,⟨x5,x5,x5,xD⟩), (36,⟨x0,x1,x8,xD⟩), (36,⟨x8,xD,x8,xD⟩), (36,⟨xC,xC,xC,xD⟩),
  (36,⟨x1,x1,xD,xD⟩), (36,⟨x8,x8,xD,xD⟩), (36,⟨xF,xD,xD,xD⟩), (36,⟨xD,xF,xD,xD⟩), (36,⟨x2,x0,xF,xD⟩), (36,⟨xD,xD,xF,xD⟩), (36,⟨x1,x0,x0,xE⟩), (36,⟨x1,xF,x0,xE⟩),
  (36,⟨x0,x4,x2,xE⟩), (36,⟨x2,xE,x2,xE⟩), (36,⟨x0,x2,x4,xE⟩), (36,⟨x4,xE,x4,xE⟩), (36,⟨xA,xA,xA,xE⟩), (36,⟨xC,xC,xC,xE⟩), (36,⟨x2,x2,xE,xE⟩), (36,⟨x4,x4,xE,xE⟩),
  (36,⟨xF,xE,xE,xE⟩), (36,⟨xE,xF,xE,xE⟩), (36,⟨x1,x0,xF,xE⟩), (36,⟨xE,xE,xF,xE⟩), (36,⟨x0,x1,x1,xF⟩), (36,⟨x1,x3,x1,xF⟩), (36,⟨x1,x5,x1,xF⟩), (36,⟨x0,xE,x1,xF⟩),
  (36,⟨x0,x2,x2,xF⟩), (36,⟨x2,x3,x2,xF⟩), (36,⟨x2,xA,x2,xF⟩), (36,⟨x0,xD,x2,xF⟩), (36,⟨x1,x1,x3,xF⟩), (36,⟨x2,x2,x3,xF⟩), (36,⟨x0,xC,x3,xF⟩), (36,⟨x0,x4,x4,xF⟩),
  (36,⟨x4,x5,x4,xF⟩), (36,⟨x0,xB,x4,xF⟩), (36,⟨x4,xC,x4,xF⟩), (36,⟨x1,x1,x5,xF⟩), (36,⟨x4,x4,x5,xF⟩), (36,⟨x0,xA,x5,xF⟩), (36,⟨x7,x7,x7,xF⟩), (36,⟨x0,x8,x7,xF⟩),
  (36,⟨x0,x7,x8,xF⟩), (36,⟨x0,x8,x8,xF⟩), (36,⟨x8,xA,x8,xF⟩), (36,⟨x8,xC,x8,xF⟩), (36,⟨x2,x2,xA,xF⟩), (36,⟨x0,x5,xA,xF⟩), (36,⟨x8,x8,xA,xF⟩), (36,⟨x0,x4,xB,xF⟩),
  (36,⟨xB,xB,xB,xF⟩), (36,⟨x0,x3,xC,xF⟩), (36,⟨x4,x4,xC,xF⟩), (36,⟨x8,x8,xC,xF⟩), (36,⟨x0,x2,xD,xF⟩), (36,⟨xD,xD,xD,xF⟩), (36,⟨x0,x1,xE,xF⟩), (36,⟨xE,xE,xE,xF⟩)
]

def k3_20_trie : Trie16 := Trie16.ofList k3_20_cands
private lemma k3_20_bb_0 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x0 = true := by decide
private lemma k3_20_bb_1 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x1 = true := by decide
private lemma k3_20_bb_2 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x2 = true := by decide
private lemma k3_20_bb_3 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x3 = true := by decide
private lemma k3_20_bb_4 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x4 = true := by decide
private lemma k3_20_bb_5 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x5 = true := by decide
private lemma k3_20_bb_6 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x6 = true := by decide
private lemma k3_20_bb_7 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x7 = true := by decide
private lemma k3_20_bb_8 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x8 = true := by decide
private lemma k3_20_bb_9 : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie x9 = true := by decide
private lemma k3_20_bb_A : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie xA = true := by decide
private lemma k3_20_bb_B : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie xB = true := by decide
private lemma k3_20_bb_C : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie xC = true := by decide
private lemma k3_20_bb_D : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie xD = true := by decide
private lemma k3_20_bb_E : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie xE = true := by decide
private lemma k3_20_bb_F : bbCheckQ0 k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_trie xF = true := by decide
lemma k3_20_cands_complete (g : Bits16) (hnc : isConst16 g = false) (hle : k3_20_W g ≤ 36) :
    ∃ w, (w, g) ∈ k3_20_cands := by
  apply bbCheckQ0_sound k3_20_ws0 k3_20_ws1 k3_20_ws2 k3_20_ws3 36 k3_20_cands ?_ g hnc hle
  intro q0; rcases q0 with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact k3_20_bb_0
  · exact k3_20_bb_8
  · exact k3_20_bb_4
  · exact k3_20_bb_C
  · exact k3_20_bb_2
  · exact k3_20_bb_A
  · exact k3_20_bb_6
  · exact k3_20_bb_E
  · exact k3_20_bb_1
  · exact k3_20_bb_9
  · exact k3_20_bb_5
  · exact k3_20_bb_D
  · exact k3_20_bb_3
  · exact k3_20_bb_B
  · exact k3_20_bb_7
  · exact k3_20_bb_F
lemma k3_20_cands_sorted : isSortedCand k3_20_cands = true := by decide
lemma k3_20_cands_W_ok : k3_20_cands.all (fun p => p.1 == k3_20_W p.2) = true := by decide
lemma k3_20_cands_mem_W {w : ℕ} {g : Bits16} (h : (w, g) ∈ k3_20_cands) : w = k3_20_W g := by
  have := List.all_eq_true.mp k3_20_cands_W_ok (w, g) h; simpa [beq_iff_eq] using this

def k3_20_reps : List Bits16 := [⟨x1,x0,x0,x0⟩, ⟨xF,xF,x0,x0⟩, ⟨xF,x0,xF,x0⟩, ⟨x1,x1,x0,x0⟩, ⟨x1,x0,x1,x0⟩, ⟨xF,x0,x0,x0⟩, ⟨xF,xF,xF,x0⟩, ⟨x1,x1,x1,x1⟩, ⟨x3,x0,x0,x0⟩, ⟨x5,x0,x0,x0⟩, ⟨x1,x1,x1,x0⟩, ⟨xF,xF,xF,x7⟩]
def k3_20_inRepsZ2 (g : Bits16) : Bool :=
  allQ4 fun f0 f1 f2 f3 =>
    let g1 := if f0 then flipBit0 g else g
    let g2 := if f1 then flipBit1 g1 else g1
    let g3 := if f2 then flipBit2 g2 else g2
    let g4 := if f3 then flipBit3 g3 else g3
    !(k3_20_reps.contains g4)
private lemma k3_20_z2_ok : checkAllSorted 20 (fun p => !(k3_20_inRepsZ2 p.2)) k3_20_cands = true := by decide
lemma k3_20_exists_z2_rep (g : Bits16) (hnc : isConst16 g = false) (hle : k3_20_W g ≤ 20) :
    ∃ f0 f1 f2 f3 : Bool,
      (let g1 := if f0 then flipBit0 g else g;
       let g2 := if f1 then flipBit1 g1 else g1;
       let g3 := if f2 then flipBit2 g2 else g2;
       if f3 then flipBit3 g3 else g3) ∈ k3_20_reps := by
  rcases k3_20_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k3_20_cands_mem_W hmem
  have hchk := checkAllSorted_sound k3_20_cands_sorted k3_20_z2_ok hmem (by dsimp; omega)
  simp only [Bool.not_eq_true'] at hchk
  by_contra hnone
  have hall : k3_20_inRepsZ2 g = true := by
    unfold k3_20_inRepsZ2
    have h4 : ∀ (P : Bool → Bool → Bool → Bool → Bool), (∀ a b c d, P a b c d = true) → allQ4 P = true := by
      intro P h; unfold allQ4 allQ3 allQ2 allQ1; simp only [h, Bool.and_self]
    exact h4 _ (fun f0 f1 f2 f3 => by
      dsimp only
      cases hc : k3_20_reps.contains _
      · rfl
      · exfalso; exact hnone ⟨f0, f1, f2, f3, List.contains_iff_mem.mp hc⟩)
  rw [hall] at hchk; cases hchk

private lemma k3_20_cands_ge_min : k3_20_cands.all (fun p => Nat.ble 12 p.1) = true := by decide
lemma k3_20_min_W (g : Bits16) (hnc : isConst16 g = false) (hle : k3_20_W g ≤ 20) : 12 ≤ k3_20_W g := by
  rcases k3_20_cands_complete g hnc (by omega) with ⟨w, hmem⟩
  have hw := k3_20_cands_mem_W hmem
  have hge := List.all_eq_true.mp k3_20_cands_ge_min (w, g) hmem
  simp only [Nat.ble_eq] at hge; omega

def k3_20_surp (g0 g1 g2 : Bits16) (F : Fin 40) : ℕ :=
  2 * faceSMin5 g0 g1 g2 constTrue16 constTrue16 F - k3_20_faceCharge5 g0 g1 g2 constTrue16 constTrue16 F

lemma k3_20_surp_f01_eq (g0 g1 g2 : Bits16) :
    (k3F01.map (k3_20_surp g0 g1 constFalse16)).sum = (k3F01.map (k3_20_surp g0 g1 g2)).sum := by
  simp only [k3F01, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k3_20_surp, faceSMin5, k3_20_faceCharge5]

lemma k3_20_lb_le (g0 g1 g2 : Bits16) :
    k3_20_W g0 + k3_20_W g1 + k3_20_W g2 +
      (k3F01.map (k3_20_surp g0 g1 constFalse16)).sum +
      (k3RestFaces.map (k3_20_surp g0 g1 g2)).sum ≤
      2 * totalSMin (mkG5 g0 g1 g2 constTrue16 constTrue16) := by
  set G := mkG5 g0 g1 g2 constTrue16 constTrue16
  have hfc_sum := k3_20_sum_faceCharge G
  have hfc_le : ∀ F : Fin 40, k3_20_faceCharge5 g0 g1 g2 constTrue16 constTrue16 F ≤ 2 * faceSMin5 g0 g1 g2 constTrue16 constTrue16 F := by
    intro F; rw [show faceSMin5 g0 g1 g2 constTrue16 constTrue16 F = faceSMin G F from faceSMin5_eq G F]
    exact k3_20_faceCharge_le G rfl rfl F
  have hlist : ((k3F01 ++ k3RestFaces).map (k3_20_surp g0 g1 g2)).sum ≤ ∑ F : Fin 40, k3_20_surp g0 g1 g2 F :=
    list_sum_le_finset_sum k3AllFaces_nodup
  rw [List.map_append, List.sum_append] at hlist
  rw [k3_20_surp_f01_eq g0 g1 g2]
  have h3 : (∑ F : Fin 40, k3_20_faceCharge5 g0 g1 g2 constTrue16 constTrue16 F) + (∑ F : Fin 40, k3_20_surp g0 g1 g2 F) = 2 * totalSMin G := by
    rw [← Finset.sum_add_distrib]; unfold totalSMin; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro F _
    have hle := hfc_le F; dsimp only [k3_20_surp]; rw [← faceSMin5_eq G F]; dsimp only [G, mkG5]; omega
  dsimp only [G, mkG5] at hfc_sum; omega

def k3_20_checkTriple (g0 g1 g2 : Bits16) (lb0 : ℕ) : Bool :=
  let lb := accSurplusTo 61 (k3_20_surp g0 g1 g2) k3RestFaces lb0
  Nat.ble 61 lb || Nat.ble 61 (lb + 2 * totalE5_5 g0 g1 g2 constTrue16 constTrue16)

lemma k3_20_checkTriple_sound (g0 g1 g2 : Bits16) (lb0 : ℕ)
    (hlb : lb0 ≤ k3_20_W g0 + k3_20_W g1 + k3_20_W g2 + (k3F01.map (k3_20_surp g0 g1 constFalse16)).sum)
    (h : k3_20_checkTriple g0 g1 g2 lb0 = true) :
    31 ≤ totalCoupledDefect (mkG5 g0 g1 g2 constTrue16 constTrue16) := by
  set G := mkG5 g0 g1 g2 constTrue16 constTrue16
  have hacc := accSurplusTo_le 61 (k3_20_surp g0 g1 g2) k3RestFaces lb0
  have hle : k3_20_W g0 + k3_20_W g1 + k3_20_W g2 + (k3F01.map (k3_20_surp g0 g1 constFalse16)).sum + (k3RestFaces.map (k3_20_surp g0 g1 g2)).sum ≤ 2 * totalSMin G := k3_20_lb_le g0 g1 g2
  have he5 : totalE5_5 g0 g1 g2 constTrue16 constTrue16 = totalE5 G := by
    simpa [G, mkG5] using totalE5_5_eq G
  unfold k3_20_checkTriple at h; simp only [Bool.or_eq_true, Nat.ble_eq] at h
  unfold totalCoupledDefect
  rcases h with h1 | h2 <;> omega

set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_0_c0 :
    checkAllSortedIdx 24 0 13 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨x1,x0,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨x1,x0,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_0_c1 :
    checkAllSortedIdx 24 13 2352 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨x1,x0,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨x1,x0,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
private lemma k3_20_rep_0_ok :
    checkAllSorted 24 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨x1,x0,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨x1,x0,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  refine checkAllSorted_of_idx (start := 0) (hi := 2352) (by decide) ?_
  exact checkAllSortedIdx_merge (k3_20_rep_0_c0) k3_20_rep_0_c1 (by omega) (by omega)
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_1_c0 :
    checkAllSortedIdx 24 0 8 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,xF,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_1_c1 :
    checkAllSortedIdx 24 8 9 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,xF,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_1_c2 :
    checkAllSortedIdx 24 9 19 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,xF,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_1_c3 :
    checkAllSortedIdx 24 19 20 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,xF,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_1_c4 :
    checkAllSortedIdx 24 20 2352 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,xF,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
private lemma k3_20_rep_1_ok :
    checkAllSorted 24 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,xF,x0,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,xF,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  refine checkAllSorted_of_idx (start := 0) (hi := 2352) (by decide) ?_
  exact checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (k3_20_rep_1_c0) k3_20_rep_1_c1 (by omega) (by omega)) k3_20_rep_1_c2 (by omega) (by omega)) k3_20_rep_1_c3 (by omega) (by omega)) k3_20_rep_1_c4 (by omega) (by omega)
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c0 :
    checkAllSortedIdx 24 0 1 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c1 :
    checkAllSortedIdx 24 1 2 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c2 :
    checkAllSortedIdx 24 2 3 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c3 :
    checkAllSortedIdx 24 3 4 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c4 :
    checkAllSortedIdx 24 4 9 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c5 :
    checkAllSortedIdx 24 9 10 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c6 :
    checkAllSortedIdx 24 10 11 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c7 :
    checkAllSortedIdx 24 11 12 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c8 :
    checkAllSortedIdx 24 12 13 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c9 :
    checkAllSortedIdx 24 13 18 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c10 :
    checkAllSortedIdx 24 18 26 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c11 :
    checkAllSortedIdx 24 26 51 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c12 :
    checkAllSortedIdx 24 51 147 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_2_c13 :
    checkAllSortedIdx 24 147 2352 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) 0 k3_20_cands = true := by
  decide
private lemma k3_20_rep_2_ok :
    checkAllSorted 24 (fun p1 => !Nat.ble 12 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,xF,x0⟩ p1.2 constFalse16) k3F01 (12 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  refine checkAllSorted_of_idx (start := 0) (hi := 2352) (by decide) ?_
  exact checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (checkAllSortedIdx_merge (k3_20_rep_2_c0) k3_20_rep_2_c1 (by omega) (by omega)) k3_20_rep_2_c2 (by omega) (by omega)) k3_20_rep_2_c3 (by omega) (by omega)) k3_20_rep_2_c4 (by omega) (by omega)) k3_20_rep_2_c5 (by omega) (by omega)) k3_20_rep_2_c6 (by omega) (by omega)) k3_20_rep_2_c7 (by omega) (by omega)) k3_20_rep_2_c8 (by omega) (by omega)) k3_20_rep_2_c9 (by omega) (by omega)) k3_20_rep_2_c10 (by omega) (by omega)) k3_20_rep_2_c11 (by omega) (by omega)) k3_20_rep_2_c12 (by omega) (by omega)) k3_20_rep_2_c13 (by omega) (by omega)
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_3_ok :
    checkAllSorted 22 (fun p1 => !Nat.ble 15 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨x1,x1,x0,x0⟩ p1.2 constFalse16) k3F01 (15 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨x1,x1,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_4_ok :
    checkAllSorted 22 (fun p1 => !Nat.ble 15 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨x1,x0,x1,x0⟩ p1.2 constFalse16) k3F01 (15 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨x1,x0,x1,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_5_ok :
    checkAllSorted 22 (fun p1 => !Nat.ble 16 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,x0,x0,x0⟩ p1.2 constFalse16) k3F01 (16 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,x0,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_6_ok :
    checkAllSorted 22 (fun p1 => !Nat.ble 16 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,xF,xF,x0⟩ p1.2 constFalse16) k3F01 (16 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,xF,xF,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_7_ok :
    checkAllSorted 22 (fun p1 => !Nat.ble 16 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨x1,x1,x1,x1⟩ p1.2 constFalse16) k3F01 (16 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨x1,x1,x1,x1⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_8_ok :
    checkAllSorted 21 (fun p1 => !Nat.ble 18 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨x3,x0,x0,x0⟩ p1.2 constFalse16) k3F01 (18 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨x3,x0,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_9_ok :
    checkAllSorted 21 (fun p1 => !Nat.ble 18 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨x5,x0,x0,x0⟩ p1.2 constFalse16) k3F01 (18 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨x5,x0,x0,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_10_ok :
    checkAllSorted 20 (fun p1 => !Nat.ble 20 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨x1,x1,x1,x0⟩ p1.2 constFalse16) k3F01 (20 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨x1,x1,x1,x0⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  decide
set_option maxHeartbeats 1000000 in
private lemma k3_20_rep_11_ok :
    checkAllSorted 20 (fun p1 => !Nat.ble 20 p1.1 || (let lb2 := accSurplusTo (61 - p1.1) (k3_20_surp ⟨xF,xF,xF,x7⟩ p1.2 constFalse16) k3F01 (20 + p1.1); Nat.ble 61 (lb2 + p1.1) || checkAllSorted (60 - lb2) (fun p2 => !Nat.ble p1.1 p2.1 || k3_20_checkTriple ⟨xF,xF,xF,x7⟩ p1.2 p2.2 (lb2 + p2.1)) k3_20_cands)) k3_20_cands = true := by
  decide

theorem case_k3_20_defect_ge_31 (G : Fin 5 → Bits16)
    (h0 : isConst16 (G 0) = false) (h1 : isConst16 (G 1) = false) (h2 : isConst16 (G 2) = false)
    (hc3 : G 3 = constTrue16) (hc4 : G 4 = constTrue16)
    (h01 : k3_20_W (G 0) ≤ k3_20_W (G 1)) (h12 : k3_20_W (G 1) ≤ k3_20_W (G 2)) :
    31 ≤ totalCoupledDefect G := by
  have hsum := k3_20_W_sum_le G hc3 hc4
  by_cases hbig : 61 ≤ k3_20_W (G 0) + k3_20_W (G 1) + k3_20_W (G 2)
  · unfold totalCoupledDefect; omega
  · have hle0 : k3_20_W (G 0) ≤ 20 := by omega
    rcases k3_20_exists_z2_rep (G 0) h0 hle0 with ⟨f0, f1, f2, f3, hrep⟩
    set G' := applyZ2 f0 f1 f2 f3 G
    rw [← totalCoupledDefect_applyZ2 f0 f1 f2 f3 G]
    change 31 ≤ totalCoupledDefect G'
    have hW_inv : ∀ p : Fin 5, k3_20_W (G' p) = k3_20_W (G p) :=
      applyZ2_inv f0 f1 f2 f3 G k3_20_W k3_20_W_flipBit0 k3_20_W_flipBit1 k3_20_W_flipBit2 k3_20_W_flipBit3
    have hnc_inv : ∀ p : Fin 5, isConst16 (G' p) = isConst16 (G p) :=
      applyZ2_inv f0 f1 f2 f3 G isConst16 isConst16_flipBit0 isConst16_flipBit1 isConst16_flipBit2 isConst16_flipBit3
    have hc3' : G' 3 = constTrue16 := applyZ2_constTrue f0 f1 f2 f3 G 3 hc3
    have hc4' : G' 4 = constTrue16 := applyZ2_constTrue f0 f1 f2 f3 G 4 hc4
    have hG'0 : G' 0 ∈ k3_20_reps := by dsimp only [G']; rw [applyZ2_zero]; exact hrep
    have hmin0 : 12 ≤ k3_20_W (G' 0) := by rw [hW_inv 0]; exact k3_20_min_W (G 0) h0 hle0
    have h01' : k3_20_W (G' 0) ≤ k3_20_W (G' 1) := by rw [hW_inv 0, hW_inv 1]; exact h01
    have h12' : k3_20_W (G' 1) ≤ k3_20_W (G' 2) := by rw [hW_inv 1, hW_inv 2]; exact h12
    have hsum' : k3_20_W (G' 0) + k3_20_W (G' 1) + k3_20_W (G' 2) ≤ 60 := by rw [hW_inv 0, hW_inv 1, hW_inv 2]; omega
    have hnc1' : isConst16 (G' 1) = false := by rw [hnc_inv 1]; exact h1
    have hnc2' : isConst16 (G' 2) = false := by rw [hnc_inv 2]; exact h2
    rcases k3_20_cands_complete (G' 1) hnc1' (by omega) with ⟨w1, hmem1⟩
    have hw1 := k3_20_cands_mem_W hmem1
    rcases k3_20_cands_complete (G' 2) hnc2' (by omega) with ⟨w2, hmem2⟩
    have hw2 := k3_20_cands_mem_W hmem2
    rw [← mkG5_eta G', hc3', hc4']
    simp only [k3_20_reps, List.mem_cons, List.not_mem_nil, or_false] at hG'0
    rcases hG'0 with hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0 | hG'0
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨x1,x0,x0,x0⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_0_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨x1,x0,x0,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨x1,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨x1,x0,x0,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨x1,x0,x0,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨xF,xF,x0,x0⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_1_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨xF,xF,x0,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨xF,xF,x0,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨xF,xF,x0,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨xF,xF,x0,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨xF,x0,xF,x0⟩ = 12 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_2_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 12 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨xF,x0,xF,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨xF,x0,xF,x0⟩ (G' 1) constFalse16) k3F01 (12 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨xF,x0,xF,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨xF,x0,xF,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨x1,x1,x0,x0⟩ = 15 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_3_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 15 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨x1,x1,x0,x0⟩ (G' 1) constFalse16) k3F01 (15 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨x1,x1,x0,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨x1,x1,x0,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨x1,x1,x0,x0⟩ (G' 1) constFalse16) k3F01 (15 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨x1,x1,x0,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨x1,x1,x0,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨x1,x0,x1,x0⟩ = 15 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_4_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 15 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨x1,x0,x1,x0⟩ (G' 1) constFalse16) k3F01 (15 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨x1,x0,x1,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨x1,x0,x1,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨x1,x0,x1,x0⟩ (G' 1) constFalse16) k3F01 (15 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨x1,x0,x1,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨x1,x0,x1,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨xF,x0,x0,x0⟩ = 16 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_5_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 16 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨xF,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (16 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨xF,x0,x0,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨xF,x0,x0,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨xF,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (16 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨xF,x0,x0,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨xF,x0,x0,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨xF,xF,xF,x0⟩ = 16 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_6_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 16 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨xF,xF,xF,x0⟩ (G' 1) constFalse16) k3F01 (16 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨xF,xF,xF,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨xF,xF,xF,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨xF,xF,xF,x0⟩ (G' 1) constFalse16) k3F01 (16 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨xF,xF,xF,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨xF,xF,xF,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨x1,x1,x1,x1⟩ = 16 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_7_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 16 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨x1,x1,x1,x1⟩ (G' 1) constFalse16) k3F01 (16 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨x1,x1,x1,x1⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨x1,x1,x1,x1⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨x1,x1,x1,x1⟩ (G' 1) constFalse16) k3F01 (16 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨x1,x1,x1,x1⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨x1,x1,x1,x1⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨x3,x0,x0,x0⟩ = 18 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_8_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 18 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨x3,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (18 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨x3,x0,x0,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨x3,x0,x0,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨x3,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (18 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨x3,x0,x0,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨x3,x0,x0,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨x5,x0,x0,x0⟩ = 18 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_9_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 18 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨x5,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (18 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨x5,x0,x0,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨x5,x0,x0,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨x5,x0,x0,x0⟩ (G' 1) constFalse16) k3F01 (18 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨x5,x0,x0,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨x5,x0,x0,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨x1,x1,x1,x0⟩ = 20 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_10_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 20 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨x1,x1,x1,x0⟩ (G' 1) constFalse16) k3F01 (20 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨x1,x1,x1,x0⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨x1,x1,x1,x0⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨x1,x1,x1,x0⟩ (G' 1) constFalse16) k3F01 (20 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨x1,x1,x1,x0⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨x1,x1,x1,x0⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3
    · rw [hG'0] at h01' hsum' ⊢
      have hw0_val : k3_20_W ⟨xF,xF,xF,x7⟩ = 20 := by decide
      rw [hw0_val] at h01' hsum'
      have hchk1 := checkAllSorted_sound k3_20_cands_sorted k3_20_rep_11_ok hmem1 (by dsimp; omega)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk1
      rcases hchk1 with hlt1 | hok1
      · exfalso; dsimp only at hlt1; have hle_t : Nat.ble 20 w1 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt1; cases hlt1
      · set lb2 := accSurplusTo (61 - w1) (k3_20_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16) k3F01 (20 + w1)
        have hlb2_le : lb2 ≤ k3_20_W ⟨xF,xF,xF,x7⟩ + k3_20_W (G' 1) + (k3F01.map (k3_20_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16)).sum := by
          have := accSurplusTo_le (61 - w1) (k3_20_surp ⟨xF,xF,xF,x7⟩ (G' 1) constFalse16) k3F01 (20 + w1); rw [hw0_val, ← hw1]; exact this
        have htot_le := k3_20_lb_le ⟨xF,xF,xF,x7⟩ (G' 1) (G' 2)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hok1
        rcases hok1 with hpre1 | hok2
        · unfold totalCoupledDefect; omega
        · by_cases hbig2 : 61 ≤ lb2 + w2
          · unfold totalCoupledDefect; omega
          · have hchk2 := checkAllSorted_sound k3_20_cands_sorted hok2 hmem2 (by dsimp; omega)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk2
            rcases hchk2 with hlt2 | hok3
            · exfalso; dsimp only at hlt2; have hle_t : Nat.ble w1 w2 = true := Nat.ble_eq.mpr (by omega); rw [hle_t] at hlt2; cases hlt2
            · exact k3_20_checkTriple_sound ⟨xF,xF,xF,x7⟩ (G' 1) (G' 2) (lb2 + w2) (by omega) hok3

end NashM5
