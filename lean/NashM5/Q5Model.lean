import NashM5.UpperBound271
import Mathlib.Tactic.FinCases

/-!
# Full `Q_5` Hypercube Model, `B_5` Symmetry Invariance, and Exact Type-A/B Coupling

Provides the fast `Bits16` / `N4` / `BTree` kernel primitives, `Trie16` membership soundness,
4-nibble branch-and-bound completeness (`bbCheckQ0`), sorted early-break (`checkAllSorted`),
early-exit surplus accumulation (`accSurplus`), exact `B_5` hypercube symmetry invariance,
and the sound game-theoretic model `ValidQ5Game` connecting arbitrary 5-player sign tables
directly to `sF`, `d_v`, and Type-A/Type-B square coupling (`parallel_triple_coupling_le_sum_slack`).
-/

namespace NashM5

/-! ### 0. Local Boolean Quantifiers (`allB1..allB12`) -/

def allQ1 (f : Bool → Bool) : Bool := f false && f true
def allQ2 (f : Bool → Bool → Bool) : Bool := allQ1 (f false) && allQ1 (f true)
def allQ3 (f : Bool → Bool → Bool → Bool) : Bool := allQ2 (f false) && allQ2 (f true)
def allQ4 (f : Bool → Bool → Bool → Bool → Bool) : Bool := allQ3 (f false) && allQ3 (f true)
def allQ5 (f : Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allQ4 (f false) && allQ4 (f true)
def allQ6 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allQ5 (f false) && allQ5 (f true)
def allQ7 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allQ6 (f false) && allQ6 (f true)
def allQ8 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allQ7 (f false) && allQ7 (f true)
def allQ9 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allQ8 (f false) && allQ8 (f true)
def allQ10 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allQ9 (f false) && allQ9 (f true)
def allQ11 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allQ10 (f false) && allQ10 (f true)
def allQ12 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allQ11 (f false) && allQ11 (f true)

lemma allQ1_ok {f} (h : allQ1 f = true) (b : Bool) : f b = true := by
  simp only [allQ1, Bool.and_eq_true] at h; cases b <;> [exact h.1; exact h.2]
lemma allQ2_ok {f} (h : allQ2 f = true) (b0 b1 : Bool) : f b0 b1 = true := by
  simp only [allQ2, Bool.and_eq_true] at h; cases b0 <;> [exact allQ1_ok h.1 b1; exact allQ1_ok h.2 b1]
lemma allQ3_ok {f} (h : allQ3 f = true) (b0 b1 b2 : Bool) : f b0 b1 b2 = true := by
  simp only [allQ3, Bool.and_eq_true] at h; cases b0 <;> [exact allQ2_ok h.1 b1 b2; exact allQ2_ok h.2 b1 b2]
lemma allQ4_ok {f} (h : allQ4 f = true) (b0 b1 b2 b3 : Bool) : f b0 b1 b2 b3 = true := by
  simp only [allQ4, Bool.and_eq_true] at h; cases b0 <;> [exact allQ3_ok h.1 b1 b2 b3; exact allQ3_ok h.2 b1 b2 b3]
lemma allQ5_ok {f} (h : allQ5 f = true) (b0 b1 b2 b3 b4 : Bool) : f b0 b1 b2 b3 b4 = true := by
  simp only [allQ5, Bool.and_eq_true] at h; cases b0 <;> [exact allQ4_ok h.1 b1 b2 b3 b4; exact allQ4_ok h.2 b1 b2 b3 b4]
lemma allQ6_ok {f} (h : allQ6 f = true) (b0 b1 b2 b3 b4 b5 : Bool) : f b0 b1 b2 b3 b4 b5 = true := by
  simp only [allQ6, Bool.and_eq_true] at h; cases b0 <;> [exact allQ5_ok h.1 b1 b2 b3 b4 b5; exact allQ5_ok h.2 b1 b2 b3 b4 b5]
lemma allQ7_ok {f} (h : allQ7 f = true) (b0 b1 b2 b3 b4 b5 b6 : Bool) : f b0 b1 b2 b3 b4 b5 b6 = true := by
  simp only [allQ7, Bool.and_eq_true] at h; cases b0 <;> [exact allQ6_ok h.1 b1 b2 b3 b4 b5 b6; exact allQ6_ok h.2 b1 b2 b3 b4 b5 b6]
lemma allQ8_ok {f} (h : allQ8 f = true) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : f b0 b1 b2 b3 b4 b5 b6 b7 = true := by
  simp only [allQ8, Bool.and_eq_true] at h; cases b0 <;> [exact allQ7_ok h.1 b1 b2 b3 b4 b5 b6 b7; exact allQ7_ok h.2 b1 b2 b3 b4 b5 b6 b7]
lemma allQ9_ok {f} (h : allQ9 f = true) (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : f b0 b1 b2 b3 b4 b5 b6 b7 b8 = true := by
  simp only [allQ9, Bool.and_eq_true] at h; cases b0 <;> [exact allQ8_ok h.1 b1 b2 b3 b4 b5 b6 b7 b8; exact allQ8_ok h.2 b1 b2 b3 b4 b5 b6 b7 b8]
lemma allQ10_ok {f} (h : allQ10 f = true) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = true := by
  simp only [allQ10, Bool.and_eq_true] at h; cases b0 <;> [exact allQ9_ok h.1 b1 b2 b3 b4 b5 b6 b7 b8 b9; exact allQ9_ok h.2 b1 b2 b3 b4 b5 b6 b7 b8 b9]
lemma allQ11_ok {f} (h : allQ11 f = true) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 = true := by
  simp only [allQ11, Bool.and_eq_true] at h; cases b0 <;> [exact allQ10_ok h.1 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10; exact allQ10_ok h.2 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10]
lemma allQ12_ok {f} (h : allQ12 f = true) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 = true := by
  simp only [allQ12, Bool.and_eq_true] at h; cases b0 <;> [exact allQ11_ok h.1 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11; exact allQ11_ok h.2 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11]

/-! ### 1. Fast 4-Nibble `Bits16` Representation -/

structure N4 where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def x0 : N4 := ⟨false, false, false, false⟩
def x1 : N4 := ⟨true,  false, false, false⟩
def x2 : N4 := ⟨false, true,  false, false⟩
def x3 : N4 := ⟨true,  true,  false, false⟩
def x4 : N4 := ⟨false, false, true,  false⟩
def x5 : N4 := ⟨true,  false, true,  false⟩
def x6 : N4 := ⟨false, true,  true,  false⟩
def x7 : N4 := ⟨true,  true,  true,  false⟩
def x8 : N4 := ⟨false, false, false, true⟩
def x9 : N4 := ⟨true,  false, false, true⟩
def xA : N4 := ⟨false, true,  false, true⟩
def xB : N4 := ⟨true,  true,  false, true⟩
def xC : N4 := ⟨false, false, true,  true⟩
def xD : N4 := ⟨true,  false, true,  true⟩
def xE : N4 := ⟨false, true,  true,  true⟩
def xF : N4 := ⟨true,  true,  true,  true⟩

@[inline] def allN4 (p : N4 → Bool) : Bool :=
  p x0 && p x1 && p x2 && p x3 && p x4 && p x5 && p x6 && p x7 &&
  p x8 && p x9 && p xA && p xB && p xC && p xD && p xE && p xF

lemma allN4_ok {p : N4 → Bool} (h : allN4 p = true) (q : N4) : p q = true := by
  rcases q with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [allN4, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, xA, xB, xC, xD, xE, xF]

structure Bits16 where
  q0 : N4
  q1 : N4
  q2 : N4
  q3 : N4
  deriving DecidableEq

def constFalse16 : Bits16 := ⟨x0, x0, x0, x0⟩
def constTrue16  : Bits16 := ⟨xF, xF, xF, xF⟩

@[inline] def isConst16 (g : Bits16) : Bool :=
  g == constFalse16 || g == constTrue16

@[inline] def N4.neg (n : N4) : N4 := ⟨!n.a, !n.b, !n.c, !n.d⟩
@[inline] def Bits16.neg (g : Bits16) : Bits16 := ⟨g.q0.neg, g.q1.neg, g.q2.neg, g.q3.neg⟩

@[inline] def N4.xorPar (n : N4) (odd : Bool) : N4 :=
  if odd then ⟨!n.a, n.b, n.c, !n.d⟩ else ⟨n.a, !n.b, !n.c, n.d⟩

/-- Converts between parity-twisted `g` and raw corner sign `σ` (`g_u = σ_u ⊕ parity(u)`). -/
@[inline] def Bits16.toRaw (g : Bits16) : Bits16 :=
  ⟨g.q0.xorPar false, g.q1.xorPar true, g.q2.xorPar true, g.q3.xorPar false⟩

lemma Bits16.toRaw_toRaw (g : Bits16) : g.toRaw.toRaw = g := by
  rcases g with ⟨⟨a0,b0,c0,d0⟩, ⟨a1,b1,c1,d1⟩, ⟨a2,b2,c2,d2⟩, ⟨a3,b3,c3,d3⟩⟩
  simp [Bits16.toRaw, N4.xorPar]

def Bits16.get (g : Bits16) : Fin 16 → Bool
  | ⟨0, _⟩  => g.q0.a | ⟨1, _⟩  => g.q0.b | ⟨2, _⟩  => g.q0.c | ⟨3, _⟩  => g.q0.d
  | ⟨4, _⟩  => g.q1.a | ⟨5, _⟩  => g.q1.b | ⟨6, _⟩  => g.q1.c | ⟨7, _⟩  => g.q1.d
  | ⟨8, _⟩  => g.q2.a | ⟨9, _⟩  => g.q2.b | ⟨10, _⟩ => g.q2.c | ⟨11, _⟩ => g.q2.d
  | ⟨12, _⟩ => g.q3.a | ⟨13, _⟩ => g.q3.b | ⟨14, _⟩ => g.q3.c | _ => g.q3.d

def Bits16.ofFn (f : Fin 16 → Bool) : Bits16 :=
  ⟨⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩, ⟨f 8, f 9, f 10, f 11⟩, ⟨f 12, f 13, f 14, f 15⟩⟩

lemma Bits16.get_ofFn (f : Fin 16 → Bool) : (Bits16.ofFn f).get = f := by
  funext i; fin_cases i <;> rfl

lemma Bits16.ofFn_get (g : Bits16) : Bits16.ofFn g.get = g := by
  rcases g with ⟨⟨_,_,_,_⟩, ⟨_,_,_,_⟩, ⟨_,_,_,_⟩, ⟨_,_,_,_⟩⟩; rfl

@[inline] def popN4 (n : N4) : ℕ :=
  (if n.a then 1 else 0) + (if n.b then 1 else 0) + (if n.c then 1 else 0) + (if n.d then 1 else 0)

@[inline] def pop16 (g : Bits16) : ℕ :=
  popN4 g.q0 + popN4 g.q1 + popN4 g.q2 + popN4 g.q3

lemma pop16_eq_popQ4 (g : Bits16) : pop16 g = popQ4 g.get := by
  unfold pop16 popN4 popQ4 Bits16.get; ring

lemma popN4_le_four (n : N4) : popN4 n ≤ 4 := by
  rcases n with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma popN4_eq_zero_iff (n : N4) : popN4 n = 0 ↔ n = x0 := by
  rcases n with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma popN4_eq_four_iff (n : N4) : popN4 n = 4 ↔ n = xF := by
  rcases n with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma isConst16_false_iff_pop (g : Bits16) :
    isConst16 g = false ↔ popQ4 g.get ≠ 0 ∧ popQ4 g.get ≠ 16 := by
  rw [← pop16_eq_popQ4]
  rcases g with ⟨q0, q1, q2, q3⟩
  have h0 := popN4_le_four q0; have h1 := popN4_le_four q1
  have h2 := popN4_le_four q2; have h3 := popN4_le_four q3
  unfold isConst16 constFalse16 constTrue16 pop16 at *
  constructor
  · intro hc
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
    refine ⟨fun hz => hc.1 ?_, fun h16 => hc.2 ?_⟩
    · have e0 := (popN4_eq_zero_iff q0).mp (by omega)
      have e1 := (popN4_eq_zero_iff q1).mp (by omega)
      have e2 := (popN4_eq_zero_iff q2).mp (by omega)
      have e3 := (popN4_eq_zero_iff q3).mp (by omega)
      rw [e0, e1, e2, e3]
    · have e0 := (popN4_eq_four_iff q0).mp (by omega)
      have e1 := (popN4_eq_four_iff q1).mp (by omega)
      have e2 := (popN4_eq_four_iff q2).mp (by omega)
      have e3 := (popN4_eq_four_iff q3).mp (by omega)
      rw [e0, e1, e2, e3]
  · intro ⟨h0', h16'⟩
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨fun heq => h0' ?_, fun heq => h16' ?_⟩
    · rcases Bits16.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩; decide
    · rcases Bits16.mk.inj heq with ⟨rfl, rfl, rfl, rfl⟩; decide

/-! ### 2. Depth-12 `BTree` for O(1) Kernel Lookup of `sMinBits` -/

inductive BTree
  | leaf (v : ℕ)
  | node (l r : BTree)

@[inline] def bstep (t : BTree) (b : Bool) : BTree :=
  match t with
  | .node l r => if b then r else l
  | .leaf v => .leaf v

@[inline] def bval : BTree → ℕ
  | .leaf v => v
  | .node _ _ => 0

@[inline] def bget12 (t : BTree) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bool) : ℕ :=
  bval (bstep (bstep (bstep (bstep (bstep (bstep (bstep (bstep (bstep (bstep (bstep (bstep t a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11)

private def bl2 (a b : ℕ) : BTree := .node (.leaf a) (.leaf b)
private def bl4 (a b c d : ℕ) : BTree := .node (bl2 a b) (bl2 c d)
private def bl16 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) : BTree :=
  .node (.node (bl4 v0 v1 v2 v3) (bl4 v4 v5 v6 v7))
        (.node (bl4 v8 v9 v10 v11) (bl4 v12 v13 v14 v15))

private def sm64_0 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9)) (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_1 : BTree := .node (.node (bl16 9 9 9 9 6 6 6 6 8 8 8 8 9 9 9 9) (bl16 9 9 9 9 6 6 6 6 8 8 8 8 9 9 9 9)) (.node (bl16 9 9 9 9 6 6 6 6 8 8 8 8 9 9 9 9) (bl16 9 9 9 9 6 6 6 6 8 8 8 8 9 9 9 9))
private def sm64_2 : BTree := .node (.node (bl16 9 9 9 9 8 8 8 8 6 6 6 6 9 9 9 9) (bl16 9 9 9 9 8 8 8 8 6 6 6 6 9 9 9 9)) (.node (bl16 9 9 9 9 8 8 8 8 6 6 6 6 9 9 9 9) (bl16 9 9 9 9 8 8 8 8 6 6 6 6 9 9 9 9))
private def sm64_3 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9)) (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_4 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 6 5 6 5 6 5 6 9 6 5 6 5 6 5 6)) (.node (bl16 9 5 9 9 9 9 5 9 9 5 9 9 9 9 5 9) (bl16 9 6 9 6 5 6 5 6 9 6 9 6 5 6 5 6))
private def sm64_5 : BTree := .node (.node (bl16 9 5 9 5 5 5 5 5 8 4 8 4 8 8 8 8) (bl16 9 6 9 6 5 6 5 6 8 5 8 5 8 9 8 9)) (.node (bl16 9 5 5 5 5 5 1 5 8 4 4 4 8 8 4 8) (bl16 9 6 9 6 5 6 5 6 8 5 8 5 8 9 8 9))
private def sm64_6 : BTree := .node (.node (bl16 9 9 9 9 8 8 8 8 6 6 6 6 9 9 9 9) (bl16 9 6 5 6 4 5 4 5 6 3 2 3 5 6 5 6)) (.node (bl16 9 5 9 9 8 8 4 8 6 2 6 6 9 9 5 9) (bl16 9 6 9 6 4 5 4 5 6 3 6 3 5 6 5 6))
private def sm64_7 : BTree := .node (.node (bl16 9 5 9 5 8 8 8 8 9 5 9 5 8 8 8 8) (bl16 9 6 9 6 8 9 8 9 9 6 9 6 8 9 8 9)) (.node (bl16 9 5 5 5 8 8 4 8 9 5 5 5 8 8 4 8) (bl16 9 6 9 6 8 9 8 9 9 6 9 6 8 9 8 9))
private def sm64_8 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 5 9 9 9 9 5 9 9 5 9 9 9 9 5 9)) (.node (bl16 6 5 6 5 6 5 6 9 6 5 6 5 6 5 6 9) (bl16 6 5 6 5 6 9 6 9 6 5 6 5 6 9 6 9))
private def sm64_9 : BTree := .node (.node (bl16 9 9 9 9 6 6 6 6 8 8 8 8 9 9 9 9) (bl16 9 5 9 9 6 6 2 6 8 4 8 8 9 9 5 9)) (.node (bl16 6 5 6 5 3 2 3 6 5 4 5 4 6 5 6 9) (bl16 6 5 6 5 3 6 3 6 5 4 5 4 6 9 6 9))
private def sm64_10 : BTree := .node (.node (bl16 8 8 8 8 4 8 4 8 5 5 5 5 5 9 5 9) (bl16 8 4 8 8 4 4 4 8 5 1 5 5 5 5 5 9)) (.node (bl16 9 8 9 8 5 8 5 8 6 5 6 5 6 9 6 9) (bl16 9 8 9 8 5 8 5 8 6 5 6 5 6 9 6 9))
private def sm64_11 : BTree := .node (.node (bl16 8 8 8 8 5 9 5 9 8 8 8 8 5 9 5 9) (bl16 8 4 8 8 5 5 5 9 8 4 8 8 5 5 5 9)) (.node (bl16 9 8 9 8 6 9 6 9 9 8 9 8 6 9 6 9) (bl16 9 8 9 8 6 9 6 9 9 8 9 8 6 9 6 9))
private def sm64_12 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 6 5 6 9 6 5 6 9 6 5 6 9 6 5 6)) (.node (bl16 6 5 6 9 6 5 6 9 6 5 6 9 6 5 6 9) (bl16 6 6 6 6 6 6 6 6 6 6 6 6 6 6 6 6))
private def sm64_13 : BTree := .node (.node (bl16 9 9 9 9 5 5 5 5 8 8 8 8 8 8 8 8) (bl16 9 6 9 14 9 6 5 6 8 5 8 9 16 9 8 9)) (.node (bl16 6 5 2 5 2 1 2 5 5 4 1 4 5 4 5 8) (bl16 6 6 6 6 6 6 6 6 5 5 5 5 9 9 9 9))
private def sm64_14 : BTree := .node (.node (bl16 8 8 8 8 8 8 8 8 5 5 5 5 9 9 9 9) (bl16 8 5 4 5 4 1 4 5 5 2 1 2 5 2 5 6)) (.node (bl16 9 8 9 16 9 8 5 8 6 5 6 9 14 9 6 9) (bl16 9 9 9 9 5 5 5 5 6 6 6 6 6 6 6 6))
private def sm64_15 : BTree := .node (.node (bl16 8 8 8 8 8 8 8 8 8 8 8 8 8 8 8 8) (bl16 8 5 8 9 8 5 8 9 8 5 8 9 8 5 8 9)) (.node (bl16 9 8 5 8 9 8 5 8 9 8 5 8 9 8 5 8) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_16 : BTree := .node (.node (bl16 9 9 6 6 9 9 6 6 8 8 9 9 8 8 9 9) (bl16 9 5 5 5 9 5 5 5 8 4 8 8 8 4 8 8)) (.node (bl16 9 9 6 6 9 9 6 6 8 8 9 9 8 8 9 9) (bl16 9 9 5 5 9 9 5 5 8 8 8 8 8 8 8 8))
private def sm64_17 : BTree := .node (.node (bl16 9 9 6 6 6 6 3 3 4 4 5 5 5 5 6 6) (bl16 9 9 5 9 6 6 2 6 8 4 8 8 9 5 9 9)) (.node (bl16 9 5 6 6 6 2 3 3 4 4 5 5 5 5 6 6) (bl16 9 9 9 9 6 6 6 6 8 8 8 8 9 9 9 9))
private def sm64_18 : BTree := .node (.node (bl16 9 9 6 6 8 8 5 5 5 5 6 6 8 8 9 9) (bl16 9 5 5 5 8 4 4 4 5 1 5 5 8 4 8 8)) (.node (bl16 9 9 6 6 8 8 5 5 5 5 6 6 8 8 9 9) (bl16 9 9 5 5 8 8 4 4 5 5 5 5 8 8 8 8))
private def sm64_19 : BTree := .node (.node (bl16 9 9 6 6 9 9 6 6 5 5 6 6 5 5 6 6) (bl16 9 9 5 9 9 9 5 9 9 5 9 9 9 5 9 9)) (.node (bl16 9 5 6 6 9 5 6 6 5 5 6 6 5 5 6 6) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_20 : BTree := .node (.node (bl16 9 9 6 6 9 9 6 6 8 8 9 9 8 8 9 9) (bl16 9 6 5 6 9 6 5 6 8 5 8 9 8 5 8 9)) (.node (bl16 9 5 6 6 9 9 2 6 8 4 9 9 8 8 5 9) (bl16 9 6 9 6 9 14 5 6 8 5 16 9 8 9 8 9))
private def sm64_21 : BTree := .node (.node (bl16 9 9 6 6 5 9 2 6 8 4 9 5 8 8 9 9) (bl16 9 6 5 6 5 6 1 6 8 1 8 5 8 5 8 9)) (.node (bl16 9 5 6 6 5 5 2 6 8 4 5 5 8 8 5 9) (bl16 9 6 9 6 5 6 5 6 8 5 8 5 8 9 8 9))
private def sm64_22 : BTree := .node (.node (bl16 9 9 6 6 8 8 5 5 5 5 6 6 8 8 9 9) (bl16 9 6 5 6 8 5 4 5 5 2 5 6 8 5 8 9)) (.node (bl16 9 5 6 6 8 8 1 5 5 1 6 6 8 8 5 9) (bl16 9 6 9 6 8 9 4 5 5 2 9 6 8 9 8 9))
private def sm64_23 : BTree := .node (.node (bl16 9 9 6 6 8 16 5 9 9 5 14 6 8 8 9 9) (bl16 9 6 5 6 8 9 4 9 9 2 9 6 8 5 8 9)) (.node (bl16 9 5 6 6 8 8 5 9 9 5 6 6 8 8 5 9) (bl16 9 6 9 6 8 9 8 9 9 6 9 6 8 9 8 9))
private def sm64_24 : BTree := .node (.node (bl16 9 9 6 6 9 9 6 6 8 8 9 9 8 8 9 9) (bl16 9 5 5 5 5 5 1 5 8 4 8 8 4 4 4 8)) (.node (bl16 6 5 3 2 6 5 3 6 5 4 6 5 5 4 6 9) (bl16 6 5 2 1 2 5 2 5 5 4 5 4 1 4 5 8))
private def sm64_25 : BTree := .node (.node (bl16 9 5 6 2 6 6 3 3 4 4 5 5 5 5 6 6) (bl16 9 5 5 5 6 6 2 6 8 4 8 8 5 5 5 9)) (.node (bl16 6 1 3 2 3 2 0 3 1 0 2 1 2 1 3 6) (bl16 6 5 6 5 3 6 3 6 5 4 5 4 2 5 6 9))
private def sm64_26 : BTree := .node (.node (bl16 8 8 5 5 4 8 1 5 4 4 5 5 4 8 5 9) (bl16 8 4 4 4 4 4 0 4 4 0 4 4 4 4 4 8)) (.node (bl16 9 8 6 5 5 8 2 5 5 4 6 5 5 8 6 9) (bl16 9 8 5 4 5 8 1 4 5 4 5 4 5 8 5 8))
private def sm64_27 : BTree := .node (.node (bl16 8 4 5 1 5 5 2 2 4 4 5 5 1 5 2 6) (bl16 8 4 4 4 5 5 1 5 8 4 8 8 5 5 5 9)) (.node (bl16 9 4 6 5 6 5 3 6 5 4 6 5 2 5 3 6) (bl16 9 8 9 8 6 9 6 9 9 8 9 8 6 9 6 9))
private def sm64_28 : BTree := .node (.node (bl16 9 9 6 6 9 9 6 6 8 8 9 9 8 8 9 9) (bl16 9 6 5 6 9 6 5 6 8 5 8 9 8 5 8 9)) (.node (bl16 6 5 3 6 6 5 3 6 5 4 6 9 5 4 6 9) (bl16 6 6 6 6 6 6 6 6 5 5 9 9 5 5 9 9))
private def sm64_29 : BTree := .node (.node (bl16 9 9 6 6 9 9 6 6 8 8 9 9 8 8 9 9) (bl16 9 6 5 6 9 6 5 6 8 5 8 9 8 5 8 9)) (.node (bl16 6 5 3 6 6 5 3 6 5 4 2 5 5 4 6 9) (bl16 6 6 6 6 6 6 6 6 5 5 5 5 5 5 9 9))
private def sm64_30 : BTree := .node (.node (bl16 8 8 5 5 8 8 5 5 4 4 5 5 8 8 9 9) (bl16 8 5 4 5 8 5 4 5 4 1 4 5 8 5 8 9)) (.node (bl16 9 8 6 9 9 8 2 5 5 4 6 9 9 8 6 9) (bl16 9 9 9 9 9 9 5 5 5 5 9 9 9 9 9 9))
private def sm64_31 : BTree := .node (.node (bl16 8 8 5 5 8 8 5 5 8 8 9 9 8 8 9 9) (bl16 8 5 4 5 8 5 4 5 8 5 8 9 8 5 8 9)) (.node (bl16 9 8 6 9 9 8 6 9 9 8 6 9 9 8 6 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_32 : BTree := .node (.node (bl16 9 9 8 8 9 9 8 8 6 6 9 9 6 6 9 9) (bl16 9 9 8 8 9 9 8 8 6 6 9 9 6 6 9 9)) (.node (bl16 8 8 4 8 8 8 4 8 5 5 5 9 5 5 5 9) (bl16 8 8 8 8 8 8 8 8 5 5 9 9 5 5 9 9))
private def sm64_33 : BTree := .node (.node (bl16 9 9 8 8 6 6 5 5 5 5 8 8 6 6 9 9) (bl16 9 9 8 8 6 6 5 5 5 5 8 8 6 6 9 9)) (.node (bl16 8 8 4 8 5 5 1 5 4 4 4 8 5 5 5 9) (bl16 8 8 8 8 5 5 5 5 4 4 8 8 5 5 9 9))
private def sm64_34 : BTree := .node (.node (bl16 6 6 5 5 5 5 4 4 3 3 6 6 6 6 9 9) (bl16 6 6 5 5 5 5 4 4 3 3 2 6 6 6 5 9)) (.node (bl16 9 9 5 9 8 8 4 8 6 2 6 6 9 5 9 9) (bl16 9 9 9 9 8 8 8 8 6 6 6 6 9 9 9 9))
private def sm64_35 : BTree := .node (.node (bl16 6 6 5 5 6 6 5 5 6 6 9 9 6 6 9 9) (bl16 6 6 5 5 6 6 5 5 6 6 5 9 6 6 5 9)) (.node (bl16 9 9 5 9 9 9 5 9 9 5 9 9 9 5 9 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_36 : BTree := .node (.node (bl16 9 9 8 8 9 9 8 8 6 6 9 9 6 6 9 9) (bl16 9 6 4 5 5 6 4 5 6 3 5 6 2 3 5 6)) (.node (bl16 8 4 4 4 8 8 4 8 5 1 5 5 5 5 5 9) (bl16 8 5 4 1 4 5 4 5 5 2 5 2 1 2 5 6))
private def sm64_37 : BTree := .node (.node (bl16 9 5 8 4 5 5 4 4 5 1 8 4 5 5 8 8) (bl16 9 6 8 5 5 6 4 5 5 2 8 5 5 6 8 9)) (.node (bl16 8 4 4 4 4 4 0 4 4 0 4 4 4 4 4 8) (bl16 8 5 8 5 4 5 4 5 4 1 8 5 4 5 8 9))
private def sm64_38 : BTree := .node (.node (bl16 6 6 5 5 5 5 4 4 3 3 6 6 2 6 5 9) (bl16 6 3 1 2 1 2 0 1 3 0 2 3 2 3 1 6)) (.node (bl16 9 5 5 5 8 8 4 8 6 2 6 6 5 5 5 9) (bl16 9 6 5 2 4 5 4 5 6 3 6 3 5 6 5 6))
private def sm64_39 : BTree := .node (.node (bl16 6 2 5 1 5 5 4 4 2 2 5 5 1 5 4 8) (bl16 6 3 5 2 5 6 4 5 6 3 5 6 5 6 4 9)) (.node (bl16 9 5 5 5 8 8 4 8 5 1 5 5 4 4 4 8) (bl16 9 6 9 6 8 9 8 9 9 6 9 6 8 9 8 9))
private def sm64_40 : BTree := .node (.node (bl16 9 9 8 8 9 9 8 8 6 6 9 9 6 6 9 9) (bl16 9 5 8 8 9 9 4 8 6 2 9 9 6 6 5 9)) (.node (bl16 9 8 5 8 9 8 5 8 6 5 6 9 6 5 6 9) (bl16 9 8 9 8 9 16 5 8 6 5 14 9 6 9 6 9))
private def sm64_41 : BTree := .node (.node (bl16 9 9 8 8 6 6 5 5 5 5 8 8 6 6 9 9) (bl16 9 5 8 8 6 6 1 5 5 1 8 8 6 6 5 9)) (.node (bl16 9 8 5 8 6 5 2 5 5 4 5 8 6 5 6 9) (bl16 9 8 9 8 6 9 2 5 5 4 9 8 6 9 6 9))
private def sm64_42 : BTree := .node (.node (bl16 9 9 8 8 5 9 4 8 6 2 9 5 6 6 9 9) (bl16 9 5 8 8 5 5 4 8 6 2 5 5 6 6 5 9)) (.node (bl16 9 8 5 8 5 8 1 8 6 1 6 5 6 5 6 9) (bl16 9 8 9 8 5 8 5 8 6 5 6 5 6 9 6 9))
private def sm64_43 : BTree := .node (.node (bl16 9 9 8 8 6 14 5 9 9 5 16 8 6 6 9 9) (bl16 9 5 8 8 6 6 5 9 9 5 8 8 6 6 5 9)) (.node (bl16 9 8 5 8 6 9 2 9 9 4 9 8 6 5 6 9) (bl16 9 8 9 8 6 9 6 9 9 8 9 8 6 9 6 9))
private def sm64_44 : BTree := .node (.node (bl16 9 9 8 8 9 9 8 8 6 6 9 9 6 6 9 9) (bl16 9 6 4 5 9 6 4 5 6 3 5 6 6 3 5 6)) (.node (bl16 9 8 5 8 9 8 5 8 6 5 6 9 6 5 6 9) (bl16 9 9 5 5 9 9 5 5 6 6 6 6 6 6 6 6))
private def sm64_45 : BTree := .node (.node (bl16 9 9 8 8 5 5 4 4 5 5 8 8 5 5 8 8) (bl16 9 6 8 9 9 6 4 5 5 2 8 9 9 6 8 9)) (.node (bl16 9 8 5 8 5 4 1 4 5 4 5 8 5 4 5 8) (bl16 9 9 9 9 9 9 5 5 5 5 9 9 9 9 9 9))
private def sm64_46 : BTree := .node (.node (bl16 9 9 8 8 9 9 8 8 6 6 9 9 6 6 9 9) (bl16 9 6 4 5 5 2 4 5 6 3 5 6 6 3 5 6)) (.node (bl16 9 8 5 8 9 8 5 8 6 5 6 9 6 5 6 9) (bl16 9 9 5 5 5 5 5 5 6 6 6 6 6 6 6 6))
private def sm64_47 : BTree := .node (.node (bl16 9 9 8 8 9 9 8 8 5 5 8 8 5 5 8 8) (bl16 9 6 8 9 9 6 8 9 9 6 8 9 9 6 8 9)) (.node (bl16 9 8 5 8 9 8 5 8 5 4 5 8 5 4 5 8) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_48 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 5 8 8 9 5 8 8 9 5 8 8 9 5 8 8)) (.node (bl16 8 8 5 9 8 8 5 9 8 8 5 9 8 8 5 9) (bl16 8 8 8 8 8 8 8 8 8 8 8 8 8 8 8 8))
private def sm64_49 : BTree := .node (.node (bl16 9 9 9 9 6 6 6 6 5 5 5 5 6 6 6 6) (bl16 9 9 8 16 6 6 5 9 9 5 8 8 14 6 9 9)) (.node (bl16 8 4 5 5 5 1 2 2 4 4 1 5 5 5 2 6) (bl16 8 8 8 8 5 5 5 5 8 8 8 8 9 9 9 9))
private def sm64_50 : BTree := .node (.node (bl16 6 6 6 6 5 5 5 5 6 6 6 6 9 9 9 9) (bl16 6 2 5 5 5 1 4 4 2 2 1 5 5 5 4 8)) (.node (bl16 9 9 6 14 8 8 5 9 9 5 6 6 16 8 9 9) (bl16 9 9 9 9 8 8 8 8 5 5 5 5 8 8 8 8))
private def sm64_51 : BTree := .node (.node (bl16 6 6 6 6 6 6 6 6 6 6 6 6 6 6 6 6) (bl16 6 6 5 9 6 6 5 9 6 6 5 9 6 6 5 9)) (.node (bl16 9 5 6 6 9 5 6 6 9 5 6 6 9 5 6 6) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_52 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 6 8 9 9 6 8 9 9 6 8 9 9 6 8 9)) (.node (bl16 8 4 5 5 8 8 5 9 8 4 5 5 8 8 5 9) (bl16 8 5 8 5 8 9 8 9 8 5 8 5 8 9 8 9))
private def sm64_53 : BTree := .node (.node (bl16 9 9 9 9 5 9 5 9 9 5 9 5 9 9 9 9) (bl16 9 6 8 9 5 6 4 9 9 2 8 5 9 6 8 9)) (.node (bl16 8 4 5 5 4 4 1 5 8 4 5 5 8 8 5 9) (bl16 8 5 8 5 4 5 4 5 8 5 8 5 8 9 8 9))
private def sm64_54 : BTree := .node (.node (bl16 6 6 6 6 5 5 5 5 6 6 6 6 5 9 5 9) (bl16 6 3 5 6 5 2 4 5 6 3 5 6 5 6 4 9)) (.node (bl16 9 5 6 6 8 8 5 9 9 5 6 6 8 8 5 9) (bl16 9 6 9 6 8 9 8 9 9 6 9 6 8 9 8 9))
private def sm64_55 : BTree := .node (.node (bl16 6 6 6 6 5 9 5 9 6 6 6 6 5 9 5 9) (bl16 6 3 5 6 5 6 4 9 6 3 5 6 5 6 4 9)) (.node (bl16 9 5 6 6 8 8 5 9 9 5 6 6 8 8 5 9) (bl16 9 6 9 6 8 9 8 9 9 6 9 6 8 9 8 9))
private def sm64_56 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 5 8 8 5 5 4 8 9 5 8 8 5 5 4 8)) (.node (bl16 9 8 6 9 9 8 6 9 9 8 6 9 9 8 6 9) (bl16 9 8 9 8 5 8 5 8 9 8 9 8 5 8 5 8))
private def sm64_57 : BTree := .node (.node (bl16 9 5 9 5 6 6 6 6 5 5 5 5 6 6 6 6) (bl16 9 5 8 8 6 6 5 9 9 5 8 8 6 6 5 9)) (.node (bl16 9 4 6 5 6 5 3 6 5 4 2 5 6 5 3 6) (bl16 9 8 9 8 6 9 6 9 9 8 9 8 6 9 6 9))
private def sm64_58 : BTree := .node (.node (bl16 9 9 9 9 5 9 5 9 9 5 9 5 9 9 9 9) (bl16 9 5 8 8 5 5 4 8 5 1 4 4 5 5 4 8)) (.node (bl16 9 8 6 9 5 8 2 9 9 4 6 5 9 8 6 9) (bl16 9 8 9 8 5 8 5 8 5 4 5 4 5 8 5 8))
private def sm64_59 : BTree := .node (.node (bl16 9 5 9 5 6 6 6 6 9 5 9 5 6 6 6 6) (bl16 9 5 8 8 6 6 5 9 9 5 8 8 6 6 5 9)) (.node (bl16 9 4 6 5 6 5 3 6 9 4 6 5 6 5 3 6) (bl16 9 8 9 8 6 9 6 9 9 8 9 8 6 9 6 9))
private def sm64_60 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 6 8 9 9 6 8 9 9 6 8 9 9 6 8 9)) (.node (bl16 9 8 6 9 9 8 6 9 9 8 6 9 9 8 6 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_61 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 6 8 9 9 6 8 9 9 6 8 9 9 6 8 9)) (.node (bl16 9 8 6 9 9 8 6 9 9 8 6 9 9 8 6 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_62 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 6 8 9 9 6 8 9 9 6 8 9 9 6 8 9)) (.node (bl16 9 8 6 9 9 8 6 9 9 8 6 9 9 8 6 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm64_63 : BTree := .node (.node (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9) (bl16 9 6 8 9 9 6 8 9 9 6 8 9 9 6 8 9)) (.node (bl16 9 8 6 9 9 8 6 9 9 8 6 9 9 8 6 9) (bl16 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9 9))
private def sm512_0 : BTree := (.node (.node (.node sm64_0 sm64_1) (.node sm64_2 sm64_3)) (.node (.node sm64_4 sm64_5) (.node sm64_6 sm64_7)))
private def sm512_1 : BTree := (.node (.node (.node sm64_8 sm64_9) (.node sm64_10 sm64_11)) (.node (.node sm64_12 sm64_13) (.node sm64_14 sm64_15)))
private def sm512_2 : BTree := (.node (.node (.node sm64_16 sm64_17) (.node sm64_18 sm64_19)) (.node (.node sm64_20 sm64_21) (.node sm64_22 sm64_23)))
private def sm512_3 : BTree := (.node (.node (.node sm64_24 sm64_25) (.node sm64_26 sm64_27)) (.node (.node sm64_28 sm64_29) (.node sm64_30 sm64_31)))
private def sm512_4 : BTree := (.node (.node (.node sm64_32 sm64_33) (.node sm64_34 sm64_35)) (.node (.node sm64_36 sm64_37) (.node sm64_38 sm64_39)))
private def sm512_5 : BTree := (.node (.node (.node sm64_40 sm64_41) (.node sm64_42 sm64_43)) (.node (.node sm64_44 sm64_45) (.node sm64_46 sm64_47)))
private def sm512_6 : BTree := (.node (.node (.node sm64_48 sm64_49) (.node sm64_50 sm64_51)) (.node (.node sm64_52 sm64_53) (.node sm64_54 sm64_55)))
private def sm512_7 : BTree := (.node (.node (.node sm64_56 sm64_57) (.node sm64_58 sm64_59)) (.node (.node sm64_60 sm64_61) (.node sm64_62 sm64_63)))
def sMinTree : BTree := (.node (.node (.node sm512_0 sm512_1) (.node sm512_2 sm512_3)) (.node (.node sm512_4 sm512_5) (.node sm512_6 sm512_7)))

private lemma sMinTree_bits_ok :
    allQ12 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =>
      bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 ==
      sMinBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) = true := by
  decide

theorem sMinTree_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =
    sMinBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok sMinTree_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simpa [beq_iff_eq] using h

/-! ### 3. `Q_3` Symmetry Invariance and 1-Constant Pareto Charges -/

private lemma q3_sym_bits_ok :
    allQ12 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =>
      let s := bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
      let a := isTypeABits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
      let b := isTypeBBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
      (bget12 sMinTree b4 b5 b6 b7 b0 b1 b2 b3 b8 b10 b9 b11 == s) &&
      (isTypeABits b4 b5 b6 b7 b0 b1 b2 b3 b8 b10 b9 b11 == a) &&
      (isTypeBBits b4 b5 b6 b7 b0 b1 b2 b3 b8 b10 b9 b11 == b) &&
      (bget12 sMinTree b0 b2 b1 b3 b8 b9 b10 b11 b4 b5 b6 b7 == s) &&
      (isTypeABits b0 b2 b1 b3 b8 b9 b10 b11 b4 b5 b6 b7 == a) &&
      (isTypeBBits b0 b2 b1 b3 b8 b9 b10 b11 b4 b5 b6 b7 == b) &&
      (bget12 sMinTree (!b0) (!b1) (!b2) (!b3) b6 b7 b4 b5 b10 b11 b8 b9 == s) &&
      (isTypeABits (!b0) (!b1) (!b2) (!b3) b6 b7 b4 b5 b10 b11 b8 b9 == a) &&
      (isTypeBBits (!b0) (!b1) (!b2) (!b3) b6 b7 b4 b5 b10 b11 b8 b9 == b)) = true := by
  decide

lemma q3_swap01_sMin (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    bget12 sMinTree b4 b5 b6 b7 b0 b1 b2 b3 b8 b10 b9 b11 =
    bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok q3_sym_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1

lemma q3_swap01_isTypeA (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    isTypeABits b4 b5 b6 b7 b0 b1 b2 b3 b8 b10 b9 b11 =
    isTypeABits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok q3_sym_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.2

lemma q3_swap01_isTypeB (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    isTypeBBits b4 b5 b6 b7 b0 b1 b2 b3 b8 b10 b9 b11 =
    isTypeBBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok q3_sym_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.2

lemma q3_swap12_sMin (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    bget12 sMinTree b0 b2 b1 b3 b8 b9 b10 b11 b4 b5 b6 b7 =
    bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok q3_sym_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2

lemma q3_swap12_isTypeA (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    isTypeABits b0 b2 b1 b3 b8 b9 b10 b11 b4 b5 b6 b7 =
    isTypeABits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok q3_sym_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2

lemma q3_swap12_isTypeB (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    isTypeBBits b0 b2 b1 b3 b8 b9 b10 b11 b4 b5 b6 b7 =
    isTypeBBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok q3_sym_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2

lemma q3_flip0_sMin (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    bget12 sMinTree (!b0) (!b1) (!b2) (!b3) b6 b7 b4 b5 b10 b11 b8 b9 =
    bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok q3_sym_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2

lemma q3_flip0_isTypeA (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    isTypeABits (!b0) (!b1) (!b2) (!b3) b6 b7 b4 b5 b10 b11 b8 b9 =
    isTypeABits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok q3_sym_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

lemma q3_flip0_isTypeB (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    isTypeBBits (!b0) (!b1) (!b2) (!b3) b6 b7 b4 b5 b10 b11 b8 b9 =
    isTypeBBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
  have h := allQ12_ok q3_sym_bits_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2

/-- Pareto-optimal 1-constant additive square charge for parity-twisted `Q_4` rows:
    `(c+, c-, w+, w-, e2, d2) = (0, 0, 3, 2, 1, 9)` when `c = true`, and `(0, 0, 2, 3, 1, 9)` when `c = false`. -/
@[inline] def sq1c (c : Bool) (g0 g1 g2 g3 : Bool) : ℕ :=
  let cnt := (if g0 then 1 else 0) + (if g1 then 1 else 0) +
             (if g2 then 1 else 0) + (if g3 then 1 else 0)
  if cnt == 0 || cnt == 4 then 0
  else if cnt == 3 then (if c then 3 else 2)
  else if cnt == 1 then (if c then 2 else 3)
  else if g0 == g3 then 9
  else 1

@[inline] def sq2cSame2 (c : Bool) (g0 g1 g2 g3 : Bool) : ℕ := 2 * sqTwoConstSame c g0 g1 g2 g3
@[inline] def sq2cDiff2 (g0 g1 g2 g3 : Bool) : ℕ := 2 * sqTwoConstDiff g0 g1 g2 g3

private lemma q3_1c_pos_ok :
    allQ8 (fun a0 a1 a2 a3 b0 b1 b2 b3 =>
      Nat.ble (sq1c true a0 a1 a2 a3 + sq1c true b0 b1 b2 b3)
              (2 * bget12 sMinTree true false false true a0 (!a1) (!a2) a3 b0 (!b1) (!b2) b3) &&
      Nat.ble (sq1c true a0 a1 a2 a3 + sq1c true b0 b1 b2 b3)
              (2 * bget12 sMinTree false true true false (!a0) a1 a2 (!a3) (!b0) b1 b2 (!b3))) = true := by
  decide

private lemma q3_1c_neg_ok :
    allQ8 (fun a0 a1 a2 a3 b0 b1 b2 b3 =>
      Nat.ble (sq1c false a0 a1 a2 a3 + sq1c false b0 b1 b2 b3)
              (2 * bget12 sMinTree false true true false a0 (!a1) (!a2) a3 b0 (!b1) (!b2) b3) &&
      Nat.ble (sq1c false a0 a1 a2 a3 + sq1c false b0 b1 b2 b3)
              (2 * bget12 sMinTree true false false true (!a0) a1 a2 (!a3) (!b0) b1 b2 (!b3))) = true := by
  decide

lemma q3_1c_bound_pos_even (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    sq1c true a0 a1 a2 a3 + sq1c true b0 b1 b2 b3 ≤
      2 * bget12 sMinTree true false false true a0 (!a1) (!a2) a3 b0 (!b1) (!b2) b3 := by
  have h := allQ8_ok q3_1c_pos_ok a0 a1 a2 a3 b0 b1 b2 b3
  simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.1

lemma q3_1c_bound_pos_odd (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    sq1c true a0 a1 a2 a3 + sq1c true b0 b1 b2 b3 ≤
      2 * bget12 sMinTree false true true false (!a0) a1 a2 (!a3) (!b0) b1 b2 (!b3) := by
  have h := allQ8_ok q3_1c_pos_ok a0 a1 a2 a3 b0 b1 b2 b3
  simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.2

lemma q3_1c_bound_neg_even (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    sq1c false a0 a1 a2 a3 + sq1c false b0 b1 b2 b3 ≤
      2 * bget12 sMinTree false true true false a0 (!a1) (!a2) a3 b0 (!b1) (!b2) b3 := by
  have h := allQ8_ok q3_1c_neg_ok a0 a1 a2 a3 b0 b1 b2 b3
  simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.1

lemma q3_1c_bound_neg_odd (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    sq1c false a0 a1 a2 a3 + sq1c false b0 b1 b2 b3 ≤
      2 * bget12 sMinTree true false false true (!a0) a1 a2 (!a3) (!b0) b1 b2 (!b3) := by
  have h := allQ8_ok q3_1c_neg_ok a0 a1 a2 a3 b0 b1 b2 b3
  simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.2

private lemma q3_2c_ok :
    allQ4 (fun a0 a1 a2 a3 =>
      Nat.ble (sq2cSame2 true a0 a1 a2 a3)
              (2 * bget12 sMinTree true false false true true false false true a0 (!a1) (!a2) a3) &&
      Nat.ble (sq2cSame2 true a0 a1 a2 a3)
              (2 * bget12 sMinTree false true true false false true true false (!a0) a1 a2 (!a3)) &&
      Nat.ble (sq2cSame2 false a0 a1 a2 a3)
              (2 * bget12 sMinTree false true true false false true true false a0 (!a1) (!a2) a3) &&
      Nat.ble (sq2cSame2 false a0 a1 a2 a3)
              (2 * bget12 sMinTree true false false true true false false true (!a0) a1 a2 (!a3)) &&
      Nat.ble (sq2cDiff2 a0 a1 a2 a3)
              (2 * bget12 sMinTree true false false true false true true false a0 (!a1) (!a2) a3) &&
      Nat.ble (sq2cDiff2 a0 a1 a2 a3)
              (2 * bget12 sMinTree false true true false true false false true (!a0) a1 a2 (!a3))) = true := by
  decide

lemma q3_2c_pos_even (a0 a1 a2 a3 : Bool) :
    sq2cSame2 true a0 a1 a2 a3 ≤
      2 * bget12 sMinTree true false false true true false false true a0 (!a1) (!a2) a3 := by
  have h := allQ4_ok q3_2c_ok a0 a1 a2 a3; simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.1.1.1.1.1

lemma q3_2c_pos_odd (a0 a1 a2 a3 : Bool) :
    sq2cSame2 true a0 a1 a2 a3 ≤
      2 * bget12 sMinTree false true true false false true true false (!a0) a1 a2 (!a3) := by
  have h := allQ4_ok q3_2c_ok a0 a1 a2 a3; simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.1.1.1.1.2

lemma q3_2c_neg_even (a0 a1 a2 a3 : Bool) :
    sq2cSame2 false a0 a1 a2 a3 ≤
      2 * bget12 sMinTree false true true false false true true false a0 (!a1) (!a2) a3 := by
  have h := allQ4_ok q3_2c_ok a0 a1 a2 a3; simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.1.1.1.2

lemma q3_2c_neg_odd (a0 a1 a2 a3 : Bool) :
    sq2cSame2 false a0 a1 a2 a3 ≤
      2 * bget12 sMinTree true false false true true false false true (!a0) a1 a2 (!a3) := by
  have h := allQ4_ok q3_2c_ok a0 a1 a2 a3; simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.1.1.2

lemma q3_2c_diff_even (a0 a1 a2 a3 : Bool) :
    sq2cDiff2 a0 a1 a2 a3 ≤
      2 * bget12 sMinTree true false false true false true true false a0 (!a1) (!a2) a3 := by
  have h := allQ4_ok q3_2c_ok a0 a1 a2 a3; simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.1.2

lemma q3_2c_diff_odd (a0 a1 a2 a3 : Bool) :
    sq2cDiff2 a0 a1 a2 a3 ≤
      2 * bget12 sMinTree false true true false true false false true (!a0) a1 a2 (!a3) := by
  have h := allQ4_ok q3_2c_ok a0 a1 a2 a3; simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact h.2

private lemma q3_0c_ok :
    allQ12 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =>
      Nat.ble (sqUniv2 b0 (!b1) (!b2) b3 + sqUniv2 b4 (!b5) (!b6) b7 + sqUniv2 b8 (!b9) (!b10) b11)
              (2 * bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11)) = true := by
  decide

lemma q3_0c_even (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool) :
    sqUniv2 a0 a1 a2 a3 + sqUniv2 b0 b1 b2 b3 + sqUniv2 c0 c1 c2 c3 ≤
      2 * bget12 sMinTree a0 (!a1) (!a2) a3 b0 (!b1) (!b2) b3 c0 (!c1) (!c2) c3 := by
  have h := allQ12_ok q3_0c_ok a0 (!a1) (!a2) a3 b0 (!b1) (!b2) b3 c0 (!c1) (!c2) c3
  simpa [Nat.ble_eq] using h

lemma q3_0c_odd (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool) :
    sqUniv2 a0 a1 a2 a3 + sqUniv2 b0 b1 b2 b3 + sqUniv2 c0 c1 c2 c3 ≤
      2 * bget12 sMinTree (!a0) a1 a2 (!a3) (!b0) b1 b2 (!b3) (!c0) c1 c2 (!c3) := by
  have h := allQ12_ok q3_0c_ok (!a0) a1 a2 (!a3) (!b0) b1 b2 (!b3) (!c0) c1 c2 (!c3)
  simp only [Nat.ble_eq, sqUniv2_not] at h
  simpa using h

lemma sqUniv2_swap12 (a b c d : Bool) : sqUniv2 a c b d = sqUniv2 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sq1c_swap12 (v a b c d : Bool) : sq1c v a c b d = sq1c v a b c d := by
  cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sq2cSame2_swap12 (v a b c d : Bool) : sq2cSame2 v a c b d = sq2cSame2 v a b c d := by
  cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sq2cDiff2_swap12 (a b c d : Bool) : sq2cDiff2 a c b d = sq2cDiff2 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ### 4. Depth-16 `Trie16`, 4-Nibble Branch-and-Bound Completeness, and Sorted Early-Break -/

inductive Trie16
  | empty
  | full
  | node (l r : Trie16)

@[inline] def tstep (t : Trie16) (b : Bool) : Trie16 :=
  match t with
  | .empty => .empty
  | .full => .full
  | .node l r => if b then r else l

def inTrie16 (t : Trie16) (g : Bits16) : Bool :=
  let t1 := tstep (tstep (tstep (tstep t g.q0.a) g.q0.b) g.q0.c) g.q0.d
  let t2 := tstep (tstep (tstep (tstep t1 g.q1.a) g.q1.b) g.q1.c) g.q1.d
  let t3 := tstep (tstep (tstep (tstep t2 g.q2.a) g.q2.b) g.q2.c) g.q2.d
  let t4 := tstep (tstep (tstep (tstep t3 g.q3.a) g.q3.b) g.q3.c) g.q3.d
  match t4 with | .full => true | _ => false

private def trieInsertBits : List Bool → Trie16 → Trie16
  | [], _ => .full
  | b :: bs, .empty =>
      if b then .node .empty (trieInsertBits bs .empty)
      else .node (trieInsertBits bs .empty) .empty
  | _, .full => .full
  | b :: bs, .node l r =>
      if b then .node l (trieInsertBits bs r)
      else .node (trieInsertBits bs l) r

private def bitsList16 (g : Bits16) : List Bool :=
  [g.q0.a, g.q0.b, g.q0.c, g.q0.d, g.q1.a, g.q1.b, g.q1.c, g.q1.d,
   g.q2.a, g.q2.b, g.q2.c, g.q2.d, g.q3.a, g.q3.b, g.q3.c, g.q3.d]

private def inTrieList : List Bool → Trie16 → Bool
  | [], .full => true
  | [], _ => false
  | _, .empty => false
  | _, .full => true
  | b :: bs, .node l r => inTrieList bs (if b then r else l)

private lemma inTrieList_empty (bs : List Bool) : inTrieList bs .empty = false := by
  cases bs <;> rfl

private lemma inTrieList_insert (bs cs : List Bool) (hlen : bs.length = cs.length) (t : Trie16) :
    inTrieList cs (trieInsertBits bs t) = true → cs = bs ∨ inTrieList cs t = true := by
  induction bs generalizing cs t with
  | nil =>
    cases cs with
    | nil => intro _; left; rfl
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases t with
      | full => intro _; right; rfl
      | empty =>
        cases b <;> cases c <;> simp only [trieInsertBits, inTrieList, Bool.false_eq_true, ↓reduceIte]
        · intro h; rcases ih cs hlen .empty h with rfl | h'
          · left; rfl
          · rw [inTrieList_empty] at h'; cases h'
        · intro h; rw [inTrieList_empty] at h; cases h
        · intro h; rw [inTrieList_empty] at h; cases h
        · intro h; rcases ih cs hlen .empty h with rfl | h'
          · left; rfl
          · rw [inTrieList_empty] at h'; cases h'
      | node l r =>
        cases b <;> cases c <;> simp only [trieInsertBits, inTrieList, Bool.false_eq_true, ↓reduceIte]
        · intro h; rcases ih cs hlen l h with rfl | h'
          · left; rfl
          · right; exact h'
        · intro h; right; exact h
        · intro h; right; exact h
        · intro h; rcases ih cs hlen r h with rfl | h'
          · left; rfl
          · right; exact h'

private lemma bitsList16_inj {x y : Bits16} (h : bitsList16 x = bitsList16 y) : x = y := by
  rcases x with ⟨⟨_,_,_,_⟩, ⟨_,_,_,_⟩, ⟨_,_,_,_⟩, ⟨_,_,_,_⟩⟩
  rcases y with ⟨⟨_,_,_,_⟩, ⟨_,_,_,_⟩, ⟨_,_,_,_⟩, ⟨_,_,_,_⟩⟩
  simp only [bitsList16, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private lemma inTrie16_eq (t : Trie16) (g : Bits16) :
    inTrie16 t g = inTrieList (bitsList16 g) t := by
  have step : ∀ (bs : List Bool) (b : Bool) (tr : Trie16),
      inTrieList bs (tstep tr b) = inTrieList (b :: bs) tr := by
    intro bs b tr; cases tr <;> cases bs <;> rfl
  have hnil : ∀ tr : Trie16, (match tr with | .full => true | _ => false) = inTrieList [] tr := by
    intro tr; cases tr <;> rfl
  unfold inTrie16 bitsList16
  dsimp only
  rw [hnil]
  simp only [step]

def Trie16.ofList : List (ℕ × Bits16) → Trie16
  | [] => .empty
  | (_, g) :: xs => trieInsertBits (bitsList16 g) (Trie16.ofList xs)

theorem mem_of_inTrie16_ofList (L : List (ℕ × Bits16)) (g : Bits16)
    (h : inTrie16 (Trie16.ofList L) g = true) : ∃ w, (w, g) ∈ L := by
  rw [inTrie16_eq] at h
  induction L with
  | nil => simp [Trie16.ofList, inTrieList_empty] at h
  | cons hd tl ih =>
    rcases hd with ⟨w0, g0⟩
    simp only [Trie16.ofList] at h
    rcases inTrieList_insert (bitsList16 g0) (bitsList16 g) rfl (Trie16.ofList tl) h with heq | htl
    · exact ⟨w0, by rw [bitsList16_inj heq]; simp⟩
    · rcases ih htl with ⟨w, hw⟩
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

def bbCheckQ0 (ws0 : N4 → ℕ) (ws1 : N4 → N4 → ℕ) (ws2 : N4 → N4 → ℕ)
    (ws3 : N4 → N4 → N4 → N4 → ℕ) (B : ℕ) (t : Trie16) (q0 : N4) : Bool :=
  let w0 := ws0 q0
  if Nat.ble (B + 1) w0 then true
  else allN4 fun q1 =>
    let w1 := w0 + ws1 q0 q1
    if Nat.ble (B + 1) w1 then true
    else allN4 fun q2 =>
      let w2 := w1 + ws2 q0 q2
      if Nat.ble (B + 1) w2 then true
      else allN4 fun q3 =>
        let w3 := w2 + ws3 q0 q1 q2 q3
        if Nat.ble (B + 1) w3 then true
        else isConst16 ⟨q0, q1, q2, q3⟩ || inTrie16 t ⟨q0, q1, q2, q3⟩

theorem bbCheckQ0_sound
    (ws0 : N4 → ℕ) (ws1 : N4 → N4 → ℕ) (ws2 : N4 → N4 → ℕ)
    (ws3 : N4 → N4 → N4 → N4 → ℕ) (B : ℕ) (L : List (ℕ × Bits16))
    (hall : ∀ q0 : N4, bbCheckQ0 ws0 ws1 ws2 ws3 B (Trie16.ofList L) q0 = true)
    (g : Bits16) (hnc : isConst16 g = false)
    (hle : ws0 g.q0 + ws1 g.q0 g.q1 + ws2 g.q0 g.q2 + ws3 g.q0 g.q1 g.q2 g.q3 ≤ B) :
    ∃ w, (w, g) ∈ L := by
  rcases g with ⟨q0, q1, q2, q3⟩
  dsimp only at hle
  have h0 := hall q0
  unfold bbCheckQ0 at h0
  dsimp only at h0
  split_ifs at h0 with hc0
  · simp only [Nat.ble_eq] at hc0; omega
  · have h1 := allN4_ok h0 q1
    split_ifs at h1 with hc1
    · simp only [Nat.ble_eq] at hc1; omega
    · have h2 := allN4_ok h1 q2
      split_ifs at h2 with hc2
      · simp only [Nat.ble_eq] at hc2; omega
      · have h3 := allN4_ok h2 q3
        split_ifs at h3 with hc3
        · simp only [Nat.ble_eq] at hc3; omega
        · simp only [hnc, Bool.false_or] at h3
          exact mem_of_inTrie16_ofList L ⟨q0, q1, q2, q3⟩ h3

def checkAllSorted (bound : ℕ) (P : ℕ × Bits16 → Bool) : List (ℕ × Bits16) → Bool
  | [] => true
  | x :: xs => if Nat.ble (bound + 1) x.1 then true else P x && checkAllSorted bound P xs

def isSortedCand : List (ℕ × Bits16) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => Nat.ble x.1 y.1 && isSortedCand (y :: rest)

lemma checkAllSorted_sound {bound : ℕ} {P : ℕ × Bits16 → Bool} {L : List (ℕ × Bits16)}
    (hsort : isSortedCand L = true) (hchk : checkAllSorted bound P L = true)
    {x : ℕ × Bits16} (hmem : x ∈ L) (hle : x.1 ≤ bound) : P x = true := by
  induction L with
  | nil => cases hmem
  | cons a tl ih =>
    unfold checkAllSorted at hchk
    by_cases ha : bound + 1 ≤ a.1
    · have hge : a.1 ≤ x.1 := by
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact le_refl _
        · clear ih hchk ha hle
          induction tl generalizing a with
          | nil => cases htl
          | cons b rest ih2 =>
            unfold isSortedCand at hsort
            simp only [Bool.and_eq_true, Nat.ble_eq] at hsort
            rcases List.mem_cons.mp htl with rfl | hrest
            · exact hsort.1
            · exact le_trans hsort.1 (ih2 b hsort.2 hrest)
      omega
    · have hble : Nat.ble (bound + 1) a.1 = false := by
        cases hb : Nat.ble (bound + 1) a.1
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) ha
      rw [hble] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hchk.1
      · have hsort_tl : isSortedCand tl = true := by
          cases tl with
          | nil => rfl
          | cons b rest =>
            unfold isSortedCand at hsort
            simp only [Bool.and_eq_true] at hsort
            exact hsort.2
        exact ih hsort_tl hchk.2 htl

/-! ### 5. Exact `Q_5` Hypercube Structure (`32` Vertices, `40` 3-Faces, `80` Squares, `10` Triples) -/

def faceRawBits (G : Fin 5 → Bits16) (F : Fin 40) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  let r0 := (G 0).toRaw; let r1 := (G 1).toRaw; let r2 := (G 2).toRaw
  let r3 := (G 3).toRaw; let r4 := (G 4).toRaw
  match F.val with

  | 0 => (r0.q0.a, r0.q1.a, r0.q2.a, r0.q3.a, r1.q0.a, r1.q1.a, r1.q2.a, r1.q3.a, r2.q0.a, r2.q1.a, r2.q2.a, r2.q3.a)
  | 1 => (r0.q0.c, r0.q1.c, r0.q2.c, r0.q3.c, r1.q0.c, r1.q1.c, r1.q2.c, r1.q3.c, r2.q0.c, r2.q1.c, r2.q2.c, r2.q3.c)
  | 2 => (r0.q0.b, r0.q1.b, r0.q2.b, r0.q3.b, r1.q0.b, r1.q1.b, r1.q2.b, r1.q3.b, r2.q0.b, r2.q1.b, r2.q2.b, r2.q3.b)
  | 3 => (r0.q0.d, r0.q1.d, r0.q2.d, r0.q3.d, r1.q0.d, r1.q1.d, r1.q2.d, r1.q3.d, r2.q0.d, r2.q1.d, r2.q2.d, r2.q3.d)
  | 4 => (r0.q0.a, r0.q0.c, r0.q2.a, r0.q2.c, r1.q0.a, r1.q0.c, r1.q2.a, r1.q2.c, r3.q0.a, r3.q1.a, r3.q2.a, r3.q3.a)
  | 5 => (r0.q1.a, r0.q1.c, r0.q3.a, r0.q3.c, r1.q1.a, r1.q1.c, r1.q3.a, r1.q3.c, r3.q0.c, r3.q1.c, r3.q2.c, r3.q3.c)
  | 6 => (r0.q0.b, r0.q0.d, r0.q2.b, r0.q2.d, r1.q0.b, r1.q0.d, r1.q2.b, r1.q2.d, r3.q0.b, r3.q1.b, r3.q2.b, r3.q3.b)
  | 7 => (r0.q1.b, r0.q1.d, r0.q3.b, r0.q3.d, r1.q1.b, r1.q1.d, r1.q3.b, r1.q3.d, r3.q0.d, r3.q1.d, r3.q2.d, r3.q3.d)
  | 8 => (r0.q0.a, r0.q0.b, r0.q2.a, r0.q2.b, r1.q0.a, r1.q0.b, r1.q2.a, r1.q2.b, r4.q0.a, r4.q1.a, r4.q2.a, r4.q3.a)
  | 9 => (r0.q1.a, r0.q1.b, r0.q3.a, r0.q3.b, r1.q1.a, r1.q1.b, r1.q3.a, r1.q3.b, r4.q0.c, r4.q1.c, r4.q2.c, r4.q3.c)
  | 10 => (r0.q0.c, r0.q0.d, r0.q2.c, r0.q2.d, r1.q0.c, r1.q0.d, r1.q2.c, r1.q2.d, r4.q0.b, r4.q1.b, r4.q2.b, r4.q3.b)
  | 11 => (r0.q1.c, r0.q1.d, r0.q3.c, r0.q3.d, r1.q1.c, r1.q1.d, r1.q3.c, r1.q3.d, r4.q0.d, r4.q1.d, r4.q2.d, r4.q3.d)
  | 12 => (r0.q0.a, r0.q0.c, r0.q1.a, r0.q1.c, r2.q0.a, r2.q0.c, r2.q2.a, r2.q2.c, r3.q0.a, r3.q0.c, r3.q2.a, r3.q2.c)
  | 13 => (r0.q2.a, r0.q2.c, r0.q3.a, r0.q3.c, r2.q1.a, r2.q1.c, r2.q3.a, r2.q3.c, r3.q1.a, r3.q1.c, r3.q3.a, r3.q3.c)
  | 14 => (r0.q0.b, r0.q0.d, r0.q1.b, r0.q1.d, r2.q0.b, r2.q0.d, r2.q2.b, r2.q2.d, r3.q0.b, r3.q0.d, r3.q2.b, r3.q2.d)
  | 15 => (r0.q2.b, r0.q2.d, r0.q3.b, r0.q3.d, r2.q1.b, r2.q1.d, r2.q3.b, r2.q3.d, r3.q1.b, r3.q1.d, r3.q3.b, r3.q3.d)
  | 16 => (r0.q0.a, r0.q0.b, r0.q1.a, r0.q1.b, r2.q0.a, r2.q0.b, r2.q2.a, r2.q2.b, r4.q0.a, r4.q0.c, r4.q2.a, r4.q2.c)
  | 17 => (r0.q2.a, r0.q2.b, r0.q3.a, r0.q3.b, r2.q1.a, r2.q1.b, r2.q3.a, r2.q3.b, r4.q1.a, r4.q1.c, r4.q3.a, r4.q3.c)
  | 18 => (r0.q0.c, r0.q0.d, r0.q1.c, r0.q1.d, r2.q0.c, r2.q0.d, r2.q2.c, r2.q2.d, r4.q0.b, r4.q0.d, r4.q2.b, r4.q2.d)
  | 19 => (r0.q2.c, r0.q2.d, r0.q3.c, r0.q3.d, r2.q1.c, r2.q1.d, r2.q3.c, r2.q3.d, r4.q1.b, r4.q1.d, r4.q3.b, r4.q3.d)
  | 20 => (r0.q0.a, r0.q0.b, r0.q0.c, r0.q0.d, r3.q0.a, r3.q0.b, r3.q2.a, r3.q2.b, r4.q0.a, r4.q0.b, r4.q2.a, r4.q2.b)
  | 21 => (r0.q2.a, r0.q2.b, r0.q2.c, r0.q2.d, r3.q1.a, r3.q1.b, r3.q3.a, r3.q3.b, r4.q1.a, r4.q1.b, r4.q3.a, r4.q3.b)
  | 22 => (r0.q1.a, r0.q1.b, r0.q1.c, r0.q1.d, r3.q0.c, r3.q0.d, r3.q2.c, r3.q2.d, r4.q0.c, r4.q0.d, r4.q2.c, r4.q2.d)
  | 23 => (r0.q3.a, r0.q3.b, r0.q3.c, r0.q3.d, r3.q1.c, r3.q1.d, r3.q3.c, r3.q3.d, r4.q1.c, r4.q1.d, r4.q3.c, r4.q3.d)
  | 24 => (r1.q0.a, r1.q0.c, r1.q1.a, r1.q1.c, r2.q0.a, r2.q0.c, r2.q1.a, r2.q1.c, r3.q0.a, r3.q0.c, r3.q1.a, r3.q1.c)
  | 25 => (r1.q2.a, r1.q2.c, r1.q3.a, r1.q3.c, r2.q2.a, r2.q2.c, r2.q3.a, r2.q3.c, r3.q2.a, r3.q2.c, r3.q3.a, r3.q3.c)
  | 26 => (r1.q0.b, r1.q0.d, r1.q1.b, r1.q1.d, r2.q0.b, r2.q0.d, r2.q1.b, r2.q1.d, r3.q0.b, r3.q0.d, r3.q1.b, r3.q1.d)
  | 27 => (r1.q2.b, r1.q2.d, r1.q3.b, r1.q3.d, r2.q2.b, r2.q2.d, r2.q3.b, r2.q3.d, r3.q2.b, r3.q2.d, r3.q3.b, r3.q3.d)
  | 28 => (r1.q0.a, r1.q0.b, r1.q1.a, r1.q1.b, r2.q0.a, r2.q0.b, r2.q1.a, r2.q1.b, r4.q0.a, r4.q0.c, r4.q1.a, r4.q1.c)
  | 29 => (r1.q2.a, r1.q2.b, r1.q3.a, r1.q3.b, r2.q2.a, r2.q2.b, r2.q3.a, r2.q3.b, r4.q2.a, r4.q2.c, r4.q3.a, r4.q3.c)
  | 30 => (r1.q0.c, r1.q0.d, r1.q1.c, r1.q1.d, r2.q0.c, r2.q0.d, r2.q1.c, r2.q1.d, r4.q0.b, r4.q0.d, r4.q1.b, r4.q1.d)
  | 31 => (r1.q2.c, r1.q2.d, r1.q3.c, r1.q3.d, r2.q2.c, r2.q2.d, r2.q3.c, r2.q3.d, r4.q2.b, r4.q2.d, r4.q3.b, r4.q3.d)
  | 32 => (r1.q0.a, r1.q0.b, r1.q0.c, r1.q0.d, r3.q0.a, r3.q0.b, r3.q1.a, r3.q1.b, r4.q0.a, r4.q0.b, r4.q1.a, r4.q1.b)
  | 33 => (r1.q2.a, r1.q2.b, r1.q2.c, r1.q2.d, r3.q2.a, r3.q2.b, r3.q3.a, r3.q3.b, r4.q2.a, r4.q2.b, r4.q3.a, r4.q3.b)
  | 34 => (r1.q1.a, r1.q1.b, r1.q1.c, r1.q1.d, r3.q0.c, r3.q0.d, r3.q1.c, r3.q1.d, r4.q0.c, r4.q0.d, r4.q1.c, r4.q1.d)
  | 35 => (r1.q3.a, r1.q3.b, r1.q3.c, r1.q3.d, r3.q2.c, r3.q2.d, r3.q3.c, r3.q3.d, r4.q2.c, r4.q2.d, r4.q3.c, r4.q3.d)
  | 36 => (r2.q0.a, r2.q0.b, r2.q0.c, r2.q0.d, r3.q0.a, r3.q0.b, r3.q0.c, r3.q0.d, r4.q0.a, r4.q0.b, r4.q0.c, r4.q0.d)
  | 37 => (r2.q2.a, r2.q2.b, r2.q2.c, r2.q2.d, r3.q2.a, r3.q2.b, r3.q2.c, r3.q2.d, r4.q2.a, r4.q2.b, r4.q2.c, r4.q2.d)
  | 38 => (r2.q1.a, r2.q1.b, r2.q1.c, r2.q1.d, r3.q1.a, r3.q1.b, r3.q1.c, r3.q1.d, r4.q1.a, r4.q1.b, r4.q1.c, r4.q1.d)
  | _ => (r2.q3.a, r2.q3.b, r2.q3.c, r2.q3.d, r3.q3.a, r3.q3.b, r3.q3.c, r3.q3.d, r4.q3.a, r4.q3.b, r4.q3.c, r4.q3.d)

@[inline] def faceSMin (G : Fin 5 → Bits16) (F : Fin 40) : ℕ :=
  let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := faceRawBits G F
  bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11

@[inline] def faceHF (G : Fin 5 → Bits16) (F : Fin 40) : ℕ :=
  let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := faceRawBits G F
  hFQ3Bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11

@[inline] def faceSqCode (G : Fin 5 → Bits16) (F : Fin 40) : ℕ :=
  let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := faceRawBits G F
  sqCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11

@[inline] def faceIsTypeA (G : Fin 5 → Bits16) (F : Fin 40) : Bool :=
  let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := faceRawBits G F
  isTypeABits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11

@[inline] def faceIsTypeB (G : Fin 5 → Bits16) (F : Fin 40) : Bool :=
  let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := faceRawBits G F
  isTypeBBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11

/-- Fast direct `faceSMin` on 5 `Bits16` arguments (zero `Fin 5` closure allocation). -/
def faceSMin5 (g0 g1 g2 g3 g4 : Bits16) (F : Fin 40) : ℕ :=
  let r0 := g0.toRaw; let r1 := g1.toRaw; let r2 := g2.toRaw
  let r3 := g3.toRaw; let r4 := g4.toRaw
  match F.val with

  | 0 => bget12 sMinTree r0.q0.a r0.q1.a r0.q2.a r0.q3.a r1.q0.a r1.q1.a r1.q2.a r1.q3.a r2.q0.a r2.q1.a r2.q2.a r2.q3.a
  | 1 => bget12 sMinTree r0.q0.c r0.q1.c r0.q2.c r0.q3.c r1.q0.c r1.q1.c r1.q2.c r1.q3.c r2.q0.c r2.q1.c r2.q2.c r2.q3.c
  | 2 => bget12 sMinTree r0.q0.b r0.q1.b r0.q2.b r0.q3.b r1.q0.b r1.q1.b r1.q2.b r1.q3.b r2.q0.b r2.q1.b r2.q2.b r2.q3.b
  | 3 => bget12 sMinTree r0.q0.d r0.q1.d r0.q2.d r0.q3.d r1.q0.d r1.q1.d r1.q2.d r1.q3.d r2.q0.d r2.q1.d r2.q2.d r2.q3.d
  | 4 => bget12 sMinTree r0.q0.a r0.q0.c r0.q2.a r0.q2.c r1.q0.a r1.q0.c r1.q2.a r1.q2.c r3.q0.a r3.q1.a r3.q2.a r3.q3.a
  | 5 => bget12 sMinTree r0.q1.a r0.q1.c r0.q3.a r0.q3.c r1.q1.a r1.q1.c r1.q3.a r1.q3.c r3.q0.c r3.q1.c r3.q2.c r3.q3.c
  | 6 => bget12 sMinTree r0.q0.b r0.q0.d r0.q2.b r0.q2.d r1.q0.b r1.q0.d r1.q2.b r1.q2.d r3.q0.b r3.q1.b r3.q2.b r3.q3.b
  | 7 => bget12 sMinTree r0.q1.b r0.q1.d r0.q3.b r0.q3.d r1.q1.b r1.q1.d r1.q3.b r1.q3.d r3.q0.d r3.q1.d r3.q2.d r3.q3.d
  | 8 => bget12 sMinTree r0.q0.a r0.q0.b r0.q2.a r0.q2.b r1.q0.a r1.q0.b r1.q2.a r1.q2.b r4.q0.a r4.q1.a r4.q2.a r4.q3.a
  | 9 => bget12 sMinTree r0.q1.a r0.q1.b r0.q3.a r0.q3.b r1.q1.a r1.q1.b r1.q3.a r1.q3.b r4.q0.c r4.q1.c r4.q2.c r4.q3.c
  | 10 => bget12 sMinTree r0.q0.c r0.q0.d r0.q2.c r0.q2.d r1.q0.c r1.q0.d r1.q2.c r1.q2.d r4.q0.b r4.q1.b r4.q2.b r4.q3.b
  | 11 => bget12 sMinTree r0.q1.c r0.q1.d r0.q3.c r0.q3.d r1.q1.c r1.q1.d r1.q3.c r1.q3.d r4.q0.d r4.q1.d r4.q2.d r4.q3.d
  | 12 => bget12 sMinTree r0.q0.a r0.q0.c r0.q1.a r0.q1.c r2.q0.a r2.q0.c r2.q2.a r2.q2.c r3.q0.a r3.q0.c r3.q2.a r3.q2.c
  | 13 => bget12 sMinTree r0.q2.a r0.q2.c r0.q3.a r0.q3.c r2.q1.a r2.q1.c r2.q3.a r2.q3.c r3.q1.a r3.q1.c r3.q3.a r3.q3.c
  | 14 => bget12 sMinTree r0.q0.b r0.q0.d r0.q1.b r0.q1.d r2.q0.b r2.q0.d r2.q2.b r2.q2.d r3.q0.b r3.q0.d r3.q2.b r3.q2.d
  | 15 => bget12 sMinTree r0.q2.b r0.q2.d r0.q3.b r0.q3.d r2.q1.b r2.q1.d r2.q3.b r2.q3.d r3.q1.b r3.q1.d r3.q3.b r3.q3.d
  | 16 => bget12 sMinTree r0.q0.a r0.q0.b r0.q1.a r0.q1.b r2.q0.a r2.q0.b r2.q2.a r2.q2.b r4.q0.a r4.q0.c r4.q2.a r4.q2.c
  | 17 => bget12 sMinTree r0.q2.a r0.q2.b r0.q3.a r0.q3.b r2.q1.a r2.q1.b r2.q3.a r2.q3.b r4.q1.a r4.q1.c r4.q3.a r4.q3.c
  | 18 => bget12 sMinTree r0.q0.c r0.q0.d r0.q1.c r0.q1.d r2.q0.c r2.q0.d r2.q2.c r2.q2.d r4.q0.b r4.q0.d r4.q2.b r4.q2.d
  | 19 => bget12 sMinTree r0.q2.c r0.q2.d r0.q3.c r0.q3.d r2.q1.c r2.q1.d r2.q3.c r2.q3.d r4.q1.b r4.q1.d r4.q3.b r4.q3.d
  | 20 => bget12 sMinTree r0.q0.a r0.q0.b r0.q0.c r0.q0.d r3.q0.a r3.q0.b r3.q2.a r3.q2.b r4.q0.a r4.q0.b r4.q2.a r4.q2.b
  | 21 => bget12 sMinTree r0.q2.a r0.q2.b r0.q2.c r0.q2.d r3.q1.a r3.q1.b r3.q3.a r3.q3.b r4.q1.a r4.q1.b r4.q3.a r4.q3.b
  | 22 => bget12 sMinTree r0.q1.a r0.q1.b r0.q1.c r0.q1.d r3.q0.c r3.q0.d r3.q2.c r3.q2.d r4.q0.c r4.q0.d r4.q2.c r4.q2.d
  | 23 => bget12 sMinTree r0.q3.a r0.q3.b r0.q3.c r0.q3.d r3.q1.c r3.q1.d r3.q3.c r3.q3.d r4.q1.c r4.q1.d r4.q3.c r4.q3.d
  | 24 => bget12 sMinTree r1.q0.a r1.q0.c r1.q1.a r1.q1.c r2.q0.a r2.q0.c r2.q1.a r2.q1.c r3.q0.a r3.q0.c r3.q1.a r3.q1.c
  | 25 => bget12 sMinTree r1.q2.a r1.q2.c r1.q3.a r1.q3.c r2.q2.a r2.q2.c r2.q3.a r2.q3.c r3.q2.a r3.q2.c r3.q3.a r3.q3.c
  | 26 => bget12 sMinTree r1.q0.b r1.q0.d r1.q1.b r1.q1.d r2.q0.b r2.q0.d r2.q1.b r2.q1.d r3.q0.b r3.q0.d r3.q1.b r3.q1.d
  | 27 => bget12 sMinTree r1.q2.b r1.q2.d r1.q3.b r1.q3.d r2.q2.b r2.q2.d r2.q3.b r2.q3.d r3.q2.b r3.q2.d r3.q3.b r3.q3.d
  | 28 => bget12 sMinTree r1.q0.a r1.q0.b r1.q1.a r1.q1.b r2.q0.a r2.q0.b r2.q1.a r2.q1.b r4.q0.a r4.q0.c r4.q1.a r4.q1.c
  | 29 => bget12 sMinTree r1.q2.a r1.q2.b r1.q3.a r1.q3.b r2.q2.a r2.q2.b r2.q3.a r2.q3.b r4.q2.a r4.q2.c r4.q3.a r4.q3.c
  | 30 => bget12 sMinTree r1.q0.c r1.q0.d r1.q1.c r1.q1.d r2.q0.c r2.q0.d r2.q1.c r2.q1.d r4.q0.b r4.q0.d r4.q1.b r4.q1.d
  | 31 => bget12 sMinTree r1.q2.c r1.q2.d r1.q3.c r1.q3.d r2.q2.c r2.q2.d r2.q3.c r2.q3.d r4.q2.b r4.q2.d r4.q3.b r4.q3.d
  | 32 => bget12 sMinTree r1.q0.a r1.q0.b r1.q0.c r1.q0.d r3.q0.a r3.q0.b r3.q1.a r3.q1.b r4.q0.a r4.q0.b r4.q1.a r4.q1.b
  | 33 => bget12 sMinTree r1.q2.a r1.q2.b r1.q2.c r1.q2.d r3.q2.a r3.q2.b r3.q3.a r3.q3.b r4.q2.a r4.q2.b r4.q3.a r4.q3.b
  | 34 => bget12 sMinTree r1.q1.a r1.q1.b r1.q1.c r1.q1.d r3.q0.c r3.q0.d r3.q1.c r3.q1.d r4.q0.c r4.q0.d r4.q1.c r4.q1.d
  | 35 => bget12 sMinTree r1.q3.a r1.q3.b r1.q3.c r1.q3.d r3.q2.c r3.q2.d r3.q3.c r3.q3.d r4.q2.c r4.q2.d r4.q3.c r4.q3.d
  | 36 => bget12 sMinTree r2.q0.a r2.q0.b r2.q0.c r2.q0.d r3.q0.a r3.q0.b r3.q0.c r3.q0.d r4.q0.a r4.q0.b r4.q0.c r4.q0.d
  | 37 => bget12 sMinTree r2.q2.a r2.q2.b r2.q2.c r2.q2.d r3.q2.a r3.q2.b r3.q2.c r3.q2.d r4.q2.a r4.q2.b r4.q2.c r4.q2.d
  | 38 => bget12 sMinTree r2.q1.a r2.q1.b r2.q1.c r2.q1.d r3.q1.a r3.q1.b r3.q1.c r3.q1.d r4.q1.a r4.q1.b r4.q1.c r4.q1.d
  | _ => bget12 sMinTree r2.q3.a r2.q3.b r2.q3.c r2.q3.d r3.q3.a r3.q3.b r3.q3.c r3.q3.d r4.q3.a r4.q3.b r4.q3.c r4.q3.d

lemma faceSMin5_eq (G : Fin 5 → Bits16) (F : Fin 40) :
    faceSMin5 (G 0) (G 1) (G 2) (G 3) (G 4) F = faceSMin G F := by
  fin_cases F <;> rfl

def totalSMin (G : Fin 5 → Bits16) : ℕ := ∑ F : Fin 40, faceSMin G F

def vertexDeg (G : Fin 5 → Bits16) (v : Fin 32) : ℕ :=
  let r0 := (G 0).toRaw; let r1 := (G 1).toRaw; let r2 := (G 2).toRaw
  let r3 := (G 3).toRaw; let r4 := (G 4).toRaw
  match v.val with

  | 0 => (if !r0.q0.a then 1 else 0) + (if !r1.q0.a then 1 else 0) + (if !r2.q0.a then 1 else 0) + (if !r3.q0.a then 1 else 0) + (if !r4.q0.a then 1 else 0)
  | 1 => (if !r0.q0.b then 1 else 0) + (if !r1.q0.b then 1 else 0) + (if !r2.q0.b then 1 else 0) + (if !r3.q0.b then 1 else 0) + (if r4.q0.a then 1 else 0)
  | 2 => (if !r0.q0.c then 1 else 0) + (if !r1.q0.c then 1 else 0) + (if !r2.q0.c then 1 else 0) + (if r3.q0.a then 1 else 0) + (if !r4.q0.b then 1 else 0)
  | 3 => (if !r0.q0.d then 1 else 0) + (if !r1.q0.d then 1 else 0) + (if !r2.q0.d then 1 else 0) + (if r3.q0.b then 1 else 0) + (if r4.q0.b then 1 else 0)
  | 4 => (if !r0.q1.a then 1 else 0) + (if !r1.q1.a then 1 else 0) + (if r2.q0.a then 1 else 0) + (if !r3.q0.c then 1 else 0) + (if !r4.q0.c then 1 else 0)
  | 5 => (if !r0.q1.b then 1 else 0) + (if !r1.q1.b then 1 else 0) + (if r2.q0.b then 1 else 0) + (if !r3.q0.d then 1 else 0) + (if r4.q0.c then 1 else 0)
  | 6 => (if !r0.q1.c then 1 else 0) + (if !r1.q1.c then 1 else 0) + (if r2.q0.c then 1 else 0) + (if r3.q0.c then 1 else 0) + (if !r4.q0.d then 1 else 0)
  | 7 => (if !r0.q1.d then 1 else 0) + (if !r1.q1.d then 1 else 0) + (if r2.q0.d then 1 else 0) + (if r3.q0.d then 1 else 0) + (if r4.q0.d then 1 else 0)
  | 8 => (if !r0.q2.a then 1 else 0) + (if r1.q0.a then 1 else 0) + (if !r2.q1.a then 1 else 0) + (if !r3.q1.a then 1 else 0) + (if !r4.q1.a then 1 else 0)
  | 9 => (if !r0.q2.b then 1 else 0) + (if r1.q0.b then 1 else 0) + (if !r2.q1.b then 1 else 0) + (if !r3.q1.b then 1 else 0) + (if r4.q1.a then 1 else 0)
  | 10 => (if !r0.q2.c then 1 else 0) + (if r1.q0.c then 1 else 0) + (if !r2.q1.c then 1 else 0) + (if r3.q1.a then 1 else 0) + (if !r4.q1.b then 1 else 0)
  | 11 => (if !r0.q2.d then 1 else 0) + (if r1.q0.d then 1 else 0) + (if !r2.q1.d then 1 else 0) + (if r3.q1.b then 1 else 0) + (if r4.q1.b then 1 else 0)
  | 12 => (if !r0.q3.a then 1 else 0) + (if r1.q1.a then 1 else 0) + (if r2.q1.a then 1 else 0) + (if !r3.q1.c then 1 else 0) + (if !r4.q1.c then 1 else 0)
  | 13 => (if !r0.q3.b then 1 else 0) + (if r1.q1.b then 1 else 0) + (if r2.q1.b then 1 else 0) + (if !r3.q1.d then 1 else 0) + (if r4.q1.c then 1 else 0)
  | 14 => (if !r0.q3.c then 1 else 0) + (if r1.q1.c then 1 else 0) + (if r2.q1.c then 1 else 0) + (if r3.q1.c then 1 else 0) + (if !r4.q1.d then 1 else 0)
  | 15 => (if !r0.q3.d then 1 else 0) + (if r1.q1.d then 1 else 0) + (if r2.q1.d then 1 else 0) + (if r3.q1.d then 1 else 0) + (if r4.q1.d then 1 else 0)
  | 16 => (if r0.q0.a then 1 else 0) + (if !r1.q2.a then 1 else 0) + (if !r2.q2.a then 1 else 0) + (if !r3.q2.a then 1 else 0) + (if !r4.q2.a then 1 else 0)
  | 17 => (if r0.q0.b then 1 else 0) + (if !r1.q2.b then 1 else 0) + (if !r2.q2.b then 1 else 0) + (if !r3.q2.b then 1 else 0) + (if r4.q2.a then 1 else 0)
  | 18 => (if r0.q0.c then 1 else 0) + (if !r1.q2.c then 1 else 0) + (if !r2.q2.c then 1 else 0) + (if r3.q2.a then 1 else 0) + (if !r4.q2.b then 1 else 0)
  | 19 => (if r0.q0.d then 1 else 0) + (if !r1.q2.d then 1 else 0) + (if !r2.q2.d then 1 else 0) + (if r3.q2.b then 1 else 0) + (if r4.q2.b then 1 else 0)
  | 20 => (if r0.q1.a then 1 else 0) + (if !r1.q3.a then 1 else 0) + (if r2.q2.a then 1 else 0) + (if !r3.q2.c then 1 else 0) + (if !r4.q2.c then 1 else 0)
  | 21 => (if r0.q1.b then 1 else 0) + (if !r1.q3.b then 1 else 0) + (if r2.q2.b then 1 else 0) + (if !r3.q2.d then 1 else 0) + (if r4.q2.c then 1 else 0)
  | 22 => (if r0.q1.c then 1 else 0) + (if !r1.q3.c then 1 else 0) + (if r2.q2.c then 1 else 0) + (if r3.q2.c then 1 else 0) + (if !r4.q2.d then 1 else 0)
  | 23 => (if r0.q1.d then 1 else 0) + (if !r1.q3.d then 1 else 0) + (if r2.q2.d then 1 else 0) + (if r3.q2.d then 1 else 0) + (if r4.q2.d then 1 else 0)
  | 24 => (if r0.q2.a then 1 else 0) + (if r1.q2.a then 1 else 0) + (if !r2.q3.a then 1 else 0) + (if !r3.q3.a then 1 else 0) + (if !r4.q3.a then 1 else 0)
  | 25 => (if r0.q2.b then 1 else 0) + (if r1.q2.b then 1 else 0) + (if !r2.q3.b then 1 else 0) + (if !r3.q3.b then 1 else 0) + (if r4.q3.a then 1 else 0)
  | 26 => (if r0.q2.c then 1 else 0) + (if r1.q2.c then 1 else 0) + (if !r2.q3.c then 1 else 0) + (if r3.q3.a then 1 else 0) + (if !r4.q3.b then 1 else 0)
  | 27 => (if r0.q2.d then 1 else 0) + (if r1.q2.d then 1 else 0) + (if !r2.q3.d then 1 else 0) + (if r3.q3.b then 1 else 0) + (if r4.q3.b then 1 else 0)
  | 28 => (if r0.q3.a then 1 else 0) + (if r1.q3.a then 1 else 0) + (if r2.q3.a then 1 else 0) + (if !r3.q3.c then 1 else 0) + (if !r4.q3.c then 1 else 0)
  | 29 => (if r0.q3.b then 1 else 0) + (if r1.q3.b then 1 else 0) + (if r2.q3.b then 1 else 0) + (if !r3.q3.d then 1 else 0) + (if r4.q3.c then 1 else 0)
  | 30 => (if r0.q3.c then 1 else 0) + (if r1.q3.c then 1 else 0) + (if r2.q3.c then 1 else 0) + (if r3.q3.c then 1 else 0) + (if !r4.q3.d then 1 else 0)
  | _ => (if r0.q3.d then 1 else 0) + (if r1.q3.d then 1 else 0) + (if r2.q3.d then 1 else 0) + (if r3.q3.d then 1 else 0) + (if r4.q3.d then 1 else 0)

lemma vertexDeg_le_five (G : Fin 5 → Bits16) (v : Fin 32) : vertexDeg G v ≤ 5 := by
  fin_cases v <;> simp only [vertexDeg] <;> split_ifs <;> omega

def totalE5 (G : Fin 5 → Bits16) : ℕ := ∑ v : Fin 32, e5 (vertexDeg G v)

def totalE5_5 (g0 g1 g2 g3 g4 : Bits16) : ℕ :=
  let r0 := g0.toRaw; let r1 := g1.toRaw; let r2 := g2.toRaw
  let r3 := g3.toRaw; let r4 := g4.toRaw

  e5 ((if !r0.q0.a then 1 else 0) + (if !r1.q0.a then 1 else 0) + (if !r2.q0.a then 1 else 0) + (if !r3.q0.a then 1 else 0) + (if !r4.q0.a then 1 else 0)) +
  e5 ((if !r0.q0.b then 1 else 0) + (if !r1.q0.b then 1 else 0) + (if !r2.q0.b then 1 else 0) + (if !r3.q0.b then 1 else 0) + (if r4.q0.a then 1 else 0)) +
  e5 ((if !r0.q0.c then 1 else 0) + (if !r1.q0.c then 1 else 0) + (if !r2.q0.c then 1 else 0) + (if r3.q0.a then 1 else 0) + (if !r4.q0.b then 1 else 0)) +
  e5 ((if !r0.q0.d then 1 else 0) + (if !r1.q0.d then 1 else 0) + (if !r2.q0.d then 1 else 0) + (if r3.q0.b then 1 else 0) + (if r4.q0.b then 1 else 0)) +
  e5 ((if !r0.q1.a then 1 else 0) + (if !r1.q1.a then 1 else 0) + (if r2.q0.a then 1 else 0) + (if !r3.q0.c then 1 else 0) + (if !r4.q0.c then 1 else 0)) +
  e5 ((if !r0.q1.b then 1 else 0) + (if !r1.q1.b then 1 else 0) + (if r2.q0.b then 1 else 0) + (if !r3.q0.d then 1 else 0) + (if r4.q0.c then 1 else 0)) +
  e5 ((if !r0.q1.c then 1 else 0) + (if !r1.q1.c then 1 else 0) + (if r2.q0.c then 1 else 0) + (if r3.q0.c then 1 else 0) + (if !r4.q0.d then 1 else 0)) +
  e5 ((if !r0.q1.d then 1 else 0) + (if !r1.q1.d then 1 else 0) + (if r2.q0.d then 1 else 0) + (if r3.q0.d then 1 else 0) + (if r4.q0.d then 1 else 0)) +
  e5 ((if !r0.q2.a then 1 else 0) + (if r1.q0.a then 1 else 0) + (if !r2.q1.a then 1 else 0) + (if !r3.q1.a then 1 else 0) + (if !r4.q1.a then 1 else 0)) +
  e5 ((if !r0.q2.b then 1 else 0) + (if r1.q0.b then 1 else 0) + (if !r2.q1.b then 1 else 0) + (if !r3.q1.b then 1 else 0) + (if r4.q1.a then 1 else 0)) +
  e5 ((if !r0.q2.c then 1 else 0) + (if r1.q0.c then 1 else 0) + (if !r2.q1.c then 1 else 0) + (if r3.q1.a then 1 else 0) + (if !r4.q1.b then 1 else 0)) +
  e5 ((if !r0.q2.d then 1 else 0) + (if r1.q0.d then 1 else 0) + (if !r2.q1.d then 1 else 0) + (if r3.q1.b then 1 else 0) + (if r4.q1.b then 1 else 0)) +
  e5 ((if !r0.q3.a then 1 else 0) + (if r1.q1.a then 1 else 0) + (if r2.q1.a then 1 else 0) + (if !r3.q1.c then 1 else 0) + (if !r4.q1.c then 1 else 0)) +
  e5 ((if !r0.q3.b then 1 else 0) + (if r1.q1.b then 1 else 0) + (if r2.q1.b then 1 else 0) + (if !r3.q1.d then 1 else 0) + (if r4.q1.c then 1 else 0)) +
  e5 ((if !r0.q3.c then 1 else 0) + (if r1.q1.c then 1 else 0) + (if r2.q1.c then 1 else 0) + (if r3.q1.c then 1 else 0) + (if !r4.q1.d then 1 else 0)) +
  e5 ((if !r0.q3.d then 1 else 0) + (if r1.q1.d then 1 else 0) + (if r2.q1.d then 1 else 0) + (if r3.q1.d then 1 else 0) + (if r4.q1.d then 1 else 0)) +
  e5 ((if r0.q0.a then 1 else 0) + (if !r1.q2.a then 1 else 0) + (if !r2.q2.a then 1 else 0) + (if !r3.q2.a then 1 else 0) + (if !r4.q2.a then 1 else 0)) +
  e5 ((if r0.q0.b then 1 else 0) + (if !r1.q2.b then 1 else 0) + (if !r2.q2.b then 1 else 0) + (if !r3.q2.b then 1 else 0) + (if r4.q2.a then 1 else 0)) +
  e5 ((if r0.q0.c then 1 else 0) + (if !r1.q2.c then 1 else 0) + (if !r2.q2.c then 1 else 0) + (if r3.q2.a then 1 else 0) + (if !r4.q2.b then 1 else 0)) +
  e5 ((if r0.q0.d then 1 else 0) + (if !r1.q2.d then 1 else 0) + (if !r2.q2.d then 1 else 0) + (if r3.q2.b then 1 else 0) + (if r4.q2.b then 1 else 0)) +
  e5 ((if r0.q1.a then 1 else 0) + (if !r1.q3.a then 1 else 0) + (if r2.q2.a then 1 else 0) + (if !r3.q2.c then 1 else 0) + (if !r4.q2.c then 1 else 0)) +
  e5 ((if r0.q1.b then 1 else 0) + (if !r1.q3.b then 1 else 0) + (if r2.q2.b then 1 else 0) + (if !r3.q2.d then 1 else 0) + (if r4.q2.c then 1 else 0)) +
  e5 ((if r0.q1.c then 1 else 0) + (if !r1.q3.c then 1 else 0) + (if r2.q2.c then 1 else 0) + (if r3.q2.c then 1 else 0) + (if !r4.q2.d then 1 else 0)) +
  e5 ((if r0.q1.d then 1 else 0) + (if !r1.q3.d then 1 else 0) + (if r2.q2.d then 1 else 0) + (if r3.q2.d then 1 else 0) + (if r4.q2.d then 1 else 0)) +
  e5 ((if r0.q2.a then 1 else 0) + (if r1.q2.a then 1 else 0) + (if !r2.q3.a then 1 else 0) + (if !r3.q3.a then 1 else 0) + (if !r4.q3.a then 1 else 0)) +
  e5 ((if r0.q2.b then 1 else 0) + (if r1.q2.b then 1 else 0) + (if !r2.q3.b then 1 else 0) + (if !r3.q3.b then 1 else 0) + (if r4.q3.a then 1 else 0)) +
  e5 ((if r0.q2.c then 1 else 0) + (if r1.q2.c then 1 else 0) + (if !r2.q3.c then 1 else 0) + (if r3.q3.a then 1 else 0) + (if !r4.q3.b then 1 else 0)) +
  e5 ((if r0.q2.d then 1 else 0) + (if r1.q2.d then 1 else 0) + (if !r2.q3.d then 1 else 0) + (if r3.q3.b then 1 else 0) + (if r4.q3.b then 1 else 0)) +
  e5 ((if r0.q3.a then 1 else 0) + (if r1.q3.a then 1 else 0) + (if r2.q3.a then 1 else 0) + (if !r3.q3.c then 1 else 0) + (if !r4.q3.c then 1 else 0)) +
  e5 ((if r0.q3.b then 1 else 0) + (if r1.q3.b then 1 else 0) + (if r2.q3.b then 1 else 0) + (if !r3.q3.d then 1 else 0) + (if r4.q3.c then 1 else 0)) +
  e5 ((if r0.q3.c then 1 else 0) + (if r1.q3.c then 1 else 0) + (if r2.q3.c then 1 else 0) + (if r3.q3.c then 1 else 0) + (if !r4.q3.d then 1 else 0)) +
  e5 ((if r0.q3.d then 1 else 0) + (if r1.q3.d then 1 else 0) + (if r2.q3.d then 1 else 0) + (if r3.q3.d then 1 else 0) + (if r4.q3.d then 1 else 0))

lemma totalE5_5_eq (G : Fin 5 → Bits16) :
    totalE5_5 (G 0) (G 1) (G 2) (G 3) (G 4) = totalE5 G := by
  unfold totalE5 totalE5_5
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  unfold vertexDeg
  dsimp only
  ring

private lemma pair_bool_sum_16 (r : Bits16) :
    (((if !r.q0.a then (1 : ℕ) else 0) : ℤ) + (if r.q0.a then (1 : ℕ) else 0)) +
    (((if !r.q0.b then (1 : ℕ) else 0) : ℤ) + (if r.q0.b then (1 : ℕ) else 0)) +
    (((if !r.q0.c then (1 : ℕ) else 0) : ℤ) + (if r.q0.c then (1 : ℕ) else 0)) +
    (((if !r.q0.d then (1 : ℕ) else 0) : ℤ) + (if r.q0.d then (1 : ℕ) else 0)) +
    (((if !r.q1.a then (1 : ℕ) else 0) : ℤ) + (if r.q1.a then (1 : ℕ) else 0)) +
    (((if !r.q1.b then (1 : ℕ) else 0) : ℤ) + (if r.q1.b then (1 : ℕ) else 0)) +
    (((if !r.q1.c then (1 : ℕ) else 0) : ℤ) + (if r.q1.c then (1 : ℕ) else 0)) +
    (((if !r.q1.d then (1 : ℕ) else 0) : ℤ) + (if r.q1.d then (1 : ℕ) else 0)) +
    (((if !r.q2.a then (1 : ℕ) else 0) : ℤ) + (if r.q2.a then (1 : ℕ) else 0)) +
    (((if !r.q2.b then (1 : ℕ) else 0) : ℤ) + (if r.q2.b then (1 : ℕ) else 0)) +
    (((if !r.q2.c then (1 : ℕ) else 0) : ℤ) + (if r.q2.c then (1 : ℕ) else 0)) +
    (((if !r.q2.d then (1 : ℕ) else 0) : ℤ) + (if r.q2.d then (1 : ℕ) else 0)) +
    (((if !r.q3.a then (1 : ℕ) else 0) : ℤ) + (if r.q3.a then (1 : ℕ) else 0)) +
    (((if !r.q3.b then (1 : ℕ) else 0) : ℤ) + (if r.q3.b then (1 : ℕ) else 0)) +
    (((if !r.q3.c then (1 : ℕ) else 0) : ℤ) + (if r.q3.c then (1 : ℕ) else 0)) +
    (((if !r.q3.d then (1 : ℕ) else 0) : ℤ) + (if r.q3.d then (1 : ℕ) else 0)) = 16 := by
  have hpair : ∀ b : Bool, ((if !b then (1 : ℕ) else 0) : ℤ) + ((if b then (1 : ℕ) else 0) : ℤ) = 1 := by
    intro b; cases b <;> decide
  simp only [hpair]; norm_num

theorem sum_vertexDeg_eq_80 (G : Fin 5 → Bits16) :
    (∑ v : Fin 32, (vertexDeg G v : ℤ)) = 80 := by
  have h0 := pair_bool_sum_16 (G 0).toRaw
  have h1 := pair_bool_sum_16 (G 1).toRaw
  have h2 := pair_bool_sum_16 (G 2).toRaw
  have h3 := pair_bool_sum_16 (G 3).toRaw
  have h4 := pair_bool_sum_16 (G 4).toRaw
  have hsum : (∑ v : Fin 32, (vertexDeg G v : ℤ)) =
      ((((if !(G 0).toRaw.q0.a then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q0.a then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q0.b then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q0.b then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q0.c then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q0.c then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q0.d then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q0.d then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q1.a then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q1.a then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q1.b then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q1.b then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q1.c then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q1.c then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q1.d then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q1.d then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q2.a then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q2.a then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q2.b then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q2.b then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q2.c then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q2.c then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q2.d then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q2.d then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q3.a then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q3.a then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q3.b then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q3.b then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q3.c then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q3.c then (1 : ℕ) else 0)) +
       (((if !(G 0).toRaw.q3.d then (1 : ℕ) else 0) : ℤ) + (if (G 0).toRaw.q3.d then (1 : ℕ) else 0))) +
      ((((if !(G 1).toRaw.q0.a then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q0.a then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q0.b then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q0.b then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q0.c then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q0.c then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q0.d then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q0.d then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q1.a then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q1.a then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q1.b then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q1.b then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q1.c then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q1.c then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q1.d then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q1.d then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q2.a then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q2.a then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q2.b then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q2.b then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q2.c then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q2.c then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q2.d then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q2.d then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q3.a then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q3.a then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q3.b then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q3.b then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q3.c then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q3.c then (1 : ℕ) else 0)) +
       (((if !(G 1).toRaw.q3.d then (1 : ℕ) else 0) : ℤ) + (if (G 1).toRaw.q3.d then (1 : ℕ) else 0))) +
      ((((if !(G 2).toRaw.q0.a then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q0.a then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q0.b then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q0.b then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q0.c then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q0.c then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q0.d then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q0.d then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q1.a then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q1.a then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q1.b then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q1.b then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q1.c then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q1.c then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q1.d then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q1.d then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q2.a then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q2.a then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q2.b then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q2.b then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q2.c then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q2.c then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q2.d then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q2.d then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q3.a then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q3.a then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q3.b then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q3.b then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q3.c then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q3.c then (1 : ℕ) else 0)) +
       (((if !(G 2).toRaw.q3.d then (1 : ℕ) else 0) : ℤ) + (if (G 2).toRaw.q3.d then (1 : ℕ) else 0))) +
      ((((if !(G 3).toRaw.q0.a then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q0.a then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q0.b then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q0.b then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q0.c then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q0.c then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q0.d then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q0.d then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q1.a then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q1.a then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q1.b then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q1.b then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q1.c then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q1.c then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q1.d then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q1.d then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q2.a then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q2.a then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q2.b then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q2.b then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q2.c then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q2.c then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q2.d then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q2.d then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q3.a then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q3.a then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q3.b then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q3.b then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q3.c then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q3.c then (1 : ℕ) else 0)) +
       (((if !(G 3).toRaw.q3.d then (1 : ℕ) else 0) : ℤ) + (if (G 3).toRaw.q3.d then (1 : ℕ) else 0))) +
      ((((if !(G 4).toRaw.q0.a then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q0.a then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q0.b then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q0.b then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q0.c then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q0.c then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q0.d then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q0.d then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q1.a then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q1.a then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q1.b then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q1.b then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q1.c then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q1.c then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q1.d then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q1.d then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q2.a then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q2.a then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q2.b then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q2.b then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q2.c then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q2.c then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q2.d then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q2.d then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q3.a then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q3.a then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q3.b then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q3.b then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q3.c then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q3.c then (1 : ℕ) else 0)) +
       (((if !(G 4).toRaw.q3.d then (1 : ℕ) else 0) : ℤ) + (if (G 4).toRaw.q3.d then (1 : ℕ) else 0))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.add_zero]
    unfold vertexDeg; dsimp only; push_cast; ring
  rw [hsum, h0, h1, h2, h3, h4]; norm_num

private lemma choose3_five_bools (a0 a1 a2 a3 a4 : Bool) :
    (if a0 && a1 && a2 then 1 else 0) + (if a0 && a1 && a3 then 1 else 0) +
    (if a0 && a1 && a4 then 1 else 0) + (if a0 && a2 && a3 then 1 else 0) +
    (if a0 && a2 && a4 then 1 else 0) + (if a0 && a3 && a4 then 1 else 0) +
    (if a1 && a2 && a3 then 1 else 0) + (if a1 && a2 && a4 then 1 else 0) +
    (if a1 && a3 && a4 then 1 else 0) + (if a2 && a3 && a4 then 1 else 0) =
    Nat.choose ((if a0 then 1 else 0) + (if a1 then 1 else 0) +
                (if a2 then 1 else 0) + (if a3 then 1 else 0) + (if a4 then 1 else 0)) 3 := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

set_option maxHeartbeats 800000 in
theorem sum_faceHF_eq_sum_choose (G : Fin 5 → Bits16) :
    (∑ F : Fin 40, (faceHF G F : ℤ)) = ∑ v : Fin 32, (Nat.choose (vertexDeg G v) 3 : ℤ) := by
  suffices hN : (∑ F : Fin 40, faceHF G F) = ∑ v : Fin 32, Nat.choose (vertexDeg G v) 3 by
    exact_mod_cast hN
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  unfold faceHF faceRawBits hFQ3Bits vertexDeg
  dsimp only
  simp only [← choose3_five_bools]
  ring

/-! ### 6. Exact Square Incidence (`80` Squares), `ValidQ5Game`, and Type-A/Type-B Coupling -/

def faceSq (F : Fin 40) (j : Fin 6) : Fin 80 :=
  match F.val, j.val with

  | 0, 0 => ⟨32, by omega⟩
  | 0, 1 => ⟨33, by omega⟩
  | 0, 2 => ⟨8, by omega⟩
  | 0, 3 => ⟨9, by omega⟩
  | 0, 4 => ⟨0, by omega⟩
  | 0, 5 => ⟨1, by omega⟩
  | 1, 0 => ⟨34, by omega⟩
  | 1, 1 => ⟨35, by omega⟩
  | 1, 2 => ⟨10, by omega⟩
  | 1, 3 => ⟨11, by omega⟩
  | 1, 4 => ⟨2, by omega⟩
  | 1, 5 => ⟨3, by omega⟩
  | 2, 0 => ⟨36, by omega⟩
  | 2, 1 => ⟨37, by omega⟩
  | 2, 2 => ⟨12, by omega⟩
  | 2, 3 => ⟨13, by omega⟩
  | 2, 4 => ⟨4, by omega⟩
  | 2, 5 => ⟨5, by omega⟩
  | 3, 0 => ⟨38, by omega⟩
  | 3, 1 => ⟨39, by omega⟩
  | 3, 2 => ⟨14, by omega⟩
  | 3, 3 => ⟨15, by omega⟩
  | 3, 4 => ⟨6, by omega⟩
  | 3, 5 => ⟨7, by omega⟩
  | 4, 0 => ⟨40, by omega⟩
  | 4, 1 => ⟨41, by omega⟩
  | 4, 2 => ⟨16, by omega⟩
  | 4, 3 => ⟨17, by omega⟩
  | 4, 4 => ⟨0, by omega⟩
  | 4, 5 => ⟨2, by omega⟩
  | 5, 0 => ⟨42, by omega⟩
  | 5, 1 => ⟨43, by omega⟩
  | 5, 2 => ⟨18, by omega⟩
  | 5, 3 => ⟨19, by omega⟩
  | 5, 4 => ⟨1, by omega⟩
  | 5, 5 => ⟨3, by omega⟩
  | 6, 0 => ⟨44, by omega⟩
  | 6, 1 => ⟨45, by omega⟩
  | 6, 2 => ⟨20, by omega⟩
  | 6, 3 => ⟨21, by omega⟩
  | 6, 4 => ⟨4, by omega⟩
  | 6, 5 => ⟨6, by omega⟩
  | 7, 0 => ⟨46, by omega⟩
  | 7, 1 => ⟨47, by omega⟩
  | 7, 2 => ⟨22, by omega⟩
  | 7, 3 => ⟨23, by omega⟩
  | 7, 4 => ⟨5, by omega⟩
  | 7, 5 => ⟨7, by omega⟩
  | 8, 0 => ⟨48, by omega⟩
  | 8, 1 => ⟨49, by omega⟩
  | 8, 2 => ⟨24, by omega⟩
  | 8, 3 => ⟨25, by omega⟩
  | 8, 4 => ⟨0, by omega⟩
  | 8, 5 => ⟨4, by omega⟩
  | 9, 0 => ⟨50, by omega⟩
  | 9, 1 => ⟨51, by omega⟩
  | 9, 2 => ⟨26, by omega⟩
  | 9, 3 => ⟨27, by omega⟩
  | 9, 4 => ⟨1, by omega⟩
  | 9, 5 => ⟨5, by omega⟩
  | 10, 0 => ⟨52, by omega⟩
  | 10, 1 => ⟨53, by omega⟩
  | 10, 2 => ⟨28, by omega⟩
  | 10, 3 => ⟨29, by omega⟩
  | 10, 4 => ⟨2, by omega⟩
  | 10, 5 => ⟨6, by omega⟩
  | 11, 0 => ⟨54, by omega⟩
  | 11, 1 => ⟨55, by omega⟩
  | 11, 2 => ⟨30, by omega⟩
  | 11, 3 => ⟨31, by omega⟩
  | 11, 4 => ⟨3, by omega⟩
  | 11, 5 => ⟨7, by omega⟩
  | 12, 0 => ⟨56, by omega⟩
  | 12, 1 => ⟨57, by omega⟩
  | 12, 2 => ⟨16, by omega⟩
  | 12, 3 => ⟨18, by omega⟩
  | 12, 4 => ⟨8, by omega⟩
  | 12, 5 => ⟨10, by omega⟩
  | 13, 0 => ⟨58, by omega⟩
  | 13, 1 => ⟨59, by omega⟩
  | 13, 2 => ⟨17, by omega⟩
  | 13, 3 => ⟨19, by omega⟩
  | 13, 4 => ⟨9, by omega⟩
  | 13, 5 => ⟨11, by omega⟩
  | 14, 0 => ⟨60, by omega⟩
  | 14, 1 => ⟨61, by omega⟩
  | 14, 2 => ⟨20, by omega⟩
  | 14, 3 => ⟨22, by omega⟩
  | 14, 4 => ⟨12, by omega⟩
  | 14, 5 => ⟨14, by omega⟩
  | 15, 0 => ⟨62, by omega⟩
  | 15, 1 => ⟨63, by omega⟩
  | 15, 2 => ⟨21, by omega⟩
  | 15, 3 => ⟨23, by omega⟩
  | 15, 4 => ⟨13, by omega⟩
  | 15, 5 => ⟨15, by omega⟩
  | 16, 0 => ⟨64, by omega⟩
  | 16, 1 => ⟨65, by omega⟩
  | 16, 2 => ⟨24, by omega⟩
  | 16, 3 => ⟨26, by omega⟩
  | 16, 4 => ⟨8, by omega⟩
  | 16, 5 => ⟨12, by omega⟩
  | 17, 0 => ⟨66, by omega⟩
  | 17, 1 => ⟨67, by omega⟩
  | 17, 2 => ⟨25, by omega⟩
  | 17, 3 => ⟨27, by omega⟩
  | 17, 4 => ⟨9, by omega⟩
  | 17, 5 => ⟨13, by omega⟩
  | 18, 0 => ⟨68, by omega⟩
  | 18, 1 => ⟨69, by omega⟩
  | 18, 2 => ⟨28, by omega⟩
  | 18, 3 => ⟨30, by omega⟩
  | 18, 4 => ⟨10, by omega⟩
  | 18, 5 => ⟨14, by omega⟩
  | 19, 0 => ⟨70, by omega⟩
  | 19, 1 => ⟨71, by omega⟩
  | 19, 2 => ⟨29, by omega⟩
  | 19, 3 => ⟨31, by omega⟩
  | 19, 4 => ⟨11, by omega⟩
  | 19, 5 => ⟨15, by omega⟩
  | 20, 0 => ⟨72, by omega⟩
  | 20, 1 => ⟨73, by omega⟩
  | 20, 2 => ⟨24, by omega⟩
  | 20, 3 => ⟨28, by omega⟩
  | 20, 4 => ⟨16, by omega⟩
  | 20, 5 => ⟨20, by omega⟩
  | 21, 0 => ⟨74, by omega⟩
  | 21, 1 => ⟨75, by omega⟩
  | 21, 2 => ⟨25, by omega⟩
  | 21, 3 => ⟨29, by omega⟩
  | 21, 4 => ⟨17, by omega⟩
  | 21, 5 => ⟨21, by omega⟩
  | 22, 0 => ⟨76, by omega⟩
  | 22, 1 => ⟨77, by omega⟩
  | 22, 2 => ⟨26, by omega⟩
  | 22, 3 => ⟨30, by omega⟩
  | 22, 4 => ⟨18, by omega⟩
  | 22, 5 => ⟨22, by omega⟩
  | 23, 0 => ⟨78, by omega⟩
  | 23, 1 => ⟨79, by omega⟩
  | 23, 2 => ⟨27, by omega⟩
  | 23, 3 => ⟨31, by omega⟩
  | 23, 4 => ⟨19, by omega⟩
  | 23, 5 => ⟨23, by omega⟩
  | 24, 0 => ⟨56, by omega⟩
  | 24, 1 => ⟨58, by omega⟩
  | 24, 2 => ⟨40, by omega⟩
  | 24, 3 => ⟨42, by omega⟩
  | 24, 4 => ⟨32, by omega⟩
  | 24, 5 => ⟨34, by omega⟩
  | 25, 0 => ⟨57, by omega⟩
  | 25, 1 => ⟨59, by omega⟩
  | 25, 2 => ⟨41, by omega⟩
  | 25, 3 => ⟨43, by omega⟩
  | 25, 4 => ⟨33, by omega⟩
  | 25, 5 => ⟨35, by omega⟩
  | 26, 0 => ⟨60, by omega⟩
  | 26, 1 => ⟨62, by omega⟩
  | 26, 2 => ⟨44, by omega⟩
  | 26, 3 => ⟨46, by omega⟩
  | 26, 4 => ⟨36, by omega⟩
  | 26, 5 => ⟨38, by omega⟩
  | 27, 0 => ⟨61, by omega⟩
  | 27, 1 => ⟨63, by omega⟩
  | 27, 2 => ⟨45, by omega⟩
  | 27, 3 => ⟨47, by omega⟩
  | 27, 4 => ⟨37, by omega⟩
  | 27, 5 => ⟨39, by omega⟩
  | 28, 0 => ⟨64, by omega⟩
  | 28, 1 => ⟨66, by omega⟩
  | 28, 2 => ⟨48, by omega⟩
  | 28, 3 => ⟨50, by omega⟩
  | 28, 4 => ⟨32, by omega⟩
  | 28, 5 => ⟨36, by omega⟩
  | 29, 0 => ⟨65, by omega⟩
  | 29, 1 => ⟨67, by omega⟩
  | 29, 2 => ⟨49, by omega⟩
  | 29, 3 => ⟨51, by omega⟩
  | 29, 4 => ⟨33, by omega⟩
  | 29, 5 => ⟨37, by omega⟩
  | 30, 0 => ⟨68, by omega⟩
  | 30, 1 => ⟨70, by omega⟩
  | 30, 2 => ⟨52, by omega⟩
  | 30, 3 => ⟨54, by omega⟩
  | 30, 4 => ⟨34, by omega⟩
  | 30, 5 => ⟨38, by omega⟩
  | 31, 0 => ⟨69, by omega⟩
  | 31, 1 => ⟨71, by omega⟩
  | 31, 2 => ⟨53, by omega⟩
  | 31, 3 => ⟨55, by omega⟩
  | 31, 4 => ⟨35, by omega⟩
  | 31, 5 => ⟨39, by omega⟩
  | 32, 0 => ⟨72, by omega⟩
  | 32, 1 => ⟨74, by omega⟩
  | 32, 2 => ⟨48, by omega⟩
  | 32, 3 => ⟨52, by omega⟩
  | 32, 4 => ⟨40, by omega⟩
  | 32, 5 => ⟨44, by omega⟩
  | 33, 0 => ⟨73, by omega⟩
  | 33, 1 => ⟨75, by omega⟩
  | 33, 2 => ⟨49, by omega⟩
  | 33, 3 => ⟨53, by omega⟩
  | 33, 4 => ⟨41, by omega⟩
  | 33, 5 => ⟨45, by omega⟩
  | 34, 0 => ⟨76, by omega⟩
  | 34, 1 => ⟨78, by omega⟩
  | 34, 2 => ⟨50, by omega⟩
  | 34, 3 => ⟨54, by omega⟩
  | 34, 4 => ⟨42, by omega⟩
  | 34, 5 => ⟨46, by omega⟩
  | 35, 0 => ⟨77, by omega⟩
  | 35, 1 => ⟨79, by omega⟩
  | 35, 2 => ⟨51, by omega⟩
  | 35, 3 => ⟨55, by omega⟩
  | 35, 4 => ⟨43, by omega⟩
  | 35, 5 => ⟨47, by omega⟩
  | 36, 0 => ⟨72, by omega⟩
  | 36, 1 => ⟨76, by omega⟩
  | 36, 2 => ⟨64, by omega⟩
  | 36, 3 => ⟨68, by omega⟩
  | 36, 4 => ⟨56, by omega⟩
  | 36, 5 => ⟨60, by omega⟩
  | 37, 0 => ⟨73, by omega⟩
  | 37, 1 => ⟨77, by omega⟩
  | 37, 2 => ⟨65, by omega⟩
  | 37, 3 => ⟨69, by omega⟩
  | 37, 4 => ⟨57, by omega⟩
  | 37, 5 => ⟨61, by omega⟩
  | 38, 0 => ⟨74, by omega⟩
  | 38, 1 => ⟨78, by omega⟩
  | 38, 2 => ⟨66, by omega⟩
  | 38, 3 => ⟨70, by omega⟩
  | 38, 4 => ⟨58, by omega⟩
  | 38, 5 => ⟨62, by omega⟩
  | 39, 0 => ⟨75, by omega⟩
  | 39, 1 => ⟨79, by omega⟩
  | 39, 2 => ⟨67, by omega⟩
  | 39, 3 => ⟨71, by omega⟩
  | 39, 4 => ⟨59, by omega⟩
  | _, _ => ⟨63, by omega⟩

def sqFace (q : Fin 80) (k : Fin 3) : Fin 40 × Fin 6 :=
  match q.val, k.val with

  | 0, 0 => (⟨0, by omega⟩, ⟨4, by omega⟩)
  | 0, 1 => (⟨4, by omega⟩, ⟨4, by omega⟩)
  | 0, 2 => (⟨8, by omega⟩, ⟨4, by omega⟩)
  | 1, 0 => (⟨0, by omega⟩, ⟨5, by omega⟩)
  | 1, 1 => (⟨5, by omega⟩, ⟨4, by omega⟩)
  | 1, 2 => (⟨9, by omega⟩, ⟨4, by omega⟩)
  | 2, 0 => (⟨1, by omega⟩, ⟨4, by omega⟩)
  | 2, 1 => (⟨4, by omega⟩, ⟨5, by omega⟩)
  | 2, 2 => (⟨10, by omega⟩, ⟨4, by omega⟩)
  | 3, 0 => (⟨1, by omega⟩, ⟨5, by omega⟩)
  | 3, 1 => (⟨5, by omega⟩, ⟨5, by omega⟩)
  | 3, 2 => (⟨11, by omega⟩, ⟨4, by omega⟩)
  | 4, 0 => (⟨2, by omega⟩, ⟨4, by omega⟩)
  | 4, 1 => (⟨6, by omega⟩, ⟨4, by omega⟩)
  | 4, 2 => (⟨8, by omega⟩, ⟨5, by omega⟩)
  | 5, 0 => (⟨2, by omega⟩, ⟨5, by omega⟩)
  | 5, 1 => (⟨7, by omega⟩, ⟨4, by omega⟩)
  | 5, 2 => (⟨9, by omega⟩, ⟨5, by omega⟩)
  | 6, 0 => (⟨3, by omega⟩, ⟨4, by omega⟩)
  | 6, 1 => (⟨6, by omega⟩, ⟨5, by omega⟩)
  | 6, 2 => (⟨10, by omega⟩, ⟨5, by omega⟩)
  | 7, 0 => (⟨3, by omega⟩, ⟨5, by omega⟩)
  | 7, 1 => (⟨7, by omega⟩, ⟨5, by omega⟩)
  | 7, 2 => (⟨11, by omega⟩, ⟨5, by omega⟩)
  | 8, 0 => (⟨0, by omega⟩, ⟨2, by omega⟩)
  | 8, 1 => (⟨12, by omega⟩, ⟨4, by omega⟩)
  | 8, 2 => (⟨16, by omega⟩, ⟨4, by omega⟩)
  | 9, 0 => (⟨0, by omega⟩, ⟨3, by omega⟩)
  | 9, 1 => (⟨13, by omega⟩, ⟨4, by omega⟩)
  | 9, 2 => (⟨17, by omega⟩, ⟨4, by omega⟩)
  | 10, 0 => (⟨1, by omega⟩, ⟨2, by omega⟩)
  | 10, 1 => (⟨12, by omega⟩, ⟨5, by omega⟩)
  | 10, 2 => (⟨18, by omega⟩, ⟨4, by omega⟩)
  | 11, 0 => (⟨1, by omega⟩, ⟨3, by omega⟩)
  | 11, 1 => (⟨13, by omega⟩, ⟨5, by omega⟩)
  | 11, 2 => (⟨19, by omega⟩, ⟨4, by omega⟩)
  | 12, 0 => (⟨2, by omega⟩, ⟨2, by omega⟩)
  | 12, 1 => (⟨14, by omega⟩, ⟨4, by omega⟩)
  | 12, 2 => (⟨16, by omega⟩, ⟨5, by omega⟩)
  | 13, 0 => (⟨2, by omega⟩, ⟨3, by omega⟩)
  | 13, 1 => (⟨15, by omega⟩, ⟨4, by omega⟩)
  | 13, 2 => (⟨17, by omega⟩, ⟨5, by omega⟩)
  | 14, 0 => (⟨3, by omega⟩, ⟨2, by omega⟩)
  | 14, 1 => (⟨14, by omega⟩, ⟨5, by omega⟩)
  | 14, 2 => (⟨18, by omega⟩, ⟨5, by omega⟩)
  | 15, 0 => (⟨3, by omega⟩, ⟨3, by omega⟩)
  | 15, 1 => (⟨15, by omega⟩, ⟨5, by omega⟩)
  | 15, 2 => (⟨19, by omega⟩, ⟨5, by omega⟩)
  | 16, 0 => (⟨4, by omega⟩, ⟨2, by omega⟩)
  | 16, 1 => (⟨12, by omega⟩, ⟨2, by omega⟩)
  | 16, 2 => (⟨20, by omega⟩, ⟨4, by omega⟩)
  | 17, 0 => (⟨4, by omega⟩, ⟨3, by omega⟩)
  | 17, 1 => (⟨13, by omega⟩, ⟨2, by omega⟩)
  | 17, 2 => (⟨21, by omega⟩, ⟨4, by omega⟩)
  | 18, 0 => (⟨5, by omega⟩, ⟨2, by omega⟩)
  | 18, 1 => (⟨12, by omega⟩, ⟨3, by omega⟩)
  | 18, 2 => (⟨22, by omega⟩, ⟨4, by omega⟩)
  | 19, 0 => (⟨5, by omega⟩, ⟨3, by omega⟩)
  | 19, 1 => (⟨13, by omega⟩, ⟨3, by omega⟩)
  | 19, 2 => (⟨23, by omega⟩, ⟨4, by omega⟩)
  | 20, 0 => (⟨6, by omega⟩, ⟨2, by omega⟩)
  | 20, 1 => (⟨14, by omega⟩, ⟨2, by omega⟩)
  | 20, 2 => (⟨20, by omega⟩, ⟨5, by omega⟩)
  | 21, 0 => (⟨6, by omega⟩, ⟨3, by omega⟩)
  | 21, 1 => (⟨15, by omega⟩, ⟨2, by omega⟩)
  | 21, 2 => (⟨21, by omega⟩, ⟨5, by omega⟩)
  | 22, 0 => (⟨7, by omega⟩, ⟨2, by omega⟩)
  | 22, 1 => (⟨14, by omega⟩, ⟨3, by omega⟩)
  | 22, 2 => (⟨22, by omega⟩, ⟨5, by omega⟩)
  | 23, 0 => (⟨7, by omega⟩, ⟨3, by omega⟩)
  | 23, 1 => (⟨15, by omega⟩, ⟨3, by omega⟩)
  | 23, 2 => (⟨23, by omega⟩, ⟨5, by omega⟩)
  | 24, 0 => (⟨8, by omega⟩, ⟨2, by omega⟩)
  | 24, 1 => (⟨16, by omega⟩, ⟨2, by omega⟩)
  | 24, 2 => (⟨20, by omega⟩, ⟨2, by omega⟩)
  | 25, 0 => (⟨8, by omega⟩, ⟨3, by omega⟩)
  | 25, 1 => (⟨17, by omega⟩, ⟨2, by omega⟩)
  | 25, 2 => (⟨21, by omega⟩, ⟨2, by omega⟩)
  | 26, 0 => (⟨9, by omega⟩, ⟨2, by omega⟩)
  | 26, 1 => (⟨16, by omega⟩, ⟨3, by omega⟩)
  | 26, 2 => (⟨22, by omega⟩, ⟨2, by omega⟩)
  | 27, 0 => (⟨9, by omega⟩, ⟨3, by omega⟩)
  | 27, 1 => (⟨17, by omega⟩, ⟨3, by omega⟩)
  | 27, 2 => (⟨23, by omega⟩, ⟨2, by omega⟩)
  | 28, 0 => (⟨10, by omega⟩, ⟨2, by omega⟩)
  | 28, 1 => (⟨18, by omega⟩, ⟨2, by omega⟩)
  | 28, 2 => (⟨20, by omega⟩, ⟨3, by omega⟩)
  | 29, 0 => (⟨10, by omega⟩, ⟨3, by omega⟩)
  | 29, 1 => (⟨19, by omega⟩, ⟨2, by omega⟩)
  | 29, 2 => (⟨21, by omega⟩, ⟨3, by omega⟩)
  | 30, 0 => (⟨11, by omega⟩, ⟨2, by omega⟩)
  | 30, 1 => (⟨18, by omega⟩, ⟨3, by omega⟩)
  | 30, 2 => (⟨22, by omega⟩, ⟨3, by omega⟩)
  | 31, 0 => (⟨11, by omega⟩, ⟨3, by omega⟩)
  | 31, 1 => (⟨19, by omega⟩, ⟨3, by omega⟩)
  | 31, 2 => (⟨23, by omega⟩, ⟨3, by omega⟩)
  | 32, 0 => (⟨0, by omega⟩, ⟨0, by omega⟩)
  | 32, 1 => (⟨24, by omega⟩, ⟨4, by omega⟩)
  | 32, 2 => (⟨28, by omega⟩, ⟨4, by omega⟩)
  | 33, 0 => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | 33, 1 => (⟨25, by omega⟩, ⟨4, by omega⟩)
  | 33, 2 => (⟨29, by omega⟩, ⟨4, by omega⟩)
  | 34, 0 => (⟨1, by omega⟩, ⟨0, by omega⟩)
  | 34, 1 => (⟨24, by omega⟩, ⟨5, by omega⟩)
  | 34, 2 => (⟨30, by omega⟩, ⟨4, by omega⟩)
  | 35, 0 => (⟨1, by omega⟩, ⟨1, by omega⟩)
  | 35, 1 => (⟨25, by omega⟩, ⟨5, by omega⟩)
  | 35, 2 => (⟨31, by omega⟩, ⟨4, by omega⟩)
  | 36, 0 => (⟨2, by omega⟩, ⟨0, by omega⟩)
  | 36, 1 => (⟨26, by omega⟩, ⟨4, by omega⟩)
  | 36, 2 => (⟨28, by omega⟩, ⟨5, by omega⟩)
  | 37, 0 => (⟨2, by omega⟩, ⟨1, by omega⟩)
  | 37, 1 => (⟨27, by omega⟩, ⟨4, by omega⟩)
  | 37, 2 => (⟨29, by omega⟩, ⟨5, by omega⟩)
  | 38, 0 => (⟨3, by omega⟩, ⟨0, by omega⟩)
  | 38, 1 => (⟨26, by omega⟩, ⟨5, by omega⟩)
  | 38, 2 => (⟨30, by omega⟩, ⟨5, by omega⟩)
  | 39, 0 => (⟨3, by omega⟩, ⟨1, by omega⟩)
  | 39, 1 => (⟨27, by omega⟩, ⟨5, by omega⟩)
  | 39, 2 => (⟨31, by omega⟩, ⟨5, by omega⟩)
  | 40, 0 => (⟨4, by omega⟩, ⟨0, by omega⟩)
  | 40, 1 => (⟨24, by omega⟩, ⟨2, by omega⟩)
  | 40, 2 => (⟨32, by omega⟩, ⟨4, by omega⟩)
  | 41, 0 => (⟨4, by omega⟩, ⟨1, by omega⟩)
  | 41, 1 => (⟨25, by omega⟩, ⟨2, by omega⟩)
  | 41, 2 => (⟨33, by omega⟩, ⟨4, by omega⟩)
  | 42, 0 => (⟨5, by omega⟩, ⟨0, by omega⟩)
  | 42, 1 => (⟨24, by omega⟩, ⟨3, by omega⟩)
  | 42, 2 => (⟨34, by omega⟩, ⟨4, by omega⟩)
  | 43, 0 => (⟨5, by omega⟩, ⟨1, by omega⟩)
  | 43, 1 => (⟨25, by omega⟩, ⟨3, by omega⟩)
  | 43, 2 => (⟨35, by omega⟩, ⟨4, by omega⟩)
  | 44, 0 => (⟨6, by omega⟩, ⟨0, by omega⟩)
  | 44, 1 => (⟨26, by omega⟩, ⟨2, by omega⟩)
  | 44, 2 => (⟨32, by omega⟩, ⟨5, by omega⟩)
  | 45, 0 => (⟨6, by omega⟩, ⟨1, by omega⟩)
  | 45, 1 => (⟨27, by omega⟩, ⟨2, by omega⟩)
  | 45, 2 => (⟨33, by omega⟩, ⟨5, by omega⟩)
  | 46, 0 => (⟨7, by omega⟩, ⟨0, by omega⟩)
  | 46, 1 => (⟨26, by omega⟩, ⟨3, by omega⟩)
  | 46, 2 => (⟨34, by omega⟩, ⟨5, by omega⟩)
  | 47, 0 => (⟨7, by omega⟩, ⟨1, by omega⟩)
  | 47, 1 => (⟨27, by omega⟩, ⟨3, by omega⟩)
  | 47, 2 => (⟨35, by omega⟩, ⟨5, by omega⟩)
  | 48, 0 => (⟨8, by omega⟩, ⟨0, by omega⟩)
  | 48, 1 => (⟨28, by omega⟩, ⟨2, by omega⟩)
  | 48, 2 => (⟨32, by omega⟩, ⟨2, by omega⟩)
  | 49, 0 => (⟨8, by omega⟩, ⟨1, by omega⟩)
  | 49, 1 => (⟨29, by omega⟩, ⟨2, by omega⟩)
  | 49, 2 => (⟨33, by omega⟩, ⟨2, by omega⟩)
  | 50, 0 => (⟨9, by omega⟩, ⟨0, by omega⟩)
  | 50, 1 => (⟨28, by omega⟩, ⟨3, by omega⟩)
  | 50, 2 => (⟨34, by omega⟩, ⟨2, by omega⟩)
  | 51, 0 => (⟨9, by omega⟩, ⟨1, by omega⟩)
  | 51, 1 => (⟨29, by omega⟩, ⟨3, by omega⟩)
  | 51, 2 => (⟨35, by omega⟩, ⟨2, by omega⟩)
  | 52, 0 => (⟨10, by omega⟩, ⟨0, by omega⟩)
  | 52, 1 => (⟨30, by omega⟩, ⟨2, by omega⟩)
  | 52, 2 => (⟨32, by omega⟩, ⟨3, by omega⟩)
  | 53, 0 => (⟨10, by omega⟩, ⟨1, by omega⟩)
  | 53, 1 => (⟨31, by omega⟩, ⟨2, by omega⟩)
  | 53, 2 => (⟨33, by omega⟩, ⟨3, by omega⟩)
  | 54, 0 => (⟨11, by omega⟩, ⟨0, by omega⟩)
  | 54, 1 => (⟨30, by omega⟩, ⟨3, by omega⟩)
  | 54, 2 => (⟨34, by omega⟩, ⟨3, by omega⟩)
  | 55, 0 => (⟨11, by omega⟩, ⟨1, by omega⟩)
  | 55, 1 => (⟨31, by omega⟩, ⟨3, by omega⟩)
  | 55, 2 => (⟨35, by omega⟩, ⟨3, by omega⟩)
  | 56, 0 => (⟨12, by omega⟩, ⟨0, by omega⟩)
  | 56, 1 => (⟨24, by omega⟩, ⟨0, by omega⟩)
  | 56, 2 => (⟨36, by omega⟩, ⟨4, by omega⟩)
  | 57, 0 => (⟨12, by omega⟩, ⟨1, by omega⟩)
  | 57, 1 => (⟨25, by omega⟩, ⟨0, by omega⟩)
  | 57, 2 => (⟨37, by omega⟩, ⟨4, by omega⟩)
  | 58, 0 => (⟨13, by omega⟩, ⟨0, by omega⟩)
  | 58, 1 => (⟨24, by omega⟩, ⟨1, by omega⟩)
  | 58, 2 => (⟨38, by omega⟩, ⟨4, by omega⟩)
  | 59, 0 => (⟨13, by omega⟩, ⟨1, by omega⟩)
  | 59, 1 => (⟨25, by omega⟩, ⟨1, by omega⟩)
  | 59, 2 => (⟨39, by omega⟩, ⟨4, by omega⟩)
  | 60, 0 => (⟨14, by omega⟩, ⟨0, by omega⟩)
  | 60, 1 => (⟨26, by omega⟩, ⟨0, by omega⟩)
  | 60, 2 => (⟨36, by omega⟩, ⟨5, by omega⟩)
  | 61, 0 => (⟨14, by omega⟩, ⟨1, by omega⟩)
  | 61, 1 => (⟨27, by omega⟩, ⟨0, by omega⟩)
  | 61, 2 => (⟨37, by omega⟩, ⟨5, by omega⟩)
  | 62, 0 => (⟨15, by omega⟩, ⟨0, by omega⟩)
  | 62, 1 => (⟨26, by omega⟩, ⟨1, by omega⟩)
  | 62, 2 => (⟨38, by omega⟩, ⟨5, by omega⟩)
  | 63, 0 => (⟨15, by omega⟩, ⟨1, by omega⟩)
  | 63, 1 => (⟨27, by omega⟩, ⟨1, by omega⟩)
  | 63, 2 => (⟨39, by omega⟩, ⟨5, by omega⟩)
  | 64, 0 => (⟨16, by omega⟩, ⟨0, by omega⟩)
  | 64, 1 => (⟨28, by omega⟩, ⟨0, by omega⟩)
  | 64, 2 => (⟨36, by omega⟩, ⟨2, by omega⟩)
  | 65, 0 => (⟨16, by omega⟩, ⟨1, by omega⟩)
  | 65, 1 => (⟨29, by omega⟩, ⟨0, by omega⟩)
  | 65, 2 => (⟨37, by omega⟩, ⟨2, by omega⟩)
  | 66, 0 => (⟨17, by omega⟩, ⟨0, by omega⟩)
  | 66, 1 => (⟨28, by omega⟩, ⟨1, by omega⟩)
  | 66, 2 => (⟨38, by omega⟩, ⟨2, by omega⟩)
  | 67, 0 => (⟨17, by omega⟩, ⟨1, by omega⟩)
  | 67, 1 => (⟨29, by omega⟩, ⟨1, by omega⟩)
  | 67, 2 => (⟨39, by omega⟩, ⟨2, by omega⟩)
  | 68, 0 => (⟨18, by omega⟩, ⟨0, by omega⟩)
  | 68, 1 => (⟨30, by omega⟩, ⟨0, by omega⟩)
  | 68, 2 => (⟨36, by omega⟩, ⟨3, by omega⟩)
  | 69, 0 => (⟨18, by omega⟩, ⟨1, by omega⟩)
  | 69, 1 => (⟨31, by omega⟩, ⟨0, by omega⟩)
  | 69, 2 => (⟨37, by omega⟩, ⟨3, by omega⟩)
  | 70, 0 => (⟨19, by omega⟩, ⟨0, by omega⟩)
  | 70, 1 => (⟨30, by omega⟩, ⟨1, by omega⟩)
  | 70, 2 => (⟨38, by omega⟩, ⟨3, by omega⟩)
  | 71, 0 => (⟨19, by omega⟩, ⟨1, by omega⟩)
  | 71, 1 => (⟨31, by omega⟩, ⟨1, by omega⟩)
  | 71, 2 => (⟨39, by omega⟩, ⟨3, by omega⟩)
  | 72, 0 => (⟨20, by omega⟩, ⟨0, by omega⟩)
  | 72, 1 => (⟨32, by omega⟩, ⟨0, by omega⟩)
  | 72, 2 => (⟨36, by omega⟩, ⟨0, by omega⟩)
  | 73, 0 => (⟨20, by omega⟩, ⟨1, by omega⟩)
  | 73, 1 => (⟨33, by omega⟩, ⟨0, by omega⟩)
  | 73, 2 => (⟨37, by omega⟩, ⟨0, by omega⟩)
  | 74, 0 => (⟨21, by omega⟩, ⟨0, by omega⟩)
  | 74, 1 => (⟨32, by omega⟩, ⟨1, by omega⟩)
  | 74, 2 => (⟨38, by omega⟩, ⟨0, by omega⟩)
  | 75, 0 => (⟨21, by omega⟩, ⟨1, by omega⟩)
  | 75, 1 => (⟨33, by omega⟩, ⟨1, by omega⟩)
  | 75, 2 => (⟨39, by omega⟩, ⟨0, by omega⟩)
  | 76, 0 => (⟨22, by omega⟩, ⟨0, by omega⟩)
  | 76, 1 => (⟨34, by omega⟩, ⟨0, by omega⟩)
  | 76, 2 => (⟨36, by omega⟩, ⟨1, by omega⟩)
  | 77, 0 => (⟨22, by omega⟩, ⟨1, by omega⟩)
  | 77, 1 => (⟨35, by omega⟩, ⟨0, by omega⟩)
  | 77, 2 => (⟨37, by omega⟩, ⟨1, by omega⟩)
  | 78, 0 => (⟨23, by omega⟩, ⟨0, by omega⟩)
  | 78, 1 => (⟨34, by omega⟩, ⟨1, by omega⟩)
  | 78, 2 => (⟨38, by omega⟩, ⟨1, by omega⟩)
  | 79, 0 => (⟨23, by omega⟩, ⟨1, by omega⟩)
  | 79, 1 => (⟨35, by omega⟩, ⟨1, by omega⟩)
  | _, _ => (⟨39, by omega⟩, ⟨1, by omega⟩)

def sqNeighbors (F : Fin 40) (j : Fin 6) : Fin 40 × Fin 40 :=
  match F.val, j.val with

  | 0, 0 => (⟨24, by omega⟩, ⟨28, by omega⟩)
  | 0, 1 => (⟨25, by omega⟩, ⟨29, by omega⟩)
  | 0, 2 => (⟨12, by omega⟩, ⟨16, by omega⟩)
  | 0, 3 => (⟨13, by omega⟩, ⟨17, by omega⟩)
  | 0, 4 => (⟨4, by omega⟩, ⟨8, by omega⟩)
  | 0, 5 => (⟨5, by omega⟩, ⟨9, by omega⟩)
  | 1, 0 => (⟨24, by omega⟩, ⟨30, by omega⟩)
  | 1, 1 => (⟨25, by omega⟩, ⟨31, by omega⟩)
  | 1, 2 => (⟨12, by omega⟩, ⟨18, by omega⟩)
  | 1, 3 => (⟨13, by omega⟩, ⟨19, by omega⟩)
  | 1, 4 => (⟨4, by omega⟩, ⟨10, by omega⟩)
  | 1, 5 => (⟨5, by omega⟩, ⟨11, by omega⟩)
  | 2, 0 => (⟨26, by omega⟩, ⟨28, by omega⟩)
  | 2, 1 => (⟨27, by omega⟩, ⟨29, by omega⟩)
  | 2, 2 => (⟨14, by omega⟩, ⟨16, by omega⟩)
  | 2, 3 => (⟨15, by omega⟩, ⟨17, by omega⟩)
  | 2, 4 => (⟨6, by omega⟩, ⟨8, by omega⟩)
  | 2, 5 => (⟨7, by omega⟩, ⟨9, by omega⟩)
  | 3, 0 => (⟨26, by omega⟩, ⟨30, by omega⟩)
  | 3, 1 => (⟨27, by omega⟩, ⟨31, by omega⟩)
  | 3, 2 => (⟨14, by omega⟩, ⟨18, by omega⟩)
  | 3, 3 => (⟨15, by omega⟩, ⟨19, by omega⟩)
  | 3, 4 => (⟨6, by omega⟩, ⟨10, by omega⟩)
  | 3, 5 => (⟨7, by omega⟩, ⟨11, by omega⟩)
  | 4, 0 => (⟨24, by omega⟩, ⟨32, by omega⟩)
  | 4, 1 => (⟨25, by omega⟩, ⟨33, by omega⟩)
  | 4, 2 => (⟨12, by omega⟩, ⟨20, by omega⟩)
  | 4, 3 => (⟨13, by omega⟩, ⟨21, by omega⟩)
  | 4, 4 => (⟨0, by omega⟩, ⟨8, by omega⟩)
  | 4, 5 => (⟨1, by omega⟩, ⟨10, by omega⟩)
  | 5, 0 => (⟨24, by omega⟩, ⟨34, by omega⟩)
  | 5, 1 => (⟨25, by omega⟩, ⟨35, by omega⟩)
  | 5, 2 => (⟨12, by omega⟩, ⟨22, by omega⟩)
  | 5, 3 => (⟨13, by omega⟩, ⟨23, by omega⟩)
  | 5, 4 => (⟨0, by omega⟩, ⟨9, by omega⟩)
  | 5, 5 => (⟨1, by omega⟩, ⟨11, by omega⟩)
  | 6, 0 => (⟨26, by omega⟩, ⟨32, by omega⟩)
  | 6, 1 => (⟨27, by omega⟩, ⟨33, by omega⟩)
  | 6, 2 => (⟨14, by omega⟩, ⟨20, by omega⟩)
  | 6, 3 => (⟨15, by omega⟩, ⟨21, by omega⟩)
  | 6, 4 => (⟨2, by omega⟩, ⟨8, by omega⟩)
  | 6, 5 => (⟨3, by omega⟩, ⟨10, by omega⟩)
  | 7, 0 => (⟨26, by omega⟩, ⟨34, by omega⟩)
  | 7, 1 => (⟨27, by omega⟩, ⟨35, by omega⟩)
  | 7, 2 => (⟨14, by omega⟩, ⟨22, by omega⟩)
  | 7, 3 => (⟨15, by omega⟩, ⟨23, by omega⟩)
  | 7, 4 => (⟨2, by omega⟩, ⟨9, by omega⟩)
  | 7, 5 => (⟨3, by omega⟩, ⟨11, by omega⟩)
  | 8, 0 => (⟨28, by omega⟩, ⟨32, by omega⟩)
  | 8, 1 => (⟨29, by omega⟩, ⟨33, by omega⟩)
  | 8, 2 => (⟨16, by omega⟩, ⟨20, by omega⟩)
  | 8, 3 => (⟨17, by omega⟩, ⟨21, by omega⟩)
  | 8, 4 => (⟨0, by omega⟩, ⟨4, by omega⟩)
  | 8, 5 => (⟨2, by omega⟩, ⟨6, by omega⟩)
  | 9, 0 => (⟨28, by omega⟩, ⟨34, by omega⟩)
  | 9, 1 => (⟨29, by omega⟩, ⟨35, by omega⟩)
  | 9, 2 => (⟨16, by omega⟩, ⟨22, by omega⟩)
  | 9, 3 => (⟨17, by omega⟩, ⟨23, by omega⟩)
  | 9, 4 => (⟨0, by omega⟩, ⟨5, by omega⟩)
  | 9, 5 => (⟨2, by omega⟩, ⟨7, by omega⟩)
  | 10, 0 => (⟨30, by omega⟩, ⟨32, by omega⟩)
  | 10, 1 => (⟨31, by omega⟩, ⟨33, by omega⟩)
  | 10, 2 => (⟨18, by omega⟩, ⟨20, by omega⟩)
  | 10, 3 => (⟨19, by omega⟩, ⟨21, by omega⟩)
  | 10, 4 => (⟨1, by omega⟩, ⟨4, by omega⟩)
  | 10, 5 => (⟨3, by omega⟩, ⟨6, by omega⟩)
  | 11, 0 => (⟨30, by omega⟩, ⟨34, by omega⟩)
  | 11, 1 => (⟨31, by omega⟩, ⟨35, by omega⟩)
  | 11, 2 => (⟨18, by omega⟩, ⟨22, by omega⟩)
  | 11, 3 => (⟨19, by omega⟩, ⟨23, by omega⟩)
  | 11, 4 => (⟨1, by omega⟩, ⟨5, by omega⟩)
  | 11, 5 => (⟨3, by omega⟩, ⟨7, by omega⟩)
  | 12, 0 => (⟨24, by omega⟩, ⟨36, by omega⟩)
  | 12, 1 => (⟨25, by omega⟩, ⟨37, by omega⟩)
  | 12, 2 => (⟨4, by omega⟩, ⟨20, by omega⟩)
  | 12, 3 => (⟨5, by omega⟩, ⟨22, by omega⟩)
  | 12, 4 => (⟨0, by omega⟩, ⟨16, by omega⟩)
  | 12, 5 => (⟨1, by omega⟩, ⟨18, by omega⟩)
  | 13, 0 => (⟨24, by omega⟩, ⟨38, by omega⟩)
  | 13, 1 => (⟨25, by omega⟩, ⟨39, by omega⟩)
  | 13, 2 => (⟨4, by omega⟩, ⟨21, by omega⟩)
  | 13, 3 => (⟨5, by omega⟩, ⟨23, by omega⟩)
  | 13, 4 => (⟨0, by omega⟩, ⟨17, by omega⟩)
  | 13, 5 => (⟨1, by omega⟩, ⟨19, by omega⟩)
  | 14, 0 => (⟨26, by omega⟩, ⟨36, by omega⟩)
  | 14, 1 => (⟨27, by omega⟩, ⟨37, by omega⟩)
  | 14, 2 => (⟨6, by omega⟩, ⟨20, by omega⟩)
  | 14, 3 => (⟨7, by omega⟩, ⟨22, by omega⟩)
  | 14, 4 => (⟨2, by omega⟩, ⟨16, by omega⟩)
  | 14, 5 => (⟨3, by omega⟩, ⟨18, by omega⟩)
  | 15, 0 => (⟨26, by omega⟩, ⟨38, by omega⟩)
  | 15, 1 => (⟨27, by omega⟩, ⟨39, by omega⟩)
  | 15, 2 => (⟨6, by omega⟩, ⟨21, by omega⟩)
  | 15, 3 => (⟨7, by omega⟩, ⟨23, by omega⟩)
  | 15, 4 => (⟨2, by omega⟩, ⟨17, by omega⟩)
  | 15, 5 => (⟨3, by omega⟩, ⟨19, by omega⟩)
  | 16, 0 => (⟨28, by omega⟩, ⟨36, by omega⟩)
  | 16, 1 => (⟨29, by omega⟩, ⟨37, by omega⟩)
  | 16, 2 => (⟨8, by omega⟩, ⟨20, by omega⟩)
  | 16, 3 => (⟨9, by omega⟩, ⟨22, by omega⟩)
  | 16, 4 => (⟨0, by omega⟩, ⟨12, by omega⟩)
  | 16, 5 => (⟨2, by omega⟩, ⟨14, by omega⟩)
  | 17, 0 => (⟨28, by omega⟩, ⟨38, by omega⟩)
  | 17, 1 => (⟨29, by omega⟩, ⟨39, by omega⟩)
  | 17, 2 => (⟨8, by omega⟩, ⟨21, by omega⟩)
  | 17, 3 => (⟨9, by omega⟩, ⟨23, by omega⟩)
  | 17, 4 => (⟨0, by omega⟩, ⟨13, by omega⟩)
  | 17, 5 => (⟨2, by omega⟩, ⟨15, by omega⟩)
  | 18, 0 => (⟨30, by omega⟩, ⟨36, by omega⟩)
  | 18, 1 => (⟨31, by omega⟩, ⟨37, by omega⟩)
  | 18, 2 => (⟨10, by omega⟩, ⟨20, by omega⟩)
  | 18, 3 => (⟨11, by omega⟩, ⟨22, by omega⟩)
  | 18, 4 => (⟨1, by omega⟩, ⟨12, by omega⟩)
  | 18, 5 => (⟨3, by omega⟩, ⟨14, by omega⟩)
  | 19, 0 => (⟨30, by omega⟩, ⟨38, by omega⟩)
  | 19, 1 => (⟨31, by omega⟩, ⟨39, by omega⟩)
  | 19, 2 => (⟨10, by omega⟩, ⟨21, by omega⟩)
  | 19, 3 => (⟨11, by omega⟩, ⟨23, by omega⟩)
  | 19, 4 => (⟨1, by omega⟩, ⟨13, by omega⟩)
  | 19, 5 => (⟨3, by omega⟩, ⟨15, by omega⟩)
  | 20, 0 => (⟨32, by omega⟩, ⟨36, by omega⟩)
  | 20, 1 => (⟨33, by omega⟩, ⟨37, by omega⟩)
  | 20, 2 => (⟨8, by omega⟩, ⟨16, by omega⟩)
  | 20, 3 => (⟨10, by omega⟩, ⟨18, by omega⟩)
  | 20, 4 => (⟨4, by omega⟩, ⟨12, by omega⟩)
  | 20, 5 => (⟨6, by omega⟩, ⟨14, by omega⟩)
  | 21, 0 => (⟨32, by omega⟩, ⟨38, by omega⟩)
  | 21, 1 => (⟨33, by omega⟩, ⟨39, by omega⟩)
  | 21, 2 => (⟨8, by omega⟩, ⟨17, by omega⟩)
  | 21, 3 => (⟨10, by omega⟩, ⟨19, by omega⟩)
  | 21, 4 => (⟨4, by omega⟩, ⟨13, by omega⟩)
  | 21, 5 => (⟨6, by omega⟩, ⟨15, by omega⟩)
  | 22, 0 => (⟨34, by omega⟩, ⟨36, by omega⟩)
  | 22, 1 => (⟨35, by omega⟩, ⟨37, by omega⟩)
  | 22, 2 => (⟨9, by omega⟩, ⟨16, by omega⟩)
  | 22, 3 => (⟨11, by omega⟩, ⟨18, by omega⟩)
  | 22, 4 => (⟨5, by omega⟩, ⟨12, by omega⟩)
  | 22, 5 => (⟨7, by omega⟩, ⟨14, by omega⟩)
  | 23, 0 => (⟨34, by omega⟩, ⟨38, by omega⟩)
  | 23, 1 => (⟨35, by omega⟩, ⟨39, by omega⟩)
  | 23, 2 => (⟨9, by omega⟩, ⟨17, by omega⟩)
  | 23, 3 => (⟨11, by omega⟩, ⟨19, by omega⟩)
  | 23, 4 => (⟨5, by omega⟩, ⟨13, by omega⟩)
  | 23, 5 => (⟨7, by omega⟩, ⟨15, by omega⟩)
  | 24, 0 => (⟨12, by omega⟩, ⟨36, by omega⟩)
  | 24, 1 => (⟨13, by omega⟩, ⟨38, by omega⟩)
  | 24, 2 => (⟨4, by omega⟩, ⟨32, by omega⟩)
  | 24, 3 => (⟨5, by omega⟩, ⟨34, by omega⟩)
  | 24, 4 => (⟨0, by omega⟩, ⟨28, by omega⟩)
  | 24, 5 => (⟨1, by omega⟩, ⟨30, by omega⟩)
  | 25, 0 => (⟨12, by omega⟩, ⟨37, by omega⟩)
  | 25, 1 => (⟨13, by omega⟩, ⟨39, by omega⟩)
  | 25, 2 => (⟨4, by omega⟩, ⟨33, by omega⟩)
  | 25, 3 => (⟨5, by omega⟩, ⟨35, by omega⟩)
  | 25, 4 => (⟨0, by omega⟩, ⟨29, by omega⟩)
  | 25, 5 => (⟨1, by omega⟩, ⟨31, by omega⟩)
  | 26, 0 => (⟨14, by omega⟩, ⟨36, by omega⟩)
  | 26, 1 => (⟨15, by omega⟩, ⟨38, by omega⟩)
  | 26, 2 => (⟨6, by omega⟩, ⟨32, by omega⟩)
  | 26, 3 => (⟨7, by omega⟩, ⟨34, by omega⟩)
  | 26, 4 => (⟨2, by omega⟩, ⟨28, by omega⟩)
  | 26, 5 => (⟨3, by omega⟩, ⟨30, by omega⟩)
  | 27, 0 => (⟨14, by omega⟩, ⟨37, by omega⟩)
  | 27, 1 => (⟨15, by omega⟩, ⟨39, by omega⟩)
  | 27, 2 => (⟨6, by omega⟩, ⟨33, by omega⟩)
  | 27, 3 => (⟨7, by omega⟩, ⟨35, by omega⟩)
  | 27, 4 => (⟨2, by omega⟩, ⟨29, by omega⟩)
  | 27, 5 => (⟨3, by omega⟩, ⟨31, by omega⟩)
  | 28, 0 => (⟨16, by omega⟩, ⟨36, by omega⟩)
  | 28, 1 => (⟨17, by omega⟩, ⟨38, by omega⟩)
  | 28, 2 => (⟨8, by omega⟩, ⟨32, by omega⟩)
  | 28, 3 => (⟨9, by omega⟩, ⟨34, by omega⟩)
  | 28, 4 => (⟨0, by omega⟩, ⟨24, by omega⟩)
  | 28, 5 => (⟨2, by omega⟩, ⟨26, by omega⟩)
  | 29, 0 => (⟨16, by omega⟩, ⟨37, by omega⟩)
  | 29, 1 => (⟨17, by omega⟩, ⟨39, by omega⟩)
  | 29, 2 => (⟨8, by omega⟩, ⟨33, by omega⟩)
  | 29, 3 => (⟨9, by omega⟩, ⟨35, by omega⟩)
  | 29, 4 => (⟨0, by omega⟩, ⟨25, by omega⟩)
  | 29, 5 => (⟨2, by omega⟩, ⟨27, by omega⟩)
  | 30, 0 => (⟨18, by omega⟩, ⟨36, by omega⟩)
  | 30, 1 => (⟨19, by omega⟩, ⟨38, by omega⟩)
  | 30, 2 => (⟨10, by omega⟩, ⟨32, by omega⟩)
  | 30, 3 => (⟨11, by omega⟩, ⟨34, by omega⟩)
  | 30, 4 => (⟨1, by omega⟩, ⟨24, by omega⟩)
  | 30, 5 => (⟨3, by omega⟩, ⟨26, by omega⟩)
  | 31, 0 => (⟨18, by omega⟩, ⟨37, by omega⟩)
  | 31, 1 => (⟨19, by omega⟩, ⟨39, by omega⟩)
  | 31, 2 => (⟨10, by omega⟩, ⟨33, by omega⟩)
  | 31, 3 => (⟨11, by omega⟩, ⟨35, by omega⟩)
  | 31, 4 => (⟨1, by omega⟩, ⟨25, by omega⟩)
  | 31, 5 => (⟨3, by omega⟩, ⟨27, by omega⟩)
  | 32, 0 => (⟨20, by omega⟩, ⟨36, by omega⟩)
  | 32, 1 => (⟨21, by omega⟩, ⟨38, by omega⟩)
  | 32, 2 => (⟨8, by omega⟩, ⟨28, by omega⟩)
  | 32, 3 => (⟨10, by omega⟩, ⟨30, by omega⟩)
  | 32, 4 => (⟨4, by omega⟩, ⟨24, by omega⟩)
  | 32, 5 => (⟨6, by omega⟩, ⟨26, by omega⟩)
  | 33, 0 => (⟨20, by omega⟩, ⟨37, by omega⟩)
  | 33, 1 => (⟨21, by omega⟩, ⟨39, by omega⟩)
  | 33, 2 => (⟨8, by omega⟩, ⟨29, by omega⟩)
  | 33, 3 => (⟨10, by omega⟩, ⟨31, by omega⟩)
  | 33, 4 => (⟨4, by omega⟩, ⟨25, by omega⟩)
  | 33, 5 => (⟨6, by omega⟩, ⟨27, by omega⟩)
  | 34, 0 => (⟨22, by omega⟩, ⟨36, by omega⟩)
  | 34, 1 => (⟨23, by omega⟩, ⟨38, by omega⟩)
  | 34, 2 => (⟨9, by omega⟩, ⟨28, by omega⟩)
  | 34, 3 => (⟨11, by omega⟩, ⟨30, by omega⟩)
  | 34, 4 => (⟨5, by omega⟩, ⟨24, by omega⟩)
  | 34, 5 => (⟨7, by omega⟩, ⟨26, by omega⟩)
  | 35, 0 => (⟨22, by omega⟩, ⟨37, by omega⟩)
  | 35, 1 => (⟨23, by omega⟩, ⟨39, by omega⟩)
  | 35, 2 => (⟨9, by omega⟩, ⟨29, by omega⟩)
  | 35, 3 => (⟨11, by omega⟩, ⟨31, by omega⟩)
  | 35, 4 => (⟨5, by omega⟩, ⟨25, by omega⟩)
  | 35, 5 => (⟨7, by omega⟩, ⟨27, by omega⟩)
  | 36, 0 => (⟨20, by omega⟩, ⟨32, by omega⟩)
  | 36, 1 => (⟨22, by omega⟩, ⟨34, by omega⟩)
  | 36, 2 => (⟨16, by omega⟩, ⟨28, by omega⟩)
  | 36, 3 => (⟨18, by omega⟩, ⟨30, by omega⟩)
  | 36, 4 => (⟨12, by omega⟩, ⟨24, by omega⟩)
  | 36, 5 => (⟨14, by omega⟩, ⟨26, by omega⟩)
  | 37, 0 => (⟨20, by omega⟩, ⟨33, by omega⟩)
  | 37, 1 => (⟨22, by omega⟩, ⟨35, by omega⟩)
  | 37, 2 => (⟨16, by omega⟩, ⟨29, by omega⟩)
  | 37, 3 => (⟨18, by omega⟩, ⟨31, by omega⟩)
  | 37, 4 => (⟨12, by omega⟩, ⟨25, by omega⟩)
  | 37, 5 => (⟨14, by omega⟩, ⟨27, by omega⟩)
  | 38, 0 => (⟨21, by omega⟩, ⟨32, by omega⟩)
  | 38, 1 => (⟨23, by omega⟩, ⟨34, by omega⟩)
  | 38, 2 => (⟨17, by omega⟩, ⟨28, by omega⟩)
  | 38, 3 => (⟨19, by omega⟩, ⟨30, by omega⟩)
  | 38, 4 => (⟨13, by omega⟩, ⟨24, by omega⟩)
  | 38, 5 => (⟨15, by omega⟩, ⟨26, by omega⟩)
  | 39, 0 => (⟨21, by omega⟩, ⟨33, by omega⟩)
  | 39, 1 => (⟨23, by omega⟩, ⟨35, by omega⟩)
  | 39, 2 => (⟨17, by omega⟩, ⟨29, by omega⟩)
  | 39, 3 => (⟨19, by omega⟩, ⟨31, by omega⟩)
  | 39, 4 => (⟨13, by omega⟩, ⟨25, by omega⟩)
  | _, _ => (⟨15, by omega⟩, ⟨27, by omega⟩)

/-- Raw sign equality of the two active players of square `q : Fin 80` at its `(0,0)` corner. -/
def sqPairEq (G : Fin 5 → Bits16) (q : Fin 80) : Bool :=
  let r0 := (G 0).toRaw; let r1 := (G 1).toRaw; let r2 := (G 2).toRaw
  let r3 := (G 3).toRaw; let r4 := (G 4).toRaw
  match q.val with

  | 0 => r0.q0.a == r1.q0.a
  | 1 => r0.q1.a == r1.q1.a
  | 2 => r0.q0.c == r1.q0.c
  | 3 => r0.q1.c == r1.q1.c
  | 4 => r0.q0.b == r1.q0.b
  | 5 => r0.q1.b == r1.q1.b
  | 6 => r0.q0.d == r1.q0.d
  | 7 => r0.q1.d == r1.q1.d
  | 8 => r0.q0.a == r2.q0.a
  | 9 => r0.q2.a == r2.q1.a
  | 10 => r0.q0.c == r2.q0.c
  | 11 => r0.q2.c == r2.q1.c
  | 12 => r0.q0.b == r2.q0.b
  | 13 => r0.q2.b == r2.q1.b
  | 14 => r0.q0.d == r2.q0.d
  | 15 => r0.q2.d == r2.q1.d
  | 16 => r0.q0.a == r3.q0.a
  | 17 => r0.q2.a == r3.q1.a
  | 18 => r0.q1.a == r3.q0.c
  | 19 => r0.q3.a == r3.q1.c
  | 20 => r0.q0.b == r3.q0.b
  | 21 => r0.q2.b == r3.q1.b
  | 22 => r0.q1.b == r3.q0.d
  | 23 => r0.q3.b == r3.q1.d
  | 24 => r0.q0.a == r4.q0.a
  | 25 => r0.q2.a == r4.q1.a
  | 26 => r0.q1.a == r4.q0.c
  | 27 => r0.q3.a == r4.q1.c
  | 28 => r0.q0.c == r4.q0.b
  | 29 => r0.q2.c == r4.q1.b
  | 30 => r0.q1.c == r4.q0.d
  | 31 => r0.q3.c == r4.q1.d
  | 32 => r1.q0.a == r2.q0.a
  | 33 => r1.q2.a == r2.q2.a
  | 34 => r1.q0.c == r2.q0.c
  | 35 => r1.q2.c == r2.q2.c
  | 36 => r1.q0.b == r2.q0.b
  | 37 => r1.q2.b == r2.q2.b
  | 38 => r1.q0.d == r2.q0.d
  | 39 => r1.q2.d == r2.q2.d
  | 40 => r1.q0.a == r3.q0.a
  | 41 => r1.q2.a == r3.q2.a
  | 42 => r1.q1.a == r3.q0.c
  | 43 => r1.q3.a == r3.q2.c
  | 44 => r1.q0.b == r3.q0.b
  | 45 => r1.q2.b == r3.q2.b
  | 46 => r1.q1.b == r3.q0.d
  | 47 => r1.q3.b == r3.q2.d
  | 48 => r1.q0.a == r4.q0.a
  | 49 => r1.q2.a == r4.q2.a
  | 50 => r1.q1.a == r4.q0.c
  | 51 => r1.q3.a == r4.q2.c
  | 52 => r1.q0.c == r4.q0.b
  | 53 => r1.q2.c == r4.q2.b
  | 54 => r1.q1.c == r4.q0.d
  | 55 => r1.q3.c == r4.q2.d
  | 56 => r2.q0.a == r3.q0.a
  | 57 => r2.q2.a == r3.q2.a
  | 58 => r2.q1.a == r3.q1.a
  | 59 => r2.q3.a == r3.q3.a
  | 60 => r2.q0.b == r3.q0.b
  | 61 => r2.q2.b == r3.q2.b
  | 62 => r2.q1.b == r3.q1.b
  | 63 => r2.q3.b == r3.q3.b
  | 64 => r2.q0.a == r4.q0.a
  | 65 => r2.q2.a == r4.q2.a
  | 66 => r2.q1.a == r4.q1.a
  | 67 => r2.q3.a == r4.q3.a
  | 68 => r2.q0.c == r4.q0.b
  | 69 => r2.q2.c == r4.q2.b
  | 70 => r2.q1.c == r4.q1.b
  | 71 => r2.q3.c == r4.q3.b
  | 72 => r3.q0.a == r4.q0.a
  | 73 => r3.q2.a == r4.q2.a
  | 74 => r3.q1.a == r4.q1.a
  | 75 => r3.q3.a == r4.q3.a
  | 76 => r3.q0.c == r4.q0.c
  | 77 => r3.q2.c == r4.q2.c
  | 78 => r3.q1.c == r4.q1.c
  | _ => r3.q3.c == r4.q3.c

lemma faceSq_sqFace (q : Fin 80) (k : Fin 3) :
    faceSq (sqFace q k).1 (sqFace q k).2 = q := by
  revert q k; decide

lemma sqFace_bijective :
    Function.Bijective (fun p : Fin 80 × Fin 3 => sqFace p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by decide⟩
  have hk_bool : (List.finRange 80).all (fun q =>
      (List.finRange 3).all (fun k1 => (List.finRange 3).all (fun k2 =>
        !(sqFace q k1 == sqFace q k2) || (k1 == k2)))) = true := by decide
  have hk : ∀ (q : Fin 80) (k1 k2 : Fin 3), sqFace q k1 = sqFace q k2 → k1 = k2 := by
    intro q k1 k2 heq
    have h1 := List.all_eq_true.mp hk_bool q (List.mem_finRange q)
    have h2 := List.all_eq_true.mp h1 k1 (List.mem_finRange k1)
    have h3 := List.all_eq_true.mp h2 k2 (List.mem_finRange k2)
    simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h3
    exact h3
  rintro ⟨q1, k1⟩ ⟨q2, k2⟩ h
  dsimp only at h
  have hq : q1 = q2 := by
    have h1 := faceSq_sqFace q1 k1
    have h2 := faceSq_sqFace q2 k2
    rw [h] at h1; exact h1.symm.trans h2
  subst hq
  exact Prod.ext rfl (hk q1 k1 k2 h)

def faceN2 (has2M : Fin 80 → Bool) (F : Fin 40) : ℕ :=
  ∑ j : Fin 6, if has2M (faceSq F j) then 1 else 0

def totalN2 (has2M : Fin 80 → Bool) : ℕ :=
  ∑ q : Fin 80, if has2M q then 1 else 0

theorem sum_faceN2_eq_three_n2 (has2M : Fin 80 → Bool) :
    (∑ F : Fin 40, (faceN2 has2M F : ℤ)) = 3 * (totalN2 has2M : ℤ) := by
  suffices hN : (∑ F : Fin 40, faceN2 has2M F) = 3 * totalN2 has2M by exact_mod_cast hN
  unfold faceN2 totalN2
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_bijective (fun p : Fin 80 × Fin 3 => sqFace p.1 p.2) sqFace_bijective
        (fun p : Fin 80 × Fin 3 => if has2M (faceSq (sqFace p.1 p.2).1 (sqFace p.1 p.2).2) then 1 else 0)
        (fun p : Fin 40 × Fin 6 => if has2M (faceSq p.1 p.2) then 1 else 0) (fun _ => rfl)]
  simp only [faceSq_sqFace]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.mul_sum]

def faceSqLocalCodeBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) (j : Fin 6) : ℕ :=
  match j.val with
  | 0 => evalSqCode b4 b5 b8 b9 b0 b1 b2 b3 false
  | 1 => evalSqCode b6 b7 b10 b11 b0 b1 b2 b3 true
  | 2 => evalSqCode b0 b1 b8 b10 b4 b5 b6 b7 false
  | 3 => evalSqCode b2 b3 b9 b11 b4 b5 b6 b7 true
  | 4 => evalSqCode b0 b2 b4 b6 b8 b9 b10 b11 false
  | _ => evalSqCode b1 b3 b5 b7 b8 b9 b10 b11 true

def faceSqLocalCode (G : Fin 5 → Bits16) (F : Fin 40) (j : Fin 6) : ℕ :=
  let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := faceRawBits G F
  faceSqLocalCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 j

def faceSqPairEqBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) (j : Fin 6) : Bool :=
  match j.val with
  | 0 => b4 == b8 | 1 => b6 == b10 | 2 => b0 == b8
  | 3 => b2 == b9 | 4 => b0 == b4  | _ => b1 == b5

lemma sqPairEq_faceSq (G : Fin 5 → Bits16) (F : Fin 40) (j : Fin 6) :
    sqPairEq G (faceSq F j) =
      let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := faceRawBits G F
      faceSqPairEqBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 j := by
  fin_cases F <;> fin_cases j <;> rfl

private lemma typeA_typeB_pairEq_ok :
    allQ12 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =>
      (!isTypeABits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 ||
        ((List.finRange 6).all (fun j => faceSqPairEqBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 j))) &&
      (!isTypeBBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 ||
        ((List.finRange 6).all (fun j =>
          !faceSqPairEqBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 j ||
          faceSqLocalCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 j == 16)))) = true := by
  decide

lemma face_typeA_neighbor_typeB_is_neg (G : Fin 5 → Bits16) (F B : Fin 40) (j jB : Fin 6)
    (hsh : faceSq F j = faceSq B jB)
    (hA : faceIsTypeA G F = true) (hB : faceIsTypeB G B = true) :
    faceSqLocalCode G B jB = 16 := by
  have h1 : sqPairEq G (faceSq F j) = true := by
    rw [sqPairEq_faceSq]
    unfold faceIsTypeA at hA
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, hrb⟩ :
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11,
          faceRawBits G F = (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := ⟨_,_,_,_,_,_,_,_,_,_,_,_, rfl⟩
    rw [hrb] at hA ⊢
    have h := allQ12_ok typeA_typeB_pairEq_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    simp only [hA, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.1 j (List.mem_finRange j)
  rw [hsh, sqPairEq_faceSq] at h1
  unfold faceIsTypeB at hB
  unfold faceSqLocalCode
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, hrb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11,
        faceRawBits G B = (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := ⟨_,_,_,_,_,_,_,_,_,_,_,_, rfl⟩
  rw [hrb] at hB h1 ⊢
  have h := allQ12_ok typeA_typeB_pairEq_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [hB, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  have hj := List.all_eq_true.mp h.2 jB (List.mem_finRange jB)
  simp only [h1, Bool.not_true, Bool.false_or, beq_iff_eq] at hj
  exact hj

def facePosN2 (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (F : Fin 40) : ℕ :=
  ∑ j : Fin 6, if has2M (faceSq F j) && (faceSqLocalCode G F j == 1) then 1 else 0

def faceNegN2 (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (F : Fin 40) : ℕ :=
  ∑ j : Fin 6, if has2M (faceSq F j) && (faceSqLocalCode G F j == 16) then 1 else 0

structure ValidQ5Game (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (n3F sF : Fin 40 → ℕ) : Prop where
  sq_cand : ∀ (F : Fin 40) (j : Fin 6), has2M (faceSq F j) = true →
    faceSqLocalCode G F j = 1 ∨ faceSqLocalCode G F j = 16
  subgame_valid : ∀ F : Fin 40,
    ∃ (p_sub n_sub c3_sub : ℕ) (iota3_sub : ℤ),
      p_sub ≤ faceSqCode G F % 16 ∧
      n_sub ≤ faceSqCode G F / 16 ∧
      ((c3_sub = 0 ∧ iota3_sub = 0) ∨ (c3_sub = 1 ∧ (iota3_sub = 1 ∨ iota3_sub = -1)) ∨ (c3_sub = 2 ∧ iota3_sub = 0)) ∧
      (faceHF G F : ℤ) + (p_sub : ℤ) - (n_sub : ℤ) + iota3_sub = 1 ∧
      facePosN2 G has2M F ≤ p_sub ∧
      faceNegN2 G has2M F ≤ n_sub ∧
      n3F F ≤ c3_sub
  slack_eq : ∀ F : Fin 40,
    faceHF G F + 2 * faceN2 has2M F + 6 * n3F F + sF F = 22

lemma faceN2_eq_pos_add_neg (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (n3F sF : Fin 40 → ℕ)
    (h : ValidQ5Game G has2M n3F sF) (F : Fin 40) :
    faceN2 has2M F = facePosN2 G has2M F + faceNegN2 G has2M F := by
  unfold faceN2 facePosN2 faceNegN2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hq : has2M (faceSq F j)
  · simp
  · rcases h.sq_cand F j hq with hc | hc <;> simp [hc]

private lemma nbit_patVal (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    let patVal : ℕ :=
      (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
      8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
      64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) + 256 * (if b8 then 1 else 0) +
      512 * (if b9 then 1 else 0) + 1024 * (if b10 then 1 else 0) + 2048 * (if b11 then 1 else 0)
    patVal < 4096 ∧
    nbit patVal 0 = b0 ∧ nbit patVal 1 = b1 ∧ nbit patVal 2 = b2 ∧ nbit patVal 3 = b3 ∧
    nbit patVal 4 = b4 ∧ nbit patVal 5 = b5 ∧ nbit patVal 6 = b6 ∧ nbit patVal 7 = b7 ∧
    nbit patVal 8 = b8 ∧ nbit patVal 9 = b9 ∧ nbit patVal 10 = b10 ∧ nbit patVal 11 = b11 := by
  have hok : allQ12 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =>
      let patVal : ℕ :=
        (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
        8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
        64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) + 256 * (if b8 then 1 else 0) +
        512 * (if b9 then 1 else 0) + 1024 * (if b10 then 1 else 0) + 2048 * (if b11 then 1 else 0)
      Nat.ble patVal 4095 &&
      (nbit patVal 0 == b0) && (nbit patVal 1 == b1) && (nbit patVal 2 == b2) && (nbit patVal 3 == b3) &&
      (nbit patVal 4 == b4) && (nbit patVal 5 == b5) && (nbit patVal 6 == b6) && (nbit patVal 7 == b7) &&
      (nbit patVal 8 == b8) && (nbit patVal 9 == b9) && (nbit patVal 10 == b10) && (nbit patVal 11 == b11)) = true := by
    decide
  have h := allQ12_ok hok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, e0⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, e10⟩, e11⟩
  exact ⟨by omega, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩

theorem faceSMin_le_sF (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (n3F sF : Fin 40 → ℕ)
    (h : ValidQ5Game G has2M n3F sF) (F : Fin 40) :
    faceSMin G F ≤ sF F := by
  rcases h.subgame_valid F with ⟨p_sub, n_sub, c3_sub, iota3_sub, hp_sub, hn_sub, hc3, hidx, hp, hn, h3⟩
  have h2 := faceN2_eq_pos_add_neg G has2M n3F sF h F
  have hsl := h.slack_eq F
  unfold faceSMin
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, hrb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11,
        faceRawBits G F = (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := ⟨_,_,_,_,_,_,_,_,_,_,_,_, rfl⟩
  rw [hrb]; dsimp only; rw [sMinTree_eq]
  have hnb := nbit_patVal b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  rcases hnb with ⟨hlt, e0, e1, e2, e3, e4, e5', e6, e7, e8, e9, e10, e11⟩
  set patVal : ℕ :=
    (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
    8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
    64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) + 256 * (if b8 then 1 else 0) +
    512 * (if b9 then 1 else 0) + 1024 * (if b10 then 1 else 0) + 2048 * (if b11 then 1 else 0)
  have hsm_eq : sMinBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 = sMinQ3 patVal := by
    unfold sMinQ3; rw [e0, e1, e2, e3, e4, e5', e6, e7, e8, e9, e10, e11]
  have hhf_eq : faceHF G F = hFQ3 patVal := by
    unfold faceHF hFQ3; rw [hrb]; dsimp only; rw [e0, e1, e2, e3, e4, e5', e6, e7, e8, e9, e10, e11]
  have hsc_eq : faceSqCode G F = sqCodeQ3 patVal := by
    unfold faceSqCode sqCodeQ3; rw [hrb]; dsimp only; rw [e0, e1, e2, e3, e4, e5', e6, e7, e8, e9, e10, e11]
  rw [hsm_eq]
  have hsub := sMinQ3_le_slack ⟨patVal, hlt⟩ p_sub n_sub c3_sub iota3_sub
    (by unfold sqCountsQ3; dsimp; rw [← hsc_eq]; exact hp_sub)
    (by unfold sqCountsQ3; dsimp; rw [← hsc_eq]; exact hn_sub)
    hc3 (by dsimp; rw [← hhf_eq]; exact hidx)
  dsimp at hsub
  rw [← hhf_eq] at hsub
  omega

theorem totalSMin_le_sum_sF (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (n3F sF : Fin 40 → ℕ)
    (h : ValidQ5Game G has2M n3F sF) :
    totalSMin G ≤ ∑ F : Fin 40, sF F :=
  Finset.sum_le_sum (fun F _ => faceSMin_le_sF G has2M n3F sF h F)

/-! ### 7. Exact Type-A / Type-B Coupling Bonus (Lemma 5 Part 3 in Pure Lean 4) -/

@[inline] def min2Of6 (c0 c2 : ℕ) : ℕ :=
  if Nat.ble 2 c0 then 0
  else if c0 == 1 then (if Nat.ble 1 c2 then 2 else 4)
  else if Nat.ble 2 c2 then 4
  else if c2 == 1 then 6 else 8

@[inline] def min3Of6 (c0 c2 : ℕ) : ℕ :=
  if Nat.ble 3 c0 then 0
  else if c0 == 2 then (if Nat.ble 1 c2 then 2 else 4)
  else if c0 == 1 then (if Nat.ble 2 c2 then 4 else if c2 == 1 then 6 else 8)
  else if Nat.ble 3 c2 then 6
  else if c2 == 2 then 8
  else if c2 == 1 then 10 else 12

@[inline] def sqTypeBWeight (G : Fin 5 → Bits16) (F : Fin 40) (j : Fin 6) : ℕ :=
  let (n1, n2) := sqNeighbors F j
  (if faceIsTypeB G n1 then 2 else 0) + (if faceIsTypeB G n2 then 2 else 0)

def faceCouplingBonus (G : Fin 5 → Bits16) (F : Fin 40) : ℕ :=
  if faceIsTypeA G F then
    let w0 := sqTypeBWeight G F 0; let w1 := sqTypeBWeight G F 1; let w2 := sqTypeBWeight G F 2
    let w3 := sqTypeBWeight G F 3; let w4 := sqTypeBWeight G F 4; let w5 := sqTypeBWeight G F 5
    let c0 := (if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
              (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0)
    let c2 := (if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
              (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0)
    nmin (min3Of6 c0 c2) (4 + min2Of6 c0 c2)
  else 0

def tripleFace (T : Fin 10) (fm : Fin 4) : Fin 40 := ⟨4 * T.val + fm.val, by omega⟩

def tripleCouplingBonus (G : Fin 5 → Bits16) (T : Fin 10) : ℕ :=
  faceCouplingBonus G (tripleFace T 0) + faceCouplingBonus G (tripleFace T 1) +
  faceCouplingBonus G (tripleFace T 2) + faceCouplingBonus G (tripleFace T 3)

def maxCouplingBonus (G : Fin 5 → Bits16) : ℕ :=
  nmax (tripleCouplingBonus G 0) (nmax (tripleCouplingBonus G 1)
  (nmax (tripleCouplingBonus G 2) (nmax (tripleCouplingBonus G 3)
  (nmax (tripleCouplingBonus G 4) (nmax (tripleCouplingBonus G 5)
  (nmax (tripleCouplingBonus G 6) (nmax (tripleCouplingBonus G 7)
  (nmax (tripleCouplingBonus G 8) (tripleCouplingBonus G 9)))))))))

lemma le_nmax_left (a b : ℕ) : a ≤ nmax a b := by
  unfold nmax; split_ifs with h <;> simp_all [Nat.ble_eq] <;> omega

lemma le_nmax_right (a b : ℕ) : b ≤ nmax a b := by
  unfold nmax; split_ifs with h <;> simp_all [Nat.ble_eq] <;> omega

lemma nmax_eq_or (a b : ℕ) : nmax a b = a ∨ nmax a b = b := by
  unfold nmax; split_ifs <;> [right; left] <;> rfl

lemma tripleCouplingBonus_le_max (G : Fin 5 → Bits16) (T : Fin 10) :
    tripleCouplingBonus G T ≤ maxCouplingBonus G := by
  unfold maxCouplingBonus
  fin_cases T
  · exact le_nmax_left _ _
  · exact le_trans (le_nmax_left _ _) (le_nmax_right _ _)
  · exact le_trans (le_nmax_left _ _) (le_trans (le_nmax_right _ _) (le_nmax_right _ _))
  · exact le_trans (le_nmax_left _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_nmax_right _ _)))
  · exact le_trans (le_nmax_left _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_nmax_right _ _))))
  · exact le_trans (le_nmax_left _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_nmax_right _ _)))))
  · exact le_trans (le_nmax_left _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_nmax_right _ _))))))
  · exact le_trans (le_nmax_left _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_nmax_right _ _)))))))
  · exact le_trans (le_nmax_left _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_nmax_right _ _))))))))
  · exact le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_trans (le_nmax_right _ _) (le_nmax_right _ _))))))))

lemma exists_triple_eq_maxCouplingBonus (G : Fin 5 → Bits16) :
    ∃ T : Fin 10, tripleCouplingBonus G T = maxCouplingBonus G := by
  unfold maxCouplingBonus
  rcases nmax_eq_or (tripleCouplingBonus G 0) _ with h0 | h0
  · exact ⟨0, h0.symm⟩
  rw [h0]
  rcases nmax_eq_or (tripleCouplingBonus G 1) _ with h1 | h1
  · exact ⟨1, h1.symm⟩
  rw [h1]
  rcases nmax_eq_or (tripleCouplingBonus G 2) _ with h2 | h2
  · exact ⟨2, h2.symm⟩
  rw [h2]
  rcases nmax_eq_or (tripleCouplingBonus G 3) _ with h3 | h3
  · exact ⟨3, h3.symm⟩
  rw [h3]
  rcases nmax_eq_or (tripleCouplingBonus G 4) _ with h4 | h4
  · exact ⟨4, h4.symm⟩
  rw [h4]
  rcases nmax_eq_or (tripleCouplingBonus G 5) _ with h5 | h5
  · exact ⟨5, h5.symm⟩
  rw [h5]
  rcases nmax_eq_or (tripleCouplingBonus G 6) _ with h6 | h6
  · exact ⟨6, h6.symm⟩
  rw [h6]
  rcases nmax_eq_or (tripleCouplingBonus G 7) _ with h7 | h7
  · exact ⟨7, h7.symm⟩
  rw [h7]
  rcases nmax_eq_or (tripleCouplingBonus G 8) (tripleCouplingBonus G 9) with h8 | h8
  · exact ⟨8, h8.symm⟩
  · exact ⟨9, h8.symm⟩

private lemma sum_missing_ge_min23 (i0 i1 i2 i3 i4 i5 : Fin 3) (m0 m1 m2 m3 m4 m5 : Bool) :
    let w0 := 2 * i0.val; let w1 := 2 * i1.val; let w2 := 2 * i2.val
    let w3 := 2 * i3.val; let w4 := 2 * i4.val; let w5 := 2 * i5.val
    let c0 := (if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
              (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0)
    let c2 := (if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
              (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0)
    let cnt := (if m0 then 1 else 0) + (if m1 then 1 else 0) + (if m2 then 1 else 0) +
               (if m3 then 1 else 0) + (if m4 then 1 else 0) + (if m5 then 1 else 0)
    let s := (if m0 then w0 else 0) + (if m1 then w1 else 0) + (if m2 then w2 else 0) +
             (if m3 then w3 else 0) + (if m4 then w4 else 0) + (if m5 then w5 else 0)
    (2 ≤ cnt → min2Of6 c0 c2 ≤ s) ∧ (3 ≤ cnt → min3Of6 c0 c2 ≤ s) := by
  have h1 : ∀ (i : Fin 3) (m : Bool),
      let w := 2 * i.val
      (if m then 1 else 0) =
        (if m && (w == 0) then 1 else 0) + (if m && (w == 2) then 1 else 0) + (if m && (w == 4) then 1 else 0) ∧
      (if m then w else 0) =
        2 * (if m && (w == 2) then 1 else 0) + 4 * (if m && (w == 4) then 1 else 0) ∧
      (if m && (w == 0) then 1 else 0) ≤ (if w == 0 then 1 else 0) ∧
      (if m && (w == 2) then 1 else 0) ≤ (if w == 2 then 1 else 0) := by
    intro i m; fin_cases i <;> cases m <;> decide
  have e0 := h1 i0 m0; have e1 := h1 i1 m1; have e2 := h1 i2 m2
  have e3 := h1 i3 m3; have e4 := h1 i4 m4; have e5 := h1 i5 m5
  dsimp only at e0 e1 e2 e3 e4 e5 ⊢
  constructor
  · unfold min2Of6; intro hcnt; split_ifs <;> simp_all [Nat.ble_eq] <;> omega
  · unfold min3Of6; intro hcnt; split_ifs <;> simp_all [Nat.ble_eq] <;> omega

private lemma typeA_typeB_props_ok :
    allQ12 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =>
      (!isTypeABits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 ||
        (!isTypeBBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 &&
         bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 0 &&
         hFQ3Bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 4 &&
         sqCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 96)) &&
      (!isTypeBBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 ||
        (bget12 sMinTree b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 0 &&
         hFQ3Bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 0 &&
         sqCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 36))) = true := by
  decide

lemma typeA_props (G : Fin 5 → Bits16) (F : Fin 40) (hA : faceIsTypeA G F = true) :
    faceIsTypeB G F = false ∧ faceSMin G F = 0 ∧ faceHF G F = 4 ∧ faceSqCode G F = 96 := by
  unfold faceIsTypeA at hA
  unfold faceIsTypeB faceSMin faceHF faceSqCode
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, hrb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11,
        faceRawBits G F = (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := ⟨_,_,_,_,_,_,_,_,_,_,_,_, rfl⟩
  rw [hrb] at hA ⊢; dsimp only at hA ⊢
  have h := allQ12_ok typeA_typeB_props_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [hA, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

lemma typeB_props (G : Fin 5 → Bits16) (F : Fin 40) (hB : faceIsTypeB G F = true) :
    faceSMin G F = 0 ∧ faceHF G F = 0 ∧ faceSqCode G F = 36 := by
  unfold faceIsTypeB at hB
  unfold faceSMin faceHF faceSqCode
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, hrb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11,
        faceRawBits G F = (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := ⟨_,_,_,_,_,_,_,_,_,_,_,_, rfl⟩
  rw [hrb] at hB ⊢; dsimp only at hB ⊢
  have h := allQ12_ok typeA_typeB_props_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [hB, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

private lemma typeB_neg_sq_count_ok :
    allQ12 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =>
      !isTypeBBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 ||
      ((if faceSqLocalCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 0 == 16 then 1 else 0) +
       (if faceSqLocalCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 1 == 16 then 1 else 0) +
       (if faceSqLocalCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 2 == 16 then 1 else 0) +
       (if faceSqLocalCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 3 == 16 then 1 else 0) +
       (if faceSqLocalCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 4 == 16 then 1 else 0) +
       (if faceSqLocalCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 5 == 16 then 1 else 0) == 2)) = true := by
  decide

lemma typeB_neg_sq_count (G : Fin 5 → Bits16) (B : Fin 40) (hB : faceIsTypeB G B = true) :
    (∑ j : Fin 6, if faceSqLocalCode G B j == 16 then 1 else 0) = 2 := by
  unfold faceIsTypeB at hB
  unfold faceSqLocalCode
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, hrb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11,
        faceRawBits G B = (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11) := ⟨_,_,_,_,_,_,_,_,_,_,_,_, rfl⟩
  rw [hrb] at hB ⊢; dsimp only at hB ⊢
  simp only [Fin.sum_univ_six]
  have h := allQ12_ok typeB_neg_sq_count_ok b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  simp only [hB, Bool.not_true, Bool.false_or] at h
  exact beq_iff_eq.mp h

/-- On any Type-A face `F`, `sF F` plus the weights of missing squares of `F` is at least `faceCouplingBonus G F`. -/
lemma typeA_face_coupling_ge (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (n3F sF : Fin 40 → ℕ)
    (h : ValidQ5Game G has2M n3F sF) (F : Fin 40) (hA : faceIsTypeA G F = true) :
    faceCouplingBonus G F ≤ sF F + ∑ j : Fin 6, if !has2M (faceSq F j) then sqTypeBWeight G F j else 0 := by
  have ⟨_, _, hhf4, hsc96⟩ := typeA_props G F hA
  rcases h.subgame_valid F with ⟨p_sub, n_sub, c3_sub, iota3_sub, hp_sub, hn_sub, hc3, hidx, hp, hn, h3⟩
  rw [hsc96] at hp_sub hn_sub
  rw [hhf4] at hidx
  have hp0 : p_sub = 0 := by omega
  subst hp0
  have hpos0 : facePosN2 G has2M F = 0 := by omega
  have h2eq := faceN2_eq_pos_add_neg G has2M n3F sF h F
  have hsl := h.slack_eq F
  rw [hhf4, h2eq, hpos0, Nat.zero_add] at hsl
  have hmiss_cnt : faceN2 has2M F + (∑ j : Fin 6, if !has2M (faceSq F j) then 1 else 0) = 6 := by
    unfold faceN2
    rw [← Finset.sum_add_distrib]
    have : ∀ j : Fin 6, (if has2M (faceSq F j) = true then 1 else 0) + (if (!has2M (faceSq F j)) = true then 1 else 0) = 1 := by
      intro j; cases has2M (faceSq F j) <;> decide
    simp [this]
  have hA_sl := typeA_valid_slack (faceNegN2 G has2M F) (n3F F) n_sub c3_sub iota3_sub
    (by omega) hn h3 hc3 (by omega)
  -- Extract Fin 3 indices for the 6 weights `sqTypeBWeight G F j ∈ {0, 2, 4}`
  have hw_idx : ∀ j : Fin 6, ∃ i : Fin 3, sqTypeBWeight G F j = 2 * i.val := by
    intro j; unfold sqTypeBWeight
    rcases sqNeighbors F j with ⟨n1, n2⟩; dsimp only
    cases faceIsTypeB G n1 <;> cases faceIsTypeB G n2
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨i0, e0⟩ := hw_idx 0; obtain ⟨i1, e1⟩ := hw_idx 1; obtain ⟨i2, e2⟩ := hw_idx 2
  obtain ⟨i3, e3⟩ := hw_idx 3; obtain ⟨i4, e4⟩ := hw_idx 4; obtain ⟨i5, e5'⟩ := hw_idx 5
  have hmin := sum_missing_ge_min23 i0 i1 i2 i3 i4 i5
    (!has2M (faceSq F 0)) (!has2M (faceSq F 1)) (!has2M (faceSq F 2))
    (!has2M (faceSq F 3)) (!has2M (faceSq F 4)) (!has2M (faceSq F 5))
  dsimp only at hmin
  rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5'] at hmin
  have hsum_w : (∑ j : Fin 6, if (!has2M (faceSq F j)) = true then sqTypeBWeight G F j else 0) =
      (if (!has2M (faceSq F 0)) = true then sqTypeBWeight G F 0 else 0) +
      (if (!has2M (faceSq F 1)) = true then sqTypeBWeight G F 1 else 0) +
      (if (!has2M (faceSq F 2)) = true then sqTypeBWeight G F 2 else 0) +
      (if (!has2M (faceSq F 3)) = true then sqTypeBWeight G F 3 else 0) +
      (if (!has2M (faceSq F 4)) = true then sqTypeBWeight G F 4 else 0) +
      (if (!has2M (faceSq F 5)) = true then sqTypeBWeight G F 5 else 0) := by
    simp only [Fin.sum_univ_six]; ring
  have hsum_c : (∑ j : Fin 6, if (!has2M (faceSq F j)) = true then 1 else 0) =
      (if (!has2M (faceSq F 0)) = true then 1 else 0) +
      (if (!has2M (faceSq F 1)) = true then 1 else 0) +
      (if (!has2M (faceSq F 2)) = true then 1 else 0) +
      (if (!has2M (faceSq F 3)) = true then 1 else 0) +
      (if (!has2M (faceSq F 4)) = true then 1 else 0) +
      (if (!has2M (faceSq F 5)) = true then 1 else 0) := by
    simp only [Fin.sum_univ_six]; ring
  unfold faceCouplingBonus
  simp only [hA, ↓reduceIte]
  rw [hsum_w]
  rw [hsum_c] at hmiss_cnt
  unfold nmin
  split_ifs with hle_m <;> simp only [Nat.ble_eq] at *
  all_goals
    rcases hA_sl with ⟨hc3_2, hn3, _⟩ | ⟨hc3_1, hn4, _⟩ | ⟨hc3_0, hn4, _⟩
    · have h3_ge : 3 ≤ (if (!has2M (faceSq F 0)) = true then 1 else 0) +
          (if (!has2M (faceSq F 1)) = true then 1 else 0) +
          (if (!has2M (faceSq F 2)) = true then 1 else 0) +
          (if (!has2M (faceSq F 3)) = true then 1 else 0) +
          (if (!has2M (faceSq F 4)) = true then 1 else 0) +
          (if (!has2M (faceSq F 5)) = true then 1 else 0) := by omega
      have := hmin.2 h3_ge; omega
    · have h2_ge : 2 ≤ (if (!has2M (faceSq F 0)) = true then 1 else 0) +
          (if (!has2M (faceSq F 1)) = true then 1 else 0) +
          (if (!has2M (faceSq F 2)) = true then 1 else 0) +
          (if (!has2M (faceSq F 3)) = true then 1 else 0) +
          (if (!has2M (faceSq F 4)) = true then 1 else 0) +
          (if (!has2M (faceSq F 5)) = true then 1 else 0) := by omega
      have := hmin.1 h2_ge; omega
    · have h2_ge : 2 ≤ (if (!has2M (faceSq F 0)) = true then 1 else 0) +
          (if (!has2M (faceSq F 1)) = true then 1 else 0) +
          (if (!has2M (faceSq F 2)) = true then 1 else 0) +
          (if (!has2M (faceSq F 3)) = true then 1 else 0) +
          (if (!has2M (faceSq F 4)) = true then 1 else 0) +
          (if (!has2M (faceSq F 5)) = true then 1 else 0) := by omega
      have := hmin.1 h2_ge; omega

/-- Incidence check: the 24 squares of a parallel triple `T` are pairwise distinct,
    and each neighbor `(sqNeighbors (tripleFace T fm) j).1 / .2` shares that exact square. -/
private lemma triple_sq_incidence_ok :
    (List.finRange 10).all (fun T =>
      (List.finRange 4).all (fun fm1 => (List.finRange 6).all (fun j1 =>
        let F1 := tripleFace T fm1
        let q1 := faceSq F1 j1
        let (n1, n2) := sqNeighbors F1 j1
        (n1 != F1) && (n2 != F1) && (n1 != n2) &&
        (n1.val / 4 != T.val) && (n2.val / 4 != T.val) &&
        ((List.finRange 6).any (fun jB => faceSq n1 jB == q1)) &&
        ((List.finRange 6).any (fun jB => faceSq n2 jB == q1)) &&
        ((List.finRange 4).all (fun fm2 => (List.finRange 6).all (fun j2 =>
          (faceSq (tripleFace T fm2) j2 != q1) || (fm1 == fm2 && j1 == j2))))))) = true := by
  decide

/-- Double-counting incidence of Type-B neighbor contributions across a parallel triple `T`:
    for any `has2M : Fin 80 → Bool` and any `B : Fin 40` with `faceIsTypeB G B = true`,
    `2 * (count of missing squares of Type-A faces of T bordering B) ≤ sF B`. -/
theorem parallel_triple_coupling_le_sum_slack
    (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (n3F sF : Fin 40 → ℕ)
    (h : ValidQ5Game G has2M n3F sF) (T : Fin 10) :
    totalSMin G + tripleCouplingBonus G T ≤ ∑ F : Fin 40, sF F := by
  -- For every B : Fin 40, let `contrib B` be `2 * #{(fm, j) in T | TypeA (tripleFace T fm) ∧ !has2M ∧ B ∈ sqNeighbors}`
  let hit (fm : Fin 4) (j : Fin 6) (B : Fin 40) : ℕ :=
    let F := tripleFace T fm
    if faceIsTypeA G F && !has2M (faceSq F j) && faceIsTypeB G B &&
       ((sqNeighbors F j).1 == B || (sqNeighbors F j).2 == B) then 2 else 0
  have hinc_T := List.all_eq_true.mp triple_sq_incidence_ok T (List.mem_finRange T)
  -- 1. Sum of `hit fm j B` over `B : Fin 40` equals `if TypeA ∧ !has2M then sqTypeBWeight else 0`
  have hsum_B : ∀ (fm : Fin 4) (j : Fin 6),
      (∑ B : Fin 40, hit fm j B) =
        if faceIsTypeA G (tripleFace T fm) && !has2M (faceSq (tripleFace T fm) j)
        then sqTypeBWeight G (tripleFace T fm) j else 0 := by
    intro fm j
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinc_T fm (List.mem_finRange fm)) j (List.mem_finRange j)
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    have hne12 : (sqNeighbors (tripleFace T fm) j).1 ≠ (sqNeighbors (tripleFace T fm) j).2 := h1.1.1.1.1.1.2
    dsimp only [hit]
    by_cases hcond : faceIsTypeA G (tripleFace T fm) && !has2M (faceSq (tripleFace T fm) j)
    · simp only [hcond, Bool.true_and, ↓reduceIte]
      unfold sqTypeBWeight
      set n1 := (sqNeighbors (tripleFace T fm) j).1
      set n2 := (sqNeighbors (tripleFace T fm) j).2
      have hrew : ∀ B : Fin 40,
          (if (faceIsTypeB G B && (n1 == B || n2 == B)) = true then 2 else 0) =
          (if B = n1 then (if faceIsTypeB G n1 = true then 2 else 0) else 0) +
          (if B = n2 then (if faceIsTypeB G n2 = true then 2 else 0) else 0) := by
        intro B
        by_cases hB1 : B = n1
        · subst hB1; simp [hne12.symm]
        · by_cases hB2 : B = n2
          · subst hB2; simp [hne12]
          · simp [hB1, hB2, Ne.symm hB1, Ne.symm hB2]
      simp only [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [Bool.not_eq_true] at hcond
      simp [hcond]
  -- 2. For every Type-B face `B`, `∑ fm, ∑ j, hit fm j B ≤ sF B`!
  have hB_bound : ∀ B : Fin 40, faceIsTypeB G B = true →
      (∑ fm : Fin 4, ∑ j : Fin 6, hit fm j B) ≤ sF B := by
    intro B hB
    -- Every (fm, j) hitting B maps injectively to a local square jB : Fin 6 of B with `!has2M (faceSq B jB)` and `localCode == 16`!
    let isMissNeg (jB : Fin 6) : ℕ :=
      if !has2M (faceSq B jB) && (faceSqLocalCode G B jB == 16) then 2 else 0
    have hle_jB : (∑ fm : Fin 4, ∑ j : Fin 6, hit fm j B) ≤ ∑ jB : Fin 6, isMissNeg jB := by
      -- Map each (fm, j) via `faceSq` into `Fin 80`, using distinctness of the 24 squares of T!
      have hsub1 : ∀ (fm : Fin 4) (j : Fin 6),
          hit fm j B ≤ ∑ jB : Fin 6, if faceSq (tripleFace T fm) j = faceSq B jB then isMissNeg jB else 0 := by
        intro fm j
        dsimp only [hit]
        split_ifs with hhit
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hhit
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinc_T fm (List.mem_finRange fm)) j (List.mem_finRange j)
          simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h1
          have hex : ∃ jB : Fin 6, faceSq (tripleFace T fm) j = faceSq B jB := by
            rcases hhit.2 with rfl | rfl
            · rcases h1.1.1.2 with ⟨jB, _, heq⟩; exact ⟨jB, heq.symm⟩
            · rcases h1.1.2 with ⟨jB, _, heq⟩; exact ⟨jB, heq.symm⟩
          rcases hex with ⟨jB, hsh⟩
          have hneg := face_typeA_neighbor_typeB_is_neg G (tripleFace T fm) B j jB hsh hhit.1.1.1 hB
          have hterm : isMissNeg jB = 2 := by
            dsimp only [isMissNeg]; rw [← hsh]; simp [hhit.1.1.2, hneg]
          calc 2 = if faceSq (tripleFace T fm) j = faceSq B jB then isMissNeg jB else 0 := by simp [hsh, hterm]
            _ ≤ ∑ jB' : Fin 6, if faceSq (tripleFace T fm) j = faceSq B jB' then isMissNeg jB' else 0 :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ jB)
        · exact Nat.zero_le _
      calc (∑ fm : Fin 4, ∑ j : Fin 6, hit fm j B)
          ≤ ∑ fm : Fin 4, ∑ j : Fin 6, ∑ jB : Fin 6,
              if faceSq (tripleFace T fm) j = faceSq B jB then isMissNeg jB else 0 :=
            Finset.sum_le_sum (fun fm _ => Finset.sum_le_sum (fun j _ => hsub1 fm j))
        _ = ∑ jB : Fin 6, ∑ fm : Fin 4, ∑ j : Fin 6,
              if faceSq (tripleFace T fm) j = faceSq B jB then isMissNeg jB else 0 := by
            trans (∑ fm : Fin 4, ∑ jB : Fin 6, ∑ j : Fin 6,
              if faceSq (tripleFace T fm) j = faceSq B jB then isMissNeg jB else 0)
            · apply Finset.sum_congr rfl; intro fm _; exact Finset.sum_comm
            · exact Finset.sum_comm
        _ ≤ ∑ jB : Fin 6, isMissNeg jB := by
            apply Finset.sum_le_sum; intro jB _
            by_cases hex : ∃ p : Fin 4 × Fin 6, faceSq (tripleFace T p.1) p.2 = faceSq B jB
            · rcases hex with ⟨⟨fm0, j0⟩, heq0⟩
              rw [← Fintype.sum_prod_type']
              have huniq : ∀ p : Fin 4 × Fin 6,
                  (if faceSq (tripleFace T p.1) p.2 = faceSq B jB then isMissNeg jB else 0) =
                  (if p = (fm0, j0) then isMissNeg jB else 0) := by
                intro ⟨fm, j⟩
                by_cases hpeq : (fm, j) = (fm0, j0)
                · subst hpeq; simp [heq0]
                · simp only [hpeq, ↓reduceIte]
                  split_ifs with heq1
                  · exfalso
                    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinc_T fm0 (List.mem_finRange fm0)) j0 (List.mem_finRange j0)
                    simp only [Bool.and_eq_true] at h1
                    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1.2 fm (List.mem_finRange fm)) j (List.mem_finRange j)
                    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2
                    rcases h2 with hne | ⟨rfl, rfl⟩
                    · exact hne (heq1.trans heq0.symm)
                    · exact hpeq rfl
                  · rfl
              simp [huniq]
            · rw [← Fintype.sum_prod_type']
              have hzero : ∀ p : Fin 4 × Fin 6,
                  (if faceSq (tripleFace T p.1) p.2 = faceSq B jB then isMissNeg jB else 0) = 0 := by
                intro p; split_ifs with h'; · exact absurd ⟨p, h'⟩ hex; · rfl
              simp [hzero]
    -- Now show `∑ jB : Fin 6, isMissNeg jB ≤ sF B` using `typeB_missing_negative_squares`!
    set mB : ℕ := ∑ jB : Fin 6, if !has2M (faceSq B jB) && (faceSqLocalCode G B jB == 16) then 1 else 0
    have hm_sum : (∑ jB : Fin 6, isMissNeg jB) = 2 * mB := by
      dsimp only [isMissNeg, mB]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro jB _; split_ifs <;> omega
    have hneg_tot := typeB_neg_sq_count G B hB
    have hm_add : faceNegN2 G has2M B + mB = 2 := by
      rw [← hneg_tot]; unfold faceNegN2; dsimp only [mB]
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro jB _
      cases has2M (faceSq B jB) <;> cases (faceSqLocalCode G B jB == 16) <;> decide
    have ⟨_, hhf0, hsc36⟩ := typeB_props G B hB
    rcases h.subgame_valid B with ⟨p_sub, n_sub, c3_sub, iota3_sub, hp_sub, hn_sub, hc3, hidx, hp, hn, h3⟩
    rw [hsc36] at hp_sub hn_sub
    rw [hhf0] at hidx
    have h2eq := faceN2_eq_pos_add_neg G has2M n3F sF h B
    have hsl := h.slack_eq B
    rw [hhf0, h2eq] at hsl
    have htb := typeB_missing_negative_squares mB (facePosN2 G has2M B) (faceNegN2 G has2M B) (n3F B)
      p_sub n_sub c3_sub iota3_sub (by omega) (by omega) (by omega) hp hn h3 (by omega) hc3 (by omega)
    omega
  -- 3. Combine per-face bounds across all 40 faces!
  have hsum_all :
      totalSMin G + tripleCouplingBonus G T ≤
      (∑ F : Fin 40,
        if F.val / 4 = T.val ∧ faceIsTypeA G F = true then sF F
        else if faceIsTypeB G F = true then sF F
        else sF F) := by
    -- Split `∑ F : Fin 40, faceSMin G F` + `tripleCouplingBonus G T`:
    have hT_bonus : tripleCouplingBonus G T ≤
        (∑ fm : Fin 4, if faceIsTypeA G (tripleFace T fm) = true then sF (tripleFace T fm) else 0) +
        (∑ fm : Fin 4, ∑ j : Fin 6, ∑ B : Fin 40, hit fm j B) := by
      unfold tripleCouplingBonus
      simp only [hsum_B, Fin.sum_univ_four]
      have hfm : ∀ fm : Fin 4,
          faceCouplingBonus G (tripleFace T fm) ≤
          (if faceIsTypeA G (tripleFace T fm) = true then sF (tripleFace T fm) else 0) +
          (∑ j : Fin 6, if (faceIsTypeA G (tripleFace T fm) && !has2M (faceSq (tripleFace T fm) j)) = true
            then sqTypeBWeight G (tripleFace T fm) j else 0) := by
        intro fm
        by_cases hA : faceIsTypeA G (tripleFace T fm) = true
        · simp only [hA, Bool.true_and, ↓reduceIte]
          exact typeA_face_coupling_ge G has2M n3F sF h (tripleFace T fm) hA
        · simp only [Bool.not_eq_true] at hA
          simp [faceCouplingBonus, hA]
      have h0 := hfm 0; have h1 := hfm 1; have h2 := hfm 2; have h3 := hfm 3
      omega
    have hB_total : (∑ fm : Fin 4, ∑ j : Fin 6, ∑ B : Fin 40, hit fm j B) ≤
        ∑ B : Fin 40, if faceIsTypeB G B = true then sF B else 0 := by
      calc (∑ fm : Fin 4, ∑ j : Fin 6, ∑ B : Fin 40, hit fm j B)
          = ∑ B : Fin 40, ∑ fm : Fin 4, ∑ j : Fin 6, hit fm j B := by
            trans (∑ fm : Fin 4, ∑ B : Fin 40, ∑ j : Fin 6, hit fm j B)
            · apply Finset.sum_congr rfl; intro fm _; exact Finset.sum_comm
            · exact Finset.sum_comm
        _ ≤ ∑ B : Fin 40, if faceIsTypeB G B = true then sF B else 0 := by
            apply Finset.sum_le_sum; intro B _
            by_cases hB : faceIsTypeB G B = true
            · simp only [hB, ↓reduceIte]; exact hB_bound B hB
            · simp only [Bool.not_eq_true] at hB
              have h0 : ∀ fm j, hit fm j B = 0 := fun fm j => by simp [hit, hB]
              simp [hB, h0]
    have hA_total : (∑ fm : Fin 4, if faceIsTypeA G (tripleFace T fm) = true then sF (tripleFace T fm) else 0) =
        ∑ F : Fin 40, if F.val / 4 = T.val ∧ faceIsTypeA G F = true then sF F else 0 := by
      have hrew : ∀ F : Fin 40,
          (if F.val / 4 = T.val ∧ faceIsTypeA G F = true then sF F else 0) =
          ∑ fm : Fin 4, if F = tripleFace T fm then (if faceIsTypeA G (tripleFace T fm) = true then sF (tripleFace T fm) else 0) else 0 := by
        intro F
        by_cases hT : F.val / 4 = T.val
        · set fm0 : Fin 4 := ⟨F.val % 4, Nat.mod_lt _ (by decide)⟩
          have hFeq : F = tripleFace T fm0 := by ext; simp [tripleFace, fm0]; omega
          have huniq : ∀ fm : Fin 4, (F = tripleFace T fm) ↔ fm = fm0 := by
            intro fm; constructor
            · intro h'; ext; have := congrArg Fin.val h'; simp [tripleFace, fm0] at this ⊢; omega
            · rintro rfl; exact hFeq
          simp only [hT, true_and, huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← hFeq]
        · simp only [hT, false_and, ↓reduceIte]
          symm; apply Finset.sum_eq_zero; intro fm _
          split_ifs with h'
          · exfalso; apply hT; have := congrArg Fin.val h'; simp [tripleFace] at this; omega
          · rfl
      simp only [hrew]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro fm _
      simp
    have hother : totalSMin G ≤
        ∑ F : Fin 40, if ¬(F.val / 4 = T.val ∧ faceIsTypeA G F = true) ∧ faceIsTypeB G F ≠ true then sF F else 0 := by
      unfold totalSMin
      apply Finset.sum_le_sum; intro F _
      by_cases hA : F.val / 4 = T.val ∧ faceIsTypeA G F = true
      · simp only [hA, not_true_eq_false, false_and, ↓reduceIte]
        have := (typeA_props G F hA.2).2.1; omega
      · by_cases hB : faceIsTypeB G F = true
        · simp only [hB, not_true_eq_false, and_false, ↓reduceIte]
          have := (typeB_props G F hB).1; omega
        · simp only [hA, hB, not_false_eq_true, and_self, ↓reduceIte]
          exact faceSMin_le_sF G has2M n3F sF h F
    -- Notice the three indicator sets on Fin 40 are pairwise disjoint!
    have hpart : ∀ F : Fin 40,
        (if ¬(F.val / 4 = T.val ∧ faceIsTypeA G F = true) ∧ faceIsTypeB G F ≠ true then sF F else 0) +
        (if F.val / 4 = T.val ∧ faceIsTypeA G F = true then sF F else 0) +
        (if faceIsTypeB G F = true then sF F else 0) = sF F := by
      intro F
      by_cases hA : F.val / 4 = T.val ∧ faceIsTypeA G F = true
      · have hnotB := (typeA_props G F hA.2).1
        simp [hA, hnotB]
      · by_cases hB : faceIsTypeB G F = true
        · simp [hA, hB]
        · simp [hA, hB]
    have hsum_part :
        (∑ F : Fin 40, if ¬(F.val / 4 = T.val ∧ faceIsTypeA G F = true) ∧ faceIsTypeB G F ≠ true then sF F else 0) +
        (∑ F : Fin 40, if F.val / 4 = T.val ∧ faceIsTypeA G F = true then sF F else 0) +
        (∑ F : Fin 40, if faceIsTypeB G F = true then sF F else 0) = ∑ F : Fin 40, sF F := by
      simp only [← Finset.sum_add_distrib, hpart]
    have hcomb : totalSMin G + tripleCouplingBonus G T ≤ ∑ F : Fin 40, sF F := by omega
    simpa using hcomb
  simpa using hsum_all

theorem maxCouplingBonus_le_sum_slack
    (G : Fin 5 → Bits16) (has2M : Fin 80 → Bool) (n3F sF : Fin 40 → ℕ)
    (h : ValidQ5Game G has2M n3F sF) :
    totalSMin G + maxCouplingBonus G ≤ ∑ F : Fin 40, sF F := by
  rcases exists_triple_eq_maxCouplingBonus G with ⟨T, hT⟩
  rw [← hT]
  exact parallel_triple_coupling_le_sum_slack G has2M n3F sF h T

/-! ### 8. Exact `B_5` Hypercube Symmetry Generators (`b5Flip0`, `b5Swap01..34`) -/

@[inline] def flipBit0 (g : Bits16) : Bits16 := ⟨g.q2, g.q3, g.q0, g.q1⟩
@[inline] def flipBit1 (g : Bits16) : Bits16 := ⟨g.q1, g.q0, g.q3, g.q2⟩
@[inline] def flipBit2 (g : Bits16) : Bits16 :=
  ⟨⟨g.q0.c, g.q0.d, g.q0.a, g.q0.b⟩, ⟨g.q1.c, g.q1.d, g.q1.a, g.q1.b⟩,
   ⟨g.q2.c, g.q2.d, g.q2.a, g.q2.b⟩, ⟨g.q3.c, g.q3.d, g.q3.a, g.q3.b⟩⟩
@[inline] def flipBit3 (g : Bits16) : Bits16 :=
  ⟨⟨g.q0.b, g.q0.a, g.q0.d, g.q0.c⟩, ⟨g.q1.b, g.q1.a, g.q1.d, g.q1.c⟩,
   ⟨g.q2.b, g.q2.a, g.q2.d, g.q2.c⟩, ⟨g.q3.b, g.q3.a, g.q3.d, g.q3.c⟩⟩

/-- Swaps adjacent opponent bits `(0,1)`, `(1,2)`, or `(2,3)` of a `Bits16` table. -/
@[inline] def swapOpp01 (g : Bits16) : Bits16 := ⟨g.q0, g.q2, g.q1, g.q3⟩
@[inline] def swapOpp12 (g : Bits16) : Bits16 :=
  ⟨⟨g.q0.a, g.q0.b, g.q1.a, g.q1.b⟩, ⟨g.q0.c, g.q0.d, g.q1.c, g.q1.d⟩,
   ⟨g.q2.a, g.q2.b, g.q3.a, g.q3.b⟩, ⟨g.q2.c, g.q2.d, g.q3.c, g.q3.d⟩⟩
@[inline] def swapOpp23 (g : Bits16) : Bits16 :=
  ⟨⟨g.q0.a, g.q0.c, g.q0.b, g.q0.d⟩, ⟨g.q1.a, g.q1.c, g.q1.b, g.q1.d⟩,
   ⟨g.q2.a, g.q2.c, g.q2.b, g.q2.d⟩, ⟨g.q3.a, g.q3.c, g.q3.b, g.q3.d⟩⟩

/-- Relabel player 0's actions `0 ↔ 1` (in parity-twisted coordinates). -/
def b5Flip0 (G : Fin 5 → Bits16) : Fin 5 → Bits16
  | ⟨0, _⟩ => (G 0).neg
  | ⟨1, _⟩ => (flipBit0 (G 1)).neg
  | ⟨2, _⟩ => (flipBit0 (G 2)).neg
  | ⟨3, _⟩ => (flipBit0 (G 3)).neg
  | ⟨4, _⟩ => (flipBit0 (G 4)).neg

/-- Swap adjacent players `0 ↔ 1`, `1 ↔ 2`, `2 ↔ 3`, `3 ↔ 4`. -/
def b5Swap01 (G : Fin 5 → Bits16) : Fin 5 → Bits16
  | ⟨0, _⟩ => G 1
  | ⟨1, _⟩ => G 0
  | ⟨2, _⟩ => swapOpp01 (G 2)
  | ⟨3, _⟩ => swapOpp01 (G 3)
  | ⟨4, _⟩ => swapOpp01 (G 4)

def b5Swap12 (G : Fin 5 → Bits16) : Fin 5 → Bits16
  | ⟨0, _⟩ => swapOpp01 (G 0)
  | ⟨1, _⟩ => G 2
  | ⟨2, _⟩ => G 1
  | ⟨3, _⟩ => swapOpp12 (G 3)
  | ⟨4, _⟩ => swapOpp12 (G 4)

def b5Swap23 (G : Fin 5 → Bits16) : Fin 5 → Bits16
  | ⟨0, _⟩ => swapOpp12 (G 0)
  | ⟨1, _⟩ => swapOpp12 (G 1)
  | ⟨2, _⟩ => G 3
  | ⟨3, _⟩ => G 2
  | ⟨4, _⟩ => swapOpp23 (G 4)

def b5Swap34 (G : Fin 5 → Bits16) : Fin 5 → Bits16
  | ⟨0, _⟩ => swapOpp23 (G 0)
  | ⟨1, _⟩ => swapOpp23 (G 1)
  | ⟨2, _⟩ => swapOpp23 (G 2)
  | ⟨3, _⟩ => G 4
  | ⟨4, _⟩ => G 3

/-- Combined coupled defect of a parity-twisted 5-player sign table `G`. -/
def totalCoupledDefect (G : Fin 5 → Bits16) : ℕ :=
  totalSMin G + totalE5 G + maxCouplingBonus G

lemma toRaw_neg (g : Bits16) : g.neg.toRaw = g.toRaw.neg := by
  rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [Bits16.neg, Bits16.toRaw, N4.neg, N4.xorPar]

lemma toRaw_flipBit0_neg (g : Bits16) : (flipBit0 g).neg.toRaw = flipBit0 g.toRaw := by
  rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [flipBit0, Bits16.neg, Bits16.toRaw, N4.neg, N4.xorPar]

lemma toRaw_swapOpp01 (g : Bits16) : (swapOpp01 g).toRaw = swapOpp01 g.toRaw := by
  rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [swapOpp01, Bits16.toRaw, N4.xorPar]

lemma toRaw_swapOpp12 (g : Bits16) : (swapOpp12 g).toRaw = swapOpp12 g.toRaw := by
  rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [swapOpp12, Bits16.toRaw, N4.xorPar]

lemma toRaw_swapOpp23 (g : Bits16) : (swapOpp23 g).toRaw = swapOpp23 g.toRaw := by
  rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [swapOpp23, Bits16.toRaw, N4.xorPar]

private def fmap_b5Flip0 (F : Fin 40) : Fin 40 :=
  match F.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨4, by omega⟩
  | 5 => ⟨5, by omega⟩
  | 6 => ⟨6, by omega⟩
  | 7 => ⟨7, by omega⟩
  | 8 => ⟨8, by omega⟩
  | 9 => ⟨9, by omega⟩
  | 10 => ⟨10, by omega⟩
  | 11 => ⟨11, by omega⟩
  | 12 => ⟨12, by omega⟩
  | 13 => ⟨13, by omega⟩
  | 14 => ⟨14, by omega⟩
  | 15 => ⟨15, by omega⟩
  | 16 => ⟨16, by omega⟩
  | 17 => ⟨17, by omega⟩
  | 18 => ⟨18, by omega⟩
  | 19 => ⟨19, by omega⟩
  | 20 => ⟨20, by omega⟩
  | 21 => ⟨21, by omega⟩
  | 22 => ⟨22, by omega⟩
  | 23 => ⟨23, by omega⟩
  | 24 => ⟨25, by omega⟩
  | 25 => ⟨24, by omega⟩
  | 26 => ⟨27, by omega⟩
  | 27 => ⟨26, by omega⟩
  | 28 => ⟨29, by omega⟩
  | 29 => ⟨28, by omega⟩
  | 30 => ⟨31, by omega⟩
  | 31 => ⟨30, by omega⟩
  | 32 => ⟨33, by omega⟩
  | 33 => ⟨32, by omega⟩
  | 34 => ⟨35, by omega⟩
  | 35 => ⟨34, by omega⟩
  | 36 => ⟨37, by omega⟩
  | 37 => ⟨36, by omega⟩
  | 38 => ⟨39, by omega⟩
  | _ => ⟨38, by omega⟩
private def tmap_b5Flip0 (T : Fin 10) : Fin 10 :=
  match T.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨4, by omega⟩
  | 5 => ⟨5, by omega⟩
  | 6 => ⟨6, by omega⟩
  | 7 => ⟨7, by omega⟩
  | 8 => ⟨8, by omega⟩
  | _ => ⟨9, by omega⟩
private def vmap_b5Flip0 (v : Fin 32) : Fin 32 :=
  match v.val with
  | 0 => ⟨16, by omega⟩
  | 1 => ⟨17, by omega⟩
  | 2 => ⟨18, by omega⟩
  | 3 => ⟨19, by omega⟩
  | 4 => ⟨20, by omega⟩
  | 5 => ⟨21, by omega⟩
  | 6 => ⟨22, by omega⟩
  | 7 => ⟨23, by omega⟩
  | 8 => ⟨24, by omega⟩
  | 9 => ⟨25, by omega⟩
  | 10 => ⟨26, by omega⟩
  | 11 => ⟨27, by omega⟩
  | 12 => ⟨28, by omega⟩
  | 13 => ⟨29, by omega⟩
  | 14 => ⟨30, by omega⟩
  | 15 => ⟨31, by omega⟩
  | 16 => ⟨0, by omega⟩
  | 17 => ⟨1, by omega⟩
  | 18 => ⟨2, by omega⟩
  | 19 => ⟨3, by omega⟩
  | 20 => ⟨4, by omega⟩
  | 21 => ⟨5, by omega⟩
  | 22 => ⟨6, by omega⟩
  | 23 => ⟨7, by omega⟩
  | 24 => ⟨8, by omega⟩
  | 25 => ⟨9, by omega⟩
  | 26 => ⟨10, by omega⟩
  | 27 => ⟨11, by omega⟩
  | 28 => ⟨12, by omega⟩
  | 29 => ⟨13, by omega⟩
  | 30 => ⟨14, by omega⟩
  | _ => ⟨15, by omega⟩
private lemma fmap_b5Flip0_bij : Function.Bijective fmap_b5Flip0 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma tmap_b5Flip0_bij : Function.Bijective tmap_b5Flip0 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma vmap_b5Flip0_bij : Function.Bijective vmap_b5Flip0 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma face_b5Flip0_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceSMin (b5Flip0 G) (fmap_b5Flip0 F) = faceSMin G F ∧
    faceIsTypeA (b5Flip0 G) (fmap_b5Flip0 F) = faceIsTypeA G F ∧
    faceIsTypeB (b5Flip0 G) (fmap_b5Flip0 F) = faceIsTypeB G F := by
  fin_cases F
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_flip0_sMin .. | exact q3_flip0_isTypeA .. | exact q3_flip0_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
private lemma vdeg_b5Flip0_inv (G : Fin 5 → Bits16) (v : Fin 32) :
    vertexDeg (b5Flip0 G) (vmap_b5Flip0 v) = vertexDeg G v := by
  fin_cases v <;> (simp only [vertexDeg, vmap_b5Flip0, b5Flip0, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23, Bool.not_not]; ring)
private lemma faceBonus_b5Flip0_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceCouplingBonus (b5Flip0 G) (fmap_b5Flip0 F) = faceCouplingBonus G F := by
  have hA := (face_b5Flip0_inv G F).2.1
  have hB : ∀ X : Fin 40, faceIsTypeB (b5Flip0 G) (fmap_b5Flip0 X) = faceIsTypeB G X :=
    fun X => (face_b5Flip0_inv G X).2.2
  unfold faceCouplingBonus
  rw [hA]
  split_ifs with hAt
  · have h_eq_c : ∀ (w0 w1 w2 w3 w4 w5 v0 v1 v2 v3 v4 v5 : ℕ),
        ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
         (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0) =
         (if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
         (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0)) →
        ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
         (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0) =
         (if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
         (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)) →
        nmin (min3Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                       (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                      ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                       (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                           (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                          ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                           (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0))) =
        nmin (min3Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                       (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                      ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                       (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                           (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                          ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                           (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0))) := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc2; rw [hc0, hc2]
    apply h_eq_c
    all_goals
      fin_cases F
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨0, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨0, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨0, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨0, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨0, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨0, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨1, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨1, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨1, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨1, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨1, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨1, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨2, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨2, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨2, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨2, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨2, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨2, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨3, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨3, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨3, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨3, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨3, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨3, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨4, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨4, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨4, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨4, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨4, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨4, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨5, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨5, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨5, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨5, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨5, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨5, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨6, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨6, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨6, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨6, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨6, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨6, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨7, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨7, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨7, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨7, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨7, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨7, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨8, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨8, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨8, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨8, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨8, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨8, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨9, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨9, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨9, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨9, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨9, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨9, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨10, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨10, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨10, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨10, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨10, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨10, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨11, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨11, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨11, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨11, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨11, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨11, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨12, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨12, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨12, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨12, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨12, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨12, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨13, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨13, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨13, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨13, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨13, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨13, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨14, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨14, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨14, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨14, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨14, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨14, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨15, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨15, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨15, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨15, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨15, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨15, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨16, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨16, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨16, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨16, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨16, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨16, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨17, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨17, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨17, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨17, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨17, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨17, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨18, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨18, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨18, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨18, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨18, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨18, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨19, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨19, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨19, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨19, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨19, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨19, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨20, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨20, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨20, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨20, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨20, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨20, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨21, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨21, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨21, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨21, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨21, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨21, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨22, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨22, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨22, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨22, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨22, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨22, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨23, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨23, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨23, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨23, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨23, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨23, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨24, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨24, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨24, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨24, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨24, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨24, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨25, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨25, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨25, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨25, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨25, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨25, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨26, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨26, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨26, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨26, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨26, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨26, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨27, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨27, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨27, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨27, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨27, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨27, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨28, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨28, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨28, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨28, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨28, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨28, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨29, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨29, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨29, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨29, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨29, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨29, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨30, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨30, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨30, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨30, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨30, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨30, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨31, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨31, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨31, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨31, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨31, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨31, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨32, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨32, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨32, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨32, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨32, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨32, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨33, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨33, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨33, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨33, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨33, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨33, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨34, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨34, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨34, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨34, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨34, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨34, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨35, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨35, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨35, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨35, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨35, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨35, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨36, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨36, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨36, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨36, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨36, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨36, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨37, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨37, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨37, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨37, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨37, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨37, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨38, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨38, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨38, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨38, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨38, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨38, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨39, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw1 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨39, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw2 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨39, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw3 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨39, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw4 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨39, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; have hw5 : sqTypeBWeight (b5Flip0 G) (fmap_b5Flip0 ⟨39, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Flip0, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Flip0]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
  · rfl
private lemma tripleBonus_b5Flip0_inv (G : Fin 5 → Bits16) (T : Fin 10) :
    tripleCouplingBonus (b5Flip0 G) (tmap_b5Flip0 T) = tripleCouplingBonus G T := by
  have hF := faceBonus_b5Flip0_inv G
  unfold tripleCouplingBonus
  fin_cases T
  · have hf0 := hF ⟨0, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨1, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨2, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨3, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨4, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨5, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨6, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨7, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨8, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨9, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨10, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨11, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨12, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨13, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨14, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨15, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨16, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨17, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨18, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨19, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨20, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨21, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨22, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨23, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨24, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨25, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨26, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨27, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨28, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨29, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨30, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨31, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨32, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨33, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨34, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨35, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨36, by omega⟩; dsimp only [fmap_b5Flip0] at hf0; have hf1 := hF ⟨37, by omega⟩; dsimp only [fmap_b5Flip0] at hf1; have hf2 := hF ⟨38, by omega⟩; dsimp only [fmap_b5Flip0] at hf2; have hf3 := hF ⟨39, by omega⟩; dsimp only [fmap_b5Flip0] at hf3; dsimp only [tmap_b5Flip0, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
theorem totalSMin_b5Flip0 (G : Fin 5 → Bits16) : totalSMin (b5Flip0 G) = totalSMin G := by
  unfold totalSMin
  exact (Fintype.sum_bijective fmap_b5Flip0 fmap_b5Flip0_bij _ _ (fun F => (face_b5Flip0_inv G F).1)).symm
theorem totalE5_b5Flip0 (G : Fin 5 → Bits16) : totalE5 (b5Flip0 G) = totalE5 G := by
  unfold totalE5
  exact (Fintype.sum_bijective vmap_b5Flip0 vmap_b5Flip0_bij _ _ (fun v => congrArg e5 (vdeg_b5Flip0_inv G v))).symm
theorem maxCouplingBonus_b5Flip0 (G : Fin 5 → Bits16) : maxCouplingBonus (b5Flip0 G) = maxCouplingBonus G := by
  apply le_antisymm
  · rcases exists_triple_eq_maxCouplingBonus (b5Flip0 G) with ⟨T', hT'⟩
    rcases tmap_b5Flip0_bij.2 T' with ⟨T, rfl⟩
    rw [← hT', tripleBonus_b5Flip0_inv G T]; exact tripleCouplingBonus_le_max G T
  · rcases exists_triple_eq_maxCouplingBonus G with ⟨T, hT⟩
    rw [← hT, ← tripleBonus_b5Flip0_inv G T]; exact tripleCouplingBonus_le_max (b5Flip0 G) (tmap_b5Flip0 T)
theorem totalCoupledDefect_b5Flip0 (G : Fin 5 → Bits16) : totalCoupledDefect (b5Flip0 G) = totalCoupledDefect G := by
  unfold totalCoupledDefect; rw [totalSMin_b5Flip0, totalE5_b5Flip0, maxCouplingBonus_b5Flip0]
private def fmap_b5Swap01 (F : Fin 40) : Fin 40 :=
  match F.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨4, by omega⟩
  | 5 => ⟨5, by omega⟩
  | 6 => ⟨6, by omega⟩
  | 7 => ⟨7, by omega⟩
  | 8 => ⟨8, by omega⟩
  | 9 => ⟨9, by omega⟩
  | 10 => ⟨10, by omega⟩
  | 11 => ⟨11, by omega⟩
  | 12 => ⟨24, by omega⟩
  | 13 => ⟨25, by omega⟩
  | 14 => ⟨26, by omega⟩
  | 15 => ⟨27, by omega⟩
  | 16 => ⟨28, by omega⟩
  | 17 => ⟨29, by omega⟩
  | 18 => ⟨30, by omega⟩
  | 19 => ⟨31, by omega⟩
  | 20 => ⟨32, by omega⟩
  | 21 => ⟨33, by omega⟩
  | 22 => ⟨34, by omega⟩
  | 23 => ⟨35, by omega⟩
  | 24 => ⟨12, by omega⟩
  | 25 => ⟨13, by omega⟩
  | 26 => ⟨14, by omega⟩
  | 27 => ⟨15, by omega⟩
  | 28 => ⟨16, by omega⟩
  | 29 => ⟨17, by omega⟩
  | 30 => ⟨18, by omega⟩
  | 31 => ⟨19, by omega⟩
  | 32 => ⟨20, by omega⟩
  | 33 => ⟨21, by omega⟩
  | 34 => ⟨22, by omega⟩
  | 35 => ⟨23, by omega⟩
  | 36 => ⟨36, by omega⟩
  | 37 => ⟨38, by omega⟩
  | 38 => ⟨37, by omega⟩
  | _ => ⟨39, by omega⟩
private def tmap_b5Swap01 (T : Fin 10) : Fin 10 :=
  match T.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨6, by omega⟩
  | 4 => ⟨7, by omega⟩
  | 5 => ⟨8, by omega⟩
  | 6 => ⟨3, by omega⟩
  | 7 => ⟨4, by omega⟩
  | 8 => ⟨5, by omega⟩
  | _ => ⟨9, by omega⟩
private def vmap_b5Swap01 (v : Fin 32) : Fin 32 :=
  match v.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨4, by omega⟩
  | 5 => ⟨5, by omega⟩
  | 6 => ⟨6, by omega⟩
  | 7 => ⟨7, by omega⟩
  | 8 => ⟨16, by omega⟩
  | 9 => ⟨17, by omega⟩
  | 10 => ⟨18, by omega⟩
  | 11 => ⟨19, by omega⟩
  | 12 => ⟨20, by omega⟩
  | 13 => ⟨21, by omega⟩
  | 14 => ⟨22, by omega⟩
  | 15 => ⟨23, by omega⟩
  | 16 => ⟨8, by omega⟩
  | 17 => ⟨9, by omega⟩
  | 18 => ⟨10, by omega⟩
  | 19 => ⟨11, by omega⟩
  | 20 => ⟨12, by omega⟩
  | 21 => ⟨13, by omega⟩
  | 22 => ⟨14, by omega⟩
  | 23 => ⟨15, by omega⟩
  | 24 => ⟨24, by omega⟩
  | 25 => ⟨25, by omega⟩
  | 26 => ⟨26, by omega⟩
  | 27 => ⟨27, by omega⟩
  | 28 => ⟨28, by omega⟩
  | 29 => ⟨29, by omega⟩
  | 30 => ⟨30, by omega⟩
  | _ => ⟨31, by omega⟩
private lemma fmap_b5Swap01_bij : Function.Bijective fmap_b5Swap01 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma tmap_b5Swap01_bij : Function.Bijective tmap_b5Swap01 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma vmap_b5Swap01_bij : Function.Bijective vmap_b5Swap01 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma face_b5Swap01_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceSMin (b5Swap01 G) (fmap_b5Swap01 F) = faceSMin G F ∧
    faceIsTypeA (b5Swap01 G) (fmap_b5Swap01 F) = faceIsTypeA G F ∧
    faceIsTypeB (b5Swap01 G) (fmap_b5Swap01 F) = faceIsTypeB G F := by
  fin_cases F
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
private lemma vdeg_b5Swap01_inv (G : Fin 5 → Bits16) (v : Fin 32) :
    vertexDeg (b5Swap01 G) (vmap_b5Swap01 v) = vertexDeg G v := by
  fin_cases v <;> (simp only [vertexDeg, vmap_b5Swap01, b5Swap01, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23, Bool.not_not]; ring)
private lemma faceBonus_b5Swap01_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceCouplingBonus (b5Swap01 G) (fmap_b5Swap01 F) = faceCouplingBonus G F := by
  have hA := (face_b5Swap01_inv G F).2.1
  have hB : ∀ X : Fin 40, faceIsTypeB (b5Swap01 G) (fmap_b5Swap01 X) = faceIsTypeB G X :=
    fun X => (face_b5Swap01_inv G X).2.2
  unfold faceCouplingBonus
  rw [hA]
  split_ifs with hAt
  · have h_eq_c : ∀ (w0 w1 w2 w3 w4 w5 v0 v1 v2 v3 v4 v5 : ℕ),
        ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
         (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0) =
         (if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
         (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0)) →
        ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
         (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0) =
         (if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
         (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)) →
        nmin (min3Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                       (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                      ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                       (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                           (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                          ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                           (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0))) =
        nmin (min3Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                       (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                      ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                       (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                           (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                          ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                           (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0))) := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc2; rw [hc0, hc2]
    apply h_eq_c
    all_goals
      fin_cases F
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨0, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨0, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨0, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨0, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨0, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨0, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨1, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨1, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨1, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨1, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨1, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨1, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨2, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨2, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨2, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨2, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨2, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨2, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨3, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨3, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨3, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨3, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨3, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨3, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨4, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨4, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨4, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨4, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨4, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨4, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨5, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨5, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨5, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨5, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨5, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨5, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨6, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨6, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨6, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨6, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨6, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨6, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨7, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨7, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨7, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨7, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨7, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨7, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨8, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨8, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨8, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨8, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨8, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨8, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨9, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨9, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨9, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨9, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨9, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨9, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨10, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨10, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨10, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨10, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨10, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨10, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨11, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨11, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨11, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨11, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨11, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨11, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨12, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨12, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨12, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨12, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨12, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨12, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨13, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨13, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨13, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨13, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨13, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨13, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨14, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨14, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨14, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨14, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨14, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨14, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨15, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨15, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨15, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨15, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨15, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨15, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨16, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨16, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨16, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨16, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨16, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨16, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨17, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨17, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨17, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨17, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨17, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨17, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨18, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨18, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨18, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨18, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨18, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨18, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨19, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨19, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨19, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨19, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨19, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨19, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨20, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨20, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨20, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨20, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨20, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨20, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨21, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨21, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨21, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨21, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨21, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨21, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨22, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨22, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨22, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨22, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨22, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨22, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨23, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨23, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨23, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨23, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨23, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨23, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨24, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨24, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨24, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨24, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨24, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨24, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨25, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨25, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨25, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨25, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨25, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨25, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨26, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨26, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨26, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨26, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨26, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨26, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨27, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨27, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨27, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨27, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨27, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨27, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨28, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨28, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨28, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨28, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨28, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨28, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨29, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨29, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨29, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨29, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨29, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨29, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨30, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨30, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨30, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨30, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨30, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨30, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨31, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨31, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨31, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨31, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨31, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨31, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨32, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨32, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨32, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨32, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨32, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨32, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨33, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨33, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨33, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨33, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨33, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨33, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨34, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨34, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨34, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨34, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨34, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨34, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨35, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨35, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨35, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨35, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨35, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨35, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨36, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨36, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨36, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨36, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨36, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨36, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨37, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨37, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨37, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨37, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨37, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨37, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨38, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨38, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨38, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨38, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨38, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨38, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨39, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw1 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨39, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw2 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨39, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw3 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨39, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw4 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨39, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; have hw5 : sqTypeBWeight (b5Swap01 G) (fmap_b5Swap01 ⟨39, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap01, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap01]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
  · rfl
private lemma tripleBonus_b5Swap01_inv (G : Fin 5 → Bits16) (T : Fin 10) :
    tripleCouplingBonus (b5Swap01 G) (tmap_b5Swap01 T) = tripleCouplingBonus G T := by
  have hF := faceBonus_b5Swap01_inv G
  unfold tripleCouplingBonus
  fin_cases T
  · have hf0 := hF ⟨0, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨1, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨2, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨3, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨4, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨5, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨6, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨7, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨8, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨9, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨10, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨11, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨12, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨13, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨14, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨15, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨16, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨17, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨18, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨19, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨20, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨21, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨22, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨23, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨24, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨25, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨26, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨27, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨28, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨29, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨30, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨31, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨32, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨33, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨34, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨35, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨36, by omega⟩; dsimp only [fmap_b5Swap01] at hf0; have hf1 := hF ⟨37, by omega⟩; dsimp only [fmap_b5Swap01] at hf1; have hf2 := hF ⟨38, by omega⟩; dsimp only [fmap_b5Swap01] at hf2; have hf3 := hF ⟨39, by omega⟩; dsimp only [fmap_b5Swap01] at hf3; dsimp only [tmap_b5Swap01, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
theorem totalSMin_b5Swap01 (G : Fin 5 → Bits16) : totalSMin (b5Swap01 G) = totalSMin G := by
  unfold totalSMin
  exact (Fintype.sum_bijective fmap_b5Swap01 fmap_b5Swap01_bij _ _ (fun F => (face_b5Swap01_inv G F).1)).symm
theorem totalE5_b5Swap01 (G : Fin 5 → Bits16) : totalE5 (b5Swap01 G) = totalE5 G := by
  unfold totalE5
  exact (Fintype.sum_bijective vmap_b5Swap01 vmap_b5Swap01_bij _ _ (fun v => congrArg e5 (vdeg_b5Swap01_inv G v))).symm
theorem maxCouplingBonus_b5Swap01 (G : Fin 5 → Bits16) : maxCouplingBonus (b5Swap01 G) = maxCouplingBonus G := by
  apply le_antisymm
  · rcases exists_triple_eq_maxCouplingBonus (b5Swap01 G) with ⟨T', hT'⟩
    rcases tmap_b5Swap01_bij.2 T' with ⟨T, rfl⟩
    rw [← hT', tripleBonus_b5Swap01_inv G T]; exact tripleCouplingBonus_le_max G T
  · rcases exists_triple_eq_maxCouplingBonus G with ⟨T, hT⟩
    rw [← hT, ← tripleBonus_b5Swap01_inv G T]; exact tripleCouplingBonus_le_max (b5Swap01 G) (tmap_b5Swap01 T)
theorem totalCoupledDefect_b5Swap01 (G : Fin 5 → Bits16) : totalCoupledDefect (b5Swap01 G) = totalCoupledDefect G := by
  unfold totalCoupledDefect; rw [totalSMin_b5Swap01, totalE5_b5Swap01, maxCouplingBonus_b5Swap01]
private def fmap_b5Swap12 (F : Fin 40) : Fin 40 :=
  match F.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨12, by omega⟩
  | 5 => ⟨13, by omega⟩
  | 6 => ⟨14, by omega⟩
  | 7 => ⟨15, by omega⟩
  | 8 => ⟨16, by omega⟩
  | 9 => ⟨17, by omega⟩
  | 10 => ⟨18, by omega⟩
  | 11 => ⟨19, by omega⟩
  | 12 => ⟨4, by omega⟩
  | 13 => ⟨5, by omega⟩
  | 14 => ⟨6, by omega⟩
  | 15 => ⟨7, by omega⟩
  | 16 => ⟨8, by omega⟩
  | 17 => ⟨9, by omega⟩
  | 18 => ⟨10, by omega⟩
  | 19 => ⟨11, by omega⟩
  | 20 => ⟨20, by omega⟩
  | 21 => ⟨22, by omega⟩
  | 22 => ⟨21, by omega⟩
  | 23 => ⟨23, by omega⟩
  | 24 => ⟨24, by omega⟩
  | 25 => ⟨25, by omega⟩
  | 26 => ⟨26, by omega⟩
  | 27 => ⟨27, by omega⟩
  | 28 => ⟨28, by omega⟩
  | 29 => ⟨29, by omega⟩
  | 30 => ⟨30, by omega⟩
  | 31 => ⟨31, by omega⟩
  | 32 => ⟨36, by omega⟩
  | 33 => ⟨37, by omega⟩
  | 34 => ⟨38, by omega⟩
  | 35 => ⟨39, by omega⟩
  | 36 => ⟨32, by omega⟩
  | 37 => ⟨33, by omega⟩
  | 38 => ⟨34, by omega⟩
  | _ => ⟨35, by omega⟩
private def tmap_b5Swap12 (T : Fin 10) : Fin 10 :=
  match T.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨3, by omega⟩
  | 2 => ⟨4, by omega⟩
  | 3 => ⟨1, by omega⟩
  | 4 => ⟨2, by omega⟩
  | 5 => ⟨5, by omega⟩
  | 6 => ⟨6, by omega⟩
  | 7 => ⟨7, by omega⟩
  | 8 => ⟨9, by omega⟩
  | _ => ⟨8, by omega⟩
private def vmap_b5Swap12 (v : Fin 32) : Fin 32 :=
  match v.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨8, by omega⟩
  | 5 => ⟨9, by omega⟩
  | 6 => ⟨10, by omega⟩
  | 7 => ⟨11, by omega⟩
  | 8 => ⟨4, by omega⟩
  | 9 => ⟨5, by omega⟩
  | 10 => ⟨6, by omega⟩
  | 11 => ⟨7, by omega⟩
  | 12 => ⟨12, by omega⟩
  | 13 => ⟨13, by omega⟩
  | 14 => ⟨14, by omega⟩
  | 15 => ⟨15, by omega⟩
  | 16 => ⟨16, by omega⟩
  | 17 => ⟨17, by omega⟩
  | 18 => ⟨18, by omega⟩
  | 19 => ⟨19, by omega⟩
  | 20 => ⟨24, by omega⟩
  | 21 => ⟨25, by omega⟩
  | 22 => ⟨26, by omega⟩
  | 23 => ⟨27, by omega⟩
  | 24 => ⟨20, by omega⟩
  | 25 => ⟨21, by omega⟩
  | 26 => ⟨22, by omega⟩
  | 27 => ⟨23, by omega⟩
  | 28 => ⟨28, by omega⟩
  | 29 => ⟨29, by omega⟩
  | 30 => ⟨30, by omega⟩
  | _ => ⟨31, by omega⟩
private lemma fmap_b5Swap12_bij : Function.Bijective fmap_b5Swap12 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma tmap_b5Swap12_bij : Function.Bijective tmap_b5Swap12 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma vmap_b5Swap12_bij : Function.Bijective vmap_b5Swap12 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma face_b5Swap12_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceSMin (b5Swap12 G) (fmap_b5Swap12 F) = faceSMin G F ∧
    faceIsTypeA (b5Swap12 G) (fmap_b5Swap12 F) = faceIsTypeA G F ∧
    faceIsTypeB (b5Swap12 G) (fmap_b5Swap12 F) = faceIsTypeB G F := by
  fin_cases F
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
private lemma vdeg_b5Swap12_inv (G : Fin 5 → Bits16) (v : Fin 32) :
    vertexDeg (b5Swap12 G) (vmap_b5Swap12 v) = vertexDeg G v := by
  fin_cases v <;> (simp only [vertexDeg, vmap_b5Swap12, b5Swap12, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23, Bool.not_not]; ring)
private lemma faceBonus_b5Swap12_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceCouplingBonus (b5Swap12 G) (fmap_b5Swap12 F) = faceCouplingBonus G F := by
  have hA := (face_b5Swap12_inv G F).2.1
  have hB : ∀ X : Fin 40, faceIsTypeB (b5Swap12 G) (fmap_b5Swap12 X) = faceIsTypeB G X :=
    fun X => (face_b5Swap12_inv G X).2.2
  unfold faceCouplingBonus
  rw [hA]
  split_ifs with hAt
  · have h_eq_c : ∀ (w0 w1 w2 w3 w4 w5 v0 v1 v2 v3 v4 v5 : ℕ),
        ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
         (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0) =
         (if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
         (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0)) →
        ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
         (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0) =
         (if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
         (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)) →
        nmin (min3Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                       (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                      ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                       (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                           (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                          ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                           (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0))) =
        nmin (min3Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                       (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                      ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                       (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                           (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                          ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                           (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0))) := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc2; rw [hc0, hc2]
    apply h_eq_c
    all_goals
      fin_cases F
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨0, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨0, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨0, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨0, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨0, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨0, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨1, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨1, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨1, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨1, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨1, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨1, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨2, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨2, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨2, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨2, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨2, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨2, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨3, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨3, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨3, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨3, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨3, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨3, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨4, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨4, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨4, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨4, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨4, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨4, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨5, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨5, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨5, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨5, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨5, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨5, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨6, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨6, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨6, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨6, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨6, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨6, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨7, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨7, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨7, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨7, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨7, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨7, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨8, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨8, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨8, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨8, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨8, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨8, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨9, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨9, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨9, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨9, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨9, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨9, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨10, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨10, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨10, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨10, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨10, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨10, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨11, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨11, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨11, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨11, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨11, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨11, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨12, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨12, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨12, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨12, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨12, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨12, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨13, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨13, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨13, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨13, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨13, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨13, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨14, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨14, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨14, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨14, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨14, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨14, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨15, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨15, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨15, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨15, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨15, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨15, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨16, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨16, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨16, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨16, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨16, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨16, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨17, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨17, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨17, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨17, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨17, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨17, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨18, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨18, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨18, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨18, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨18, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨18, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨19, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨19, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨19, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨19, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨19, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨19, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨20, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨20, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨20, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨20, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨20, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨20, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨21, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨21, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨21, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨21, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨21, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨21, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨22, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨22, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨22, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨22, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨22, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨22, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨23, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨23, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨23, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨23, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨23, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨23, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨24, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨24, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨24, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨24, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨24, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨24, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨25, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨25, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨25, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨25, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨25, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨25, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨26, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨26, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨26, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨26, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨26, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨26, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨27, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨27, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨27, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨27, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨27, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨27, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨28, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨28, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨28, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨28, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨28, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨28, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨29, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨29, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨29, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨29, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨29, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨29, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨30, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨30, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨30, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨30, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨30, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨30, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨31, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨31, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨31, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨31, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨31, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨31, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨32, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨32, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨32, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨32, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨32, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨32, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨33, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨33, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨33, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨33, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨33, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨33, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨34, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨34, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨34, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨34, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨34, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨34, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨35, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨35, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨35, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨35, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨35, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨35, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨36, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨36, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨36, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨36, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨36, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨36, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨37, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨37, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨37, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨37, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨37, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨37, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨38, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨38, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨38, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨38, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨38, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨38, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨39, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw1 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨39, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw2 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨39, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw3 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨39, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw4 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨39, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; have hw5 : sqTypeBWeight (b5Swap12 G) (fmap_b5Swap12 ⟨39, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap12, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap12]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
  · rfl
private lemma tripleBonus_b5Swap12_inv (G : Fin 5 → Bits16) (T : Fin 10) :
    tripleCouplingBonus (b5Swap12 G) (tmap_b5Swap12 T) = tripleCouplingBonus G T := by
  have hF := faceBonus_b5Swap12_inv G
  unfold tripleCouplingBonus
  fin_cases T
  · have hf0 := hF ⟨0, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨1, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨2, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨3, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨4, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨5, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨6, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨7, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨8, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨9, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨10, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨11, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨12, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨13, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨14, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨15, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨16, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨17, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨18, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨19, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨20, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨21, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨22, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨23, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨24, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨25, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨26, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨27, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨28, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨29, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨30, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨31, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨32, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨33, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨34, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨35, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨36, by omega⟩; dsimp only [fmap_b5Swap12] at hf0; have hf1 := hF ⟨37, by omega⟩; dsimp only [fmap_b5Swap12] at hf1; have hf2 := hF ⟨38, by omega⟩; dsimp only [fmap_b5Swap12] at hf2; have hf3 := hF ⟨39, by omega⟩; dsimp only [fmap_b5Swap12] at hf3; dsimp only [tmap_b5Swap12, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
theorem totalSMin_b5Swap12 (G : Fin 5 → Bits16) : totalSMin (b5Swap12 G) = totalSMin G := by
  unfold totalSMin
  exact (Fintype.sum_bijective fmap_b5Swap12 fmap_b5Swap12_bij _ _ (fun F => (face_b5Swap12_inv G F).1)).symm
theorem totalE5_b5Swap12 (G : Fin 5 → Bits16) : totalE5 (b5Swap12 G) = totalE5 G := by
  unfold totalE5
  exact (Fintype.sum_bijective vmap_b5Swap12 vmap_b5Swap12_bij _ _ (fun v => congrArg e5 (vdeg_b5Swap12_inv G v))).symm
theorem maxCouplingBonus_b5Swap12 (G : Fin 5 → Bits16) : maxCouplingBonus (b5Swap12 G) = maxCouplingBonus G := by
  apply le_antisymm
  · rcases exists_triple_eq_maxCouplingBonus (b5Swap12 G) with ⟨T', hT'⟩
    rcases tmap_b5Swap12_bij.2 T' with ⟨T, rfl⟩
    rw [← hT', tripleBonus_b5Swap12_inv G T]; exact tripleCouplingBonus_le_max G T
  · rcases exists_triple_eq_maxCouplingBonus G with ⟨T, hT⟩
    rw [← hT, ← tripleBonus_b5Swap12_inv G T]; exact tripleCouplingBonus_le_max (b5Swap12 G) (tmap_b5Swap12 T)
theorem totalCoupledDefect_b5Swap12 (G : Fin 5 → Bits16) : totalCoupledDefect (b5Swap12 G) = totalCoupledDefect G := by
  unfold totalCoupledDefect; rw [totalSMin_b5Swap12, totalE5_b5Swap12, maxCouplingBonus_b5Swap12]
private def fmap_b5Swap23 (F : Fin 40) : Fin 40 :=
  match F.val with
  | 0 => ⟨4, by omega⟩
  | 1 => ⟨5, by omega⟩
  | 2 => ⟨6, by omega⟩
  | 3 => ⟨7, by omega⟩
  | 4 => ⟨0, by omega⟩
  | 5 => ⟨1, by omega⟩
  | 6 => ⟨2, by omega⟩
  | 7 => ⟨3, by omega⟩
  | 8 => ⟨8, by omega⟩
  | 9 => ⟨10, by omega⟩
  | 10 => ⟨9, by omega⟩
  | 11 => ⟨11, by omega⟩
  | 12 => ⟨12, by omega⟩
  | 13 => ⟨13, by omega⟩
  | 14 => ⟨14, by omega⟩
  | 15 => ⟨15, by omega⟩
  | 16 => ⟨20, by omega⟩
  | 17 => ⟨21, by omega⟩
  | 18 => ⟨22, by omega⟩
  | 19 => ⟨23, by omega⟩
  | 20 => ⟨16, by omega⟩
  | 21 => ⟨17, by omega⟩
  | 22 => ⟨18, by omega⟩
  | 23 => ⟨19, by omega⟩
  | 24 => ⟨24, by omega⟩
  | 25 => ⟨25, by omega⟩
  | 26 => ⟨26, by omega⟩
  | 27 => ⟨27, by omega⟩
  | 28 => ⟨32, by omega⟩
  | 29 => ⟨33, by omega⟩
  | 30 => ⟨34, by omega⟩
  | 31 => ⟨35, by omega⟩
  | 32 => ⟨28, by omega⟩
  | 33 => ⟨29, by omega⟩
  | 34 => ⟨30, by omega⟩
  | 35 => ⟨31, by omega⟩
  | 36 => ⟨36, by omega⟩
  | 37 => ⟨37, by omega⟩
  | 38 => ⟨38, by omega⟩
  | _ => ⟨39, by omega⟩
private def tmap_b5Swap23 (T : Fin 10) : Fin 10 :=
  match T.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨5, by omega⟩
  | 5 => ⟨4, by omega⟩
  | 6 => ⟨6, by omega⟩
  | 7 => ⟨8, by omega⟩
  | 8 => ⟨7, by omega⟩
  | _ => ⟨9, by omega⟩
private def vmap_b5Swap23 (v : Fin 32) : Fin 32 :=
  match v.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨4, by omega⟩
  | 3 => ⟨5, by omega⟩
  | 4 => ⟨2, by omega⟩
  | 5 => ⟨3, by omega⟩
  | 6 => ⟨6, by omega⟩
  | 7 => ⟨7, by omega⟩
  | 8 => ⟨8, by omega⟩
  | 9 => ⟨9, by omega⟩
  | 10 => ⟨12, by omega⟩
  | 11 => ⟨13, by omega⟩
  | 12 => ⟨10, by omega⟩
  | 13 => ⟨11, by omega⟩
  | 14 => ⟨14, by omega⟩
  | 15 => ⟨15, by omega⟩
  | 16 => ⟨16, by omega⟩
  | 17 => ⟨17, by omega⟩
  | 18 => ⟨20, by omega⟩
  | 19 => ⟨21, by omega⟩
  | 20 => ⟨18, by omega⟩
  | 21 => ⟨19, by omega⟩
  | 22 => ⟨22, by omega⟩
  | 23 => ⟨23, by omega⟩
  | 24 => ⟨24, by omega⟩
  | 25 => ⟨25, by omega⟩
  | 26 => ⟨28, by omega⟩
  | 27 => ⟨29, by omega⟩
  | 28 => ⟨26, by omega⟩
  | 29 => ⟨27, by omega⟩
  | 30 => ⟨30, by omega⟩
  | _ => ⟨31, by omega⟩
private lemma fmap_b5Swap23_bij : Function.Bijective fmap_b5Swap23 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma tmap_b5Swap23_bij : Function.Bijective tmap_b5Swap23 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma vmap_b5Swap23_bij : Function.Bijective vmap_b5Swap23 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma face_b5Swap23_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceSMin (b5Swap23 G) (fmap_b5Swap23 F) = faceSMin G F ∧
    faceIsTypeA (b5Swap23 G) (fmap_b5Swap23 F) = faceIsTypeA G F ∧
    faceIsTypeB (b5Swap23 G) (fmap_b5Swap23 F) = faceIsTypeB G F := by
  fin_cases F
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap01_sMin .. | exact q3_swap01_isTypeA .. | exact q3_swap01_isTypeB ..)
private lemma vdeg_b5Swap23_inv (G : Fin 5 → Bits16) (v : Fin 32) :
    vertexDeg (b5Swap23 G) (vmap_b5Swap23 v) = vertexDeg G v := by
  fin_cases v <;> (simp only [vertexDeg, vmap_b5Swap23, b5Swap23, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23, Bool.not_not]; ring)
private lemma faceBonus_b5Swap23_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceCouplingBonus (b5Swap23 G) (fmap_b5Swap23 F) = faceCouplingBonus G F := by
  have hA := (face_b5Swap23_inv G F).2.1
  have hB : ∀ X : Fin 40, faceIsTypeB (b5Swap23 G) (fmap_b5Swap23 X) = faceIsTypeB G X :=
    fun X => (face_b5Swap23_inv G X).2.2
  unfold faceCouplingBonus
  rw [hA]
  split_ifs with hAt
  · have h_eq_c : ∀ (w0 w1 w2 w3 w4 w5 v0 v1 v2 v3 v4 v5 : ℕ),
        ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
         (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0) =
         (if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
         (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0)) →
        ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
         (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0) =
         (if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
         (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)) →
        nmin (min3Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                       (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                      ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                       (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                           (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                          ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                           (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0))) =
        nmin (min3Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                       (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                      ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                       (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                           (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                          ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                           (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0))) := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc2; rw [hc0, hc2]
    apply h_eq_c
    all_goals
      fin_cases F
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨0, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨0, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨0, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨0, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨0, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨0, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨1, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨1, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨1, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨1, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨1, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨1, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨2, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨2, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨2, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨2, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨2, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨2, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨3, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨3, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨3, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨3, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨3, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨3, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨4, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨4, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨4, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨4, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨4, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨4, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨5, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨5, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨5, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨5, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨5, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨5, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨6, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨6, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨6, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨6, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨6, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨6, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨7, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨7, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨7, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨7, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨7, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨7, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨8, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨8, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨8, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨8, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨8, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨8, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨9, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨9, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨9, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨9, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨9, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨9, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨10, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨10, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨10, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨10, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨10, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨10, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨11, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨11, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨11, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨11, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨11, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨11, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨12, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨12, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨12, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨12, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨12, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨12, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨13, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨13, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨13, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨13, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨13, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨13, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨14, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨14, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨14, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨14, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨14, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨14, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨15, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨15, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨15, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨15, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨15, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨15, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨16, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨16, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨16, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨16, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨16, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨16, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨17, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨17, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨17, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨17, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨17, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨17, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨18, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨18, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨18, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨18, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨18, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨18, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨19, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨19, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨19, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨19, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨19, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨19, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨20, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨20, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨20, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨20, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨20, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨20, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨21, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨21, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨21, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨21, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨21, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨21, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨22, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨22, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨22, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨22, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨22, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨22, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨23, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨23, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨23, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨23, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨23, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨23, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨24, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨24, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨24, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨24, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨24, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨24, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨25, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨25, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨25, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨25, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨25, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨25, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨26, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨26, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨26, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨26, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨26, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨26, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨27, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨27, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨27, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨27, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨27, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨27, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨28, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨28, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨28, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨28, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨28, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨28, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨29, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨29, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨29, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨29, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨29, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨29, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨30, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨30, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨30, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨30, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨30, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨30, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨31, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨31, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨31, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨31, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨31, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨31, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨32, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨32, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨32, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨32, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨32, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨32, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨33, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨33, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨33, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨33, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨33, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨33, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨34, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨34, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨34, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨34, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨34, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨34, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨35, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨35, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨35, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨35, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨35, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨35, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨36, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨36, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨36, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨36, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨36, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨36, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨37, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨37, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨37, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨37, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨37, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨37, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨38, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨38, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨38, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨38, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨38, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨38, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨39, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw1 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨39, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw2 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨39, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw3 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨39, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw4 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨39, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; have hw5 : sqTypeBWeight (b5Swap23 G) (fmap_b5Swap23 ⟨39, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap23, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap23]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
  · rfl
private lemma tripleBonus_b5Swap23_inv (G : Fin 5 → Bits16) (T : Fin 10) :
    tripleCouplingBonus (b5Swap23 G) (tmap_b5Swap23 T) = tripleCouplingBonus G T := by
  have hF := faceBonus_b5Swap23_inv G
  unfold tripleCouplingBonus
  fin_cases T
  · have hf0 := hF ⟨0, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨1, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨2, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨3, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨4, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨5, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨6, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨7, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨8, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨9, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨10, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨11, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨12, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨13, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨14, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨15, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨16, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨17, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨18, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨19, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨20, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨21, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨22, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨23, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨24, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨25, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨26, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨27, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨28, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨29, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨30, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨31, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨32, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨33, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨34, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨35, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨36, by omega⟩; dsimp only [fmap_b5Swap23] at hf0; have hf1 := hF ⟨37, by omega⟩; dsimp only [fmap_b5Swap23] at hf1; have hf2 := hF ⟨38, by omega⟩; dsimp only [fmap_b5Swap23] at hf2; have hf3 := hF ⟨39, by omega⟩; dsimp only [fmap_b5Swap23] at hf3; dsimp only [tmap_b5Swap23, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
theorem totalSMin_b5Swap23 (G : Fin 5 → Bits16) : totalSMin (b5Swap23 G) = totalSMin G := by
  unfold totalSMin
  exact (Fintype.sum_bijective fmap_b5Swap23 fmap_b5Swap23_bij _ _ (fun F => (face_b5Swap23_inv G F).1)).symm
theorem totalE5_b5Swap23 (G : Fin 5 → Bits16) : totalE5 (b5Swap23 G) = totalE5 G := by
  unfold totalE5
  exact (Fintype.sum_bijective vmap_b5Swap23 vmap_b5Swap23_bij _ _ (fun v => congrArg e5 (vdeg_b5Swap23_inv G v))).symm
theorem maxCouplingBonus_b5Swap23 (G : Fin 5 → Bits16) : maxCouplingBonus (b5Swap23 G) = maxCouplingBonus G := by
  apply le_antisymm
  · rcases exists_triple_eq_maxCouplingBonus (b5Swap23 G) with ⟨T', hT'⟩
    rcases tmap_b5Swap23_bij.2 T' with ⟨T, rfl⟩
    rw [← hT', tripleBonus_b5Swap23_inv G T]; exact tripleCouplingBonus_le_max G T
  · rcases exists_triple_eq_maxCouplingBonus G with ⟨T, hT⟩
    rw [← hT, ← tripleBonus_b5Swap23_inv G T]; exact tripleCouplingBonus_le_max (b5Swap23 G) (tmap_b5Swap23 T)
theorem totalCoupledDefect_b5Swap23 (G : Fin 5 → Bits16) : totalCoupledDefect (b5Swap23 G) = totalCoupledDefect G := by
  unfold totalCoupledDefect; rw [totalSMin_b5Swap23, totalE5_b5Swap23, maxCouplingBonus_b5Swap23]
private def fmap_b5Swap34 (F : Fin 40) : Fin 40 :=
  match F.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨8, by omega⟩
  | 5 => ⟨9, by omega⟩
  | 6 => ⟨10, by omega⟩
  | 7 => ⟨11, by omega⟩
  | 8 => ⟨4, by omega⟩
  | 9 => ⟨5, by omega⟩
  | 10 => ⟨6, by omega⟩
  | 11 => ⟨7, by omega⟩
  | 12 => ⟨16, by omega⟩
  | 13 => ⟨17, by omega⟩
  | 14 => ⟨18, by omega⟩
  | 15 => ⟨19, by omega⟩
  | 16 => ⟨12, by omega⟩
  | 17 => ⟨13, by omega⟩
  | 18 => ⟨14, by omega⟩
  | 19 => ⟨15, by omega⟩
  | 20 => ⟨20, by omega⟩
  | 21 => ⟨21, by omega⟩
  | 22 => ⟨22, by omega⟩
  | 23 => ⟨23, by omega⟩
  | 24 => ⟨28, by omega⟩
  | 25 => ⟨29, by omega⟩
  | 26 => ⟨30, by omega⟩
  | 27 => ⟨31, by omega⟩
  | 28 => ⟨24, by omega⟩
  | 29 => ⟨25, by omega⟩
  | 30 => ⟨26, by omega⟩
  | 31 => ⟨27, by omega⟩
  | 32 => ⟨32, by omega⟩
  | 33 => ⟨33, by omega⟩
  | 34 => ⟨34, by omega⟩
  | 35 => ⟨35, by omega⟩
  | 36 => ⟨36, by omega⟩
  | 37 => ⟨37, by omega⟩
  | 38 => ⟨38, by omega⟩
  | _ => ⟨39, by omega⟩
private def tmap_b5Swap34 (T : Fin 10) : Fin 10 :=
  match T.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨4, by omega⟩
  | 4 => ⟨3, by omega⟩
  | 5 => ⟨5, by omega⟩
  | 6 => ⟨7, by omega⟩
  | 7 => ⟨6, by omega⟩
  | 8 => ⟨8, by omega⟩
  | _ => ⟨9, by omega⟩
private def vmap_b5Swap34 (v : Fin 32) : Fin 32 :=
  match v.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨4, by omega⟩
  | 5 => ⟨6, by omega⟩
  | 6 => ⟨5, by omega⟩
  | 7 => ⟨7, by omega⟩
  | 8 => ⟨8, by omega⟩
  | 9 => ⟨10, by omega⟩
  | 10 => ⟨9, by omega⟩
  | 11 => ⟨11, by omega⟩
  | 12 => ⟨12, by omega⟩
  | 13 => ⟨14, by omega⟩
  | 14 => ⟨13, by omega⟩
  | 15 => ⟨15, by omega⟩
  | 16 => ⟨16, by omega⟩
  | 17 => ⟨18, by omega⟩
  | 18 => ⟨17, by omega⟩
  | 19 => ⟨19, by omega⟩
  | 20 => ⟨20, by omega⟩
  | 21 => ⟨22, by omega⟩
  | 22 => ⟨21, by omega⟩
  | 23 => ⟨23, by omega⟩
  | 24 => ⟨24, by omega⟩
  | 25 => ⟨26, by omega⟩
  | 26 => ⟨25, by omega⟩
  | 27 => ⟨27, by omega⟩
  | 28 => ⟨28, by omega⟩
  | 29 => ⟨30, by omega⟩
  | 30 => ⟨29, by omega⟩
  | _ => ⟨31, by omega⟩
private lemma fmap_b5Swap34_bij : Function.Bijective fmap_b5Swap34 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma tmap_b5Swap34_bij : Function.Bijective tmap_b5Swap34 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma vmap_b5Swap34_bij : Function.Bijective vmap_b5Swap34 :=
  Function.Involutive.bijective (by intro x; fin_cases x <;> rfl)
private lemma face_b5Swap34_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceSMin (b5Swap34 G) (fmap_b5Swap34 F) = faceSMin G F ∧
    faceIsTypeA (b5Swap34 G) (fmap_b5Swap34 F) = faceIsTypeA G F ∧
    faceIsTypeB (b5Swap34 G) (fmap_b5Swap34 F) = faceIsTypeB G F := by
  fin_cases F
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23])
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
  · refine ⟨?_, ?_, ?_⟩ <;> (simp only [faceSMin, faceIsTypeA, faceIsTypeB, faceRawBits, fmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]; first | exact q3_swap12_sMin .. | exact q3_swap12_isTypeA .. | exact q3_swap12_isTypeB ..)
private lemma vdeg_b5Swap34_inv (G : Fin 5 → Bits16) (v : Fin 32) :
    vertexDeg (b5Swap34 G) (vmap_b5Swap34 v) = vertexDeg G v := by
  fin_cases v <;> (simp only [vertexDeg, vmap_b5Swap34, b5Swap34, toRaw_neg, toRaw_flipBit0_neg, toRaw_swapOpp01, toRaw_swapOpp12, toRaw_swapOpp23]; try simp only [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23, Bool.not_not]; ring)
private lemma faceBonus_b5Swap34_inv (G : Fin 5 → Bits16) (F : Fin 40) :
    faceCouplingBonus (b5Swap34 G) (fmap_b5Swap34 F) = faceCouplingBonus G F := by
  have hA := (face_b5Swap34_inv G F).2.1
  have hB : ∀ X : Fin 40, faceIsTypeB (b5Swap34 G) (fmap_b5Swap34 X) = faceIsTypeB G X :=
    fun X => (face_b5Swap34_inv G X).2.2
  unfold faceCouplingBonus
  rw [hA]
  split_ifs with hAt
  · have h_eq_c : ∀ (w0 w1 w2 w3 w4 w5 v0 v1 v2 v3 v4 v5 : ℕ),
        ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
         (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0) =
         (if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
         (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0)) →
        ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
         (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0) =
         (if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
         (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)) →
        nmin (min3Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                       (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                      ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                       (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if w0 == 0 then 1 else 0) + (if w1 == 0 then 1 else 0) + (if w2 == 0 then 1 else 0) +
                           (if w3 == 0 then 1 else 0) + (if w4 == 0 then 1 else 0) + (if w5 == 0 then 1 else 0))
                          ((if w0 == 2 then 1 else 0) + (if w1 == 2 then 1 else 0) + (if w2 == 2 then 1 else 0) +
                           (if w3 == 2 then 1 else 0) + (if w4 == 2 then 1 else 0) + (if w5 == 2 then 1 else 0))) =
        nmin (min3Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                       (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                      ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                       (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0)))
             (4 + min2Of6 ((if v0 == 0 then 1 else 0) + (if v1 == 0 then 1 else 0) + (if v2 == 0 then 1 else 0) +
                           (if v3 == 0 then 1 else 0) + (if v4 == 0 then 1 else 0) + (if v5 == 0 then 1 else 0))
                          ((if v0 == 2 then 1 else 0) + (if v1 == 2 then 1 else 0) + (if v2 == 2 then 1 else 0) +
                           (if v3 == 2 then 1 else 0) + (if v4 == 2 then 1 else 0) + (if v5 == 2 then 1 else 0))) := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ hc0 hc2; rw [hc0, hc2]
    apply h_eq_c
    all_goals
      fin_cases F
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨0, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨0, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨0, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨0, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨0, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨0, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨0, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨1, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨1, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨1, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨1, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨1, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨1, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨1, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨2, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨2, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨2, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨2, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨2, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨2, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨2, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨3, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨3, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨3, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨3, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨3, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨3, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨3, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨4, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨4, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨4, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨4, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨4, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨4, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨4, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨5, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨5, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨5, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨5, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨5, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨5, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨5, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨6, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨6, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨6, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨6, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨6, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨8, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨6, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨6, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨10, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨7, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨7, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨7, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨7, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨7, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨9, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨7, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨7, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨11, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨8, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨8, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨8, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨8, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨8, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨8, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨8, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨9, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨9, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨9, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨9, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨9, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨9, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨9, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨10, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨10, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨10, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨10, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨10, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨4, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨10, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨10, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨6, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨11, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨11, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨11, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨11, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨11, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨5, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨11, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨11, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨7, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨12, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨12, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨12, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨12, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨12, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨12, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨12, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨13, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨24, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨13, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨25, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨13, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨13, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨13, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨13, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨13, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨14, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨14, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨14, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨14, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨14, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨14, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨14, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨15, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨26, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨15, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨27, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨15, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨15, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨15, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨15, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨15, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨16, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨16, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨16, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨16, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨16, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨16, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨16, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨17, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨28, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨17, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨29, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨17, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨17, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨17, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨17, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨17, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨18, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨18, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨18, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨20, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨18, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨22, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨18, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨18, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨18, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨19, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨30, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨19, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨31, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨19, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨21, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨19, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨23, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨19, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨19, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨19, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨20, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨20, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨20, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨20, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨20, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨20, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨20, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨21, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨32, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨21, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨33, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨21, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨21, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨21, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨21, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨21, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨22, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨22, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨22, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨16, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨22, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨18, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨22, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨12, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨22, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨22, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨14, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨23, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨34, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨23, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨35, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨23, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨17, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨23, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨19, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨23, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨13, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨23, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨23, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨15, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨24, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨24, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨24, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨24, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨24, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨24, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨24, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨25, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨25, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨25, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨25, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨25, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨25, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨25, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨26, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨26, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨26, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨26, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨26, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨26, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨26, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨27, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨27, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨27, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨27, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨27, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨27, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨27, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨28, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨28, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨28, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨28, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨28, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨28, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨28, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨29, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨29, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨29, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨29, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨29, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨0, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨29, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨29, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨2, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨30, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨30, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨30, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨30, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨30, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨30, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨30, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨31, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨31, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨31, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨31, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨31, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨1, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨31, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨31, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨3, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨32, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨32, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨32, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨32, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨32, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨32, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨32, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨33, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨33, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨33, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨8, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨33, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨10, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨33, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨4, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨33, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨33, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨6, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨34, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨36, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨34, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨38, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨34, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨34, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨34, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨34, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨34, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨35, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨37, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨35, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨39, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨35, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨9, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨35, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨11, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨35, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨5, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨35, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨35, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨7, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨36, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨36, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨36, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨36, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨36, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨36, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨36, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨37, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨20, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨37, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨22, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨37, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨16, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨37, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨18, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨37, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨12, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨37, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨37, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨14, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨38, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨32, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨38, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨34, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨38, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨28, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨38, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨30, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨38, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨24, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨38, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨38, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨26, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
      · have hw0 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨39, by omega⟩) ⟨0, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨0, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨21, by omega⟩, ← hB ⟨33, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw1 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨39, by omega⟩) ⟨1, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨1, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨23, by omega⟩, ← hB ⟨35, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw2 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨39, by omega⟩) ⟨4, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨2, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨17, by omega⟩, ← hB ⟨29, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw3 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨39, by omega⟩) ⟨5, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨3, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨19, by omega⟩, ← hB ⟨31, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw4 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨39, by omega⟩) ⟨2, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨4, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨13, by omega⟩, ← hB ⟨25, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; have hw5 : sqTypeBWeight (b5Swap34 G) (fmap_b5Swap34 ⟨39, by omega⟩) ⟨3, by omega⟩ = sqTypeBWeight G ⟨39, by omega⟩ ⟨5, by omega⟩ := by unfold sqTypeBWeight; dsimp only [fmap_b5Swap34, sqNeighbors]; rw [← hB ⟨15, by omega⟩, ← hB ⟨27, by omega⟩]; dsimp only [fmap_b5Swap34]; omega; rw [hw0, hw1, hw2, hw3, hw4, hw5]; ring
  · rfl
private lemma tripleBonus_b5Swap34_inv (G : Fin 5 → Bits16) (T : Fin 10) :
    tripleCouplingBonus (b5Swap34 G) (tmap_b5Swap34 T) = tripleCouplingBonus G T := by
  have hF := faceBonus_b5Swap34_inv G
  unfold tripleCouplingBonus
  fin_cases T
  · have hf0 := hF ⟨0, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨1, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨2, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨3, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨4, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨5, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨6, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨7, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨8, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨9, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨10, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨11, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨12, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨13, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨14, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨15, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨16, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨17, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨18, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨19, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨20, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨21, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨22, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨23, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨24, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨25, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨26, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨27, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨28, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨29, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨30, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨31, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨32, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨33, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨34, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨35, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
  · have hf0 := hF ⟨36, by omega⟩; dsimp only [fmap_b5Swap34] at hf0; have hf1 := hF ⟨37, by omega⟩; dsimp only [fmap_b5Swap34] at hf1; have hf2 := hF ⟨38, by omega⟩; dsimp only [fmap_b5Swap34] at hf2; have hf3 := hF ⟨39, by omega⟩; dsimp only [fmap_b5Swap34] at hf3; dsimp only [tmap_b5Swap34, tripleFace]; rw [← hf0, ← hf1, ← hf2, ← hf3]; ring
theorem totalSMin_b5Swap34 (G : Fin 5 → Bits16) : totalSMin (b5Swap34 G) = totalSMin G := by
  unfold totalSMin
  exact (Fintype.sum_bijective fmap_b5Swap34 fmap_b5Swap34_bij _ _ (fun F => (face_b5Swap34_inv G F).1)).symm
theorem totalE5_b5Swap34 (G : Fin 5 → Bits16) : totalE5 (b5Swap34 G) = totalE5 G := by
  unfold totalE5
  exact (Fintype.sum_bijective vmap_b5Swap34 vmap_b5Swap34_bij _ _ (fun v => congrArg e5 (vdeg_b5Swap34_inv G v))).symm
theorem maxCouplingBonus_b5Swap34 (G : Fin 5 → Bits16) : maxCouplingBonus (b5Swap34 G) = maxCouplingBonus G := by
  apply le_antisymm
  · rcases exists_triple_eq_maxCouplingBonus (b5Swap34 G) with ⟨T', hT'⟩
    rcases tmap_b5Swap34_bij.2 T' with ⟨T, rfl⟩
    rw [← hT', tripleBonus_b5Swap34_inv G T]; exact tripleCouplingBonus_le_max G T
  · rcases exists_triple_eq_maxCouplingBonus G with ⟨T, hT⟩
    rw [← hT, ← tripleBonus_b5Swap34_inv G T]; exact tripleCouplingBonus_le_max (b5Swap34 G) (tmap_b5Swap34 T)
theorem totalCoupledDefect_b5Swap34 (G : Fin 5 → Bits16) : totalCoupledDefect (b5Swap34 G) = totalCoupledDefect G := by
  unfold totalCoupledDefect; rw [totalSMin_b5Swap34, totalE5_b5Swap34, maxCouplingBonus_b5Swap34]

/-! ### 9. Generic Early-Exit Surplus Accumulator (`accSurplus`) -/

def accSurplusTo (target : ℕ) (surp : Fin 40 → ℕ) : List (Fin 40) → ℕ → ℕ
  | [], lb => lb
  | F :: rest, lb =>
    if Nat.ble target lb then lb
    else accSurplusTo target surp rest (lb + surp F)

lemma accSurplusTo_le (target : ℕ) (surp : Fin 40 → ℕ) (fs : List (Fin 40)) (lb : ℕ) :
    accSurplusTo target surp fs lb ≤ lb + (fs.map surp).sum := by
  induction fs generalizing lb with
  | nil => simp [accSurplusTo]
  | cons F rest ih =>
    unfold accSurplusTo
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons]; omega
    · have := ih (lb + surp F)
      simp only [List.map_cons, List.sum_cons]
      omega

def accSurplus (surp : Fin 40 → ℕ) : List (Fin 40) → ℕ → ℕ := accSurplusTo 61 surp

lemma accSurplus_le (surp : Fin 40 → ℕ) (fs : List (Fin 40)) (lb : ℕ) :
    accSurplus surp fs lb ≤ lb + (fs.map surp).sum :=
  accSurplusTo_le 61 surp fs lb

lemma list_sum_le_finset_sum {f : Fin 40 → ℕ} {fs : List (Fin 40)} (hnd : fs.Nodup) :
    (fs.map f).sum ≤ ∑ F : Fin 40, f F := by
  have h1 : (fs.map f).sum = ∑ F ∈ fs.toFinset, f F := by
    rw [← List.sum_toFinset _ hnd]
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-! ### 10. Square-Flip Symmetries and Even-Pair `Z_2^4` Transforms (`flipPair01..04`) -/

lemma sqUniv2_flipH (a b c d : Bool) : sqUniv2 b a d c = sqUniv2 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sqUniv2_flipV (a b c d : Bool) : sqUniv2 c d a b = sqUniv2 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sq1c_flipH (v a b c d : Bool) : sq1c v b a d c = sq1c v a b c d := by
  cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sq1c_flipV (v a b c d : Bool) : sq1c v c d a b = sq1c v a b c d := by
  cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sq2cSame2_flipH (v a b c d : Bool) : sq2cSame2 v b a d c = sq2cSame2 v a b c d := by
  cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sq2cSame2_flipV (v a b c d : Bool) : sq2cSame2 v c d a b = sq2cSame2 v a b c d := by
  cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sq2cDiff2_flipH (a b c d : Bool) : sq2cDiff2 b a d c = sq2cDiff2 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
lemma sq2cDiff2_flipV (a b c d : Bool) : sq2cDiff2 c d a b = sq2cDiff2 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma isConst16_of_invol (f : Bits16 → Bits16)
    (hinv : ∀ g, f (f g) = g)
    (h0 : f constFalse16 = constFalse16) (h1 : f constTrue16 = constTrue16)
    (g : Bits16) : isConst16 (f g) = isConst16 g := by
  have heq : ∀ c, f g = c ↔ g = f c := fun c =>
    ⟨fun h => by rw [← h, hinv], fun h => by rw [h, hinv]⟩
  unfold isConst16
  by_cases hgf : g = constFalse16
  · subst hgf; simp [h0]
  · by_cases hgt : g = constTrue16
    · subst hgt; simp [h1]
    · have h1' : f g ≠ constFalse16 := fun h => hgf (((heq _).mp h).trans h0)
      have h2' : f g ≠ constTrue16 := fun h => hgt (((heq _).mp h).trans h1)
      simp [hgf, hgt, h1', h2']

lemma flipBit0_constTrue : flipBit0 constTrue16 = constTrue16 := rfl
lemma flipBit0_constFalse : flipBit0 constFalse16 = constFalse16 := rfl
lemma flipBit1_constTrue : flipBit1 constTrue16 = constTrue16 := rfl
lemma flipBit1_constFalse : flipBit1 constFalse16 = constFalse16 := rfl
lemma flipBit2_constTrue : flipBit2 constTrue16 = constTrue16 := rfl
lemma flipBit2_constFalse : flipBit2 constFalse16 = constFalse16 := rfl
lemma flipBit3_constTrue : flipBit3 constTrue16 = constTrue16 := rfl
lemma flipBit3_constFalse : flipBit3 constFalse16 = constFalse16 := rfl

lemma isConst16_flipBit0 (g : Bits16) : isConst16 (flipBit0 g) = isConst16 g :=
  isConst16_of_invol flipBit0 (fun ⟨_,_,_,_⟩ => rfl) rfl rfl g
lemma isConst16_flipBit1 (g : Bits16) : isConst16 (flipBit1 g) = isConst16 g :=
  isConst16_of_invol flipBit1 (fun ⟨_,_,_,_⟩ => rfl) rfl rfl g
lemma isConst16_flipBit2 (g : Bits16) : isConst16 (flipBit2 g) = isConst16 g :=
  isConst16_of_invol flipBit2 (fun ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩ => rfl) rfl rfl g
lemma isConst16_flipBit3 (g : Bits16) : isConst16 (flipBit3 g) = isConst16 g :=
  isConst16_of_invol flipBit3 (fun ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩ => rfl) rfl rfl g
lemma isConst16_swapOpp01 (g : Bits16) : isConst16 (swapOpp01 g) = isConst16 g :=
  isConst16_of_invol swapOpp01 (fun ⟨_,_,_,_⟩ => rfl) rfl rfl g
lemma isConst16_swapOpp12 (g : Bits16) : isConst16 (swapOpp12 g) = isConst16 g :=
  isConst16_of_invol swapOpp12 (fun ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩ => rfl) rfl rfl g
lemma isConst16_swapOpp23 (g : Bits16) : isConst16 (swapOpp23 g) = isConst16 g :=
  isConst16_of_invol swapOpp23 (fun ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩ => rfl) rfl rfl g

lemma neg_neg_bits16 (g : Bits16) : g.neg.neg = g := by
  rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [Bits16.neg, N4.neg]

lemma isConst16_neg (g : Bits16) : isConst16 g.neg = isConst16 g := by
  have heq : ∀ c, g.neg = c ↔ g = c.neg := fun c =>
    ⟨fun h => by rw [← h, neg_neg_bits16], fun h => by rw [h, neg_neg_bits16]⟩
  unfold isConst16
  by_cases hgf : g = constFalse16
  · subst hgf; decide
  · by_cases hgt : g = constTrue16
    · subst hgt; decide
    · have h1' : g.neg ≠ constFalse16 := fun h => hgt ((heq _).mp h)
      have h2' : g.neg ≠ constTrue16 := fun h => hgf ((heq _).mp h)
      simp [hgf, hgt, h1', h2']

def b5Flip1 (G : Fin 5 → Bits16) : Fin 5 → Bits16 := b5Swap01 (b5Flip0 (b5Swap01 G))
def b5Flip2 (G : Fin 5 → Bits16) : Fin 5 → Bits16 := b5Swap12 (b5Flip1 (b5Swap12 G))
def b5Flip3 (G : Fin 5 → Bits16) : Fin 5 → Bits16 := b5Swap23 (b5Flip2 (b5Swap23 G))
def b5Flip4 (G : Fin 5 → Bits16) : Fin 5 → Bits16 := b5Swap34 (b5Flip3 (b5Swap34 G))

def flipPair01 (G : Fin 5 → Bits16) : Fin 5 → Bits16 := b5Flip0 (b5Flip1 G)
def flipPair02 (G : Fin 5 → Bits16) : Fin 5 → Bits16 := b5Flip0 (b5Flip2 G)
def flipPair03 (G : Fin 5 → Bits16) : Fin 5 → Bits16 := b5Flip0 (b5Flip3 G)
def flipPair04 (G : Fin 5 → Bits16) : Fin 5 → Bits16 := b5Flip0 (b5Flip4 G)

theorem totalCoupledDefect_flipPair01 (G : Fin 5 → Bits16) : totalCoupledDefect (flipPair01 G) = totalCoupledDefect G := by
  unfold flipPair01 b5Flip1; simp only [totalCoupledDefect_b5Flip0, totalCoupledDefect_b5Swap01]
theorem totalCoupledDefect_flipPair02 (G : Fin 5 → Bits16) : totalCoupledDefect (flipPair02 G) = totalCoupledDefect G := by
  unfold flipPair02 b5Flip2 b5Flip1; simp only [totalCoupledDefect_b5Flip0, totalCoupledDefect_b5Swap01, totalCoupledDefect_b5Swap12]
theorem totalCoupledDefect_flipPair03 (G : Fin 5 → Bits16) : totalCoupledDefect (flipPair03 G) = totalCoupledDefect G := by
  unfold flipPair03 b5Flip3 b5Flip2 b5Flip1; simp only [totalCoupledDefect_b5Flip0, totalCoupledDefect_b5Swap01, totalCoupledDefect_b5Swap12, totalCoupledDefect_b5Swap23]
theorem totalCoupledDefect_flipPair04 (G : Fin 5 → Bits16) : totalCoupledDefect (flipPair04 G) = totalCoupledDefect G := by
  unfold flipPair04 b5Flip4 b5Flip3 b5Flip2 b5Flip1; simp only [totalCoupledDefect_b5Flip0, totalCoupledDefect_b5Swap01, totalCoupledDefect_b5Swap12, totalCoupledDefect_b5Swap23, totalCoupledDefect_b5Swap34]

lemma flipPair01_apply (G : Fin 5 → Bits16) :
    flipPair01 G 0 = flipBit0 (G 0) ∧ flipPair01 G 1 = flipBit0 (G 1) ∧
    flipPair01 G 2 = flipBit0 (flipBit1 (G 2)) ∧ flipPair01 G 3 = flipBit0 (flipBit1 (G 3)) ∧
    flipPair01 G 4 = flipBit0 (flipBit1 (G 4)) := by
  unfold flipPair01 b5Flip1 b5Flip0 b5Swap01
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases G 0 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0]
  · rcases G 1 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0]
  · rcases G 2 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit1, swapOpp01]
  · rcases G 3 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit1, swapOpp01]
  · rcases G 4 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit1, swapOpp01]

lemma flipPair02_apply (G : Fin 5 → Bits16) :
    flipPair02 G 0 = flipBit1 (G 0) ∧ flipPair02 G 1 = flipBit0 (flipBit1 (G 1)) ∧
    flipPair02 G 2 = flipBit0 (G 2) ∧ flipPair02 G 3 = flipBit0 (flipBit2 (G 3)) ∧
    flipPair02 G 4 = flipBit0 (flipBit2 (G 4)) := by
  unfold flipPair02 b5Flip2 b5Flip1 b5Flip0 b5Swap01 b5Swap12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases G 0 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit1, swapOpp01]
  · rcases G 1 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit1, swapOpp01]
  · rcases G 2 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, swapOpp01]
  · rcases G 3 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit2, swapOpp01, swapOpp12]
  · rcases G 4 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit2, swapOpp01, swapOpp12]

lemma flipPair03_apply (G : Fin 5 → Bits16) :
    flipPair03 G 0 = flipBit2 (G 0) ∧ flipPair03 G 1 = flipBit0 (flipBit2 (G 1)) ∧
    flipPair03 G 2 = flipBit0 (flipBit2 (G 2)) ∧ flipPair03 G 3 = flipBit0 (G 3) ∧
    flipPair03 G 4 = flipBit0 (flipBit3 (G 4)) := by
  unfold flipPair03 b5Flip3 b5Flip2 b5Flip1 b5Flip0 b5Swap01 b5Swap12 b5Swap23
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases G 0 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit2, swapOpp01, swapOpp12]
  · rcases G 1 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit2, swapOpp01, swapOpp12]
  · rcases G 2 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit2, swapOpp01, swapOpp12]
  · rcases G 3 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12]
  · rcases G 4 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit3, swapOpp01, swapOpp12, swapOpp23]

lemma flipPair04_apply (G : Fin 5 → Bits16) :
    flipPair04 G 0 = flipBit3 (G 0) ∧ flipPair04 G 1 = flipBit0 (flipBit3 (G 1)) ∧
    flipPair04 G 2 = flipBit0 (flipBit3 (G 2)) ∧ flipPair04 G 3 = flipBit0 (flipBit3 (G 3)) ∧
    flipPair04 G 4 = flipBit0 (G 4) := by
  unfold flipPair04 b5Flip4 b5Flip3 b5Flip2 b5Flip1 b5Flip0 b5Swap01 b5Swap12 b5Swap23 b5Swap34
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases G 0 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit3, swapOpp01, swapOpp12, swapOpp23]
  · rcases G 1 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit3, swapOpp01, swapOpp12, swapOpp23]
  · rcases G 2 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit3, swapOpp01, swapOpp12, swapOpp23]
  · rcases G 3 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, flipBit3, swapOpp01, swapOpp12, swapOpp23]
  · rcases G 4 with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; simp [Bits16.neg, N4.neg, flipBit0, swapOpp01, swapOpp12, swapOpp23]

/-! ### 11. `mkG5`, `totalSMin5`, `applyZ2`, and Chunked Sorted Checks (`checkAllSortedIdx`) -/

def mkG5 (g0 g1 g2 g3 g4 : Bits16) : Fin 5 → Bits16
  | ⟨0, _⟩ => g0 | ⟨1, _⟩ => g1 | ⟨2, _⟩ => g2 | ⟨3, _⟩ => g3 | ⟨4, _⟩ => g4

lemma mkG5_eta (G : Fin 5 → Bits16) : mkG5 (G 0) (G 1) (G 2) (G 3) (G 4) = G := by
  funext i; fin_cases i <;> rfl

def totalSMin5 (g0 g1 g2 g3 g4 : Bits16) : ℕ :=
  ((List.finRange 40).map (fun F => faceSMin5 g0 g1 g2 g3 g4 F)).sum

lemma totalSMin5_eq (G : Fin 5 → Bits16) :
    totalSMin5 (G 0) (G 1) (G 2) (G 3) (G 4) = totalSMin G := by
  unfold totalSMin5 totalSMin
  have h1 : ∀ f : Fin 40 → ℕ, ((List.finRange 40).map f).sum = ∑ F : Fin 40, f F := by
    intro f
    have hnd : (List.finRange 40).Nodup := List.nodup_finRange 40
    rw [← List.sum_toFinset f hnd]
    congr 1; ext F; simp
  rw [h1]
  exact Finset.sum_congr rfl (fun F _ => faceSMin5_eq G F)

def applyZ2 (f0 f1 f2 f3 : Bool) (G : Fin 5 → Bits16) : Fin 5 → Bits16 :=
  let G1 := if f0 then flipPair01 G else G
  let G2 := if f1 then flipPair02 G1 else G1
  let G3 := if f2 then flipPair03 G2 else G2
  if f3 then flipPair04 G3 else G3

theorem totalCoupledDefect_applyZ2 (f0 f1 f2 f3 : Bool) (G : Fin 5 → Bits16) :
    totalCoupledDefect (applyZ2 f0 f1 f2 f3 G) = totalCoupledDefect G := by
  unfold applyZ2
  cases f3 <;> cases f2 <;> cases f1 <;> cases f0 <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      totalCoupledDefect_flipPair01, totalCoupledDefect_flipPair02,
      totalCoupledDefect_flipPair03, totalCoupledDefect_flipPair04]

lemma applyZ2_zero (f0 f1 f2 f3 : Bool) (G : Fin 5 → Bits16) :
    applyZ2 f0 f1 f2 f3 G 0 =
      (let g1 := if f0 then flipBit0 (G 0) else G 0
       let g2 := if f1 then flipBit1 g1 else g1
       let g3 := if f2 then flipBit2 g2 else g2
       if f3 then flipBit3 g3 else g3) := by
  unfold applyZ2
  cases f3 <;> cases f2 <;> cases f1 <;> cases f0 <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      (flipPair01_apply _).1, (flipPair02_apply _).1,
      (flipPair03_apply _).1, (flipPair04_apply _).1]

lemma applyZ2_inv {α : Type*} (f0 f1 f2 f3 : Bool) (G : Fin 5 → Bits16)
    (P : Bits16 → α)
    (h0 : ∀ g, P (flipBit0 g) = P g) (h1 : ∀ g, P (flipBit1 g) = P g)
    (h2 : ∀ g, P (flipBit2 g) = P g) (h3 : ∀ g, P (flipBit3 g) = P g) (p : Fin 5) :
    P (applyZ2 f0 f1 f2 f3 G p) = P (G p) := by
  have hp1 : ∀ (H : Fin 5 → Bits16), P (flipPair01 H p) = P (H p) := by
    intro H; fin_cases p
    · rw [(flipPair01_apply H).1, h0]
    · rw [(flipPair01_apply H).2.1, h0]
    · rw [(flipPair01_apply H).2.2.1, h0, h1]
    · rw [(flipPair01_apply H).2.2.2.1, h0, h1]
    · rw [(flipPair01_apply H).2.2.2.2, h0, h1]
  have hp2 : ∀ (H : Fin 5 → Bits16), P (flipPair02 H p) = P (H p) := by
    intro H; fin_cases p
    · rw [(flipPair02_apply H).1, h1]
    · rw [(flipPair02_apply H).2.1, h0, h1]
    · rw [(flipPair02_apply H).2.2.1, h0]
    · rw [(flipPair02_apply H).2.2.2.1, h0, h2]
    · rw [(flipPair02_apply H).2.2.2.2, h0, h2]
  have hp3 : ∀ (H : Fin 5 → Bits16), P (flipPair03 H p) = P (H p) := by
    intro H; fin_cases p
    · rw [(flipPair03_apply H).1, h2]
    · rw [(flipPair03_apply H).2.1, h0, h2]
    · rw [(flipPair03_apply H).2.2.1, h0, h2]
    · rw [(flipPair03_apply H).2.2.2.1, h0]
    · rw [(flipPair03_apply H).2.2.2.2, h0, h3]
  have hp4 : ∀ (H : Fin 5 → Bits16), P (flipPair04 H p) = P (H p) := by
    intro H; fin_cases p
    · rw [(flipPair04_apply H).1, h3]
    · rw [(flipPair04_apply H).2.1, h0, h3]
    · rw [(flipPair04_apply H).2.2.1, h0, h3]
    · rw [(flipPair04_apply H).2.2.2.1, h0, h3]
    · rw [(flipPair04_apply H).2.2.2.2, h0]
  unfold applyZ2
  cases f3 <;> cases f2 <;> cases f1 <;> cases f0 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, hp1, hp2, hp3, hp4]

lemma applyZ2_constTrue (f0 f1 f2 f3 : Bool) (G : Fin 5 → Bits16) (p : Fin 5)
    (hc : G p = constTrue16) : applyZ2 f0 f1 f2 f3 G p = constTrue16 := by
  have h := applyZ2_inv f0 f1 f2 f3 G (fun g => g == constTrue16)
    (fun g => Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; constructor <;> intro h'; · rcases g with ⟨_,_,_,_⟩; exact congrArg flipBit0 h'; · rw [h']; rfl))
    (fun g => Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; constructor <;> intro h'; · rcases g with ⟨_,_,_,_⟩; exact congrArg flipBit1 h'; · rw [h']; rfl))
    (fun g => Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; constructor <;> intro h'; · rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; exact congrArg flipBit2 h'; · rw [h']; rfl))
    (fun g => Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; constructor <;> intro h'; · rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; exact congrArg flipBit3 h'; · rw [h']; rfl)) p
  rw [hc, beq_self_eq_true, beq_iff_eq] at h; exact h

lemma applyZ2_constFalse (f0 f1 f2 f3 : Bool) (G : Fin 5 → Bits16) (p : Fin 5)
    (hc : G p = constFalse16) : applyZ2 f0 f1 f2 f3 G p = constFalse16 := by
  have h := applyZ2_inv f0 f1 f2 f3 G (fun g => g == constFalse16)
    (fun g => Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; constructor <;> intro h'; · rcases g with ⟨_,_,_,_⟩; exact congrArg flipBit0 h'; · rw [h']; rfl))
    (fun g => Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; constructor <;> intro h'; · rcases g with ⟨_,_,_,_⟩; exact congrArg flipBit1 h'; · rw [h']; rfl))
    (fun g => Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; constructor <;> intro h'; · rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; exact congrArg flipBit2 h'; · rw [h']; rfl))
    (fun g => Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; constructor <;> intro h'; · rcases g with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; exact congrArg flipBit3 h'; · rw [h']; rfl)) p
  rw [hc, beq_self_eq_true, beq_iff_eq] at h; exact h

def checkAllSortedIdx (maxW lo hi : ℕ) (P : ℕ × Bits16 → Bool) : ℕ → List (ℕ × Bits16) → Bool
  | _, [] => true
  | idx, x :: xs =>
    if Nat.ble (maxW + 1) x.1 then true
    else if Nat.ble hi idx then true
    else if Nat.ble lo idx then P x && checkAllSortedIdx maxW lo hi P (idx + 1) xs
    else checkAllSortedIdx maxW lo hi P (idx + 1) xs

lemma checkAllSortedIdx_merge {maxW lo mid hi : ℕ} {P : ℕ × Bits16 → Bool} :
    ∀ {start : ℕ} {L : List (ℕ × Bits16)},
      checkAllSortedIdx maxW lo mid P start L = true →
      checkAllSortedIdx maxW mid hi P start L = true →
      lo ≤ mid → mid ≤ hi →
      checkAllSortedIdx maxW lo hi P start L = true := by
  intro start L
  induction L generalizing start with
  | nil => intros; rfl
  | cons x xs ih =>
    intro h1 h2 hlm hmh
    unfold checkAllSortedIdx at h1 h2 ⊢
    by_cases hgt : Nat.ble (maxW + 1) x.1 = true
    · simp [hgt]
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      by_cases hhi : Nat.ble hi start = true
      · simp [hhi]
      · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        simp only [Nat.ble_eq] at hhi
        by_cases hmid : Nat.ble mid start = true
        · simp only [hmid, ↓reduceIte] at h1 h2
          simp only [Nat.ble_eq] at hmid
          have hlo : Nat.ble lo start = true := by simp [Nat.ble_eq]; omega
          simp only [hlo, ↓reduceIte, Bool.and_eq_true] at h2 ⊢
          refine ⟨h2.1, ih ?_ h2.2 hlm hmh⟩
          cases xs with
          | nil => rfl
          | cons y ys =>
            unfold checkAllSortedIdx
            split_ifs with ha hb
            · rfl
            · rfl
            · exfalso; simp only [Nat.ble_eq] at hb; omega
            · exfalso; simp only [Nat.ble_eq] at hb; omega
        · simp only [hmid, Bool.false_eq_true, ↓reduceIte] at h1 h2
          by_cases hlo : Nat.ble lo start = true
          · simp only [hlo, ↓reduceIte, Bool.and_eq_true] at h1 ⊢
            exact ⟨h1.1, ih h1.2 h2 hlm hmh⟩
          · simp only [hlo, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            exact ih h1 h2 hlm hmh

lemma checkAllSorted_of_idx {maxW hi : ℕ} {P : ℕ × Bits16 → Bool} :
    ∀ {start : ℕ} {L : List (ℕ × Bits16)},
      start + L.length ≤ hi →
      checkAllSortedIdx maxW start hi P start L = true →
      checkAllSorted maxW P L = true := by
  intro start L
  induction L generalizing start with
  | nil => intros; rfl
  | cons x xs ih =>
    intro hlen hchk
    unfold checkAllSortedIdx at hchk
    unfold checkAllSorted
    by_cases hgt : Nat.ble (maxW + 1) x.1 = true
    · simp [hgt]
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      have hnhi : Nat.ble hi start = false := by
        cases hb : Nat.ble hi start
        · rfl
        · simp only [Nat.ble_eq] at hb; simp at hlen; omega
      have hlo : Nat.ble start start = true := by simp [Nat.ble_eq]
      simp only [hnhi, Bool.false_eq_true, ↓reduceIte, hlo, Bool.and_eq_true] at hchk
      have hsub : checkAllSortedIdx maxW (start + 1) hi P (start + 1) xs = true := by
        have hmono : ∀ (a b : ℕ) (ys : List (ℕ × Bits16)), a ≤ b →
            checkAllSortedIdx maxW a hi P b ys = true → checkAllSortedIdx maxW b hi P b ys = true := by
          intro a b ys
          induction ys generalizing a b with
          | nil => intros; rfl
          | cons y ys' ihy =>
            intro hab hc
            unfold checkAllSortedIdx at hc ⊢
            by_cases h1 : Nat.ble (maxW + 1) y.1 = true
            · simp [h1]
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc ⊢
              by_cases h2 : Nat.ble hi b = true
              · simp [h2]
              · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hc ⊢
                have ha : Nat.ble a b = true := by simp [Nat.ble_eq]; omega
                have hb : Nat.ble b b = true := by simp [Nat.ble_eq]
                simp only [ha, hb, ↓reduceIte, Bool.and_eq_true] at hc ⊢
                exact ⟨hc.1, ihy a (b + 1) (by omega) hc.2⟩
        exact hmono start (start + 1) xs (by omega) hchk.2
      simp only [Bool.and_eq_true]
      exact ⟨hchk.1, ih (by simp at hlen; omega) hsub⟩

end NashM5

