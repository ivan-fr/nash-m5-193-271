import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Upper Bound Machinery for Five-Player Binary Games (`L_5 ≤ 138`, `μ_5 ≤ 271`)

Machine-checked foundations of the upper bound proof (100% pure Lean 4 kernel proofs,
standard Mathlib foundations only):
1. Exhaustive 4096-pattern `Q_3` slack table `sMinQ3` and soundness theorem `sMinQ3_le_slack`:
   - Exact zero-slack classification (`2` Type-A patterns with `h_F = 4`, `6` Type-B with `h_F = 0`);
   - Unconditional universal additive charge `cUniv2(pat) ≤ 2 * sMinQ3(pat)` on ALL 4096 patterns;
   - Exact mod-4 tight-face law: `2 * sMinQ3(pat) = cUniv2(pat) → hFQ3(pat) % 4 = sMinQ3(pat) % 4`;
   - Sharp two-constant charge (used on faces with 2 globally constant players).
2. Exact Type-A and Type-B square-coupling theorems (`s_G ≥ 2 * m_G`, Type-A missing-square
   slack lower bounds, and the `≥ 12` per-face bound for Case `k = 0 (2+3)`).
3. Exact `Q_5` defect identity `∑_F s_F + ∑_v e_5(d_v) = 6 * (144 - L_5)` and mod-6
   amplification (`defect ≥ 31 → defect ≥ 36 ∧ L_5 ≤ 138 ∧ μ_5 ≤ 271`).
4. Analytic `Q_4` universal-charge dichotomy:
   `2 * W2_univ(g) = 3 * cutQ4(g) + 2 * wt1CountQ4(g) + 8 * diag2CountQ4(g)` together with
   Harper's `Q_3` edge-isoperimetric bound and the no-isolated-`wt1` lemma on `Q_4` prove
   for EVERY nonconstant `g : Fin 16 → Bool`:
   `W2_univ(g) = 12 ∨ 15 ≤ W2_univ(g)`.
5. Complete elimination of Case `k = 5` (all 5 players nonconstant, from the universal charge
   and tight mod-4 law) and Case `k = 0` (`0+5, 1+4, 2+3`, defect `≥ 48`), plus the exact
   `2 * ∑ e_5(d_v) ≥ 3 * (pop(g_0) + pop(g_1))` vertex-excess lemma for Case `k = 2 (0+3)`.
-/

namespace NashM5

/-! ### 1. Exact `Q_3` 4096-Pattern Table and Unconditional Additive Charges -/

@[inline] def nbit (pat : ℕ) : ℕ → Bool
  | 0  => pat % 2 == 1
  | 1  => (pat / 2) % 2 == 1
  | 2  => (pat / 4) % 2 == 1
  | 3  => (pat / 8) % 2 == 1
  | 4  => (pat / 16) % 2 == 1
  | 5  => (pat / 32) % 2 == 1
  | 6  => (pat / 64) % 2 == 1
  | 7  => (pat / 128) % 2 == 1
  | 8  => (pat / 256) % 2 == 1
  | 9  => (pat / 512) % 2 == 1
  | 10 => (pat / 1024) % 2 == 1
  | 11 => (pat / 2048) % 2 == 1
  | idx => (pat / 2 ^ idx) % 2 == 1

/-- Forces eager kernel reduction of a `Nat` argument to a GMP numeral before passing it to `f`
    (prevents call-by-name re-evaluation in `decide`). -/
@[inline] def forceNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

lemma forceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := by
  cases x <;> rfl

/-- Number of pure Nash equilibria `h_F` on a 12-bit 3-face sign pattern `(b0..b11)`. -/
def hFQ3Bits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : ℕ :=
  (if !b0 && !b4 && !b8  then 1 else 0) +
  (if !b1 && !b5 &&  b8  then 1 else 0) +
  (if !b2 &&  b4 && !b9  then 1 else 0) +
  (if !b3 &&  b5 &&  b9  then 1 else 0) +
  (if  b0 && !b6 && !b10 then 1 else 0) +
  (if  b1 && !b7 &&  b10 then 1 else 0) +
  (if  b2 &&  b6 && !b11 then 1 else 0) +
  (if  b3 &&  b7 &&  b11 then 1 else 0)

def hFQ3 (pat : ℕ) : ℕ :=
  hFQ3Bits (nbit pat 0) (nbit pat 1) (nbit pat 2) (nbit pat 3)
           (nbit pat 4) (nbit pat 5) (nbit pat 6) (nbit pat 7)
           (nbit pat 8) (nbit pat 9) (nbit pat 10) (nbit pat 11)

/-- Encodes `(np_sq, nm_sq)` for one square as `np_sq + 16 * nm_sq` (zero tuple allocations). -/
@[inline] def evalSqCode (sa0 sa1 sb0 sb1 f0 f1 f2 f3 fv : Bool) : ℕ :=
  if sa0 == sa1 || sb0 == sb1 then 0
  else if (f0 == fv) || (f1 == fv) || (f2 == fv) || (f3 == fv) then
    if sa1 != sb1 then 1 else 16
  else 0

/-- Packed `(np + 16 * nm)` for all 6 squares of `(b0..b11)` (single pass, zero tuples). -/
def sqCodeBits (p00 p01 p02 p03 p10 p11 p12 p13 p20 p21 p22 p23 : Bool) : ℕ :=
  evalSqCode p10 p11 p20 p21 p00 p01 p02 p03 false +
  evalSqCode p12 p13 p22 p23 p00 p01 p02 p03 true +
  evalSqCode p00 p01 p20 p22 p10 p11 p12 p13 false +
  evalSqCode p02 p03 p21 p23 p10 p11 p12 p13 true +
  evalSqCode p00 p02 p10 p12 p20 p21 p22 p23 false +
  evalSqCode p01 p03 p11 p13 p20 p21 p22 p23 true

def sqCodeQ3 (pat : ℕ) : ℕ :=
  sqCodeBits (nbit pat 0) (nbit pat 1) (nbit pat 2) (nbit pat 3)
             (nbit pat 4) (nbit pat 5) (nbit pat 6) (nbit pat 7)
             (nbit pat 8) (nbit pat 9) (nbit pat 10) (nbit pat 11)

/-- Counts `(np, nm)` of candidate positive- and negative-index 2-mixer squares on `pat`. -/
def sqCountsQ3 (pat : ℕ) : ℕ × ℕ :=
  let code := sqCodeQ3 pat
  (code % 16, code / 16)

/-- Pure-`Nat` `min`/`max` (uses kernel `Nat.ble` directly, zero `Int` or typeclass overhead). -/
@[inline] def nmin (a b : ℕ) : ℕ := if Nat.ble a b then a else b
@[inline] def nmax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

/-- Pure-`Nat` O(1) closed form for
    `max { hF + 2*(p + n) + 6*c3 | 0 ≤ p ≤ np, 0 ≤ n ≤ nm, hF + p = n + shift }`,
    where `shift = 1 - iota3 ∈ {0, 1, 2}`. Zero `Int` operations! -/
def bestBranchNat (hF np nm c3 shift : ℕ) : ℕ :=
  if Nat.ble shift hF then
    let d := hF - shift
    if Nat.ble d nm then hF + 2 * (2 * nmin np (nm - d) + d) + 6 * c3 else 0
  else
    let d := shift - hF
    if Nat.ble d np then hF + 2 * (2 * nmin nm (np - d) + d) + 6 * c3 else 0

/-- Exact minimum 3-face slack `s_min` on `(b0..b11)`. -/
def sMinBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : ℕ :=
  forceNat (hFQ3Bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) fun hF =>
  forceNat (sqCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) fun code =>
  forceNat (code % 16) fun np =>
  forceNat (code / 16) fun nm =>
  let b0v := bestBranchNat hF np nm 0 1
  let b1v := bestBranchNat hF np nm 1 0
  let b2v := bestBranchNat hF np nm 1 2
  let b3v := bestBranchNat hF np nm 2 1
  22 - nmax (nmax b0v b1v) (nmax b2v b3v)

def sMinQ3 (pat : ℕ) : ℕ :=
  sMinBits (nbit pat 0) (nbit pat 1) (nbit pat 2) (nbit pat 3)
           (nbit pat 4) (nbit pat 5) (nbit pat 6) (nbit pat 7)
           (nbit pat 8) (nbit pat 9) (nbit pat 10) (nbit pat 11)

/-- Pure-`Nat` O(1) closed form for
    `max { hF + p + n + c3 | 0 ≤ p ≤ np, 0 ≤ n ≤ nm, hF + p = n + shift }`,
    used to certify `μ_3 ≤ 9` directly from the 4096 `Q_3` patterns. -/
def maxEqBranchNat (hF np nm c3 shift : ℕ) : ℕ :=
  if Nat.ble shift hF then
    let d := hF - shift
    if Nat.ble d nm then hF + 2 * nmin np (nm - d) + d + c3 else 0
  else
    let d := shift - hF
    if Nat.ble d np then hF + 2 * nmin nm (np - d) + d + c3 else 0

def maxEqBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : ℕ :=
  forceNat (hFQ3Bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) fun hF =>
  forceNat (sqCodeBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) fun code =>
  forceNat (code % 16) fun np =>
  forceNat (code / 16) fun nm =>
  let e0 := maxEqBranchNat hF np nm 0 1
  let e1 := maxEqBranchNat hF np nm 1 0
  let e2 := maxEqBranchNat hF np nm 1 2
  let e3 := maxEqBranchNat hF np nm 2 1
  nmax (nmax e0 e1) (nmax e2 e3)

lemma le_maxEqBranchNat (hF np nm c3 shift p n : ℕ)
    (hp : p ≤ np) (hn : n ≤ nm) (hidx : hF + p = n + shift) :
    hF + p + n + c3 ≤ maxEqBranchNat hF np nm c3 shift := by
  unfold maxEqBranchNat nmin
  dsimp only
  simp only [Nat.ble_eq]
  split_ifs <;> omega

lemma le_bestBranchNat (hF np nm c3 shift p n : ℕ)
    (hp : p ≤ np) (hn : n ≤ nm) (hidx : hF + p = n + shift) :
    hF + 2 * (p + n) + 6 * c3 ≤ bestBranchNat hF np nm c3 shift := by
  unfold bestBranchNat nmin
  dsimp only
  simp only [Nat.ble_eq]
  split_ifs <;> omega

/-- Every Harsanyi-valid 3-face configuration `(p, n, c3, iota3)` on `pat` has slack `≥ sMinQ3 pat`. -/
theorem sMinQ3_le_slack (pat p n c3 : ℕ) (iota3 : ℤ)
    (hp : p ≤ (sqCountsQ3 pat).1) (hn : n ≤ (sqCountsQ3 pat).2)
    (hc3 : (c3 = 0 ∧ iota3 = 0) ∨ (c3 = 1 ∧ (iota3 = 1 ∨ iota3 = -1)) ∨ (c3 = 2 ∧ iota3 = 0))
    (hidx : (hFQ3 pat : ℤ) + (p : ℤ) - (n : ℤ) + iota3 = 1) :
    sMinQ3 pat ≤ 22 - (hFQ3 pat + 2 * (p + n) + 6 * c3) := by
  unfold sMinQ3 sMinBits nmax
  simp only [forceNat_eq, Nat.ble_eq]
  unfold sqCountsQ3 sqCodeQ3 at hp hn
  dsimp only at hp hn
  change _ ≤ 22 - (hFQ3Bits _ _ _ _ _ _ _ _ _ _ _ _ + 2 * (p + n) + 6 * c3)
  unfold hFQ3 at hidx
  set hF := hFQ3Bits (nbit pat 0) (nbit pat 1) (nbit pat 2) (nbit pat 3)
                     (nbit pat 4) (nbit pat 5) (nbit pat 6) (nbit pat 7)
                     (nbit pat 8) (nbit pat 9) (nbit pat 10) (nbit pat 11)
  set code := sqCodeBits (nbit pat 0) (nbit pat 1) (nbit pat 2) (nbit pat 3)
                         (nbit pat 4) (nbit pat 5) (nbit pat 6) (nbit pat 7)
                         (nbit pat 8) (nbit pat 9) (nbit pat 10) (nbit pat 11)
  set np := code % 16
  set nm := code / 16
  rcases hc3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · have hb := le_bestBranchNat hF np nm 0 1 p n hp hn (by omega)
    split_ifs <;> omega
  · have hb := le_bestBranchNat hF np nm 1 0 p n hp hn (by omega)
    split_ifs <;> omega
  · have hb := le_bestBranchNat hF np nm 1 2 p n hp hn (by omega)
    split_ifs <;> omega
  · have hb := le_bestBranchNat hF np nm 2 1 p n hp hn (by omega)
    split_ifs <;> omega

def isTypeABits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : Bool :=
  hFQ3Bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 4 &&
  sMinBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 0

def isTypeBBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : Bool :=
  hFQ3Bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 0 &&
  sMinBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 == 0

def isTypeA (pat : ℕ) : Bool :=
  isTypeABits (nbit pat 0) (nbit pat 1) (nbit pat 2) (nbit pat 3)
              (nbit pat 4) (nbit pat 5) (nbit pat 6) (nbit pat 7)
              (nbit pat 8) (nbit pat 9) (nbit pat 10) (nbit pat 11)

def isTypeB (pat : ℕ) : Bool :=
  isTypeBBits (nbit pat 0) (nbit pat 1) (nbit pat 2) (nbit pat 3)
              (nbit pat 4) (nbit pat 5) (nbit pat 6) (nbit pat 7)
              (nbit pat 8) (nbit pat 9) (nbit pat 10) (nbit pat 11)

inductive SqType
  | const (v : Bool)
  | wt1 (maj : Bool)
  | edge2
  | diag2
  deriving DecidableEq, Repr

def classifyRow4 (b0 b1 b2 b3 : Bool) : SqType :=
  let g0 := b0
  let g1 := !b1
  let g2 := !b2
  let g3 := b3
  let cnt := (if g0 then 1 else 0) + (if g1 then 1 else 0) +
             (if g2 then 1 else 0) + (if g3 then 1 else 0)
  if cnt == 0 then SqType.const false
  else if cnt == 4 then SqType.const true
  else if cnt == 1 then SqType.wt1 false
  else if cnt == 3 then SqType.wt1 true
  else if g0 == g3 then SqType.diag2
  else SqType.edge2

def rowTypeQ3 (pat : ℕ) (p : Fin 3) : SqType :=
  match p with
  | 0 => classifyRow4 (nbit pat 0) (nbit pat 1) (nbit pat 2) (nbit pat 3)
  | 1 => classifyRow4 (nbit pat 4) (nbit pat 5) (nbit pat 6) (nbit pat 7)
  | 2 => classifyRow4 (nbit pat 8) (nbit pat 9) (nbit pat 10) (nbit pat 11)

def SqType.isConst : SqType → Bool
  | SqType.const _ => true
  | _ => false

/-- Doubled universal additive charge (`const ↦ 0, wt1 ↦ 2, edge2 ↦ 1, diag2 ↦ 6`). -/
def cUniv2Row : SqType → ℕ
  | SqType.const _ => 0
  | SqType.wt1 _ => 2
  | SqType.edge2 => 1
  | SqType.diag2 => 6

def cUniv2Pat (pat : ℕ) : ℕ :=
  cUniv2Row (rowTypeQ3 pat 0) + cUniv2Row (rowTypeQ3 pat 1) + cUniv2Row (rowTypeQ3 pat 2)

/-- Two-constant sharp charge for 1 nonconstant row paired with 2 constant rows `(c0, c1)`. -/
def cTwoConstReq (c0 c1 : Bool) : SqType → ℕ
  | SqType.const _ => 0
  | SqType.wt1 maj => if c0 != c1 then 4 else if maj == c0 then 3 else 1
  | SqType.edge2 => if c0 != c1 then 4 else 2
  | SqType.diag2 => 6

/-- Per-pattern audit directly on 12 Boolean bits (ZERO `nbit` divisions in kernel `decide`!):
    verifies zero-slack classification, universal charge, tight mod-4 law, two-const charge,
    and `μ_3 ≤ 9` (`maxEqBits ≤ 9`) across all 4096 patterns. -/
def checkPatBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : Bool :=
  forceNat (sMinBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) fun s =>
  forceNat (hFQ3Bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) fun h =>
  let t0 := classifyRow4 b0 b1 b2 b3
  let t1 := classifyRow4 b4 b5 b6 b7
  let t2 := classifyRow4 b8 b9 b10 b11
  forceNat (cUniv2Row t0 + cUniv2Row t1 + cUniv2Row t2) fun c2 =>
  let ok0 := (s != 0) || (h == 4) || (h == 0)
  let okU := Nat.ble c2 (2 * s)
  let okMod4 := (2 * s != c2) || (h % 4 == s % 4)
  let ok2 :=
    match t0, t1, t2 with
    | SqType.const c0, SqType.const c1, nc => if nc.isConst then true else Nat.ble (cTwoConstReq c0 c1 nc) s
    | SqType.const c0, nc, SqType.const c1 => if nc.isConst then true else Nat.ble (cTwoConstReq c0 c1 nc) s
    | nc, SqType.const c0, SqType.const c1 => if nc.isConst then true else Nat.ble (cTwoConstReq c0 c1 nc) s
    | _, _, _ => true
  let okMu3 := Nat.ble (maxEqBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) 9
  ok0 && okU && okMod4 && ok2 && okMu3

def checkPatQ3 (pat : ℕ) : Bool :=
  checkPatBits (nbit pat 0) (nbit pat 1) (nbit pat 2) (nbit pat 3)
               (nbit pat 4) (nbit pat 5) (nbit pat 6) (nbit pat 7)
               (nbit pat 8) (nbit pat 9) (nbit pat 10) (nbit pat 11)

private def allB1 (f : Bool → Bool) : Bool := f false && f true
private def allB2 (f : Bool → Bool → Bool) : Bool := allB1 (f false) && allB1 (f true)
private def allB3 (f : Bool → Bool → Bool → Bool) : Bool := allB2 (f false) && allB2 (f true)
private def allB4 (f : Bool → Bool → Bool → Bool → Bool) : Bool := allB3 (f false) && allB3 (f true)
private def allB5 (f : Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allB4 (f false) && allB4 (f true)
private def allB6 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allB5 (f false) && allB5 (f true)
private def allB7 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allB6 (f false) && allB6 (f true)
private def allB8 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allB7 (f false) && allB7 (f true)
private def allB9 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool := allB8 (f false) && allB8 (f true)

private lemma allB1_ok {f : Bool → Bool} (h : allB1 f = true) (b : Bool) : f b = true := by
  cases b <;> simp_all [allB1]
private lemma allB2_ok {f} (h : allB2 f = true) (b0 b1 : Bool) : f b0 b1 = true := by
  cases b0 <;> simp only [allB2, Bool.and_eq_true] at h; exact allB1_ok h.1 b1; exact allB1_ok h.2 b1
private lemma allB3_ok {f} (h : allB3 f = true) (b0 b1 b2 : Bool) : f b0 b1 b2 = true := by
  cases b0 <;> simp only [allB3, Bool.and_eq_true] at h; exact allB2_ok h.1 b1 b2; exact allB2_ok h.2 b1 b2
private lemma allB4_ok {f} (h : allB4 f = true) (b0 b1 b2 b3 : Bool) : f b0 b1 b2 b3 = true := by
  cases b0 <;> simp only [allB4, Bool.and_eq_true] at h; exact allB3_ok h.1 b1 b2 b3; exact allB3_ok h.2 b1 b2 b3
private lemma allB5_ok {f} (h : allB5 f = true) (b0 b1 b2 b3 b4 : Bool) : f b0 b1 b2 b3 b4 = true := by
  cases b0 <;> simp only [allB5, Bool.and_eq_true] at h; exact allB4_ok h.1 b1 b2 b3 b4; exact allB4_ok h.2 b1 b2 b3 b4
private lemma allB6_ok {f} (h : allB6 f = true) (b0 b1 b2 b3 b4 b5 : Bool) : f b0 b1 b2 b3 b4 b5 = true := by
  cases b0 <;> simp only [allB6, Bool.and_eq_true] at h; exact allB5_ok h.1 b1 b2 b3 b4 b5; exact allB5_ok h.2 b1 b2 b3 b4 b5
private lemma allB7_ok {f} (h : allB7 f = true) (b0 b1 b2 b3 b4 b5 b6 : Bool) : f b0 b1 b2 b3 b4 b5 b6 = true := by
  cases b0 <;> simp only [allB7, Bool.and_eq_true] at h; exact allB6_ok h.1 b1 b2 b3 b4 b5 b6; exact allB6_ok h.2 b1 b2 b3 b4 b5 b6
private lemma allB8_ok {f} (h : allB8 f = true) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : f b0 b1 b2 b3 b4 b5 b6 b7 = true := by
  cases b0 <;> simp only [allB8, Bool.and_eq_true] at h; exact allB7_ok h.1 b1 b2 b3 b4 b5 b6 b7; exact allB7_ok h.2 b1 b2 b3 b4 b5 b6 b7
private lemma allB9_ok {f} (h : allB9 f = true) (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : f b0 b1 b2 b3 b4 b5 b6 b7 b8 = true := by
  cases b0 <;> simp only [allB9, Bool.and_eq_true] at h; exact allB8_ok h.1 b1 b2 b3 b4 b5 b6 b7 b8; exact allB8_ok h.2 b1 b2 b3 b4 b5 b6 b7 b8

private lemma q3_audit_0 : allB9 (checkPatBits false false false) = true := by decide
private lemma q3_audit_1 : allB9 (checkPatBits false false true ) = true := by decide
private lemma q3_audit_2 : allB9 (checkPatBits false true  false) = true := by decide
private lemma q3_audit_3 : allB9 (checkPatBits false true  true ) = true := by decide
private lemma q3_audit_4 : allB9 (checkPatBits true  false false) = true := by decide
private lemma q3_audit_5 : allB9 (checkPatBits true  false true ) = true := by decide
private lemma q3_audit_6 : allB9 (checkPatBits true  true  false) = true := by decide
private lemma q3_audit_7 : allB9 (checkPatBits true  true  true ) = true := by decide

private lemma checkPatBits_all (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) :
    checkPatBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 = true := by
  cases b0 <;> cases b1 <;> cases b2
  · exact allB9_ok q3_audit_0 b3 b4 b5 b6 b7 b8 b9 b10 b11
  · exact allB9_ok q3_audit_1 b3 b4 b5 b6 b7 b8 b9 b10 b11
  · exact allB9_ok q3_audit_2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  · exact allB9_ok q3_audit_3 b3 b4 b5 b6 b7 b8 b9 b10 b11
  · exact allB9_ok q3_audit_4 b3 b4 b5 b6 b7 b8 b9 b10 b11
  · exact allB9_ok q3_audit_5 b3 b4 b5 b6 b7 b8 b9 b10 b11
  · exact allB9_ok q3_audit_6 b3 b4 b5 b6 b7 b8 b9 b10 b11
  · exact allB9_ok q3_audit_7 b3 b4 b5 b6 b7 b8 b9 b10 b11

/-- **Theorem (Exhaustive 4096 `Q_3` Pattern Audit):** Every `pat : Fin 4096` satisfies
    zero-slack classification, unconditional universal charge `cUniv2Pat pat ≤ 2 * sMinQ3 pat`,
    the exact tight mod-4 law `2 * sMinQ3 pat = cUniv2Pat pat → hFQ3 pat % 4 = sMinQ3 pat % 4`,
    and the two-constant sharp charge bound. -/
theorem q3_all_4096_verified (pat : Fin 4096) : checkPatQ3 pat.val = true :=
  checkPatBits_all _ _ _ _ _ _ _ _ _ _ _ _

/-- Extracted universal charge inequality and tight mod-4 law for every `pat : Fin 4096`. -/
theorem q3_universal_charge_and_mod4 (pat : Fin 4096) :
    cUniv2Pat pat.val ≤ 2 * sMinQ3 pat.val ∧
    (2 * sMinQ3 pat.val = cUniv2Pat pat.val → hFQ3 pat.val % 4 = sMinQ3 pat.val % 4) := by
  have h := q3_all_4096_verified pat
  unfold checkPatQ3 checkPatBits at h
  simp only [forceNat_eq, Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨_, hU⟩, hMod4⟩, _⟩, _⟩
  refine ⟨hU, fun heq => ?_⟩
  rcases hMod4 with hne | hmod
  · exact absurd heq hne
  · exact hmod

/-- **Self-contained proof of `μ_3 ≤ 9`:** Every Harsanyi-valid 3-player binary game pattern
    has at most `9` regular Nash equilibria (`hF + p + n + c3 ≤ 9`). -/
theorem mu3_le_nine (pat : Fin 4096) (p n c3 : ℕ) (iota3 : ℤ)
    (hp : p ≤ (sqCountsQ3 pat.val).1) (hn : n ≤ (sqCountsQ3 pat.val).2)
    (hc3 : (c3 = 0 ∧ iota3 = 0) ∨ (c3 = 1 ∧ (iota3 = 1 ∨ iota3 = -1)) ∨ (c3 = 2 ∧ iota3 = 0))
    (hidx : (hFQ3 pat.val : ℤ) + (p : ℤ) - (n : ℤ) + iota3 = 1) :
    hFQ3 pat.val + p + n + c3 ≤ 9 := by
  have hall := q3_all_4096_verified pat
  unfold checkPatQ3 checkPatBits at hall
  simp only [forceNat_eq, Nat.ble_eq, Bool.and_eq_true] at hall
  have hle9 : maxEqBits (nbit pat.val 0) (nbit pat.val 1) (nbit pat.val 2) (nbit pat.val 3)
      (nbit pat.val 4) (nbit pat.val 5) (nbit pat.val 6) (nbit pat.val 7)
      (nbit pat.val 8) (nbit pat.val 9) (nbit pat.val 10) (nbit pat.val 11) ≤ 9 := hall.2
  unfold maxEqBits nmax at hle9
  simp only [forceNat_eq, Nat.ble_eq] at hle9
  unfold sqCountsQ3 sqCodeQ3 at hp hn
  dsimp only at hp hn
  unfold hFQ3 at hidx ⊢
  set hF := hFQ3Bits (nbit pat.val 0) (nbit pat.val 1) (nbit pat.val 2) (nbit pat.val 3)
                     (nbit pat.val 4) (nbit pat.val 5) (nbit pat.val 6) (nbit pat.val 7)
                     (nbit pat.val 8) (nbit pat.val 9) (nbit pat.val 10) (nbit pat.val 11)
  set code := sqCodeBits (nbit pat.val 0) (nbit pat.val 1) (nbit pat.val 2) (nbit pat.val 3)
                         (nbit pat.val 4) (nbit pat.val 5) (nbit pat.val 6) (nbit pat.val 7)
                         (nbit pat.val 8) (nbit pat.val 9) (nbit pat.val 10) (nbit pat.val 11)
  set np := code % 16
  set nm := code / 16
  rcases hc3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · have hb := le_maxEqBranchNat hF np nm 0 1 p n hp hn (by omega)
    split_ifs at hle9 <;> omega
  · have hb := le_maxEqBranchNat hF np nm 1 0 p n hp hn (by omega)
    split_ifs at hle9 <;> omega
  · have hb := le_maxEqBranchNat hF np nm 1 2 p n hp hn (by omega)
    split_ifs at hle9 <;> omega
  · have hb := le_maxEqBranchNat hF np nm 2 1 p n hp hn (by omega)
    split_ifs at hle9 <;> omega

private def cntB1 (f : Bool → ℕ) : ℕ := f false + f true
private def cntB2 (f : Bool → Bool → ℕ) : ℕ := cntB1 (f false) + cntB1 (f true)
private def cntB3 (f : Bool → Bool → Bool → ℕ) : ℕ := cntB2 (f false) + cntB2 (f true)
private def cntB4 (f : Bool → Bool → Bool → Bool → ℕ) : ℕ := cntB3 (f false) + cntB3 (f true)
private def cntB5 (f : Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ := cntB4 (f false) + cntB4 (f true)
private def cntB6 (f : Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ := cntB5 (f false) + cntB5 (f true)
private def cntB7 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ := cntB6 (f false) + cntB6 (f true)
private def cntB8 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ := cntB7 (f false) + cntB7 (f true)
private def cntB9 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ := cntB8 (f false) + cntB8 (f true)
private def cntB10 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ := cntB9 (f false) + cntB9 (f true)
private def cntB11 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ := cntB10 (f false) + cntB10 (f true)
def countBits12 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : ℕ :=
  cntB11 (fun b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 => if f false b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 then 1 else 0) +
  cntB11 (fun b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 => if f true  b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 then 1 else 0)

/-- Exact Type-A (`2`) and Type-B (`6`) counts among all 4096 `Q_3` patterns. -/
theorem q3_typeA_typeB_counts :
    countBits12 isTypeABits = 2 ∧ countBits12 isTypeBBits = 6 := by
  decide

/-! ### 2. Type-A and Type-B Square-Coupling Bounds (Explicit Subgame vs Full-Game Counts) -/

/-- On a Type-B 3-face (`h_G = 0`, `n_+ = 4`, `n_- = 2`), Harsanyi's index identity applies to the
    3-player **subgame** counts `(p_sub, n_sub, c3_sub, iota3_sub)`. Every full-game equilibrium on
    `G` is a subgame equilibrium (`p ≤ p_sub`, `n ≤ n_sub`, `c3 ≤ c3_sub`). If `m ≤ 2` negative
    squares fail to host a full-game 2-mixer (`n ≤ 2 - m`), then `s_G ≥ 2 * m`. -/
theorem typeB_missing_negative_squares (m p n c3 p_sub n_sub c3_sub : ℕ) (iota3_sub : ℤ)
    (hm : m ≤ 2) (_hp_sub : p_sub ≤ 4) (hn_sub : n_sub ≤ 2)
    (hp : p ≤ p_sub) (hn : n ≤ n_sub) (hc3_le : c3 ≤ c3_sub) (hmiss : n ≤ 2 - m)
    (hc3 : (c3_sub = 0 ∧ iota3_sub = 0) ∨ (c3_sub = 1 ∧ (iota3_sub = 1 ∨ iota3_sub = -1)) ∨ (c3_sub = 2 ∧ iota3_sub = 0))
    (hidx : (p_sub : ℤ) - (n_sub : ℤ) + iota3_sub = 1) :
    2 * m ≤ 22 - (2 * (p + n) + 6 * c3) := by
  rcases hc3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- On a Type-A 3-face (`h_F = 4`, `n_+ = 0`, `n_- = 6`), Harsanyi's index identity applies to the
    3-player **subgame** counts `(n_sub, c3_sub, iota3_sub)`, while full-game counts `(n, c3)`
    satisfy `n ≤ n_sub` and `c3 ≤ c3_sub`. -/
theorem typeA_valid_slack (n c3 n_sub c3_sub : ℕ) (iota3_sub : ℤ)
    (_hn_sub : n_sub ≤ 6) (hn : n ≤ n_sub) (hc3_le : c3 ≤ c3_sub)
    (hc3 : (c3_sub = 0 ∧ iota3_sub = 0) ∨ (c3_sub = 1 ∧ (iota3_sub = 1 ∨ iota3_sub = -1)) ∨ (c3_sub = 2 ∧ iota3_sub = 0))
    (hidx : (4 : ℤ) - (n_sub : ℤ) + iota3_sub = 1) :
    (c3 = 2 ∧ n ≤ 3 ∧ 22 - (4 + 2 * n + 6 * c3) = 6 - 2 * n) ∨
    (c3 = 1 ∧ n ≤ 4 ∧ 22 - (4 + 2 * n + 6 * c3) = 12 - 2 * n) ∨
    (c3 = 0 ∧ n ≤ 4 ∧ 22 - (4 + 2 * n + 6 * c3) = 18 - 2 * n) := by
  rcases hc3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem typeA_all_six_double_typeB_ge_12 (n c3 n_sub c3_sub : ℕ) (iota3_sub : ℤ)
    (hn_sub : n_sub ≤ 6) (hn : n ≤ n_sub) (hc3_le : c3 ≤ c3_sub)
    (hc3 : (c3_sub = 0 ∧ iota3_sub = 0) ∨ (c3_sub = 1 ∧ (iota3_sub = 1 ∨ iota3_sub = -1)) ∨ (c3_sub = 2 ∧ iota3_sub = 0))
    (hidx : (4 : ℤ) - (n_sub : ℤ) + iota3_sub = 1) :
    12 ≤ (22 - (4 + 2 * n + 6 * c3)) + 4 * (6 - n) := by
  have h := typeA_valid_slack n c3 n_sub c3_sub iota3_sub hn_sub hn hc3_le hc3 hidx
  rcases h with ⟨rfl, hn3, _⟩ | ⟨rfl, hn4, _⟩ | ⟨rfl, hn4, _⟩ <;> omega

theorem typeA_all_six_single_typeB_ge_6 (n c3 n_sub c3_sub : ℕ) (iota3_sub : ℤ)
    (hn_sub : n_sub ≤ 6) (hn : n ≤ n_sub) (hc3_le : c3 ≤ c3_sub)
    (hc3 : (c3_sub = 0 ∧ iota3_sub = 0) ∨ (c3_sub = 1 ∧ (iota3_sub = 1 ∨ iota3_sub = -1)) ∨ (c3_sub = 2 ∧ iota3_sub = 0))
    (hidx : (4 : ℤ) - (n_sub : ℤ) + iota3_sub = 1) :
    6 ≤ (22 - (4 + 2 * n + 6 * c3)) + 2 * (6 - n) := by
  have h := typeA_valid_slack n c3 n_sub c3_sub iota3_sub hn_sub hn hc3_le hc3 hidx
  rcases h with ⟨rfl, hn3, _⟩ | ⟨rfl, hn4, _⟩ | ⟨rfl, hn4, _⟩ <;> omega

/-! ### 3. Exact `Q_5` Defect Identity and Mod-6 Amplification -/

def e5 (d : ℕ) : ℕ :=
  match d with
  | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 1 | _ => 0

lemma e5_identity (d : ℕ) (hd : d ≤ 5) :
    (Nat.choose d 3 : ℤ) =
      6 * (if d = 5 then (1 : ℤ) else 0) + ((d : ℤ) - 2) + (e5 d : ℤ) := by
  interval_cases d <;> decide

theorem q5_defect_identity
    (d : Fin 32 → ℕ) (hd_le : ∀ v, d v ≤ 5) (hsum_d : (∑ v : Fin 32, (d v : ℤ)) = 80)
    (hF n2F n3F sF : Fin 40 → ℕ) (n0 n2 n3 : ℕ)
    (h_pure : (n0 : ℤ) = ∑ v : Fin 32, if d v = 5 then (1 : ℤ) else 0)
    (h_hF : (∑ F : Fin 40, (hF F : ℤ)) = ∑ v : Fin 32, (Nat.choose (d v) 3 : ℤ))
    (h_n2 : (∑ F : Fin 40, (n2F F : ℤ)) = 3 * (n2 : ℤ))
    (h_n3 : (∑ F : Fin 40, (n3F F : ℤ)) = (n3 : ℤ))
    (h_slack : ∀ F : Fin 40, (hF F : ℤ) + 2 * (n2F F : ℤ) + 6 * (n3F F : ℤ) + (sF F : ℤ) = 22) :
    (∑ F : Fin 40, (sF F : ℤ)) + (∑ v : Fin 32, (e5 (d v) : ℤ)) =
      6 * (144 - ((n0 : ℤ) + (n2 : ℤ) + (n3 : ℤ))) := by
  have hsum_F : (∑ F : Fin 40, (hF F : ℤ)) + 2 * (∑ F : Fin 40, (n2F F : ℤ)) +
      6 * (∑ F : Fin 40, (n3F F : ℤ)) + (∑ F : Fin 40, (sF F : ℤ)) = 880 := by
    have h1 : ∑ F : Fin 40, ((hF F : ℤ) + 2 * (n2F F : ℤ) + 6 * (n3F F : ℤ) + (sF F : ℤ)) =
        ∑ _F : Fin 40, (22 : ℤ) := Finset.sum_congr rfl (fun F _ => h_slack F)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
               Fintype.card_fin, nsmul_eq_mul] at h1
    norm_num at h1
    linarith
  have hsum_v : (∑ v : Fin 32, (Nat.choose (d v) 3 : ℤ)) =
      6 * (n0 : ℤ) + 16 + (∑ v : Fin 32, (e5 (d v) : ℤ)) := by
    have h1 : ∑ v : Fin 32, (Nat.choose (d v) 3 : ℤ) =
        ∑ v : Fin 32, (6 * (if d v = 5 then (1 : ℤ) else 0) + ((d v : ℤ) - 2) + (e5 (d v) : ℤ)) :=
      Finset.sum_congr rfl (fun v _ => e5_identity (d v) (hd_le v))
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
               Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← h_pure, hsum_d]
    ring
  linarith

theorem defect_ge_31_imp_mu5_le_271 (L5 n4 n5 defect : ℤ)
    (hid : defect = 6 * (144 - L5)) (hdef : 31 ≤ defect)
    (hn4 : n4 ≤ 90) (hn5 : n5 ≤ 44) (hodd : (L5 + n4 + n5) % 2 = 1) :
    36 ≤ defect ∧ L5 ≤ 138 ∧ L5 + n4 + n5 ≤ 271 := by
  omega

/-- Pointwise vertex-excess inequality used in Case `k = 2 (0+3)`:
    `2 * (e_5(3 + a + b) + e_5(2 - a - b)) ≥ 3 * (a + b)` for all `a, b ∈ {0, 1}`. -/
theorem case_k2_03_vertex_excess_pair (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    3 * (a + b) ≤ 2 * (e5 (3 + a + b) + e5 (2 - a - b)) := by
  interval_cases a <;> interval_cases b <;> decide

/-! ### 4. Analytic `Q_4` Universal-Charge Dichotomy (`W2_univ = 12 ∨ ≥ 15`) -/

def harper3 (k : ℕ) : ℕ :=
  match k with
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | 6 => 4 | 7 => 3 | _ => 0

def pop3 (h : Fin 8 → Bool) : ℕ :=
  (if h 0 then 1 else 0) + (if h 1 then 1 else 0) + (if h 2 then 1 else 0) + (if h 3 then 1 else 0) +
  (if h 4 then 1 else 0) + (if h 5 then 1 else 0) + (if h 6 then 1 else 0) + (if h 7 then 1 else 0)

def cut3 (h : Fin 8 → Bool) : ℕ :=
  (if h 0 != h 1 then 1 else 0) + (if h 2 != h 3 then 1 else 0) +
  (if h 4 != h 5 then 1 else 0) + (if h 6 != h 7 then 1 else 0) +
  (if h 0 != h 2 then 1 else 0) + (if h 1 != h 3 then 1 else 0) +
  (if h 4 != h 6 then 1 else 0) + (if h 5 != h 7 then 1 else 0) +
  (if h 0 != h 4 then 1 else 0) + (if h 1 != h 5 then 1 else 0) +
  (if h 2 != h 6 then 1 else 0) + (if h 3 != h 7 then 1 else 0)

private def pop3Bits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
  (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0)

private def cut3Bits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  (if b0 != b1 then 1 else 0) + (if b2 != b3 then 1 else 0) +
  (if b4 != b5 then 1 else 0) + (if b6 != b7 then 1 else 0) +
  (if b0 != b2 then 1 else 0) + (if b1 != b3 then 1 else 0) +
  (if b4 != b6 then 1 else 0) + (if b5 != b7 then 1 else 0) +
  (if b0 != b4 then 1 else 0) + (if b1 != b5 then 1 else 0) +
  (if b2 != b6 then 1 else 0) + (if b3 != b7 then 1 else 0)

private lemma harper3_bits_ok :
    allB8 (fun b0 b1 b2 b3 b4 b5 b6 b7 =>
      Nat.ble (harper3 (pop3Bits b0 b1 b2 b3 b4 b5 b6 b7))
              (cut3Bits b0 b1 b2 b3 b4 b5 b6 b7)) = true := by
  decide

theorem harper3_fn (h : Fin 8 → Bool) : harper3 (pop3 h) ≤ cut3 h := by
  have hok := allB8_ok harper3_bits_ok (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)
  rw [Nat.ble_eq] at hok
  exact hok

def cutQ4 (g : Fin 16 → Bool) : ℕ :=
  (if g 0 != g 1 then 1 else 0) + (if g 2 != g 3 then 1 else 0) +
  (if g 4 != g 5 then 1 else 0) + (if g 6 != g 7 then 1 else 0) +
  (if g 0 != g 2 then 1 else 0) + (if g 1 != g 3 then 1 else 0) +
  (if g 4 != g 6 then 1 else 0) + (if g 5 != g 7 then 1 else 0) +
  (if g 0 != g 4 then 1 else 0) + (if g 1 != g 5 then 1 else 0) +
  (if g 2 != g 6 then 1 else 0) + (if g 3 != g 7 then 1 else 0) +
  (if g 8 != g 9 then 1 else 0) + (if g 10 != g 11 then 1 else 0) +
  (if g 12 != g 13 then 1 else 0) + (if g 14 != g 15 then 1 else 0) +
  (if g 8 != g 10 then 1 else 0) + (if g 9 != g 11 then 1 else 0) +
  (if g 12 != g 14 then 1 else 0) + (if g 13 != g 15 then 1 else 0) +
  (if g 8 != g 12 then 1 else 0) + (if g 9 != g 13 then 1 else 0) +
  (if g 10 != g 14 then 1 else 0) + (if g 11 != g 15 then 1 else 0) +
  (if g 0 != g 8 then 1 else 0) + (if g 1 != g 9 then 1 else 0) +
  (if g 2 != g 10 then 1 else 0) + (if g 3 != g 11 then 1 else 0) +
  (if g 4 != g 12 then 1 else 0) + (if g 5 != g 13 then 1 else 0) +
  (if g 6 != g 14 then 1 else 0) + (if g 7 != g 15 then 1 else 0)

def popQ4 (g : Fin 16 → Bool) : ℕ :=
  (if g 0 then 1 else 0) + (if g 1 then 1 else 0) + (if g 2 then 1 else 0) + (if g 3 then 1 else 0) +
  (if g 4 then 1 else 0) + (if g 5 then 1 else 0) + (if g 6 then 1 else 0) + (if g 7 then 1 else 0) +
  (if g 8 then 1 else 0) + (if g 9 then 1 else 0) + (if g 10 then 1 else 0) + (if g 11 then 1 else 0) +
  (if g 12 then 1 else 0) + (if g 13 then 1 else 0) + (if g 14 then 1 else 0) + (if g 15 then 1 else 0)

lemma popQ4_eq_card (g : Fin 16 → Bool) :
    popQ4 g = (Finset.univ.filter (fun v : Fin 16 => g v = true)).card := by
  rw [Finset.card_filter]
  unfold popQ4
  have h : (∑ v : Fin 16, if g v = true then 1 else 0) =
      (if g 0 then 1 else 0) + ((if g 1 then 1 else 0) + ((if g 2 then 1 else 0) +
      ((if g 3 then 1 else 0) + ((if g 4 then 1 else 0) + ((if g 5 then 1 else 0) +
      ((if g 6 then 1 else 0) + ((if g 7 then 1 else 0) + ((if g 8 then 1 else 0) +
      ((if g 9 then 1 else 0) + ((if g 10 then 1 else 0) + ((if g 11 then 1 else 0) +
      ((if g 12 then 1 else 0) + ((if g 13 then 1 else 0) + ((if g 14 then 1 else 0) +
      ((if g 15 then 1 else 0) + 0))))))))))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl
  rw [h]; ring

/-- Doubled universal charge on one square `(g0, g1, g2, g3)` of `Q_4`
    (`const ↦ 0, wt1 ↦ 2, edge2 ↦ 1, diag2 ↦ 6`). -/
def sqUniv2 (g0 g1 g2 g3 : Bool) : ℕ :=
  let cnt := (if g0 then 1 else 0) + (if g1 then 1 else 0) +
             (if g2 then 1 else 0) + (if g3 then 1 else 0)
  if cnt == 0 || cnt == 4 then 0
  else if cnt == 1 || cnt == 3 then 2
  else if g0 == g3 then 6
  else 1

def sqWt1 (g0 g1 g2 g3 : Bool) : ℕ :=
  let cnt := (if g0 then 1 else 0) + (if g1 then 1 else 0) +
             (if g2 then 1 else 0) + (if g3 then 1 else 0)
  if cnt == 1 || cnt == 3 then 1 else 0

def sqDiag2 (g0 g1 g2 g3 : Bool) : ℕ :=
  let cnt := (if g0 then 1 else 0) + (if g1 then 1 else 0) +
             (if g2 then 1 else 0) + (if g3 then 1 else 0)
  if cnt == 2 && (g0 == g3) then 1 else 0

def sqCut (g0 g1 g2 g3 : Bool) : ℕ :=
  (if g0 != g1 then 1 else 0) + (if g0 != g2 then 1 else 0) +
  (if g1 != g3 then 1 else 0) + (if g2 != g3 then 1 else 0)

lemma sqUniv2_eq (g0 g1 g2 g3 : Bool) :
    2 * sqUniv2 g0 g1 g2 g3 = sqCut g0 g1 g2 g3 + 2 * sqWt1 g0 g1 g2 g3 + 8 * sqDiag2 g0 g1 g2 g3 := by
  cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> decide

def sqEven2 (g0 g1 g2 g3 : Bool) : ℕ :=
  ((if g0 then 1 else 0) + (if g1 then 1 else 0) +
   (if g2 then 1 else 0) + (if g3 then 1 else 0)) / 2

def sqPop (g0 g1 g2 g3 : Bool) : ℕ :=
  (if g0 then 1 else 0) + (if g1 then 1 else 0) +
  (if g2 then 1 else 0) + (if g3 then 1 else 0)

lemma sqWt1_add_two_even2 (g0 g1 g2 g3 : Bool) :
    sqWt1 g0 g1 g2 g3 + 2 * sqEven2 g0 g1 g2 g3 = sqPop g0 g1 g2 g3 := by
  cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> decide

/-- Explicit sum over all 24 squares of `Q_4`. -/
def sumSq24 (f : Bool → Bool → Bool → Bool → ℕ) (g : Fin 16 → Bool) : ℕ :=
  f (g 0) (g 4) (g 8) (g 12) + f (g 1) (g 5) (g 9) (g 13) +
  f (g 2) (g 6) (g 10) (g 14) + f (g 3) (g 7) (g 11) (g 15) +
  f (g 0) (g 2) (g 8) (g 10) + f (g 1) (g 3) (g 9) (g 11) +
  f (g 4) (g 6) (g 12) (g 14) + f (g 5) (g 7) (g 13) (g 15) +
  f (g 0) (g 1) (g 8) (g 9) + f (g 2) (g 3) (g 10) (g 11) +
  f (g 4) (g 5) (g 12) (g 13) + f (g 6) (g 7) (g 14) (g 15) +
  f (g 0) (g 2) (g 4) (g 6) + f (g 1) (g 3) (g 5) (g 7) +
  f (g 8) (g 10) (g 12) (g 14) + f (g 9) (g 11) (g 13) (g 15) +
  f (g 0) (g 1) (g 4) (g 5) + f (g 2) (g 3) (g 6) (g 7) +
  f (g 8) (g 9) (g 12) (g 13) + f (g 10) (g 11) (g 14) (g 15) +
  f (g 0) (g 1) (g 2) (g 3) + f (g 4) (g 5) (g 6) (g 7) +
  f (g 8) (g 9) (g 10) (g 11) + f (g 12) (g 13) (g 14) (g 15)

def W2_univ (g : Fin 16 → Bool) : ℕ := sumSq24 sqUniv2 g
def wt1CountQ4 (g : Fin 16 → Bool) : ℕ := sumSq24 sqWt1 g
def diag2CountQ4 (g : Fin 16 → Bool) : ℕ := sumSq24 sqDiag2 g

lemma sum_sqCut_eq_three_cutQ4 (g : Fin 16 → Bool) :
    sumSq24 sqCut g = 3 * cutQ4 g := by
  unfold sumSq24 sqCut cutQ4
  ring

lemma sumSq24_congr {f1 f2 : Bool → Bool → Bool → Bool → ℕ}
    (h : ∀ a b c d, f1 a b c d = f2 a b c d) (g : Fin 16 → Bool) :
    sumSq24 f1 g = sumSq24 f2 g := by
  unfold sumSq24; simp only [h]

lemma sumSq24_add (f1 f2 : Bool → Bool → Bool → Bool → ℕ) (g : Fin 16 → Bool) :
    sumSq24 (fun a b c d => f1 a b c d + f2 a b c d) g = sumSq24 f1 g + sumSq24 f2 g := by
  unfold sumSq24; ring

lemma sumSq24_mul (k : ℕ) (f : Bool → Bool → Bool → Bool → ℕ) (g : Fin 16 → Bool) :
    sumSq24 (fun a b c d => k * f a b c d) g = k * sumSq24 f g := by
  unfold sumSq24; ring

/-- **Exact `Q_4` Universal-Charge Identity:**
    `2 * W2_univ(g) = 3 * cutQ4(g) + 2 * wt1CountQ4(g) + 8 * diag2CountQ4(g)`. -/
theorem W2_univ_edge_identity (g : Fin 16 → Bool) :
    2 * W2_univ g = 3 * cutQ4 g + 2 * wt1CountQ4 g + 8 * diag2CountQ4 g := by
  calc 2 * W2_univ g
      = sumSq24 (fun a b c d => 2 * sqUniv2 a b c d) g := (sumSq24_mul 2 sqUniv2 g).symm
    _ = sumSq24 (fun a b c d => sqCut a b c d + 2 * sqWt1 a b c d + 8 * sqDiag2 a b c d) g :=
          sumSq24_congr sqUniv2_eq g
    _ = sumSq24 sqCut g + 2 * sumSq24 sqWt1 g + 8 * sumSq24 sqDiag2 g := by
          simp only [sumSq24_add, sumSq24_mul]
    _ = 3 * cutQ4 g + 2 * wt1CountQ4 g + 8 * diag2CountQ4 g := by
          rw [sum_sqCut_eq_three_cutQ4]; rfl

lemma sum_sqPop_eq_six_popQ4 (g : Fin 16 → Bool) :
    sumSq24 sqPop g = 6 * popQ4 g := by
  unfold sumSq24 sqPop popQ4
  ring

/-- Every vertex of `Q_4` lies in 6 squares, so `wt1CountQ4 g` is always EVEN! -/
lemma wt1CountQ4_even (g : Fin 16 → Bool) : wt1CountQ4 g % 2 = 0 := by
  have hpop := sum_sqPop_eq_six_popQ4 g
  have hsum : wt1CountQ4 g + 2 * sumSq24 sqEven2 g = sumSq24 sqPop g := by
    calc wt1CountQ4 g + 2 * sumSq24 sqEven2 g
        = sumSq24 (fun a b c d => sqWt1 a b c d + 2 * sqEven2 a b c d) g := by
            simp only [wt1CountQ4, sumSq24_add, sumSq24_mul]
      _ = sumSq24 sqPop g := sumSq24_congr sqWt1_add_two_even2 g
  omega

private lemma q3_cube_wt1_bits_ok :
    allB8 (fun b0 b1 b2 b3 b4 b5 b6 b7 =>
      (sqDiag2 b0 b1 b2 b3 + sqDiag2 b4 b5 b6 b7 +
       sqDiag2 b0 b1 b4 b5 + sqDiag2 b2 b3 b6 b7 +
       sqDiag2 b0 b2 b4 b6 + sqDiag2 b1 b3 b5 b7 != 0) ||
      (sqWt1 b0 b1 b2 b3 + sqWt1 b4 b5 b6 b7 +
       sqWt1 b0 b1 b4 b5 + sqWt1 b2 b3 b6 b7 +
       sqWt1 b0 b2 b4 b6 + sqWt1 b1 b3 b5 b7 != 1)) = true := by
  decide

/-- On ANY `Q_3` cube (8 Boolean values `b0..b7`), if all 6 squares have `sqDiag2 = 0`,
    then the number of `wt1` squares in the cube is NEVER `1` (`∈ {0, 2, 3, 4, 6}`). -/
lemma q3_cube_wt1_ne_one (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    sqDiag2 b0 b1 b2 b3 + sqDiag2 b4 b5 b6 b7 +
    sqDiag2 b0 b1 b4 b5 + sqDiag2 b2 b3 b6 b7 +
    sqDiag2 b0 b2 b4 b6 + sqDiag2 b1 b3 b5 b7 = 0 →
    sqWt1 b0 b1 b2 b3 + sqWt1 b4 b5 b6 b7 +
    sqWt1 b0 b1 b4 b5 + sqWt1 b2 b3 b6 b7 +
    sqWt1 b0 b2 b4 b6 + sqWt1 b1 b3 b5 b7 ≠ 1 := by
  intro hd
  have hok := allB8_ok q3_cube_wt1_bits_ok b0 b1 b2 b3 b4 b5 b6 b7
  simp only [Bool.or_eq_true, bne_iff_ne] at hok
  rcases hok with hne | hw
  · exact absurd hd hne
  · exact hw

lemma sqWt1_le_one (a b c d : Bool) : sqWt1 a b c d ≤ 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma cube_eq_zero_of_disjoint
    {a0 a1 a2 a3 a4 a5 r : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1)
    (hc : a0 + a1 + a2 + a3 + a4 + a5 ≠ 1)
    (hsum : a0 + a1 + a2 + a3 + a4 + a5 + r = 2)
    (h0 : r = 0 → a0 ≠ 1) (h1 : r = 0 → a1 ≠ 1) (h2 : r = 0 → a2 ≠ 1)
    (h3 : r = 0 → a3 ≠ 1) (h4 : r = 0 → a4 ≠ 1) (h5 : r = 0 → a5 ≠ 1) :
    a0 + a1 + a2 + a3 + a4 + a5 = 0 := by
  by_cases h2' : a0 + a1 + a2 + a3 + a4 + a5 = 2
  · have hr : r = 0 := by omega
    have z0 : a0 = 0 := by have := h0 hr; omega
    have z1 : a1 = 0 := by have := h1 hr; omega
    have z2 : a2 = 0 := by have := h2 hr; omega
    have z3 : a3 = 0 := by have := h3 hr; omega
    have z4 : a4 = 0 := by have := h4 hr; omega
    have z5 : a5 = 0 := by have := h5 hr; omega
    omega
  · omega

private lemma ne_one_of_rest_zero {a b : ℕ} (hab : a + b ≠ 1) (hb : b = 0) : a ≠ 1 := by
  rw [hb, Nat.add_zero] at hab; exact hab

private lemma zero_of_add_zero_left {a b : ℕ} (h : a + b = 0) : a = 0 := by omega
private lemma zero_of_add_zero_right {a b : ℕ} (h : a + b = 0) : b = 0 := by omega

private lemma no_two_wt1_abstract
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
     w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 : ℕ)
    (hle : w0 ≤ 1 ∧ w1 ≤ 1 ∧ w2 ≤ 1 ∧ w3 ≤ 1 ∧ w4 ≤ 1 ∧ w5 ≤ 1 ∧ w6 ≤ 1 ∧ w7 ≤ 1 ∧
           w8 ≤ 1 ∧ w9 ≤ 1 ∧ w10 ≤ 1 ∧ w11 ≤ 1 ∧ w12 ≤ 1 ∧ w13 ≤ 1 ∧ w14 ≤ 1 ∧ w15 ≤ 1 ∧
           w16 ≤ 1 ∧ w17 ≤ 1 ∧ w18 ≤ 1 ∧ w19 ≤ 1 ∧ w20 ≤ 1 ∧ w21 ≤ 1 ∧ w22 ≤ 1 ∧ w23 ≤ 1)
    (hc0 : w20 + w21 + w16 + w17 + w12 + w13 ≠ 1)
    (hc1 : w22 + w23 + w18 + w19 + w14 + w15 ≠ 1)
    (hc2 : w20 + w22 + w8 + w9 + w4 + w5 ≠ 1)
    (hc3 : w21 + w23 + w10 + w11 + w6 + w7 ≠ 1)
    (hc4 : w16 + w18 + w8 + w10 + w0 + w1 ≠ 1)
    (hc5 : w17 + w19 + w9 + w11 + w2 + w3 ≠ 1)
    (hc6 : w12 + w14 + w4 + w6 + w0 + w2 ≠ 1)
    (hc7 : w13 + w15 + w5 + w7 + w1 + w3 ≠ 1)
    (hsum : w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 + w9 + w10 + w11 +
            w12 + w13 + w14 + w15 + w16 + w17 + w18 + w19 + w20 + w21 + w22 + w23 = 2) :
    False := by
  rcases hle with ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11,
                   l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23⟩
  have zc0 : w20 + w21 + w16 + w17 + w12 + w13 = 0 := by
    apply cube_eq_zero_of_disjoint l20 l21 l16 l17 l12 l13 hc0
      (r := w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 + w9 + w10 + w11 + w14 + w15 + w18 + w19 + w22 + w23)
      (by linarith)
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w20 + (w22 + w8 + w9 + w4 + w5) = w20 + w22 + w8 + w9 + w4 + w5 by ring]; exact hc2) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w21 + (w23 + w10 + w11 + w6 + w7) = w21 + w23 + w10 + w11 + w6 + w7 by ring]; exact hc3) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w16 + (w18 + w8 + w10 + w0 + w1) = w16 + w18 + w8 + w10 + w0 + w1 by ring]; exact hc4) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w17 + (w19 + w9 + w11 + w2 + w3) = w17 + w19 + w9 + w11 + w2 + w3 by ring]; exact hc5) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w12 + (w14 + w4 + w6 + w0 + w2) = w12 + w14 + w4 + w6 + w0 + w2 by ring]; exact hc6) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w13 + (w15 + w5 + w7 + w1 + w3) = w13 + w15 + w5 + w7 + w1 + w3 by ring]; exact hc7) (by simp [hr])
  have zc1 : w22 + w23 + w18 + w19 + w14 + w15 = 0 := by
    apply cube_eq_zero_of_disjoint l22 l23 l18 l19 l14 l15 hc1
      (r := w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 + w9 + w10 + w11 + w12 + w13 + w16 + w17 + w20 + w21)
      (by linarith)
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w22 + (w20 + w8 + w9 + w4 + w5) = w20 + w22 + w8 + w9 + w4 + w5 by ring]; exact hc2) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w23 + (w21 + w10 + w11 + w6 + w7) = w21 + w23 + w10 + w11 + w6 + w7 by ring]; exact hc3) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w18 + (w16 + w8 + w10 + w0 + w1) = w16 + w18 + w8 + w10 + w0 + w1 by ring]; exact hc4) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w19 + (w17 + w9 + w11 + w2 + w3) = w17 + w19 + w9 + w11 + w2 + w3 by ring]; exact hc5) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w14 + (w12 + w4 + w6 + w0 + w2) = w12 + w14 + w4 + w6 + w0 + w2 by ring]; exact hc6) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w15 + (w13 + w5 + w7 + w1 + w3) = w13 + w15 + w5 + w7 + w1 + w3 by ring]; exact hc7) (by simp [hr])
  have zc2 : w20 + w22 + w8 + w9 + w4 + w5 = 0 := by
    apply cube_eq_zero_of_disjoint l20 l22 l8 l9 l4 l5 hc2
      (r := w0 + w1 + w2 + w3 + w6 + w7 + w10 + w11 + w12 + w13 + w14 + w15 + w16 + w17 + w18 + w19 + w21 + w23)
      (by linarith)
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w20 + (w21 + w16 + w17 + w12 + w13) = w20 + w21 + w16 + w17 + w12 + w13 by ring]; exact hc0) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w22 + (w23 + w18 + w19 + w14 + w15) = w22 + w23 + w18 + w19 + w14 + w15 by ring]; exact hc1) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w8 + (w16 + w18 + w10 + w0 + w1) = w16 + w18 + w8 + w10 + w0 + w1 by ring]; exact hc4) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w9 + (w17 + w19 + w11 + w2 + w3) = w17 + w19 + w9 + w11 + w2 + w3 by ring]; exact hc5) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w4 + (w12 + w14 + w6 + w0 + w2) = w12 + w14 + w4 + w6 + w0 + w2 by ring]; exact hc6) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w5 + (w13 + w15 + w7 + w1 + w3) = w13 + w15 + w5 + w7 + w1 + w3 by ring]; exact hc7) (by simp [hr])
  have zc3 : w21 + w23 + w10 + w11 + w6 + w7 = 0 := by
    apply cube_eq_zero_of_disjoint l21 l23 l10 l11 l6 l7 hc3
      (r := w0 + w1 + w2 + w3 + w4 + w5 + w8 + w9 + w12 + w13 + w14 + w15 + w16 + w17 + w18 + w19 + w20 + w22)
      (by linarith)
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w21 + (w20 + w16 + w17 + w12 + w13) = w20 + w21 + w16 + w17 + w12 + w13 by ring]; exact hc0) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w23 + (w22 + w18 + w19 + w14 + w15) = w22 + w23 + w18 + w19 + w14 + w15 by ring]; exact hc1) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w10 + (w16 + w18 + w8 + w0 + w1) = w16 + w18 + w8 + w10 + w0 + w1 by ring]; exact hc4) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w11 + (w17 + w19 + w9 + w2 + w3) = w17 + w19 + w9 + w11 + w2 + w3 by ring]; exact hc5) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w6 + (w12 + w14 + w4 + w0 + w2) = w12 + w14 + w4 + w6 + w0 + w2 by ring]; exact hc6) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w7 + (w13 + w15 + w5 + w1 + w3) = w13 + w15 + w5 + w7 + w1 + w3 by ring]; exact hc7) (by simp [hr])
  have zc4 : w16 + w18 + w8 + w10 + w0 + w1 = 0 := by
    apply cube_eq_zero_of_disjoint l16 l18 l8 l10 l0 l1 hc4
      (r := w2 + w3 + w4 + w5 + w6 + w7 + w9 + w11 + w12 + w13 + w14 + w15 + w17 + w19 + w20 + w21 + w22 + w23)
      (by linarith)
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w16 + (w20 + w21 + w17 + w12 + w13) = w20 + w21 + w16 + w17 + w12 + w13 by ring]; exact hc0) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w18 + (w22 + w23 + w19 + w14 + w15) = w22 + w23 + w18 + w19 + w14 + w15 by ring]; exact hc1) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w8 + (w20 + w22 + w9 + w4 + w5) = w20 + w22 + w8 + w9 + w4 + w5 by ring]; exact hc2) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w10 + (w21 + w23 + w11 + w6 + w7) = w21 + w23 + w10 + w11 + w6 + w7 by ring]; exact hc3) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w0 + (w12 + w14 + w4 + w6 + w2) = w12 + w14 + w4 + w6 + w0 + w2 by ring]; exact hc6) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w1 + (w13 + w15 + w5 + w7 + w3) = w13 + w15 + w5 + w7 + w1 + w3 by ring]; exact hc7) (by simp [hr])
  have zc5 : w17 + w19 + w9 + w11 + w2 + w3 = 0 := by
    apply cube_eq_zero_of_disjoint l17 l19 l9 l11 l2 l3 hc5
      (r := w0 + w1 + w4 + w5 + w6 + w7 + w8 + w10 + w12 + w13 + w14 + w15 + w16 + w18 + w20 + w21 + w22 + w23)
      (by linarith)
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w17 + (w20 + w21 + w16 + w12 + w13) = w20 + w21 + w16 + w17 + w12 + w13 by ring]; exact hc0) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w19 + (w22 + w23 + w18 + w14 + w15) = w22 + w23 + w18 + w19 + w14 + w15 by ring]; exact hc1) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w9 + (w20 + w22 + w8 + w4 + w5) = w20 + w22 + w8 + w9 + w4 + w5 by ring]; exact hc2) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w11 + (w21 + w23 + w10 + w6 + w7) = w21 + w23 + w10 + w11 + w6 + w7 by ring]; exact hc3) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w2 + (w12 + w14 + w4 + w6 + w0) = w12 + w14 + w4 + w6 + w0 + w2 by ring]; exact hc6) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w3 + (w13 + w15 + w5 + w7 + w1) = w13 + w15 + w5 + w7 + w1 + w3 by ring]; exact hc7) (by simp [hr])
  have zc6 : w12 + w14 + w4 + w6 + w0 + w2 = 0 := by
    apply cube_eq_zero_of_disjoint l12 l14 l4 l6 l0 l2 hc6
      (r := w1 + w3 + w5 + w7 + w8 + w9 + w10 + w11 + w13 + w15 + w16 + w17 + w18 + w19 + w20 + w21 + w22 + w23)
      (by linarith)
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w12 + (w20 + w21 + w16 + w17 + w13) = w20 + w21 + w16 + w17 + w12 + w13 by ring]; exact hc0) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w14 + (w22 + w23 + w18 + w19 + w15) = w22 + w23 + w18 + w19 + w14 + w15 by ring]; exact hc1) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w4 + (w20 + w22 + w8 + w9 + w5) = w20 + w22 + w8 + w9 + w4 + w5 by ring]; exact hc2) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w6 + (w21 + w23 + w10 + w11 + w7) = w21 + w23 + w10 + w11 + w6 + w7 by ring]; exact hc3) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w0 + (w16 + w18 + w8 + w10 + w1) = w16 + w18 + w8 + w10 + w0 + w1 by ring]; exact hc4) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w2 + (w17 + w19 + w9 + w11 + w3) = w17 + w19 + w9 + w11 + w2 + w3 by ring]; exact hc5) (by simp [hr])
  have zc7 : w13 + w15 + w5 + w7 + w1 + w3 = 0 := by
    apply cube_eq_zero_of_disjoint l13 l15 l5 l7 l1 l3 hc7
      (r := w0 + w2 + w4 + w6 + w8 + w9 + w10 + w11 + w12 + w14 + w16 + w17 + w18 + w19 + w20 + w21 + w22 + w23)
      (by linarith)
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w13 + (w20 + w21 + w16 + w17 + w12) = w20 + w21 + w16 + w17 + w12 + w13 by ring]; exact hc0) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w15 + (w22 + w23 + w18 + w19 + w14) = w22 + w23 + w18 + w19 + w14 + w15 by ring]; exact hc1) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w5 + (w20 + w22 + w8 + w9 + w4) = w20 + w22 + w8 + w9 + w4 + w5 by ring]; exact hc2) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w7 + (w21 + w23 + w10 + w11 + w6) = w21 + w23 + w10 + w11 + w6 + w7 by ring]; exact hc3) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w1 + (w16 + w18 + w8 + w10 + w0) = w16 + w18 + w8 + w10 + w0 + w1 by ring]; exact hc4) (by simp [hr])
    · intro hr; simp only [Nat.add_eq_zero_iff] at hr; exact ne_one_of_rest_zero (by rw [show w3 + (w17 + w19 + w9 + w11 + w2) = w17 + w19 + w9 + w11 + w2 + w3 by ring]; exact hc5) (by simp [hr])
  linarith

/-- **No-Isolated-`wt1` Theorem on `Q_4`:** If `diag2CountQ4 g = 0` and `wt1CountQ4 g > 0`,
    then `wt1CountQ4 g ≥ 4`! (Since `wt1CountQ4 g` is even, it suffices to rule out `= 2`:
    on the 8 `Q_3` cubes of `Q_4`, no cube can have `1` `wt1` square, yet any two distinct
    cubes share at most `1` square, contradicting `∑_{i=0}^7 c_i = 4`.) -/
theorem wt1CountQ4_ge_four (g : Fin 16 → Bool) (hd : diag2CountQ4 g = 0) (hw : 0 < wt1CountQ4 g) :
    4 ≤ wt1CountQ4 g := by
  have hev := wt1CountQ4_even g
  by_contra hlt
  have hw2 : wt1CountQ4 g = 2 := by omega
  unfold diag2CountQ4 sumSq24 at hd
  simp only [Nat.add_eq_zero_iff] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩, hd7⟩,
    hd8⟩, hd9⟩, hd10⟩, hd11⟩, hd12⟩, hd13⟩, hd14⟩, hd15⟩, hd16⟩, hd17⟩, hd18⟩, hd19⟩,
    hd20⟩, hd21⟩, hd22⟩, hd23⟩
  have hc0 := q3_cube_wt1_ne_one (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7)
    (by simp only [hd20, hd21, hd16, hd17, hd12, hd13])
  have hc1 := q3_cube_wt1_ne_one (g 8) (g 9) (g 10) (g 11) (g 12) (g 13) (g 14) (g 15)
    (by simp only [hd22, hd23, hd18, hd19, hd14, hd15])
  have hc2 := q3_cube_wt1_ne_one (g 0) (g 1) (g 2) (g 3) (g 8) (g 9) (g 10) (g 11)
    (by simp only [hd20, hd22, hd8, hd9, hd4, hd5])
  have hc3 := q3_cube_wt1_ne_one (g 4) (g 5) (g 6) (g 7) (g 12) (g 13) (g 14) (g 15)
    (by simp only [hd21, hd23, hd10, hd11, hd6, hd7])
  have hc4 := q3_cube_wt1_ne_one (g 0) (g 1) (g 4) (g 5) (g 8) (g 9) (g 12) (g 13)
    (by simp only [hd16, hd18, hd8, hd10, hd0, hd1])
  have hc5 := q3_cube_wt1_ne_one (g 2) (g 3) (g 6) (g 7) (g 10) (g 11) (g 14) (g 15)
    (by simp only [hd17, hd19, hd9, hd11, hd2, hd3])
  have hc6 := q3_cube_wt1_ne_one (g 0) (g 2) (g 4) (g 6) (g 8) (g 10) (g 12) (g 14)
    (by simp only [hd12, hd14, hd4, hd6, hd0, hd2])
  have hc7 := q3_cube_wt1_ne_one (g 1) (g 3) (g 5) (g 7) (g 9) (g 11) (g 13) (g 15)
    (by simp only [hd13, hd15, hd5, hd7, hd1, hd3])
  unfold wt1CountQ4 sumSq24 at hw2
  exact no_two_wt1_abstract
    (sqWt1 (g 0) (g 4) (g 8) (g 12)) (sqWt1 (g 1) (g 5) (g 9) (g 13))
    (sqWt1 (g 2) (g 6) (g 10) (g 14)) (sqWt1 (g 3) (g 7) (g 11) (g 15))
    (sqWt1 (g 0) (g 2) (g 8) (g 10)) (sqWt1 (g 1) (g 3) (g 9) (g 11))
    (sqWt1 (g 4) (g 6) (g 12) (g 14)) (sqWt1 (g 5) (g 7) (g 13) (g 15))
    (sqWt1 (g 0) (g 1) (g 8) (g 9)) (sqWt1 (g 2) (g 3) (g 10) (g 11))
    (sqWt1 (g 4) (g 5) (g 12) (g 13)) (sqWt1 (g 6) (g 7) (g 14) (g 15))
    (sqWt1 (g 0) (g 2) (g 4) (g 6)) (sqWt1 (g 1) (g 3) (g 5) (g 7))
    (sqWt1 (g 8) (g 10) (g 12) (g 14)) (sqWt1 (g 9) (g 11) (g 13) (g 15))
    (sqWt1 (g 0) (g 1) (g 4) (g 5)) (sqWt1 (g 2) (g 3) (g 6) (g 7))
    (sqWt1 (g 8) (g 9) (g 12) (g 13)) (sqWt1 (g 10) (g 11) (g 14) (g 15))
    (sqWt1 (g 0) (g 1) (g 2) (g 3)) (sqWt1 (g 4) (g 5) (g 6) (g 7))
    (sqWt1 (g 8) (g 9) (g 10) (g 11)) (sqWt1 (g 12) (g 13) (g 14) (g 15))
    ⟨sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _,
     sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _,
     sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _,
     sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _,
     sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _,
     sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _, sqWt1_le_one _ _ _ _⟩
    hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hw2

lemma diff_pop3_le_cross (h0 h1 : Fin 8 → Bool) :
    ((pop3 h0 : ℤ) - (pop3 h1 : ℤ)) ≤
      (if h0 0 != h1 0 then 1 else 0) + (if h0 1 != h1 1 then 1 else 0) +
      (if h0 2 != h1 2 then 1 else 0) + (if h0 3 != h1 3 then 1 else 0) +
      (if h0 4 != h1 4 then 1 else 0) + (if h0 5 != h1 5 then 1 else 0) +
      (if h0 6 != h1 6 then 1 else 0) + (if h0 7 != h1 7 then 1 else 0) ∧
    ((pop3 h1 : ℤ) - (pop3 h0 : ℤ)) ≤
      (if h0 0 != h1 0 then 1 else 0) + (if h0 1 != h1 1 then 1 else 0) +
      (if h0 2 != h1 2 then 1 else 0) + (if h0 3 != h1 3 then 1 else 0) +
      (if h0 4 != h1 4 then 1 else 0) + (if h0 5 != h1 5 then 1 else 0) +
      (if h0 6 != h1 6 then 1 else 0) + (if h0 7 != h1 7 then 1 else 0) := by
  have hpt : ∀ a b : Bool,
      ((if a then (1 : ℤ) else 0) - (if b then (1 : ℤ) else 0) ≤ if a != b then 1 else 0) ∧
      ((if b then (1 : ℤ) else 0) - (if a then (1 : ℤ) else 0) ≤ if a != b then 1 else 0) := by
    decide
  unfold pop3; push_cast
  have h0' := hpt (h0 0) (h1 0); have h1' := hpt (h0 1) (h1 1)
  have h2' := hpt (h0 2) (h1 2); have h3' := hpt (h0 3) (h1 3)
  have h4' := hpt (h0 4) (h1 4); have h5' := hpt (h0 5) (h1 5)
  have h6' := hpt (h0 6) (h1 6); have h7' := hpt (h0 7) (h1 7)
  constructor <;> linarith

private lemma ite_bool_le_one (b : Bool) : (if b then 1 else 0) ≤ 1 := by
  cases b <;> decide

private lemma pop3_le_eight (h : Fin 8 → Bool) : pop3 h ≤ 8 := by
  unfold pop3
  have := ite_bool_le_one (h 0); have := ite_bool_le_one (h 1)
  have := ite_bool_le_one (h 2); have := ite_bool_le_one (h 3)
  have := ite_bool_le_one (h 4); have := ite_bool_le_one (h 5)
  have := ite_bool_le_one (h 6); have := ite_bool_le_one (h 7)
  omega

private lemma harper3_pair_ge8 :
    ∀ a b : Fin 9, 3 ≤ a.val + b.val → a.val + b.val ≤ 13 →
      8 ≤ (harper3 a.val : ℤ) + (harper3 b.val : ℤ) +
          max ((a.val : ℤ) - (b.val : ℤ)) ((b.val : ℤ) - (a.val : ℤ)) := by
  decide

theorem cutQ4_ge_eight_of_mid_weight (g : Fin 16 → Bool)
    (hlo : 3 ≤ popQ4 g) (hhi : popQ4 g ≤ 13) :
    8 ≤ cutQ4 g := by
  let g0 : Fin 8 → Bool := fun i => match i with
    | 0 => g 0 | 1 => g 1 | 2 => g 2 | 3 => g 3 | 4 => g 4 | 5 => g 5 | 6 => g 6 | 7 => g 7
  let g1 : Fin 8 → Bool := fun i => match i with
    | 0 => g 8 | 1 => g 9 | 2 => g 10 | 3 => g 11 | 4 => g 12 | 5 => g 13 | 6 => g 14 | 7 => g 15
  have hpop : popQ4 g = pop3 g0 + pop3 g1 := by
    unfold popQ4 pop3 g0 g1; ring
  have h0 := harper3_fn g0
  have h1 := harper3_fn g1
  have hcross := diff_pop3_le_cross g0 g1
  have ha_le : pop3 g0 ≤ 8 := pop3_le_eight g0
  have hb_le : pop3 g1 ≤ 8 := pop3_le_eight g1
  set a := pop3 g0
  set b := pop3 g1
  have hharper_pair : 8 ≤ (harper3 a : ℤ) + (harper3 b : ℤ) +
      max ((a : ℤ) - (b : ℤ)) ((b : ℤ) - (a : ℤ)) :=
    harper3_pair_ge8 ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hcut_eq : (cutQ4 g : ℤ) = (cut3 g0 : ℤ) + (cut3 g1 : ℤ) +
      ((if g0 0 != g1 0 then 1 else 0) + (if g0 1 != g1 1 then 1 else 0) +
       (if g0 2 != g1 2 then 1 else 0) + (if g0 3 != g1 3 then 1 else 0) +
       (if g0 4 != g1 4 then 1 else 0) + (if g0 5 != g1 5 then 1 else 0) +
       (if g0 6 != g1 6 then 1 else 0) + (if g0 7 != g1 7 then 1 else 0)) := by
    unfold cutQ4 cut3 g0 g1; push_cast; ring
  omega

lemma sqUniv2_not (a b c d : Bool) : sqUniv2 (!a) (!b) (!c) (!d) = sqUniv2 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma W2_univ_not (g : Fin 16 → Bool) : W2_univ (fun x => !g x) = W2_univ g := by
  unfold W2_univ sumSq24
  simp only [sqUniv2_not]

lemma W2_univ_weight_one (g : Fin 16 → Bool) (hw : popQ4 g = 1 ∨ popQ4 g = 15) :
    W2_univ g = 12 := by
  have hcard_eq := popQ4_eq_card g
  have hcomp : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card +
      (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 16 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 16)))
      (p := fun v => g v = true)
    have h2 : Finset.univ.filter (fun v : Fin 16 => ¬ g v = true) =
        Finset.univ.filter (fun v : Fin 16 => g v = false) := by
      ext v; cases g v <;> simp
    rw [h2] at h1; simpa using h1
  have hall : ∀ u : Fin 16, W2_univ (fun x => x == u) = 12 := by decide
  rcases hw with h1 | h15
  · have hc1 : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
    have hfun : g = fun x => x == u := by
      ext x
      have hx : x ∈ Finset.univ.filter (fun v : Fin 16 => g v = true) ↔ x = u := by
        rw [hu, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases hxu : x = u
      · rw [hx.mpr hxu]; simp [hxu]
      · cases hgx : g x
        · simp [hxu]
        · exact absurd (hx.mp hgx) hxu
    rw [hfun]; exact hall u
  · have hc1 : (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
    have hfun : (fun x => !g x) = fun x => x == u := by
      ext x
      have hx : x ∈ Finset.univ.filter (fun v : Fin 16 => g v = false) ↔ x = u := by
        rw [hu, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases hxu : x = u
      · rw [hx.mpr hxu]; simp [hxu]
      · cases hgx : g x
        · exact absurd (hx.mp hgx) hxu
        · simp [hxu]
    rw [← W2_univ_not g, hfun]; exact hall u

lemma W2_univ_weight_two (g : Fin 16 → Bool) (hw : popQ4 g = 2 ∨ popQ4 g = 14) :
    15 ≤ W2_univ g := by
  have hcard_eq := popQ4_eq_card g
  have hcomp : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card +
      (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 16 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 16)))
      (p := fun v => g v = true)
    have h2 : Finset.univ.filter (fun v : Fin 16 => ¬ g v = true) =
        Finset.univ.filter (fun v : Fin 16 => g v = false) := by
      ext v; cases g v <;> simp
    rw [h2] at h1; simpa using h1
  have hall_bool : (List.finRange 16).all (fun a =>
      (List.finRange 16).all (fun b =>
        Nat.ble b.val a.val || Nat.ble 15 (W2_univ (fun x => x == a || x == b)))) = true := by
    decide
  have hall : ∀ a b : Fin 16, a.val < b.val → 15 ≤ W2_univ (fun x => x == a || x == b) := by
    intro a b hlt
    have ha := List.all_eq_true.mp hall_bool a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    simp only [Bool.or_eq_true, Nat.ble_eq] at hb
    rcases hb with hge | h15
    · omega
    · exact h15
  have hall_ne : ∀ a b : Fin 16, a ≠ b → 15 ≤ W2_univ (fun x => x == a || x == b) := by
    intro a b hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hall a b hlt
    · have heq : (fun x : Fin 16 => x == a || x == b) = (fun x => x == b || x == a) := by
        ext x; exact Bool.or_comm _ _
      rw [heq]; exact hall b a hgt
  rcases hw with h2 | h14
  · have hc2 : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card = 2 := by omega
    obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hc2
    have hfun : g = fun x => x == u || x == v := by
      ext x
      have hx : x ∈ Finset.univ.filter (fun w : Fin 16 => g w = true) ↔ x = u ∨ x = v := by
        rw [hset]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases hxv : x = u ∨ x = v
      · rw [hx.mpr hxv]; rcases hxv with rfl | rfl <;> simp
      · cases hgx : g x
        · push Not at hxv; simp [hxv.1, hxv.2]
        · exact absurd (hx.mp hgx) hxv
    rw [hfun]; exact hall_ne u v huv
  · have hc2 : (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 2 := by omega
    obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hc2
    have hfun : (fun x => !g x) = fun x => x == u || x == v := by
      ext x
      have hx : x ∈ Finset.univ.filter (fun w : Fin 16 => g w = false) ↔ x = u ∨ x = v := by
        rw [hset]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases hxv : x = u ∨ x = v
      · rw [hx.mpr hxv]; rcases hxv with rfl | rfl <;> simp
      · cases hgx : g x
        · exact absurd (hx.mp hgx) hxv
        · push Not at hxv; simp [hxv.1, hxv.2]
    rw [← W2_univ_not g, hfun]; exact hall_ne u v huv

/--
**Main `Q_4` Universal-Charge Dichotomy Theorem (for ALL 65,534 nonconstant `g : Q_4 → Bool`):**
Every nonconstant Boolean function `g : Fin 16 → Bool` satisfies
`W2_univ g = 12 ∨ 15 ≤ W2_univ g`!
-/
theorem W2_univ_dichotomy (g : Fin 16 → Bool) (hnc0 : popQ4 g ≠ 0) (hnc16 : popQ4 g ≠ 16) :
    W2_univ g = 12 ∨ 15 ≤ W2_univ g := by
  have hle : popQ4 g ≤ 16 := by
    rw [popQ4_eq_card]
    calc (Finset.univ.filter (fun v : Fin 16 => g v = true)).card
        ≤ (Finset.univ : Finset (Fin 16)).card := Finset.card_filter_le _ _
      _ = 16 := by simp
  by_cases h1 : popQ4 g = 1 ∨ popQ4 g = 15
  · exact Or.inl (W2_univ_weight_one g h1)
  · by_cases h2 : popQ4 g = 2 ∨ popQ4 g = 14
    · exact Or.inr (W2_univ_weight_two g h2)
    · have hcut := cutQ4_ge_eight_of_mid_weight g (by omega) (by omega)
      have hid := W2_univ_edge_identity g
      by_cases hc10 : 10 ≤ cutQ4 g
      · exact Or.inr (by omega)
      · have hc8 : cutQ4 g = 8 := by omega
        by_cases hd0 : diag2CountQ4 g = 0
        · by_cases hw0 : wt1CountQ4 g = 0
          · exact Or.inl (by omega)
          · have hge4 := wt1CountQ4_ge_four g hd0 (by omega)
            exact Or.inr (by omega)
        · exact Or.inr (by omega)

/--
**Complete Unconditional Elimination of Case `k = 5` (All 5 Players Nonconstant):**
Uses ONLY `W2_univ_dichotomy` and `q3_universal_charge_and_mod4` (ZERO case splits on
half-cubes vs weight-1, ZERO extra hypotheses!).
-/
theorem case_k5_defect_ge_31
    (g : Fin 5 → Fin 16 → Bool)
    (hnc : ∀ p : Fin 5, popQ4 (g p) ≠ 0 ∧ popQ4 (g p) ≠ 16)
    (pat : Fin 40 → Fin 4096) (sF : Fin 40 → ℕ)
    (hs_ge : ∀ F : Fin 40, sMinQ3 (pat F).val ≤ sF F)
    (h_double_count : ∑ F : Fin 40, cUniv2Pat (pat F).val = ∑ p : Fin 5, W2_univ (g p))
    (d : Fin 32 → ℕ) (hd_le : ∀ v, d v ≤ 5)
    (hsum_d : (∑ v : Fin 32, (d v : ℤ)) = 80)
    (h_hF : (∑ F : Fin 40, (hFQ3 (pat F).val : ℤ)) = ∑ v : Fin 32, (Nat.choose (d v) 3 : ℤ)) :
    31 ≤ (∑ F : Fin 40, sF F) + (∑ v : Fin 32, e5 (d v)) := by
  have hall_ge12 : ∀ p : Fin 5, 12 ≤ W2_univ (g p) := by
    intro p; rcases W2_univ_dichotomy (g p) (hnc p).1 (hnc p).2 with h12 | h15 <;> omega
  have hface_le : ∀ F : Fin 40, cUniv2Pat (pat F).val ≤ 2 * sF F := by
    intro F
    have h1 := (q3_universal_charge_and_mod4 (pat F)).1
    have h2 := hs_ge F
    omega
  have hsum_le : ∑ p : Fin 5, W2_univ (g p) ≤ 2 * ∑ F : Fin 40, sF F := by
    rw [← h_double_count, Finset.mul_sum]
    exact Finset.sum_le_sum (fun F _ => hface_le F)
  by_cases hall12 : ∀ p : Fin 5, W2_univ (g p) = 12
  · have hsum60 : ∑ p : Fin 5, W2_univ (g p) = 60 := by
      simp [hall12]
    by_contra hlt
    have hs30 : ∑ F : Fin 40, sF F = 30 := by omega
    have he0 : ∑ v : Fin 32, e5 (d v) = 0 := by omega
    -- Every single one of the 40 faces achieves exact equality cUniv2Pat (pat F) = 2 * sF F = 2 * sMinQ3 (pat F)!
    have htight : ∀ F : Fin 40, 2 * sMinQ3 (pat F).val = cUniv2Pat (pat F).val ∧ sMinQ3 (pat F).val = sF F := by
      intro F
      have hsum_eq : ∑ F' : Fin 40, (2 * sF F' - cUniv2Pat (pat F').val) = 0 := by
        have h1 : (∑ F' : Fin 40, (2 * sF F' - cUniv2Pat (pat F').val)) +
                  (∑ F' : Fin 40, cUniv2Pat (pat F').val) = ∑ F' : Fin 40, 2 * sF F' := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro F' _; have := hface_le F'; omega
        rw [h_double_count, hsum60, ← Finset.mul_sum, hs30] at h1
        omega
      have hzero : 2 * sF F - cUniv2Pat (pat F).val = 0 := by
        have hle := Finset.single_le_sum (f := fun F' : Fin 40 => 2 * sF F' - cUniv2Pat (pat F').val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ F)
        omega
      have h1 := (q3_universal_charge_and_mod4 (pat F)).1
      have h2 := hs_ge F
      omega
    -- By the tight mod-4 law on every face F, hFQ3 (pat F) ≡ sF F (mod 4)!
    have hmod_face : ∀ F : Fin 40, (hFQ3 (pat F).val : ℤ) % 4 = (sF F : ℤ) % 4 := by
      intro F
      have ht := htight F
      have hm := (q3_universal_charge_and_mod4 (pat F)).2 ht.1
      rw [ht.2] at hm
      exact_mod_cast hm
    have hsum_mod : (∑ F : Fin 40, (hFQ3 (pat F).val : ℤ)) % 4 = (∑ F : Fin 40, (sF F : ℤ)) % 4 := by
      have hdiff : 4 ∣ ((∑ F : Fin 40, (hFQ3 (pat F).val : ℤ)) - (∑ F : Fin 40, (sF F : ℤ))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro F _
        have hm := hmod_face F
        omega
      obtain ⟨q, hq⟩ := hdiff
      omega
    -- On the other hand, e5(d v) = 0 for all v forces d v ≠ 5 and ∑_F hF = ∑_v (d v - 2) = 16!
    have hv0 : ∀ v : Fin 32, e5 (d v) = 0 := by
      intro v
      have hle := Finset.single_le_sum (f := fun u : Fin 32 => e5 (d u))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    have hno5 : ∀ v : Fin 32, d v ≠ 5 := by
      intro v hv; have := hv0 v; rw [hv] at this; simp [e5] at this
    have hsum16 : (∑ F : Fin 40, (hFQ3 (pat F).val : ℤ)) = 16 := by
      rw [h_hF]
      have hrew : ∀ v : Fin 32, (Nat.choose (d v) 3 : ℤ) = (d v : ℤ) - 2 := by
        intro v
        have hid := e5_identity (d v) (hd_le v)
        simp [hno5 v, hv0 v] at hid
        exact hid
      rw [Finset.sum_congr rfl (fun v _ => hrew v), Finset.sum_sub_distrib, hsum_d]
      simp [Finset.sum_const]
    have hs30_int : (∑ F : Fin 40, (sF F : ℤ)) = 30 := by exact_mod_cast hs30
    rw [hsum16, hs30_int] at hsum_mod
    norm_num at hsum_mod
  · push Not at hall12
    rcases hall12 with ⟨p0, hp0⟩
    have hge15 : 15 ≤ W2_univ (g p0) := by
      rcases W2_univ_dichotomy (g p0) (hnc p0).1 (hnc p0).2 with h12 | h15
      · exact absurd h12 hp0
      · exact h15
    have hsum63 : 63 ≤ ∑ p : Fin 5, W2_univ (g p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
      have herase : 48 ≤ ∑ p ∈ Finset.univ.erase p0, W2_univ (g p) := by
        calc 48 = ∑ _p ∈ Finset.univ.erase p0, 12 := by
                simp [Finset.card_erase_of_mem]
          _ ≤ ∑ p ∈ Finset.univ.erase p0, W2_univ (g p) :=
                Finset.sum_le_sum (fun p _ => hall_ge12 p)
      omega
    omega

/-! ### 5. Exact Case `k = 0` (`0+5, 1+4, 2+3`) Elimination (`defect ≥ 48`) -/

def par4 (m : ℕ) : Bool :=
  (((m / 8) + (m / 4) + (m / 2) + m) % 2) == 1

def oppIdx5 (p : Fin 5) (j : Fin 4) : Fin 5 :=
  if h : j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

def oppMask5 (p : Fin 5) (v : Fin 32) : ℕ :=
  let b (q : Fin 5) : ℕ := (v.val / 2 ^ q.val) % 2
  b (oppIdx5 p 0) * 8 + b (oppIdx5 p 1) * 4 + b (oppIdx5 p 2) * 2 + b (oppIdx5 p 3)

def constSign (lam : Fin 5 → Bool) (p : Fin 5) (m : ℕ) : Bool :=
  lam p != par4 m

def constVertexExcess (lam : Fin 5 → Bool) : ℕ :=
  (List.finRange 32).foldl (fun acc v =>
    let d := (List.finRange 5).foldl (fun ad p =>
      let b := ((v.val / 2 ^ p.val) % 2) == 1
      ad + if constSign lam p (oppMask5 p v) == b then 1 else 0) 0
    acc + e5 d) 0

theorem case_k0_vertex_excess_05_14 :
    constVertexExcess (fun _ => true) = 48 ∧
    constVertexExcess (fun p => decide (p.val < 4)) = 48 := by
  decide

/-! ### 6. Complete Analytic Elimination of Case `k = 1` (`0+4`, `1+3`, `2+2`) -/

/-- **Case `k = 1 (0+4)`:** For EVERY `g0 : Fin 16 → Bool`, every pair of opposite vertices
    `(0, m)` and `(1, m)` contributes exact vertex excess `3`, so `∑_{v ∈ Q_5} e_5(d_v) = 48 ≥ 31`! -/
theorem case_k1_04_vertex_excess (g0 : Fin 16 → Bool) :
    (∑ m : Fin 16,
      (e5 (if (g0 m != par4 m.val) == false then 1 else 0) +
       e5 (4 + if (g0 m != par4 m.val) == true then 1 else 0))) = 48 := by
  have hpt : ∀ m : Fin 16,
      e5 (if (g0 m != par4 m.val) == false then 1 else 0) +
      e5 (4 + if (g0 m != par4 m.val) == true then 1 else 0) = 3 := by
    intro m; cases g0 m <;> cases par4 m.val <;> decide
  rw [Finset.sum_congr rfl (fun m _ => hpt m)]
  simp

/-- Two-constant sharp charge on a square with equal constant signs `(v, v)`. -/
def sqTwoConstSame (v a b c d : Bool) : ℕ :=
  let cnt := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0)
  if cnt == 0 || cnt == 4 then 0
  else if cnt == 1 then (if !v then 3 else 1)
  else if cnt == 3 then (if v then 3 else 1)
  else if a == d then 6
  else 2

/-- Two-constant sharp charge on a square with opposite constant signs `(true, false)`. -/
def sqTwoConstDiff (a b c d : Bool) : ℕ :=
  let cnt := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0)
  if cnt == 0 || cnt == 4 then 0
  else if cnt == 1 || cnt == 3 then 4
  else if a == d then 6
  else 4

lemma sqTwoConstSame_ge_cut (v a b c d : Bool) : sqCut a b c d ≤ 2 * sqTwoConstSame v a b c d := by
  cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma sqTwoConstDiff_ge_three_cut (a b c d : Bool) : 3 * sqCut a b c d ≤ 2 * sqTwoConstDiff a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma sqTwoConstDiff_eq_four_cut_sub_diag (a b c d : Bool) :
    2 * sqTwoConstDiff a b c d + 4 * sqDiag2 a b c d = 4 * sqCut a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact parity of `cutQ4 g`: every vertex lies in 4 edges, so `cutQ4 g` is ALWAYS even. -/
lemma cutQ4_even (g : Fin 16 → Bool) : cutQ4 g % 2 = 0 := by
  have he : ∀ a b : Bool,
      (if a != b then 1 else 0) + 2 * (if a && b then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) := by
    intro a b; cases a <;> cases b <;> decide
  let both : ℕ :=
    (if g 0 && g 1 then 1 else 0) + (if g 2 && g 3 then 1 else 0) +
    (if g 4 && g 5 then 1 else 0) + (if g 6 && g 7 then 1 else 0) +
    (if g 0 && g 2 then 1 else 0) + (if g 1 && g 3 then 1 else 0) +
    (if g 4 && g 6 then 1 else 0) + (if g 5 && g 7 then 1 else 0) +
    (if g 0 && g 4 then 1 else 0) + (if g 1 && g 5 then 1 else 0) +
    (if g 2 && g 6 then 1 else 0) + (if g 3 && g 7 then 1 else 0) +
    (if g 8 && g 9 then 1 else 0) + (if g 10 && g 11 then 1 else 0) +
    (if g 12 && g 13 then 1 else 0) + (if g 14 && g 15 then 1 else 0) +
    (if g 8 && g 10 then 1 else 0) + (if g 9 && g 11 then 1 else 0) +
    (if g 12 && g 14 then 1 else 0) + (if g 13 && g 15 then 1 else 0) +
    (if g 8 && g 12 then 1 else 0) + (if g 9 && g 13 then 1 else 0) +
    (if g 10 && g 14 then 1 else 0) + (if g 11 && g 15 then 1 else 0) +
    (if g 0 && g 8 then 1 else 0) + (if g 1 && g 9 then 1 else 0) +
    (if g 2 && g 10 then 1 else 0) + (if g 3 && g 11 then 1 else 0) +
    (if g 4 && g 12 then 1 else 0) + (if g 5 && g 13 then 1 else 0) +
    (if g 6 && g 14 then 1 else 0) + (if g 7 && g 15 then 1 else 0)
  have hsum : cutQ4 g + 2 * both = 4 * popQ4 g := by
    unfold cutQ4 popQ4
    dsimp only [both]
    have h01 := he (g 0) (g 1); have h23 := he (g 2) (g 3); have h45 := he (g 4) (g 5); have h67 := he (g 6) (g 7)
    have h02 := he (g 0) (g 2); have h13 := he (g 1) (g 3); have h46 := he (g 4) (g 6); have h57 := he (g 5) (g 7)
    have h04 := he (g 0) (g 4); have h15 := he (g 1) (g 5); have h26 := he (g 2) (g 6); have h37 := he (g 3) (g 7)
    have h89 := he (g 8) (g 9); have h1011 := he (g 10) (g 11); have h1213 := he (g 12) (g 13); have h1415 := he (g 14) (g 15)
    have h810 := he (g 8) (g 10); have h911 := he (g 9) (g 11); have h1214 := he (g 12) (g 14); have h1315 := he (g 13) (g 15)
    have h812 := he (g 8) (g 12); have h913 := he (g 9) (g 13); have h1014 := he (g 10) (g 14); have h1115 := he (g 11) (g 15)
    have h08 := he (g 0) (g 8); have h19 := he (g 1) (g 9); have h210 := he (g 2) (g 10); have h311 := he (g 3) (g 11)
    have h412 := he (g 4) (g 12); have h513 := he (g 5) (g 13); have h614 := he (g 6) (g 14); have h715 := he (g 7) (g 15)
    linarith
  omega

private lemma bool_not_bne_not (a b : Bool) : ((!a) != (!b)) = (a != b) := by
  cases a <;> cases b <;> rfl

private lemma bool_bne_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

/-- Every nonconstant `g : Fin 16 → Bool` has at least `4` cut edges in `Q_4`. -/
lemma cutQ4_ge_four_of_nonconst (g : Fin 16 → Bool) (hnc0 : popQ4 g ≠ 0) (hnc16 : popQ4 g ≠ 16) :
    4 ≤ cutQ4 g := by
  have hle : popQ4 g ≤ 16 := by
    rw [popQ4_eq_card]
    calc (Finset.univ.filter (fun v : Fin 16 => g v = true)).card
        ≤ (Finset.univ : Finset (Fin 16)).card := Finset.card_filter_le _ _
      _ = 16 := by simp
  by_cases h1 : popQ4 g = 1 ∨ popQ4 g = 15
  · have hw12 := W2_univ_weight_one g h1
    have hid := W2_univ_edge_identity g
    have hall1 : ∀ u : Fin 16, cutQ4 (fun x => x == u) = 4 := by decide
    have hnot : cutQ4 (fun x => !g x) = cutQ4 g := by
      unfold cutQ4; simp only [bool_not_bne_not]
    have hcard_eq := popQ4_eq_card g
    have hcomp : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card +
        (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 16 := by
      have h1' := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 16)))
        (p := fun v => g v = true)
      have h2' : Finset.univ.filter (fun v : Fin 16 => ¬ g v = true) =
          Finset.univ.filter (fun v : Fin 16 => g v = false) := by
        ext v; cases g v <;> simp
      rw [h2'] at h1'; simpa using h1'
    rcases h1 with h1' | h15'
    · have hc1 : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      have hfun : g = fun x => x == u := by
        ext x
        have hx : x ∈ Finset.univ.filter (fun v : Fin 16 => g v = true) ↔ x = u := by
          rw [hu, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases hxu : x = u
        · rw [hx.mpr hxu]; simp [hxu]
        · cases hgx : g x
          · simp [hxu]
          · exact absurd (hx.mp hgx) hxu
      rw [hfun, hall1 u]
    · have hc1 : (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      have hfun : (fun x => !g x) = fun x => x == u := by
        ext x
        have hx : x ∈ Finset.univ.filter (fun v : Fin 16 => g v = false) ↔ x = u := by
          rw [hu, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases hxu : x = u
        · rw [hx.mpr hxu]; simp [hxu]
        · cases hgx : g x
          · exact absurd (hx.mp hgx) hxu
          · simp [hxu]
      rw [← hnot, hfun, hall1 u]
  · by_cases h2 : popQ4 g = 2 ∨ popQ4 g = 14
    · have hnot : cutQ4 (fun x => !g x) = cutQ4 g := by
        unfold cutQ4; simp only [bool_not_bne_not]
      have hall_b : (List.finRange 16).all (fun a =>
          (List.finRange 16).all (fun b =>
            Nat.ble b.val a.val || Nat.ble 6 (cutQ4 (fun x => x == a || x == b)))) = true := by
        decide
      have hall2 : ∀ a b : Fin 16, a ≠ b → 6 ≤ cutQ4 (fun x => x == a || x == b) := by
        intro a b hab
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · have ha := List.all_eq_true.mp hall_b a (List.mem_finRange a)
          have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
          simp only [Bool.or_eq_true, Nat.ble_eq] at hb
          rcases hb with hge | h6
          · omega
          · exact h6
        · have ha := List.all_eq_true.mp hall_b b (List.mem_finRange b)
          have hb := List.all_eq_true.mp ha a (List.mem_finRange a)
          simp only [Bool.or_eq_true, Nat.ble_eq] at hb
          have heq : (fun x : Fin 16 => x == a || x == b) = (fun x => x == b || x == a) := by
            ext x; exact Bool.or_comm _ _
          rw [heq]
          rcases hb with hge | h6
          · omega
          · exact h6
      have hcard_eq := popQ4_eq_card g
      have hcomp : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card +
          (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 16 := by
        have h1' := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 16)))
          (p := fun v => g v = true)
        have h2' : Finset.univ.filter (fun v : Fin 16 => ¬ g v = true) =
            Finset.univ.filter (fun v : Fin 16 => g v = false) := by
          ext v; cases g v <;> simp
        rw [h2'] at h1'; simpa using h1'
      rcases h2 with h2' | h14'
      · have hc2 : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card = 2 := by omega
        obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hc2
        have hfun : g = fun x => x == u || x == v := by
          ext x
          have hx : x ∈ Finset.univ.filter (fun w : Fin 16 => g w = true) ↔ x = u ∨ x = v := by
            rw [hset]; simp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          by_cases hxv : x = u ∨ x = v
          · rw [hx.mpr hxv]; rcases hxv with rfl | rfl <;> simp
          · cases hgx : g x
            · have h' := not_or.mp hxv; simp [h'.1, h'.2]
            · exact absurd (hx.mp hgx) hxv
        rw [hfun]; have := hall2 u v huv; omega
      · have hc2 : (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 2 := by omega
        obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hc2
        have hfun : (fun x => !g x) = fun x => x == u || x == v := by
          ext x
          have hx : x ∈ Finset.univ.filter (fun w : Fin 16 => g w = false) ↔ x = u ∨ x = v := by
            rw [hset]; simp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          by_cases hxv : x = u ∨ x = v
          · rw [hx.mpr hxv]; rcases hxv with rfl | rfl <;> simp
          · cases hgx : g x
            · exact absurd (hx.mp hgx) hxv
            · have h' := not_or.mp hxv; simp [h'.1, h'.2]
        rw [← hnot, hfun]; have := hall2 u v huv; omega
    · have := cutQ4_ge_eight_of_mid_weight g (by omega) (by omega); omega

/-- Two-constant sharp charge of `g0` on the 24 three-faces containing player 0 in Case `k = 1 (1+3)`
    (`lam = (+1, +1, +1, -1)`): 12 mixed `(a, 3)` squares (`sqTwoConstDiff`) and 12 pure squares (`sqTwoConstSame true`). -/
def W_k1_13 (g : Fin 16 → Bool) : ℕ :=
  -- 12 mixed squares containing bit 0 (player 4, sign -1):
  sqTwoConstDiff (g 0) (g 1) (g 8) (g 9) + sqTwoConstDiff (g 2) (g 3) (g 10) (g 11) +
  sqTwoConstDiff (g 4) (g 5) (g 12) (g 13) + sqTwoConstDiff (g 6) (g 7) (g 14) (g 15) +
  sqTwoConstDiff (g 0) (g 1) (g 4) (g 5) + sqTwoConstDiff (g 2) (g 3) (g 6) (g 7) +
  sqTwoConstDiff (g 8) (g 9) (g 12) (g 13) + sqTwoConstDiff (g 10) (g 11) (g 14) (g 15) +
  sqTwoConstDiff (g 0) (g 1) (g 2) (g 3) + sqTwoConstDiff (g 4) (g 5) (g 6) (g 7) +
  sqTwoConstDiff (g 8) (g 9) (g 10) (g 11) + sqTwoConstDiff (g 12) (g 13) (g 14) (g 15) +
  -- 12 pure squares on players {1, 2, 3} (all sign +1):
  sqTwoConstSame true (g 0) (g 4) (g 8) (g 12) + sqTwoConstSame true (g 1) (g 5) (g 9) (g 13) +
  sqTwoConstSame true (g 2) (g 6) (g 10) (g 14) + sqTwoConstSame true (g 3) (g 7) (g 11) (g 15) +
  sqTwoConstSame true (g 0) (g 2) (g 8) (g 10) + sqTwoConstSame true (g 1) (g 3) (g 9) (g 11) +
  sqTwoConstSame true (g 4) (g 6) (g 12) (g 14) + sqTwoConstSame true (g 5) (g 7) (g 13) (g 15) +
  sqTwoConstSame true (g 0) (g 2) (g 4) (g 6) + sqTwoConstSame true (g 1) (g 3) (g 5) (g 7) +
  sqTwoConstSame true (g 8) (g 10) (g 12) (g 14) + sqTwoConstSame true (g 9) (g 11) (g 13) (g 15)

/-- **Case `k = 1 (1+3)`:** Every nonconstant `g0 : Q_4 → Bool` satisfies `W_k1_13 g0 ≥ 10`.
    Combined with the `4` disjoint `{1, 2, 3}` Type-A faces (`4 * 6 = 24` by
    `typeA_all_six_single_typeB_ge_6`), total 3-face slack is `≥ 24 + 10 = 34 ≥ 31`! -/
theorem case_k1_13_defect_ge_31 (g0 : Fin 16 → Bool) (hnc0 : popQ4 g0 ≠ 0) (hnc16 : popQ4 g0 ≠ 16) :
    34 ≤ 24 + W_k1_13 g0 := by
  have hcut4 := cutQ4_ge_four_of_nonconst g0 hnc0 hnc16
  have h5cut : 5 * cutQ4 g0 ≤ 2 * W_k1_13 g0 := by
    have hmixed :
        3 * (sqCut (g0 0) (g0 1) (g0 8) (g0 9) + sqCut (g0 2) (g0 3) (g0 10) (g0 11) +
             sqCut (g0 4) (g0 5) (g0 12) (g0 13) + sqCut (g0 6) (g0 7) (g0 14) (g0 15) +
             sqCut (g0 0) (g0 1) (g0 4) (g0 5) + sqCut (g0 2) (g0 3) (g0 6) (g0 7) +
             sqCut (g0 8) (g0 9) (g0 12) (g0 13) + sqCut (g0 10) (g0 11) (g0 14) (g0 15) +
             sqCut (g0 0) (g0 1) (g0 2) (g0 3) + sqCut (g0 4) (g0 5) (g0 6) (g0 7) +
             sqCut (g0 8) (g0 9) (g0 10) (g0 11) + sqCut (g0 12) (g0 13) (g0 14) (g0 15)) +
        (sqCut (g0 0) (g0 4) (g0 8) (g0 12) + sqCut (g0 1) (g0 5) (g0 9) (g0 13) +
         sqCut (g0 2) (g0 6) (g0 10) (g0 14) + sqCut (g0 3) (g0 7) (g0 11) (g0 15) +
         sqCut (g0 0) (g0 2) (g0 8) (g0 10) + sqCut (g0 1) (g0 3) (g0 9) (g0 11) +
         sqCut (g0 4) (g0 6) (g0 12) (g0 14) + sqCut (g0 5) (g0 7) (g0 13) (g0 15) +
         sqCut (g0 0) (g0 2) (g0 4) (g0 6) + sqCut (g0 1) (g0 3) (g0 5) (g0 7) +
         sqCut (g0 8) (g0 10) (g0 12) (g0 14) + sqCut (g0 9) (g0 11) (g0 13) (g0 15))
        ≤ 2 * W_k1_13 g0 := by
      unfold W_k1_13
      have := sqTwoConstDiff_ge_three_cut (g0 0) (g0 1) (g0 8) (g0 9)
      have := sqTwoConstDiff_ge_three_cut (g0 2) (g0 3) (g0 10) (g0 11)
      have := sqTwoConstDiff_ge_three_cut (g0 4) (g0 5) (g0 12) (g0 13)
      have := sqTwoConstDiff_ge_three_cut (g0 6) (g0 7) (g0 14) (g0 15)
      have := sqTwoConstDiff_ge_three_cut (g0 0) (g0 1) (g0 4) (g0 5)
      have := sqTwoConstDiff_ge_three_cut (g0 2) (g0 3) (g0 6) (g0 7)
      have := sqTwoConstDiff_ge_three_cut (g0 8) (g0 9) (g0 12) (g0 13)
      have := sqTwoConstDiff_ge_three_cut (g0 10) (g0 11) (g0 14) (g0 15)
      have := sqTwoConstDiff_ge_three_cut (g0 0) (g0 1) (g0 2) (g0 3)
      have := sqTwoConstDiff_ge_three_cut (g0 4) (g0 5) (g0 6) (g0 7)
      have := sqTwoConstDiff_ge_three_cut (g0 8) (g0 9) (g0 10) (g0 11)
      have := sqTwoConstDiff_ge_three_cut (g0 12) (g0 13) (g0 14) (g0 15)
      have := sqTwoConstSame_ge_cut true (g0 0) (g0 4) (g0 8) (g0 12)
      have := sqTwoConstSame_ge_cut true (g0 1) (g0 5) (g0 9) (g0 13)
      have := sqTwoConstSame_ge_cut true (g0 2) (g0 6) (g0 10) (g0 14)
      have := sqTwoConstSame_ge_cut true (g0 3) (g0 7) (g0 11) (g0 15)
      have := sqTwoConstSame_ge_cut true (g0 0) (g0 2) (g0 8) (g0 10)
      have := sqTwoConstSame_ge_cut true (g0 1) (g0 3) (g0 9) (g0 11)
      have := sqTwoConstSame_ge_cut true (g0 4) (g0 6) (g0 12) (g0 14)
      have := sqTwoConstSame_ge_cut true (g0 5) (g0 7) (g0 13) (g0 15)
      have := sqTwoConstSame_ge_cut true (g0 0) (g0 2) (g0 4) (g0 6)
      have := sqTwoConstSame_ge_cut true (g0 1) (g0 3) (g0 5) (g0 7)
      have := sqTwoConstSame_ge_cut true (g0 8) (g0 10) (g0 12) (g0 14)
      have := sqTwoConstSame_ge_cut true (g0 9) (g0 11) (g0 13) (g0 15)
      linarith
    have hedg :
        3 * (sqCut (g0 0) (g0 1) (g0 8) (g0 9) + sqCut (g0 2) (g0 3) (g0 10) (g0 11) +
             sqCut (g0 4) (g0 5) (g0 12) (g0 13) + sqCut (g0 6) (g0 7) (g0 14) (g0 15) +
             sqCut (g0 0) (g0 1) (g0 4) (g0 5) + sqCut (g0 2) (g0 3) (g0 6) (g0 7) +
             sqCut (g0 8) (g0 9) (g0 12) (g0 13) + sqCut (g0 10) (g0 11) (g0 14) (g0 15) +
             sqCut (g0 0) (g0 1) (g0 2) (g0 3) + sqCut (g0 4) (g0 5) (g0 6) (g0 7) +
             sqCut (g0 8) (g0 9) (g0 10) (g0 11) + sqCut (g0 12) (g0 13) (g0 14) (g0 15)) +
        (sqCut (g0 0) (g0 4) (g0 8) (g0 12) + sqCut (g0 1) (g0 5) (g0 9) (g0 13) +
         sqCut (g0 2) (g0 6) (g0 10) (g0 14) + sqCut (g0 3) (g0 7) (g0 11) (g0 15) +
         sqCut (g0 0) (g0 2) (g0 8) (g0 10) + sqCut (g0 1) (g0 3) (g0 9) (g0 11) +
         sqCut (g0 4) (g0 6) (g0 12) (g0 14) + sqCut (g0 5) (g0 7) (g0 13) (g0 15) +
         sqCut (g0 0) (g0 2) (g0 4) (g0 6) + sqCut (g0 1) (g0 3) (g0 5) (g0 7) +
         sqCut (g0 8) (g0 10) (g0 12) (g0 14) + sqCut (g0 9) (g0 11) (g0 13) (g0 15)) =
        5 * cutQ4 g0 + 4 * ((if g0 0 != g0 1 then 1 else 0) + (if g0 2 != g0 3 then 1 else 0) +
          (if g0 4 != g0 5 then 1 else 0) + (if g0 6 != g0 7 then 1 else 0) +
          (if g0 8 != g0 9 then 1 else 0) + (if g0 10 != g0 11 then 1 else 0) +
          (if g0 12 != g0 13 then 1 else 0) + (if g0 14 != g0 15 then 1 else 0)) := by
      unfold cutQ4 sqCut; ring
    omega
  omega

/-- Two-constant sharp charge of `g0` on the 24 three-faces containing player 0 in Case `k = 1 (2+2)`
    (`lam = (+1, +1, -1, -1)`): 16 mixed squares (`sqTwoConstDiff`), 4 `(+1,+1)` squares, 4 `(-1,-1)` squares. -/
def W_k1_22 (g : Fin 16 → Bool) : ℕ :=
  -- 4 pure (+1, +1) squares on bits 3,2 (players 1,2):
  sqTwoConstSame true (g 0) (g 4) (g 8) (g 12) + sqTwoConstSame true (g 1) (g 5) (g 9) (g 13) +
  sqTwoConstSame true (g 2) (g 6) (g 10) (g 14) + sqTwoConstSame true (g 3) (g 7) (g 11) (g 15) +
  -- 4 pure (-1, -1) squares on bits 1,0 (players 3,4):
  sqTwoConstSame false (g 0) (g 1) (g 2) (g 3) + sqTwoConstSame false (g 4) (g 5) (g 6) (g 7) +
  sqTwoConstSame false (g 8) (g 9) (g 10) (g 11) + sqTwoConstSame false (g 12) (g 13) (g 14) (g 15) +
  -- 16 mixed (+1, -1) squares:
  sqTwoConstDiff (g 0) (g 2) (g 8) (g 10) + sqTwoConstDiff (g 1) (g 3) (g 9) (g 11) +
  sqTwoConstDiff (g 4) (g 6) (g 12) (g 14) + sqTwoConstDiff (g 5) (g 7) (g 13) (g 15) +
  sqTwoConstDiff (g 0) (g 1) (g 8) (g 9) + sqTwoConstDiff (g 2) (g 3) (g 10) (g 11) +
  sqTwoConstDiff (g 4) (g 5) (g 12) (g 13) + sqTwoConstDiff (g 6) (g 7) (g 14) (g 15) +
  sqTwoConstDiff (g 0) (g 2) (g 4) (g 6) + sqTwoConstDiff (g 1) (g 3) (g 5) (g 7) +
  sqTwoConstDiff (g 8) (g 10) (g 12) (g 14) + sqTwoConstDiff (g 9) (g 11) (g 13) (g 15) +
  sqTwoConstDiff (g 0) (g 1) (g 4) (g 5) + sqTwoConstDiff (g 2) (g 3) (g 6) (g 7) +
  sqTwoConstDiff (g 8) (g 9) (g 12) (g 13) + sqTwoConstDiff (g 10) (g 11) (g 14) (g 15)

/-- On any `Q_3` cube, having a `diag2` square forces `cut3 ≥ 6` and `2 ≤ pop3 ≤ 6`. -/
private lemma q3_diag2_cut3_ge_six_ok :
    allB8 (fun b0 b1 b2 b3 b4 b5 b6 b7 =>
      (sqDiag2 b0 b1 b2 b3 + sqDiag2 b4 b5 b6 b7 +
       sqDiag2 b0 b1 b4 b5 + sqDiag2 b2 b3 b6 b7 +
       sqDiag2 b0 b2 b4 b6 + sqDiag2 b1 b3 b5 b7 == 0) ||
      (Nat.ble 6 (cut3Bits b0 b1 b2 b3 b4 b5 b6 b7) &&
       Nat.ble 2 (pop3Bits b0 b1 b2 b3 b4 b5 b6 b7) &&
       Nat.ble (pop3Bits b0 b1 b2 b3 b4 b5 b6 b7) 6)) = true := by
  decide

private lemma q3_diag2_pair_ge9 :
    ∀ a b : Fin 9, 2 ≤ a.val → a.val ≤ 6 → 3 ≤ a.val + b.val → a.val + b.val ≤ 13 →
      9 ≤ 6 + (harper3 b.val : ℤ) + max ((a.val : ℤ) - (b.val : ℤ)) ((b.val : ℤ) - (a.val : ℤ)) := by
  decide

private lemma cutQ4_ge_nine_of_split (h0 h1 : Fin 8 → Bool) (g : Fin 16 → Bool)
    (hpop : popQ4 g = pop3 h0 + pop3 h1)
    (hcut : (cutQ4 g : ℤ) = (cut3 h0 : ℤ) + (cut3 h1 : ℤ) +
      ((if h0 0 != h1 0 then 1 else 0) + (if h0 1 != h1 1 then 1 else 0) +
       (if h0 2 != h1 2 then 1 else 0) + (if h0 3 != h1 3 then 1 else 0) +
       (if h0 4 != h1 4 then 1 else 0) + (if h0 5 != h1 5 then 1 else 0) +
       (if h0 6 != h1 6 then 1 else 0) + (if h0 7 != h1 7 then 1 else 0)))
    (hlo : 3 ≤ popQ4 g) (hhi : popQ4 g ≤ 13)
    (hd : 0 < sqDiag2 (h0 0) (h0 1) (h0 2) (h0 3) + sqDiag2 (h0 4) (h0 5) (h0 6) (h0 7) +
              sqDiag2 (h0 0) (h0 1) (h0 4) (h0 5) + sqDiag2 (h0 2) (h0 3) (h0 6) (h0 7) +
              sqDiag2 (h0 0) (h0 2) (h0 4) (h0 6) + sqDiag2 (h0 1) (h0 3) (h0 5) (h0 7)) :
    9 ≤ cutQ4 g := by
  have hok := allB8_ok q3_diag2_cut3_ge_six_ok (h0 0) (h0 1) (h0 2) (h0 3) (h0 4) (h0 5) (h0 6) (h0 7)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hok
  have h6 : 6 ≤ cut3 h0 ∧ 2 ≤ pop3 h0 ∧ pop3 h0 ≤ 6 := by
    rcases hok with h0z | ⟨⟨h6, hp2⟩, hp6⟩
    · omega
    · exact ⟨h6, hp2, hp6⟩
  have hb_le := pop3_le_eight h1
  have h1c := harper3_fn h1
  have hcr := diff_pop3_le_cross h0 h1
  have hpair := q3_diag2_pair_ge9 ⟨pop3 h0, by omega⟩ ⟨pop3 h1, by omega⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  dsimp at hpair
  omega

/-- **Exact `k = 1 (2+2)` mid-weight theorem (`3 ≤ popQ4 g0 ≤ 13`):**
    For ALL mid-weight functions on `Q_4`, the two-constant sharp charge already satisfies `W_k1_22 g0 ≥ 35 ≥ 31`! -/
theorem case_k1_22_mid_weight_ge_35 (g : Fin 16 → Bool) (hlo : 3 ≤ popQ4 g) (hhi : popQ4 g ≤ 13) :
    35 ≤ W_k1_22 g := by
  have hcut8 := cutQ4_ge_eight_of_mid_weight g hlo hhi
  have heven := cutQ4_even g
  have h7cut : 7 * cutQ4 g ≤ 2 * W_k1_22 g := by
    have hstep :
        (sqCut (g 0) (g 4) (g 8) (g 12) + sqCut (g 1) (g 5) (g 9) (g 13) +
         sqCut (g 2) (g 6) (g 10) (g 14) + sqCut (g 3) (g 7) (g 11) (g 15) +
         sqCut (g 0) (g 1) (g 2) (g 3) + sqCut (g 4) (g 5) (g 6) (g 7) +
         sqCut (g 8) (g 9) (g 10) (g 11) + sqCut (g 12) (g 13) (g 14) (g 15)) +
        3 * (sqCut (g 0) (g 2) (g 8) (g 10) + sqCut (g 1) (g 3) (g 9) (g 11) +
             sqCut (g 4) (g 6) (g 12) (g 14) + sqCut (g 5) (g 7) (g 13) (g 15) +
             sqCut (g 0) (g 1) (g 8) (g 9) + sqCut (g 2) (g 3) (g 10) (g 11) +
             sqCut (g 4) (g 5) (g 12) (g 13) + sqCut (g 6) (g 7) (g 14) (g 15) +
             sqCut (g 0) (g 2) (g 4) (g 6) + sqCut (g 1) (g 3) (g 5) (g 7) +
             sqCut (g 8) (g 10) (g 12) (g 14) + sqCut (g 9) (g 11) (g 13) (g 15) +
             sqCut (g 0) (g 1) (g 4) (g 5) + sqCut (g 2) (g 3) (g 6) (g 7) +
             sqCut (g 8) (g 9) (g 12) (g 13) + sqCut (g 10) (g 11) (g 14) (g 15))
        ≤ 2 * W_k1_22 g := by
      unfold W_k1_22
      have := sqTwoConstSame_ge_cut true (g 0) (g 4) (g 8) (g 12)
      have := sqTwoConstSame_ge_cut true (g 1) (g 5) (g 9) (g 13)
      have := sqTwoConstSame_ge_cut true (g 2) (g 6) (g 10) (g 14)
      have := sqTwoConstSame_ge_cut true (g 3) (g 7) (g 11) (g 15)
      have := sqTwoConstSame_ge_cut false (g 0) (g 1) (g 2) (g 3)
      have := sqTwoConstSame_ge_cut false (g 4) (g 5) (g 6) (g 7)
      have := sqTwoConstSame_ge_cut false (g 8) (g 9) (g 10) (g 11)
      have := sqTwoConstSame_ge_cut false (g 12) (g 13) (g 14) (g 15)
      have := sqTwoConstDiff_ge_three_cut (g 0) (g 2) (g 8) (g 10)
      have := sqTwoConstDiff_ge_three_cut (g 1) (g 3) (g 9) (g 11)
      have := sqTwoConstDiff_ge_three_cut (g 4) (g 6) (g 12) (g 14)
      have := sqTwoConstDiff_ge_three_cut (g 5) (g 7) (g 13) (g 15)
      have := sqTwoConstDiff_ge_three_cut (g 0) (g 1) (g 8) (g 9)
      have := sqTwoConstDiff_ge_three_cut (g 2) (g 3) (g 10) (g 11)
      have := sqTwoConstDiff_ge_three_cut (g 4) (g 5) (g 12) (g 13)
      have := sqTwoConstDiff_ge_three_cut (g 6) (g 7) (g 14) (g 15)
      have := sqTwoConstDiff_ge_three_cut (g 0) (g 2) (g 4) (g 6)
      have := sqTwoConstDiff_ge_three_cut (g 1) (g 3) (g 5) (g 7)
      have := sqTwoConstDiff_ge_three_cut (g 8) (g 10) (g 12) (g 14)
      have := sqTwoConstDiff_ge_three_cut (g 9) (g 11) (g 13) (g 15)
      have := sqTwoConstDiff_ge_three_cut (g 0) (g 1) (g 4) (g 5)
      have := sqTwoConstDiff_ge_three_cut (g 2) (g 3) (g 6) (g 7)
      have := sqTwoConstDiff_ge_three_cut (g 8) (g 9) (g 12) (g 13)
      have := sqTwoConstDiff_ge_three_cut (g 10) (g 11) (g 14) (g 15)
      linarith
    have hedg : 7 * cutQ4 g =
        (sqCut (g 0) (g 4) (g 8) (g 12) + sqCut (g 1) (g 5) (g 9) (g 13) +
         sqCut (g 2) (g 6) (g 10) (g 14) + sqCut (g 3) (g 7) (g 11) (g 15) +
         sqCut (g 0) (g 1) (g 2) (g 3) + sqCut (g 4) (g 5) (g 6) (g 7) +
         sqCut (g 8) (g 9) (g 10) (g 11) + sqCut (g 12) (g 13) (g 14) (g 15)) +
        3 * (sqCut (g 0) (g 2) (g 8) (g 10) + sqCut (g 1) (g 3) (g 9) (g 11) +
             sqCut (g 4) (g 6) (g 12) (g 14) + sqCut (g 5) (g 7) (g 13) (g 15) +
             sqCut (g 0) (g 1) (g 8) (g 9) + sqCut (g 2) (g 3) (g 10) (g 11) +
             sqCut (g 4) (g 5) (g 12) (g 13) + sqCut (g 6) (g 7) (g 14) (g 15) +
             sqCut (g 0) (g 2) (g 4) (g 6) + sqCut (g 1) (g 3) (g 5) (g 7) +
             sqCut (g 8) (g 10) (g 12) (g 14) + sqCut (g 9) (g 11) (g 13) (g 15) +
             sqCut (g 0) (g 1) (g 4) (g 5) + sqCut (g 2) (g 3) (g 6) (g 7) +
             sqCut (g 8) (g 9) (g 12) (g 13) + sqCut (g 10) (g 11) (g 14) (g 15)) := by
      unfold cutQ4 sqCut; ring
    omega
  by_cases hc10 : 10 ≤ cutQ4 g
  · omega
  · have hc8 : cutQ4 g = 8 := by omega
    -- Show all 16 mixed squares have sqDiag2 = 0 (since any diag2 square forces cutQ4 ≥ 9 > 8!)
    let c0 : Fin 8 → Bool := fun | 0 => g 0 | 1 => g 1 | 2 => g 2 | 3 => g 3 | 4 => g 4 | 5 => g 5 | 6 => g 6 | 7 => g 7
    let c1 : Fin 8 → Bool := fun | 0 => g 8 | 1 => g 9 | 2 => g 10 | 3 => g 11 | 4 => g 12 | 5 => g 13 | 6 => g 14 | 7 => g 15
    let c2 : Fin 8 → Bool := fun | 0 => g 0 | 1 => g 1 | 2 => g 2 | 3 => g 3 | 4 => g 8 | 5 => g 9 | 6 => g 10 | 7 => g 11
    let c3 : Fin 8 → Bool := fun | 0 => g 4 | 1 => g 5 | 2 => g 6 | 3 => g 7 | 4 => g 12 | 5 => g 13 | 6 => g 14 | 7 => g 15
    have hd_c0 : sqDiag2 (c0 0) (c0 1) (c0 2) (c0 3) + sqDiag2 (c0 4) (c0 5) (c0 6) (c0 7) +
        sqDiag2 (c0 0) (c0 1) (c0 4) (c0 5) + sqDiag2 (c0 2) (c0 3) (c0 6) (c0 7) +
        sqDiag2 (c0 0) (c0 2) (c0 4) (c0 6) + sqDiag2 (c0 1) (c0 3) (c0 5) (c0 7) = 0 := by
      by_contra hpos
      have := cutQ4_ge_nine_of_split c0 c1 g (by unfold popQ4 pop3 c0 c1; ring)
        (by unfold cutQ4 cut3 c0 c1; push_cast; ring) hlo hhi (by omega)
      omega
    have hd_c1 : sqDiag2 (c1 0) (c1 1) (c1 2) (c1 3) + sqDiag2 (c1 4) (c1 5) (c1 6) (c1 7) +
        sqDiag2 (c1 0) (c1 1) (c1 4) (c1 5) + sqDiag2 (c1 2) (c1 3) (c1 6) (c1 7) +
        sqDiag2 (c1 0) (c1 2) (c1 4) (c1 6) + sqDiag2 (c1 1) (c1 3) (c1 5) (c1 7) = 0 := by
      by_contra hpos
      have := cutQ4_ge_nine_of_split c1 c0 g (by unfold popQ4 pop3 c0 c1; ring)
        (by unfold cutQ4 cut3 c0 c1; push_cast; simp only [bool_bne_comm]; ring) hlo hhi (by omega)
      omega
    have hd_c2 : sqDiag2 (c2 0) (c2 1) (c2 2) (c2 3) + sqDiag2 (c2 4) (c2 5) (c2 6) (c2 7) +
        sqDiag2 (c2 0) (c2 1) (c2 4) (c2 5) + sqDiag2 (c2 2) (c2 3) (c2 6) (c2 7) +
        sqDiag2 (c2 0) (c2 2) (c2 4) (c2 6) + sqDiag2 (c2 1) (c2 3) (c2 5) (c2 7) = 0 := by
      by_contra hpos
      have := cutQ4_ge_nine_of_split c2 c3 g (by unfold popQ4 pop3 c2 c3; ring)
        (by unfold cutQ4 cut3 c2 c3; push_cast; ring) hlo hhi (by omega)
      omega
    have hd_c3 : sqDiag2 (c3 0) (c3 1) (c3 2) (c3 3) + sqDiag2 (c3 4) (c3 5) (c3 6) (c3 7) +
        sqDiag2 (c3 0) (c3 1) (c3 4) (c3 5) + sqDiag2 (c3 2) (c3 3) (c3 6) (c3 7) +
        sqDiag2 (c3 0) (c3 2) (c3 4) (c3 6) + sqDiag2 (c3 1) (c3 3) (c3 5) (c3 7) = 0 := by
      by_contra hpos
      have := cutQ4_ge_nine_of_split c3 c2 g (by unfold popQ4 pop3 c2 c3; ring)
        (by unfold cutQ4 cut3 c2 c3; push_cast; simp only [bool_bne_comm]; ring) hlo hhi (by omega)
      omega
    dsimp only [c0, c1, c2, c3] at hd_c0 hd_c1 hd_c2 hd_c3
    have h9cut : 9 * cutQ4 g ≤ 2 * W_k1_22 g := by
      have hstep :
          (sqCut (g 0) (g 4) (g 8) (g 12) + sqCut (g 1) (g 5) (g 9) (g 13) +
           sqCut (g 2) (g 6) (g 10) (g 14) + sqCut (g 3) (g 7) (g 11) (g 15) +
           sqCut (g 0) (g 1) (g 2) (g 3) + sqCut (g 4) (g 5) (g 6) (g 7) +
           sqCut (g 8) (g 9) (g 10) (g 11) + sqCut (g 12) (g 13) (g 14) (g 15)) +
          4 * (sqCut (g 0) (g 2) (g 8) (g 10) + sqCut (g 1) (g 3) (g 9) (g 11) +
               sqCut (g 4) (g 6) (g 12) (g 14) + sqCut (g 5) (g 7) (g 13) (g 15) +
               sqCut (g 0) (g 1) (g 8) (g 9) + sqCut (g 2) (g 3) (g 10) (g 11) +
               sqCut (g 4) (g 5) (g 12) (g 13) + sqCut (g 6) (g 7) (g 14) (g 15) +
               sqCut (g 0) (g 2) (g 4) (g 6) + sqCut (g 1) (g 3) (g 5) (g 7) +
               sqCut (g 8) (g 10) (g 12) (g 14) + sqCut (g 9) (g 11) (g 13) (g 15) +
               sqCut (g 0) (g 1) (g 4) (g 5) + sqCut (g 2) (g 3) (g 6) (g 7) +
               sqCut (g 8) (g 9) (g 12) (g 13) + sqCut (g 10) (g 11) (g 14) (g 15))
          ≤ 2 * W_k1_22 g := by
        unfold W_k1_22
        have := sqTwoConstSame_ge_cut true (g 0) (g 4) (g 8) (g 12)
        have := sqTwoConstSame_ge_cut true (g 1) (g 5) (g 9) (g 13)
        have := sqTwoConstSame_ge_cut true (g 2) (g 6) (g 10) (g 14)
        have := sqTwoConstSame_ge_cut true (g 3) (g 7) (g 11) (g 15)
        have := sqTwoConstSame_ge_cut false (g 0) (g 1) (g 2) (g 3)
        have := sqTwoConstSame_ge_cut false (g 4) (g 5) (g 6) (g 7)
        have := sqTwoConstSame_ge_cut false (g 8) (g 9) (g 10) (g 11)
        have := sqTwoConstSame_ge_cut false (g 12) (g 13) (g 14) (g 15)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 0) (g 2) (g 8) (g 10)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 1) (g 3) (g 9) (g 11)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 4) (g 6) (g 12) (g 14)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 5) (g 7) (g 13) (g 15)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 0) (g 1) (g 8) (g 9)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 2) (g 3) (g 10) (g 11)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 4) (g 5) (g 12) (g 13)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 6) (g 7) (g 14) (g 15)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 0) (g 2) (g 4) (g 6)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 1) (g 3) (g 5) (g 7)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 8) (g 10) (g 12) (g 14)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 9) (g 11) (g 13) (g 15)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 0) (g 1) (g 4) (g 5)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 2) (g 3) (g 6) (g 7)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 8) (g 9) (g 12) (g 13)
        have := sqTwoConstDiff_eq_four_cut_sub_diag (g 10) (g 11) (g 14) (g 15)
        linarith
      have hedg : 9 * cutQ4 g =
          (sqCut (g 0) (g 4) (g 8) (g 12) + sqCut (g 1) (g 5) (g 9) (g 13) +
           sqCut (g 2) (g 6) (g 10) (g 14) + sqCut (g 3) (g 7) (g 11) (g 15) +
           sqCut (g 0) (g 1) (g 2) (g 3) + sqCut (g 4) (g 5) (g 6) (g 7) +
           sqCut (g 8) (g 9) (g 10) (g 11) + sqCut (g 12) (g 13) (g 14) (g 15)) +
          4 * (sqCut (g 0) (g 2) (g 8) (g 10) + sqCut (g 1) (g 3) (g 9) (g 11) +
               sqCut (g 4) (g 6) (g 12) (g 14) + sqCut (g 5) (g 7) (g 13) (g 15) +
               sqCut (g 0) (g 1) (g 8) (g 9) + sqCut (g 2) (g 3) (g 10) (g 11) +
               sqCut (g 4) (g 5) (g 12) (g 13) + sqCut (g 6) (g 7) (g 14) (g 15) +
               sqCut (g 0) (g 2) (g 4) (g 6) + sqCut (g 1) (g 3) (g 5) (g 7) +
               sqCut (g 8) (g 10) (g 12) (g 14) + sqCut (g 9) (g 11) (g 13) (g 15) +
               sqCut (g 0) (g 1) (g 4) (g 5) + sqCut (g 2) (g 3) (g 6) (g 7) +
               sqCut (g 8) (g 9) (g 12) (g 13) + sqCut (g 10) (g 11) (g 14) (g 15)) := by
        unfold cutQ4 sqCut; ring
      omega
    omega

/-- Checks if `g` has a `(-1,-1)`-slice (resp. `(+1,+1)`-slice) whose `{0,3,4}` (resp. `{0,1,2}`)
    3-face is Type-A with ALL 6 of its squares bordering two Type-B 3-faces (`+12` by `typeA_all_six_double_typeB_ge_12`). -/
def hasFullWeightTypeA_k1_22 (g : Fin 16 → Bool) : Bool :=
  -- Row r in {0..3} has all 4 entries = false AND all 4 adjacent row-pairs in its 2 neighbor rows also false on its cols
  -- Equivalently: g = false on row r AND g = false on both neighbor rows r^1 and r^2 (so all 4 mixed squares on row r are const false => Type B!)
  let rowAllFalse (r : Fin 4) : Bool :=
    !g ⟨4 * r.val, by omega⟩ && !g ⟨4 * r.val + 1, by omega⟩ &&
    !g ⟨4 * r.val + 2, by omega⟩ && !g ⟨4 * r.val + 3, by omega⟩
  let colAllTrue (c : Fin 4) : Bool :=
    g ⟨c.val, by omega⟩ && g ⟨c.val + 4, by omega⟩ &&
    g ⟨c.val + 8, by omega⟩ && g ⟨c.val + 12, by omega⟩
  -- Row 0 neighbors: 1, 2; Row 1: 0, 3; Row 2: 0, 3; Row 3: 1, 2
  (rowAllFalse 0 && rowAllFalse 1 && rowAllFalse 2) ||
  (rowAllFalse 1 && rowAllFalse 0 && rowAllFalse 3) ||
  (rowAllFalse 2 && rowAllFalse 0 && rowAllFalse 3) ||
  (rowAllFalse 3 && rowAllFalse 1 && rowAllFalse 2) ||
  (colAllTrue 0 && colAllTrue 1 && colAllTrue 2) ||
  (colAllTrue 1 && colAllTrue 0 && colAllTrue 3) ||
  (colAllTrue 2 && colAllTrue 0 && colAllTrue 3) ||
  (colAllTrue 3 && colAllTrue 1 && colAllTrue 2)

/-- **Complete Case `k = 1 (2+2)` Theorem (ALL 65,534 nonconstant `g0 : Q_4 → Bool`):**
    Every nonconstant `g0` satisfies `W_k1_22 g0 + (if hasFullWeightTypeA_k1_22 g0 then 12 else 0) ≥ 32 ≥ 31`! -/
theorem case_k1_22_defect_ge_31 (g : Fin 16 → Bool) (hnc0 : popQ4 g ≠ 0) (hnc16 : popQ4 g ≠ 16) :
    32 ≤ W_k1_22 g + (if hasFullWeightTypeA_k1_22 g then 12 else 0) := by
  have hle : popQ4 g ≤ 16 := by
    rw [popQ4_eq_card]
    calc (Finset.univ.filter (fun v : Fin 16 => g v = true)).card
        ≤ (Finset.univ : Finset (Fin 16)).card := Finset.card_filter_le _ _
      _ = 16 := by simp
  by_cases hmid : 3 ≤ popQ4 g ∧ popQ4 g ≤ 13
  · have := case_k1_22_mid_weight_ge_35 g hmid.1 hmid.2; omega
  · have hcard_eq := popQ4_eq_card g
    have hcomp : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card +
        (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 16 := by
      have h1' := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 16)))
        (p := fun v => g v = true)
      have h2' : Finset.univ.filter (fun v : Fin 16 => ¬ g v = true) =
          Finset.univ.filter (fun v : Fin 16 => g v = false) := by
        ext v; cases g v <;> simp
      rw [h2'] at h1'; simpa using h1'
    have h1_ok : ∀ u : Fin 16,
        32 ≤ W_k1_22 (fun x => x == u) + (if hasFullWeightTypeA_k1_22 (fun x => x == u) then 12 else 0) ∧
        32 ≤ W_k1_22 (fun x => !(x == u)) + (if hasFullWeightTypeA_k1_22 (fun x => !(x == u)) then 12 else 0) := by
      decide
    have h2_bool : (List.finRange 16).all (fun a =>
        (List.finRange 16).all (fun b =>
          Nat.ble b.val a.val ||
          (Nat.ble 32 (W_k1_22 (fun x => x == a || x == b) +
            (if hasFullWeightTypeA_k1_22 (fun x => x == a || x == b) then 12 else 0)) &&
           Nat.ble 32 (W_k1_22 (fun x => !(x == a || x == b)) +
            (if hasFullWeightTypeA_k1_22 (fun x => !(x == a || x == b)) then 12 else 0))))) = true := by
      decide
    have h2_ok : ∀ a b : Fin 16, a ≠ b →
        32 ≤ W_k1_22 (fun x => x == a || x == b) + (if hasFullWeightTypeA_k1_22 (fun x => x == a || x == b) then 12 else 0) ∧
        32 ≤ W_k1_22 (fun x => !(x == a || x == b)) + (if hasFullWeightTypeA_k1_22 (fun x => !(x == a || x == b)) then 12 else 0) := by
      intro a b hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · have ha := List.all_eq_true.mp h2_bool a (List.mem_finRange a)
        have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hb
        rcases hb with hge | hok
        · omega
        · exact hok
      · have ha := List.all_eq_true.mp h2_bool b (List.mem_finRange b)
        have hb := List.all_eq_true.mp ha a (List.mem_finRange a)
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hb
        have heq1 : (fun x : Fin 16 => x == a || x == b) = (fun x => x == b || x == a) := by
          ext x; exact Bool.or_comm _ _
        have heq2 : (fun x : Fin 16 => !(x == a || x == b)) = (fun x => !(x == b || x == a)) := by
          ext x; rw [Bool.or_comm]
        rw [heq1, heq2]
        rcases hb with hge | hok
        · omega
        · exact hok
    have hcases : popQ4 g = 1 ∨ popQ4 g = 15 ∨ popQ4 g = 2 ∨ popQ4 g = 14 := by omega
    rcases hcases with h1 | h15 | h2 | h14
    · have hc1 : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      have hfun : g = fun x => x == u := by
        ext x
        have hx : x ∈ Finset.univ.filter (fun v : Fin 16 => g v = true) ↔ x = u := by
          rw [hu, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases hxu : x = u
        · rw [hx.mpr hxu]; simp [hxu]
        · cases hgx : g x
          · simp [hxu]
          · exact absurd (hx.mp hgx) hxu
      rw [hfun]; exact (h1_ok u).1
    · have hc1 : (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      have hfun : g = fun x => !(x == u) := by
        ext x
        have hx : x ∈ Finset.univ.filter (fun v : Fin 16 => g v = false) ↔ x = u := by
          rw [hu, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases hxu : x = u
        · rw [hx.mpr hxu]; simp [hxu]
        · cases hgx : g x
          · exact absurd (hx.mp hgx) hxu
          · simp [hxu]
      rw [hfun]; exact (h1_ok u).2
    · have hc2 : (Finset.univ.filter (fun v : Fin 16 => g v = true)).card = 2 := by omega
      obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hc2
      have hfun : g = fun x => x == u || x == v := by
        ext x
        have hx : x ∈ Finset.univ.filter (fun w : Fin 16 => g w = true) ↔ x = u ∨ x = v := by
          rw [hset]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases hxv : x = u ∨ x = v
        · rw [hx.mpr hxv]; rcases hxv with rfl | rfl <;> simp
        · cases hgx : g x
          · have h' := not_or.mp hxv; simp [h'.1, h'.2]
          · exact absurd (hx.mp hgx) hxv
      rw [hfun]; exact (h2_ok u v huv).1
    · have hc2 : (Finset.univ.filter (fun v : Fin 16 => g v = false)).card = 2 := by omega
      obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hc2
      have hfun : g = fun x => !(x == u || x == v) := by
        ext x
        have hx : x ∈ Finset.univ.filter (fun w : Fin 16 => g w = false) ↔ x = u ∨ x = v := by
          rw [hset]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases hxv : x = u ∨ x = v
        · rw [hx.mpr hxv]; rcases hxv with rfl | rfl <;> simp
        · cases hgx : g x
          · exact absurd (hx.mp hgx) hxv
          · have h' := not_or.mp hxv; simp [h'.1, h'.2]
      rw [hfun]; exact (h2_ok u v huv).2

end NashM5
