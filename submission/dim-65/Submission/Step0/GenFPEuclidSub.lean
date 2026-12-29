import Submission.Step0.GenFPGramShift
import Submission.Step0Base.FPDualMath

/-!
# Shared Row-Block Algebra & Relocatable Row Subroutines (`GenFPEuclidSub`)

Shared foundation for `GenFPEuclidPrimal` and `GenFPEuclid` (100% relocatable over abstract
`(regions : MemoryRegions)`, `(image : Image)`, `SliceAt`, and `Step0LeafBases`, preserving
all 13 `IsCalleeSaved` registers via `work[0..12]`, zero hardcoded PCs, zero `sp` reliance):
1. Pure math & row-block algebra (`swapRow`, `addmulRow`, `negRow`, `toFinRow`, `rowMax`,
   `blockMax`, `uMax`, `primalPhi`, `dualDot`, `truncQ`, `balancedQ`, `euclidMeasure`,
   `EuclidMod`, `sameRowBlock_*`, `abs_det_eq_of_sameRowLat`) and `BitVec`/limb bridges.
2. Shared prologue/epilogue (`euclidPrologueCode`, `euclidEpilogueCode`), gadgets
   (`abs64Code`, `uAddrCode`, `rowPtrCode`), and row operations (`rowSwapCode`,
   `rowAddMulCode`, `rowNegCode`) with complete specs.
-/

set_option autoImplicit false

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common
open HermiteSVP.AnthropicLattice.FPDBKZ (SameRowBlock)
open HermiteSVP.AnthropicLattice.FPBridge (SameRowLat)

-- =====================================================================
-- Section 1: Pure Math, Row-Block Algebra & BitVec/Limb Bridges
-- =====================================================================

def swapRow (B : Nat → Nat → Int) (r1 r2 : Nat) (r c : Nat) : Int :=
  if r = r1 then B r2 c else if r = r2 then B r1 c else B r c

def addmulRow (B : Nat → Nat → Int) (dst src : Nat) (qv : Int) (r c : Nat) : Int :=
  if r = dst then B dst c + qv * B src c else B r c

def negRow (B : Nat → Nat → Int) (target : Nat) (r c : Nat) : Int :=
  if r = target then -B target c else B r c

def toFinRow (k : Nat) (B : Nat → Nat → Int) : Fin k → Fin k → Int := fun i c => B i.val c.val
def rowMax (k : Nat) (B : Nat → Nat → Int) (r : Nat) : Nat := (Finset.range k).sup fun c => (B r c).natAbs
def blockMax (k a q : Nat) (B : Nat → Nat → Int) : Nat := (Finset.range q).sup fun t => rowMax k B (a + t)
def uMax (q : Nat) (u : Nat → Int) : Nat := (Finset.range q).sup fun t => (u t).natAbs
def primalPhi (k a q : Nat) (u : Nat → Int) (B : Nat → Nat → Int) : Nat :=
  ∑ t ∈ Finset.range q, (u t).natAbs * rowMax k B (a + t)
def dualDot {k : Nat} (y : Fin k → ℝ) (B : Nat → Nat → Int) (row : Nat) : ℝ :=
  ∑ c : Fin k, y c * (B row c.val : ℝ)

def truncQ (ur um : Int) : Int :=
  let qa : Int := (ur.natAbs / um.natAbs : Nat)
  if (ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0) then -qa else qa

def balancedQ (ui up : Int) : Int :=
  let qa : Int := ((ui.natAbs + up.natAbs / 2) / up.natAbs : Nat)
  if (ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0) then -qa else qa

def euclidMeasure (um ur : Int) : Nat :=
  if ur = 0 then 0 else if um = 0 then 1
  else 2 * (Nat.log 2 um.natAbs + Nat.log 2 ur.natAbs + 2) + (if ur.natAbs < um.natAbs then 1 else 0)

def EuclidMod (bBase k a q work : Nat) (addr : Nat) : Prop :=
  InRange addr (bBase + 32 * (a * k)) (bBase + 32 * ((a + q) * k)) ∨ InRange addr work (work + 16384)

namespace EuclidInternal

def BodyMod (bBase k a q work : Nat) (addr : Nat) : Prop :=
  InRange addr (bBase + 32 * (a * k)) (bBase + 32 * ((a + q) * k)) ∨ InRange addr (work + 128) (work + 456)

theorem bodyMod_to_euclidMod {bBase k a q work addr : Nat}
    (h : BodyMod bBase k a q work addr) : EuclidMod bBase k a q work addr := by
  unfold BodyMod InRange at h; unfold EuclidMod InRange
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by omega, by omega⟩

theorem rdW_eq {s s' : State} (h : s'.mem = s.mem) (a : Nat) : rdW s' a = rdW s a := by
  unfold rdW MachineState.getMem; rw [h]

theorem getS_eq {s s' : State} (h : s'.mem = s.mem) (p L : Nat) : getS s' p L = getS s p L :=
  getS_congr fun _ _ => rdW_eq h _

theorem getS_congr2 {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ j < L, rdW s1 (p1 + 8 * j) = rdW s2 (p2 + 8 * j)) :
    getS s1 p1 L = getS s2 p2 L := by
  have hu : getU s1 p1 L = getU s2 p2 L :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  unfold getS; rw [hu]

theorem rowCol_inj {k r1 c1 r2 c2 : Nat} (hc1 : c1 < k) (hc2 : c2 < k)
    (h : r1 * k + c1 = r2 * k + c2) : r1 = r2 ∧ c1 = c2 := by
  rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
  · have := Nat.mul_le_mul_right k hlt; nlinarith
  · exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right k hgt; nlinarith

theorem row_disj {bBase k r1 r2 : Nat} (hne : r1 ≠ r2) :
    bBase + 32 * ((r1 + 1) * k) ≤ bBase + 32 * (r2 * k) ∨
    bBase + 32 * ((r2 + 1) * k) ≤ bBase + 32 * (r1 * k) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; have := Nat.mul_le_mul_right k hlt; nlinarith
  · right; have := Nat.mul_le_mul_right k hgt; nlinarith

theorem rowEntry_le {k row col : Nat} (hr : row < k) (hc : col < k) : row * k + col + 1 ≤ k * k := by
  have := Nat.mul_le_mul_right k hr; nlinarith

end EuclidInternal
open EuclidInternal

private theorem sum_ite_eq {k : Nat} (i : Fin k) (f : Fin k → Int) :
    ∑ j : Fin k, (if i = j then (1 : Int) else 0) * f j = f i := by
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, one_mul]
  · intro j _ hne; simp only [hne.symm, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem sum_ite_val {k idx : Nat} (hidx : idx < k) (v : Int) (f : Fin k → Int) :
    ∑ j : Fin k, (if j.val = idx then v else 0) * f j = v * f ⟨idx, hidx⟩ := by
  rw [Finset.sum_eq_single ⟨idx, hidx⟩]
  · simp only [↓reduceIte]
  · intro j _ hne; simp only [show j.val ≠ idx from fun h => hne (Fin.ext h), ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sameRowBlock_refl {n a q : Nat} (R : Fin n → Fin n → Int) : SameRowBlock a q R R where
  sameLat := ⟨fun i => ⟨fun j => if i = j then 1 else 0, fun r => (sum_ite_eq i (fun j => R j r)).symm⟩,
              fun i => ⟨fun j => if i = j then 1 else 0, fun r => (sum_ite_eq i (fun j => R j r)).symm⟩⟩
  fixLeft := fun _ _ => rfl
  fixRight := fun _ _ => rfl
  spanBlock := fun i _ _ => ⟨fun j => if i = j then 1 else 0,
    fun j hj => by dsimp only; simp only [show i ≠ j from fun h => by subst h; omega, ↓reduceIte],
    fun r => (sum_ite_eq i (fun j => R j r)).symm⟩

theorem sameRowBlock_trans {n a q : Nat} {R1 R2 R3 : Fin n → Fin n → Int}
    (h12 : SameRowBlock a q R1 R2) (h23 : SameRowBlock a q R2 R3) : SameRowBlock a q R1 R3 where
  sameLat := by
    classical
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨c, hc⟩ := h23.sameLat.1 i; choose d hd using h12.sameLat.1
      refine ⟨fun l => ∑ j : Fin n, c j * d j l, fun r => ?_⟩
      rw [hc r]; simp_rw [hd _ r, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    · obtain ⟨c, hc⟩ := h12.sameLat.2 i; choose d hd using h23.sameLat.2
      refine ⟨fun l => ∑ j : Fin n, c j * d j l, fun r => ?_⟩
      rw [hc r]; simp_rw [hd _ r, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  fixLeft := fun i hi => (h23.fixLeft i hi).trans (h12.fixLeft i hi)
  fixRight := fun i hi => (h23.fixRight i hi).trans (h12.fixRight i hi)
  spanBlock := fun i h1 h2 => by
    classical
    obtain ⟨c, hc0, hc⟩ := h23.spanBlock i h1 h2
    have hrow : ∀ j : Fin n, j.val < a + q →
        ∃ d : Fin n → Int, (∀ l : Fin n, a + q ≤ l.val → d l = 0) ∧
          ∀ r : Fin n, R2 j r = ∑ l : Fin n, d l * R1 l r := fun j hj => by
      by_cases hlt : j.val < a
      · exact ⟨fun l => if j = l then 1 else 0,
          fun l hl => by dsimp only; simp only [show j ≠ l from fun h => by subst h; omega, ↓reduceIte],
          fun r => by rw [h12.fixLeft j hlt, sum_ite_eq]⟩
      · exact h12.spanBlock j (by omega) hj
    let d : Fin n → Fin n → Int := fun j l => if hj : j.val < a + q then (Classical.choose (hrow j hj)) l else 0
    refine ⟨fun l => ∑ j : Fin n, c j * d j l, fun l hl => Finset.sum_eq_zero fun j _ => ?_, fun r => ?_⟩
    · by_cases hj : j.val < a + q
      · simp only [d, hj, ↓reduceDIte, (Classical.choose_spec (hrow j hj)).1 l hl, mul_zero]
      · rw [hc0 j (by omega), zero_mul]
    · rw [hc r]
      have hterm : ∀ j : Fin n, c j * R2 j r = ∑ l : Fin n, c j * d j l * R1 l r := fun j => by
        by_cases hj : j.val < a + q
        · rw [(Classical.choose_spec (hrow j hj)).2 r, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by simp only [d, hj, ↓reduceDIte]; ring
        · rw [hc0 j (by omega), zero_mul]
          exact (Finset.sum_eq_zero fun l _ => by rw [zero_mul, zero_mul]).symm
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul ..).symm

theorem sameRowBlock_swap {k a q r1 r2 : Nat} {B : Nat → Nat → Int}
    (ha1 : a ≤ r1) (hr1 : r1 < a + q) (hr1k : r1 < k)
    (ha2 : a ≤ r2) (hr2 : r2 < a + q) (hr2k : r2 < k) :
    SameRowBlock a q (toFinRow k B) (toFinRow k (swapRow B r1 r2)) where
  sameLat :=
    ⟨fun i => by
      let idx : Fin k := if i.val = r1 then ⟨r2, hr2k⟩ else if i.val = r2 then ⟨r1, hr1k⟩ else i
      refine ⟨fun j => if idx = j then 1 else 0, fun c => ?_⟩
      rw [sum_ite_eq idx]; simp only [toFinRow, swapRow, idx]; split_ifs <;> rfl,
     fun i => by
      let idx : Fin k := if i.val = r1 then ⟨r2, hr2k⟩ else if i.val = r2 then ⟨r1, hr1k⟩ else i
      refine ⟨fun j => if idx = j then 1 else 0, fun c => ?_⟩
      rw [sum_ite_eq idx]; simp only [toFinRow, swapRow, idx]
      by_cases h1 : i.val = r1
      · simp only [h1, ↓reduceIte]; by_cases h21 : r2 = r1 <;> simp only [h21, ↓reduceIte]
      · simp only [h1, ↓reduceIte]; by_cases h2 : i.val = r2 <;> simp only [h2, ↓reduceIte, h1]⟩
  fixLeft := fun i hi => funext fun _ => by simp only [toFinRow, swapRow, show i.val ≠ r1 by omega, show i.val ≠ r2 by omega, ↓reduceIte]
  fixRight := fun i hi => funext fun _ => by simp only [toFinRow, swapRow, show i.val ≠ r1 by omega, show i.val ≠ r2 by omega, ↓reduceIte]
  spanBlock := fun i _ _ => by
    let idx : Fin k := if i.val = r1 then ⟨r2, hr2k⟩ else if i.val = r2 then ⟨r1, hr1k⟩ else i
    refine ⟨fun j => if idx = j then 1 else 0, fun j hj => ?_, fun c => ?_⟩
    · have hidx : idx.val < a + q := by simp only [idx]; split_ifs <;> omega
      dsimp only; simp only [show idx ≠ j from fun h => by subst h; omega, ↓reduceIte]
    · rw [sum_ite_eq idx]; simp only [toFinRow, swapRow, idx]; split_ifs <;> rfl

theorem sameRowBlock_addmul {k a q dst src : Nat} {qv : Int} {B : Nat → Nat → Int}
    (hd1 : a ≤ dst) (hd2 : dst < a + q) (hdk : dst < k)
    (_hs1 : a ≤ src) (hs2 : src < a + q) (hsk : src < k) (hne : dst ≠ src) :
    SameRowBlock a q (toFinRow k B) (toFinRow k (addmulRow B dst src qv)) where
  sameLat :=
    ⟨fun i => by
      by_cases hi : i.val = dst
      · refine ⟨fun j => (if j.val = dst then 1 else 0) + (if j.val = src then qv else 0), fun c => ?_⟩
        simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_val hdk, sum_ite_val hsk, one_mul]
        simp only [toFinRow, addmulRow, hi, ↓reduceIte]
      · exact ⟨fun j => if i = j then 1 else 0, fun c => by rw [sum_ite_eq]; simp only [toFinRow, addmulRow, hi, ↓reduceIte]⟩,
     fun i => by
      by_cases hi : i.val = dst
      · refine ⟨fun j => (if j.val = dst then 1 else 0) + (if j.val = src then -qv else 0), fun c => ?_⟩
        simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_val hdk, sum_ite_val hsk, one_mul]
        simp only [toFinRow, addmulRow, hi, ↓reduceIte, hne.symm]; ring
      · exact ⟨fun j => if i = j then 1 else 0, fun c => by rw [sum_ite_eq]; simp only [toFinRow, addmulRow, hi, ↓reduceIte]⟩⟩
  fixLeft := fun i hi => funext fun _ => by simp only [toFinRow, addmulRow, show i.val ≠ dst by omega, ↓reduceIte]
  fixRight := fun i hi => funext fun _ => by simp only [toFinRow, addmulRow, show i.val ≠ dst by omega, ↓reduceIte]
  spanBlock := fun i _ _ => by
    by_cases hid : i.val = dst
    · refine ⟨fun j => (if j.val = dst then 1 else 0) + (if j.val = src then qv else 0),
        fun j hj => by dsimp only; simp only [show j.val ≠ dst by omega, show j.val ≠ src by omega, ↓reduceIte, add_zero], fun c => ?_⟩
      simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_val hdk, sum_ite_val hsk, one_mul]
      simp only [toFinRow, addmulRow, hid, ↓reduceIte]
    · exact ⟨fun j => if i = j then 1 else 0,
        fun j hj => by dsimp only; simp only [show i ≠ j from fun h => by subst h; omega, ↓reduceIte],
        fun c => by rw [sum_ite_eq]; simp only [toFinRow, addmulRow, hid, ↓reduceIte]⟩

theorem sameRowBlock_neg {k a q target : Nat} {B : Nat → Nat → Int}
    (ht1 : a ≤ target) (ht2 : target < a + q) (_htk : target < k) :
    SameRowBlock a q (toFinRow k B) (toFinRow k (negRow B target)) where
  sameLat :=
    ⟨fun i => ⟨fun j => if j = i then (if i.val = target then -1 else 1) else 0, fun c => by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, toFinRow, negRow]; split_ifs with h <;> [rw [h]; skip] <;> ring
      · intro j _ hne; simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h⟩,
     fun i => ⟨fun j => if j = i then (if i.val = target then -1 else 1) else 0, fun c => by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, toFinRow, negRow]; split_ifs with h <;> [rw [h]; skip] <;> ring
      · intro j _ hne; simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h⟩⟩
  fixLeft := fun i hi => funext fun _ => by simp only [toFinRow, negRow, show i.val ≠ target by omega, ↓reduceIte]
  fixRight := fun i hi => funext fun _ => by simp only [toFinRow, negRow, show i.val ≠ target by omega, ↓reduceIte]
  spanBlock := fun i _ _ => ⟨fun j => if j = i then (if i.val = target then -1 else 1) else 0,
    fun j hj => by dsimp only; simp only [show j ≠ i from fun h => by subst h; omega, ↓reduceIte], fun c => by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, toFinRow, negRow]; split_ifs with h <;> [rw [h]; skip] <;> ring
      · intro j _ hne; simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h⟩

theorem abs_det_eq_of_sameRowLat {n : Nat} {R R' : Fin n → Fin n → Int}
    (h : SameRowLat R R') : |(Matrix.of R').det| = |(Matrix.of R).det| := by
  classical
  choose M hM using h.1; choose N hN using h.2
  have h1 : Matrix.of R' = Matrix.of M * Matrix.of R := by ext i r; simp only [Matrix.of_apply, Matrix.mul_apply]; exact hM i r
  have h2 : Matrix.of R = Matrix.of N * Matrix.of R' := by ext i r; simp only [Matrix.of_apply, Matrix.mul_apply]; exact hN i r
  have hd1 : (Matrix.of R').det = (Matrix.of M).det * (Matrix.of R).det := by rw [h1, Matrix.det_mul]
  have hd2 : (Matrix.of R).det = (Matrix.of N).det * (Matrix.of R').det := by rw [h2, Matrix.det_mul]
  by_cases hz : (Matrix.of R).det = 0
  · rw [hd1, hz, mul_zero]
  · have hnm : (Matrix.of N).det * (Matrix.of M).det = 1 :=
      mul_right_cancel₀ hz (by rw [mul_assoc, ← hd1, ← hd2, one_mul])
    have habsM : |(Matrix.of M).det| = 1 := by
      have hmul : |(Matrix.of N).det| * |(Matrix.of M).det| = 1 := by rw [← abs_mul, hnm]; decide
      have hNpos : 1 ≤ |(Matrix.of N).det| := by
        have hN0 : |(Matrix.of N).det| ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact absurd hmul (by decide)
        have := abs_nonneg (Matrix.of N).det; omega
      have hMpos : 1 ≤ |(Matrix.of M).det| := by
        have hM0 : |(Matrix.of M).det| ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact absurd hmul (by decide)
        have := abs_nonneg (Matrix.of M).det; omega
      nlinarith
    rw [hd1, abs_mul, habsM, one_mul]

def cyRowSwap (k : Nat) : Nat := 5 + 36 * k
def cyRowAddMul (k : Nat) : Nat := 12 + 670 * k
def cyRowNeg (k : Nat) : Nat := 6 + 60 * k

namespace EuclidInternal

theorem natAbs_le_rowMax {k : Nat} {B : Nat → Nat → Int} {r c : Nat} (hc : c < k) :
    (B r c).natAbs ≤ rowMax k B r := Finset.le_sup (f := fun c => (B r c).natAbs) (Finset.mem_range.mpr hc)

theorem rowMax_le_blockMax {k a q t : Nat} {B : Nat → Nat → Int} (ht : t < q) :
    rowMax k B (a + t) ≤ blockMax k a q B := Finset.le_sup (f := fun t => rowMax k B (a + t)) (Finset.mem_range.mpr ht)

theorem natAbs_le_uMax {q t : Nat} {u : Nat → Int} (ht : t < q) :
    (u t).natAbs ≤ uMax q u := Finset.le_sup (f := fun t => (u t).natAbs) (Finset.mem_range.mpr ht)

theorem rowMax_swap_eq {k r1 r2 : Nat} {B : Nat → Nat → Int} (r : Nat) :
    rowMax k (swapRow B r1 r2) r =
      if r = r1 then rowMax k B r2 else if r = r2 then rowMax k B r1 else rowMax k B r := by
  unfold rowMax swapRow; split_ifs <;> rfl

theorem rowMax_neg_eq {k target : Nat} {B : Nat → Nat → Int} (r : Nat) :
    rowMax k (negRow B target) r = rowMax k B r := by
  unfold rowMax negRow; by_cases h : r = target <;> simp only [h, ↓reduceIte, Int.natAbs_neg]

theorem rowMax_addmul_dst_le {k dst src : Nat} {qv : Int} {B : Nat → Nat → Int} :
    rowMax k (addmulRow B dst src qv) dst ≤ rowMax k B dst + qv.natAbs * rowMax k B src := by
  refine Finset.sup_le fun c hc => ?_
  have hck := Finset.mem_range.mp hc; simp only [addmulRow, ↓reduceIte]
  have h1 := Int.natAbs_add_le (B dst c) (qv * B src c); have h2 := Int.natAbs_mul qv (B src c)
  have h3 := natAbs_le_rowMax (B := B) (r := dst) hck
  have h4 := Nat.mul_le_mul_left qv.natAbs (natAbs_le_rowMax (B := B) (r := src) hck)
  omega

theorem rowMax_addmul_ne {k dst src r : Nat} {qv : Int} {B : Nat → Nat → Int} (hne : r ≠ dst) :
    rowMax k (addmulRow B dst src qv) r = rowMax k B r := by
  unfold rowMax addmulRow; simp only [hne, ↓reduceIte]

theorem dualDot_addmul_eq {k dst src : Nat} {qv : Int} {y : Fin k → ℝ} {B : Nat → Nat → Int} :
    dualDot y (addmulRow B dst src qv) dst = dualDot y B dst + (qv : ℝ) * dualDot y B src := by
  unfold dualDot addmulRow
  simp only [↓reduceIte, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring

theorem dualDot_addmul_ne {k dst src row : Nat} {qv : Int} {y : Fin k → ℝ} {B : Nat → Nat → Int}
    (hne : row ≠ dst) : dualDot y (addmulRow B dst src qv) row = dualDot y B row := by
  unfold dualDot addmulRow; simp only [hne, ↓reduceIte]

theorem dualDot_swap_eq {k r1 r2 : Nat} {y : Fin k → ℝ} {B : Nat → Nat → Int} (row : Nat) :
    dualDot y (swapRow B r1 r2) row =
      if row = r1 then dualDot y B r2 else if row = r2 then dualDot y B r1 else dualDot y B row := by
  unfold dualDot swapRow; split_ifs <;> rfl

theorem dualDot_neg_eq {k target : Nat} {y : Fin k → ℝ} {B : Nat → Nat → Int} (row : Nat) :
    dualDot y (negRow B target) row = if row = target then -dualDot y B target else dualDot y B row := by
  unfold dualDot negRow
  by_cases h : row = target
  · simp only [h, ↓reduceIte, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  · simp only [h, ↓reduceIte]

theorem truncQ_eq_tdiv (ur um : Int) : truncQ ur um = ur.tdiv um := by
  unfold truncQ
  by_cases hu : 0 ≤ ur <;> by_cases hv : 0 ≤ um
  · simp only [show ¬((ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0)) by omega, ↓reduceIte]
    rw [Int.tdiv_eq_ediv_of_nonneg hu, ← Int.natAbs_of_nonneg hu, ← Int.natAbs_of_nonneg hv,
        Int.natCast_ediv, Int.natAbs_natCast, Int.natAbs_natCast]
  · simp only [show (ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0) by omega, ↓reduceIte]
    rw [show ur.tdiv um = -(ur.tdiv (-um)) by rw [Int.tdiv_neg, neg_neg],
        Int.tdiv_eq_ediv_of_nonneg hu, ← Int.natAbs_of_nonneg hu, show -um = (um.natAbs : Int) by omega,
        Int.natCast_ediv, Int.natAbs_natCast]
  · simp only [show (ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0) by omega, ↓reduceIte]
    rw [show ur.tdiv um = -((-ur).tdiv um) by rw [Int.neg_tdiv, neg_neg],
        Int.tdiv_eq_ediv_of_nonneg (by omega), show -ur = (ur.natAbs : Int) by omega, ← Int.natAbs_of_nonneg hv,
        Int.natCast_ediv, Int.natAbs_natCast]
  · simp only [show ¬((ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0)) by omega, ↓reduceIte]
    rw [show ur.tdiv um = (-ur).tdiv (-um) by rw [Int.neg_tdiv, Int.tdiv_neg, neg_neg],
        Int.tdiv_eq_ediv_of_nonneg (by omega), show -ur = (ur.natAbs : Int) by omega, show -um = (um.natAbs : Int) by omega,
        Int.natCast_ediv]

theorem truncQ_spec {ur um : Int} (hum : um ≠ 0) (hle : um.natAbs ≤ ur.natAbs) :
    let q := truncQ ur um; let rem := ur - q * um
    q.natAbs = ur.natAbs / um.natAbs ∧ rem.natAbs = ur.natAbs % um.natAbs ∧
    ur.natAbs = q.natAbs * um.natAbs + rem.natAbs ∧ 2 * rem.natAbs < ur.natAbs := by
  dsimp only
  have hbm : 0 < um.natAbs := Int.natAbs_pos.mpr hum
  have hdm := Nat.div_add_mod ur.natAbs um.natAbs
  have h2m : 2 * (ur.natAbs % um.natAbs) < ur.natAbs := by
    have := Nat.mod_lt ur.natAbs hbm
    by_cases hq : ur.natAbs / um.natAbs = 1
    · rw [hq, mul_one] at hdm; omega
    · have h1 : 1 ≤ ur.natAbs / um.natAbs := (Nat.le_div_iff_mul_le hbm).mpr (by omega)
      have h2 : um.natAbs * 2 ≤ um.natAbs * (ur.natAbs / um.natAbs) := Nat.mul_le_mul_left um.natAbs (by omega)
      omega
  rw [truncQ_eq_tdiv, show ur - ur.tdiv um * um = ur.tmod um by linarith [Int.tmod_add_tdiv_mul ur um],
      Int.natAbs_tdiv, Int.natAbs_tmod]
  exact ⟨rfl, rfl, by rw [Nat.mul_comm]; exact hdm.symm, h2m⟩

theorem balancedQ_eq_tdiv (ui up : Int) :
    balancedQ ui up = (if ui < 0 then ui - (up.natAbs / 2 : Nat) else ui + (up.natAbs / 2 : Nat)).tdiv up := by
  set h : Nat := up.natAbs / 2
  rw [← truncQ_eq_tdiv]; unfold balancedQ truncQ
  by_cases hu : ui < 0
  · simp only [hu, ↓reduceIte, show ui - (h : Int) < 0 by omega, show (ui - (h : Int)).natAbs = ui.natAbs + h by omega,
      show ¬(0 ≤ ui) by omega, show ¬(0 ≤ ui - (h : Int)) by omega, false_and, or_false, true_and, h]
  · simp only [hu, ↓reduceIte, show ¬(ui + (h : Int) < 0) by omega, show (ui + (h : Int)).natAbs = ui.natAbs + h by omega,
      show 0 ≤ ui by omega, show 0 ≤ ui + (h : Int) by omega, false_and, false_or, true_and, h]

theorem balancedQ_spec {ui up : Int} (hup : up ≠ 0) :
    let q := balancedQ ui up; let rem := ui - q * up
    q.natAbs = (ui.natAbs + up.natAbs / 2) / up.natAbs ∧
    q.natAbs * up.natAbs ≤ ui.natAbs + up.natAbs / 2 ∧ 2 * rem.natAbs ≤ up.natAbs := by
  dsimp only
  have hb : 0 < up.natAbs := Int.natAbs_pos.mpr hup
  set a := ui.natAbs; set b := up.natAbs; set qn := (a + b / 2) / b
  have hdm := Nat.div_add_mod (a + b / 2) b; have hmlt := Nat.mod_lt (a + b / 2) hb
  have hqmul : qn * b ≤ a + b / 2 := by rw [Nat.mul_comm]; exact Nat.le.intro hdm
  have hdist : (a : Int) - (qn : Int) * (b : Int) = (((a + b / 2) % b : Nat) : Int) - ((b / 2 : Nat) : Int) := by
    have h1 : ((b * qn + (a + b / 2) % b : Nat) : Int) = ((a + b / 2 : Nat) : Int) := by exact_mod_cast hdm
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add] at h1
    linarith [mul_comm (b : Int) (qn : Int)]
  have hrem_abs : 2 * ((a : Int) - (qn : Int) * (b : Int)).natAbs ≤ b := by
    have hI : (2 : Int) * |(a : Int) - (qn : Int) * (b : Int)| ≤ (b : Int) := by
      rw [hdist]
      rcases le_total (((a + b / 2) % b : Nat) : Int) ((b / 2 : Nat) : Int) with hle | hge
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    rw [← Int.natCast_natAbs] at hI; exact_mod_cast hI
  unfold balancedQ; dsimp only
  by_cases hu : 0 ≤ ui <;> by_cases hv : 0 ≤ up
  · simp only [show ¬((ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0)) by omega, ↓reduceIte, Int.natAbs_natCast]
    have ha : (a : Int) = ui := Int.natAbs_of_nonneg hu
    have hbv : (b : Int) = up := Int.natAbs_of_nonneg hv
    rw [show ui - (qn : Int) * up = (a : Int) - (qn : Int) * (b : Int) by rw [ha, hbv]]
    exact ⟨rfl, hqmul, hrem_abs⟩
  · simp only [show (ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0) by omega, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    have ha : (a : Int) = ui := Int.natAbs_of_nonneg hu
    have hbv : (b : Int) = -up := by dsimp only [b]; omega
    rw [show ui - -(qn : Int) * up = (a : Int) - (qn : Int) * (b : Int) by rw [ha, hbv]; ring]
    exact ⟨rfl, hqmul, hrem_abs⟩
  · simp only [show (ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0) by omega, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    have ha : (a : Int) = -ui := by dsimp only [a]; omega
    have hbv : (b : Int) = up := Int.natAbs_of_nonneg hv
    rw [show ui - -(qn : Int) * up = -((a : Int) - (qn : Int) * (b : Int)) by rw [ha, hbv]; ring, Int.natAbs_neg]
    exact ⟨rfl, hqmul, hrem_abs⟩
  · simp only [show ¬((ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0)) by omega, ↓reduceIte, Int.natAbs_natCast]
    have ha : (a : Int) = -ui := by dsimp only [a]; omega
    have hbv : (b : Int) = -up := by dsimp only [b]; omega
    rw [show ui - (qn : Int) * up = -((a : Int) - (qn : Int) * (b : Int)) by rw [ha, hbv]; ring, Int.natAbs_neg]
    exact ⟨rfl, hqmul, hrem_abs⟩

theorem euclidMeasure_le {um ur : Int} {Bu : Nat}
    (hum : um.natAbs < 2 ^ Bu) (hur : ur.natAbs < 2 ^ Bu) : euclidMeasure um ur ≤ 4 * Bu + 5 := by
  have hlog : ∀ x : Nat, x < 2 ^ Bu → Nat.log 2 x ≤ Bu := fun x hx => by
    rcases eq_or_ne x 0 with rfl | hne
    · rw [Nat.log_zero_right]; exact Nat.zero_le _
    · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hx)
  have := hlog um.natAbs hum; have := hlog ur.natAbs hur
  unfold euclidMeasure; split_ifs <;> omega

theorem euclidMeasure_div_lt {um ur : Int} (hum : um ≠ 0) (hur : ur ≠ 0)
    (hle : um.natAbs ≤ ur.natAbs) : euclidMeasure um (ur - truncQ ur um * um) < euclidMeasure um ur := by
  have hspec := truncQ_spec hum hle; set rem := ur - truncQ ur um * um
  have hnotlt : ¬ ur.natAbs < um.natAbs := by omega
  by_cases hrem0 : rem = 0
  · simp only [euclidMeasure, hrem0, hur, hum, hnotlt, ↓reduceIte]; omega
  · simp only [euclidMeasure, hrem0, hur, hum, hnotlt, ↓reduceIte]
    have hrem_pos : 0 < rem.natAbs := Int.natAbs_pos.mpr hrem0
    have hlog_lt : Nat.log 2 rem.natAbs + 1 ≤ Nat.log 2 ur.natAbs := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega), pow_succ]
      have := Nat.pow_log_le_self 2 (by omega : rem.natAbs ≠ 0); omega
    split_ifs <;> omega

theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem bv64_toInt_ofInt {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv64_ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, ← Int.natCast_emod, Int.toNat_natCast]

theorem bv64_sub_nat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega

theorem bv64_sub_eight {a : Nat} (h8 : 8 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofNat 64 (a - 8) := by
  have hse : signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofInt 64 (-8) := by decide
  have hm : (BitVec.ofInt 64 (-8)).toNat = 2 ^ 64 - 8 := by decide
  rw [hse]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, bv64_toNat_eq ha, bv64_toNat_eq (by omega), hm]; omega

theorem bv64_mul_nat (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := (BitVec.ofNat_mul a b).symm
theorem bv64_ofInt_add (a b : Int) : BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := (BitVec.ofInt_add a b).symm
theorem bv64_ofInt_sub (a b : Int) : BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, sub_eq_add_neg, ← BitVec.ofInt_neg, BitVec.ofInt_add]
theorem bv64_ofInt_mul (a b : Int) : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) := (BitVec.ofInt_mul a b).symm
theorem bv64_zero_sub_ofInt (a : Int) : 0#64 - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, bv64_ofInt_sub, zero_sub]

theorem slli2_eq_mul4 {n : Nat} (hn : n < 2 ^ 62) :
    BitVec.ofNat 64 n <<< (2 : BitVec 6).toNat = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), show (2 : BitVec 6).toNat = 2 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem slli5_eq_mul32 {n : Nat} (hn : n < 2 ^ 59) :
    BitVec.ofNat 64 n <<< (5 : BitVec 6).toNat = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), show (5 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem srli1_eq_div2 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hn, bv64_toNat_eq (by omega), show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]

theorem bv64_ofInt_ne_zero {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) (hne : x ≠ 0) :
    BitVec.ofInt 64 x ≠ 0#64 := fun hc => by
  have ht := congrArg BitVec.toInt hc
  rw [bv64_toInt_ofInt hlo hhi, BitVec.toInt_zero] at ht; exact hne ht

theorem bv64_ofNat_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun hc => by
  have ht := congrArg BitVec.toNat hc
  rw [bv64_toNat_eq ha, bv64_toNat_eq hb] at ht; exact hne ht

theorem rv64_div_ofInt {a b : Int}
    (ha_lo : -(2 ^ 62 : Int) < a) (ha_hi : a < 2 ^ 62)
    (hb_lo : -(2 ^ 62 : Int) < b) (hb_hi : b < 2 ^ 62) (hb : b ≠ 0) :
    rv64_div (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = BitVec.ofInt 64 (a.tdiv b) := by
  unfold rv64_div; rw [beq_false_of_ne (bv64_ofInt_ne_zero (by omega) (by omega) hb)]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  have : (a.tdiv b).natAbs ≤ a.natAbs := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  rw [BitVec.toInt_sdiv, bv64_toInt_ofInt (by omega) (by omega), bv64_toInt_ofInt (by omega) (by omega),
      bv64_toInt_ofInt (by omega) (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem getS_sext64_4 {s : State} {ptr : Nat} {w : BitVec 64}
    (h0 : rdW s (ptr + 0) = w) (h1 : rdW s (ptr + 8) = BitVec.sshiftRight w 63)
    (h2 : rdW s (ptr + 16) = BitVec.sshiftRight w 63) (h3 : rdW s (ptr + 24) = BitVec.sshiftRight w 63) :
    getS s ptr 4 = w.toInt := by
  have hu : getU s ptr 4 = w.toNat + (BitVec.sshiftRight w 63).toNat * (2 ^ 64 + 2 ^ 128 + 2 ^ 192) := by
    unfold getU
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
        show ptr + 8 * 0 = ptr + 0 by omega, show ptr + 8 * 1 = ptr + 8 by omega,
        show ptr + 8 * 2 = ptr + 16 by omega, show ptr + 8 * 3 = ptr + 24 by omega, h0, h1, h2, h3]; ring
  rw [getS_eq_getU_sub_sign s ptr 4 (by decide), show ptr + 8 * (4 - 1) = ptr + 24 by omega, h3, hu, bv64_srai63_toNat, bv64_toInt_eq]
  have hw := w.isLt
  by_cases hlt : w.toNat < 2 ^ 63
  · simp only [hlt, ↓reduceIte, show (0 : Nat) < 2 ^ 63 by decide, Nat.zero_mul, Nat.add_zero, sub_zero]
  · simp only [hlt, ↓reduceIte, show ¬(2 ^ 64 - 1 < 2 ^ 63) by decide]; push_cast; ring

private theorem getS_neg_of_biNeg {s s' : State} {dst pa : Nat}
    (hmod : ((getU s' dst 4 : Int) + (getU s pa 4 : Int)) % (2 ^ (64 * 4) : Int) = 0)
    (habs : (getS s pa 4).natAbs < 2 ^ 255) : getS s' dst 4 = -getS s pa 4 := by
  refine getS_of_getU_mod (by decide) (by omega) (by omega) ?_
  have hma : ((getU s pa 4 : Int) - getS s pa 4) % (2 ^ 256 : Int) = 0 := by
    rw [getS_eq_getU_sub_sign s pa 4 (by decide)]; split_ifs <;> simp only [sub_sub_cancel, Int.zero_emod, Int.emod_self]
  obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hmod; obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hma
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [show (getU s' dst 4 : Int) - -getS s pa 4 = (2 ^ 256 : Int) * (q1 - q2) by change _ = (2 ^ 256 : Int) * q1 at hq1; linarith, Int.mul_emod_right]

-- =====================================================================
-- Section 2: Shared Prologue/Epilogue, Small Code Gadgets & Row Ops
-- =====================================================================

def csSaveList : List (Reg × Nat) :=
  [ (.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48),
    (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80), (.x26, 88), (.x27, 96) ]

def csLoadList : List (Reg × Nat) :=
  [ (.x1, 0), (.x8, 8), (.x9, 16), (.x19, 32), (.x20, 40), (.x21, 48),
    (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80), (.x26, 88), (.x27, 96) ]

def SavedCS (s0 s : State) (work : Nat) : Prop :=
  ∀ p ∈ csSaveList, rdW s (work + p.2) = s0.getReg p.1

theorem SavedCS.preserve {s0 s1 s2 : State} {work : Nat} {P : Nat → Prop}
    (hs : SavedCS s0 s1 work) (hmem : MemExcept s1 s2 P) (hlt : work + 104 < 2 ^ 64)
    (hdisj : ∀ off < 104, ¬ P (work + off)) : SavedCS s0 s2 work := fun p hp => by
  have hoff : p.2 < 104 := by
    simp only [csSaveList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (hmem (work + p.2) (by omega) (hdisj _ hoff)).trans (hs p hp)

def EuclidKeep (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24

instance instDecEuclidKeep (r : Reg) : Decidable (EuclidKeep r) := by
  unfold EuclidKeep; infer_instance

structure EuclidRegs (bBase k a q work : Nat) (s : State) : Prop where
  h18 : s.getReg .x18 = BitVec.ofNat 64 work
  h19 : s.getReg .x19 = BitVec.ofNat 64 bBase
  h20 : s.getReg .x20 = BitVec.ofNat 64 k
  h21 : s.getReg .x21 = BitVec.ofNat 64 a
  h22 : s.getReg .x22 = BitVec.ofNat 64 q
  h23 : s.getReg .x23 = BitVec.ofNat 64 (32 * k)

theorem ek_isCS {r : Reg} (h : EuclidKeep r) : IsCalleeSaved r := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem cs_isNT {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem cs_ne_arg {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem ek_ne {r : Reg} (h : EuclidKeep r) :
    r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem EuclidRegs.of_keep {bBase k a q work : Nat} {s s' : State}
    (hR : EuclidRegs bBase k a q work s) (hk : ∀ r, EuclidKeep r → s'.getReg r = s.getReg r) :
    EuclidRegs bBase k a q work s' :=
  ⟨(hk .x18 (by decide)).trans hR.h18, (hk .x19 (by decide)).trans hR.h19,
   (hk .x20 (by decide)).trans hR.h20, (hk .x21 (by decide)).trans hR.h21,
   (hk .x22 (by decide)).trans hR.h22, (hk .x23 (by decide)).trans hR.h23⟩

def sdChain (baseR : Reg) (l : List (Reg × Nat)) : List Instruction :=
  l.map fun p => .base (.SD baseR p.1 (BitVec.ofNat 12 p.2))
def ldChain (baseR : Reg) (l : List (Reg × Nat)) : List Instruction :=
  l.map fun p => .base (.LD p.1 baseR (BitVec.ofNat 12 p.2))

def euclidPrologueCode : List Instruction :=
  sdChain .x15 csSaveList ++
  [ .base (.ADDI .x18 .x15 (0 : BitVec 12)), .base (.ADDI .x19 .x10 (0 : BitVec 12))
  , .base (.ADDI .x20 .x11 (0 : BitVec 12)), .base (.ADDI .x21 .x12 (0 : BitVec 12))
  , .base (.ADDI .x22 .x13 (0 : BitVec 12)), .base (.SLLI .x23 .x20 (5 : BitVec 6)) ]

def euclidEpilogueCode : List Instruction :=
  ldChain .x18 csLoadList ++
  [ .base (.LD .x18 .x18 (BitVec.ofNat 12 24)), .base (.JALR .x0 .x1 (0 : BitVec 12)) ]

def abs64Code (rd rs : Reg) : List Instruction :=
  [ .base (.ADDI rd rs (0 : BitVec 12)), .base (.BGE rs .x0 (relBranchOff 1 3)), .base (.SUB rd .x0 rs) ]

def uAddrCode (rd tmp rIdx : Reg) : List Instruction :=
  [ .base (.SLLI rd rIdx (3 : BitVec 6)), .base (.ADDI tmp .x18 (BitVec.ofNat 12 128)), .base (.ADD rd tmp rd) ]

def rowPtrCode (rd rIdx : Reg) : List Instruction :=
  [ .base (.ADD rd .x21 rIdx), .base (.MUL rd rd .x23), .base (.ADD rd .x19 rd) ]

def rowSwapCode : List Instruction :=
  [ .base (.SLLI .x5 .x12 (2 : BitVec 6)), .base (.ADDI .x6 .x10 (0 : BitVec 12))
  , .base (.ADDI .x7 .x11 (0 : BitVec 12)), .base (.BEQ .x5 .x0 (relBranchOff 3 12))
  , .base (.LD .x28 .x6 (0 : BitVec 12)), .base (.LD .x29 .x7 (0 : BitVec 12))
  , .base (.SD .x6 .x29 (0 : BitVec 12)), .base (.SD .x7 .x28 (0 : BitVec 12))
  , .base (.ADDI .x6 .x6 (8 : BitVec 12)), .base (.ADDI .x7 .x7 (8 : BitVec 12))
  , .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1))), .base (.JAL .x0 (relJalOff 11 3))
  , .base (.JALR .x0 .x1 (0 : BitVec 12)) ]

def rowAddMulCode (subBase : Nat) (B : Step0LeafBases) : List Instruction :=
  [ .base (.SD .x18 .x1 (BitVec.ofNat 12 352)), .base (.ADDI .x25 .x10 (0 : BitVec 12))
  , .base (.ADDI .x26 .x11 (0 : BitVec 12)), .base (.ADDI .x27 .x12 (0 : BitVec 12))
  , .base (.SD .x18 .x13 (BitVec.ofNat 12 360)), .base (.SRAI .x5 .x13 (63 : BitVec 6))
  , .base (.SD .x18 .x5 (BitVec.ofNat 12 368)), .base (.SD .x18 .x5 (BitVec.ofNat 12 376))
  , .base (.SD .x18 .x5 (BitVec.ofNat 12 384)), .base (.BEQ .x27 .x0 (relBranchOff 9 24))
  , .base (.ADDI .x10 .x18 (392 : BitVec 12)), .base (.ADDI .x11 .x18 (360 : BitVec 12))
  , .base (.ADDI .x12 .x26 (0 : BitVec 12)), .base (.ADDI .x13 .x0 (4 : BitVec 12))
  , .base (.JAL .x1 (relJalOff (subBase + 14) B.bMulS)), .base (.ADDI .x10 .x25 (0 : BitVec 12))
  , .base (.ADDI .x11 .x25 (0 : BitVec 12)), .base (.ADDI .x12 .x18 (392 : BitVec 12))
  , .base (.ADDI .x13 .x0 (4 : BitVec 12)), .base (.JAL .x1 (relJalOff (subBase + 19) B.bAdd))
  , .base (.ADDI .x25 .x25 (32 : BitVec 12)), .base (.ADDI .x26 .x26 (32 : BitVec 12))
  , .base (.ADDI .x27 .x27 (BitVec.ofInt 12 (-1))), .base (.JAL .x0 (relJalOff 23 9))
  , .base (.LD .x1 .x18 (BitVec.ofNat 12 352)), .base (.JALR .x0 .x1 (0 : BitVec 12)) ]

def rowNegCode (subBase : Nat) (B : Step0LeafBases) : List Instruction :=
  [ .base (.ADDI .x13 .x1 (0 : BitVec 12)), .base (.ADDI .x14 .x10 (0 : BitVec 12))
  , .base (.ADDI .x15 .x11 (0 : BitVec 12)), .base (.BEQ .x15 .x0 (relBranchOff 3 11))
  , .base (.ADDI .x10 .x14 (0 : BitVec 12)), .base (.ADDI .x11 .x14 (0 : BitVec 12))
  , .base (.ADDI .x12 .x0 (4 : BitVec 12)), .base (.JAL .x1 (relJalOff (subBase + 7) B.bNeg))
  , .base (.ADDI .x14 .x14 (32 : BitVec 12)), .base (.ADDI .x15 .x15 (BitVec.ofInt 12 (-1)))
  , .base (.JAL .x0 (relJalOff 10 3)), .base (.ADDI .x1 .x13 (0 : BitVec 12))
  , .base (.JALR .x0 .x1 (0 : BitVec 12)) ]

theorem abs64Code_len (rd rs : Reg) : (abs64Code rd rs).length = 3 := rfl
theorem uAddrCode_len (rd tmp rIdx : Reg) : (uAddrCode rd tmp rIdx).length = 3 := rfl
theorem rowPtrCode_len (rd rIdx : Reg) : (rowPtrCode rd rIdx).length = 3 := rfl
theorem rowAddMulCode_len (subBase : Nat) (B : Step0LeafBases) : (rowAddMulCode subBase B).length = 26 := rfl
theorem rowNegCode_len (subBase : Nat) (B : Step0LeafBases) : (rowNegCode subBase B).length = 13 := rfl

private theorem sdChain_spec {regions : MemoryRegions} {image : Image} {work : Nat}
    (hwork : BufOk regions image work 2048 true) :
    ∀ (l : List (Reg × Nat)) (base : Nat) (s0 : State),
      SliceAt image base (sdChain .x15 l) →
      (∀ p ∈ l, p.2 % 8 = 0 ∧ p.2 < 104) → (l.map Prod.snd).Nodup →
      s0.pc = pcAt base → s0.getReg .x15 = BitVec.ofNat 64 work →
      ∃ s1 : State, GuardedRuns regions image s0 s1 l.length l.length ∧
        s1.pc = pcAt (base + l.length) ∧ MemExcept s0 s1 (fun a => ∃ p ∈ l, a = work + p.2) ∧
        (∀ r, s1.getReg r = s0.getReg r) ∧ (∀ p ∈ l, rdW s1 (work + p.2) = s0.getReg p.1) := by
  have hwlt := hwork.lt_pow64
  intro l; induction l with
  | nil => intro b s0 _ _ _ pc _; exact ⟨s0, GuardedRuns.zero _ _ _, pc, MemExcept.refl _ _, fun _ => rfl, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    intro b s0 hsl hbd hnd pc h15
    have hhd := hbd hd List.mem_cons_self
    have htl_sl : SliceAt image (b + 1) (sdChain .x15 tl) :=
      hsl.right (xs := [.base (.SD .x15 hd.1 (BitVec.ofNat 12 hd.2))]) (ys := sdChain .x15 tl)
    obtain ⟨s1, r1, p1, w1, f1, g1⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by simp only [sdChain, List.length_map, List.length_cons]; omega) pc) pc
        hwork (i := hd.2 / 8) (by omega) (by rw [h15, bv64_add_sext12_nat (by omega), show 8 * (hd.2 / 8) = hd.2 by omega])
    obtain ⟨sf, rf, pf, mf, gf, hwf⟩ :=
      ih (b + 1) s1 htl_sl (fun p hp => hbd p (List.mem_cons_of_mem _ hp)) (List.nodup_cons.mp hnd).2 p1 ((g1 .x15).trans h15)
    have hm1 : MemExcept s0 s1 (fun a => ∃ p ∈ hd :: tl, a = work + p.2) := fun a ha hn =>
      f1 a ha (fun hc => hn ⟨hd, List.mem_cons_self, by omega⟩)
    refine ⟨sf, by simpa only [Nat.add_comm 1, List.length_cons] using r1.thenDo rf,
      by rw [pf]; congr 1; simp only [List.length_cons]; omega,
      hm1.trans (mf.mono fun a ⟨p, hp, ha⟩ => ⟨p, List.mem_cons_of_mem _ hp, ha⟩),
      fun r => (gf r).trans (g1 r), fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · rw [mf (work + p.2) (by omega) (fun ⟨q, hq, heq⟩ => (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨q, hq, by omega⟩)),
          show work + p.2 = work + 8 * (p.2 / 8) by omega, w1]
    · rw [hwf p htl, g1]

private theorem ldChain_spec {regions : MemoryRegions} {image : Image} {work : Nat}
    (hwork : BufOk regions image work 2048 true) :
    ∀ (l : List (Reg × Nat)) (base : Nat) (s0 : State),
      SliceAt image base (ldChain .x18 l) →
      (∀ p ∈ l, p.1 ≠ .x0 ∧ p.1 ≠ .x18 ∧ p.2 % 8 = 0 ∧ p.2 < 104) → (l.map Prod.fst).Nodup →
      s0.pc = pcAt base → s0.getReg .x18 = BitVec.ofNat 64 work →
      ∃ s1 : State, GuardedRuns regions image s0 s1 l.length l.length ∧
        s1.pc = pcAt (base + l.length) ∧ s1.mem = s0.mem ∧
        (∀ r, (∀ p ∈ l, r ≠ p.1) → s1.getReg r = s0.getReg r) ∧
        (∀ p ∈ l, s1.getReg p.1 = rdW s0 (work + p.2)) := by
  intro l; induction l with
  | nil => intro b s0 _ _ _ pc _; exact ⟨s0, GuardedRuns.zero _ _ _, pc, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    intro b s0 hsl hbd hnd pc h18
    have hhd := hbd hd List.mem_cons_self
    have htl_sl : SliceAt image (b + 1) (ldChain .x18 tl) :=
      hsl.right (xs := [.base (.LD hd.1 .x18 (BitVec.ofNat 12 hd.2))]) (ys := ldChain .x18 tl)
    obtain ⟨s1, r1, p1, m1, v1, g1⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by simp only [ldChain, List.length_map, List.length_cons]; omega) pc) pc
        hwork.toRead (i := hd.2 / 8) (by omega) (by rw [h18, bv64_add_sext12_nat (by omega), show 8 * (hd.2 / 8) = hd.2 by omega]) hhd.1
    obtain ⟨sf, rf, pf, mf, gf, hwf⟩ :=
      ih (b + 1) s1 htl_sl (fun p hp => hbd p (List.mem_cons_of_mem _ hp)) (List.nodup_cons.mp hnd).2 p1 ((g1 .x18 hhd.2.1.symm).trans h18)
    refine ⟨sf, by simpa only [Nat.add_comm 1, List.length_cons] using r1.thenDo rf,
      by rw [pf]; congr 1; simp only [List.length_cons]; omega, mf.trans m1,
      fun r hr => (gf r fun p hp => hr p (List.mem_cons_of_mem _ hp)).trans (g1 r (hr hd List.mem_cons_self)),
      fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · rw [gf p.1 (fun q hq hc => (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨q, hq, hc.symm⟩)),
          v1, show 8 * (p.2 / 8) = p.2 by omega]
    · rw [hwf p htl, rdW_eq m1]

theorem euclidPrologue_spec {regions : MemoryRegions} {image : Image}
    {base bBase k a q xPtr work : Nat} {s0 : State}
    (hslice : SliceAt image base euclidPrologueCode) (hwork : BufOk regions image work 2048 true) (hk65 : k ≤ 65)
    (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 bBase) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 xPtr) (hx15 : s0.getReg .x15 = BitVec.ofNat 64 work) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 19 19 ∧ s1.pc = pcAt (base + 19) ∧
      MemOnlyIn s0 s1 work (work + 104) ∧ SavedCS s0 s1 work ∧
      EuclidRegs bBase k a q work s1 ∧ s1.getReg .x14 = BitVec.ofNat 64 xPtr := by
  have hsl_sd : SliceAt image base (sdChain .x15 csSaveList) := hslice.left
  have hbd : ∀ p ∈ csSaveList, p.2 % 8 = 0 ∧ p.2 < 104 := by decide
  obtain ⟨sc, rc, pcc, mfc, grc, hwc⟩ := sdChain_spec hwork csSaveList base s0 hsl_sd hbd (by decide) hpc hx15
  obtain ⟨t1, rt1, pt1, mt1, h18, gt1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) pcc) pcc (by decide)
  obtain ⟨t2, rt2, pt2, mt2, h19, gt2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) pt1) pt1 (by decide)
  obtain ⟨t3, rt3, pt3, mt3, h20, gt3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) pt2) pt2 (by decide)
  obtain ⟨t4, rt4, pt4, mt4, h21, gt4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) pt3) pt3 (by decide)
  obtain ⟨t5, rt5, pt5, mt5, h22, gt5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) pt4) pt4 (by decide)
  obtain ⟨t6, rt6, pt6, mt6, h23, gt6⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) pt5) pt5 (by decide)
  have hmt : t6.mem = sc.mem := mt6.trans (mt5.trans (mt4.trans (mt3.trans (mt2.trans mt1))))
  have hx20_3 : t3.getReg .x20 = BitVec.ofNat 64 k := h20.trans ((gt2 .x11 (by decide)).trans ((gt1 .x11 (by decide)).trans ((grc .x11).trans hx11)))
  refine ⟨t6, rc.thenDo (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6), pt6,
    fun addr ha hd => by rw [rdW_eq hmt]; exact mfc addr ha fun ⟨p, hp, he⟩ => by have := hbd p hp; omega,
    fun p hp => by rw [rdW_eq hmt]; exact hwc p hp,
    ⟨(gt6 .x18 (by decide)).trans ((gt5 .x18 (by decide)).trans ((gt4 .x18 (by decide)).trans ((gt3 .x18 (by decide)).trans ((gt2 .x18 (by decide)).trans (h18.trans ((grc .x15).trans hx15)))))),
     (gt6 .x19 (by decide)).trans ((gt5 .x19 (by decide)).trans ((gt4 .x19 (by decide)).trans ((gt3 .x19 (by decide)).trans (h19.trans ((gt1 .x10 (by decide)).trans ((grc .x10).trans hx10)))))),
     (gt6 .x20 (by decide)).trans ((gt5 .x20 (by decide)).trans ((gt4 .x20 (by decide)).trans hx20_3)),
     (gt6 .x21 (by decide)).trans ((gt5 .x21 (by decide)).trans (h21.trans ((gt3 .x12 (by decide)).trans ((gt2 .x12 (by decide)).trans ((gt1 .x12 (by decide)).trans ((grc .x12).trans hx12)))))),
     (gt6 .x22 (by decide)).trans (h22.trans ((gt4 .x13 (by decide)).trans ((gt3 .x13 (by decide)).trans ((gt2 .x13 (by decide)).trans ((gt1 .x13 (by decide)).trans ((grc .x13).trans hx13)))))),
     by rw [h23, gt5 .x20 (by decide), gt4 .x20 (by decide), hx20_3]; exact slli5_eq_mul32 (by omega)⟩,
    (gt6 .x14 (by decide)).trans ((gt5 .x14 (by decide)).trans ((gt4 .x14 (by decide)).trans ((gt3 .x14 (by decide)).trans ((gt2 .x14 (by decide)).trans ((gt1 .x14 (by decide)).trans ((grc .x14).trans hx14))))))⟩

theorem euclidEpilogue_spec {regions : MemoryRegions} {image : Image}
    {base work ret : Nat} {s0 st : State}
    (hslice : SliceAt image base euclidEpilogueCode) (hwork : BufOk regions image work 2048 true)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hra0 : s0.getReg .x1 = pcAt ret)
    (hpc : st.pc = pcAt base) (hx18 : st.getReg .x18 = BitVec.ofNat 64 work) (hsaved : SavedCS s0 st work) :
    ∃ sf : State, GuardedRuns regions image st sf 14 14 ∧
      sf.pc = pcAt ret ∧ sf.mem = st.mem ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  obtain ⟨sc, rc, pcc, msc, grc, hwc⟩ :=
    ldChain_spec hwork csLoadList base st hslice.left (by decide) (by decide) hpc hx18
  have h18c : sc.getReg .x18 = BitVec.ofNat 64 work := (grc .x18 (by decide)).trans hx18
  obtain ⟨s1, r1, p1, m1, v18, g1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) pcc) pcc hwork.toRead (i := 3) (by omega)
      (by rw [h18c, bv64_add_sext12_nat (by decide)]) (by decide)
  have hx1_1 : s1.getReg .x1 = s0.getReg .x1 :=
    (g1 .x1 (by decide)).trans ((hwc (.x1, 0) (by decide)).trans (hsaved (.x1, 0) (by decide)))
  obtain ⟨sf, rf, pf, mf, gf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) p1) p1 (hx1_1.trans hra0) hret
  refine ⟨sf, (rc.thenDo r1).thenDo rf, pf, mf.trans (m1.trans msc), fun r hr => ?_⟩
  rw [gf r]
  by_cases h18 : r = .x18
  · subst h18; rw [v18, rdW_eq msc]; exact hsaved (.x18, 24) (by decide)
  · rw [g1 r h18]
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hwc (.x1, 0) (by decide)).trans (hsaved (.x1, 0) (by decide))
    · exact (hwc (.x8, 8) (by decide)).trans (hsaved (.x8, 8) (by decide))
    · exact (hwc (.x9, 16) (by decide)).trans (hsaved (.x9, 16) (by decide))
    · exact absurd rfl h18
    · exact (hwc (.x19, 32) (by decide)).trans (hsaved (.x19, 32) (by decide))
    · exact (hwc (.x20, 40) (by decide)).trans (hsaved (.x20, 40) (by decide))
    · exact (hwc (.x21, 48) (by decide)).trans (hsaved (.x21, 48) (by decide))
    · exact (hwc (.x22, 56) (by decide)).trans (hsaved (.x22, 56) (by decide))
    · exact (hwc (.x23, 64) (by decide)).trans (hsaved (.x23, 64) (by decide))
    · exact (hwc (.x24, 72) (by decide)).trans (hsaved (.x24, 72) (by decide))
    · exact (hwc (.x25, 80) (by decide)).trans (hsaved (.x25, 80) (by decide))
    · exact (hwc (.x26, 88) (by decide)).trans (hsaved (.x26, 88) (by decide))
    · exact (hwc (.x27, 96) (by decide)).trans (hsaved (.x27, 96) (by decide))

theorem abs64_spec {regions : MemoryRegions} {image : Image} {base : Nat} {rd rs : Reg} {v : Int} {s0 : State}
    (hslice : SliceAt image base (abs64Code rd rs)) (hrd : rd ≠ .x0) (hne : rs ≠ rd)
    (hv_lo : -(2 ^ 63 : Int) < v) (hv_hi : v < 2 ^ 63) (hpc : s0.pc = pcAt base) (hrs : s0.getReg rs = BitVec.ofInt 64 v) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf 3 3 ∧ sf.pc = pcAt (base + 3) ∧ sf.mem = s0.mem ∧
      sf.getReg rd = BitVec.ofNat 64 v.natAbs ∧ (∀ r, r ≠ rd → sf.getReg r = s0.getReg r) := by
  obtain ⟨s1, r1, p1, m1, v1, g1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [abs64Code_len]; decide) hpc) hpc hrd
  have hrs1 : s1.getReg rs = BitVec.ofInt 64 v := (g1 rs hne).trans hrs
  by_cases hneg : v < 0
  · obtain ⟨s2, r2, p2, m2, g2⟩ := step_bge_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [abs64Code_len]; decide) p1) p1
      (by rw [hrs1, getReg_x0, bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero]; exact hneg)
    obtain ⟨s3, r3, p3, m3, v3, g3⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [abs64Code_len]; decide) p2) p2 hrd
    refine ⟨s3, GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3), p3, m3.trans (m2.trans m1), ?_,
      fun r hr => (g3 r hr).trans ((g2 r).trans (g1 r hr))⟩
    rw [v3, getReg_x0, g2 rs, hrs1, bv64_zero_sub_ofInt, show -v = (v.natAbs : Int) by omega, bv64_ofInt_natCast]
  · obtain ⟨s2, r2, p2, m2, g2⟩ := step_bge_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [abs64Code_len]; decide) p1) p1
      (by rw [hrs1, getReg_x0, bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero]; omega)
      (pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), p2, m2.trans m1, ?_,
      fun r hr => (g2 r).trans (g1 r hr)⟩
    rw [g2 rd, v1, hrs, ← bv64_ofInt_natCast, show (v.natAbs : Int) = v by omega]

theorem uAddr_spec {regions : MemoryRegions} {image : Image} {base work idx : Nat} {rd tmp rIdx : Reg} {s0 : State}
    (hslice : SliceAt image base (uAddrCode rd tmp rIdx)) (hrd : rd ≠ .x0) (htmp : tmp ≠ .x0) (hne : rd ≠ tmp) (hrd18 : rd ≠ .x18)
    (hidx : idx < 28) (hpc : s0.pc = pcAt base) (h18 : s0.getReg .x18 = BitVec.ofNat 64 work) (hri : s0.getReg rIdx = BitVec.ofNat 64 idx) :
    ∃ sf : State, GuardedRuns regions image s0 sf 3 3 ∧ sf.pc = pcAt (base + 3) ∧ sf.mem = s0.mem ∧
      sf.getReg rd = BitVec.ofNat 64 (work + 128 + 8 * idx) ∧ (∀ r, r ≠ rd → r ≠ tmp → sf.getReg r = s0.getReg r) := by
  obtain ⟨s1, r1, p1, m1, v1, g1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [uAddrCode_len]; decide) hpc) hpc hrd
  obtain ⟨s2, r2, p2, m2, v2, g2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [uAddrCode_len]; decide) p1) p1 htmp ((g1 .x18 hrd18.symm).trans h18) (by decide)
  obtain ⟨s3, r3, p3, m3, v3, g3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [uAddrCode_len]; decide) p2) p2 hrd
  exact ⟨s3, (r1.thenDo r2).thenDo r3, p3, m3.trans (m2.trans m1),
    by rw [v3, v2, g2 rd hne, v1, hri, slli3_eq_mul8 (by omega), bv64_add],
    fun r h1 h2 => (g3 r h1).trans ((g2 r h2).trans (g1 r h1))⟩

theorem rowPtr_spec {regions : MemoryRegions} {image : Image} {base bBase k a q work idx : Nat} {rd rIdx : Reg} {s0 : State}
    (hslice : SliceAt image base (rowPtrCode rd rIdx)) (hrd : rd ≠ .x0) (h19 : rd ≠ .x19) (h23 : rd ≠ .x23)
    (hpc : s0.pc = pcAt base) (hR : EuclidRegs bBase k a q work s0) (hri : s0.getReg rIdx = BitVec.ofNat 64 idx) :
    ∃ sf : State, GuardedRuns regions image s0 sf 3 4 ∧ sf.pc = pcAt (base + 3) ∧ sf.mem = s0.mem ∧
      sf.getReg rd = BitVec.ofNat 64 (bBase + 32 * ((a + idx) * k)) ∧ (∀ r, r ≠ rd → sf.getReg r = s0.getReg r) := by
  obtain ⟨s1, r1, p1, m1, v1, g1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [rowPtrCode_len]; decide) hpc) hpc hrd
  obtain ⟨s2, r2, p2, m2, v2, g2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [rowPtrCode_len]; decide) p1) p1 hrd
  obtain ⟨s3, r3, p3, m3, v3, g3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [rowPtrCode_len]; decide) p2) p2 hrd
  refine ⟨s3, (r1.thenDo r2).thenDo r3, p3, m3.trans (m2.trans m1), ?_, fun r h => (g3 r h).trans ((g2 r h).trans (g1 r h))⟩
  rw [v3, g2 .x19 h19.symm, g1 .x19 h19.symm, hR.h19, v2, v1, hR.h21, hri, bv64_add, g1 .x23 h23.symm, hR.h23, bv64_mul_nat, bv64_add]
  congr 1; ring

theorem rowBuf_ok {regions : MemoryRegions} {image : Image} {bBase k row : Nat}
    (hmat : BufOk regions image bBase (4 * k * k) true) (hrow : row < k) :
    BufOk regions image (bBase + 32 * (row * k)) (4 * k) true := by
  have h := hmat.sub (off := 4 * (row * k)) (n := 4 * k) (by have := Nat.mul_le_mul_right k hrow; nlinarith)
  simpa only [show bBase + 8 * (4 * (row * k)) = bBase + 32 * (row * k) by omega] using h

theorem rowSwap_spec {regions : MemoryRegions} {image : Image}
    {base bBase k r1 r2 ret : Nat} {Bmat : Nat → Nat → Int} {s0 : State}
    (hslice : SliceAt image base rowSwapCode) (hmat : BufOk regions image bBase (4 * k * k) true)
    (hk65 : k ≤ 65) (hr1 : r1 < k) (hr2 : r2 < k) (hne : r1 ≠ r2)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 (bBase + 32 * (r1 * k)))
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 (bBase + 32 * (r2 * k))) (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hB : ∀ row < k, ∀ c < k, getS s0 (bBase + 32 * (row * k + c)) 4 = Bmat row c) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cyRowSwap k) (cyRowSwap k) ∧
      sf.pc = pcAt ret ∧ (∀ r, IsNotTemp r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (fun a => InRange a (bBase + 32 * (r1 * k)) (bBase + 32 * ((r1 + 1) * k)) ∨
        InRange a (bBase + 32 * (r2 * k)) (bBase + 32 * ((r2 + 1) * k))) ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = swapRow Bmat r1 r2 row c) := by
  have hb1 := rowBuf_ok hmat hr1; have hb2 := rowBuf_ok hmat hr2
  have h1lt := hb1.lt_pow64; have h2lt := hb2.lt_pow64
  set p1 := bBase + 32 * (r1 * k); set p2 := bBase + 32 * (r2 * k)
  have hdisj_row : p1 + 32 * k ≤ p2 ∨ p2 + 32 * k ≤ p1 := by
    have h := row_disj (bBase := bBase) (k := k) hne
    simpa only [show bBase + 32 * ((r1 + 1) * k) = p1 + 32 * k by simp only [p1]; ring,
                show bBase + 32 * ((r2 + 1) * k) = p2 + 32 * k by simp only [p2]; ring] using h
  obtain ⟨s1, r1s, pc1, m1, x5_1, g1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2s, pc2, m2, x6_2, g2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) pc1) pc1 (by decide)
  obtain ⟨s3, r3s, pc3, m3, x7_3, g3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) pc2) pc2 (by decide)
  let P : Nat → Prop := fun a => InRange a p1 (p1 + 32 * k) ∨ InRange a p2 (p2 + 32 * k)
  let Inv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (base + 3) ∧ st.getReg .x5 = BitVec.ofNat 64 (4 * k - j) ∧
    st.getReg .x6 = BitVec.ofNat 64 (p1 + 8 * j) ∧ st.getReg .x7 = BitVec.ofNat 64 (p2 + 8 * j) ∧
    (∀ r, IsNotTemp r → st.getReg r = s0.getReg r) ∧
    (∀ t < j, rdW st (p1 + 8 * t) = rdW s0 (p2 + 8 * t) ∧ rdW st (p2 + 8 * t) = rdW s0 (p1 + 8 * t)) ∧
    (∀ t, j ≤ t → t < 4 * k → rdW st (p1 + 8 * t) = rdW s0 (p1 + 8 * t) ∧ rdW st (p2 + 8 * t) = rdW s0 (p2 + 8 * t))
  have hm3 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have h0 : Inv 0 s3 := ⟨pc3, (g3 .x5 (by decide)).trans ((g2 .x5 (by decide)).trans (by rw [x5_1, hx12]; exact slli2_eq_mul4 (by omega))),
    (g3 .x6 (by decide)).trans (x6_2.trans ((g1 .x10 (by decide)).trans hx10)),
    x7_3.trans ((g2 .x11 (by decide)).trans ((g1 .x11 (by decide)).trans hx11)),
    fun r hr => (g3 r hr.2.2.1).trans ((g2 r hr.2.1).trans (g1 r hr.1)),
    fun _ ht => absurd ht (Nat.not_lt_zero _), fun _ _ _ => ⟨rdW_eq hm3 _, rdW_eq hm3 _⟩⟩
  have hstep : ∀ j st, j < 4 * k → Inv j st →
      ∃ st', GuardedRunsLe regions image st st' 9 9 ∧ MemExcept st st' P ∧ Inv (j + 1) st' := by
    intro j st hj ⟨pcj, x5j, x6j, x7j, hregj, hdonej, hremj⟩
    obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) pcj) pcj
      (by rw [x5j, getReg_x0]; exact bv64_ofNat_ne_of_ne (by omega) (by decide) (by omega))
    obtain ⟨t2, rt2, pt2, mt2, x28_2, gt2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) pt1) pt1 hb1.toRead hj (by rw [gt1 .x6, x6j, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨t3, rt3, pt3, mt3, x29_3, gt3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) pt2) pt2 hb2.toRead hj (by rw [gt2 .x7 (by decide), gt1 .x7, x7j, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨t4, rt4, pt4, w4, f4, gt4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) pt3) pt3 hb1 hj (by rw [gt3 .x6 (by decide), gt2 .x6 (by decide), gt1 .x6, x6j, sext12_zero, BitVec.add_zero])
    obtain ⟨t5, rt5, pt5, w5, f5, gt5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) pt4) pt4 hb2 hj (by rw [gt4 .x7, gt3 .x7 (by decide), gt2 .x7 (by decide), gt1 .x7, x7j, sext12_zero, BitVec.add_zero])
    obtain ⟨t6, rt6, pt6, mt6, x6_6, gt6⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) pt5) pt5 (by decide) ((gt5 .x6).trans ((gt4 .x6).trans ((gt3 .x6 (by decide)).trans ((gt2 .x6 (by decide)).trans ((gt1 .x6).trans x6j))))) (by decide)
    obtain ⟨t7, rt7, pt7, mt7, x7_7, gt7⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) pt6) pt6 (by decide) ((gt6 .x7 (by decide)).trans ((gt5 .x7).trans ((gt4 .x7).trans ((gt3 .x7 (by decide)).trans ((gt2 .x7 (by decide)).trans ((gt1 .x7).trans x7j)))))) (by decide)
    obtain ⟨t8, rt8, pt8, mt8, x5_8, gt8⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) pt7) pt7 (by decide)
    obtain ⟨t9, rt9, pt9, mt9, gt9⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) pt8) pt8 (pcAt_jl base (by omega) (by decide) (by decide))
    have hm3' : t3.mem = st.mem := mt3.trans (mt2.trans mt1); have hm95 : t9.mem = t5.mem := mt9.trans (mt8.trans (mt7.trans mt6))
    have hrd_ne : ∀ a, a < 2 ^ 64 → a ≠ p1 + 8 * j → a ≠ p2 + 8 * j → rdW t9 a = rdW st a := fun a ha h1 h2 => by
      rw [rdW_eq hm95, f5 a ha h2, f4 a ha h1, rdW_eq hm3']
    refine ⟨t9, GuardedRunsLe.of_exact ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9),
      fun a ha hnot => hrd_ne a ha (fun hc => hnot (Or.inl ⟨by omega, by omega⟩)) (fun hc => hnot (Or.inr ⟨by omega, by omega⟩)),
      pt9, by rw [gt9 .x5, x5_8, gt7 .x5 (by decide), gt6 .x5 (by decide), gt5 .x5, gt4 .x5, gt3 .x5 (by decide), gt2 .x5 (by decide), gt1 .x5, x5j, bv64_sub_one (by omega) (by omega), Nat.sub_sub],
      (gt9 .x6).trans ((gt8 .x6 (by decide)).trans ((gt7 .x6 (by decide)).trans x6_6)),
      (gt9 .x7).trans ((gt8 .x7 (by decide)).trans x7_7),
      fun r hr => (gt9 r).trans ((gt8 r hr.1).trans ((gt7 r hr.2.2.1).trans ((gt6 r hr.2.1).trans ((gt5 r).trans ((gt4 r).trans ((gt3 r hr.2.2.2.2.1).trans ((gt2 r hr.2.2.2.1).trans ((gt1 r).trans (hregj r hr))))))))),
      fun t ht => ?_, fun t ht1 ht2 => ⟨(hrd_ne _ (by omega) (by omega) (by rcases hdisj_row with h | h <;> omega)).trans (hremj t (by omega) ht2).1,
        (hrd_ne _ (by omega) (by rcases hdisj_row with h | h <;> omega) (by omega)).trans (hremj t (by omega) ht2).2⟩⟩
    by_cases htj : t = j
    · subst htj
      exact ⟨by rw [rdW_eq hm95, f5 _ (by omega) (by rcases hdisj_row with h | h <;> omega), w4, x29_3, rdW_eq (mt2.trans mt1)]; exact (hremj t le_rfl hj).2,
             by rw [rdW_eq hm95, w5, gt4 .x28, gt3 .x28 (by decide), x28_2, rdW_eq mt1]; exact (hremj t le_rfl hj).1⟩
    · exact ⟨(hrd_ne _ (by omega) (by omega) (by rcases hdisj_row with h | h <;> omega)).trans (hdonej t (by omega)).1,
             (hrd_ne _ (by omega) (by rcases hdisj_row with h | h <;> omega) (by omega)).trans (hdonej t (by omega)).2⟩
  obtain ⟨sl, rloop, hmem_l, pcl, x5l, _, _, hregl, hdonel, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b P) (fun s => MemExcept.refl s P) (fun _ _ _ => MemExcept.trans) (4 * k) hstep h0
  obtain ⟨se, rbe, pce, me, ge⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) pcl) pcl (by rw [x5l, Nat.sub_self, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rret, pcf, mf, gf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) pce) pce ((ge .x1).trans ((hregl .x1 (by decide)).trans hra)) hret
  have hmem_all : MemExcept s0 sf P := (MemExcept.of_mem_eq hm3 P).trans (hmem_l.trans (MemExcept.of_mem_eq (mf.trans me) P))
  refine ⟨sf, (((GuardedRunsLe.of_exact ((r1s.thenDo r2s).thenDo r3s)).thenDo rloop).thenDo (GuardedRunsLe.of_exact (rbe.thenDo rret))).mono (by unfold cyRowSwap; omega) (by unfold cyRowSwap; omega),
    pcf, fun r hr => (gf r).trans ((ge r).trans (hregl r hr)),
    by simpa only [P, p1, p2, show bBase + 32 * ((r1 + 1) * k) = p1 + 32 * k by simp only [p1]; ring, show bBase + 32 * ((r2 + 1) * k) = p2 + 32 * k by simp only [p2]; ring] using hmem_all,
    fun row hrow c hc => ?_⟩
  unfold swapRow
  by_cases hrr1 : row = r1
  · subst hrr1; simp only [↓reduceIte]; rw [← hB r2 hr2 c hc]
    exact getS_congr2 (L := 4) fun j hj => by
      rw [rdW_eq (mf.trans me), show bBase + 32 * (row * k + c) + 8 * j = p1 + 8 * (4 * c + j) by simp only [p1]; ring,
          (hdonel (4 * c + j) (by omega)).1]; congr 1; simp only [p2]; ring
  · simp only [hrr1, ↓reduceIte]
    by_cases hrr2 : row = r2
    · subst hrr2; simp only [↓reduceIte]; rw [← hB r1 hr1 c hc]
      exact getS_congr2 (L := 4) fun j hj => by
        rw [rdW_eq (mf.trans me), show bBase + 32 * (row * k + c) + 8 * j = p2 + 8 * (4 * c + j) by simp only [p2]; ring,
            (hdonel (4 * c + j) (by omega)).2]; congr 1; simp only [p1]; ring
    · simp only [hrr2, ↓reduceIte]; rw [← hB row hrow c hc]
      have hrlt := (rowBuf_ok hmat hrow).lt_pow64
      exact getS_congr (L := 4) fun j hj => hmem_all _ (by omega) (by
        have hd1 := row_disj (bBase := bBase) (k := k) hrr1; have hd2 := row_disj (bBase := bBase) (k := k) hrr2
        unfold P InRange; simp only [p1, p2]
        have h1 : bBase + 32 * ((row + 1) * k) = bBase + 32 * (row * k) + 32 * k := by ring
        have h2 : bBase + 32 * (row * k + c) + 8 * j < bBase + 32 * ((row + 1) * k) := by nlinarith
        have h3 : bBase + 32 * (row * k) ≤ bBase + 32 * (row * k + c) + 8 * j := by nlinarith
        have h4 : bBase + 32 * ((r1 + 1) * k) = bBase + 32 * (r1 * k) + 32 * k := by ring
        have h5 : bBase + 32 * ((r2 + 1) * k) = bBase + 32 * (r2 * k) + 32 * k := by ring
        rintro (h | h) <;> [rcases hd1 with d | d; rcases hd2 with d | d] <;> omega)

private theorem rowAddMul_iter {regions : MemoryRegions} {image : Image}
    {subBase bBase k dst src work c : Nat} {qv : Int} {B : Step0LeafBases} {Bmat : Nat → Nat → Int} {st : State}
    (hslice : SliceAt image subBase (rowAddMulCode subBase B)) (hB : B.SlicesOk image) (hsub : subBase + 26 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hk65 : k ≤ 65) (hdst : dst < k) (hsrc : src < k) (hc : c < k)
    (hfit_m : |qv * Bmat src c| < 2 ^ 255) (hfit_a : |Bmat dst c + qv * Bmat src c| < 2 ^ 255)
    (hpc : st.pc = pcAt (subBase + 9)) (hx18 : st.getReg .x18 = BitVec.ofNat 64 work)
    (hx25 : st.getReg .x25 = BitVec.ofNat 64 (bBase + 32 * (dst * k + c)))
    (hx26 : st.getReg .x26 = BitVec.ofNat 64 (bBase + 32 * (src * k + c)))
    (hx27 : st.getReg .x27 = BitVec.ofNat 64 (k - c)) (hqv4 : getS st (work + 360) 4 = qv)
    (hB_dst : getS st (bBase + 32 * (dst * k + c)) 4 = Bmat dst c)
    (hB_src : getS st (bBase + 32 * (src * k + c)) 4 = Bmat src c) :
    ∃ st' : State, GuardedRunsLe regions image st st' 670 670 ∧ st'.pc = pcAt (subBase + 9) ∧
      st'.getReg .x25 = BitVec.ofNat 64 (bBase + 32 * (dst * k + (c + 1))) ∧
      st'.getReg .x26 = BitVec.ofNat 64 (bBase + 32 * (src * k + (c + 1))) ∧
      st'.getReg .x27 = BitVec.ofNat 64 (k - (c + 1)) ∧ (∀ r, EuclidKeep r → st'.getReg r = st.getReg r) ∧
      MemExcept st st' (fun a => InRange a (bBase + 32 * (dst * k + c)) (bBase + 32 * (dst * k + c) + 32) ∨ InRange a (work + 392) (work + 456)) ∧
      getS st' (bBase + 32 * (dst * k + c)) 4 = Bmat dst c + qv * Bmat src c := by
  have hwlt := hwork.lt_pow64
  have hdst_b : BufOk regions image (bBase + 32 * (dst * k + c)) 4 true := by
    simpa only [show bBase + 32 * (dst * k) + 8 * (4 * c) = bBase + 32 * (dst * k + c) by ring] using (rowBuf_ok hmat hdst).sub (off := 4 * c) (n := 4) (by omega)
  have hsrc_b : BufOk regions image (bBase + 32 * (src * k + c)) 4 false := by
    simpa only [show bBase + 32 * (src * k) + 8 * (4 * c) = bBase + 32 * (src * k + c) by ring] using ((rowBuf_ok hmat hsrc).sub (off := 4 * c) (n := 4) (by omega)).toRead
  have hprod_b : BufOk regions image (work + 392) 8 true := by simpa only [show work + 8 * 49 = work + 392 by omega] using hwork.sub (off := 49) (n := 8) (by omega)
  have hqv_b : BufOk regions image (work + 360) 4 false := by simpa only [show work + 8 * 45 = work + 360 by omega] using (hwork.sub (off := 45) (n := 4) (by omega)).toRead
  have hds := rowEntry_le hsrc hc; have hdd := rowEntry_le hdst hc
  have hdisj_ps : work + 392 + 64 ≤ bBase + 32 * (src * k + c) ∨ bBase + 32 * (src * k + c) + 32 ≤ work + 392 := by rcases hdisj_bw with h | h <;> omega
  have hdisj_dp : bBase + 32 * (dst * k + c) + 32 ≤ work + 392 ∨ work + 392 + 32 ≤ bBase + 32 * (dst * k + c) := by rcases hdisj_bw with h | h <;> omega
  obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [rowAddMulCode_len]; decide) hpc) hpc (by rw [hx27, getReg_x0]; exact bv64_ofNat_ne_of_ne (by omega) (by decide) (by omega))
  obtain ⟨t2, rt2, pt2, mt2, x10_2, gt2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by rw [rowAddMulCode_len]; decide) pt1) pt1 (by decide) ((gt1 .x18).trans hx18) (by decide)
  obtain ⟨t3, rt3, pt3, mt3, x11_3, gt3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [rowAddMulCode_len]; decide) pt2) pt2 (by decide) ((gt2 .x18 (by decide)).trans ((gt1 .x18).trans hx18)) (by decide)
  obtain ⟨t4, rt4, pt4, mt4, x12_4, gt4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by rw [rowAddMulCode_len]; decide) pt3) pt3 (by decide)
  obtain ⟨t5, rt5, pt5, mt5, x13_5, gt5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [rowAddMulCode_len]; decide) pt4) pt4 (by decide)
  obtain ⟨tm0, rjm, pm0, mm0, x1m0, gm0⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [rowAddMulCode_len]; decide) pt5) pt5 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have hmm0 : tm0.mem = st.mem := mm0.trans (mt5.trans (mt4.trans (mt3.trans (mt2.trans mt1))))
  have hcs_m0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → tm0.getReg r = st.getReg r := fun r hcs h1 =>
    (gm0 r h1).trans ((gt5 r (cs_ne_arg hcs).2.2.2.1).trans ((gt4 r (cs_ne_arg hcs).2.2.1).trans ((gt3 r (cs_ne_arg hcs).2.1).trans ((gt2 r (cs_ne_arg hcs).1).trans (gt1 r)))))
  obtain ⟨u1, rmul, pu1, gru1, hmu1, hmul_v⟩ :=
    biMulS_spec hB.hMulS hprod_b hqv_b hsrc_b (Or.inr (by omega)) hdisj_ps (by decide) (by decide) (ret_lt_pow64_of_small (by omega)) pm0 x1m0
      ((gm0 .x10 (by decide)).trans ((gt5 .x10 (by decide)).trans ((gt4 .x10 (by decide)).trans ((gt3 .x10 (by decide)).trans x10_2))))
      ((gm0 .x11 (by decide)).trans ((gt5 .x11 (by decide)).trans ((gt4 .x11 (by decide)).trans x11_3)))
      ((gm0 .x12 (by decide)).trans ((gt5 .x12 (by decide)).trans (x12_4.trans ((gt3 .x26 (by decide)).trans ((gt2 .x26 (by decide)).trans ((gt1 .x26).trans hx26))))))
      ((gm0 .x13 (by decide)).trans (x13_5.trans (by decide)))
  have hcs_u1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs h1 => (gru1 r (Or.inl hcs)).trans (hcs_m0 r hcs h1)
  obtain ⟨a1, ra1, pa1, ma1, x10a, ga1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by rw [rowAddMulCode_len]; decide) pu1) pu1 (by decide)
  obtain ⟨a2, ra2, pa2, ma2, x11a, ga2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [rowAddMulCode_len]; decide) pa1) pa1 (by decide)
  obtain ⟨a3, ra3, pa3, ma3, x12a, ga3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by rw [rowAddMulCode_len]; decide) pa2) pa2 (by decide) ((ga2 .x18 (by decide)).trans ((ga1 .x18 (by decide)).trans ((hcs_u1 .x18 (by decide) (by decide)).trans hx18))) (by decide)
  obtain ⟨a4, ra4, pa4, ma4, x13a, ga4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [rowAddMulCode_len]; decide) pa3) pa3 (by decide)
  obtain ⟨as0, rja, pas0, mas0, x1as, gas0⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by rw [rowAddMulCode_len]; decide) pa4) pa4 (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hmas0 : as0.mem = u1.mem := mas0.trans (ma4.trans (ma3.trans (ma2.trans ma1)))
  have hcs_as0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → as0.getReg r = st.getReg r := fun r hcs h1 =>
    (gas0 r h1).trans ((ga4 r (cs_ne_arg hcs).2.2.2.1).trans ((ga3 r (cs_ne_arg hcs).2.2.1).trans ((ga2 r (cs_ne_arg hcs).2.1).trans ((ga1 r (cs_ne_arg hcs).1).trans (hcs_u1 r hcs h1)))))
  obtain ⟨u2, radd, pu2, gru2, hmu2, _, hsum_u2⟩ :=
    biAdd_spec hB.hAdd hdst_b hdst_b.toRead (hprod_b.sub (off := 0) (n := 4) (by omega)).toRead (Or.inl rfl) (Or.inr hdisj_dp) (by decide) (ret_lt_pow64_of_small (by omega)) pas0 x1as
      ((gas0 .x10 (by decide)).trans ((ga4 .x10 (by decide)).trans ((ga3 .x10 (by decide)).trans ((ga2 .x10 (by decide)).trans (x10a.trans ((hcs_u1 .x25 (by decide) (by decide)).trans hx25))))))
      ((gas0 .x11 (by decide)).trans ((ga4 .x11 (by decide)).trans ((ga3 .x11 (by decide)).trans (x11a.trans ((ga1 .x25 (by decide)).trans ((hcs_u1 .x25 (by decide) (by decide)).trans hx25))))))
      ((gas0 .x12 (by decide)).trans ((ga4 .x12 (by decide)).trans x12a)) ((gas0 .x13 (by decide)).trans (x13a.trans (by decide)))
  obtain ⟨p1, rp1, pp1, mp1, x25p, gp1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by rw [rowAddMulCode_len]; decide) pu2) pu2 (by decide) ((gru2 .x25 (by decide)).trans ((hcs_as0 .x25 (by decide) (by decide)).trans hx25)) (by decide)
  obtain ⟨p2, rp2, pp2, mp2, x26p, gp2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by rw [rowAddMulCode_len]; decide) pp1) pp1 (by decide) ((gp1 .x26 (by decide)).trans ((gru2 .x26 (by decide)).trans ((hcs_as0 .x26 (by decide) (by decide)).trans hx26))) (by decide)
  obtain ⟨p3, rp3, pp3, mp3, x27p, gp3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by rw [rowAddMulCode_len]; decide) pp2) pp2 (by decide)
  obtain ⟨sf, rp4, pp4, mp4, gp4⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by rw [rowAddMulCode_len]; decide) pp3) pp3 (pcAt_jl subBase (by omega) (by decide) (by decide))
  have hm_sf : sf.mem = u2.mem := mp4.trans (mp3.trans (mp2.trans mp1))
  have hprod_as0 : getS as0 (work + 392) 4 = qv * Bmat src c := by
    have h8 : getS u1 (work + 392) 8 = qv * Bmat src c := by rw [hmul_v, getS_eq hmm0, hqv4, getS_eq hmm0, hB_src]
    exact (getS_trunc_eq (by decide) (by decide) (fun _ _ => rdW_eq hmas0 _) (by rw [h8]; exact (abs_lt.mp hfit_m).1.le) (by rw [h8]; exact (abs_lt.mp hfit_m).2)).trans h8
  have hdst_as0 : getS as0 (bBase + 32 * (dst * k + c)) 4 = Bmat dst c := by
    have hlt := hdst_b.lt_pow64
    exact (getS_congr (L := 4) fun j hj => by rw [rdW_eq hmas0, hmu1 _ (by omega) (by rcases hdisj_dp with h | h <;> omega), rdW_eq hmm0]).trans hB_dst
  have rtot := (((GuardedRunsLe.of_exact (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rjm)).thenDo rmul).thenDo
    ((GuardedRunsLe.of_exact ((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo rja)).thenDo radd)).thenDo (GuardedRunsLe.of_exact (((rp1.thenDo rp2).thenDo rp3).thenDo rp4))
  refine ⟨sf, rtot.mono (by omega) (by omega), pp4,
    (gp4 .x25).trans ((gp3 .x25 (by decide)).trans ((gp2 .x25 (by decide)).trans x25p)),
    (gp4 .x26).trans ((gp3 .x26 (by decide)).trans x26p),
    (gp4 .x27).trans (by rw [x27p, gp2 .x27 (by decide), gp1 .x27 (by decide), gru2 .x27 (by decide), hcs_as0 .x27 (by decide) (by decide), hx27, bv64_sub_one (by omega) (by omega), Nat.sub_sub]),
    fun r hr => (gp4 r).trans ((gp3 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((gp2 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.1).trans ((gp1 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.1).trans ((gru2 r (ek_isCS hr)).trans (hcs_as0 r (ek_isCS hr) (ek_ne hr).1))))),
    fun a ha hnot => by
      have hn1 : a < bBase + 32 * (dst * k + c) ∨ bBase + 32 * (dst * k + c) + 32 ≤ a := by by_contra h; exact hnot (Or.inl ⟨by omega, by omega⟩)
      have hn2 : a < work + 392 ∨ work + 456 ≤ a := by by_contra h; exact hnot (Or.inr ⟨by omega, by omega⟩)
      rw [rdW_eq hm_sf, hmu2 a ha (by omega), rdW_eq hmas0, hmu1 a ha (by omega), rdW_eq hmm0],
    by rw [getS_eq hm_sf, getS_add_of_biAdd (by decide) hsum_u2 (by rw [hdst_as0, hprod_as0]; exact (abs_lt.mp hfit_a).1.le) (by rw [hdst_as0, hprod_as0]; exact (abs_lt.mp hfit_a).2), hdst_as0, hprod_as0]⟩

theorem rowAddMul_spec {regions : MemoryRegions} {image : Image}
    {subBase bBase k dst src work ret : Nat} {qv : Int} {B : Step0LeafBases} {Bmat : Nat → Nat → Int} {s0 : State}
    (hslice : SliceAt image subBase (rowAddMulCode subBase B)) (hB : B.SlicesOk image) (hsub : subBase + 26 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hk65 : k ≤ 65) (hdst : dst < k) (hsrc : src < k) (hne : dst ≠ src)
    (hq_lo : -(2 ^ 63 : Int) ≤ qv) (hq_hi : qv < 2 ^ 63)
    (hfit_m : ∀ c < k, |qv * Bmat src c| < 2 ^ 255) (hfit_a : ∀ c < k, |Bmat dst c + qv * Bmat src c| < 2 ^ 255)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt subBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 (bBase + 32 * (dst * k))) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 (bBase + 32 * (src * k)))
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k) (hx13 : s0.getReg .x13 = BitVec.ofInt 64 qv) (hx18 : s0.getReg .x18 = BitVec.ofNat 64 work)
    (hB_mem : ∀ row < k, ∀ c < k, getS s0 (bBase + 32 * (row * k + c)) 4 = Bmat row c) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cyRowAddMul k) (cyRowAddMul k) ∧
      sf.pc = pcAt ret ∧ (∀ r, EuclidKeep r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (fun a => InRange a (bBase + 32 * (dst * k)) (bBase + 32 * ((dst + 1) * k)) ∨ InRange a (work + 352) (work + 456)) ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = addmulRow Bmat dst src qv row c) := by
  have hwlt := hwork.lt_pow64
  obtain ⟨s1, r1, p1, w1, f1, g1⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [rowAddMulCode_len]; decide) hpc) hpc hwork (i := 44) (by omega) (by rw [hx18, bv64_add_sext12_nat (by decide)])
  obtain ⟨s2, r2, p2, m2, x25_2, g2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [rowAddMulCode_len]; decide) p1) p1 (by decide)
  obtain ⟨s3, r3, p3, m3, x26_3, g3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [rowAddMulCode_len]; decide) p2) p2 (by decide)
  obtain ⟨s4, r4, p4, m4, x27_4, g4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by rw [rowAddMulCode_len]; decide) p3) p3 (by decide)
  have h18_4 : s4.getReg .x18 = BitVec.ofNat 64 work := (g4 .x18 (by decide)).trans ((g3 .x18 (by decide)).trans ((g2 .x18 (by decide)).trans ((g1 .x18).trans hx18)))
  have h13_4 : s4.getReg .x13 = BitVec.ofInt 64 qv := (g4 .x13 (by decide)).trans ((g3 .x13 (by decide)).trans ((g2 .x13 (by decide)).trans ((g1 .x13).trans hx13)))
  obtain ⟨s5, r5, p5, w5, f5, g5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by rw [rowAddMulCode_len]; decide) p4) p4 hwork (i := 45) (by omega) (by rw [h18_4, bv64_add_sext12_nat (by decide)])
  obtain ⟨s6, r6, p6, m6, x5_6, g6⟩ := step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by rw [rowAddMulCode_len]; decide) p5) p5 (by decide)
  obtain ⟨s7, r7, p7, w7, f7, g7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by rw [rowAddMulCode_len]; decide) p6) p6 hwork (i := 46) (by omega) (by rw [g6 .x18 (by decide), g5 .x18, h18_4, bv64_add_sext12_nat (by decide)])
  obtain ⟨s8, r8, p8, w8, f8, g8⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by rw [rowAddMulCode_len]; decide) p7) p7 hwork (i := 47) (by omega) (by rw [g7 .x18, g6 .x18 (by decide), g5 .x18, h18_4, bv64_add_sext12_nat (by decide)])
  obtain ⟨s9, r9, p9, w9, f9, g9⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by rw [rowAddMulCode_len]; decide) p8) p8 hwork (i := 48) (by omega) (by rw [g8 .x18, g7 .x18, g6 .x18 (by decide), g5 .x18, h18_4, bv64_add_sext12_nat (by decide)])
  have hmem_pre : MemOnlyIn s0 s9 (work + 352) (work + 392) := fun a ha hd => by
    rw [f9 a ha (by omega), f8 a ha (by omega), f7 a ha (by omega), rdW_eq m6, f5 a ha (by omega), rdW_eq (m4.trans (m3.trans m2)), f1 a ha (by omega)]
  have hqv4_9 : getS s9 (work + 360) 4 = qv := by
    have hx5_eq : s6.getReg .x5 = BitVec.sshiftRight (BitVec.ofInt 64 qv) 63 := by rw [x5_6, g5 .x13, h13_4]; rfl
    rw [getS_sext64_4
      (by rw [show work + 360 + 0 = work + 360 by omega, f9 _ (by omega) (by omega), f8 _ (by omega) (by omega), f7 _ (by omega) (by omega), rdW_eq m6, show work + 360 = work + 8 * 45 by omega, w5, h13_4])
      (by rw [f9 _ (by omega) (by omega), f8 _ (by omega) (by omega), show work + 360 + 8 = work + 8 * 46 by omega, w7, hx5_eq])
      (by rw [f9 _ (by omega) (by omega), show work + 360 + 16 = work + 8 * 47 by omega, w8, g7 .x5, hx5_eq])
      (by rw [show work + 360 + 24 = work + 8 * 48 by omega, w9, g8 .x5, g7 .x5, hx5_eq]), bv64_toInt_ofInt hq_lo hq_hi]
  have hra_9 : rdW s9 (work + 352) = pcAt ret := by
    rw [f9 _ (by omega) (by omega), f8 _ (by omega) (by omega), f7 _ (by omega) (by omega), rdW_eq m6,
        f5 _ (by omega) (by omega), rdW_eq (m4.trans (m3.trans m2)), show work + 352 = work + 8 * 44 by omega, w1, hra]
  let P : Nat → Prop := fun a => InRange a (bBase + 32 * (dst * k)) (bBase + 32 * ((dst + 1) * k)) ∨ InRange a (work + 392) (work + 456)
  let Inv : Nat → State → Prop := fun c st =>
    st.pc = pcAt (subBase + 9) ∧ st.getReg .x25 = BitVec.ofNat 64 (bBase + 32 * (dst * k + c)) ∧
    st.getReg .x26 = BitVec.ofNat 64 (bBase + 32 * (src * k + c)) ∧ st.getReg .x27 = BitVec.ofNat 64 (k - c) ∧
    (∀ r, EuclidKeep r → st.getReg r = s0.getReg r) ∧ rdW st (work + 352) = pcAt ret ∧ getS st (work + 360) 4 = qv ∧
    (∀ row < k, ∀ col < k, getS st (bBase + 32 * (row * k + col)) 4 =
      if row = dst ∧ col < c then Bmat dst col + qv * Bmat src col else Bmat row col)
  have h0 : Inv 0 s9 := ⟨p9,
    (g9 .x25).trans ((g8 .x25).trans ((g7 .x25).trans ((g6 .x25 (by decide)).trans ((g5 .x25).trans ((g4 .x25 (by decide)).trans ((g3 .x25 (by decide)).trans (x25_2.trans ((g1 .x10).trans (by rw [Nat.add_zero]; exact hx10))))))))),
    (g9 .x26).trans ((g8 .x26).trans ((g7 .x26).trans ((g6 .x26 (by decide)).trans ((g5 .x26).trans ((g4 .x26 (by decide)).trans (x26_3.trans ((g2 .x11 (by decide)).trans ((g1 .x11).trans (by rw [Nat.add_zero]; exact hx11))))))))),
    (g9 .x27).trans ((g8 .x27).trans ((g7 .x27).trans ((g6 .x27 (by decide)).trans ((g5 .x27).trans (x27_4.trans ((g3 .x12 (by decide)).trans ((g2 .x12 (by decide)).trans ((g1 .x12).trans (by rw [Nat.sub_zero]; exact hx12))))))))),
    fun r hr => (g9 r).trans ((g8 r).trans ((g7 r).trans ((g6 r (ek_ne hr).2.1).trans ((g5 r).trans ((g4 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((g3 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.1).trans ((g2 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.1).trans (g1 r)))))))),
    hra_9, hqv4_9, fun row hrow col hcol => by
      simp only [Nat.not_lt_zero, and_false, ↓reduceIte]
      have hlt := (rowBuf_ok hmat hrow).lt_pow64; have hbd := rowEntry_le hrow hcol
      exact (getS_congr (L := 4) fun j hj => hmem_pre _ (by omega) (by rcases hdisj_bw with h | h <;> omega)).trans (hB_mem row hrow col hcol)⟩
  have hstep : ∀ c st, c < k → Inv c st → ∃ st', GuardedRunsLe regions image st st' 670 670 ∧ MemExcept st st' P ∧ Inv (c + 1) st' := by
    intro c st hc ⟨pcc, x25c, x26c, x27c, hkc, hrac, hqvc, hBc⟩
    obtain ⟨st', rst', pc', x25', x26', x27', hk', hm', hval'⟩ :=
      rowAddMul_iter hslice hB hsub hmat hwork hdisj_bw hk65 hdst hsrc hc (hfit_m c hc) (hfit_a c hc) pcc ((hkc .x18 (by decide)).trans hx18) x25c x26c x27c hqvc
        (by have h := hBc dst hdst c hc; simp only [lt_irrefl, and_false, ↓reduceIte] at h; exact h)
        (by have h := hBc src hsrc c hc; simp only [hne.symm, false_and, ↓reduceIte] at h; exact h)
    have hdd := rowEntry_le hdst hc
    have hnw : ∀ a, work ≤ a → a < work + 392 → ¬ (InRange a (bBase + 32 * (dst * k + c)) (bBase + 32 * (dst * k + c) + 32) ∨ InRange a (work + 392) (work + 456)) :=
      fun a ha1 ha2 h => by
        unfold InRange at h
        rcases h with h | h
        · rcases hdisj_bw with h' | h' <;> omega
        · omega
    refine ⟨st', rst', hm'.mono (fun a ha => by
      unfold InRange at ha; unfold P InRange
      rcases ha with h | h
      · exact Or.inl ⟨by omega, by nlinarith⟩
      · exact Or.inr h),
      pc', x25', x26', x27', fun r hr => (hk' r hr).trans (hkc r hr),
      (hm' (work + 352) (by omega) (hnw _ (by omega) (by omega))).trans hrac,
      (getS_congr (L := 4) fun j hj => hm' _ (by omega) (hnw _ (by omega) (by omega))).trans hqvc, fun row hrow col hcol => ?_⟩
    by_cases heq : row = dst ∧ col = c
    · rcases heq with ⟨rfl, rfl⟩; simp only [Nat.lt_succ_self, and_self, ↓reduceIte]; exact hval'
    · have hbr := (rowBuf_ok hmat hrow).lt_pow64; have hbd := rowEntry_le hrow hcol
      rw [getS_congr (L := 4) fun j hj => hm' _ (by omega) (by
        unfold InRange; rintro (h | h)
        · exact heq (rowCol_inj hcol hc (by omega))
        · rcases hdisj_bw with h' | h' <;> omega), hBc row hrow col hcol]
      by_cases hrd : row = dst
      · subst hrd; have : col ≠ c := fun h => heq ⟨rfl, h⟩; simp only [true_and, show (col < c + 1 ↔ col < c) by omega]
      · simp only [hrd, false_and]
  obtain ⟨sl, rloop, hmem_l, pcl, _, _, x27l, hkl, hral, _, hBl⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b P) (fun s => MemExcept.refl s P) (fun _ _ _ => MemExcept.trans) k hstep h0
  obtain ⟨se1, rbe, pce1, me1, ge1⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [rowAddMulCode_len]; decide) pcl) pcl (by rw [x27l, Nat.sub_self, getReg_x0]) (pcAt_br subBase (by omega) (by decide) (by decide))
  obtain ⟨se2, rld, pce2, me2, x1e2, ge2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by rw [rowAddMulCode_len]; decide) pce1) pce1 hwork.toRead (i := 44) (by omega) (by rw [ge1 .x18, hkl .x18 (by decide), hx18, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨sf, rret, pcf, mf, gf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by rw [rowAddMulCode_len]; decide) pce2) pce2 (by rw [x1e2, rdW_eq me1]; exact hral) hret
  have rpre := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  refine ⟨sf, (((GuardedRunsLe.of_exact rpre).thenDo rloop).thenDo (GuardedRunsLe.of_exact ((rbe.thenDo rld).thenDo rret))).mono (by unfold cyRowAddMul; omega) (by unfold cyRowAddMul; omega),
    pcf, fun r hr => (gf r).trans ((ge2 r (ek_ne hr).1).trans ((ge1 r).trans (hkl r hr))),
    (MemExcept.of_memOnlyIn hmem_pre fun _ h1 h2 => Or.inr ⟨by omega, by omega⟩).trans
      ((hmem_l.mono fun _ h => by
        rcases h with h | h
        · exact Or.inl h
        · unfold InRange at h; exact Or.inr ⟨by omega, by omega⟩).trans (MemExcept.of_mem_eq (mf.trans (me2.trans me1)) _)),
    fun row hrow col hcol => by rw [getS_eq (mf.trans (me2.trans me1)), hBl row hrow col hcol]; unfold addmulRow; simp only [hcol, and_true]⟩

theorem rowNeg_spec {regions : MemoryRegions} {image : Image}
    {subBase bBase k target ret : Nat} {B : Step0LeafBases} {Bmat : Nat → Nat → Int} {s0 : State}
    (hslice : SliceAt image subBase (rowNegCode subBase B)) (hB : B.SlicesOk image) (hsub : subBase + 13 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true) (hk65 : k ≤ 65) (ht : target < k)
    (habs : ∀ c < k, (Bmat target c).natAbs < 2 ^ 255) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt subBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 (bBase + 32 * (target * k))) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hB_mem : ∀ row < k, ∀ c < k, getS s0 (bBase + 32 * (row * k + c)) 4 = Bmat row c) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cyRowNeg k) (cyRowNeg k) ∧
      sf.pc = pcAt ret ∧ (∀ r, EuclidKeep r → sf.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sf (bBase + 32 * (target * k)) (bBase + 32 * ((target + 1) * k)) ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = negRow Bmat target row c) := by
  have hrow_b := rowBuf_ok hmat ht
  obtain ⟨s1, r1, p1, m1, x13_1, g1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [rowNegCode_len]; decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, p2, m2, x14_2, g2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [rowNegCode_len]; decide) p1) p1 (by decide)
  obtain ⟨s3, r3, p3, m3, x15_3, g3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [rowNegCode_len]; decide) p2) p2 (by decide)
  let Inv : Nat → State → Prop := fun c st =>
    st.pc = pcAt (subBase + 3) ∧ st.getReg .x13 = pcAt ret ∧ st.getReg .x14 = BitVec.ofNat 64 (bBase + 32 * (target * k + c)) ∧
    st.getReg .x15 = BitVec.ofNat 64 (k - c) ∧ (∀ r, EuclidKeep r → st.getReg r = s0.getReg r) ∧
    (∀ row < k, ∀ col < k, getS st (bBase + 32 * (row * k + col)) 4 = if row = target ∧ col < c then -Bmat target col else Bmat row col)
  have h0 : Inv 0 s3 := ⟨p3, (g3 .x13 (by decide)).trans ((g2 .x13 (by decide)).trans (x13_1.trans hra)),
    (g3 .x14 (by decide)).trans (x14_2.trans ((g1 .x10 (by decide)).trans (by rw [Nat.add_zero]; exact hx10))),
    x15_3.trans ((g2 .x11 (by decide)).trans ((g1 .x11 (by decide)).trans (by rw [Nat.sub_zero]; exact hx11))),
    fun r hr => (g3 r (ek_ne hr).2.2.2.2.2.2.2.2.2.1).trans ((g2 r (ek_ne hr).2.2.2.2.2.2.2.2.1).trans (g1 r (ek_ne hr).2.2.2.2.2.2.2.1)),
    fun row hrow col hcol => by simp only [Nat.not_lt_zero, and_false, ↓reduceIte]; rw [getS_eq (m3.trans (m2.trans m1))]; exact hB_mem row hrow col hcol⟩
  have hstep : ∀ c st, c < k → Inv c st →
      ∃ st', GuardedRunsLe regions image st st' 60 60 ∧ MemOnlyIn st st' (bBase + 32 * (target * k)) (bBase + 32 * ((target + 1) * k)) ∧ Inv (c + 1) st' := by
    intro c st hc ⟨pcc, x13c, x14c, x15c, hkc, hBc⟩
    have hcb : BufOk regions image (bBase + 32 * (target * k + c)) 4 true := by
      simpa only [show bBase + 32 * (target * k) + 8 * (4 * c) = bBase + 32 * (target * k + c) by ring] using hrow_b.sub (off := 4 * c) (n := 4) (by omega)
    obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by rw [rowNegCode_len]; decide) pcc) pcc (by rw [x15c, getReg_x0]; exact bv64_ofNat_ne_of_ne (by omega) (by decide) (by omega))
    obtain ⟨t2, rt2, pt2, mt2, x10_2, gt2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by rw [rowNegCode_len]; decide) pt1) pt1 (by decide)
    obtain ⟨t3, rt3, pt3, mt3, x11_3, gt3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by rw [rowNegCode_len]; decide) pt2) pt2 (by decide)
    obtain ⟨t4, rt4, pt4, mt4, x12_4, gt4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by rw [rowNegCode_len]; decide) pt3) pt3 (by decide)
    obtain ⟨tn0, rjn, pn0, mn0, x1n0, gn0⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by rw [rowNegCode_len]; decide) pt4) pt4 (pcAt_jl_small (by omega) hB.hbNeg) (by decide)
    have hmn0 : tn0.mem = st.mem := mn0.trans (mt4.trans (mt3.trans (mt2.trans mt1)))
    obtain ⟨u1, rneg, pu1, gru1, hmu1, hmod_u1⟩ :=
      biNeg_spec hB.hNeg hcb hcb.toRead (Or.inl rfl) (by decide) (ret_lt_pow64_of_small (by omega)) pn0 x1n0
        ((gn0 .x10 (by decide)).trans ((gt4 .x10 (by decide)).trans ((gt3 .x10 (by decide)).trans (x10_2.trans ((gt1 .x14).trans x14c)))))
        ((gn0 .x11 (by decide)).trans ((gt4 .x11 (by decide)).trans (x11_3.trans ((gt2 .x14 (by decide)).trans ((gt1 .x14).trans x14c)))))
        ((gn0 .x12 (by decide)).trans (x12_4.trans (by decide)))
    obtain ⟨p1', rp1, pp1, mp1, x14p, gp1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by rw [rowNegCode_len]; decide) pu1) pu1 (by decide) ((gru1 .x14 (by decide)).trans ((gn0 .x14 (by decide)).trans ((gt4 .x14 (by decide)).trans ((gt3 .x14 (by decide)).trans ((gt2 .x14 (by decide)).trans ((gt1 .x14).trans x14c)))))) (by decide)
    obtain ⟨p2', rp2, pp2, mp2, x15p, gp2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [rowNegCode_len]; decide) pp1) pp1 (by decide)
    obtain ⟨sf, rp3, pp3, mp3, gp3⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by rw [rowNegCode_len]; decide) pp2) pp2 (pcAt_jl subBase (by omega) (by decide) (by decide))
    have hmsf : sf.mem = u1.mem := mp3.trans (mp2.trans mp1)
    have hcur_tn0 : getS tn0 (bBase + 32 * (target * k + c)) 4 = Bmat target c := by
      have h := hBc target ht c hc; simp only [lt_irrefl, and_false, ↓reduceIte] at h; rw [getS_eq hmn0]; exact h
    have hmem_c : MemOnlyIn st sf (bBase + 32 * (target * k + c)) (bBase + 32 * (target * k + c) + 32) := fun a ha hd => by rw [rdW_eq hmsf, hmu1 a ha (by omega), rdW_eq hmn0]
    refine ⟨sf, (((GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rjn)).thenDo rneg).thenDo (GuardedRunsLe.of_exact ((rp1.thenDo rp2).thenDo rp3))).mono (by omega) (by omega),
      hmem_c.mono (by omega) (by nlinarith), pp3,
      (gp3 .x13).trans ((gp2 .x13 (by decide)).trans ((gp1 .x13 (by decide)).trans ((gru1 .x13 (by decide)).trans ((gn0 .x13 (by decide)).trans ((gt4 .x13 (by decide)).trans ((gt3 .x13 (by decide)).trans ((gt2 .x13 (by decide)).trans ((gt1 .x13).trans x13c)))))))),
      (gp3 .x14).trans ((gp2 .x14 (by decide)).trans x14p),
      (gp3 .x15).trans (by rw [x15p, gp1 .x15 (by decide), gru1 .x15 (by decide), gn0 .x15 (by decide), gt4 .x15 (by decide), gt3 .x15 (by decide), gt2 .x15 (by decide), gt1 .x15, x15c, bv64_sub_one (by omega) (by omega), Nat.sub_sub]),
      fun r hr => (gp3 r).trans ((gp2 r (ek_ne hr).2.2.2.2.2.2.2.2.2.1).trans ((gp1 r (ek_ne hr).2.2.2.2.2.2.2.2.1).trans ((gru1 r (cs_isNT (ek_isCS hr))).trans ((gn0 r (ek_ne hr).1).trans ((gt4 r (ek_ne hr).2.2.2.2.2.2.1).trans ((gt3 r (ek_ne hr).2.2.2.2.2.1).trans ((gt2 r (ek_ne hr).2.2.2.2.1).trans ((gt1 r).trans (hkc r hr))))))))),
      fun row hrow col hcol => ?_⟩
    by_cases heq : row = target ∧ col = c
    · rcases heq with ⟨rfl, rfl⟩; simp only [Nat.lt_succ_self, and_self, ↓reduceIte]
      rw [getS_eq hmsf, getS_neg_of_biNeg hmod_u1 (by rw [hcur_tn0]; exact habs col hcol), hcur_tn0]
    · have hbr := (rowBuf_ok hmat hrow).lt_pow64
      have hne_i : row * k + col ≠ target * k + c := fun h => heq (rowCol_inj hcol hc h)
      rw [getS_congr (L := 4) fun j hj => hmem_c _ (by omega) (by omega), hBc row hrow col hcol]
      by_cases hrt : row = target
      · subst hrt; have : col ≠ c := fun h => heq ⟨rfl, h⟩; simp only [true_and, show (col < c + 1 ↔ col < c) by omega]
      · simp only [hrt, false_and]
  obtain ⟨sl, rloop, hmem_l, pcl, x13l, _, x15l, hkl, hBl⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b (bBase + 32 * (target * k)) (bBase + 32 * ((target + 1) * k))) (fun s => MemOnlyIn.refl s _ _) (fun _ _ _ => MemOnlyIn.trans) k hstep h0
  obtain ⟨se1, rbe, pce1, me1, ge1⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by rw [rowNegCode_len]; decide) pcl) pcl (by rw [x15l, Nat.sub_self, getReg_x0]) (pcAt_br subBase (by omega) (by decide) (by decide))
  obtain ⟨se2, rmv, pce2, me2, x1e2, ge2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [rowNegCode_len]; decide) pce1) pce1 (by decide)
  obtain ⟨sf, rret, pcf, mf, gf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by rw [rowNegCode_len]; decide) pce2) pce2 (x1e2.trans ((ge1 .x13).trans x13l)) hret
  refine ⟨sf, (((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rloop).thenDo (GuardedRunsLe.of_exact ((rbe.thenDo rmv).thenDo rret))).mono (by unfold cyRowNeg; omega) (by unfold cyRowNeg; omega),
    pcf, fun r hr => (gf r).trans ((ge2 r (ek_ne hr).1).trans ((ge1 r).trans (hkl r hr))),
    (MemOnlyIn.of_mem_eq (m3.trans (m2.trans m1)) _ _).trans (hmem_l.trans (MemOnlyIn.of_mem_eq (mf.trans (me2.trans me1)) _ _)),
    fun row hrow col hcol => by rw [getS_eq (mf.trans (me2.trans me1)), hBl row hrow col hcol]; unfold negRow; simp only [hcol, and_true]⟩

end EuclidInternal

end Submission.Step0
