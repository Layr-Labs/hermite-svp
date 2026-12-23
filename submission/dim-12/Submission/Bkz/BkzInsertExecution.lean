import Submission.Bkz.BkzPrimitives
import Submission.Bkz.BkzInsertHelpers
import Submission.Vendor.HexMatrix.Elementary

/-!
# RV64IM Execution Proof for BKZ Euclidean Insertion (`blk16..blk19`)

Proves exact correspondence between RV64IM execution of blocks 16–19 (`4637..5063 -> 337`)
on `bkzImage cfg` and the pure bottom-up pairwise Euclidean insertion `euclidInsert`
(matching `Submission.BkzMath.EuclideanInsert.euclideanInsert` identically), together with:
- Intermediate row-entry magnitude invariant (`|entry| ≤ max 1 (sweepSum s |z| s) * B0`),
  discharging `bkzBlock` (`capRow = 8`) and `basis` (`capacity = 2`) limb bounds automatically.
- Live-cell realization (`RealizesLive`) requiring ZERO pre-existing `Valid` assumption on
  unwritten `BkzCell`s at entry.
- Exact `DIVU`/`REMU` loop simulation by fuel induction.
- Preservation of `.constant[0..3]`, slots `0..2`, `x29`, `x30`, and exact spill of
  `bkzPersist[0..3] = [1, tour, pos + 1, 1]` before jumping to `REENTRY_INIT_IDX = 337`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.InsertExecution

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.InsertHelpers

private theorem mem_at {s t : State} (h : s.mem = t.mem) {addr : Word} :
    s.getMem addr = t.getMem addr :=
  congrArg (fun m => m addr) h

private theorem base_ne_bkz (c : Cell) (b : BkzCell) : AnyCell.base c ≠ .bkz b :=
  fun h => nomatch h

private theorem bkz_ne_base (b : BkzCell) (c : Cell) : AnyCell.bkz b ≠ .base c :=
  fun h => nomatch h

private theorem bkzCell_ne_of_kind {k1 k2 : BkzCellKind} {i1 i2 : Nat} (hk : k1 ≠ k2) :
    AnyCell.bkz ⟨k1, i1⟩ ≠ .bkz ⟨k2, i2⟩ :=
  fun h => hk (BkzCell.mk.inj (AnyCell.bkz.inj h)).1

private theorem bkzWord_ne_of_kind {k1 k2 : BkzWordKind} {i1 i2 : Nat} (hk : k1 ≠ k2) :
    BkzWord.mk k1 i1 ≠ ⟨k2, i2⟩ :=
  fun h => hk (BkzWord.mk.inj h).1

private theorem baseCell_ne_of_kind {k1 k2 : Kind} {i1 i2 : Nat} (hk : k1 ≠ k2) :
    AnyCell.base ⟨k1, i1⟩ ≠ .base ⟨k2, i2⟩ :=
  fun h => hk (Cell.mk.inj (AnyCell.base.inj h)).1

/-! ## Layout Size Bound Helpers (`totalScratchBytes < 2^33`) -/

theorem totalScratchBytes_lt (cfg : BkzConfig) (hβ : cfg.beta ≤ 128) :
    totalScratchBytes cfg + 16 < 2 ^ 33 := by
  have h1 : cfg.capW ≤ 20000 := Nat.min_le_left _ _
  have h2 : cfg.capP ≤ 26000 := Nat.min_le_left _ _
  have h3 : cfg.capC ≤ 450 := Nat.min_le_left _ _
  simp only [totalScratchBytes, BkzRegion.limit, BkzRegion.base, BkzRegion.ord, prefixBase,
    BkzRegion.ofOrd, BkzRegion.size, BkzRegion.count, BkzRegion.stride,
    BkzConfig.capRow, BkzConfig.capSmall, scratchBytes]
  have hm1 : (16 + 8 * cfg.capW) * cfg.beta ≤ (16 + 8 * 20000) * 128 :=
    Nat.mul_le_mul (by omega) hβ
  have hm2 : (16 + 8 * cfg.capP) * (cfg.beta + 1) ≤ (16 + 8 * 26000) * 129 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm3 : (16 + 8 * cfg.capC) * cfg.beta ≤ (16 + 8 * 450) * 128 :=
    Nat.mul_le_mul (by omega) hβ
  have hm4 : (16 + 8 * 8) * (cfg.beta * 128) ≤ 80 * (128 * 128) :=
    Nat.mul_le_mul le_rfl (Nat.mul_le_mul hβ le_rfl)
  omega

theorem bkzRegion_base_lt (cfg : BkzConfig) (hβ : cfg.beta ≤ 128) (r : BkzRegion) :
    r.base cfg + 16 < 2 ^ 33 := by
  have ht := totalScratchBytes_lt cfg hβ
  have he := r.extent cfg
  unfold BkzRegion.limit at he
  omega

theorem bkzCellKind_stride_lt (cfg : BkzConfig) (hβ : cfg.beta ≤ 128) (k : BkzCellKind) :
    k.stride cfg < 2 ^ 33 := by
  have h1 : cfg.capW ≤ 20000 := Nat.min_le_left _ _
  have h2 : cfg.capP ≤ 26000 := Nat.min_le_left _ _
  have h3 : cfg.capC ≤ 450 := Nat.min_le_left _ _
  cases k <;> dsimp only [BkzCellKind.stride, BkzCellKind.toRegion, BkzRegion.stride,
    BkzConfig.capRow, BkzConfig.capSmall] <;> omega

/-! ## Pure-Lean Bottom-Up Pairwise Euclidean Insertion Spec (1-to-1 with `EuclideanInsert`) -/

def euclidPairStep {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat) :
    Hex.Matrix Int k k × Nat × Nat :=
  if c = 0 then
    (b, a, 0)
  else
    let b1 := Hex.Matrix.rowSwap b i j
    let a1 := c
    let c1 := a
    if c1 = 0 then
      (b1, a1, 0)
    else
      let q := c1 / a1
      let r := c1 % a1
      (Hex.Matrix.rowAdd b1 j i (q : Int), a1, r)

def euclidPairLoop {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat) :
    Nat → Hex.Matrix Int k k × Nat × Nat
  | 0 => (b, a, c)
  | fuel + 1 =>
    if c = 0 then
      (b, a, 0)
    else
      let res := euclidPairStep b i j a c
      euclidPairLoop res.1 i j res.2.1 res.2.2 fuel

def negateNegRowsAux {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (z : Fin s → Int) : (m : Nat) → m ≤ s → Hex.Matrix Int k k → Hex.Matrix Int k k
  | 0, _, b => b
  | m + 1, hm, b =>
    let b' := negateNegRowsAux start hstop z m (by omega) b
    if z ⟨m, hm⟩ < 0 then
      Hex.Matrix.rowScale b' ⟨start + m, by omega⟩ (-1)
    else
      b'

def zAbs {s : Nat} (z : Fin s → Int) : Fin s → Nat :=
  fun u => (z u).natAbs

def euclidSweep {k s : Nat} (start : Nat) (hstop : start + s ≤ k) (fuelFn : Nat → Nat) :
    (j : Nat) → j < s → Hex.Matrix Int k k → (Fin s → Nat) →
    Hex.Matrix Int k k × (Fin s → Nat)
  | 0, _, b, z => (b, z)
  | j + 1, hj, b, z =>
    let iFin : Fin k := ⟨start + j, by omega⟩
    let jFin : Fin k := ⟨start + (j + 1), by omega⟩
    let a := z ⟨j, by omega⟩
    let c := z ⟨j + 1, hj⟩
    let res := euclidPairLoop b iFin jFin a c (fuelFn c)
    let z' : Fin s → Nat := fun u =>
      if u.val = j then res.2.1
      else if u.val = j + 1 then res.2.2
      else z u
    euclidSweep start hstop fuelFn j (by omega) res.1 z'

def euclidInsert {k : Nat} (fuelFn : Nat → Nat) (b : Hex.Matrix Int k k) (start stop : Nat)
    (z : Fin (stop - start) → Int) : Hex.Matrix Int k k :=
  if h : start < stop ∧ stop ≤ k then
    let s := stop - start
    have hstop : start + s ≤ k := by omega
    let b1 := negateNegRowsAux start hstop z s (le_refl s) b
    (euclidSweep start hstop fuelFn (s - 1) (by omega) b1 (zAbs z)).1
  else
    b

/-! ### Elementary `euclidPairLoop` Properties & Intermediate Row Entry Bound -/

theorem euclidPairLoop_zero {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a fuel : Nat) :
    euclidPairLoop b i j a 0 fuel = (b, a, 0) := by
  cases fuel <;> rfl

theorem euclidPairLoop_eq_of_zero {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k)
    (a c f1 f2 : Nat) (hle : f1 ≤ f2) (h0 : (euclidPairLoop b i j a c f1).2.2 = 0) :
    euclidPairLoop b i j a c f2 = euclidPairLoop b i j a c f1 := by
  induction f1 generalizing b a c f2 with
  | zero =>
    simp only [euclidPairLoop] at h0 ⊢
    subst h0
    exact euclidPairLoop_zero b i j a f2
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold euclidPairLoop at h0 ⊢
      split at h0
      · rename_i hc; simp [hc]
      · rename_i hc
        simp only [hc, ↓reduceIte]
        exact ih _ _ _ f2 (by omega) h0

theorem euclidPairLoop_two_step_halve {k : Nat} (b : Hex.Matrix Int k k)
    (i j : Fin k) (a c : Nat) :
    2 * (euclidPairLoop b i j a c 2).2.2 ≤ c := by
  unfold euclidPairLoop
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte, euclidPairStep]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]; unfold euclidPairLoop; simp
    · simp only [ha, ↓reduceIte]
      unfold euclidPairLoop
      by_cases hr : a % c = 0
      · simp [hr]
      · simp only [hr, ↓reduceIte, euclidPairStep, hc, ↓reduceIte]
        unfold euclidPairLoop
        have hlt : a % c < c := Nat.mod_lt a (Nat.pos_of_ne_zero hc)
        have hpos : 0 < a % c := Nat.pos_of_ne_zero hr
        by_cases hhalf : 2 * (a % c) ≤ c
        · have hrem : c % (a % c) < a % c := Nat.mod_lt c hpos
          dsimp only [euclidPairLoop]
          omega
        · have hsub : c - a % c < a % c := by omega
          have hmod : c % (a % c) = c - a % c := by
            rw [Nat.mod_eq_sub_mod (by omega : a % c ≤ c), Nat.mod_eq_of_lt hsub]
          dsimp only [euclidPairLoop]
          omega

theorem euclidPairLoop_bound_pow {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c m : Nat) :
    2 ^ m * (euclidPairLoop b i j a c (2 * m)).2.2 ≤ c := by
  induction m generalizing b a c with
  | zero => simp [euclidPairLoop]
  | succ m ih =>
    have hsplit : ∀ f1 f2 b' a' c',
        euclidPairLoop b' i j a' c' (f1 + f2) =
        let r := euclidPairLoop b' i j a' c' f1
        euclidPairLoop r.1 i j r.2.1 r.2.2 f2 := by
      intro f1
      induction f1 with
      | zero => intro f2 b' a' c'; simp [euclidPairLoop]
      | succ f1 ih1 =>
        intro f2 b' a' c'
        rw [Nat.succ_add]
        by_cases hc' : c' = 0
        · rw [hc', euclidPairLoop_zero, euclidPairLoop_zero, euclidPairLoop_zero]
        · simp only [euclidPairLoop, hc', ↓reduceIte]
          exact ih1 f2 (euclidPairStep b' i j a' c').1 (euclidPairStep b' i j a' c').2.1
            (euclidPairStep b' i j a' c').2.2
    have h2m : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [h2m, hsplit 2 (2 * m)]
    have h1 := euclidPairLoop_two_step_halve b i j a c
    have h2 := ih (euclidPairLoop b i j a c 2).1 (euclidPairLoop b i j a c 2).2.1
      (euclidPairLoop b i j a c 2).2.2
    rw [Nat.pow_succ]
    calc 2 ^ m * 2 * (euclidPairLoop (euclidPairLoop b i j a c 2).1 i j
            (euclidPairLoop b i j a c 2).2.1 (euclidPairLoop b i j a c 2).2.2 (2 * m)).2.2
        = 2 * (2 ^ m * (euclidPairLoop (euclidPairLoop b i j a c 2).1 i j
            (euclidPairLoop b i j a c 2).2.1 (euclidPairLoop b i j a c 2).2.2 (2 * m)).2.2) := by
          rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      _ ≤ 2 * (euclidPairLoop b i j a c 2).2.2 := Nat.mul_le_mul_left 2 h2
      _ ≤ c := h1

theorem euclidPairLoop_terminates_of_pow {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k)
    (a c m : Nat) (hpow : c < 2 ^ m) :
    (euclidPairLoop b i j a c (2 * m)).2.2 = 0 := by
  have h := euclidPairLoop_bound_pow b i j a c m
  by_contra hne
  have hpos : 1 ≤ (euclidPairLoop b i j a c (2 * m)).2.2 := Nat.pos_of_ne_zero hne
  have hge : 2 ^ m * 1 ≤ 2 ^ m * (euclidPairLoop b i j a c (2 * m)).2.2 := Nat.mul_le_mul_left _ hpos
  omega

def RowEntryLe {k : Nat} (b : Hex.Matrix Int k k) (r : Fin k) (B : Nat) : Prop :=
  ∀ col : Fin k, (b.row r)[col].natAbs ≤ B

theorem rowScale_neg_entry {k : Nat} (b : Hex.Matrix Int k k) (r i col : Fin k) :
    ((Hex.Matrix.rowScale b i (-1)).row r)[col] =
      if r = i then -((b.row r)[col]) else (b.row r)[col] := by
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_rowScale]
  split
  · rename_i h; subst h; rw [Hex.Matrix.getElem_row]; omega
  · rw [Hex.Matrix.getElem_row]

theorem rowSwap_entry {k : Nat} (b : Hex.Matrix Int k k) (i j r col : Fin k) :
    ((Hex.Matrix.rowSwap b i j).row r)[col] =
      if r = j then (b.row i)[col]
      else if r = i then (b.row j)[col]
      else (b.row r)[col] := by
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_rowSwap]
  split
  · rw [Hex.Matrix.getElem_row]
  · split <;> rw [Hex.Matrix.getElem_row]

theorem rowAdd_entry {k : Nat} (b : Hex.Matrix Int k k) (src dst r col : Fin k) (c : Int) :
    ((Hex.Matrix.rowAdd b src dst c).row r)[col] =
      if r = dst then (b.row dst)[col] + c * (b.row src)[col] else (b.row r)[col] := by
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_rowAdd]
  split
  · rename_i h; subst h; rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
  · rw [Hex.Matrix.getElem_row]

theorem rowAdd_zero_eq {k : Nat} (b : Hex.Matrix Int k k) (src dst : Fin k) :
    Hex.Matrix.rowAdd b src dst 0 = b := by
  apply Hex.Matrix.ext_getElem
  intro r col
  have h := rowAdd_entry b src dst r col 0
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row] at h
  by_cases heq : r = dst
  · subst heq; simpa using h
  · simpa [heq] using h

theorem negateNegRowsAux_entry {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (z : Fin s → Int) (m : Nat) (hm : m ≤ s) (b : Hex.Matrix Int k k) (r col : Fin k) :
    ((negateNegRowsAux start hstop z m hm b).row r)[col] =
      if h : start ≤ r.val ∧ r.val < start + m then
        if z ⟨r.val - start, by omega⟩ < 0 then -((b.row r)[col]) else (b.row r)[col]
      else (b.row r)[col] := by
  induction m with
  | zero =>
    have hnot : ¬ (start ≤ r.val ∧ r.val < start + 0) := by omega
    simp [negateNegRowsAux, hnot]
  | succ m ih =>
    unfold negateNegRowsAux
    have hmlt : m < s := by omega
    by_cases hneg : z ⟨m, hm⟩ < 0
    · simp only [hneg, ↓reduceIte]
      rw [rowScale_neg_entry, ih (by omega)]
      by_cases hrm : r.val = start + m
      · have hr_eq : r = ⟨start + m, by omega⟩ := Fin.ext hrm
        have hnot : ¬ (start ≤ r.val ∧ r.val < start + m) := by omega
        have hin : start ≤ r.val ∧ r.val < start + (m + 1) := by omega
        have hsub : (⟨r.val - start, by omega⟩ : Fin s) = ⟨m, hmlt⟩ := Fin.ext (by dsimp; omega)
        rw [if_pos hr_eq, dif_neg hnot, dif_pos hin, hsub, if_pos hneg]
      · have hne : r ≠ ⟨start + m, by omega⟩ := fun hv => hrm (congrArg Fin.val hv)
        simp only [hne, ↓reduceIte]
        by_cases h1 : start ≤ r.val ∧ r.val < start + m
        · have h2 : start ≤ r.val ∧ r.val < start + (m + 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
        · have h2 : ¬ (start ≤ r.val ∧ r.val < start + (m + 1)) := by omega
          simp only [h1, h2, ↓reduceDIte]
    · simp only [hneg, ↓reduceIte]
      rw [ih (by omega)]
      by_cases hrm : r.val = start + m
      · have hnot : ¬ (start ≤ r.val ∧ r.val < start + m) := by omega
        have hin : start ≤ r.val ∧ r.val < start + (m + 1) := by omega
        have hsub : (⟨r.val - start, by omega⟩ : Fin s) = ⟨m, hmlt⟩ := Fin.ext (by dsimp; omega)
        rw [dif_neg hnot, dif_pos hin, hsub, if_neg hneg]
      · by_cases h1 : start ≤ r.val ∧ r.val < start + m
        · have h2 : start ≤ r.val ∧ r.val < start + (m + 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
        · have h2 : ¬ (start ≤ r.val ∧ r.val < start + (m + 1)) := by omega
          simp only [h1, h2, ↓reduceDIte]

/-- Tight 2-row linear combination invariant for `euclidPairLoop`. -/
structure PairCombo {k : Nat} (b0 b : Hex.Matrix Int k k) (i j : Fin k) (a0 c0 a c : Nat) : Prop where
  other : ∀ r : Fin k, r ≠ i → r ≠ j → b.row r = b0.row r
  a_le : a ≤ max a0 c0
  c_le : c ≤ max a0 c0
  exists_pq : ∃ p1 q1 p2 q2 : Nat,
    a * p1 + c * p2 = a0 ∧ a * q1 + c * q2 = c0 ∧
    (∀ col : Fin k, (b.row i)[col] = (p1 : Int) * (b0.row i)[col] + (q1 : Int) * (b0.row j)[col]) ∧
    (∀ col : Fin k, (b.row j)[col] = (p2 : Int) * (b0.row i)[col] + (q2 : Int) * (b0.row j)[col]) ∧
    ((p1 = 1 ∧ q1 = 0) ∨ (p1 = 0 ∧ q1 = 1) ∨ (p1 ≤ a0 ∧ q1 ≤ c0)) ∧
    ((p2 = 1 ∧ q2 = 0) ∨ (p2 = 0 ∧ q2 = 1) ∨ (p2 ≤ a0 ∧ q2 ≤ c0))

theorem pairCombo_init {k : Nat} (b0 : Hex.Matrix Int k k) (i j : Fin k) (a0 c0 : Nat) :
    PairCombo b0 b0 i j a0 c0 a0 c0 :=
  ⟨fun _ _ _ => rfl, Nat.le_max_left _ _, Nat.le_max_right _ _,
   1, 0, 0, 1, by omega, by omega,
   fun _ => by omega, fun _ => by omega, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem pairCombo_step {k : Nat} {b0 b : Hex.Matrix Int k k} {i j : Fin k} (hne : i ≠ j)
    {a0 c0 a c : Nat} (hinv : PairCombo b0 b i j a0 c0 a c) :
    let res := euclidPairStep b i j a c
    PairCombo b0 res.1 i j a0 c0 res.2.1 res.2.2 := by
  dsimp only [euclidPairStep]
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]; exact hc ▸ hinv
  · simp only [hc, ↓reduceIte]
    obtain ⟨p1, q1, p2, q2, hp, hq, hri, hrj, h1, h2⟩ := hinv.exists_pq
    have hsw_other : ∀ r : Fin k, r ≠ i → r ≠ j → (Hex.Matrix.rowSwap b i j).row r = b0.row r := by
      intro r hri' hrj'
      apply _root_.Vector.ext; intro col hcol
      have h := rowSwap_entry b i j r ⟨col, hcol⟩
      simp only [hrj', hri', ↓reduceIte] at h
      exact h.trans (congrArg (fun v : _root_.Vector Int k => v[col]) (hinv.other r hri' hrj'))
    have hsw_i : ∀ col : Fin k, ((Hex.Matrix.rowSwap b i j).row i)[col] = (b.row j)[col] := fun col => by
      have h := rowSwap_entry b i j i col; simp only [hne, ↓reduceIte] at h; exact h
    have hsw_j : ∀ col : Fin k, ((Hex.Matrix.rowSwap b i j).row j)[col] = (b.row i)[col] := fun col => by
      have h := rowSwap_entry b i j j col; simp only [↓reduceIte] at h; exact h
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]
      rw [ha] at hp hq; simp only [Nat.zero_mul, Nat.zero_add] at hp hq
      refine ⟨hsw_other, hinv.c_le, by omega, p2, q2, p1, q1, by omega, by omega,
        fun col => (hsw_i col).trans (hrj col), fun col => (hsw_j col).trans (hri col), h2, h1⟩
    · simp only [ha, ↓reduceIte]
      let q := a / c
      let r := a % c
      have hdiv : c * q + r = a := Nat.div_add_mod a c
      have hcp : 1 ≤ c := Nat.pos_of_ne_zero hc
      have hrem_lt : r < c := Nat.mod_lt a hcp
      have hadd_other : ∀ row : Fin k, row ≠ i → row ≠ j →
          (Hex.Matrix.rowAdd (Hex.Matrix.rowSwap b i j) j i (q : Int)).row row = b0.row row := by
        intro row hri' hrj'
        apply _root_.Vector.ext; intro col hcol
        have h := rowAdd_entry (Hex.Matrix.rowSwap b i j) j i row ⟨col, hcol⟩ (q : Int)
        simp only [hri', ↓reduceIte] at h
        exact h.trans (congrArg (fun v : _root_.Vector Int k => v[col]) (hsw_other row hri' hrj'))
      have hp' : c * (p2 + q * p1) + r * p1 = a0 := by
        calc c * (p2 + q * p1) + r * p1 = (c * q + r) * p1 + c * p2 := by ring
          _ = a * p1 + c * p2 := by rw [hdiv]
          _ = a0 := hp
      have hq' : c * (q2 + q * q1) + r * q1 = c0 := by
        calc c * (q2 + q * q1) + r * q1 = (c * q + r) * q1 + c * q2 := by ring
          _ = a * q1 + c * q2 := by rw [hdiv]
          _ = c0 := hq
      have hp'_le : p2 + q * p1 ≤ a0 := by
        have hle : 1 * (p2 + q * p1) ≤ c * (p2 + q * p1) := Nat.mul_le_mul_right _ hcp
        omega
      have hq'_le : q2 + q * q1 ≤ c0 := by
        have hle : 1 * (q2 + q * q1) ≤ c * (q2 + q * q1) := Nat.mul_le_mul_right _ hcp
        omega
      refine ⟨hadd_other, hinv.c_le, le_trans (Nat.le_of_lt hrem_lt) hinv.c_le,
        p2 + q * p1, q2 + q * q1, p1, q1, hp', hq', ?_, ?_, Or.inr (Or.inr ⟨hp'_le, hq'_le⟩), h1⟩
      · intro col
        have h := rowAdd_entry (Hex.Matrix.rowSwap b i j) j i i col (q : Int)
        simp only [↓reduceIte, hsw_i col, hsw_j col, hrj col, hri col] at h
        rw [h]; push_cast; ring
      · intro col
        have h := rowAdd_entry (Hex.Matrix.rowSwap b i j) j i j col (q : Int)
        simp only [hne.symm, ↓reduceIte, hsw_j col, hri col] at h
        exact h

theorem pairCombo_loop {k : Nat} {b0 b : Hex.Matrix Int k k} {i j : Fin k} (hne : i ≠ j)
    {a0 c0 a c : Nat} (hinv : PairCombo b0 b i j a0 c0 a c) (fuel : Nat) :
    let res := euclidPairLoop b i j a c fuel
    PairCombo b0 res.1 i j a0 c0 res.2.1 res.2.2 := by
  induction fuel generalizing b a c with
  | zero => exact hinv
  | succ fuel ih =>
    unfold euclidPairLoop
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]; exact hc ▸ hinv
    · simp only [hc, ↓reduceIte]
      exact ih (pairCombo_step hne hinv)

def sweepSum (s : Nat) (z : Fin s → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sweepSum s z m + (if h : m < s then z ⟨m, h⟩ else 0)

theorem sweepSum_mono (s : Nat) (z : Fin s → Nat) {a b : Nat} (h : a ≤ b) :
    sweepSum s z a ≤ sweepSum s z b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => dsimp only [sweepSum]; omega

theorem le_sweepSum {s : Nat} (z : Fin s → Nat) (u : Fin s) :
    z u ≤ sweepSum s z s := by
  have h1 : z u ≤ sweepSum s z (u.val + 1) := by
    rw [sweepSum]
    simp only [u.isLt, ↓reduceDIte, Fin.eta]
    omega
  exact le_trans h1 (sweepSum_mono s z u.isLt)

structure SweepEntryInv {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (b0 b : Hex.Matrix Int k k) (z0 z : Fin s → Nat) (j : Nat) (hj : j < s) (B0 : Nat) : Prop where
  outer_eq : ∀ r : Fin k, r.val < start ∨ start + s ≤ r.val → b.row r = b0.row r
  untouched : ∀ u : Fin s, u.val < j →
    b.row ⟨start + u.val, by omega⟩ = b0.row ⟨start + u.val, by omega⟩ ∧ z u = z0 u
  tail_zero : ∀ u : Fin s, j < u.val → z u = 0
  active_le : z ⟨j, hj⟩ ≤ sweepSum s z0 s
  all_bound : ∀ u : Fin s, RowEntryLe b ⟨start + u.val, by omega⟩ (max 1 (sweepSum s z0 s) * B0)
  active_scale :
    ∃ (C : Fin s → Nat),
      (∀ t : Fin s, t.val < j → C t = 0) ∧
      (∀ col : Fin k, (b.row ⟨start + j, by omega⟩)[col] =
        Fin.foldl s (fun acc t => acc + (C t : Int) * (b0.row ⟨start + t.val, by omega⟩)[col]) 0) ∧
      (∀ t : Fin s, z ⟨j, hj⟩ * C t ≤ z0 t)

private theorem foldl_natAbs_le {s : Nat} (f : Fin s → Int) (g : Fin s → Nat)
    (h : ∀ t : Fin s, (f t).natAbs ≤ g t) :
    (Fin.foldl s (fun acc t => acc + f t) 0).natAbs ≤ Fin.foldl s (fun acc t => acc + g t) 0 := by
  have hgen : ∀ (m : Nat) (hm : m ≤ s) (a : Int) (b : Nat), a.natAbs ≤ b →
      (Fin.foldl m (fun acc (t : Fin m) => acc + f ⟨t.val, by omega⟩) a).natAbs ≤
        Fin.foldl m (fun acc (t : Fin m) => acc + g ⟨t.val, by omega⟩) b := by
    intro m
    induction m with
    | zero => intro _ a b hab; simpa [Fin.foldl_zero] using hab
    | succ m ih =>
      intro hm a b hab
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hmlt : m < s := by omega
      have h1 := Int.natAbs_add_le (Fin.foldl m (fun acc (t : Fin m) => acc + f ⟨t.val, by omega⟩) a)
        (f ⟨m, hmlt⟩)
      have h2 := ih (by omega) a b hab
      have h3 := h ⟨m, hmlt⟩
      omega
  exact hgen s le_rfl 0 0 (by omega)

private theorem foldl_add_mul {s : Nat} (p q : Int) (f g : Fin s → Int) :
    p * Fin.foldl s (fun acc t => acc + f t) 0 + q * Fin.foldl s (fun acc t => acc + g t) 0 =
      Fin.foldl s (fun acc t => acc + (p * f t + q * g t)) 0 := by
  have hgen : ∀ (m : Nat) (hm : m ≤ s),
      p * Fin.foldl m (fun acc (t : Fin m) => acc + f ⟨t.val, by omega⟩) 0 +
        q * Fin.foldl m (fun acc (t : Fin m) => acc + g ⟨t.val, by omega⟩) 0 =
      Fin.foldl m (fun acc (t : Fin m) => acc + (p * f ⟨t.val, by omega⟩ + q * g ⟨t.val, by omega⟩)) 0 := by
    intro m
    induction m with
    | zero => intro _; simp [Fin.foldl_zero]
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega)]
      ring
  exact hgen s le_rfl

private theorem foldl_nat_le_sweepSum {s : Nat} (C z0 : Fin s → Nat) (hle : ∀ t : Fin s, C t ≤ z0 t) :
    Fin.foldl s (fun acc t => acc + C t) 0 ≤ sweepSum s z0 s := by
  have hgen : ∀ (m : Nat) (hm : m ≤ s),
      Fin.foldl m (fun acc (t : Fin m) => acc + C ⟨t.val, by omega⟩) 0 ≤ sweepSum s z0 m := by
    intro m
    induction m with
    | zero => intro _; simp [Fin.foldl_zero, sweepSum]
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last, sweepSum]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hmlt : m < s := by omega
      simp only [hmlt, ↓reduceDIte]
      have h1 := ih (by omega)
      have h2 := hle ⟨m, hmlt⟩
      omega
  exact hgen s le_rfl

private theorem foldl_mul_right {s : Nat} (C : Fin s → Nat) (B0 : Nat) :
    Fin.foldl s (fun acc t => acc + C t * B0) 0 = Fin.foldl s (fun acc t => acc + C t) 0 * B0 := by
  have hgen : ∀ (m : Nat) (hm : m ≤ s),
      Fin.foldl m (fun acc (t : Fin m) => acc + C ⟨t.val, by omega⟩ * B0) 0 =
        Fin.foldl m (fun acc (t : Fin m) => acc + C ⟨t.val, by omega⟩) 0 * B0 := by
    intro m
    induction m with
    | zero => intro _; simp [Fin.foldl_zero]
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), Nat.add_mul]
  exact hgen s le_rfl

private theorem foldl_delta {s : Nat} (u : Fin s) (x : Fin s → Int) :
    Fin.foldl s (fun acc t => acc + ((if t.val = u.val then (1 : Nat) else 0 : Nat) : Int) * x t) 0 = x u := by
  have hgen : ∀ (m : Nat) (hm : m ≤ s),
      Fin.foldl m (fun acc (t : Fin m) =>
        acc + ((if t.val = u.val then (1 : Nat) else 0 : Nat) : Int) * x ⟨t.val, by omega⟩) 0 =
      if u.val < m then x u else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [Fin.foldl_zero]
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hlt : u.val < m
      · have hne : m ≠ u.val := by omega
        have hlt' : u.val < m + 1 := by omega
        simp [hlt, hne, hlt']
      · by_cases heq : m = u.val
        · have hlt' : u.val < m + 1 := by omega
          have hfin : (⟨m, by omega⟩ : Fin s) = u := Fin.ext heq
          simp [hlt, heq, hlt', hfin]
        · have hlt' : ¬ u.val < m + 1 := by omega
          simp [hlt, heq, hlt']
  have h := hgen s le_rfl
  simpa [u.isLt] using h

private theorem foldl_congr {s : Nat} (f g : Fin s → Int) (h : ∀ t : Fin s, f t = g t) :
    Fin.foldl s (fun acc t => acc + f t) 0 = Fin.foldl s (fun acc t => acc + g t) 0 := by
  have hgen : ∀ (m : Nat) (hm : m ≤ s),
      Fin.foldl m (fun acc (t : Fin m) => acc + f ⟨t.val, by omega⟩) 0 =
      Fin.foldl m (fun acc (t : Fin m) => acc + g ⟨t.val, by omega⟩) 0 := by
    intro m
    induction m with
    | zero => intro _; simp [Fin.foldl_zero]
    | succ m ih =>
      intro hm
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), h ⟨m, by omega⟩]
  exact hgen s le_rfl

theorem sweepEntryInv_init {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (b0 : Hex.Matrix Int k k) (z0 : Fin s → Nat) (hs : 0 < s) (B0 : Nat)
    (hB0 : ∀ u : Fin s, RowEntryLe b0 ⟨start + u.val, by omega⟩ B0) :
    SweepEntryInv start hstop b0 b0 z0 z0 (s - 1) (by omega) B0 := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun u hu => by omega,
    le_sweepSum z0 ⟨s - 1, by omega⟩, ?_, ?_⟩
  · intro u col
    have h1 := hB0 u col
    have h2 : B0 ≤ max 1 (sweepSum s z0 s) * B0 := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right B0 (Nat.le_max_left 1 (sweepSum s z0 s))
    omega
  · refine ⟨fun t => if t.val = s - 1 then 1 else 0, fun t ht => by simp [Nat.ne_of_lt ht], ?_, ?_⟩
    · intro col
      exact (foldl_delta ⟨s - 1, by omega⟩ (fun t => (b0.row ⟨start + t.val, by omega⟩)[col])).symm
    · intro t
      by_cases ht : t.val = s - 1
      · have hfin : t = ⟨s - 1, by omega⟩ := Fin.ext ht
        simp only [ht, ↓reduceIte, Nat.mul_one, hfin, le_refl]
      · simp [ht]

/-- Every intermediate state of `euclidPairLoop` satisfies the global entry bound
`max 1 (sweepSum s z0 s) * B0` on both active rows, AND when `cCur = 0`, produces the next
`active_scale` witness `C'` supported on `[j, s)`. -/
theorem pairCombo_sweep_bound {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    {b0 bInit bCur : Hex.Matrix Int k k} {z0 : Fin s → Nat} {j : Nat} (hj : j + 1 < s)
    {B0 a0 c0 aCur cCur : Nat}
    (hB0 : ∀ u : Fin s, RowEntryLe b0 ⟨start + u.val, by omega⟩ B0)
    (hRowI : bInit.row ⟨start + j, by omega⟩ = b0.row ⟨start + j, by omega⟩)
    (hRowJ_le : RowEntryLe bInit ⟨start + (j + 1), by omega⟩ (max 1 (sweepSum s z0 s) * B0))
    (ha0 : a0 = z0 ⟨j, by omega⟩)
    (hC : ∃ C : Fin s → Nat,
      (∀ t : Fin s, t.val < j + 1 → C t = 0) ∧
      (∀ col : Fin k, (bInit.row ⟨start + (j + 1), by omega⟩)[col] =
        Fin.foldl s (fun acc t => acc + (C t : Int) * (b0.row ⟨start + t.val, by omega⟩)[col]) 0) ∧
      (∀ t : Fin s, c0 * C t ≤ z0 t))
    (hPC : PairCombo bInit bCur ⟨start + j, by omega⟩ ⟨start + (j + 1), by omega⟩ a0 c0 aCur cCur) :
    RowEntryLe bCur ⟨start + j, by omega⟩ (max 1 (sweepSum s z0 s) * B0) ∧
    RowEntryLe bCur ⟨start + (j + 1), by omega⟩ (max 1 (sweepSum s z0 s) * B0) ∧
    (cCur = 0 →
      ∃ C' : Fin s → Nat,
        (∀ t : Fin s, t.val < j → C' t = 0) ∧
        (∀ col : Fin k, (bCur.row ⟨start + j, by omega⟩)[col] =
          Fin.foldl s (fun acc t => acc + (C' t : Int) * (b0.row ⟨start + t.val, by omega⟩)[col]) 0) ∧
        (∀ t : Fin s, aCur * C' t ≤ z0 t)) := by
  obtain ⟨C, hC_supp, hC_row, hC_scale⟩ := hC
  obtain ⟨p1, q1, p2, q2, hp, hq, hri, hrj, h1, h2⟩ := hPC.exists_pq
  have hRowI_fold : ∀ col : Fin k,
      (bInit.row ⟨start + j, by omega⟩)[col] =
        Fin.foldl s (fun acc t =>
          acc + ((if t.val = j then (1 : Nat) else 0 : Nat) : Int) *
            (b0.row ⟨start + t.val, by omega⟩)[col]) 0 := fun col => by
    rw [hRowI, foldl_delta ⟨j, by omega⟩ (fun t => (b0.row ⟨start + t.val, by omega⟩)[col])]
  have hbound_pq : ∀ (p q : Nat),
      ((p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p ≤ a0 ∧ q ≤ c0)) →
      ∀ col : Fin k,
        ((p : Int) * (bInit.row ⟨start + j, by omega⟩)[col] +
         (q : Int) * (bInit.row ⟨start + (j + 1), by omega⟩)[col]).natAbs ≤
        max 1 (sweepSum s z0 s) * B0 := by
    intro p q hpq col
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hple, hqle⟩
    · simp only [Nat.cast_one, Int.one_mul, Nat.cast_zero, Int.zero_mul, Int.add_zero, hRowI]
      have h1' := hB0 ⟨j, by omega⟩ col
      have h2' : B0 ≤ max 1 (sweepSum s z0 s) * B0 := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right B0 (Nat.le_max_left 1 (sweepSum s z0 s))
      exact le_trans h1' h2'
    · simp only [Nat.cast_zero, Int.zero_mul, Nat.cast_one, Int.one_mul, Int.zero_add]
      exact hRowJ_le col
    · let D : Fin s → Nat := fun t => p * (if t.val = j then 1 else 0) + q * C t
      have hD_le : ∀ t : Fin s, D t ≤ z0 t := by
        intro t
        dsimp only [D]
        by_cases htj : t.val = j
        · have hCj : C t = 0 := hC_supp t (by omega)
          have htfin : t = ⟨j, by omega⟩ := Fin.ext htj
          rw [hCj, htj]; simp only [↓reduceIte, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
          rw [htfin]; omega
        · simp only [htj, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
          exact le_trans (Nat.mul_le_mul_right (C t) hqle) (hC_scale t)
      have heq : (p : Int) * (bInit.row ⟨start + j, by omega⟩)[col] +
          (q : Int) * (bInit.row ⟨start + (j + 1), by omega⟩)[col] =
          Fin.foldl s (fun acc t => acc + (D t : Int) * (b0.row ⟨start + t.val, by omega⟩)[col]) 0 := by
        rw [hRowI_fold col, hC_row col, foldl_add_mul]
        apply foldl_congr; intro t
        dsimp only [D]; push_cast; ring
      rw [heq]
      have habs := foldl_natAbs_le (fun t => (D t : Int) * (b0.row ⟨start + t.val, by omega⟩)[col])
        (fun t => D t * B0) (fun t => by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left (D t) (hB0 t col))
      rw [foldl_mul_right] at habs
      have hsum := foldl_nat_le_sweepSum D z0 hD_le
      have hm := Nat.mul_le_mul_right B0 (le_trans hsum (Nat.le_max_right 1 _))
      omega
  refine ⟨fun col => by rw [hri col]; exact hbound_pq p1 q1 h1 col,
          fun col => by rw [hrj col]; exact hbound_pq p2 q2 h2 col, ?_⟩
  intro hc0
  subst hc0
  simp only [Nat.zero_mul, Nat.add_zero] at hp hq
  let C' : Fin s → Nat := fun t => p1 * (if t.val = j then 1 else 0) + q1 * C t
  refine ⟨C', ?_, ?_, ?_⟩
  · intro t ht
    dsimp only [C']
    have hne : t.val ≠ j := by omega
    have hCt : C t = 0 := hC_supp t (by omega)
    simp [hne, hCt]
  · intro col
    rw [hri col, hRowI_fold col, hC_row col, foldl_add_mul]
    apply foldl_congr; intro t
    dsimp only [C']; push_cast; ring
  · intro t
    dsimp only [C']
    by_cases htj : t.val = j
    · have hCj : C t = 0 := hC_supp t (by omega)
      have htfin : t = ⟨j, by omega⟩ := Fin.ext htj
      rw [hCj, htj]; simp only [↓reduceIte, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      rw [hp, ha0, htfin]
    · simp only [htj, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
      rw [← Nat.mul_assoc, hq]
      exact hC_scale t

/-! ## Helper: Pure ALU Single-Step Lemma & `flipSignX20_at` -/

def isPureAlu : Instr → Bool
  | .ADDI .. | .ADD .. | .SUB .. | .SLLI .. | .SRLI .. | .SRAI ..
  | .XORI .. | .ORI .. | .ANDI .. | .XOR .. | .OR .. | .AND ..
  | .SLTU .. | .SLT .. | .MUL .. | .DIVU .. | .REMU .. => true
  | _ => false

theorem alu_step_at {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (op : Instr) (hpure : isPureAlu op = true)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base op))
    (s : State) (hpc : s.pc = pcAt idx) :
    let t := execInstrBr s op
    Cps whole regions s t 1 (instructionCycles (.base op)) ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem := by
  have hall : instructionMemoryAllowed regions whole s (.base op) = true := by
    cases op <;> simp [isPureAlu] at hpure <;> cases regions <;> rfl
  have hord : ordinaryStep s (.base op) = some (execInstrBr s op) := by
    cases op <;> simp [isPureAlu] at hpure <;> rfl
  have hcps := step_at hb op hcode s hpc hall hord
  have hpc_next : (execInstrBr s op).pc = pcAt (idx + 1) := by
    have hadv : (execInstrBr s op).pc = s.pc + 4 := by
      cases op <;> simp [isPureAlu] at hpure <;> rfl
    rw [hadv, hpc]; exact pc_add idx 1
  have hmem : (execInstrBr s op).mem = s.mem := by
    cases op <;> simp [isPureAlu] at hpure <;> simp only [execInstrBr, setPC_mem, setReg_mem]
  exact ⟨hcps, hpc_next, hmem⟩

/-- Instructions `4704..4712` inside `blk16_insertCopyNeg`: negates `AnyCell` pointed to by `x20`
in-place (`0` stays canonical `0`, nonzero flips sign bit `0 ↔ 1`). -/
theorem flipSignX20_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hcode1 : CodeSlice (bkzImage cfg) 4704
      [.LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4])
    (hcode2 : CodeSlice (bkzImage cfg) 4708 (gateNe .x3 .x0 4708 IDX_IN_COL_TAIL))
    (hcode3 : CodeSlice (bkzImage cfg) 4710 [.LD .x2 .x20 (-8), .XORI .x2 .x2 1, .SD .x20 .x2 (-8)])
    (s : State) (hpc : s.pc = pcAt 4704)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hlive : anyLive live ac) (hptr : s.getReg .x20 = ac.pointer cfg heap) :
    ∃ t steps,
      Cps (bkzImage cfg) regions s t steps steps ∧
      steps ≤ 9 ∧
      t.pc = pcAt IDX_IN_COL_TAIL ∧
      RealizesLive cfg t heap live (updateMap cells ac (-cells ac)) words ∧
      ControlFrame s t heap ∧
      t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x30 = s.getReg .x30 := by
  have hm16 : ac.pointer cfg heap + signExtend12 (-16 : BitVec 12) = ac.pointer cfg heap - 16 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have hm8 : ac.pointer cfg heap + signExtend12 (-8 : BitVec 12) = ac.pointer cfg heap - 8 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have hm0 : ac.pointer cfg heap + signExtend12 (0 : BitVec 12) = atOffset (ac.pointer cfg heap) 0 := by
    simp [signExtend12, atOffset]
  have hm1 : ∀ w : Word, w + signExtend12 (-1 : BitVec 12) = w - 1 := fun w => by
    rw [BitVec.sub_eq_add_neg]; rfl
  have h0 := load_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4704) (by omega)
    .x3 .x20 (-16) hcode1.head s hpc (by rw [hptr, hm16]; exact acc.anyCell_length ac hp)
  let s1 := execInstrBr s (.LD .x3 .x20 (-16))
  have hs1_pc : s1.pc = pcAt 4705 := by change s.pc + 4 = _; rw [hpc]; exact pc_add 4704 1
  have hs1_mem : s1.mem = s.mem := by simp [s1, execInstrBr]
  have hs1_20 : s1.getReg .x20 = ac.pointer cfg heap := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x20)]; exact hptr
  have hs1_29 : s1.getReg .x29 = s.getReg .x29 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x29)]
  have hs1_30 : s1.getReg .x30 = s.getReg .x30 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x30)]
  have hs1_3 : s1.getReg .x3 = s.getMem (ac.pointer cfg heap - 16) := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x3 ≠ .x0), hptr, hm16]
  have h1 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4705) (by omega)
    (.ADDI .x3 .x3 (-1)) rfl hcode1.tail.head s1 hs1_pc
  let s2 := execInstrBr s1 (.ADDI .x3 .x3 (-1))
  have hs2_20 : s2.getReg .x20 = ac.pointer cfg heap := by
    simp only [s2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x20)]; exact hs1_20
  have hs2_29 : s2.getReg .x29 = s.getReg .x29 := by
    simp only [s2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x29)]; exact hs1_29
  have hs2_30 : s2.getReg .x30 = s.getReg .x30 := by
    simp only [s2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x30)]; exact hs1_30
  have hs2_3 : s2.getReg .x3 = s.getMem (ac.pointer cfg heap - 16) - 1 := by
    simp only [s2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x3 ≠ .x0), hs1_3, hm1]
  have h2 := load_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4706) (by omega)
    .x4 .x20 0 (hcode1.tail.tail.of_eq (by omega)).head s2 h1.2.1
    (by rw [hs2_20, hm0]; exact acc.anyCell_digit ac hp 0 (ac.capacity_pos cfg))
  let s3 := execInstrBr s2 (.LD .x4 .x20 0)
  have hs3_pc : s3.pc = pcAt 4707 := by change s2.pc + 4 = _; rw [h1.2.1]; exact pc_add 4706 1
  have hs3_mem : s3.mem = s.mem := by simp only [s3, execInstrBr, setPC_mem, setReg_mem]; exact h1.2.2.trans hs1_mem
  have hs3_20 : s3.getReg .x20 = ac.pointer cfg heap := by
    simp only [s3, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x20)]; exact hs2_20
  have hs3_29 : s3.getReg .x29 = s.getReg .x29 := by
    simp only [s3, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x29)]; exact hs2_29
  have hs3_30 : s3.getReg .x30 = s.getReg .x30 := by
    simp only [s3, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x30)]; exact hs2_30
  have hs3_3 : s3.getReg .x3 = s.getMem (ac.pointer cfg heap - 16) - 1 := by
    simp only [s3, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x3)]; exact hs2_3
  have hs3_4 : s3.getReg .x4 = s.getMem (ac.pointer cfg heap) := by
    simp only [s3, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0), hs2_20,
      show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    exact mem_at (h1.2.2.trans hs1_mem)
  have h3 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4707) (by omega)
    (.OR .x3 .x3 .x4) rfl (hcode1.tail.tail.tail.of_eq (by omega)).head s3 hs3_pc
  let s4 := execInstrBr s3 (.OR .x3 .x3 .x4)
  have hs4_mem : s4.mem = s.mem := h3.2.2.trans hs3_mem
  have hs4_20 : s4.getReg .x20 = ac.pointer cfg heap := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x20)]; exact hs3_20
  have hs4_29 : s4.getReg .x29 = s.getReg .x29 := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x29)]; exact hs3_29
  have hs4_30 : s4.getReg .x30 = s.getReg .x30 := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x30)]; exact hs3_30
  have hs4_3 : s4.getReg .x3 = CellNegative64.marker s (ac.pointer cfg heap) := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x3 ≠ .x0), hs3_3, hs3_4, CellNegative64.marker]
  have hpref : Cps (bkzImage cfg) regions s s4 4 4 := ((h0.trans h1.1).trans h2).trans h3.1
  obtain ⟨s5, gs, hgcps, hgst, hgpc, hgmem, hgreg⟩ :=
    gateNe_at (whole := bkzImage cfg) (regions := regions) (cur := 4708) (tgt := IDX_IN_COL_TAIL)
      (by omega) (by unfold IDX_IN_COL_TAIL; omega) .x3 .x0 hcode2 s4 h3.2.1
  have hvalid := (realizes.cellValid ac hp hlive).1
  have hcv := (realizes.cellValid ac hp hlive).2
  have hzeroIff := CellNegative64.marker_zero s (ac.pointer cfg heap) (ac.capacity cfg) hvalid
  have hs4_0 : s4.getReg .x0 = 0#64 := rfl
  by_cases hmzero : CellNegative64.marker s (ac.pointer cfg heap) = 0#64
  · have hne_false : ¬ (s4.getReg .x3 ≠ s4.getReg .x0) := by rw [hs4_3, hs4_0]; exact not_not.mpr hmzero
    simp only [hne_false, ↓reduceIte] at hgst hgpc
    subst hgst
    have hval0 : cells ac = 0 := by
      rw [← hcv, Digit32Cell.value, Digit32Cell.signedValue, hzeroIff.mp hmzero]
      cases Digit32Cell.sign s (ac.pointer cfg heap) <;> rfl
    have hupd : updateMap cells ac (-cells ac) = cells := by
      funext x; unfold updateMap; split
      · rename_i hx; subst hx; rw [hval0]; rfl
      · rfl
    refine ⟨s5, 6, hpref.trans hgcps, by omega, hgpc,
      by rw [hupd]; exact realizes.of_mem_eq (hgmem.trans hs4_mem),
      CellControl64.of_memory (hgmem.trans hs4_mem),
      (hgreg .x29).trans hs4_29, (hgreg .x30).trans hs4_30⟩
  · have hne_true : s4.getReg .x3 ≠ s4.getReg .x0 := by rw [hs4_3, hs4_0]; exact hmzero
    rw [if_pos hne_true] at hgst hgpc
    subst hgst
    have hs5_pc : s5.pc = pcAt 4710 := hgpc
    have hs5_mem : s5.mem = s.mem := hgmem.trans hs4_mem
    have hs5_20 : s5.getReg .x20 = ac.pointer cfg heap := (hgreg .x20).trans hs4_20
    have hs5_29 : s5.getReg .x29 = s.getReg .x29 := (hgreg .x29).trans hs4_29
    have hs5_30 : s5.getReg .x30 = s.getReg .x30 := (hgreg .x30).trans hs4_30
    have h5 := load_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4710) (by omega)
      .x2 .x20 (-8) hcode3.head s5 hs5_pc (by rw [hs5_20, hm8]; exact acc.anyCell_sign ac hp)
    let s6 := execInstrBr s5 (.LD .x2 .x20 (-8))
    have hs6_pc : s6.pc = pcAt 4711 := by change s5.pc + 4 = _; rw [hs5_pc]; exact pc_add 4710 1
    have hs6_mem : s6.mem = s.mem := by simp only [s6, execInstrBr, setPC_mem, setReg_mem]; exact hs5_mem
    have hs6_20 : s6.getReg .x20 = ac.pointer cfg heap := by
      simp only [s6, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x20)]; exact hs5_20
    have hs6_29 : s6.getReg .x29 = s.getReg .x29 := by
      simp only [s6, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x29)]; exact hs5_29
    have hs6_30 : s6.getReg .x30 = s.getReg .x30 := by
      simp only [s6, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x30)]; exact hs5_30
    have hs6_2 : s6.getReg .x2 = s.getMem (ac.pointer cfg heap - 8) := by
      simp only [s6, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ .x0), hs5_20, hm8]
      exact mem_at hs5_mem
    have h6 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4711) (by omega)
      (.XORI .x2 .x2 1) rfl hcode3.tail.head s6 hs6_pc
    let s7 := execInstrBr s6 (.XORI .x2 .x2 1)
    have hs7_mem : s7.mem = s.mem := h6.2.2.trans hs6_mem
    have hs7_20 : s7.getReg .x20 = ac.pointer cfg heap := by
      simp only [s7, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x20)]; exact hs6_20
    have hs7_29 : s7.getReg .x29 = s.getReg .x29 := by
      simp only [s7, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x29)]; exact hs6_29
    have hs7_30 : s7.getReg .x30 = s.getReg .x30 := by
      simp only [s7, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x30)]; exact hs6_30
    have hs7_2 : s7.getReg .x2 = s.getMem (ac.pointer cfg heap - 8) ^^^ 1#64 := by
      simp only [s7, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ .x0), hs6_2,
        show signExtend12 (1 : BitVec 12) = 1#64 from rfl]
    have h7 := store_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4712) (by omega)
      .x20 .x2 (-8) (hcode3.tail.tail.of_eq (by omega)).head s7 h6.2.1
      (by rw [hs7_20, hm8]; exact acc.anyCell_sign ac hp)
    let s8 := execInstrBr s7 (.SD .x20 .x2 (-8))
    have hs8_pc : s8.pc = pcAt IDX_IN_COL_TAIL := by
      change s7.pc + 4 = pcAt 4713; rw [h6.2.1]; exact pc_add 4712 1
    have hframe_addr : ∀ addr, addr ≠ ac.pointer cfg heap - 8 → s8.getMem addr = s.getMem addr := by
      intro addr hne
      simp only [s8, execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem,
        hs7_20, hm8]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun m => m addr) hs7_mem
    have hsign_new : s8.getMem (ac.pointer cfg heap - 8) = s.getMem (ac.pointer cfg heap - 8) ^^^ 1#64 := by
      simp only [s8, execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem,
        hs7_20, hm8, beq_self_eq_true, ↓reduceIte, hs7_2]
    have hlen_eq : Digit32Cell.usedLength s8 (ac.pointer cfg heap) = Digit32Cell.usedLength s (ac.pointer cfg heap) := by
      unfold Digit32Cell.usedLength
      rw [hframe_addr (ac.pointer cfg heap - 16) (by
        rw [← ac.length_address cfg heap, ← ac.sign_address cfg heap]
        intro heq; have hnat := congrArg BitVec.toNat heq
        rw [ac.word_nat cfg heap hp acc.space 0 (by omega),
            ac.word_nat cfg heap hp acc.space 1 (by omega)] at hnat; omega)]
    have hwords_eq : Digit32Cell.words s8 (ac.pointer cfg heap) = Digit32Cell.words s (ac.pointer cfg heap) := by
      unfold Digit32Cell.words
      rw [hlen_eq]
      apply readWords_of_frame
      intro i hi
      apply hframe_addr
      change atOffset (ac.pointer cfg heap) i ≠ ac.pointer cfg heap - 8
      rw [ac.word_digit, ← ac.sign_address cfg heap]
      intro heq; have hnat := congrArg BitVec.toNat heq
      have hcap := hvalid.fits
      rw [ac.word_nat cfg heap hp acc.space (i + 2) (by omega),
          ac.word_nat cfg heap hp acc.space 1 (by omega)] at hnat; omega
    have hvalid_new : Digit32Cell.Valid s8 (ac.pointer cfg heap) (ac.capacity cfg) := by
      refine ⟨by rw [hlen_eq]; exact hvalid.positive, by rw [hlen_eq]; exact hvalid.fits,
        by rw [hwords_eq]; exact hvalid.digits, by rw [hwords_eq]; exact hvalid.canonical, ?_⟩
      change s8.getMem (ac.pointer cfg heap - 8) = 0#64 ∨ s8.getMem (ac.pointer cfg heap - 8) = 1#64
      rw [hsign_new]
      rcases hvalid.signBit with hs0 | hs1
      · right; rw [hs0]; rfl
      · left; rw [hs1]; rfl
    have hval_new : Digit32Cell.value s8 (ac.pointer cfg heap) = -cells ac := by
      rw [← hcv]; unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign
      rw [hwords_eq, hsign_new]
      rcases hvalid.signBit with hs0 | hs1
      · change s.getMem (ac.pointer cfg heap - 8) = 0#64 at hs0
        rw [hs0]; simp only [show (0#64 ^^^ 1#64) = 1#64 from rfl,
          show (1#64 != (0 : Word)) = true from rfl, show (0#64 != (0 : Word)) = false from rfl,
          ↓reduceIte, Bool.false_eq_true]
      · change s.getMem (ac.pointer cfg heap - 8) = 1#64 at hs1
        rw [hs1]; simp only [show (1#64 ^^^ 1#64) = 0#64 from rfl,
          show (1#64 != (0 : Word)) = true from rfl, show (0#64 != (0 : Word)) = false from rfl,
          ↓reduceIte, Bool.false_eq_true, Int.neg_neg]
    have hframe_cell : ∀ addr,
        (∀ i < ac.capacity cfg, addr ≠ atOffset (ac.pointer cfg heap) i) →
        addr ≠ ac.pointer cfg heap - 16 → addr ≠ ac.pointer cfg heap - 8 →
        s8.getMem addr = s.getMem addr := fun addr _ _ hns => hframe_addr addr hns
    refine ⟨s8, 8, (((hpref.trans hgcps).trans h5).trans h6.1).trans h7, by omega, hs8_pc,
      (realizes.of_outside_cell acc.space ac hp (-cells ac) hvalid_new hval_new hframe_cell).weaken
        (fun b hb => by cases ac with | base _ => exact hb | bkz _ => exact Or.inr hb),
      controlFrame_of_outside_cell acc.space ac hp hframe_cell, hs7_29, hs7_30⟩

/-! ## Helper: Extracting All Block 16–19 Code Slices Once -/

private theorem bitvec_srli_63_ofInt (x : Int) (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x) >>> 63 = if x < 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt]
  by_cases hneg : x < 0
  · simp only [hneg, ↓reduceIte, BitVec.toNat_ofNat]
    have hmod : (x % ((2 ^ 64 : Nat) : Int)).toNat = (x + 2 ^ 64).toNat := by omega
    rw [hmod]
    have hge : 2 ^ 63 ≤ (x + 2 ^ 64).toNat := by omega
    have hlt : (x + 2 ^ 64).toNat < 2 ^ 64 := by omega
    rw [Nat.shiftRight_eq_div_pow]
    omega
  · simp only [hneg, ↓reduceIte, BitVec.toNat_ofNat]
    have hmod : (x % ((2 ^ 64 : Nat) : Int)).toNat = x.toNat := by omega
    rw [hmod, Nat.shiftRight_eq_div_pow]
    have hlt : x.toNat < 2 ^ 63 := by omega
    omega

private theorem bitvec_neg_ofInt_eq_ofNat (x : Int) (hneg : x < 0) :
    (0#64 : Word) - BitVec.ofInt 64 x = BitVec.ofNat 64 x.natAbs := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h0 : 0 % 2 ^ 64 = 0 := rfl
  rw [h0]
  have hx : (x : Int) = -(x.natAbs : Int) := by omega
  have hpos : 0 < x.natAbs := by omega
  have h1 : (2 ^ 64 - (x % ((2 ^ 64 : Nat) : Int)).toNat) % 2 ^ 64 = x.natAbs % 2 ^ 64 := by
    have hq : x.natAbs % 2 ^ 64 = (2 ^ 64 - (-(x.natAbs : Int) % ((2 ^ 64 : Nat) : Int)).toNat) % 2 ^ 64 := by
      omega
    conv_lhs => rw [hx]
    exact hq.symm
  exact h1

private theorem bitvec_ofInt_nonneg_eq_ofNat (x : Int) (hnn : 0 ≤ x) :
    BitVec.ofInt 64 x = BitVec.ofNat 64 x.natAbs := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

private theorem bitvec_divu_ofNat {a b : Nat} (hb0 : 0 < b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 b == 0#64) = false := by
    apply beq_false_of_ne
    intro heq
    have hn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at hn
    omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)]

private theorem bitvec_remu_ofNat {a b : Nat} (hb0 : 0 < b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 b == 0#64) = false := by
    apply beq_false_of_ne
    intro heq
    have hn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at hn
    omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt a hb0) hb)]

/-! ## Block 16: `bkz_insert_copy_neg` (`4637..4721`) -/

/-- Block 16 copies rows `[pos, pos + s)` of `.basis` into `bkzBlock[0..s-1, 0..k-1]`,
negating rows with `z[u] < 0` and replacing `bkzBestZ[u]` with `|z[u]|`. -/
theorem blk16_insert_copy_neg_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos s : Nat} (hcfg : cfg.valid)
    (hk1 : 1 ≤ k) (hkn : k ≤ 128) (hs1 : 1 ≤ s) (hsβ : s ≤ cfg.beta) (hstop : pos + s ≤ k)
    (b : Hex.Matrix Int k k) (z : Fin s → Int) (hz : ∀ u : Fin s, (z u).natAbs < 2 ^ 60)
    {live0 : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hbasis : ∀ i j : Fin k, cells (.base (CellStaging64.basis i.val j.val)) = (b.row i)[j])
    (hbestZ : ∀ u : Fin s, words ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (z u))
    (hblk : CodeSlice (bkzImage cfg) IDX_INSERT_COPY_NEG (blk16_insertCopyNeg cfg))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_INSERT_COPY_NEG)
    (hbase0 : s0.getReg .x29 = BitVec.ofNat 64 heap) (hdim0 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslotK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hslotPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hslotS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s)
    (realizes0 : RealizesLive cfg s0 heap live0 cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t steps cycles cells' words',
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ s * (k * 92 + 40) + 10 ∧
      cycles ≤ s * (k * 94 + 40) + 10 ∧
      t.pc = pcAt IDX_INSERT_EUCLID ∧
      RealizesLive cfg t heap (liveBlock s k) cells' words' ∧
      (∀ ac : AnyCell, (∀ u r, ac ≠ .bkz ⟨.bkzBlock, 128 * u + r⟩) → cells' ac = cells ac) ∧
      (∀ u : Fin s, ∀ r : Fin k,
        cells' (.bkz ⟨.bkzBlock, 128 * u.val + r.val⟩) =
          ((negateNegRowsAux pos hstop z s le_rfl b).row ⟨pos + u.val, by omega⟩)[r]) ∧
      (∀ w : BkzWord, (∀ u : Fin s, w ≠ ⟨.bkzBestZ, u.val⟩) → words' w = words w) ∧
      (∀ u : Fin s, words' ⟨.bkzBestZ, u.val⟩ = BitVec.ofNat 64 (z u).natAbs) ∧
      (∀ slot < 64, slot ∉ [SLOT_U, SLOT_R, SLOT_TMP0] →
        t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k := by
  -- Slice `blk16_insertCopyNeg` into its 20 sequential pieces.
  unfold blk16_insertCopyNeg at hblk
  have ⟨p0, r0⟩ := hblk.seq_cons_eq (show IDX_INSERT_COPY_NEG + 2 = 4639 by unfold IDX_INSERT_COPY_NEG; rfl)
  have ⟨p1, r1⟩ := r0.seq_cons_eq (show 4639 + 4 = 4643 by rfl)
  have ⟨p2, r2⟩ := r1.seq_cons_eq (show 4643 + 1 = 4644 by rfl)
  have ⟨p3, r3⟩ := r2.seq_cons_eq (show 4644 + (loadWordAddrReg .x20 .x21 (BkzWordKind.bkzBestZ.base cfg)).length = 4652 by rw [len_loadWordAddrReg])
  have ⟨p4, r4⟩ := r3.seq_cons_eq (show 4652 + 3 = 4655 by rfl)
  have ⟨p5, r5⟩ := r4.seq_cons_eq (show 4655 + (gateEq .x23 .x0 4655 IDX_IN_NEG_Z).length = 4657 by rw [len_gateEq])
  have ⟨p6, r6⟩ := r5.seq_cons_eq (show 4657 + 5 = 4662 by rfl)
  have ⟨p7, r7⟩ := r6.seq_cons_eq (show 4662 + (loopHead SLOT_R SLOT_K IDX_IN_COL_HEAD IDX_IN_COL_EXIT).length = 4666 by rw [len_loopHead])
  have ⟨p8, r8⟩ := r7.seq_cons_eq (show 4666 + 4 = 4670 by rfl)
  have ⟨p9, r9⟩ := r8.seq_cons_eq (show 4670 + (matrixIdx .x24 .x21 .x23).length = 4672 by rw [len_matrixIdx])
  have ⟨p10, r10⟩ := r9.seq_cons_eq (show 4672 + (loadCellPtrReg .x18 .x24 Kind.basis.base Kind.basis.stride).length = 4685 by rw [len_loadCellPtrReg])
  have ⟨p11, r11⟩ := r10.seq_cons_eq (show 4685 + (matrixIdx .x24 .x22 .x23).length = 4687 by rw [len_matrixIdx])
  have ⟨p12, r12⟩ := r11.seq_cons_eq (show 4687 + (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)).length = 4700 by rw [len_loadCellPtrReg])
  have ⟨p13, r13⟩ := r12.seq_cons_eq (show 4700 + 2 = 4702 by rfl)
  have ⟨p14, r14⟩ := r13.seq_cons_eq (show 4702 + (gateNe .x21 .x0 4702 IDX_IN_COL_TAIL).length = 4704 by rw [len_gateNe])
  have ⟨p15, r15⟩ := r14.seq_cons_eq (show 4704 + 4 = 4708 by rfl)
  have ⟨p16, r16⟩ := r15.seq_cons_eq (show 4708 + (gateNe .x3 .x0 4708 IDX_IN_COL_TAIL).length = 4710 by rw [len_gateNe])
  have ⟨p17, r17⟩ := r16.seq_cons_eq (show 4710 + 3 = 4713 by rfl)
  have ⟨p18, r18⟩ := r17.seq_cons_eq (show 4713 + (loopTail SLOT_R IDX_IN_COL_TAIL IDX_IN_COL_HEAD).length = 4717 by rw [len_loopTail])
  have ⟨p19, _⟩ := r18.seq_cons_eq (show 4717 + (loopTail SLOT_U IDX_IN_ROWS_TAIL IDX_IN_ROWS_HEAD).length = 4721 by rw [len_loopTail])
  have hβ128 : cfg.beta ≤ 128 := le_trans hcfg.2.2.2 hcfg.2.1
  have hbz_lt : BkzWordKind.bkzBestZ.base cfg < 2 ^ 33 := by
    have := bkzRegion_base_lt cfg hβ128 .bkzBestZ; dsimp only [BkzWordKind.base, BkzWordKind.toRegion]; omega
  have hbk_base_lt : BkzCellKind.bkzBlock.base cfg + 16 < 2 ^ 33 :=
    bkzRegion_base_lt cfg hβ128 .bkzBlock
  have hbk_str_lt : BkzCellKind.bkzBlock.stride cfg < 2 ^ 33 :=
    bkzCellKind_stride_lt cfg hβ128 .bkzBlock
  -- Step 0 (`4637..4638`): `SLOT_U := 0`
  have ha0 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4637) (by omega)
    (.ADDI .x21 .x0 0) rfl p0.head s0 hpc0
  let s1 := execInstrBr s0 (.ADDI .x21 .x0 0)
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 0 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]; rfl
  have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact hbase0
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact hdim0
  have ha1 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4638) (by omega)
    .x21 (by unfold SLOT_U; decide) p0.tail.head s1 ha0.2.1 hs1_29 (realizes0.of_mem_eq ha0.2.2) acc
  let sLoop0 := execInstrBr s1 (.SD .x29 .x21 (immediate SLOT_U))
  -- Outer loop invariant `OuterInv u st` at `IDX_IN_ROWS_HEAD = 4639`
  let OuterInv : Nat → State → Prop := fun u st =>
    st.pc = pcAt IDX_IN_ROWS_HEAD ∧
    st.getReg .x29 = BitVec.ofNat 64 heap ∧
    st.getReg .x30 = BitVec.ofNat 64 k ∧
    st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u ∧
    (∀ slot < 64, slot ∉ [SLOT_U, SLOT_R, SLOT_TMP0] →
      st.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
    ∃ cMap wMap,
      RealizesLive cfg st heap (liveBlock u k) cMap wMap ∧
      (∀ ac : AnyCell, (∀ u' r', ac ≠ .bkz ⟨.bkzBlock, 128 * u' + r'⟩) → cMap ac = cells ac) ∧
      (∀ u' : Fin s, u'.val < u → ∀ r : Fin k,
        cMap (.bkz ⟨.bkzBlock, 128 * u'.val + r.val⟩) =
          if z u' < 0 then -((b.row ⟨pos + u'.val, by omega⟩)[r]) else (b.row ⟨pos + u'.val, by omega⟩)[r]) ∧
      (∀ w : BkzWord, (∀ u' : Fin s, w ≠ ⟨.bkzBestZ, u'.val⟩) → wMap w = words w) ∧
      (∀ u' : Fin s, wMap ⟨.bkzBestZ, u'.val⟩ =
        if u'.val < u then BitVec.ofNat 64 (z u').natAbs else BitVec.ofInt 64 (z u'))
  have hOuter0 : OuterInv 0 sLoop0 := by
    refine ⟨ha1.2.1, (ha1.2.2.2.2.2 .x29).trans hs1_29, (ha1.2.2.2.2.2 .x30).trans hs1_30,
      ha1.2.2.2.1.trans hs1_21, ?_, cells, words,
      ha1.2.2.1.weaken (fun _ ⟨_, u', hu', _⟩ => by omega), fun _ _ => rfl,
      fun _ hu => by omega, fun _ _ => rfl, fun u' => by simp [hbestZ u']⟩
    intro slot hlt hnot
    have hne : slot ≠ SLOT_U := by intro h; apply hnot; simp [h]
    exact (ha1.2.2.2.2.1 slot hlt hne).trans (mem_at ha0.2.2)
  have hOuterState : ∀ u st, u ≤ s → OuterInv u st →
      st.pc = pcAt IDX_IN_ROWS_HEAD ∧ st.getReg .x29 = BitVec.ofNat 64 heap ∧
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u ∧
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s := by
    intro u st _ hI
    exact ⟨hI.1, hI.2.1, hI.2.2.2.1,
      (hI.2.2.2.2.1 SLOT_S (by unfold SLOT_S; decide) (by unfold SLOT_S SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotS⟩
  -- Run outer loop via `forLoop_at`
  obtain ⟨tEnd, lSteps, lCycles, hLoopCps, hLoopS, hLoopC, hEndPc, sEnd, hEndInv, hEndMem, hEnd29, hEnd30⟩ :=
    forLoop_at (cfg := cfg) (regions := regions) (heap := heap)
      (slotIdx := SLOT_U) (slotBound := SLOT_S)
      (headIdx := IDX_IN_ROWS_HEAD) (tailIdx := IDX_IN_ROWS_TAIL) (exitIdx := IDX_IN_ROWS_EXIT)
      (bound := s) (bodySteps := k * 92 + 33) (bodyCycles := k * 94 + 33)
      (by unfold IDX_IN_ROWS_HEAD; omega) (by unfold IDX_IN_ROWS_TAIL; omega)
      (by unfold IDX_IN_ROWS_EXIT; omega)
      (by unfold SLOT_U; decide) (by unfold SLOT_S; decide) (by omega)
      p1 p19 acc OuterInv hOuterState (by
        intro u st hu hInv sB hBpc hBmem hB29 hB30 _ _
        obtain ⟨_, _, hst30, hstU, hstSlots, cMap, wMap, hReal, hCellsFrame, hBlockPrev, hWordsFrame, hBestPrev⟩ := hInv
        have hBreal : RealizesLive cfg sB heap (liveBlock u k) cMap wMap := hReal.of_mem_eq hBmem
        have hBslot : ∀ slot, sB.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
          fun slot => mem_at hBmem
        have hB30k : sB.getReg .x30 = BitVec.ofNat 64 k := hB30.trans hst30
        have hBk : sB.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k :=
          (hBslot SLOT_K).trans ((hstSlots SLOT_K (by unfold SLOT_K; decide)
            (by unfold SLOT_K SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotK)
        have hBpos : sB.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
          (hBslot SLOT_POS).trans ((hstSlots SLOT_POS (by unfold SLOT_POS; decide)
            (by unfold SLOT_POS SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotPos)
        -- 4643: `LD x21, x29, SLOT_U`
        have hl_u := load_slot_at (cfg := cfg) (regions := regions) (idx := 4643) (by omega)
          .x21 (by decide) (by unfold SLOT_U; decide) p2.head sB hBpc hB29 acc
        let a1 := execInstrBr sB (.LD .x21 .x29 (immediate SLOT_U))
        have ha1_21 : a1.getReg .x21 = BitVec.ofNat 64 u := hl_u.2.2.2.1.trans ((hBslot SLOT_U).trans hstU)
        have ha1_29 : a1.getReg .x29 = BitVec.ofNat 64 heap := (hl_u.2.2.2.2 .x29 (by decide)).trans hB29
        have ha1_30 : a1.getReg .x30 = BitVec.ofNat 64 k := (hl_u.2.2.2.2 .x30 (by decide)).trans hB30k
        -- 4644..4651: `loadWordAddrReg x20, x21, bkzBestZ.base`
        have hl_ptr := loadWordAddrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4644) (by omega)
          .x20 .x21 (by decide) (by decide) (by decide) (by decide)
          (BkzWordKind.bkzBestZ.base cfg) hbz_lt (by omega) p3 a1 hl_u.2.1 ha1_29 ha1_21
        let a2 := runBlock (loadWordAddrReg .x20 .x21 (BkzWordKind.bkzBestZ.base cfg)) a1
        have ha2_20 : a2.getReg .x20 = (BkzWord.mk .bkzBestZ u).address cfg heap := hl_ptr.2.2.2.1
        have ha2_29 : a2.getReg .x29 = BitVec.ofNat 64 heap := (hl_ptr.2.2.2.2 .x29 (by decide) (by decide)).trans ha1_29
        have ha2_30 : a2.getReg .x30 = BitVec.ofNat 64 k := (hl_ptr.2.2.2.2 .x30 (by decide) (by decide)).trans ha1_30
        have ha2_mem : a2.mem = sB.mem := hl_ptr.2.2.1.trans hl_u.2.2.1
        have hbz_p : (BkzWord.mk .bkzBestZ u).placed cfg := by
          change u < cfg.beta; omega
        -- 4652: `LD x22, x20, 0`
        have hl_z := load_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4652) (by omega)
          .x22 .x20 (by decide) p4.head a2 hl_ptr.2.1 (hBreal.of_mem_eq ha2_mem) acc ⟨.bkzBestZ, u⟩ hbz_p ha2_20
        let a3 := execInstrBr a2 (.LD .x22 .x20 0)
        have ha3_22 : a3.getReg .x22 = BitVec.ofInt 64 (z ⟨u, hu⟩) := by
          have := hl_z.2.2.2.1
          rw [hBestPrev ⟨u, hu⟩] at this
          simpa [a3] using this
        have ha3_20 : a3.getReg .x20 = (BkzWord.mk .bkzBestZ u).address cfg heap :=
          (hl_z.2.2.2.2 .x20 (by decide)).trans ha2_20
        have ha3_29 : a3.getReg .x29 = BitVec.ofNat 64 heap := (hl_z.2.2.2.2 .x29 (by decide)).trans ha2_29
        have ha3_30 : a3.getReg .x30 = BitVec.ofNat 64 k := (hl_z.2.2.2.2 .x30 (by decide)).trans ha2_30
        have ha3_mem : a3.mem = sB.mem := hl_z.2.2.1.trans ha2_mem
        -- 4653: `SRLI x23, x22, 63`
        have hl_sgn := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4653) (by omega)
          (.SRLI .x23 .x22 63#6) rfl p4.tail.head a3 hl_z.2.1
        let a4 := execInstrBr a3 (.SRLI .x23 .x22 63#6)
        have hz_lt := hz ⟨u, hu⟩
        have hneg_flag : a4.getReg .x23 = if z ⟨u, hu⟩ < 0 then 1#64 else 0#64 := by
          simp only [a4, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_eq (by decide : Reg.x23 ≠ .x0), ha3_22, BitVec.toNat_ofNat]
          exact bitvec_srli_63_ofInt (z ⟨u, hu⟩) (by omega) (by omega)
        have ha4_20 : a4.getReg .x20 = (BkzWord.mk .bkzBestZ u).address cfg heap := by
          simp only [a4, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x20)]; exact ha3_20
        have ha4_22 : a4.getReg .x22 = BitVec.ofInt 64 (z ⟨u, hu⟩) := by
          simp only [a4, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x22)]; exact ha3_22
        have ha4_29 : a4.getReg .x29 = BitVec.ofNat 64 heap := by
          simp only [a4, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x29)]; exact ha3_29
        have ha4_30 : a4.getReg .x30 = BitVec.ofNat 64 k := by
          simp only [a4, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x23 ≠ .x30)]; exact ha3_30
        have ha4_mem : a4.mem = sB.mem := hl_sgn.2.2.trans ha3_mem
        -- 4654: `SD x29, x23, SLOT_TMP0`
        have hl_st := store_slot_live (cfg := cfg) (regions := regions) (idx := 4654) (by omega)
          .x23 (by unfold SLOT_TMP0; decide) (p4.tail.tail.of_eq (by omega)).head a4 hl_sgn.2.1 ha4_29
          (hBreal.of_mem_eq ha4_mem) acc
        let a5 := execInstrBr a4 (.SD .x29 .x23 (immediate SLOT_TMP0))
        have ha5_20 : a5.getReg .x20 = (BkzWord.mk .bkzBestZ u).address cfg heap := (hl_st.2.2.2.2.2 .x20).trans ha4_20
        have ha5_22 : a5.getReg .x22 = BitVec.ofInt 64 (z ⟨u, hu⟩) := (hl_st.2.2.2.2.2 .x22).trans ha4_22
        have ha5_23 : a5.getReg .x23 = if z ⟨u, hu⟩ < 0 then 1#64 else 0#64 := (hl_st.2.2.2.2.2 .x23).trans hneg_flag
        have ha5_29 : a5.getReg .x29 = BitVec.ofNat 64 heap := (hl_st.2.2.2.2.2 .x29).trans ha4_29
        have ha5_30 : a5.getReg .x30 = BitVec.ofNat 64 k := (hl_st.2.2.2.2.2 .x30).trans ha4_30
        have ha5_tmp0 : a5.getMem (slotAddress heap SLOT_TMP0) = if z ⟨u, hu⟩ < 0 then 1#64 else 0#64 :=
          hl_st.2.2.2.1.trans hneg_flag
        have ha5_slots : ∀ slot < 64, slot ≠ SLOT_TMP0 →
            a5.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hlt hne =>
          (hl_st.2.2.2.2.1 slot hlt hne).trans (mem_at ha4_mem |>.trans (hBslot slot))
        -- 4655..4659: branch on `x23 == 0` -> negate `bkzBestZ[u]` iff `z u < 0`, land at `4660`
        obtain ⟨a6, gs6, hgcps6, hgst6, hgpc6, hgmem6, hgreg6⟩ :=
          gateEq_at (whole := bkzImage cfg) (regions := regions) (cur := 4655) (tgt := IDX_IN_NEG_Z)
            (by omega) (by unfold IDX_IN_NEG_Z; omega) .x23 .x0 p5 a5 hl_st.2.1
        let wMap1 : BkzWord → Word := updateMap wMap ⟨.bkzBestZ, u⟩ (BitVec.ofNat 64 (z ⟨u, hu⟩).natAbs)
        have hneg_join : ∃ a7 nSteps,
            Cps (bkzImage cfg) regions a5 a7 nSteps nSteps ∧ nSteps ≤ 4 ∧
            a7.pc = pcAt IDX_IN_COPY_COLS ∧
            RealizesLive cfg a7 heap (liveBlock u k) cMap wMap1 ∧
            ControlFrame a5 a7 heap ∧
            a7.getReg .x29 = BitVec.ofNat 64 heap ∧ a7.getReg .x30 = BitVec.ofNat 64 k := by
          have ha5_0 : a5.getReg .x0 = 0#64 := rfl
          by_cases hzn : z ⟨u, hu⟩ < 0
          · have hneq : a5.getReg .x23 ≠ a5.getReg .x0 := by rw [ha5_23, ha5_0]; simp [hzn]
            simp only [hneq, ↓reduceIte] at hgst6 hgpc6; subst hgst6
            have hsub := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4658) (by omega)
              (.SUB .x22 .x0 .x22) rfl p6.tail.head a6 hgpc6
            let a6' := execInstrBr a6 (.SUB .x22 .x0 .x22)
            have ha6'_22 : a6'.getReg .x22 = BitVec.ofNat 64 (z ⟨u, hu⟩).natAbs := by
              simp only [a6', execInstrBr, MachineState.getReg_setPC,
                MachineState.getReg_setReg_eq (by decide : Reg.x22 ≠ .x0),
                show a6.getReg .x0 = 0#64 from rfl, (hgreg6 .x22).trans ha5_22]
              exact bitvec_neg_ofInt_eq_ofNat _ hzn
            have ha6'_20 : a6'.getReg .x20 = (BkzWord.mk .bkzBestZ u).address cfg heap := by
              simp only [a6', execInstrBr, MachineState.getReg_setPC,
                MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x20)]
              exact (hgreg6 .x20).trans ha5_20
            have ha6'_29 : a6'.getReg .x29 = BitVec.ofNat 64 heap := by
              simp only [a6', execInstrBr, MachineState.getReg_setPC,
                MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x29)]
              exact (hgreg6 .x29).trans ha5_29
            have ha6'_30 : a6'.getReg .x30 = BitVec.ofNat 64 k := by
              simp only [a6', execInstrBr, MachineState.getReg_setPC,
                MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x30)]
              exact (hgreg6 .x30).trans ha5_30
            have hst_bz := store_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4659) (by omega)
              .x20 .x22 (p6.tail.tail.of_eq (by omega)).head a6' hsub.2.1
              (hl_st.2.2.1.of_mem_eq (hsub.2.2.trans hgmem6)) acc ⟨.bkzBestZ, u⟩ hbz_p ha6'_20
            refine ⟨execInstrBr a6' (.SD .x20 .x22 0), 4, (hgcps6.trans hsub.1).trans hst_bz.1,
              by omega, hst_bz.2.1, ?_,
              (CellControl64.of_memory (hsub.2.2.trans hgmem6)).trans hst_bz.2.2.2.1,
              (hst_bz.2.2.2.2 .x29).trans ha6'_29, (hst_bz.2.2.2.2 .x30).trans ha6'_30⟩
            simpa only [ha6'_22, wMap1] using hst_bz.2.2.1
          · have heq : a5.getReg .x23 = a5.getReg .x0 := by rw [ha5_23, ha5_0]; simp [hzn]
            simp only [heq, ↓reduceIte] at hgst6 hgpc6; subst hgst6
            have hj := jal_x0_at (whole := bkzImage cfg) (regions := regions) (cur := 4657)
              (tgt := IDX_IN_COPY_COLS) (by omega) (by unfold IDX_IN_COPY_COLS; omega) p6.head a6 hgpc6
            have hw_eq : wMap1 = wMap := by
              funext w; unfold wMap1 updateMap; split
              · rename_i hw; subst hw
                rw [hBestPrev ⟨u, hu⟩]; simp only [Nat.lt_irrefl, ↓reduceIte]
                exact (bitvec_ofInt_nonneg_eq_ofNat _ (by omega)).symm
              · rfl
            refine ⟨execInstrBr a6 (.JAL .x0 (jalOff 4657 IDX_IN_COPY_COLS)), 2, hgcps6.trans hj.1,
              by omega, hj.2.1, by rw [hw_eq]; exact hl_st.2.2.1.of_mem_eq (hj.2.2.1.trans hgmem6),
              CellControl64.of_memory (hj.2.2.1.trans hgmem6),
              (hj.2.2.2 .x29).trans ((hgreg6 .x29).trans ha5_29),
              (hj.2.2.2 .x30).trans ((hgreg6 .x30).trans ha5_30)⟩
        obtain ⟨a7, nSteps, hncps, hnle, ha7_pc, ha7_real, ha7_cf, ha7_29, ha7_30⟩ := hneg_join
        -- 4660..4661: `SLOT_R := 0`
        have hr0_1 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4660) (by omega)
          (.ADDI .x21 .x0 0) rfl (p6.tail.tail.tail.of_eq (by omega)).head a7 ha7_pc
        let a8 := execInstrBr a7 (.ADDI .x21 .x0 0)
        have ha8_21 : a8.getReg .x21 = BitVec.ofNat 64 0 := by
          simp only [a8, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]; rfl
        have ha8_29 : a8.getReg .x29 = BitVec.ofNat 64 heap := by
          simp only [a8, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact ha7_29
        have ha8_30 : a8.getReg .x30 = BitVec.ofNat 64 k := by
          simp only [a8, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact ha7_30
        have hr0_2 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4661) (by omega)
          .x21 (by unfold SLOT_R; decide) (p6.tail.tail.tail.tail.of_eq (by omega)).head a8 hr0_1.2.1 ha8_29
          (ha7_real.of_mem_eq hr0_1.2.2) acc
        let aCol0 := execInstrBr a8 (.SD .x29 .x21 (immediate SLOT_R))
        have hpref_row : Cps (bkzImage cfg) regions sB aCol0 (1 + 8 + 1 + 1 + 1 + nSteps + 1 + 1)
            (1 + 8 + 1 + 1 + 1 + nSteps + 1 + 1) :=
          ((((((hl_u.1.trans hl_ptr.1).trans hl_z.1).trans hl_sgn.1).trans hl_st.1).trans hncps).trans hr0_1.1).trans hr0_2.1
        -- Inner column loop `ColInv r cst` at `IDX_IN_COL_HEAD = 4662`
        let colLive : Nat → BkzCell → Prop := fun r b =>
          liveBlock u k b ∨ (b.kind = .bkzBlock ∧ ∃ r' < r, b.index = 128 * u + r')
        let ColInv : Nat → State → Prop := fun r cst =>
          cst.pc = pcAt IDX_IN_COL_HEAD ∧
          cst.getReg .x29 = BitVec.ofNat 64 heap ∧
          cst.getReg .x30 = BitVec.ofNat 64 k ∧
          cst.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
          cst.getMem (slotAddress heap SLOT_TMP0) = (if z ⟨u, hu⟩ < 0 then 1#64 else 0#64) ∧
          (∀ slot < 64, slot ≠ SLOT_R → slot ≠ SLOT_TMP0 →
            cst.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
          ∃ cm,
            RealizesLive cfg cst heap (colLive r) cm wMap1 ∧
            (∀ ac : AnyCell, (∀ r' < r, ac ≠ .bkz ⟨.bkzBlock, 128 * u + r'⟩) → cm ac = cMap ac) ∧
            (∀ r' : Fin k, r'.val < r →
              cm (.bkz ⟨.bkzBlock, 128 * u + r'.val⟩) =
                if z ⟨u, hu⟩ < 0 then -((b.row ⟨pos + u, by omega⟩)[r']) else (b.row ⟨pos + u, by omega⟩)[r'])
        have hCol0 : ColInv 0 aCol0 := by
          refine ⟨hr0_2.2.1, (hr0_2.2.2.2.2.2 .x29).trans ha8_29, (hr0_2.2.2.2.2.2 .x30).trans ha8_30,
            hr0_2.2.2.2.1.trans ha8_21, ?_, ?_, cMap,
            hr0_2.2.2.1.weaken (fun b hb => by rcases hb with h | ⟨_, r', hr', _⟩; exact h; omega),
            fun _ _ => rfl, fun _ hr => by omega⟩
          · exact (hr0_2.2.2.2.2.1 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by unfold SLOT_TMP0 SLOT_R; decide)).trans
              ((mem_at hr0_1.2.2).trans ((ha7_cf SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans ha5_tmp0))
          · intro slot hlt hneR hneT
            exact (hr0_2.2.2.2.2.1 slot hlt hneR).trans
              ((mem_at hr0_1.2.2).trans ((ha7_cf slot hlt).trans (ha5_slots slot hlt hneT)))
        have hColState : ∀ r cst, r ≤ k → ColInv r cst →
            cst.pc = pcAt IDX_IN_COL_HEAD ∧ cst.getReg .x29 = BitVec.ofNat 64 heap ∧
            cst.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
            cst.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k := fun r cst _ hCI =>
          ⟨hCI.1, hCI.2.1, hCI.2.2.2.1,
            (hCI.2.2.2.2.2.1 SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_R; decide)
              (by unfold SLOT_K SLOT_TMP0; decide)).trans ((hstSlots SLOT_K (by unfold SLOT_K; decide)
              (by unfold SLOT_K SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotK)⟩
        obtain ⟨cEnd, colS, colC, hColCps, hColS, hColC, hColEndPc, cEndSt, hColEndInv, hColEndMem, hColEnd29, hColEnd30⟩ :=
          forLoop_at (cfg := cfg) (regions := regions) (heap := heap)
            (slotIdx := SLOT_R) (slotBound := SLOT_K)
            (headIdx := IDX_IN_COL_HEAD) (tailIdx := IDX_IN_COL_TAIL) (exitIdx := IDX_IN_COL_EXIT)
            (bound := k) (bodySteps := 85) (bodyCycles := 87)
            (by unfold IDX_IN_COL_HEAD; omega) (by unfold IDX_IN_COL_TAIL; omega)
            (by unfold IDX_IN_COL_EXIT; omega)
            (by unfold SLOT_R; decide) (by unfold SLOT_K; decide) (by omega)
            p7 p18 acc ColInv hColState (by
              intro r cst hr hCI cB hcBpc hcBmem hcB29 hcB30 _ _
              obtain ⟨_, _, hcst30, hcstR, hcstT0, hcstSlots, cm, hcmReal, hcmFrame, hcmPrev⟩ := hCI
              have hcBreal : RealizesLive cfg cB heap (colLive r) cm wMap1 := hcmReal.of_mem_eq hcBmem
              have hcBslot : ∀ slot, cB.getMem (slotAddress heap slot) = cst.getMem (slotAddress heap slot) :=
                fun slot => mem_at hcBmem
              have hcB30k : cB.getReg .x30 = BitVec.ofNat 64 k := hcB30.trans hcst30
              have hcBpos : cB.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
                (hcBslot SLOT_POS).trans ((hcstSlots SLOT_POS (by unfold SLOT_POS; decide)
                  (by unfold SLOT_POS SLOT_R; decide) (by unfold SLOT_POS SLOT_TMP0; decide)).trans
                  ((hstSlots SLOT_POS (by unfold SLOT_POS; decide) (by unfold SLOT_POS SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotPos))
              have hcBu : cB.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u :=
                (hcBslot SLOT_U).trans ((hcstSlots SLOT_U (by unfold SLOT_U; decide)
                  (by unfold SLOT_U SLOT_R; decide) (by unfold SLOT_U SLOT_TMP0; decide)).trans hstU)
              -- 4666..4669: load pos, u, add, load r
              have hl1 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4666) (by omega)
                .x21 (by decide) (by unfold SLOT_POS; decide) p8.head cB hcBpc hcB29 acc
              let d1 := execInstrBr cB (.LD .x21 .x29 (immediate SLOT_POS))
              have hd1_21 : d1.getReg .x21 = BitVec.ofNat 64 pos := hl1.2.2.2.1.trans hcBpos
              have hd1_29 : d1.getReg .x29 = BitVec.ofNat 64 heap := (hl1.2.2.2.2 .x29 (by decide)).trans hcB29
              have hd1_30 : d1.getReg .x30 = BitVec.ofNat 64 k := (hl1.2.2.2.2 .x30 (by decide)).trans hcB30k
              have hl2 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4667) (by omega)
                .x22 (by decide) (by unfold SLOT_U; decide) p8.tail.head d1 hl1.2.1 hd1_29 acc
              let d2 := execInstrBr d1 (.LD .x22 .x29 (immediate SLOT_U))
              have hd2_21 : d2.getReg .x21 = BitVec.ofNat 64 pos := (hl2.2.2.2.2 .x21 (by decide)).trans hd1_21
              have hd2_22 : d2.getReg .x22 = BitVec.ofNat 64 u :=
                hl2.2.2.2.1.trans ((mem_at hl1.2.2.1).trans hcBu)
              have hd2_29 : d2.getReg .x29 = BitVec.ofNat 64 heap := (hl2.2.2.2.2 .x29 (by decide)).trans hd1_29
              have hd2_30 : d2.getReg .x30 = BitVec.ofNat 64 k := (hl2.2.2.2.2 .x30 (by decide)).trans hd1_30
              have hl3 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4668) (by omega)
                (.ADD .x21 .x21 .x22) rfl (p8.tail.tail.of_eq (by omega)).head d2 hl2.2.1
              let d3 := execInstrBr d2 (.ADD .x21 .x21 .x22)
              have hd3_21 : d3.getReg .x21 = BitVec.ofNat 64 (pos + u) := by
                simp only [d3, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0), hd2_21, hd2_22, ← BitVec.ofNat_add]
              have hd3_22 : d3.getReg .x22 = BitVec.ofNat 64 u := by
                simp only [d3, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x22)]; exact hd2_22
              have hd3_29 : d3.getReg .x29 = BitVec.ofNat 64 heap := by
                simp only [d3, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact hd2_29
              have hd3_30 : d3.getReg .x30 = BitVec.ofNat 64 k := by
                simp only [d3, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact hd2_30
              have hd3_mem : d3.mem = cB.mem := hl3.2.2.trans (hl2.2.2.1.trans hl1.2.2.1)
              have hl4 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4669) (by omega)
                .x23 (by decide) (by unfold SLOT_R; decide) (p8.tail.tail.tail.of_eq (by omega)).head d3 hl3.2.1 hd3_29 acc
              let d4 := execInstrBr d3 (.LD .x23 .x29 (immediate SLOT_R))
              have hd4_21 : d4.getReg .x21 = BitVec.ofNat 64 (pos + u) := (hl4.2.2.2.2 .x21 (by decide)).trans hd3_21
              have hd4_22 : d4.getReg .x22 = BitVec.ofNat 64 u := (hl4.2.2.2.2 .x22 (by decide)).trans hd3_22
              have hd4_23 : d4.getReg .x23 = BitVec.ofNat 64 r :=
                hl4.2.2.2.1.trans ((mem_at hd3_mem).trans ((hcBslot SLOT_R).trans hcstR))
              have hd4_29 : d4.getReg .x29 = BitVec.ofNat 64 heap := (hl4.2.2.2.2 .x29 (by decide)).trans hd3_29
              have hd4_30 : d4.getReg .x30 = BitVec.ofNat 64 k := (hl4.2.2.2.2 .x30 (by decide)).trans hd3_30
              have hd4_mem : d4.mem = cB.mem := hl4.2.2.1.trans hd3_mem
              -- 4670..4684: `x18 := pointer (basis (pos + u) r)`
              have hm1 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 4670) (by omega)
                .x24 .x21 .x23 (by decide) (by decide) (by omega) p9 d4 hl4.2.1 hd4_21 hd4_23
              let d5 := runBlock (matrixIdx .x24 .x21 .x23) d4
              have hd5_24 : d5.getReg .x24 = BitVec.ofNat 64 (128 * (pos + u) + r) := hm1.2.2.2.1
              have hd5_22 : d5.getReg .x22 = BitVec.ofNat 64 u := (hm1.2.2.2.2 .x22 (by decide)).trans hd4_22
              have hd5_23 : d5.getReg .x23 = BitVec.ofNat 64 r := (hm1.2.2.2.2 .x23 (by decide)).trans hd4_23
              have hd5_29 : d5.getReg .x29 = BitVec.ofNat 64 heap := (hm1.2.2.2.2 .x29 (by decide)).trans hd4_29
              have hd5_30 : d5.getReg .x30 = BitVec.ofNat 64 k := (hm1.2.2.2.2 .x30 (by decide)).trans hd4_30
              have hp1 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4672) (by omega)
                .x18 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
                Kind.basis.base Kind.basis.stride (by decide) (by decide) p10 d5 hm1.2.1 hd5_29 hd5_24
              let d6 := runBlock (loadCellPtrReg .x18 .x24 Kind.basis.base Kind.basis.stride) d5
              have hd6_18 : d6.getReg .x18 = (AnyCell.base (CellStaging64.basis (pos + u) r)).pointer cfg heap := by
                have h := hp1.2.2.2.1
                simpa only [AnyCell.pointer, Cell.pointer, Cell.offset, CellStaging64.basis] using h
              have hd6_22 : d6.getReg .x22 = BitVec.ofNat 64 u := (hp1.2.2.2.2 .x22 (by decide) (by decide)).trans hd5_22
              have hd6_23 : d6.getReg .x23 = BitVec.ofNat 64 r := (hp1.2.2.2.2 .x23 (by decide) (by decide)).trans hd5_23
              have hd6_29 : d6.getReg .x29 = BitVec.ofNat 64 heap := (hp1.2.2.2.2 .x29 (by decide) (by decide)).trans hd5_29
              have hd6_30 : d6.getReg .x30 = BitVec.ofNat 64 k := (hp1.2.2.2.2 .x30 (by decide) (by decide)).trans hd5_30
              -- 4685..4699: `x20 := pointer (bkzBlock (128 * u + r))`
              have hm2 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 4685) (by omega)
                .x24 .x22 .x23 (by decide) (by decide) (by omega) p11 d6 hp1.2.1 hd6_22 hd6_23
              let d7 := runBlock (matrixIdx .x24 .x22 .x23) d6
              have hd7_24 : d7.getReg .x24 = BitVec.ofNat 64 (128 * u + r) := hm2.2.2.2.1
              have hd7_18 : d7.getReg .x18 = (AnyCell.base (CellStaging64.basis (pos + u) r)).pointer cfg heap :=
                (hm2.2.2.2.2 .x18 (by decide)).trans hd6_18
              have hd7_29 : d7.getReg .x29 = BitVec.ofNat 64 heap := (hm2.2.2.2.2 .x29 (by decide)).trans hd6_29
              have hd7_30 : d7.getReg .x30 = BitVec.ofNat 64 k := (hm2.2.2.2.2 .x30 (by decide)).trans hd6_30
              have hp2 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4687) (by omega)
                .x20 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
                (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)
                hbk_base_lt hbk_str_lt p12 d7 hm2.2.1 hd7_29 hd7_24
              let d8 := runBlock (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)) d7
              have hd8_18 : d8.getReg .x18 = (AnyCell.base (CellStaging64.basis (pos + u) r)).pointer cfg heap :=
                (hp2.2.2.2.2 .x18 (by decide) (by decide)).trans hd7_18
              have hd8_20 : d8.getReg .x20 = (AnyCell.bkz ⟨.bkzBlock, 128 * u + r⟩).pointer cfg heap := hp2.2.2.2.1
              have hd8_29 : d8.getReg .x29 = BitVec.ofNat 64 heap := (hp2.2.2.2.2 .x29 (by decide) (by decide)).trans hd7_29
              have hd8_30 : d8.getReg .x30 = BitVec.ofNat 64 k := (hp2.2.2.2.2 .x30 (by decide) (by decide)).trans hd7_30
              have hd8_mem : d8.mem = cB.mem :=
                hp2.2.2.1.trans (hm2.2.2.1.trans (hp1.2.2.1.trans (hm1.2.2.1.trans hd4_mem)))
              -- 4700: `JAL x1, LEAF_COPY`
              let srcCell : AnyCell := .base (CellStaging64.basis (pos + u) r)
              let dstCell : AnyCell := .bkz ⟨.bkzBlock, 128 * u + r⟩
              have hsrc_p : srcCell.placed cfg := by
                change 128 * (pos + u) + r < 16384; omega
              have hdst_p : dstCell.placed cfg := by
                change 128 * u + r < cfg.beta * 128
                have : (u + 1) * 128 ≤ cfg.beta * 128 := Nat.mul_le_mul_right 128 (by omega)
                omega
              have hsrc_valid := ((hcBreal.of_mem_eq hd8_mem).cellValid srcCell hsrc_p trivial).1
              have hcnt_le : Digit32Cell.usedLength d8 (srcCell.pointer cfg heap) ≤ 2 := hsrc_valid.fits
              have hfits_dst : Digit32Cell.usedLength d8 (srcCell.pointer cfg heap) ≤ dstCell.capacity cfg := by
                change _ ≤ 8; omega
              obtain ⟨d9, hcopy, hd9_20⟩ := call_copy_live (cfg := cfg) (regions := regions) (caller := 4700) (by omega)
                p13.head d8 hp2.2.1 (hcBreal.of_mem_eq hd8_mem) acc srcCell dstCell hsrc_p hdst_p
                trivial (base_ne_bkz _ _).symm hd8_18 hd8_20 _ rfl hfits_dst
              have hd9_29 : d9.getReg .x29 = BitVec.ofNat 64 heap := (hcopy.registers .x29 (Or.inl rfl)).trans hd8_29
              have hd9_30 : d9.getReg .x30 = BitVec.ofNat 64 k := (hcopy.registers .x30 (Or.inr rfl)).trans hd8_30
              -- 4701: `LD x21, x29, SLOT_TMP0`
              have hl_t0 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4701) (by omega)
                .x21 (by decide) (by unfold SLOT_TMP0; decide) p13.tail.head d9 hcopy.pc hd9_29 acc
              let d10 := execInstrBr d9 (.LD .x21 .x29 (immediate SLOT_TMP0))
              have hd10_21 : d10.getReg .x21 = if z ⟨u, hu⟩ < 0 then 1#64 else 0#64 :=
                hl_t0.2.2.2.1.trans ((hcopy.controls SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans
                  ((mem_at hd8_mem).trans ((hcBslot SLOT_TMP0).trans hcstT0)))
              have hd10_20 : d10.getReg .x20 = dstCell.pointer cfg heap := (hl_t0.2.2.2.2 .x20 (by decide)).trans hd9_20
              have hd10_29 : d10.getReg .x29 = BitVec.ofNat 64 heap := (hl_t0.2.2.2.2 .x29 (by decide)).trans hd9_29
              have hd10_30 : d10.getReg .x30 = BitVec.ofNat 64 k := (hl_t0.2.2.2.2 .x30 (by decide)).trans hd9_30
              -- 4702..4712: gate on `x21 != 0`, optional `flipSignX20_at`, land at `4713`
              obtain ⟨d11, gs11, hgcps11, hgst11, hgpc11, hgmem11, hgreg11⟩ :=
                gateNe_at (whole := bkzImage cfg) (regions := regions) (cur := 4702) (tgt := IDX_IN_COL_TAIL)
                  (by omega) (by unfold IDX_IN_COL_TAIL; omega) .x21 .x0 p14 d10 hl_t0.2.1
              have hsrc_val : cm srcCell = (b.row ⟨pos + u, by omega⟩)[(⟨r, hr⟩ : Fin k)] := by
                have h1 := hcmFrame srcCell (fun _ _ => base_ne_bkz _ _)
                have h2 := hCellsFrame srcCell (fun _ _ => base_ne_bkz _ _)
                rw [h1, h2]; exact hbasis ⟨pos + u, by omega⟩ ⟨r, hr⟩
              let cmNew : AnyCell → Int := updateMap cm dstCell
                (if z ⟨u, hu⟩ < 0 then -((b.row ⟨pos + u, by omega⟩)[(⟨r, hr⟩ : Fin k)])
                 else (b.row ⟨pos + u, by omega⟩)[(⟨r, hr⟩ : Fin k)])
              have htail_join : ∃ dEnd fSteps,
                  Cps (bkzImage cfg) regions d10 dEnd fSteps fSteps ∧ fSteps ≤ 10 ∧
                  dEnd.pc = pcAt IDX_IN_COL_TAIL ∧
                  RealizesLive cfg dEnd heap (addLive (colLive r) dstCell) cmNew wMap1 ∧
                  ControlFrame d10 dEnd heap ∧
                  dEnd.getReg .x29 = BitVec.ofNat 64 heap ∧ dEnd.getReg .x30 = BitVec.ofNat 64 k := by
                have hd10_0 : d10.getReg .x0 = 0#64 := rfl
                by_cases hzn : z ⟨u, hu⟩ < 0
                · have hne : d10.getReg .x21 ≠ d10.getReg .x0 := by rw [hd10_21, hd10_0]; simp [hzn]
                  rw [ite_eq_left hne] at hgst11 hgpc11; subst hgst11
                  obtain ⟨dEnd, fS, hfcps, hfle, hfpc, hfreal, hfcf, hf29, hf30⟩ :=
                    flipSignX20_at p15 p16 p17 d11 hgpc11
                      ((hcopy.realizes.of_mem_eq hl_t0.2.2.1).of_mem_eq hgmem11) acc dstCell hdst_p
                      (anyLive_addLive_self (colLive r) dstCell)
                      ((hgreg11 .x20).trans hd10_20)
                  have hcm_eq : updateMap (updateMap cm dstCell (cm srcCell)) dstCell
                      (-(updateMap cm dstCell (cm srcCell) dstCell)) = cmNew := by
                    funext x; unfold cmNew updateMap; by_cases hx : x = dstCell
                    · subst hx; simp [hzn, hsrc_val]
                    · simp [hx]
                  exact ⟨dEnd, 1 + fS, hgcps11.trans hfcps, by omega, hfpc, by rw [← hcm_eq]; exact hfreal,
                    (CellControl64.of_memory hgmem11).trans hfcf,
                    hf29.trans ((hgreg11 .x29).trans hd10_29), hf30.trans ((hgreg11 .x30).trans hd10_30)⟩
                · have heq : ¬ (d10.getReg .x21 ≠ d10.getReg .x0) := by rw [hd10_21, hd10_0]; simp [hzn]
                  simp only [heq, ↓reduceIte] at hgst11 hgpc11; subst hgst11
                  have hcm_eq : updateMap cm dstCell (cm srcCell) = cmNew := by
                    funext x; unfold cmNew updateMap; by_cases hx : x = dstCell
                    · subst hx; simp [hzn, hsrc_val]
                    · simp [hx]
                  exact ⟨d11, 2, hgcps11, by omega, hgpc11,
                    by rw [← hcm_eq]; exact (hcopy.realizes.of_mem_eq hl_t0.2.2.1).of_mem_eq hgmem11,
                    CellControl64.of_memory hgmem11,
                    (hgreg11 .x29).trans hd10_29, (hgreg11 .x30).trans hd10_30⟩
              obtain ⟨dEnd, fSteps, hfcps, hfle, hfpc, hfreal, hfcf, hf29, hf30⟩ := htail_join
              have hcf_all : ControlFrame cB dEnd heap :=
                (CellControl64.of_memory hd8_mem).trans (hcopy.controls.trans
                  ((CellControl64.of_memory hl_t0.2.2.1).trans hfcf))
              refine ⟨dEnd, 4 + 2 + 13 + 2 + 13 + (6 * Digit32Cell.usedLength d8 (srcCell.pointer cfg heap) + 8) + 1 + fSteps,
                4 + 2 + 14 + 2 + 14 + (6 * Digit32Cell.usedLength d8 (srcCell.pointer cfg heap) + 8) + 1 + fSteps,
                (((((((((hl1.1.trans hl2.1).trans hl3.1).trans hl4.1).trans hm1.1).trans hp1.1).trans hm2.1).trans hp2.1).trans hcopy.execution).trans hl_t0.1).trans hfcps,
                by omega, by omega, hfpc, hf29,
                (hcf_all SLOT_R (by unfold SLOT_R; decide)).trans ((hcBslot SLOT_R).trans hcstR),
                (hcf_all SLOT_K (by unfold SLOT_K; decide)).trans ((hcBslot SLOT_K).trans ((hcstSlots SLOT_K (by unfold SLOT_K; decide)
                  (by unfold SLOT_K SLOT_R; decide) (by unfold SLOT_K SLOT_TMP0; decide)).trans
                  ((hstSlots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotK))),
                ?_⟩
              intro cNext hcNpc hcN29 hcN30 hcNR hcNframe
              refine ⟨hcNpc, hcN29, hcN30.trans hf30, hcNR, ?_, ?_, cmNew,
                (hfreal.of_slot_store acc.space (by unfold SLOT_R; decide) hcNframe).weaken (fun b hb => by
                  rcases hb with h | ⟨hk, r', hr', hidx⟩
                  · exact Or.inr (Or.inl h)
                  · by_cases heq : r' = r
                    · subst heq; left; cases b; dsimp at hk hidx; subst hk; subst hidx; rfl
                    · exact Or.inr (Or.inr ⟨hk, r', by omega, hidx⟩)), ?_, ?_⟩
              · exact (hcNframe _ (slots_apart heap SLOT_TMP0 SLOT_R (by have := acc.space; have := scratchBytes_le_total cfg; omega)
                  (by unfold SLOT_TMP0; decide) (by unfold SLOT_R; decide) (by unfold SLOT_TMP0 SLOT_R; decide))).trans
                  ((hcf_all SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans ((hcBslot SLOT_TMP0).trans hcstT0))
              · intro slot hlt hneR hneT
                exact (hcNframe _ (slots_apart heap slot SLOT_R (by have := acc.space; have := scratchBytes_le_total cfg; omega)
                  hlt (by unfold SLOT_R; decide) hneR)).trans
                  ((hcf_all slot hlt).trans ((hcBslot slot).trans (hcstSlots slot hlt hneR hneT)))
              · intro ac hac
                have hne : ac ≠ dstCell := hac r (Nat.lt_succ_self r)
                simp only [cmNew, updateMap, hne, ↓reduceIte]
                exact hcmFrame ac (fun r' hr' => hac r' (Nat.lt_succ_of_lt hr'))
              · intro r' hr'
                by_cases heq : r'.val = r
                · have hfin : r' = ⟨r, hr⟩ := Fin.ext heq; subst hfin
                  simp [cmNew, updateMap, dstCell]
                · have hlt' : r'.val < r := by omega
                  have hne : AnyCell.bkz ⟨.bkzBlock, 128 * u + r'.val⟩ ≠ dstCell := by
                    intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega
                  simp only [cmNew, updateMap, hne, ↓reduceIte]
                  exact hcmPrev r' hlt')
            0 aCol0 (Nat.zero_le k) hCol0
        obtain ⟨_, hcE29, hcE30, _, _, hcEslots, cmEnd, hcmEndReal, hcmEndFrame, hcmEndPrev⟩ := hColEndInv
        refine ⟨cEnd, (1 + 8 + 1 + 1 + 1 + nSteps + 1 + 1) + colS,
          (1 + 8 + 1 + 1 + 1 + nSteps + 1 + 1) + colC,
          hpref_row.trans hColCps, by omega, by omega, hColEndPc, hColEnd29.trans hcE29,
          (mem_at hColEndMem).trans ((hcEslots SLOT_U (by unfold SLOT_U; decide)
            (by unfold SLOT_U SLOT_R; decide) (by unfold SLOT_U SLOT_TMP0; decide)).trans hstU),
          (mem_at hColEndMem).trans ((hcEslots SLOT_S (by unfold SLOT_S; decide)
            (by unfold SLOT_S SLOT_R; decide) (by unfold SLOT_S SLOT_TMP0; decide)).trans
            ((hstSlots SLOT_S (by unfold SLOT_S; decide) (by unfold SLOT_S SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotS)),
          ?_⟩
        intro sNext hsNpc hsN29 hsN30 hsNU hsNframe
        refine ⟨hsNpc, hsN29, hsN30.trans (hColEnd30.trans hcE30), hsNU, ?_,
          cmEnd, wMap1,
          ((hcmEndReal.of_mem_eq hColEndMem).of_slot_store acc.space (by unfold SLOT_U; decide) hsNframe).weaken
            (fun b ⟨hk, u', hu', r', hr', hidx⟩ => by
              by_cases heq : u' = u
              · subst heq; exact Or.inr ⟨hk, r', hr', hidx⟩
              · exact Or.inl ⟨hk, u', by omega, r', hr', hidx⟩),
          ?_, ?_, ?_, ?_⟩
        · intro slot hlt hnot
          have hneU : slot ≠ SLOT_U := fun h => hnot (by simp [h])
          have hneR : slot ≠ SLOT_R := fun h => hnot (by simp [h])
          have hneT : slot ≠ SLOT_TMP0 := fun h => hnot (by simp [h])
          exact (hsNframe _ (slots_apart heap slot SLOT_U (by have := acc.space; have := scratchBytes_le_total cfg; omega)
            hlt (by unfold SLOT_U; decide) hneU)).trans
            ((mem_at hColEndMem).trans ((hcEslots slot hlt hneR hneT).trans (hstSlots slot hlt hnot)))
        · intro ac hac
          exact (hcmEndFrame ac (fun r' _ => hac u r')).trans (hCellsFrame ac hac)
        · intro u' hu' r
          by_cases heq : u'.val = u
          · have hfin : u' = ⟨u, hu⟩ := Fin.ext heq; subst hfin
            exact hcmEndPrev r r.isLt
          · have hlt' : u'.val < u := by omega
            have hne : ∀ r' < k, AnyCell.bkz ⟨.bkzBlock, 128 * u'.val + r'⟩ ≠ AnyCell.bkz ⟨.bkzBlock, 128 * u + r'⟩ := by
              intro r' _; intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega
            have hne2 : ∀ r' < k, AnyCell.bkz ⟨.bkzBlock, 128 * u'.val + r.val⟩ ≠ AnyCell.bkz ⟨.bkzBlock, 128 * u + r'⟩ := by
              intro r' hr'; intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega
            rw [hcmEndFrame _ hne2]
            exact hBlockPrev u' hlt' r
        · intro w hw
          have hne : w ≠ ⟨.bkzBestZ, u⟩ := hw ⟨u, hu⟩
          simp only [wMap1, updateMap, hne, ↓reduceIte]
          exact hWordsFrame w hw
        · intro u'
          by_cases heq : u'.val = u
          · have hfin : u' = ⟨u, hu⟩ := Fin.ext heq; subst hfin
            simp [wMap1, updateMap]
          · have hne : BkzWord.mk .bkzBestZ u'.val ≠ ⟨.bkzBestZ, u⟩ := fun h => heq (BkzWord.mk.inj h).2
            simp only [wMap1, updateMap, hne, ↓reduceIte]
            rw [hBestPrev u']
            have hiff : (u'.val < u + 1) ↔ (u'.val < u) := by omega
            simp [hiff])
      0 sLoop0 (Nat.zero_le s) hOuter0
  obtain ⟨_, hE29, hE30, _, hEslots, cFinal, wFinal, hEreal, hEcells, hEblock, hEwords, hEbest⟩ := hEndInv
  have hLoopS' : lSteps ≤ s * (k * 92 + 40) + 4 := by
    have hmul : s * (k * 92 + 33 + 7) = s * (k * 92 + 40) := rfl
    omega
  have hLoopC' : lCycles ≤ s * (k * 94 + 40) + 4 := by
    have hmul : s * (k * 94 + 33 + 7) = s * (k * 94 + 40) := rfl
    omega
  refine ⟨tEnd, 1 + 1 + lSteps, 1 + 1 + lCycles, cFinal, wFinal,
    (ha0.1.trans ha1.1).trans hLoopCps, by omega, by omega, hEndPc,
    hEreal.of_mem_eq hEndMem, hEcells, ?_, hEwords, ?_, ?_, hEnd29.trans hE29, hEnd30.trans hE30⟩
  · intro u r
    rw [hEblock u u.isLt r, negateNegRowsAux_entry]
    have hin : pos ≤ pos + u.val ∧ pos + u.val < pos + s := by omega
    rw [dite_eq_left hin]
    simp only [Nat.add_sub_cancel_left, Fin.eta]
  · intro u; simpa [u.isLt] using hEbest u
  · intro slot hlt hnot
    exact (mem_at hEndMem).trans (hEslots slot hlt hnot)

/-! ## Block 17: `bkz_insert_euclid` (`4721..4992`) -/

/-- Helper 17a: Swap loop (`4762..4852`), swapping rows `i` and `j` of `bkzBlock` across `r = 0..k-1`. -/
private theorem euclid_swap_loop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k i j : Nat} (hcfg : cfg.valid)
    (hk1 : 1 ≤ k) (hkn : k ≤ 128) (hi : i < cfg.beta) (hj : j < cfg.beta) (hij : i ≠ j)
    (hHead : CodeSlice (bkzImage cfg) IDX_EU_SWAP_HEAD (loopHead SLOT_R SLOT_K IDX_EU_SWAP_HEAD IDX_EU_SWAP_EXIT))
    (hB0 : CodeSlice (bkzImage cfg) 4766 [.LD .x21 .x29 (immediate SLOT_TMP1), .LD .x23 .x29 (immediate SLOT_R)])
    (hB1 : CodeSlice (bkzImage cfg) 4768 (matrixIdx .x24 .x21 .x23))
    (hB2 : CodeSlice (bkzImage cfg) 4770 (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)))
    (hB3 : CodeSlice (bkzImage cfg) 4783 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0))
    (hB4 : CodeSlice (bkzImage cfg) 4789 [.JAL .x1 (jalOff 4789 LEAF_COPY), .LD .x21 .x29 (immediate SLOT_TMP0), .LD .x23 .x29 (immediate SLOT_R)])
    (hB5 : CodeSlice (bkzImage cfg) 4792 (matrixIdx .x24 .x21 .x23))
    (hB6 : CodeSlice (bkzImage cfg) 4794 (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)))
    (hB7 : CodeSlice (bkzImage cfg) 4807 [.LD .x21 .x29 (immediate SLOT_TMP1)])
    (hB8 : CodeSlice (bkzImage cfg) 4808 (matrixIdx .x24 .x21 .x23))
    (hB9 : CodeSlice (bkzImage cfg) 4810 (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)))
    (hB10 : CodeSlice (bkzImage cfg) 4823 [.JAL .x1 (jalOff 4823 LEAF_COPY)])
    (hB11 : CodeSlice (bkzImage cfg) 4824 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0))
    (hB12 : CodeSlice (bkzImage cfg) 4830 [.LD .x21 .x29 (immediate SLOT_TMP0), .LD .x23 .x29 (immediate SLOT_R)])
    (hB13 : CodeSlice (bkzImage cfg) 4832 (matrixIdx .x24 .x21 .x23))
    (hB14 : CodeSlice (bkzImage cfg) 4834 (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)))
    (hB15 : CodeSlice (bkzImage cfg) 4847 [.JAL .x1 (jalOff 4847 LEAF_COPY)])
    (hTail : CodeSlice (bkzImage cfg) IDX_EU_SWAP_TAIL (loopTail SLOT_R IDX_EU_SWAP_TAIL IDX_EU_SWAP_HEAD))
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hliveI : ∀ r < k, live ⟨.bkzBlock, 128 * i + r⟩)
    (hliveJ : ∀ r < k, live ⟨.bkzBlock, 128 * j + r⟩)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_EU_SWAP_HEAD)
    (hbase0 : s0.getReg .x29 = BitVec.ofNat 64 heap) (hdim0 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslotR : s0.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 0)
    (hslotK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hslotT0 : s0.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 j)
    (hslotT1 : s0.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 i)
    (realizes0 : RealizesLive cfg s0 heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t steps cycles cells',
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ k * 255 + 4 ∧ cycles ≤ k * 260 + 4 ∧
      t.pc = pcAt IDX_EU_SWAP_EXIT ∧
      RealizesLive cfg t heap live cells' words ∧
      (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ →
        (∀ r < k, ac ≠ .bkz ⟨.bkzBlock, 128 * i + r⟩ ∧ ac ≠ .bkz ⟨.bkzBlock, 128 * j + r⟩) →
        cells' ac = cells ac) ∧
      (∀ r < k, cells' (.bkz ⟨.bkzBlock, 128 * i + r⟩) = cells (.bkz ⟨.bkzBlock, 128 * j + r⟩)) ∧
      (∀ r < k, cells' (.bkz ⟨.bkzBlock, 128 * j + r⟩) = cells (.bkz ⟨.bkzBlock, 128 * i + r⟩)) ∧
      (∀ slot < 64, slot ≠ SLOT_R → t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k := by
  have hβ128 : cfg.beta ≤ 128 := le_trans hcfg.2.2.2 hcfg.2.1
  have hbk_base_lt : BkzCellKind.bkzBlock.base cfg + 16 < 2 ^ 33 := bkzRegion_base_lt cfg hβ128 .bkzBlock
  have hbk_str_lt : BkzCellKind.bkzBlock.stride cfg < 2 ^ 33 := bkzCellKind_stride_lt cfg hβ128 .bkzBlock
  let Inv : Nat → State → Prop := fun r st =>
    st.pc = pcAt IDX_EU_SWAP_HEAD ∧
    st.getReg .x29 = BitVec.ofNat 64 heap ∧
    st.getReg .x30 = BitVec.ofNat 64 k ∧
    st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
    (∀ slot < 64, slot ≠ SLOT_R → st.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
    ∃ cm,
      RealizesLive cfg st heap live cm words ∧
      (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ →
        (∀ r' < r, ac ≠ .bkz ⟨.bkzBlock, 128 * i + r'⟩ ∧ ac ≠ .bkz ⟨.bkzBlock, 128 * j + r'⟩) →
        cm ac = cells ac) ∧
      (∀ r' < r, cm (.bkz ⟨.bkzBlock, 128 * i + r'⟩) = cells (.bkz ⟨.bkzBlock, 128 * j + r'⟩)) ∧
      (∀ r' < r, cm (.bkz ⟨.bkzBlock, 128 * j + r'⟩) = cells (.bkz ⟨.bkzBlock, 128 * i + r'⟩))
  have hInv0 : Inv 0 s0 :=
    ⟨hpc0, hbase0, hdim0, hslotR, fun _ _ _ => rfl, cells, realizes0,
     fun _ _ _ => rfl, fun _ hr => by omega, fun _ hr => by omega⟩
  have hState : ∀ r st, r ≤ k → Inv r st →
      st.pc = pcAt IDX_EU_SWAP_HEAD ∧ st.getReg .x29 = BitVec.ofNat 64 heap ∧
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
      st.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k := fun r st _ hI =>
    ⟨hI.1, hI.2.1, hI.2.2.2.1,
      (hI.2.2.2.2.1 SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_R; decide)).trans hslotK⟩
  obtain ⟨tEnd, lS, lC, hCps, hS, hC, hPc, sEnd, hEndInv, hEndMem, hEnd29, hEnd30⟩ :=
    forLoop_at (cfg := cfg) (regions := regions) (heap := heap)
      (slotIdx := SLOT_R) (slotBound := SLOT_K)
      (headIdx := IDX_EU_SWAP_HEAD) (tailIdx := IDX_EU_SWAP_TAIL) (exitIdx := IDX_EU_SWAP_EXIT)
      (bound := k) (bodySteps := 248) (bodyCycles := 253)
      (by unfold IDX_EU_SWAP_HEAD; omega) (by unfold IDX_EU_SWAP_TAIL; omega) (by unfold IDX_EU_SWAP_EXIT; omega)
      (by unfold SLOT_R; decide) (by unfold SLOT_K; decide) (by omega)
      hHead hTail acc Inv hState (by
        intro r st hr hI sB hBpc hBmem hB29 hB30 _ _
        obtain ⟨_, _, hst30, hstR, hstSlots, cm, hcmReal, hcmFrame, hcmI, hcmJ⟩ := hI
        have hBreal := hcmReal.of_mem_eq hBmem
        have hBslot : ∀ slot, sB.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
          fun slot => mem_at hBmem
        have hB30k : sB.getReg .x30 = BitVec.ofNat 64 k := hB30.trans hst30
        have hBT0 : sB.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 j :=
          (hBslot SLOT_TMP0).trans ((hstSlots SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by unfold SLOT_TMP0 SLOT_R; decide)).trans hslotT0)
        have hBT1 : sB.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 i :=
          (hBslot SLOT_TMP1).trans ((hstSlots SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by unfold SLOT_TMP1 SLOT_R; decide)).trans hslotT1)
        have hBR : sB.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r := (hBslot SLOT_R).trans hstR
        let cI : AnyCell := .bkz ⟨.bkzBlock, 128 * i + r⟩
        let cJ : AnyCell := .bkz ⟨.bkzBlock, 128 * j + r⟩
        let cW0 : AnyCell := .base ⟨.wide, 0⟩
        have hcI_p : cI.placed cfg := by
          change 128 * i + r < cfg.beta * 128
          have : (i + 1) * 128 ≤ cfg.beta * 128 := Nat.mul_le_mul_right 128 (by omega); omega
        have hcJ_p : cJ.placed cfg := by
          change 128 * j + r < cfg.beta * 128
          have : (j + 1) * 128 ≤ cfg.beta * 128 := Nat.mul_le_mul_right 128 (by omega); omega
        have hcW0_p : cW0.placed cfg := by change 0 < 4; omega
        have hcIJ : cI ≠ cJ := by intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega
        -- Copy 1: `wide[0] := bkzBlock[i, r]` (`4766..4789`)
        have q1 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4766) (by omega)
          .x21 (by decide) (by unfold SLOT_TMP1; decide) hB0.head sB hBpc hB29 acc
        let u1 := execInstrBr sB (.LD .x21 .x29 (immediate SLOT_TMP1))
        have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 i := q1.2.2.2.1.trans hBT1
        have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap := (q1.2.2.2.2 .x29 (by decide)).trans hB29
        have hu1_30 : u1.getReg .x30 = BitVec.ofNat 64 k := (q1.2.2.2.2 .x30 (by decide)).trans hB30k
        have q2 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4767) (by omega)
          .x23 (by decide) (by unfold SLOT_R; decide) hB0.tail.head u1 q1.2.1 hu1_29 acc
        let u2 := execInstrBr u1 (.LD .x23 .x29 (immediate SLOT_R))
        have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 i := (q2.2.2.2.2 .x21 (by decide)).trans hu1_21
        have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 r := q2.2.2.2.1.trans ((mem_at q1.2.2.1).trans hBR)
        have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 heap := (q2.2.2.2.2 .x29 (by decide)).trans hu1_29
        have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 k := (q2.2.2.2.2 .x30 (by decide)).trans hu1_30
        have q3 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 4768) (by omega)
          .x24 .x21 .x23 (by decide) (by decide) (by omega) hB1 u2 q2.2.1 hu2_21 hu2_23
        let u3 := runBlock (matrixIdx .x24 .x21 .x23) u2
        have q4 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4770) (by omega)
          .x18 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
          (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg) hbk_base_lt hbk_str_lt
          hB2 u3 q3.2.1 ((q3.2.2.2.2 .x29 (by decide)).trans hu2_29) q3.2.2.2.1
        let u4 := runBlock (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)) u3
        have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 heap :=
          (q4.2.2.2.2 .x29 (by decide) (by decide)).trans ((q3.2.2.2.2 .x29 (by decide)).trans hu2_29)
        have hu4_30 : u4.getReg .x30 = BitVec.ofNat 64 k :=
          (q4.2.2.2.2 .x30 (by decide) (by decide)).trans ((q3.2.2.2.2 .x30 (by decide)).trans hu2_30)
        have q5 := loadCellPtrConst_at (whole := bkzImage cfg) (regions := regions) (start := 4783) (by omega)
          .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) hB3 u4 q4.2.1 hu4_29
        let u5 := runBlock (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0) u4
        have hu5_mem : u5.mem = sB.mem := q5.2.2.1.trans (q4.2.2.1.trans (q3.2.2.1.trans (q2.2.2.1.trans q1.2.2.1)))
        have hu5_18 : u5.getReg .x18 = cI.pointer cfg heap := (q5.2.2.2.2 .x18 (by decide)).trans q4.2.2.2.1
        have hu5_20 : u5.getReg .x20 = cW0.pointer cfg heap := by
          simpa only [cW0, AnyCell.pointer, Cell.pointer, Cell.offset] using q5.2.2.2.1
        have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 heap := (q5.2.2.2.2 .x29 (by decide)).trans hu4_29
        have hu5_30 : u5.getReg .x30 = BitVec.ofNat 64 k := (q5.2.2.2.2 .x30 (by decide)).trans hu4_30
        have hlenI : Digit32Cell.usedLength u5 (cI.pointer cfg heap) ≤ 8 :=
          ((hBreal.of_mem_eq hu5_mem).cellValid cI hcI_p (hliveI r hr)).1.fits
        obtain ⟨u6, hcp1, _⟩ := call_copy_live (cfg := cfg) (regions := regions) (caller := 4789) (by omega)
          hB4.head u5 q5.2.1 (hBreal.of_mem_eq hu5_mem) acc cI cW0 hcI_p hcW0_p (hliveI r hr) (base_ne_bkz _ _) hu5_18 hu5_20
          _ rfl (by change _ ≤ 26584; omega)
        have hu6_29 : u6.getReg .x29 = BitVec.ofNat 64 heap := (hcp1.registers .x29 (Or.inl rfl)).trans hu5_29
        have hu6_30 : u6.getReg .x30 = BitVec.ofNat 64 k := (hcp1.registers .x30 (Or.inr rfl)).trans hu5_30
        have hu6_cf : ControlFrame sB u6 heap := (CellControl64.of_memory hu5_mem).trans hcp1.controls
        -- Copy 2: `bkzBlock[i, r] := bkzBlock[j, r]` (`4790..4823`)
        have q6 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4790) (by omega)
          .x21 (by decide) (by unfold SLOT_TMP0; decide) hB4.tail.head u6 hcp1.pc hu6_29 acc
        let u7 := execInstrBr u6 (.LD .x21 .x29 (immediate SLOT_TMP0))
        have hu7_21 : u7.getReg .x21 = BitVec.ofNat 64 j :=
          q6.2.2.2.1.trans ((hu6_cf SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans hBT0)
        have hu7_29 : u7.getReg .x29 = BitVec.ofNat 64 heap := (q6.2.2.2.2 .x29 (by decide)).trans hu6_29
        have hu7_30 : u7.getReg .x30 = BitVec.ofNat 64 k := (q6.2.2.2.2 .x30 (by decide)).trans hu6_30
        have q7 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4791) (by omega)
          .x23 (by decide) (by unfold SLOT_R; decide) (hB4.tail.tail.of_eq (by omega)).head u7 q6.2.1 hu7_29 acc
        let u8 := execInstrBr u7 (.LD .x23 .x29 (immediate SLOT_R))
        have hu8_21 : u8.getReg .x21 = BitVec.ofNat 64 j := (q7.2.2.2.2 .x21 (by decide)).trans hu7_21
        have hu8_23 : u8.getReg .x23 = BitVec.ofNat 64 r :=
          q7.2.2.2.1.trans ((mem_at q6.2.2.1).trans ((hu6_cf SLOT_R (by unfold SLOT_R; decide)).trans hBR))
        have hu8_29 : u8.getReg .x29 = BitVec.ofNat 64 heap := (q7.2.2.2.2 .x29 (by decide)).trans hu7_29
        have hu8_30 : u8.getReg .x30 = BitVec.ofNat 64 k := (q7.2.2.2.2 .x30 (by decide)).trans hu7_30
        have q8 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 4792) (by omega)
          .x24 .x21 .x23 (by decide) (by decide) (by omega) hB5 u8 q7.2.1 hu8_21 hu8_23
        let u9 := runBlock (matrixIdx .x24 .x21 .x23) u8
        have q9 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4794) (by omega)
          .x18 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
          (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg) hbk_base_lt hbk_str_lt
          hB6 u9 q8.2.1 ((q8.2.2.2.2 .x29 (by decide)).trans hu8_29) q8.2.2.2.1
        let u10 := runBlock (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)) u9
        have hu10_18 : u10.getReg .x18 = cJ.pointer cfg heap := q9.2.2.2.1
        have hu10_23 : u10.getReg .x23 = BitVec.ofNat 64 r :=
          (q9.2.2.2.2 .x23 (by decide) (by decide)).trans ((q8.2.2.2.2 .x23 (by decide)).trans hu8_23)
        have hu10_29 : u10.getReg .x29 = BitVec.ofNat 64 heap :=
          (q9.2.2.2.2 .x29 (by decide) (by decide)).trans ((q8.2.2.2.2 .x29 (by decide)).trans hu8_29)
        have hu10_30 : u10.getReg .x30 = BitVec.ofNat 64 k :=
          (q9.2.2.2.2 .x30 (by decide) (by decide)).trans ((q8.2.2.2.2 .x30 (by decide)).trans hu8_30)
        have hu10_mem : u10.mem = u6.mem := q9.2.2.1.trans (q8.2.2.1.trans (q7.2.2.1.trans q6.2.2.1))
        have q10 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4807) (by omega)
          .x21 (by decide) (by unfold SLOT_TMP1; decide) hB7.head u10 q9.2.1 hu10_29 acc
        let u11 := execInstrBr u10 (.LD .x21 .x29 (immediate SLOT_TMP1))
        have hu11_21 : u11.getReg .x21 = BitVec.ofNat 64 i :=
          q10.2.2.2.1.trans ((mem_at hu10_mem).trans ((hu6_cf SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans hBT1))
        have hu11_23 : u11.getReg .x23 = BitVec.ofNat 64 r := (q10.2.2.2.2 .x23 (by decide)).trans hu10_23
        have hu11_18 : u11.getReg .x18 = cJ.pointer cfg heap := (q10.2.2.2.2 .x18 (by decide)).trans hu10_18
        have hu11_29 : u11.getReg .x29 = BitVec.ofNat 64 heap := (q10.2.2.2.2 .x29 (by decide)).trans hu10_29
        have hu11_30 : u11.getReg .x30 = BitVec.ofNat 64 k := (q10.2.2.2.2 .x30 (by decide)).trans hu10_30
        have q11 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 4808) (by omega)
          .x24 .x21 .x23 (by decide) (by decide) (by omega) hB8 u11 q10.2.1 hu11_21 hu11_23
        let u12 := runBlock (matrixIdx .x24 .x21 .x23) u11
        have q12 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4810) (by omega)
          .x20 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
          (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg) hbk_base_lt hbk_str_lt
          hB9 u12 q11.2.1 ((q11.2.2.2.2 .x29 (by decide)).trans hu11_29) q11.2.2.2.1
        let u13 := runBlock (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)) u12
        have hu13_mem : u13.mem = u6.mem := q12.2.2.1.trans (q11.2.2.1.trans (q10.2.2.1.trans hu10_mem))
        have hu13_18 : u13.getReg .x18 = cJ.pointer cfg heap :=
          (q12.2.2.2.2 .x18 (by decide) (by decide)).trans ((q11.2.2.2.2 .x18 (by decide)).trans hu11_18)
        have hu13_20 : u13.getReg .x20 = cI.pointer cfg heap := q12.2.2.2.1
        have hu13_29 : u13.getReg .x29 = BitVec.ofNat 64 heap :=
          (q12.2.2.2.2 .x29 (by decide) (by decide)).trans ((q11.2.2.2.2 .x29 (by decide)).trans hu11_29)
        have hu13_30 : u13.getReg .x30 = BitVec.ofNat 64 k :=
          (q12.2.2.2.2 .x30 (by decide) (by decide)).trans ((q11.2.2.2.2 .x30 (by decide)).trans hu11_30)
        have hlenJ : Digit32Cell.usedLength u13 (cJ.pointer cfg heap) ≤ 8 :=
          ((hcp1.realizes.of_mem_eq hu13_mem).cellValid cJ hcJ_p (hliveJ r hr)).1.fits
        obtain ⟨u14, hcp2, _⟩ := call_copy_live (cfg := cfg) (regions := regions) (caller := 4823) (by omega)
          hB10.head u13 q12.2.1 (hcp1.realizes.of_mem_eq hu13_mem) acc cJ cI hcJ_p hcI_p (hliveJ r hr) hcIJ hu13_18 hu13_20
          _ rfl (by change _ ≤ 8; omega)
        have hcp2_real : RealizesLive cfg u14 heap live _ words := hcp2.realizes.weaken (fun _ h => Or.inr h)
        have hu14_29 : u14.getReg .x29 = BitVec.ofNat 64 heap := (hcp2.registers .x29 (Or.inl rfl)).trans hu13_29
        have hu14_30 : u14.getReg .x30 = BitVec.ofNat 64 k := (hcp2.registers .x30 (Or.inr rfl)).trans hu13_30
        have hu14_cf : ControlFrame sB u14 heap := hu6_cf.trans ((CellControl64.of_memory hu13_mem).trans hcp2.controls)
        -- Copy 3: `bkzBlock[j, r] := wide[0]` (`4824..4847`)
        have q13 := loadCellPtrConst_at (whole := bkzImage cfg) (regions := regions) (start := 4824) (by omega)
          .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) hB11 u14 hcp2.pc hu14_29
        let u15 := runBlock (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0) u14
        have hu15_18 : u15.getReg .x18 = cW0.pointer cfg heap := by
          simpa only [cW0, AnyCell.pointer, Cell.pointer, Cell.offset] using q13.2.2.2.1
        have hu15_29 : u15.getReg .x29 = BitVec.ofNat 64 heap := (q13.2.2.2.2 .x29 (by decide)).trans hu14_29
        have hu15_30 : u15.getReg .x30 = BitVec.ofNat 64 k := (q13.2.2.2.2 .x30 (by decide)).trans hu14_30
        have q14 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4830) (by omega)
          .x21 (by decide) (by unfold SLOT_TMP0; decide) hB12.head u15 q13.2.1 hu15_29 acc
        let u16 := execInstrBr u15 (.LD .x21 .x29 (immediate SLOT_TMP0))
        have hu16_21 : u16.getReg .x21 = BitVec.ofNat 64 j :=
          q14.2.2.2.1.trans ((mem_at q13.2.2.1).trans ((hu14_cf SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans hBT0))
        have hu16_18 : u16.getReg .x18 = cW0.pointer cfg heap := (q14.2.2.2.2 .x18 (by decide)).trans hu15_18
        have hu16_29 : u16.getReg .x29 = BitVec.ofNat 64 heap := (q14.2.2.2.2 .x29 (by decide)).trans hu15_29
        have hu16_30 : u16.getReg .x30 = BitVec.ofNat 64 k := (q14.2.2.2.2 .x30 (by decide)).trans hu15_30
        have q15 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4831) (by omega)
          .x23 (by decide) (by unfold SLOT_R; decide) hB12.tail.head u16 q14.2.1 hu16_29 acc
        let u17 := execInstrBr u16 (.LD .x23 .x29 (immediate SLOT_R))
        have hu17_21 : u17.getReg .x21 = BitVec.ofNat 64 j := (q15.2.2.2.2 .x21 (by decide)).trans hu16_21
        have hu17_23 : u17.getReg .x23 = BitVec.ofNat 64 r :=
          q15.2.2.2.1.trans ((mem_at (q14.2.2.1.trans q13.2.2.1)).trans
            ((hu14_cf SLOT_R (by unfold SLOT_R; decide)).trans hBR))
        have hu17_18 : u17.getReg .x18 = cW0.pointer cfg heap := (q15.2.2.2.2 .x18 (by decide)).trans hu16_18
        have hu17_29 : u17.getReg .x29 = BitVec.ofNat 64 heap := (q15.2.2.2.2 .x29 (by decide)).trans hu16_29
        have hu17_30 : u17.getReg .x30 = BitVec.ofNat 64 k := (q15.2.2.2.2 .x30 (by decide)).trans hu16_30
        have q16 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 4832) (by omega)
          .x24 .x21 .x23 (by decide) (by decide) (by omega) hB13 u17 q15.2.1 hu17_21 hu17_23
        let u18 := runBlock (matrixIdx .x24 .x21 .x23) u17
        have q17 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4834) (by omega)
          .x20 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
          (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg) hbk_base_lt hbk_str_lt
          hB14 u18 q16.2.1 ((q16.2.2.2.2 .x29 (by decide)).trans hu17_29) q16.2.2.2.1
        let u19 := runBlock (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)) u18
        have hu19_mem : u19.mem = u14.mem := q17.2.2.1.trans (q16.2.2.1.trans (q15.2.2.1.trans (q14.2.2.1.trans q13.2.2.1)))
        have hu19_18 : u19.getReg .x18 = cW0.pointer cfg heap :=
          (q17.2.2.2.2 .x18 (by decide) (by decide)).trans ((q16.2.2.2.2 .x18 (by decide)).trans hu17_18)
        have hu19_20 : u19.getReg .x20 = cJ.pointer cfg heap := q17.2.2.2.1
        have hu19_29 : u19.getReg .x29 = BitVec.ofNat 64 heap :=
          (q17.2.2.2.2 .x29 (by decide) (by decide)).trans ((q16.2.2.2.2 .x29 (by decide)).trans hu17_29)
        have hu19_30 : u19.getReg .x30 = BitVec.ofNat 64 k :=
          (q17.2.2.2.2 .x30 (by decide) (by decide)).trans ((q16.2.2.2.2 .x30 (by decide)).trans hu17_30)
        -- `usedLength wide[0] ≤ 8` because `wide[0]` holds the copied `cI` value (`< 2^(32*8)`!)
        have hlenW0 : Digit32Cell.usedLength u19 (cW0.pointer cfg heap) ≤ 8 := by
          have hvW0 := ((hcp2_real.of_mem_eq hu19_mem).cellValid cW0 hcW0_p trivial)
          have hvalI : (cm cI).natAbs < 2 ^ (32 * 8) := by
            have hvI := (hBreal.cellValid cI hcI_p (hliveI r hr))
            rw [← hvI.2]
            have habs : (Digit32Cell.value sB (cI.pointer cfg heap)).natAbs =
                Digit32.value (Digit32Cell.words sB (cI.pointer cfg heap)) := by
              unfold Digit32Cell.value Digit32Cell.signedValue
              cases Digit32Cell.sign sB (cI.pointer cfg heap) <;> simp
            rw [habs]
            have hbd := Digit32.value_bound _ hvI.1.digits
            have hlen : (Digit32Cell.words sB (cI.pointer cfg heap)).length ≤ 8 := by
              rw [Digit32Cell.words, LimbMemory.readWords_length]; exact hvI.1.fits
            have hpow : Digit32.base ^ (Digit32Cell.words sB (cI.pointer cfg heap)).length ≤ 2 ^ (32 * 8) := by
              rw [show Digit32.base = 2 ^ 32 from rfl, Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) hlen
            exact Nat.lt_of_lt_of_le hbd hpow
          have hveq : Digit32Cell.value u19 (cW0.pointer cfg heap) = cm cI := by
            simpa [updateMap, cW0, cI] using hvW0.2
          exact usedLength_le_of_natAbs_lt hvW0.1 (by omega) (by rw [hveq]; exact hvalI)
        obtain ⟨u20, hcp3, _⟩ := call_copy_live (cfg := cfg) (regions := regions) (caller := 4847) (by omega)
          hB15.head u19 q17.2.1 (hcp2_real.of_mem_eq hu19_mem) acc cW0 cJ hcW0_p hcJ_p trivial (bkz_ne_base _ _)
          hu19_18 hu19_20 _ rfl (by change _ ≤ 8; omega)
        have hu20_29 : u20.getReg .x29 = BitVec.ofNat 64 heap := (hcp3.registers .x29 (Or.inl rfl)).trans hu19_29
        have hu20_30 : u20.getReg .x30 = BitVec.ofNat 64 k := (hcp3.registers .x30 (Or.inr rfl)).trans hu19_30
        have hu20_cf : ControlFrame sB u20 heap := hu14_cf.trans ((CellControl64.of_memory hu19_mem).trans hcp3.controls)
        have hcA := ((((q1.1.trans q2.1).trans q3.1).trans q4.1).trans q5.1).trans hcp1.execution
        have hcB := ((((((q6.1.trans q7.1).trans q8.1).trans q9.1).trans q10.1).trans q11.1).trans q12.1).trans hcp2.execution
        have hcC := ((((q13.1.trans q14.1).trans q15.1).trans q16.1).trans q17.1).trans hcp3.execution
        refine ⟨u20, _, _, (hcA.trans hcB).trans hcC, by omega, by omega, hcp3.pc, hu20_29,
          (hu20_cf SLOT_R (by unfold SLOT_R; decide)).trans hBR,
          (hu20_cf SLOT_K (by unfold SLOT_K; decide)).trans ((hBslot SLOT_K).trans
            ((hstSlots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_R; decide)).trans hslotK)),
          ?_⟩
        intro sNext hsNpc hsN29 hsN30 hsNR hsNframe
        have hcmI_val : cm cI = cells cI := hcmFrame cI (bkz_ne_base _ _) (fun r' hr' =>
          ⟨fun h => by have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega,
           fun h => by have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega⟩)
        have hcmJ_val : cm cJ = cells cJ := hcmFrame cJ (bkz_ne_base _ _) (fun r' hr' =>
          ⟨fun h => by have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega,
           fun h => by have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega⟩)
        refine ⟨hsNpc, hsN29, hsN30.trans hu20_30, hsNR, ?_,
          _, (hcp3.realizes.weaken (fun _ h => Or.inr h)).of_slot_store acc.space (by unfold SLOT_R; decide) hsNframe, ?_, ?_, ?_⟩
        · intro slot hlt hneR
          exact (hsNframe _ (slots_apart heap slot SLOT_R (by have := acc.space; have := scratchBytes_le_total cfg; omega)
            hlt (by unfold SLOT_R; decide) hneR)).trans
            ((hu20_cf slot hlt).trans ((hBslot slot).trans (hstSlots slot hlt hneR)))
        · intro ac hneW0 hneIJ
          have hneI : ac ≠ cI := (hneIJ r (Nat.lt_succ_self r)).1
          have hneJ : ac ≠ cJ := (hneIJ r (Nat.lt_succ_self r)).2
          simp only [updateMap, hneJ, hneI, hneW0, cW0, ↓reduceIte]
          exact hcmFrame ac hneW0 (fun r' hr' => hneIJ r' (Nat.lt_succ_of_lt hr'))
        · intro r' hr'
          by_cases heq : r' = r
          · subst heq; simp [updateMap, cI, cJ, cW0, hcIJ, hcmJ_val]
          · have hlt' : r' < r := by omega
            have hn1 : AnyCell.bkz ⟨.bkzBlock, 128 * i + r'⟩ ≠ cJ := by intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega
            have hn2 : AnyCell.bkz ⟨.bkzBlock, 128 * i + r'⟩ ≠ cI := by intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega
            simp only [updateMap, hn1, hn2, reduceCtorEq, ↓reduceIte]
            exact hcmI r' hlt'
        · intro r' hr'
          by_cases heq : r' = r
          · subst heq; simp [updateMap, cI, cJ, cW0, hcmI_val]
          · have hlt' : r' < r := by omega
            have hn1 : AnyCell.bkz ⟨.bkzBlock, 128 * j + r'⟩ ≠ cJ := by intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega
            have hn2 : AnyCell.bkz ⟨.bkzBlock, 128 * j + r'⟩ ≠ cI := by intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega
            simp only [updateMap, hn1, hn2, reduceCtorEq, ↓reduceIte]
            exact hcmJ r' hlt')
      0 s0 (Nat.zero_le k) hInv0
  obtain ⟨_, hE29, hE30, _, hEslots, cmEnd, hEreal, hEframe, hEI, hEJ⟩ := hEndInv
  exact ⟨tEnd, lS, lC, cmEnd, hCps, by omega, by omega, hPc, hEreal.of_mem_eq hEndMem,
    hEframe, hEI, hEJ, fun slot hlt hne => (mem_at hEndMem).trans (hEslots slot hlt hne),
    hEnd29.trans hE29, hEnd30.trans hE30⟩

/-- Helper 17b: AXPY loop (`4895..4987`), computing `bkzBlock[i, r] += q * bkzBlock[j, r]`
where `bkzSmall[0]` already holds `q` (`usedLength ≤ 2`) and every updated entry satisfies `< 2^(32*8)`. -/
private theorem euclid_axpy_loop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k i j : Nat} (hcfg : cfg.valid)
    (hk1 : 1 ≤ k) (hkn : k ≤ 128) (hi : i < cfg.beta) (hj : j < cfg.beta) (hij : i ≠ j)
    (hHead : CodeSlice (bkzImage cfg) IDX_EU_AXPY_HEAD (loopHead SLOT_R SLOT_K IDX_EU_AXPY_HEAD IDX_EU_AXPY_EXIT))
    (hB0 : CodeSlice (bkzImage cfg) 4899 (loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0))
    (hB1 : CodeSlice (bkzImage cfg) 4905 [.LD .x21 .x29 (immediate SLOT_TMP0), .LD .x23 .x29 (immediate SLOT_R)])
    (hB2 : CodeSlice (bkzImage cfg) 4907 (matrixIdx .x24 .x21 .x23))
    (hB3 : CodeSlice (bkzImage cfg) 4909 (loadCellPtrReg .x19 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)))
    (hB4 : CodeSlice (bkzImage cfg) 4922 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0))
    (hB5 : CodeSlice (bkzImage cfg) 4928 [.JAL .x1 (jalOff 4928 LEAF_MUL), .LD .x21 .x29 (immediate SLOT_TMP1), .LD .x23 .x29 (immediate SLOT_R)])
    (hB6 : CodeSlice (bkzImage cfg) 4931 (matrixIdx .x24 .x21 .x23))
    (hB7 : CodeSlice (bkzImage cfg) 4933 (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)))
    (hB8 : CodeSlice (bkzImage cfg) 4946 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0))
    (hB9 : CodeSlice (bkzImage cfg) 4952 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1))
    (hB10 : CodeSlice (bkzImage cfg) 4958 [.JAL .x1 (jalOff 4958 LEAF_ADD)])
    (hB11 : CodeSlice (bkzImage cfg) 4959 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1))
    (hB12 : CodeSlice (bkzImage cfg) 4965 [.LD .x21 .x29 (immediate SLOT_TMP1), .LD .x23 .x29 (immediate SLOT_R)])
    (hB13 : CodeSlice (bkzImage cfg) 4967 (matrixIdx .x24 .x21 .x23))
    (hB14 : CodeSlice (bkzImage cfg) 4969 (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)))
    (hB15 : CodeSlice (bkzImage cfg) 4982 [.JAL .x1 (jalOff 4982 LEAF_COPY)])
    (hTail : CodeSlice (bkzImage cfg) IDX_EU_AXPY_TAIL (loopTail SLOT_R IDX_EU_AXPY_TAIL IDX_EU_AXPY_HEAD))
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word} (q : Int)
    (hliveSm : live ⟨.bkzSmall, 0⟩)
    (hliveI : ∀ r < k, live ⟨.bkzBlock, 128 * i + r⟩)
    (hliveJ : ∀ r < k, live ⟨.bkzBlock, 128 * j + r⟩)
    (hq : cells (.bkz ⟨.bkzSmall, 0⟩) = q)
    (hresBound : ∀ r < k,
      (cells (.bkz ⟨.bkzBlock, 128 * i + r⟩) + q * cells (.bkz ⟨.bkzBlock, 128 * j + r⟩)).natAbs < 2 ^ (32 * 8))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_EU_AXPY_HEAD)
    (hbase0 : s0.getReg .x29 = BitVec.ofNat 64 heap) (hdim0 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslotR : s0.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 0)
    (hslotK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hslotT0 : s0.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 j)
    (hslotT1 : s0.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 i)
    (realizes0 : RealizesLive cfg s0 heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t steps cycles cells',
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ k * 900 + 4 ∧ cycles ≤ k * 900 + 4 ∧
      t.pc = pcAt IDX_EU_AXPY_EXIT ∧
      RealizesLive cfg t heap live cells' words ∧
      (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ → ac ≠ .base ⟨.wide, 1⟩ →
        (∀ r < k, ac ≠ .bkz ⟨.bkzBlock, 128 * i + r⟩) → cells' ac = cells ac) ∧
      (∀ r < k, cells' (.bkz ⟨.bkzBlock, 128 * i + r⟩) =
        cells (.bkz ⟨.bkzBlock, 128 * i + r⟩) + q * cells (.bkz ⟨.bkzBlock, 128 * j + r⟩)) ∧
      (∀ slot < 64, slot ≠ SLOT_R → t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k := by
  have hβ128 : cfg.beta ≤ 128 := le_trans hcfg.2.2.2 hcfg.2.1
  have hbk_base_lt : BkzCellKind.bkzBlock.base cfg + 16 < 2 ^ 33 := bkzRegion_base_lt cfg hβ128 .bkzBlock
  have hbk_str_lt : BkzCellKind.bkzBlock.stride cfg < 2 ^ 33 := bkzCellKind_stride_lt cfg hβ128 .bkzBlock
  have hsm_base_lt : BkzCellKind.bkzSmall.base cfg + 16 + BkzCellKind.bkzSmall.stride cfg * 0 < 2 ^ 33 := by
    have := bkzRegion_base_lt cfg hβ128 .bkzSmall
    dsimp only [BkzCellKind.base, BkzCellKind.toRegion]
    omega
  let Inv : Nat → State → Prop := fun r st =>
    st.pc = pcAt IDX_EU_AXPY_HEAD ∧
    st.getReg .x29 = BitVec.ofNat 64 heap ∧
    st.getReg .x30 = BitVec.ofNat 64 k ∧
    st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
    (∀ slot < 64, slot ≠ SLOT_R → st.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
    ∃ cm,
      RealizesLive cfg st heap live cm words ∧
      (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ → ac ≠ .base ⟨.wide, 1⟩ →
        (∀ r' < r, ac ≠ .bkz ⟨.bkzBlock, 128 * i + r'⟩) → cm ac = cells ac) ∧
      (∀ r' < r, cm (.bkz ⟨.bkzBlock, 128 * i + r'⟩) =
        cells (.bkz ⟨.bkzBlock, 128 * i + r'⟩) + q * cells (.bkz ⟨.bkzBlock, 128 * j + r'⟩))
  have hInv0 : Inv 0 s0 :=
    ⟨hpc0, hbase0, hdim0, hslotR, fun _ _ _ => rfl, cells, realizes0,
     fun _ _ _ _ => rfl, fun _ hr => by omega⟩
  have hState : ∀ r st, r ≤ k → Inv r st →
      st.pc = pcAt IDX_EU_AXPY_HEAD ∧ st.getReg .x29 = BitVec.ofNat 64 heap ∧
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
      st.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k := fun r st _ hI =>
    ⟨hI.1, hI.2.1, hI.2.2.2.1,
      (hI.2.2.2.2.1 SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_R; decide)).trans hslotK⟩
  obtain ⟨tEnd, lS, lC, hCps, hS, hC, hPc, sEnd, hEndInv, hEndMem, hEnd29, hEnd30⟩ :=
    forLoop_at (cfg := cfg) (regions := regions) (heap := heap)
      (slotIdx := SLOT_R) (slotBound := SLOT_K)
      (headIdx := IDX_EU_AXPY_HEAD) (tailIdx := IDX_EU_AXPY_TAIL) (exitIdx := IDX_EU_AXPY_EXIT)
      (bound := k) (bodySteps := 890) (bodyCycles := 890)
      (by unfold IDX_EU_AXPY_HEAD; omega) (by unfold IDX_EU_AXPY_TAIL; omega) (by unfold IDX_EU_AXPY_EXIT; omega)
      (by unfold SLOT_R; decide) (by unfold SLOT_K; decide) (by omega)
      hHead hTail acc Inv hState (by
        intro r st hr hI sB hBpc hBmem hB29 hB30 _ _
        obtain ⟨_, _, hst30, hstR, hstSlots, cm, hcmReal, hcmFrame, hcmPrev⟩ := hI
        have hBreal := hcmReal.of_mem_eq hBmem
        have hBslot : ∀ slot, sB.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
          fun slot => mem_at hBmem
        have hB30k : sB.getReg .x30 = BitVec.ofNat 64 k := hB30.trans hst30
        have hBT0 : sB.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 j :=
          (hBslot SLOT_TMP0).trans ((hstSlots SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by unfold SLOT_TMP0 SLOT_R; decide)).trans hslotT0)
        have hBT1 : sB.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 i :=
          (hBslot SLOT_TMP1).trans ((hstSlots SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by unfold SLOT_TMP1 SLOT_R; decide)).trans hslotT1)
        have hBR : sB.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r := (hBslot SLOT_R).trans hstR
        let cSm : AnyCell := .bkz ⟨.bkzSmall, 0⟩
        let cI : AnyCell := .bkz ⟨.bkzBlock, 128 * i + r⟩
        let cJ : AnyCell := .bkz ⟨.bkzBlock, 128 * j + r⟩
        let cW0 : AnyCell := .base ⟨.wide, 0⟩
        let cW1 : AnyCell := .base ⟨.wide, 1⟩
        have hcSm_p : cSm.placed cfg := by change 0 < 2; omega
        have hcI_p : cI.placed cfg := by
          change 128 * i + r < cfg.beta * 128
          have : (i + 1) * 128 ≤ cfg.beta * 128 := Nat.mul_le_mul_right 128 (by omega); omega
        have hcJ_p : cJ.placed cfg := by
          change 128 * j + r < cfg.beta * 128
          have : (j + 1) * 128 ≤ cfg.beta * 128 := Nat.mul_le_mul_right 128 (by omega); omega
        have hcW0_p : cW0.placed cfg := by change 0 < 4; omega
        have hcW1_p : cW1.placed cfg := by change 1 < 4; omega
        -- 1. `wide[0] := bkzSmall[0] * bkzBlock[j, r]` (`4899..4928`)
        have q0 := loadCellPtrConst_at (whole := bkzImage cfg) (regions := regions) (start := 4899) (by omega)
          .x18 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
          hsm_base_lt hB0 sB hBpc hB29
        let u0 := runBlock (loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0) sB
        have hu0_18 : u0.getReg .x18 = cSm.pointer cfg heap := q0.2.2.2.1
        have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 heap := (q0.2.2.2.2 .x29 (by decide)).trans hB29
        have hu0_30 : u0.getReg .x30 = BitVec.ofNat 64 k := (q0.2.2.2.2 .x30 (by decide)).trans hB30k
        have q1 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4905) (by omega)
          .x21 (by decide) (by unfold SLOT_TMP0; decide) hB1.head u0 q0.2.1 hu0_29 acc
        let u1 := execInstrBr u0 (.LD .x21 .x29 (immediate SLOT_TMP0))
        have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 j := q1.2.2.2.1.trans ((mem_at q0.2.2.1).trans hBT0)
        have hu1_18 : u1.getReg .x18 = cSm.pointer cfg heap := (q1.2.2.2.2 .x18 (by decide)).trans hu0_18
        have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap := (q1.2.2.2.2 .x29 (by decide)).trans hu0_29
        have hu1_30 : u1.getReg .x30 = BitVec.ofNat 64 k := (q1.2.2.2.2 .x30 (by decide)).trans hu0_30
        have q2 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4906) (by omega)
          .x23 (by decide) (by unfold SLOT_R; decide) hB1.tail.head u1 q1.2.1 hu1_29 acc
        let u2 := execInstrBr u1 (.LD .x23 .x29 (immediate SLOT_R))
        have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 j := (q2.2.2.2.2 .x21 (by decide)).trans hu1_21
        have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 r := q2.2.2.2.1.trans ((mem_at (q1.2.2.1.trans q0.2.2.1)).trans hBR)
        have hu2_18 : u2.getReg .x18 = cSm.pointer cfg heap := (q2.2.2.2.2 .x18 (by decide)).trans hu1_18
        have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 heap := (q2.2.2.2.2 .x29 (by decide)).trans hu1_29
        have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 k := (q2.2.2.2.2 .x30 (by decide)).trans hu1_30
        have q3 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 4907) (by omega)
          .x24 .x21 .x23 (by decide) (by decide) (by omega) hB2 u2 q2.2.1 hu2_21 hu2_23
        let u3 := runBlock (matrixIdx .x24 .x21 .x23) u2
        have q4 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4909) (by omega)
          .x19 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
          (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg) hbk_base_lt hbk_str_lt
          hB3 u3 q3.2.1 ((q3.2.2.2.2 .x29 (by decide)).trans hu2_29) q3.2.2.2.1
        let u4 := runBlock (loadCellPtrReg .x19 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)) u3
        have hu4_18 : u4.getReg .x18 = cSm.pointer cfg heap :=
          (q4.2.2.2.2 .x18 (by decide) (by decide)).trans ((q3.2.2.2.2 .x18 (by decide)).trans hu2_18)
        have hu4_19 : u4.getReg .x19 = cJ.pointer cfg heap := q4.2.2.2.1
        have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 heap :=
          (q4.2.2.2.2 .x29 (by decide) (by decide)).trans ((q3.2.2.2.2 .x29 (by decide)).trans hu2_29)
        have hu4_30 : u4.getReg .x30 = BitVec.ofNat 64 k :=
          (q4.2.2.2.2 .x30 (by decide) (by decide)).trans ((q3.2.2.2.2 .x30 (by decide)).trans hu2_30)
        have q5 := loadCellPtrConst_at (whole := bkzImage cfg) (regions := regions) (start := 4922) (by omega)
          .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) hB4 u4 q4.2.1 hu4_29
        let u5 := runBlock (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0) u4
        have hu5_mem : u5.mem = sB.mem :=
          q5.2.2.1.trans (q4.2.2.1.trans (q3.2.2.1.trans (q2.2.2.1.trans (q1.2.2.1.trans q0.2.2.1))))
        have hu5_18 : u5.getReg .x18 = cSm.pointer cfg heap := (q5.2.2.2.2 .x18 (by decide)).trans hu4_18
        have hu5_19 : u5.getReg .x19 = cJ.pointer cfg heap := (q5.2.2.2.2 .x19 (by decide)).trans hu4_19
        have hu5_20 : u5.getReg .x20 = cW0.pointer cfg heap := by
          simpa only [cW0, AnyCell.pointer, Cell.pointer, Cell.offset] using q5.2.2.2.1
        have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 heap := (q5.2.2.2.2 .x29 (by decide)).trans hu4_29
        have hu5_30 : u5.getReg .x30 = BitVec.ofNat 64 k := (q5.2.2.2.2 .x30 (by decide)).trans hu4_30
        have hlenSm : Digit32Cell.usedLength u5 (cSm.pointer cfg heap) ≤ 2 :=
          ((hBreal.of_mem_eq hu5_mem).cellValid cSm hcSm_p hliveSm).1.fits
        have hlenJ : Digit32Cell.usedLength u5 (cJ.pointer cfg heap) ≤ 8 :=
          ((hBreal.of_mem_eq hu5_mem).cellValid cJ hcJ_p (hliveJ r hr)).1.fits
        obtain ⟨u6, mS, mC, hmul, hmS_le, hmC_le⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4928) (by omega)
          hB5.head u5 q5.2.1 (hBreal.of_mem_eq hu5_mem) acc cSm cJ cW0 hcSm_p hcJ_p hcW0_p
          hliveSm (hliveJ r hr) (base_ne_bkz _ _) (base_ne_bkz _ _) hu5_18 hu5_19 hu5_20 _ _ rfl rfl (by change _ ≤ 26584; omega)
        have hmC_bd : mC ≤ 372 := by nlinarith
        have hu6_29 : u6.getReg .x29 = BitVec.ofNat 64 heap := (hmul.registers .x29 (Or.inl rfl)).trans hu5_29
        have hu6_30 : u6.getReg .x30 = BitVec.ofNat 64 k := (hmul.registers .x30 (Or.inr rfl)).trans hu5_30
        have hu6_cf : ControlFrame sB u6 heap := (CellControl64.of_memory hu5_mem).trans hmul.controls
        -- 2. `wide[1] := bkzBlock[i, r] + wide[0]` (`4929..4958`)
        have q6 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4929) (by omega)
          .x21 (by decide) (by unfold SLOT_TMP1; decide) hB5.tail.head u6 hmul.pc hu6_29 acc
        let u7 := execInstrBr u6 (.LD .x21 .x29 (immediate SLOT_TMP1))
        have hu7_21 : u7.getReg .x21 = BitVec.ofNat 64 i :=
          q6.2.2.2.1.trans ((hu6_cf SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans hBT1)
        have hu7_29 : u7.getReg .x29 = BitVec.ofNat 64 heap := (q6.2.2.2.2 .x29 (by decide)).trans hu6_29
        have hu7_30 : u7.getReg .x30 = BitVec.ofNat 64 k := (q6.2.2.2.2 .x30 (by decide)).trans hu6_30
        have q7 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4930) (by omega)
          .x23 (by decide) (by unfold SLOT_R; decide) (hB5.tail.tail.of_eq (by omega)).head u7 q6.2.1 hu7_29 acc
        let u8 := execInstrBr u7 (.LD .x23 .x29 (immediate SLOT_R))
        have hu8_21 : u8.getReg .x21 = BitVec.ofNat 64 i := (q7.2.2.2.2 .x21 (by decide)).trans hu7_21
        have hu8_23 : u8.getReg .x23 = BitVec.ofNat 64 r :=
          q7.2.2.2.1.trans ((mem_at q6.2.2.1).trans ((hu6_cf SLOT_R (by unfold SLOT_R; decide)).trans hBR))
        have hu8_29 : u8.getReg .x29 = BitVec.ofNat 64 heap := (q7.2.2.2.2 .x29 (by decide)).trans hu7_29
        have hu8_30 : u8.getReg .x30 = BitVec.ofNat 64 k := (q7.2.2.2.2 .x30 (by decide)).trans hu7_30
        have q8 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 4931) (by omega)
          .x24 .x21 .x23 (by decide) (by decide) (by omega) hB6 u8 q7.2.1 hu8_21 hu8_23
        let u9 := runBlock (matrixIdx .x24 .x21 .x23) u8
        have q9 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4933) (by omega)
          .x18 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
          (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg) hbk_base_lt hbk_str_lt
          hB7 u9 q8.2.1 ((q8.2.2.2.2 .x29 (by decide)).trans hu8_29) q8.2.2.2.1
        let u10 := runBlock (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)) u9
        have hu10_18 : u10.getReg .x18 = cI.pointer cfg heap := q9.2.2.2.1
        have hu10_29 : u10.getReg .x29 = BitVec.ofNat 64 heap :=
          (q9.2.2.2.2 .x29 (by decide) (by decide)).trans ((q8.2.2.2.2 .x29 (by decide)).trans hu8_29)
        have hu10_30 : u10.getReg .x30 = BitVec.ofNat 64 k :=
          (q9.2.2.2.2 .x30 (by decide) (by decide)).trans ((q8.2.2.2.2 .x30 (by decide)).trans hu8_30)
        have q10 := loadCellPtrConst_at (whole := bkzImage cfg) (regions := regions) (start := 4946) (by omega)
          .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) hB8 u10 q9.2.1 hu10_29
        let u11 := runBlock (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0) u10
        have hu11_18 : u11.getReg .x18 = cI.pointer cfg heap := (q10.2.2.2.2 .x18 (by decide)).trans hu10_18
        have hu11_19 : u11.getReg .x19 = cW0.pointer cfg heap := by
          simpa only [cW0, AnyCell.pointer, Cell.pointer, Cell.offset] using q10.2.2.2.1
        have hu11_29 : u11.getReg .x29 = BitVec.ofNat 64 heap := (q10.2.2.2.2 .x29 (by decide)).trans hu10_29
        have hu11_30 : u11.getReg .x30 = BitVec.ofNat 64 k := (q10.2.2.2.2 .x30 (by decide)).trans hu10_30
        have q11 := loadCellPtrConst_at (whole := bkzImage cfg) (regions := regions) (start := 4952) (by omega)
          .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (by decide) hB9 u11 q10.2.1 hu11_29
        let u12 := runBlock (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1) u11
        have hu12_mem : u12.mem = u6.mem :=
          q11.2.2.1.trans (q10.2.2.1.trans (q9.2.2.1.trans (q8.2.2.1.trans (q7.2.2.1.trans q6.2.2.1))))
        have hu12_18 : u12.getReg .x18 = cI.pointer cfg heap := (q11.2.2.2.2 .x18 (by decide)).trans hu11_18
        have hu12_19 : u12.getReg .x19 = cW0.pointer cfg heap := (q11.2.2.2.2 .x19 (by decide)).trans hu11_19
        have hu12_20 : u12.getReg .x20 = cW1.pointer cfg heap := by
          simpa only [cW1, AnyCell.pointer, Cell.pointer, Cell.offset] using q11.2.2.2.1
        have hu12_29 : u12.getReg .x29 = BitVec.ofNat 64 heap := (q11.2.2.2.2 .x29 (by decide)).trans hu11_29
        have hu12_30 : u12.getReg .x30 = BitVec.ofNat 64 k := (q11.2.2.2.2 .x30 (by decide)).trans hu11_30
        have hlenI : Digit32Cell.usedLength u12 (cI.pointer cfg heap) ≤ 8 :=
          ((hmul.realizes.of_mem_eq hu12_mem).cellValid cI hcI_p (hliveI r hr)).1.fits
        have hlenW0 : Digit32Cell.usedLength u12 (cW0.pointer cfg heap) ≤ 10 := by
          have hvW0 := (hmul.realizes.of_mem_eq hu12_mem).cellValid cW0 hcW0_p trivial
          have hvalSm : (cm cSm).natAbs < 2 ^ (32 * 2) := by
            have hv := (hBreal.cellValid cSm hcSm_p hliveSm)
            rw [← hv.2]
            have habs : (Digit32Cell.value sB (cSm.pointer cfg heap)).natAbs =
                Digit32.value (Digit32Cell.words sB (cSm.pointer cfg heap)) := by
              unfold Digit32Cell.value Digit32Cell.signedValue
              cases Digit32Cell.sign sB (cSm.pointer cfg heap) <;> simp
            rw [habs]
            have hbd := Digit32.value_bound _ hv.1.digits
            have hlen : (Digit32Cell.words sB (cSm.pointer cfg heap)).length ≤ 2 := by
              rw [Digit32Cell.words, LimbMemory.readWords_length]; exact hv.1.fits
            have hpow : Digit32.base ^ (Digit32Cell.words sB (cSm.pointer cfg heap)).length ≤ 2 ^ (32 * 2) := by
              rw [show Digit32.base = 2 ^ 32 from rfl, Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) hlen
            exact Nat.lt_of_lt_of_le hbd hpow
          have hvalJ : (cm cJ).natAbs < 2 ^ (32 * 8) := by
            have hv := (hBreal.cellValid cJ hcJ_p (hliveJ r hr))
            rw [← hv.2]
            have habs : (Digit32Cell.value sB (cJ.pointer cfg heap)).natAbs =
                Digit32.value (Digit32Cell.words sB (cJ.pointer cfg heap)) := by
              unfold Digit32Cell.value Digit32Cell.signedValue
              cases Digit32Cell.sign sB (cJ.pointer cfg heap) <;> simp
            rw [habs]
            have hbd := Digit32.value_bound _ hv.1.digits
            have hlen : (Digit32Cell.words sB (cJ.pointer cfg heap)).length ≤ 8 := by
              rw [Digit32Cell.words, LimbMemory.readWords_length]; exact hv.1.fits
            have hpow : Digit32.base ^ (Digit32Cell.words sB (cJ.pointer cfg heap)).length ≤ 2 ^ (32 * 8) := by
              rw [show Digit32.base = 2 ^ 32 from rfl, Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) hlen
            exact Nat.lt_of_lt_of_le hbd hpow
          have hprod : (cm cSm * cm cJ).natAbs < 2 ^ (32 * 10) := by
            rw [Int.natAbs_mul]
            exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hvalSm hvalJ) (by decide)
          have hveq : Digit32Cell.value u12 (cW0.pointer cfg heap) = cm cSm * cm cJ := by
            simpa [updateMap, cW0] using hvW0.2
          exact usedLength_le_of_natAbs_lt hvW0.1 (by omega) (by rw [hveq]; exact hprod)
        obtain ⟨u13, aC, hadd, haC_le⟩ := call_add_sub_live (cfg := cfg) (regions := regions) (caller := 4958)
          false (by omega) hB10.head u12 q11.2.1 (hmul.realizes.of_mem_eq hu12_mem) acc cI cW0 cW1
          hcI_p hcW0_p hcW1_p (hliveI r hr) trivial (base_ne_bkz _ _) (by decide) hu12_18 hu12_19 hu12_20 _ _ rfl rfl
          (by change _ ≤ 26584; omega)
        have haC_bd : aC ≤ 342 := by omega
        have hu13_29 : u13.getReg .x29 = BitVec.ofNat 64 heap := (hadd.registers .x29 (Or.inl rfl)).trans hu12_29
        have hu13_30 : u13.getReg .x30 = BitVec.ofNat 64 k := (hadd.registers .x30 (Or.inr rfl)).trans hu12_30
        have hu13_cf : ControlFrame sB u13 heap := hu6_cf.trans ((CellControl64.of_memory hu12_mem).trans hadd.controls)
        -- 3. `bkzBlock[i, r] := wide[1]` (`4959..4982`)
        have q12 := loadCellPtrConst_at (whole := bkzImage cfg) (regions := regions) (start := 4959) (by omega)
          .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (by decide) hB11 u13 hadd.pc hu13_29
        let u14 := runBlock (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1) u13
        have hu14_18 : u14.getReg .x18 = cW1.pointer cfg heap := by
          simpa only [cW1, AnyCell.pointer, Cell.pointer, Cell.offset] using q12.2.2.2.1
        have hu14_29 : u14.getReg .x29 = BitVec.ofNat 64 heap := (q12.2.2.2.2 .x29 (by decide)).trans hu13_29
        have hu14_30 : u14.getReg .x30 = BitVec.ofNat 64 k := (q12.2.2.2.2 .x30 (by decide)).trans hu13_30
        have q13 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4965) (by omega)
          .x21 (by decide) (by unfold SLOT_TMP1; decide) hB12.head u14 q12.2.1 hu14_29 acc
        let u15 := execInstrBr u14 (.LD .x21 .x29 (immediate SLOT_TMP1))
        have hu15_21 : u15.getReg .x21 = BitVec.ofNat 64 i :=
          q13.2.2.2.1.trans ((mem_at q12.2.2.1).trans ((hu13_cf SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans hBT1))
        have hu15_18 : u15.getReg .x18 = cW1.pointer cfg heap := (q13.2.2.2.2 .x18 (by decide)).trans hu14_18
        have hu15_29 : u15.getReg .x29 = BitVec.ofNat 64 heap := (q13.2.2.2.2 .x29 (by decide)).trans hu14_29
        have hu15_30 : u15.getReg .x30 = BitVec.ofNat 64 k := (q13.2.2.2.2 .x30 (by decide)).trans hu14_30
        have q14 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4966) (by omega)
          .x23 (by decide) (by unfold SLOT_R; decide) hB12.tail.head u15 q13.2.1 hu15_29 acc
        let u16 := execInstrBr u15 (.LD .x23 .x29 (immediate SLOT_R))
        have hu16_21 : u16.getReg .x21 = BitVec.ofNat 64 i := (q14.2.2.2.2 .x21 (by decide)).trans hu15_21
        have hu16_23 : u16.getReg .x23 = BitVec.ofNat 64 r :=
          q14.2.2.2.1.trans ((mem_at (q13.2.2.1.trans q12.2.2.1)).trans
            ((hu13_cf SLOT_R (by unfold SLOT_R; decide)).trans hBR))
        have hu16_18 : u16.getReg .x18 = cW1.pointer cfg heap := (q14.2.2.2.2 .x18 (by decide)).trans hu15_18
        have hu16_29 : u16.getReg .x29 = BitVec.ofNat 64 heap := (q14.2.2.2.2 .x29 (by decide)).trans hu15_29
        have hu16_30 : u16.getReg .x30 = BitVec.ofNat 64 k := (q14.2.2.2.2 .x30 (by decide)).trans hu15_30
        have q15 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 4967) (by omega)
          .x24 .x21 .x23 (by decide) (by decide) (by omega) hB13 u16 q14.2.1 hu16_21 hu16_23
        let u17 := runBlock (matrixIdx .x24 .x21 .x23) u16
        have q16 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4969) (by omega)
          .x20 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
          (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg) hbk_base_lt hbk_str_lt
          hB14 u17 q15.2.1 ((q15.2.2.2.2 .x29 (by decide)).trans hu16_29) q15.2.2.2.1
        let u18 := runBlock (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)) u17
        have hu18_mem : u18.mem = u13.mem := q16.2.2.1.trans (q15.2.2.1.trans (q14.2.2.1.trans (q13.2.2.1.trans q12.2.2.1)))
        have hu18_18 : u18.getReg .x18 = cW1.pointer cfg heap :=
          (q16.2.2.2.2 .x18 (by decide) (by decide)).trans ((q15.2.2.2.2 .x18 (by decide)).trans hu16_18)
        have hu18_20 : u18.getReg .x20 = cI.pointer cfg heap := q16.2.2.2.1
        have hu18_29 : u18.getReg .x29 = BitVec.ofNat 64 heap :=
          (q16.2.2.2.2 .x29 (by decide) (by decide)).trans ((q15.2.2.2.2 .x29 (by decide)).trans hu16_29)
        have hu18_30 : u18.getReg .x30 = BitVec.ofNat 64 k :=
          (q16.2.2.2.2 .x30 (by decide) (by decide)).trans ((q15.2.2.2.2 .x30 (by decide)).trans hu16_30)
        have hcmSm : cm cSm = q := (hcmFrame cSm (bkz_ne_base _ _) (bkz_ne_base _ _) (fun _ _ => bkzCell_ne_of_kind (by decide))).trans hq
        have hcmI_val : cm cI = cells cI :=
          hcmFrame cI (bkz_ne_base _ _) (bkz_ne_base _ _) (fun r' hr' => by intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega)
        have hcmJ_val : cm cJ = cells cJ :=
          hcmFrame cJ (bkz_ne_base _ _) (bkz_ne_base _ _) (fun r' _ => by intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega)
        have hlenW1 : Digit32Cell.usedLength u18 (cW1.pointer cfg heap) ≤ 8 := by
          have hvW1 := (hadd.realizes.of_mem_eq hu18_mem).cellValid cW1 hcW1_p trivial
          have hveq : Digit32Cell.value u18 (cW1.pointer cfg heap) = cells cI + q * cells cJ := by
            have hv := hvW1.2
            simp only [updateMap, cW1, cW0, cI, cJ, cSm, Bool.false_eq_true, ↓reduceIte,
              show AnyCell.base ⟨.wide, 1⟩ ≠ .base ⟨.wide, 0⟩ from by decide,
              bkz_ne_base] at hv
            rw [hv, hcmI_val, hcmSm, hcmJ_val]
          exact usedLength_le_of_natAbs_lt hvW1.1 (by omega) (by rw [hveq]; exact hresBound r hr)
        obtain ⟨u19, hcp, _⟩ := call_copy_live (cfg := cfg) (regions := regions) (caller := 4982) (by omega)
          hB15.head u18 q16.2.1 (hadd.realizes.of_mem_eq hu18_mem) acc cW1 cI hcW1_p hcI_p trivial (bkz_ne_base _ _)
          hu18_18 hu18_20 _ rfl (by change _ ≤ 8; omega)
        have hu19_29 : u19.getReg .x29 = BitVec.ofNat 64 heap := (hcp.registers .x29 (Or.inl rfl)).trans hu18_29
        have hu19_30 : u19.getReg .x30 = BitVec.ofNat 64 k := (hcp.registers .x30 (Or.inr rfl)).trans hu18_30
        have hu19_cf : ControlFrame sB u19 heap := hu13_cf.trans ((CellControl64.of_memory hu18_mem).trans hcp.controls)
        have hcA := (((((q0.1.trans q1.1).trans q2.1).trans q3.1).trans q4.1).trans q5.1).trans hmul.execution
        have hcB := (((((q6.1.trans q7.1).trans q8.1).trans q9.1).trans q10.1).trans q11.1).trans hadd.execution
        have hcC := ((((q12.1.trans q13.1).trans q14.1).trans q15.1).trans q16.1).trans hcp.execution
        refine ⟨u19, _, _, (hcA.trans hcB).trans hcC, by omega, by omega, hcp.pc, hu19_29,
          (hu19_cf SLOT_R (by unfold SLOT_R; decide)).trans hBR,
          (hu19_cf SLOT_K (by unfold SLOT_K; decide)).trans ((hBslot SLOT_K).trans
            ((hstSlots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_R; decide)).trans hslotK)),
          ?_⟩
        intro sNext hsNpc hsN29 hsN30 hsNR hsNframe
        refine ⟨hsNpc, hsN29, hsN30.trans hu19_30, hsNR, ?_,
          _, (hcp.realizes.weaken (fun _ h => Or.inr h)).of_slot_store acc.space (by unfold SLOT_R; decide) hsNframe, ?_, ?_⟩
        · intro slot hlt hneR
          exact (hsNframe _ (slots_apart heap slot SLOT_R (by have := acc.space; have := scratchBytes_le_total cfg; omega)
            hlt (by unfold SLOT_R; decide) hneR)).trans
            ((hu19_cf slot hlt).trans ((hBslot slot).trans (hstSlots slot hlt hneR)))
        · intro ac hneW0 hneW1 hneI
          have hneCur : ac ≠ cI := hneI r (Nat.lt_succ_self r)
          simp only [updateMap, hneCur, hneW1, hneW0, cW1, cW0, ↓reduceIte]
          exact hcmFrame ac hneW0 hneW1 (fun r' hr' => hneI r' (Nat.lt_succ_of_lt hr'))
        · intro r' hr'
          by_cases heq : r' = r
          · subst heq
            simp only [updateMap, cI, cW1, cW0, cSm, cJ, ↓reduceIte, Bool.false_eq_true,
              bkz_ne_base]
            rw [hcmI_val, hcmSm, hcmJ_val]
          · have hlt' : r' < r := by omega
            have hneCur : AnyCell.bkz ⟨.bkzBlock, 128 * i + r'⟩ ≠ cI := by
              intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega
            simp only [updateMap, hneCur, reduceCtorEq, ↓reduceIte]
            exact hcmPrev r' hlt')
      0 s0 (Nat.zero_le k) hInv0
  obtain ⟨_, hE29, hE30, _, hEslots, cmEnd, hEreal, hEframe, hEupd⟩ := hEndInv
  exact ⟨tEnd, lS, lC, cmEnd, hCps, by omega, by omega, hPc, hEreal.of_mem_eq hEndMem,
    hEframe, hEupd, fun slot hlt hne => (mem_at hEndMem).trans (hEslots slot hlt hne),
    hEnd29.trans hE29, hEnd30.trans hE30⟩

/-- Block 17 (`4721..4992`): executes the entire bottom-up Euclidean sweep `euclidSweep` on
`bkzBlock` and `bkzBestZ`, landing at `IDX_INSERT_COMMIT = 4992` with every intermediate and
final block entry bounded by `max 1 (sweepSum s z0 s) * B0 < 2^(32*8)`. -/
theorem blk17_insert_euclid_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos s B0 pairCap : Nat} (hcfg : cfg.valid)
    (hk1 : 1 ≤ k) (hkn : k ≤ 128) (hs1 : 1 ≤ s) (hsβ : s ≤ cfg.beta) (hstop : pos + s ≤ k)
    (b0 : Hex.Matrix Int k k) (z0 : Fin s → Nat) (fuelFn : Nat → Nat)
    (hB0 : ∀ u : Fin s, RowEntryLe b0 ⟨pos + u.val, by omega⟩ B0)
    (hEntryFit : max 1 (sweepSum s z0 s) * B0 < 2 ^ (32 * 8))
    (hSumBound : sweepSum s z0 s < 2 ^ 60)
    (hFuelCap : ∀ c ≤ sweepSum s z0 s, fuelFn c ≤ pairCap)
    (hFuelTerm : ∀ (M : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat),
      c ≤ sweepSum s z0 s → (euclidPairLoop M i j a c (fuelFn c)).2.2 = 0)
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hblock0 : ∀ u : Fin s, ∀ r : Fin k,
      cells (.bkz ⟨.bkzBlock, 128 * u.val + r.val⟩) = (b0.row ⟨pos + u.val, by omega⟩)[r])
    (hbestZ0 : ∀ u : Fin s, words ⟨.bkzBestZ, u.val⟩ = BitVec.ofNat 64 (z0 u))
    (hblk : CodeSlice (bkzImage cfg) IDX_INSERT_EUCLID (blk17_insertEuclid cfg))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_INSERT_EUCLID)
    (hbase0 : s0.getReg .x29 = BitVec.ofNat 64 heap) (hdim0 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslotK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hslotS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s)
    (realizes0 : RealizesLive cfg s0 heap (liveBlock s k) cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let res := euclidSweep pos hstop fuelFn (s - 1) (by omega) b0 z0
    ∃ t steps cycles cells' words',
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ (s - 1) * (pairCap * (k * 1160 + 120) + 40) + 15 ∧
      cycles ≤ (s - 1) * (pairCap * (k * 1170 + 130) + 40) + 15 ∧
      t.pc = pcAt IDX_INSERT_COMMIT ∧
      RealizesLive cfg t heap (liveBlock s k) cells' words' ∧
      (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ → ac ≠ .base ⟨.wide, 1⟩ →
        ac ≠ .bkz ⟨.bkzSmall, 0⟩ →
        (∀ u r, ac ≠ .bkz ⟨.bkzBlock, 128 * u + r⟩) → cells' ac = cells ac) ∧
      (∀ u : Fin s, ∀ r : Fin k,
        cells' (.bkz ⟨.bkzBlock, 128 * u.val + r.val⟩) = (res.1.row ⟨pos + u.val, by omega⟩)[r]) ∧
      (∀ u : Fin s, RowEntryLe res.1 ⟨pos + u.val, by omega⟩ (max 1 (sweepSum s z0 s) * B0)) ∧
      (∀ w : BkzWord, w ≠ ⟨.bkzScalarTmp, 0⟩ → (∀ u : Fin s, w ≠ ⟨.bkzBestZ, u.val⟩) → words' w = words w) ∧
      (∀ slot < 64, slot ∉ [SLOT_U, SLOT_R, SLOT_LIMIT, SLOT_TMP0, SLOT_TMP1] →
        t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  -- Slice `blk17_insertEuclid` into its 39 sequential pieces
  unfold blk17_insertEuclid at hblk
  have ⟨p0, r0⟩ := hblk.seq_cons_eq (show IDX_INSERT_EUCLID + 5 = 4726 by unfold IDX_INSERT_EUCLID; rfl)
  have ⟨p1, r1⟩ := r0.seq_cons_eq (show 4726 + (loopHead SLOT_U SLOT_LIMIT IDX_EU_OUTER_HEAD IDX_EU_OUTER_EXIT).length = 4730 by rw [len_loopHead])
  have ⟨p2, r2⟩ := r1.seq_cons_eq (show 4730 + 7 = 4737 by rfl)
  have ⟨p3, r3⟩ := r2.seq_cons_eq (show 4737 + (loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg)).length = 4745 by rw [len_loadWordAddrReg])
  have ⟨p4, r4⟩ := r3.seq_cons_eq (show 4745 + 1 = 4746 by rfl)
  have ⟨p5, r5⟩ := r4.seq_cons_eq (show 4746 + (gateNe .x23 .x0 4746 IDX_EU_OUTER_TAIL).length = 4748 by rw [len_gateNe])
  have ⟨p6, r6⟩ := r5.seq_cons_eq (show 4748 + 1 = 4749 by rfl)
  have ⟨p7, r7⟩ := r6.seq_cons_eq (show 4749 + (loadWordAddrReg .x19 .x22 (BkzWordKind.bkzBestZ.base cfg)).length = 4757 by rw [len_loadWordAddrReg])
  have ⟨p8, r8⟩ := r7.seq_cons_eq (show 4757 + 5 = 4762 by rfl)
  have ⟨p9, r9⟩ := r8.seq_cons_eq (show 4762 + (loopHead SLOT_R SLOT_K IDX_EU_SWAP_HEAD IDX_EU_SWAP_EXIT).length = 4766 by rw [len_loopHead])
  have ⟨p10, r10⟩ := r9.seq_cons_eq (show 4766 + 2 = 4768 by rfl)
  have ⟨p11, r11⟩ := r10.seq_cons_eq (show 4768 + (matrixIdx .x24 .x21 .x23).length = 4770 by rw [len_matrixIdx])
  have ⟨p12, r12⟩ := r11.seq_cons_eq (show 4770 + (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)).length = 4783 by rw [len_loadCellPtrReg])
  have ⟨p13, r13⟩ := r12.seq_cons_eq (show 4783 + (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0).length = 4789 by rw [len_loadCellPtrConst])
  have ⟨p14, r14⟩ := r13.seq_cons_eq (show 4789 + 3 = 4792 by rfl)
  have ⟨p15, r15⟩ := r14.seq_cons_eq (show 4792 + (matrixIdx .x24 .x21 .x23).length = 4794 by rw [len_matrixIdx])
  have ⟨p16, r16⟩ := r15.seq_cons_eq (show 4794 + (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)).length = 4807 by rw [len_loadCellPtrReg])
  have ⟨p17, r17⟩ := r16.seq_cons_eq (show 4807 + 1 = 4808 by rfl)
  have ⟨p18, r18⟩ := r17.seq_cons_eq (show 4808 + (matrixIdx .x24 .x21 .x23).length = 4810 by rw [len_matrixIdx])
  have ⟨p19, r19⟩ := r18.seq_cons_eq (show 4810 + (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)).length = 4823 by rw [len_loadCellPtrReg])
  have ⟨p20, r20⟩ := r19.seq_cons_eq (show 4823 + 1 = 4824 by rfl)
  have ⟨p21, r21⟩ := r20.seq_cons_eq (show 4824 + (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0).length = 4830 by rw [len_loadCellPtrConst])
  have ⟨p22, r22⟩ := r21.seq_cons_eq (show 4830 + 2 = 4832 by rfl)
  have ⟨p23, r23⟩ := r22.seq_cons_eq (show 4832 + (matrixIdx .x24 .x21 .x23).length = 4834 by rw [len_matrixIdx])
  have ⟨p24, r24⟩ := r23.seq_cons_eq (show 4834 + (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)).length = 4847 by rw [len_loadCellPtrReg])
  have ⟨p25, r25⟩ := r24.seq_cons_eq (show 4847 + 1 = 4848 by rfl)
  have ⟨p26, r26⟩ := r25.seq_cons_eq (show 4848 + (loopTail SLOT_R IDX_EU_SWAP_TAIL IDX_EU_SWAP_HEAD).length = 4852 by rw [len_loopTail])
  have ⟨p27, r27⟩ := r26.seq_cons_eq (show 4852 + 1 = 4853 by rfl)
  have ⟨p28, r28⟩ := r27.seq_cons_eq (show 4853 + (loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg)).length = 4861 by rw [len_loadWordAddrReg])
  have ⟨p29, r29⟩ := r28.seq_cons_eq (show 4861 + 1 = 4862 by rfl)
  have ⟨p30, r30⟩ := r29.seq_cons_eq (show 4862 + (gateNe .x24 .x0 4862 IDX_EU_OUTER_TAIL).length = 4864 by rw [len_gateNe])
  have ⟨p31, r31⟩ := r30.seq_cons_eq (show 4864 + 1 = 4865 by rfl)
  have ⟨p32, r32⟩ := r31.seq_cons_eq (show 4865 + (loadWordAddrReg .x19 .x22 (BkzWordKind.bkzBestZ.base cfg)).length = 4873 by rw [len_loadWordAddrReg])
  have ⟨p33, r33⟩ := r32.seq_cons_eq (show 4873 + 4 = 4877 by rfl)
  have ⟨p34, r34⟩ := r33.seq_cons_eq (show 4877 + (gateNe .x25 .x0 4877 IDX_EU_WHILE).length = 4879 by rw [len_gateNe])
  have ⟨p35, r35⟩ := r34.seq_cons_eq (show 4879 + (int64ToSmall cfg .x25 0 4879).length = 4893 by rw [len_int64ToSmall])
  have ⟨p36, r36⟩ := r35.seq_cons_eq (show 4893 + 2 = 4895 by rfl)
  have ⟨p37, r37⟩ := r36.seq_cons_eq (show 4895 + (loopHead SLOT_R SLOT_K IDX_EU_AXPY_HEAD IDX_EU_AXPY_EXIT).length = 4899 by rw [len_loopHead])
  have ⟨p38, r38⟩ := r37.seq_cons_eq (show 4899 + (loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0).length = 4905 by rw [len_loadCellPtrConst])
  have ⟨p39, r39⟩ := r38.seq_cons_eq (show 4905 + 2 = 4907 by rfl)
  have ⟨p40, r40⟩ := r39.seq_cons_eq (show 4907 + (matrixIdx .x24 .x21 .x23).length = 4909 by rw [len_matrixIdx])
  have ⟨p41, r41⟩ := r40.seq_cons_eq (show 4909 + (loadCellPtrReg .x19 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)).length = 4922 by rw [len_loadCellPtrReg])
  have ⟨p42, r42⟩ := r41.seq_cons_eq (show 4922 + (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0).length = 4928 by rw [len_loadCellPtrConst])
  have ⟨p43, r43⟩ := r42.seq_cons_eq (show 4928 + 3 = 4931 by rfl)
  have ⟨p44, r44⟩ := r43.seq_cons_eq (show 4931 + (matrixIdx .x24 .x21 .x23).length = 4933 by rw [len_matrixIdx])
  have ⟨p45, r45⟩ := r44.seq_cons_eq (show 4933 + (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)).length = 4946 by rw [len_loadCellPtrReg])
  have ⟨p46, r46⟩ := r45.seq_cons_eq (show 4946 + (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0).length = 4952 by rw [len_loadCellPtrConst])
  have ⟨p47, r47⟩ := r46.seq_cons_eq (show 4952 + (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1).length = 4958 by rw [len_loadCellPtrConst])
  have ⟨p48, r48⟩ := r47.seq_cons_eq (show 4958 + 1 = 4959 by rfl)
  have ⟨p49, r49⟩ := r48.seq_cons_eq (show 4959 + (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1).length = 4965 by rw [len_loadCellPtrConst])
  have ⟨p50, r50⟩ := r49.seq_cons_eq (show 4965 + 2 = 4967 by rfl)
  have ⟨p51, r51⟩ := r50.seq_cons_eq (show 4967 + (matrixIdx .x24 .x21 .x23).length = 4969 by rw [len_matrixIdx])
  have ⟨p52, r52⟩ := r51.seq_cons_eq (show 4969 + (loadCellPtrReg .x20 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)).length = 4982 by rw [len_loadCellPtrReg])
  have ⟨p53, r53⟩ := r52.seq_cons_eq (show 4982 + 1 = 4983 by rfl)
  have ⟨p54, r54⟩ := r53.seq_cons_eq (show 4983 + (loopTail SLOT_R IDX_EU_AXPY_TAIL IDX_EU_AXPY_HEAD).length = 4987 by rw [len_loopTail])
  have ⟨p55, r55⟩ := r54.seq_cons_eq (show 4987 + 1 = 4988 by rfl)
  have ⟨p56, _⟩ := r55.seq_cons_eq (show 4988 + (loopTail SLOT_U IDX_EU_OUTER_TAIL IDX_EU_OUTER_HEAD).length = 4992 by rw [len_loopTail])
  have hβ128 : cfg.beta ≤ 128 := le_trans hcfg.2.2.2 hcfg.2.1
  have hbz_lt : BkzWordKind.bkzBestZ.base cfg < 2 ^ 33 := by
    have := bkzRegion_base_lt cfg hβ128 .bkzBestZ; dsimp only [BkzWordKind.base, BkzWordKind.toRegion]; omega
  have hstmp_lt : BkzWordKind.bkzScalarTmp.base cfg < 2 ^ 33 := by
    have := bkzRegion_base_lt cfg hβ128 .bkzScalarTmp; dsimp only [BkzWordKind.base, BkzWordKind.toRegion]; omega
  have hsm_lt : BkzCellKind.bkzSmall.base cfg + 16 + BkzCellKind.bkzSmall.stride cfg * 0 < 2 ^ 33 := by
    have := bkzRegion_base_lt cfg hβ128 .bkzSmall; dsimp only [BkzCellKind.base, BkzCellKind.toRegion]; omega
  -- Inner `while` loop (`4736..4988`) proved by induction on `fuel`!
  have runWhile : ∀ (j : Nat) (hj : j + 1 < s) (bInit : Hex.Matrix Int k k) (a0 c0 : Nat),
      bInit.row ⟨pos + j, by omega⟩ = b0.row ⟨pos + j, by omega⟩ →
      RowEntryLe bInit ⟨pos + (j + 1), by omega⟩ (max 1 (sweepSum s z0 s) * B0) →
      a0 = z0 ⟨j, by omega⟩ → c0 ≤ sweepSum s z0 s →
      (∃ C : Fin s → Nat,
        (∀ t : Fin s, t.val < j + 1 → C t = 0) ∧
        (∀ col : Fin k, (bInit.row ⟨pos + (j + 1), by omega⟩)[col] =
          Fin.foldl s (fun acc t => acc + (C t : Int) * (b0.row ⟨pos + t.val, by omega⟩)[col]) 0) ∧
        (∀ t : Fin s, c0 * C t ≤ z0 t)) →
      ∀ (fuel : Nat) (bCur : Hex.Matrix Int k k) (aCur cCur : Nat),
      PairCombo bInit bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ a0 c0 aCur cCur →
      (euclidPairLoop bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ aCur cCur fuel).2.2 = 0 →
      ∀ (cm : AnyCell → Int) (wm : BkzWord → Word) (st : State),
      st.pc = pcAt IDX_EU_WHILE →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getReg .x30 = BitVec.ofNat 64 k →
      st.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k →
      st.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 (j + 1) →
      st.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 j →
      RealizesLive cfg st heap (liveBlock s k) cm wm →
      (∀ u : Fin s, ∀ r : Fin k, cm (.bkz ⟨.bkzBlock, 128 * u.val + r.val⟩) = (bCur.row ⟨pos + u.val, by omega⟩)[r]) →
      wm ⟨.bkzBestZ, j⟩ = BitVec.ofNat 64 aCur →
      wm ⟨.bkzBestZ, j + 1⟩ = BitVec.ofNat 64 cCur →
      let res := euclidPairLoop bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ aCur cCur fuel
      ∃ stEnd wS wC cm' wm',
        Cps (bkzImage cfg) regions st stEnd wS wC ∧
        wS ≤ fuel * (k * 1160 + 120) + 15 ∧
        wC ≤ fuel * (k * 1170 + 130) + 15 ∧
        stEnd.pc = pcAt IDX_EU_OUTER_TAIL ∧
        RealizesLive cfg stEnd heap (liveBlock s k) cm' wm' ∧
        (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ → ac ≠ .base ⟨.wide, 1⟩ →
          ac ≠ .bkz ⟨.bkzSmall, 0⟩ →
          (∀ r < k, ac ≠ .bkz ⟨.bkzBlock, 128 * j + r⟩ ∧ ac ≠ .bkz ⟨.bkzBlock, 128 * (j + 1) + r⟩) →
          cm' ac = cm ac) ∧
        (∀ u : Fin s, ∀ r : Fin k,
          cm' (.bkz ⟨.bkzBlock, 128 * u.val + r.val⟩) = (res.1.row ⟨pos + u.val, by omega⟩)[r]) ∧
        (∀ w : BkzWord, w ≠ ⟨.bkzScalarTmp, 0⟩ → w ≠ ⟨.bkzBestZ, j⟩ → w ≠ ⟨.bkzBestZ, j + 1⟩ →
          wm' w = wm w) ∧
        wm' ⟨.bkzBestZ, j⟩ = BitVec.ofNat 64 res.2.1 ∧
        wm' ⟨.bkzBestZ, j + 1⟩ = BitVec.ofNat 64 res.2.2 ∧
        (∀ slot < 64, slot ≠ SLOT_R → stEnd.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
        stEnd.getReg .x29 = BitVec.ofNat 64 heap ∧
        stEnd.getReg .x30 = BitVec.ofNat 64 k := by
    intro j hj bInit a0 c0 hRowI hRowJ_le ha0 hc0_le hC fuel
    have ha0_le : a0 ≤ sweepSum s z0 s := ha0 ▸ le_sweepSum z0 ⟨j, by omega⟩
    have hneIJ : (⟨pos + j, by omega⟩ : Fin k) ≠ ⟨pos + (j + 1), by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    induction fuel with
    | zero =>
      intro bCur aCur cCur hPC hterm cm wm st hpc h29 h30 hK hT0 hT1 hReal hBlk hWa hWc
      simp only [euclidPairLoop] at hterm ⊢
      -- Since `cCur = 0`, the head check `4736..4747` exits straight to `IDX_EU_OUTER_TAIL`!
      have hl0 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4736) (by omega)
        .x21 (by decide) (by unfold SLOT_TMP0; decide)
        (p2.tail.tail.tail.tail.tail.tail.of_eq (by omega)).head st hpc h29 acc
      let t1 := execInstrBr st (.LD .x21 .x29 (immediate SLOT_TMP0))
      have ht1_21 : t1.getReg .x21 = BitVec.ofNat 64 (j + 1) := hl0.2.2.2.1.trans hT0
      have ht1_29 : t1.getReg .x29 = BitVec.ofNat 64 heap := (hl0.2.2.2.2 .x29 (by decide)).trans h29
      have ht1_30 : t1.getReg .x30 = BitVec.ofNat 64 k := (hl0.2.2.2.2 .x30 (by decide)).trans h30
      have hl1 := loadWordAddrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4737) (by omega)
        .x18 .x21 (by decide) (by decide) (by decide) (by decide)
        (BkzWordKind.bkzBestZ.base cfg) hbz_lt (by omega) p3 t1 hl0.2.1 ht1_29 ht1_21
      let t2 := runBlock (loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg)) t1
      have ht2_mem : t2.mem = st.mem := hl1.2.2.1.trans hl0.2.2.1
      have hbzJ_p : (BkzWord.mk .bkzBestZ (j + 1)).placed cfg := by change j + 1 < cfg.beta; omega
      have hl2 := load_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4745) (by omega)
        .x23 .x18 (by decide) p4.head t2 hl1.2.1 (hReal.of_mem_eq ht2_mem) acc ⟨.bkzBestZ, j + 1⟩ hbzJ_p hl1.2.2.2.1
      let t3 := execInstrBr t2 (.LD .x23 .x18 0)
      have ht3_23 : t3.getReg .x23 = 0#64 := by rw [hl2.2.2.2.1, hWc, hterm]
      have ht3_29 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (hl2.2.2.2.2 .x29 (by decide)).trans ((hl1.2.2.2.2 .x29 (by decide) (by decide)).trans ht1_29)
      have ht3_30 : t3.getReg .x30 = BitVec.ofNat 64 k :=
        (hl2.2.2.2.2 .x30 (by decide)).trans ((hl1.2.2.2.2 .x30 (by decide) (by decide)).trans ht1_30)
      have ht3_mem : t3.mem = st.mem := hl2.2.2.1.trans ht2_mem
      obtain ⟨t4, gs, hgcps, hgst, hgpc, hgmem, hgreg⟩ :=
        gateNe_at (whole := bkzImage cfg) (regions := regions) (cur := 4746) (tgt := IDX_EU_OUTER_TAIL)
          (by omega) (by unfold IDX_EU_OUTER_TAIL; omega) .x23 .x0 p5 t3 hl2.2.1
      have hnotne : ¬ (t3.getReg .x23 ≠ t3.getReg .x0) := by rw [ht3_23]; exact not_not.mpr rfl
      simp only [hnotne, ↓reduceIte] at hgst hgpc; subst hgst
      refine ⟨t4, 12, 12, cm, wm, ((hl0.1.trans hl1.1).trans hl2.1).trans hgcps, by omega, by omega,
        hgpc, hReal.of_mem_eq (hgmem.trans ht3_mem), fun _ _ _ _ _ => rfl, hBlk, fun _ _ _ _ => rfl,
        hWa, hWc, fun slot _ _ => mem_at (hgmem.trans ht3_mem),
        (hgreg .x29).trans ht3_29, (hgreg .x30).trans ht3_30⟩
    | succ fuel ih =>
      intro bCur aCur cCur hPC hterm cm wm st hpc h29 h30 hK hT0 hT1 hReal hBlk hWa hWc
      have hbzI_p : (BkzWord.mk .bkzBestZ j).placed cfg := by change j < cfg.beta; omega
      have hbzJ_p : (BkzWord.mk .bkzBestZ (j + 1)).placed cfg := by change j + 1 < cfg.beta; omega
      -- Head check (`4736..4747`)
      have hl0 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4736) (by omega)
        .x21 (by decide) (by unfold SLOT_TMP0; decide)
        (p2.tail.tail.tail.tail.tail.tail.of_eq (by omega)).head st hpc h29 acc
      let t1 := execInstrBr st (.LD .x21 .x29 (immediate SLOT_TMP0))
      have ht1_21 : t1.getReg .x21 = BitVec.ofNat 64 (j + 1) := hl0.2.2.2.1.trans hT0
      have ht1_29 : t1.getReg .x29 = BitVec.ofNat 64 heap := (hl0.2.2.2.2 .x29 (by decide)).trans h29
      have ht1_30 : t1.getReg .x30 = BitVec.ofNat 64 k := (hl0.2.2.2.2 .x30 (by decide)).trans h30
      have hl1 := loadWordAddrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4737) (by omega)
        .x18 .x21 (by decide) (by decide) (by decide) (by decide)
        (BkzWordKind.bkzBestZ.base cfg) hbz_lt (by omega) p3 t1 hl0.2.1 ht1_29 ht1_21
      let t2 := runBlock (loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg)) t1
      have ht2_mem : t2.mem = st.mem := hl1.2.2.1.trans hl0.2.2.1
      have hl2 := load_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4745) (by omega)
        .x23 .x18 (by decide) p4.head t2 hl1.2.1 (hReal.of_mem_eq ht2_mem) acc ⟨.bkzBestZ, j + 1⟩ hbzJ_p hl1.2.2.2.1
      let t3 := execInstrBr t2 (.LD .x23 .x18 0)
      have ht3_18 : t3.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap :=
        (hl2.2.2.2.2 .x18 (by decide)).trans hl1.2.2.2.1
      have ht3_23 : t3.getReg .x23 = BitVec.ofNat 64 cCur := hl2.2.2.2.1.trans hWc
      have ht3_29 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (hl2.2.2.2.2 .x29 (by decide)).trans ((hl1.2.2.2.2 .x29 (by decide) (by decide)).trans ht1_29)
      have ht3_30 : t3.getReg .x30 = BitVec.ofNat 64 k :=
        (hl2.2.2.2.2 .x30 (by decide)).trans ((hl1.2.2.2.2 .x30 (by decide) (by decide)).trans ht1_30)
      have ht3_mem : t3.mem = st.mem := hl2.2.2.1.trans ht2_mem
      obtain ⟨t4, gs, hgcps, hgst, hgpc, hgmem, hgreg⟩ :=
        gateNe_at (whole := bkzImage cfg) (regions := regions) (cur := 4746) (tgt := IDX_EU_OUTER_TAIL)
          (by omega) (by unfold IDX_EU_OUTER_TAIL; omega) .x23 .x0 p5 t3 hl2.2.1
      have ha_lt60 : aCur < 2 ^ 60 := by have := hPC.a_le; omega
      have hc_lt60 : cCur < 2 ^ 60 := by have := hPC.c_le; omega
      by_cases hc0 : cCur = 0
      · -- Early exit: `cCur = 0`
        have hnotne : ¬ (t3.getReg .x23 ≠ t3.getReg .x0) := by
          rw [ht3_23, hc0]; exact not_not.mpr rfl
        simp only [hnotne, ↓reduceIte] at hgst hgpc; subst hgst
        have heq_res : euclidPairLoop bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ aCur cCur (fuel + 1) =
            (bCur, aCur, 0) := by unfold euclidPairLoop; simp [hc0]
        rw [heq_res]
        refine ⟨t4, 12, 12, cm, wm, ((hl0.1.trans hl1.1).trans hl2.1).trans hgcps, by omega, by omega,
          hgpc, hReal.of_mem_eq (hgmem.trans ht3_mem), fun _ _ _ _ _ => rfl, hBlk, fun _ _ _ _ => rfl,
          hWa, by rw [← hc0]; exact hWc, fun slot _ _ => mem_at (hgmem.trans ht3_mem),
          (hgreg .x29).trans ht3_29, (hgreg .x30).trans ht3_30⟩
      · -- Active iteration: `cCur ≠ 0`
        have hne0 : t3.getReg .x23 ≠ t3.getReg .x0 := by
          rw [ht3_23]; intro heq
          have hn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cCur < 2 ^ 64)] at hn
          change cCur = 0 at hn; exact hc0 hn
        rw [if_pos hne0] at hgst hgpc; subst hgst
        have ht4_mem : t4.mem = st.mem := hgmem.trans ht3_mem
        have ht4_18 : t4.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap := (hgreg .x18).trans ht3_18
        have ht4_23 : t4.getReg .x23 = BitVec.ofNat 64 cCur := (hgreg .x23).trans ht3_23
        have ht4_29 : t4.getReg .x29 = BitVec.ofNat 64 heap := (hgreg .x29).trans ht3_29
        have ht4_30 : t4.getReg .x30 = BitVec.ofNat 64 k := (hgreg .x30).trans ht3_30
        -- 4748..4761: swap `(bkzBestZ[j], bkzBestZ[j+1])`, set `SLOT_R := 0`
        have m0 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4748) (by omega)
          .x22 (by decide) (by unfold SLOT_TMP1; decide) p6.head t4 hgpc ht4_29 acc
        let t5 := execInstrBr t4 (.LD .x22 .x29 (immediate SLOT_TMP1))
        have ht5_22 : t5.getReg .x22 = BitVec.ofNat 64 j := m0.2.2.2.1.trans ((mem_at ht4_mem).trans hT1)
        have ht5_18 : t5.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap := (m0.2.2.2.2 .x18 (by decide)).trans ht4_18
        have ht5_23 : t5.getReg .x23 = BitVec.ofNat 64 cCur := (m0.2.2.2.2 .x23 (by decide)).trans ht4_23
        have ht5_29 : t5.getReg .x29 = BitVec.ofNat 64 heap := (m0.2.2.2.2 .x29 (by decide)).trans ht4_29
        have ht5_30 : t5.getReg .x30 = BitVec.ofNat 64 k := (m0.2.2.2.2 .x30 (by decide)).trans ht4_30
        have m1 := loadWordAddrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4749) (by omega)
          .x19 .x22 (by decide) (by decide) (by decide) (by decide)
          (BkzWordKind.bkzBestZ.base cfg) hbz_lt (by omega) p7 t5 m0.2.1 ht5_29 ht5_22
        let t6 := runBlock (loadWordAddrReg .x19 .x22 (BkzWordKind.bkzBestZ.base cfg)) t5
        have ht6_18 : t6.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap :=
          (m1.2.2.2.2 .x18 (by decide) (by decide)).trans ht5_18
        have ht6_19 : t6.getReg .x19 = (BkzWord.mk .bkzBestZ j).address cfg heap := m1.2.2.2.1
        have ht6_23 : t6.getReg .x23 = BitVec.ofNat 64 cCur := (m1.2.2.2.2 .x23 (by decide) (by decide)).trans ht5_23
        have ht6_29 : t6.getReg .x29 = BitVec.ofNat 64 heap := (m1.2.2.2.2 .x29 (by decide) (by decide)).trans ht5_29
        have ht6_30 : t6.getReg .x30 = BitVec.ofNat 64 k := (m1.2.2.2.2 .x30 (by decide) (by decide)).trans ht5_30
        have ht6_mem : t6.mem = st.mem := m1.2.2.1.trans (m0.2.2.1.trans ht4_mem)
        have m2 := load_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4757) (by omega)
          .x24 .x19 (by decide) p8.head t6 m1.2.1 (hReal.of_mem_eq ht6_mem) acc ⟨.bkzBestZ, j⟩ hbzI_p ht6_19
        let t7 := execInstrBr t6 (.LD .x24 .x19 0)
        have ht7_24 : t7.getReg .x24 = BitVec.ofNat 64 aCur := m2.2.2.2.1.trans hWa
        have ht7_18 : t7.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap := (m2.2.2.2.2 .x18 (by decide)).trans ht6_18
        have ht7_19 : t7.getReg .x19 = (BkzWord.mk .bkzBestZ j).address cfg heap := (m2.2.2.2.2 .x19 (by decide)).trans ht6_19
        have ht7_23 : t7.getReg .x23 = BitVec.ofNat 64 cCur := (m2.2.2.2.2 .x23 (by decide)).trans ht6_23
        have ht7_29 : t7.getReg .x29 = BitVec.ofNat 64 heap := (m2.2.2.2.2 .x29 (by decide)).trans ht6_29
        have ht7_30 : t7.getReg .x30 = BitVec.ofNat 64 k := (m2.2.2.2.2 .x30 (by decide)).trans ht6_30
        have m3 := store_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4758) (by omega)
          .x19 .x23 p8.tail.head t7 m2.2.1 (hReal.of_mem_eq (m2.2.2.1.trans ht6_mem)) acc ⟨.bkzBestZ, j⟩ hbzI_p ht7_19
        let t8 := execInstrBr t7 (.SD .x19 .x23 0)
        have ht8_18 : t8.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap := (m3.2.2.2.2 .x18).trans ht7_18
        have ht8_24 : t8.getReg .x24 = BitVec.ofNat 64 aCur := (m3.2.2.2.2 .x24).trans ht7_24
        have ht8_29 : t8.getReg .x29 = BitVec.ofNat 64 heap := (m3.2.2.2.2 .x29).trans ht7_29
        have ht8_30 : t8.getReg .x30 = BitVec.ofNat 64 k := (m3.2.2.2.2 .x30).trans ht7_30
        have m4 := store_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4759) (by omega)
          .x18 .x24 (p8.tail.tail.of_eq (by omega)).head t8 m3.2.1 m3.2.2.1 acc ⟨.bkzBestZ, j + 1⟩ hbzJ_p ht8_18
        let t9 := execInstrBr t8 (.SD .x18 .x24 0)
        have ht9_29 : t9.getReg .x29 = BitVec.ofNat 64 heap := (m4.2.2.2.2 .x29).trans ht8_29
        have ht9_30 : t9.getReg .x30 = BitVec.ofNat 64 k := (m4.2.2.2.2 .x30).trans ht8_30
        have ht9_cf : ControlFrame st t9 heap :=
          (CellControl64.of_memory (m2.2.2.1.trans ht6_mem)).trans (m3.2.2.2.1.trans m4.2.2.2.1)
        let wmSw : BkzWord → Word :=
          updateMap (updateMap wm ⟨.bkzBestZ, j⟩ (BitVec.ofNat 64 cCur)) ⟨.bkzBestZ, j + 1⟩ (BitVec.ofNat 64 aCur)
        have ht9_real : RealizesLive cfg t9 heap (liveBlock s k) cm wmSw := by
          simpa only [wmSw, ht7_23, ht8_24] using m4.2.2.1
        have m5 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4760) (by omega)
          (.ADDI .x21 .x0 0) rfl (p8.tail.tail.tail.of_eq (by omega)).head t9 m4.2.1
        let t10 := execInstrBr t9 (.ADDI .x21 .x0 0)
        have ht10_21 : t10.getReg .x21 = BitVec.ofNat 64 0 := by
          simp only [t10, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]; rfl
        have ht10_29 : t10.getReg .x29 = BitVec.ofNat 64 heap := by
          simp only [t10, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact ht9_29
        have ht10_30 : t10.getReg .x30 = BitVec.ofNat 64 k := by
          simp only [t10, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact ht9_30
        have m6 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4761) (by omega)
          .x21 (by unfold SLOT_R; decide) (p8.tail.tail.tail.tail.of_eq (by omega)).head t10 m5.2.1 ht10_29
          (ht9_real.of_mem_eq m5.2.2) acc
        let tSw0 := execInstrBr t10 (.SD .x29 .x21 (immediate SLOT_R))
        have htSw0_slots : ∀ slot < 64, slot ≠ SLOT_R →
            tSw0.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hlt hne =>
          (m6.2.2.2.2.1 slot hlt hne).trans ((mem_at m5.2.2).trans (ht9_cf slot hlt))
        -- Swap loop (`4762..4852`)
        obtain ⟨tSw1, swS, swC, cmSw, hSwCps, hSwS, hSwC, hSwPc, hSwReal, hSwFrame, hSwI, hSwJ, hSwSlots, hSw29, hSw30⟩ :=
          euclid_swap_loop_at hcfg hk1 hkn (by omega) (by omega) (by omega)
            p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26
            (fun r hr => ⟨rfl, j, by omega, r, hr, rfl⟩)
            (fun r hr => ⟨rfl, j + 1, hj, r, hr, rfl⟩)
            tSw0 m6.2.1 ((m6.2.2.2.2.2 .x29).trans ht10_29) ((m6.2.2.2.2.2 .x30).trans ht10_30)
            (m6.2.2.2.1.trans ht10_21)
            ((htSw0_slots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_R; decide)).trans hK)
            ((htSw0_slots SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by unfold SLOT_TMP0 SLOT_R; decide)).trans hT0)
            ((htSw0_slots SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by unfold SLOT_TMP1 SLOT_R; decide)).trans hT1)
            m6.2.2.1 acc
        let b1 := Hex.Matrix.rowSwap bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩
        have hBlkSw : ∀ u : Fin s, ∀ r : Fin k,
            cmSw (.bkz ⟨.bkzBlock, 128 * u.val + r.val⟩) = (b1.row ⟨pos + u.val, by omega⟩)[r] := by
          intro u r
          have hre := rowSwap_entry bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ ⟨pos + u.val, by omega⟩ r
          rw [hre]
          by_cases hu1 : u.val = j + 1
          · simp only [hu1, ↓reduceIte]
            rw [hSwJ r.val r.isLt, hBlk ⟨j, by omega⟩ r]
          · by_cases hu0 : u.val = j
            · simp only [hu0, hneIJ, ↓reduceIte]
              rw [hSwI r.val r.isLt, hBlk ⟨j + 1, hj⟩ r]
            · have hne1 : (⟨pos + u.val, by omega⟩ : Fin k) ≠ ⟨pos + (j + 1), by omega⟩ := fun h => hu1 (by have := congrArg Fin.val h; dsimp at this; omega)
              have hne0 : (⟨pos + u.val, by omega⟩ : Fin k) ≠ ⟨pos + j, by omega⟩ := fun h => hu0 (by have := congrArg Fin.val h; dsimp at this; omega)
              simp only [hne1, hne0, ↓reduceIte]
              rw [hSwFrame _ (bkz_ne_base _ _) (fun r' hr' =>
                ⟨fun h => by have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega,
                 fun h => by have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega⟩)]
              exact hBlk u r
        have hSwSlotsAll : ∀ slot < 64, slot ≠ SLOT_R →
            tSw1.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hlt hne =>
          (hSwSlots slot hlt hne).trans (htSw0_slots slot hlt hne)
        -- 4852..4863: load new `bkzBestZ[j+1] = aCur`, exit to `IDX_EU_OUTER_TAIL` if 0
        have n0 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4852) (by omega)
          .x21 (by decide) (by unfold SLOT_TMP0; decide) p27.head tSw1 hSwPc hSw29 acc
        let t11 := execInstrBr tSw1 (.LD .x21 .x29 (immediate SLOT_TMP0))
        have ht11_21 : t11.getReg .x21 = BitVec.ofNat 64 (j + 1) :=
          n0.2.2.2.1.trans ((hSwSlotsAll SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by unfold SLOT_TMP0 SLOT_R; decide)).trans hT0)
        have ht11_29 : t11.getReg .x29 = BitVec.ofNat 64 heap := (n0.2.2.2.2 .x29 (by decide)).trans hSw29
        have ht11_30 : t11.getReg .x30 = BitVec.ofNat 64 k := (n0.2.2.2.2 .x30 (by decide)).trans hSw30
        have n1 := loadWordAddrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4853) (by omega)
          .x18 .x21 (by decide) (by decide) (by decide) (by decide)
          (BkzWordKind.bkzBestZ.base cfg) hbz_lt (by omega) p28 t11 n0.2.1 ht11_29 ht11_21
        let t12 := runBlock (loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg)) t11
        have ht12_mem : t12.mem = tSw1.mem := n1.2.2.1.trans n0.2.2.1
        have n2 := load_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4861) (by omega)
          .x24 .x18 (by decide) p29.head t12 n1.2.1 (hSwReal.of_mem_eq ht12_mem) acc ⟨.bkzBestZ, j + 1⟩ hbzJ_p n1.2.2.2.1
        let t13 := execInstrBr t12 (.LD .x24 .x18 0)
        have ht13_18 : t13.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap :=
          (n2.2.2.2.2 .x18 (by decide)).trans n1.2.2.2.1
        have ht13_24 : t13.getReg .x24 = BitVec.ofNat 64 aCur :=
          n2.2.2.2.1.trans (by simp [wmSw, updateMap])
        have ht13_29 : t13.getReg .x29 = BitVec.ofNat 64 heap :=
          (n2.2.2.2.2 .x29 (by decide)).trans ((n1.2.2.2.2 .x29 (by decide) (by decide)).trans ht11_29)
        have ht13_30 : t13.getReg .x30 = BitVec.ofNat 64 k :=
          (n2.2.2.2.2 .x30 (by decide)).trans ((n1.2.2.2.2 .x30 (by decide) (by decide)).trans ht11_30)
        have ht13_mem : t13.mem = tSw1.mem := n2.2.2.1.trans ht12_mem
        obtain ⟨t14, gs14, hgcps14, hgst14, hgpc14, hgmem14, hgreg14⟩ :=
          gateNe_at (whole := bkzImage cfg) (regions := regions) (cur := 4862) (tgt := IDX_EU_OUTER_TAIL)
            (by omega) (by unfold IDX_EU_OUTER_TAIL; omega) .x24 .x0 p30 t13 n2.2.1
        have hc1 := (((hl0.1.trans hl1.1).trans hl2.1).trans hgcps)
        have hc2 := ((((((m0.1.trans m1.1).trans m2.1).trans m3.1).trans m4.1).trans m5.1).trans m6.1).trans hSwCps
        have hc3 := (((n0.1.trans n1.1).trans n2.1).trans hgcps14)
        have hpref1 := (hc1.trans hc2).trans hc3
        by_cases ha0' : aCur = 0
        · -- `aCur = 0`: `euclidPairStep` produces `(b1, cCur, 0)` and we exit to `IDX_EU_OUTER_TAIL`!
          have hnotne : ¬ (t13.getReg .x24 ≠ t13.getReg .x0) := by rw [ht13_24, ha0']; exact not_not.mpr rfl
          simp only [hnotne, ↓reduceIte] at hgst14 hgpc14; subst hgst14
          have hres_eq : euclidPairLoop bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ aCur cCur (fuel + 1) =
              (b1, cCur, 0) := by
            unfold euclidPairLoop; simp only [hc0, ↓reduceIte, euclidPairStep, ha0', ↓reduceIte]
            exact euclidPairLoop_zero b1 _ _ cCur fuel
          rw [hres_eq]
          have hmulS_ge : k * 1160 + 120 ≤ (fuel + 1) * (k * 1160 + 120) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)
          have hmulC_ge : k * 1170 + 130 ≤ (fuel + 1) * (k * 1170 + 130) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)
          refine ⟨t14, _, _, cmSw, wmSw, hpref1, by omega, by simp only [instructionCycles]; omega, hgpc14,
            hSwReal.of_mem_eq (hgmem14.trans ht13_mem),
            fun ac hW0 _ _ hIJ => hSwFrame ac hW0 hIJ, hBlkSw,
            fun w _ hneI hneJ => by simp [wmSw, updateMap, hneI, hneJ],
            by simp [wmSw, updateMap, show BkzWord.mk .bkzBestZ j ≠ ⟨.bkzBestZ, j + 1⟩ from by intro h; have := (BkzWord.mk.inj h).2; omega],
            by simp [wmSw, updateMap, ha0'],
            fun slot hlt hneR => (mem_at (hgmem14.trans ht13_mem)).trans (hSwSlotsAll slot hlt hneR),
            (hgreg14 .x29).trans ht13_29, (hgreg14 .x30).trans ht13_30⟩
        · -- `aCur ≠ 0`: `DIVU`, `REMU`, store `r = aCur % cCur`, optional AXPY loop, jump back to `IDX_EU_WHILE`!
          have hne0' : t13.getReg .x24 ≠ t13.getReg .x0 := by
            rw [ht13_24]; intro heq
            have hn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : aCur < 2 ^ 64)] at hn
            change aCur = 0 at hn; exact ha0' hn
          rw [if_pos hne0'] at hgst14 hgpc14; subst hgst14
          have ht14_mem : t14.mem = tSw1.mem := hgmem14.trans ht13_mem
          have ht14_18 : t14.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap := (hgreg14 .x18).trans ht13_18
          have ht14_24 : t14.getReg .x24 = BitVec.ofNat 64 aCur := (hgreg14 .x24).trans ht13_24
          have ht14_29 : t14.getReg .x29 = BitVec.ofNat 64 heap := (hgreg14 .x29).trans ht13_29
          have ht14_30 : t14.getReg .x30 = BitVec.ofNat 64 k := (hgreg14 .x30).trans ht13_30
          -- 4864..4876: load `bkzBestZ[j] = cCur`, `DIVU`, `REMU`, store `r = aCur % cCur` into `bkzBestZ[j+1]`
          have d0 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4864) (by omega)
            .x22 (by decide) (by unfold SLOT_TMP1; decide) p31.head t14 hgpc14 ht14_29 acc
          let t15 := execInstrBr t14 (.LD .x22 .x29 (immediate SLOT_TMP1))
          have ht15_22 : t15.getReg .x22 = BitVec.ofNat 64 j :=
            d0.2.2.2.1.trans ((mem_at ht14_mem).trans
              ((hSwSlotsAll SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by unfold SLOT_TMP1 SLOT_R; decide)).trans hT1))
          have ht15_18 : t15.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap := (d0.2.2.2.2 .x18 (by decide)).trans ht14_18
          have ht15_24 : t15.getReg .x24 = BitVec.ofNat 64 aCur := (d0.2.2.2.2 .x24 (by decide)).trans ht14_24
          have ht15_29 : t15.getReg .x29 = BitVec.ofNat 64 heap := (d0.2.2.2.2 .x29 (by decide)).trans ht14_29
          have ht15_30 : t15.getReg .x30 = BitVec.ofNat 64 k := (d0.2.2.2.2 .x30 (by decide)).trans ht14_30
          have d1 := loadWordAddrReg_at (whole := bkzImage cfg) (regions := regions) (start := 4865) (by omega)
            .x19 .x22 (by decide) (by decide) (by decide) (by decide)
            (BkzWordKind.bkzBestZ.base cfg) hbz_lt (by omega) p32 t15 d0.2.1 ht15_29 ht15_22
          let t16 := runBlock (loadWordAddrReg .x19 .x22 (BkzWordKind.bkzBestZ.base cfg)) t15
          have ht16_mem : t16.mem = tSw1.mem := d1.2.2.1.trans (d0.2.2.1.trans ht14_mem)
          have ht16_18 : t16.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap :=
            (d1.2.2.2.2 .x18 (by decide) (by decide)).trans ht15_18
          have ht16_24 : t16.getReg .x24 = BitVec.ofNat 64 aCur :=
            (d1.2.2.2.2 .x24 (by decide) (by decide)).trans ht15_24
          have ht16_29 : t16.getReg .x29 = BitVec.ofNat 64 heap :=
            (d1.2.2.2.2 .x29 (by decide) (by decide)).trans ht15_29
          have ht16_30 : t16.getReg .x30 = BitVec.ofNat 64 k :=
            (d1.2.2.2.2 .x30 (by decide) (by decide)).trans ht15_30
          have d2 := load_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4873) (by omega)
            .x23 .x19 (by decide) p33.head t16 d1.2.1 (hSwReal.of_mem_eq ht16_mem) acc ⟨.bkzBestZ, j⟩ hbzI_p d1.2.2.2.1
          let t17 := execInstrBr t16 (.LD .x23 .x19 0)
          have ht17_23 : t17.getReg .x23 = BitVec.ofNat 64 cCur := by
            have hv := d2.2.2.2.1
            simp only [wmSw, updateMap,
              show BkzWord.mk .bkzBestZ j ≠ ⟨.bkzBestZ, j + 1⟩ from by intro h; have := (BkzWord.mk.inj h).2; omega,
              ↓reduceIte] at hv
            exact hv
          have ht17_18 : t17.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap := (d2.2.2.2.2 .x18 (by decide)).trans ht16_18
          have ht17_24 : t17.getReg .x24 = BitVec.ofNat 64 aCur := (d2.2.2.2.2 .x24 (by decide)).trans ht16_24
          have ht17_29 : t17.getReg .x29 = BitVec.ofNat 64 heap := (d2.2.2.2.2 .x29 (by decide)).trans ht16_29
          have ht17_30 : t17.getReg .x30 = BitVec.ofNat 64 k := (d2.2.2.2.2 .x30 (by decide)).trans ht16_30
          have d3 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4874) (by omega)
            (.DIVU .x25 .x24 .x23) rfl p33.tail.head t17 d2.2.1
          let t18 := execInstrBr t17 (.DIVU .x25 .x24 .x23)
          let qVal := aCur / cCur
          let rVal := aCur % cCur
          have ht18_25 : t18.getReg .x25 = BitVec.ofNat 64 qVal := by
            simp only [t18, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_eq (by decide : Reg.x25 ≠ .x0), ht17_24, ht17_23]
            exact bitvec_divu_ofNat (Nat.pos_of_ne_zero hc0) (by omega) (by omega)
          have ht18_18 : t18.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap := by
            simp only [t18, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x18)]; exact ht17_18
          have ht18_23 : t18.getReg .x23 = BitVec.ofNat 64 cCur := by
            simp only [t18, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x23)]; exact ht17_23
          have ht18_24 : t18.getReg .x24 = BitVec.ofNat 64 aCur := by
            simp only [t18, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x24)]; exact ht17_24
          have ht18_29 : t18.getReg .x29 = BitVec.ofNat 64 heap := by
            simp only [t18, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x29)]; exact ht17_29
          have ht18_30 : t18.getReg .x30 = BitVec.ofNat 64 k := by
            simp only [t18, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x30)]; exact ht17_30
          have d4 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4875) (by omega)
            (.REMU .x26 .x24 .x23) rfl (p33.tail.tail.of_eq (by omega)).head t18 d3.2.1
          let t19 := execInstrBr t18 (.REMU .x26 .x24 .x23)
          have ht19_26 : t19.getReg .x26 = BitVec.ofNat 64 rVal := by
            simp only [t19, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_eq (by decide : Reg.x26 ≠ .x0), ht18_24, ht18_23]
            exact bitvec_remu_ofNat (Nat.pos_of_ne_zero hc0) (by omega) (by omega)
          have ht19_18 : t19.getReg .x18 = (BkzWord.mk .bkzBestZ (j + 1)).address cfg heap := by
            simp only [t19, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x18)]; exact ht18_18
          have ht19_25 : t19.getReg .x25 = BitVec.ofNat 64 qVal := by
            simp only [t19, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x25)]; exact ht18_25
          have ht19_29 : t19.getReg .x29 = BitVec.ofNat 64 heap := by
            simp only [t19, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x29)]; exact ht18_29
          have ht19_30 : t19.getReg .x30 = BitVec.ofNat 64 k := by
            simp only [t19, execInstrBr, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x26 ≠ .x30)]; exact ht18_30
          have ht19_mem : t19.mem = tSw1.mem := d4.2.2.trans (d3.2.2.trans (d2.2.2.1.trans ht16_mem))
          have d5 := store_bkzWord_live (cfg := cfg) (regions := regions) (idx := 4876) (by omega)
            .x18 .x26 (p33.tail.tail.tail.of_eq (by omega)).head t19 d4.2.1
            (hSwReal.of_mem_eq ht19_mem) acc ⟨.bkzBestZ, j + 1⟩ hbzJ_p ht19_18
          let t20 := execInstrBr t19 (.SD .x18 .x26 0)
          have ht20_25 : t20.getReg .x25 = BitVec.ofNat 64 qVal := (d5.2.2.2.2 .x25).trans ht19_25
          have ht20_29 : t20.getReg .x29 = BitVec.ofNat 64 heap := (d5.2.2.2.2 .x29).trans ht19_29
          have ht20_30 : t20.getReg .x30 = BitVec.ofNat 64 k := (d5.2.2.2.2 .x30).trans ht19_30
          have ht20_slots : ∀ slot < 64, slot ≠ SLOT_R →
              t20.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hlt hneR =>
            (d5.2.2.2.1 slot hlt).trans ((mem_at ht19_mem).trans (hSwSlotsAll slot hlt hneR))
          let wmRem : BkzWord → Word := updateMap wmSw ⟨.bkzBestZ, j + 1⟩ (BitVec.ofNat 64 rVal)
          have ht20_real : RealizesLive cfg t20 heap (liveBlock s k) cmSw wmRem := by
            simpa only [wmRem, ht19_26] using d5.2.2.1
          -- Next step matrix `bNext = rowAdd b1 j i qVal` and `PairCombo`!
          let bNext := Hex.Matrix.rowAdd b1 ⟨pos + (j + 1), by omega⟩ ⟨pos + j, by omega⟩ (qVal : Int)
          have hPC_next : PairCombo bInit bNext ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ a0 c0 cCur rVal := by
            have hst := pairCombo_step hneIJ hPC
            simpa only [euclidPairStep, hc0, ha0', ↓reduceIte, bNext, b1, qVal, rVal] using hst
          have hNextBounds := pairCombo_sweep_bound pos hstop hj hB0 hRowI hRowJ_le ha0 hC hPC_next
          have hterm_next : (euclidPairLoop bNext ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ cCur rVal fuel).2.2 = 0 := by
            simpa only [euclidPairLoop, euclidPairStep, hc0, ha0', ↓reduceIte, bNext, b1, qVal, rVal] using hterm
          -- 4877..4987: gate on `qVal != 0`, optional AXPY + JAL back to `IDX_EU_WHILE`
          obtain ⟨t21, gs21, hgcps21, hgst21, hgpc21, hgmem21, hgreg21⟩ :=
            gateNe_at (whole := bkzImage cfg) (regions := regions) (cur := 4877) (tgt := IDX_EU_WHILE)
              (by omega) (by unfold IDX_EU_WHILE; omega) .x25 .x0 p34 t20 d5.2.1
          have hback_join : ∃ tBack bS bC cmNext wmNext,
              Cps (bkzImage cfg) regions t20 tBack bS bC ∧
              bS ≤ k * 900 + 40 ∧ bC ≤ k * 900 + 40 ∧
              tBack.pc = pcAt IDX_EU_WHILE ∧
              RealizesLive cfg tBack heap (liveBlock s k) cmNext wmNext ∧
              (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ → ac ≠ .base ⟨.wide, 1⟩ →
                ac ≠ .bkz ⟨.bkzSmall, 0⟩ →
                (∀ r < k, ac ≠ .bkz ⟨.bkzBlock, 128 * j + r⟩) → cmNext ac = cmSw ac) ∧
              (∀ u : Fin s, ∀ r : Fin k,
                cmNext (.bkz ⟨.bkzBlock, 128 * u.val + r.val⟩) = (bNext.row ⟨pos + u.val, by omega⟩)[r]) ∧
              (∀ w : BkzWord, w ≠ ⟨.bkzScalarTmp, 0⟩ → wmNext w = wmRem w) ∧
              (∀ slot < 64, slot ≠ SLOT_R → tBack.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
              tBack.getReg .x29 = BitVec.ofNat 64 heap ∧ tBack.getReg .x30 = BitVec.ofNat 64 k := by
            by_cases hq0 : qVal = 0
            · have hnotne : ¬ (t20.getReg .x25 ≠ t20.getReg .x0) := by rw [ht20_25, hq0]; exact not_not.mpr rfl
              simp only [hnotne, ↓reduceIte] at hgst21 hgpc21; subst hgst21
              have hbEq : bNext = b1 := by dsimp [bNext]; rw [hq0]; exact rowAdd_zero_eq b1 _ _
              refine ⟨t21, 2, 2, cmSw, wmRem, hgcps21, by omega, by omega, hgpc21,
                ht20_real.of_mem_eq hgmem21, fun _ _ _ _ _ => rfl,
                fun u r => by rw [hbEq]; exact hBlkSw u r, fun _ _ => rfl,
                fun slot hlt hneR => (mem_at hgmem21).trans (ht20_slots slot hlt hneR),
                (hgreg21 .x29).trans ht20_29, (hgreg21 .x30).trans ht20_30⟩
            · have hqne : t20.getReg .x25 ≠ t20.getReg .x0 := by
                rw [ht20_25]; intro heq
                have hn := congrArg BitVec.toNat heq
                have hqlt : qVal < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self aCur cCur) (by omega)
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqlt] at hn
                change qVal = 0 at hn; exact hq0 hn
              rw [ite_eq_left hqne] at hgst21 hgpc21; subst hgst21
              have ht21_25 : t21.getReg .x25 = BitVec.ofNat 64 qVal := (hgreg21 .x25).trans ht20_25
              have ht21_29 : t21.getReg .x29 = BitVec.ofNat 64 heap := (hgreg21 .x29).trans ht20_29
              have ht21_30 : t21.getReg .x30 = BitVec.ofNat 64 k := (hgreg21 .x30).trans ht20_30
              -- 4879..4892: `int64ToSmall cfg x25 0 4879`
              obtain ⟨t22, h2smCps, h2smPc, h2smReal, h2smCf, h2sm29, h2sm30⟩ :=
                int64ToSmall_live (cfg := cfg) (regions := regions) (cur := 4879) (by omega) .x25 (by decide)
                  (by omega) hstmp_lt hsm_lt p35 t21 hgpc21 ht21_29 (ht20_real.of_mem_eq hgmem21) acc
              have hq_toInt : (t21.getReg .x25).toInt = (qVal : Int) := by
                rw [ht21_25]
                have hqlt : qVal < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.div_le_self aCur cCur) (by omega)
                rw [BitVec.toInt_eq_toNat_cond]
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : qVal < 2 ^ 64)]
                rw [ite_eq_left (by omega)]
              -- 4893..4894: `SLOT_R := 0`
              have ar0 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4893) (by omega)
                (.ADDI .x21 .x0 0) rfl p36.head t22 h2smPc
              let t23 := execInstrBr t22 (.ADDI .x21 .x0 0)
              have ht23_21 : t23.getReg .x21 = BitVec.ofNat 64 0 := by
                simp only [t23, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]; rfl
              have ht23_29 : t23.getReg .x29 = BitVec.ofNat 64 heap := by
                simp only [t23, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact h2sm29.trans ht21_29
              have ht23_30 : t23.getReg .x30 = BitVec.ofNat 64 k := by
                simp only [t23, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact h2sm30.trans ht21_30
              have ar1 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4894) (by omega)
                .x21 (by unfold SLOT_R; decide) p36.tail.head t23 ar0.2.1 ht23_29 (h2smReal.of_mem_eq ar0.2.2) acc
              let tAx0 := execInstrBr t23 (.SD .x29 .x21 (immediate SLOT_R))
              have htAx0_slots : ∀ slot < 64, slot ≠ SLOT_R →
                  tAx0.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hlt hneR =>
                (ar1.2.2.2.2.1 slot hlt hneR).trans ((mem_at ar0.2.2).trans
                  ((h2smCf slot hlt).trans ((mem_at hgmem21).trans (ht20_slots slot hlt hneR))))
              -- Entry bound for `euclid_axpy_loop_at` directly from `hNextBounds.1`!
              have hax_bound : ∀ r < k,
                  (updateMap cmSw (.bkz ⟨.bkzSmall, 0⟩) (t21.getReg .x25).toInt (.bkz ⟨.bkzBlock, 128 * j + r⟩) +
                   (qVal : Int) * updateMap cmSw (.bkz ⟨.bkzSmall, 0⟩) (t21.getReg .x25).toInt (.bkz ⟨.bkzBlock, 128 * (j + 1) + r⟩)).natAbs < 2 ^ (32 * 8) := by
                intro r hr
                simp only [updateMap, bkzCell_ne_of_kind (by decide : BkzCellKind.bkzBlock ≠ .bkzSmall), ↓reduceIte]
                rw [hBlkSw ⟨j, by omega⟩ ⟨r, hr⟩, hBlkSw ⟨j + 1, hj⟩ ⟨r, hr⟩]
                have hre := rowAdd_entry b1 ⟨pos + (j + 1), by omega⟩ ⟨pos + j, by omega⟩ ⟨pos + j, by omega⟩ ⟨r, hr⟩ (qVal : Int)
                simp only [↓reduceIte] at hre
                rw [← hre]
                exact Nat.lt_of_le_of_lt (hNextBounds.1 ⟨r, hr⟩) hEntryFit
              obtain ⟨tAx1, axS, axC, cmAx, hAxCps, hAxS, hAxC, hAxPc, hAxReal, hAxFrame, hAxUpd, hAxSlots, hAx29, hAx30⟩ :=
                euclid_axpy_loop_at hcfg hk1 hkn (by omega) (by omega) (by omega)
                  p37 p38 p39 p40 p41 p42 p43 p44 p45 p46 p47 p48 p49 p50 p51 p52 p53 p54
                  (qVal : Int)
                  (Or.inl rfl)
                  (fun r hr => Or.inr ⟨rfl, j, by omega, r, hr, rfl⟩)
                  (fun r hr => Or.inr ⟨rfl, j + 1, hj, r, hr, rfl⟩)
                  (by simp [updateMap, hq_toInt]) hax_bound
                  tAx0 ar1.2.1 ((ar1.2.2.2.2.2 .x29).trans ht23_29) ((ar1.2.2.2.2.2 .x30).trans ht23_30)
                  (ar1.2.2.2.1.trans ht23_21)
                  ((htAx0_slots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_R; decide)).trans hK)
                  ((htAx0_slots SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by unfold SLOT_TMP0 SLOT_R; decide)).trans hT0)
                  ((htAx0_slots SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by unfold SLOT_TMP1 SLOT_R; decide)).trans hT1)
                  ar1.2.2.1 acc
              have hjal := jal_x0_at (whole := bkzImage cfg) (regions := regions) (cur := 4987) (tgt := IDX_EU_WHILE)
                (by omega) (by unfold IDX_EU_WHILE; omega) p55.head tAx1 hAxPc
              let tBack := execInstrBr tAx1 (.JAL .x0 (jalOff 4987 IDX_EU_WHILE))
              refine ⟨tBack, 1 + 29 + 1 + 1 + axS + 1, 1 + 29 + 1 + 1 + axC + 1, cmAx,
                updateMap wmRem ⟨.bkzScalarTmp, 0⟩ (t21.getReg .x25),
                ((((hgcps21.trans h2smCps).trans ar0.1).trans ar1.1).trans hAxCps).trans hjal.1,
                by omega, by omega, hjal.2.1,
                (hAxReal.of_mem_eq hjal.2.2.1).weaken (fun _ h => Or.inr h), ?_, ?_, ?_, ?_,
                (hjal.2.2.2 .x29).trans hAx29, (hjal.2.2.2 .x30).trans hAx30⟩
              · intro ac hW0 hW1 hSm hI
                rw [hAxFrame ac hW0 hW1 hI]; simp [updateMap, hSm]
              · intro u r
                have hre := rowAdd_entry b1 ⟨pos + (j + 1), by omega⟩ ⟨pos + j, by omega⟩ ⟨pos + u.val, by omega⟩ r (qVal : Int)
                rw [hre]
                by_cases huj : u.val = j
                · have hfe : (⟨pos + u.val, by omega⟩ : Fin k) = ⟨pos + j, by omega⟩ := Fin.ext (by dsimp; omega)
                  simp only [hfe, ↓reduceIte, huj]
                  rw [hAxUpd r.val r.isLt]
                  simp only [updateMap,
                    bkzCell_ne_of_kind (by decide : BkzCellKind.bkzBlock ≠ .bkzSmall), ↓reduceIte]
                  rw [hBlkSw ⟨j, by omega⟩ r, hBlkSw ⟨j + 1, hj⟩ r]
                · have hne : (⟨pos + u.val, by omega⟩ : Fin k) ≠ ⟨pos + j, by omega⟩ := fun h => huj (by have := congrArg Fin.val h; dsimp at this; omega)
                  simp only [hne, ↓reduceIte]
                  rw [hAxFrame _ (bkz_ne_base _ _) (bkz_ne_base _ _) (fun r' _ => by intro h; have := BkzCell.mk.inj (AnyCell.bkz.inj h); omega)]
                  simp only [updateMap, bkzCell_ne_of_kind (by decide : BkzCellKind.bkzBlock ≠ .bkzSmall), ↓reduceIte]
                  exact hBlkSw u r
              · intro w hneT; simp [updateMap, hneT]
              · intro slot hlt hneR
                exact (mem_at hjal.2.2.1).trans ((hAxSlots slot hlt hneR).trans (htAx0_slots slot hlt hneR))
          obtain ⟨tBack, bS, bC, cmNext, wmNext, hbCps, hbS, hbC, hbPc, hbReal, hbFrame, hbBlk, hbWFrame, hbSlots, hb29, hb30⟩ := hback_join
          have hwmNext_I : wmNext ⟨.bkzBestZ, j⟩ = BitVec.ofNat 64 cCur := by
            rw [hbWFrame _ (bkzWord_ne_of_kind (by decide))]
            simp [wmRem, wmSw, updateMap,
              show BkzWord.mk .bkzBestZ j ≠ ⟨.bkzBestZ, j + 1⟩ from by intro h; have := (BkzWord.mk.inj h).2; omega]
          have hwmNext_J : wmNext ⟨.bkzBestZ, j + 1⟩ = BitVec.ofNat 64 rVal := by
            rw [hbWFrame _ (bkzWord_ne_of_kind (by decide))]; simp [wmRem, updateMap]
          obtain ⟨stEnd, rS, rC, cmEnd, wmEnd, hrCps, hrS, hrC, hrPc, hrReal, hrFrame, hrBlk, hrWFrame, hrWa, hrWc, hrSlots, hr29, hr30⟩ :=
            ih bNext cCur rVal hPC_next hterm_next cmNext wmNext tBack hbPc hb29 hb30
              ((hbSlots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_R; decide)).trans hK)
              ((hbSlots SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by unfold SLOT_TMP0 SLOT_R; decide)).trans hT0)
              ((hbSlots SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by unfold SLOT_TMP1 SLOT_R; decide)).trans hT1)
              hbReal hbBlk hwmNext_I hwmNext_J
          have hres_eq : euclidPairLoop bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ aCur cCur (fuel + 1) =
              euclidPairLoop bNext ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ cCur rVal fuel := by
            conv_lhs => unfold euclidPairLoop
            simp only [hc0, ↓reduceIte, euclidPairStep, ha0', bNext, b1, qVal, rVal]
          rw [hres_eq]
          have hdivCps := (((((d0.1.trans d1.1).trans d2.1).trans d3.1).trans d4.1).trans d5.1)
          have hStepCps := ((hpref1.trans hdivCps).trans hbCps).trans hrCps
          have hmulS : (fuel + 1) * (k * 1160 + 120) = fuel * (k * 1160 + 120) + (k * 1160 + 120) := by
            rw [Nat.add_mul, Nat.one_mul]
          have hmulC : (fuel + 1) * (k * 1170 + 130) = fuel * (k * 1170 + 130) + (k * 1170 + 130) := by
            rw [Nat.add_mul, Nat.one_mul]
          refine ⟨stEnd, _, _, cmEnd, wmEnd, hStepCps, by omega, by simp only [instructionCycles]; omega, hrPc, hrReal, ?_, hrBlk, ?_,
            hrWa, hrWc, fun slot hlt hneR => (hrSlots slot hlt hneR).trans (hbSlots slot hlt hneR), hr29, hr30⟩
          · intro ac hW0 hW1 hSm hIJ
            rw [hrFrame ac hW0 hW1 hSm hIJ, hbFrame ac hW0 hW1 hSm (fun r hr => (hIJ r hr).1), hSwFrame ac hW0 hIJ]
          · intro w hT hI hJ
            rw [hrWFrame w hT hI hJ, hbWFrame w hT]; simp [wmRem, wmSw, updateMap, hI, hJ]
  -- Prologue (`4721..4725`): `SLOT_LIMIT := s - 1`, `SLOT_U := 0`
  have pr0 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4721) (by omega)
    .x21 (by decide) (by unfold SLOT_S; decide) p0.head s0 hpc0 hbase0 acc
  let r_1 := execInstrBr s0 (.LD .x21 .x29 (immediate SLOT_S))
  have hr1_21 : r_1.getReg .x21 = BitVec.ofNat 64 s := pr0.2.2.2.1.trans hslotS
  have hr1_29 : r_1.getReg .x29 = BitVec.ofNat 64 heap := (pr0.2.2.2.2 .x29 (by decide)).trans hbase0
  have hr1_30 : r_1.getReg .x30 = BitVec.ofNat 64 k := (pr0.2.2.2.2 .x30 (by decide)).trans hdim0
  have pr1 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4722) (by omega)
    (.ADDI .x21 .x21 (-1)) rfl p0.tail.head r_1 pr0.2.1
  let r_2 := execInstrBr r_1 (.ADDI .x21 .x21 (-1))
  have hr2_21 : r_2.getReg .x21 = BitVec.ofNat 64 (s - 1) := by
    simp only [r_2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0), hr1_21]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (signExtend12 (-1 : BitVec 12)).toNat = 2 ^ 64 - 1 by decide]
    omega
  have hr2_29 : r_2.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [r_2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact hr1_29
  have hr2_30 : r_2.getReg .x30 = BitVec.ofNat 64 k := by
    simp only [r_2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact hr1_30
  have pr2 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4723) (by omega)
    .x21 (by unfold SLOT_LIMIT; decide) (p0.tail.tail.of_eq (by unfold IDX_INSERT_EUCLID; omega)).head r_2 pr1.2.1 hr2_29
    (realizes0.of_mem_eq (pr1.2.2.trans pr0.2.2.1)) acc
  let r_3 := execInstrBr r_2 (.SD .x29 .x21 (immediate SLOT_LIMIT))
  have hr3_29 : r_3.getReg .x29 = BitVec.ofNat 64 heap := (pr2.2.2.2.2.2 .x29).trans hr2_29
  have hr3_30 : r_3.getReg .x30 = BitVec.ofNat 64 k := (pr2.2.2.2.2.2 .x30).trans hr2_30
  have pr3 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4724) (by omega)
    (.ADDI .x21 .x0 0) rfl (p0.tail.tail.tail.of_eq (by unfold IDX_INSERT_EUCLID; omega)).head r_3 pr2.2.1
  let r_4 := execInstrBr r_3 (.ADDI .x21 .x0 0)
  have hr4_21 : r_4.getReg .x21 = BitVec.ofNat 64 0 := by
    simp only [r_4, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]; rfl
  have hr4_29 : r_4.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [r_4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact hr3_29
  have hr4_30 : r_4.getReg .x30 = BitVec.ofNat 64 k := by
    simp only [r_4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact hr3_30
  have pr4 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4725) (by omega)
    .x21 (by unfold SLOT_U; decide) (p0.tail.tail.tail.tail.of_eq (by unfold IDX_INSERT_EUCLID; omega)).head r_4 pr3.2.1 hr4_29
    (pr2.2.2.1.of_mem_eq pr3.2.2) acc
  let sOuter0 := execInstrBr r_4 (.SD .x29 .x21 (immediate SLOT_U))
  -- Outer loop invariant for `u = 0..s-1` tracking `(bCur, zCur)` matching `euclidSweep`!
  let OuterInv : Nat → State → Prop := fun u st =>
    st.pc = pcAt IDX_EU_OUTER_HEAD ∧
    st.getReg .x29 = BitVec.ofNat 64 heap ∧
    st.getReg .x30 = BitVec.ofNat 64 k ∧
    st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u ∧
    st.getMem (slotAddress heap SLOT_LIMIT) = BitVec.ofNat 64 (s - 1) ∧
    (∀ slot < 64, slot ∉ [SLOT_U, SLOT_R, SLOT_LIMIT, SLOT_TMP0, SLOT_TMP1] →
      st.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
    ∃ (hj : s - 1 - u < s) (bCur : Hex.Matrix Int k k) (zCur : Fin s → Nat) (cm : AnyCell → Int) (wm : BkzWord → Word),
      euclidSweep pos hstop fuelFn (s - 1 - u) hj bCur zCur =
        euclidSweep pos hstop fuelFn (s - 1) (by omega) b0 z0 ∧
      SweepEntryInv pos hstop b0 bCur z0 zCur (s - 1 - u) hj B0 ∧
      RealizesLive cfg st heap (liveBlock s k) cm wm ∧
      (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ → ac ≠ .base ⟨.wide, 1⟩ →
        ac ≠ .bkz ⟨.bkzSmall, 0⟩ →
        (∀ u' r', ac ≠ .bkz ⟨.bkzBlock, 128 * u' + r'⟩) → cm ac = cells ac) ∧
      (∀ u' : Fin s, ∀ r : Fin k, cm (.bkz ⟨.bkzBlock, 128 * u'.val + r.val⟩) = (bCur.row ⟨pos + u'.val, by omega⟩)[r]) ∧
      (∀ w : BkzWord, w ≠ ⟨.bkzScalarTmp, 0⟩ → (∀ u' : Fin s, w ≠ ⟨.bkzBestZ, u'.val⟩) → wm w = words w) ∧
      (∀ u' : Fin s, wm ⟨.bkzBestZ, u'.val⟩ = BitVec.ofNat 64 (zCur u'))
  have hOuter0 : OuterInv 0 sOuter0 := by
    refine ⟨pr4.2.1, (pr4.2.2.2.2.2 .x29).trans hr4_29, (pr4.2.2.2.2.2 .x30).trans hr4_30,
      pr4.2.2.2.1.trans hr4_21, ?_, ?_, by omega, b0, z0, cells, words, rfl,
      sweepEntryInv_init pos hstop b0 z0 (by omega) B0 hB0, pr4.2.2.1,
      fun _ _ _ _ _ => rfl, hblock0, fun _ _ _ => rfl, hbestZ0⟩
    · exact (pr4.2.2.2.2.1 SLOT_LIMIT (by unfold SLOT_LIMIT; decide) (by unfold SLOT_LIMIT SLOT_U; decide)).trans
        ((mem_at pr3.2.2).trans (pr2.2.2.2.1.trans hr2_21))
    · intro slot hlt hnot
      have hneU : slot ≠ SLOT_U := fun h => hnot (by simp [h])
      have hneL : slot ≠ SLOT_LIMIT := fun h => hnot (by simp [h])
      exact (pr4.2.2.2.2.1 slot hlt hneU).trans ((mem_at pr3.2.2).trans
        ((pr2.2.2.2.2.1 slot hlt hneL).trans (mem_at (pr1.2.2.trans pr0.2.2.1))))
  have hOuterState : ∀ u st, u ≤ s - 1 → OuterInv u st →
      st.pc = pcAt IDX_EU_OUTER_HEAD ∧ st.getReg .x29 = BitVec.ofNat 64 heap ∧
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u ∧
      st.getMem (slotAddress heap SLOT_LIMIT) = BitVec.ofNat 64 (s - 1) := fun _ _ _ hI =>
    ⟨hI.1, hI.2.1, hI.2.2.2.1, hI.2.2.2.2.1⟩
  obtain ⟨tEnd, lS, lC, hLoopCps, hLoopS, hLoopC, hEndPc, sEnd, hEndInv, hEndMem, hEnd29, hEnd30⟩ :=
    forLoop_at (cfg := cfg) (regions := regions) (heap := heap)
      (slotIdx := SLOT_U) (slotBound := SLOT_LIMIT)
      (headIdx := IDX_EU_OUTER_HEAD) (tailIdx := IDX_EU_OUTER_TAIL) (exitIdx := IDX_EU_OUTER_EXIT)
      (bound := s - 1) (bodySteps := pairCap * (k * 1160 + 120) + 30) (bodyCycles := pairCap * (k * 1170 + 130) + 30)
      (by unfold IDX_EU_OUTER_HEAD; omega) (by unfold IDX_EU_OUTER_TAIL; omega) (by unfold IDX_EU_OUTER_EXIT; omega)
      (by unfold SLOT_U; decide) (by unfold SLOT_LIMIT; decide) (by omega)
      p1 p56 acc OuterInv hOuterState (by
        intro u st hu hI sB hBpc hBmem hB29 hB30 _ _
        obtain ⟨_, _, hst30, hstU, hstLim, hstSlots, hcurLt, bCur, zCur, cm, wm, hSweepEq, hSwInv, hReal, hCFrame, hBlk, hWFrame, hBZ⟩ := hI
        have hBreal := hReal.of_mem_eq hBmem
        have hBslot : ∀ slot, sB.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
          fun slot => mem_at hBmem
        have hB30k : sB.getReg .x30 = BitVec.ofNat 64 k := hB30.trans hst30
        let j : Nat := s - 1 - u - 1
        have hj_eq : j + 1 = s - 1 - u := by omega
        have hj_lt : j + 1 < s := by omega
        -- 4730..4735: `SLOT_TMP0 := (s - 1) - u = j + 1`, `SLOT_TMP1 := j`
        have e0 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4730) (by omega)
          .x21 (by decide) (by unfold SLOT_LIMIT; decide) p2.head sB hBpc hB29 acc
        let x1 := execInstrBr sB (.LD .x21 .x29 (immediate SLOT_LIMIT))
        have hx1_21 : x1.getReg .x21 = BitVec.ofNat 64 (s - 1) := e0.2.2.2.1.trans ((hBslot SLOT_LIMIT).trans hstLim)
        have hx1_29 : x1.getReg .x29 = BitVec.ofNat 64 heap := (e0.2.2.2.2 .x29 (by decide)).trans hB29
        have hx1_30 : x1.getReg .x30 = BitVec.ofNat 64 k := (e0.2.2.2.2 .x30 (by decide)).trans hB30k
        have e1 := load_slot_at (cfg := cfg) (regions := regions) (idx := 4731) (by omega)
          .x22 (by decide) (by unfold SLOT_U; decide) p2.tail.head x1 e0.2.1 hx1_29 acc
        let x2 := execInstrBr x1 (.LD .x22 .x29 (immediate SLOT_U))
        have hx2_21 : x2.getReg .x21 = BitVec.ofNat 64 (s - 1) := (e1.2.2.2.2 .x21 (by decide)).trans hx1_21
        have hx2_22 : x2.getReg .x22 = BitVec.ofNat 64 u := e1.2.2.2.1.trans ((mem_at e0.2.2.1).trans ((hBslot SLOT_U).trans hstU))
        have hx2_29 : x2.getReg .x29 = BitVec.ofNat 64 heap := (e1.2.2.2.2 .x29 (by decide)).trans hx1_29
        have hx2_30 : x2.getReg .x30 = BitVec.ofNat 64 k := (e1.2.2.2.2 .x30 (by decide)).trans hx1_30
        have e2 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4732) (by omega)
          (.SUB .x21 .x21 .x22) rfl (p2.tail.tail.of_eq (by omega)).head x2 e1.2.1
        let x3 := execInstrBr x2 (.SUB .x21 .x21 .x22)
        have hx3_21 : x3.getReg .x21 = BitVec.ofNat 64 (j + 1) := by
          simp only [x3, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0), hx2_21, hx2_22]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
        have hx3_29 : x3.getReg .x29 = BitVec.ofNat 64 heap := by
          simp only [x3, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact hx2_29
        have hx3_30 : x3.getReg .x30 = BitVec.ofNat 64 k := by
          simp only [x3, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact hx2_30
        have hx3_mem : x3.mem = sB.mem := e2.2.2.trans (e1.2.2.1.trans e0.2.2.1)
        have e3 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4733) (by omega)
          .x21 (by unfold SLOT_TMP0; decide) (p2.tail.tail.tail.of_eq (by omega)).head x3 e2.2.1 hx3_29
          (hBreal.of_mem_eq hx3_mem) acc
        let x4 := execInstrBr x3 (.SD .x29 .x21 (immediate SLOT_TMP0))
        have hx4_21 : x4.getReg .x21 = BitVec.ofNat 64 (j + 1) := (e3.2.2.2.2.2 .x21).trans hx3_21
        have hx4_29 : x4.getReg .x29 = BitVec.ofNat 64 heap := (e3.2.2.2.2.2 .x29).trans hx3_29
        have hx4_30 : x4.getReg .x30 = BitVec.ofNat 64 k := (e3.2.2.2.2.2 .x30).trans hx3_30
        have e4 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4734) (by omega)
          (.ADDI .x22 .x21 (-1)) rfl (p2.tail.tail.tail.tail.of_eq (by omega)).head x4 e3.2.1
        let x5 := execInstrBr x4 (.ADDI .x22 .x21 (-1))
        have hx5_22 : x5.getReg .x22 = BitVec.ofNat 64 j := by
          simp only [x5, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_eq (by decide : Reg.x22 ≠ .x0), hx4_21]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (signExtend12 (-1 : BitVec 12)).toNat = 2 ^ 64 - 1 by decide]
          omega
        have hx5_29 : x5.getReg .x29 = BitVec.ofNat 64 heap := by
          simp only [x5, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x29)]; exact hx4_29
        have hx5_30 : x5.getReg .x30 = BitVec.ofNat 64 k := by
          simp only [x5, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x30)]; exact hx4_30
        have e5 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4735) (by omega)
          .x22 (by unfold SLOT_TMP1; decide) (p2.tail.tail.tail.tail.tail.of_eq (by omega)).head x5 e4.2.1 hx5_29
          (e3.2.2.1.of_mem_eq e4.2.2) acc
        let x6 := execInstrBr x5 (.SD .x29 .x22 (immediate SLOT_TMP1))
        have hx6_slots : ∀ slot < 64, slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
            x6.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hlt hne0 hne1 =>
          (e5.2.2.2.2.1 slot hlt hne1).trans ((mem_at e4.2.2).trans
            ((e3.2.2.2.2.1 slot hlt hne0).trans ((mem_at hx3_mem).trans (hBslot slot))))
        have hx6_T0 : x6.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 (j + 1) :=
          (e5.2.2.2.2.1 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by unfold SLOT_TMP0 SLOT_TMP1; decide)).trans
            ((mem_at e4.2.2).trans (e3.2.2.2.1.trans hx3_21))
        have hx6_T1 : x6.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 j := e5.2.2.2.1.trans hx5_22
        -- Invoke `runWhile` with `fuel := fuelFn (zCur ⟨j + 1, hj_lt⟩)`!
        let aCur := zCur ⟨j, by omega⟩
        let cCur := zCur ⟨j + 1, hj_lt⟩
        have hUnt := hSwInv.untouched ⟨j, by omega⟩ (by dsimp [j]; omega)
        have hcCur_le : cCur ≤ sweepSum s z0 s := by
          have h := hSwInv.active_le
          have hfin : (⟨s - 1 - u, hcurLt⟩ : Fin s) = ⟨j + 1, hj_lt⟩ := Fin.ext hj_eq.symm
          rwa [hfin] at h
        have hC_j : ∃ C : Fin s → Nat,
            (∀ t : Fin s, t.val < j + 1 → C t = 0) ∧
            (∀ col : Fin k, (bCur.row ⟨pos + (j + 1), by omega⟩)[col] =
              Fin.foldl s (fun acc t => acc + (C t : Int) * (b0.row ⟨pos + t.val, by omega⟩)[col]) 0) ∧
            (∀ t : Fin s, cCur * C t ≤ z0 t) := by
          obtain ⟨C, h1, h2, h3⟩ := hSwInv.active_scale
          refine ⟨C, fun t ht => h1 t (by omega), fun col => ?_, fun t => ?_⟩
          · have hfe : (⟨pos + (j + 1), by omega⟩ : Fin k) = ⟨pos + (s - 1 - u), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfe]; exact h2 col
          · have hfe : (⟨j + 1, hj_lt⟩ : Fin s) = ⟨s - 1 - u, hcurLt⟩ := Fin.ext hj_eq
            change zCur ⟨j + 1, hj_lt⟩ * C t ≤ z0 t; rw [hfe]; exact h3 t
        have hPC0 := pairCombo_init bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ aCur cCur
        have hTerm := hFuelTerm bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ aCur cCur hcCur_le
        obtain ⟨xEnd, wS, wC, cmW, wmW, hwCps, hwS, hwC, hwPc, hwReal, hwFrame, hwBlk, hwWFrame, hwWa, hwWc, hwSlots, hw29, hw30⟩ :=
          runWhile j hj_lt bCur aCur cCur hUnt.1 (hSwInv.all_bound ⟨j + 1, hj_lt⟩) hUnt.2 hcCur_le hC_j
            (fuelFn cCur) bCur aCur cCur hPC0 hTerm cm wm x6 e5.2.1
            ((e5.2.2.2.2.2 .x29).trans hx5_29) ((e5.2.2.2.2.2 .x30).trans hx5_30)
            ((hx6_slots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_TMP0; decide)
              (by unfold SLOT_K SLOT_TMP1; decide)).trans
              ((hstSlots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_U SLOT_R SLOT_LIMIT SLOT_TMP0 SLOT_TMP1; decide)).trans hslotK))
            hx6_T0 hx6_T1 e5.2.2.1 hBlk (hBZ ⟨j, by omega⟩) (hBZ ⟨j + 1, hj_lt⟩)
        have hfc_le : fuelFn cCur ≤ pairCap := hFuelCap cCur hcCur_le
        have hmulS_le : fuelFn cCur * (k * 1160 + 120) ≤ pairCap * (k * 1160 + 120) := Nat.mul_le_mul_right _ hfc_le
        have hmulC_le : fuelFn cCur * (k * 1170 + 130) ≤ pairCap * (k * 1170 + 130) := Nat.mul_le_mul_right _ hfc_le
        let resP := euclidPairLoop bCur ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ aCur cCur (fuelFn cCur)
        let zNext : Fin s → Nat := fun u' =>
          if u'.val = j then resP.2.1 else if u'.val = j + 1 then resP.2.2 else zCur u'
        have hPC_end : PairCombo bCur resP.1 ⟨pos + j, by omega⟩ ⟨pos + (j + 1), by omega⟩ aCur cCur resP.2.1 resP.2.2 :=
          pairCombo_loop (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hPC0 (fuelFn cCur)
        have hBounds_end := pairCombo_sweep_bound pos hstop hj_lt hB0 hUnt.1 (hSwInv.all_bound ⟨j + 1, hj_lt⟩) hUnt.2 hC_j hPC_end
        have hSwInv_next : SweepEntryInv pos hstop b0 resP.1 z0 zNext (s - 1 - (u + 1)) (by omega) B0 := by
          have hj_eq2 : s - 1 - (u + 1) = j := by omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            have hne1 : r ≠ ⟨pos + j, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : r ≠ ⟨pos + (j + 1), by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            exact (hPC_end.other r hne1 hne2).trans (hSwInv.outer_eq r hr)
          · intro u' hu'
            have hne1 : (⟨pos + u'.val, by omega⟩ : Fin k) ≠ ⟨pos + j, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : (⟨pos + u'.val, by omega⟩ : Fin k) ≠ ⟨pos + (j + 1), by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hneJ : u'.val ≠ j := by omega
            have hneJ1 : u'.val ≠ j + 1 := by omega
            exact ⟨(hPC_end.other _ hne1 hne2).trans (hSwInv.untouched u' (by omega)).1,
              by simp only [zNext, hneJ, hneJ1, ↓reduceIte]; exact (hSwInv.untouched u' (by omega)).2⟩
          · intro u' hu'
            by_cases hu1 : u'.val = j + 1
            · simp only [zNext, hu1, Nat.succ_ne_self, ↓reduceIte]
              exact hTerm
            · simp only [zNext, show u'.val ≠ j by omega, hu1, ↓reduceIte]
              exact hSwInv.tail_zero u' (by omega)
          · have h1 : zNext ⟨s - 1 - (u + 1), by omega⟩ = resP.2.1 := by simp [zNext, hj_eq2]
            rw [h1]
            have ha0_le' : aCur ≤ sweepSum s z0 s := by
              change zCur ⟨j, by omega⟩ ≤ sweepSum s z0 s
              rw [hUnt.2]; exact le_sweepSum z0 ⟨j, by omega⟩
            have := hPC_end.a_le; omega
          · intro u'
            by_cases hu0 : u'.val = j
            · have hfe : (⟨pos + u'.val, by omega⟩ : Fin k) = ⟨pos + j, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfe]; exact hBounds_end.1
            · by_cases hu1 : u'.val = j + 1
              · have hfe : (⟨pos + u'.val, by omega⟩ : Fin k) = ⟨pos + (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hfe]; exact hBounds_end.2.1
              · have hne1 : (⟨pos + u'.val, by omega⟩ : Fin k) ≠ ⟨pos + j, by omega⟩ := fun h => hu0 (by have := congrArg Fin.val h; dsimp at this; omega)
                have hne2 : (⟨pos + u'.val, by omega⟩ : Fin k) ≠ ⟨pos + (j + 1), by omega⟩ := fun h => hu1 (by have := congrArg Fin.val h; dsimp at this; omega)
                intro col; rw [hPC_end.other _ hne1 hne2]; exact hSwInv.all_bound u' col
          · obtain ⟨C', hC1, hC2, hC3⟩ := hBounds_end.2.2 hTerm
            refine ⟨C', fun t ht => hC1 t (by omega), fun col => ?_, fun t => ?_⟩
            · have hfe : (⟨pos + (s - 1 - (u + 1)), by omega⟩ : Fin k) = ⟨pos + j, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfe]; exact hC2 col
            · have h1 : zNext ⟨s - 1 - (u + 1), by omega⟩ = resP.2.1 := by simp [zNext, hj_eq2]
              rw [h1]; exact hC3 t
        have hSweepEq_next : euclidSweep pos hstop fuelFn (s - 1 - (u + 1)) (by omega) resP.1 zNext =
            euclidSweep pos hstop fuelFn (s - 1) (by omega) b0 z0 := by
          rw [← hSweepEq]
          have hstep_eq : ∀ (m : Nat) (hm : m < s) (heq : m = j + 1),
              euclidSweep pos hstop fuelFn m hm bCur zCur =
              euclidSweep pos hstop fuelFn j (by omega) resP.1 zNext := by
            intro m hm heq; subst heq; rfl
          have hj_eq2 : s - 1 - (u + 1) = j := by omega
          have hcast : ∀ (m : Nat) (hm : m < s) (heq : m = j),
              euclidSweep pos hstop fuelFn m hm resP.1 zNext =
              euclidSweep pos hstop fuelFn j (by omega) resP.1 zNext := by
            intro m hm heq; subst heq; rfl
          rw [hcast _ _ hj_eq2, ← hstep_eq (s - 1 - u) hcurLt hj_eq.symm]
        refine ⟨xEnd, 6 + wS, 6 + wC,
          (((((e0.1.trans e1.1).trans e2.1).trans e3.1).trans e4.1).trans e5.1).trans hwCps,
          by omega, by omega, hwPc, hw29,
          (hwSlots SLOT_U (by unfold SLOT_U; decide) (by unfold SLOT_U SLOT_R; decide)).trans
            ((hx6_slots SLOT_U (by unfold SLOT_U; decide) (by unfold SLOT_U SLOT_TMP0; decide)
              (by unfold SLOT_U SLOT_TMP1; decide)).trans hstU),
          (hwSlots SLOT_LIMIT (by unfold SLOT_LIMIT; decide) (by unfold SLOT_LIMIT SLOT_R; decide)).trans
            ((hx6_slots SLOT_LIMIT (by unfold SLOT_LIMIT; decide) (by unfold SLOT_LIMIT SLOT_TMP0; decide)
              (by unfold SLOT_LIMIT SLOT_TMP1; decide)).trans hstLim),
          ?_⟩
        intro sNext hsNpc hsN29 hsN30 hsNU hsNframe
        refine ⟨hsNpc, hsN29, hsN30.trans hw30, hsNU, ?_, ?_, by omega, resP.1, zNext, cmW, wmW,
          hSweepEq_next, hSwInv_next,
          hwReal.of_slot_store acc.space (by unfold SLOT_U; decide) hsNframe, ?_, hwBlk, ?_, ?_⟩
        · exact (hsNframe _ (slots_apart heap SLOT_LIMIT SLOT_U (by have := acc.space; have := scratchBytes_le_total cfg; omega)
            (by unfold SLOT_LIMIT; decide) (by unfold SLOT_U; decide) (by unfold SLOT_LIMIT SLOT_U; decide))).trans
            ((hwSlots SLOT_LIMIT (by unfold SLOT_LIMIT; decide) (by unfold SLOT_LIMIT SLOT_R; decide)).trans
              ((hx6_slots SLOT_LIMIT (by unfold SLOT_LIMIT; decide) (by unfold SLOT_LIMIT SLOT_TMP0; decide)
                (by unfold SLOT_LIMIT SLOT_TMP1; decide)).trans hstLim))
        · intro slot hlt hnot
          have hneU : slot ≠ SLOT_U := fun h => hnot (by simp [h])
          have hneR : slot ≠ SLOT_R := fun h => hnot (by simp [h])
          have hneT0 : slot ≠ SLOT_TMP0 := fun h => hnot (by simp [h])
          have hneT1 : slot ≠ SLOT_TMP1 := fun h => hnot (by simp [h])
          exact (hsNframe _ (slots_apart heap slot SLOT_U (by have := acc.space; have := scratchBytes_le_total cfg; omega)
            hlt (by unfold SLOT_U; decide) hneU)).trans
            ((hwSlots slot hlt hneR).trans ((hx6_slots slot hlt hneT0 hneT1).trans (hstSlots slot hlt hnot)))
        · intro ac hW0 hW1 hSm hBlkN
          rw [hwFrame ac hW0 hW1 hSm (fun r _ => ⟨hBlkN j r, hBlkN (j + 1) r⟩)]
          exact hCFrame ac hW0 hW1 hSm hBlkN
        · intro w hT hBZ'
          rw [hwWFrame w hT (hBZ' ⟨j, by omega⟩) (hBZ' ⟨j + 1, hj_lt⟩)]
          exact hWFrame w hT hBZ'
        · intro u'
          by_cases hu0 : u'.val = j
          · simp only [zNext, hu0, ↓reduceIte]; exact hwWa
          · by_cases hu1 : u'.val = j + 1
            · simp only [zNext, hu1, Nat.succ_ne_self, ↓reduceIte]; exact hwWc
            · simp only [zNext, hu0, hu1, ↓reduceIte]
              rw [hwWFrame _ (bkzWord_ne_of_kind (by decide)) (fun h => hu0 (BkzWord.mk.inj h).2) (fun h => hu1 (BkzWord.mk.inj h).2)]
              exact hBZ u')
      0 sOuter0 (Nat.zero_le (s - 1)) hOuter0
  obtain ⟨_, hE29, hE30, _, _, hEslots, hEzero, bEnd, zEnd, cmEnd, wmEnd, hEqEnd, hSwEnd, hEreal, hECFrame, hEBlk, hEWFrame, _⟩ := hEndInv
  have hz0_eq : s - 1 - (s - 1) = 0 := by omega
  have hFinalEq : (bEnd, zEnd) = euclidSweep pos hstop fuelFn (s - 1) (by omega) b0 z0 := by
    rw [← hEqEnd]
    have h0 : ∀ (m : Nat) (hm : m < s), m = 0 → euclidSweep pos hstop fuelFn m hm bEnd zEnd = (bEnd, zEnd) := by
      intro m hm heq; subst heq; rfl
    exact (h0 _ hEzero hz0_eq).symm
  have hbEnd_eq : bEnd = (euclidSweep pos hstop fuelFn (s - 1) (by omega) b0 z0).1 := congrArg Prod.fst hFinalEq
  have hlS' : lS ≤ (s - 1) * (pairCap * (k * 1160 + 120) + 40) + 4 :=
    le_trans hLoopS (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 4)
  have hlC' : lC ≤ (s - 1) * (pairCap * (k * 1170 + 130) + 40) + 4 :=
    le_trans hLoopC (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 4)
  refine ⟨tEnd, 5 + lS, 5 + lC, cmEnd, wmEnd,
    ((((pr0.1.trans pr1.1).trans pr2.1).trans pr3.1).trans pr4.1).trans hLoopCps,
    by omega, by omega, hEndPc, hEreal.of_mem_eq hEndMem, hECFrame,
    fun u r => by rw [← hbEnd_eq]; exact hEBlk u r,
    fun u => by rw [← hbEnd_eq]; exact hSwEnd.all_bound u,
    hEWFrame,
    fun slot hlt hnot => (mem_at hEndMem).trans (hEslots slot hlt hnot),
    hEnd29.trans hE29, hEnd30.trans hE30⟩

/-! ## Block 18: `bkz_insert_commit` (`4992..5047`) -/

/-- Block 18 copies `bkzBlock[0..s-1, 0..k-1]` back into `.basis[pos..pos+s, 0..k-1]`,
requiring each committed entry to satisfy `|entry| < 2^(32 * 2) = 2^64` (`usedLength ≤ 2`, matching `Kind.basis.capacity = 2`). -/
theorem blk18_insert_commit_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos s : Nat} (hcfg : cfg.valid)
    (hk1 : 1 ≤ k) (hkn : k ≤ 128) (hs1 : 1 ≤ s) (hsβ : s ≤ cfg.beta) (hstop : pos + s ≤ k)
    (bFinal : Hex.Matrix Int k k)
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hblock : ∀ u : Fin s, ∀ r : Fin k,
      cells (.bkz ⟨.bkzBlock, 128 * u.val + r.val⟩) = (bFinal.row ⟨pos + u.val, by omega⟩)[r])
    (hEntry64 : ∀ u : Fin s, ∀ r : Fin k, ((bFinal.row ⟨pos + u.val, by omega⟩)[r]).natAbs < 2 ^ (32 * 2))
    (hblk : CodeSlice (bkzImage cfg) IDX_INSERT_COMMIT (blk18_insertCommit cfg))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_INSERT_COMMIT)
    (hbase0 : s0.getReg .x29 = BitVec.ofNat 64 heap) (hdim0 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslotK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hslotPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hslotS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s)
    (realizes0 : RealizesLive cfg s0 heap (liveBlock s k) cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t steps cycles cells',
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ s * (k * 75 + 20) + 10 ∧
      cycles ≤ s * (k * 77 + 20) + 10 ∧
      t.pc = pcAt IDX_REENTER_LLL ∧
      RealizesLive cfg t heap (liveBlock s k) cells' words ∧
      (∀ ac : AnyCell, (∀ u : Fin s, ∀ r : Fin k, ac ≠ .base (CellStaging64.basis (pos + u.val) r.val)) →
        cells' ac = cells ac) ∧
      (∀ u : Fin s, ∀ r : Fin k,
        cells' (.base (CellStaging64.basis (pos + u.val) r.val)) = (bFinal.row ⟨pos + u.val, by omega⟩)[r]) ∧
      (∀ slot < 64, slot ∉ [SLOT_U, SLOT_R] →
        t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k := by
  unfold blk18_insertCommit at hblk
  have ⟨p0, r0⟩ := hblk.seq_cons_eq (show IDX_INSERT_COMMIT + 2 = 4994 by unfold IDX_INSERT_COMMIT; rfl)
  have ⟨p1, r1⟩ := r0.seq_cons_eq (show 4994 + (loopHead SLOT_U SLOT_S IDX_COM_ROWS_HEAD IDX_COM_ROWS_EXIT).length = 4998 by rw [len_loopHead])
  have ⟨p2, r2⟩ := r1.seq_cons_eq (show 4998 + 2 = 5000 by rfl)
  have ⟨p3, r3⟩ := r2.seq_cons_eq (show 5000 + (loopHead SLOT_R SLOT_K IDX_COM_COLS_HEAD IDX_COM_COLS_EXIT).length = 5004 by rw [len_loopHead])
  have ⟨p4, r4⟩ := r3.seq_cons_eq (show 5004 + 2 = 5006 by rfl)
  have ⟨p5, r5⟩ := r4.seq_cons_eq (show 5006 + (matrixIdx .x24 .x22 .x23).length = 5008 by rw [len_matrixIdx])
  have ⟨p6, r6⟩ := r5.seq_cons_eq (show 5008 + (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)).length = 5021 by rw [len_loadCellPtrReg])
  have ⟨p7, r7⟩ := r6.seq_cons_eq (show 5021 + 2 = 5023 by rfl)
  have ⟨p8, r8⟩ := r7.seq_cons_eq (show 5023 + (matrixIdx .x24 .x21 .x23).length = 5025 by rw [len_matrixIdx])
  have ⟨p9, r9⟩ := r8.seq_cons_eq (show 5025 + (loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride).length = 5038 by rw [len_loadCellPtrReg])
  have ⟨p10, r10⟩ := r9.seq_cons_eq (show 5038 + 1 = 5039 by rfl)
  have ⟨p11, r11⟩ := r10.seq_cons_eq (show 5039 + (loopTail SLOT_R IDX_COM_COLS_TAIL IDX_COM_COLS_HEAD).length = 5043 by rw [len_loopTail])
  have ⟨p12, _⟩ := r11.seq_cons_eq (show 5043 + (loopTail SLOT_U IDX_COM_ROWS_TAIL IDX_COM_ROWS_HEAD).length = 5047 by rw [len_loopTail])
  have hβ128 : cfg.beta ≤ 128 := le_trans hcfg.2.2.2 hcfg.2.1
  have hbk_base_lt : BkzCellKind.bkzBlock.base cfg + 16 < 2 ^ 33 := bkzRegion_base_lt cfg hβ128 .bkzBlock
  have hbk_str_lt : BkzCellKind.bkzBlock.stride cfg < 2 ^ 33 := bkzCellKind_stride_lt cfg hβ128 .bkzBlock
  -- 4992..4993: `SLOT_U := 0`
  have ha0 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4992) (by omega)
    (.ADDI .x21 .x0 0) rfl p0.head s0 hpc0
  let s1 := execInstrBr s0 (.ADDI .x21 .x0 0)
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 0 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]; rfl
  have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact hbase0
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact hdim0
  have ha1 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4993) (by omega)
    .x21 (by unfold SLOT_U; decide) p0.tail.head s1 ha0.2.1 hs1_29 (realizes0.of_mem_eq ha0.2.2) acc
  let sLoop0 := execInstrBr s1 (.SD .x29 .x21 (immediate SLOT_U))
  let OuterInv : Nat → State → Prop := fun u st =>
    st.pc = pcAt IDX_COM_ROWS_HEAD ∧
    st.getReg .x29 = BitVec.ofNat 64 heap ∧
    st.getReg .x30 = BitVec.ofNat 64 k ∧
    st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u ∧
    (∀ slot < 64, slot ∉ [SLOT_U, SLOT_R] → st.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
    ∃ cm,
      RealizesLive cfg st heap (liveBlock s k) cm words ∧
      (∀ ac : AnyCell, (∀ u' : Fin s, u'.val < u → ∀ r : Fin k, ac ≠ .base (CellStaging64.basis (pos + u'.val) r.val)) →
        cm ac = cells ac) ∧
      (∀ u' : Fin s, u'.val < u → ∀ r : Fin k,
        cm (.base (CellStaging64.basis (pos + u'.val) r.val)) = (bFinal.row ⟨pos + u'.val, by omega⟩)[r])
  have hOuter0 : OuterInv 0 sLoop0 := by
    refine ⟨ha1.2.1, (ha1.2.2.2.2.2 .x29).trans hs1_29, (ha1.2.2.2.2.2 .x30).trans hs1_30,
      ha1.2.2.2.1.trans hs1_21, ?_, cells, ha1.2.2.1, fun _ _ => rfl, fun _ hu => by omega⟩
    intro slot hlt hnot
    exact (ha1.2.2.2.2.1 slot hlt (fun h => hnot (by simp [h]))).trans (mem_at ha0.2.2)
  have hOuterState : ∀ u st, u ≤ s → OuterInv u st →
      st.pc = pcAt IDX_COM_ROWS_HEAD ∧ st.getReg .x29 = BitVec.ofNat 64 heap ∧
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u ∧
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s := fun _ _ _ hI =>
    ⟨hI.1, hI.2.1, hI.2.2.2.1,
      (hI.2.2.2.2.1 SLOT_S (by unfold SLOT_S; decide) (by unfold SLOT_S SLOT_U SLOT_R; decide)).trans hslotS⟩
  obtain ⟨tEnd, lS, lC, hLoopCps, hLoopS, hLoopC, hEndPc, sEnd, hEndInv, hEndMem, hEnd29, hEnd30⟩ :=
    forLoop_at (cfg := cfg) (regions := regions) (heap := heap)
      (slotIdx := SLOT_U) (slotBound := SLOT_S)
      (headIdx := IDX_COM_ROWS_HEAD) (tailIdx := IDX_COM_ROWS_TAIL) (exitIdx := IDX_COM_ROWS_EXIT)
      (bound := s) (bodySteps := k * 75 + 10) (bodyCycles := k * 77 + 10)
      (by unfold IDX_COM_ROWS_HEAD; omega) (by unfold IDX_COM_ROWS_TAIL; omega) (by unfold IDX_COM_ROWS_EXIT; omega)
      (by unfold SLOT_U; decide) (by unfold SLOT_S; decide) (by omega)
      p1 p12 acc OuterInv hOuterState (by
        intro u st hu hI sB hBpc hBmem hB29 hB30 _ _
        obtain ⟨_, _, hst30, hstU, hstSlots, cm, hReal, hCFrame, hPrev⟩ := hI
        have hBreal := hReal.of_mem_eq hBmem
        have hBslot : ∀ slot, sB.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
          fun slot => mem_at hBmem
        have hB30k : sB.getReg .x30 = BitVec.ofNat 64 k := hB30.trans hst30
        -- 4998..4999: `SLOT_R := 0`
        have hr0 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 4998) (by omega)
          (.ADDI .x21 .x0 0) rfl p2.head sB hBpc
        let a1 := execInstrBr sB (.ADDI .x21 .x0 0)
        have ha1_21 : a1.getReg .x21 = BitVec.ofNat 64 0 := by
          simp only [a1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]; rfl
        have ha1_29 : a1.getReg .x29 = BitVec.ofNat 64 heap := by
          simp only [a1, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact hB29
        have ha1_30 : a1.getReg .x30 = BitVec.ofNat 64 k := by
          simp only [a1, execInstrBr, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact hB30k
        have hr1 := store_slot_live (cfg := cfg) (regions := regions) (idx := 4999) (by omega)
          .x21 (by unfold SLOT_R; decide) p2.tail.head a1 hr0.2.1 ha1_29 (hBreal.of_mem_eq hr0.2.2) acc
        let aCol0 := execInstrBr a1 (.SD .x29 .x21 (immediate SLOT_R))
        let ColInv : Nat → State → Prop := fun r cst =>
          cst.pc = pcAt IDX_COM_COLS_HEAD ∧
          cst.getReg .x29 = BitVec.ofNat 64 heap ∧
          cst.getReg .x30 = BitVec.ofNat 64 k ∧
          cst.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
          (∀ slot < 64, slot ≠ SLOT_R → cst.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
          ∃ cm2,
            RealizesLive cfg cst heap (liveBlock s k) cm2 words ∧
            (∀ ac : AnyCell, (∀ r' : Fin k, r'.val < r → ac ≠ .base (CellStaging64.basis (pos + u) r'.val)) →
              cm2 ac = cm ac) ∧
            (∀ r' : Fin k, r'.val < r →
              cm2 (.base (CellStaging64.basis (pos + u) r'.val)) = (bFinal.row ⟨pos + u, by omega⟩)[r'])
        have hCol0 : ColInv 0 aCol0 := by
          refine ⟨hr1.2.1, (hr1.2.2.2.2.2 .x29).trans ha1_29, (hr1.2.2.2.2.2 .x30).trans ha1_30,
            hr1.2.2.2.1.trans ha1_21, ?_, cm, hr1.2.2.1, fun _ _ => rfl, fun _ hr => by omega⟩
          intro slot hlt hneR
          exact (hr1.2.2.2.2.1 slot hlt hneR).trans ((mem_at hr0.2.2).trans (hBslot slot))
        have hColState : ∀ r cst, r ≤ k → ColInv r cst →
            cst.pc = pcAt IDX_COM_COLS_HEAD ∧ cst.getReg .x29 = BitVec.ofNat 64 heap ∧
            cst.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
            cst.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k := fun _ _ _ hCI =>
          ⟨hCI.1, hCI.2.1, hCI.2.2.2.1,
            (hCI.2.2.2.2.1 SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_R; decide)).trans
              ((hstSlots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_U SLOT_R; decide)).trans hslotK)⟩
        obtain ⟨cEnd, colS, colC, hColCps, hColS, hColC, hColEndPc, cEndSt, hColEndInv, hColEndMem, hColEnd29, hColEnd30⟩ :=
          forLoop_at (cfg := cfg) (regions := regions) (heap := heap)
            (slotIdx := SLOT_R) (slotBound := SLOT_K)
            (headIdx := IDX_COM_COLS_HEAD) (tailIdx := IDX_COM_COLS_TAIL) (exitIdx := IDX_COM_COLS_EXIT)
            (bound := k) (bodySteps := 68) (bodyCycles := 70)
            (by unfold IDX_COM_COLS_HEAD; omega) (by unfold IDX_COM_COLS_TAIL; omega) (by unfold IDX_COM_COLS_EXIT; omega)
            (by unfold SLOT_R; decide) (by unfold SLOT_K; decide) (by omega)
            p3 p11 acc ColInv hColState (by
              intro r cst hr hCI cB hcBpc hcBmem hcB29 hcB30 _ _
              obtain ⟨_, _, hcst30, hcstR, hcstSlots, cm2, hcm2Real, hcm2Frame, hcm2Prev⟩ := hCI
              have hcBreal := hcm2Real.of_mem_eq hcBmem
              have hcBslot : ∀ slot, cB.getMem (slotAddress heap slot) = cst.getMem (slotAddress heap slot) :=
                fun slot => mem_at hcBmem
              have hcB30k : cB.getReg .x30 = BitVec.ofNat 64 k := hcB30.trans hcst30
              have hcBpos : cB.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
                (hcBslot SLOT_POS).trans ((hcstSlots SLOT_POS (by unfold SLOT_POS; decide) (by unfold SLOT_POS SLOT_R; decide)).trans
                  ((hstSlots SLOT_POS (by unfold SLOT_POS; decide) (by unfold SLOT_POS SLOT_U SLOT_R; decide)).trans hslotPos))
              have hcBu : cB.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u :=
                (hcBslot SLOT_U).trans ((hcstSlots SLOT_U (by unfold SLOT_U; decide) (by unfold SLOT_U SLOT_R; decide)).trans hstU)
              -- 5004..5038: load `bkzBlock[u, r]` ptr into `x18`, `basis[pos+u, r]` ptr into `x20`, `LEAF_COPY`
              have q0 := load_slot_at (cfg := cfg) (regions := regions) (idx := 5004) (by omega)
                .x22 (by decide) (by unfold SLOT_U; decide) p4.head cB hcBpc hcB29 acc
              let d1 := execInstrBr cB (.LD .x22 .x29 (immediate SLOT_U))
              have hd1_22 : d1.getReg .x22 = BitVec.ofNat 64 u := q0.2.2.2.1.trans hcBu
              have hd1_29 : d1.getReg .x29 = BitVec.ofNat 64 heap := (q0.2.2.2.2 .x29 (by decide)).trans hcB29
              have hd1_30 : d1.getReg .x30 = BitVec.ofNat 64 k := (q0.2.2.2.2 .x30 (by decide)).trans hcB30k
              have q1 := load_slot_at (cfg := cfg) (regions := regions) (idx := 5005) (by omega)
                .x23 (by decide) (by unfold SLOT_R; decide) p4.tail.head d1 q0.2.1 hd1_29 acc
              let d2 := execInstrBr d1 (.LD .x23 .x29 (immediate SLOT_R))
              have hd2_22 : d2.getReg .x22 = BitVec.ofNat 64 u := (q1.2.2.2.2 .x22 (by decide)).trans hd1_22
              have hd2_23 : d2.getReg .x23 = BitVec.ofNat 64 r := q1.2.2.2.1.trans ((mem_at q0.2.2.1).trans ((hcBslot SLOT_R).trans hcstR))
              have hd2_29 : d2.getReg .x29 = BitVec.ofNat 64 heap := (q1.2.2.2.2 .x29 (by decide)).trans hd1_29
              have hd2_30 : d2.getReg .x30 = BitVec.ofNat 64 k := (q1.2.2.2.2 .x30 (by decide)).trans hd1_30
              have q2 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 5006) (by omega)
                .x24 .x22 .x23 (by decide) (by decide) (by omega) p5 d2 q1.2.1 hd2_22 hd2_23
              let d3 := runBlock (matrixIdx .x24 .x22 .x23) d2
              have q3 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 5008) (by omega)
                .x18 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
                (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg) hbk_base_lt hbk_str_lt
                p6 d3 q2.2.1 ((q2.2.2.2.2 .x29 (by decide)).trans hd2_29) q2.2.2.2.1
              let d4 := runBlock (loadCellPtrReg .x18 .x24 (BkzCellKind.bkzBlock.base cfg) (BkzCellKind.bkzBlock.stride cfg)) d3
              have hd4_18 : d4.getReg .x18 = (AnyCell.bkz ⟨.bkzBlock, 128 * u + r⟩).pointer cfg heap := q3.2.2.2.1
              have hd4_22 : d4.getReg .x22 = BitVec.ofNat 64 u :=
                (q3.2.2.2.2 .x22 (by decide) (by decide)).trans ((q2.2.2.2.2 .x22 (by decide)).trans hd2_22)
              have hd4_23 : d4.getReg .x23 = BitVec.ofNat 64 r :=
                (q3.2.2.2.2 .x23 (by decide) (by decide)).trans ((q2.2.2.2.2 .x23 (by decide)).trans hd2_23)
              have hd4_29 : d4.getReg .x29 = BitVec.ofNat 64 heap :=
                (q3.2.2.2.2 .x29 (by decide) (by decide)).trans ((q2.2.2.2.2 .x29 (by decide)).trans hd2_29)
              have hd4_30 : d4.getReg .x30 = BitVec.ofNat 64 k :=
                (q3.2.2.2.2 .x30 (by decide) (by decide)).trans ((q2.2.2.2.2 .x30 (by decide)).trans hd2_30)
              have hd4_mem : d4.mem = cB.mem := q3.2.2.1.trans (q2.2.2.1.trans (q1.2.2.1.trans q0.2.2.1))
              have q4 := load_slot_at (cfg := cfg) (regions := regions) (idx := 5021) (by omega)
                .x21 (by decide) (by unfold SLOT_POS; decide) p7.head d4 q3.2.1 hd4_29 acc
              let d5 := execInstrBr d4 (.LD .x21 .x29 (immediate SLOT_POS))
              have hd5_21 : d5.getReg .x21 = BitVec.ofNat 64 pos := q4.2.2.2.1.trans ((mem_at hd4_mem).trans hcBpos)
              have hd5_18 : d5.getReg .x18 = (AnyCell.bkz ⟨.bkzBlock, 128 * u + r⟩).pointer cfg heap := (q4.2.2.2.2 .x18 (by decide)).trans hd4_18
              have hd5_22 : d5.getReg .x22 = BitVec.ofNat 64 u := (q4.2.2.2.2 .x22 (by decide)).trans hd4_22
              have hd5_23 : d5.getReg .x23 = BitVec.ofNat 64 r := (q4.2.2.2.2 .x23 (by decide)).trans hd4_23
              have hd5_29 : d5.getReg .x29 = BitVec.ofNat 64 heap := (q4.2.2.2.2 .x29 (by decide)).trans hd4_29
              have hd5_30 : d5.getReg .x30 = BitVec.ofNat 64 k := (q4.2.2.2.2 .x30 (by decide)).trans hd4_30
              have q5 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 5022) (by omega)
                (.ADD .x21 .x21 .x22) rfl p7.tail.head d5 q4.2.1
              let d6 := execInstrBr d5 (.ADD .x21 .x21 .x22)
              have hd6_21 : d6.getReg .x21 = BitVec.ofNat 64 (pos + u) := by
                simp only [d6, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0), hd5_21, hd5_22, ← BitVec.ofNat_add]
              have hd6_18 : d6.getReg .x18 = (AnyCell.bkz ⟨.bkzBlock, 128 * u + r⟩).pointer cfg heap := by
                simp only [d6, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x18)]; exact hd5_18
              have hd6_23 : d6.getReg .x23 = BitVec.ofNat 64 r := by
                simp only [d6, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x23)]; exact hd5_23
              have hd6_29 : d6.getReg .x29 = BitVec.ofNat 64 heap := by
                simp only [d6, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact hd5_29
              have hd6_30 : d6.getReg .x30 = BitVec.ofNat 64 k := by
                simp only [d6, execInstrBr, MachineState.getReg_setPC,
                  MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact hd5_30
              have q6 := matrixIdx_at (whole := bkzImage cfg) (regions := regions) (start := 5023) (by omega)
                .x24 .x21 .x23 (by decide) (by decide) (by omega) p8 d6 q5.2.1 hd6_21 hd6_23
              let d7 := runBlock (matrixIdx .x24 .x21 .x23) d6
              have q7 := loadCellPtrReg_at (whole := bkzImage cfg) (regions := regions) (start := 5025) (by omega)
                .x20 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
                Kind.basis.base Kind.basis.stride (by decide) (by decide) p9 d7 q6.2.1
                ((q6.2.2.2.2 .x29 (by decide)).trans hd6_29) q6.2.2.2.1
              let d8 := runBlock (loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride) d7
              let srcCell : AnyCell := .bkz ⟨.bkzBlock, 128 * u + r⟩
              let dstCell : AnyCell := .base (CellStaging64.basis (pos + u) r)
              have hd8_mem : d8.mem = cB.mem :=
                q7.2.2.1.trans (q6.2.2.1.trans (q5.2.2.trans (q4.2.2.1.trans hd4_mem)))
              have hd8_18 : d8.getReg .x18 = srcCell.pointer cfg heap :=
                (q7.2.2.2.2 .x18 (by decide) (by decide)).trans ((q6.2.2.2.2 .x18 (by decide)).trans hd6_18)
              have hd8_20 : d8.getReg .x20 = dstCell.pointer cfg heap := by
                simpa only [dstCell, AnyCell.pointer, Cell.pointer, Cell.offset, CellStaging64.basis] using q7.2.2.2.1
              have hd8_29 : d8.getReg .x29 = BitVec.ofNat 64 heap :=
                (q7.2.2.2.2 .x29 (by decide) (by decide)).trans ((q6.2.2.2.2 .x29 (by decide)).trans hd6_29)
              have hd8_30 : d8.getReg .x30 = BitVec.ofNat 64 k :=
                (q7.2.2.2.2 .x30 (by decide) (by decide)).trans ((q6.2.2.2.2 .x30 (by decide)).trans hd6_30)
              have hsrc_p : srcCell.placed cfg := by
                change 128 * u + r < cfg.beta * 128
                have : (u + 1) * 128 ≤ cfg.beta * 128 := Nat.mul_le_mul_right 128 (by omega); omega
              have hdst_p : dstCell.placed cfg := by change 128 * (pos + u) + r < 16384; omega
              have hsrc_val : cm2 srcCell = (bFinal.row ⟨pos + u, by omega⟩)[(⟨r, hr⟩ : Fin k)] := by
                rw [hcm2Frame srcCell (fun _ _ => bkz_ne_base _ _), hCFrame srcCell (fun _ _ _ => bkz_ne_base _ _)]
                exact hblock ⟨u, hu⟩ ⟨r, hr⟩
              have hsrcLive : anyLive (liveBlock s k) srcCell := ⟨rfl, u, hu, r, hr, rfl⟩
              have hlen2 : Digit32Cell.usedLength d8 (srcCell.pointer cfg heap) ≤ 2 := by
                have hv := (hcBreal.of_mem_eq hd8_mem).cellValid srcCell hsrc_p hsrcLive
                exact usedLength_le_of_natAbs_lt hv.1 (by omega) (by rw [hv.2, hsrc_val]; exact hEntry64 ⟨u, hu⟩ ⟨r, hr⟩)
              obtain ⟨d9, hcp, _⟩ := call_copy_live (cfg := cfg) (regions := regions) (caller := 5038) (by omega)
                p10.head d8 q7.2.1 (hcBreal.of_mem_eq hd8_mem) acc srcCell dstCell hsrc_p hdst_p
                hsrcLive (base_ne_bkz _ _) hd8_18 hd8_20 _ rfl (by change _ ≤ 2; exact hlen2)
              have hd9_29 : d9.getReg .x29 = BitVec.ofNat 64 heap := (hcp.registers .x29 (Or.inl rfl)).trans hd8_29
              have hd9_30 : d9.getReg .x30 = BitVec.ofNat 64 k := (hcp.registers .x30 (Or.inr rfl)).trans hd8_30
              have hd9_cf : ControlFrame cB d9 heap := (CellControl64.of_memory hd8_mem).trans hcp.controls
              have hcps_all := (((((((q0.1.trans q1.1).trans q2.1).trans q3.1).trans q4.1).trans q5.1).trans q6.1).trans q7.1).trans hcp.execution
              refine ⟨d9, _, _, hcps_all, by omega, by simp only [instructionCycles]; omega, hcp.pc, hd9_29,
                (hd9_cf SLOT_R (by unfold SLOT_R; decide)).trans ((hcBslot SLOT_R).trans hcstR),
                (hd9_cf SLOT_K (by unfold SLOT_K; decide)).trans ((hcBslot SLOT_K).trans ((hcstSlots SLOT_K (by unfold SLOT_K; decide)
                  (by unfold SLOT_K SLOT_R; decide)).trans ((hstSlots SLOT_K (by unfold SLOT_K; decide)
                  (by unfold SLOT_K SLOT_U SLOT_R; decide)).trans hslotK))),
                ?_⟩
              intro cNext hcNpc hcN29 hcN30 hcNR hcNframe
              refine ⟨hcNpc, hcN29, hcN30.trans hd9_30, hcNR, ?_,
                _, hcp.realizes.of_slot_store acc.space (by unfold SLOT_R; decide) hcNframe, ?_, ?_⟩
              · intro slot hlt hneR
                exact (hcNframe _ (slots_apart heap slot SLOT_R (by have := acc.space; have := scratchBytes_le_total cfg; omega)
                  hlt (by unfold SLOT_R; decide) hneR)).trans ((hd9_cf slot hlt).trans ((hcBslot slot).trans (hcstSlots slot hlt hneR)))
              · intro ac hac
                have hne : ac ≠ dstCell := hac ⟨r, hr⟩ (Nat.lt_succ_self r)
                simp only [updateMap, hne, ↓reduceIte]
                exact hcm2Frame ac (fun r' hr' => hac r' (Nat.lt_succ_of_lt hr'))
              · intro r' hr'
                by_cases heq : r'.val = r
                · have hfin : r' = ⟨r, hr⟩ := Fin.ext heq; subst hfin
                  simp [updateMap, dstCell, hsrc_val]
                · have hne : AnyCell.base (CellStaging64.basis (pos + u) r'.val) ≠ dstCell := by
                    intro h; have := Cell.mk.inj (AnyCell.base.inj h); unfold CellStaging64.basis at this; omega
                  simp only [updateMap, hne, ↓reduceIte]
                  exact hcm2Prev r' (by omega))
            0 aCol0 (Nat.zero_le k) hCol0
        obtain ⟨_, hcE29, hcE30, _, hcEslots, cmEnd, hcmEndReal, hcmEndFrame, hcmEndPrev⟩ := hColEndInv
        refine ⟨cEnd, 2 + colS, 2 + colC, (hr0.1.trans hr1.1).trans hColCps, by omega, by omega,
          hColEndPc, hColEnd29.trans hcE29,
          (mem_at hColEndMem).trans ((hcEslots SLOT_U (by unfold SLOT_U; decide) (by unfold SLOT_U SLOT_R; decide)).trans hstU),
          (mem_at hColEndMem).trans ((hcEslots SLOT_S (by unfold SLOT_S; decide) (by unfold SLOT_S SLOT_R; decide)).trans
            ((hstSlots SLOT_S (by unfold SLOT_S; decide) (by unfold SLOT_S SLOT_U SLOT_R; decide)).trans hslotS)),
          ?_⟩
        intro sNext hsNpc hsN29 hsN30 hsNU hsNframe
        refine ⟨hsNpc, hsN29, hsN30.trans (hColEnd30.trans hcE30), hsNU, ?_,
          cmEnd, (hcmEndReal.of_mem_eq hColEndMem).of_slot_store acc.space (by unfold SLOT_U; decide) hsNframe, ?_, ?_⟩
        · intro slot hlt hnot
          have hneU : slot ≠ SLOT_U := fun h => hnot (by simp [h])
          have hneR : slot ≠ SLOT_R := fun h => hnot (by simp [h])
          exact (hsNframe _ (slots_apart heap slot SLOT_U (by have := acc.space; have := scratchBytes_le_total cfg; omega)
            hlt (by unfold SLOT_U; decide) hneU)).trans
            ((mem_at hColEndMem).trans ((hcEslots slot hlt hneR).trans (hstSlots slot hlt hnot)))
        · intro ac hac
          rw [hcmEndFrame ac (fun r' _ => hac ⟨u, hu⟩ (Nat.lt_succ_self u) r')]
          exact hCFrame ac (fun u' hu' r' => hac u' (Nat.lt_succ_of_lt hu') r')
        · intro u' hu' r'
          by_cases heq : u'.val = u
          · have hfin : u' = ⟨u, hu⟩ := Fin.ext heq; subst hfin; exact hcmEndPrev r' r'.isLt
          · have hne : ∀ r2 : Fin k, r2.val < k →
                AnyCell.base (CellStaging64.basis (pos + u'.val) r'.val) ≠ .base (CellStaging64.basis (pos + u) r2.val) := by
              intro r2 _; intro h; have := Cell.mk.inj (AnyCell.base.inj h); unfold CellStaging64.basis at this; omega
            rw [hcmEndFrame _ hne]
            exact hPrev u' (by omega) r')
      0 sLoop0 (Nat.zero_le s) hOuter0
  obtain ⟨_, hE29, hE30, _, hEslots, cmEnd, hEreal, hECFrame, hEPrev⟩ := hEndInv
  have hlS' : lS ≤ s * (k * 75 + 20) + 4 :=
    le_trans hLoopS (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 4)
  have hlC' : lC ≤ s * (k * 77 + 20) + 4 :=
    le_trans hLoopC (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 4)
  exact ⟨tEnd, 2 + lS, 2 + lC, cmEnd, (ha0.1.trans ha1.1).trans hLoopCps, by omega, by omega,
    hEndPc, hEreal.of_mem_eq hEndMem, fun ac hac => hECFrame ac (fun u _ r => hac u r),
    fun u r => hEPrev u u.isLt r,
    fun slot hlt hnot => (mem_at hEndMem).trans (hEslots slot hlt hnot),
    hEnd29.trans hE29, hEnd30.trans hE30⟩

/-! ## Block 19: `bkz_reenter_lll` (`5047..5063 -> REENTRY_INIT_IDX = 337`) -/

/-- Block 19 sets `SLOT_CHANGED := 1`, `SLOT_POS := pos + 1`, spills
`bkzPersist[0..3] := [1, tour, pos + 1, 1]`, and jumps to `REENTRY_INIT_IDX = 337`. -/
theorem blk19_reenter_lll_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k tour pos : Nat} (hcfg : cfg.valid) (_hpos : pos + 1 < 2 ^ 60)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hblk : CodeSlice (bkzImage cfg) IDX_REENTER_LLL (blk19_reenterLll cfg))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_REENTER_LLL)
    (hbase0 : s0.getReg .x29 = BitVec.ofNat 64 heap) (hdim0 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslotTour : s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour)
    (hslotPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (realizes0 : RealizesLive cfg s0 heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t words',
      Cps (bkzImage cfg) regions s0 t 17 17 ∧
      t.pc = pcAt REENTRY_INIT_IDX ∧
      RealizesLive cfg t heap live cells words' ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      words' ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 tour ∧
      words' ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 (pos + 1) ∧
      words' ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 1 ∧
      (∀ w : BkzWord, w.kind ≠ .persist → words' w = words w) ∧
      (∀ slot < 64, slot ≠ SLOT_POS → slot ≠ SLOT_CHANGED →
        t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k := by
  unfold blk19_reenterLll at hblk
  have ⟨p0, r0⟩ := hblk.seq_cons_eq (show IDX_REENTER_LLL + 5 = 5052 by unfold IDX_REENTER_LLL; rfl)
  have ⟨p1, r1⟩ := r0.seq_cons_eq (show 5052 + (loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0).length = 5058 by rw [len_loadWordAddrConst])
  have ⟨p2, _⟩ := r1.seq_cons_eq (show 5058 + 6 = 5064 by rfl)
  have hβ128 : cfg.beta ≤ 128 := le_trans hcfg.2.2.2 hcfg.2.1
  have hp_lt : BkzWordKind.persist.base cfg + 8 * 0 < 2 ^ 33 := by
    have := bkzRegion_base_lt cfg hβ128 .persist; dsimp only [BkzWordKind.base, BkzWordKind.toRegion]; omega
  -- 5047..5051: `x21 := 1`, `SLOT_CHANGED := 1`, `x22 := pos + 1`, `SLOT_POS := pos + 1`
  have q0 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 5047) (by omega)
    (.ADDI .x21 .x0 1) rfl p0.head s0 hpc0
  let t1 := execInstrBr s0 (.ADDI .x21 .x0 1)
  have ht1_21 : t1.getReg .x21 = BitVec.ofNat 64 1 := by
    simp only [t1, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0)]; rfl
  have ht1_29 : t1.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [t1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]; exact hbase0
  have ht1_30 : t1.getReg .x30 = BitVec.ofNat 64 k := by
    simp only [t1, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]; exact hdim0
  have q1 := store_slot_live (cfg := cfg) (regions := regions) (idx := 5048) (by omega)
    .x21 (by unfold SLOT_CHANGED; decide) p0.tail.head t1 q0.2.1 ht1_29 (realizes0.of_mem_eq q0.2.2) acc
  let t2 := execInstrBr t1 (.SD .x29 .x21 (immediate SLOT_CHANGED))
  have ht2_21 : t2.getReg .x21 = BitVec.ofNat 64 1 := (q1.2.2.2.2.2 .x21).trans ht1_21
  have ht2_29 : t2.getReg .x29 = BitVec.ofNat 64 heap := (q1.2.2.2.2.2 .x29).trans ht1_29
  have ht2_30 : t2.getReg .x30 = BitVec.ofNat 64 k := (q1.2.2.2.2.2 .x30).trans ht1_30
  have q2 := load_slot_at (cfg := cfg) (regions := regions) (idx := 5049) (by omega)
    .x22 (by decide) (by unfold SLOT_POS; decide) (p0.tail.tail.of_eq (by unfold IDX_REENTER_LLL; omega)).head t2 q1.2.1 ht2_29 acc
  let t3 := execInstrBr t2 (.LD .x22 .x29 (immediate SLOT_POS))
  have ht3_21 : t3.getReg .x21 = BitVec.ofNat 64 1 := (q2.2.2.2.2 .x21 (by decide)).trans ht2_21
  have ht3_22 : t3.getReg .x22 = BitVec.ofNat 64 pos :=
    q2.2.2.2.1.trans ((q1.2.2.2.2.1 SLOT_POS (by unfold SLOT_POS; decide) (by unfold SLOT_POS SLOT_CHANGED; decide)).trans
      ((mem_at q0.2.2).trans hslotPos))
  have ht3_29 : t3.getReg .x29 = BitVec.ofNat 64 heap := (q2.2.2.2.2 .x29 (by decide)).trans ht2_29
  have ht3_30 : t3.getReg .x30 = BitVec.ofNat 64 k := (q2.2.2.2.2 .x30 (by decide)).trans ht2_30
  have q3 := alu_step_at (whole := bkzImage cfg) (regions := regions) (idx := 5050) (by omega)
    (.ADDI .x22 .x22 1) rfl (p0.tail.tail.tail.of_eq (by unfold IDX_REENTER_LLL; omega)).head t3 q2.2.1
  let t4 := execInstrBr t3 (.ADDI .x22 .x22 1)
  have ht4_21 : t4.getReg .x21 = BitVec.ofNat 64 1 := by
    simp only [t4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x21)]; exact ht3_21
  have ht4_22 : t4.getReg .x22 = BitVec.ofNat 64 (pos + 1) := by
    simp only [t4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x22 ≠ .x0), ht3_22,
      show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have ht4_29 : t4.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [t4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x29)]; exact ht3_29
  have ht4_30 : t4.getReg .x30 = BitVec.ofNat 64 k := by
    simp only [t4, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x22 ≠ .x30)]; exact ht3_30
  have q4 := store_slot_live (cfg := cfg) (regions := regions) (idx := 5051) (by omega)
    .x22 (by unfold SLOT_POS; decide) (p0.tail.tail.tail.tail.of_eq (by unfold IDX_REENTER_LLL; omega)).head t4 q3.2.1 ht4_29
    (q1.2.2.1.of_mem_eq (q3.2.2.trans q2.2.2.1)) acc
  let t5 := execInstrBr t4 (.SD .x29 .x22 (immediate SLOT_POS))
  have ht5_21 : t5.getReg .x21 = BitVec.ofNat 64 1 := (q4.2.2.2.2.2 .x21).trans ht4_21
  have ht5_22 : t5.getReg .x22 = BitVec.ofNat 64 (pos + 1) := (q4.2.2.2.2.2 .x22).trans ht4_22
  have ht5_29 : t5.getReg .x29 = BitVec.ofNat 64 heap := (q4.2.2.2.2.2 .x29).trans ht4_29
  have ht5_30 : t5.getReg .x30 = BitVec.ofNat 64 k := (q4.2.2.2.2.2 .x30).trans ht4_30
  have ht5_slots : ∀ slot < 64, slot ≠ SLOT_POS → slot ≠ SLOT_CHANGED →
      t5.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot) := fun slot hlt hneP hneC =>
    (q4.2.2.2.2.1 slot hlt hneP).trans ((mem_at (q3.2.2.trans q2.2.2.1)).trans
      ((q1.2.2.2.2.1 slot hlt hneC).trans (mem_at q0.2.2)))
  -- 5052..5057: `loadWordAddrConst x18, persist.base, 0`
  have q5 := loadWordAddrConst_at (whole := bkzImage cfg) (regions := regions) (start := 5052) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 hp_lt p1 t5 q4.2.1 ht5_29
  let t6 := runBlock (loadWordAddrConst .x18 (BkzWordKind.persist.base cfg) 0) t5
  have ht6_18 : t6.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := q5.2.2.2.1
  have ht6_21 : t6.getReg .x21 = BitVec.ofNat 64 1 := (q5.2.2.2.2 .x21 (by decide)).trans ht5_21
  have ht6_22 : t6.getReg .x22 = BitVec.ofNat 64 (pos + 1) := (q5.2.2.2.2 .x22 (by decide)).trans ht5_22
  have ht6_29 : t6.getReg .x29 = BitVec.ofNat 64 heap := (q5.2.2.2.2 .x29 (by decide)).trans ht5_29
  have ht6_30 : t6.getReg .x30 = BitVec.ofNat 64 k := (q5.2.2.2.2 .x30 (by decide)).trans ht5_30
  -- 5058..5063: spill `bkzPersist[0..3]` and `JAL x0, 337`
  have q6 := store_persist_live (cfg := cfg) (regions := regions) (idx := 5058) (k := 0) (by omega)
    .x21 (by decide) p2.head t6 q5.2.1 (q4.2.2.1.of_mem_eq q5.2.2.1) acc ht6_18
  let t7 := execInstrBr t6 (.SD .x18 .x21 (BitVec.ofNat 12 0))
  have ht7_18 : t7.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (q6.2.2.2.2 .x18).trans ht6_18
  have ht7_21 : t7.getReg .x21 = BitVec.ofNat 64 1 := (q6.2.2.2.2 .x21).trans ht6_21
  have ht7_22 : t7.getReg .x22 = BitVec.ofNat 64 (pos + 1) := (q6.2.2.2.2 .x22).trans ht6_22
  have ht7_29 : t7.getReg .x29 = BitVec.ofNat 64 heap := (q6.2.2.2.2 .x29).trans ht6_29
  have ht7_30 : t7.getReg .x30 = BitVec.ofNat 64 k := (q6.2.2.2.2 .x30).trans ht6_30
  have q7 := load_slot_at (cfg := cfg) (regions := regions) (idx := 5059) (by omega)
    .x23 (by decide) (by unfold SLOT_TOUR; decide) p2.tail.head t7 q6.2.1 ht7_29 acc
  let t8 := execInstrBr t7 (.LD .x23 .x29 (immediate SLOT_TOUR))
  have ht8_23 : t8.getReg .x23 = BitVec.ofNat 64 tour :=
    q7.2.2.2.1.trans ((q6.2.2.2.1 SLOT_TOUR (by unfold SLOT_TOUR; decide)).trans
      ((mem_at q5.2.2.1).trans
        ((ht5_slots SLOT_TOUR (by unfold SLOT_TOUR; decide) (by unfold SLOT_TOUR SLOT_POS; decide)
          (by unfold SLOT_TOUR SLOT_CHANGED; decide)).trans hslotTour)))
  have ht8_18 : t8.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (q7.2.2.2.2 .x18 (by decide)).trans ht7_18
  have ht8_21 : t8.getReg .x21 = BitVec.ofNat 64 1 := (q7.2.2.2.2 .x21 (by decide)).trans ht7_21
  have ht8_22 : t8.getReg .x22 = BitVec.ofNat 64 (pos + 1) := (q7.2.2.2.2 .x22 (by decide)).trans ht7_22
  have ht8_29 : t8.getReg .x29 = BitVec.ofNat 64 heap := (q7.2.2.2.2 .x29 (by decide)).trans ht7_29
  have ht8_30 : t8.getReg .x30 = BitVec.ofNat 64 k := (q7.2.2.2.2 .x30 (by decide)).trans ht7_30
  have q8 := store_persist_live (cfg := cfg) (regions := regions) (idx := 5060) (k := 1) (by omega)
    .x23 (by decide) (p2.tail.tail.of_eq (by omega)).head t8 q7.2.1 (q6.2.2.1.of_mem_eq q7.2.2.1) acc ht8_18
  let t9 := execInstrBr t8 (.SD .x18 .x23 (BitVec.ofNat 12 8))
  have ht9_18 : t9.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (q8.2.2.2.2 .x18).trans ht8_18
  have ht9_21 : t9.getReg .x21 = BitVec.ofNat 64 1 := (q8.2.2.2.2 .x21).trans ht8_21
  have ht9_22 : t9.getReg .x22 = BitVec.ofNat 64 (pos + 1) := (q8.2.2.2.2 .x22).trans ht8_22
  have ht9_29 : t9.getReg .x29 = BitVec.ofNat 64 heap := (q8.2.2.2.2 .x29).trans ht8_29
  have ht9_30 : t9.getReg .x30 = BitVec.ofNat 64 k := (q8.2.2.2.2 .x30).trans ht8_30
  have q9 := store_persist_live (cfg := cfg) (regions := regions) (idx := 5061) (k := 2) (by omega)
    .x22 (by decide) (p2.tail.tail.tail.of_eq (by omega)).head t9 q8.2.1 q8.2.2.1 acc ht9_18
  let t10 := execInstrBr t9 (.SD .x18 .x22 (BitVec.ofNat 12 16))
  have ht10_18 : t10.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (q9.2.2.2.2 .x18).trans ht9_18
  have ht10_21 : t10.getReg .x21 = BitVec.ofNat 64 1 := (q9.2.2.2.2 .x21).trans ht9_21
  have ht10_29 : t10.getReg .x29 = BitVec.ofNat 64 heap := (q9.2.2.2.2 .x29).trans ht9_29
  have ht10_30 : t10.getReg .x30 = BitVec.ofNat 64 k := (q9.2.2.2.2 .x30).trans ht9_30
  have q10 := store_persist_live (cfg := cfg) (regions := regions) (idx := 5062) (k := 3) (by omega)
    .x21 (by decide) (p2.tail.tail.tail.tail.of_eq (by omega)).head t10 q9.2.1 q9.2.2.1 acc ht10_18
  let t11 := execInstrBr t10 (.SD .x18 .x21 (BitVec.ofNat 12 24))
  have ht11_29 : t11.getReg .x29 = BitVec.ofNat 64 heap := (q10.2.2.2.2 .x29).trans ht10_29
  have ht11_30 : t11.getReg .x30 = BitVec.ofNat 64 k := (q10.2.2.2.2 .x30).trans ht10_30
  have q11 := jal_x0_at (whole := bkzImage cfg) (regions := regions) (cur := 5063) (tgt := REENTRY_INIT_IDX)
    (by omega) (by unfold REENTRY_INIT_IDX; omega) (p2.tail.tail.tail.tail.tail.of_eq (by omega)).head t11 q10.2.1
  let tEnd := execInstrBr t11 (.JAL .x0 (jalOff 5063 REENTRY_INIT_IDX))
  have hcf_all : ControlFrame t5 tEnd heap :=
    (CellControl64.of_memory q5.2.2.1).trans (q6.2.2.2.1.trans
      ((CellControl64.of_memory q7.2.2.1).trans (q8.2.2.2.1.trans (q9.2.2.2.1.trans
        (q10.2.2.2.1.trans (CellControl64.of_memory q11.2.2.1))))))
  have hcps : Cps (bkzImage cfg) regions s0 tEnd 17 17 :=
    (((((((((((q0.1.trans q1.1).trans q2.1).trans q3.1).trans q4.1).trans q5.1).trans q6.1).trans q7.1).trans q8.1).trans q9.1).trans q10.1).trans q11.1)
  refine ⟨tEnd, _, hcps, q11.2.1, q10.2.2.1.of_mem_eq q11.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
    (q11.2.2.2 .x29).trans ht11_29, (q11.2.2.2 .x30).trans ht11_30⟩
  · simp [updateMap, PERSIST_ACTIVE, ht6_21]
  · simp [updateMap, PERSIST_TOUR, ht8_23]
  · simp [updateMap, PERSIST_POS, ht9_22]
  · simp [updateMap, PERSIST_CHANGED, ht10_21]
  · intro w hw
    have hne : ∀ idx, w ≠ ⟨.persist, idx⟩ := fun idx h => hw (by rw [h])
    simp [updateMap, hne]
  · intro slot hlt hneP hneC
    exact (hcf_all slot hlt).trans (ht5_slots slot hlt hneP hneC)

/-! ## Master Composed Theorem: `bkz_insert_and_reenter_at` (`4637 -> 337`) -/

/-- Full Euclidean insertion + LLL re-entry theorem (`blk16..blk19`):
starts at `IDX_INSERT_COPY_NEG` (`4637`) with nonzero `z` in `bkzBestZ[0..s-1]` (requiring
only `CellHeap64.Realizes` on base cells and `BkzWord` values — ZERO pre-existing `Valid`
assumption on unwritten `BkzCell`s!), updates `.basis` to `euclidInsert fuelFn b pos (pos + s) z`,
preserves `.constant[0..3]` and slots `0..2`, spills `bkzPersist[0..3] = [1, tour, pos + 1, 1]`,
and jumps to `REENTRY_INIT_IDX` (`337`). -/
theorem bkz_insert_and_reenter_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k tour pos s B0 pairCap : Nat} (hcfg : cfg.valid)
    (hk1 : 1 ≤ k) (hkn : k ≤ 128) (hs1 : 1 ≤ s) (hsβ : s ≤ cfg.beta) (hstop : pos + s ≤ k)
    (b : Hex.Matrix Int k k) (z : Fin s → Int) (fuelFn : Nat → Nat)
    (hB0 : ∀ u : Fin s, RowEntryLe b ⟨pos + u.val, by omega⟩ B0)
    (hEntryFit : max 1 (sweepSum s (zAbs z) s) * B0 < 2 ^ (32 * 2))
    (hSumBound : sweepSum s (zAbs z) s < 2 ^ 60)
    (hFuelCap : ∀ c ≤ sweepSum s (zAbs z) s, fuelFn c ≤ pairCap)
    (hFuelTerm : ∀ (M : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat),
      c ≤ sweepSum s (zAbs z) s → (euclidPairLoop M i j a c (fuelFn c)).2.2 = 0)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hbasis : ∀ i j : Fin k, baseCells (CellStaging64.basis i.val j.val) = (b.row i)[j])
    (hbestZ : ∀ u : Fin s, words ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (z u))
    (hblocks : BkzBlockSlices cfg)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_INSERT_COPY_NEG)
    (hbase0 : s0.getReg .x29 = BitVec.ofNat 64 heap) (hdim0 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslotK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hslotTour : s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour)
    (hslotPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hslotS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s)
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let bOut := euclidInsert fuelFn b pos (pos + s) (fun u => z ⟨u.val, by omega⟩)
    ∃ (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ s * (k * 167 + 60) + (s - 1) * (pairCap * (k * 1160 + 120) + 40) + 52 ∧
      cycles ≤ s * (k * 171 + 60) + (s - 1) * (pairCap * (k * 1170 + 130) + 40) + 52 ∧
      t.pc = pcAt REENTRY_INIT_IDX ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (∀ i j : Fin k, baseCells' (CellStaging64.basis i.val j.val) = (bOut.row i)[j]) ∧
      (∀ c : Cell, c.kind = .constant → baseCells' c = baseCells c) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      words' ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 tour ∧
      words' ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 (pos + 1) ∧
      words' ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 1 ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  have realizes0 : RealizesLive cfg s0 heap (fun _ => False)
      (fun | .base c => baseCells c | .bkz _ => 0) words :=
    RealizesLive.ofBase hBaseReal0 hWords0
  have hz_lt : ∀ u : Fin s, (z u).natAbs < 2 ^ 60 := fun u =>
    Nat.lt_of_le_of_lt (le_sweepSum (zAbs z) u) hSumBound
  -- Block 16
  obtain ⟨s1, st1, cy1, c1, w1, h16Cps, h16S, h16C, h16Pc, h16Real, h16CFrame, h16Blk, h16WFrame, h16BZ, h16Slots, h16_29, h16_30⟩ :=
    blk16_insert_copy_neg_at hcfg hk1 hkn hs1 hsβ hstop b z hz_lt hbasis hbestZ hblocks.b16
      s0 hpc0 hbase0 hdim0 hslotK hslotPos hslotS realizes0 acc
  let bNeg := negateNegRowsAux pos hstop z s le_rfl b
  have hB0_neg : ∀ u : Fin s, RowEntryLe bNeg ⟨pos + u.val, by omega⟩ B0 := by
    intro u col
    change ((negateNegRowsAux pos hstop z s le_rfl b).row ⟨pos + u.val, by omega⟩)[col].natAbs ≤ B0
    rw [negateNegRowsAux_entry]
    have hin : pos ≤ pos + u.val ∧ pos + u.val < pos + s := by omega
    rw [dite_eq_left hin]
    by_cases hzn : z ⟨pos + u.val - pos, by omega⟩ < 0
    · rw [ite_eq_left hzn, Int.natAbs_neg]; exact hB0 u col
    · rw [ite_eq_right hzn]; exact hB0 u col
  -- Block 17
  have hEntry256 : max 1 (sweepSum s (zAbs z) s) * B0 < 2 ^ (32 * 8) :=
    Nat.lt_trans hEntryFit (by decide)
  obtain ⟨s2, st2, cy2, c2, w2, h17Cps, h17S, h17C, h17Pc, h17Real, h17CFrame, h17Blk, h17Bnd, h17WFrame, h17Slots, h17_29, h17_30⟩ :=
    blk17_insert_euclid_at hcfg hk1 hkn hs1 hsβ hstop bNeg (zAbs z) fuelFn hB0_neg hEntry256 hSumBound
      hFuelCap hFuelTerm h16Blk h16BZ hblocks.b17 s1 h16Pc h16_29 h16_30
      ((h16Slots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotK)
      ((h16Slots SLOT_S (by unfold SLOT_S; decide) (by unfold SLOT_S SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotS)
      h16Real acc
  let bFinal := (euclidSweep pos hstop fuelFn (s - 1) (by omega) bNeg (zAbs z)).1
  have hEntry64 : ∀ u : Fin s, ∀ r : Fin k, ((bFinal.row ⟨pos + u.val, by omega⟩)[r]).natAbs < 2 ^ (32 * 2) :=
    fun u r => Nat.lt_of_le_of_lt (h17Bnd u r) hEntryFit
  -- Block 18
  obtain ⟨s3, st3, cy3, c3, h18Cps, h18S, h18C, h18Pc, h18Real, h18CFrame, h18Bas, h18Slots, h18_29, h18_30⟩ :=
    blk18_insert_commit_at hcfg hk1 hkn hs1 hsβ hstop bFinal h17Blk hEntry64 hblocks.b18 s2 h17Pc h17_29 h17_30
      ((h17Slots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_U SLOT_R SLOT_LIMIT SLOT_TMP0 SLOT_TMP1; decide)).trans
        ((h16Slots SLOT_K (by unfold SLOT_K; decide) (by unfold SLOT_K SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotK))
      ((h17Slots SLOT_POS (by unfold SLOT_POS; decide) (by unfold SLOT_POS SLOT_U SLOT_R SLOT_LIMIT SLOT_TMP0 SLOT_TMP1; decide)).trans
        ((h16Slots SLOT_POS (by unfold SLOT_POS; decide) (by unfold SLOT_POS SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotPos))
      ((h17Slots SLOT_S (by unfold SLOT_S; decide) (by unfold SLOT_S SLOT_U SLOT_R SLOT_LIMIT SLOT_TMP0 SLOT_TMP1; decide)).trans
        ((h16Slots SLOT_S (by unfold SLOT_S; decide) (by unfold SLOT_S SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotS))
      h17Real acc
  -- Block 19
  obtain ⟨s4, w4, h19Cps, h19Pc, h19Real, h19P0, h19P1, h19P2, h19P3, _, h19Slots, h19_29, h19_30⟩ :=
    blk19_reenter_lll_at hcfg (by omega) hblocks.b19 s3 h18Pc h18_29 h18_30
      ((h18Slots SLOT_TOUR (by unfold SLOT_TOUR; decide) (by unfold SLOT_TOUR SLOT_U SLOT_R; decide)).trans
        ((h17Slots SLOT_TOUR (by unfold SLOT_TOUR; decide) (by unfold SLOT_TOUR SLOT_U SLOT_R SLOT_LIMIT SLOT_TMP0 SLOT_TMP1; decide)).trans
          ((h16Slots SLOT_TOUR (by unfold SLOT_TOUR; decide) (by unfold SLOT_TOUR SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotTour)))
      ((h18Slots SLOT_POS (by unfold SLOT_POS; decide) (by unfold SLOT_POS SLOT_U SLOT_R; decide)).trans
        ((h17Slots SLOT_POS (by unfold SLOT_POS; decide) (by unfold SLOT_POS SLOT_U SLOT_R SLOT_LIMIT SLOT_TMP0 SLOT_TMP1; decide)).trans
          ((h16Slots SLOT_POS (by unfold SLOT_POS; decide) (by unfold SLOT_POS SLOT_U SLOT_R SLOT_TMP0; decide)).trans hslotPos)))
      h18Real acc
  -- Equate `bFinal` with `euclidInsert fuelFn b pos (pos + s) _`
  have hbOut_eq : euclidInsert fuelFn b pos (pos + s) (fun u => z ⟨u.val, by omega⟩) = bFinal := by
    unfold euclidInsert
    have hcond : pos < pos + s ∧ pos + s ≤ k := ⟨by omega, hstop⟩
    rw [dite_eq_left hcond]
    have hsub : pos + s - pos = s := Nat.add_sub_cancel_left pos s
    have hgen : ∀ (s' : Nat) (heq : s' = s) (hstop' : pos + s' ≤ k) (z' : Fin s' → Int)
        (hz' : ∀ u : Fin s', z' u = z ⟨u.val, by omega⟩),
        (euclidSweep pos hstop' fuelFn (s' - 1) (by omega)
          (negateNegRowsAux pos hstop' z' s' le_rfl b) (zAbs z')).1 = bFinal := by
      intro s' heq hstop' z' hz'
      subst heq
      have hzeq : z' = z := funext fun u => hz' u
      subst hzeq; rfl
    exact hgen (pos + s - pos) hsub (by omega) (fun u => z ⟨u.val, by omega⟩) (fun _ => rfl)
  -- Outside `[pos, pos + s)`, `bFinal` agrees with `b`!
  have hbFinal_out : ∀ i : Fin k, i.val < pos ∨ pos + s ≤ i.val → bFinal.row i = b.row i := by
    intro i hi
    have hsw : ∀ (m : Nat) (hm : m < s) (M : Hex.Matrix Int k k) (zM : Fin s → Nat),
        (∀ r : Fin k, r.val < pos ∨ pos + s ≤ r.val → M.row r = b.row r) →
        ((euclidSweep pos hstop fuelFn m hm M zM).1).row i = b.row i := by
      intro m
      induction m with
      | zero => intro _ M _ hM; exact hM i hi
      | succ m ih =>
        intro hm M zM hM
        apply ih (by omega)
        intro r hr
        have hpc := pairCombo_loop (i := ⟨pos + m, by omega⟩) (j := ⟨pos + (m + 1), by omega⟩)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (pairCombo_init M ⟨pos + m, by omega⟩ ⟨pos + (m + 1), by omega⟩ (zM ⟨m, by omega⟩) (zM ⟨m + 1, hm⟩))
          (fuelFn (zM ⟨m + 1, hm⟩))
        have hne1 : r ≠ ⟨pos + m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : r ≠ ⟨pos + (m + 1), by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        exact (hpc.other r hne1 hne2).trans (hM r hr)
    apply hsw (s - 1) (by omega) bNeg (zAbs z)
    intro r hr
    apply _root_.Vector.ext; intro col hcol
    have h1 := negateNegRowsAux_entry pos hstop z s le_rfl b r ⟨col, hcol⟩
    have hnot : ¬ (pos ≤ r.val ∧ r.val < pos + s) := by omega
    rw [dite_eq_right hnot] at h1
    exact h1
  have hsumS : s * (k * 92 + 40) + s * (k * 75 + 20) = s * (k * 167 + 60) := by ring
  have hsumC : s * (k * 94 + 40) + s * (k * 77 + 20) = s * (k * 171 + 60) := by ring
  refine ⟨s4, st1 + st2 + st3 + 17, cy1 + cy2 + cy3 + 17, (fun c => c3 (.base c)), w4,
    ((h16Cps.trans h17Cps).trans h18Cps).trans h19Cps, by omega, by omega,
    h19Pc, h19Real.toBase, h19Real.wordVal, ?_, ?_, h19P0, h19P1, h19P2, h19P3, ?_, h19_29, h19_30⟩
  · intro i j
    dsimp only
    rw [hbOut_eq]
    by_cases hin : pos ≤ i.val ∧ i.val < pos + s
    · let u : Fin s := ⟨i.val - pos, by omega⟩
      have hi_eq : pos + u.val = i.val := by dsimp [u]; omega
      have hfin : (⟨pos + u.val, by omega⟩ : Fin k) = i := Fin.ext hi_eq
      rw [← hi_eq, h18Bas u j, hfin]
    · have hout : i.val < pos ∨ pos + s ≤ i.val := by omega
      have hne : ∀ u : Fin s, ∀ r : Fin k,
          AnyCell.base (CellStaging64.basis i.val j.val) ≠ .base (CellStaging64.basis (pos + u.val) r.val) := by
        intro u r h; have := Cell.mk.inj (AnyCell.base.inj h); unfold CellStaging64.basis at this; omega
      have hneW0 : AnyCell.base (CellStaging64.basis i.val j.val) ≠ .base ⟨.wide, 0⟩ :=
        baseCell_ne_of_kind (by decide : Kind.basis ≠ .wide)
      have hneW1 : AnyCell.base (CellStaging64.basis i.val j.val) ≠ .base ⟨.wide, 1⟩ :=
        baseCell_ne_of_kind (by decide : Kind.basis ≠ .wide)
      rw [h18CFrame _ hne,
          h17CFrame _ hneW0 hneW1 (base_ne_bkz _ _) (fun _ _ => base_ne_bkz _ _),
          h16CFrame _ (fun _ _ => base_ne_bkz _ _)]
      dsimp only
      rw [hbasis i j, hbFinal_out i hout]
  · intro c hc
    dsimp only
    have hneBas : ∀ u : Fin s, ∀ r : Fin k, AnyCell.base c ≠ .base (CellStaging64.basis (pos + u.val) r.val) := by
      intro u r h
      have hk := congrArg Cell.kind (AnyCell.base.inj h)
      rw [hc] at hk
      exact absurd hk (by decide : Kind.constant ≠ Kind.basis)
    have hneW0 : AnyCell.base c ≠ .base ⟨.wide, 0⟩ := by intro h; have := congrArg Cell.kind (AnyCell.base.inj h); rw [hc] at this; exact absurd this (by decide)
    have hneW1 : AnyCell.base c ≠ .base ⟨.wide, 1⟩ := by intro h; have := congrArg Cell.kind (AnyCell.base.inj h); rw [hc] at this; exact absurd this (by decide)
    rw [h18CFrame _ hneBas, h17CFrame _ hneW0 hneW1 (base_ne_bkz _ _) (fun _ _ => base_ne_bkz _ _),
        h16CFrame _ (fun _ _ => base_ne_bkz _ _)]
  · intro slot hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
    · exact (h19Slots _ (by decide) (by unfold SLOT_POS; decide) (by unfold SLOT_CHANGED; decide)).trans
        ((h18Slots _ (by decide) (by unfold SLOT_U SLOT_R; decide)).trans
          ((h17Slots _ (by decide) (by unfold SLOT_U SLOT_R SLOT_LIMIT SLOT_TMP0 SLOT_TMP1; decide)).trans
            (h16Slots _ (by decide) (by unfold SLOT_U SLOT_R SLOT_TMP0; decide))))

end HermiteSVP.Bkz.InsertExecution

#print axioms HermiteSVP.Bkz.InsertExecution.blk16_insert_copy_neg_at
#print axioms HermiteSVP.Bkz.InsertExecution.blk17_insert_euclid_at
#print axioms HermiteSVP.Bkz.InsertExecution.blk18_insert_commit_at
#print axioms HermiteSVP.Bkz.InsertExecution.blk19_reenter_lll_at
#print axioms HermiteSVP.Bkz.InsertExecution.bkz_insert_and_reenter_at
