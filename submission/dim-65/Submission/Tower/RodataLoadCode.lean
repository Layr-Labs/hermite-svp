import Submission.Tower.RodataTables
import Submission.Common.StepLib

/-!
# Relocatable RV64IM `.rodata` Tower Level-Table Builder (`RodataLoadCode`)

100% relocatable `113`-instruction RV64IM subroutine (`rodataBuildLevelTableCode`, `452` bytes,
zero hardcoded PCs, zero `LUI`, zero `DIVU`/`REMU`, zero subword ops, zero `by simp`,
preserves all `IsBabaiSaved` registers and `x1`), locked to the `#140` `OFF_LEVEL_DESC` ABI
(`sb + OFF_LEVEL_DESC`, `14 × 64 = 896` B):

- **Slot 0 (`sb + OFF_LEVEL_DESC + 0..56`, run header):**
  `+0: L_f (11/13)`, `+8: fifoCap (88/80)`, `+16: slotWords (8/10)`, `+24: topShift (2/3)`,
  `+32: warmupDraws_2 = 2*(C+10)*2^{a_2}`, `+40: warmupDraws_3 = 2*(C+10)*2^{a_3}`
  (`+48, +56` reserved untouched for caller's `n1Outer, n1Inner`).
- **Slot `m` (`1 ≤ m ≤ L_f`, at `sb + OFF_LEVEL_DESC + 64 * m`):**
  `+0: metaPtr_m`, `+8: dataPtr_m`, `+16: flagTblPtr_m = sb + flagTableOff cycIdx`,
  `+24: babaiStPtr_m = sb + babaiStateOff m`, `+32: shift_m`, `+40: cShift_m`,
  `+48: loBits_m`, `+56: hiStart_m`.
- **Region C Layout (exact match to `Layout.arenaTotalBytes`):**
  `Light_meta` at `sb + REGION_C_OFF`, `Heavy_meta` at `sb + REGION_C_OFF + totalMetaBytes (lightAList k)`,
  shared `data` at `sb + REGION_C_OFF + totalMetaBytes (lightAList k) + totalMetaBytes (heavyAList k)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

-- =====================================================================
-- Section 1: Pure Region C Prefix-Sum Geometry, Disjointness & `BufOk`
-- =====================================================================

/-- Tower mode parameters (`isHeavy = false` → Light `L_f = 11`, `isHeavy = true` → Heavy `L_f = 13`). -/
def towerLevels (isHeavy : Bool) : Nat := if isHeavy then 13 else 11
def towerFifoCap (isHeavy : Bool) : Nat := if isHeavy then HEAVY_FIFO_CAP else LIGHT_FIFO_CAP
def towerSlotWords (isHeavy : Bool) : Nat := if isHeavy then HEAVY_SLOT_WORDS else LIGHT_SLOT_WORDS
def towerTopShift (isHeavy : Bool) : Nat := if isHeavy then 3 else 2
def towerWarmupFactor (isHeavy : Bool) : Nat := 2 * (towerFifoCap isHeavy + 10)
def towerAList (k : Nat) (isHeavy : Bool) : List Nat := if isHeavy then heavyAList k else lightAList k

def towerLevelDesc (k : Nat) (isHeavy : Bool) (m : Nat) : LevelDesc :=
  if isHeavy then heavyLevelDesc k m else lightLevelDesc k m

def towerWarmupDraws (k : Nat) (isHeavy : Bool) (m : Nat) : Nat :=
  if m == 2 then towerWarmupFactor isHeavy * 2 ^ (towerLevelDesc k isHeavy m).a else 0

/-- Cumulative Region C metadata bytes for levels `1..idx`. -/
def metaPrefixOff (k : Nat) (isHeavy : Bool) : Nat → Nat
  | 0 => 0
  | idx + 1 =>
    let d := towerLevelDesc k isHeavy (idx + 1)
    metaPrefixOff k isHeavy idx + levelMetaBytes (idx + 1) d.a

/-- Cumulative Region C data bytes for levels `1..idx`. -/
def dataPrefixOff (k : Nat) (isHeavy : Bool) : Nat → Nat
  | 0 => 0
  | idx + 1 =>
    let d := towerLevelDesc k isHeavy (idx + 1)
    dataPrefixOff k isHeavy idx +
      levelDataBytes (idx + 1) d.a (towerFifoCap isHeavy) (towerSlotWords isHeavy)

/-- Exact 8-byte-aligned Region C metadata pointer for 1-indexed level `m` (`1 ≤ m ≤ L_f`). -/
def levelMetaPtr (sb k : Nat) (isHeavy : Bool) (m : Nat) : Nat :=
  sb + REGION_C_OFF + (if isHeavy then totalMetaBytes (lightAList k) else 0) +
    metaPrefixOff k isHeavy (m - 1)

/-- Exact 8-byte-aligned Region C data pointer for 1-indexed level `m` (`1 ≤ m ≤ L_f`). -/
def levelDataPtr (sb k : Nat) (isHeavy : Bool) (m : Nat) : Nat :=
  sb + REGION_C_OFF + totalMetaBytes (lightAList k) + totalMetaBytes (heavyAList k) +
    dataPrefixOff k isHeavy (m - 1)

/-- Unpacked level table slot stride (`8` aligned 64-bit words = `64` B, `14` slots = `896` B). -/
def LEVEL_DESC_STRIDE : Nat := 64
def LEVEL_TABLE_SLOTS : Nat := 14
def LEVEL_TABLE_WORDS : Nat := 112
def LEVEL_TABLE_BYTES : Nat := 896

/-- Slot 0 (run header) address `sb + OFF_LEVEL_DESC`. -/
abbrev levelHeaderAddr (sb : Nat) : Nat := sb + OFF_LEVEL_DESC

/-- Slot `m` (`1 ≤ m ≤ L_f`) address `sb + OFF_LEVEL_DESC + 64 * m`. -/
abbrev levelSlotAddr (sb m : Nat) : Nat := sb + OFF_LEVEL_DESC + LEVEL_DESC_STRIDE * m

/-- Memory invariant for the `#140` run header (Slot 0) at `sb + OFF_LEVEL_DESC`. -/
def LevelHeaderValid (s : State) (sb k : Nat) (isHeavy : Bool) : Prop :=
  rdW s (levelHeaderAddr sb + 0)  = BitVec.ofNat 64 (towerLevels isHeavy) ∧
  rdW s (levelHeaderAddr sb + 8)  = BitVec.ofNat 64 (towerFifoCap isHeavy) ∧
  rdW s (levelHeaderAddr sb + 16) = BitVec.ofNat 64 (towerSlotWords isHeavy) ∧
  rdW s (levelHeaderAddr sb + 24) = BitVec.ofNat 64 (towerTopShift isHeavy) ∧
  rdW s (levelHeaderAddr sb + 32) = BitVec.ofNat 64 (towerWarmupDraws k isHeavy 2) ∧
  rdW s (levelHeaderAddr sb + 40) = BitVec.ofNat 64 (towerWarmupDraws k isHeavy 3)

/-- Memory invariant for unpacked Slot `m` (`1 ≤ m ≤ L_f`) at `sb + OFF_LEVEL_DESC + 64 * m`. -/
def LevelSlotValid (s : State) (sb k : Nat) (isHeavy : Bool) (m : Nat) : Prop :=
  let d := towerLevelDesc k isHeavy m
  let entry := levelSlotAddr sb m
  rdW s (entry + 0)  = BitVec.ofNat 64 (levelMetaPtr sb k isHeavy m) ∧
  rdW s (entry + 8)  = BitVec.ofNat 64 (levelDataPtr sb k isHeavy m) ∧
  rdW s (entry + 16) = BitVec.ofNat 64 (sb + flagTableOff d.cycIdx) ∧
  rdW s (entry + 24) = BitVec.ofNat 64 (sb + babaiStateOff m) ∧
  rdW s (entry + 32) = BitVec.ofNat 64 d.shift ∧
  rdW s (entry + 40) = BitVec.ofNat 64 d.cShift ∧
  rdW s (entry + 48) = BitVec.ofNat 64 d.loBits ∧
  rdW s (entry + 56) = BitVec.ofNat 64 d.hiStart

/-- Complete memory invariant for the `#140` unpacked tower table at `sb + OFF_LEVEL_DESC`. -/
def LevelTableValid (s : State) (sb k : Nat) (isHeavy : Bool) : Prop :=
  LevelHeaderValid s sb k isHeavy ∧
  ∀ m, 1 ≤ m → m ≤ towerLevels isHeavy → LevelSlotValid s sb k isHeavy m

theorem prefixOff_total_eq :
    ∀ kIdx : Fin 26,
      let k := 40 + kIdx.val
      metaPrefixOff k false 11 = totalMetaBytes (lightAList k) ∧
      metaPrefixOff k true 13 = totalMetaBytes (heavyAList k) ∧
      dataPrefixOff k false 11 = totalDataBytes (lightAList k) LIGHT_FIFO_CAP LIGHT_SLOT_WORDS ∧
      dataPrefixOff k true 13 = totalDataBytes (heavyAList k) HEAVY_FIFO_CAP HEAVY_SLOT_WORDS := by
  decide

theorem metaPrefixOff_succ (k : Nat) (isHeavy : Bool) (idx : Nat) :
    metaPrefixOff k isHeavy (idx + 1) =
      metaPrefixOff k isHeavy idx + levelMetaBytes (idx + 1) (towerLevelDesc k isHeavy (idx + 1)).a := rfl

theorem dataPrefixOff_succ (k : Nat) (isHeavy : Bool) (idx : Nat) :
    dataPrefixOff k isHeavy (idx + 1) =
      dataPrefixOff k isHeavy idx +
        levelDataBytes (idx + 1) (towerLevelDesc k isHeavy (idx + 1)).a (towerFifoCap isHeavy) (towerSlotWords isHeavy) := rfl

theorem metaPrefixOff_mono (k : Nat) (isHeavy : Bool) {i j : Nat} (h : i ≤ j) :
    metaPrefixOff k isHeavy i ≤ metaPrefixOff k isHeavy j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    rw [hi0]
  | succ j ih =>
    by_cases he : i = j + 1
    · subst he; exact le_rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem dataPrefixOff_mono (k : Nat) (isHeavy : Bool) {i j : Nat} (h : i ≤ j) :
    dataPrefixOff k isHeavy i ≤ dataPrefixOff k isHeavy j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    rw [hi0]
  | succ j ih =>
    by_cases he : i = j + 1
    · subst he; exact le_rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem towerLevelDesc_valid {k m : Nat} {isHeavy : Bool}
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hm1 : 1 ≤ m) (hmHi : m ≤ towerLevels isHeavy) :
    2 ≤ (towerLevelDesc k isHeavy m).a ∧ (towerLevelDesc k isHeavy m).a ≤ 56 ∧
    (towerLevelDesc k isHeavy m).isFifo = (m == 2) := by
  cases isHeavy with
  | false =>
    change m ≤ 11 at hmHi
    have hv := lightLevelDesc_all_valid ⟨k - 40, by omega⟩ ⟨m - 1, by omega⟩
    have hkEq : 40 + (k - 40) = k := by omega
    have hmEq : (m - 1) + 1 = m := by omega
    rw [hkEq, hmEq] at hv
    exact ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | true =>
    change m ≤ 13 at hmHi
    have hv := heavyLevelDesc_all_valid ⟨k - 40, by omega⟩ ⟨m - 1, by omega⟩
    have hkEq : 40 + (k - 40) = k := by omega
    have hmEq : (m - 1) + 1 = m := by omega
    rw [hkEq, hmEq] at hv
    exact ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem metaPrefixOff_aligned {k idx : Nat} {isHeavy : Bool}
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hidx : idx ≤ towerLevels isHeavy) :
    metaPrefixOff k isHeavy idx % 8 = 0 := by
  induction idx with
  | zero => rfl
  | succ i ih =>
    rw [metaPrefixOff_succ]
    have h1 := ih (by omega)
    have h2 := levelMetaBytes_aligned (m := i + 1) (towerLevelDesc_valid hk40 hk65 (by omega) hidx).1
    omega

theorem dataPrefixOff_aligned (k idx : Nat) (isHeavy : Bool) :
    dataPrefixOff k isHeavy idx % 8 = 0 := by
  induction idx with
  | zero => rfl
  | succ i ih =>
    rw [dataPrefixOff_succ]
    have h2 := levelDataBytes_aligned (i + 1) (towerLevelDesc k isHeavy (i + 1)).a
      (towerFifoCap isHeavy) (towerSlotWords isHeavy)
    omega

/-- Pairwise disjointness of Region C metadata and data buffers across levels `m₁ < m₂`! -/
theorem levelPtr_disjoint {sb k m1 m2 : Nat} {isHeavy : Bool}
    (_hk40 : 40 ≤ k) (_hk65 : k ≤ 65) (h1 : 1 ≤ m1) (hlt : m1 < m2) (_h2 : m2 ≤ towerLevels isHeavy) :
    let d1 := towerLevelDesc k isHeavy m1
    levelMetaPtr sb k isHeavy m1 + levelMetaBytes m1 d1.a ≤ levelMetaPtr sb k isHeavy m2 ∧
    levelDataPtr sb k isHeavy m1 +
      levelDataBytes m1 d1.a (towerFifoCap isHeavy) (towerSlotWords isHeavy) ≤
      levelDataPtr sb k isHeavy m2 := by
  have hm1_eq : (m1 - 1) + 1 = m1 := by omega
  have hmeta_step : metaPrefixOff k isHeavy m1 =
      metaPrefixOff k isHeavy (m1 - 1) + levelMetaBytes m1 (towerLevelDesc k isHeavy m1).a := by
    rw [← hm1_eq, metaPrefixOff_succ, hm1_eq]
  have hdata_step : dataPrefixOff k isHeavy m1 =
      dataPrefixOff k isHeavy (m1 - 1) +
        levelDataBytes m1 (towerLevelDesc k isHeavy m1).a (towerFifoCap isHeavy) (towerSlotWords isHeavy) := by
    rw [← hm1_eq, dataPrefixOff_succ, hm1_eq]
  have hmonoM := metaPrefixOff_mono k isHeavy (i := m1) (j := m2 - 1) (by omega)
  have hmonoD := dataPrefixOff_mono k isHeavy (i := m1) (j := m2 - 1) (by omega)
  unfold levelMetaPtr levelDataPtr
  dsimp only
  omega

/-- Every Region C `(metaPtr_m, dataPtr_m)` produced by `rodataBuildLevelTableCode` is 8-byte aligned
and writable `BufOk` inside `dimensionRegions` for ALL `1 ≤ ambK ≤ p ≤ 65`, `40 ≤ k ≤ 65`, `1 ≤ m ≤ L_f`! -/
theorem levelTable_bufOk {image : Image} {p ambK k m : Nat} {isHeavy : Bool}
    (himg : image.byteSize < MAX_PROGRAM_BYTES)
    (hdata : image.data.length ≤ MAX_DATA_BYTES)
    (hamb : 0 < ambK) (hkp : ambK ≤ p) (hp : p ≤ 65)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hm1 : 1 ≤ m) (hmHi : m ≤ towerLevels isHeavy) :
    let regs := dimensionRegions p ambK image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let d := towerLevelDesc k isHeavy m
    BufOk regs image (levelMetaPtr sb k isHeavy m) (levelMetaBytes m d.a / 8) true ∧
    BufOk regs image (levelDataPtr sb k isHeavy m)
      (levelDataBytes m d.a (towerFifoCap isHeavy) (towerSlotWords isHeavy) / 8) true := by
  dsimp only
  set regs := dimensionRegions p ambK image S_CLAIM GAMMA_NUM GAMMA_DEN
  have hval := dimensionLayoutValid_all himg hdata hamb hkp hp
  have halign := (scratch_base_aligned (image := image) hamb hkp hp).1
  have hfit := arena_fits_scratch himg hamb hkp hp hk40 hk65
  have hptot := prefixOff_total_eq ⟨k - 40, by omega⟩
  rw [show 40 + (k - 40) = k by omega] at hptot
  have hlm_align : totalMetaBytes (lightAList k) % 8 = 0 := by
    rw [← hptot.1]; exact metaPrefixOff_aligned hk40 hk65 (by decide)
  have hhm_align : totalMetaBytes (heavyAList k) % 8 = 0 := by
    rw [← hptot.2.1]; exact metaPrefixOff_aligned hk40 hk65 (by decide)
  have hm_eq : (m - 1) + 1 = m := by omega
  have hmeta_step : metaPrefixOff k isHeavy m =
      metaPrefixOff k isHeavy (m - 1) + levelMetaBytes m (towerLevelDesc k isHeavy m).a := by
    rw [← hm_eq, metaPrefixOff_succ, hm_eq]
  have hdata_step : dataPrefixOff k isHeavy m =
      dataPrefixOff k isHeavy (m - 1) +
        levelDataBytes m (towerLevelDesc k isHeavy m).a (towerFifoCap isHeavy) (towerSlotWords isHeavy) := by
    rw [← hm_eq, dataPrefixOff_succ, hm_eq]
  have hmeta_end : metaPrefixOff k isHeavy m ≤ totalMetaBytes (towerAList k isHeavy) := by
    have hle := metaPrefixOff_mono k isHeavy hmHi
    cases isHeavy with
    | false => change metaPrefixOff k false m ≤ metaPrefixOff k false 11 at hle; rw [hptot.1] at hle; exact hle
    | true => change metaPrefixOff k true m ≤ metaPrefixOff k true 13 at hle; rw [hptot.2.1] at hle; exact hle
  have hdata_end : dataPrefixOff k isHeavy m ≤
      totalDataBytes (towerAList k isHeavy) (towerFifoCap isHeavy) (towerSlotWords isHeavy) := by
    have hle := dataPrefixOff_mono k isHeavy hmHi
    cases isHeavy with
    | false => change dataPrefixOff k false m ≤ dataPrefixOff k false 11 at hle; rw [hptot.2.2.1] at hle; exact hle
    | true => change dataPrefixOff k true m ≤ dataPrefixOff k true 13 at hle; rw [hptot.2.2.2] at hle; exact hle
  have hmb_al := levelMetaBytes_aligned (m := m) (towerLevelDesc_valid hk40 hk65 hm1 hmHi).1
  have hdb_al := levelDataBytes_aligned m (towerLevelDesc k isHeavy m).a
    (towerFifoCap isHeavy) (towerSlotWords isHeavy)
  have hmp_al := metaPrefixOff_aligned hk40 hk65 (by omega : m - 1 ≤ towerLevels isHeavy)
  have hdp_al := dataPrefixOff_aligned k (m - 1) isHeavy
  have hregC_al : REGION_C_OFF % 8 = 0 := by decide
  constructor
  · have heq : levelMetaPtr regs.scratch.1 k isHeavy m =
        regs.scratch.1 + (REGION_C_OFF + (if isHeavy then totalMetaBytes (lightAList k) else 0) +
          metaPrefixOff k isHeavy (m - 1)) := by unfold levelMetaPtr; omega
    rw [heq]
    refine bufOk_of_scratch hval halign ?_ ?_
    · cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · unfold arenaTotalBytes at hfit
      cases isHeavy <;> simp only [towerAList, Bool.false_eq_true, ↓reduceIte] at hmeta_end ⊢ <;> omega
  · have heq : levelDataPtr regs.scratch.1 k isHeavy m =
        regs.scratch.1 + (REGION_C_OFF + totalMetaBytes (lightAList k) + totalMetaBytes (heavyAList k) +
          dataPrefixOff k isHeavy (m - 1)) := by unfold levelDataPtr; omega
    rw [heq]
    refine bufOk_of_scratch hval halign ?_ ?_
    · omega
    · unfold arenaTotalBytes at hfit
      cases isHeavy
      · change dataPrefixOff k false m ≤ totalDataBytes (lightAList k) LIGHT_FIFO_CAP LIGHT_SLOT_WORDS at hdata_end
        have hle : totalDataBytes (lightAList k) LIGHT_FIFO_CAP LIGHT_SLOT_WORDS ≤
            max (totalDataBytes (lightAList k) LIGHT_FIFO_CAP LIGHT_SLOT_WORDS)
                (totalDataBytes (heavyAList k) HEAVY_FIFO_CAP HEAVY_SLOT_WORDS) := le_max_left _ _
        omega
      · change dataPrefixOff k true m ≤ totalDataBytes (heavyAList k) HEAVY_FIFO_CAP HEAVY_SLOT_WORDS at hdata_end
        have hle : totalDataBytes (heavyAList k) HEAVY_FIFO_CAP HEAVY_SLOT_WORDS ≤
            max (totalDataBytes (lightAList k) LIGHT_FIFO_CAP LIGHT_SLOT_WORDS)
                (totalDataBytes (heavyAList k) HEAVY_FIFO_CAP HEAVY_SLOT_WORDS) := le_max_right _ _
        omega

-- =====================================================================
-- Section 2: Relocatable `rodataBuildLevelTableCode` (`113` Instrs)
-- =====================================================================

private def IsLoadTemp : Reg → Prop
  | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x13 | .x14
  | .x15 | .x16 | .x17 | .x28 | .x29 | .x30 | .x31 => True
  | _ => False

private theorem isBabaiSaved_not_loadTemp {r : Reg} (h : IsBabaiSaved r) : ¬IsLoadTemp r := by
  cases r <;> first | exact absurd h (by decide) | exact id

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem bv64_add_nat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem bv64_mul_nat (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul a b).symm

private theorem bv64_shl_nat (x a : Nat) :
    (BitVec.ofNat 64 x <<< a) = BitVec.ofNat 64 (x * 2 ^ a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_mul_mod]

private theorem bv64_sub_const {n c : Nat} (hnc : c ≤ n)
    (hsext : signExtend12 (BitVec.ofInt 12 (-(c : Int))) = -BitVec.ofNat 64 c) :
    BitVec.ofNat 64 n + signExtend12 (BitVec.ofInt 12 (-(c : Int))) = BitVec.ofNat 64 (n - c) := by
  have h : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - c) + BitVec.ofNat 64 c := by
    rw [bv64_add_nat, Nat.sub_add_cancel hnc]
  rw [hsext, h, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

private theorem bv64_add_sext12_zero (w : BitVec 64) :
    w + signExtend12 (BitVec.ofNat 12 0) = w := by
  rw [show signExtend12 (BitVec.ofNat 12 0) = 0#64 by decide, BitVec.add_zero]

private theorem bv64_and_sext255 (w : BitVec 64) :
    (w &&& signExtend12 (BitVec.ofNat 12 255)) = (w &&& BitVec.ofNat 64 0xFF) := by
  rw [show signExtend12 (BitVec.ofNat 12 255) = BitVec.ofNat 64 0xFF by decide]

private theorem memOnlyIn_of_sd_step {s s' : State} {lo hi addr : Nat}
    (hlo : lo ≤ addr) (hhi : addr < hi)
    (hne : ∀ a, a < 2 ^ 64 → a ≠ addr → rdW s' a = rdW s a) :
    MemOnlyIn s s' lo hi :=
  fun a ha hnot => hne a ha (by omega)

private theorem memOnlyIn_mono {s s' : State} {lo1 hi1 lo2 hi2 : Nat}
    (h : MemOnlyIn s s' lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    MemOnlyIn s s' lo2 hi2 :=
  fun a ha hnot => h a ha (by omega)

/-- Relocatable `113`-instruction RV64IM level-table builder locked to `#140`:
populates Slot 0 (run header) and Slots `1..L_f` at `sb + OFF_LEVEL_DESC`. -/
def rodataBuildLevelTableCode : List Instruction :=
  [ -- Chunk 1 (`0..13`): load `lightMetaTot` & `heavyMetaTot` from `.rodata` `DIM_PARAMS`, compute Region C bases
    .base (.ADDI .x10 .x10 (BitVec.ofInt 12 (-40))),  --  0: x10 = k - 40
    .base (.ADDI .x5 .x0 (BitVec.ofNat 12 80)),       --  1: x5  = 80 = DIM_PARAM_BYTES
    .base (.MUL .x5 .x10 .x5),                        --  2: x5  = 80 * (k - 40)
    .base (.ADDI .x6 .x0 (BitVec.ofNat 12 1588)),     --  3: x6  = 1588
    .base (.SLLI .x6 .x6 (BitVec.ofNat 6 2)),         --  4: x6  = 6352 = RODATA_OFF_DIM_PARAMS
    .base (.ADD .x5 .x5 .x6),                         --  5: x5  = RODATA_OFF_DIM_PARAMS + 80 * (k - 40)
    .base (.ADD .x5 .x13 .x5),                        --  6: x5  = dataBase + ...
    .base (.LD .x6 .x5 (BitVec.ofNat 12 64)),         --  7: x6  = totalMetaBytes (lightAList k)
    .base (.LD .x7 .x5 (BitVec.ofNat 12 72)),         --  8: x7  = totalMetaBytes (heavyAList k)
    .base (.ADDI .x5 .x0 (BitVec.ofNat 12 5)),        --  9: x5  = 5
    .base (.SLLI .x5 .x5 (BitVec.ofNat 6 20)),        -- 10: x5  = 0x500000 = REGION_C_OFF
    .base (.ADD .x5 .x12 .x5),                        -- 11: x5  = sb + REGION_C_OFF (lightMetaBase)
    .base (.ADD .x14 .x5 .x6),                        -- 12: x14 = sb + REGION_C_OFF + lightMetaTot (heavyMetaBase)
    .base (.ADD .x15 .x14 .x7),                       -- 13: x15 = sb + REGION_C_OFF + lightMetaTot + heavyMetaTot (dataBase)
    -- Chunk 2 (`14..25`): compute Region B pointers (`babaiStride`, `babaiStPtr`, `flagBase`, `headerPtr`)
    .base (.ADDI .x30 .x0 (BitVec.ofNat 12 17)),      -- 14: x30 = 17
    .base (.SLLI .x30 .x30 (BitVec.ofNat 6 10)),      -- 15: x30 = 0x4400 = BABAI_STATE_STRIDE
    .base (.ADDI .x31 .x0 (BitVec.ofNat 12 4)),       -- 16: x31 = 4
    .base (.SLLI .x31 .x31 (BitVec.ofNat 6 20)),      -- 17: x31 = 0x400000 = OFF_BABAI_STATES
    .base (.ADD .x31 .x12 .x31),                      -- 18: x31 = sb + OFF_BABAI_STATES
    .base (.ADD .x31 .x31 .x30),                      -- 19: x31 = sb + babaiStateOff 1
    .base (.ADDI .x6 .x0 (BitVec.ofNat 12 70)),       -- 20: x6  = 0x46
    .base (.SLLI .x6 .x6 (BitVec.ofNat 6 16)),        -- 21: x6  = 0x460000 = OFF_FLAGS
    .base (.ADD .x12 .x12 .x6),                       -- 22: x12 = sb + OFF_FLAGS (flagBase)
    .base (.ADDI .x6 .x0 (BitVec.ofNat 12 1)),        -- 23: x6  = 1
    .base (.SLLI .x6 .x6 (BitVec.ofNat 6 13)),        -- 24: x6  = 0x2000 = OFF_LEVEL_DESC - OFF_FLAGS
    .base (.ADD .x16 .x12 .x6),                       -- 25: x16 = sb + OFF_LEVEL_DESC (headerPtr)
    -- Chunk 3 (`26..61`): mode branch (`isHeavy == 0` Light vs `1` Heavy) + header `+0..+24`
    .base (.BNE .x11 .x0 (relBranchOff 26 44)),       -- 26: if isHeavy ≠ 0 goto 44
    -- Light branch (`27..43`):
    .base (.ADDI .x17 .x0 (BitVec.ofNat 12 11)),      -- 27: x17 = 11 (L_f)
    .base (.SD .x16 .x17 (BitVec.ofNat 12 0)),        -- 28: header[+0] = 11
    .base (.ADDI .x7 .x0 (BitVec.ofNat 12 109)),      -- 29: x7  = 109 (fifoCap)
    .base (.SD .x16 .x7 (BitVec.ofNat 12 8)),         -- 30: header[+8] = 109
    .base (.ADDI .x6 .x0 (BitVec.ofNat 12 8)),        -- 31: x6  = 8 (slotWords)
    .base (.SD .x16 .x6 (BitVec.ofNat 12 16)),        -- 32: header[+16] = 8
    .base (.ADDI .x6 .x0 (BitVec.ofNat 12 2)),        -- 33: x6  = 2 (topShift)
    .base (.SD .x16 .x6 (BitVec.ofNat 12 24)),        -- 34: header[+24] = 2
    .base (.ADDI .x29 .x0 (BitVec.ofNat 12 64)),      -- 35: x29 = 64 (oneSlotBytes)
    .base (.MUL .x28 .x7 .x29),                       -- 36: x28 = 6976 (fifoBytes)
    .base (.ADDI .x6 .x0 (BitVec.ofNat 12 238)),      -- 37: x6  = 238 (warmFactor)
    .base (.ADDI .x7 .x0 (BitVec.ofNat 12 88)),       -- 38: x7  = 88 (8 * 11)
    .base (.MUL .x14 .x10 .x7),                       -- 39: x14 = 88 * (k - 40)
    .base (.ADDI .x7 .x0 (BitVec.ofNat 12 1360)),     -- 40: x7  = 1360 = RODATA_OFF_LIGHT_DESC
    .base (.ADD .x14 .x14 .x7),                       -- 41: x14 = RODATA_OFF_LIGHT_DESC + 88 * (k - 40)
    .base (.ADD .x14 .x13 .x14),                      -- 42: x14 = srcPtr (Light m = 1)
    .base (.JAL .x0 (relJalOff 43 62)),               -- 43: goto 62
    -- Heavy branch (`44..61`):
    .base (.ADDI .x5 .x14 (BitVec.ofNat 12 0)),       -- 44: x5  = heavyMetaBase (metaPtr)
    .base (.ADDI .x17 .x0 (BitVec.ofNat 12 13)),      -- 45: x17 = 13 (L_f)
    .base (.SD .x16 .x17 (BitVec.ofNat 12 0)),        -- 46: header[+0] = 13
    .base (.ADDI .x7 .x0 (BitVec.ofNat 12 127)),      -- 47: x7  = 127 (fifoCap)
    .base (.SD .x16 .x7 (BitVec.ofNat 12 8)),         -- 48: header[+8] = 127
    .base (.ADDI .x6 .x0 (BitVec.ofNat 12 10)),       -- 49: x6  = 10 (slotWords)
    .base (.SD .x16 .x6 (BitVec.ofNat 12 16)),        -- 50: header[+16] = 10
    .base (.ADDI .x6 .x0 (BitVec.ofNat 12 3)),        -- 51: x6  = 3 (topShift)
    .base (.SD .x16 .x6 (BitVec.ofNat 12 24)),        -- 52: header[+24] = 3
    .base (.ADDI .x29 .x0 (BitVec.ofNat 12 80)),      -- 53: x29 = 80 (oneSlotBytes)
    .base (.MUL .x28 .x7 .x29),                       -- 54: x28 = 10160 (fifoBytes)
    .base (.ADDI .x6 .x0 (BitVec.ofNat 12 274)),      -- 55: x6  = 274 (warmFactor)
    .base (.ADDI .x7 .x0 (BitVec.ofNat 12 104)),      -- 56: x7  = 104 (8 * 13)
    .base (.MUL .x14 .x10 .x7),                       -- 57: x14 = 104 * (k - 40)
    .base (.ADDI .x7 .x0 (BitVec.ofNat 12 912)),      -- 58: x7  = 912
    .base (.SLLI .x7 .x7 (BitVec.ofNat 6 2)),         -- 59: x7  = 3648 = RODATA_OFF_HEAVY_DESC
    .base (.ADD .x14 .x14 .x7),                       -- 60: x14 = RODATA_OFF_HEAVY_DESC + 104 * (k - 40)
    .base (.ADD .x14 .x13 .x14),                      -- 61: x14 = srcPtr (Heavy m = 1)
    -- Chunk 4 (`62..71`): compute `warmupDraws_2, warmupDraws_3`, save `L_f` in `x10`, advance `x16` to Slot 1
    .base (.LD .x7 .x14 (BitVec.ofNat 12 8)),         -- 62: x7 = packLevelDesc (m = 2)
    .base (.ANDI .x7 .x7 (BitVec.ofNat 12 255)),      -- 63: x7 = a_2
    .base (.SLL .x7 .x6 .x7),                         -- 64: x7 = warmFactor <<< a_2
    .base (.SD .x16 .x7 (BitVec.ofNat 12 32)),        -- 65: header[+32] = warmupDraws_2
    .base (.LD .x7 .x14 (BitVec.ofNat 12 16)),        -- 66: x7 = packLevelDesc (m = 3)
    .base (.ANDI .x7 .x7 (BitVec.ofNat 12 255)),      -- 67: x7 = a_3
    .base (.SLL .x7 .x6 .x7),                         -- 68: x7 = warmFactor <<< a_3
    .base (.SD .x16 .x0 (BitVec.ofNat 12 40)),        -- 69: header[+40] = warmupDraws_3 = 0 (1-FIFO!)
    .base (.ADDI .x10 .x17 (BitVec.ofNat 12 0)),      -- 70: x10 = L_f (return value)
    .base (.ADDI .x16 .x16 (BitVec.ofNat 12 64)),     -- 71: x16 = levelSlotAddr sb 1
    -- Chunk 5 (`72..93`): loop guard + unpack & store all 8 words of Slot `m`
    .base (.BEQ .x17 .x0 (relBranchOff 72 112)),      -- 72: if rem == 0 goto 112
    .base (.LD .x6 .x14 (BitVec.ofNat 12 0)),         -- 73: x6 = w = packLevelDesc d
    .base (.SD .x16 .x5 (BitVec.ofNat 12 0)),         -- 74: slot[+0]  = metaPtr_m
    .base (.SD .x16 .x15 (BitVec.ofNat 12 8)),        -- 75: slot[+8]  = dataPtr_m
    .base (.SD .x16 .x31 (BitVec.ofNat 12 24)),       -- 76: slot[+24] = babaiStPtr_m
    .base (.SRLI .x7 .x6 (BitVec.ofNat 6 32)),        -- 77: x7 = w >>> 32
    .base (.ANDI .x7 .x7 (BitVec.ofNat 12 255)),      -- 78: x7 = cycIdx
    .base (.SLLI .x7 .x7 (BitVec.ofNat 6 11)),        -- 79: x7 = cycIdx * 0x800
    .base (.ADD .x7 .x12 .x7),                        -- 80: x7 = sb + flagTableOff cycIdx
    .base (.SD .x16 .x7 (BitVec.ofNat 12 16)),        -- 81: slot[+16] = flagTblPtr_m
    .base (.SRLI .x7 .x6 (BitVec.ofNat 6 8)),         -- 82: x7 = w >>> 8
    .base (.ANDI .x7 .x7 (BitVec.ofNat 12 255)),      -- 83: x7 = shift
    .base (.SD .x16 .x7 (BitVec.ofNat 12 32)),        -- 84: slot[+32] = shift_m
    .base (.SRLI .x7 .x6 (BitVec.ofNat 6 40)),        -- 85: x7 = w >>> 40
    .base (.ANDI .x7 .x7 (BitVec.ofNat 12 255)),      -- 86: x7 = cShift
    .base (.SD .x16 .x7 (BitVec.ofNat 12 40)),        -- 87: slot[+40] = cShift_m
    .base (.SRLI .x7 .x6 (BitVec.ofNat 6 16)),        -- 88: x7 = w >>> 16
    .base (.ANDI .x7 .x7 (BitVec.ofNat 12 255)),      -- 89: x7 = loBits
    .base (.SD .x16 .x7 (BitVec.ofNat 12 48)),        -- 90: slot[+48] = loBits_m
    .base (.SRLI .x7 .x6 (BitVec.ofNat 6 24)),        -- 91: x7 = w >>> 24
    .base (.ANDI .x7 .x7 (BitVec.ofNat 12 255)),      -- 92: x7 = hiStart
    .base (.SD .x16 .x7 (BitVec.ofNat 12 56)),        -- 93: slot[+56] = hiStart_m
    -- Chunk 6 (`94..111`): advance Region C `(metaPtr, dataPtr)`, `babaiStPtr`, `srcPtr`, `outPtr`, `rem`
    .base (.ANDI .x7 .x6 (BitVec.ofNat 12 255)),      -- 94: x7  = a_m
    .base (.SRLI .x11 .x6 (BitVec.ofNat 6 48)),       -- 95: x11 = w >>> 48
    .base (.ANDI .x11 .x11 (BitVec.ofNat 12 255)),    -- 96: x11 = isFifo
    .base (.BNE .x11 .x0 (relBranchOff 97 101)),      -- 97: if isFifo ≠ 0 goto 101
    .base (.ADDI .x11 .x0 (BitVec.ofNat 12 2)),       -- 98: x11 = 2 (1-slot meta bytes/coset)
    .base (.ADDI .x13 .x29 (BitVec.ofNat 12 0)),      -- 99: x13 = oneSlotBytes
    .base (.JAL .x0 (relJalOff 100 103)),             -- 100: goto 103
    .base (.ADDI .x11 .x0 (BitVec.ofNat 12 4)),       -- 101: x11 = 4 (FIFO meta bytes/coset)
    .base (.ADDI .x13 .x28 (BitVec.ofNat 12 0)),      -- 102: x13 = fifoBytes
    .base (.SLL .x11 .x11 .x7),                       -- 103: x11 = levelMetaBytes m a_m
    .base (.SLL .x13 .x13 .x7),                       -- 104: x13 = levelDataBytes m a_m fifoCap slotWords
    .base (.ADD .x5 .x5 .x11),                        -- 105: metaPtr += levelMetaBytes
    .base (.ADD .x15 .x15 .x13),                      -- 106: dataPtr += levelDataBytes
    .base (.ADD .x31 .x31 .x30),                      -- 107: babaiStPtr += BABAI_STATE_STRIDE
    .base (.ADDI .x14 .x14 (BitVec.ofNat 12 8)),      -- 108: srcPtr += 8
    .base (.ADDI .x16 .x16 (BitVec.ofNat 12 64)),     -- 109: outPtr += 64
    .base (.ADDI .x17 .x17 (BitVec.ofInt 12 (-1))),   -- 110: rem -= 1
    .base (.JAL .x0 (relJalOff 111 72)),              -- 111: goto 72
    .base (.JALR .x0 .x1 (BitVec.ofNat 12 0))         -- 112: ret (x10 = L_f)
  ]

theorem rodataBuildLevelTableCode_len : rodataBuildLevelTableCode.length = 113 := by decide

theorem rodataBuildLevelTableCode_encodable : rodataBuildLevelTableCode.all isEncodable = true := by
  simp only [rodataBuildLevelTableCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

-- =====================================================================
-- Section 3: Chunked Step-by-Step Verification (`≤ 22` Steps / Theorem)
-- =====================================================================

private theorem fetch_load {image : Image} {base a : Nat} (j : Nat) {s : State}
    (hslice : SliceAt image base rodataBuildLevelTableCode)
    (hpc : s.pc = pcAt a) (ha : a = base + j := by omega) (hj : j < 113 := by decide) :
    fetch image s = some (rodataBuildLevelTableCode[j]'(by rw [rodataBuildLevelTableCode_len]; exact hj)) :=
  fetch_of_slice hslice (by rw [rodataBuildLevelTableCode_len]; exact hj) (ha ▸ hpc)

private theorem rodata_towerDesc_read {image : Image} {s : State}
    (hro : RodataLoaded image s) {k m : Nat} {isHeavy : Bool}
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hm1 : 1 ≤ m) (hmHi : m ≤ towerLevels isHeavy) :
    let off := if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC
    let d := towerLevelDesc k isHeavy m
    let w := rdW s (Riscv.dataBase image + off + 8 * ((k - 40) * towerLevels isHeavy + (m - 1)))
    w = packLevelDesc d ∧
    unpackByte w 0 = BitVec.ofNat 64 d.a ∧
    unpackByte w 1 = BitVec.ofNat 64 d.shift ∧
    unpackByte w 2 = BitVec.ofNat 64 d.loBits ∧
    unpackByte w 3 = BitVec.ofNat 64 d.hiStart ∧
    unpackByte w 4 = BitVec.ofNat 64 d.cycIdx ∧
    unpackByte w 5 = BitVec.ofNat 64 d.cShift ∧
    unpackByte w 6 = BitVec.ofNat 64 (if d.isFifo then 1 else 0) := by
  cases isHeavy with
  | false =>
    exact rodata_lightDesc_read hro hk40 hk65 hm1 hmHi
  | true =>
    exact rodata_heavyDesc_read hro hk40 hk65 hm1 hmHi

/-- Chunk 1 (`0..13`, 14 steps, 15 cycles): load `lightMetaTot` & `heavyMetaTot` from `.rodata`,
compute initial Region C bases (`x5`, `x14`, `x15`). -/
private theorem rodataLoad_chunk1 {regions : MemoryRegions} {image : Image} {base k sb : Nat}
    {s0 : State} (hslice : SliceAt image base rodataBuildLevelTableCode)
    (hro : RodataLoaded image s0) (hroBuf : BufOk regions image (Riscv.dataBase image) RODATA_TOTAL_WORDS false)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65)
    (hpc : s0.pc = pcAt (base + 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 sb)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 (Riscv.dataBase image)) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 14 15 ∧
      s1.pc = pcAt (base + 14) ∧ s1.mem = s0.mem ∧
      s1.getReg .x10 = BitVec.ofNat 64 (k - 40) ∧ s1.getReg .x11 = s0.getReg .x11 ∧
      s1.getReg .x12 = BitVec.ofNat 64 sb ∧ s1.getReg .x13 = BitVec.ofNat 64 (Riscv.dataBase image) ∧
      s1.getReg .x5  = BitVec.ofNat 64 (sb + REGION_C_OFF) ∧
      s1.getReg .x14 = BitVec.ofNat 64 (sb + REGION_C_OFF + totalMetaBytes (lightAList k)) ∧
      s1.getReg .x15 = BitVec.ofNat 64 (sb + REGION_C_OFF + totalMetaBytes (lightAList k) + totalMetaBytes (heavyAList k)) ∧
      (∀ r, ¬IsLoadTemp r → s1.getReg r = s0.getReg r) := by
  have hd8 := rodata_dimParams_read hro hk40 hk65 (wIdx := 8) (by decide)
  have hd9 := rodata_dimParams_read hro hk40 hk65 (wIdx := 9) (by decide)
  simp only [dimParamWord] at hd8 hd9
  obtain ⟨s1, r1, pc1, m1, g1, o1⟩ := step_addi_ex (fetch_load 0 hslice hpc) hpc (by decide)
  obtain ⟨s2, r2, pc2, m2, g2, o2⟩ := step_li12_ex (fetch_load 1 hslice pc1) pc1 (by decide)
  obtain ⟨s3, r3, pc3, m3, g3, o3⟩ := step_mul_ex (fetch_load 2 hslice pc2) pc2 (by decide)
  obtain ⟨s4, r4, pc4, m4, g4, o4⟩ := step_li12_ex (fetch_load 3 hslice pc3) pc3 (by decide)
  obtain ⟨s5, r5, pc5, m5, g5, o5⟩ := step_slli_ex (fetch_load 4 hslice pc4) pc4 (by decide)
  obtain ⟨s6, r6, pc6, m6, g6, o6⟩ := step_add_ex (fetch_load 5 hslice pc5) pc5 (by decide)
  obtain ⟨s7, r7, pc7, m7, g7, o7⟩ := step_add_ex (fetch_load 6 hslice pc6) pc6 (by decide)
  have o07 : ∀ r, r ≠ .x10 → r ≠ .x5 → r ≠ .x6 → s7.getReg r = s0.getReg r := fun r h10 h5 h6 => by
    rw [o7 r h5, o6 r h5, o5 r h6, o4 r h6, o3 r h5, o2 r h5, o1 r h10]
  have hx10_1 : s1.getReg .x10 = BitVec.ofNat 64 (k - 40) := by
    rw [g1, hx10]; exact bv64_sub_const hk40 (by decide)
  have hx10_7 : s7.getReg .x10 = BitVec.ofNat 64 (k - 40) := by
    rw [o7 .x10 (by decide), o6 .x10 (by decide), o5 .x10 (by decide), o4 .x10 (by decide),
        o3 .x10 (by decide), o2 .x10 (by decide), hx10_1]
  have hx5_7 : s7.getReg .x5 = BitVec.ofNat 64 (Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (k - 40)) := by
    rw [g7, o6 .x13 (by decide), o5 .x13 (by decide), o4 .x13 (by decide), o3 .x13 (by decide),
        o2 .x13 (by decide), o1 .x13 (by decide), hx13,
        g6, o5 .x5 (by decide), o4 .x5 (by decide), g3, o2 .x10 (by decide), hx10_1, g2, g5, g4,
        show signExtend12 (BitVec.ofNat 12 80) = BitVec.ofNat 64 80 by decide,
        show signExtend12 (BitVec.ofNat 12 1588) = BitVec.ofNat 64 1588 by decide,
        show (BitVec.ofNat 6 2).toNat = 2 by decide, bv64_mul_nat, bv64_shl_nat, bv64_add_nat, bv64_add_nat]
    congr 1; unfold RODATA_OFF_DIM_PARAMS DIM_PARAM_BYTES; omega
  have ha8 : s7.getReg .x5 + signExtend12 (BitVec.ofNat 12 64) =
      BitVec.ofNat 64 (Riscv.dataBase image + 8 * (RODATA_WORD_DIM_PARAMS + (k - 40) * 10 + 8)) := by
    rw [hx5_7, bv64_add_sext12_nat (by decide)]
    congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega
  have ha9 : s7.getReg .x5 + signExtend12 (BitVec.ofNat 12 72) =
      BitVec.ofNat 64 (Riscv.dataBase image + 8 * (RODATA_WORD_DIM_PARAMS + (k - 40) * 10 + 9)) := by
    rw [hx5_7, bv64_add_sext12_nat (by decide)]
    congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega
  obtain ⟨s8, r8, pc8, m8, g8, o8⟩ := step_ld_buf_ex (fetch_load 7 hslice pc7) pc7 hroBuf
    (i := RODATA_WORD_DIM_PARAMS + (k - 40) * 10 + 8)
    (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega) ha8 (by decide)
  obtain ⟨s9, r9, pc9, m9, g9, o9⟩ := step_ld_buf_ex (fetch_load 8 hslice pc8) pc8 hroBuf
    (i := RODATA_WORD_DIM_PARAMS + (k - 40) * 10 + 9)
    (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega) (by rw [o8 .x5 (by decide)]; exact ha9) (by decide)
  obtain ⟨s10, r10, pc10, m10, g10, o10⟩ := step_li12_ex (fetch_load 9 hslice pc9) pc9 (by decide)
  obtain ⟨s11, r11, pc11, m11, g11, o11⟩ := step_slli_ex (fetch_load 10 hslice pc10) pc10 (by decide)
  obtain ⟨s12, r12, pc12, m12, g12, o12⟩ := step_add_ex (fetch_load 11 hslice pc11) pc11 (by decide)
  obtain ⟨s13, r13, pc13, m13, g13, o13⟩ := step_add_ex (fetch_load 12 hslice pc12) pc12 (by decide)
  obtain ⟨s14, r14, pc14, m14, g14, o14⟩ := step_add_ex (fetch_load 13 hslice pc13) pc13 (by decide)
  have o714 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x14 → r ≠ .x15 → s14.getReg r = s7.getReg r :=
    fun r h5 h6 h7 h14 h15 => by rw [o14 r h15, o13 r h14, o12 r h5, o11 r h5, o10 r h5, o9 r h7, o8 r h6]
  have hm7 : s7.mem = s0.mem := by rw [m7, m6, m5, m4, m3, m2, m1]
  have hg8 : s8.getReg .x6 = BitVec.ofNat 64 (totalMetaBytes (lightAList k)) := by
    rw [g8, show rdW s7 (Riscv.dataBase image + 8 * (RODATA_WORD_DIM_PARAMS + (k - 40) * 10 + 8)) =
        rdW s0 (Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (k - 40) + 8 * 8) by
      unfold rdW MachineState.getMem; rw [hm7]; congr 2
      unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega, hd8]
  have hg9 : s9.getReg .x7 = BitVec.ofNat 64 (totalMetaBytes (heavyAList k)) := by
    rw [g9, show rdW s8 (Riscv.dataBase image + 8 * (RODATA_WORD_DIM_PARAMS + (k - 40) * 10 + 9)) =
        rdW s0 (Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (k - 40) + 8 * 9) by
      unfold rdW MachineState.getMem; rw [m8, hm7]; congr 2
      unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega, hd9]
  have hx5_12 : s12.getReg .x5 = BitVec.ofNat 64 (sb + REGION_C_OFF) := by
    rw [g12, o11 .x12 (by decide), o10 .x12 (by decide), o9 .x12 (by decide), o8 .x12 (by decide),
        o07 .x12 (by decide) (by decide) (by decide), hx12, g11, g10,
        show signExtend12 (BitVec.ofNat 12 5) = BitVec.ofNat 64 5 by decide,
        show (BitVec.ofNat 6 20).toNat = 20 by decide, bv64_shl_nat, bv64_add_nat]
    apply congrArg (BitVec.ofNat 64); unfold REGION_C_OFF; omega
  have hx14_13 : s13.getReg .x14 = BitVec.ofNat 64 (sb + REGION_C_OFF + totalMetaBytes (lightAList k)) := by
    rw [g13, hx5_12, o12 .x6 (by decide), o11 .x6 (by decide), o10 .x6 (by decide), o9 .x6 (by decide), hg8, bv64_add_nat]
  have hx15_14 : s14.getReg .x15 =
      BitVec.ofNat 64 (sb + REGION_C_OFF + totalMetaBytes (lightAList k) + totalMetaBytes (heavyAList k)) := by
    rw [g14, hx14_13, o13 .x7 (by decide), o12 .x7 (by decide), o11 .x7 (by decide), o10 .x7 (by decide), hg9, bv64_add_nat]
  refine ⟨s14, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
    |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13 |>.thenDo r14,
    pc14, by rw [m14, m13, m12, m11, m10, m9, m8, hm7],
    (o714 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10_7,
    (o714 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (o07 .x11 (by decide) (by decide) (by decide)),
    (o714 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((o07 .x12 (by decide) (by decide) (by decide)).trans hx12),
    (o714 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((o07 .x13 (by decide) (by decide) (by decide)).trans hx13),
    by rw [o14 .x5 (by decide), o13 .x5 (by decide), hx5_12],
    by rw [o14 .x14 (by decide), hx14_13], hx15_14, fun r hr => by
      have hne : ∀ t, IsLoadTemp t → r ≠ t := fun t ht h => hr (h ▸ ht)
      exact (o714 r (hne .x5 trivial) (hne .x6 trivial) (hne .x7 trivial) (hne .x14 trivial) (hne .x15 trivial)).trans
        (o07 r (hne .x10 trivial) (hne .x5 trivial) (hne .x6 trivial))⟩

/-- Chunk 2 (`14..25`, 12 steps, 12 cycles): compute Region B pointers (`x30`, `x31`, `x12`, `x16`). -/
private theorem rodataLoad_chunk2 {regions : MemoryRegions} {image : Image} {base sb : Nat}
    {s0 : State} (hslice : SliceAt image base rodataBuildLevelTableCode)
    (hpc : s0.pc = pcAt (base + 14))
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 sb) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 12 12 ∧
      s1.pc = pcAt (base + 26) ∧ s1.mem = s0.mem ∧
      s1.getReg .x30 = BitVec.ofNat 64 BABAI_STATE_STRIDE ∧
      s1.getReg .x31 = BitVec.ofNat 64 (sb + babaiStateOff 1) ∧
      s1.getReg .x12 = BitVec.ofNat 64 (sb + OFF_FLAGS) ∧
      s1.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) ∧
      (∀ r, r ≠ .x30 → r ≠ .x31 → r ≠ .x6 → r ≠ .x12 → r ≠ .x16 → s1.getReg r = s0.getReg r) := by
  obtain ⟨s1, r1, pc1, m1, g1, o1⟩ := step_li12_ex (fetch_load 14 hslice hpc) hpc (by decide)
  obtain ⟨s2, r2, pc2, m2, g2, o2⟩ := step_slli_ex (fetch_load 15 hslice pc1) pc1 (by decide)
  obtain ⟨s3, r3, pc3, m3, g3, o3⟩ := step_li12_ex (fetch_load 16 hslice pc2) pc2 (by decide)
  obtain ⟨s4, r4, pc4, m4, g4, o4⟩ := step_slli_ex (fetch_load 17 hslice pc3) pc3 (by decide)
  obtain ⟨s5, r5, pc5, m5, g5, o5⟩ := step_add_ex (fetch_load 18 hslice pc4) pc4 (by decide)
  obtain ⟨s6, r6, pc6, m6, g6, o6⟩ := step_add_ex (fetch_load 19 hslice pc5) pc5 (by decide)
  obtain ⟨s7, r7, pc7, m7, g7, o7⟩ := step_li12_ex (fetch_load 20 hslice pc6) pc6 (by decide)
  obtain ⟨s8, r8, pc8, m8, g8, o8⟩ := step_slli_ex (fetch_load 21 hslice pc7) pc7 (by decide)
  obtain ⟨s9, r9, pc9, m9, g9, o9⟩ := step_add_ex (fetch_load 22 hslice pc8) pc8 (by decide)
  obtain ⟨s10, r10, pc10, m10, g10, o10⟩ := step_li12_ex (fetch_load 23 hslice pc9) pc9 (by decide)
  obtain ⟨s11, r11, pc11, m11, g11, o11⟩ := step_slli_ex (fetch_load 24 hslice pc10) pc10 (by decide)
  obtain ⟨s12, r12, pc12, m12, g12, o12⟩ := step_add_ex (fetch_load 25 hslice pc11) pc11 (by decide)
  have hx30 : s2.getReg .x30 = BitVec.ofNat 64 BABAI_STATE_STRIDE := by
    rw [g2, g1, show signExtend12 (BitVec.ofNat 12 17) = BitVec.ofNat 64 17 by decide,
        show (BitVec.ofNat 6 10).toNat = 10 by decide, bv64_shl_nat]
    apply congrArg (BitVec.ofNat 64); unfold BABAI_STATE_STRIDE; omega
  have hx12_4 : s4.getReg .x12 = BitVec.ofNat 64 sb := by
    rw [o4 .x12 (by decide), o3 .x12 (by decide), o2 .x12 (by decide), o1 .x12 (by decide), hx12]
  have hx31 : s6.getReg .x31 = BitVec.ofNat 64 (sb + babaiStateOff 1) := by
    rw [g6, g5, hx12_4, g4, g3, o5 .x30 (by decide), o4 .x30 (by decide), o3 .x30 (by decide), hx30,
        show signExtend12 (BitVec.ofNat 12 4) = BitVec.ofNat 64 4 by decide,
        show (BitVec.ofNat 6 20).toNat = 20 by decide, bv64_shl_nat, bv64_add_nat, bv64_add_nat]
    apply congrArg (BitVec.ofNat 64); unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE; omega
  have hx12_9 : s9.getReg .x12 = BitVec.ofNat 64 (sb + OFF_FLAGS) := by
    rw [g9, o8 .x12 (by decide), o7 .x12 (by decide), o6 .x12 (by decide), o5 .x12 (by decide), hx12_4,
        g8, g7, show signExtend12 (BitVec.ofNat 12 70) = BitVec.ofNat 64 70 by decide,
        show (BitVec.ofNat 6 16).toNat = 16 by decide, bv64_shl_nat, bv64_add_nat]
    apply congrArg (BitVec.ofNat 64); unfold OFF_FLAGS; omega
  have hx16 : s12.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by
    rw [g12, o11 .x12 (by decide), o10 .x12 (by decide), hx12_9, g11, g10,
        show signExtend12 (BitVec.ofNat 12 1) = BitVec.ofNat 64 1 by decide,
        show (BitVec.ofNat 6 13).toNat = 13 by decide, bv64_shl_nat, bv64_add_nat]
    apply congrArg (BitVec.ofNat 64); unfold OFF_FLAGS OFF_LEVEL_DESC; omega
  refine ⟨s12, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
    |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12,
    pc12, by rw [m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1],
    by rw [o12 .x30 (by decide), o11 .x30 (by decide), o10 .x30 (by decide), o9 .x30 (by decide), o8 .x30 (by decide), o7 .x30 (by decide), o6 .x30 (by decide), o5 .x30 (by decide), o4 .x30 (by decide), o3 .x30 (by decide), hx30],
    by rw [o12 .x31 (by decide), o11 .x31 (by decide), o10 .x31 (by decide), o9 .x31 (by decide), o8 .x31 (by decide), o7 .x31 (by decide), hx31],
    by rw [o12 .x12 (by decide), o11 .x12 (by decide), o10 .x12 (by decide), hx12_9],
    hx16, fun r h30 h31 h6 h12 h16 => by rw [o12 r h16, o11 r h6, o10 r h6, o9 r h12, o8 r h6, o7 r h6, o6 r h31, o5 r h31, o4 r h31, o3 r h31, o2 r h30, o1 r h30]⟩

/-- Chunk 3 (`26..61 → 62`, ≤ 19 steps, ≤ 21 cycles): branch on `isHeavy`, write header `+0..+24`,
and initialize `(metaPtr, srcPtr, rem, fifoBytes, oneSlotBytes, warmFactor)`. -/
private theorem rodataLoad_chunk3 {regions : MemoryRegions} {image : Image} {base k sb : Nat}
    {isHeavy : Bool} {s0 : State}
    (hslice : SliceAt image base rodataBuildLevelTableCode)
    (hbufOut : BufOk regions image (sb + OFF_LEVEL_DESC) LEVEL_TABLE_WORDS true)
    (hpc : s0.pc = pcAt (base + 26))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 (k - 40))
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 (if isHeavy then 1 else 0))
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 (Riscv.dataBase image))
    (hx5  : s0.getReg .x5  = BitVec.ofNat 64 (sb + REGION_C_OFF))
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 (sb + REGION_C_OFF + totalMetaBytes (lightAList k)))
    (hx16 : s0.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC)) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 19 21 ∧
      s1.pc = pcAt (base + 62) ∧
      MemOnlyIn s0 s1 (sb + OFF_LEVEL_DESC) (sb + OFF_LEVEL_DESC + 32) ∧
      rdW s1 (levelHeaderAddr sb + 0)  = BitVec.ofNat 64 (towerLevels isHeavy) ∧
      rdW s1 (levelHeaderAddr sb + 8)  = BitVec.ofNat 64 (towerFifoCap isHeavy) ∧
      rdW s1 (levelHeaderAddr sb + 16) = BitVec.ofNat 64 (towerSlotWords isHeavy) ∧
      rdW s1 (levelHeaderAddr sb + 24) = BitVec.ofNat 64 (towerTopShift isHeavy) ∧
      s1.getReg .x5  = BitVec.ofNat 64 (levelMetaPtr sb k isHeavy 1) ∧
      s1.getReg .x14 = BitVec.ofNat 64 (Riscv.dataBase image +
        (if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC) +
        8 * ((k - 40) * towerLevels isHeavy)) ∧
      s1.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) ∧
      s1.getReg .x17 = BitVec.ofNat 64 (towerLevels isHeavy) ∧
      s1.getReg .x28 = BitVec.ofNat 64 (towerFifoCap isHeavy * (8 * towerSlotWords isHeavy)) ∧
      s1.getReg .x29 = BitVec.ofNat 64 (8 * towerSlotWords isHeavy) ∧
      s1.getReg .x6  = BitVec.ofNat 64 (towerWarmupFactor isHeavy) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x14 → r ≠ .x17 → r ≠ .x28 → r ≠ .x29 →
        s1.getReg r = s0.getReg r) := by
  have hlt : sb + OFF_LEVEL_DESC + 8 * LEVEL_TABLE_WORDS ≤ 2 ^ 64 := hbufOut.2.1
  have hsd4 : ∀ {sa sb1 sc sd se sf sg sh si : State} {v0 v1 v2 v3 : BitVec 64},
      sb1.mem = sa.mem → sd.mem = sc.mem → sf.mem = se.mem → sh.mem = sg.mem →
      rdW sc (sb + OFF_LEVEL_DESC + 8 * 0) = v0 → (∀ a < 2 ^ 64, a ≠ sb + OFF_LEVEL_DESC + 8 * 0 → rdW sc a = rdW sb1 a) →
      rdW se (sb + OFF_LEVEL_DESC + 8 * 1) = v1 → (∀ a < 2 ^ 64, a ≠ sb + OFF_LEVEL_DESC + 8 * 1 → rdW se a = rdW sd a) →
      rdW sg (sb + OFF_LEVEL_DESC + 8 * 2) = v2 → (∀ a < 2 ^ 64, a ≠ sb + OFF_LEVEL_DESC + 8 * 2 → rdW sg a = rdW sf a) →
      rdW si (sb + OFF_LEVEL_DESC + 8 * 3) = v3 → (∀ a < 2 ^ 64, a ≠ sb + OFF_LEVEL_DESC + 8 * 3 → rdW si a = rdW sh a) →
      MemOnlyIn sa si (sb + OFF_LEVEL_DESC) (sb + OFF_LEVEL_DESC + 32) ∧
      rdW si (levelHeaderAddr sb + 0) = v0 ∧ rdW si (levelHeaderAddr sb + 8) = v1 ∧
      rdW si (levelHeaderAddr sb + 16) = v2 ∧ rdW si (levelHeaderAddr sb + 24) = v3 := by
    intro sa sb1 sc sd se sf sg sh si v0 v1 v2 v3 mb md mf mh wc nc we ne wg ng wi ni
    have hmo : MemOnlyIn sa si (sb + OFF_LEVEL_DESC) (sb + OFF_LEVEL_DESC + 32) :=
      (MemOnlyIn.of_mem_eq mb _ _).trans ((memOnlyIn_of_sd_step (by omega) (by omega) nc).trans
      ((MemOnlyIn.of_mem_eq md _ _).trans ((memOnlyIn_of_sd_step (by omega) (by omega) ne).trans
      ((MemOnlyIn.of_mem_eq mf _ _).trans ((memOnlyIn_of_sd_step (by omega) (by omega) ng).trans
      ((MemOnlyIn.of_mem_eq mh _ _).trans (memOnlyIn_of_sd_step (by omega) (by omega) ni)))))))
    have hlt4 : ∀ j < 4, levelHeaderAddr sb + 8 * j < 2 ^ 64 := fun j hj => by
      unfold LEVEL_TABLE_WORDS at hlt; unfold levelHeaderAddr; omega
    refine ⟨hmo, ?_, ?_, ?_, wi⟩
    · rw [ni _ (hlt4 0 (by decide)) (by unfold levelHeaderAddr; omega), show rdW sh _ = rdW sg _ by unfold rdW MachineState.getMem; rw [mh],
          ng _ (hlt4 0 (by decide)) (by unfold levelHeaderAddr; omega), show rdW sf _ = rdW se _ by unfold rdW MachineState.getMem; rw [mf],
          ne _ (hlt4 0 (by decide)) (by unfold levelHeaderAddr; omega), show rdW sd _ = rdW sc _ by unfold rdW MachineState.getMem; rw [md]]
      simpa only [Nat.mul_zero, Nat.add_zero] using wc
    · rw [ni _ (hlt4 1 (by decide)) (by unfold levelHeaderAddr; omega), show rdW sh _ = rdW sg _ by unfold rdW MachineState.getMem; rw [mh],
          ng _ (hlt4 1 (by decide)) (by unfold levelHeaderAddr; omega), show rdW sf _ = rdW se _ by unfold rdW MachineState.getMem; rw [mf]]
      simpa only [Nat.mul_one] using we
    · rw [ni _ (hlt4 2 (by decide)) (by unfold levelHeaderAddr; omega), show rdW sh _ = rdW sg _ by unfold rdW MachineState.getMem; rw [mh]]
      exact wg
  cases isHeavy with
  | false =>
    obtain ⟨s1, r1, pc1, m1, o1⟩ := step_bne_nt_ex (fetch_load 26 hslice hpc) hpc (by rw [hx11, getReg_x0]; rfl)
    obtain ⟨s2, r2, pc2, m2, g2, o2⟩ := step_li12_ex (fetch_load 27 hslice pc1) pc1 (by decide)
    have h16_2 : s2.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by rw [o2 .x16 (by decide), o1, hx16]
    obtain ⟨s3, r3, pc3, w3, n3, o3⟩ := step_sd_buf_ex (fetch_load 28 hslice pc2) pc2 hbufOut (i := 0) (by decide)
      (by rw [h16_2, bv64_add_sext12_zero, Nat.mul_zero, Nat.add_zero])
    obtain ⟨s4, r4, pc4, m4, g4, o4⟩ := step_li12_ex (fetch_load 29 hslice pc3) pc3 (by decide)
    have h16_4 : s4.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by rw [o4 .x16 (by decide), o3, h16_2]
    obtain ⟨s5, r5, pc5, w5, n5, o5⟩ := step_sd_buf_ex (fetch_load 30 hslice pc4) pc4 hbufOut (i := 1) (by decide)
      (by rw [h16_4, bv64_add_sext12_nat (by decide)])
    obtain ⟨s6, r6, pc6, m6, g6, o6⟩ := step_li12_ex (fetch_load 31 hslice pc5) pc5 (by decide)
    have h16_6 : s6.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by rw [o6 .x16 (by decide), o5, h16_4]
    obtain ⟨s7, r7, pc7, w7, n7, o7⟩ := step_sd_buf_ex (fetch_load 32 hslice pc6) pc6 hbufOut (i := 2) (by decide)
      (by rw [h16_6, bv64_add_sext12_nat (by decide)])
    obtain ⟨s8, r8, pc8, m8, g8, o8⟩ := step_li12_ex (fetch_load 33 hslice pc7) pc7 (by decide)
    have h16_8 : s8.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by rw [o8 .x16 (by decide), o7, h16_6]
    obtain ⟨s9, r9, pc9, w9, n9, o9⟩ := step_sd_buf_ex (fetch_load 34 hslice pc8) pc8 hbufOut (i := 3) (by decide)
      (by rw [h16_8, bv64_add_sext12_nat (by decide)])
    obtain ⟨s10, r10, pc10, m10, g10, o10⟩ := step_li12_ex (fetch_load 35 hslice pc9) pc9 (by decide)
    obtain ⟨s11, r11, pc11, m11, g11, o11⟩ := step_mul_ex (fetch_load 36 hslice pc10) pc10 (by decide)
    obtain ⟨s12, r12, pc12, m12, g12, o12⟩ := step_li12_ex (fetch_load 37 hslice pc11) pc11 (by decide)
    obtain ⟨s13, r13, pc13, m13, g13, o13⟩ := step_li12_ex (fetch_load 38 hslice pc12) pc12 (by decide)
    obtain ⟨s14, r14, pc14, m14, g14, o14⟩ := step_mul_ex (fetch_load 39 hslice pc13) pc13 (by decide)
    obtain ⟨s15, r15, pc15, m15, g15, o15⟩ := step_li12_ex (fetch_load 40 hslice pc14) pc14 (by decide)
    obtain ⟨s16, r16, pc16, m16, g16, o16⟩ := step_add_ex (fetch_load 41 hslice pc15) pc15 (by decide)
    obtain ⟨s17, r17, pc17, m17, g17, o17⟩ := step_add_ex (fetch_load 42 hslice pc16) pc16 (by decide)
    obtain ⟨s18, r18, pc18, m18, o18⟩ := step_j_ex (fetch_load 43 hslice pc17) pc17 (pcAt_jl base (by omega) (by decide) (by decide))
    have o09 : ∀ r, r ≠ .x17 → r ≠ .x7 → r ≠ .x6 → s9.getReg r = s0.getReg r := fun r h17 h7 h6 => by
      rw [o9, o8 r h6, o7, o6 r h6, o5, o4 r h7, o3, o2 r h17, o1]
    have o918 : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x14 → r ≠ .x28 → r ≠ .x29 → s18.getReg r = s9.getReg r :=
      fun r h6 h7 h14 h28 h29 => by rw [o18, o17 r h14, o16 r h14, o15 r h7, o14 r h14, o13 r h7, o12 r h6, o11 r h28, o10 r h29]
    have hm_tail : s18.mem = s9.mem := by rw [m18, m17, m16, m15, m14, m13, m12, m11, m10]
    have ⟨hmo9, hw0, hw8, hw16, hw24⟩ := hsd4 (sa := s0) (by rw [m2, m1]) m4 m6 m8 (w3.trans g2) n3 (w5.trans g4) n5 (w7.trans g6) n7 (w9.trans g8) n9
    have hrd : ∀ a, rdW s18 a = rdW s9 a := fun a => by unfold rdW MachineState.getMem; rw [hm_tail]
    have hrun : GuardedRuns regions image s0 s18 18 20 :=
      r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9
      |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13 |>.thenDo r14 |>.thenDo r15 |>.thenDo r16 |>.thenDo r17 |>.thenDo r18
    refine ⟨s18, (GuardedRunsLe.of_exact hrun).mono (by decide) (by decide), pc18, hmo9.trans (MemOnlyIn.of_mem_eq hm_tail _ _),
      (hrd _).trans hw0, (hrd _).trans hw8, (hrd _).trans hw16, (hrd _).trans hw24, ?_, ?_,
      (o918 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((o09 .x16 (by decide) (by decide) (by decide)).trans hx16),
      ?_, ?_, ?_, ?_, fun r h5 h6 h7 h14 h17 h28 h29 => (o918 r h6 h7 h14 h28 h29).trans (o09 r h17 h7 h6)⟩
    · rw [o918 .x5 (by decide) (by decide) (by decide) (by decide) (by decide), o09 .x5 (by decide) (by decide) (by decide), hx5]; rfl
    · rw [o18, g17, o16 .x13 (by decide), o15 .x13 (by decide), o14 .x13 (by decide), o13 .x13 (by decide),
          o12 .x13 (by decide), o11 .x13 (by decide), o10 .x13 (by decide), o09 .x13 (by decide) (by decide) (by decide), hx13,
          g16, o15 .x14 (by decide), g14, o13 .x10 (by decide), o12 .x10 (by decide), o11 .x10 (by decide),
          o10 .x10 (by decide), o09 .x10 (by decide) (by decide) (by decide), hx10, g13, g15,
          show signExtend12 (BitVec.ofNat 12 88) = BitVec.ofNat 64 88 by decide,
          show signExtend12 (BitVec.ofNat 12 1360) = BitVec.ofNat 64 1360 by decide, bv64_mul_nat, bv64_add_nat, bv64_add_nat]
      congr 1; simp only [towerLevels, Bool.false_eq_true, ↓reduceIte]; unfold RODATA_OFF_LIGHT_DESC; omega
    · rw [o918 .x17 (by decide) (by decide) (by decide) (by decide) (by decide), o9, o8 .x17 (by decide), o7, o6 .x17 (by decide), o5, o4 .x17 (by decide), o3, g2]; rfl
    · rw [o18, o17 .x28 (by decide), o16 .x28 (by decide), o15 .x28 (by decide), o14 .x28 (by decide), o13 .x28 (by decide), o12 .x28 (by decide), g11, o10 .x7 (by decide), o9, o8 .x7 (by decide), o7, o6 .x7 (by decide), o5, g4, g10]; rfl
    · rw [o18, o17 .x29 (by decide), o16 .x29 (by decide), o15 .x29 (by decide), o14 .x29 (by decide), o13 .x29 (by decide), o12 .x29 (by decide), o11 .x29 (by decide), g10]; rfl
    · rw [o18, o17 .x6 (by decide), o16 .x6 (by decide), o15 .x6 (by decide), o14 .x6 (by decide), o13 .x6 (by decide), g12]; rfl
  | true =>
    obtain ⟨s1, r1, pc1, m1, o1⟩ := step_bne_taken_ex (fetch_load 26 hslice hpc) hpc
      (by rw [hx11, getReg_x0]; decide) (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨s2, r2, pc2, m2, g2, o2⟩ := step_mv_ex (fetch_load 44 hslice pc1) pc1 (by decide)
    obtain ⟨s3, r3, pc3, m3, g3, o3⟩ := step_li12_ex (fetch_load 45 hslice pc2) pc2 (by decide)
    have h16_3 : s3.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by rw [o3 .x16 (by decide), o2 .x16 (by decide), o1, hx16]
    obtain ⟨s4, r4, pc4, w4, n4, o4⟩ := step_sd_buf_ex (fetch_load 46 hslice pc3) pc3 hbufOut (i := 0) (by decide)
      (by rw [h16_3, bv64_add_sext12_zero, Nat.mul_zero, Nat.add_zero])
    obtain ⟨s5, r5, pc5, m5, g5, o5⟩ := step_li12_ex (fetch_load 47 hslice pc4) pc4 (by decide)
    have h16_5 : s5.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by rw [o5 .x16 (by decide), o4, h16_3]
    obtain ⟨s6, r6, pc6, w6, n6, o6⟩ := step_sd_buf_ex (fetch_load 48 hslice pc5) pc5 hbufOut (i := 1) (by decide)
      (by rw [h16_5, bv64_add_sext12_nat (by decide)])
    obtain ⟨s7, r7, pc7, m7, g7, o7⟩ := step_li12_ex (fetch_load 49 hslice pc6) pc6 (by decide)
    have h16_7 : s7.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by rw [o7 .x16 (by decide), o6, h16_5]
    obtain ⟨s8, r8, pc8, w8, n8, o8⟩ := step_sd_buf_ex (fetch_load 50 hslice pc7) pc7 hbufOut (i := 2) (by decide)
      (by rw [h16_7, bv64_add_sext12_nat (by decide)])
    obtain ⟨s9, r9, pc9, m9, g9, o9⟩ := step_li12_ex (fetch_load 51 hslice pc8) pc8 (by decide)
    have h16_9 : s9.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by rw [o9 .x16 (by decide), o8, h16_7]
    obtain ⟨s10, r10, pc10, w10, n10, o10⟩ := step_sd_buf_ex (fetch_load 52 hslice pc9) pc9 hbufOut (i := 3) (by decide)
      (by rw [h16_9, bv64_add_sext12_nat (by decide)])
    obtain ⟨s11, r11, pc11, m11, g11, o11⟩ := step_li12_ex (fetch_load 53 hslice pc10) pc10 (by decide)
    obtain ⟨s12, r12, pc12, m12, g12, o12⟩ := step_mul_ex (fetch_load 54 hslice pc11) pc11 (by decide)
    obtain ⟨s13, r13, pc13, m13, g13, o13⟩ := step_li12_ex (fetch_load 55 hslice pc12) pc12 (by decide)
    obtain ⟨s14, r14, pc14, m14, g14, o14⟩ := step_li12_ex (fetch_load 56 hslice pc13) pc13 (by decide)
    obtain ⟨s15, r15, pc15, m15, g15, o15⟩ := step_mul_ex (fetch_load 57 hslice pc14) pc14 (by decide)
    obtain ⟨s16, r16, pc16, m16, g16, o16⟩ := step_li12_ex (fetch_load 58 hslice pc15) pc15 (by decide)
    obtain ⟨s17, r17, pc17, m17, g17, o17⟩ := step_slli_ex (fetch_load 59 hslice pc16) pc16 (by decide)
    obtain ⟨s18, r18, pc18, m18, g18, o18⟩ := step_add_ex (fetch_load 60 hslice pc17) pc17 (by decide)
    obtain ⟨s19, r19, pc19, m19, g19, o19⟩ := step_add_ex (fetch_load 61 hslice pc18) pc18 (by decide)
    have o010 : ∀ r, r ≠ .x5 → r ≠ .x17 → r ≠ .x7 → r ≠ .x6 → s10.getReg r = s0.getReg r := fun r h5 h17 h7 h6 => by
      rw [o10, o9 r h6, o8, o7 r h6, o6, o5 r h7, o4, o3 r h17, o2 r h5, o1]
    have o1019 : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x14 → r ≠ .x28 → r ≠ .x29 → s19.getReg r = s10.getReg r :=
      fun r h6 h7 h14 h28 h29 => by rw [o19 r h14, o18 r h14, o17 r h7, o16 r h7, o15 r h14, o14 r h7, o13 r h6, o12 r h28, o11 r h29]
    have hm_tail : s19.mem = s10.mem := by rw [m19, m18, m17, m16, m15, m14, m13, m12, m11]
    have ⟨hmo10, hw0, hw8, hw16, hw24⟩ := hsd4 (sa := s0) (by rw [m3, m2, m1]) m5 m7 m9 (w4.trans g3) n4 (w6.trans g5) n6 (w8.trans g7) n8 (w10.trans g9) n10
    have hrd : ∀ a, rdW s19 a = rdW s10 a := fun a => by unfold rdW MachineState.getMem; rw [hm_tail]
    have hrun : GuardedRuns regions image s0 s19 19 21 :=
      r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10
      |>.thenDo r11 |>.thenDo r12 |>.thenDo r13 |>.thenDo r14 |>.thenDo r15 |>.thenDo r16 |>.thenDo r17 |>.thenDo r18 |>.thenDo r19
    refine ⟨s19, (GuardedRunsLe.of_exact hrun).mono (by decide) (by decide), pc19,
      hmo10.trans (MemOnlyIn.of_mem_eq hm_tail _ _),
      (hrd _).trans hw0, (hrd _).trans hw8, (hrd _).trans hw16, (hrd _).trans hw24, ?_, ?_,
      (o1019 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((o010 .x16 (by decide) (by decide) (by decide) (by decide)).trans hx16),
      ?_, ?_, ?_, ?_, fun r h5 h6 h7 h14 h17 h28 h29 => (o1019 r h6 h7 h14 h28 h29).trans (o010 r h5 h17 h7 h6)⟩
    · rw [o1019 .x5 (by decide) (by decide) (by decide) (by decide) (by decide), o10, o9 .x5 (by decide), o8, o7 .x5 (by decide), o6, o5 .x5 (by decide), o4, o3 .x5 (by decide), g2, o1, hx14]; rfl
    · rw [g19, o18 .x13 (by decide), o17 .x13 (by decide), o16 .x13 (by decide), o15 .x13 (by decide), o14 .x13 (by decide),
          o13 .x13 (by decide), o12 .x13 (by decide), o11 .x13 (by decide), o010 .x13 (by decide) (by decide) (by decide) (by decide), hx13,
          g18, o17 .x14 (by decide), o16 .x14 (by decide), g15, o14 .x10 (by decide), o13 .x10 (by decide),
          o12 .x10 (by decide), o11 .x10 (by decide), o010 .x10 (by decide) (by decide) (by decide) (by decide), hx10, g14, g17, g16,
          show signExtend12 (BitVec.ofNat 12 104) = BitVec.ofNat 64 104 by decide,
          show signExtend12 (BitVec.ofNat 12 912) = BitVec.ofNat 64 912 by decide,
          show (BitVec.ofNat 6 2).toNat = 2 by decide, bv64_mul_nat, bv64_shl_nat, bv64_add_nat, bv64_add_nat]
      congr 1; simp only [towerLevels, ↓reduceIte]; unfold RODATA_OFF_HEAVY_DESC; omega
    · rw [o1019 .x17 (by decide) (by decide) (by decide) (by decide) (by decide), o10, o9 .x17 (by decide), o8, o7 .x17 (by decide), o6, o5 .x17 (by decide), o4, g3]; rfl
    · rw [o19 .x28 (by decide), o18 .x28 (by decide), o17 .x28 (by decide), o16 .x28 (by decide), o15 .x28 (by decide), o14 .x28 (by decide), o13 .x28 (by decide), g12, o11 .x7 (by decide), o10, o9 .x7 (by decide), o8, o7 .x7 (by decide), o6, g5, g11]; rfl
    · rw [o19 .x29 (by decide), o18 .x29 (by decide), o17 .x29 (by decide), o16 .x29 (by decide), o15 .x29 (by decide), o14 .x29 (by decide), o13 .x29 (by decide), o12 .x29 (by decide), g11]; rfl
    · rw [o19 .x6 (by decide), o18 .x6 (by decide), o17 .x6 (by decide), o16 .x6 (by decide), o15 .x6 (by decide), o14 .x6 (by decide), g13]; rfl

/-- Chunk 4 (`62..71`, 10 steps, 10 cycles): write `warmupDraws_2` & `warmupDraws_3` at `header[+32,+40]`,
save `L_f` in `x10`, and advance `x16` to Slot 1 (`levelSlotAddr sb 1`). -/
private theorem rodataLoad_chunk4 {regions : MemoryRegions} {image : Image} {base k sb : Nat}
    {isHeavy : Bool} {s0 : State}
    (hslice : SliceAt image base rodataBuildLevelTableCode)
    (hro : RodataLoaded image s0)
    (hroBuf : BufOk regions image (Riscv.dataBase image) RODATA_TOTAL_WORDS false)
    (hbufOut : BufOk regions image (sb + OFF_LEVEL_DESC) LEVEL_TABLE_WORDS true)
    (hsb_hi : sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES ≤ Riscv.dataBase image)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65)
    (hpc : s0.pc = pcAt (base + 62))
    (hx6  : s0.getReg .x6  = BitVec.ofNat 64 (towerWarmupFactor isHeavy))
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 (Riscv.dataBase image +
      (if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC) +
      8 * ((k - 40) * towerLevels isHeavy)))
    (hx16 : s0.getReg .x16 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC))
    (hx17 : s0.getReg .x17 = BitVec.ofNat 64 (towerLevels isHeavy)) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 10 10 ∧
      s1.pc = pcAt (base + 72) ∧
      MemOnlyIn s0 s1 (sb + OFF_LEVEL_DESC + 32) (sb + OFF_LEVEL_DESC + 48) ∧
      rdW s1 (levelHeaderAddr sb + 32) = BitVec.ofNat 64 (towerWarmupDraws k isHeavy 2) ∧
      rdW s1 (levelHeaderAddr sb + 40) = BitVec.ofNat 64 (towerWarmupDraws k isHeavy 3) ∧
      s1.getReg .x10 = BitVec.ofNat 64 (towerLevels isHeavy) ∧
      s1.getReg .x16 = BitVec.ofNat 64 (levelSlotAddr sb 1) ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x16 → s1.getReg r = s0.getReg r) := by
  have hlt : sb + OFF_LEVEL_DESC + 8 * LEVEL_TABLE_WORDS ≤ 2 ^ 64 := hbufOut.2.1
  have hd2 := rodata_towerDesc_read hro hk40 hk65 (isHeavy := isHeavy) (m := 2) (by decide) (by cases isHeavy <;> decide)
  have ha2_lt := (towerLevelDesc_valid hk40 hk65 (isHeavy := isHeavy) (m := 2) (by decide) (by cases isHeavy <;> decide)).2.1
  have ha3_lt := (towerLevelDesc_valid hk40 hk65 (isHeavy := isHeavy) (m := 3) (by decide) (by cases isHeavy <;> decide)).2.1
  set wOff := if isHeavy then RODATA_WORD_HEAVY_DESC else RODATA_WORD_LIGHT_DESC
  have hwa : ∀ j : Nat, j < 4 → wOff + (k - 40) * towerLevels isHeavy + j < RODATA_TOTAL_WORDS ∧
      Riscv.dataBase image + (if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC) +
        8 * ((k - 40) * towerLevels isHeavy) + 8 * j =
      Riscv.dataBase image + 8 * (wOff + (k - 40) * towerLevels isHeavy + j) := by
    intro j hj
    cases isHeavy with
    | false =>
      simp only [wOff, towerLevels, Bool.false_eq_true, ↓reduceIte]
      unfold RODATA_OFF_LIGHT_DESC RODATA_WORD_LIGHT_DESC RODATA_TOTAL_WORDS; omega
    | true =>
      simp only [wOff, towerLevels, ↓reduceIte]
      unfold RODATA_OFF_HEAVY_DESC RODATA_WORD_HEAVY_DESC RODATA_TOTAL_WORDS; omega
  have ha2_eq : s0.getReg .x14 + signExtend12 (BitVec.ofNat 12 8) =
      BitVec.ofNat 64 (Riscv.dataBase image + 8 * (wOff + (k - 40) * towerLevels isHeavy + 1)) := by
    rw [hx14, bv64_add_sext12_nat (by decide)]; congr 1; exact (hwa 1 (by decide)).2
  have ha3_eq : s0.getReg .x14 + signExtend12 (BitVec.ofNat 12 16) =
      BitVec.ofNat 64 (Riscv.dataBase image + 8 * (wOff + (k - 40) * towerLevels isHeavy + 2)) := by
    rw [hx14, bv64_add_sext12_nat (by decide)]; congr 1; exact (hwa 2 (by decide)).2
  obtain ⟨s1, r1, pc1, m1, g1, o1⟩ := step_ld_buf_ex (fetch_load 62 hslice hpc) hpc hroBuf
    (i := wOff + (k - 40) * towerLevels isHeavy + 1) (hwa 1 (by decide)).1 ha2_eq (by decide)
  obtain ⟨s2, r2, pc2, m2, g2, o2⟩ := step_andi_ex (regions := regions) (fetch_load 63 hslice pc1) pc1 (by decide)
  obtain ⟨s3, r3, pc3, m3, g3, o3⟩ := step_sll_ex (regions := regions) (fetch_load 64 hslice pc2) pc2 (by decide)
  have o03 : ∀ r, r ≠ .x7 → s3.getReg r = s0.getReg r := fun r h7 => by rw [o3 r h7, o2 r h7, o1 r h7]
  obtain ⟨s4, r4, pc4, w4, n4, o4⟩ := step_sd_buf_ex (fetch_load 65 hslice pc3) pc3 hbufOut (i := 4) (by decide)
    (by rw [o03 .x16 (by decide), hx16, bv64_add_sext12_nat (by decide)])
  have o04 : ∀ r, r ≠ .x7 → s4.getReg r = s0.getReg r := fun r h7 => (o4 r).trans (o03 r h7)
  have hmo4 : MemOnlyIn s0 s4 (sb + OFF_LEVEL_DESC + 32) (sb + OFF_LEVEL_DESC + 48) :=
    (MemOnlyIn.of_mem_eq (by rw [m3, m2, m1]) _ _).trans (memOnlyIn_of_sd_step (by omega) (by omega) n4)
  have hd3_s4 := rodata_towerDesc_read (rodataLoaded_of_memOnlyIn hro hmo4 (by unfold LEVEL_TABLE_BYTES at hsb_hi; omega))
    hk40 hk65 (isHeavy := isHeavy) (m := 3) (by decide) (by cases isHeavy <;> decide)
  obtain ⟨s5, r5, pc5, m5, g5, o5⟩ := step_ld_buf_ex (fetch_load 66 hslice pc4) pc4 hroBuf
    (i := wOff + (k - 40) * towerLevels isHeavy + 2) (hwa 2 (by decide)).1
    (by rw [o04 .x14 (by decide)]; exact ha3_eq) (by decide)
  obtain ⟨s6, r6, pc6, m6, g6, o6⟩ := step_andi_ex (regions := regions) (fetch_load 67 hslice pc5) pc5 (by decide)
  obtain ⟨s7, r7, pc7, m7, g7, o7⟩ := step_sll_ex (regions := regions) (fetch_load 68 hslice pc6) pc6 (by decide)
  have o07 : ∀ r, r ≠ .x7 → s7.getReg r = s0.getReg r := fun r h7 => by rw [o7 r h7, o6 r h7, o5 r h7, o04 r h7]
  obtain ⟨s8, r8, pc8, w8, n8, o8⟩ := step_sd_buf_ex (fetch_load 69 hslice pc7) pc7 hbufOut (i := 5) (by decide)
    (by rw [o07 .x16 (by decide), hx16, bv64_add_sext12_nat (by decide)])
  obtain ⟨s9, r9, pc9, m9, g9, o9⟩ := step_mv_ex (regions := regions) (fetch_load 70 hslice pc8) pc8 (by decide)
  obtain ⟨s10, r10, pc10, m10, g10, o10⟩ := step_addi_nat_ex (regions := regions) (fetch_load 71 hslice pc9) pc9 (by decide)
    (by rw [o9 .x16 (by decide), o8, o07 .x16 (by decide), hx16]) (by decide)
  have hbyte0 : ∀ w : BitVec 64, (w &&& BitVec.ofNat 64 0xFF) = unpackByte w 0 := fun w => by
    unfold unpackByte; rw [Nat.mul_zero, BitVec.ushiftRight_zero]
  have hg2 : s2.getReg .x7 = BitVec.ofNat 64 (towerLevelDesc k isHeavy 2).a := by
    rw [g2, bv64_and_sext255, g1, hbyte0]
    have heq : Riscv.dataBase image + 8 * (wOff + (k - 40) * towerLevels isHeavy + 1) =
        Riscv.dataBase image + (if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC) +
        8 * ((k - 40) * towerLevels isHeavy + (2 - 1)) := by rw [← (hwa 1 (by decide)).2]; omega
    rw [heq]; exact hd2.2.1
  have hg3 : s3.getReg .x7 = BitVec.ofNat 64 (towerWarmupDraws k isHeavy 2) := by
    rw [g3, o2 .x6 (by decide), o1 .x6 (by decide), hx6, hg2, bv64_toNat_eq (by omega),
        Nat.mod_eq_of_lt (by omega : (towerLevelDesc k isHeavy 2).a < 64), bv64_shl_nat]; rfl
  have hmo : MemOnlyIn s0 s10 (sb + OFF_LEVEL_DESC + 32) (sb + OFF_LEVEL_DESC + 48) :=
    hmo4.trans ((MemOnlyIn.of_mem_eq (by rw [m7, m6, m5]) _ _).trans
      ((memOnlyIn_of_sd_step (by omega) (by omega) n8).trans (MemOnlyIn.of_mem_eq (by rw [m10, m9]) _ _)))
  refine ⟨s10, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
    |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10, pc10, hmo, ?_, ?_,
    by rw [o10 .x10 (by decide), g9, o8, o07 .x17 (by decide), hx17],
    by rw [g10]; apply congrArg (BitVec.ofNat 64); unfold levelSlotAddr LEVEL_DESC_STRIDE; omega,
    fun r h7 h10 h16 => by rw [o10 r h16, o9 r h10, o8, o07 r h7]⟩
  · have hrd10 : rdW s10 (levelHeaderAddr sb + 32) = rdW s8 (levelHeaderAddr sb + 32) := by
      unfold rdW MachineState.getMem; rw [m10, m9]
    have hrd7 : rdW s7 (levelHeaderAddr sb + 32) = rdW s4 (levelHeaderAddr sb + 32) := by
      unfold rdW MachineState.getMem; rw [m7, m6, m5]
    rw [hrd10, n8 _ (by unfold LEVEL_TABLE_WORDS at hlt; unfold levelHeaderAddr; omega) (by unfold levelHeaderAddr; omega), hrd7]
    exact w4.trans hg3
  · have hrd10 : rdW s10 (levelHeaderAddr sb + 40) = rdW s8 (levelHeaderAddr sb + 40) := by
      unfold rdW MachineState.getMem; rw [m10, m9]
    rw [hrd10, w8, getReg_x0]; rfl

/-- Chunk 5 (`72..93`, 22 steps, 22 cycles): loop guard not-taken + unpack & store all 8 words of
Slot `m = idx + 1` at `levelSlotAddr sb m`, touching ONLY `[levelSlotAddr sb m, levelSlotAddr sb m + 64)`. -/
private theorem rodataLoad_chunk5 {regions : MemoryRegions} {image : Image} {base k sb idx : Nat}
    {isHeavy : Bool} {s0 : State}
    (hslice : SliceAt image base rodataBuildLevelTableCode)
    (hro : RodataLoaded image s0)
    (hroBuf : BufOk regions image (Riscv.dataBase image) RODATA_TOTAL_WORDS false)
    (hbufOut : BufOk regions image (sb + OFF_LEVEL_DESC) LEVEL_TABLE_WORDS true)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hidx : idx < towerLevels isHeavy)
    (hpc : s0.pc = pcAt (base + 72))
    (hx5  : s0.getReg .x5  = BitVec.ofNat 64 (levelMetaPtr sb k isHeavy (idx + 1)))
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 (sb + OFF_FLAGS))
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 (Riscv.dataBase image +
      (if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC) +
      8 * ((k - 40) * towerLevels isHeavy + idx)))
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 (levelDataPtr sb k isHeavy (idx + 1)))
    (hx16 : s0.getReg .x16 = BitVec.ofNat 64 (levelSlotAddr sb (idx + 1)))
    (hx17 : s0.getReg .x17 = BitVec.ofNat 64 (towerLevels isHeavy - idx))
    (hx31 : s0.getReg .x31 = BitVec.ofNat 64 (sb + babaiStateOff (idx + 1))) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 22 22 ∧
      s1.pc = pcAt (base + 94) ∧
      MemOnlyIn s0 s1 (levelSlotAddr sb (idx + 1)) (levelSlotAddr sb (idx + 1) + 64) ∧
      LevelSlotValid s1 sb k isHeavy (idx + 1) ∧
      s1.getReg .x6 = packLevelDesc (towerLevelDesc k isHeavy (idx + 1)) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → s1.getReg r = s0.getReg r) := by
  set m := idx + 1
  have hlt : sb + OFF_LEVEL_DESC + 8 * LEVEL_TABLE_WORDS ≤ 2 ^ 64 := hbufOut.2.1
  have hm1 : 1 ≤ m := by omega
  have hmHi : m ≤ towerLevels isHeavy := by omega
  have hm13 : m ≤ 13 := by
    cases isHeavy <;> simp only [towerLevels, Bool.false_eq_true, ↓reduceIte] at hmHi <;> omega
  have hd := rodata_towerDesc_read hro hk40 hk65 hm1 hmHi
  set wOff := if isHeavy then RODATA_WORD_HEAVY_DESC else RODATA_WORD_LIGHT_DESC
  have hw_lt : wOff + (k - 40) * towerLevels isHeavy + idx < RODATA_TOTAL_WORDS := by
    cases isHeavy with
    | false =>
      simp only [wOff, towerLevels, Bool.false_eq_true, ↓reduceIte] at hmHi ⊢
      unfold RODATA_WORD_LIGHT_DESC RODATA_TOTAL_WORDS; omega
    | true =>
      simp only [wOff, towerLevels, ↓reduceIte] at hmHi ⊢
      unfold RODATA_WORD_HEAVY_DESC RODATA_TOTAL_WORDS; omega
  have hrem_ne : s0.getReg .x17 ≠ s0.getReg .x0 := by
    rw [hx17, getReg_x0]
    intro h
    have ht := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by cases isHeavy <;> simp only [towerLevels, Bool.false_eq_true, ↓reduceIte] <;> omega),
        BitVec.toNat_zero] at ht
    omega
  have ha_ld : s0.getReg .x14 + signExtend12 (BitVec.ofNat 12 0) =
      BitVec.ofNat 64 (Riscv.dataBase image + 8 * (wOff + (k - 40) * towerLevels isHeavy + idx)) := by
    rw [hx14, bv64_add_sext12_zero]
    congr 1
    cases isHeavy with
    | false =>
      simp only [wOff, towerLevels, Bool.false_eq_true, ↓reduceIte]
      unfold RODATA_OFF_LIGHT_DESC RODATA_WORD_LIGHT_DESC; omega
    | true =>
      simp only [wOff, towerLevels, ↓reduceIte]
      unfold RODATA_OFF_HEAVY_DESC RODATA_WORD_HEAVY_DESC; omega
  have hslot_addr : ∀ j : Nat, j < 8 →
      BitVec.ofNat 64 (levelSlotAddr sb m) + signExtend12 (BitVec.ofNat 12 (8 * j)) =
        BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 8 * (8 * m + j)) := by
    intro j hj
    rw [bv64_add_sext12_nat (by omega)]
    congr 1; unfold levelSlotAddr LEVEL_DESC_STRIDE; omega
  obtain ⟨s1, r1, pc1, m1, o1⟩ := step_beq_nt_ex (fetch_load 72 hslice hpc) hpc hrem_ne
  obtain ⟨s2, r2, pc2, m2, g2, o2⟩ := step_ld_buf_ex (fetch_load 73 hslice pc1) pc1 hroBuf hw_lt
    (by rw [o1]; exact ha_ld) (by decide)
  have hx16_2 : s2.getReg .x16 = BitVec.ofNat 64 (levelSlotAddr sb m) := by rw [o2 .x16 (by decide), o1, hx16]
  obtain ⟨s3, r3, pc3, w3, n3, o3⟩ := step_sd_buf_ex (fetch_load 74 hslice pc2) pc2 hbufOut
    (i := 8 * m + 0) (by unfold LEVEL_TABLE_WORDS; omega) (by rw [hx16_2]; exact hslot_addr 0 (by decide))
  obtain ⟨s4, r4, pc4, w4, n4, o4⟩ := step_sd_buf_ex (fetch_load 75 hslice pc3) pc3 hbufOut
    (i := 8 * m + 1) (by unfold LEVEL_TABLE_WORDS; omega) (by rw [o3, hx16_2]; exact hslot_addr 1 (by decide))
  obtain ⟨s5, r5, pc5, w5, n5, o5⟩ := step_sd_buf_ex (fetch_load 76 hslice pc4) pc4 hbufOut
    (i := 8 * m + 3) (by unfold LEVEL_TABLE_WORDS; omega) (by rw [o4, o3, hx16_2]; exact hslot_addr 3 (by decide))
  have hx16_5 : s5.getReg .x16 = BitVec.ofNat 64 (levelSlotAddr sb m) := by rw [o5, o4, o3, hx16_2]
  obtain ⟨s6, r6, pc6, m6, g6, o6⟩ := step_srli_ex (fetch_load 77 hslice pc5) pc5 (by decide)
  obtain ⟨s7, r7, pc7, m7, g7, o7⟩ := step_andi_ex (fetch_load 78 hslice pc6) pc6 (by decide)
  obtain ⟨s8, r8, pc8, m8, g8, o8⟩ := step_slli_ex (fetch_load 79 hslice pc7) pc7 (by decide)
  obtain ⟨s9, r9, pc9, m9, g9, o9⟩ := step_add_ex (fetch_load 80 hslice pc8) pc8 (by decide)
  have o59 : ∀ r, r ≠ .x7 → s9.getReg r = s5.getReg r := fun r h7 => by rw [o9 r h7, o8 r h7, o7 r h7, o6 r h7]
  obtain ⟨s10, r10, pc10, w10, n10, o10⟩ := step_sd_buf_ex (fetch_load 81 hslice pc9) pc9 hbufOut
    (i := 8 * m + 2) (by unfold LEVEL_TABLE_WORDS; omega) (by rw [o59 .x16 (by decide), hx16_5]; exact hslot_addr 2 (by decide))
  have o510 : ∀ r, r ≠ .x7 → s10.getReg r = s5.getReg r := fun r h7 => (o10 r).trans (o59 r h7)
  obtain ⟨s11, r11, pc11, m11, g11, o11⟩ := step_srli_ex (fetch_load 82 hslice pc10) pc10 (by decide)
  obtain ⟨s12, r12, pc12, m12, g12, o12⟩ := step_andi_ex (fetch_load 83 hslice pc11) pc11 (by decide)
  obtain ⟨s13, r13, pc13, w13, n13, o13⟩ := step_sd_buf_ex (fetch_load 84 hslice pc12) pc12 hbufOut
    (i := 8 * m + 4) (by unfold LEVEL_TABLE_WORDS; omega)
    (by rw [o12 .x16 (by decide), o11 .x16 (by decide), o510 .x16 (by decide), hx16_5]; exact hslot_addr 4 (by decide))
  have o1013 : ∀ r, r ≠ .x7 → s13.getReg r = s10.getReg r := fun r h7 => by rw [o13, o12 r h7, o11 r h7]
  obtain ⟨s14, r14, pc14, m14, g14, o14⟩ := step_srli_ex (fetch_load 85 hslice pc13) pc13 (by decide)
  obtain ⟨s15, r15, pc15, m15, g15, o15⟩ := step_andi_ex (fetch_load 86 hslice pc14) pc14 (by decide)
  obtain ⟨s16, r16, pc16, w16, n16, o16⟩ := step_sd_buf_ex (fetch_load 87 hslice pc15) pc15 hbufOut
    (i := 8 * m + 5) (by unfold LEVEL_TABLE_WORDS; omega)
    (by rw [o15 .x16 (by decide), o14 .x16 (by decide), o1013 .x16 (by decide), o510 .x16 (by decide), hx16_5]; exact hslot_addr 5 (by decide))
  have o1316 : ∀ r, r ≠ .x7 → s16.getReg r = s13.getReg r := fun r h7 => by rw [o16, o15 r h7, o14 r h7]
  obtain ⟨s17, r17, pc17, m17, g17, o17⟩ := step_srli_ex (fetch_load 88 hslice pc16) pc16 (by decide)
  obtain ⟨s18, r18, pc18, m18, g18, o18⟩ := step_andi_ex (fetch_load 89 hslice pc17) pc17 (by decide)
  obtain ⟨s19, r19, pc19, w19, n19, o19⟩ := step_sd_buf_ex (fetch_load 90 hslice pc18) pc18 hbufOut
    (i := 8 * m + 6) (by unfold LEVEL_TABLE_WORDS; omega)
    (by rw [o18 .x16 (by decide), o17 .x16 (by decide), o1316 .x16 (by decide), o1013 .x16 (by decide), o510 .x16 (by decide), hx16_5]; exact hslot_addr 6 (by decide))
  have o1619 : ∀ r, r ≠ .x7 → s19.getReg r = s16.getReg r := fun r h7 => by rw [o19, o18 r h7, o17 r h7]
  obtain ⟨s20, r20, pc20, m20, g20, o20⟩ := step_srli_ex (fetch_load 91 hslice pc19) pc19 (by decide)
  obtain ⟨s21, r21, pc21, m21, g21, o21⟩ := step_andi_ex (fetch_load 92 hslice pc20) pc20 (by decide)
  obtain ⟨s22, r22, pc22, w22, n22, o22⟩ := step_sd_buf_ex (fetch_load 93 hslice pc21) pc21 hbufOut
    (i := 8 * m + 7) (by unfold LEVEL_TABLE_WORDS; omega)
    (by rw [o21 .x16 (by decide), o20 .x16 (by decide), o1619 .x16 (by decide), o1316 .x16 (by decide), o1013 .x16 (by decide), o510 .x16 (by decide), hx16_5]; exact hslot_addr 7 (by decide))
  have o1922 : ∀ r, r ≠ .x7 → s22.getReg r = s19.getReg r := fun r h7 => by rw [o22, o21 r h7, o20 r h7]
  have hrun := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
    |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13
    |>.thenDo r14 |>.thenDo r15 |>.thenDo r16 |>.thenDo r17 |>.thenDo r18 |>.thenDo r19
    |>.thenDo r20 |>.thenDo r21 |>.thenDo r22
  have hw0_eq : rdW s1 (Riscv.dataBase image + 8 * (wOff + (k - 40) * towerLevels isHeavy + idx)) =
      rdW s0 (Riscv.dataBase image + (if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC) +
        8 * ((k - 40) * towerLevels isHeavy + (m - 1))) := by
    unfold rdW MachineState.getMem; rw [m1]; congr 2
    cases isHeavy with
    | false =>
      simp only [wOff, towerLevels, Bool.false_eq_true, ↓reduceIte]
      unfold RODATA_OFF_LIGHT_DESC RODATA_WORD_LIGHT_DESC; omega
    | true =>
      simp only [wOff, towerLevels, ↓reduceIte]
      unfold RODATA_OFF_HEAVY_DESC RODATA_WORD_HEAVY_DESC; omega
  have hx6_5 : s5.getReg .x6 = packLevelDesc (towerLevelDesc k isHeavy m) := by
    rw [o5, o4, o3, g2, hw0_eq]; exact hd.1
  have hx6_10 : s10.getReg .x6 = packLevelDesc (towerLevelDesc k isHeavy m) := (o510 .x6 (by decide)).trans hx6_5
  have hx6_13 : s13.getReg .x6 = packLevelDesc (towerLevelDesc k isHeavy m) := (o1013 .x6 (by decide)).trans hx6_10
  have hx6_16 : s16.getReg .x6 = packLevelDesc (towerLevelDesc k isHeavy m) := (o1316 .x6 (by decide)).trans hx6_13
  have hx6_19 : s19.getReg .x6 = packLevelDesc (towerLevelDesc k isHeavy m) := (o1619 .x6 (by decide)).trans hx6_16
  have hx6_22 : s22.getReg .x6 = packLevelDesc (towerLevelDesc k isHeavy m) := (o1922 .x6 (by decide)).trans hx6_19
  have hreg_pre : ∀ r, r ≠ .x6 → r ≠ .x7 → s22.getReg r = s0.getReg r := fun r h6 h7 => by
    rw [o1922 r h7, o1619 r h7, o1316 r h7, o1013 r h7, o510 r h7, o5, o4, o3, o2 r h6, o1]
  have ha_eq : ∀ j : Nat, sb + OFF_LEVEL_DESC + 8 * (8 * m + j) = levelSlotAddr sb m + 8 * j := by
    intro j; unfold levelSlotAddr LEVEL_DESC_STRIDE; omega
  have hslot_lt : ∀ j < 8, levelSlotAddr sb m + 8 * j < 2 ^ 64 := by
    intro j hj; unfold LEVEL_TABLE_WORDS at hlt; unfold levelSlotAddr LEVEL_DESC_STRIDE; omega
  have hmo : MemOnlyIn s0 s22 (levelSlotAddr sb m) (levelSlotAddr sb m + 64) := by
    have hs : ∀ j < 8, levelSlotAddr sb m ≤ sb + OFF_LEVEL_DESC + 8 * (8 * m + j) ∧
        sb + OFF_LEVEL_DESC + 8 * (8 * m + j) < levelSlotAddr sb m + 64 := by
      intro j hj; rw [ha_eq j]; omega
    exact (MemOnlyIn.of_mem_eq (by rw [m2, m1]) _ _).trans ((memOnlyIn_of_sd_step (hs 0 (by decide)).1 (hs 0 (by decide)).2 n3).trans
      ((memOnlyIn_of_sd_step (hs 1 (by decide)).1 (hs 1 (by decide)).2 n4).trans ((memOnlyIn_of_sd_step (hs 3 (by decide)).1 (hs 3 (by decide)).2 n5).trans
      ((MemOnlyIn.of_mem_eq (by rw [m9, m8, m7, m6]) _ _).trans ((memOnlyIn_of_sd_step (hs 2 (by decide)).1 (hs 2 (by decide)).2 n10).trans
      ((MemOnlyIn.of_mem_eq (by rw [m12, m11]) _ _).trans ((memOnlyIn_of_sd_step (hs 4 (by decide)).1 (hs 4 (by decide)).2 n13).trans
      ((MemOnlyIn.of_mem_eq (by rw [m15, m14]) _ _).trans ((memOnlyIn_of_sd_step (hs 5 (by decide)).1 (hs 5 (by decide)).2 n16).trans
      ((MemOnlyIn.of_mem_eq (by rw [m18, m17]) _ _).trans ((memOnlyIn_of_sd_step (hs 6 (by decide)).1 (hs 6 (by decide)).2 n19).trans
      ((MemOnlyIn.of_mem_eq (by rw [m21, m20]) _ _).trans (memOnlyIn_of_sd_step (hs 7 (by decide)).1 (hs 7 (by decide)).2 n22)))))))))))))
  have hpres : ∀ (a : Nat) (ha : a < 2 ^ 64),
      (a ≠ levelSlotAddr sb m + 56 → rdW s22 a = rdW s19 a) ∧
      (a ≠ levelSlotAddr sb m + 48 → rdW s19 a = rdW s16 a) ∧
      (a ≠ levelSlotAddr sb m + 40 → rdW s16 a = rdW s13 a) ∧
      (a ≠ levelSlotAddr sb m + 32 → rdW s13 a = rdW s10 a) ∧
      (a ≠ levelSlotAddr sb m + 16 → rdW s10 a = rdW s5 a) ∧
      (a ≠ levelSlotAddr sb m + 24 → rdW s5 a = rdW s4 a) ∧
      (a ≠ levelSlotAddr sb m + 8  → rdW s4 a = rdW s3 a) := by
    intro a ha
    refine ⟨fun h => (n22 a ha (by rw [ha_eq 7]; exact h)).trans (by unfold rdW MachineState.getMem; rw [m21, m20]),
            fun h => (n19 a ha (by rw [ha_eq 6]; exact h)).trans (by unfold rdW MachineState.getMem; rw [m18, m17]),
            fun h => (n16 a ha (by rw [ha_eq 5]; exact h)).trans (by unfold rdW MachineState.getMem; rw [m15, m14]),
            fun h => (n13 a ha (by rw [ha_eq 4]; exact h)).trans (by unfold rdW MachineState.getMem; rw [m12, m11]),
            fun h => (n10 a ha (by rw [ha_eq 2]; exact h)).trans (by unfold rdW MachineState.getMem; rw [m9, m8, m7, m6]),
            fun h => n5 a ha (by rw [ha_eq 3]; exact h),
            fun h => n4 a ha (by rw [ha_eq 1]; exact h)⟩
  have hval : LevelSlotValid s22 sb k isHeavy m := by
    unfold LevelSlotValid; dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hp := hpres _ (hslot_lt 0 (by decide))
      rw [hp.1 (by omega), hp.2.1 (by omega), hp.2.2.1 (by omega), hp.2.2.2.1 (by omega), hp.2.2.2.2.1 (by omega), hp.2.2.2.2.2.1 (by omega), hp.2.2.2.2.2.2 (by omega), ← ha_eq 0, w3, o2 .x5 (by decide), o1, hx5]
    · have hp := hpres _ (hslot_lt 1 (by decide))
      rw [hp.1 (by omega), hp.2.1 (by omega), hp.2.2.1 (by omega), hp.2.2.2.1 (by omega), hp.2.2.2.2.1 (by omega), hp.2.2.2.2.2.1 (by omega), ← ha_eq 1, w4, o3, o2 .x15 (by decide), o1, hx15]
    · have hp := hpres _ (hslot_lt 2 (by decide))
      rw [hp.1 (by omega), hp.2.1 (by omega), hp.2.2.1 (by omega), hp.2.2.2.1 (by omega), ← ha_eq 2, w10, g9, o8 .x12 (by decide), o7 .x12 (by decide), o6 .x12 (by decide), o5, o4, o3, o2 .x12 (by decide), o1, hx12, g8, g7, bv64_and_sext255, g6, hx6_5, show (BitVec.ofNat 6 32).toNat = 8 * 4 by decide, show (BitVec.ofNat 6 11).toNat = 11 by decide]
      change BitVec.ofNat 64 (sb + OFF_FLAGS) + (unpackByte (packLevelDesc (towerLevelDesc k isHeavy m)) 4 <<< 11) = _
      rw [← hd.1, hd.2.2.2.2.2.1, bv64_shl_nat, bv64_add_nat]
      congr 1; unfold flagTableOff FLAG_CYCLE_STRIDE; omega
    · have hp := hpres _ (hslot_lt 3 (by decide))
      rw [hp.1 (by omega), hp.2.1 (by omega), hp.2.2.1 (by omega), hp.2.2.2.1 (by omega), hp.2.2.2.2.1 (by omega), ← ha_eq 3, w5, o4, o3, o2 .x31 (by decide), o1, hx31]
    · have hp := hpres _ (hslot_lt 4 (by decide))
      rw [hp.1 (by omega), hp.2.1 (by omega), hp.2.2.1 (by omega), ← ha_eq 4, w13, g12, bv64_and_sext255, g11, hx6_10, show (BitVec.ofNat 6 8).toNat = 8 * 1 by decide]
      change unpackByte (packLevelDesc (towerLevelDesc k isHeavy m)) 1 = _; rw [← hd.1]; exact hd.2.2.1
    · have hp := hpres _ (hslot_lt 5 (by decide))
      rw [hp.1 (by omega), hp.2.1 (by omega), ← ha_eq 5, w16, g15, bv64_and_sext255, g14, hx6_13, show (BitVec.ofNat 6 40).toNat = 8 * 5 by decide]
      change unpackByte (packLevelDesc (towerLevelDesc k isHeavy m)) 5 = _; rw [← hd.1]; exact hd.2.2.2.2.2.2.1
    · have hp := hpres _ (hslot_lt 6 (by decide))
      rw [hp.1 (by omega), ← ha_eq 6, w19, g18, bv64_and_sext255, g17, hx6_16, show (BitVec.ofNat 6 16).toNat = 8 * 2 by decide]
      change unpackByte (packLevelDesc (towerLevelDesc k isHeavy m)) 2 = _; rw [← hd.1]; exact hd.2.2.2.1
    · rw [← ha_eq 7, w22, g21, bv64_and_sext255, g20, hx6_19, show (BitVec.ofNat 6 24).toNat = 8 * 3 by decide]
      change unpackByte (packLevelDesc (towerLevelDesc k isHeavy m)) 3 = _; rw [← hd.1]; exact hd.2.2.2.2.1
  exact ⟨s22, hrun, pc22, hmo, hval, hx6_22, hreg_pre⟩

/-- Chunk 6 (`94..111 → 72`, ≤ 16 steps, ≤ 16 cycles): unpack `(a_m, isFifo_m)` and advance all
loop cursors (`metaPtr`, `dataPtr`, `babaiStPtr`, `srcPtr`, `outPtr`, `rem`), leaving memory untouched! -/
private theorem rodataLoad_chunk6 {regions : MemoryRegions} {image : Image} {base k sb idx : Nat}
    {isHeavy : Bool} {s0 : State}
    (hslice : SliceAt image base rodataBuildLevelTableCode)
    (hro : RodataLoaded image s0)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hidx : idx < towerLevels isHeavy)
    (hpc : s0.pc = pcAt (base + 94))
    (hx5  : s0.getReg .x5  = BitVec.ofNat 64 (levelMetaPtr sb k isHeavy (idx + 1)))
    (hx6  : s0.getReg .x6  = packLevelDesc (towerLevelDesc k isHeavy (idx + 1)))
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 (Riscv.dataBase image +
      (if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC) +
      8 * ((k - 40) * towerLevels isHeavy + idx)))
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 (levelDataPtr sb k isHeavy (idx + 1)))
    (hx16 : s0.getReg .x16 = BitVec.ofNat 64 (levelSlotAddr sb (idx + 1)))
    (hx17 : s0.getReg .x17 = BitVec.ofNat 64 (towerLevels isHeavy - idx))
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (towerFifoCap isHeavy * (8 * towerSlotWords isHeavy)))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (8 * towerSlotWords isHeavy))
    (hx30 : s0.getReg .x30 = BitVec.ofNat 64 BABAI_STATE_STRIDE)
    (hx31 : s0.getReg .x31 = BitVec.ofNat 64 (sb + babaiStateOff (idx + 1))) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 16 16 ∧
      s1.pc = pcAt (base + 72) ∧ s1.mem = s0.mem ∧
      s1.getReg .x5  = BitVec.ofNat 64 (levelMetaPtr sb k isHeavy (idx + 2)) ∧
      s1.getReg .x14 = BitVec.ofNat 64 (Riscv.dataBase image +
        (if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC) +
        8 * ((k - 40) * towerLevels isHeavy + (idx + 1))) ∧
      s1.getReg .x15 = BitVec.ofNat 64 (levelDataPtr sb k isHeavy (idx + 2)) ∧
      s1.getReg .x16 = BitVec.ofNat 64 (levelSlotAddr sb (idx + 2)) ∧
      s1.getReg .x17 = BitVec.ofNat 64 (towerLevels isHeavy - (idx + 1)) ∧
      s1.getReg .x31 = BitVec.ofNat 64 (sb + babaiStateOff (idx + 2)) ∧
      (∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        r ≠ .x16 → r ≠ .x17 → r ≠ .x31 → s1.getReg r = s0.getReg r) := by
  set m := idx + 1
  set d := towerLevelDesc k isHeavy m
  have hm1 : 1 ≤ m := by omega
  have hmHi : m ≤ towerLevels isHeavy := by omega
  have hd := rodata_towerDesc_read hro hk40 hk65 hm1 hmHi
  have hdv := towerLevelDesc_valid hk40 hk65 hm1 hmHi
  obtain ⟨s1, r1, pc1, m1, g1, o1⟩ := step_andi_ex (fetch_load 94 hslice hpc) hpc (by decide)
  obtain ⟨s2, r2, pc2, m2, g2, o2⟩ := step_srli_ex (fetch_load 95 hslice pc1) pc1 (by decide)
  obtain ⟨s3, r3, pc3, m3, g3, o3⟩ := step_andi_ex (fetch_load 96 hslice pc2) pc2 (by decide)
  have hx7_3 : s3.getReg .x7 = BitVec.ofNat 64 d.a := by
    rw [o3 .x7 (by decide), o2 .x7 (by decide), g1, bv64_and_sext255, hx6]
    have hunp : (packLevelDesc d &&& BitVec.ofNat 64 0xFF) = unpackByte (packLevelDesc d) 0 := by
      unfold unpackByte; rw [Nat.mul_zero, BitVec.ushiftRight_zero]
    rw [hunp, ← hd.1]; exact hd.2.1
  have hx11_3 : s3.getReg .x11 = BitVec.ofNat 64 (if d.isFifo then 1 else 0) := by
    rw [g3, bv64_and_sext255, g2, o1 .x6 (by decide), hx6, show (BitVec.ofNat 6 48).toNat = 8 * 6 by decide]
    change unpackByte (packLevelDesc d) 6 = _
    rw [← hd.1]; exact hd.2.2.2.2.2.2.2
  have hbr : ∃ sA : State, GuardedRunsLe regions image s3 sA 4 4 ∧
      sA.pc = pcAt (base + 103) ∧ sA.mem = s3.mem ∧
      sA.getReg .x11 = BitVec.ofNat 64 (if m == 2 then 4 else 2) ∧
      sA.getReg .x13 = BitVec.ofNat 64 ((if m == 2 then towerFifoCap isHeavy else 1) * (8 * towerSlotWords isHeavy)) ∧
      (∀ r, r ≠ .x11 → r ≠ .x13 → sA.getReg r = s3.getReg r) := by
    cases hf : d.isFifo with
    | false =>
      have hmb : (m == 2) = false := by rw [← hdv.2.2]; exact hf
      obtain ⟨s4, r4, pc4, m4, o4⟩ := step_bne_nt_ex (fetch_load 97 hslice pc3) pc3
        (by rw [hx11_3, hf, getReg_x0]; rfl)
      obtain ⟨s5, r5, pc5, m5, g5, o5⟩ := step_li12_ex (fetch_load 98 hslice pc4) pc4 (by decide)
      obtain ⟨s6, r6, pc6, m6, g6, o6⟩ := step_mv_ex (fetch_load 99 hslice pc5) pc5 (by decide)
      obtain ⟨s7, r7, pc7, m7, o7⟩ := step_j_ex (fetch_load 100 hslice pc6) pc6
        (pcAt_jl base (by omega) (by decide) (by decide))
      refine ⟨s7, GuardedRunsLe.of_exact (regions := regions) (r4.thenDo r5 |>.thenDo r6 |>.thenDo r7),
        pc7, by rw [m7, m6, m5, m4], ?_, ?_, fun r h11 h13 => ?_⟩
      · rw [o7, o6 .x11 (by decide), g5, hmb]; rfl
      · rw [o7, g6, o5 .x29 (by decide), o4, o3 .x29 (by decide), o2 .x29 (by decide), o1 .x29 (by decide), hx29, hmb]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
      · rw [o7, o6 r h13, o5 r h11, o4]
    | true =>
      have hmb : (m == 2) = true := by rw [← hdv.2.2]; exact hf
      obtain ⟨s4, r4, pc4, m4, o4⟩ := step_bne_taken_ex (fetch_load 97 hslice pc3) pc3
        (by rw [hx11_3, hf, getReg_x0]; decide) (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨s5, r5, pc5, m5, g5, o5⟩ := step_li12_ex (fetch_load 101 hslice pc4) pc4 (by decide)
      obtain ⟨s6, r6, pc6, m6, g6, o6⟩ := step_mv_ex (fetch_load 102 hslice pc5) pc5 (by decide)
      refine ⟨s6, (GuardedRunsLe.of_exact (regions := regions) (r4.thenDo r5 |>.thenDo r6)).mono (by decide) (by decide),
        pc6, by rw [m6, m5, m4], ?_, ?_, fun r h11 h13 => ?_⟩
      · rw [o6 .x11 (by decide), g5, hmb]; rfl
      · rw [g6, o5 .x28 (by decide), o4, o3 .x28 (by decide), o2 .x28 (by decide), o1 .x28 (by decide), hx28, hmb]
        simp only [↓reduceIte]
      · rw [o6 r h13, o5 r h11, o4]
  obtain ⟨sA, rA, pcA, mA, gA11, gA13, oA⟩ := hbr
  have o0A : ∀ r, r ≠ .x7 → r ≠ .x11 → r ≠ .x13 → sA.getReg r = s0.getReg r := fun r h7 h11 h13 => by
    rw [oA r h11 h13, o3 r h11, o2 r h11, o1 r h7]
  obtain ⟨sB1, rB1, pcB1, mB1, gB1, oB1⟩ := step_sll_ex (fetch_load 103 hslice pcA) pcA (by decide)
  obtain ⟨sB2, rB2, pcB2, mB2, gB2, oB2⟩ := step_sll_ex (fetch_load 104 hslice pcB1) pcB1 (by decide)
  obtain ⟨sB3, rB3, pcB3, mB3, gB3, oB3⟩ := step_add_ex (fetch_load 105 hslice pcB2) pcB2 (by decide)
  obtain ⟨sB4, rB4, pcB4, mB4, gB4, oB4⟩ := step_add_ex (fetch_load 106 hslice pcB3) pcB3 (by decide)
  obtain ⟨sB5, rB5, pcB5, mB5, gB5, oB5⟩ := step_add_ex (fetch_load 107 hslice pcB4) pcB4 (by decide)
  have oAB5 : ∀ r, r ≠ .x11 → r ≠ .x13 → r ≠ .x5 → r ≠ .x15 → r ≠ .x31 → sB5.getReg r = sA.getReg r :=
    fun r h11 h13 h5 h15 h31 => by rw [oB5 r h31, oB4 r h15, oB3 r h5, oB2 r h13, oB1 r h11]
  obtain ⟨sB6, rB6, pcB6, mB6, gB6, oB6⟩ := step_addi_nat_ex (fetch_load 108 hslice pcB5) pcB5 (by decide)
    (by rw [oAB5 .x14 (by decide) (by decide) (by decide) (by decide) (by decide), o0A .x14 (by decide) (by decide) (by decide), hx14]) (by decide)
  obtain ⟨sB7, rB7, pcB7, mB7, gB7, oB7⟩ := step_addi_nat_ex (fetch_load 109 hslice pcB6) pcB6 (by decide)
    (by rw [oB6 .x16 (by decide), oAB5 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), o0A .x16 (by decide) (by decide) (by decide), hx16]) (by decide)
  obtain ⟨sB8, rB8, pcB8, mB8, gB8, oB8⟩ := step_addi_ex (fetch_load 110 hslice pcB7) pcB7 (by decide)
  obtain ⟨sB9, rB9, pcB9, mB9, oB9⟩ := step_j_ex (fetch_load 111 hslice pcB8) pcB8 (pcAt_jl base (by omega) (by decide) (by decide))
  have hrun := (GuardedRunsLe.of_exact (regions := regions) (r1.thenDo r2 |>.thenDo r3)).thenDo rA |>.thenDo
    (GuardedRunsLe.of_exact (regions := regions)
      (rB1.thenDo rB2 |>.thenDo rB3 |>.thenDo rB4 |>.thenDo rB5 |>.thenDo rB6 |>.thenDo rB7 |>.thenDo rB8 |>.thenDo rB9))
  have hda : d.a ≤ 56 := hdv.2.1
  have ha_mod : (BitVec.ofNat 64 d.a).toNat % 64 = d.a := by
    rw [bv64_toNat_eq (by omega : d.a < 2 ^ 64)]; exact Nat.mod_eq_of_lt (by omega : d.a < 64)
  have hgB1 : sB1.getReg .x11 = BitVec.ofNat 64 (levelMetaBytes m d.a) := by
    rw [gB1, gA11, oA .x7 (by decide) (by decide), hx7_3, ha_mod, bv64_shl_nat]; rfl
  have hgB2 : sB2.getReg .x13 = BitVec.ofNat 64 (levelDataBytes m d.a (towerFifoCap isHeavy) (towerSlotWords isHeavy)) := by
    rw [gB2, oB1 .x13 (by decide), gA13, oB1 .x7 (by decide), oA .x7 (by decide) (by decide), hx7_3, ha_mod, bv64_shl_nat]; rfl
  have hgB3 : sB3.getReg .x5 = BitVec.ofNat 64 (levelMetaPtr sb k isHeavy (idx + 2)) := by
    rw [gB3, oB2 .x5 (by decide), oB1 .x5 (by decide), o0A .x5 (by decide) (by decide) (by decide), hx5, oB2 .x11 (by decide), hgB1, bv64_add_nat]
    apply congrArg (BitVec.ofNat 64); unfold levelMetaPtr
    rw [show idx + 2 - 1 = idx + 1 by omega, metaPrefixOff_succ, show m - 1 = idx by omega]
    change _ + levelMetaBytes (idx + 1) (towerLevelDesc k isHeavy (idx + 1)).a = _; omega
  have hgB4 : sB4.getReg .x15 = BitVec.ofNat 64 (levelDataPtr sb k isHeavy (idx + 2)) := by
    rw [gB4, oB3 .x15 (by decide), oB2 .x15 (by decide), oB1 .x15 (by decide), o0A .x15 (by decide) (by decide) (by decide), hx15, oB3 .x13 (by decide), hgB2, bv64_add_nat]
    apply congrArg (BitVec.ofNat 64); unfold levelDataPtr
    rw [show idx + 2 - 1 = idx + 1 by omega, dataPrefixOff_succ, show m - 1 = idx by omega]
    change _ + levelDataBytes (idx + 1) (towerLevelDesc k isHeavy (idx + 1)).a (towerFifoCap isHeavy) (towerSlotWords isHeavy) = _; omega
  have hgB5 : sB5.getReg .x31 = BitVec.ofNat 64 (sb + babaiStateOff (idx + 2)) := by
    rw [gB5, oB4 .x31 (by decide), oB3 .x31 (by decide), oB2 .x31 (by decide), oB1 .x31 (by decide), o0A .x31 (by decide) (by decide) (by decide), hx31,
        oB4 .x30 (by decide), oB3 .x30 (by decide), oB2 .x30 (by decide), oB1 .x30 (by decide), o0A .x30 (by decide) (by decide) (by decide), hx30, bv64_add_nat]
    apply congrArg (BitVec.ofNat 64); unfold babaiStateOff BABAI_STATE_STRIDE; omega
  have hgB8 : sB8.getReg .x17 = BitVec.ofNat 64 (towerLevels isHeavy - (idx + 1)) := by
    rw [gB8, oB7 .x17 (by decide), oB6 .x17 (by decide), oAB5 .x17 (by decide) (by decide) (by decide) (by decide) (by decide),
        o0A .x17 (by decide) (by decide) (by decide), hx17,
        show (-1 : Int) = -((1 : Nat) : Int) from rfl, bv64_sub_const (c := 1) (by omega) (by decide)]
    apply congrArg (BitVec.ofNat 64); omega
  refine ⟨sB9, hrun.mono (by decide) (by decide), pcB9, by rw [mB9, mB8, mB7, mB6, mB5, mB4, mB3, mB2, mB1, mA, m3, m2, m1],
    by rw [oB9, oB8 .x5 (by decide), oB7 .x5 (by decide), oB6 .x5 (by decide), oB5 .x5 (by decide), oB4 .x5 (by decide), hgB3],
    by rw [oB9, oB8 .x14 (by decide), oB7 .x14 (by decide), gB6]; apply congrArg (BitVec.ofNat 64); omega,
    by rw [oB9, oB8 .x15 (by decide), oB7 .x15 (by decide), oB6 .x15 (by decide), oB5 .x15 (by decide), hgB4],
    by rw [oB9, oB8 .x16 (by decide), gB7]; apply congrArg (BitVec.ofNat 64); unfold levelSlotAddr LEVEL_DESC_STRIDE; omega,
    by rw [oB9, hgB8], by rw [oB9, oB8 .x31 (by decide), oB7 .x31 (by decide), oB6 .x31 (by decide), hgB5],
    fun r h5 h7 h11 h13 h14 h15 h16 h17 h31 => by rw [oB9, oB8 r h17, oB7 r h16, oB6 r h14, oAB5 r h11 h13 h5 h15 h31, o0A r h7 h11 h13]⟩

-- =====================================================================
-- Section 4: Loop Induction & Complete `rodataBuildLevelTable_spec`
-- =====================================================================

/-- Convenience lemma: for `dimensionRegions`, the `#140` level table `[sb + OFF_LEVEL_DESC, +896)`
is writable `BufOk` and lies strictly below `Riscv.dataBase image`! -/
theorem levelTableOut_bufOk {image : Image} {p ambK : Nat}
    (himg : image.byteSize < MAX_PROGRAM_BYTES)
    (hdata : image.data.length ≤ MAX_DATA_BYTES)
    (hamb : 0 < ambK) (hkp : ambK ≤ p) (hp : p ≤ 65) :
    let regs := dimensionRegions p ambK image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    BufOk regs image (sb + OFF_LEVEL_DESC) LEVEL_TABLE_WORDS true ∧
    sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES ≤ Riscv.dataBase image := by
  dsimp only
  have hval := dimensionLayoutValid_all himg hdata hamb hkp hp
  have halign := (scratch_base_aligned (image := image) hamb hkp hp).1
  have hsz := scratch_size_ge himg hamb hkp hp
  refine ⟨bufOk_of_scratch hval halign (by decide) (by unfold OFF_LEVEL_DESC LEVEL_TABLE_WORDS; omega), ?_⟩
  have hreg_end : (dimensionRegions p ambK image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
      (dimensionRegions p ambK image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.2 ≤ Riscv.dataBase image := hval.2.2
  unfold OFF_LEVEL_DESC LEVEL_TABLE_BYTES at *; omega

/-- **Complete RV64IM Soundness Theorem for `rodataBuildLevelTableCode` (`113` instrs, `≤ 600` cycles):**
Unpacks the `#140` run header (Slot 0) and all `L_f` level descriptors + exact Region C
`(metaPtr_m, dataPtr_m)` + Region B `(flagTblPtr_m, babaiStPtr_m)` into `sb + OFF_LEVEL_DESC`,
returns `x10 = L_f`, preserves ALL `IsBabaiSaved` registers, preserves `RodataLoaded`, and touches
ONLY `[sb + OFF_LEVEL_DESC, sb + OFF_LEVEL_DESC + 896)`! -/
theorem rodataBuildLevelTable_spec {regions : MemoryRegions} {image : Image}
    {base ret k sb : Nat} {isHeavy : Bool} {s0 : State}
    (hslice : SliceAt image base rodataBuildLevelTableCode)
    (hro : RodataLoaded image s0)
    (hroBuf : BufOk regions image (Riscv.dataBase image) RODATA_TOTAL_WORDS false)
    (hbufOut : BufOk regions image (sb + OFF_LEVEL_DESC) LEVEL_TABLE_WORDS true)
    (hsb_hi : sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES ≤ Riscv.dataBase image)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base)
    (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 k)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 (if isHeavy then 1 else 0))
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 sb)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 (Riscv.dataBase image)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf 600 600 ∧
      sf.pc = pcAt ret ∧
      sf.getReg .x10 = BitVec.ofNat 64 (towerLevels isHeavy) ∧
      MemOnlyIn s0 sf (sb + OFF_LEVEL_DESC) (sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES) ∧
      RodataLoaded image sf ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s0.getReg r) ∧
      LevelTableValid sf sb k isHeavy := by
  have hlt : sb + OFF_LEVEL_DESC + 8 * LEVEL_TABLE_WORDS ≤ 2 ^ 64 := hbufOut.2.1
  obtain ⟨s1, r1, pc1, m1, g1_10, g1_11, g1_12, g1_13, g1_5, g1_14, g1_15, o1⟩ :=
    rodataLoad_chunk1 hslice hro hroBuf hk40 hk65 (by simpa only [Nat.add_zero] using hpc) hx10 hx12 hx13
  obtain ⟨s2, r2, pc2, m2, g2_30, g2_31, g2_12, g2_16, o2⟩ :=
    rodataLoad_chunk2 (regions := regions) hslice pc1 g1_12
  obtain ⟨s3, r3, pc3, mo3, hw0, hw8, hw16, hw24, g3_5, g3_14, g3_16, g3_17, g3_28, g3_29, g3_6, o3⟩ :=
    rodataLoad_chunk3 hslice hbufOut pc2
      (by rw [o2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), g1_10])
      (by rw [o2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide), g1_11, hx11])
      (by rw [o2 .x13 (by decide) (by decide) (by decide) (by decide) (by decide), g1_13])
      (by rw [o2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide), g1_5])
      (by rw [o2 .x14 (by decide) (by decide) (by decide) (by decide) (by decide), g1_14])
      g2_16
  have hro3 : RodataLoaded image s3 :=
    rodataLoaded_of_memOnlyIn (rodataLoaded_of_mem_eq hro (by rw [m2, m1])) mo3
      (by unfold LEVEL_TABLE_BYTES at hsb_hi; omega)
  obtain ⟨s4, r4, pc4, mo4, hw32, hw40, g4_10, g4_16, o4⟩ :=
    rodataLoad_chunk4 hslice hro3 hroBuf hbufOut hsb_hi hk40 hk65 pc3 g3_6 g3_14 g3_16 g3_17
  have hhdr4 : LevelHeaderValid s4 sb k isHeavy :=
    ⟨(mo4 _ (by unfold LEVEL_TABLE_WORDS at hlt; unfold levelHeaderAddr; omega) (Or.inl (by unfold levelHeaderAddr; omega))).trans hw0,
     (mo4 _ (by unfold LEVEL_TABLE_WORDS at hlt; unfold levelHeaderAddr; omega) (Or.inl (by unfold levelHeaderAddr; omega))).trans hw8,
     (mo4 _ (by unfold LEVEL_TABLE_WORDS at hlt; unfold levelHeaderAddr; omega) (Or.inl (by unfold levelHeaderAddr; omega))).trans hw16,
     (mo4 _ (by unfold LEVEL_TABLE_WORDS at hlt; unfold levelHeaderAddr; omega) (Or.inl (by unfold levelHeaderAddr; omega))).trans hw24,
     hw32, hw40⟩
  have hmo04 : MemOnlyIn s0 s4 (sb + OFF_LEVEL_DESC) (sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES) :=
    (MemOnlyIn.of_mem_eq (by rw [m2, m1]) _ _).trans
      ((memOnlyIn_mono mo3 le_rfl (by unfold LEVEL_TABLE_BYTES; omega)).trans
       (memOnlyIn_mono mo4 (by omega) (by unfold LEVEL_TABLE_BYTES; omega)))
  have hro4 : RodataLoaded image s4 := rodataLoaded_of_memOnlyIn hro hmo04 hsb_hi
  have o04 : ∀ r, ¬IsLoadTemp r → s4.getReg r = s0.getReg r := fun r hr => by
    have hne : ∀ t, IsLoadTemp t → r ≠ t := fun t ht heq => hr (heq ▸ ht)
    rw [o4 r (hne .x7 trivial) (hne .x10 trivial) (hne .x16 trivial),
        o3 r (hne .x5 trivial) (hne .x6 trivial) (hne .x7 trivial) (hne .x14 trivial)
             (hne .x17 trivial) (hne .x28 trivial) (hne .x29 trivial),
        o2 r (hne .x30 trivial) (hne .x31 trivial) (hne .x6 trivial) (hne .x12 trivial) (hne .x16 trivial),
        o1 r hr]
  -- Loop invariant `P idx s`:
  let P : Nat → State → Prop := fun idx s =>
    s.pc = pcAt (base + 72) ∧
    MemOnlyIn s4 s (sb + OFF_LEVEL_DESC + 64) (sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES) ∧
    RodataLoaded image s ∧
    LevelHeaderValid s sb k isHeavy ∧
    (∀ m, 1 ≤ m → m ≤ idx → LevelSlotValid s sb k isHeavy m) ∧
    s.getReg .x5  = BitVec.ofNat 64 (levelMetaPtr sb k isHeavy (idx + 1)) ∧
    s.getReg .x10 = BitVec.ofNat 64 (towerLevels isHeavy) ∧
    s.getReg .x12 = BitVec.ofNat 64 (sb + OFF_FLAGS) ∧
    s.getReg .x14 = BitVec.ofNat 64 (Riscv.dataBase image +
      (if isHeavy then RODATA_OFF_HEAVY_DESC else RODATA_OFF_LIGHT_DESC) +
      8 * ((k - 40) * towerLevels isHeavy + idx)) ∧
    s.getReg .x15 = BitVec.ofNat 64 (levelDataPtr sb k isHeavy (idx + 1)) ∧
    s.getReg .x16 = BitVec.ofNat 64 (levelSlotAddr sb (idx + 1)) ∧
    s.getReg .x17 = BitVec.ofNat 64 (towerLevels isHeavy - idx) ∧
    s.getReg .x28 = BitVec.ofNat 64 (towerFifoCap isHeavy * (8 * towerSlotWords isHeavy)) ∧
    s.getReg .x29 = BitVec.ofNat 64 (8 * towerSlotWords isHeavy) ∧
    s.getReg .x30 = BitVec.ofNat 64 BABAI_STATE_STRIDE ∧
    s.getReg .x31 = BitVec.ofNat 64 (sb + babaiStateOff (idx + 1)) ∧
    (∀ r, ¬IsLoadTemp r → s.getReg r = s0.getReg r)
  have hP0 : P 0 s4 := by
    refine ⟨pc4, MemOnlyIn.refl _ _ _, hro4, hhdr4, fun m hm1 hm0 => by omega,
      by rw [o4 .x5 (by decide) (by decide) (by decide), g3_5], g4_10,
      by rw [o4 .x12 (by decide) (by decide) (by decide), o3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g2_12],
      by rw [o4 .x14 (by decide) (by decide) (by decide), g3_14, Nat.add_zero],
      by rw [o4 .x15 (by decide) (by decide) (by decide), o3 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), o2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide), g1_15]; rfl,
      g4_16, by rw [o4 .x17 (by decide) (by decide) (by decide), g3_17, Nat.sub_zero],
      by rw [o4 .x28 (by decide) (by decide) (by decide), g3_28],
      by rw [o4 .x29 (by decide) (by decide) (by decide), g3_29],
      by rw [o4 .x30 (by decide) (by decide) (by decide), o3 .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g2_30],
      by rw [o4 .x31 (by decide) (by decide) (by decide), o3 .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g2_31], o04⟩
  have hstep : ∀ idx s, idx < towerLevels isHeavy → P idx s →
      ∃ s', GuardedRunsLe regions image s s' 38 38 ∧ True ∧ P (idx + 1) s' := by
    intro idx s hidx hP
    rcases hP with ⟨hpcs, hmos, hros, hhdrs, hslots, hx5s, hx10s, hx12s, hx14s, hx15s, hx16s,
      hx17s, hx28s, hx29s, hx30s, hx31s, hoths⟩
    obtain ⟨sA, rA, pcA, moA, hslotA, hx6A, oA⟩ :=
      rodataLoad_chunk5 hslice hros hroBuf hbufOut hk40 hk65 hidx hpcs hx5s hx12s hx14s hx15s hx16s hx17s hx31s
    have hmoA_wide : MemOnlyIn s sA (sb + OFF_LEVEL_DESC + 64) (sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES) :=
      memOnlyIn_mono moA (by unfold levelSlotAddr LEVEL_DESC_STRIDE; omega)
        (by cases isHeavy <;> simp only [towerLevels, Bool.false_eq_true, ↓reduceIte] at hidx <;>
            unfold levelSlotAddr LEVEL_DESC_STRIDE LEVEL_TABLE_BYTES <;> omega)
    have hroA : RodataLoaded image sA :=
      rodataLoaded_of_memOnlyIn hros hmoA_wide (by omega)
    obtain ⟨sB, rB, pcB, mB, hx5B, hx14B, hx15B, hx16B, hx17B, hx31B, oB⟩ :=
      rodataLoad_chunk6 hslice hroA hk40 hk65 hidx pcA
        (by rw [oA .x5 (by decide) (by decide), hx5s]) hx6A (by rw [oA .x14 (by decide) (by decide), hx14s])
        (by rw [oA .x15 (by decide) (by decide), hx15s]) (by rw [oA .x16 (by decide) (by decide), hx16s])
        (by rw [oA .x17 (by decide) (by decide), hx17s]) (by rw [oA .x28 (by decide) (by decide), hx28s])
        (by rw [oA .x29 (by decide) (by decide), hx29s]) (by rw [oA .x30 (by decide) (by decide), hx30s])
        (by rw [oA .x31 (by decide) (by decide), hx31s])
    have hrd_eq : ∀ a, rdW sB a = rdW sA a := fun a => by unfold rdW MachineState.getMem; rw [mB]
    have hhdrB : LevelHeaderValid sB sb k isHeavy := by
      have hp : ∀ off < 48, rdW sB (levelHeaderAddr sb + off) = rdW s (levelHeaderAddr sb + off) := by
        intro off hoff
        rw [hrd_eq]
        exact moA _ (by unfold LEVEL_TABLE_WORDS at hlt; unfold levelHeaderAddr; omega)
          (Or.inl (by unfold levelHeaderAddr levelSlotAddr LEVEL_DESC_STRIDE; omega))
      exact ⟨(hp 0 (by decide)).trans hhdrs.1, (hp 8 (by decide)).trans hhdrs.2.1,
             (hp 16 (by decide)).trans hhdrs.2.2.1, (hp 24 (by decide)).trans hhdrs.2.2.2.1,
             (hp 32 (by decide)).trans hhdrs.2.2.2.2.1, (hp 40 (by decide)).trans hhdrs.2.2.2.2.2⟩
    have hslotsB : ∀ m, 1 ≤ m → m ≤ idx + 1 → LevelSlotValid sB sb k isHeavy m := by
      intro m hm1 hmle
      by_cases heq : m = idx + 1
      · subst heq
        unfold LevelSlotValid at hslotA ⊢; dsimp only at hslotA ⊢
        rw [hrd_eq, hrd_eq, hrd_eq, hrd_eq, hrd_eq, hrd_eq, hrd_eq, hrd_eq]; exact hslotA
      · have hprev := hslots m hm1 (by omega)
        have hlt_slot : levelSlotAddr sb m + 64 ≤ levelSlotAddr sb (idx + 1) := by
          unfold levelSlotAddr LEVEL_DESC_STRIDE; omega
        have hp : ∀ off < 64, rdW sB (levelSlotAddr sb m + off) = rdW s (levelSlotAddr sb m + off) := by
          intro off hoff
          rw [hrd_eq]
          have haddr_lt : levelSlotAddr sb m + off < 2 ^ 64 := by
            unfold LEVEL_TABLE_WORDS at hlt
            cases isHeavy <;> simp only [towerLevels, Bool.false_eq_true, ↓reduceIte] at hidx <;>
              unfold levelSlotAddr LEVEL_DESC_STRIDE <;> omega
          exact moA _ haddr_lt (Or.inl (by omega))
        unfold LevelSlotValid at hprev ⊢; dsimp only at hprev ⊢
        exact ⟨(hp 0 (by decide)).trans hprev.1, (hp 8 (by decide)).trans hprev.2.1,
               (hp 16 (by decide)).trans hprev.2.2.1, (hp 24 (by decide)).trans hprev.2.2.2.1,
               (hp 32 (by decide)).trans hprev.2.2.2.2.1, (hp 40 (by decide)).trans hprev.2.2.2.2.2.1,
               (hp 48 (by decide)).trans hprev.2.2.2.2.2.2.1, (hp 56 (by decide)).trans hprev.2.2.2.2.2.2.2⟩
    refine ⟨sB, (GuardedRunsLe.of_exact rA).thenDo rB, trivial, pcB, hmos.trans (hmoA_wide.trans (MemOnlyIn.of_mem_eq mB _ _)),
      rodataLoaded_of_mem_eq hroA mB, hhdrB, hslotsB, hx5B,
      by rw [oB .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), oA .x10 (by decide) (by decide), hx10s],
      by rw [oB .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), oA .x12 (by decide) (by decide), hx12s],
      hx14B, hx15B, hx16B, hx17B,
      by rw [oB .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), oA .x28 (by decide) (by decide), hx28s],
      by rw [oB .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), oA .x29 (by decide) (by decide), hx29s],
      by rw [oB .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), oA .x30 (by decide) (by decide), hx30s],
      hx31B, fun r hr => by
        have hne : ∀ t, IsLoadTemp t → r ≠ t := fun t ht heq => hr (heq ▸ ht)
        rw [oB r (hne .x5 trivial) (hne .x7 trivial) (hne .x11 trivial) (hne .x13 trivial)
                 (hne .x14 trivial) (hne .x15 trivial) (hne .x16 trivial) (hne .x17 trivial) (hne .x31 trivial),
            oA r (hne .x6 trivial) (hne .x7 trivial), hoths r hr]⟩
  obtain ⟨s5, r5, _, hP5⟩ := GuardedRunsLe.loop_up (Inv := P) (R := fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) (towerLevels isHeavy) hstep hP0
  rcases hP5 with ⟨pc5, mo5, hro5, hhdr5, hslots5, _, hx10_5, _, _, _, _, hx17_5, _, _, _, _, o5⟩
  obtain ⟨s6, r6, pc6, m6, o6⟩ := step_beq_taken_ex (fetch_load 72 hslice pc5) pc5
    (by rw [hx17_5, Nat.sub_self, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s7, r7, pc7, m7, o7⟩ := step_ret_ex (fetch_load 112 hslice pc6) pc6
    (by rw [o6, o5 .x1 id, hra]) hret
  have hrun_all := (GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo r3 |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo r5 |>.thenDo
    (GuardedRunsLe.of_exact (regions := regions) (r6.thenDo r7))
  have hmo_all : MemOnlyIn s0 s7 (sb + OFF_LEVEL_DESC) (sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES) :=
    hmo04.trans ((memOnlyIn_mono mo5 (by omega) le_rfl).trans (MemOnlyIn.of_mem_eq (by rw [m7, m6]) _ _))
  have hrd7 : ∀ a, rdW s7 a = rdW s5 a := fun a => by unfold rdW MachineState.getMem; rw [m7, m6]
  have htbl7 : LevelTableValid s7 sb k isHeavy := by
    refine ⟨?_, fun m hm1 hmHi => ?_⟩
    · unfold LevelHeaderValid at hhdr5 ⊢; rw [hrd7, hrd7, hrd7, hrd7, hrd7, hrd7]; exact hhdr5
    · have hs := hslots5 m hm1 hmHi
      unfold LevelSlotValid at hs ⊢; dsimp only at hs ⊢
      rw [hrd7, hrd7, hrd7, hrd7, hrd7, hrd7, hrd7, hrd7]; exact hs
  refine ⟨s7, hrun_all.mono (by cases isHeavy <;> simp only [towerLevels, Bool.false_eq_true, ↓reduceIte] <;> omega)
    (by cases isHeavy <;> simp only [towerLevels, Bool.false_eq_true, ↓reduceIte] <;> omega), pc7,
    by rw [o7, o6, hx10_5], hmo_all, rodataLoaded_of_mem_eq hro5 (by rw [m7, m6]),
    fun r hr => by rw [o7, o6, o5 r (isBabaiSaved_not_loadTemp hr)], htbl7⟩

end Submission.Tower
