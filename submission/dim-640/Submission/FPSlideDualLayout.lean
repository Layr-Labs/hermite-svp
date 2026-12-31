import Submission.FPEnumLayout
import Submission.Fetch

/-!
# Layout, Stack-Frame Dirty Hook & Stepping Helpers for `FP-SlideDual-96` (`FPSlideDualLayout`)

Defines:
1. `FPSlideDualLayout`: extends `EnumLayout` with:
   - `dbHdr` (52 words = 416 bytes at `db = enumEnd`: `0..63` scratch, `64..191` `SDPtrs`,
     `192..255` ctrl (`sd_sp`, `dir_*`, `drun_*`, `outer_tour`), `256..335` `F[0]`, `336..415` `F[1]`),
   - `uArr` (`FP_MAX_Q = 96` words = 768 bytes at `db + 416..1183`),
   - Universal `dualEnumLayout : EnumLayout regions FP_MAX_Q 1 1` at `dualSb = db + 1184`
     valid for ALL `1 ≤ k ≤ 1024` (zero `96 ≤ k` restriction!).
2. `SDPtrs`, `SDStatic`, `SDLoopMod`, `DirtyMod`, `SDBoundaries`, `HasSDStack`.
3. Reusable RV64IM steppers (`step_neg_int_ex`, `step_sub_int_ex`, `step_mul_int_ex`,
   `step_addi_neg_nat_ex`, `step_bge_ex`, `step_blt_ex`, `step_beq_ex`, `step_bne_ex`,
   `step_jalr_reg_ex`, `step_mu_tri_addr_ex`).
4. Verified micro-subroutines (`PC 1907..1957`):
   - `run_load_db` / `call_load_db` (`1907..1918`)
   - `run_load_fp` / `call_load_fp` (`1919..1936`)
   - `run_mark_dirty` / `call_mark_dirty` (`1937..1952`)
   - `run_hook_fl_swap` (`1254 → 1953..1957 → 1255`)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Section 1: `FPSlideDualLayout` & Universal `dualEnumLayout` -/

/-- Words occupied by the embedded `FPLayout regions FP_MAX_Q` scratch region for dual enumeration. -/
def sdDualFPWords : Nat :=
  32 + 21 * FP_L_W + FP_MAX_Q * FP_MAX_Q * FP_L_B + FP_MAX_Q * FP_L_BTMP +
    3 * FP_MAX_Q * FP_L_W + (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * FP_L_MU

/-- Extra scratch words above `elay.enumEnd` (`dbHdr` 82 + `uArr` `2 * FP_MAX_Q` + `dualFP` + `dualEnum` + shared `locArea`). -/
def sdExtraWords : Nat :=
  82 + 2 * FP_MAX_Q + sdDualFPWords + fpEnumWords + fpEnumLocExtraWords

/-- Complete non-overlapping memory layout for `FP-SlideDual-144`, valid for ALL `1 ≤ k ≤ FP_N`. -/
structure FPSlideDualLayout (regions : MemoryRegions) (k inL outL : Nat)
    extends EnumLayout regions k inL outL where
  hsd_ok : BufOk regions toEnumLayout.enumEnd sdExtraWords true
  hsd_lt : toEnumLayout.enumEnd + 8 * sdExtraWords < 2 ^ 63

namespace FPSlideDualLayout

variable {regions : MemoryRegions} {k inL outL : Nat} (dlay : FPSlideDualLayout regions k inL outL)

def db : Nat := dlay.toEnumLayout.enumEnd
def frameAddr (slot : Nat) : Nat := dlay.db + 256 + 80 * slot
def frameDirty (slot : Nat) : Nat := dlay.frameAddr slot + 64
def uBase : Nat := dlay.db + 656
def uAddr (r : Nat) : Nat := dlay.uBase + 8 * r
def uAddr128 (r : Nat) : Nat := dlay.uBase + 16 * r
def dualSb : Nat := dlay.uBase + 16 * FP_MAX_Q
def dualTb : Nat := dlay.dualSb + 256
def dualBBase : Nat := dlay.dualTb + 21 * (8 * FP_L_W)
def dualBStride (_ : FPSlideDualLayout regions k inL outL) : Nat := 8 * FP_L_B * FP_MAX_Q
def dualBtmpBase : Nat := dlay.dualBBase + FP_MAX_Q * dlay.dualBStride
def dualDBase : Nat := dlay.dualBtmpBase + FP_MAX_Q * (8 * FP_L_BTMP)
def dualRBase : Nat := dlay.dualDBase + FP_MAX_Q * (8 * FP_L_W)
def dualMuRowBase : Nat := dlay.dualRBase + FP_MAX_Q * (8 * FP_L_W)
def dualMuBase : Nat := dlay.dualMuRowBase + FP_MAX_Q * (8 * FP_L_W)
def dualEb : Nat := dlay.dualMuBase + (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * (8 * FP_L_MU)
def locSave : Nat := dlay.dualEb + 8 * fpEnumWords
def locDBase : Nat := dlay.locSave + 64
def locMuBase : Nat := dlay.locDBase + FP_MAX_Q * (8 * FP_ENUM_L_W)
def sdEnd : Nat := dlay.db + 8 * sdExtraWords

def dualDAddr (r : Nat) : Nat := dlay.dualDBase + r * (8 * FP_L_W)
def dualMuAddr (i j : Nat) : Nat := dlay.dualMuBase + (i * (i - 1) / 2 + j) * (8 * FP_L_MU)
def dualSlot (idx : Nat) : Nat := dlay.dualTb + idx * (8 * FP_L_W)

theorem dualSb_eq : dlay.dualSb = dlay.db + 3216 := by
  simp only [dualSb, uBase, FP_MAX_Q]

theorem dualEb_eq : dlay.dualEb = dlay.dualSb + 8 * sdDualFPWords := by
  simp only [dualEb, dualMuBase, dualMuRowBase, dualRBase, dualDBase, dualBtmpBase, dualBBase,
    dualBStride, dualTb, sdDualFPWords]
  ring

theorem sdEnd_eq : dlay.sdEnd = dlay.dualEb + 8 * fpEnumWords + 8 * fpEnumLocExtraWords := by
  simp only [sdEnd, sdExtraWords, dualEb_eq, dualSb, uBase]
  ring

theorem sdEnd_eq_locSave : dlay.sdEnd = dlay.locSave + 8 * fpEnumLocExtraWords := by
  rw [dlay.sdEnd_eq]; rfl

theorem locArea_ok : BufOk regions dlay.locSave fpEnumLocExtraWords true := by
  have h := dlay.hsd_ok.sub (off := 82 + 2 * FP_MAX_Q + sdDualFPWords + fpEnumWords) (n := fpEnumLocExtraWords)
    (by unfold sdExtraWords; omega)
  rwa [show dlay.toEnumLayout.enumEnd + 8 * (82 + 2 * FP_MAX_Q + sdDualFPWords + fpEnumWords) = dlay.locSave by
    simp only [locSave]; rw [dlay.dualEb_eq]; simp [dualSb, uBase, db]; ring] at h

theorem locArea_lt_pow64 : dlay.locSave + 8 * fpEnumLocExtraWords < 2 ^ 64 := by
  rw [← dlay.sdEnd_eq_locSave]; exact lt_trans dlay.hsd_lt (by decide)

theorem db_ge_eb : dlay.eb + 8 * fpEnumWords = dlay.db :=
  dlay.enumEnd_eq.symm

theorem db_lt_pow63 : dlay.db + 656 < 2 ^ 63 := by
  have h := dlay.hsd_lt; unfold db; unfold sdExtraWords at h; omega

theorem db_lt_pow64 : dlay.db + 656 < 2 ^ 64 :=
  lt_trans dlay.db_lt_pow63 (by decide)

theorem sdEnd_lt_pow63 : dlay.sdEnd < 2 ^ 63 := dlay.hsd_lt

theorem sdEnd_lt_pow64 : dlay.sdEnd < 2 ^ 64 :=
  lt_trans dlay.hsd_lt (by decide)

theorem bBase_end_lt63 : dlay.bBase + k * dlay.bStride < 2 ^ 63 := by
  have h1 := dlay.hsd_lt
  have h2 := dlay.enumEnd_eq
  have h3 := dlay.sbEnd_eq
  simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
    FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h2 h3
  omega

theorem dbHdr82_ok : BufOk regions dlay.db 82 true :=
  dlay.hsd_ok.sub (off := 0) (n := 82) (by unfold sdExtraWords; omega)

theorem dbHdr_ok : BufOk regions dlay.db 62 true :=
  dlay.dbHdr82_ok.sub (off := 0) (n := 62) (by decide)

theorem uArr_ok : BufOk regions dlay.uBase (2 * FP_MAX_Q) true := by
  have h := dlay.hsd_ok.sub (off := 82) (n := 2 * FP_MAX_Q) (by unfold sdExtraWords; omega)
  rwa [show dlay.toEnumLayout.enumEnd + 8 * 82 = dlay.uBase by simp [uBase, db]] at h

theorem uAddr128_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (dlay.uAddr128 r) 2 true := by
  have h := dlay.uArr_ok.sub (off := 2 * r) (n := 2) (by omega)
  rwa [show dlay.uBase + 8 * (2 * r) = dlay.uAddr128 r by simp [uAddr128]; ring] at h

theorem dualFP_ok : BufOk regions dlay.dualSb sdDualFPWords true := by
  have h := dlay.hsd_ok.sub (off := 82 + 2 * FP_MAX_Q) (n := sdDualFPWords) (by unfold sdExtraWords; omega)
  rwa [show dlay.toEnumLayout.enumEnd + 8 * (82 + 2 * FP_MAX_Q) = dlay.dualSb by simp [dualSb, uBase, db]; ring] at h

theorem dualEnum_ok : BufOk regions dlay.dualEb fpEnumWords true := by
  have h := dlay.hsd_ok.sub (off := 82 + 2 * FP_MAX_Q + sdDualFPWords) (n := fpEnumWords)
    (by unfold sdExtraWords; omega)
  rwa [show dlay.toEnumLayout.enumEnd + 8 * (82 + 2 * FP_MAX_Q + sdDualFPWords) = dlay.dualEb by
    rw [dlay.dualEb_eq]; simp [dualSb, uBase, db]; ring] at h

/-- Universal embedded `FPLayout regions FP_MAX_Q 1 1` at `dualSb`, valid for EVERY `1 ≤ k ≤ FP_N`. -/
def dualFPLayout : FPLayout regions FP_MAX_Q 1 1 where
  inBase := dlay.eb
  outBase := dlay.eb + 8 * (1 + FP_MAX_Q * FP_MAX_Q)
  sb := dlay.dualSb
  hk1 := by decide
  hkN := by decide
  hinL1 := le_rfl
  hinLB := by decide
  houtL1 := le_rfl
  houtL_lt := by decide
  hin_ok := by
    have h := (dlay.henum_ok.sub (off := 1) (n := FP_MAX_Q * FP_MAX_Q * 1) (by decide)).toRead
    rwa [show dlay.toFPLayout.sbEnd + 8 * 1 = dlay.eb + 8 by rfl] at h
  hout_ok := by
    have h := dlay.henum_ok.sub (off := 1 + FP_MAX_Q * FP_MAX_Q) (n := FP_MAX_Q * 1) (by decide)
    exact h
  hsb_ok := dlay.dualFP_ok
  hsb_lt := by
    have h1 := dlay.hsd_lt
    unfold sdExtraWords sdDualFPWords at h1
    have h2 : dlay.dualSb = dlay.toEnumLayout.enumEnd + 8 * (82 + 2 * FP_MAX_Q) := by simp [dualSb, uBase, db]; ring
    omega
  hin_sb := by
    have he := dlay.enumEnd_eq
    have hge : 1 + FP_MAX_Q * FP_MAX_Q * 1 ≤ fpEnumWords := by decide
    have h2 : dlay.toEnumLayout.enumEnd ≤ dlay.dualSb := by simp [dualSb, uBase, db]; omega
    omega
  hout_sb := by
    have he := dlay.enumEnd_eq
    have hge : 1 + FP_MAX_Q * FP_MAX_Q + FP_MAX_Q * 1 ≤ fpEnumWords := by decide
    have h2 : dlay.toEnumLayout.enumEnd ≤ dlay.dualSb := by simp [dualSb, uBase, db]; omega
    omega
  hin_out := by omega

/-- Universal embedded `EnumLayout regions FP_MAX_Q 1 1` at `dualSb`, valid for EVERY `1 ≤ k ≤ FP_N`!
Uses `[dlay.eb + 8, ...)` as dummy `inBase`/`outBase` (never touched by `fp_enum_block`, which only touches `dualSb..sdEnd`). -/
def dualEnumLayout : EnumLayout regions FP_MAX_Q 1 1 where
  toFPLayout := dlay.dualFPLayout
  henum_ok := by
    have hEq : dlay.dualFPLayout.sbEnd = dlay.dualEb := by
      rw [FPLayout.sbEnd_eq, dlay.dualEb_eq]; rfl
    rw [hEq]; exact dlay.dualEnum_ok
  henum_lt := by
    have hEq : dlay.dualFPLayout.sbEnd = dlay.dualEb := by
      rw [FPLayout.sbEnd_eq, dlay.dualEb_eq]; rfl
    have hlt := dlay.sdEnd_lt_pow64
    rw [dlay.sdEnd_eq] at hlt
    rw [hEq]; omega

@[simp] theorem dualEnumLayout_sb : dlay.dualEnumLayout.sb = dlay.dualSb := rfl
@[simp] theorem dualEnumLayout_tb : dlay.dualEnumLayout.tb = dlay.dualTb := rfl
@[simp] theorem dualEnumLayout_bBase : dlay.dualEnumLayout.bBase = dlay.dualBBase := rfl
@[simp] theorem dualEnumLayout_bStride : dlay.dualEnumLayout.bStride = dlay.dualBStride := rfl
@[simp] theorem dualEnumLayout_btmpBase : dlay.dualEnumLayout.btmpBase = dlay.dualBtmpBase := rfl
@[simp] theorem dualEnumLayout_dBase : dlay.dualEnumLayout.dBase = dlay.dualDBase := rfl
@[simp] theorem dualEnumLayout_rBase : dlay.dualEnumLayout.rBase = dlay.dualRBase := rfl
@[simp] theorem dualEnumLayout_muRowBase : dlay.dualEnumLayout.muRowBase = dlay.dualMuRowBase := rfl
@[simp] theorem dualEnumLayout_muBase : dlay.dualEnumLayout.muBase = dlay.dualMuBase := rfl
@[simp] theorem dualEnumLayout_eb : dlay.dualEnumLayout.eb = dlay.dualEb := by
  change dlay.dualEnumLayout.toFPLayout.sbEnd = dlay.dualEb
  rw [FPLayout.sbEnd_eq, dlay.dualEb_eq]; rfl
@[simp] theorem dualEnumLayout_dAddr (r : Nat) : dlay.dualEnumLayout.dAddr r = dlay.dualDAddr r := rfl
@[simp] theorem dualEnumLayout_muAddr (i j : Nat) : dlay.dualEnumLayout.muAddr i j = dlay.dualMuAddr i j := rfl
@[simp] theorem dualEnumLayout_slot (idx : Nat) : dlay.dualEnumLayout.slot idx = dlay.dualSlot idx := rfl

theorem dualDAddr_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (dlay.dualDAddr r) FP_L_W true :=
  dlay.dualEnumLayout.dAddr_ok hr

theorem dualMuAddr_ok {i j : Nat} (hi : i < FP_MAX_Q) (hj : j < i) :
    BufOk regions (dlay.dualMuAddr i j) FP_L_MU true :=
  dlay.dualEnumLayout.muAddr_ok hi hj

theorem dualSlot_ok {idx w : Nat} (hw : idx + w ≤ 21) :
    BufOk regions (dlay.dualSlot idx) (w * FP_L_W) true :=
  dlay.dualEnumLayout.slot_ok hw

theorem dual_enumEnd_eq : dlay.dualEnumLayout.enumEnd = dlay.locSave := by
  rw [dlay.dualEnumLayout.enumEnd_eq, dlay.dualEnumLayout_eb]; rfl

theorem dual_enumEnd_le_sdEnd : dlay.dualEnumLayout.enumEnd ≤ dlay.sdEnd := by
  rw [dlay.dual_enumEnd_eq, dlay.sdEnd_eq_locSave]; omega

end FPSlideDualLayout

/-! ## Section 2: Write-Once Header (`SDPtrs`, `SDStatic`), Stack State (`HasSDStack`) & Mod Predicates -/

structure SDPtrs {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (s : State) : Prop where
  hpu   : rdW s (dlay.db + 64)  = BitVec.ofNat 64 dlay.uBase
  hpdsb : rdW s (dlay.db + 72)  = BitVec.ofNat 64 dlay.dualSb
  hpdd  : rdW s (dlay.db + 80)  = BitVec.ofNat 64 dlay.dualDBase
  hpdmu : rdW s (dlay.db + 88)  = BitVec.ofNat 64 dlay.dualMuBase
  hpdeb : rdW s (dlay.db + 96)  = BitVec.ofNat 64 dlay.dualEb
  hpeb0 : rdW s (dlay.db + 104) = BitVec.ofNat 64 dlay.eb
  hs0   : rdW s (dlay.db + 112) = BitVec.ofNat 64 k
  hs3   : rdW s (dlay.db + 120) = BitVec.ofNat 64 dlay.bBase
  hs4   : rdW s (dlay.db + 128) = BitVec.ofNat 64 dlay.btmpBase
  hs5   : rdW s (dlay.db + 136) = BitVec.ofNat 64 dlay.sb
  hs6   : rdW s (dlay.db + 144) = BitVec.ofNat 64 dlay.tb
  hs7   : rdW s (dlay.db + 152) = BitVec.ofNat 64 dlay.dBase
  hs8   : rdW s (dlay.db + 160) = BitVec.ofNat 64 dlay.rBase
  hs9   : rdW s (dlay.db + 168) = BitVec.ofNat 64 dlay.muRowBase
  hs10  : rdW s (dlay.db + 176) = BitVec.ofNat 64 dlay.muBase
  hs11  : rdW s (dlay.db + 184) = BitVec.ofNat 64 dlay.bStride

structure SDStatic {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (s : State) : Prop where
  hptrs  : SDPtrs dlay s
  hinL   : rdW s (dlay.sb + 96)  = BitVec.ofNat 64 inL
  houtL  : rdW s (dlay.sb + 104) = BitVec.ofNat 64 outL
  hinB   : rdW s (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase
  houtB  : rdW s (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase
  htone  : getS s (dlay.slot 20) FP_L_W = 1
  hdtone : getS s (dlay.dualSlot 20) FP_L_W = 1

/-- Only the five frame dirty flag words `F[0].dirty .. F[4].dirty`. -/
def DirtyMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (a : Nat) : Prop :=
  a = dlay.frameDirty 0 ∨ a = dlay.frameDirty 1 ∨ a = dlay.frameDirty 2 ∨
  a = dlay.frameDirty 3 ∨ a = dlay.frameDirty 4

/-- Full working memory touched during `FP-SlideDual-144` execution (after init, before writing output). -/
def SDLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (a : Nat) : Prop :=
  InRange a dlay.sb (dlay.sb + 96) ∨
  InRange a (dlay.sb + 128) (dlay.slot 20) ∨
  InRange a dlay.bBase (dlay.db + 64) ∨
  InRange a (dlay.db + 192) (dlay.dualSlot 20) ∨
  InRange a dlay.dualBBase dlay.sdEnd

/-- Boundary triplet `(base, cut, stop)` of an active `SlideDual` stack frame. -/
structure SDBoundaries where
  base : Nat
  cut  : Nat
  stop : Nat
  h_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63

/-- Boundary predicate for dirty-tracking of a `SlideDual` frame `fr`:
either an explicit boundary `{base, cut, stop}`, or (for `FullSD` frames with `cut = 2047`)
any interior index `base < idx < stop`. -/
def IsFrameBd (fr : SDBoundaries) (idx : Nat) : Prop :=
  idx = fr.base ∨ idx = fr.cut ∨ idx = fr.stop ∨ (fr.cut = 2047 ∧ fr.base < idx ∧ idx < fr.stop)

instance (fr : SDBoundaries) (idx : Nat) : Decidable (IsFrameBd fr idx) := by
  unfold IsFrameBd; infer_instance

/-- Active `SlideDual` frame stack descriptor (depth `sp ≤ 5`) in memory at `db + 192` and `F[0..sp-1]`. -/
structure HasSDStack {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (sp : Nat) (frs : Fin 5 → SDBoundaries) (s : State) : Prop where
  hsp_le : sp ≤ 5
  hsp_w  : rdW s (dlay.db + 192) = BitVec.ofNat 64 sp
  hbase  : ∀ slot : Fin 5, slot.val < sp → rdW s (dlay.frameAddr slot.val + 16) = BitVec.ofNat 64 (frs slot).base
  hstop  : ∀ slot : Fin 5, slot.val < sp → rdW s (dlay.frameAddr slot.val + 24) = BitVec.ofNat 64 (frs slot).stop
  hcut   : ∀ slot : Fin 5, slot.val < sp → rdW s (dlay.frameAddr slot.val + 40) = BitVec.ofNat 64 (frs slot).cut

theorem dirtyMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat} (h : DirtyMod dlay a) :
    SDLoopMod dlay a := by
  have hord : dlay.db + 656 ≤ dlay.dualSlot 20 := by
    simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb,
      FPSlideDualLayout.uBase]; omega
  unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr at h
  unfold SDLoopMod InRange
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

theorem sdStatic_of_loopMod {regions : MemoryRegions} {k inL outL : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s s' : State}
    (hst : SDStatic dlay s) (hmem : MemExcept s s' (SDLoopMod dlay)) :
    SDStatic dlay s' := by
  have hord : dlay.sb + 128 ≤ dlay.slot 20 ∧ dlay.slot 20 + 8 * FP_L_W = dlay.bBase ∧
      dlay.bBase ≤ dlay.db ∧ dlay.db + 656 = dlay.uBase ∧
      dlay.uBase ≤ dlay.dualSb ∧ dlay.dualSb + 256 ≤ dlay.dualSlot 20 ∧
      dlay.dualSlot 20 + 8 * FP_L_W = dlay.dualBBase ∧ dlay.dualBBase ≤ dlay.sdEnd := by
    have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq; have h3 := dlay.dualEb_eq; have h4 := dlay.sdEnd_eq
    have hb_eb : dlay.bBase ≤ dlay.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase]; omega
    have hdb_end : dlay.dualBBase ≤ dlay.dualEb := by
      simp only [FPSlideDualLayout.dualEb, FPSlideDualLayout.dualMuBase, FPSlideDualLayout.dualMuRowBase,
        FPSlideDualLayout.dualRBase, FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase]; omega
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPLayout.slot, FPLayout.bBase]; ring,
            by change dlay.bBase ≤ dlay.toEnumLayout.enumEnd; omega,
            rfl,
            by simp only [FPSlideDualLayout.dualSb]; omega,
            by simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb]; omega,
            by simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualBBase]; ring,
            by omega⟩
  have hlt := dlay.sdEnd_lt_pow64
  have hdisj_io : ∀ a, dlay.sb + 96 ≤ a → a < dlay.sb + 128 → ¬ SDLoopMod dlay a := fun a h1 h2 hm => by
    unfold SDLoopMod InRange at hm; rcases hm with h|h|h|h|h <;> omega
  have hdisj_hdr : ∀ a, dlay.db + 64 ≤ a → a < dlay.db + 192 → ¬ SDLoopMod dlay a := fun a h1 h2 hm => by
    unfold SDLoopMod InRange at hm; rcases hm with h|h|h|h|h <;> omega
  have hdisj_t1 : ∀ i < FP_L_W, ¬ SDLoopMod dlay (dlay.slot 20 + 8 * i) := fun i hi hm => by
    unfold SDLoopMod InRange at hm; rcases hm with h|h|h|h|h <;> omega
  have hdisj_dt1 : ∀ i < FP_L_W, ¬ SDLoopMod dlay (dlay.dualSlot 20 + 8 * i) := fun i hi hm => by
    unfold SDLoopMod InRange at hm; rcases hm with h|h|h|h|h <;> omega
  exact {
    hptrs := {
      hpu   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpu
      hpdsb := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpdsb
      hpdd  := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpdd
      hpdmu := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpdmu
      hpdeb := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpdeb
      hpeb0 := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpeb0
      hs0   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs0
      hs3   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs3
      hs4   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs4
      hs5   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs5
      hs6   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs6
      hs7   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs7
      hs8   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs8
      hs9   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs9
      hs10  := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs10
      hs11  := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs11
    }
    hinL   := (hmem _ (by omega) (hdisj_io _ (by omega) (by omega))).trans hst.hinL
    houtL  := (hmem _ (by omega) (hdisj_io _ (by omega) (by omega))).trans hst.houtL
    hinB   := (hmem _ (by omega) (hdisj_io _ (by omega) (by omega))).trans hst.hinB
    houtB  := (hmem _ (by omega) (hdisj_io _ (by omega) (by omega))).trans hst.houtB
    htone  := (getS_congr fun i hi => hmem _ (by omega) (hdisj_t1 i hi)).trans hst.htone
    hdtone := (getS_congr fun i hi => hmem _ (by omega) (hdisj_dt1 i hi)).trans hst.hdtone
  }

theorem enumAllMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat}
    (h : EnumAllMod dlay.toEnumLayout a) : SDLoopMod dlay a := by
  have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq
  have hord : dlay.sb + 240 < dlay.slot 20 ∧ dlay.sb + 248 < dlay.slot 20 ∧
      dlay.bBase ≤ dlay.eb ∧ dlay.toEnumLayout.enumEnd = dlay.db := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
                FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega,
            rfl⟩
  unfold EnumAllMod EnumScratchMod InRange at h
  unfold SDLoopMod InRange
  rcases h with (h|h|h|h)|h|h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by simp only [FPLayout.tb] at h; omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

theorem dualEnumAllMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat}
    (h : EnumAllMod dlay.dualEnumLayout a) : SDLoopMod dlay a := by
  have hle_end := dlay.dual_enumEnd_le_sdEnd
  have h1 : dlay.db + 192 ≤ dlay.dualSb := by simp only [FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase]; omega
  have h2 : dlay.dualTb = dlay.dualSb + 256 := rfl
  have h3 : dlay.dualSb + 256 ≤ dlay.dualSlot 20 := by
    simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb]; omega
  have h4 : dlay.dualBBase ≤ dlay.dualEb := by
    simp only [FPSlideDualLayout.dualEb, FPSlideDualLayout.dualMuBase, FPSlideDualLayout.dualMuRowBase,
      FPSlideDualLayout.dualRBase, FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase]; omega
  unfold EnumAllMod EnumScratchMod InRange at h
  simp only [FPSlideDualLayout.dualEnumLayout_sb, FPSlideDualLayout.dualEnumLayout_tb,
    FPSlideDualLayout.dualEnumLayout_slot, FPSlideDualLayout.dualEnumLayout_eb] at h
  unfold SDLoopMod InRange
  rcases h with (h|h|h|h)|h|h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

/-! ## Section 3: Reusable RV64IM Stepping Helpers -/

theorem step_neg_int_ex {regions : MemoryRegions} {s : State} {idx : Nat} {x : Int}
    {rd rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd .x0 rs2)))
    (hrs2 : s.getReg rs2 = BitVec.ofInt 64 x) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofInt 64 (-x) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hneg : (0#64 : BitVec 64) - BitVec.ofInt 64 x = BitVec.ofInt 64 (-x) := by
    rw [BitVec.zero_sub, BitVec.ofInt_neg]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofInt 64 (-x))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, hrs2, hneg]) hrd
  simpa only [instructionCycles] using h

theorem step_sub_int_ex {regions : MemoryRegions} {s : State} {idx : Nat} {x y : Int}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofInt 64 x) (hrs2 : s.getReg rs2 = BitVec.ofInt 64 y)
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofInt 64 (x - y) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsub : BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) := by
    rw [sub_eq_add_neg (a := x), BitVec.ofInt_add, BitVec.ofInt_neg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg]
    have hx := (BitVec.ofInt 64 x).isLt; have hy := (BitVec.ofInt 64 y).isLt
    omega
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofInt 64 (x - y))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2, hsub]) hrd
  simpa only [instructionCycles] using h

theorem step_mul_int_ex {regions : MemoryRegions} {s : State} {idx : Nat} {x y : Int}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofInt 64 x) (hrs2 : s.getReg rs2 = BitVec.ofInt 64 y)
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 2 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofInt 64 (x * y) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofInt 64 (x * y))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2, ← BitVec.ofInt_mul]) hrd
  simpa only [instructionCycles] using h

theorem bv64_add_sext12_neg_nat {a off : Nat} (hoff0 : 0 < off) (hoff : off ≤ 2048)
    (hle : off ≤ a) (halt : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 (4096 - off)) = BitVec.ofNat 64 (a - off) := by
  have hse : (signExtend12 (BitVec.ofNat 12 (4096 - off))).toNat = 2 ^ 64 - off := by
    have hmsb : (BitVec.ofNat 12 (4096 - off)).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend12, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq halt, bv64_toNat_eq (by omega), hse]
  omega

theorem step_addi_neg_nat_ex {regions : MemoryRegions} {s : State} {idx a off : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrd : rd ≠ .x0)
    (himm : imm = BitVec.ofNat 12 (4096 - off))
    (hoff0 : 0 < off) (hoff : off ≤ 2048) (hle : off ≤ a) (halt : a < 2 ^ 64) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a - off) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a - off))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, himm, bv64_add_sext12_neg_nat hoff0 hoff hle halt]) hrd
  simpa only [instructionCycles] using h

theorem bv64_xor_slt_zero_iff {x y : Int}
    (hxlo : -(2 ^ 63 : Int) ≤ x) (hxhi : x < 2 ^ 63)
    (hylo : -(2 ^ 63 : Int) ≤ y) (hyhi : y < 2 ^ 63) :
    BitVec.slt (BitVec.ofInt 64 x ^^^ BitVec.ofInt 64 y) 0#64 = true ↔
      (x < 0 ∧ 0 ≤ y) ∨ (0 ≤ x ∧ y < 0) := by
  have hslt : ∀ v : BitVec 64, BitVec.slt v 0#64 = v.msb := fun v => by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.msb_eq_toInt]
    simp
  rw [hslt, BitVec.msb_xor, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt,
      bv64_toInt_ofInt hxlo hxhi, bv64_toInt_ofInt hylo hyhi]
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [hx, hy] <;> omega

theorem bv64_ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem bv64_slt_of_nat_lt63_sd {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, ← bv64_ofInt_natCast, ← bv64_ofInt_natCast,
      bv64_toInt_ofInt (by omega) (by omega), bv64_toInt_ofInt (by omega) (by omega)]
  exact Int.ofNat_lt

theorem step_bge_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 off)))
    (hcond : (¬ BitVec.slt (s.getReg rs1) (s.getReg rs2) ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (BitVec.slt (s.getReg rs1) (s.getReg rs2) ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨hnt, hpc'⟩ | ⟨ht, rfl⟩
  · simp [hnt, hpc, hpc']
  · simp only [ht, Bool.true_eq_false, ↓reduceIte, hpc]; exact congrArg (MachineState.setPC s) (pc_add4 (idx := idx))

theorem step_blt_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)))
    (hcond : (BitVec.slt (s.getReg rs1) (s.getReg rs2) ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (¬ BitVec.slt (s.getReg rs1) (s.getReg rs2) ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨ht, hpc'⟩ | ⟨hnt, rfl⟩
  · simp [ht, hpc, hpc']
  · simp only [hnt, ↓reduceIte, hpc]; exact congrArg (MachineState.setPC s) (pc_add4 (idx := idx))

theorem step_beq_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)))
    (hcond : (s.getReg rs1 = s.getReg rs2 ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (s.getReg rs1 ≠ s.getReg rs2 ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨heq, hpc'⟩ | ⟨hne, rfl⟩
  · simp only [heq, beq_self_eq_true, ite_true, hpc, hpc']
  · simp only [beq_iff_eq, hne, ite_false, hpc, pc_add4]

theorem step_bne_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 off)))
    (hcond : (s.getReg rs1 ≠ s.getReg rs2 ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (s.getReg rs1 = s.getReg rs2 ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨hne, hpc'⟩ | ⟨heq, rfl⟩
  · simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ite_true, hpc, hpc']
  · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ite_false, hpc, pc_add4]

theorem step_bltu_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 off)))
    (hcond : (BitVec.ult (s.getReg rs1) (s.getReg rs2) = true ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (BitVec.ult (s.getReg rs1) (s.getReg rs2) = false ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨ht, hpc'⟩ | ⟨hf, rfl⟩
  · simp [ht, hpc, hpc']
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, hpc]; exact congrArg (MachineState.setPC s) (pc_add4 (idx := idx))

theorem step_or_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} {v1 v2 : BitVec 64}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = v1) (hrs2 : s.getReg rs2 = v2) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (v1 ||| v2) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := v1 ||| v2)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2]) hrd
  simpa only [instructionCycles] using h

theorem step_sub_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} {v1 v2 : BitVec 64}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = v1) (hrs2 : s.getReg rs2 = v2) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = v1 - v2 ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := v1 - v2)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2]) hrd
  simpa only [instructionCycles] using h

theorem step_addi_neg1_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {v : BitVec 64}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 (4095 : BitVec 12))))
    (hrs1 : s.getReg rs1 = v) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = v + signExtend12 (4095 : BitVec 12) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := v + signExtend12 (4095 : BitVec 12))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1]) hrd
  simpa only [instructionCycles] using h

theorem step_slli_nat_ex {regions : MemoryRegions} {s : State} {idx a sh : Nat}
    {rd rs1 : Reg} {shbv : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 shbv)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a)
    (hsh : shbv = BitVec.ofNat 6 sh) (hsh_lt : sh < 64)
    (hfit : a * 2 ^ sh < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a * 2 ^ sh) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have ha_lt : a < 2 ^ 64 := by
    have : 1 ≤ 2 ^ sh := Nat.one_le_pow sh 2 (by decide)
    nlinarith
  have hval : BitVec.ofNat 64 a <<< shbv.toNat = BitVec.ofNat 64 (a * 2 ^ sh) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt ha_lt, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hfit]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a * 2 ^ sh))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hval]) hrd
  simpa only [instructionCycles] using h

theorem step_slli4_nat_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (4 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 60) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (16 * a) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_slli_nat_ex (regions := regions) (sh := 4) hidx hpc hdec hrs1 rfl (by decide) (by omega) hrd
  simpa only [show a * 2 ^ 4 = 16 * a by ring] using h

theorem step_srli_nat_ex {regions : MemoryRegions} {s : State} {idx a sh : Nat}
    {rd rs1 : Reg} {shbv : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 shbv)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a)
    (hsh : shbv = BitVec.ofNat 6 sh) (hsh_lt : sh < 64) (ha : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a / 2 ^ sh) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hval : BitVec.ofNat 64 a >>> shbv.toNat = BitVec.ofNat 64 (a / 2 ^ sh) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a / 2 ^ sh))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hval]) hrd
  simpa only [instructionCycles] using h

theorem step_sltu_nz_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs2 : Reg} {v : BitVec 64}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLTU rd .x0 rs2)))
    (hrs2 : s.getReg rs2 = v) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (if v = 0#64 then 0 else 1) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hval : (if BitVec.ult 0#64 v then (1 : Word) else (0 : Word)) = BitVec.ofNat 64 (if v = 0#64 then 0 else 1) := by
    by_cases hv : v = 0#64
    · subst hv; rfl
    · have hpos : 0 < v.toNat := by
        by_contra hc; exact hv (BitVec.eq_of_toNat_eq (by simp; omega))
      have hult : BitVec.ult 0#64 v = true := by
        rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_zero]; exact hpos
      simp [hv, hult]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (if v = 0#64 then 0 else 1))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, hrs2, hval]) hrd
  simpa only [instructionCycles] using h

/-- Step `JALR x0, rs1, 0` (indirect return through any register `rs1`). -/
theorem step_jalr_reg_ex {regions : MemoryRegions} {s : State} {idx target : Nat} {rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JALR .x0 rs1 (0 : BitVec 12))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 (4096 + 4 * target))
    (htgt : 4096 + 4 * target < 2 ^ 64) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨execInstrBr s (.JALR .x0 rs1 (0 : BitVec 12)),
    step_pure hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩,
    ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hrs1, pc_ret_val htgt]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · intro r; dsimp only [execInstrBr]; rw [getReg_setPC]; cases r <;> rfl

theorem step_mu_tri_addr_ex {regions : MemoryRegions} {s : State} {idx i j base : Nat}
    {rd ri rj tmp base_reg : Reg} {immLmu : BitVec 12}
    (hidx : idx + 7 < 2 ^ 40)
    (hi1 : 0 < i) (hi_lt : i < 2 ^ 20)
    (hLmu_lt : 8 * FP_L_MU < 2048) (himm : immLmu = BitVec.ofNat 12 (8 * FP_L_MU))
    (hrd : rd ≠ .x0) (htmp : tmp ≠ .x0)
    (hneq1 : tmp ≠ ri) (hneq2 : tmp ≠ rj) (hneq3 : tmp ≠ rd)
    (hneq4 : rd ≠ base_reg) (hneq5 : tmp ≠ base_reg)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hri : s.getReg ri = BitVec.ofNat 64 i)
    (hrj : s.getReg rj = BitVec.ofNat 64 j)
    (hbase : s.getReg base_reg = BitVec.ofNat 64 base)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI tmp ri (4095 : BitVec 12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL tmp ri tmp)))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SRLI tmp tmp (1 : BitVec 6))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.ADD tmp tmp rj)))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.ADDI rd .x0 immLmu)))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.MUL tmp tmp rd)))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.ADD rd base_reg tmp))) :
    ∃ s' : State, GuardedRunsLe regions s s' 9 9 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 7)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (base + (i * (i - 1) / 2 + j) * (8 * FP_L_MU)) ∧
      (∀ r, r ≠ rd → r ≠ tmp → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, htmp1, hr1⟩ := step_addi_neg1_ex (idx := idx) (by omega) hpc hd0
    hri hi1 (by omega) htmp
  obtain ⟨s2, r2, hpc2, hm2, htmp2, hr2⟩ := step_mul_nat_ex (idx := idx + 1) (by omega) hpc1 hd1
    ((hr1 ri hneq1.symm).trans hri) htmp1 htmp
  obtain ⟨s3, r3, hpc3, hm3, htmp3, hr3⟩ := step_srli1_nat_ex (idx := idx + 2) (by omega) hpc2 hd2
    htmp2 (by
      have h1 : i * (i - 1) ≤ i * i := Nat.mul_le_mul_left i (Nat.sub_le i 1)
      have h2 : i * i < 2 ^ 20 * 2 ^ 20 := Nat.mul_lt_mul'' hi_lt hi_lt
      omega) htmp
  obtain ⟨s4, r4, hpc4, hm4, htmp4, hr4⟩ := step_add_nat_ex (idx := idx + 3) (by omega) hpc3 hd3
    htmp3 ((hr3 rj hneq2.symm).trans ((hr2 rj hneq2.symm).trans ((hr1 rj hneq2.symm).trans hrj))) htmp
  obtain ⟨s5, r5, hpc5, hm5, hrd5, hr5⟩ := step_li_nat_ex (idx := idx + 4) (by omega) hpc4 hd4
    hrd himm hLmu_lt
  obtain ⟨s6, r6, hpc6, hm6, htmp6, hr6⟩ := step_mul_nat_ex (idx := idx + 5) (by omega) hpc5 hd5
    ((hr5 tmp hneq3).trans htmp4) hrd5 htmp
  obtain ⟨s7, r7, hpc7, hm7, hrd7, hr7⟩ := step_add_nat_ex (idx := idx + 6) (by omega) hpc6 hd6
    ((hr6 base_reg hneq5.symm).trans ((hr5 base_reg hneq4.symm).trans
      ((hr4 base_reg hneq5.symm).trans ((hr3 base_reg hneq5.symm).trans
        ((hr2 base_reg hneq5.symm).trans ((hr1 base_reg hneq5.symm).trans hbase)))))) htmp6 hrd
  refine ⟨s7, ?_, hpc7,
    hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
    hrd7, fun r h1 h2 => ?_⟩
  · exact (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega)
  · exact (hr7 r h1).trans ((hr6 r h2).trans ((hr5 r h1).trans
      ((hr4 r h2).trans ((hr3 r h2).trans ((hr2 r h2).trans (hr1 r h2))))))

/-! ## Section 4: Verified `lbl_load_db`, `lbl_load_fp`, `lbl_mark_dirty`, `lbl_hook_fl_swap` -/

/-- Execute `lbl_load_db` (`PC 1907..1919`, 16 cycles): computes `x5 = dlay.db`, returns via `x3`. -/
theorem run_load_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {ret : Nat} {s : State}
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_load_db))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs dlay.toFPLayout s) :
    ∃ s' : State, GuardedRunsLe regions s s' 16 16 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      s'.mem = s.mem ∧
      FPRegs dlay.toFPLayout s' ∧
      s'.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → s'.getReg r = s.getReg r) := by
  have hk1 := dlay.hk1; have hkN := dlay.hkN
  have hk_lt64 : k < 2 ^ 64 := lt_of_le_of_lt hkN (by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_addi_neg1_ex (regions := regions) (idx := 1907) (by omega) hpc dec_1907
    hregs.hx8 (by omega) hk_lt64 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 1908) (by omega) hpc1 dec_1908
    ((hr1 .x8 (by decide)).trans hregs.hx8) hx6_1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_srli1_nat_ex (idx := 1909) (by omega) hpc2 dec_1909
    hx6_2 (by
      have h1 : k * (k - 1) ≤ FP_N * FP_N := Nat.mul_le_mul hkN (by omega)
      have h2 : FP_N * FP_N < 2 ^ 40 := by decide
      omega) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_li_nat_ex (idx := 1910) (rd := .x5) (rd_nat := 8 * FP_L_MU)
    (by omega) hpc3 dec_1910 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (idx := 1911) (by omega) hpc4 dec_1911
    ((hr4 .x6 (by decide)).trans hx6_3) hx5_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (idx := 1912) (by omega) hpc5 dec_1912
    ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
      ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26))))) hx6_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_li_nat_ex (idx := 1913) (rd := .x6) (rd_nat := 2 * FP_MAX_Q + 3)
    (by omega) hpc6 dec_1913 (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_mul_nat_ex (idx := 1914) (by omega) hpc7 dec_1914
    hx6_7 ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans
      ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans
        ((hr1 .x18 (by decide)).trans hregs.hx18))))))) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_add_nat_ex (idx := 1915) (by omega) hpc8 dec_1915
    ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6)) hx6_8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_li_nat_ex (idx := 1916) (rd := .x6) (rd_nat := 16 + 7 * FP_MAX_Q)
    (by omega) hpc9 dec_1916 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_slli3_nat_ex (idx := 1917) (by omega) hpc10 dec_1917
    hx6_10 (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_add_nat_ex (idx := 1918) (by omega) hpc11 dec_1918
    ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans hx5_9)) hx6_11 (by decide)
  have hpres : ∀ r, r ≠ .x5 → r ≠ .x6 → s12.getReg r = s.getReg r := fun r h5 h6 =>
    (hr12 r h5).trans ((hr11 r h6).trans ((hr10 r h6).trans ((hr9 r h5).trans ((hr8 r h6).trans ((hr7 r h6).trans
      ((hr6 r h5).trans ((hr5 r h6).trans ((hr4 r h5).trans ((hr3 r h6).trans
        ((hr2 r h6).trans (hr1 r h6)))))))))))
  obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_jalr_reg_ex (idx := 1919) (target := ret) (rs1 := .x3)
    (by omega) hpc12 dec_1919 ((hpres .x3 (by decide) (by decide)).trans hx3) hret
  have hdb_eq : dlay.muBase + k * (k - 1) / 2 * (8 * FP_L_MU) +
      (2 * FP_MAX_Q + 3) * (8 * FP_L_W) + 8 * (16 + 7 * FP_MAX_Q) = dlay.db := by
    rw [← dlay.db_ge_eb]
    simp only [EnumLayout.eb, FPLayout.sbEnd, fpEnumWords, fpEnumWordsBase, FP_MAX_Q]
    ring
  rw [hdb_eq] at hx5_12
  have hpres13 : ∀ r, r ≠ .x5 → r ≠ .x6 → s13.getReg r = s.getReg r := fun r h5 h6 =>
    (hr13 r).trans (hpres r h5 h6)
  have hregs13 : FPRegs dlay.toFPLayout s13 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hpres13 r hne.1 hne.2) hregs
  refine ⟨s13, ?_, hpc13,
    hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))),
    hregs13, (hr13 .x5).trans hx5_12, hpres13⟩
  exact (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
    (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
    (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
    (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
    (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)

/-- Convenience wrapper for `JAL x3, lbl_load_db` (`17` cycles). -/
theorem call_load_db {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {idx : Nat} {off : BitVec 21} {s : State}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL .x3 off)))
    (hoff : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * lbl_load_db))
    (hregs : FPRegs dlay.toFPLayout s) :
    ∃ s' : State, GuardedRunsLe regions s s' 17 17 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      FPRegs dlay.toFPLayout s' ∧
      s'.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
      (∀ r, r ≠ .x3 → r ≠ .x5 → r ≠ .x6 → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx3_1, hr1⟩ := step_jal_ex (regions := regions) (s := s)
    (idx := idx) (target := lbl_load_db) (rd := .x3) hidx hpc hdec hoff (by decide)
  have hregs1 : FPRegs dlay.toFPLayout s1 :=
    FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
  obtain ⟨s2, r2, hpc2, hm2, hregs2, hx5_2, hr2⟩ := run_load_db dlay (ret := idx + 1) (by omega) hpc1 hx3_1 hregs1
  exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo r2).mono (by omega) (by omega),
    hpc2, hm2.trans hm1, hregs2, hx5_2, fun r h3 h5 h6 => (hr2 r h5 h6).trans (hr1 r h3)⟩

/-- Execute `lbl_load_fp` (`PC 1920..1938`, 23 cycles): computes `x5 = dlay.db`, `x6 = dlay.frameAddr (sp - 1)`. -/
theorem run_load_fp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {ret sp : Nat} {s : State}
    (hret : 4096 + 4 * ret < 2 ^ 64) (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 5)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_load_fp))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs dlay.toFPLayout s)
    (hsp_w : rdW s (dlay.db + 192) = BitVec.ofNat 64 sp) :
    ∃ s' : State, GuardedRunsLe regions s s' 23 23 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      s'.mem = s.mem ∧
      FPRegs dlay.toFPLayout s' ∧
      s'.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
      s'.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr (sp - 1)) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) := by
  have hk1 := dlay.hk1; have hkN := dlay.hkN
  have hk_lt64 : k < 2 ^ 64 := lt_of_le_of_lt hkN (by decide)
  have hsp_r := dlay.dbHdr82_ok.toRead.word (show 24 < 82 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_addi_neg1_ex (regions := regions) (idx := 1920) (by omega) hpc dec_1920
    hregs.hx8 (by omega) hk_lt64 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (regions := regions) (idx := 1921) (by omega) hpc1 dec_1921
    ((hr1 .x8 (by decide)).trans hregs.hx8) hx6_1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_srli1_nat_ex (regions := regions) (idx := 1922) (by omega) hpc2 dec_1922
    hx6_2 (by
      have h1 : k * (k - 1) ≤ FP_N * FP_N := Nat.mul_le_mul hkN (by omega)
      have h2 : FP_N * FP_N < 2 ^ 40 := by decide
      omega) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_li_nat_ex (regions := regions) (idx := 1923) (rd := .x5) (rd_nat := 8 * FP_L_MU)
    (by omega) hpc3 dec_1923 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (regions := regions) (idx := 1924) (by omega) hpc4 dec_1924
    ((hr4 .x6 (by decide)).trans hx6_3) hx5_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (regions := regions) (idx := 1925) (by omega) hpc5 dec_1925
    ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
      ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26))))) hx6_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 1926) (rd := .x6) (rd_nat := 2 * FP_MAX_Q + 3)
    (by omega) hpc6 dec_1926 (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_mul_nat_ex (regions := regions) (idx := 1927) (by omega) hpc7 dec_1927
    hx6_7 ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans
      ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans
        ((hr1 .x18 (by decide)).trans hregs.hx18))))))) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_add_nat_ex (regions := regions) (idx := 1928) (by omega) hpc8 dec_1928
    ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6)) hx6_8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_li_nat_ex (regions := regions) (idx := 1929) (rd := .x6) (rd_nat := 16 + 7 * FP_MAX_Q)
    (by omega) hpc9 dec_1929 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_slli3_nat_ex (regions := regions) (idx := 1930) (by omega) hpc10 dec_1930
    hx6_10 (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_add_nat_ex (regions := regions) (idx := 1931) (by omega) hpc11 dec_1931
    ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans hx5_9)) hx6_11 (by decide)
  have hdb_eq : dlay.muBase + k * (k - 1) / 2 * (8 * FP_L_MU) +
      (2 * FP_MAX_Q + 3) * (8 * FP_L_W) + 8 * (16 + 7 * FP_MAX_Q) = dlay.db := by
    rw [← dlay.db_ge_eb]; simp only [EnumLayout.eb, FPLayout.sbEnd, fpEnumWords, fpEnumWordsBase, FP_MAX_Q]; ring
  rw [hdb_eq] at hx5_12
  have hm12_s : s12.mem = s.mem :=
    hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
  obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ := step_ld_ex (regions := regions) (s := s12)
    (idx := 1932) (addr := dlay.db + 192) (by omega) hpc12 dec_1932
    (by rw [hx5_12, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)])
    hsp_r.1 hsp_r.2.1 hsp_r.2.2 (by decide)
  have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 sp := by rw [hx6_13, rdW_of_mem_eq hm12_s, hsp_w]
  obtain ⟨s14, r14, hpc14, hm14, hx6_14, hr14⟩ := step_addi_neg1_ex (idx := 1933) (by omega) hpc13 dec_1933
    hx6_13v hsp1 (by omega) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_li_nat_ex (idx := 1934) (rd := .x7) (rd_nat := 80)
    (by omega) hpc14 dec_1934 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx6_16, hr16⟩ := step_mul_nat_ex (idx := 1935) (by omega) hpc15 dec_1935
    ((hr15 .x6 (by decide)).trans hx6_14) hx7_15 (by decide)
  have hx5_16 : s16.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans hx5_12)))
  obtain ⟨s17, r17, hpc17, hm17, hx6_17, hr17⟩ := step_add_nat_ex (idx := 1936) (by omega) hpc16 dec_1936
    hx5_16 hx6_16 (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx6_18, hr18⟩ := step_addi_nat_ex (idx := 1937) (rd := .x6) (off := 256)
    (by omega) hpc17 dec_1937 hx6_17 (by decide) (by decide) (by decide)
  have hfp_eq : dlay.db + (sp - 1) * 80 + 256 = dlay.frameAddr (sp - 1) := by
    unfold FPSlideDualLayout.frameAddr; ring
  rw [hfp_eq] at hx6_18
  have hpres : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s18.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr18 r h6).trans ((hr17 r h6).trans ((hr16 r h6).trans ((hr15 r h7).trans ((hr14 r h6).trans ((hr13 r h6).trans
      ((hr12 r h5).trans ((hr11 r h6).trans ((hr10 r h6).trans ((hr9 r h5).trans ((hr8 r h6).trans ((hr7 r h6).trans
        ((hr6 r h5).trans ((hr5 r h6).trans ((hr4 r h5).trans ((hr3 r h6).trans
          ((hr2 r h6).trans (hr1 r h6)))))))))))))))))
  obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_jalr_reg_ex (idx := 1938) (target := ret) (rs1 := .x3)
    (by omega) hpc18 dec_1938 ((hpres .x3 (by decide) (by decide) (by decide)).trans hx3) hret
  have hpres19 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s19.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr19 r).trans (hpres r h5 h6 h7)
  have hregs19 : FPRegs dlay.toFPLayout s19 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hpres19 r hne.1 hne.2.1 hne.2.2) hregs
  have hx5_19 : s19.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hr19 .x5).trans ((hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans hx5_16))
  refine ⟨s19, ?_, hpc19,
    hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans hm12_s)))))),
    hregs19, hx5_19, (hr19 .x6).trans hx6_18, hpres19⟩
  have ha := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
    (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
    (GuardedRunsLe.of_exact r9))
  have hb := ((((((((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo
    (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
    (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
    (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
    (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19))
  exact (ha.thenDo hb).mono (by omega) (by omega)

/-- Convenience wrapper for `JAL x3, lbl_load_fp` (`24` cycles). -/
theorem call_load_fp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {idx sp : Nat} {off : BitVec 21} {s : State}
    (hidx : idx < 2 ^ 40) (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 5)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL .x3 off)))
    (hoff : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * lbl_load_fp))
    (hregs : FPRegs dlay.toFPLayout s)
    (hsp_w : rdW s (dlay.db + 192) = BitVec.ofNat 64 sp) :
    ∃ s' : State, GuardedRunsLe regions s s' 24 24 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      FPRegs dlay.toFPLayout s' ∧
      s'.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
      s'.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr (sp - 1)) ∧
      (∀ r, r ≠ .x3 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx3_1, hr1⟩ := step_jal_ex (regions := regions) (s := s)
    (idx := idx) (target := lbl_load_fp) (rd := .x3) hidx hpc hdec hoff (by decide)
  have hregs1 : FPRegs dlay.toFPLayout s1 :=
    FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
  obtain ⟨s2, r2, hpc2, hm2, hregs2, hx5_2, hx6_2, hr2⟩ :=
    run_load_fp dlay (ret := idx + 1) (by omega) hsp1 hsp2 hpc1 hx3_1 hregs1 (by rw [rdW_of_mem_eq hm1]; exact hsp_w)
  exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo r2).mono (by omega) (by omega),
    hpc2, hm2.trans hm1, hregs2, hx5_2, hx6_2, fun r h3 h5 h6 h7 => (hr2 r h5 h6 h7).trans (hr1 r h3)⟩

/-- Helper: one iteration of `lbl_mark_dirty` loop (`1942..1953` + `4042..4051` → `1942`, `≤ 22` cycles) at slot `slot < sp`. -/
private theorem run_md_iter {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {sp slot idx : Nat}
    {frs : Fin 5 → SDBoundaries} {s : State}
    (hsp_le : sp ≤ 5) (hslot : slot < sp) (hidx_lt : idx < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_lp))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 sp)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 idx)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 slot)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr slot))
    (hstk : HasSDStack dlay sp frs s) :
    let fr := frs ⟨slot, by omega⟩
    let hit : Bool := decide (IsFrameBd fr idx)
    ∃ s' : State, GuardedRunsLe regions s s' 22 22 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_lp) ∧
      MemExcept s s' (fun a => a = dlay.frameDirty slot) ∧
      (hit = true → rdW s' (dlay.frameDirty slot) = BitVec.ofNat 64 1) ∧
      (hit = false → s'.mem = s.mem) ∧
      s'.getReg .x28 = BitVec.ofNat 64 (slot + 1) ∧
      s'.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr (slot + 1)) ∧
      (∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  intro fr hit
  have hhdr := dlay.dbHdr82_ok
  have hbase_r := hhdr.toRead.word (show 32 + 10 * slot + 2 < 82 by omega)
  have hcut_r := hhdr.toRead.word (show 32 + 10 * slot + 5 < 82 by omega)
  have hstop_r := hhdr.toRead.word (show 32 + 10 * slot + 3 < 82 by omega)
  have hdir_w := hhdr.word (show 32 + 10 * slot + 8 < 82 by omega)
  have ha_base : dlay.db + 8 * (32 + 10 * slot + 2) = dlay.frameAddr slot + 16 := by
    unfold FPSlideDualLayout.frameAddr; omega
  have ha_cut : dlay.db + 8 * (32 + 10 * slot + 5) = dlay.frameAddr slot + 40 := by
    unfold FPSlideDualLayout.frameAddr; omega
  have ha_stop : dlay.db + 8 * (32 + 10 * slot + 3) = dlay.frameAddr slot + 24 := by
    unfold FPSlideDualLayout.frameAddr; omega
  have ha_dir : dlay.db + 8 * (32 + 10 * slot + 8) = dlay.frameDirty slot := by
    unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha_base] at hbase_r; rw [ha_cut] at hcut_r; rw [ha_stop] at hstop_r; rw [ha_dir] at hdir_w
  -- 1942: BGE x28, x6, lbl_md_done (not taken since slot < sp)
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 1942) (target := 1943) (by omega) hpc dec_1942
    (Or.inr ⟨by rw [hx28, hx6]; exact (bv64_slt_of_nat_lt63_sd (by omega) (by omega)).mpr hslot, rfl⟩)
  -- 1943: LD x30, 16(x29)
  obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_ld_ex (idx := 1943) (addr := dlay.frameAddr slot + 16)
    (by omega) hpc1 dec_1943
    (by rw [(hr1 .x29).trans hx29, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    hbase_r.1 hbase_r.2.1 hbase_r.2.2 (by decide)
  have hx30_2v : s2.getReg .x30 = BitVec.ofNat 64 fr.base := by
    rw [hx30_2, rdW_of_mem_eq hm1]; exact hstk.hbase ⟨slot, by omega⟩ hslot
  have hbase_iff : s2.getReg .x7 = s2.getReg .x30 ↔ idx = fr.base := by
    rw [(hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7), hx30_2v]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by have := fr.h_lt.1; omega)] at this; exact this
    · intro h; rw [h]
  -- Helper to step 1949..1953 (hit) or 1951..1953 (miss)
  have htail_next : ∀ (sn : State),
      sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_next) →
      sn.getReg .x28 = BitVec.ofNat 64 slot →
      sn.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr slot) →
      ∃ sf : State, GuardedRunsLe regions sn sf 3 3 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_lp) ∧ sf.mem = sn.mem ∧
        sf.getReg .x28 = BitVec.ofNat 64 (slot + 1) ∧
        sf.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr (slot + 1)) ∧
        (∀ r, r ≠ .x28 → r ≠ .x29 → sf.getReg r = sn.getReg r) := by
    intro sn hpcn hx28n hx29n
    obtain ⟨t1, rt1, hpct1, hmt1, hx28t1, hrt1⟩ := step_addi_nat_ex (idx := 1951) (rd := .x28) (off := 1)
      (by omega) hpcn dec_1951 hx28n (by decide) (by decide) (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hx29t2, hrt2⟩ := step_addi_nat_ex (idx := 1952) (rd := .x29) (off := 80)
      (by omega) hpct1 dec_1952 ((hrt1 .x29 (by decide)).trans hx29n) (by decide) (by decide) (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hrt3⟩ := step_j_ex (idx := 1953) (target := lbl_md_lp)
      (by omega) hpct2 dec_1953 (pc_jal_bwd (idx := 1953) (off := 2097108) (target := 1942) (by decide) (by decide) (by omega) (by omega))
    have hfp1 : dlay.frameAddr slot + 80 = dlay.frameAddr (slot + 1) := by unfold FPSlideDualLayout.frameAddr; omega
    rw [hfp1] at hx29t2
    exact ⟨t3, (((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).mono (by omega) (by omega),
      hpct3, hmt3.trans (hmt2.trans hmt1),
      (hrt3 .x28).trans ((hrt2 .x28 (by decide)).trans hx28t1), (hrt3 .x29).trans hx29t2,
      fun r h28 h29 => (hrt3 r).trans ((hrt2 r h29).trans (hrt1 r h28))⟩
  have htail_hit : ∀ (sh : State),
      sh.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_hit) →
      sh.getReg .x28 = BitVec.ofNat 64 slot →
      sh.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr slot) →
      ∃ sf : State, GuardedRunsLe regions sh sf 5 5 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_lp) ∧
        MemExcept sh sf (fun a => a = dlay.frameDirty slot) ∧
        rdW sf (dlay.frameDirty slot) = BitVec.ofNat 64 1 ∧
        sf.getReg .x28 = BitVec.ofNat 64 (slot + 1) ∧
        sf.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr (slot + 1)) ∧
        (∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → sf.getReg r = sh.getReg r) := by
    intro sh hpch hx28h hx29h
    obtain ⟨t1, rt1, hpct1, hmt1, hx31t1, hrt1⟩ := step_li_nat_ex (idx := 1949) (rd := .x31) (rd_nat := 1)
      (by omega) hpch dec_1949 (by decide) (by decide) (by decide)
    obtain ⟨t2, rt2, hpct2, hwr2, hfr2, hrt2⟩ := step_sd_ex (idx := 1950) (addr := dlay.frameDirty slot)
      (by omega) hpct1 dec_1950
      (by rw [(hrt1 .x29 (by decide)).trans hx29h, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hdir_w.1 hdir_w.2.1 hdir_w.2.2
    obtain ⟨sf, rf, hpcf, hmf, hx28f, hx29f, hrf⟩ := htail_next t2 hpct2
      ((hrt2 .x28).trans ((hrt1 .x28 (by decide)).trans hx28h))
      ((hrt2 .x29).trans ((hrt1 .x29 (by decide)).trans hx29h))
    refine ⟨sf, (((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo rf).mono (by omega) (by omega),
      hpcf, ?_, by rw [rdW_of_mem_eq hmf, hwr2, hx31t1], hx28f, hx29f,
      fun r h28 h29 h31 => (hrf r h28 h29).trans ((hrt2 r).trans (hrt1 r h31))⟩
    intro a ha hne; rw [rdW_of_mem_eq hmf, hfr2 a ha hne, rdW_of_mem_eq hmt1]
  have htail_ext_hit : ∀ (sh : State),
      sh.pc = BitVec.ofNat 64 (4096 + 4 * 4050) →
      sh.getReg .x28 = BitVec.ofNat 64 slot →
      sh.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr slot) →
      ∃ sf : State, GuardedRunsLe regions sh sf 6 6 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_lp) ∧
        MemExcept sh sf (fun a => a = dlay.frameDirty slot) ∧
        rdW sf (dlay.frameDirty slot) = BitVec.ofNat 64 1 ∧
        sf.getReg .x28 = BitVec.ofNat 64 (slot + 1) ∧
        sf.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr (slot + 1)) ∧
        (∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → sf.getReg r = sh.getReg r) := by
    intro sh hpch hx28h hx29h
    obtain ⟨t0, rt0, hpct0, hmt0, hrt0⟩ := step_j_ex (idx := 4050) (target := lbl_md_hit)
      (by omega) hpch dec_4050 (pc_jal_bwd (idx := 4050) (off := 2088748) (target := 1949) (by decide) (by decide) (by omega) (by omega))
    obtain ⟨sf, rf, hpcf, hmemf, hdirf, hx28f, hx29f, hrf⟩ := htail_hit t0 hpct0 ((hrt0 .x28).trans hx28h) ((hrt0 .x29).trans hx29h)
    exact ⟨sf, ((GuardedRunsLe.of_exact rt0).thenDo rf).mono (by omega) (by omega),
      hpcf, (MemExcept.of_mem_eq hmt0 _).trans hmemf, hdirf, hx28f, hx29f,
      fun r h28 h29 h31 => (hrf r h28 h29 h31).trans (hrt0 r)⟩
  have htail_ext_next : ∀ (sn : State),
      sn.pc = BitVec.ofNat 64 (4096 + 4 * 4051) →
      sn.getReg .x28 = BitVec.ofNat 64 slot →
      sn.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr slot) →
      ∃ sf : State, GuardedRunsLe regions sn sf 4 4 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_lp) ∧ sf.mem = sn.mem ∧
        sf.getReg .x28 = BitVec.ofNat 64 (slot + 1) ∧
        sf.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr (slot + 1)) ∧
        (∀ r, r ≠ .x28 → r ≠ .x29 → sf.getReg r = sn.getReg r) := by
    intro sn hpcn hx28n hx29n
    obtain ⟨t0, rt0, hpct0, hmt0, hrt0⟩ := step_j_ex (idx := 4051) (target := lbl_md_next)
      (by omega) hpcn dec_4051 (pc_jal_bwd (idx := 4051) (off := 2088752) (target := 1951) (by decide) (by decide) (by omega) (by omega))
    obtain ⟨sf, rf, hpcf, hmf, hx28f, hx29f, hrf⟩ := htail_next t0 hpct0 ((hrt0 .x28).trans hx28n) ((hrt0 .x29).trans hx29n)
    exact ⟨sf, ((GuardedRunsLe.of_exact rt0).thenDo rf).mono (by omega) (by omega),
      hpcf, hmf.trans hmt0, hx28f, hx29f, fun r h28 h29 => (hrf r h28 h29).trans (hrt0 r)⟩
  by_cases h1 : idx = fr.base
  · have hhit : hit = true := by dsimp only [hit, IsFrameBd]; simp [h1]
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (idx := 1944) (target := lbl_md_hit) (by omega) hpc2 dec_1944
      (Or.inl ⟨hbase_iff.mpr h1, pc_branch_fwd (idx := 1944) (off := 20) (target := 1949) (by decide) (by omega)⟩)
    obtain ⟨sf, rf, hpcf, hmemf, hdirf, hx28f, hx29f, hrf⟩ := htail_hit s3 hpc3
      ((hr3 .x28).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))
      ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29)))
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    exact ⟨sf, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo rf).mono (by omega) (by omega),
      hpcf, (MemExcept.of_mem_eq hm3_s _).trans hmemf, fun _ => hdirf, fun h => by rw [hhit] at h; exact Bool.noConfusion h,
      hx28f, hx29f, fun r h28 h29 h30 h31 => (hrf r h28 h29 h31).trans ((hr3 r).trans ((hr2 r h30).trans (hr1 r)))⟩
  · obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (idx := 1944) (target := 1945) (by omega) hpc2 dec_1944
      (Or.inr ⟨fun h => h1 (hbase_iff.mp h), rfl⟩)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_ld_ex (idx := 1945) (addr := dlay.frameAddr slot + 40)
      (by omega) hpc3 dec_1945
      (by rw [(hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29)),
              show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hcut_r.1 hcut_r.2.1 hcut_r.2.2 (by decide)
    have hx30_4v : s4.getReg .x30 = BitVec.ofNat 64 fr.cut := by
      rw [hx30_4, rdW_of_mem_eq hm3_s]; exact hstk.hcut ⟨slot, by omega⟩ hslot
    have hcut_iff : s4.getReg .x7 = s4.getReg .x30 ↔ idx = fr.cut := by
      rw [(hr4 .x7 (by decide)).trans ((hr3 .x7).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7))), hx30_4v]
      constructor
      · intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by have := fr.h_lt.2.1; omega)] at this; exact this
      · intro h; rw [h]
    by_cases h2 : idx = fr.cut
    · have hhit : hit = true := by dsimp only [hit, IsFrameBd]; simp [h2]
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_beq_ex (idx := 1946) (target := lbl_md_hit) (by omega) hpc4 dec_1946
        (Or.inl ⟨hcut_iff.mpr h2, pc_branch_fwd (idx := 1946) (off := 12) (target := 1949) (by decide) (by omega)⟩)
      obtain ⟨sf, rf, hpcf, hmemf, hdirf, hx28f, hx29f, hrf⟩ := htail_hit s5 hpc5
        ((hr5 .x28).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))
        ((hr5 .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29)))))
      have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans hm3_s)
      exact ⟨sf, ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo rf).mono (by omega) (by omega),
        hpcf, (MemExcept.of_mem_eq hm5_s _).trans hmemf, fun _ => hdirf, fun h => by rw [hhit] at h; exact Bool.noConfusion h,
        hx28f, hx29f, fun r h28 h29 h30 h31 => (hrf r h28 h29 h31).trans ((hr5 r).trans ((hr4 r h30).trans ((hr3 r).trans ((hr2 r h30).trans (hr1 r)))))⟩
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_beq_ex (idx := 1946) (target := 1947) (by omega) hpc4 dec_1946
        (Or.inr ⟨fun h => h2 (hcut_iff.mp h), rfl⟩)
      have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans hm3_s)
      obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_ld_ex (idx := 1947) (addr := dlay.frameAddr slot + 24)
        (by omega) hpc5 dec_1947
        (by rw [(hr5 .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29)))),
                show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
        hstop_r.1 hstop_r.2.1 hstop_r.2.2 (by decide)
      have hm6_s : s6.mem = s.mem := hm6.trans hm5_s
      -- 1948: JAL x0, lbl_mark_dirty_ext (4042)
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_j_ex (idx := 1948) (target := lbl_mark_dirty_ext)
        (by omega) hpc6 dec_1948 (pc_jal_fwd (idx := 1948) (off := 8376) (target := 4042) (by decide) (by omega))
      have hm7_s : s7.mem = s.mem := hm7.trans hm6_s
      have hpres7 : ∀ r, r ≠ .x30 → s7.getReg r = s.getReg r := fun r h30 =>
        (hr7 r).trans ((hr6 r h30).trans ((hr5 r).trans ((hr4 r h30).trans ((hr3 r).trans ((hr2 r h30).trans (hr1 r))))))
      have hx7_7 : s7.getReg .x7 = BitVec.ofNat 64 idx := (hpres7 .x7 (by decide)).trans hx7
      have hx28_7 : s7.getReg .x28 = BitVec.ofNat 64 slot := (hpres7 .x28 (by decide)).trans hx28
      have hx29_7 : s7.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr slot) := (hpres7 .x29 (by decide)).trans hx29
      have hx30_7 : s7.getReg .x30 = BitVec.ofNat 64 fr.stop := by
        rw [hr7 .x30, hx30_6, rdW_of_mem_eq hm5_s]; exact hstk.hstop ⟨slot, by omega⟩ hslot
      have hstop_iff : s7.getReg .x7 = s7.getReg .x30 ↔ idx = fr.stop := by
        rw [hx7_7, hx30_7]
        constructor
        · intro h; have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by have := fr.h_lt.2.2; omega)] at this; exact this
        · intro h; rw [h]
      have hrun7 := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)
      by_cases h3 : idx = fr.stop
      · have hhit : hit = true := by dsimp only [hit, IsFrameBd]; simp [h3]
        -- 4042: BEQ x7, x30, +32 -> 4050 (taken)
        obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_beq_ex (idx := 4042) (target := 4050) (by omega) hpc7 dec_4042
          (Or.inl ⟨hstop_iff.mpr h3, pc_branch_fwd (idx := 4042) (off := 32) (target := 4050) (by decide) (by omega)⟩)
        obtain ⟨sf, rf, hpcf, hmemf, hdirf, hx28f, hx29f, hrf⟩ := htail_ext_hit s8 hpc8
          ((hr8 .x28).trans hx28_7) ((hr8 .x29).trans hx29_7)
        exact ⟨sf, ((hrun7.thenDo (GuardedRunsLe.of_exact r8)).thenDo rf).mono (by omega) (by omega), hpcf,
          (MemExcept.of_mem_eq (hm8.trans hm7_s) _).trans hmemf, fun _ => hdirf,
          fun h => by rw [hhit] at h; exact Bool.noConfusion h, hx28f, hx29f,
          fun r h28 h29 h30 h31 => (hrf r h28 h29 h31).trans ((hr8 r).trans (hpres7 r h30))⟩
      · -- 4042: BEQ not taken -> 4043..4045: check fr.cut == 2047
        obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_beq_ex (idx := 4042) (target := 4043) (by omega) hpc7 dec_4042
          (Or.inr ⟨fun h => h3 (hstop_iff.mp h), rfl⟩)
        obtain ⟨s9, r9, hpc9, hm9, hx31_9, hr9⟩ := step_ld_ex (idx := 4043) (addr := dlay.frameAddr slot + 40)
          (by omega) hpc8 dec_4043
          (by rw [(hr8 .x29).trans hx29_7, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
          hcut_r.1 hcut_r.2.1 hcut_r.2.2 (by decide)
        obtain ⟨s10, r10, hpc10, hm10, hx30_10, hr10⟩ := step_li_nat_ex (idx := 4044) (rd := .x30) (rd_nat := 2047)
          (by omega) hpc9 dec_4044 (by decide) (by decide) (by decide)
        have hm10_s : s10.mem = s.mem := hm10.trans (hm9.trans (hm8.trans hm7_s))
        have hpres10 : ∀ r, r ≠ .x30 → r ≠ .x31 → s10.getReg r = s.getReg r := fun r h30 h31 =>
          (hr10 r h30).trans ((hr9 r h31).trans ((hr8 r).trans (hpres7 r h30)))
        have hx31_10 : s10.getReg .x31 = BitVec.ofNat 64 fr.cut := by
          rw [hr10 .x31 (by decide), hx31_9, rdW_of_mem_eq (hm8.trans hm7_s)]; exact hstk.hcut ⟨slot, by omega⟩ hslot
        have h2047_iff : s10.getReg .x31 = s10.getReg .x30 ↔ fr.cut = 2047 := by
          rw [hx31_10, hx30_10]
          constructor
          · intro h; have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by have := fr.h_lt.2.1; omega), bv64_toNat_eq (by decide)] at this; exact this
          · intro h; rw [h]
        have hrun10 := ((hrun7.thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
        by_cases hcut2047 : fr.cut = 2047
        · -- 4045: BNE not taken -> 4046..4047: check fr.base < idx
          obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_bne_ex (idx := 4045) (target := 4046) (by omega) hpc10 dec_4045
            (Or.inr ⟨h2047_iff.mpr hcut2047, rfl⟩)
          obtain ⟨s12, r12, hpc12, hm12, hx31_12, hr12⟩ := step_ld_ex (idx := 4046) (addr := dlay.frameAddr slot + 16)
            (by omega) hpc11 dec_4046
            (by rw [(hr11 .x29).trans ((hpres10 .x29 (by decide) (by decide)).trans hx29),
                    show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
            hbase_r.1 hbase_r.2.1 hbase_r.2.2 (by decide)
          have hm12_s : s12.mem = s.mem := hm12.trans (hm11.trans hm10_s)
          have hpres12 : ∀ r, r ≠ .x30 → r ≠ .x31 → s12.getReg r = s.getReg r := fun r h30 h31 =>
            (hr12 r h31).trans ((hr11 r).trans (hpres10 r h30 h31))
          have hx31_12v : s12.getReg .x31 = BitVec.ofNat 64 fr.base := by
            rw [hx31_12, rdW_of_mem_eq (hm11.trans hm10_s)]; exact hstk.hbase ⟨slot, by omega⟩ hslot
          have hx7_12 : s12.getReg .x7 = BitVec.ofNat 64 idx := (hpres12 .x7 (by decide) (by decide)).trans hx7
          have hrun12 := (hrun10.thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
          by_cases hbase_lt : fr.base < idx
          · -- 4047: BGE x31, x7, +16 not taken -> 4048..4049: check idx < fr.stop
            obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_bge_ex (idx := 4047) (target := 4048) (by omega) hpc12 dec_4047
              (Or.inr ⟨by rw [hx31_12v, hx7_12]; exact (bv64_slt_of_nat_lt63_sd fr.h_lt.1 hidx_lt).mpr hbase_lt, rfl⟩)
            obtain ⟨s14, r14, hpc14, hm14, hx30_14, hr14⟩ := step_ld_ex (idx := 4048) (addr := dlay.frameAddr slot + 24)
              (by omega) hpc13 dec_4048
              (by rw [(hr13 .x29).trans ((hpres12 .x29 (by decide) (by decide)).trans hx29),
                      show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
              hstop_r.1 hstop_r.2.1 hstop_r.2.2 (by decide)
            have hm14_s : s14.mem = s.mem := hm14.trans (hm13.trans hm12_s)
            have hpres14 : ∀ r, r ≠ .x30 → r ≠ .x31 → s14.getReg r = s.getReg r := fun r h30 h31 =>
              (hr14 r h30).trans ((hr13 r).trans (hpres12 r h30 h31))
            have hx30_14v : s14.getReg .x30 = BitVec.ofNat 64 fr.stop := by
              rw [hx30_14, rdW_of_mem_eq (hm13.trans hm12_s)]; exact hstk.hstop ⟨slot, by omega⟩ hslot
            have hx7_14 : s14.getReg .x7 = BitVec.ofNat 64 idx := (hpres14 .x7 (by decide) (by decide)).trans hx7
            have hrun14 := (hrun12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
            by_cases hidx_lt_stop : idx < fr.stop
            · -- 4049: BGE x7, x30, +8 not taken -> 4050 (hit!)
              have hhit : hit = true := by dsimp only [hit, IsFrameBd]; simp [hcut2047, hbase_lt, hidx_lt_stop]
              obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_bge_ex (idx := 4049) (target := 4050) (by omega) hpc14 dec_4049
                (Or.inr ⟨by rw [hx7_14, hx30_14v]; exact (bv64_slt_of_nat_lt63_sd hidx_lt fr.h_lt.2.2).mpr hidx_lt_stop, rfl⟩)
              obtain ⟨sf, rf, hpcf, hmemf, hdirf, hx28f, hx29f, hrf⟩ := htail_ext_hit s15 hpc15
                ((hr15 .x28).trans ((hpres14 .x28 (by decide) (by decide)).trans hx28))
                ((hr15 .x29).trans ((hpres14 .x29 (by decide) (by decide)).trans hx29))
              exact ⟨sf, ((hrun14.thenDo (GuardedRunsLe.of_exact r15)).thenDo rf).mono (by omega) (by omega), hpcf,
                (MemExcept.of_mem_eq (hm15.trans hm14_s) _).trans hmemf, fun _ => hdirf,
                fun h => by rw [hhit] at h; exact Bool.noConfusion h, hx28f, hx29f,
                fun r h28 h29 h30 h31 => (hrf r h28 h29 h31).trans ((hr15 r).trans (hpres14 r h30 h31))⟩
            · -- 4049: BGE x7, x30, +8 taken -> 4051 (miss!)
              have hhit : hit = false := by dsimp only [hit, IsFrameBd]; simp [h1, h2, h3, hidx_lt_stop]
              obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_bge_ex (idx := 4049) (target := 4051) (by omega) hpc14 dec_4049
                (Or.inl ⟨by rw [hx7_14, hx30_14v]; intro h; exact hidx_lt_stop ((bv64_slt_of_nat_lt63_sd hidx_lt fr.h_lt.2.2).mp h),
                  pc_branch_fwd (idx := 4049) (off := 8) (target := 4051) (by decide) (by omega)⟩)
              obtain ⟨sf, rf, hpcf, hmf, hx28f, hx29f, hrf⟩ := htail_ext_next s15 hpc15
                ((hr15 .x28).trans ((hpres14 .x28 (by decide) (by decide)).trans hx28))
                ((hr15 .x29).trans ((hpres14 .x29 (by decide) (by decide)).trans hx29))
              have hmf_s : sf.mem = s.mem := hmf.trans (hm15.trans hm14_s)
              exact ⟨sf, ((hrun14.thenDo (GuardedRunsLe.of_exact r15)).thenDo rf).mono (by omega) (by omega), hpcf,
                MemExcept.of_mem_eq hmf_s _, fun h => by rw [hhit] at h; exact Bool.noConfusion h, fun _ => hmf_s,
                hx28f, hx29f, fun r h28 h29 h30 h31 => (hrf r h28 h29).trans ((hr15 r).trans (hpres14 r h30 h31))⟩
          · -- 4047: BGE x31, x7, +16 taken -> 4051 (miss!)
            have hhit : hit = false := by dsimp only [hit, IsFrameBd]; simp [h1, h2, h3, hbase_lt]
            obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_bge_ex (idx := 4047) (target := 4051) (by omega) hpc12 dec_4047
              (Or.inl ⟨by rw [hx31_12v, hx7_12]; intro h; exact hbase_lt ((bv64_slt_of_nat_lt63_sd fr.h_lt.1 hidx_lt).mp h),
                pc_branch_fwd (idx := 4047) (off := 16) (target := 4051) (by decide) (by omega)⟩)
            obtain ⟨sf, rf, hpcf, hmf, hx28f, hx29f, hrf⟩ := htail_ext_next s13 hpc13
              ((hr13 .x28).trans ((hpres12 .x28 (by decide) (by decide)).trans hx28))
              ((hr13 .x29).trans ((hpres12 .x29 (by decide) (by decide)).trans hx29))
            have hmf_s : sf.mem = s.mem := hmf.trans (hm13.trans hm12_s)
            exact ⟨sf, ((hrun12.thenDo (GuardedRunsLe.of_exact r13)).thenDo rf).mono (by omega) (by omega), hpcf,
              MemExcept.of_mem_eq hmf_s _, fun h => by rw [hhit] at h; exact Bool.noConfusion h, fun _ => hmf_s,
              hx28f, hx29f, fun r h28 h29 h30 h31 => (hrf r h28 h29).trans ((hr13 r).trans (hpres12 r h30 h31))⟩
        · -- 4045: BNE taken -> 4051 (miss!)
          have hhit : hit = false := by dsimp only [hit, IsFrameBd]; simp [h1, h2, h3, hcut2047]
          obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_bne_ex (idx := 4045) (target := 4051) (by omega) hpc10 dec_4045
            (Or.inl ⟨fun h => hcut2047 (h2047_iff.mp h), pc_branch_fwd (idx := 4045) (off := 24) (target := 4051) (by decide) (by omega)⟩)
          obtain ⟨sf, rf, hpcf, hmf, hx28f, hx29f, hrf⟩ := htail_ext_next s11 hpc11
            ((hr11 .x28).trans ((hpres10 .x28 (by decide) (by decide)).trans hx28))
            ((hr11 .x29).trans ((hpres10 .x29 (by decide) (by decide)).trans hx29))
          have hmf_s : sf.mem = s.mem := hmf.trans (hm11.trans hm10_s)
          exact ⟨sf, ((hrun10.thenDo (GuardedRunsLe.of_exact r11)).thenDo rf).mono (by omega) (by omega), hpcf,
            MemExcept.of_mem_eq hmf_s _, fun h => by rw [hhit] at h; exact Bool.noConfusion h, fun _ => hmf_s,
            hx28f, hx29f, fun r h28 h29 h30 h31 => (hrf r h28 h29).trans ((hr11 r).trans (hpres10 r h30 h31))⟩

/-- Inductive loop runner for `lbl_mark_dirty` (`slot .. sp - 1`, `≤ 22 * rem` cycles). -/
private theorem run_md_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {sp idx : Nat}
    {frs : Fin 5 → SDBoundaries} :
    ∀ rem slot (_hsum : slot + rem = sp) (_hsp_le : sp ≤ 5) (_hidx_lt : idx < 2 ^ 63) {s : State},
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_lp) →
      s.getReg .x6 = BitVec.ofNat 64 sp →
      s.getReg .x7 = BitVec.ofNat 64 idx →
      s.getReg .x28 = BitVec.ofNat 64 slot →
      s.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr slot) →
      HasSDStack dlay sp frs s →
      ∃ sf : State, GuardedRunsLe regions s sf (22 * rem) (22 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_md_lp) ∧
        MemExcept s sf (fun a => ∃ t : Fin 5, slot ≤ t.val ∧ t.val < sp ∧ a = dlay.frameDirty t.val) ∧
        HasSDStack dlay sp frs sf ∧
        (∀ t : Fin 5, slot ≤ t.val → t.val < sp →
          let fr := frs t
          (IsFrameBd fr idx → rdW sf (dlay.frameDirty t.val) = BitVec.ofNat 64 1) ∧
          (¬ IsFrameBd fr idx → rdW sf (dlay.frameDirty t.val) = rdW s (dlay.frameDirty t.val))) ∧
        sf.getReg .x28 = BitVec.ofNat 64 sp ∧
        (∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  intro rem
  induction rem with
  | zero =>
    intro slot hsum _ _ s hpc _ _ hx28 _ hstk
    have hEq : slot = sp := by omega
    subst hEq
    exact ⟨s, GuardedRunsLe.zero s, hpc, MemExcept.refl s _, hstk, fun _ h1 h2 => by omega, hx28, fun _ _ _ _ _ => rfl⟩
  | succ rem ih =>
    intro slot hsum hsp_le hidx_lt s hpc hx6 hx7 hx28 hx29 hstk
    have hslot : slot < sp := by omega
    have hlt := dlay.db_lt_pow64
    obtain ⟨s1, r1, hpc1, hmem1, hhit1, hmiss1, hx28_1, hx29_1, hr1⟩ :=
      run_md_iter dlay hsp_le hslot hidx_lt hpc hx6 hx7 hx28 hx29 hstk
    have hstk1 : HasSDStack dlay sp frs s1 :=
      ⟨hstk.hsp_le,
       (hmem1 _ (by omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans hstk.hsp_w,
       fun sl hsl => (hmem1 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
         (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hbase sl hsl),
       fun sl hsl => (hmem1 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
         (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hstop sl hsl),
       fun sl hsl => (hmem1 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
         (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hcut sl hsl)⟩
    obtain ⟨sf, rf, hpcf, hmemf, hstkf, hdirf, hx28f, hrf⟩ :=
      ih (slot + 1) (by omega) hsp_le hidx_lt hpc1
        ((hr1 .x6 (by decide) (by decide) (by decide) (by decide)).trans hx6)
        ((hr1 .x7 (by decide) (by decide) (by decide) (by decide)).trans hx7)
        hx28_1 hx29_1 hstk1
    have hmem_all : MemExcept s sf (fun a => ∃ t : Fin 5, slot ≤ t.val ∧ t.val < sp ∧ a = dlay.frameDirty t.val) :=
      (hmem1.mono fun a ha => ⟨⟨slot, by omega⟩, le_rfl, hslot, ha⟩).trans
        (hmemf.mono fun a ⟨t, ht1, ht2, ha⟩ => ⟨t, by omega, ht2, ha⟩)
    refine ⟨sf, (r1.thenDo rf).mono (by omega) (by omega), hpcf, hmem_all, hstkf, ?_, hx28f,
      fun r h28 h29 h30 h31 => (hrf r h28 h29 h30 h31).trans (hr1 r h28 h29 h30 h31)⟩
    intro t ht1 ht2
    by_cases hteq : t.val = slot
    · have htfin : t = ⟨slot, by omega⟩ := Fin.ext hteq
      rw [htfin]
      dsimp only
      have hpres : rdW sf (dlay.frameDirty slot) = rdW s1 (dlay.frameDirty slot) :=
        hmemf _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by rintro ⟨u, hu1, _, hu2⟩; unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr at hu2; omega)
      refine ⟨fun h => by rw [hpres]; exact hhit1 (decide_eq_true h),
              fun h => by rw [hpres, rdW_of_mem_eq (hmiss1 (decide_eq_false h))]⟩
    · have htge : slot + 1 ≤ t.val := by omega
      have hpres1 : rdW s1 (dlay.frameDirty t.val) = rdW s (dlay.frameDirty t.val) :=
        hmem1 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := t.isLt; omega)
          (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
      exact ⟨(hdirf t htge ht2).1, fun h => ((hdirf t htge ht2).2 h).trans hpres1⟩

/-- Execute `lbl_mark_dirty` (`PC 1939..1954` + `4042..4051`, `≤ 116` cycles): for every active frame `slot < sp`,
sets `F[slot].dirty := 1` iff `IsFrameBd (frs slot) idx`, touching ONLY `DirtyMod dlay`. -/
theorem run_mark_dirty {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {ret sp idx : Nat}
    {frs : Fin 5 → SDBoundaries} {s : State}
    (hret : 4096 + 4 * ret < 2 ^ 64) (hidx_lt : idx < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_mark_dirty))
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 dlay.db)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 idx)
    (hstk : HasSDStack dlay sp frs s) :
    ∃ sf : State, GuardedRunsLe regions s sf 116 116 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      MemExcept s sf (DirtyMod dlay) ∧
      HasSDStack dlay sp frs sf ∧
      (∀ slot : Fin 5, slot.val < sp →
        let fr := frs slot
        (IsFrameBd fr idx → rdW sf (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
        (¬ IsFrameBd fr idx → rdW sf (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val))) ∧
      (∀ r, r ≠ .x6 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  have hsp_r := dlay.dbHdr82_ok.toRead.word (show 24 < 82 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (idx := 1939) (addr := dlay.db + 192)
    (by omega) hpc dec_1939
    (by rw [hx5, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)])
    hsp_r.1 hsp_r.2.1 hsp_r.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_li_nat_ex (idx := 1940) (rd := .x28) (rd_nat := 0)
    (by omega) hpc1 dec_1940 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_addi_nat_ex (idx := 1941) (rd := .x29) (off := 256)
    (by omega) hpc2 dec_1941 ((hr2 .x5 (by decide)).trans ((hr1 .x5 (by decide)).trans hx5))
    (by decide) (by decide) (by decide)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 sp :=
    (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans (hx6_1.trans hstk.hsp_w))
  have hx7_3 : s3.getReg .x7 = BitVec.ofNat 64 idx :=
    (hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7 (by decide)).trans hx7))
  have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 0 := (hr3 .x28 (by decide)).trans hx28_2
  have hx29_3' : s3.getReg .x29 = BitVec.ofNat 64 (dlay.frameAddr 0) := by
    rw [hx29_3]; unfold FPSlideDualLayout.frameAddr; simp
  have hpres3 : ∀ r, r ≠ .x6 → r ≠ .x28 → r ≠ .x29 → s3.getReg r = s.getReg r := fun r h6 h28 h29 =>
    (hr3 r h29).trans ((hr2 r h28).trans (hr1 r h6))
  have hstk3 : HasSDStack dlay sp frs s3 :=
    ⟨hstk.hsp_le, by rw [rdW_of_mem_eq hm3_s]; exact hstk.hsp_w,
     fun sl hsl => by rw [rdW_of_mem_eq hm3_s]; exact hstk.hbase sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq hm3_s]; exact hstk.hstop sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq hm3_s]; exact hstk.hcut sl hsl⟩
  obtain ⟨s4, r4, hpc4, hmem4, hstk4, hdir4, hx28_4, hr4⟩ :=
    run_md_loop dlay sp 0 (Nat.zero_add sp) hstk.hsp_le hidx_lt hpc3 hx6_3 hx7_3 hx28_3 hx29_3' hstk3
  have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 sp :=
    (hr4 .x6 (by decide) (by decide) (by decide) (by decide)).trans hx6_3
  have hx4_4 : s4.getReg .x4 = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hr4 .x4 (by decide) (by decide) (by decide) (by decide)).trans
      ((hpres3 .x4 (by decide) (by decide) (by decide)).trans hx4)
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ := step_bge_ex (idx := 1942) (target := lbl_md_done) (by omega) hpc4 dec_1942
    (Or.inl ⟨by
        rw [hx28_4, hx6_4]; intro h
        have hlt := (bv64_slt_of_nat_lt63_sd (by have := hstk.hsp_le; omega) (by have := hstk.hsp_le; omega)).mp h
        omega,
      pc_branch_fwd (idx := 1942) (off := 48) (target := 1954) (by decide) (by omega)⟩)
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_jalr_reg_ex (idx := 1954) (target := ret) (rs1 := .x4)
    (by omega) hpce1 dec_1954 ((hre1 .x4).trans hx4_4) hret
  have hmf4 : sf.mem = s4.mem := hmf.trans hme1
  have hdm : MemExcept s sf (DirtyMod dlay) :=
    ((MemExcept.of_mem_eq hm3_s _).trans (hmem4.mono fun a ⟨t, _, _, ha⟩ => by
      rw [ha]; unfold DirtyMod; fin_cases t <;> simp)).trans (MemExcept.of_mem_eq hmf4 _)
  have hstkf : HasSDStack dlay sp frs sf :=
    ⟨hstk4.hsp_le, by rw [rdW_of_mem_eq hmf4]; exact hstk4.hsp_w,
     fun sl hsl => by rw [rdW_of_mem_eq hmf4]; exact hstk4.hbase sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq hmf4]; exact hstk4.hstop sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq hmf4]; exact hstk4.hcut sl hsl⟩
  have hsp_le := hstk.hsp_le
  have hrun := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
    (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo ((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact rf))
  refine ⟨sf, hrun.mono (by omega) (by omega), hpcf, hdm, hstkf, fun sl hsl => ?_,
    fun r h6 h28 h29 h30 h31 => (hrf r).trans ((hre1 r).trans ((hr4 r h28 h29 h30 h31).trans (hpres3 r h6 h28 h29)))⟩
  exact ⟨fun h => by rw [rdW_of_mem_eq hmf4]; exact (hdir4 sl (Nat.zero_le _) hsl).1 h,
    fun h => by rw [rdW_of_mem_eq hmf4, (hdir4 sl (Nat.zero_le _) hsl).2 h, rdW_of_mem_eq hm3_s]⟩

/-- Convenience wrapper for `JAL x4, lbl_mark_dirty` (`117` cycles). -/
theorem call_mark_dirty {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {idx sp tgt : Nat} {off : BitVec 21}
    {frs : Fin 5 → SDBoundaries} {s : State}
    (hidx : idx < 2 ^ 40) (htgt_lt : tgt < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL .x4 off)))
    (hoff : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * lbl_mark_dirty))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 dlay.db)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 tgt)
    (hstk : HasSDStack dlay sp frs s) :
    ∃ sf : State, GuardedRunsLe regions s sf 117 117 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      MemExcept s sf (DirtyMod dlay) ∧
      HasSDStack dlay sp frs sf ∧
      (∀ slot : Fin 5, slot.val < sp →
        let fr := frs slot
        (IsFrameBd fr tgt → rdW sf (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
        (¬ IsFrameBd fr tgt → rdW sf (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val))) ∧
      (∀ r, r ≠ .x4 → r ≠ .x6 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx4_1, hr1⟩ := step_jal_ex (regions := regions) (s := s)
    (idx := idx) (target := lbl_mark_dirty) (rd := .x4) hidx hpc hdec hoff (by decide)
  have hstk1 : HasSDStack dlay sp frs s1 :=
    ⟨hstk.hsp_le, by rw [rdW_of_mem_eq hm1]; exact hstk.hsp_w,
     fun sl hsl => by rw [rdW_of_mem_eq hm1]; exact hstk.hbase sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq hm1]; exact hstk.hstop sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq hm1]; exact hstk.hcut sl hsl⟩
  obtain ⟨sf, rf, hpcf, hmemf, hstkf, hdirf, hrf⟩ := run_mark_dirty dlay (ret := idx + 1) (by omega) htgt_lt hpc1 hx4_1
    ((hr1 .x5 (by decide)).trans hx5) ((hr1 .x7 (by decide)).trans hx7) hstk1
  exact ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega) (by omega),
    hpcf, (MemExcept.of_mem_eq hm1 _).trans hmemf, hstkf,
    fun sl hsl => ⟨(hdirf sl hsl).1, fun h => ((hdirf sl hsl).2 h).trans (rdW_of_mem_eq hm1 _)⟩,
    fun r h4 h6 h28 h29 h30 h31 => (hrf r h6 h28 h29 h30 h31).trans (hr1 r h4)⟩

/-- Execute the `fl_swap` dirty-tracking hook at `PC 1254 → 1955..1959 → 1255` (`138` cycles):
marks dirty for `i = *(sb + 64)`, sets `x5 := i`, modifies ONLY `DirtyMod dlay`, preserves `FPRegs`. -/
theorem run_hook_fl_swap {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {i sp : Nat}
    {frs : Fin 5 → SDBoundaries} {s : State}
    (hi_lt : i < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1254))
    (hregs : FPRegs dlay.toFPLayout s)
    (h64 : rdW s (dlay.sb + 64) = BitVec.ofNat 64 i)
    (hstk : HasSDStack dlay sp frs s) :
    ∃ sf : State, GuardedRunsLe regions s sf 138 138 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1255) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (DirtyMod dlay) ∧
      HasSDStack dlay sp frs sf ∧
      sf.getReg .x5 = BitVec.ofNat 64 i ∧
      (∀ slot : Fin 5, slot.val < sp →
        let fr := frs slot
        (IsFrameBd fr i → rdW sf (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
        (¬ IsFrameBd fr i → rdW sf (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val))) := by
  have hs64r := dlay.hdr_ok.toRead.word (show 8 < 32 by decide)
  -- 1254: JAL x2, lbl_hook_fl_swap (1955)
  obtain ⟨s1, r1, hpc1, hm1, hx2_1, hr1⟩ := step_jal_ex (regions := regions) (s := s)
    (idx := 1254) (target := lbl_hook_fl_swap) (rd := .x2) (by omega) hpc dec_1254
    (pc_jal_fwd (idx := 1254) (off := 2804) (target := 1955) (by decide) (by omega)) (by decide)
  have hregs1 : FPRegs dlay.toFPLayout s1 :=
    FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
  -- 1955: JAL x3, lbl_load_db (1907)
  obtain ⟨s2, r2, hpc2, hm2, hregs2, hx5_2, hr2⟩ := call_load_db dlay (idx := 1955) (by omega) hpc1 dec_1955
    (pc_jal_bwd (idx := 1955) (off := 2096960) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs1
  -- 1956: LD x7, 64(x21)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 1956) (addr := dlay.sb + 64)
    (by omega) hpc2 dec_1956
    (by rw [hregs2.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx7_3v : s3.getReg .x7 = BitVec.ofNat 64 i := by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), h64]
  have hstk3 : HasSDStack dlay sp frs s3 :=
    ⟨hstk.hsp_le, by rw [rdW_of_mem_eq hm3_s]; exact hstk.hsp_w,
     fun sl hsl => by rw [rdW_of_mem_eq hm3_s]; exact hstk.hbase sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq hm3_s]; exact hstk.hstop sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq hm3_s]; exact hstk.hcut sl hsl⟩
  -- 1957: JAL x4, lbl_mark_dirty (1939)
  obtain ⟨s4, r4, hpc4, hmem4, hstk4, hdir4, hr4⟩ := call_mark_dirty dlay (idx := 1957) (by omega) hi_lt hpc3 dec_1957
    (pc_jal_bwd (idx := 1957) (off := 2097080) (target := 1939) (by decide) (by decide) (by omega) (by omega))
    ((hr3 .x5 (by decide)).trans hx5_2) hx7_3v hstk3
  -- 1958: ADDI x5, x7, 0
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_addi_nat_ex (idx := 1958) (rd := .x5) (off := 0)
    (by omega) hpc4 dec_1958 ((hr4 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx7_3v)
    (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx5_5
  -- 1959: JALR x0, x2, 0 -> PC 1255
  have hx2_5 : s5.getReg .x2 = BitVec.ofNat 64 (4096 + 4 * 1255) :=
    (hr5 .x2 (by decide)).trans ((hr4 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hr3 .x2 (by decide)).trans ((hr2 .x2 (by decide) (by decide) (by decide)).trans hx2_1)))
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_jalr_reg_ex (idx := 1959) (target := 1255) (rs1 := .x2)
    (by omega) hpc5 dec_1959 hx2_5 (by omega)
  have hregs3 : FPRegs dlay.toFPLayout s3 :=
    FPRegs.of_sregs (fun r hr => hr3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs2
  have hregs_f : FPRegs dlay.toFPLayout sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x4 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans ((hr5 r hne.2.1).trans (hr4 r hne.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2))) hregs3
  have hdm : MemExcept s sf (DirtyMod dlay) :=
    ((MemExcept.of_mem_eq hm3_s _).trans hmem4).trans (MemExcept.of_mem_eq (hmf.trans hm5) _)
  have hstkf : HasSDStack dlay sp frs sf :=
    ⟨hstk4.hsp_le, by rw [rdW_of_mem_eq (hmf.trans hm5)]; exact hstk4.hsp_w,
     fun sl hsl => by rw [rdW_of_mem_eq (hmf.trans hm5)]; exact hstk4.hbase sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq (hmf.trans hm5)]; exact hstk4.hstop sl hsl,
     fun sl hsl => by rw [rdW_of_mem_eq (hmf.trans hm5)]; exact hstk4.hcut sl hsl⟩
  have hrun := (((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact rf)
  exact ⟨sf, hrun.mono (by omega) (by omega), hpcf, hregs_f, hdm, hstkf, (hrf .x5).trans hx5_5,
    fun sl hsl => ⟨fun h => by rw [rdW_of_mem_eq (hmf.trans hm5)]; exact (hdir4 sl hsl).1 h,
      fun h => by rw [rdW_of_mem_eq (hmf.trans hm5), (hdir4 sl hsl).2 h, rdW_of_mem_eq hm3_s]⟩⟩

end HermiteSVP.Gen
