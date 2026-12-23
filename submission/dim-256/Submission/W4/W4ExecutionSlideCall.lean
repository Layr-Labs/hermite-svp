import Submission.Bkz.BkzW3Coroutine
import Submission.W4.W4Macros

/-!
# Wave-4 Space Layout (`Tb` + `Eb`), `W4CoreInv`, Entry Dispatch, & `SLIDE_CALL` Bridge (`Submission/W4/W4ExecutionSlideCall.lean`)

1. **`W4SpaceOk`**: unified space & layout predicate supporting BOTH memory tiers:
   - Compact Terabit tier (`mLog2 = 31`, `~4.6 Tb`)
   - Max-`γ` Exabit tier (`mLog2 = 56`, `8.0 EiB = 73.79 Eb < 2^{64} B`)
   Proves `W4SpaceOk.toW3`, `W4SpaceOk.w3Regs_sub` (unconditional `RegionsSub` for BOTH `Tb` and `Eb`!),
   `W4SpaceOk.w4Access`, `W4SpaceOk.dimensionLayoutValid`, and `< 2^44` region offset bounds.
2. **`W4CoreInv` & `W4SubSolverCerts`**: packages `W3CoreInv` + `W4Realizes` + Wave-3 sub-solver certificates.
3. **`blk41_w3OuterLoop_exit_at` & `blk22_exit_to_w4_entry_at`**: exact exit from `IDX_W3_OUTER_LOOP`
   (`pos = k`, `tour = cfg.tours`) to `IDX_EXIT` preserving `W3P_ACTIVE = 1#64`, followed by the 2-cycle
   patched bridge `5381 → 5382 → IDX_W4_ENTRY`.
4. **`w4_slide_call_at`**: executes `IDX_W4_SLIDE_CALL → IDX_W3_LAUNCH_SUB → ... → IDX_W4_ENTRY`
   for Level-0 Direct, Level-1 `SlideDual`/`DualSlide`, AND Level-2 Nested `SlideDual`/`DualSlide`,
   transporting seamlessly via `transport_w3_to_w4` + `W4Realizes.of_w3_frame` (ALL `w4Words` and
   `w4Cells` preserved bit-for-bit!).
5. **`blkW4_entry_dispatch_at` & `blkW4_done_exit_at`**: Wave-4 entry state router (`state ∈ {0, 1, 3}`)
   and clean exit bridge `IDX_W4_DONE_EXIT → RESUME_OUTPUT_IDX`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionSlideCall

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout
  HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
  HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3ControlBlocks
  HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.SlideDualBridge
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros

/-! ## Section 1: Unified `Tb`/`Eb` Space Layout (`W4SpaceOk`, `w4ExtRegs`) -/

/-- Tight Wave-3 space bits budget used for zero-reproof `transport_w3_to_w4` (always `< 2^35 < 2^60`). -/
def w4SpaceBitsW3 (maxDim : Nat) (cfg : BkzConfig) (a b : Nat) : Nat :=
  fixedSpaceBits maxDim maxDim (bkzImage cfg) a b + 8 * w3TotalScratchBytes cfg + 8

/-- Full Wave-4 RV64IM memory regions for `(w4Image w4 esc)` at space budget `S`. -/
def w4ExtRegs (w4 : W4Config) (esc : W4EscParams) (p k S a b : Nat) : MemoryRegions :=
  dimensionRegions p k (w4Image w4 esc) S a b

theorem fixedSpaceBits_w4_mono (w4 : W4Config) (esc : W4EscParams) {p k maxDim a b : Nat}
    (hkp : k ≤ p) (hp : p ≤ maxDim) :
    fixedSpaceBits p k (w4Image w4 esc) a b ≤
      fixedSpaceBits maxDim maxDim (w4Image w4 esc) a b := by
  unfold fixedSpaceBits inputBytes outputBytes
  have hi : inputLimbs p ≤ inputLimbs maxDim := inputLimbs_mono_p hp
  have ho : outputLimbs p a b ≤ outputLimbs maxDim a b := outputLimbs_mono_p hp
  have hk : k ≤ maxDim := hkp.trans hp
  have h1 : k * k ≤ maxDim * maxDim := Nat.mul_le_mul hk hk
  have h2 : k * k * inputLimbs p ≤ maxDim * maxDim * inputLimbs maxDim := Nat.mul_le_mul h1 hi
  have h3 : k * outputLimbs p a b ≤ maxDim * outputLimbs maxDim a b := Nat.mul_le_mul hk ho
  rw [Nat.mul_assoc 8 k, Nat.mul_assoc 8 maxDim]
  omega

theorem fixedSpaceBits_w4_eq_bkz_add (w4 : W4Config) (esc : W4EscParams) (hw3 : w4.bkzCfg.w3Mode = true)
    (p k a b : Nat) :
    fixedSpaceBits p k (w4Image w4 esc) a b =
      fixedSpaceBits p k (bkzImage w4.bkzCfg) a b + 8 * (53804 - 34180) := by
  unfold fixedSpaceBits
  rw [w4Image_byteSize w4 esc hw3, bkzImage_byteSize_eq w4.bkzCfg, hw3]
  simp only [↓reduceIte]
  omega

/-- Unified Wave-4 space & layout predicate supporting BOTH `Tb` (`mLog2 = 31`) and `Eb` (`mLog2 = 56`)! -/
structure W4SpaceOk (maxDim : Nat) (w4 : W4Config) (esc : W4EscParams) (S a b : Nat) : Prop where
  maxDim_le      : maxDim ≤ 1024
  dim_le_cfg     : maxDim ≤ w4.bkzCfg.maxDim
  cfg_valid      : w4.bkzCfg.valid
  w3_on          : w4.bkzCfg.w3Mode = true
  outLimbs_le    : outputLimbs maxDim a b ≤ 9
  w4_workCap_pos : 0 < w4.w4WorkCap
  w4_workCap_lt  : w4.w4WorkCap < 2 ^ 20
  capC_lt        : w4.bkzCfg.capC < 2 ^ 25
  w4_tbl_base_lt : W4Region.w4Table.base w4 < 2 ^ 44
  space_ge       : fixedSpaceBits maxDim maxDim (w4Image w4 esc) a b + 8 * w4TotalScratchBytes w4 + 8 ≤ S
  heap_space_le  : bkzHeap maxDim maxDim a b + S / 8 ≤ 2 ^ 64
  w3_space_lt    : w4SpaceBitsW3 maxDim w4.bkzCfg a b < 2 ^ 60

theorem W4SpaceOk.toW3 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) :
    W3SpaceOk maxDim w4.bkzCfg (w4SpaceBitsW3 maxDim w4.bkzCfg a b) a b where
  maxDim_le := hs.maxDim_le
  dim_le_cfg := hs.dim_le_cfg
  cfg_valid := hs.cfg_valid
  w3_on := hs.w3_on
  outLimbs_le := hs.outLimbs_le
  space_ge := le_rfl
  space_lt := hs.w3_space_lt

theorem bkzHeap_mono {p k maxDim a b : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    bkzHeap p k a b ≤ bkzHeap maxDim maxDim a b := by
  unfold bkzHeap riscvDimensionOutputBase inputBytes outputBytes
  have hi : inputLimbs p ≤ inputLimbs maxDim := inputLimbs_mono_p hp
  have ho : outputLimbs p a b ≤ outputLimbs maxDim a b := outputLimbs_mono_p hp
  have hk : k ≤ maxDim := hkp.trans hp
  have h1 : k * k ≤ maxDim * maxDim := Nat.mul_le_mul hk hk
  have h2 : k * k * inputLimbs p ≤ maxDim * maxDim * inputLimbs maxDim := Nat.mul_le_mul h1 hi
  have h3 : k * outputLimbs p a b ≤ maxDim * outputLimbs maxDim a b := Nat.mul_le_mul hk ho
  rw [Nat.mul_assoc 8 k, Nat.mul_assoc 8 maxDim]
  omega

theorem W4SpaceOk.layout_facts {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    fixedSpaceBits p k (w4Image w4 esc) a b ≤ S ∧
    w4TotalScratchBytes w4 ≤ (w4ExtRegs w4 esc p k S a b).scratch.2 ∧
    bkzHeap p k a b + (w4ExtRegs w4 esc p k S a b).scratch.2 ≤ 2 ^ 64 ∧
    bkzHeap p k a b + w4TotalScratchBytes w4 ≤ 2 ^ 64 := by
  have hfix := fixedSpaceBits_w4_mono w4 esc (a := a) (b := b) hkp hp
  have hge := hs.space_ge
  have hheap := bkzHeap_mono (a := a) (b := b) hkp hp
  have hhs := hs.heap_space_le
  have hsc_ge : w4TotalScratchBytes w4 ≤ (w4ExtRegs w4 esc p k S a b).scratch.2 := by
    unfold w4ExtRegs dimensionRegions; dsimp only; omega
  have hsc_le : (w4ExtRegs w4 esc p k S a b).scratch.2 ≤ S / 8 := by
    unfold w4ExtRegs dimensionRegions; dsimp only; omega
  refine ⟨by omega, hsc_ge, by omega, by omega⟩

theorem W4SpaceOk.w3Regs_sub {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    RegionsSub (bkzExtRegs w4.bkzCfg p k (w4SpaceBitsW3 maxDim w4.bkzCfg a b) a b)
      (w4ExtRegs w4 esc p k S a b) := by
  have heq_pk := fixedSpaceBits_w4_eq_bkz_add w4 esc hs.w3_on p k a b
  have heq_mm := fixedSpaceBits_w4_eq_bkz_add w4 esc hs.w3_on maxDim maxDim a b
  have hge := hs.space_ge
  have htot := w3TotalScratchBytes_le_w4Total w4
  have hsc_le : (bkzExtRegs w4.bkzCfg p k (w4SpaceBitsW3 maxDim w4.bkzCfg a b) a b).scratch.2 ≤
      (w4ExtRegs w4 esc p k S a b).scratch.2 := by
    unfold bkzExtRegs w4ExtRegs dimensionRegions w4SpaceBitsW3; dsimp only
    omega
  intro addr width h
  unfold bkzExtRegs at h hsc_le
  unfold w4ExtRegs at hsc_le ⊢
  simp only [Bool.or_eq_true, regionContains, decide_eq_true_eq] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · unfold dimensionRegions at h hsc_le ⊢
    dsimp only at h hsc_le ⊢
    exact Or.inr ⟨h.1, by omega⟩

theorem W4SpaceOk.dimensionLayoutValid {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    DimensionLayoutValid p k (w4Image w4 esc) S a b := by
  have hf := hs.layout_facts hkp hp
  have hdb : dataBase (w4Image w4 esc) = 2 ^ 64 := by
    unfold dataBase; rw [(w4Image_patched w4 esc hs.w3_on).data_empty]; rfl
  refine ⟨by rw [w4Image_byteSize w4 esc hs.w3_on]; decide, hf.1, ?_⟩
  rw [hdb]
  exact hf.2.2.1

theorem W4SpaceOk.w4Access {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    W4Access w4 (w4Image w4 esc) (some (w4ExtRegs w4 esc p k S a b)) (bkzHeap p k a b) := by
  have hf := hs.layout_facts hkp hp
  have hdata : (w4Image w4 esc).data = [] := (w4Image_patched w4 esc hs.w3_on).data_empty
  refine ⟨bkzHeap_aligned p k a b, hf.2.2.2, fun offset hoff hmod => ?_⟩
  have htot_mod : w4TotalScratchBytes w4 % 8 = 0 := by
    unfold w4TotalScratchBytes W4Region.limit
    have h1 := W4Region.base_mod8 w4 .w4Table
    have h2 := W4Region.size_mod8 w4 .w4Table
    omega
  have hoff8 : offset + 8 ≤ w4TotalScratchBytes w4 := by omega
  have hlt64 : bkzHeap p k a b + offset < 2 ^ 64 := by omega
  have htoNat : (BitVec.ofNat 64 (bkzHeap p k a b + offset)).toNat = bkzHeap p k a b + offset :=
    Nat.mod_eq_of_lt hlt64
  have hcont : regionContains (w4ExtRegs w4 esc p k S a b).scratch (bkzHeap p k a b + offset) 8 = true := by
    apply decide_eq_true
    change bkzHeap p k a b ≤ bkzHeap p k a b + offset ∧
      bkzHeap p k a b + offset + 8 ≤ bkzHeap p k a b + (w4ExtRegs w4 esc p k S a b).scratch.2
    omega
  have hvalid : accessValid (BitVec.ofNat 64 (bkzHeap p k a b + offset)) 8 = true := by
    unfold accessValid rangeValid MEMORY_BYTES
    rw [htoNat]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by have ha := bkzHeap_aligned p k a b; omega⟩
  refine ⟨?_, ?_, hvalid⟩
  · unfold MemoryCopy.allows MemoryRegions.permits
    rw [htoNat]; simp [hcont]
  · unfold MemoryCopy.allows MemoryRegions.permits
    rw [htoNat]; simp [hcont]

/-- Helper: every Wave-4 region before `.w4Table` has `limit ≤ W4Region.w4Table.base w4 < 2 ^ 44`. -/
theorem W4SpaceOk.region_limit_lt_44 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (r : W4Region) (hne : r ≠ .w4Table) :
    r.limit w4 < 2 ^ 44 := by
  have hbase := hs.w4_tbl_base_lt
  have hle : r.limit w4 ≤ W4Region.w4Table.base w4 := by
    rcases W4Region.apart w4 r .w4Table hne with h1 | h2
    · exact h1
    · exfalso
      have he := r.extent w4
      have htab_pos : 0 < W4Region.w4Table.size w4 := by
        unfold W4Region.size W4Region.stride W4Region.count W4_ENTRY_BYTES
        dsimp only
        exact Nat.mul_pos (by decide) (Nat.two_pow_pos w4.mLog2)
      have htot : W4Region.w4Table.limit w4 = w4TotalScratchBytes w4 := rfl
      have hbase_le : r.base w4 ≤ r.limit w4 := Nat.le_add_right _ _
      have hlim_le : r.limit w4 ≤ w4TotalScratchBytes w4 := he.2
      unfold W4Region.limit at h2 htot
      have hlt_ord : r.ord < W4Region.w4Table.ord := by
        cases r <;> (try exact absurd rfl hne) <;> decide
      have hlim_eq : r.limit w4 = w4PrefixBase w4 (r.ord + 1) := by
        cases r <;> (try exact absurd rfl hne) <;> rfl
      have hmono : ∀ n m, n ≤ m → w4PrefixBase w4 n ≤ w4PrefixBase w4 m := by
        intro n m hnm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
        induction d with | zero => simp | succ d ih => rw [← Nat.add_assoc]; exact le_trans (ih (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
      have h1' : r.limit w4 ≤ W4Region.w4Table.base w4 := by
        rw [hlim_eq]; exact hmono (r.ord + 1) W4Region.w4Table.ord hlt_ord
      omega
  omega

theorem W4SpaceOk.w4Word_offset_lt_44 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (wk : W4WordKind) (hne : wk ≠ .w4Table)
    (idx : Nat) (hwp : (⟨wk, idx⟩ : W4Word).placed w4) :
    wk.toRegion.base w4 + 8 * idx < 2 ^ 44 := by
  have he := (⟨wk, idx⟩ : W4Word).extent w4 hwp
  have hrne : wk.toRegion ≠ .w4Table := fun h => hne (W4WordKind.toRegion_inj h)
  have hlim := hs.region_limit_lt_44 wk.toRegion hrne
  unfold W4Word.offset W4WordKind.base at he
  dsimp only at he
  omega

theorem W4SpaceOk.w4Region_base_lt_44 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (r : W4Region) :
    r.base w4 < 2 ^ 44 := by
  by_cases hr : r = .w4Table
  · subst hr; exact hs.w4_tbl_base_lt
  · have hlim := hs.region_limit_lt_44 r hr
    unfold W4Region.limit at hlim; omega

theorem W4SpaceOk.w4SavedDet_base16_lt_44 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) :
    W4Region.w4SavedDet.base w4 + 16 < 2 ^ 44 ∧ W4Region.w4SavedDet.stride w4 < 2 ^ 33 := by
  have hlim := hs.region_limit_lt_44 .w4SavedDet (by decide)
  have hst_eq : W4Region.w4SavedDet.stride w4 = 16 + 8 * w4.bkzCfg.capC := rfl
  have hsz_eq : W4Region.w4SavedDet.size w4 = (16 + 8 * w4.bkzCfg.capC) * 32 := rfl
  have hcap := hs.capC_lt
  unfold W4Region.limit at hlim
  rw [hsz_eq] at hlim
  rw [hst_eq]
  omega

/-! ## Section 2: `W4CoreInv`, `W4SubSolverCerts`, & Wave-3 Exit / Patch Bridges -/

/-- Unified Wave-4 core invariant pairing `W3CoreInv` (at tight `w4SpaceBitsW3`) with `W4Realizes`. -/
structure W4CoreInv {maxDim S a b p k : Nat} (w4 : W4Config) (esc : W4EscParams)
    (basis : Basis k) (bMat : Hex.Matrix Int k k) (s : State)
    (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
    (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word) : Prop where
  w3 : W3CoreInv (maxDim := maxDim) (S := w4SpaceBitsW3 maxDim w4.bkzCfg a b) (a := a) (b := b) (p := p)
    w4.bkzCfg basis bMat s live w3Live cells w3Cells words w3Words
  realizes : W4Realizes w4 s (bkzHeap p k a b) live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words

/-- Helper: preserve `W4CoreInv` across any state transition that keeps `x29`, `x30`, `ControlFrame`,
and updates only `W4Word`/`W4Cell`/`W3Word` (leaving `cells`, `bMat` intact). -/
theorem W4CoreInv.of_w4_step {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {basis : Basis k} {bMat : Hex.Matrix Int k k} {s t : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live w4Live' : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells w4Cells' : W4Cell → Int}
    {words : BkzWord → Word} {w3Words w3Words' : W3Word → Word} {w4Words w4Words' : W4Word → Word}
    (core : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (h29 : t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : t.getReg .x30 = BitVec.ofNat 64 k)
    (hcf : ControlFrame s t (bkzHeap p k a b))
    (hreal : W4Realizes w4 t (bkzHeap p k a b) live w3Live w4Live' cells w3Cells w4Cells' words w3Words' w4Words') :
    W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
      live w3Live w4Live' cells w3Cells w4Cells' words w3Words' w4Words' where
  w3 := ⟨h29, h30, (hcf 1 (by decide)).trans core.w3.slotDest, (hcf 2 (by decide)).trans core.w3.slotDim,
    hreal.w3, core.w3.consts, core.w3.constOne, core.w3.nativeState, core.w3.memLattice, core.w3.fullDet⟩
  realizes := hreal

/-- Bundled Wave-3 sub-solver certificates for dispatching `IDX_W3_LAUNCH_SUB` inside Wave 4. -/
structure W4SubSolverCerts (w4 : W4Config) where
  hb1_2     : 2 ≤ w4.bkzCfg.betaLvl1
  hb1_64    : w4.bkzCfg.betaLvl1 ≤ 64
  hb1_le    : w4.bkzCfg.betaLvl1 ≤ w4.bkzCfg.beta
  hb1_lt32  : w4.bkzCfg.betaLvl1 < 2 ^ 32
  hb2_lt33  : w4.bkzCfg.betaLvl2 < 2 ^ 33
  hβ2       : 2 ≤ w4.bkzCfg.beta
  hβ90      : w4.bkzCfg.beta ≤ 90
  ht1_lt    : w4.bkzCfg.tours1 < w4.bkzCfg.tours
  ht_lt     : w4.bkzCfg.tours < 2 ^ 32
  ch0       : ChernoffSpec w4.bkzCfg.betaLvl1
  node1Top  : Nat
  node1In   : Nat
  node2     : Nat
  hCert1Top : w4.bkzCfg.betaLvl1 < w4.bkzCfg.beta →
    SlideDualCertProvider w4.bkzCfg.betaLvl1 (min (2 * w4.bkzCfg.betaLvl1) w4.bkzCfg.beta) node1Top
  hLvl2     : 2 * w4.bkzCfg.betaLvl1 < w4.bkzCfg.beta →
    w4.bkzCfg.betaLvl1 < w4.bkzCfg.betaLvl2 ∧
    w4.bkzCfg.betaLvl2 ≤ 2 * w4.bkzCfg.betaLvl1 ∧
    w4.bkzCfg.betaLvl2 ≤ 90 ∧
    w4.bkzCfg.beta ≤ w4.bkzCfg.betaLvl2 + w4.bkzCfg.betaLvl1 - 1 ∧
    SlideDualCertProvider w4.bkzCfg.betaLvl1 w4.bkzCfg.betaLvl2 node1In ∧
    SlideDualCertProvider w4.bkzCfg.betaLvl2 w4.bkzCfg.beta node2

/-- Effective inner clean block size `b1` returned by `W3FrameClean` for a block of size `β`. -/
def w4SlideB1Eff (cfg : BkzConfig) (β : Nat) : Nat :=
  if 2 * cfg.betaLvl1 < β then cfg.betaLvl2 else cfg.betaLvl1

/-- Cycle cap for one Wave-4 `SLIDE_CALL` round trip (`IDX_W4_SLIDE_CALL → IDX_W4_ENTRY`). -/
def w4SlideCallCap (w4 : W4Config) (maxDim ch0Node node1Top node1In node2 : Nat) : Nat :=
  w3StageBStepCap w4.bkzCfg maxDim ch0Node node1Top node1In node2 + 120

private theorem bv_sub_one {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (-1) = BitVec.ofNat 64 (n - 1) := by
  have hm1 : signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hm1, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

private theorem w3Persist_lt {cfg : BkzConfig} (hcfg : cfg.valid) (idx : Nat) (hi : idx < 32) :
    W3WordKind.w3Persist.base cfg + 8 * idx < 2 ^ 44 := by
  have he := (W3Word.extent cfg ⟨.w3Persist, idx⟩ (by change idx < 32; exact hi)).2
  have hr := (W3Region.extent cfg .w3Persist).2
  have hlt := w3TotalScratchBytes_lt_44 hcfg
  change W3WordKind.w3Persist.base cfg + 8 * idx + 8 ≤ W3Region.limit cfg .w3Persist at he
  omega

private theorem w3Persist_placed {cfg : BkzConfig} (idx : Nat) (hi : idx < 32) :
    (W3Word.mk .w3Persist idx).placed cfg := by
  change idx < 32; exact hi

private structure Blk41Slices (cfg : BkzConfig) : Prop where
  o0  : CodeSlice (bkzImage cfg) 7225 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  o1  : CodeSlice (bkzImage cfg) 7233 [.LD .x21 .x18 16, .ADDI .x22 .x30 (-1), .BLTU .x21 .x22 8, .JAL .x0 (jalOff 7236 IDX_W3_W3_OUTER_TOUR_END), .LD .x22 .x18 8]
  o2  : CodeSlice (bkzImage cfg) 7238 (loadConst5 .x23 cfg.tours1)
  o3  : CodeSlice (bkzImage cfg) 7243 [.BLTU .x22 .x23 8, .JAL .x0 (jalOff 7244 IDX_W3_W3_OUTER_STAGEB)]
  o4  : CodeSlice (bkzImage cfg) 7245 (loadConst5 .x24 cfg.betaLvl1)
  o5  : CodeSlice (bkzImage cfg) 7250 [.JAL .x0 (jalOff 7250 IDX_W3_W3_OUTER_LAUNCH)]
  o6  : CodeSlice (bkzImage cfg) 7251 (loadConst5 .x24 cfg.beta)
  o7  : CodeSlice (bkzImage cfg) 7256 [.ADD .x22 .x21 .x24, .BLTU .x22 .x30 8, .ADDI .x22 .x30 0, .ADDI .x23 .x0 0, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 7261 IDX_W3_LAUNCH_SUB)]
  o8  : CodeSlice (bkzImage cfg) 7262 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  o9  : CodeSlice (bkzImage cfg) 7270 [.LD .x21 .x18 8, .ADDI .x21 .x21 1, .SD .x18 .x21 8, .LD .x22 .x18 24, .BEQ .x22 .x0 8, .JAL .x0 (jalOff 7275 IDX_W3_W3_OUTER_CHK_DONE)]
  o10 : CodeSlice (bkzImage cfg) 7276 (loadConst5 .x23 (cfg.tours1 + 1))
  o11 : CodeSlice (bkzImage cfg) 7281 [.BLTU .x21 .x23 8, .JAL .x0 (jalOff 7282 IDX_EXIT), .ADDI .x21 .x23 (-1), .SD .x18 .x21 8]
  o12 : CodeSlice (bkzImage cfg) 7285 (loadConst5 .x22 cfg.tours)
  o13 : CodeSlice (bkzImage cfg) 7290 [.BLTU .x21 .x22 8, .JAL .x0 (jalOff 7291 IDX_EXIT), .SD .x18 .x0 16, .SD .x18 .x0 24, .JAL .x0 (jalOff 7294 IDX_W3_OUTER_LOOP)]

private theorem blk41Slices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : Blk41Slices cfg := by
  have hb := (w3BlockSlices cfg hw3).b41
  unfold blk41_w3OuterLoop at hb
  have ⟨o0, hb⟩  := hb.seq_cons_eq (next := 7233) (by unfold IDX_W3_OUTER_LOOP; rfl)
  have ⟨o1, hb⟩  := hb.seq_cons_eq (next := 7238) (by simp)
  have ⟨o2, hb⟩  := hb.seq_cons_eq (next := 7243) (by simp [loadConst5])
  have ⟨o3, hb⟩  := hb.seq_cons_eq (next := 7245) (by simp)
  have ⟨o4, hb⟩  := hb.seq_cons_eq (next := 7250) (by simp [loadConst5])
  have ⟨o5, hb⟩  := hb.seq_cons_eq (next := 7251) (by simp)
  have ⟨o6, hb⟩  := hb.seq_cons_eq (next := 7256) (by simp [loadConst5])
  have ⟨o7, hb⟩  := hb.seq_cons_eq (next := 7262) (by simp)
  have ⟨o8, hb⟩  := hb.seq_cons_eq (next := 7270) (by simp [loadWordAddrConst, loadConst7])
  have ⟨o9, hb⟩  := hb.seq_cons_eq (next := 7276) (by simp)
  have ⟨o10, hb⟩ := hb.seq_cons_eq (next := 7281) (by simp [loadConst5])
  have ⟨o11, hb⟩ := hb.seq_cons_eq (next := 7285) (by simp)
  have ⟨o12, hb⟩ := hb.seq_cons_eq (next := 7290) (by simp [loadConst5])
  have ⟨o13, _⟩  := hb.seq_cons_eq (next := 7295) (by simp)
  exact ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13⟩

/-- Exact `IDX_W3_OUTER_LOOP → IDX_EXIT` exit lemma when `pos = k` and `tour = cfg.tours`
(`cfg.tours1 < cfg.tours`): preserves `W3P_ACTIVE` and ALL words other than `W3P_OUTER_TOUR`! -/
theorem blk41_w3OuterLoop_exit_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k : Nat} {changed : Bool}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024)
    (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 32)
    (hWTour : w3Words ⟨.w3Persist, W3P_OUTER_TOUR⟩ = BitVec.ofNat 64 cfg.tours)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 k)
    (hWChg : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if changed then 1 else 0))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_OUTER_LOOP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 48 ∧
      t.pc = pcAt IDX_EXIT ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_OUTER_TOUR⟩ → w3Words' w = w3Words w) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  let sl := blk41Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := HermiteSVP.Bkz.EnumWeights.ex_loadWordAddrConst (regions := regions) (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.o0 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word_off (regions := regions) (k := 2) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.o1 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist (w3Persist_placed 2 (by decide)) r1_18
  obtain ⟨s3, c3, pc3, m3, r3_22, r3⟩ := ex_addi (regions := regions) (by omega) .x22 .x30 (by decide) (-1)
    (codeSlice_at_eq sl.o1 1 (by decide) rfl) s2 pc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 k := (r3 .x21 (by decide)).trans (r2_21.trans hWPos)
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 (k - 1) := by
    rw [r3_22, r2 .x30 (by decide), r1 .x30 (by decide), h30]
    exact bv_sub_one hk1 (by omega)
  obtain ⟨s4, bs4, c4, hbs4, pc4, m4, r4⟩ := ex_bltu_jal (regions := regions) (by omega) (by unfold IDX_W3_W3_OUTER_TOUR_END; omega)
    .x21 .x22 (codeSlice_at_eq sl.o1 2 (by decide) rfl) (codeSlice_at_eq sl.o1 3 (by decide) rfl) s3 pc3
  have hge_pos : ¬ ((s3.getReg .x21).toNat < (s3.getReg .x22).toNat) := by
    rw [h3_21, h3_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [ite_eq_right hge_pos] at pc4
  have hm04 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
  have h29_4 : s4.getReg .x29 = BitVec.ofNat 64 heap := (r4 .x29).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29)))
  have h30_4 : s4.getReg .x30 = BitVec.ofNat 64 k := (r4 .x30).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans h30)))
  obtain ⟨s5, c5, pc5, m5, r5_18, r5⟩ := HermiteSVP.Bkz.EnumWeights.ex_loadWordAddrConst (regions := regions) (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.o8 s4 pc4 h29_4
  obtain ⟨s6, c6, pc6, m6, r6_21, r6⟩ := ex_w3_load_word_off (regions := regions) (k := 1) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.o9 0 (by decide) rfl) s5 pc5 (hreal0.of_mem_eq (m5.trans hm04)) acc .w3Persist (w3Persist_placed 1 (by decide)) r5_18
  obtain ⟨s7, c7, pc7, m7, r7_21, r7⟩ := ex_addi (regions := regions) (by omega) .x21 .x21 (by decide) 1
    (codeSlice_at_eq sl.o9 1 (by decide) rfl) s6 pc6
  have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 (cfg.tours + 1) := by
    rw [r7_21, r6_21, show w3Words ⟨.w3Persist, 0 + 1⟩ = BitVec.ofNat 64 cfg.tours from hWTour,
      show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have h7_18 : s7.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r7 .x18 (by decide)).trans ((r6 .x18 (by decide)).trans r5_18)
  obtain ⟨s8, c8, pc8, hr8, hcf8, r8⟩ := ex_w3_store_word_off (regions := regions) (k := 1) (by omega) .x18 .x21 (by decide)
    (codeSlice_at_eq sl.o9 2 (by decide) rfl) s7 pc7 (hreal0.of_mem_eq (m7.trans (m6.trans (m5.trans hm04)))) acc .w3Persist (w3Persist_placed 1 (by decide)) h7_18
  obtain ⟨s9, c9, pc9, m9, r9_22, r9⟩ := ex_w3_load_word_off (regions := regions) (k := 3) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.o9 3 (by decide) rfl) s8 pc8 hr8 acc .w3Persist (w3Persist_placed 3 (by decide)) ((r8 .x18).trans h7_18)
  obtain ⟨s10, bs10, c10, hbs10, pc10, m10, r10⟩ := ex_beq_jal (regions := regions) (by omega) (by unfold IDX_W3_W3_OUTER_CHK_DONE; omega)
    .x22 .x0 (codeSlice_at_eq sl.o9 4 (by decide) rfl) (codeSlice_at_eq sl.o9 5 (by decide) rfl) s9 pc9
  have h9_22 : s9.getReg .x22 = BitVec.ofNat 64 (if changed then 1 else 0) := by
    rw [r9_22]; simp only [updateMap]; rw [ite_eq_right (by decide)]; exact hWChg
  have h29_10 : s10.getReg .x29 = BitVec.ofNat 64 heap :=
    (r10 .x29).trans ((r9 .x29 (by decide)).trans ((r8 .x29).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans h29_4)))))
  have h30_10 : s10.getReg .x30 = BitVec.ofNat 64 k :=
    (r10 .x30).trans ((r9 .x30 (by decide)).trans ((r8 .x30).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans h30_4)))))
  have h10_21 : s10.getReg .x21 = BitVec.ofNat 64 (cfg.tours + 1) :=
    (r10 .x21).trans ((r9 .x21 (by decide)).trans ((r8 .x21).trans h7_21))
  have hcf0_10 : ControlFrame s0 s10 heap := fun slot hs64 =>
    (congrFun (m10.trans m9) _).trans ((hcf8 slot hs64).trans (congrFun (m7.trans (m6.trans (m5.trans hm04))) _))
  have hoth_w : ∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_OUTER_TOUR⟩ →
      updateMap w3Words ⟨.w3Persist, 0 + 1⟩ (s7.getReg .x21) w = w3Words w := by
    intro w hne; unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 1⟩ from hne)]
  have hc_to10 := ((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10
  cases hch : changed with
  | true =>
    have hne0 : ¬ (s9.getReg .x22 = s9.getReg .x0) := by rw [h9_22, hch, MachineState.getReg_x0]; decide
    rw [ite_eq_right hne0] at pc10
    obtain ⟨d1, cd1, pcd1, md1, rd1_22, rd1⟩ := ex_loadConst5 (regions := regions) (by omega) .x22 (by decide) cfg.tours (by omega) sl.o12 s10 pc10
    obtain ⟨d2, bsd2, cd2, hbsd2, pcd2, md2, rd2⟩ := ex_bltu_jal (regions := regions) (by omega) (by unfold IDX_EXIT; omega)
      .x21 .x22 (codeSlice_at_eq sl.o13 0 (by decide) rfl) (codeSlice_at_eq sl.o13 1 (by decide) rfl) d1 pcd1
    have hnot : ¬ ((d1.getReg .x21).toNat < (d1.getReg .x22).toNat) := by
      rw [rd1 .x21 (by decide), h10_21, rd1_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pcd2
    exact ⟨d2, _, _, (hc_to10.trans cd1).trans cd2, by omega, pcd2,
      (hr8.of_mem_eq (m10.trans m9)).of_mem_eq (md2.trans md1), hoth_w,
      hcf0_10.trans (CellControl64.of_memory (md2.trans md1)),
      (rd2 .x29).trans ((rd1 .x29 (by decide)).trans h29_10),
      (rd2 .x30).trans ((rd1 .x30 (by decide)).trans h30_10)⟩
  | false =>
    have heq0 : s9.getReg .x22 = s9.getReg .x0 := by rw [h9_22, hch, MachineState.getReg_x0]; rfl
    rw [ite_eq_left heq0] at pc10
    obtain ⟨s11, c11, pc11, m11, r11_23, r11⟩ := ex_loadConst5 (regions := regions) (by omega) .x23 (by decide) (cfg.tours1 + 1) (by omega) sl.o10 s10 pc10
    obtain ⟨s12, bs12, c12, hbs12, pc12, m12, r12⟩ := ex_bltu_jal (regions := regions) (by omega) (by unfold IDX_EXIT; omega)
      .x21 .x23 (codeSlice_at_eq sl.o11 0 (by decide) rfl) (codeSlice_at_eq sl.o11 1 (by decide) rfl) s11 pc11
    have hnot : ¬ ((s11.getReg .x21).toNat < (s11.getReg .x23).toNat) := by
      rw [r11 .x21 (by decide), h10_21, r11_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc12
    exact ⟨s12, _, _, (hc_to10.trans c11).trans c12, by omega, pc12,
      (hr8.of_mem_eq (m10.trans m9)).of_mem_eq (m12.trans m11), hoth_w,
      hcf0_10.trans (CellControl64.of_memory (m12.trans m11)),
      (r12 .x29).trans ((r11 .x29 (by decide)).trans h29_10),
      (r12 .x30).trans ((r11 .x30 (by decide)).trans h30_10)⟩

/-- Exact 2-cycle patched exit bridge: `IDX_EXIT (5381) → W4_PATCH_IDX (5382) → IDX_W4_ENTRY (8545)`. -/
theorem blk22_exit_to_w4_entry_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    (hw3 : w4.bkzCfg.w3Mode = true)
    (s : State) (hpc : s.pc = pcAt IDX_EXIT) :
    ∃ t, Cps (w4Image w4 esc) regions s t 2 2 ∧ t.pc = pcAt IDX_W4_ENTRY ∧ t.mem = s.mem ∧
      (∀ r, r ≠ .x21 → t.getReg r = s.getReg r) := by
  have h5381 : ((w4Image w4 esc).code[IDX_EXIT]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 0)) := by
    rw [(w4Image_patched w4 esc hw3).agree_w3 IDX_EXIT (by unfold IDX_EXIT W3_TOTAL_CODE_LEN; decide)
      (by unfold IDX_EXIT W4_PATCH_IDX; decide)]
    exact (bkzBlockSlices w4.bkzCfg).b22 0 (by decide)
  obtain ⟨s1, c1, pc1, m1, _, r1⟩ := ex_addi (regions := regions) (by unfold IDX_EXIT; decide) .x21 .x0 (by decide) 0 h5381 s hpc
  have h5382 : ((w4Image w4 esc).code[W4_PATCH_IDX]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff W4_PATCH_IDX IDX_W4_ENTRY))) :=
    w4Image_patch_5382 w4 esc hw3
  obtain ⟨s2, c2, pc2, m2, r2⟩ := ex_jal_x0 (regions := regions) (by unfold W4_PATCH_IDX IDX_EXIT; decide)
    (by unfold IDX_W4_ENTRY; decide) h5382 s1 (by simpa only [W4_PATCH_IDX] using pc1)
  exact ⟨s2, c1.trans c2, pc2, m2.trans m1, fun r hr => (r2 r).trans (r1 r hr)⟩

/-! ## Section 3: Master `SLIDE_CALL` Sub-Solver Execution Theorem (`w4_slide_call_at`) -/

/-- **Master `SLIDE_CALL` Execution Theorem** (`IDX_W4_SLIDE_CALL → IDX_W4_ENTRY`):
executes ANY Primal (`mode = false`) or Dual (`mode = true`) sub-block `[base, stop)`
by writing the Wave-3 outer-loop sentinel (`pos := k - 1`, `tour := cfg.tours`, `changed := 0`, `sp := 0`),
running `w3_direct_launch_at` / `w3_level1_solve_at_w4` / `w3_level2_solve_at_w4` + `blk41_w3OuterLoop_exit_at`
on `bkzImage`, transporting seamlessly to `(w4Image w4 esc)` via `transport_w3_to_w4` + `of_w3_frame`,
and jumping through `IDX_EXIT → 5382 → IDX_W4_ENTRY`!

ALL `w4Live`, `w4Cells`, and `w4Words` are preserved BIT-FOR-BIT, and `W3P_ACTIVE = 1#64` holds at exit! -/
theorem w4_slide_call_at {maxDim S a b p k base stop : Nat} {w4 : W4Config} {esc : W4EscParams}
    {mode : Bool}
    (hs : W4SpaceOk maxDim w4 esc S a b)
    (certs : W4SubSolverCerts w4)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hpos : base + 2 ≤ stop) (hstop : stop ≤ k)
    (hsB : stop - base ≤ w4.bkzCfg.beta) (hsD : stop - base ≤ dualNuDim w4.bkzCfg)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b0 s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_SLIDE_CALL)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0))
    (hWAct : stop - base ≤ w4.bkzCfg.betaLvl1 → w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1) :
    let cap := w4SlideCallCap w4 maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2
    ∃ (b1 : Hex.Matrix Int k k) (och1 lastCh : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (w4Image w4 esc) (some (w4ExtRegs w4 esc p k S a b)) s0 t steps cycles ∧
      steps ≤ cap ∧ cycles ≤ cap ∧
      t.pc = pcAt IDX_W4_ENTRY ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
        live' w3Live' w4Live cells' w3Cells' w4Cells words' w3Words' w4Words ∧
      w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      W3SubRel base stop hpos hstop mode false false och1 lastCh b0 b1 ∧
      (lastCh = false →
        base + w4SlideB1Eff w4.bkzCfg (stop - base) < stop →
        W3FrameClean b1 (if mode then 1 else 0) base stop
          (w4SlideB1Eff w4.bkzCfg (stop - base))
          (by unfold w4SlideB1Eff; split_ifs with h2
              · have := (certs.hLvl2 (by omega)).1; have := certs.hb1_2; omega
              · have := certs.hb1_2; omega) hstop) := by
  intro cap
  have hregs_sub := hs.w3Regs_sub hkp hp
  have hw3_sp := hs.toW3
  have hacc := hs.w4Access hkp hp
  have hacc_w3 := hw3_sp.w3Access hkp hp
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hcfg := hs.cfg_valid
  have hw3 := hs.w3_on
  have hwp_lt : ∀ i < 5, W3Region.w3Persist.base w4.bkzCfg + 8 * i < 2 ^ 44 := fun i hi => by
    have h := w3Persist_lt hcfg i (by omega)
    simpa [W3WordKind.base, W3WordKind.toRegion] using h
  -- Step 1: Execute `segW4_SLIDE_CALL` (`IDX_W4_SLIDE_CALL → IDX_W3_LAUNCH_SUB`, 44 cycles!)
  have hsSC := (w4Segs_SLIDE_DISPATCH w4 esc hw3).seg_SLIDE_CALL
  unfold segW4_SLIDE_CALL at hsSC
  obtain ⟨c0, h1⟩ := codeSlice_w4Seq_cons hsSC
  obtain ⟨c1, h2⟩ := codeSlice_w4Seq_cons h1
  obtain ⟨c2, h3⟩ := codeSlice_w4Seq_cons h2
  obtain ⟨c3, h4⟩ := codeSlice_w4Seq_cons h3
  obtain ⟨c4, h5⟩ := codeSlice_w4Seq_cons h4
  obtain ⟨c5, h6⟩ := codeSlice_w4Seq_cons h5
  obtain ⟨c6, h7⟩ := codeSlice_w4Seq_cons h6
  obtain ⟨c7, _⟩ := codeSlice_w4Seq_cons h7
  simp only [List.length_cons, List.length_nil, len_w4SdConst, len_loadConst5, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7
  let regs4 := some (w4ExtRegs w4 esc p k S a b)
  obtain ⟨s1, k1, pc1, m1, r1_5, r1_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_CALL; omega) .x5 .x30 (by decide) (-1) (codeSlice_head c0) s0 hpc0
  have h1_5 : s1.getReg .x5 = BitVec.ofNat 64 (k - 1) := by
    rw [r1_5, core0.w3.reg30]; exact bv_sub_one (by omega) (by omega)
  obtain ⟨s2, k2, pc2, hr2, cf2, r2_oth⟩ := ex_w4_sd_w3p_slice (regions := regs4) (by unfold IDX_W4_SLIDE_CALL; omega) .x5 (by decide)
    2 (w3Persist_placed 2 (by decide)) (hwp_lt 2 (by decide)) c1 s1 pc1 ((r1_oth .x29 (by decide)).trans core0.w3.reg29) (core0.realizes.of_mem_eq m1) hacc
  obtain ⟨s3, k3, pc3, m3, r3_5, r3_oth⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_SLIDE_CALL; omega) .x5 (by decide) w4.bkzCfg.tours (by have := certs.ht_lt; omega) c2 s2 pc2
  obtain ⟨s4, k4, pc4, hr4, cf4, r4_oth⟩ := ex_w4_sd_w3p_slice (regions := regs4) (by unfold IDX_W4_SLIDE_CALL; omega) .x5 (by decide)
    1 (w3Persist_placed 1 (by decide)) (hwp_lt 1 (by decide)) c3 s3 pc3 ((r3_oth .x29 (by decide)).trans ((r2_oth .x29 (by decide)).trans ((r1_oth .x29 (by decide)).trans core0.w3.reg29))) (hr2.of_mem_eq m3) hacc
  obtain ⟨s5, k5, pc5, hr5, cf5, r5_oth⟩ := ex_w4_sd_w3p_slice (regions := regs4) (by unfold IDX_W4_SLIDE_CALL; omega) .x0 (by decide)
    3 (w3Persist_placed 3 (by decide)) (hwp_lt 3 (by decide)) c4 s4 pc4 ((r4_oth .x29 (by decide)).trans ((r3_oth .x29 (by decide)).trans ((r2_oth .x29 (by decide)).trans ((r1_oth .x29 (by decide)).trans core0.w3.reg29)))) hr4 hacc
  obtain ⟨s6, k6, pc6, hr6, cf6, r6_oth⟩ := ex_w4_sd_w3p_slice (regions := regs4) (by unfold IDX_W4_SLIDE_CALL; omega) .x0 (by decide)
    4 (w3Persist_placed 4 (by decide)) (hwp_lt 4 (by decide)) c5 s5 pc5 ((r5_oth .x29 (by decide)).trans ((r4_oth .x29 (by decide)).trans ((r3_oth .x29 (by decide)).trans ((r2_oth .x29 (by decide)).trans ((r1_oth .x29 (by decide)).trans core0.w3.reg29))))) hr5 hacc
  obtain ⟨s7, k7, pc7, m7, r7_24, r7_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_CALL; omega) .x24 .x0 (by decide) 0 (codeSlice_head c6) s6 pc6
  obtain ⟨s8, k8, pc8, m8, r8_oth⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_SLIDE_CALL; omega) (by unfold IDX_W3_LAUNCH_SUB; omega) (codeSlice_head c7) s7 pc7
  have hc_pre := ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8
  have hpres8 : ∀ r, r ∉ [.x5, .x24, .x31] → s8.getReg r = s0.getReg r := fun r hr =>
    (r8_oth r).trans ((r7_oth r (fun h => hr (by simp [h]))).trans ((r6_oth r (fun h => hr (by simp [h]))).trans
      ((r5_oth r (fun h => hr (by simp [h]))).trans ((r4_oth r (fun h => hr (by simp [h]))).trans
        ((r3_oth r (fun h => hr (by simp [h]))).trans ((r2_oth r (fun h => hr (by simp [h]))).trans
          (r1_oth r (fun h => hr (by simp [h])))))))))
  have hcf8 : ControlFrame s0 s8 (bkzHeap p k a b) := fun slot hsl =>
    (congrFun (m8.trans m7) _).trans ((cf6 slot hsl).trans ((cf5 slot hsl).trans ((cf4 slot hsl).trans
      ((congrFun m3 _).trans ((cf2 slot hsl).trans (congrFun m1 _))))))
  have hr8 := hr6.of_mem_eq (m8.trans m7)
  have core8 := core0.of_w4_step ((hpres8 .x29 (by decide)).trans core0.w3.reg29)
    ((hpres8 .x30 (by decide)).trans core0.w3.reg30) hcf8 hr8
  have h8_21 : s8.getReg .x21 = BitVec.ofNat 64 base := (hpres8 .x21 (by decide)).trans h21
  have h8_22 : s8.getReg .x22 = BitVec.ofNat 64 stop := (hpres8 .x22 (by decide)).trans h22
  have h8_23 : s8.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) := (hpres8 .x23 (by decide)).trans h23
  have h8_24 : s8.getReg .x24 = BitVec.ofNat 64 0 := by rw [r8_oth .x24, r7_24, MachineState.getReg_x0]; decide
  -- Collect updated `w3Words` values in `hr8`:
  have hW8_sp : (fun x => if x = ⟨.w3Persist, 4⟩ then s5.getReg .x0 else if x = ⟨.w3Persist, 3⟩ then s4.getReg .x0 else if x = ⟨.w3Persist, 1⟩ then s3.getReg .x5 else if x = ⟨.w3Persist, 2⟩ then s1.getReg .x5 else w3Words x) ⟨.w3Persist, W3P_SP⟩ = 0#64 := by
    simp [W3P_SP, MachineState.getReg_x0]
  have hW8_och : (fun x => if x = ⟨.w3Persist, 4⟩ then s5.getReg .x0 else if x = ⟨.w3Persist, 3⟩ then s4.getReg .x0 else if x = ⟨.w3Persist, 1⟩ then s3.getReg .x5 else if x = ⟨.w3Persist, 2⟩ then s1.getReg .x5 else w3Words x) ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if false then 1 else 0) := by
    simp [W3P_OUTER_CHANGED, MachineState.getReg_x0]
  have hW8_tour : (fun x => if x = ⟨.w3Persist, 4⟩ then s5.getReg .x0 else if x = ⟨.w3Persist, 3⟩ then s4.getReg .x0 else if x = ⟨.w3Persist, 1⟩ then s3.getReg .x5 else if x = ⟨.w3Persist, 2⟩ then s1.getReg .x5 else w3Words x) ⟨.w3Persist, W3P_OUTER_TOUR⟩ = BitVec.ofNat 64 w4.bkzCfg.tours := by
    simp [W3P_OUTER_TOUR, r3_5]
  have hW8_pos : (fun x => if x = ⟨.w3Persist, 4⟩ then s5.getReg .x0 else if x = ⟨.w3Persist, 3⟩ then s4.getReg .x0 else if x = ⟨.w3Persist, 1⟩ then s3.getReg .x5 else if x = ⟨.w3Persist, 2⟩ then s1.getReg .x5 else w3Words x) ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (k - 1) := by
    simp [W3P_OUTER_POS, h1_5]
  have hW8_act : stop - base ≤ w4.bkzCfg.betaLvl1 →
      (fun x => if x = ⟨.w3Persist, 4⟩ then s5.getReg .x0 else if x = ⟨.w3Persist, 3⟩ then s4.getReg .x0 else if x = ⟨.w3Persist, 1⟩ then s3.getReg .x5 else if x = ⟨.w3Persist, 2⟩ then s1.getReg .x5 else w3Words x) ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 := by
    intro hle; have h := hWAct hle; simp [W3P_ACTIVE] at h ⊢; exact h
  -- Step 2: Run Wave-3 sub-solver (`Level 0` / `Level 1` / `Level 2`) on `bkzImage`!
  have hSub : ∃ (b1 : Hex.Matrix Int k k) (och1 lastCh : Bool) (s9 : State) (st9 cy9 : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage w4.bkzCfg) (some (bkzExtRegs w4.bkzCfg p k (w4SpaceBitsW3 maxDim w4.bkzCfg a b) a b)) s8 s9 st9 cy9 ∧
      st9 ≤ w3StageBStepCap w4.bkzCfg maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 ∧
      cy9 ≤ w3StageBStepCap w4.bkzCfg maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 ∧
      s9.pc = pcAt IDX_W3_OUTER_LOOP ∧
      W3CoreInv (maxDim := maxDim) (S := w4SpaceBitsW3 maxDim w4.bkzCfg a b) (a := a) (b := b) (p := p)
        w4.bkzCfg basis b1 s9 live' w3Live' cells' w3Cells' words' w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_TOUR⟩ = BitVec.ofNat 64 w4.bkzCfg.tours ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 k ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      W3SubRel base stop hpos hstop mode false false och1 lastCh b0 b1 ∧
      (lastCh = false →
        base + w4SlideB1Eff w4.bkzCfg (stop - base) < stop →
        W3FrameClean b1 (if mode then 1 else 0) base stop
          (w4SlideB1Eff w4.bkzCfg (stop - base))
          (by unfold w4SlideB1Eff; split_ifs with h2
              · have := (certs.hLvl2 (by omega)).1; have := certs.hb1_2; omega
              · have := certs.hb1_2; omega) hstop) := by
    by_cases hL0 : stop - base ≤ w4.bkzCfg.betaLvl1
    · obtain ⟨b1, och1, lastCh, s9, st9, cy9, l', w3l', c', w3c', w', w3w', hc9, hst9, hcy9, hpc9, core9,
          hframeW, _, h9_och, _, h9_sp0, _, _, hrel9⟩ :=
        w3_direct_launch_at (sp := 0) (outerPos := k - 1) (mode := mode) (rep := false) (och0 := false)
          hw3_sp certs.hb1_64 (by have := certs.hb1_lt32; omega) certs.ch0
          (by omega) hkp hp hpos hstop hL0 hsB hsD (by decide) (by omega) basis hinput b0 s8
          core8.w3 pc8 h8_21 h8_22 h8_23 h8_24 (fun _ _ => hW8_act hL0) hW8_sp hW8_pos hW8_och
      have hcap0 : w3DirectRunCap w4.bkzCfg maxDim certs.ch0.nodeUB false ≤
          w3StageBStepCap w4.bkzCfg maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 := by
        unfold w3StageBStepCap
        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
      have h9_act_pos := h9_sp0 rfl
      refine ⟨b1, och1, lastCh, s9, st9, cy9, l', w3l', c', w3c', w', w3w', hc9, hst9.trans hcap0, hcy9.trans hcap0,
        by simpa using hpc9, core9, hframeW.1.trans hW8_tour, by simpa [show k - 1 + 1 = k by omega] using h9_act_pos.2,
        h9_och, h9_act_pos.1, hrel9, fun _ hlt => by unfold w4SlideB1Eff at hlt; rw [ite_eq_right (by omega)] at hlt; omega⟩
    · by_cases hL1 : stop - base ≤ 2 * w4.bkzCfg.betaLvl1
      · have hb1_lt : w4.bkzCfg.betaLvl1 < w4.bkzCfg.beta := by omega
        obtain ⟨b1, och1, lastCh, s9, st9, cy9, l', w3l', c', w3c', w', w3w', hc9, hst9, hcy9, hpc9, core9,
            hframeW, h9_och, _, h9_act, h9_pos, hrel9, hfc9⟩ :=
          w3_level1_solve_at_w4 (outerPos := k - 1) (s1Max := min (2 * w4.bkzCfg.betaLvl1) w4.bkzCfg.beta)
            (node1 := certs.node1Top) (mode := mode) (och0 := false)
            hw3_sp certs.hb1_2 certs.hb1_64 certs.hb1_lt32 certs.hb2_lt33 certs.ch0 (certs.hCert1Top hb1_lt)
            (by have := certs.hβ90; omega) (fun _ => by have := certs.hβ90; omega)
            (by omega) hkp hp (by omega) hL1 (by omega) hstop hsB hsD (by omega) basis hinput b0 s8
            core8.w3 pc8 h8_21 h8_22 h8_23 h8_24 hW8_sp hW8_pos hW8_och
        have hcap1 : w3FrameRunCap w4.bkzCfg maxDim w4.bkzCfg.betaLvl1 (min (2 * w4.bkzCfg.betaLvl1) w4.bkzCfg.beta)
            certs.ch0.nodeUB (w3DirectRunCap w4.bkzCfg maxDim certs.ch0.nodeUB true) certs.node1Top false ≤
            w3StageBStepCap w4.bkzCfg maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 := by
          unfold w3StageBStepCap; dsimp only; rw [ite_eq_left hb1_lt]
          exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_add_right _ _)
        refine ⟨b1, och1, lastCh, s9, st9, cy9, l', w3l', c', w3c', w', w3w', hc9, hst9.trans hcap1, hcy9.trans hcap1,
          hpc9, core9, hframeW.1.trans hW8_tour, by simpa [show k - 1 + 1 = k by omega] using h9_pos,
          h9_och, h9_act, hrel9, fun hlc _ => ?_⟩
        have hfc := hfc9 hlc
        have heff : w4SlideB1Eff w4.bkzCfg (stop - base) = w4.bkzCfg.betaLvl1 := by
          unfold w4SlideB1Eff; exact ite_eq_right (by omega)
        simpa only [heff] using hfc
      · have hgt2 : 2 * w4.bkzCfg.betaLvl1 < w4.bkzCfg.beta := by omega
        obtain ⟨hl2_1, hl2_2, hl2_90, hl2_b, hC1, hC2⟩ := certs.hLvl2 hgt2
        obtain ⟨b1, och1, lastCh, s9, st9, cy9, l', w3l', c', w3c', w', w3w', hc9, hst9, hcy9, hpc9, core9,
            hframeW, h9_och, _, h9_act, h9_pos, hrel9, hfc9⟩ :=
          w3_level2_solve_at_w4 (outerPos := k - 1) (node1 := certs.node1In) (node2 := certs.node2)
            (mode := mode) (och0 := false)
            hw3_sp certs.hb1_2 certs.hb1_64 certs.hb1_lt32 certs.hb2_lt33
            hl2_1 hl2_2 hl2_90 hl2_b certs.hβ90 certs.ch0 hC1 hC2
            (by omega) hkp hp (by omega) hstop hsB hsD (by omega) basis hinput b0 s8
            core8.w3 pc8 h8_21 h8_22 h8_23 h8_24 hW8_sp hW8_pos hW8_och
        have hcap2 : w3FrameRunCap w4.bkzCfg maxDim w4.bkzCfg.betaLvl2 w4.bkzCfg.beta certs.ch0.nodeUB
            (w3FrameRunCap w4.bkzCfg maxDim w4.bkzCfg.betaLvl1 w4.bkzCfg.betaLvl2 certs.ch0.nodeUB
              (w3DirectRunCap w4.bkzCfg maxDim certs.ch0.nodeUB true) certs.node1In true) certs.node2 false ≤
            w3StageBStepCap w4.bkzCfg maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 := by
          unfold w3StageBStepCap; dsimp only; rw [ite_eq_left hgt2]
          exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_add_right _ _)
        refine ⟨b1, och1, lastCh, s9, st9, cy9, l', w3l', c', w3c', w', w3w', hc9, hst9.trans hcap2, hcy9.trans hcap2,
          hpc9, core9, hframeW.1.trans hW8_tour, by simpa [show k - 1 + 1 = k by omega] using h9_pos,
          h9_och, h9_act, hrel9, fun hlc _ => ?_⟩
        have hfc := hfc9 hlc
        have heff : w4SlideB1Eff w4.bkzCfg (stop - base) = w4.bkzCfg.betaLvl2 := by
          unfold w4SlideB1Eff; exact ite_eq_left (by omega)
        simpa only [heff] using hfc
  obtain ⟨b1, och1, lastCh, s9, st9, cy9, l', w3l', c', w3c', w', w3w', hc9, hst9, hcy9, hpc9, core9,
      h9_tour, h9_pos, h9_och, h9_act, hrel9, hfc9⟩ := hSub
  -- Step 3: `blk41_w3OuterLoop_exit_at` (`IDX_W3_OUTER_LOOP → IDX_EXIT`, preserving `W3P_ACTIVE = 1#64`!)
  obtain ⟨s10, bs10, w3w10, hc10, hbs10, hpc10, hr10, h10_oth, hcf10, h10_29, h10_30⟩ :=
    blk41_w3OuterLoop_exit_at (changed := och1) hcfg hw3 (by omega) hk1024 certs.ht1_lt certs.ht_lt
      h9_tour h9_pos h9_och hacc_w3 s9 hpc9 core9.reg29 core9.reg30 core9.realizes
  -- Step 4: Transport `s8 → s10` from `bkzImage` to `w4Image` + automatic `W4Realizes` framing!
  have hnotTrap : ¬ OutputTrap s10 :=
    not_outputTrap_of_ge_3600 (by unfold IDX_EXIT; decide) (by unfold IDX_EXIT; decide) hpc10
  obtain ⟨hc_tr, hframe_out⟩ := transport_w3_to_w4 (w4Image_patched w4 esc hw3) hregs_sub (hc9.trans hc10) hnotTrap
  have hframe_w4 : ∀ addr : Word, bkzHeap p k a b + w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES ≤ addr.toNat →
      s10.getMem addr = s8.getMem addr := by
    intro addr hge
    apply hframe_out addr
    have hmax1024 : maxDim ≤ 1024 := hs.maxDim_le
    have hin_le : inputLimbs maxDim ≤ 5 := (CellAbi64.widths maxDim hmax1024).2.1
    have hout_le : outputLimbs maxDim a b ≤ 9 := hs.outLimbs_le
    have hgap_le : (w4SpaceBitsW3 maxDim w4.bkzCfg a b - fixedSpaceBits p k (bkzImage w4.bkzCfg) a b) / 8 ≤
        w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES := by
      unfold w4SpaceBitsW3 fixedSpaceBits inputBytes outputBytes W4_GAP_BYTES
      have h1 : maxDim * maxDim * inputLimbs maxDim ≤ 1024 * 1024 * 5 :=
        Nat.mul_le_mul (Nat.mul_le_mul hmax1024 hmax1024) hin_le
      have h2 : maxDim * outputLimbs maxDim a b ≤ 1024 * 9 := Nat.mul_le_mul hmax1024 hout_le
      rw [Nat.mul_assoc 8 maxDim (outputLimbs maxDim a b)]
      omega
    have hheap_ge_in : DIMENSION_INPUT_BASE + inputBytes p k ≤ bkzHeap p k a b := by
      unfold bkzHeap riscvDimensionOutputBase; omega
    have hheap_ge_out : riscvDimensionOutputBase p k + outputBytes p k a b = bkzHeap p k a b := rfl
    have htot_gap : w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES ≤ w4TotalScratchBytes w4 :=
      le_trans (W4Region.base_ge_w3_gap w4 .w4Persist) (le_trans (Nat.le_add_right _ _) (W4Region.extent w4 .w4Persist).2)
    have hheap_tot : bkzHeap p k a b + w4TotalScratchBytes w4 ≤ 2 ^ 64 := (hs.layout_facts hkp hp).2.2.2
    unfold OutsideRegions bkzExtRegs dimensionRegions
    intro a1 w hcont hw0 _ _ heq
    simp only [Bool.or_eq_true, regionContains, decide_eq_true_eq] at hcont
    have ha1_lt_gap : a1 < bkzHeap p k a b + w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES := by
      rcases hcont with (h | h) | h <;> omega
    have ha1_lt64 : a1 < 2 ^ 64 := by omega
    have hle_a1 : (BitVec.ofNat 64 a1 &&& ~~~7#64).toNat ≤ a1 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha1_lt64]
      exact Nat.and_le_left
    have heq_n := congrArg BitVec.toNat heq
    omega
  have hreal10 : W4Realizes w4 s10 (bkzHeap p k a b) l' w3l' w4Live c' w3c' w4Cells w' w3w10 w4Words :=
    hr8.of_w3_frame hacc.space hr10 hframe_w4
  have h10_dest : s10.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hcf10 1 (by decide)).trans core9.slotDest
  have h10_dim : s10.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
    (hcf10 2 (by decide)).trans core9.slotDim
  -- Step 5: 2-cycle patched exit bridge `IDX_EXIT → 5382 → IDX_W4_ENTRY`!
  obtain ⟨s11, hc11, pc11, m11, r11_oth⟩ := blk22_exit_to_w4_entry_at (regions := regs4) hw3 s10 hpc10
  have hreal11 := hreal10.of_mem_eq m11
  have core11 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 s11
      l' w3l' w4Live c' w3c' w4Cells w' w3w10 w4Words :=
    ⟨⟨(r11_oth .x29 (by decide)).trans h10_29, (r11_oth .x30 (by decide)).trans h10_30,
      (congrFun m11 _).trans h10_dest, (congrFun m11 _).trans h10_dim,
      hreal11.w3, core9.consts, core9.constOne, core9.nativeState, core9.memLattice, core9.fullDet⟩, hreal11⟩
  have h11_act : w3w10 ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 :=
    (h10_oth ⟨.w3Persist, W3P_ACTIVE⟩ (by unfold W3P_ACTIVE W3P_OUTER_TOUR; decide)).trans h9_act
  refine ⟨b1, och1, lastCh, s11, _, _, l', w3l', c', w3c', w', w3w10,
    (hc_pre.trans hc_tr).trans hc11, ?_, ?_, pc11, core11, h11_act, hrel9, hfc9⟩
  · unfold cap w4SlideCallCap; omega
  · unfold cap w4SlideCallCap; omega

/-! ## Section 4: `ENTRY` State Router & `DONE_EXIT` Bridge -/

/-- Exact execution of `segW4_DONE_EXIT → blkW4_DONE_TRAMPOLINE → RESUME_OUTPUT_IDX` (3 cycles, sets `x21 := 0#64`)! -/
theorem blkW4_done_exit_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    (hw3 : w4.bkzCfg.w3Mode = true)
    (s : State) (hpc : s.pc = pcAt IDX_W4_DONE_EXIT) :
    ∃ t, Cps (w4Image w4 esc) regions s t 3 3 ∧ t.pc = pcAt RESUME_OUTPUT_IDX ∧ t.mem = s.mem ∧
      t.getReg .x21 = 0#64 ∧ (∀ r, r ≠ .x21 → t.getReg r = s.getReg r) := by
  have hseg := (w4Segs_ENTRY w4 esc hw3).seg_DONE_EXIT
  unfold segW4_DONE_EXIT at hseg
  obtain ⟨h0, _⟩ := codeSlice_w4Seq_cons hseg
  have htr := (w4BlockSlices w4 esc hw3).blk_DONE_TRAMPOLINE
  unfold blkW4_DONE_TRAMPOLINE at htr
  obtain ⟨t0, ht1⟩ := codeSlice_w4Seq_cons htr
  obtain ⟨t1, _⟩ := codeSlice_w4Seq_cons ht1
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at t1
  obtain ⟨s1, k1, pc1, m1, r1⟩ := ex_jal_x0 (regions := regions) (idx := 8582) (tgt := IDX_W4_DONE_TRAMPOLINE) (by decide)
    (by unfold IDX_W4_DONE_TRAMPOLINE; decide) (by simpa only [IDX_W4_DONE_EXIT] using codeSlice_head h0) s (by simpa only [IDX_W4_DONE_EXIT] using hpc)
  obtain ⟨s2, k2, pc2, m2, r2_21, r2⟩ := ex_addi (regions := regions) (by unfold IDX_W4_DONE_TRAMPOLINE; decide)
    .x21 .x0 (by decide) 0 (codeSlice_head t0) s1 pc1
  obtain ⟨s3, k3, pc3, m3, r3⟩ := ex_jal_x0 (regions := regions) (idx := 13450) (tgt := RESUME_OUTPUT_IDX) (by decide)
    (by unfold RESUME_OUTPUT_IDX; decide) (by simpa only [IDX_W4_DONE_TRAMPOLINE, Nat.reduceAdd] using codeSlice_head t1) s2 (by simpa only [IDX_W4_DONE_TRAMPOLINE, Nat.reduceAdd] using pc2)
  refine ⟨s3, (k1.trans k2).trans k3, pc3, m3.trans (m2.trans m1), ?_,
    fun r hr => (r3 r).trans ((r2 r hr).trans (r1 r))⟩
  rw [r3 .x21, r2_21, MachineState.getReg_x0]; decide

/-- Exact execution of `segW4_ENTRY` (`IDX_W4_ENTRY`):
- `state = 1`: jumps directly to `IDX_W4_SLIDE_AFTER_CALL` (`≤ 13` cycles, mem unchanged);
- `state = 3`: jumps directly to `IDX_W4_ESC_DISPATCH` (`≤ 19` cycles, mem unchanged);
- `state = 0 ∧ k < w4.w4MinDim`: jumps directly to `IDX_W4_DONE_EXIT` (`≤ 30` cycles, mem unchanged);
- `state = 0 ∧ w4.w4MinDim ≤ k`: stores `w4Persist[0] := 1` and jumps to `IDX_W4_SLIDE_INIT` (`≤ 40` cycles)! -/
theorem blkW4_entry_dispatch_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b)
    (hmin_lt : w4.w4MinDim < 2 ^ 33) (hk1024 : k ≤ 1024) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k} {s : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc : s.pc = pcAt IDX_W4_ENTRY)
    (stCode : Nat) (hst : stCode = 0 ∨ stCode = 1 ∨ stCode = 3)
    (hWSt : w4Words ⟨.w4Persist, 0⟩ = BitVec.ofNat 64 stCode) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    (stCode = 1 →
      ∃ t bs, Cps (w4Image w4 esc) regs4 s t bs bs ∧ bs ≤ 14 ∧
        t.pc = pcAt IDX_W4_SLIDE_AFTER_CALL ∧ t.mem = s.mem ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words) ∧
    (stCode = 3 →
      ∃ t bs, Cps (w4Image w4 esc) regs4 s t bs bs ∧ bs ≤ 20 ∧
        t.pc = pcAt IDX_W4_ESC_DISPATCH ∧ t.mem = s.mem ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words) ∧
    (stCode = 0 → k < w4.w4MinDim →
      ∃ t bs, Cps (w4Image w4 esc) regs4 s t bs bs ∧ bs ≤ 30 ∧
        t.pc = pcAt IDX_W4_DONE_EXIT ∧ t.mem = s.mem ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words) ∧
    (stCode = 0 → w4.w4MinDim ≤ k →
      ∃ t bs, Cps (w4Image w4 esc) regs4 s t bs bs ∧ bs ≤ 40 ∧
        t.pc = pcAt IDX_W4_SLIDE_INIT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words
          (fun x => if x = ⟨.w4Persist, 0⟩ then 1#64 else w4Words x)) := by
  intro regs4
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hwp0 : (⟨.w4Persist, 0⟩ : W4Word).placed w4 := by
    change 0 < 32; decide
  have hv0 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 0 hwp0
  have hseg := (w4Segs_ENTRY w4 esc hw3).seg_ENTRY
  unfold segW4_ENTRY at hseg
  obtain ⟨e0, h1⟩ := codeSlice_w4Seq_cons hseg
  obtain ⟨e1, h2⟩ := codeSlice_w4Seq_cons h1
  obtain ⟨e2, h3⟩ := codeSlice_w4Seq_cons h2
  obtain ⟨e3, h4⟩ := codeSlice_w4Seq_cons h3
  obtain ⟨e4, h5⟩ := codeSlice_w4Seq_cons h4
  obtain ⟨e5, h6⟩ := codeSlice_w4Seq_cons h5
  obtain ⟨e6, h7⟩ := codeSlice_w4Seq_cons h6
  obtain ⟨e7, h8⟩ := codeSlice_w4Seq_cons h7
  obtain ⟨e8, h9⟩ := codeSlice_w4Seq_cons h8
  obtain ⟨e9, h10⟩ := codeSlice_w4Seq_cons h9
  obtain ⟨e10, h11⟩ := codeSlice_w4Seq_cons h10
  obtain ⟨e11, _⟩ := codeSlice_w4Seq_cons h11
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadConst5, Nat.add_assoc] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  obtain ⟨s1, c1, pc1, m1, r1_5, r1_oth⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x5 (by decide)
    .w4Persist 0 hwp0 hv0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using e0) s hpc core.w3.reg29 core.realizes hacc
  obtain ⟨s2, c2, pc2, m2, r2_6, r2_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x6 .x0 (by decide) 1 (codeSlice_head e1) s1 pc1
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3_oth⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
    (by unfold IDX_W4_SLIDE_AFTER_CALL; omega) .x5 .x6 (codeSlice_head e2) (codeSlice_head (codeSlice_tail e2)) s2 pc2
  have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 stCode := (r2_oth .x5 (by decide)).trans (r1_5.trans hWSt)
  have h2_6 : s2.getReg .x6 = 1#64 := by rw [r2_6, MachineState.getReg_x0]; decide
  have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r3_oth .x29).trans ((r2_oth .x29 (by decide)).trans ((r1_oth .x29 (by decide) (by decide)).trans core.w3.reg29))
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
    (r3_oth .x30).trans ((r2_oth .x30 (by decide)).trans ((r1_oth .x30 (by decide) (by decide)).trans core.w3.reg30))
  have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 stCode := (r3_oth .x5).trans h2_5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hst1
    have heq : s2.getReg .x5 = s2.getReg .x6 := by rw [h2_5, h2_6, hst1]
    rw [ite_eq_right (not_not.mpr heq)] at pc3
    exact ⟨s3, 9 + 1 + bs3, (c1.trans c2).trans c3, by omega, pc3, hm3,
      core.of_w4_step h3_29 h3_30 (CellControl64.of_memory hm3) (core.realizes.of_mem_eq hm3)⟩
  · intro hst3
    have hne1 : s2.getReg .x5 ≠ s2.getReg .x6 := by rw [h2_5, h2_6, hst3]; decide
    rw [ite_eq_left hne1] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_6, r4_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x6 .x0 (by decide) 2 (codeSlice_head e3) s3 pc3
    obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5_oth⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
      (by unfold IDX_W4_TAIL_AFTER_CALL; omega) .x5 .x6 (codeSlice_head e4) (codeSlice_head (codeSlice_tail e4)) s4 pc4
    have hne2 : s4.getReg .x5 ≠ s4.getReg .x6 := by rw [r4_oth .x5 (by decide), h3_5, r4_6, MachineState.getReg_x0, hst3]; decide
    rw [ite_eq_left hne2] at pc5
    obtain ⟨s6, c6, pc6, m6, r6_6, r6_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x6 .x0 (by decide) 3 (codeSlice_head e5) s5 pc5
    obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7_oth⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
      (by unfold IDX_W4_ESC_DISPATCH; omega) .x5 .x6 (codeSlice_head e6) (codeSlice_head (codeSlice_tail e6)) s6 pc6
    have heq3 : s6.getReg .x5 = s6.getReg .x6 := by
      rw [r6_oth .x5 (by decide), r5_oth .x5, r4_oth .x5 (by decide), h3_5, r6_6, MachineState.getReg_x0, hst3]; decide
    rw [ite_eq_right (not_not.mpr heq3)] at pc7
    have hm7 : s7.mem = s.mem := m7.trans (m6.trans (m5.trans (m4.trans hm3)))
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r7_oth .x29).trans ((r6_oth .x29 (by decide)).trans ((r5_oth .x29).trans ((r4_oth .x29 (by decide)).trans h3_29)))
    have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k :=
      (r7_oth .x30).trans ((r6_oth .x30 (by decide)).trans ((r5_oth .x30).trans ((r4_oth .x30 (by decide)).trans h3_30)))
    exact ⟨s7, _, (((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7, by omega, pc7, hm7,
      core.of_w4_step h7_29 h7_30 (CellControl64.of_memory hm7) (core.realizes.of_mem_eq hm7)⟩
  · intro hst0 hklt
    have hne1 : s2.getReg .x5 ≠ s2.getReg .x6 := by rw [h2_5, h2_6, hst0]; decide
    rw [ite_eq_left hne1] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_6, r4_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x6 .x0 (by decide) 2 (codeSlice_head e3) s3 pc3
    obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5_oth⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
      (by unfold IDX_W4_TAIL_AFTER_CALL; omega) .x5 .x6 (codeSlice_head e4) (codeSlice_head (codeSlice_tail e4)) s4 pc4
    have hne2 : s4.getReg .x5 ≠ s4.getReg .x6 := by rw [r4_oth .x5 (by decide), h3_5, r4_6, MachineState.getReg_x0, hst0]; decide
    rw [ite_eq_left hne2] at pc5
    obtain ⟨s6, c6, pc6, m6, r6_6, r6_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x6 .x0 (by decide) 3 (codeSlice_head e5) s5 pc5
    obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7_oth⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
      (by unfold IDX_W4_ESC_DISPATCH; omega) .x5 .x6 (codeSlice_head e6) (codeSlice_head (codeSlice_tail e6)) s6 pc6
    have hne3 : s6.getReg .x5 ≠ s6.getReg .x6 := by
      rw [r6_oth .x5 (by decide), r5_oth .x5, r4_oth .x5 (by decide), h3_5, r6_6, MachineState.getReg_x0, hst0]; decide
    rw [ite_eq_left hne3] at pc7
    obtain ⟨s8, c8, pc8, m8, r8_8, r8_oth⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x8 (by decide) w4.w4MinDim hmin_lt e7 s7 pc7
    obtain ⟨s9, bs9, c9, hbs9, pc9, m9, r9_oth⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
      (by unfold IDX_W4_DONE_EXIT; omega) .x30 .x8 (codeSlice_head e8) (codeSlice_head (codeSlice_tail e8)) (codeSlice_head (codeSlice_tail (codeSlice_tail e8))) s8 pc8
    have h8_30 : s8.getReg .x30 = BitVec.ofNat 64 k :=
      (r8_oth .x30 (by decide)).trans ((r7_oth .x30).trans ((r6_oth .x30 (by decide)).trans ((r5_oth .x30).trans ((r4_oth .x30 (by decide)).trans h3_30))))
    have hlt_c : (s8.getReg .x30).toNat < (s8.getReg .x8).toNat := by
      rw [h8_30, r8_8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hklt
    rw [ite_eq_left hlt_c] at pc9
    have hm9 : s9.mem = s.mem := m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans hm3)))))
    have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r9_oth .x29 (by decide)).trans ((r8_oth .x29 (by decide)).trans ((r7_oth .x29).trans ((r6_oth .x29 (by decide)).trans ((r5_oth .x29).trans ((r4_oth .x29 (by decide)).trans h3_29)))))
    have h9_30 : s9.getReg .x30 = BitVec.ofNat 64 k := (r9_oth .x30 (by decide)).trans h8_30
    exact ⟨s9, _, (((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9, by omega, pc9, hm9,
      core.of_w4_step h9_29 h9_30 (CellControl64.of_memory hm9) (core.realizes.of_mem_eq hm9)⟩
  · intro hst0 hkge
    have hne1 : s2.getReg .x5 ≠ s2.getReg .x6 := by rw [h2_5, h2_6, hst0]; decide
    rw [ite_eq_left hne1] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_6, r4_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x6 .x0 (by decide) 2 (codeSlice_head e3) s3 pc3
    obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5_oth⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
      (by unfold IDX_W4_TAIL_AFTER_CALL; omega) .x5 .x6 (codeSlice_head e4) (codeSlice_head (codeSlice_tail e4)) s4 pc4
    have hne2 : s4.getReg .x5 ≠ s4.getReg .x6 := by rw [r4_oth .x5 (by decide), h3_5, r4_6, MachineState.getReg_x0, hst0]; decide
    rw [ite_eq_left hne2] at pc5
    obtain ⟨s6, c6, pc6, m6, r6_6, r6_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x6 .x0 (by decide) 3 (codeSlice_head e5) s5 pc5
    obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7_oth⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
      (by unfold IDX_W4_ESC_DISPATCH; omega) .x5 .x6 (codeSlice_head e6) (codeSlice_head (codeSlice_tail e6)) s6 pc6
    have hne3 : s6.getReg .x5 ≠ s6.getReg .x6 := by
      rw [r6_oth .x5 (by decide), r5_oth .x5, r4_oth .x5 (by decide), h3_5, r6_6, MachineState.getReg_x0, hst0]; decide
    rw [ite_eq_left hne3] at pc7
    obtain ⟨s8, c8, pc8, m8, r8_8, r8_oth⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x8 (by decide) w4.w4MinDim hmin_lt e7 s7 pc7
    obtain ⟨s9, bs9, c9, hbs9, pc9, m9, r9_oth⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
      (by unfold IDX_W4_DONE_EXIT; omega) .x30 .x8 (codeSlice_head e8) (codeSlice_head (codeSlice_tail e8)) (codeSlice_head (codeSlice_tail (codeSlice_tail e8))) s8 pc8
    have h8_30 : s8.getReg .x30 = BitVec.ofNat 64 k :=
      (r8_oth .x30 (by decide)).trans ((r7_oth .x30).trans ((r6_oth .x30 (by decide)).trans ((r5_oth .x30).trans ((r4_oth .x30 (by decide)).trans h3_30))))
    have hnotlt : ¬ ((s8.getReg .x30).toNat < (s8.getReg .x8).toNat) := by
      rw [h8_30, r8_8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc9
    obtain ⟨s10, c10, pc10, m10, r10_6, r10_oth⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x6 .x0 (by decide) 1 (codeSlice_head e9) s9 pc9
    have hm10 : s10.mem = s.mem := m10.trans (m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans hm3))))))
    have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r10_oth .x29 (by decide)).trans ((r9_oth .x29 (by decide)).trans ((r8_oth .x29 (by decide)).trans ((r7_oth .x29).trans ((r6_oth .x29 (by decide)).trans ((r5_oth .x29).trans ((r4_oth .x29 (by decide)).trans h3_29))))))
    have h10_30 : s10.getReg .x30 = BitVec.ofNat 64 k := (r10_oth .x30 (by decide)).trans ((r9_oth .x30 (by decide)).trans h8_30)
    have h10_6 : s10.getReg .x6 = 1#64 := by rw [r10_6, MachineState.getReg_x0]; decide
    obtain ⟨s11, c11, pc11, hr11, cf11, r11_oth⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_ENTRY; omega) .x6 (by decide)
      .w4Persist 0 hwp0 hv0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using e10) s10 pc10 h10_29 (core.realizes.of_mem_eq hm10) hacc
    rw [h10_6] at hr11
    obtain ⟨s12, c12, pc12, m12, r12_oth⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_ENTRY; omega)
      (by unfold IDX_W4_SLIDE_INIT; omega) (codeSlice_head e11) s11 pc11
    have hcf12 : ControlFrame s s12 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun m12 _).trans ((cf11 slot hsl).trans (congrFun hm10 _))
    exact ⟨s12, _, ((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12,
      by omega, pc12,
      core.of_w4_step ((r12_oth .x29).trans ((r11_oth .x29 (by decide)).trans h10_29))
        ((r12_oth .x30).trans ((r11_oth .x30 (by decide)).trans h10_30)) hcf12 (hr11.of_mem_eq m12)⟩

end HermiteSVP.W4.ExecutionSlideCall

#print axioms HermiteSVP.W4.ExecutionSlideCall.W4SpaceOk.w3Regs_sub
#print axioms HermiteSVP.W4.ExecutionSlideCall.W4SpaceOk.w4Access
#print axioms HermiteSVP.W4.ExecutionSlideCall.W4SpaceOk.dimensionLayoutValid
#print axioms HermiteSVP.W4.ExecutionSlideCall.w4_slide_call_at
#print axioms HermiteSVP.W4.ExecutionSlideCall.blkW4_entry_dispatch_at
