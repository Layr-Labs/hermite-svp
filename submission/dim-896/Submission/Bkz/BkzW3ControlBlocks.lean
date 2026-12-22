import Submission.Bkz.BkzW3DualInsert
import Submission.Bkz.BkzW2GlobalCoroutine

/-!
# Wave-3 Coroutine Control Blocks & LLL Re-Entry (`blk40..blk44` + `w3_reenter_lll_at`)

Proves exact RV64IM execution & cycle bounds for all Wave-3 control/coroutine machinery:
1. **`W3SpaceOk` & `w3_reenter_lll_at`**: lifts `Initializer64` + `CellOuter64` LLL re-entry
   across `REENTRY_INIT_IDX → 2989 → 3562 → IDX_W2_ENTRY → IDX_W3_ENTRY`, automatically
   preserving ALL `W3Cell` (`w3DualNu`, `w3SavedDet`), `W3Word` (`w3Persist`, `w3DualY`), and
   `BkzWord` entries via `w3_preserve_of_tight_frame`.
2. **The 4 `w3Mode = true` Hook Jumps**: `w3_hook_entry_at`, `w3_hook_enumDone_at`,
   `w3_hook_afterInsert_at`, `w3_hook_afterNoImp_at`.
3. **`blk40_w3Entry_at`** (`7176..7224`) & **`blk41_w3OuterLoop_at`** (`7225..7294`).
4. **`blk42_w3LaunchSub_direct_at`**, **`blk42_w3LaunchSub_push_at`** (`7295..7388`), &
   **`blk43_w3FrameStart_at`** (`7389..7573`).
5. **`blk44_w3FrameStep`** (`7574..8544`):
   - `blk44_afterInsert_at` (`7574..7592`)
   - `blk44_afterNoImp_at` (`7593..7611`)
   - `blk44_subResume_at` (`7612..7631`)
   - `blk44_frameStep_at` (`7632..7987`)
   - `blk44_trimLoop_at` (`7988..8493`)
   - `blk44_afterFinal_at` & `blk44_framePop_at` (`8494..8544`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.W3ControlBlocks

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.EnumWeights
open HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3DualPrep
open HermiteSVP.Bkz.W3DualInsert HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W2GlobalBlocks
open HermiteSVP.Bkz.Transport

/-! ## Section 1: `W3SpaceOk`, 4 Hook Jumps, & `w3_reenter_lll_at` -/

structure W3SpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat) : Prop where
  maxDim_le : maxDim ≤ 1024
  dim_le_cfg : maxDim ≤ cfg.maxDim
  cfg_valid : cfg.valid
  w3_on : cfg.w3Mode = true
  outLimbs_le : outputLimbs maxDim a b ≤ 9
  space_ge : fixedSpaceBits maxDim maxDim (bkzImage cfg) a b + 8 * w3TotalScratchBytes cfg + 8 ≤ S
  space_lt : S < 2 ^ 60

theorem W3SpaceOk.toBkz {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b) : BkzSpaceOk maxDim cfg S a b where
  maxDim_le := hs.maxDim_le
  dim_le_cfg := hs.dim_le_cfg
  cfg_valid := hs.cfg_valid
  outLimbs_le := hs.outLimbs_le
  space_ge := by have hle := totalScratchBytes_le_w3Total cfg; have := hs.space_ge; omega
  space_lt := hs.space_lt

theorem W3SpaceOk.w3_layout_facts {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    w3TotalScratchBytes cfg ≤ (bkzExtRegs cfg p k S a b).scratch.2 ∧
    bkzHeap p k a b + w3TotalScratchBytes cfg ≤ 2 ^ 64 := by
  have hf := hs.toBkz.layout_facts hkp hp
  have hfix := fixedSpaceBits_mono cfg (a := a) (b := b) hkp hp
  have hge := hs.space_ge
  have hlt := hs.space_lt
  have hsc_le : w3TotalScratchBytes cfg ≤ (bkzExtRegs cfg p k S a b).scratch.2 := by
    unfold bkzExtRegs dimensionRegions; dsimp only; omega
  refine ⟨hsc_le, by omega⟩

theorem W3SpaceOk.w3Access {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    W3Access cfg (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) (bkzHeap p k a b) := by
  have hw := hs.w3_layout_facts hkp hp
  exact w3Access_of_regions (bkzHeap_aligned p k a b) hw.2 ⟨le_rfl, Nat.add_le_add_left hw.1 _⟩

theorem W3SpaceOk.bkzTightRegs_sub {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    RegionsSub (bkzTightRegs cfg p k a b) (bkzExtRegs cfg p k S a b) := by
  have hf := hs.toBkz.layout_facts hkp hp
  intro addr width h
  unfold bkzTightRegs bkzExtRegs at *
  simp only [Bool.or_eq_true, regionContains, decide_eq_true_eq] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · have hge : totalScratchBytes cfg ≤ (dimensionRegions p k (bkzImage cfg) S a b).scratch.2 := hf.2.1
    unfold dimensionRegions at hge ⊢
    dsimp only at h hge ⊢
    exact Or.inr ⟨h.1, by omega⟩

private theorem bv_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem codeSlice_prefix {whole : Image} {start : Nat} {xs ys : List Instr}
    (h : CodeSlice whole start (xs ++ ys)) : CodeSlice whole start xs := by
  intro i hi
  have hi' : i < (xs ++ ys).length := by simp; omega
  have := h i hi'
  rwa [List.getElem_append_left hi] at this

private theorem ex_w3_load_frame_ptr8 {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap sp : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hb : start + 22 < 2 ^ 40)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (h0 : CodeSlice (bkzImage cfg) start (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4))
    (h1 : CodeSlice (bkzImage cfg) (start + 8)
      [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
    (h2 : CodeSlice (bkzImage cfg) (start + 12) (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg)))
    (s : State) (hpc : s.pc = pcAt start)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (hSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp) :
    ∃ t, Cps (bkzImage cfg) regions s t 22 22 ∧ t.pc = pcAt (start + 22) ∧ t.mem = s.mem ∧
      t.getReg .x18 = (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * (sp - 1))).address cfg heap ∧
      (∀ r, r ≠ .x18 → r ≠ .x22 → r ≠ .x31 → t.getReg r = s.getReg r) :=
  ex_w3_load_frame_ptr hcfg hb hsp1 hsp2 h0 h1 h2 s hpc h29 realizes acc hSp

theorem W3SpaceOk.bkzTightAccess {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    BkzAccess cfg (bkzImage cfg) (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) := by
  have hf := hs.toBkz.layout_facts hkp hp
  exact bkzAccess_of_regions (bkzHeap_aligned p k a b) hf.2.2.2.1 ⟨le_rfl, le_rfl⟩

theorem w3_initial_w3Words_zero {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b) {p k : Nat} (basis : Basis k)
    (hkp : k ≤ p) (hp : p ≤ maxDim) :
    ∀ w : W3Word, w.placed cfg →
      (riscvDimensionInitial p (bkzImage cfg) basis S a b).getMem (w.address cfg (bkzHeap p k a b)) = 0#64 := by
  intro w hw
  have hw_f := hs.w3_layout_facts hkp hp
  have hnat := w.address_nat cfg (bkzHeap p k a b) hw hw_f.2
  have hwb := w.bounds cfg hw
  have hsc := scratchBytes_le_total cfg
  have hdb : dataBase (bkzImage cfg) = 2 ^ 64 := by unfold dataBase; rw [(bkzImage_patched cfg).data_empty]; rfl
  have hge_out : riscvDimensionOutputBase p k ≤ (w.address cfg (bkzHeap p k a b)).toNat := by
    rw [hnat]; unfold bkzHeap; omega
  have hlt_data : (w.address cfg (bkzHeap p k a b)).toNat < dataBase (bkzImage cfg) := by
    rw [hdb, hnat]; omega
  change (if DIMENSION_INPUT_BASE ≤ (w.address cfg (bkzHeap p k a b)).toNat ∧
      (w.address cfg (bkzHeap p k a b)).toNat < riscvDimensionOutputBase p k then _
    else if dataBase (bkzImage cfg) ≤ (w.address cfg (bkzHeap p k a b)).toNat then _ else 0#64) = 0#64
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### The 4 `w3Mode = true` Hook Trampolines -/

theorem w3_hook_entry_at {cfg : BkzConfig} {regions : Option MemoryRegions} (hw3 : cfg.w3Mode = true)
    (s : State) (hpc : s.pc = pcAt IDX_W2_ENTRY) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt IDX_W3_ENTRY ∧ t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (by unfold IDX_W2_ENTRY; decide) (by unfold IDX_W3_ENTRY; decide) (w3_hook_entry cfg hw3) s hpc

theorem w3_hook_enumDone_at {cfg : BkzConfig} {regions : Option MemoryRegions} (hw3 : cfg.w3Mode = true)
    (s : State) (hpc : s.pc = pcAt IDX_ENUM_DONE) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt IDX_W3_ENUM_DONE ∧ t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (by unfold IDX_ENUM_DONE; decide) (by unfold IDX_W3_ENUM_DONE; decide) (w3_hook_enumDone cfg hw3) s hpc

theorem w3_hook_afterInsert_at {cfg : BkzConfig} {regions : Option MemoryRegions} (hw3 : cfg.w3Mode = true)
    (s : State) (hpc : s.pc = pcAt IDX_W2_AFTER_INSERT) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt IDX_W3_AFTER_INSERT ∧ t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (by unfold IDX_W2_AFTER_INSERT; decide) (by unfold IDX_W3_AFTER_INSERT; decide) (w3_hook_afterInsert cfg hw3) s hpc

theorem w3_hook_afterNoImp_at {cfg : BkzConfig} {regions : Option MemoryRegions} (hw3 : cfg.w3Mode = true)
    (s : State) (hpc : s.pc = pcAt IDX_W2_AFTER_NOIMP) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt IDX_W3_AFTER_NOIMP ∧ t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (by unfold IDX_W2_AFTER_NOIMP; decide) (by unfold IDX_W3_AFTER_NOIMP; decide) (w3_hook_afterNoImp cfg hw3) s hpc

/-! ### Wave-3 Transported LLL Re-Entry (`REENTRY_INIT_IDX → IDX_W3_ENTRY`) -/

/-- Runs `Initializer64` + `CellOuter64` (`REENTRY_INIT_IDX → 2989 → 3562 → IDX_W2_ENTRY → IDX_W3_ENTRY`),
preserving ALL `w3Live`, `w3Cells`, `words`, and `w3Words` identically via `w3_preserve_of_tight_frame`! -/
theorem w3_reenter_lll_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b) (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (bIn : Hex.Matrix Int k k) (hbound : TargetBounds.EntryBound bIn) (hind : bIn.independent)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hstored : Initializer64.StoresBasis (CellPlan64.project (fun c => cells (.base c))) bIn)
    (hconst : CellLovasz64.Constants (fun c => cells (.base c)))
    (hC1 : cells (.base constantOne) = 1)
    (s0 : State) (hpc : s0.pc = pcAt REENTRY_INIT_IDX)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hdest : s0.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
    (hdim : s0.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k)
    (hReal : W3Realizes cfg s0 (bkzHeap p k a b) live w3Live cells w3Cells words w3Words) :
    ∃ (t : State) (steps cycles : Nat) (cells' : AnyCell → Int) (sState : Hex.Internal.LLLState k k),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 4 ∧
      cycles ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 4 ∧
      t.pc = pcAt IDX_W3_ENTRY ∧
      W3Realizes cfg t (bkzHeap p k a b) live w3Live cells' w3Cells words w3Words ∧
      t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
      CellLovasz64.Constants (fun c => cells' (.base c)) ∧
      cells' (.base constantOne) = 1 ∧
      sState.b = Hex.lllNative bIn (99 / 100) (by norm_num) (by norm_num) hk1 ∧
      TargetBounds.Boundary sState ∧
      Hex.isLLLReduced sState.b (99 / 100) (1 / 2) ∧
      Controller64.NativeView (CellPlan64.project (fun c => cells' (.base c))) sState := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hbkzS := hs.toBkz
  have hf := hbkzS.layout_facts hkp hp
  have hw := hs.w3_layout_facts hkp hp
  have hports := hbkzS.tight_ports hkp hp
  have hsub := hbkzS.tightRegions_sub hkp hp
  let baseCells : Cell → Int := fun c => cells (.base c)
  obtain ⟨⟨s1, st1, cy1, hInit⟩, hView1⟩ :=
    CellInitExecution64.initializer_native_at (some (tightRegions p k a b)) s0 (bkzHeap p k a b)
      hk1024 hpc h29 hdim baseCells hReal.bkz.toBase hf.2.2.2.2 hports bIn hbound hind hstored
  let initCells := CellPlan64.executeCalls ((Initializer64.plan k).map CellPlan64.liftCall) baseCells
  have hConst1 : CellLovasz64.Constants initCells :=
    ⟨(CellOuter64.initializer_constant baseCells k).trans hconst.1,
     (CellOuter64.initializer_fifty baseCells k).trans hconst.2⟩
  have hC1_1 : initCells constantOne = 1 := by
    have h1 : initCells constantOne = baseCells constantOne := by
      apply CellPlan64.executeCalls_frame
      intro call member
      obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
      rw [CellPlan64.lift_target]
      cases original.target <;> simp [Initializer64.Cell.toLayout, constantOne]
    exact h1.trans hC1
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (hInit.persistent.registers .x29 (Or.inl rfl)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hInit.persistent.registers .x30 (Or.inr rfl)).trans h30
  have h1_dest : s1.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hInit.persistent.controls 1 (by decide) (by decide)).trans hdest
  have h1_dim : s1.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
    (hInit.persistent.controls 2 (by decide) (by decide)).trans hdim
  obtain ⟨s2, st2, cy2, hOuter⟩ :=
    CellOuter64.native_run_at bIn (some (tightRegions p k a b)) s1 (bkzHeap p k a b) initCells
      hk1 hk1024 hbound hind hView1 hConst1 hInit.pc h1_29 h1_30 h1_dim hInit.realizes hf.2.2.2.2 hports
  have hnotTrap : ¬ OutputTrap s2 := by
    intro ht; have hpc2 := hOuter.pc
    rcases ht with ⟨i, hi1, hi2, hpi⟩ | ⟨i, hi1, hi2, hpi, _⟩
    · rw [hpc2] at hpi; have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [hpc2] at hpi; have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨hTrCps, hTrFrame⟩ := transport_core (bkzImage_patched cfg) hsub (hInit.execution.trans hOuter.execution) hnotTrap
  obtain ⟨s3, hcP, hpc3, hm23, hr3⟩ := patch_2989_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s2 hOuter.pc
  obtain ⟨s4, hcT, hpc4, hm34, hr4⟩ := blk00_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s3 hpc3
  obtain ⟨s5, hcW, hpc5, hm45, hr5⟩ := w3_hook_entry_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) hs.w3_on s4 hpc4
  have hm25 : s5.mem = s2.mem := hm45.trans (hm34.trans hm23)
  obtain ⟨passes, swaps, sState, hCounted, hView2, hConst2⟩ := hOuter.invariant
  let baseOut := (CellController64.run initCells k 1 80514847742).1
  have hC1_2 : baseOut constantOne = 1 := (controller_run_one initCells k 1 80514847742).trans hC1_1
  have hreal5 : W3Realizes cfg s5 (bkzHeap p k a b) live w3Live
      (fun | .base c => baseOut c | .bkz c => cells (.bkz c)) w3Cells words w3Words :=
    w3_preserve_of_tight_frame hw.2 hReal (CellHeap64.realizes_of_memory hOuter.realizes hm25)
      (fun target hout => (congrFun hm25 target).trans (hTrFrame target hout))
  have hInitB := CapacityBudget.init_bounds k hk1024
  have hst1 := hInit.steps_bound.trans hInitB.1
  have hcy1 := hInit.cycles_bound.trans hInitB.2
  have hst2 := hOuter.steps_bound
  have hcy2 := hOuter.cycles_bound
  refine ⟨s5, st1 + st2 + 3, cy1 + cy2 + 3, (fun | .base c => baseOut c | .bkz c => cells (.bkz c)), sState,
    ((hTrCps.trans hcP).trans hcT).trans hcW, by omega, by omega, hpc5, hreal5,
    (hr5 .x29).trans ((hr4 .x29).trans ((hr3 .x29).trans hOuter.global)),
    (hr5 .x30).trans ((hr4 .x30).trans ((hr3 .x30).trans hOuter.dimension)),
    (getMem_of_mem_eq hm25 _).trans ((hOuter.controls 1 (by simp)).trans h1_dest),
    (getMem_of_mem_eq hm25 _).trans ((hOuter.controls 2 (by simp)).trans h1_dim),
    hConst2, hC1_2,
    countedReachable_done_eq_lllNative hk1 hind hCounted,
    TargetBounds.reachable_boundary hk1024 hk1024 hbound hind hCounted.reachable,
    CellOuter64.native_reduced bIn sState passes swaps hk1024 hbound hind hCounted, hView2⟩

/-! ## Section 2: `blk40_w3Entry_at` (`7176..7224`) & `blk41_w3OuterLoop_at` (`7225..7294`) -/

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

private structure Blk40Slices (cfg : BkzConfig) : Prop where
  e0 : CodeSlice (bkzImage cfg) 7176 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  e1 : CodeSlice (bkzImage cfg) 7184 [.LD .x21 .x18 0, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7186 IDX_W3_W3_FIRST), .ADDI .x22 .x0 1, .BNE .x21 .x22 8, .JAL .x0 (jalOff 7189 IDX_W3_OUTER_LOOP), .JAL .x0 (jalOff 7190 IDX_W3_SUB_RESUME), .ADDI .x21 .x0 1, .BLTU .x21 .x30 8, .JAL .x0 (jalOff 7193 IDX_EXIT)]
  e2 : CodeSlice (bkzImage cfg) 7194 (loadConst5 .x22 cfg.beta)
  e3 : CodeSlice (bkzImage cfg) 7199 [.BLTU .x21 .x22 8, .JAL .x0 (jalOff 7200 IDX_EXIT)]
  e4 : CodeSlice (bkzImage cfg) 7201 (loadConst5 .x22 cfg.tours)
  e5 : CodeSlice (bkzImage cfg) 7206 [.BLTU .x0 .x22 8, .JAL .x0 (jalOff 7207 IDX_EXIT)]
  e6 : CodeSlice (bkzImage cfg) 7208 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  e7 : CodeSlice (bkzImage cfg) 7216 [.ADDI .x21 .x0 1, .SD .x18 .x21 0, .SD .x18 .x0 8, .SD .x18 .x0 16, .SD .x18 .x0 24, .SD .x18 .x0 32, .SD .x18 .x0 40, .SD .x18 .x0 48, .JAL .x0 (jalOff 7224 IDX_W3_OUTER_LOOP)]

private theorem blk40Slices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : Blk40Slices cfg := by
  have hb := (w3BlockSlices cfg hw3).b40
  unfold blk40_w3Entry at hb
  have ⟨e0, hb⟩ := hb.seq_cons_eq (next := 7184) (by unfold IDX_W3_ENTRY; rfl)
  have ⟨e1, hb⟩ := hb.seq_cons_eq (next := 7194) (by simp)
  have ⟨e2, hb⟩ := hb.seq_cons_eq (next := 7199) (by simp [loadConst5])
  have ⟨e3, hb⟩ := hb.seq_cons_eq (next := 7201) (by simp)
  have ⟨e4, hb⟩ := hb.seq_cons_eq (next := 7206) (by simp [loadConst5])
  have ⟨e5, hb⟩ := hb.seq_cons_eq (next := 7208) (by simp)
  have ⟨e6, hb⟩ := hb.seq_cons_eq (next := 7216) (by simp [loadWordAddrConst, loadConst7])
  have ⟨e7, _⟩  := hb.seq_cons_eq (next := 7225) (by simp)
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

theorem blk40_w3Entry_dispatch_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap active : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hact : active = 1 ∨ active = 2)
    (hW0 : w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 active)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_ENTRY)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 16 ∧
      t.pc = pcAt (if active = 1 then IDX_W3_OUTER_LOOP else IDX_W3_SUB_RESUME) ∧
      t.mem = s0.mem ∧ t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk40Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.e0 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word (by omega) .x21 .x18 (by decide)
    (codeSlice_at_eq sl.e1 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc ⟨.w3Persist, 0⟩ (w3Persist_placed 0 (by decide)) r1_18
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_W3_FIRST; omega)
    .x21 .x0 (codeSlice_at_eq sl.e1 1 (by decide) rfl) (codeSlice_at_eq sl.e1 2 (by decide) rfl) s2 pc2
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 active := r2_21.trans hW0
  have hne0 : s2.getReg .x21 ≠ s2.getReg .x0 := by
    rw [h2_21, MachineState.getReg_x0]; rcases hact with rfl | rfl <;> decide
  rw [ite_eq_left hne0] at pc3
  obtain ⟨s4, c4, pc4, m4, r4_22, r4⟩ := ex_addi (by omega) .x22 .x0 (by decide) 1
    (codeSlice_at_eq sl.e1 3 (by decide) rfl) s3 pc3
  obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_OUTER_LOOP; omega)
    .x21 .x22 (codeSlice_at_eq sl.e1 4 (by decide) rfl) (codeSlice_at_eq sl.e1 5 (by decide) rfl) s4 pc4
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 active := (r4 .x21 (by decide)).trans ((r3 .x21).trans h2_21)
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 1 := by rw [r4_22, MachineState.getReg_x0]; rfl
  have hm05 : s5.mem = s0.mem := m5.trans (m4.trans (m3.trans (m2.trans m1)))
  have h29_5 : s5.getReg .x29 = BitVec.ofNat 64 heap :=
    (r5 .x29).trans ((r4 .x29 (by decide)).trans ((r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))))
  have h30_5 : s5.getReg .x30 = s0.getReg .x30 :=
    (r5 .x30).trans ((r4 .x30 (by decide)).trans ((r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))))
  rcases hact with rfl | rfl
  · have heq1 : ¬ (s4.getReg .x21 ≠ s4.getReg .x22) := by rw [h4_21, h4_22]; simp
    rw [ite_eq_right heq1] at pc5
    exact ⟨s5, _, (((c1.trans c2).trans c3).trans c4).trans c5, by omega, pc5, hm05, h29_5, h30_5⟩
  · have hne1 : s4.getReg .x21 ≠ s4.getReg .x22 := by rw [h4_21, h4_22]; decide
    rw [ite_eq_left hne1] at pc5
    obtain ⟨s6, c6, pc6, m6, r6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_SUB_RESUME; omega)
      (codeSlice_at_eq sl.e1 6 (by decide) rfl) s5 pc5
    exact ⟨s6, _, ((((c1.trans c2).trans c3).trans c4).trans c5).trans c6, by omega, pc6,
      m6.trans hm05, (r6 .x29).trans h29_5, (r6 .x30).trans h30_5⟩

theorem blk40_w3Entry_first_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hk1024 : k ≤ 1024) (htours : cfg.tours < 2 ^ 33)
    (hW0 : w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = 0#64)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_ENTRY)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let run : Bool := decide (1 < k ∧ 1 < cfg.beta ∧ 0 < cfg.tours)
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 46 ∧
      t.pc = pcAt (if run then IDX_W3_OUTER_LOOP else IDX_EXIT) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      (run = true →
        w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_TOUR⟩ = 0#64 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = 0#64 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = 0#64 ∧
        w3Words' ⟨.w3Persist, W3P_SP⟩ = 0#64 ∧
        w3Words' ⟨.w3Persist, W3P_IN_DUAL⟩ = 0#64 ∧
        w3Words' ⟨.w3Persist, W3P_SUB_MODE⟩ = 0#64 ∧
        (∀ w : W3Word, (w.kind = .w3Persist → 7 ≤ w.index) → w3Words' w = w3Words w)) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  intro run
  let sl := blk40Slices cfg hw3
  have hbeta33 : cfg.beta < 2 ^ 33 := by have := hcfg.2.1; have := hcfg.2.2.2.1; omega
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.e0 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word (by omega) .x21 .x18 (by decide)
    (codeSlice_at_eq sl.e1 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc ⟨.w3Persist, 0⟩ (w3Persist_placed 0 (by decide)) r1_18
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_W3_FIRST; omega)
    .x21 .x0 (codeSlice_at_eq sl.e1 1 (by decide) rfl) (codeSlice_at_eq sl.e1 2 (by decide) rfl) s2 pc2
  have heq0 : ¬ (s2.getReg .x21 ≠ s2.getReg .x0) := by rw [r2_21, show w3Words ⟨.w3Persist, 0⟩ = 0#64 from hW0, MachineState.getReg_x0]; simp
  rw [ite_eq_right heq0] at pc3
  have hm03 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have h29_3 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))
  have h30_3 : s3.getReg .x30 = BitVec.ofNat 64 k := (r3 .x30).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans h30))
  -- `7191..7193`: `1 < k`
  obtain ⟨s4, c4, pc4, m4, r4_21, r4⟩ := ex_addi (by omega) .x21 .x0 (by decide) 1 (codeSlice_at_eq sl.e1 7 (by decide) rfl) s3 pc3
  obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5⟩ := ex_bltu_jal (by omega) (by unfold IDX_EXIT; omega)
    .x21 .x30 (codeSlice_at_eq sl.e1 8 (by decide) rfl) (codeSlice_at_eq sl.e1 9 (by decide) rfl) s4 pc4
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 1 := by rw [r4_21, MachineState.getReg_x0]; rfl
  have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k := (r4 .x30 (by decide)).trans h30_3
  have hm05 : s5.mem = s0.mem := m5.trans (m4.trans hm03)
  have h29_5 : s5.getReg .x29 = BitVec.ofNat 64 heap := (r5 .x29).trans ((r4 .x29 (by decide)).trans h29_3)
  have h30_5 : s5.getReg .x30 = BitVec.ofNat 64 k := (r5 .x30).trans h4_30
  by_cases hk : 1 < k
  · have hlt_k : (s4.getReg .x21).toNat < (s4.getReg .x30).toNat := by
      rw [h4_21, h4_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; exact hk
    rw [ite_eq_left hlt_k] at pc5
    -- `7194..7200`: `1 < cfg.beta`
    obtain ⟨s6, c6, pc6, m6, r6_22, r6⟩ := ex_loadConst5 (by omega) .x22 (by decide) cfg.beta hbeta33 sl.e2 s5 pc5
    obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7⟩ := ex_bltu_jal (by omega) (by unfold IDX_EXIT; omega)
      .x21 .x22 (codeSlice_at_eq sl.e3 0 (by decide) rfl) (codeSlice_at_eq sl.e3 1 (by decide) rfl) s6 pc6
    have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 1 := (r6 .x21 (by decide)).trans ((r5 .x21).trans h4_21)
    have hm07 : s7.mem = s0.mem := m7.trans (m6.trans hm05)
    have h29_7 : s7.getReg .x29 = BitVec.ofNat 64 heap := (r7 .x29).trans ((r6 .x29 (by decide)).trans h29_5)
    have h30_7 : s7.getReg .x30 = BitVec.ofNat 64 k := (r7 .x30).trans ((r6 .x30 (by decide)).trans h30_5)
    by_cases hbe : 1 < cfg.beta
    · have hlt_b : (s6.getReg .x21).toNat < (s6.getReg .x22).toNat := by
        rw [h6_21, r6_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; exact hbe
      rw [ite_eq_left hlt_b] at pc7
      -- `7201..7207`: `0 < cfg.tours`
      obtain ⟨s8, c8, pc8, m8, r8_22, r8⟩ := ex_loadConst5 (by omega) .x22 (by decide) cfg.tours htours sl.e4 s7 pc7
      obtain ⟨s9, bs9, c9, hbs9, pc9, m9, r9⟩ := ex_bltu_jal (by omega) (by unfold IDX_EXIT; omega)
        .x0 .x22 (codeSlice_at_eq sl.e5 0 (by decide) rfl) (codeSlice_at_eq sl.e5 1 (by decide) rfl) s8 pc8
      have hm09 : s9.mem = s0.mem := m9.trans (m8.trans hm07)
      have h29_9 : s9.getReg .x29 = BitVec.ofNat 64 heap := (r9 .x29).trans ((r8 .x29 (by decide)).trans h29_7)
      have h30_9 : s9.getReg .x30 = BitVec.ofNat 64 k := (r9 .x30).trans ((r8 .x30 (by decide)).trans h30_7)
      by_cases hto : 0 < cfg.tours
      · have hlt_t : (s8.getReg .x0).toNat < (s8.getReg .x22).toNat := by
          rw [MachineState.getReg_x0, r8_22, BitVec.toNat_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hto
        rw [ite_eq_left hlt_t] at pc9
        have hrun : run = true := decide_eq_true ⟨hk, hbe, hto⟩
        -- `7208..7224`: `W3P[0] := 1`, `W3P[1..6] := 0`, `JAL OUTER_LOOP`
        obtain ⟨s10, c10, pc10, m10, r10_18, r10⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
          (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.e6 s9 pc9 h29_9
        obtain ⟨s11, c11, pc11, m11, r11_21, r11⟩ := ex_addi (by omega) .x21 .x0 (by decide) 1
          (codeSlice_at_eq sl.e7 0 (by decide) rfl) s10 pc10
        have h11_18 : s11.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r11 .x18 (by decide)).trans r10_18
        have h11_21 : s11.getReg .x21 = BitVec.ofNat 64 1 := by rw [r11_21, MachineState.getReg_x0]; rfl
        obtain ⟨s12, c12, pc12, hr12, hcf12, r12⟩ := ex_w3_store_word_off (k := 0) (by omega) .x18 .x21 (by decide)
          (codeSlice_at_eq sl.e7 1 (by decide) rfl) s11 pc11 (hreal0.of_mem_eq (m11.trans (m10.trans hm09))) acc .w3Persist (w3Persist_placed 0 (by decide)) h11_18
        obtain ⟨s13, c13, pc13, hr13, hcf13, r13⟩ := ex_w3_store_word_off (k := 1) (by omega) .x18 .x0 (by decide)
          (codeSlice_at_eq sl.e7 2 (by decide) rfl) s12 pc12 hr12 acc .w3Persist (w3Persist_placed 1 (by decide)) ((r12 .x18).trans h11_18)
        obtain ⟨s14, c14, pc14, hr14, hcf14, r14⟩ := ex_w3_store_word_off (k := 2) (by omega) .x18 .x0 (by decide)
          (codeSlice_at_eq sl.e7 3 (by decide) rfl) s13 pc13 hr13 acc .w3Persist (w3Persist_placed 2 (by decide)) ((r13 .x18).trans ((r12 .x18).trans h11_18))
        obtain ⟨s15, c15, pc15, hr15, hcf15, r15⟩ := ex_w3_store_word_off (k := 3) (by omega) .x18 .x0 (by decide)
          (codeSlice_at_eq sl.e7 4 (by decide) rfl) s14 pc14 hr14 acc .w3Persist (w3Persist_placed 3 (by decide)) ((r14 .x18).trans ((r13 .x18).trans ((r12 .x18).trans h11_18)))
        obtain ⟨s16, c16, pc16, hr16, hcf16, r16⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x0 (by decide)
          (codeSlice_at_eq sl.e7 5 (by decide) rfl) s15 pc15 hr15 acc .w3Persist (w3Persist_placed 4 (by decide)) ((r15 .x18).trans ((r14 .x18).trans ((r13 .x18).trans ((r12 .x18).trans h11_18))))
        obtain ⟨s17, c17, pc17, hr17, hcf17, r17⟩ := ex_w3_store_word_off (k := 5) (by omega) .x18 .x0 (by decide)
          (codeSlice_at_eq sl.e7 6 (by decide) rfl) s16 pc16 hr16 acc .w3Persist (w3Persist_placed 5 (by decide)) ((r16 .x18).trans ((r15 .x18).trans ((r14 .x18).trans ((r13 .x18).trans ((r12 .x18).trans h11_18)))))
        obtain ⟨s18, c18, pc18, hr18, hcf18, r18⟩ := ex_w3_store_word_off (k := 6) (by omega) .x18 .x0 (by decide)
          (codeSlice_at_eq sl.e7 7 (by decide) rfl) s17 pc17 hr17 acc .w3Persist (w3Persist_placed 6 (by decide)) ((r17 .x18).trans ((r16 .x18).trans ((r15 .x18).trans ((r14 .x18).trans ((r13 .x18).trans ((r12 .x18).trans h11_18))))))
        obtain ⟨s19, c19, pc19, m19, r19⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_OUTER_LOOP; omega)
          (codeSlice_at_eq sl.e7 8 (by decide) rfl) s18 pc18
        have hcps := c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8 |>.trans c9 |>.trans c10 |>.trans c11 |>.trans c12 |>.trans c13 |>.trans c14 |>.trans c15 |>.trans c16 |>.trans c17 |>.trans c18 |>.trans c19
        refine ⟨s19, _, _, hcps, by omega, by rw [hrun]; exact pc19, hr18.of_mem_eq m19, ?_, ?_,
          (r19 .x29).trans ((r18 .x29).trans ((r17 .x29).trans ((r16 .x29).trans ((r15 .x29).trans ((r14 .x29).trans ((r13 .x29).trans ((r12 .x29).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans h29_9))))))))),
          (r19 .x30).trans ((r18 .x30).trans ((r17 .x30).trans ((r16 .x30).trans ((r15 .x30).trans ((r14 .x30).trans ((r13 .x30).trans ((r12 .x30).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans h30_9)))))))))⟩
        · intro _
          simp only [updateMap, h11_21, MachineState.getReg_x0, W3P_ACTIVE, W3P_OUTER_TOUR, W3P_OUTER_POS,
            W3P_OUTER_CHANGED, W3P_SP, W3P_IN_DUAL, W3P_SUB_MODE]
          refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun w hw => ?_⟩
          have h0 : w ≠ ⟨.w3Persist, 0⟩ := fun h => by subst h; have := hw rfl; dsimp only at this; omega
          have h1 : w ≠ ⟨.w3Persist, 1⟩ := fun h => by subst h; have := hw rfl; dsimp only at this; omega
          have h2 : w ≠ ⟨.w3Persist, 2⟩ := fun h => by subst h; have := hw rfl; dsimp only at this; omega
          have h3 : w ≠ ⟨.w3Persist, 3⟩ := fun h => by subst h; have := hw rfl; dsimp only at this; omega
          have h4 : w ≠ ⟨.w3Persist, 4⟩ := fun h => by subst h; have := hw rfl; dsimp only at this; omega
          have h5 : w ≠ ⟨.w3Persist, 5⟩ := fun h => by subst h; have := hw rfl; dsimp only at this; omega
          have h6 : w ≠ ⟨.w3Persist, 6⟩ := fun h => by subst h; have := hw rfl; dsimp only at this; omega
          simp [h0, h1, h2, h3, h4, h5, h6]
        · intro slot hs64
          exact (getMem_of_mem_eq m19 _).trans ((hcf18 slot hs64).trans ((hcf17 slot hs64).trans ((hcf16 slot hs64).trans
            ((hcf15 slot hs64).trans ((hcf14 slot hs64).trans ((hcf13 slot hs64).trans ((hcf12 slot hs64).trans (getMem_of_mem_eq (m11.trans (m10.trans hm09)) _))))))))
      · have hnot : ¬ ((s8.getReg .x0).toNat < (s8.getReg .x22).toNat) := by
          rw [MachineState.getReg_x0, r8_22, BitVec.toNat_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hto
        rw [ite_eq_right hnot] at pc9
        have hrun : run = false := decide_eq_false (by intro h; exact hto h.2.2)
        exact ⟨s9, _, w3Words, ((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9),
          by omega, by rw [hrun]; exact pc9, hreal0.of_mem_eq hm09, (fun h => by rw [hrun] at h; cases h),
          CellControl64.of_memory hm09, h29_9, h30_9⟩
    · have hnot : ¬ ((s6.getReg .x21).toNat < (s6.getReg .x22).toNat) := by
        rw [h6_21, r6_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; exact hbe
      rw [ite_eq_right hnot] at pc7
      have hrun : run = false := decide_eq_false (by intro h; exact hbe h.2.1)
      exact ⟨s7, _, w3Words, ((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7),
        by omega, by rw [hrun]; exact pc7, hreal0.of_mem_eq hm07, (fun h => by rw [hrun] at h; cases h),
        CellControl64.of_memory hm07, h29_7, h30_7⟩
  · have hnot : ¬ ((s4.getReg .x21).toNat < (s4.getReg .x30).toNat) := by
      rw [h4_21, h4_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; exact hk
    rw [ite_eq_right hnot] at pc5
    have hrun : run = false := decide_eq_false (by intro h; exact hk h.1)
    exact ⟨s5, _, w3Words, ((((c1.trans c2).trans c3).trans c4).trans c5),
      by omega, by rw [hrun]; exact pc5, hreal0.of_mem_eq hm05, (fun h => by rw [hrun] at h; cases h),
      CellControl64.of_memory hm05, h29_5, h30_5⟩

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

/-- `blk41_w3OuterLoop` step when `pos < k - 1`: computes `bEff` (`betaLvl1` in Stage A, `beta` in
Stage B), clamps `stop = min (pos + bEff) k`, and jumps to `IDX_W3_LAUNCH_SUB` (`mode=0, repeat=0`). -/
theorem blk41_w3OuterLoop_step_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k tour pos : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024) (hpos : pos + 1 < k)
    (htour : tour < 2 ^ 33) (htours1 : cfg.tours1 < 2 ^ 33) (hb1 : cfg.betaLvl1 < 2 ^ 33)
    (hWTour : w3Words ⟨.w3Persist, W3P_OUTER_TOUR⟩ = BitVec.ofNat 64 tour)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 pos)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_OUTER_LOOP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let bEff := if tour < cfg.tours1 then cfg.betaLvl1 else cfg.beta
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 36 ∧
      t.pc = pcAt IDX_W3_LAUNCH_SUB ∧ t.mem = s0.mem ∧
      t.getReg .x21 = BitVec.ofNat 64 pos ∧
      t.getReg .x22 = BitVec.ofNat 64 (min (pos + bEff) k) ∧
      t.getReg .x23 = 0#64 ∧ t.getReg .x24 = 0#64 ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  intro bEff
  let sl := blk41Slices cfg hw3
  have hbeta33 : cfg.beta < 2 ^ 33 := by have := hcfg.2.1; have := hcfg.2.2.2.1; omega
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.o0 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word_off (k := 2) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.o1 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist (w3Persist_placed 2 (by decide)) r1_18
  obtain ⟨s3, c3, pc3, m3, r3_22, r3⟩ := ex_addi (by omega) .x22 .x30 (by decide) (-1)
    (codeSlice_at_eq sl.o1 1 (by decide) rfl) s2 pc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 pos := (r3 .x21 (by decide)).trans (r2_21.trans hWPos)
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 (k - 1) := by
    rw [r3_22, r2 .x30 (by decide), r1 .x30 (by decide), h30]
    exact bv_sub_one hk1 (by omega)
  obtain ⟨s4, bs4, c4, hbs4, pc4, m4, r4⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_W3_OUTER_TOUR_END; omega)
    .x21 .x22 (codeSlice_at_eq sl.o1 2 (by decide) rfl) (codeSlice_at_eq sl.o1 3 (by decide) rfl) s3 pc3
  have hlt_pos : (s3.getReg .x21).toNat < (s3.getReg .x22).toNat := by
    rw [h3_21, h3_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [ite_eq_left hlt_pos] at pc4
  have hm04 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
  have h4_18 : s4.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap :=
    (r4 .x18).trans ((r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans r1_18))
  obtain ⟨s5, c5, pc5, m5, r5_22, r5⟩ := ex_w3_load_word_off (k := 1) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.o1 4 (by decide) rfl) s4 pc4 (hreal0.of_mem_eq hm04) acc .w3Persist (w3Persist_placed 1 (by decide)) h4_18
  obtain ⟨s6, c6, pc6, m6, r6_23, r6⟩ := ex_loadConst5 (by omega) .x23 (by decide) cfg.tours1 htours1 sl.o2 s5 pc5
  obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_W3_OUTER_STAGEB; omega)
    .x22 .x23 (codeSlice_at_eq sl.o3 0 (by decide) rfl) (codeSlice_at_eq sl.o3 1 (by decide) rfl) s6 pc6
  have h6_22 : s6.getReg .x22 = BitVec.ofNat 64 tour := (r6 .x22 (by decide)).trans (r5_22.trans hWTour)
  have hm07 : s7.mem = s0.mem := m7.trans (m6.trans (m5.trans hm04))
  have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 pos :=
    (r7 .x21).trans ((r6 .x21 (by decide)).trans ((r5 .x21 (by decide)).trans ((r4 .x21).trans h3_21)))
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap :=
    (r7 .x29).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29).trans
      ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))))))
  have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k :=
    (r7 .x30).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30).trans
      ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans h30))))))
  -- Join at `IDX_W3_W3_OUTER_LAUNCH` (`7256`) with `x24 = BitVec.ofNat 64 bEff`
  have hPick : ∃ sL bsL, Cps (bkzImage cfg) regions s7 sL bsL bsL ∧ bsL ≤ 6 ∧
      sL.pc = pcAt IDX_W3_W3_OUTER_LAUNCH ∧ sL.mem = s0.mem ∧
      sL.getReg .x21 = BitVec.ofNat 64 pos ∧ sL.getReg .x24 = BitVec.ofNat 64 bEff ∧
      sL.getReg .x29 = BitVec.ofNat 64 heap ∧ sL.getReg .x30 = BitVec.ofNat 64 k := by
    by_cases hstA : tour < cfg.tours1
    · have hlt_t : (s6.getReg .x22).toNat < (s6.getReg .x23).toNat := by
        rw [h6_22, r6_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hstA
      rw [ite_eq_left hlt_t] at pc7
      obtain ⟨b1, cb1, pcb1, mb1, rb1_24, rb1⟩ := ex_loadConst5 (by omega) .x24 (by decide) cfg.betaLvl1 hb1 sl.o4 s7 pc7
      obtain ⟨b2, cb2, pcb2, mb2, rb2⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_W3_OUTER_LAUNCH; omega)
        (codeSlice_at_eq sl.o5 0 (by decide) rfl) b1 pcb1
      exact ⟨b2, _, cb1.trans cb2, by omega, pcb2, mb2.trans (mb1.trans hm07),
        (rb2 .x21).trans ((rb1 .x21 (by decide)).trans h7_21),
        (rb2 .x24).trans (by rw [rb1_24]; dsimp [bEff]; rw [ite_eq_left hstA]),
        (rb2 .x29).trans ((rb1 .x29 (by decide)).trans h7_29), (rb2 .x30).trans ((rb1 .x30 (by decide)).trans h7_30)⟩
    · have hge_t : ¬ ((s6.getReg .x22).toNat < (s6.getReg .x23).toNat) := by
        rw [h6_22, r6_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hstA
      rw [ite_eq_right hge_t] at pc7
      obtain ⟨b1, cb1, pcb1, mb1, rb1_24, rb1⟩ := ex_loadConst5 (by omega) .x24 (by decide) cfg.beta hbeta33 sl.o6 s7 pc7
      exact ⟨b1, _, cb1, by omega, pcb1, mb1.trans hm07, (rb1 .x21 (by decide)).trans h7_21,
        by rw [rb1_24]; dsimp [bEff]; rw [ite_eq_right hstA],
        (rb1 .x29 (by decide)).trans h7_29, (rb1 .x30 (by decide)).trans h7_30⟩
  obtain ⟨sL, bsL, hcL, hbsL, hpcL, hmL, hL21, hL24, hL29, hL30⟩ := hPick
  -- `7256..7261`: `x22 := min (pos + bEff) k`, `x23 := 0`, `x24 := 0`, `JAL LAUNCH_SUB`
  obtain ⟨s8, c8, pc8, m8, r8_22, r8⟩ := ex_add (by omega) .x22 .x21 .x24 (by decide)
    (codeSlice_at_eq sl.o7 0 (by decide) rfl) sL hpcL
  have h8_22 : s8.getReg .x22 = BitVec.ofNat 64 (pos + bEff) := by rw [r8_22, hL21, hL24, ← BitVec.ofNat_add]
  have h8_30 : s8.getReg .x30 = BitVec.ofNat 64 k := (r8 .x30 (by decide)).trans hL30
  have hbEff33 : bEff < 2 ^ 33 := by dsimp [bEff]; split_ifs <;> omega
  obtain ⟨s9, bs9, c9, hbs9, pc9, m9, h9_22, r9⟩ := ex_bltu_min (by omega) .x22 .x30 (by decide) (pos + bEff) k
    (codeSlice_at_eq sl.o7 1 (by decide) rfl) (codeSlice_at_eq sl.o7 2 (by decide) rfl) s8 pc8 h8_22 h8_30 (by omega) (by omega)
  obtain ⟨s10, c10, pc10, m10, r10_23, r10⟩ := ex_addi (by omega) .x23 .x0 (by decide) 0
    (codeSlice_at_eq sl.o7 3 (by decide) rfl) s9 pc9
  obtain ⟨s11, c11, pc11, m11, r11_24, r11⟩ := ex_addi (by omega) .x24 .x0 (by decide) 0
    (codeSlice_at_eq sl.o7 4 (by decide) rfl) s10 pc10
  obtain ⟨s12, c12, pc12, m12, r12⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_LAUNCH_SUB; omega)
    (codeSlice_at_eq sl.o7 5 (by decide) rfl) s11 pc11
  have hcps := ((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans hcL).trans c8).trans c9).trans c10).trans c11 |>.trans c12
  exact ⟨s12, _, hcps, by omega, pc12, m12.trans (m11.trans (m10.trans (m9.trans (m8.trans hmL)))),
    (r12 .x21).trans ((r11 .x21 (by decide)).trans ((r10 .x21 (by decide)).trans ((r9 .x21 (by decide)).trans ((r8 .x21 (by decide)).trans hL21)))),
    (r12 .x22).trans ((r11 .x22 (by decide)).trans ((r10 .x22 (by decide)).trans h9_22)),
    (r12 .x23).trans ((r11 .x23 (by decide)).trans (by rw [r10_23, MachineState.getReg_x0]; rfl)),
    (r12 .x24).trans (by rw [r11_24, MachineState.getReg_x0]; rfl),
    (r12 .x29).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans hL29)))),
    (r12 .x30).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans h8_30)))⟩

/-- `blk41_w3OuterLoop` tour-end (`pos ≥ k - 1`): increments `tour`, handles Stage-A→B early jump
when `changed = 0`, and either loops to `IDX_W3_OUTER_LOOP` (`pos := 0, changed := 0`) or jumps to `IDX_EXIT`. -/
theorem blk41_w3OuterLoop_end_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k tour pos : Nat} {changed : Bool}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024) (hpos_ge : k - 1 ≤ pos) (hpos_lt : pos ≤ k)
    (htour : tour + 1 < 2 ^ 33) (htours1 : cfg.tours1 + 1 < 2 ^ 33) (htours : cfg.tours < 2 ^ 33)
    (hWTour : w3Words ⟨.w3Persist, W3P_OUTER_TOUR⟩ = BitVec.ofNat 64 tour)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 pos)
    (hWChg : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if changed then 1 else 0))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_OUTER_LOOP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let nextTour := if changed then tour + 1 else cfg.tours1
    let cont : Bool := (changed || decide (tour + 1 < cfg.tours1 + 1)) && decide (nextTour < cfg.tours)
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 48 ∧
      t.pc = pcAt (if cont then IDX_W3_OUTER_LOOP else IDX_EXIT) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      (cont = true →
        w3Words' ⟨.w3Persist, W3P_OUTER_TOUR⟩ = BitVec.ofNat 64 nextTour ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = 0#64 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = 0#64 ∧
        (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_OUTER_TOUR⟩ → w ≠ ⟨.w3Persist, W3P_OUTER_POS⟩ →
          w ≠ ⟨.w3Persist, W3P_OUTER_CHANGED⟩ → w3Words' w = w3Words w)) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  intro nextTour cont
  let sl := blk41Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.o0 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word_off (k := 2) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.o1 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist (w3Persist_placed 2 (by decide)) r1_18
  obtain ⟨s3, c3, pc3, m3, r3_22, r3⟩ := ex_addi (by omega) .x22 .x30 (by decide) (-1)
    (codeSlice_at_eq sl.o1 1 (by decide) rfl) s2 pc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 pos := (r3 .x21 (by decide)).trans (r2_21.trans hWPos)
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 (k - 1) := by
    rw [r3_22, r2 .x30 (by decide), r1 .x30 (by decide), h30]
    exact bv_sub_one hk1 (by omega)
  obtain ⟨s4, bs4, c4, hbs4, pc4, m4, r4⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_W3_OUTER_TOUR_END; omega)
    .x21 .x22 (codeSlice_at_eq sl.o1 2 (by decide) rfl) (codeSlice_at_eq sl.o1 3 (by decide) rfl) s3 pc3
  have hge_pos : ¬ ((s3.getReg .x21).toNat < (s3.getReg .x22).toNat) := by
    rw [h3_21, h3_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [ite_eq_right hge_pos] at pc4
  have hm04 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
  have h29_4 : s4.getReg .x29 = BitVec.ofNat 64 heap := (r4 .x29).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29)))
  have h30_4 : s4.getReg .x30 = BitVec.ofNat 64 k := (r4 .x30).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans h30)))
  -- `7262..7275`: `tour := tour + 1`, check `changed`
  obtain ⟨s5, c5, pc5, m5, r5_18, r5⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.o8 s4 pc4 h29_4
  obtain ⟨s6, c6, pc6, m6, r6_21, r6⟩ := ex_w3_load_word_off (k := 1) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.o9 0 (by decide) rfl) s5 pc5 (hreal0.of_mem_eq (m5.trans hm04)) acc .w3Persist (w3Persist_placed 1 (by decide)) r5_18
  obtain ⟨s7, c7, pc7, m7, r7_21, r7⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
    (codeSlice_at_eq sl.o9 1 (by decide) rfl) s6 pc6
  have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 (tour + 1) := by
    rw [r7_21, r6_21, show w3Words ⟨.w3Persist, 0 + 1⟩ = BitVec.ofNat 64 tour from hWTour, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have h7_18 : s7.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r7 .x18 (by decide)).trans ((r6 .x18 (by decide)).trans r5_18)
  obtain ⟨s8, c8, pc8, hr8, hcf8, r8⟩ := ex_w3_store_word_off (k := 1) (by omega) .x18 .x21 (by decide)
    (codeSlice_at_eq sl.o9 2 (by decide) rfl) s7 pc7 (hreal0.of_mem_eq (m7.trans (m6.trans (m5.trans hm04)))) acc .w3Persist (w3Persist_placed 1 (by decide)) h7_18
  obtain ⟨s9, c9, pc9, m9, r9_22, r9⟩ := ex_w3_load_word_off (k := 3) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.o9 3 (by decide) rfl) s8 pc8 hr8 acc .w3Persist (w3Persist_placed 3 (by decide)) ((r8 .x18).trans h7_18)
  obtain ⟨s10, bs10, c10, hbs10, pc10, m10, r10⟩ := ex_beq_jal (by omega) (by unfold IDX_W3_W3_OUTER_CHK_DONE; omega)
    .x22 .x0 (codeSlice_at_eq sl.o9 4 (by decide) rfl) (codeSlice_at_eq sl.o9 5 (by decide) rfl) s9 pc9
  have h9_22 : s9.getReg .x22 = BitVec.ofNat 64 (if changed then 1 else 0) := by
    rw [r9_22]; simp only [updateMap]; rw [ite_eq_right (by decide)]; exact hWChg
  have h29_10 : s10.getReg .x29 = BitVec.ofNat 64 heap :=
    (r10 .x29).trans ((r9 .x29 (by decide)).trans ((r8 .x29).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans h29_4)))))
  have h30_10 : s10.getReg .x30 = BitVec.ofNat 64 k :=
    (r10 .x30).trans ((r9 .x30 (by decide)).trans ((r8 .x30).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans h30_4)))))
  have h10_18 : s10.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap :=
    (r10 .x18).trans ((r9 .x18 (by decide)).trans ((r8 .x18).trans h7_18))
  have h10_21 : s10.getReg .x21 = BitVec.ofNat 64 (tour + 1) :=
    (r10 .x21).trans ((r9 .x21 (by decide)).trans ((r8 .x21).trans h7_21))
  have hcf0_10 : ControlFrame s0 s10 heap := fun slot hs64 =>
    (getMem_of_mem_eq (m10.trans m9) _).trans ((hcf8 slot hs64).trans (getMem_of_mem_eq (m7.trans (m6.trans (m5.trans hm04))) _))
  -- Common checker at `IDX_W3_W3_OUTER_CHK_DONE` (`7285`)
  have hChkDone : ∀ (curT : Nat) (hcurT : curT < 2 ^ 33) (curW : W3Word → Word) (st : State),
      st.pc = pcAt IDX_W3_W3_OUTER_CHK_DONE →
      st.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap →
      st.getReg .x21 = BitVec.ofNat 64 curT →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getReg .x30 = BitVec.ofNat 64 k →
      W3Realizes cfg st heap live w3Live cells w3Cells words curW →
      curW ⟨.w3Persist, W3P_OUTER_TOUR⟩ = BitVec.ofNat 64 curT →
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_OUTER_TOUR⟩ → curW w = w3Words w) →
      ∃ st' bs w3W',
        Cps (bkzImage cfg) regions st st' bs bs ∧ bs ≤ 12 ∧
        st'.pc = pcAt (if curT < cfg.tours then IDX_W3_OUTER_LOOP else IDX_EXIT) ∧
        W3Realizes cfg st' heap live w3Live cells w3Cells words w3W' ∧
        (curT < cfg.tours →
          w3W' ⟨.w3Persist, W3P_OUTER_TOUR⟩ = BitVec.ofNat 64 curT ∧
          w3W' ⟨.w3Persist, W3P_OUTER_POS⟩ = 0#64 ∧
          w3W' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = 0#64 ∧
          (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_OUTER_TOUR⟩ → w ≠ ⟨.w3Persist, W3P_OUTER_POS⟩ →
            w ≠ ⟨.w3Persist, W3P_OUTER_CHANGED⟩ → w3W' w = w3Words w)) ∧
        ControlFrame st st' heap ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧ st'.getReg .x30 = BitVec.ofNat 64 k := by
    intro curT hcurT curW st hpc h18' h21' h29' h30' hreal hWT' hWO'
    obtain ⟨d1, cd1, pcd1, md1, rd1_22, rd1⟩ := ex_loadConst5 (by omega) .x22 (by decide) cfg.tours htours sl.o12 st hpc
    obtain ⟨d2, bsd2, cd2, hbsd2, pcd2, md2, rd2⟩ := ex_bltu_jal (by omega) (by unfold IDX_EXIT; omega)
      .x21 .x22 (codeSlice_at_eq sl.o13 0 (by decide) rfl) (codeSlice_at_eq sl.o13 1 (by decide) rfl) d1 pcd1
    have hd1_21 : d1.getReg .x21 = BitVec.ofNat 64 curT := (rd1 .x21 (by decide)).trans h21'
    have hm02 : d2.mem = st.mem := md2.trans md1
    have h29_d2 : d2.getReg .x29 = BitVec.ofNat 64 heap := (rd2 .x29).trans ((rd1 .x29 (by decide)).trans h29')
    have h30_d2 : d2.getReg .x30 = BitVec.ofNat 64 k := (rd2 .x30).trans ((rd1 .x30 (by decide)).trans h30')
    by_cases hlt : curT < cfg.tours
    · have hlt' : (d1.getReg .x21).toNat < (d1.getReg .x22).toNat := by
        rw [hd1_21, rd1_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
      rw [ite_eq_left hlt'] at pcd2
      have h18_d2 : d2.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (rd2 .x18).trans ((rd1 .x18 (by decide)).trans h18')
      obtain ⟨d3, cd3, pcd3, hrd3, hcfd3, rd3⟩ := ex_w3_store_word_off (k := 2) (by omega) .x18 .x0 (by decide)
        (codeSlice_at_eq sl.o13 2 (by decide) rfl) d2 pcd2 (hreal.of_mem_eq hm02) acc .w3Persist (w3Persist_placed 2 (by decide)) h18_d2
      obtain ⟨d4, cd4, pcd4, hrd4, hcfd4, rd4⟩ := ex_w3_store_word_off (k := 3) (by omega) .x18 .x0 (by decide)
        (codeSlice_at_eq sl.o13 3 (by decide) rfl) d3 pcd3 hrd3 acc .w3Persist (w3Persist_placed 3 (by decide)) ((rd3 .x18).trans h18_d2)
      obtain ⟨d5, cd5, pcd5, md5, rd5⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_OUTER_LOOP; omega)
        (codeSlice_at_eq sl.o13 4 (by decide) rfl) d4 pcd4
      refine ⟨d5, _, _, (((cd1.trans cd2).trans cd3).trans cd4).trans cd5, by omega, by rw [ite_eq_left hlt]; exact pcd5,
        hrd4.of_mem_eq md5, fun _ => ⟨by unfold updateMap; rw [ite_eq_right (by unfold W3P_OUTER_TOUR; decide), ite_eq_right (by unfold W3P_OUTER_TOUR; decide)]; exact hWT',
          by simp [updateMap, W3P_OUTER_POS, MachineState.getReg_x0],
          by simp [updateMap, W3P_OUTER_CHANGED, MachineState.getReg_x0],
          fun w h1 h2 h3 => by unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 3⟩ from h3), ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 2⟩ from h2)]; exact hWO' w h1⟩,
        fun slot hs64 => (getMem_of_mem_eq md5 _).trans ((hcfd4 slot hs64).trans ((hcfd3 slot hs64).trans (getMem_of_mem_eq hm02 _))),
        (rd5 .x29).trans ((rd4 .x29).trans ((rd3 .x29).trans h29_d2)), (rd5 .x30).trans ((rd4 .x30).trans ((rd3 .x30).trans h30_d2))⟩
    · have hnot : ¬ ((d1.getReg .x21).toNat < (d1.getReg .x22).toNat) := by
        rw [hd1_21, rd1_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
      rw [ite_eq_right hnot] at pcd2
      exact ⟨d2, _, curW, cd1.trans cd2, by omega, by rw [ite_eq_right hlt]; exact pcd2,
        hreal.of_mem_eq hm02, fun h => absurd h hlt, CellControl64.of_memory hm02, h29_d2, h30_d2⟩
  cases hch : changed with
  | true =>
    have hne0 : ¬ (s9.getReg .x22 = s9.getReg .x0) := by rw [h9_22, hch, MachineState.getReg_x0]; decide
    rw [ite_eq_right hne0] at pc10
    obtain ⟨sEnd, bsE, w3W', hcE, hbsE, hpcE, hrE, hPostE, hcfE, h29_E, h30_E⟩ :=
      hChkDone (tour + 1) htour _ s10 pc10 h10_18 h10_21 h29_10 h30_10 (hr8.of_mem_eq (m10.trans m9))
        (by simp [updateMap, W3P_OUTER_TOUR, h7_21]) (fun w hne => by unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 1⟩ from hne)])
    have hnext : nextTour = tour + 1 := by dsimp [nextTour]; rw [hch]; rfl
    have hcont : cont = decide (tour + 1 < cfg.tours) := by dsimp [cont]; rw [hch, hnext]; simp
    have hpcE' : sEnd.pc = pcAt (if cont then IDX_W3_OUTER_LOOP else IDX_EXIT) := by
      rw [hpcE, hcont]; by_cases h : tour + 1 < cfg.tours <;> simp [h]
    refine ⟨sEnd, _, w3W', (((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans hcE,
      by omega, hpcE', hrE, fun hct => by rw [hnext]; exact hPostE (by rw [hcont] at hct; exact of_decide_eq_true hct),
      hcf0_10.trans hcfE, h29_E, h30_E⟩
  | false =>
    have heq0 : s9.getReg .x22 = s9.getReg .x0 := by rw [h9_22, hch, MachineState.getReg_x0]; rfl
    rw [ite_eq_left heq0] at pc10
    obtain ⟨s11, c11, pc11, m11, r11_23, r11⟩ := ex_loadConst5 (by omega) .x23 (by decide) (cfg.tours1 + 1) htours1 sl.o10 s10 pc10
    obtain ⟨s12, bs12, c12, hbs12, pc12, m12, r12⟩ := ex_bltu_jal (by omega) (by unfold IDX_EXIT; omega)
      .x21 .x23 (codeSlice_at_eq sl.o11 0 (by decide) rfl) (codeSlice_at_eq sl.o11 1 (by decide) rfl) s11 pc11
    have h11_21 : s11.getReg .x21 = BitVec.ofNat 64 (tour + 1) := (r11 .x21 (by decide)).trans h10_21
    have h29_12 : s12.getReg .x29 = BitVec.ofNat 64 heap := (r12 .x29).trans ((r11 .x29 (by decide)).trans h29_10)
    have h30_12 : s12.getReg .x30 = BitVec.ofNat 64 k := (r12 .x30).trans ((r11 .x30 (by decide)).trans h30_10)
    have hm10_12 : s12.mem = s10.mem := m12.trans m11
    by_cases hstA : tour + 1 < cfg.tours1 + 1
    · have hlt_a : (s11.getReg .x21).toNat < (s11.getReg .x23).toNat := by
        rw [h11_21, r11_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hstA
      rw [ite_eq_left hlt_a] at pc12
      obtain ⟨s13, c13, pc13, m13, r13_21, r13⟩ := ex_addi (by omega) .x21 .x23 (by decide) (-1)
        (codeSlice_at_eq sl.o11 2 (by decide) rfl) s12 pc12
      have h13_21 : s13.getReg .x21 = BitVec.ofNat 64 cfg.tours1 := by
        rw [r13_21, r12 .x23, r11_23]
        simpa only [Nat.add_sub_cancel] using bv_sub_one (n := cfg.tours1 + 1) (by omega) (by omega)
      have h13_18 : s13.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap :=
        (r13 .x18 (by decide)).trans ((r12 .x18).trans ((r11 .x18 (by decide)).trans h10_18))
      obtain ⟨s14, c14, pc14, hr14, hcf14, r14⟩ := ex_w3_store_word_off (k := 1) (by omega) .x18 .x21 (by decide)
        (codeSlice_at_eq sl.o11 3 (by decide) rfl) s13 pc13 (hr8.of_mem_eq (m13.trans (hm10_12.trans (m10.trans m9))))
        acc .w3Persist (w3Persist_placed 1 (by decide)) h13_18
      obtain ⟨sEnd, bsE, w3W', hcE, hbsE, hpcE, hrE, hPostE, hcfE, h29_E, h30_E⟩ :=
        hChkDone cfg.tours1 (by omega) _ s14 pc14 ((r14 .x18).trans h13_18) ((r14 .x21).trans h13_21)
          ((r14 .x29).trans ((r13 .x29 (by decide)).trans h29_12)) ((r14 .x30).trans ((r13 .x30 (by decide)).trans h30_12))
          hr14 (by simp [updateMap, W3P_OUTER_TOUR, h13_21])
          (fun w hne => by unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 1⟩ from hne), ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 1⟩ from hne)])
      have hnext : nextTour = cfg.tours1 := by dsimp [nextTour]; rw [hch]; rfl
      have hcont : cont = decide (cfg.tours1 < cfg.tours) := by dsimp [cont]; rw [hch, hnext, decide_eq_true hstA]; simp
      have hpcE' : sEnd.pc = pcAt (if cont then IDX_W3_OUTER_LOOP else IDX_EXIT) := by
        rw [hpcE, hcont]; by_cases h : cfg.tours1 < cfg.tours <;> simp [h]
      have hcps := (((((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12).trans c13).trans c14).trans hcE
      refine ⟨sEnd, _, w3W', hcps, by omega, hpcE', hrE,
        fun hct => by rw [hnext]; exact hPostE (by rw [hcont] at hct; exact of_decide_eq_true hct),
        (hcf0_10.trans (fun slot hs64 => (hcf14 slot hs64).trans (getMem_of_mem_eq (m13.trans hm10_12) _))).trans hcfE, h29_E, h30_E⟩
    · have hnot_a : ¬ ((s11.getReg .x21).toNat < (s11.getReg .x23).toNat) := by
        rw [h11_21, r11_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hstA
      rw [ite_eq_right hnot_a] at pc12
      have hcont : cont = false := by dsimp [cont]; rw [hch, decide_eq_false hstA]; rfl
      have hcps := (((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12)
      exact ⟨s12, _, _, hcps, by omega, by rw [hcont]; exact pc12,
        hr8.of_mem_eq (hm10_12.trans (m10.trans m9)), (fun h => by rw [hcont] at h; cases h),
        hcf0_10.trans (CellControl64.of_memory hm10_12), h29_12, h30_12⟩

/-! ## Section 3: `W3Frame`, `blk42_w3LaunchSub`, & `blk43_w3FrameStart` (`7295..7573`) -/

/-- Exact 8-word frame record stored at `w3Persist[W3P_FRAME_BASE + 8 * slot .. +7]`. -/
structure W3Frame where
  mode   : Nat  -- `0 = SlideDual (primal outer)`, `1 = DualSlide (dual outer)`
  base   : Nat
  stop   : Nat
  b1     : Nat
  phase  : Nat
  k      : Nat
  trim   : Nat
  rep    : Nat  -- `0 = single pass`, `1 = repeat until clean`
  deriving DecidableEq

def HasW3Frame (w3Words : W3Word → Word) (slot : Nat) (fr : W3Frame) : Prop :=
  let b := W3P_FRAME_BASE + 8 * slot
  w3Words ⟨.w3Persist, b + 0⟩ = BitVec.ofNat 64 fr.mode ∧
  w3Words ⟨.w3Persist, b + 1⟩ = BitVec.ofNat 64 fr.base ∧
  w3Words ⟨.w3Persist, b + 2⟩ = BitVec.ofNat 64 fr.stop ∧
  w3Words ⟨.w3Persist, b + 3⟩ = BitVec.ofNat 64 fr.b1 ∧
  w3Words ⟨.w3Persist, b + 4⟩ = BitVec.ofNat 64 fr.phase ∧
  w3Words ⟨.w3Persist, b + 5⟩ = BitVec.ofNat 64 fr.k ∧
  w3Words ⟨.w3Persist, b + 6⟩ = BitVec.ofNat 64 fr.trim ∧
  w3Words ⟨.w3Persist, b + 7⟩ = BitVec.ofNat 64 fr.rep

private structure Blk42Slices (cfg : BkzConfig) : Prop where
  l0  : CodeSlice (bkzImage cfg) 7295 [.SUB .x25 .x22 .x21]
  l1  : CodeSlice (bkzImage cfg) 7296 (loadConst5 .x26 cfg.betaLvl1)
  l2  : CodeSlice (bkzImage cfg) 7301 [.BLTU .x26 .x25 8, .JAL .x0 (jalOff 7302 IDX_W3_W3_LS_DIRECT)]
  l3  : CodeSlice (bkzImage cfg) 7303 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  l4  : CodeSlice (bkzImage cfg) 7311 [.LD .x27 .x18 32, .ADDI .x28 .x27 1, .SD .x18 .x28 32, .ADDI .x28 .x0 2, .SD .x18 .x28 0, .ADD .x28 .x26 .x26, .BLTU .x28 .x25 8, .JAL .x0 (jalOff 7318 IDX_W3_W3_LS_B1_OK)]
  l5  : CodeSlice (bkzImage cfg) 7319 (loadConst5 .x26 cfg.betaLvl2)
  l6  : CodeSlice (bkzImage cfg) 7324 [.SD .x29 .x21 464, .SD .x29 .x22 472, .SD .x29 .x23 496, .SD .x29 .x24 504]
  l7  : CodeSlice (bkzImage cfg) 7328 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  l8  : CodeSlice (bkzImage cfg) 7336 [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10]
  l9  : CodeSlice (bkzImage cfg) 7340 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  l10 : CodeSlice (bkzImage cfg) 7350 [.LD .x21 .x29 464, .LD .x22 .x29 472, .LD .x23 .x29 496, .LD .x24 .x29 504, .SD .x18 .x23 0, .SD .x18 .x21 8, .SD .x18 .x22 16, .SD .x18 .x26 24, .SD .x18 .x0 32, .SD .x18 .x0 40, .SD .x18 .x0 48, .SD .x18 .x24 56, .JAL .x0 (jalOff 7362 IDX_W3_FRAME_START)]
  l11 : CodeSlice (bkzImage cfg) 7363 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  l12 : CodeSlice (bkzImage cfg) 7371 [.SD .x18 .x23 40, .SD .x18 .x24 48, .SD .x18 .x21 56, .SD .x18 .x22 64, .SD .x29 .x21 392, .SD .x29 .x22 400, .SUB .x25 .x22 .x21, .SD .x29 .x25 408, .SD .x29 .x0 424, .LD .x26 .x18 32, .OR .x26 .x26 .x24, .BNE .x26 .x0 8, .JAL .x0 (jalOff 7383 IDX_W3_W3_LS_DO_ENUM), .ADDI .x26 .x0 2, .SD .x18 .x26 0, .BNE .x23 .x0 8, .JAL .x0 (jalOff 7387 IDX_COMPUTE_WEIGHTS), .JAL .x0 (jalOff 7388 IDX_W3_DUAL_PREP)]

private theorem blk42Slices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : Blk42Slices cfg := by
  have hb := (w3BlockSlices cfg hw3).b42
  unfold blk42_w3LaunchSub at hb
  have ⟨l0, hb⟩  := hb.seq_cons_eq (next := 7296) (by unfold IDX_W3_LAUNCH_SUB; rfl)
  have ⟨l1, hb⟩  := hb.seq_cons_eq (next := 7301) (by simp [loadConst5])
  have ⟨l2, hb⟩  := hb.seq_cons_eq (next := 7303) (by simp)
  have ⟨l3, hb⟩  := hb.seq_cons_eq (next := 7311) (by simp [loadWordAddrConst, loadConst7])
  have ⟨l4, hb⟩  := hb.seq_cons_eq (next := 7319) (by simp)
  have ⟨l5, hb⟩  := hb.seq_cons_eq (next := 7324) (by simp [loadConst5])
  have ⟨l6, hb⟩  := hb.seq_cons_eq (next := 7328) (by simp)
  have ⟨l7, hb⟩  := hb.seq_cons_eq (next := 7336) (by simp [loadWordAddrConst, loadConst7])
  have ⟨l8, hb⟩  := hb.seq_cons_eq (next := 7340) (by simp)
  have ⟨l9, hb⟩  := hb.seq_cons_eq (next := 7350) (by simp [loadWordAddrReg, loadConst7])
  have ⟨l10, hb⟩ := hb.seq_cons_eq (next := 7363) (by simp)
  have ⟨l11, hb⟩ := hb.seq_cons_eq (next := 7371) (by simp [loadWordAddrConst, loadConst7])
  have ⟨l12, _⟩  := hb.seq_cons_eq (next := 7389) (by simp)
  exact ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩

/-- Direct leaf launch entry at `IDX_W3_W3_LS_DIRECT` (`7363..7388`) — shared by `blk42`, `blk44_subResume`,
and `blk44_trimLoop`! Sets `W3P[5..8]`, `SLOT_POS/STOP/S/FOUND`, `W3P_ACTIVE := 2` (if `sp > 0 ∨ rep > 0`),
and jumps to `IDX_COMPUTE_WEIGHTS` (`mode = 0`) or `IDX_W3_DUAL_PREP` (`mode = 1`). -/
theorem blk42_w3LaunchSub_direct_entry_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap base stop sp : Nat} {mode rep : Bool}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hpos : base + 2 ≤ stop) (hstop : stop ≤ 1024) (hsp : sp ≤ 2)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_W3_LS_DIRECT)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0))
    (h24 : s0.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0))
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 30 ∧
      t.pc = pcAt (if mode then IDX_W3_DUAL_PREP else IDX_COMPUTE_WEIGHTS) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_IN_DUAL⟩ = BitVec.ofNat 64 (if mode then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_SUB_MODE⟩ = BitVec.ofNat 64 (if rep then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_SUB_BASE⟩ = BitVec.ofNat 64 base ∧
      w3Words' ⟨.w3Persist, W3P_SUB_STOP⟩ = BitVec.ofNat 64 stop ∧
      w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = (if sp ≠ 0 ∨ rep = true then BitVec.ofNat 64 2 else w3Words ⟨.w3Persist, W3P_ACTIVE⟩) ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ → w ≠ ⟨.w3Persist, W3P_IN_DUAL⟩ →
        w ≠ ⟨.w3Persist, W3P_SUB_MODE⟩ → w ≠ ⟨.w3Persist, W3P_SUB_BASE⟩ → w ≠ ⟨.w3Persist, W3P_SUB_STOP⟩ →
        w3Words' w = w3Words w) ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 base ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - base) ∧
      t.getMem (slotAddress heap SLOT_FOUND) = 0#64 ∧
      SlotsBelowEq heap 49 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk42Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.l11 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, hr2, hcf2, r2⟩ := ex_w3_store_word_off (k := 5) (by omega) .x18 .x23 (by decide)
    (codeSlice_at_eq sl.l12 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist (w3Persist_placed 5 (by decide)) r1_18
  obtain ⟨s3, c3, pc3, hr3, hcf3, r3⟩ := ex_w3_store_word_off (k := 6) (by omega) .x18 .x24 (by decide)
    (codeSlice_at_eq sl.l12 1 (by decide) rfl) s2 pc2 hr2 acc .w3Persist (w3Persist_placed 6 (by decide)) ((r2 .x18).trans r1_18)
  obtain ⟨s4, c4, pc4, hr4, hcf4, r4⟩ := ex_w3_store_word_off (k := 7) (by omega) .x18 .x21 (by decide)
    (codeSlice_at_eq sl.l12 2 (by decide) rfl) s3 pc3 hr3 acc .w3Persist (w3Persist_placed 7 (by decide)) ((r3 .x18).trans ((r2 .x18).trans r1_18))
  obtain ⟨s5, c5, pc5, hr5, hcf5, r5⟩ := ex_w3_store_word_off (k := 8) (by omega) .x18 .x22 (by decide)
    (codeSlice_at_eq sl.l12 3 (by decide) rfl) s4 pc4 hr4 acc .w3Persist (w3Persist_placed 8 (by decide)) ((r4 .x18).trans ((r3 .x18).trans ((r2 .x18).trans r1_18)))
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap :=
    (r5 .x29).trans ((r4 .x29).trans ((r3 .x29).trans ((r2 .x29).trans ((r1 .x29 (by decide)).trans h29))))
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 base :=
    (r5 .x21).trans ((r4 .x21).trans ((r3 .x21).trans ((r2 .x21).trans ((r1 .x21 (by decide)).trans h21))))
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 stop :=
    (r5 .x22).trans ((r4 .x22).trans ((r3 .x22).trans ((r2 .x22).trans ((r1 .x22 (by decide)).trans h22))))
  have h5_23 : s5.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) :=
    (r5 .x23).trans ((r4 .x23).trans ((r3 .x23).trans ((r2 .x23).trans ((r1 .x23 (by decide)).trans h23))))
  have h5_24 : s5.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0) :=
    (r5 .x24).trans ((r4 .x24).trans ((r3 .x24).trans ((r2 .x24).trans ((r1 .x24 (by decide)).trans h24))))
  have h5_18 : s5.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap :=
    (r5 .x18).trans ((r4 .x18).trans ((r3 .x18).trans ((r2 .x18).trans r1_18)))
  obtain ⟨s6, c6, pc6, hr6, hPos6, hsl6, r6⟩ := ex_w3_store_slot (slot := SLOT_POS) (by omega) .x21 (by unfold SLOT_POS; decide)
    (codeSlice_at_eq sl.l12 4 (by decide) rfl) s5 pc5 h5_29 hr5 acc
  obtain ⟨s7, c7, pc7, hr7, hSt7, hsl7, r7⟩ := ex_w3_store_slot (slot := SLOT_STOP) (by omega) .x22 (by unfold SLOT_STOP; decide)
    (codeSlice_at_eq sl.l12 5 (by decide) rfl) s6 pc6 ((r6 .x29).trans h5_29) hr6 acc
  obtain ⟨s8, c8, pc8, m8, r8_25, r8⟩ := ex_sub (regions := regions) (by omega) .x25 .x22 .x21 (by decide)
    (codeSlice_at_eq sl.l12 6 (by decide) rfl) s7 pc7
  have h8_25 : s8.getReg .x25 = BitVec.ofNat 64 (stop - base) := by
    rw [r8_25, (r7 .x22).trans ((r6 .x22).trans h5_22), (r7 .x21).trans ((r6 .x21).trans h5_21)]
    exact bv_sub_ofNat (by omega) (by omega)
  obtain ⟨s9, c9, pc9, hr9, hS9, hsl9, r9⟩ := ex_w3_store_slot (slot := SLOT_S) (by omega) .x25 (by unfold SLOT_S; decide)
    (codeSlice_at_eq sl.l12 7 (by decide) rfl) s8 pc8 ((r8 .x29 (by decide)).trans ((r7 .x29).trans ((r6 .x29).trans h5_29)))
    (hr7.of_mem_eq m8) acc
  obtain ⟨s10, c10, pc10, hr10, hFd10, hsl10, r10⟩ := ex_w3_store_slot (slot := SLOT_FOUND) (by omega) .x0 (by unfold SLOT_FOUND; decide)
    (codeSlice_at_eq sl.l12 8 (by decide) rfl) s9 pc9 ((r9 .x29).trans ((r8 .x29 (by decide)).trans ((r7 .x29).trans ((r6 .x29).trans h5_29))))
    hr9 acc
  have h10_18 : s10.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap :=
    (r10 .x18).trans ((r9 .x18).trans ((r8 .x18 (by decide)).trans ((r7 .x18).trans ((r6 .x18).trans h5_18))))
  obtain ⟨s11, c11, pc11, m11, r11_26, r11⟩ := ex_w3_load_word_off (k := 4) (by omega) .x26 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.l12 9 (by decide) rfl) s10 pc10 hr10 acc .w3Persist (w3Persist_placed 4 (by decide)) h10_18
  obtain ⟨s12, c12, pc12, m12, r12_26, r12⟩ := ex_or (regions := regions) (by omega) .x26 .x26 .x24 (by decide)
    (codeSlice_at_eq sl.l12 10 (by decide) rfl) s11 pc11
  obtain ⟨s13, bs13, c13, hbs13, pc13, m13, r13⟩ := ex_bne_jal (regions := regions) (by omega) (by unfold IDX_W3_W3_LS_DO_ENUM; omega)
    .x26 .x0 (codeSlice_at_eq sl.l12 11 (by decide) rfl) (codeSlice_at_eq sl.l12 12 (by decide) rfl) s12 pc12
  have h12_26 : s12.getReg .x26 = BitVec.ofNat 64 sp ||| BitVec.ofNat 64 (if rep then 1 else 0) := by
    rw [r12_26, r11_26, (r11 .x24 (by decide)).trans ((r10 .x24).trans ((r9 .x24).trans ((r8 .x24 (by decide)).trans ((r7 .x24).trans ((r6 .x24).trans h5_24)))))]
    simp only [updateMap]; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), show w3Words ⟨.w3Persist, 0 + 4⟩ = BitVec.ofNat 64 sp from hWSp]
  have h13_18 : s13.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap :=
    (r13 .x18).trans ((r12 .x18 (by decide)).trans ((r11 .x18 (by decide)).trans h10_18))
  have h13_23 : s13.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) :=
    (r13 .x23).trans ((r12 .x23 (by decide)).trans ((r11 .x23 (by decide)).trans ((r10 .x23).trans ((r9 .x23).trans
      ((r8 .x23 (by decide)).trans ((r7 .x23).trans ((r6 .x23).trans h5_23)))))))
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap :=
    (r13 .x29).trans ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans ((r10 .x29).trans ((r9 .x29).trans
      ((r8 .x29 (by decide)).trans ((r7 .x29).trans ((r6 .x29).trans h5_29)))))))
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 :=
    (r13 .x30).trans ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide)).trans ((r10 .x30).trans ((r9 .x30).trans
      ((r8 .x30 (by decide)).trans ((r7 .x30).trans ((r6 .x30).trans ((r5 .x30).trans ((r4 .x30).trans ((r3 .x30).trans ((r2 .x30).trans (r1 .x30 (by decide)))))))))))))
  have hm10_13 : s13.mem = s10.mem := m13.trans (m12.trans m11)
  -- Active flag update at `7384..7385`
  have hActStep : ∃ sA bsA w3W', Cps (bkzImage cfg) regions s13 sA bsA bsA ∧ bsA ≤ 2 ∧
      sA.pc = pcAt IDX_W3_W3_LS_DO_ENUM ∧
      W3Realizes cfg sA heap live w3Live cells w3Cells words w3W' ∧
      w3W' ⟨.w3Persist, W3P_IN_DUAL⟩ = BitVec.ofNat 64 (if mode then 1 else 0) ∧
      w3W' ⟨.w3Persist, W3P_SUB_MODE⟩ = BitVec.ofNat 64 (if rep then 1 else 0) ∧
      w3W' ⟨.w3Persist, W3P_SUB_BASE⟩ = BitVec.ofNat 64 base ∧
      w3W' ⟨.w3Persist, W3P_SUB_STOP⟩ = BitVec.ofNat 64 stop ∧
      w3W' ⟨.w3Persist, W3P_ACTIVE⟩ = (if sp ≠ 0 ∨ rep = true then BitVec.ofNat 64 2 else w3Words ⟨.w3Persist, W3P_ACTIVE⟩) ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ → w ≠ ⟨.w3Persist, W3P_IN_DUAL⟩ →
        w ≠ ⟨.w3Persist, W3P_SUB_MODE⟩ → w ≠ ⟨.w3Persist, W3P_SUB_BASE⟩ → w ≠ ⟨.w3Persist, W3P_SUB_STOP⟩ →
        w3W' w = w3Words w) ∧
      ControlFrame s13 sA heap ∧ sA.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) ∧
      sA.getReg .x29 = BitVec.ofNat 64 heap ∧ sA.getReg .x30 = s0.getReg .x30 := by
    have hval1 : s1.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) := (r1 .x23 (by decide)).trans h23
    have hval2 : s2.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0) := (r2 .x24).trans ((r1 .x24 (by decide)).trans h24)
    have hval3 : s3.getReg .x21 = BitVec.ofNat 64 base := (r3 .x21).trans ((r2 .x21).trans ((r1 .x21 (by decide)).trans h21))
    have hval4 : s4.getReg .x22 = BitVec.ofNat 64 stop := (r4 .x22).trans ((r3 .x22).trans ((r2 .x22).trans ((r1 .x22 (by decide)).trans h22)))
    by_cases hor : sp ≠ 0 ∨ rep = true
    · have hne0 : s12.getReg .x26 ≠ s12.getReg .x0 := by
        rw [h12_26, MachineState.getReg_x0]
        rcases hor with hsp0 | hrep
        · have : sp = 1 ∨ sp = 2 ∨ sp = 3 := by omega
          cases rep <;> rcases this with rfl | rfl | rfl <;> decide
        · subst hrep; have : sp = 0 ∨ sp = 1 ∨ sp = 2 ∨ sp = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
      rw [ite_eq_left hne0] at pc13
      obtain ⟨a1, ca1, pca1, ma1, ra1_26, ra1⟩ := ex_addi (by omega) .x26 .x0 (by decide) 2
        (codeSlice_at_eq sl.l12 13 (by decide) rfl) s13 pc13
      have ha1_26 : a1.getReg .x26 = BitVec.ofNat 64 2 := by rw [ra1_26, MachineState.getReg_x0]; rfl
      obtain ⟨a2, ca2, pca2, hra2, hcfa2, ra2⟩ := ex_w3_store_word_off (k := 0) (by omega) .x18 .x26 (by decide)
        (codeSlice_at_eq sl.l12 14 (by decide) rfl) a1 pca1 (hr10.of_mem_eq (ma1.trans hm10_13)) acc .w3Persist
        (w3Persist_placed 0 (by decide)) ((ra1 .x18 (by decide)).trans h13_18)
      refine ⟨a2, _, _, ca1.trans ca2, by omega, pca2, hra2,
        by simp [updateMap, W3P_IN_DUAL, hval1], by simp [updateMap, W3P_SUB_MODE, hval2],
        by simp [updateMap, W3P_SUB_BASE, hval3], by simp [updateMap, W3P_SUB_STOP, hval4],
        by simp [updateMap, W3P_ACTIVE, ha1_26, hor],
        fun w h0 h5 h6 h7 h8 => by simp [updateMap, W3P_ACTIVE, W3P_IN_DUAL, W3P_SUB_MODE, W3P_SUB_BASE, W3P_SUB_STOP] at *; rw [ite_eq_right h0, ite_eq_right h8, ite_eq_right h7, ite_eq_right h6, ite_eq_right h5],
        fun slot hs64 => (hcfa2 slot hs64).trans (getMem_of_mem_eq ma1 _),
        (ra2 .x23).trans ((ra1 .x23 (by decide)).trans h13_23),
        (ra2 .x29).trans ((ra1 .x29 (by decide)).trans h13_29), (ra2 .x30).trans ((ra1 .x30 (by decide)).trans h13_30)⟩
    · have hsp0 : sp = 0 := by tauto
      have hrep0 : rep = false := by cases rep <;> tauto
      have heq0 : ¬ (s12.getReg .x26 ≠ s12.getReg .x0) := by
        rw [h12_26, hsp0, hrep0, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq0] at pc13
      refine ⟨s13, 0, _, Cps.refl _ _ _, by omega, pc13, hr10.of_mem_eq hm10_13,
        by simp [updateMap, W3P_IN_DUAL, hval1], by simp [updateMap, W3P_SUB_MODE, hval2],
        by simp [updateMap, W3P_SUB_BASE, hval3], by simp [updateMap, W3P_SUB_STOP, hval4],
        by simp [updateMap, W3P_ACTIVE, hor],
        fun w _ h5 h6 h7 h8 => by simp [updateMap, W3P_IN_DUAL, W3P_SUB_MODE, W3P_SUB_BASE, W3P_SUB_STOP] at *; rw [ite_eq_right h8, ite_eq_right h7, ite_eq_right h6, ite_eq_right h5],
        fun _ _ => rfl, h13_23, h13_29, h13_30⟩
  obtain ⟨sA, bsA, w3W', hcA, hbsA, hpcA, hrA, hW5, hW6, hW7, hW8, hW0, hWO, hcfA, hA23, hA29, hA30⟩ := hActStep
  -- `7386..7388`: dispatch on `mode` (`x23`)
  obtain ⟨sB, bsB, cB, hbsB, pcB, mB, rB⟩ := ex_bne_jal (by omega) (by unfold IDX_COMPUTE_WEIGHTS; omega)
    .x23 .x0 (codeSlice_at_eq sl.l12 15 (by decide) rfl) (codeSlice_at_eq sl.l12 16 (by decide) rfl) sA hpcA
  have hsl_0_A : ∀ slot < 64, slot ≠ SLOT_POS → slot ≠ SLOT_STOP → slot ≠ SLOT_S → slot ≠ SLOT_FOUND →
      sA.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot) := fun slot hs64 h1 h2 h3 h4 =>
    (hcfA slot hs64).trans ((getMem_of_mem_eq hm10_13 _).trans ((hsl10 slot hs64 h4).trans ((hsl9 slot hs64 h3).trans
      ((getMem_of_mem_eq m8 _).trans ((hsl7 slot hs64 h2).trans ((hsl6 slot hs64 h1).trans
        ((hcf5 slot hs64).trans ((hcf4 slot hs64).trans ((hcf3 slot hs64).trans ((hcf2 slot hs64).trans (getMem_of_mem_eq m1 _)))))))))))
  have hPosA : sA.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 base :=
    (hcfA SLOT_POS (by unfold SLOT_POS; decide)).trans ((getMem_of_mem_eq hm10_13 _).trans
      ((hsl10 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans ((hsl9 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans
        ((getMem_of_mem_eq m8 _).trans ((hsl7 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans (hPos6.trans h5_21))))))
  have hStopA : sA.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop :=
    (hcfA SLOT_STOP (by unfold SLOT_STOP; decide)).trans ((getMem_of_mem_eq hm10_13 _).trans
      ((hsl10 SLOT_STOP (by unfold SLOT_STOP; decide) (by decide)).trans ((hsl9 SLOT_STOP (by unfold SLOT_STOP; decide) (by decide)).trans
        ((getMem_of_mem_eq m8 _).trans (hSt7.trans ((r6 .x22).trans h5_22))))))
  have hSA : sA.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - base) :=
    (hcfA SLOT_S (by unfold SLOT_S; decide)).trans ((getMem_of_mem_eq hm10_13 _).trans
      ((hsl10 SLOT_S (by unfold SLOT_S; decide) (by decide)).trans (hS9.trans h8_25)))
  have hFdA : sA.getMem (slotAddress heap SLOT_FOUND) = 0#64 :=
    (hcfA SLOT_FOUND (by unfold SLOT_FOUND; decide)).trans ((getMem_of_mem_eq hm10_13 _).trans (hFd10.trans (MachineState.getReg_x0 s9)))
  have hcps_A := c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8 |>.trans c9 |>.trans c10 |>.trans c11 |>.trans c12 |>.trans c13 |>.trans hcA
  cases hm : mode with
  | false =>
    have heq0 : ¬ (sA.getReg .x23 ≠ sA.getReg .x0) := by rw [hA23, hm, MachineState.getReg_x0]; decide
    rw [ite_eq_right heq0] at pcB
    exact ⟨sB, _, w3W', hcps_A.trans cB, by omega, pcB, hrA.of_mem_eq mB, by rw [hm] at hW5; exact hW5, hW6, hW7, hW8, hW0, hWO,
      (getMem_of_mem_eq mB _).trans hPosA, (getMem_of_mem_eq mB _).trans hStopA, (getMem_of_mem_eq mB _).trans hSA, (getMem_of_mem_eq mB _).trans hFdA,
      fun slot hsl => (getMem_of_mem_eq mB _).trans (hsl_0_A slot (by omega) (by unfold SLOT_POS; omega) (by unfold SLOT_STOP; omega) (by unfold SLOT_S; omega) (by unfold SLOT_FOUND; omega)),
      (rB .x29).trans hA29, (rB .x30).trans hA30⟩
  | true =>
    have hne0 : sA.getReg .x23 ≠ sA.getReg .x0 := by rw [hA23, hm, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne0] at pcB
    obtain ⟨sC, cC, pcC, mC, rC⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DUAL_PREP; omega)
      (codeSlice_at_eq sl.l12 17 (by decide) rfl) sB pcB
    have hmAC : sC.mem = sA.mem := mC.trans mB
    exact ⟨sC, _, w3W', (hcps_A.trans cB).trans cC, by omega, pcC, hrA.of_mem_eq hmAC, by rw [hm] at hW5; exact hW5, hW6, hW7, hW8, hW0, hWO,
      (getMem_of_mem_eq hmAC _).trans hPosA, (getMem_of_mem_eq hmAC _).trans hStopA, (getMem_of_mem_eq hmAC _).trans hSA, (getMem_of_mem_eq hmAC _).trans hFdA,
      fun slot hsl => (getMem_of_mem_eq hmAC _).trans (hsl_0_A slot (by omega) (by unfold SLOT_POS; omega) (by unfold SLOT_STOP; omega) (by unfold SLOT_S; omega) (by unfold SLOT_FOUND; omega)),
      (rC .x29).trans ((rB .x29).trans hA29), (rC .x30).trans ((rB .x30).trans hA30)⟩

/-- `blk42_w3LaunchSub` (`7295..7388`): if `stop - base ≤ cfg.betaLvl1`, dispatches directly via
`blk42_w3LaunchSub_direct_entry_at`; if `stop - base > cfg.betaLvl1`, pushes a new `W3Frame` at
slot `sp` (`sp < 3`, incrementing `W3P_SP := sp + 1`, `W3P_ACTIVE := 2`) and jumps to `IDX_W3_FRAME_START`! -/
theorem blk42_w3LaunchSub_direct_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap base stop sp : Nat} {mode rep : Bool}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hpos : base + 2 ≤ stop) (hstop : stop ≤ 1024) (hsp : sp ≤ 2)
    (hle : stop - base ≤ cfg.betaLvl1) (hb1 : cfg.betaLvl1 < 2 ^ 33)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_LAUNCH_SUB)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0))
    (h24 : s0.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0))
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 40 ∧
      t.pc = pcAt (if mode then IDX_W3_DUAL_PREP else IDX_COMPUTE_WEIGHTS) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_IN_DUAL⟩ = BitVec.ofNat 64 (if mode then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_SUB_MODE⟩ = BitVec.ofNat 64 (if rep then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_SUB_BASE⟩ = BitVec.ofNat 64 base ∧
      w3Words' ⟨.w3Persist, W3P_SUB_STOP⟩ = BitVec.ofNat 64 stop ∧
      w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = (if sp ≠ 0 ∨ rep = true then BitVec.ofNat 64 2 else w3Words ⟨.w3Persist, W3P_ACTIVE⟩) ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ → w ≠ ⟨.w3Persist, W3P_IN_DUAL⟩ →
        w ≠ ⟨.w3Persist, W3P_SUB_MODE⟩ → w ≠ ⟨.w3Persist, W3P_SUB_BASE⟩ → w ≠ ⟨.w3Persist, W3P_SUB_STOP⟩ →
        w3Words' w = w3Words w) ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 base ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - base) ∧
      t.getMem (slotAddress heap SLOT_FOUND) = 0#64 ∧
      SlotsBelowEq heap 49 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk42Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_25, r1⟩ := ex_sub (by omega) .x25 .x22 .x21 (by decide)
    (codeSlice_at_eq sl.l0 0 (by decide) rfl) s0 hpc0
  have h1_25 : s1.getReg .x25 = BitVec.ofNat 64 (stop - base) := by
    rw [r1_25, h22, h21]; exact bv_sub_ofNat (by omega) (by omega)
  obtain ⟨s2, c2, pc2, m2, r2_26, r2⟩ := ex_loadConst5 (by omega) .x26 (by decide) cfg.betaLvl1 hb1 sl.l1 s1 pc1
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_W3_LS_DIRECT; omega)
    .x26 .x25 (codeSlice_at_eq sl.l2 0 (by decide) rfl) (codeSlice_at_eq sl.l2 1 (by decide) rfl) s2 pc2
  have hnot : ¬ ((s2.getReg .x26).toNat < (s2.getReg .x25).toNat) := by
    rw [r2_26, r2 .x25 (by decide), h1_25, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [ite_eq_right hnot] at pc3
  have hm03 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  obtain ⟨t, bs, w3W', hc, hbs, hpc, hr, h5, h6, h7, h8, h0, hO, hP, hSt, hS, hF, hsl, h29', h30'⟩ :=
    blk42_w3LaunchSub_direct_entry_at hcfg hw3 hpos hstop hsp hWSp acc s3 pc3
      ((r3 .x21).trans ((r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21)))
      ((r3 .x22).trans ((r2 .x22 (by decide)).trans ((r1 .x22 (by decide)).trans h22)))
      ((r3 .x23).trans ((r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans h23)))
      ((r3 .x24).trans ((r2 .x24 (by decide)).trans ((r1 .x24 (by decide)).trans h24)))
      ((r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29)))
      (hreal0.of_mem_eq hm03)
  exact ⟨t, _, w3W', ((c1.trans c2).trans c3).trans hc, by omega, hpc, hr, h5, h6, h7, h8, h0, hO, hP, hSt, hS, hF,
    (SlotsBelowEq.of_mem_eq hm03).trans hsl, h29',
    h30'.trans ((r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide))))⟩

theorem blk42_w3LaunchSub_push_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap base stop sp : Nat} {mode rep : Bool}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hpos : base + 2 ≤ stop) (hstop : stop ≤ 1024) (hsp : sp < 2)
    (hgt : cfg.betaLvl1 < stop - base) (hb1 : cfg.betaLvl1 < 2 ^ 32) (hb2 : cfg.betaLvl2 < 2 ^ 33)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_LAUNCH_SUB)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0))
    (h24 : s0.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0))
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let b1 := if 2 * cfg.betaLvl1 < stop - base then cfg.betaLvl2 else cfg.betaLvl1
    let fr : W3Frame := ⟨if mode then 1 else 0, base, stop, b1, 0, 0, 0, if rep then 1 else 0⟩
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 72 ∧
      t.pc = pcAt IDX_W3_FRAME_START ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 2 ∧
      w3Words' ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 (sp + 1) ∧
      HasW3Frame w3Words' sp fr ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ → w ≠ ⟨.w3Persist, W3P_SP⟩ →
        (w.kind = .w3Persist → ¬ (W3P_FRAME_BASE + 8 * sp ≤ w.index ∧ w.index < W3P_FRAME_BASE + 8 * sp + 8)) →
        w3Words' w = w3Words w) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  intro b1 fr
  let sl := blk42Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * sp
  have hfb_lt : fb + 7 < 32 := by dsimp [fb, W3P_FRAME_BASE]; omega
  obtain ⟨s1, c1, pc1, m1, r1_25, r1⟩ := ex_sub (by omega) .x25 .x22 .x21 (by decide)
    (codeSlice_at_eq sl.l0 0 (by decide) rfl) s0 hpc0
  have h1_25 : s1.getReg .x25 = BitVec.ofNat 64 (stop - base) := by
    rw [r1_25, h22, h21]; exact bv_sub_ofNat (by omega) (by omega)
  obtain ⟨s2, c2, pc2, m2, r2_26, r2⟩ := ex_loadConst5 (by omega) .x26 (by decide) cfg.betaLvl1 (by omega) sl.l1 s1 pc1
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_W3_LS_DIRECT; omega)
    .x26 .x25 (codeSlice_at_eq sl.l2 0 (by decide) rfl) (codeSlice_at_eq sl.l2 1 (by decide) rfl) s2 pc2
  have hlt_b1 : (s2.getReg .x26).toNat < (s2.getReg .x25).toNat := by
    rw [r2_26, r2 .x25 (by decide), h1_25, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hgt
  rw [ite_eq_left hlt_b1] at pc3
  have hm03 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
  -- `7303..7318`: `W3P_SP := sp + 1`, `W3P_ACTIVE := 2`, pick `b1`
  obtain ⟨s4, c4, pc4, m4, r4_18, r4⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.l3 s3 pc3 h3_29
  obtain ⟨s5, c5, pc5, m5, r5_27, r5⟩ := ex_w3_load_word_off (k := 4) (by omega) .x27 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.l4 0 (by decide) rfl) s4 pc4 (hreal0.of_mem_eq (m4.trans hm03)) acc .w3Persist (w3Persist_placed 4 (by decide)) r4_18
  obtain ⟨s6, c6, pc6, m6, r6_28, r6⟩ := ex_addi (by omega) .x28 .x27 (by decide) 1 (codeSlice_at_eq sl.l4 1 (by decide) rfl) s5 pc5
  have h6_28 : s6.getReg .x28 = BitVec.ofNat 64 (sp + 1) := by
    rw [r6_28, r5_27, show w3Words ⟨.w3Persist, 0 + 4⟩ = BitVec.ofNat 64 sp from hWSp, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have h6_18 : s6.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r6 .x18 (by decide)).trans ((r5 .x18 (by decide)).trans r4_18)
  obtain ⟨s7, c7, pc7, hr7, hcf7, r7⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x28 (by decide)
    (codeSlice_at_eq sl.l4 2 (by decide) rfl) s6 pc6 (hreal0.of_mem_eq (m6.trans (m5.trans (m4.trans hm03)))) acc .w3Persist (w3Persist_placed 4 (by decide)) h6_18
  obtain ⟨s8, c8, pc8, m8, r8_28, r8⟩ := ex_addi (by omega) .x28 .x0 (by decide) 2 (codeSlice_at_eq sl.l4 3 (by decide) rfl) s7 pc7
  have h8_28 : s8.getReg .x28 = BitVec.ofNat 64 2 := by rw [r8_28, MachineState.getReg_x0]; rfl
  obtain ⟨s9, c9, pc9, hr9, hcf9, r9⟩ := ex_w3_store_word_off (k := 0) (by omega) .x18 .x28 (by decide)
    (codeSlice_at_eq sl.l4 4 (by decide) rfl) s8 pc8 (hr7.of_mem_eq m8) acc .w3Persist (w3Persist_placed 0 (by decide)) ((r8 .x18 (by decide)).trans ((r7 .x18).trans h6_18))
  obtain ⟨s10, c10, pc10, m10, r10_28, r10⟩ := ex_add (by omega) .x28 .x26 .x26 (by decide)
    (codeSlice_at_eq sl.l4 5 (by decide) rfl) s9 pc9
  have h9_26 : s9.getReg .x26 = BitVec.ofNat 64 cfg.betaLvl1 :=
    (r9 .x26).trans ((r8 .x26 (by decide)).trans ((r7 .x26).trans ((r6 .x26 (by decide)).trans
      ((r5 .x26 (by decide)).trans ((r4 .x26 (by decide)).trans ((r3 .x26).trans r2_26))))))
  have h10_28 : s10.getReg .x28 = BitVec.ofNat 64 (2 * cfg.betaLvl1) := by
    rw [r10_28, h9_26, ← BitVec.ofNat_add, show cfg.betaLvl1 + cfg.betaLvl1 = 2 * cfg.betaLvl1 by omega]
  have h10_25 : s10.getReg .x25 = BitVec.ofNat 64 (stop - base) :=
    (r10 .x25 (by decide)).trans ((r9 .x25).trans ((r8 .x25 (by decide)).trans ((r7 .x25).trans ((r6 .x25 (by decide)).trans
      ((r5 .x25 (by decide)).trans ((r4 .x25 (by decide)).trans ((r3 .x25).trans ((r2 .x25 (by decide)).trans h1_25))))))))
  obtain ⟨s11, bs11, c11, hbs11, pc11, m11, r11⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_W3_LS_B1_OK; omega)
    .x28 .x25 (codeSlice_at_eq sl.l4 6 (by decide) rfl) (codeSlice_at_eq sl.l4 7 (by decide) rfl) s10 pc10
  have h11_21 : s11.getReg .x21 = BitVec.ofNat 64 base :=
    (r11 .x21).trans ((r10 .x21 (by decide)).trans ((r9 .x21).trans ((r8 .x21 (by decide)).trans ((r7 .x21).trans ((r6 .x21 (by decide)).trans
      ((r5 .x21 (by decide)).trans ((r4 .x21 (by decide)).trans ((r3 .x21).trans ((r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21))))))))))
  have h11_22 : s11.getReg .x22 = BitVec.ofNat 64 stop :=
    (r11 .x22).trans ((r10 .x22 (by decide)).trans ((r9 .x22).trans ((r8 .x22 (by decide)).trans ((r7 .x22).trans ((r6 .x22 (by decide)).trans
      ((r5 .x22 (by decide)).trans ((r4 .x22 (by decide)).trans ((r3 .x22).trans ((r2 .x22 (by decide)).trans ((r1 .x22 (by decide)).trans h22))))))))))
  have h11_23 : s11.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) :=
    (r11 .x23).trans ((r10 .x23 (by decide)).trans ((r9 .x23).trans ((r8 .x23 (by decide)).trans ((r7 .x23).trans ((r6 .x23 (by decide)).trans
      ((r5 .x23 (by decide)).trans ((r4 .x23 (by decide)).trans ((r3 .x23).trans ((r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans h23))))))))))
  have h11_24 : s11.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0) :=
    (r11 .x24).trans ((r10 .x24 (by decide)).trans ((r9 .x24).trans ((r8 .x24 (by decide)).trans ((r7 .x24).trans ((r6 .x24 (by decide)).trans
      ((r5 .x24 (by decide)).trans ((r4 .x24 (by decide)).trans ((r3 .x24).trans ((r2 .x24 (by decide)).trans ((r1 .x24 (by decide)).trans h24))))))))))
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap :=
    (r11 .x29).trans ((r10 .x29 (by decide)).trans ((r9 .x29).trans ((r8 .x29 (by decide)).trans ((r7 .x29).trans ((r6 .x29 (by decide)).trans
      ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29)))))))
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 :=
    (r11 .x30).trans ((r10 .x30 (by decide)).trans ((r9 .x30).trans ((r8 .x30 (by decide)).trans ((r7 .x30).trans ((r6 .x30 (by decide)).trans
      ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30)))))))
  -- Join at `IDX_W3_W3_LS_B1_OK` (`7324`) with `x26 = BitVec.ofNat 64 b1`
  have hB1 : ∃ sB bsB, Cps (bkzImage cfg) regions s11 sB bsB bsB ∧ bsB ≤ 5 ∧
      sB.pc = pcAt IDX_W3_W3_LS_B1_OK ∧ sB.mem = s11.mem ∧
      sB.getReg .x21 = BitVec.ofNat 64 base ∧ sB.getReg .x22 = BitVec.ofNat 64 stop ∧
      sB.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) ∧ sB.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0) ∧
      sB.getReg .x26 = BitVec.ofNat 64 b1 ∧ sB.getReg .x29 = BitVec.ofNat 64 heap ∧ sB.getReg .x30 = s0.getReg .x30 := by
    by_cases h2b : 2 * cfg.betaLvl1 < stop - base
    · have hlt2 : (s10.getReg .x28).toNat < (s10.getReg .x25).toNat := by
        rw [h10_28, h10_25, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h2b
      rw [ite_eq_left hlt2] at pc11
      obtain ⟨b, cb, pcb, mb, rb26, rb⟩ := ex_loadConst5 (by omega) .x26 (by decide) cfg.betaLvl2 hb2 sl.l5 s11 pc11
      exact ⟨b, _, cb, by omega, pcb, mb, (rb .x21 (by decide)).trans h11_21, (rb .x22 (by decide)).trans h11_22,
        (rb .x23 (by decide)).trans h11_23, (rb .x24 (by decide)).trans h11_24,
        by rw [rb26]; dsimp [b1]; rw [ite_eq_left h2b], (rb .x29 (by decide)).trans h11_29, (rb .x30 (by decide)).trans h11_30⟩
    · have hge2 : ¬ ((s10.getReg .x28).toNat < (s10.getReg .x25).toNat) := by
        rw [h10_28, h10_25, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h2b
      rw [ite_eq_right hge2] at pc11
      exact ⟨s11, 0, Cps.refl _ _ _, by omega, pc11, rfl, h11_21, h11_22, h11_23, h11_24,
        by rw [(r11 .x26).trans ((r10 .x26 (by decide)).trans h9_26)]; dsimp [b1]; rw [ite_eq_right h2b], h11_29, h11_30⟩
  obtain ⟨sB, bsB, hcB, hbsB, hpcB, hmB, hB21, hB22, hB23, hB24, hB26, hB29, hB30⟩ := hB1
  -- `7324..7349`: spill `x21..x24` into `SLOT_TMP0/TMP1/W3_I/W3_J`, load frame ptr `x18` via `ex_w3_load_frame_ptr`
  obtain ⟨s12, c12, pc12, hr12, hT0, hsl12, r12⟩ := ex_w3_store_slot (slot := SLOT_TMP0) (by omega) .x21 (by unfold SLOT_TMP0; decide)
    (codeSlice_at_eq sl.l6 0 (by decide) rfl) sB hpcB hB29 (hr9.of_mem_eq (hmB.trans (m11.trans m10))) acc
  obtain ⟨s13, c13, pc13, hr13, hT1, hsl13, r13⟩ := ex_w3_store_slot (slot := SLOT_TMP1) (by omega) .x22 (by unfold SLOT_TMP1; decide)
    (codeSlice_at_eq sl.l6 1 (by decide) rfl) s12 pc12 ((r12 .x29).trans hB29) hr12 acc
  obtain ⟨s14, c14, pc14, hr14, hTI, hsl14, r14⟩ := ex_w3_store_slot (slot := SLOT_W3_I) (by omega) .x23 (by unfold SLOT_W3_I; decide)
    (codeSlice_at_eq sl.l6 2 (by decide) rfl) s13 pc13 ((r13 .x29).trans ((r12 .x29).trans hB29)) hr13 acc
  obtain ⟨s15, c15, pc15, hr15, hTJ, hsl15, r15⟩ := ex_w3_store_slot (slot := SLOT_W3_J) (by omega) .x24 (by unfold SLOT_W3_J; decide)
    (codeSlice_at_eq sl.l6 3 (by decide) rfl) s14 pc14 ((r14 .x29).trans ((r13 .x29).trans ((r12 .x29).trans hB29))) hr14 acc
  have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (r15 .x29).trans ((r14 .x29).trans ((r13 .x29).trans ((r12 .x29).trans hB29)))
  obtain ⟨s16, c16, pc16, m16, r16_18, r16⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) (sp := sp + 1) (by omega) (by omega)
    sl.l7 sl.l8 sl.l9 s15 pc15 h15_29 hr15 acc (by simp [updateMap, W3P_SP, h6_28])
  have h16_18 : s16.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := by
    simpa only [fb, W3P_FRAME_BASE, W3P_FRAME_STRIDE, Nat.add_sub_cancel] using r16_18
  have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (r16 .x29 (by decide) (by decide) (by decide)).trans h15_29
  -- `7350..7362`: reload `x21..x24`, store all 8 frame fields, `JAL IDX_W3_FRAME_START`
  obtain ⟨s17, c17, pc17, m17, r17_21, r17⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x21 (by decide) (by unfold SLOT_TMP0; decide)
    (codeSlice_at_eq sl.l10 0 (by decide) rfl) s16 pc16 h16_29 acc.toBkz
  obtain ⟨s18, c18, pc18, m18, r18_22, r18⟩ := ex_load_slot (slot := SLOT_TMP1) (by omega) .x22 (by decide) (by unfold SLOT_TMP1; decide)
    (codeSlice_at_eq sl.l10 1 (by decide) rfl) s17 pc17 ((r17 .x29 (by decide)).trans h16_29) acc.toBkz
  obtain ⟨s19, c19, pc19, m19, r19_23, r19⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x23 (by decide) (by unfold SLOT_W3_I; decide)
    (codeSlice_at_eq sl.l10 2 (by decide) rfl) s18 pc18 ((r18 .x29 (by decide)).trans ((r17 .x29 (by decide)).trans h16_29)) acc.toBkz
  obtain ⟨s20, c20, pc20, m20, r20_24, r20⟩ := ex_load_slot (slot := SLOT_W3_J) (by omega) .x24 (by decide) (by unfold SLOT_W3_J; decide)
    (codeSlice_at_eq sl.l10 3 (by decide) rfl) s19 pc19 ((r19 .x29 (by decide)).trans ((r18 .x29 (by decide)).trans ((r17 .x29 (by decide)).trans h16_29))) acc.toBkz
  have hm15_20 : s20.mem = s15.mem := m20.trans (m19.trans (m18.trans (m17.trans m16)))
  have h20_18 : s20.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap :=
    (r20 .x18 (by decide)).trans ((r19 .x18 (by decide)).trans ((r18 .x18 (by decide)).trans ((r17 .x18 (by decide)).trans h16_18)))
  have h20_21 : s20.getReg .x21 = BitVec.ofNat 64 base :=
    (r20 .x21 (by decide)).trans ((r19 .x21 (by decide)).trans ((r18 .x21 (by decide)).trans
      (r17_21.trans ((getMem_of_mem_eq m16 _).trans ((hsl15 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans
        ((hsl14 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans ((hsl13 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans (hT0.trans hB21))))))))
  have h20_22 : s20.getReg .x22 = BitVec.ofNat 64 stop :=
    (r20 .x22 (by decide)).trans ((r19 .x22 (by decide)).trans (r18_22.trans ((getMem_of_mem_eq (m17.trans m16) _).trans
      ((hsl15 SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by decide)).trans ((hsl14 SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by decide)).trans (hT1.trans ((r12 .x22).trans hB22)))))))
  have h20_23 : s20.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) :=
    (r20 .x23 (by decide)).trans (r19_23.trans ((getMem_of_mem_eq (m18.trans (m17.trans m16)) _).trans
      ((hsl15 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide)).trans (hTI.trans ((r13 .x23).trans ((r12 .x23).trans hB23))))))
  have h20_24 : s20.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0) :=
    r20_24.trans ((getMem_of_mem_eq (m19.trans (m18.trans (m17.trans m16))) _).trans (hTJ.trans ((r14 .x24).trans ((r13 .x24).trans ((r12 .x24).trans hB24)))))
  have h20_26 : s20.getReg .x26 = BitVec.ofNat 64 b1 :=
    (r20 .x26 (by decide)).trans ((r19 .x26 (by decide)).trans ((r18 .x26 (by decide)).trans ((r17 .x26 (by decide)).trans
      ((r16 .x26 (by decide) (by decide) (by decide)).trans ((r15 .x26).trans ((r14 .x26).trans ((r13 .x26).trans ((r12 .x26).trans hB26))))))))
  obtain ⟨s21, c21, pc21, hr21, hcf21, r21⟩ := ex_w3_store_word_off (k := 0) (by omega) .x18 .x23 (by decide)
    (codeSlice_at_eq sl.l10 4 (by decide) rfl) s20 pc20 (hr15.of_mem_eq hm15_20) acc .w3Persist (w3Persist_placed _ (by omega)) h20_18
  obtain ⟨s22, c22, pc22, hr22, hcf22, r22⟩ := ex_w3_store_word_off (k := 1) (by omega) .x18 .x21 (by decide)
    (codeSlice_at_eq sl.l10 5 (by decide) rfl) s21 pc21 hr21 acc .w3Persist (w3Persist_placed _ (by omega)) ((r21 .x18).trans h20_18)
  obtain ⟨s23, c23, pc23, hr23, hcf23, r23⟩ := ex_w3_store_word_off (k := 2) (by omega) .x18 .x22 (by decide)
    (codeSlice_at_eq sl.l10 6 (by decide) rfl) s22 pc22 hr22 acc .w3Persist (w3Persist_placed _ (by omega)) ((r22 .x18).trans ((r21 .x18).trans h20_18))
  obtain ⟨s24, c24, pc24, hr24, hcf24, r24⟩ := ex_w3_store_word_off (k := 3) (by omega) .x18 .x26 (by decide)
    (codeSlice_at_eq sl.l10 7 (by decide) rfl) s23 pc23 hr23 acc .w3Persist (w3Persist_placed _ (by omega)) ((r23 .x18).trans ((r22 .x18).trans ((r21 .x18).trans h20_18)))
  obtain ⟨s25, c25, pc25, hr25, hcf25, r25⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x0 (by decide)
    (codeSlice_at_eq sl.l10 8 (by decide) rfl) s24 pc24 hr24 acc .w3Persist (w3Persist_placed _ (by omega)) ((r24 .x18).trans ((r23 .x18).trans ((r22 .x18).trans ((r21 .x18).trans h20_18))))
  obtain ⟨s26, c26, pc26, hr26, hcf26, r26⟩ := ex_w3_store_word_off (k := 5) (by omega) .x18 .x0 (by decide)
    (codeSlice_at_eq sl.l10 9 (by decide) rfl) s25 pc25 hr25 acc .w3Persist (w3Persist_placed _ (by omega)) ((r25 .x18).trans ((r24 .x18).trans ((r23 .x18).trans ((r22 .x18).trans ((r21 .x18).trans h20_18)))))
  obtain ⟨s27, c27, pc27, hr27, hcf27, r27⟩ := ex_w3_store_word_off (k := 6) (by omega) .x18 .x0 (by decide)
    (codeSlice_at_eq sl.l10 10 (by decide) rfl) s26 pc26 hr26 acc .w3Persist (w3Persist_placed _ (by omega)) ((r26 .x18).trans ((r25 .x18).trans ((r24 .x18).trans ((r23 .x18).trans ((r22 .x18).trans ((r21 .x18).trans h20_18))))))
  obtain ⟨s28, c28, pc28, hr28, hcf28, r28⟩ := ex_w3_store_word_off (k := 7) (by omega) .x18 .x24 (by decide)
    (codeSlice_at_eq sl.l10 11 (by decide) rfl) s27 pc27 hr27 acc .w3Persist (w3Persist_placed _ (by omega)) ((r27 .x18).trans ((r26 .x18).trans ((r25 .x18).trans ((r24 .x18).trans ((r23 .x18).trans ((r22 .x18).trans ((r21 .x18).trans h20_18)))))))
  obtain ⟨s29, c29, pc29, m29, r29⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_FRAME_START; omega)
    (codeSlice_at_eq sl.l10 12 (by decide) rfl) s28 pc28
  have h21_v : s21.getReg .x21 = BitVec.ofNat 64 base := (r21 .x21).trans h20_21
  have h22_v : s22.getReg .x22 = BitVec.ofNat 64 stop := (r22 .x22).trans ((r21 .x22).trans h20_22)
  have h23_v : s23.getReg .x26 = BitVec.ofNat 64 b1 := (r23 .x26).trans ((r22 .x26).trans ((r21 .x26).trans h20_26))
  have h27_v : s27.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0) :=
    (r27 .x24).trans ((r26 .x24).trans ((r25 .x24).trans ((r24 .x24).trans ((r23 .x24).trans ((r22 .x24).trans ((r21 .x24).trans h20_24))))))
  have hcps_1 := (((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans hcB)
  have hcps_2 := ((((((((((((((((c12.trans c13).trans c14).trans c15).trans c16).trans c17).trans c18).trans c19).trans c20).trans c21).trans c22).trans c23).trans c24).trans c25).trans c26).trans c27).trans c28).trans c29
  refine ⟨s29, _, _, hcps_1.trans hcps_2, by omega, pc29, hr28.of_mem_eq m29, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : ∀ d < 8, (W3Word.mk .w3Persist W3P_ACTIVE) ≠ ⟨.w3Persist, fb + d⟩ := fun d _ h => by
      injection h with _ hi; dsimp [W3P_ACTIVE, fb, W3P_FRAME_BASE] at hi; omega
    simp only [updateMap, hne 7 (by decide), hne 6 (by decide), hne 5 (by decide), hne 4 (by decide),
      hne 3 (by decide), hne 2 (by decide), hne 1 (by decide), hne 0 (by decide), ↓reduceIte]
    rw [ite_eq_left (by unfold W3P_ACTIVE; rfl), h8_28]
  · have hne : ∀ d < 8, (W3Word.mk .w3Persist W3P_SP) ≠ ⟨.w3Persist, fb + d⟩ := fun d _ h => by
      injection h with _ hi; dsimp [W3P_SP, fb, W3P_FRAME_BASE] at hi; omega
    simp only [updateMap, hne 7 (by decide), hne 6 (by decide), hne 5 (by decide), hne 4 (by decide),
      hne 3 (by decide), hne 2 (by decide), hne 1 (by decide), hne 0 (by decide), ↓reduceIte]
    rw [ite_eq_right (by unfold W3P_SP; decide), ite_eq_left (by unfold W3P_SP; rfl), h6_28]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [updateMap, fb, fr, h20_23, h21_v, h22_v, h23_v, h27_v, MachineState.getReg_x0]
      repeat (first | rfl | rw [ite_eq_left rfl] | rw [ite_eq_right (by intro h; injection h; omega)])
  · intro w h0 h4 hfr
    have hnf : ∀ d < 8, w ≠ ⟨.w3Persist, fb + d⟩ := fun d hd h => by
      subst h; exact hfr rfl ⟨by dsimp [fb]; omega, by dsimp [fb]; omega⟩
    simp only [updateMap, hnf 7 (by decide), hnf 6 (by decide), hnf 5 (by decide), hnf 4 (by decide),
      hnf 3 (by decide), hnf 2 (by decide), hnf 1 (by decide), hnf 0 (by decide), ↓reduceIte]
    rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 0⟩ from h0), ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 4⟩ from h4)]
  · intro slot hsl
    have hs64 : slot < 64 := by omega
    exact (getMem_of_mem_eq m29 _).trans ((hcf28 slot hs64).trans ((hcf27 slot hs64).trans ((hcf26 slot hs64).trans
      ((hcf25 slot hs64).trans ((hcf24 slot hs64).trans ((hcf23 slot hs64).trans ((hcf22 slot hs64).trans
        ((hcf21 slot hs64).trans ((getMem_of_mem_eq hm15_20 _).trans ((hsl15 slot hs64 (by unfold SLOT_W3_J; omega)).trans
          ((hsl14 slot hs64 (by unfold SLOT_W3_I; omega)).trans ((hsl13 slot hs64 (by unfold SLOT_TMP1; omega)).trans
            ((hsl12 slot hs64 (by unfold SLOT_TMP0; omega)).trans ((getMem_of_mem_eq (hmB.trans (m11.trans m10)) _).trans
              ((hcf9 slot hs64).trans ((getMem_of_mem_eq m8 _).trans ((hcf7 slot hs64).trans (getMem_of_mem_eq (m6.trans (m5.trans (m4.trans hm03))) _))))))))))))))))))
  · exact (r29 .x29).trans ((r28 .x29).trans ((r27 .x29).trans ((r26 .x29).trans ((r25 .x29).trans ((r24 .x29).trans ((r23 .x29).trans
      ((r22 .x29).trans ((r21 .x29).trans ((r20 .x29 (by decide)).trans ((r19 .x29 (by decide)).trans ((r18 .x29 (by decide)).trans ((r17 .x29 (by decide)).trans h16_29))))))))))))
  · exact (r29 .x30).trans ((r28 .x30).trans ((r27 .x30).trans ((r26 .x30).trans ((r25 .x30).trans ((r24 .x30).trans ((r23 .x30).trans
      ((r22 .x30).trans ((r21 .x30).trans ((r20 .x30 (by decide)).trans ((r19 .x30 (by decide)).trans ((r18 .x30 (by decide)).trans
        ((r17 .x30 (by decide)).trans ((r16 .x30 (by decide) (by decide) (by decide)).trans ((r15 .x30).trans ((r14 .x30).trans ((r13 .x30).trans ((r12 .x30).trans hB30)))))))))))))))))

private structure Blk43Slices (cfg : BkzConfig) : Prop where
  f0  : CodeSlice (bkzImage cfg) 7389 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 4)
  f1  : CodeSlice (bkzImage cfg) 7397 [.LD .x21 .x18 0, .ADDI .x21 .x21 (-1), .ADD .x22 .x21 .x21, .ADD .x21 .x21 .x22, .SD .x29 .x21 480]
  f2  : CodeSlice (bkzImage cfg) 7402 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  f3  : CodeSlice (bkzImage cfg) 7410 [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10]
  f4  : CodeSlice (bkzImage cfg) 7414 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  f5  : CodeSlice (bkzImage cfg) 7424 [.LD .x21 .x18 8, .LD .x22 .x18 16, .LD .x23 .x18 24, .LD .x24 .x18 0, .SD .x18 .x0 32, .SD .x29 .x21 464, .SD .x29 .x22 472, .BNE .x24 .x0 8, .JAL .x0 (jalOff 7432 IDX_W3_FS_CUT_SLIDE), .SUB .x25 .x22 .x23, .JAL .x0 (jalOff 7434 IDX_W3_FS_CUT_DONE), .ADD .x25 .x21 .x23, .SD .x29 .x25 496, .LD .x21 .x29 464]
  f6  : CodeSlice (bkzImage cfg) 7438 (loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride)
  f7  : CodeSlice (bkzImage cfg) 7453 [.LD .x22 .x29 480]
  f8  : CodeSlice (bkzImage cfg) 7454 (loadCellPtrReg .x20 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg))
  f9  : CodeSlice (bkzImage cfg) 7469 [.JAL .x1 (jalOff 7469 LEAF_COPY), .LD .x21 .x29 496]
  f10 : CodeSlice (bkzImage cfg) 7471 (loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride)
  f11 : CodeSlice (bkzImage cfg) 7486 [.LD .x22 .x29 480, .ADDI .x22 .x22 1]
  f12 : CodeSlice (bkzImage cfg) 7488 (loadCellPtrReg .x20 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg))
  f13 : CodeSlice (bkzImage cfg) 7503 [.JAL .x1 (jalOff 7503 LEAF_COPY), .LD .x21 .x29 472]
  f14 : CodeSlice (bkzImage cfg) 7505 (loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride)
  f15 : CodeSlice (bkzImage cfg) 7520 [.LD .x22 .x29 480, .ADDI .x22 .x22 2]
  f16 : CodeSlice (bkzImage cfg) 7522 (loadCellPtrReg .x20 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg))
  f17 : CodeSlice (bkzImage cfg) 7537 [.JAL .x1 (jalOff 7537 LEAF_COPY)]
  f18 : CodeSlice (bkzImage cfg) 7538 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  f19 : CodeSlice (bkzImage cfg) 7546 [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10]
  f20 : CodeSlice (bkzImage cfg) 7550 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  f21 : CodeSlice (bkzImage cfg) 7560 [.LD .x24 .x18 0, .LD .x21 .x29 464, .LD .x22 .x29 496, .LD .x25 .x29 472, .BNE .x24 .x0 8, .JAL .x0 (jalOff 7565 IDX_W3_FS_P0), .ADDI .x21 .x22 0, .ADDI .x22 .x25 0, .ADDI .x23 .x0 1, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7570 IDX_W3_LAUNCH_SUB), .ADDI .x23 .x0 0, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7573 IDX_W3_LAUNCH_SUB)]

private theorem blk43Slices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : Blk43Slices cfg := by
  have hb := (w3BlockSlices cfg hw3).b43
  unfold blk43_w3FrameStart at hb
  have ⟨f0, hb⟩  := hb.seq_cons_eq (next := 7397) (by unfold IDX_W3_FRAME_START; rfl)
  have ⟨f1, hb⟩  := hb.seq_cons_eq (next := 7402) (by simp)
  have ⟨f2, hb⟩  := hb.seq_cons_eq (next := 7410) (by simp [loadWordAddrConst, loadConst7])
  have ⟨f3, hb⟩  := hb.seq_cons_eq (next := 7414) (by simp)
  have ⟨f4, hb⟩  := hb.seq_cons_eq (next := 7424) (by simp [loadWordAddrReg, loadConst7])
  have ⟨f5, hb⟩  := hb.seq_cons_eq (next := 7438) (by simp)
  have ⟨f6, hb⟩  := hb.seq_cons_eq (next := 7453) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨f7, hb⟩  := hb.seq_cons_eq (next := 7454) (by simp)
  have ⟨f8, hb⟩  := hb.seq_cons_eq (next := 7469) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨f9, hb⟩  := hb.seq_cons_eq (next := 7471) (by simp)
  have ⟨f10, hb⟩ := hb.seq_cons_eq (next := 7486) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨f11, hb⟩ := hb.seq_cons_eq (next := 7488) (by simp)
  have ⟨f12, hb⟩ := hb.seq_cons_eq (next := 7503) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨f13, hb⟩ := hb.seq_cons_eq (next := 7505) (by simp)
  have ⟨f14, hb⟩ := hb.seq_cons_eq (next := 7520) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨f15, hb⟩ := hb.seq_cons_eq (next := 7522) (by simp)
  have ⟨f16, hb⟩ := hb.seq_cons_eq (next := 7537) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨f17, hb⟩ := hb.seq_cons_eq (next := 7538) (by simp)
  have ⟨f18, hb⟩ := hb.seq_cons_eq (next := 7546) (by simp [loadWordAddrConst, loadConst7])
  have ⟨f19, hb⟩ := hb.seq_cons_eq (next := 7550) (by simp)
  have ⟨f20, hb⟩ := hb.seq_cons_eq (next := 7560) (by simp [loadWordAddrReg, loadConst7])
  have ⟨f21, _⟩  := hb.seq_cons_eq (next := 7574) (by simp)
  exact ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21⟩

private theorem w3SavedDet_base_lt {cfg : BkzConfig} (hcfg : cfg.valid) :
    W3CellKind.w3SavedDet.base cfg + 16 < 2 ^ 44 := by
  have hb := W3Cell.bounds cfg ⟨.w3SavedDet, 0⟩ (by change 0 < 6; omega)
  have hlt := w3TotalScratchBytes_lt_44 hcfg
  have hst := W3CellKind.w3SavedDet.stride_eq cfg
  have hcap := W3CellKind.w3SavedDet.capacity_pos cfg
  unfold W3Cell.finish W3Cell.offset at hb
  dsimp only at hb
  omega

private theorem w3SavedDet_stride_lt {cfg : BkzConfig} (hcfg : cfg.valid) :
    W3CellKind.w3SavedDet.stride cfg < 2 ^ 33 :=
  W3Region.stride_lt_33 hcfg .w3SavedDet

private theorem detLimbBound_le_savedCap {cfg : BkzConfig} (hcfg : cfg.valid) :
    detLimbBound cfg ≤ W3CellKind.w3SavedDet.capacity cfg := by
  change detLimbBound cfg ≤ cfg.capC
  have h1 := detLimbBound_le_35137 hcfg.2.1
  unfold detLimbBound BkzConfig.capC BkzConfig.detLimbs at *
  omega

/-- `blk43_w3FrameStart` (`7389..7573`): resets `phase := 0`, snapshots `det[base], det[cut], det[stop]`
into `w3SavedDet[3*(sp-1) + {0, 1, 2}]`, and launches Phase-0 (`repeat = 1`) at `IDX_W3_LAUNCH_SUB`! -/
theorem blk43_w3FrameStart_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap L sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hmode : fr.mode = 0 ∨ fr.mode = 1) (hb1 : fr.b1 < fr.stop - fr.base) (hstop : fr.stop ≤ 1024)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (hDetBase : (cells (.base ⟨.determinant, fr.base⟩)).natAbs < 2 ^ (32 * L))
    (hDetCut : (cells (.base ⟨.determinant, if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1⟩)).natAbs < 2 ^ (32 * L))
    (hDetStop : (cells (.base ⟨.determinant, fr.stop⟩)).natAbs < 2 ^ (32 * L))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_FRAME_START)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let cut := if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1
    let sd0 := 3 * (sp - 1)
    ∃ t bs bc w3Live' w3Cells' w3Words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ 18 * L + 220 ∧ bc ≤ 18 * L + 220 ∧
      t.pc = pcAt IDX_W3_LAUNCH_SUB ∧
      W3Realizes cfg t heap live w3Live' cells w3Cells' words w3Words' ∧
      (∀ c, w3Live c → w3Live' c) ∧
      w3Live' ⟨.w3SavedDet, sd0 + 0⟩ ∧ w3Live' ⟨.w3SavedDet, sd0 + 1⟩ ∧ w3Live' ⟨.w3SavedDet, sd0 + 2⟩ ∧
      w3Cells' ⟨.w3SavedDet, sd0 + 0⟩ = cells (.base ⟨.determinant, fr.base⟩) ∧
      w3Cells' ⟨.w3SavedDet, sd0 + 1⟩ = cells (.base ⟨.determinant, cut⟩) ∧
      w3Cells' ⟨.w3SavedDet, sd0 + 2⟩ = cells (.base ⟨.determinant, fr.stop⟩) ∧
      (∀ c : W3Cell, c ≠ ⟨.w3SavedDet, sd0 + 0⟩ → c ≠ ⟨.w3SavedDet, sd0 + 1⟩ → c ≠ ⟨.w3SavedDet, sd0 + 2⟩ → w3Cells' c = w3Cells c) ∧
      HasW3Frame w3Words' (sp - 1) { fr with phase := 0 } ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 4⟩ → w3Words' w = w3Words w) ∧
      t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 1 then cut else fr.base) ∧
      t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 1 then fr.stop else cut) ∧
      t.getReg .x23 = BitVec.ofNat 64 fr.mode ∧
      t.getReg .x24 = BitVec.ofNat 64 1 ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  intro cut sd0
  let sl := blk43Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hsd0_lt : sd0 + 2 < 9 := by dsimp [sd0]; omega
  have hL_sc : L ≤ W3CellKind.w3SavedDet.capacity cfg := hLLe.trans (detLimbBound_le_savedCap hcfg)
  have hSD0P : (W3Cell.mk .w3SavedDet (sd0 + 0)).placed cfg := by change sd0 + 0 < 6; omega
  have hSD1P : (W3Cell.mk .w3SavedDet (sd0 + 1)).placed cfg := by change sd0 + 1 < 6; omega
  have hSD2P : (W3Cell.mk .w3SavedDet (sd0 + 2)).placed cfg := by change sd0 + 2 < 6; omega
  -- `7389..7401`: `SLOT_W3_TMP2 (60) := 3 * (sp - 1)`
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 4 (w3Persist_lt hcfg 4 (by decide)) sl.f0 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word (by omega) .x21 .x18 (by decide)
    (codeSlice_at_eq sl.f1 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc ⟨.w3Persist, 4⟩ (w3Persist_placed 4 (by decide)) r1_18
  obtain ⟨s3, c3, pc3, m3, r3_21, r3⟩ := ex_addi (by omega) .x21 .x21 (by decide) (-1) (codeSlice_at_eq sl.f1 1 (by decide) rfl) s2 pc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (sp - 1) := by
    rw [r3_21, r2_21, show w3Words ⟨.w3Persist, 4⟩ = BitVec.ofNat 64 sp from hWSp]; exact bv_sub_one hsp1 (by omega)
  obtain ⟨s4, c4, pc4, m4, r4_22, r4⟩ := ex_add (by omega) .x22 .x21 .x21 (by decide) (codeSlice_at_eq sl.f1 2 (by decide) rfl) s3 pc3
  obtain ⟨s5, c5, pc5, m5, r5_21, r5⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide) (codeSlice_at_eq sl.f1 3 (by decide) rfl) s4 pc4
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 sd0 := by
    rw [r5_21, r4 .x21 (by decide), r4_22, h3_21, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp [sd0]; omega)
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap :=
    (r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))))
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 :=
    (r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))))
  obtain ⟨s6, c6, pc6, hr6, hT2_6, hsl6, r6⟩ := ex_w3_store_slot (slot := SLOT_W3_TMP2) (by omega) .x21 (by unfold SLOT_W3_TMP2; decide)
    (codeSlice_at_eq sl.f1 4 (by decide) rfl) s5 pc5 h5_29 (hreal0.of_mem_eq (m5.trans (m4.trans (m3.trans (m2.trans m1))))) acc
  -- `7402..7437`: load frame ptr `x18`, reset `phase := 0`, compute `cut`, save `base/stop/cut` to slots
  obtain ⟨s7, c7, pc7, m7, r7_18, r7⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
    sl.f2 sl.f3 sl.f4 s6 pc6 ((r6 .x29).trans h5_29) hr6 acc hWSp
  have h7_18 : s7.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := r7_18
  obtain ⟨s8, c8, pc8, m8, r8_21, r8⟩ := ex_w3_load_word_off (k := 1) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.f5 0 (by decide) rfl) s7 pc7 (hr6.of_mem_eq m7) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) h7_18
  obtain ⟨s9, c9, pc9, m9, r9_22, r9⟩ := ex_w3_load_word_off (k := 2) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.f5 1 (by decide) rfl) s8 pc8 (hr6.of_mem_eq (m8.trans m7)) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) ((r8 .x18 (by decide)).trans h7_18)
  obtain ⟨s10, c10, pc10, m10, r10_23, r10⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.f5 2 (by decide) rfl) s9 pc9 (hr6.of_mem_eq (m9.trans (m8.trans m7))) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) ((r9 .x18 (by decide)).trans ((r8 .x18 (by decide)).trans h7_18))
  obtain ⟨s11, c11, pc11, m11, r11_24, r11⟩ := ex_w3_load_word_off (k := 0) (by omega) .x24 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.f5 3 (by decide) rfl) s10 pc10 (hr6.of_mem_eq (m10.trans (m9.trans (m8.trans m7)))) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) ((r10 .x18 (by decide)).trans ((r9 .x18 (by decide)).trans ((r8 .x18 (by decide)).trans h7_18)))
  have h11_18 : s11.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap :=
    (r11 .x18 (by decide)).trans ((r10 .x18 (by decide)).trans ((r9 .x18 (by decide)).trans ((r8 .x18 (by decide)).trans h7_18)))
  obtain ⟨s12, c12, pc12, hr12, hcf12, r12⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x0 (by decide)
    (codeSlice_at_eq sl.f5 4 (by decide) rfl) s11 pc11 (hr6.of_mem_eq (m11.trans (m10.trans (m9.trans (m8.trans m7)))))
    acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) h11_18
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap :=
    (r12 .x29).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans
      ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide) (by decide) (by decide)).trans ((r6 .x29).trans h5_29))))))
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 :=
    (r12 .x30).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans
      ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide) (by decide) (by decide)).trans ((r6 .x30).trans h5_30))))))
  have h12_21 : s12.getReg .x21 = BitVec.ofNat 64 fr.base :=
    (r12 .x21).trans ((r11 .x21 (by decide)).trans ((r10 .x21 (by decide)).trans ((r9 .x21 (by decide)).trans (r8_21.trans hFr.2.1))))
  have h12_22 : s12.getReg .x22 = BitVec.ofNat 64 fr.stop :=
    (r12 .x22).trans ((r11 .x22 (by decide)).trans ((r10 .x22 (by decide)).trans (r9_22.trans hFr.2.2.1)))
  have h12_23 : s12.getReg .x23 = BitVec.ofNat 64 fr.b1 :=
    (r12 .x23).trans ((r11 .x23 (by decide)).trans (r10_23.trans hFr.2.2.2.1))
  have h12_24 : s12.getReg .x24 = BitVec.ofNat 64 fr.mode := (r12 .x24).trans (r11_24.trans hFr.1)
  obtain ⟨s13, c13, pc13, hr13, hT0_13, hsl13, r13⟩ := ex_w3_store_slot (slot := SLOT_TMP0) (by omega) .x21 (by unfold SLOT_TMP0; decide)
    (codeSlice_at_eq sl.f5 5 (by decide) rfl) s12 pc12 h12_29 hr12 acc
  obtain ⟨s14, c14, pc14, hr14, hT1_14, hsl14, r14⟩ := ex_w3_store_slot (slot := SLOT_TMP1) (by omega) .x22 (by unfold SLOT_TMP1; decide)
    (codeSlice_at_eq sl.f5 6 (by decide) rfl) s13 pc13 ((r13 .x29).trans h12_29) hr13 acc
  obtain ⟨s15, bs15, c15, hbs15, pc15, m15, r15⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_FS_CUT_SLIDE; omega)
    .x24 .x0 (codeSlice_at_eq sl.f5 7 (by decide) rfl) (codeSlice_at_eq sl.f5 8 (by decide) rfl) s14 pc14
  have h14_24 : s14.getReg .x24 = BitVec.ofNat 64 fr.mode := (r14 .x24).trans ((r13 .x24).trans h12_24)
  have h15_21 : s15.getReg .x21 = BitVec.ofNat 64 fr.base := (r15 .x21).trans ((r14 .x21).trans ((r13 .x21).trans h12_21))
  have h15_22 : s15.getReg .x22 = BitVec.ofNat 64 fr.stop := (r15 .x22).trans ((r14 .x22).trans ((r13 .x22).trans h12_22))
  have h15_23 : s15.getReg .x23 = BitVec.ofNat 64 fr.b1 := (r15 .x23).trans ((r14 .x23).trans ((r13 .x23).trans h12_23))
  have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (r15 .x29).trans ((r14 .x29).trans ((r13 .x29).trans h12_29))
  have h15_30 : s15.getReg .x30 = s0.getReg .x30 := (r15 .x30).trans ((r14 .x30).trans ((r13 .x30).trans h12_30))
  -- Compute `x25 = cut` at `IDX_W3_FS_CUT_DONE` (`7436`)
  have hCut : ∃ sC bsC, Cps (bkzImage cfg) regions s15 sC bsC bsC ∧ bsC ≤ 2 ∧
      sC.pc = pcAt IDX_W3_FS_CUT_DONE ∧ sC.mem = s14.mem ∧
      sC.getReg .x25 = BitVec.ofNat 64 cut ∧ sC.getReg .x29 = BitVec.ofNat 64 heap ∧ sC.getReg .x30 = s0.getReg .x30 := by
    rcases hmode with hm0 | hm1
    · have heq : ¬ (s14.getReg .x24 ≠ s14.getReg .x0) := by rw [h14_24, hm0, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq] at pc15
      obtain ⟨b1, cb1, pcb1, mb1, rb1_25, rb1⟩ := ex_add (by omega) .x25 .x21 .x23 (by decide)
        (codeSlice_at_eq sl.f5 11 (by decide) rfl) s15 pc15
      exact ⟨b1, _, cb1, by omega, pcb1, mb1.trans m15,
        by rw [rb1_25, h15_21, h15_23, ← BitVec.ofNat_add]; dsimp [cut]; rw [hm0]; rfl,
        (rb1 .x29 (by decide)).trans h15_29, (rb1 .x30 (by decide)).trans h15_30⟩
    · have hne : s14.getReg .x24 ≠ s14.getReg .x0 := by rw [h14_24, hm1, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne] at pc15
      obtain ⟨b1, cb1, pcb1, mb1, rb1_25, rb1⟩ := ex_sub (by omega) .x25 .x22 .x23 (by decide)
        (codeSlice_at_eq sl.f5 9 (by decide) rfl) s15 pc15
      obtain ⟨b2, cb2, pcb2, mb2, rb2⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_FS_CUT_DONE; omega)
        (codeSlice_at_eq sl.f5 10 (by decide) rfl) b1 pcb1
      have hsub_cut : b1.getReg .x25 = BitVec.ofNat 64 cut := by
        rw [rb1_25, h15_22, h15_23]; dsimp [cut]; rw [hm1]; simp only [↓reduceIte]
        exact bv_sub_ofNat (by omega) (by omega)
      exact ⟨b2, _, cb1.trans cb2, by omega, pcb2, mb2.trans (mb1.trans m15), (rb2 .x25).trans hsub_cut,
        (rb2 .x29).trans ((rb1 .x29 (by decide)).trans h15_29), (rb2 .x30).trans ((rb1 .x30 (by decide)).trans h15_30)⟩
  obtain ⟨sC, bsC, hcC, hbsC, hpcC, hmC, hC25, hC29, hC30⟩ := hCut
  obtain ⟨s16, c16, pc16, hr16, hI_16, hsl16, r16⟩ := ex_w3_store_slot (slot := SLOT_W3_I) (by omega) .x25 (by unfold SLOT_W3_I; decide)
    (codeSlice_at_eq sl.f5 12 (by decide) rfl) sC hpcC hC29 (hr14.of_mem_eq hmC) acc
  have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (r16 .x29).trans hC29
  have h16_30 : s16.getReg .x30 = s0.getReg .x30 := (r16 .x30).trans hC30
  have hT2_16 : s16.getMem (slotAddress heap SLOT_W3_TMP2) = BitVec.ofNat 64 sd0 :=
    (hsl16 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide) (by decide)).trans ((getMem_of_mem_eq hmC _).trans
      ((hsl14 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide) (by decide)).trans ((hsl13 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide) (by decide)).trans
        ((hcf12 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide)).trans ((getMem_of_mem_eq (m11.trans (m10.trans (m9.trans (m8.trans m7)))) _).trans (hT2_6.trans h5_21))))))
  have hT0_16 : s16.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 fr.base :=
    (hsl16 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans ((getMem_of_mem_eq hmC _).trans
      ((hsl14 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans (hT0_13.trans h12_21)))
  have hT1_16 : s16.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 fr.stop :=
    (hsl16 SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by decide)).trans ((getMem_of_mem_eq hmC _).trans (hT1_14.trans ((r13 .x22).trans h12_22)))
  have hTI_16 : s16.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 cut := hI_16.trans hC25
  -- Copy 1 (`7437..7469`): `det[fr.base] → w3SavedDet[sd0]`
  obtain ⟨s17, c17, pc17, m17, r17_21, r17⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x21 (by decide) (by unfold SLOT_TMP0; decide)
    (codeSlice_at_eq sl.f5 13 (by decide) rfl) s16 pc16 h16_29 acc.toBkz
  obtain ⟨s18, c18, pc18, m18, r18_18, r18⟩ := ex_loadCellPtrReg (by omega) .x18 .x21
    (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
    sl.f6 s17 pc17 ((r17 .x29 (by decide)).trans h16_29) (r17_21.trans hT0_16)
  obtain ⟨s19, c19, pc19, m19, r19_22, r19⟩ := ex_load_slot (slot := SLOT_W3_TMP2) (by omega) .x22 (by decide) (by unfold SLOT_W3_TMP2; decide)
    (codeSlice_at_eq sl.f7 0 (by decide) rfl) s18 pc18 ((r18 .x29 (by decide) (by decide)).trans ((r17 .x29 (by decide)).trans h16_29)) acc.toBkz
  obtain ⟨s20, c20, pc20, m20, r20_20, r20⟩ := ex_loadCellPtrReg (by omega) .x20 .x22
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg) (w3SavedDet_base_lt hcfg) (w3SavedDet_stride_lt hcfg)
    sl.f8 s19 pc19 ((r19 .x29 (by decide)).trans ((r18 .x29 (by decide) (by decide)).trans ((r17 .x29 (by decide)).trans h16_29)))
    (r19_22.trans ((getMem_of_mem_eq (m18.trans m17) _).trans hT2_16))
  have hm16_20 : s20.mem = s16.mem := m20.trans (m19.trans (m18.trans m17))
  have hreal20 := hr16.of_mem_eq hm16_20
  have hlen_d0 : Digit32Cell.usedLength s20 ((Cell.mk .determinant fr.base).pointer heap) ≤ L :=
    hreal20.usedLength_le_base ⟨.determinant, fr.base⟩ (det_placed_of_le (by omega)) hLpos hDetBase
  obtain ⟨s21, hres21, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.f9 0 (by decide) rfl)
    s20 pc20 hreal20 acc (.bkz (.base ⟨.determinant, fr.base⟩)) (.w3 ⟨.w3SavedDet, sd0 + 0⟩)
    (det_placed_of_le (by omega)) trivial hSD0P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    ((r20 .x18 (by decide) (by decide)).trans ((r19 .x18 (by decide)).trans r18_18))
    (by rw [r20_20]; simp [W3AnyCell.pointer, W3Cell.pointer, W3Cell.offset]) _ rfl (hlen_d0.trans hL_sc)
  have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres21.registers .x29 (Or.inl rfl)).trans ((r20 .x29 (by decide) (by decide)).trans ((r19 .x29 (by decide)).trans ((r18 .x29 (by decide) (by decide)).trans ((r17 .x29 (by decide)).trans h16_29))))
  have h21_30 : s21.getReg .x30 = s0.getReg .x30 :=
    (hres21.registers .x30 (Or.inr rfl)).trans ((r20 .x30 (by decide) (by decide)).trans ((r19 .x30 (by decide)).trans ((r18 .x30 (by decide) (by decide)).trans ((r17 .x30 (by decide)).trans h16_30))))
  -- Copy 2 (`7470..7503`): `det[cut] → w3SavedDet[sd0 + 1]`
  obtain ⟨s22, c22, pc22, m22, r22_21, r22⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x21 (by decide) (by unfold SLOT_W3_I; decide)
    (codeSlice_at_eq sl.f9 1 (by decide) rfl) s21 hres21.pc h21_29 acc.toBkz
  obtain ⟨s23, c23, pc23, m23, r23_18, r23⟩ := ex_loadCellPtrReg (by omega) .x18 .x21
    (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
    sl.f10 s22 pc22 ((r22 .x29 (by decide)).trans h21_29)
    (r22_21.trans ((hres21.controls SLOT_W3_I (by unfold SLOT_W3_I; decide)).trans ((getMem_of_mem_eq hm16_20 _).trans hTI_16)))
  obtain ⟨s24, c24, pc24, m24, r24_22, r24⟩ := ex_load_slot (slot := SLOT_W3_TMP2) (by omega) .x22 (by decide) (by unfold SLOT_W3_TMP2; decide)
    (codeSlice_at_eq sl.f11 0 (by decide) rfl) s23 pc23 ((r23 .x29 (by decide) (by decide)).trans ((r22 .x29 (by decide)).trans h21_29)) acc.toBkz
  obtain ⟨s25, c25, pc25, m25, r25_22, r25⟩ := ex_addi (by omega) .x22 .x22 (by decide) 1 (codeSlice_at_eq sl.f11 1 (by decide) rfl) s24 pc24
  have h25_22 : s25.getReg .x22 = BitVec.ofNat 64 (sd0 + 1) := by
    rw [r25_22, r24_22, getMem_of_mem_eq (m23.trans m22) _, hres21.controls SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide),
        getMem_of_mem_eq hm16_20 _, hT2_16, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  obtain ⟨s26, c26, pc26, m26, r26_20, r26⟩ := ex_loadCellPtrReg (by omega) .x20 .x22
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg) (w3SavedDet_base_lt hcfg) (w3SavedDet_stride_lt hcfg)
    sl.f12 s25 pc25 ((r25 .x29 (by decide)).trans ((r24 .x29 (by decide)).trans ((r23 .x29 (by decide) (by decide)).trans ((r22 .x29 (by decide)).trans h21_29)))) h25_22
  have hm21_26 : s26.mem = s21.mem := m26.trans (m25.trans (m24.trans (m23.trans m22)))
  have hreal26 := hres21.realizes.of_mem_eq hm21_26
  have hcut_le : cut ≤ 1024 := by dsimp [cut]; split_ifs <;> omega
  have hlen_d1 : Digit32Cell.usedLength s26 ((Cell.mk .determinant cut).pointer heap) ≤ L := by
    apply hreal26.usedLength_le_base ⟨.determinant, cut⟩ (det_placed_of_le hcut_le) hLpos
    simp only [updateBkzCells]; exact hDetCut
  obtain ⟨s27, hres27, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.f13 0 (by decide) rfl)
    s26 pc26 hreal26 acc (.bkz (.base ⟨.determinant, cut⟩)) (.w3 ⟨.w3SavedDet, sd0 + 1⟩)
    (det_placed_of_le hcut_le) trivial hSD1P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    ((r26 .x18 (by decide) (by decide)).trans ((r25 .x18 (by decide)).trans ((r24 .x18 (by decide)).trans r23_18)))
    r26_20 _ rfl (hlen_d1.trans hL_sc)
  have h27_29 : s27.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres27.registers .x29 (Or.inl rfl)).trans ((r26 .x29 (by decide) (by decide)).trans ((r25 .x29 (by decide)).trans ((r24 .x29 (by decide)).trans ((r23 .x29 (by decide) (by decide)).trans ((r22 .x29 (by decide)).trans h21_29)))))
  have h27_30 : s27.getReg .x30 = s0.getReg .x30 :=
    (hres27.registers .x30 (Or.inr rfl)).trans ((r26 .x30 (by decide) (by decide)).trans ((r25 .x30 (by decide)).trans ((r24 .x30 (by decide)).trans ((r23 .x30 (by decide) (by decide)).trans ((r22 .x30 (by decide)).trans h21_30)))))
  -- Copy 3 (`7504..7537`): `det[fr.stop] → w3SavedDet[sd0 + 2]`
  obtain ⟨s28, c28, pc28, m28, r28_21, r28⟩ := ex_load_slot (slot := SLOT_TMP1) (by omega) .x21 (by decide) (by unfold SLOT_TMP1; decide)
    (codeSlice_at_eq sl.f13 1 (by decide) rfl) s27 hres27.pc h27_29 acc.toBkz
  obtain ⟨s29, c29, pc29, m29, r29_18, r29⟩ := ex_loadCellPtrReg (by omega) .x18 .x21
    (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
    sl.f14 s28 pc28 ((r28 .x29 (by decide)).trans h27_29)
    (r28_21.trans ((hres27.controls SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans ((getMem_of_mem_eq hm21_26 _).trans ((hres21.controls SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans ((getMem_of_mem_eq hm16_20 _).trans hT1_16)))))
  obtain ⟨s30, c30, pc30, m30, r30_22, r30⟩ := ex_load_slot (slot := SLOT_W3_TMP2) (by omega) .x22 (by decide) (by unfold SLOT_W3_TMP2; decide)
    (codeSlice_at_eq sl.f15 0 (by decide) rfl) s29 pc29 ((r29 .x29 (by decide) (by decide)).trans ((r28 .x29 (by decide)).trans h27_29)) acc.toBkz
  obtain ⟨s31, c31, pc31, m31, r31_22, r31⟩ := ex_addi (by omega) .x22 .x22 (by decide) 2 (codeSlice_at_eq sl.f15 1 (by decide) rfl) s30 pc30
  have h31_22 : s31.getReg .x22 = BitVec.ofNat 64 (sd0 + 2) := by
    rw [r31_22, r30_22, getMem_of_mem_eq (m29.trans m28) _, hres27.controls SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide),
        getMem_of_mem_eq hm21_26 _, hres21.controls SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide),
        getMem_of_mem_eq hm16_20 _, hT2_16, show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  obtain ⟨s32, c32, pc32, m32, r32_20, r32⟩ := ex_loadCellPtrReg (by omega) .x20 .x22
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg) (w3SavedDet_base_lt hcfg) (w3SavedDet_stride_lt hcfg)
    sl.f16 s31 pc31 ((r31 .x29 (by decide)).trans ((r30 .x29 (by decide)).trans ((r29 .x29 (by decide) (by decide)).trans ((r28 .x29 (by decide)).trans h27_29)))) h31_22
  have hm27_32 : s32.mem = s27.mem := m32.trans (m31.trans (m30.trans (m29.trans m28)))
  have hreal32 := hres27.realizes.of_mem_eq hm27_32
  have hlen_d2 : Digit32Cell.usedLength s32 ((Cell.mk .determinant fr.stop).pointer heap) ≤ L := by
    apply hreal32.usedLength_le_base ⟨.determinant, fr.stop⟩ (det_placed_of_le (by omega)) hLpos
    simp only [updateBkzCells]; exact hDetStop
  obtain ⟨s33, hres33, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.f17 0 (by decide) rfl)
    s32 pc32 hreal32 acc (.bkz (.base ⟨.determinant, fr.stop⟩)) (.w3 ⟨.w3SavedDet, sd0 + 2⟩)
    (det_placed_of_le (by omega)) trivial hSD2P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    ((r32 .x18 (by decide) (by decide)).trans ((r31 .x18 (by decide)).trans ((r30 .x18 (by decide)).trans r29_18)))
    r32_20 _ rfl (hlen_d2.trans hL_sc)
  have h33_29 : s33.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres33.registers .x29 (Or.inl rfl)).trans ((r32 .x29 (by decide) (by decide)).trans ((r31 .x29 (by decide)).trans ((r30 .x29 (by decide)).trans ((r29 .x29 (by decide) (by decide)).trans ((r28 .x29 (by decide)).trans h27_29)))))
  have h33_30 : s33.getReg .x30 = s0.getReg .x30 :=
    (hres33.registers .x30 (Or.inr rfl)).trans ((r32 .x30 (by decide) (by decide)).trans ((r31 .x30 (by decide)).trans ((r30 .x30 (by decide)).trans ((r29 .x30 (by decide) (by decide)).trans ((r28 .x30 (by decide)).trans h27_30)))))
  have hsl_16_33 : ControlFrame s16 s33 heap := fun slot hs64 =>
    (hres33.controls slot hs64).trans ((getMem_of_mem_eq hm27_32 _).trans ((hres27.controls slot hs64).trans
      ((getMem_of_mem_eq hm21_26 _).trans ((hres21.controls slot hs64).trans (getMem_of_mem_eq hm16_20 _)))))
  -- `7538..7573`: reload `fr.mode`, `base`, `cut`, `stop`, dispatch Phase-0 to `IDX_W3_LAUNCH_SUB`!
  have hWSp_33 : updateMap w3Words ⟨.w3Persist, fb + 4⟩ 0#64 ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp := by
    have hne : (W3Word.mk .w3Persist W3P_SP) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h with _ hi; dsimp [W3P_SP, fb, W3P_FRAME_BASE] at hi; omega
    simp only [updateMap, hne, ↓reduceIte]; exact hWSp
  obtain ⟨s34, c34, pc34, m34, r34_18, r34⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
    sl.f18 sl.f19 sl.f20 s33 hres33.pc h33_29 hres33.realizes acc (by simpa [MachineState.getReg_x0] using hWSp_33)
  obtain ⟨s35, c35, pc35, m35, r35_24, r35⟩ := ex_w3_load_word_off (k := 0) (by omega) .x24 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.f21 0 (by decide) rfl) s34 pc34 (hres33.realizes.of_mem_eq m34) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) r34_18
  obtain ⟨s36, c36, pc36, m36, r36_21, r36⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x21 (by decide) (by unfold SLOT_TMP0; decide)
    (codeSlice_at_eq sl.f21 1 (by decide) rfl) s35 pc35 ((r35 .x29 (by decide)).trans ((r34 .x29 (by decide) (by decide) (by decide)).trans h33_29)) acc.toBkz
  obtain ⟨s37, c37, pc37, m37, r37_22, r37⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x22 (by decide) (by unfold SLOT_W3_I; decide)
    (codeSlice_at_eq sl.f21 2 (by decide) rfl) s36 pc36 ((r36 .x29 (by decide)).trans ((r35 .x29 (by decide)).trans ((r34 .x29 (by decide) (by decide) (by decide)).trans h33_29))) acc.toBkz
  obtain ⟨s38, c38, pc38, m38, r38_25, r38⟩ := ex_load_slot (slot := SLOT_TMP1) (by omega) .x25 (by decide) (by unfold SLOT_TMP1; decide)
    (codeSlice_at_eq sl.f21 3 (by decide) rfl) s37 pc37 ((r37 .x29 (by decide)).trans ((r36 .x29 (by decide)).trans ((r35 .x29 (by decide)).trans ((r34 .x29 (by decide) (by decide) (by decide)).trans h33_29)))) acc.toBkz
  obtain ⟨s39, bs39, c39, hbs39, pc39, m39, r39⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_FS_P0; omega)
    .x24 .x0 (codeSlice_at_eq sl.f21 4 (by decide) rfl) (codeSlice_at_eq sl.f21 5 (by decide) rfl) s38 pc38
  have hm33_39 : s39.mem = s33.mem := m39.trans (m38.trans (m37.trans (m36.trans (m35.trans m34))))
  have h38_24 : s38.getReg .x24 = BitVec.ofNat 64 fr.mode := by
    have hne : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h with _ hi; omega
    rw [r38 .x24 (by decide), r37 .x24 (by decide), r36 .x24 (by decide), r35_24]
    unfold updateMap; rw [ite_eq_right hne]; exact hFr.1
  have h39_21 : s39.getReg .x21 = BitVec.ofNat 64 fr.base :=
    (r39 .x21).trans ((r38 .x21 (by decide)).trans ((r37 .x21 (by decide)).trans (r36_21.trans ((getMem_of_mem_eq (m35.trans m34) _).trans ((hsl_16_33 SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans hT0_16)))))
  have h39_22 : s39.getReg .x22 = BitVec.ofNat 64 cut :=
    (r39 .x22).trans ((r38 .x22 (by decide)).trans (r37_22.trans ((getMem_of_mem_eq (m36.trans (m35.trans m34)) _).trans ((hsl_16_33 SLOT_W3_I (by unfold SLOT_W3_I; decide)).trans hTI_16))))
  have h39_25 : s39.getReg .x25 = BitVec.ofNat 64 fr.stop :=
    (r39 .x25).trans (r38_25.trans ((getMem_of_mem_eq (m37.trans (m36.trans (m35.trans m34))) _).trans ((hsl_16_33 SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans hT1_16)))
  have h39_29 : s39.getReg .x29 = BitVec.ofNat 64 heap :=
    (r39 .x29).trans ((r38 .x29 (by decide)).trans ((r37 .x29 (by decide)).trans ((r36 .x29 (by decide)).trans ((r35 .x29 (by decide)).trans ((r34 .x29 (by decide) (by decide) (by decide)).trans h33_29)))))
  have h39_30 : s39.getReg .x30 = s0.getReg .x30 :=
    (r39 .x30).trans ((r38 .x30 (by decide)).trans ((r37 .x30 (by decide)).trans ((r36 .x30 (by decide)).trans ((r35 .x30 (by decide)).trans ((r34 .x30 (by decide) (by decide) (by decide)).trans h33_30)))))
  have hsl_0_33 : SlotsBelowEq heap 54 s0 s33 := fun slot hsl => by
    have hs64 : slot < 64 := by omega
    exact (hsl_16_33 slot hs64).trans ((hsl16 slot hs64 (by unfold SLOT_W3_I; omega)).trans ((getMem_of_mem_eq hmC _).trans
      ((hsl14 slot hs64 (by unfold SLOT_TMP1; omega)).trans ((hsl13 slot hs64 (by unfold SLOT_TMP0; omega)).trans
        ((hcf12 slot hs64).trans ((getMem_of_mem_eq (m11.trans (m10.trans (m9.trans (m8.trans m7)))) _).trans
          ((hsl6 slot hs64 (by unfold SLOT_W3_TMP2; omega)).trans (getMem_of_mem_eq (m5.trans (m4.trans (m3.trans (m2.trans m1)))) _))))))))
  have hcps_pre := ((((((((((((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12).trans c13).trans c14).trans c15).trans hcC).trans c16).trans c17).trans c18).trans c19).trans c20).trans hres21.execution |>.trans c22 |>.trans c23 |>.trans c24 |>.trans c25 |>.trans c26 |>.trans hres27.execution |>.trans c28 |>.trans c29 |>.trans c30 |>.trans c31 |>.trans c32 |>.trans hres33.execution |>.trans c34 |>.trans c35 |>.trans c36 |>.trans c37 |>.trans c38 |>.trans c39
  dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcps_pre
  have hCells_eq : ∀ v0 v1 v2 : Int, updateBkzCells (updateBkzCells (updateBkzCells cells (.w3 ⟨.w3SavedDet, sd0 + 0⟩) v0)
      (.w3 ⟨.w3SavedDet, sd0 + 1⟩) v1) (.w3 ⟨.w3SavedDet, sd0 + 2⟩) v2 = cells := fun _ _ _ => rfl
  have hFr_post : HasW3Frame (updateMap w3Words ⟨.w3Persist, fb + 4⟩ 0#64) (sp - 1) { fr with phase := 0 } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hne : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.1
    · have hne : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.1
    · simp [updateMap, fb]
    · have hne : (W3Word.mk .w3Persist (fb + 5)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 6)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.2.2
  -- Dispatch on `fr.mode ∈ {0, 1}`
  have hTail : ∃ sF bsF, Cps (bkzImage cfg) regions s39 sF bsF bsF ∧ bsF ≤ 5 ∧
      sF.pc = pcAt IDX_W3_LAUNCH_SUB ∧ sF.mem = s39.mem ∧
      sF.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 1 then cut else fr.base) ∧
      sF.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 1 then fr.stop else cut) ∧
      sF.getReg .x23 = BitVec.ofNat 64 fr.mode ∧ sF.getReg .x24 = BitVec.ofNat 64 1 ∧
      sF.getReg .x29 = BitVec.ofNat 64 heap ∧ sF.getReg .x30 = s0.getReg .x30 := by
    rcases hmode with hm0 | hm1
    · have heq : ¬ (s38.getReg .x24 ≠ s38.getReg .x0) := by rw [h38_24, hm0, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq] at pc39
      obtain ⟨b1, cb1, pcb1, mb1, rb1_23, rb1⟩ := ex_addi (by omega) .x23 .x0 (by decide) 0 (codeSlice_at_eq sl.f21 11 (by decide) rfl) s39 pc39
      obtain ⟨b2, cb2, pcb2, mb2, rb2_24, rb2⟩ := ex_addi (by omega) .x24 .x0 (by decide) 1 (codeSlice_at_eq sl.f21 12 (by decide) rfl) b1 pcb1
      obtain ⟨b3, cb3, pcb3, mb3, rb3⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_LAUNCH_SUB; omega) (codeSlice_at_eq sl.f21 13 (by decide) rfl) b2 pcb2
      exact ⟨b3, _, (cb1.trans cb2).trans cb3, by omega, pcb3, mb3.trans (mb2.trans mb1),
        by rw [(rb3 .x21).trans ((rb2 .x21 (by decide)).trans ((rb1 .x21 (by decide)).trans h39_21)), hm0]; rfl,
        by rw [(rb3 .x22).trans ((rb2 .x22 (by decide)).trans ((rb1 .x22 (by decide)).trans h39_22)), hm0]; rfl,
        by rw [(rb3 .x23).trans ((rb2 .x23 (by decide)).trans rb1_23), MachineState.getReg_x0, hm0]; rfl,
        by rw [(rb3 .x24).trans rb2_24, MachineState.getReg_x0]; rfl,
        (rb3 .x29).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h39_29)),
        (rb3 .x30).trans ((rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans h39_30))⟩
    · have hne : s38.getReg .x24 ≠ s38.getReg .x0 := by rw [h38_24, hm1, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne] at pc39
      obtain ⟨b1, cb1, pcb1, mb1, rb1_21, rb1⟩ := ex_addi (by omega) .x21 .x22 (by decide) 0 (codeSlice_at_eq sl.f21 6 (by decide) rfl) s39 pc39
      obtain ⟨b2, cb2, pcb2, mb2, rb2_22, rb2⟩ := ex_addi (by omega) .x22 .x25 (by decide) 0 (codeSlice_at_eq sl.f21 7 (by decide) rfl) b1 pcb1
      obtain ⟨b3, cb3, pcb3, mb3, rb3_23, rb3⟩ := ex_addi (by omega) .x23 .x0 (by decide) 1 (codeSlice_at_eq sl.f21 8 (by decide) rfl) b2 pcb2
      obtain ⟨b4, cb4, pcb4, mb4, rb4_24, rb4⟩ := ex_addi (by omega) .x24 .x0 (by decide) 1 (codeSlice_at_eq sl.f21 9 (by decide) rfl) b3 pcb3
      obtain ⟨b5, cb5, pcb5, mb5, rb5⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_LAUNCH_SUB; omega) (codeSlice_at_eq sl.f21 10 (by decide) rfl) b4 pcb4
      exact ⟨b5, _, (((cb1.trans cb2).trans cb3).trans cb4).trans cb5, by omega, pcb5,
        mb5.trans (mb4.trans (mb3.trans (mb2.trans mb1))),
        by rw [(rb5 .x21).trans ((rb4 .x21 (by decide)).trans ((rb3 .x21 (by decide)).trans ((rb2 .x21 (by decide)).trans rb1_21))), h39_22, hm1, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; rfl,
        by rw [(rb5 .x22).trans ((rb4 .x22 (by decide)).trans ((rb3 .x22 (by decide)).trans rb2_22)), (rb1 .x25 (by decide)).trans h39_25, hm1, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; rfl,
        by rw [(rb5 .x23).trans ((rb4 .x23 (by decide)).trans rb3_23), MachineState.getReg_x0, hm1]; rfl,
        by rw [(rb5 .x24).trans rb4_24, MachineState.getReg_x0]; rfl,
        (rb5 .x29).trans ((rb4 .x29 (by decide)).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h39_29)))),
        (rb5 .x30).trans ((rb4 .x30 (by decide)).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans h39_30))))⟩
  obtain ⟨sF, bsF, hcF, hbsF, hpcF, hmF, hF21, hF22, hF23, hF24, hF29, hF30⟩ := hTail
  have hrealF := hres33.realizes.of_mem_eq (hmF.trans hm33_39)
  rw [hCells_eq] at hrealF
  refine ⟨sF, _, _, _, _, _, hcps_pre.trans hcF, ?_, ?_, hpcF, hrealF,
    fun c h => Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr rfl)), Or.inl (Or.inr rfl), Or.inr rfl,
    ?_, ?_, ?_, ?_,
    by simpa [MachineState.getReg_x0] using hFr_post,
    fun w hne => by simp only [updateMap, MachineState.getReg_x0, fb]; rw [ite_eq_right hne],
    hF21, hF22, hF23, hF24, hsl_0_33.trans (SlotsBelowEq.of_mem_eq (hmF.trans hm33_39)), hF29, hF30⟩
  · omega
  · omega
  · have h1 : (W3Cell.mk .w3SavedDet (sd0 + 0)) ≠ ⟨.w3SavedDet, sd0 + 2⟩ := by intro h; injection h; omega
    have h2 : (W3Cell.mk .w3SavedDet (sd0 + 0)) ≠ ⟨.w3SavedDet, sd0 + 1⟩ := by intro h; injection h; omega
    simp [updateW3Cells, updateMap, w3CellVal, h1, h2]
  · have h1 : (W3Cell.mk .w3SavedDet (sd0 + 1)) ≠ ⟨.w3SavedDet, sd0 + 2⟩ := by intro h; injection h; omega
    simp [updateW3Cells, updateBkzCells, updateMap, w3CellVal, h1]
  · simp [updateW3Cells, updateBkzCells, updateMap, w3CellVal]
  · intro c h0 h1 h2; simp only [Nat.add_zero] at h0; simp [updateW3Cells, updateBkzCells, updateMap, h0, h1, h2]

/-! ## Section 4: `blk44_w3FrameStep` (`7574..8544`) — AfterInsert, AfterNoImp, SubResume, FrameStep, TrimLoop, AfterFinal, FramePop -/

private structure Blk44Slices (cfg : BkzConfig) : Prop where
  p000 : CodeSlice (bkzImage cfg) 7574 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  p001 : CodeSlice (bkzImage cfg) 7582 ([.ADDI .x21 .x0 1, .SD .x18 .x21 24, .SD .x18 .x21 72, .LD .x22 .x18 0, .BNE .x22 .x21 8, .JAL .x0 (jalOff 7587 IDX_W3_AI_OUTER), .JAL .x0 (jalOff 7588 REENTRY_INIT_IDX), .LD .x22 .x18 16, .ADDI .x22 .x22 1, .SD .x18 .x22 16, .JAL .x0 (jalOff 7592 REENTRY_INIT_IDX)])
  p002 : CodeSlice (bkzImage cfg) 7593 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  p003 : CodeSlice (bkzImage cfg) 7601 ([.SD .x18 .x0 72, .LD .x21 .x18 32, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7604 IDX_W3_AN_OUTER), .JAL .x0 (jalOff 7605 IDX_W3_FRAME_STEP), .ADDI .x21 .x0 1, .SD .x18 .x21 0, .LD .x22 .x18 16, .ADDI .x22 .x22 1, .SD .x18 .x22 16, .JAL .x0 (jalOff 7611 IDX_W3_OUTER_LOOP)])
  p004 : CodeSlice (bkzImage cfg) 7612 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  p005 : CodeSlice (bkzImage cfg) 7620 ([.LD .x21 .x18 48, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7622 IDX_W3_SR_CHECK_SP), .LD .x21 .x18 56, .LD .x22 .x18 64, .LD .x23 .x18 40, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7627 IDX_W3_W3_LS_DIRECT), .LD .x21 .x18 32, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7630 IDX_W3_AN_OUTER), .JAL .x0 (jalOff 7631 IDX_W3_FRAME_STEP)])
  p006 : CodeSlice (bkzImage cfg) 7632 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p007 : CodeSlice (bkzImage cfg) 7640 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p008 : CodeSlice (bkzImage cfg) 7644 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p009 : CodeSlice (bkzImage cfg) 7654 ([.LD .x24 .x18 32, .ADDI .x25 .x0 4, .BNE .x24 .x25 8, .JAL .x0 (jalOff 7657 IDX_W3_FS_AFTER_FINAL)])
  p010 : CodeSlice (bkzImage cfg) 7658 (loadWordAddrConst .x19 (W3WordKind.w3Persist.base cfg) 4)
  p011 : CodeSlice (bkzImage cfg) 7666 ([.LD .x21 .x19 0, .ADDI .x21 .x21 (-1), .ADD .x22 .x21 .x21, .ADD .x21 .x21 .x22, .SD .x29 .x21 480, .LD .x21 .x18 8, .LD .x22 .x18 16, .LD .x23 .x18 24, .LD .x24 .x18 0, .SD .x29 .x21 464, .SD .x29 .x22 472, .BNE .x24 .x0 8, .JAL .x0 (jalOff 7678 IDX_W3_BW_CUT_SLIDE), .SUB .x25 .x22 .x23, .JAL .x0 (jalOff 7680 IDX_W3_BW_CUT_DONE), .ADD .x25 .x21 .x23, .SD .x29 .x25 496, .LD .x21 .x29 464])
  p012 : CodeSlice (bkzImage cfg) 7684 (loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride)
  p013 : CodeSlice (bkzImage cfg) 7699 ([.LD .x22 .x29 480])
  p014 : CodeSlice (bkzImage cfg) 7700 (loadCellPtrReg .x19 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg))
  p015 : CodeSlice (bkzImage cfg) 7715 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p016 : CodeSlice (bkzImage cfg) 7723 ([.JAL .x1 (jalOff 7723 LEAF_SUB)])
  p017 : CodeSlice (bkzImage cfg) 7724 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p018 : CodeSlice (bkzImage cfg) 7732 ([.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BEQ .x2 .x0 8, .JAL .x0 (jalOff 7740 IDX_W3_FRAME_START), .LD .x21 .x29 496])
  p019 : CodeSlice (bkzImage cfg) 7742 (loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride)
  p020 : CodeSlice (bkzImage cfg) 7757 ([.LD .x22 .x29 480, .ADDI .x22 .x22 1])
  p021 : CodeSlice (bkzImage cfg) 7759 (loadCellPtrReg .x19 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg))
  p022 : CodeSlice (bkzImage cfg) 7774 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p023 : CodeSlice (bkzImage cfg) 7782 ([.JAL .x1 (jalOff 7782 LEAF_SUB)])
  p024 : CodeSlice (bkzImage cfg) 7783 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p025 : CodeSlice (bkzImage cfg) 7791 ([.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BEQ .x2 .x0 8, .JAL .x0 (jalOff 7799 IDX_W3_FRAME_START), .LD .x21 .x29 472])
  p026 : CodeSlice (bkzImage cfg) 7801 (loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride)
  p027 : CodeSlice (bkzImage cfg) 7816 ([.LD .x22 .x29 480, .ADDI .x22 .x22 2])
  p028 : CodeSlice (bkzImage cfg) 7818 (loadCellPtrReg .x19 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg))
  p029 : CodeSlice (bkzImage cfg) 7833 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p030 : CodeSlice (bkzImage cfg) 7841 ([.JAL .x1 (jalOff 7841 LEAF_SUB)])
  p031 : CodeSlice (bkzImage cfg) 7842 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p032 : CodeSlice (bkzImage cfg) 7850 ([.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BEQ .x2 .x0 8, .JAL .x0 (jalOff 7858 IDX_W3_FRAME_START)])
  p033 : CodeSlice (bkzImage cfg) 7859 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p034 : CodeSlice (bkzImage cfg) 7867 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p035 : CodeSlice (bkzImage cfg) 7871 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p036 : CodeSlice (bkzImage cfg) 7881 ([.LD .x24 .x18 32, .BNE .x24 .x0 8, .JAL .x0 (jalOff 7883 IDX_W3_PH_0_DONE), .ADDI .x25 .x0 1, .BNE .x24 .x25 8, .JAL .x0 (jalOff 7886 IDX_W3_PH_1_STEP), .ADDI .x25 .x0 2, .BNE .x24 .x25 8, .JAL .x0 (jalOff 7889 IDX_W3_PH_2_STEP)])
  p037 : CodeSlice (bkzImage cfg) 7890 (loadWordAddrConst .x19 (W3WordKind.w3Persist.base cfg) 9)
  p038 : CodeSlice (bkzImage cfg) 7898 ([.LD .x21 .x19 0, .BEQ .x21 .x0 8, .JAL .x0 (jalOff 7900 IDX_W3_FRAME_START), .JAL .x0 (jalOff 7901 IDX_W3_PH_4_TRIM), .LD .x21 .x18 8, .LD .x22 .x18 16, .SUB .x22 .x22 .x21, .ADDI .x22 .x22 (-1), .ADDI .x23 .x0 1, .SD .x18 .x23 32, .SD .x18 .x22 40, .JAL .x0 (jalOff 7909 IDX_W3_PH_1_LAUNCH), .LD .x22 .x18 40, .ADDI .x22 .x22 (-1), .SD .x18 .x22 40, .LD .x22 .x18 40, .LD .x23 .x18 24, .BLTU .x23 .x22 8, .JAL .x0 (jalOff 7916 IDX_W3_PH_1_TO_2), .LD .x25 .x18 0, .LD .x26 .x18 8, .LD .x27 .x18 16, .BNE .x25 .x0 8, .JAL .x0 (jalOff 7921 IDX_W3_PH_1_SLIDE), .ADDI .x21 .x27 (-1), .SUB .x21 .x21 .x22, .SUB .x22 .x27 .x23, .ADDI .x23 .x0 0, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7927 IDX_W3_LAUNCH_SUB), .ADD .x21 .x26 .x23, .ADD .x22 .x26 .x22, .ADDI .x22 .x22 1, .ADDI .x23 .x0 1, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7933 IDX_W3_LAUNCH_SUB), .ADDI .x24 .x0 2, .SD .x18 .x24 32, .SD .x18 .x23 40, .JAL .x0 (jalOff 7937 IDX_W3_PH_2_LAUNCH), .LD .x22 .x18 40, .ADDI .x22 .x22 (-1), .SD .x18 .x22 40, .LD .x22 .x18 40, .ADDI .x23 .x0 2, .BLTU .x22 .x23 8, .JAL .x0 (jalOff 7944 IDX_W3_PH_2_DO), .JAL .x0 (jalOff 7945 IDX_W3_PH_2_TO_3), .LD .x25 .x18 0, .LD .x26 .x18 8, .LD .x27 .x18 16, .BNE .x25 .x0 8, .JAL .x0 (jalOff 7950 IDX_W3_PH_2_SLIDE), .ADDI .x21 .x27 (-1), .SUB .x21 .x21 .x22, .ADDI .x22 .x27 (-1), .ADDI .x23 .x0 0, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7956 IDX_W3_LAUNCH_SUB), .ADDI .x21 .x26 1, .ADD .x22 .x26 .x22, .ADDI .x22 .x22 1, .ADDI .x23 .x0 1, .ADDI .x24 .x0 1, .JAL .x0 (jalOff 7962 IDX_W3_LAUNCH_SUB), .ADDI .x24 .x0 3, .SD .x18 .x24 32, .LD .x25 .x18 0, .LD .x26 .x18 8, .LD .x27 .x18 16, .LD .x23 .x18 24, .ADDI .x28 .x23 (BitVec.ofNat 12 cfg.betaLvl1), .ADDI .x28 .x28 (-1), .SUB .x22 .x27 .x26, .BLTU .x28 .x22 8, .ADDI .x28 .x22 0, .BNE .x25 .x0 8, .JAL .x0 (jalOff 7975 IDX_W3_PH_3_SLIDE), .SUB .x21 .x27 .x28, .SUB .x22 .x27 .x23, .ADDI .x22 .x22 1, .ADDI .x23 .x0 1, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 7981 IDX_W3_LAUNCH_SUB), .ADD .x21 .x26 .x23, .ADDI .x21 .x21 (-1), .ADD .x22 .x26 .x28, .ADDI .x23 .x0 0, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 7987 IDX_W3_LAUNCH_SUB)])
  p039 : CodeSlice (bkzImage cfg) 7988 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p040 : CodeSlice (bkzImage cfg) 7996 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p041 : CodeSlice (bkzImage cfg) 8000 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p042 : CodeSlice (bkzImage cfg) 8010 ([.ADDI .x24 .x0 4, .SD .x18 .x24 32, .LD .x25 .x18 0, .LD .x26 .x18 8, .LD .x27 .x18 16, .LD .x23 .x18 24, .BNE .x25 .x0 8, .JAL .x0 (jalOff 8017 IDX_W3_TRIM_SLIDE_INIT), .SD .x18 .x26 48])
  p043 : CodeSlice (bkzImage cfg) 8019 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p044 : CodeSlice (bkzImage cfg) 8027 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p045 : CodeSlice (bkzImage cfg) 8031 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p046 : CodeSlice (bkzImage cfg) 8041 ([.LD .x21 .x18 48, .LD .x22 .x18 16, .LD .x23 .x18 24, .SUB .x24 .x22 .x21, .BLTU .x23 .x24 8, .JAL .x0 (jalOff 8046 IDX_W3_TRIM_DUAL_POP0), .ADDI .x25 .x22 (-1)])
  p047 : CodeSlice (bkzImage cfg) 8048 (loadCellPtrReg .x18 .x25 Kind.determinant.base Kind.determinant.stride)
  p048 : CodeSlice (bkzImage cfg) 8063 ([.ADDI .x26 .x21 1])
  p049 : CodeSlice (bkzImage cfg) 8064 (loadCellPtrReg .x19 .x26 Kind.determinant.base Kind.determinant.stride)
  p050 : CodeSlice (bkzImage cfg) 8079 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p051 : CodeSlice (bkzImage cfg) 8087 ([.JAL .x1 (jalOff 8087 LEAF_MUL)])
  p052 : CodeSlice (bkzImage cfg) 8088 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p053 : CodeSlice (bkzImage cfg) 8096 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p054 : CodeSlice (bkzImage cfg) 8100 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p055 : CodeSlice (bkzImage cfg) 8110 ([.LD .x21 .x18 48, .LD .x22 .x18 16])
  p056 : CodeSlice (bkzImage cfg) 8112 (loadCellPtrReg .x18 .x22 Kind.determinant.base Kind.determinant.stride)
  p057 : CodeSlice (bkzImage cfg) 8127 (loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride)
  p058 : CodeSlice (bkzImage cfg) 8142 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1)
  p059 : CodeSlice (bkzImage cfg) 8150 ([.JAL .x1 (jalOff 8150 LEAF_MUL)])
  p060 : CodeSlice (bkzImage cfg) 8151 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0)
  p061 : CodeSlice (bkzImage cfg) 8159 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 1)
  p062 : CodeSlice (bkzImage cfg) 8167 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2)
  p063 : CodeSlice (bkzImage cfg) 8175 ([.JAL .x1 (jalOff 8175 LEAF_SUB)])
  p064 : CodeSlice (bkzImage cfg) 8176 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2)
  p065 : CodeSlice (bkzImage cfg) 8184 ([.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BNE .x2 .x0 8, .JAL .x0 (jalOff 8192 IDX_W3_TRIM_DUAL_LAUNCH)])
  p066 : CodeSlice (bkzImage cfg) 8193 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p067 : CodeSlice (bkzImage cfg) 8201 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p068 : CodeSlice (bkzImage cfg) 8205 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p069 : CodeSlice (bkzImage cfg) 8215 ([.LD .x21 .x18 48, .ADDI .x21 .x21 1, .SD .x18 .x21 48, .JAL .x0 (jalOff 8218 IDX_W3_TRIM_DUAL_LOOP)])
  p070 : CodeSlice (bkzImage cfg) 8219 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 9)
  p071 : CodeSlice (bkzImage cfg) 8227 ([.SD .x18 .x0 0, .JAL .x0 (jalOff 8228 IDX_W3_FRAME_POP)])
  p072 : CodeSlice (bkzImage cfg) 8229 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p073 : CodeSlice (bkzImage cfg) 8237 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p074 : CodeSlice (bkzImage cfg) 8241 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p075 : CodeSlice (bkzImage cfg) 8251 ([.LD .x21 .x18 48, .LD .x22 .x18 16, .ADDI .x23 .x0 1, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 8255 IDX_W3_W3_LS_DIRECT), .SD .x18 .x27 48])
  p076 : CodeSlice (bkzImage cfg) 8257 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p077 : CodeSlice (bkzImage cfg) 8265 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p078 : CodeSlice (bkzImage cfg) 8269 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p079 : CodeSlice (bkzImage cfg) 8279 ([.LD .x21 .x18 8, .LD .x22 .x18 48, .LD .x23 .x18 24, .SUB .x24 .x22 .x21, .BLTU .x23 .x24 8, .JAL .x0 (jalOff 8284 IDX_W3_TRIM_SLIDE_POP0), .ADDI .x25 .x22 (-1)])
  p080 : CodeSlice (bkzImage cfg) 8286 (loadCellPtrReg .x18 .x25 Kind.determinant.base Kind.determinant.stride)
  p081 : CodeSlice (bkzImage cfg) 8301 ([.ADDI .x26 .x21 1])
  p082 : CodeSlice (bkzImage cfg) 8302 (loadCellPtrReg .x19 .x26 Kind.determinant.base Kind.determinant.stride)
  p083 : CodeSlice (bkzImage cfg) 8317 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p084 : CodeSlice (bkzImage cfg) 8325 ([.JAL .x1 (jalOff 8325 LEAF_MUL)])
  p085 : CodeSlice (bkzImage cfg) 8326 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p086 : CodeSlice (bkzImage cfg) 8334 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p087 : CodeSlice (bkzImage cfg) 8338 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p088 : CodeSlice (bkzImage cfg) 8348 ([.LD .x21 .x18 8, .LD .x22 .x18 48])
  p089 : CodeSlice (bkzImage cfg) 8350 (loadCellPtrReg .x18 .x22 Kind.determinant.base Kind.determinant.stride)
  p090 : CodeSlice (bkzImage cfg) 8365 (loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride)
  p091 : CodeSlice (bkzImage cfg) 8380 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1)
  p092 : CodeSlice (bkzImage cfg) 8388 ([.JAL .x1 (jalOff 8388 LEAF_MUL)])
  p093 : CodeSlice (bkzImage cfg) 8389 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0)
  p094 : CodeSlice (bkzImage cfg) 8397 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 1)
  p095 : CodeSlice (bkzImage cfg) 8405 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2)
  p096 : CodeSlice (bkzImage cfg) 8413 ([.JAL .x1 (jalOff 8413 LEAF_SUB)])
  p097 : CodeSlice (bkzImage cfg) 8414 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2)
  p098 : CodeSlice (bkzImage cfg) 8422 ([.LD .x2 .x20 (-8), .LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .SLTU .x3 .x0 .x3, .AND .x2 .x2 .x3, .BNE .x2 .x0 8, .JAL .x0 (jalOff 8430 IDX_W3_TRIM_SLIDE_LAUNCH)])
  p099 : CodeSlice (bkzImage cfg) 8431 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p100 : CodeSlice (bkzImage cfg) 8439 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p101 : CodeSlice (bkzImage cfg) 8443 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p102 : CodeSlice (bkzImage cfg) 8453 ([.LD .x22 .x18 48, .ADDI .x22 .x22 (-1), .SD .x18 .x22 48, .JAL .x0 (jalOff 8456 IDX_W3_TRIM_SLIDE_LOOP)])
  p103 : CodeSlice (bkzImage cfg) 8457 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 9)
  p104 : CodeSlice (bkzImage cfg) 8465 ([.SD .x18 .x0 0, .JAL .x0 (jalOff 8466 IDX_W3_FRAME_POP)])
  p105 : CodeSlice (bkzImage cfg) 8467 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p106 : CodeSlice (bkzImage cfg) 8475 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p107 : CodeSlice (bkzImage cfg) 8479 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p108 : CodeSlice (bkzImage cfg) 8489 ([.LD .x21 .x18 8, .LD .x22 .x18 48, .ADDI .x23 .x0 0, .ADDI .x24 .x0 0, .JAL .x0 (jalOff 8493 IDX_W3_W3_LS_DIRECT)])
  p109 : CodeSlice (bkzImage cfg) 8494 (loadWordAddrConst .x19 (W3WordKind.w3Persist.base cfg) 9)
  p110 : CodeSlice (bkzImage cfg) 8502 ([.LD .x21 .x19 0, .BNE .x21 .x0 8, .JAL .x0 (jalOff 8504 IDX_W3_FRAME_POP)])
  p111 : CodeSlice (bkzImage cfg) 8505 (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4)
  p112 : CodeSlice (bkzImage cfg) 8513 ([.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
  p113 : CodeSlice (bkzImage cfg) 8517 (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg))
  p114 : CodeSlice (bkzImage cfg) 8527 ([.LD .x22 .x18 56, .BNE .x22 .x0 8, .JAL .x0 (jalOff 8529 IDX_W3_FRAME_POP), .JAL .x0 (jalOff 8530 IDX_W3_FRAME_START)])
  p115 : CodeSlice (bkzImage cfg) 8531 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 0)
  p116 : CodeSlice (bkzImage cfg) 8539 ([.LD .x21 .x18 32, .ADDI .x21 .x21 (-1), .SD .x18 .x21 32, .BNE .x21 .x0 8, .JAL .x0 (jalOff 8543 IDX_W3_AN_OUTER), .JAL .x0 (jalOff 8544 IDX_W3_FRAME_STEP)])

private theorem blk44Slices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : Blk44Slices cfg := by
  have hb := (w3BlockSlices cfg hw3).b44
  unfold blk44_w3FrameStep at hb
  have ⟨p000, hb⟩ := hb.seq_cons_eq (next := 7582) (by unfold IDX_W3_AFTER_INSERT; rfl)
  have ⟨p001, hb⟩ := hb.seq_cons_eq (next := 7593) (by simp)
  have ⟨p002, hb⟩ := hb.seq_cons_eq (next := 7601) (by simp)
  have ⟨p003, hb⟩ := hb.seq_cons_eq (next := 7612) (by simp)
  have ⟨p004, hb⟩ := hb.seq_cons_eq (next := 7620) (by simp)
  have ⟨p005, hb⟩ := hb.seq_cons_eq (next := 7632) (by simp)
  have ⟨p006, hb⟩ := hb.seq_cons_eq (next := 7640) (by simp)
  have ⟨p007, hb⟩ := hb.seq_cons_eq (next := 7644) (by simp)
  have ⟨p008, hb⟩ := hb.seq_cons_eq (next := 7654) (by simp)
  have ⟨p009, hb⟩ := hb.seq_cons_eq (next := 7658) (by simp)
  have ⟨p010, hb⟩ := hb.seq_cons_eq (next := 7666) (by simp)
  have ⟨p011, hb⟩ := hb.seq_cons_eq (next := 7684) (by simp)
  have ⟨p012, hb⟩ := hb.seq_cons_eq (next := 7699) (by simp)
  have ⟨p013, hb⟩ := hb.seq_cons_eq (next := 7700) (by simp)
  have ⟨p014, hb⟩ := hb.seq_cons_eq (next := 7715) (by simp)
  have ⟨p015, hb⟩ := hb.seq_cons_eq (next := 7723) (by simp)
  have ⟨p016, hb⟩ := hb.seq_cons_eq (next := 7724) (by simp)
  have ⟨p017, hb⟩ := hb.seq_cons_eq (next := 7732) (by simp)
  have ⟨p018, hb⟩ := hb.seq_cons_eq (next := 7742) (by simp)
  have ⟨p019, hb⟩ := hb.seq_cons_eq (next := 7757) (by simp)
  have ⟨p020, hb⟩ := hb.seq_cons_eq (next := 7759) (by simp)
  have ⟨p021, hb⟩ := hb.seq_cons_eq (next := 7774) (by simp)
  have ⟨p022, hb⟩ := hb.seq_cons_eq (next := 7782) (by simp)
  have ⟨p023, hb⟩ := hb.seq_cons_eq (next := 7783) (by simp)
  have ⟨p024, hb⟩ := hb.seq_cons_eq (next := 7791) (by simp)
  have ⟨p025, hb⟩ := hb.seq_cons_eq (next := 7801) (by simp)
  have ⟨p026, hb⟩ := hb.seq_cons_eq (next := 7816) (by simp)
  have ⟨p027, hb⟩ := hb.seq_cons_eq (next := 7818) (by simp)
  have ⟨p028, hb⟩ := hb.seq_cons_eq (next := 7833) (by simp)
  have ⟨p029, hb⟩ := hb.seq_cons_eq (next := 7841) (by simp)
  have ⟨p030, hb⟩ := hb.seq_cons_eq (next := 7842) (by simp)
  have ⟨p031, hb⟩ := hb.seq_cons_eq (next := 7850) (by simp)
  have ⟨p032, hb⟩ := hb.seq_cons_eq (next := 7859) (by simp)
  have ⟨p033, hb⟩ := hb.seq_cons_eq (next := 7867) (by simp)
  have ⟨p034, hb⟩ := hb.seq_cons_eq (next := 7871) (by simp)
  have ⟨p035, hb⟩ := hb.seq_cons_eq (next := 7881) (by simp)
  have ⟨p036, hb⟩ := hb.seq_cons_eq (next := 7890) (by simp)
  have ⟨p037, hb⟩ := hb.seq_cons_eq (next := 7898) (by simp)
  have ⟨p038, hb⟩ := hb.seq_cons_eq (next := 7988) (by simp)
  have ⟨p039, hb⟩ := hb.seq_cons_eq (next := 7996) (by simp)
  have ⟨p040, hb⟩ := hb.seq_cons_eq (next := 8000) (by simp)
  have ⟨p041, hb⟩ := hb.seq_cons_eq (next := 8010) (by simp)
  have ⟨p042, hb⟩ := hb.seq_cons_eq (next := 8019) (by simp)
  have ⟨p043, hb⟩ := hb.seq_cons_eq (next := 8027) (by simp)
  have ⟨p044, hb⟩ := hb.seq_cons_eq (next := 8031) (by simp)
  have ⟨p045, hb⟩ := hb.seq_cons_eq (next := 8041) (by simp)
  have ⟨p046, hb⟩ := hb.seq_cons_eq (next := 8048) (by simp)
  have ⟨p047, hb⟩ := hb.seq_cons_eq (next := 8063) (by simp)
  have ⟨p048, hb⟩ := hb.seq_cons_eq (next := 8064) (by simp)
  have ⟨p049, hb⟩ := hb.seq_cons_eq (next := 8079) (by simp)
  have ⟨p050, hb⟩ := hb.seq_cons_eq (next := 8087) (by simp)
  have ⟨p051, hb⟩ := hb.seq_cons_eq (next := 8088) (by simp)
  have ⟨p052, hb⟩ := hb.seq_cons_eq (next := 8096) (by simp)
  have ⟨p053, hb⟩ := hb.seq_cons_eq (next := 8100) (by simp)
  have ⟨p054, hb⟩ := hb.seq_cons_eq (next := 8110) (by simp)
  have ⟨p055, hb⟩ := hb.seq_cons_eq (next := 8112) (by simp)
  have ⟨p056, hb⟩ := hb.seq_cons_eq (next := 8127) (by simp)
  have ⟨p057, hb⟩ := hb.seq_cons_eq (next := 8142) (by simp)
  have ⟨p058, hb⟩ := hb.seq_cons_eq (next := 8150) (by simp)
  have ⟨p059, hb⟩ := hb.seq_cons_eq (next := 8151) (by simp)
  have ⟨p060, hb⟩ := hb.seq_cons_eq (next := 8159) (by simp)
  have ⟨p061, hb⟩ := hb.seq_cons_eq (next := 8167) (by simp)
  have ⟨p062, hb⟩ := hb.seq_cons_eq (next := 8175) (by simp)
  have ⟨p063, hb⟩ := hb.seq_cons_eq (next := 8176) (by simp)
  have ⟨p064, hb⟩ := hb.seq_cons_eq (next := 8184) (by simp)
  have ⟨p065, hb⟩ := hb.seq_cons_eq (next := 8193) (by simp)
  have ⟨p066, hb⟩ := hb.seq_cons_eq (next := 8201) (by simp)
  have ⟨p067, hb⟩ := hb.seq_cons_eq (next := 8205) (by simp)
  have ⟨p068, hb⟩ := hb.seq_cons_eq (next := 8215) (by simp)
  have ⟨p069, hb⟩ := hb.seq_cons_eq (next := 8219) (by simp)
  have ⟨p070, hb⟩ := hb.seq_cons_eq (next := 8227) (by simp)
  have ⟨p071, hb⟩ := hb.seq_cons_eq (next := 8229) (by simp)
  have ⟨p072, hb⟩ := hb.seq_cons_eq (next := 8237) (by simp)
  have ⟨p073, hb⟩ := hb.seq_cons_eq (next := 8241) (by simp)
  have ⟨p074, hb⟩ := hb.seq_cons_eq (next := 8251) (by simp)
  have ⟨p075, hb⟩ := hb.seq_cons_eq (next := 8257) (by simp)
  have ⟨p076, hb⟩ := hb.seq_cons_eq (next := 8265) (by simp)
  have ⟨p077, hb⟩ := hb.seq_cons_eq (next := 8269) (by simp)
  have ⟨p078, hb⟩ := hb.seq_cons_eq (next := 8279) (by simp)
  have ⟨p079, hb⟩ := hb.seq_cons_eq (next := 8286) (by simp)
  have ⟨p080, hb⟩ := hb.seq_cons_eq (next := 8301) (by simp)
  have ⟨p081, hb⟩ := hb.seq_cons_eq (next := 8302) (by simp)
  have ⟨p082, hb⟩ := hb.seq_cons_eq (next := 8317) (by simp)
  have ⟨p083, hb⟩ := hb.seq_cons_eq (next := 8325) (by simp)
  have ⟨p084, hb⟩ := hb.seq_cons_eq (next := 8326) (by simp)
  have ⟨p085, hb⟩ := hb.seq_cons_eq (next := 8334) (by simp)
  have ⟨p086, hb⟩ := hb.seq_cons_eq (next := 8338) (by simp)
  have ⟨p087, hb⟩ := hb.seq_cons_eq (next := 8348) (by simp)
  have ⟨p088, hb⟩ := hb.seq_cons_eq (next := 8350) (by simp)
  have ⟨p089, hb⟩ := hb.seq_cons_eq (next := 8365) (by simp)
  have ⟨p090, hb⟩ := hb.seq_cons_eq (next := 8380) (by simp)
  have ⟨p091, hb⟩ := hb.seq_cons_eq (next := 8388) (by simp)
  have ⟨p092, hb⟩ := hb.seq_cons_eq (next := 8389) (by simp)
  have ⟨p093, hb⟩ := hb.seq_cons_eq (next := 8397) (by simp)
  have ⟨p094, hb⟩ := hb.seq_cons_eq (next := 8405) (by simp)
  have ⟨p095, hb⟩ := hb.seq_cons_eq (next := 8413) (by simp)
  have ⟨p096, hb⟩ := hb.seq_cons_eq (next := 8414) (by simp)
  have ⟨p097, hb⟩ := hb.seq_cons_eq (next := 8422) (by simp)
  have ⟨p098, hb⟩ := hb.seq_cons_eq (next := 8431) (by simp)
  have ⟨p099, hb⟩ := hb.seq_cons_eq (next := 8439) (by simp)
  have ⟨p100, hb⟩ := hb.seq_cons_eq (next := 8443) (by simp)
  have ⟨p101, hb⟩ := hb.seq_cons_eq (next := 8453) (by simp)
  have ⟨p102, hb⟩ := hb.seq_cons_eq (next := 8457) (by simp)
  have ⟨p103, hb⟩ := hb.seq_cons_eq (next := 8465) (by simp)
  have ⟨p104, hb⟩ := hb.seq_cons_eq (next := 8467) (by simp)
  have ⟨p105, hb⟩ := hb.seq_cons_eq (next := 8475) (by simp)
  have ⟨p106, hb⟩ := hb.seq_cons_eq (next := 8479) (by simp)
  have ⟨p107, hb⟩ := hb.seq_cons_eq (next := 8489) (by simp)
  have ⟨p108, hb⟩ := hb.seq_cons_eq (next := 8494) (by simp)
  have ⟨p109, hb⟩ := hb.seq_cons_eq (next := 8502) (by simp)
  have ⟨p110, hb⟩ := hb.seq_cons_eq (next := 8505) (by simp)
  have ⟨p111, hb⟩ := hb.seq_cons_eq (next := 8513) (by simp)
  have ⟨p112, hb⟩ := hb.seq_cons_eq (next := 8517) (by simp)
  have ⟨p113, hb⟩ := hb.seq_cons_eq (next := 8527) (by simp)
  have ⟨p114, hb⟩ := hb.seq_cons_eq (next := 8531) (by simp)
  have ⟨p115, hb⟩ := hb.seq_cons_eq (next := 8539) (by simp)
  have ⟨p116, _⟩ := hb.seq_cons_eq (next := 8545) (by simp)
  exact ⟨p000, p001, p002, p003, p004, p005, p006, p007, p008, p009, p010, p011, p012, p013, p014, p015, p016, p017, p018, p019, p020, p021, p022, p023, p024, p025, p026, p027, p028, p029, p030, p031, p032, p033, p034, p035, p036, p037, p038, p039, p040, p041, p042, p043, p044, p045, p046, p047, p048, p049, p050, p051, p052, p053, p054, p055, p056, p057, p058, p059, p060, p061, p062, p063, p064, p065, p066, p067, p068, p069, p070, p071, p072, p073, p074, p075, p076, p077, p078, p079, p080, p081, p082, p083, p084, p085, p086, p087, p088, p089, p090, p091, p092, p093, p094, p095, p096, p097, p098, p099, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116⟩

/-- Shared tail `IDX_W3_AN_OUTER` (`7606..7611`): sets `W3P_ACTIVE := 1`, increments `W3P_OUTER_POS := pos + 1`,
and jumps to `IDX_W3_OUTER_LOOP`. Expects `x18 = (W3Word.mk .w3Persist 0).address cfg heap`. -/
private theorem blk44_anOuter_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap pos : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hw3 : cfg.w3Mode = true) (hpos : pos < 2 ^ 63)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 pos)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_AN_OUTER)
    (h18 : s0.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t w3Words',
      Cps (bkzImage cfg) regions s0 t 6 6 ∧
      t.pc = pcAt IDX_W3_OUTER_LOOP ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (pos + 1) ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ → w ≠ ⟨.w3Persist, W3P_OUTER_POS⟩ → w3Words' w = w3Words w) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_21, r1⟩ := ex_addi (by omega) .x21 .x0 (by decide) 1
    (codeSlice_at_eq sl.p003 5 (by decide) rfl) s0 hpc0
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 1 := by rw [r1_21, MachineState.getReg_x0]; rfl
  have h1_18 : s1.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r1 .x18 (by decide)).trans h18
  obtain ⟨s2, c2, pc2, hr2, hcf2, r2⟩ := ex_w3_store_word_off (k := 0) (by omega) .x18 .x21 (by decide)
    (codeSlice_at_eq sl.p003 6 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist (w3Persist_placed 0 (by decide)) h1_18
  obtain ⟨s3, c3, pc3, m3, r3_22, r3⟩ := ex_w3_load_word_off (k := 2) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p003 7 (by decide) rfl) s2 pc2 hr2 acc .w3Persist (w3Persist_placed 2 (by decide)) ((r2 .x18).trans h1_18)
  obtain ⟨s4, c4, pc4, m4, r4_22, r4⟩ := ex_addi (by omega) .x22 .x22 (by decide) 1
    (codeSlice_at_eq sl.p003 8 (by decide) rfl) s3 pc3
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 (pos + 1) := by
    rw [r4_22, r3_22]; simp only [updateMap]; rw [ite_eq_right (by decide), show w3Words ⟨.w3Persist, 0 + 2⟩ = BitVec.ofNat 64 pos from hWPos]
    rw [show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have h4_18 : s4.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap :=
    (r4 .x18 (by decide)).trans ((r3 .x18 (by decide)).trans ((r2 .x18).trans h1_18))
  obtain ⟨s5, c5, pc5, hr5, hcf5, r5⟩ := ex_w3_store_word_off (k := 2) (by omega) .x18 .x22 (by decide)
    (codeSlice_at_eq sl.p003 9 (by decide) rfl) s4 pc4 (hr2.of_mem_eq (m4.trans m3)) acc .w3Persist (w3Persist_placed 2 (by decide)) h4_18
  obtain ⟨s6, c6, pc6, m6, r6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_OUTER_LOOP; omega)
    (codeSlice_at_eq sl.p003 10 (by decide) rfl) s5 pc5
  refine ⟨s6, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6, pc6, hr5.of_mem_eq m6,
    by simp [updateMap, W3P_ACTIVE, h1_21],
    by simp [updateMap, W3P_OUTER_POS, h4_22],
    fun w h0 h2 => by simp [updateMap, W3P_ACTIVE, W3P_OUTER_POS] at *; rw [ite_eq_right h2, ite_eq_right h0],
    fun slot hs64 => (getMem_of_mem_eq m6 _).trans ((hcf5 slot hs64).trans ((getMem_of_mem_eq (m4.trans m3) _).trans ((hcf2 slot hs64).trans (getMem_of_mem_eq m1 _)))),
    (r6 .x29).trans ((r5 .x29).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29).trans ((r1 .x29 (by decide)).trans h29))))),
    (r6 .x30).trans ((r5 .x30).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30).trans (r1 .x30 (by decide))))))⟩

/-- `blk44_afterInsert` (`IDX_W3_AFTER_INSERT = 7574..7592`):
sets `W3P_OUTER_CHANGED := 1`, `W3P_RET_FLAG := 1`, increments `W3P_OUTER_POS` iff `active = 1`,
and jumps to `REENTRY_INIT_IDX`! -/
theorem blk44_afterInsert_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap active pos : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hact : active = 1 ∨ active = 2) (hpos : pos < 2 ^ 63)
    (hWAct : w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 active)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 pos)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_AFTER_INSERT)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 20 ∧
      t.pc = pcAt REENTRY_INIT_IDX ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 1 ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 1 ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (if active = 1 then pos + 1 else pos) ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_OUTER_CHANGED⟩ → w ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ →
        w ≠ ⟨.w3Persist, W3P_OUTER_POS⟩ → w3Words' w = w3Words w) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.p000 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_addi (by omega) .x21 .x0 (by decide) 1
    (codeSlice_at_eq sl.p001 0 (by decide) rfl) s1 pc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 1 := by rw [r2_21, MachineState.getReg_x0]; rfl
  have h2_18 : s2.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r2 .x18 (by decide)).trans r1_18
  obtain ⟨s3, c3, pc3, hr3, hcf3, r3⟩ := ex_w3_store_word_off (k := 3) (by omega) .x18 .x21 (by decide)
    (codeSlice_at_eq sl.p001 1 (by decide) rfl) s2 pc2 (hreal0.of_mem_eq (m2.trans m1)) acc .w3Persist (w3Persist_placed 3 (by decide)) h2_18
  obtain ⟨s4, c4, pc4, hr4, hcf4, r4⟩ := ex_w3_store_word_off (k := 9) (by omega) .x18 .x21 (by decide)
    (codeSlice_at_eq sl.p001 2 (by decide) rfl) s3 pc3 hr3 acc .w3Persist (w3Persist_placed 9 (by decide)) ((r3 .x18).trans h2_18)
  have h4_18 : s4.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r4 .x18).trans ((r3 .x18).trans h2_18)
  obtain ⟨s5, c5, pc5, m5, r5_22, r5⟩ := ex_w3_load_word_off (k := 0) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p001 3 (by decide) rfl) s4 pc4 hr4 acc .w3Persist (w3Persist_placed 0 (by decide)) h4_18
  obtain ⟨s6, bs6, c6, hbs6, pc6, m6, r6⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_AI_OUTER; omega)
    .x22 .x21 (codeSlice_at_eq sl.p001 4 (by decide) rfl) (codeSlice_at_eq sl.p001 5 (by decide) rfl) s5 pc5
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 active := by
    rw [r5_22]; simp only [updateMap]; rw [ite_eq_right (by decide), ite_eq_right (by decide), show w3Words ⟨.w3Persist, 0 + 0⟩ = BitVec.ofNat 64 active from hWAct]
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 1 := (r5 .x21 (by decide)).trans ((r4 .x21).trans ((r3 .x21).trans h2_21))
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap :=
    (r6 .x29).trans ((r5 .x29 (by decide)).trans ((r4 .x29).trans ((r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29)))))
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 :=
    (r6 .x30).trans ((r5 .x30 (by decide)).trans ((r4 .x30).trans ((r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide))))))
  have hcf0_6 : ControlFrame s0 s6 heap := fun slot hs64 =>
    (getMem_of_mem_eq (m6.trans m5) _).trans ((hcf4 slot hs64).trans ((hcf3 slot hs64).trans (getMem_of_mem_eq (m2.trans m1) _)))
  have hcps_6 := c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 1 := (r3 .x21).trans h2_21
  rcases hact with rfl | rfl
  · have heq : ¬ (s5.getReg .x22 ≠ s5.getReg .x21) := by rw [h5_22, h5_21]; decide
    rw [ite_eq_right heq] at pc6
    have h6_18 : s6.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r6 .x18).trans ((r5 .x18 (by decide)).trans h4_18)
    obtain ⟨s7, c7, pc7, m7, r7_22, r7⟩ := ex_w3_load_word_off (k := 2) (by omega) .x22 .x18 (by decide) (by decide)
      (codeSlice_at_eq sl.p001 7 (by decide) rfl) s6 pc6 (hr4.of_mem_eq (m6.trans m5)) acc .w3Persist (w3Persist_placed 2 (by decide)) h6_18
    obtain ⟨s8, c8, pc8, m8, r8_22, r8⟩ := ex_addi (by omega) .x22 .x22 (by decide) 1
      (codeSlice_at_eq sl.p001 8 (by decide) rfl) s7 pc7
    have h8_22 : s8.getReg .x22 = BitVec.ofNat 64 (pos + 1) := by
      rw [r8_22, r7_22]; simp only [updateMap]; rw [ite_eq_right (by decide), ite_eq_right (by decide), show w3Words ⟨.w3Persist, 0 + 2⟩ = BitVec.ofNat 64 pos from hWPos]
      rw [show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    obtain ⟨s9, c9, pc9, hr9, hcf9, r9⟩ := ex_w3_store_word_off (k := 2) (by omega) .x18 .x22 (by decide)
      (codeSlice_at_eq sl.p001 9 (by decide) rfl) s8 pc8 (hr4.of_mem_eq (m8.trans (m7.trans (m6.trans m5))))
      acc .w3Persist (w3Persist_placed 2 (by decide)) ((r8 .x18 (by decide)).trans ((r7 .x18 (by decide)).trans h6_18))
    obtain ⟨s10, c10, pc10, m10, r10⟩ := ex_jal_x0 (by omega) (by unfold REENTRY_INIT_IDX; omega)
      (codeSlice_at_eq sl.p001 10 (by decide) rfl) s9 pc9
    refine ⟨s10, _, _, hcps_6.trans c7 |>.trans c8 |>.trans c9 |>.trans c10, by omega, pc10, hr9.of_mem_eq m10,
      by simp [updateMap, W3P_OUTER_CHANGED, h2_21], by simp [updateMap, W3P_RET_FLAG, h3_21],
      by simp [updateMap, W3P_OUTER_POS, h8_22],
      fun w h3 h9 h2 => by unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 2⟩ from h2), ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 9⟩ from h9), ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 3⟩ from h3)],
      hcf0_6.trans (fun slot hs64 => (getMem_of_mem_eq m10 _).trans ((hcf9 slot hs64).trans (getMem_of_mem_eq (m8.trans m7) _))),
      (r10 .x29).trans ((r9 .x29).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans h6_29))),
      (r10 .x30).trans ((r9 .x30).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans h6_30)))⟩
  · have hne : s5.getReg .x22 ≠ s5.getReg .x21 := by rw [h5_22, h5_21]; decide
    rw [ite_eq_left hne] at pc6
    obtain ⟨s7, c7, pc7, m7, r7⟩ := ex_jal_x0 (by omega) (by unfold REENTRY_INIT_IDX; omega)
      (codeSlice_at_eq sl.p001 6 (by decide) rfl) s6 pc6
    refine ⟨s7, _, _, hcps_6.trans c7, by omega, pc7, hr4.of_mem_eq (m7.trans (m6.trans m5)),
      by simp [updateMap, W3P_OUTER_CHANGED, h2_21], by simp [updateMap, W3P_RET_FLAG, h3_21],
      by unfold updateMap; rw [ite_eq_right (by unfold W3P_OUTER_POS; decide), ite_eq_right (by unfold W3P_OUTER_POS; decide)]; exact hWPos,
      fun w h3 h9 _ => by unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 9⟩ from h9), ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 3⟩ from h3)],
      hcf0_6.trans (CellControl64.of_memory m7), (r7 .x29).trans h6_29, (r7 .x30).trans h6_30⟩

/-- `blk44_afterNoImp` (`IDX_W3_AFTER_NOIMP = 7593..7611`):
sets `W3P_RET_FLAG := 0`; if `sp = 0`, sets `W3P_ACTIVE := 1`, increments `W3P_OUTER_POS`, and jumps to
`IDX_W3_OUTER_LOOP`; if `sp ≠ 0`, jumps to `IDX_W3_FRAME_STEP`! -/
theorem blk44_afterNoImp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp pos : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp : sp ≤ 2) (hpos : pos < 2 ^ 63)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 pos)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_AFTER_NOIMP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 20 ∧
      t.pc = pcAt (if sp = 0 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = 0#64 ∧
      (sp = 0 →
        w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (pos + 1) ∧
        (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ → w ≠ ⟨.w3Persist, W3P_OUTER_POS⟩ →
          w ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ → w3Words' w = w3Words w)) ∧
      (sp ≠ 0 → ∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ → w3Words' w = w3Words w) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.p002 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, hr2, hcf2, r2⟩ := ex_w3_store_word_off (k := 9) (by omega) .x18 .x0 (by decide)
    (codeSlice_at_eq sl.p003 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist (w3Persist_placed 9 (by decide)) r1_18
  have h2_18 : s2.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r2 .x18).trans r1_18
  obtain ⟨s3, c3, pc3, m3, r3_21, r3⟩ := ex_w3_load_word_off (k := 4) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p003 1 (by decide) rfl) s2 pc2 hr2 acc .w3Persist (w3Persist_placed 4 (by decide)) h2_18
  obtain ⟨s4, bs4, c4, hbs4, pc4, m4, r4⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_AN_OUTER; omega)
    .x21 .x0 (codeSlice_at_eq sl.p003 2 (by decide) rfl) (codeSlice_at_eq sl.p003 3 (by decide) rfl) s3 pc3
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 sp := by
    rw [r3_21]; simp only [updateMap]; rw [ite_eq_right (by decide), show w3Words ⟨.w3Persist, 0 + 4⟩ = BitVec.ofNat 64 sp from hWSp]
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap :=
    (r4 .x29).trans ((r3 .x29 (by decide)).trans ((r2 .x29).trans ((r1 .x29 (by decide)).trans h29)))
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 :=
    (r4 .x30).trans ((r3 .x30 (by decide)).trans ((r2 .x30).trans (r1 .x30 (by decide))))
  have hcf0_4 : ControlFrame s0 s4 heap := fun slot hs64 =>
    (getMem_of_mem_eq (m4.trans m3) _).trans ((hcf2 slot hs64).trans (getMem_of_mem_eq m1 _))
  by_cases hsp0 : sp = 0
  · subst hsp0
    have heq : ¬ (s3.getReg .x21 ≠ s3.getReg .x0) := by rw [h3_21, MachineState.getReg_x0]; decide
    rw [ite_eq_right heq] at pc4
    obtain ⟨t, w3W', hcT, hpcT, hrT, hA, hP, hO, hcfT, h29T, h30T⟩ :=
      blk44_anOuter_at hw3 hpos (by unfold updateMap; rw [ite_eq_right (by unfold W3P_OUTER_POS; decide)]; exact hWPos) acc s4 pc4
        ((r4 .x18).trans ((r3 .x18 (by decide)).trans h2_18)) h4_29 (hr2.of_mem_eq (m4.trans m3))
    refine ⟨t, _, w3W', c1.trans c2 |>.trans c3 |>.trans c4 |>.trans hcT, by omega, hpcT, hrT,
      by rw [hO _ (by decide) (by decide)]; simp [updateMap, W3P_RET_FLAG, MachineState.getReg_x0],
      fun _ => ⟨hA, hP, fun w h0 h2 h9 => by rw [hO w h0 h2]; unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 9⟩ from h9)]⟩,
      fun h => absurd rfl h, hcf0_4.trans hcfT, h29T, h30T.trans h4_30⟩
  · have hne : s3.getReg .x21 ≠ s3.getReg .x0 := by
      rw [h3_21, MachineState.getReg_x0]
      have : sp = 1 ∨ sp = 2 := by omega
      rcases this with rfl | rfl <;> decide
    rw [ite_eq_left hne] at pc4
    obtain ⟨s5, c5, pc5, m5, r5⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_FRAME_STEP; omega)
      (codeSlice_at_eq sl.p003 4 (by decide) rfl) s4 pc4
    refine ⟨s5, _, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5, by omega,
      by rw [ite_eq_right hsp0]; exact pc5, hr2.of_mem_eq (m5.trans (m4.trans m3)),
      by simp [updateMap, W3P_RET_FLAG, MachineState.getReg_x0],
      fun h => absurd h hsp0,
      fun _ w h9 => by unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 9⟩ from h9)],
      hcf0_4.trans (CellControl64.of_memory m5), (r5 .x29).trans h4_29, (r5 .x30).trans h4_30⟩

/-- `blk44_subResume` (`IDX_W3_SUB_RESUME = 7612..7631`):
after LLL re-entry with `W3P_ACTIVE = 2`, if `rep = true` (`W3P_SUB_MODE = 1`), re-launches the same leaf
at `IDX_W3_W3_LS_DIRECT`; else if `sp = 0`, jumps to `IDX_W3_OUTER_LOOP` (advancing `pos`); else jumps to `IDX_W3_FRAME_STEP`! -/
theorem blk44_subResume_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp pos subBase subStop : Nat} {inDual rep : Bool}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp : sp ≤ 2) (hpos : pos < 2 ^ 63)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 pos)
    (hWInD : w3Words ⟨.w3Persist, W3P_IN_DUAL⟩ = BitVec.ofNat 64 (if inDual then 1 else 0))
    (hWRep : w3Words ⟨.w3Persist, W3P_SUB_MODE⟩ = BitVec.ofNat 64 (if rep then 1 else 0))
    (hWSB : w3Words ⟨.w3Persist, W3P_SUB_BASE⟩ = BitVec.ofNat 64 subBase)
    (hWSS : w3Words ⟨.w3Persist, W3P_SUB_STOP⟩ = BitVec.ofNat 64 subStop)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_SUB_RESUME)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 24 ∧
      t.pc = pcAt (if rep then IDX_W3_W3_LS_DIRECT else if sp = 0 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      (rep = true →
        w3Words' = w3Words ∧
        t.getReg .x21 = BitVec.ofNat 64 subBase ∧
        t.getReg .x22 = BitVec.ofNat 64 subStop ∧
        t.getReg .x23 = BitVec.ofNat 64 (if inDual then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      (rep = false → sp = 0 →
        w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (pos + 1) ∧
        (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ → w ≠ ⟨.w3Persist, W3P_OUTER_POS⟩ → w3Words' w = w3Words w)) ∧
      (rep = false → sp ≠ 0 → w3Words' = w3Words) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.p004 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word_off (k := 6) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p005 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist (w3Persist_placed 6 (by decide)) r1_18
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_SR_CHECK_SP; omega)
    .x21 .x0 (codeSlice_at_eq sl.p005 1 (by decide) rfl) (codeSlice_at_eq sl.p005 2 (by decide) rfl) s2 pc2
  have hm03 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have h3_18 : s3.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap := (r3 .x18).trans ((r2 .x18 (by decide)).trans r1_18)
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
  cases hrep : rep with
  | true =>
    have hne : s2.getReg .x21 ≠ s2.getReg .x0 := by rw [r2_21, show w3Words ⟨.w3Persist, 0 + 6⟩ = BitVec.ofNat 64 (if rep then 1 else 0) from hWRep, hrep, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_21, r4⟩ := ex_w3_load_word_off (k := 7) (by omega) .x21 .x18 (by decide) (by decide)
      (codeSlice_at_eq sl.p005 3 (by decide) rfl) s3 pc3 (hreal0.of_mem_eq hm03) acc .w3Persist (w3Persist_placed 7 (by decide)) h3_18
    obtain ⟨s5, c5, pc5, m5, r5_22, r5⟩ := ex_w3_load_word_off (k := 8) (by omega) .x22 .x18 (by decide) (by decide)
      (codeSlice_at_eq sl.p005 4 (by decide) rfl) s4 pc4 (hreal0.of_mem_eq (m4.trans hm03)) acc .w3Persist (w3Persist_placed 8 (by decide)) ((r4 .x18 (by decide)).trans h3_18)
    obtain ⟨s6, c6, pc6, m6, r6_23, r6⟩ := ex_w3_load_word_off (k := 5) (by omega) .x23 .x18 (by decide) (by decide)
      (codeSlice_at_eq sl.p005 5 (by decide) rfl) s5 pc5 (hreal0.of_mem_eq (m5.trans (m4.trans hm03))) acc .w3Persist (w3Persist_placed 5 (by decide)) ((r5 .x18 (by decide)).trans ((r4 .x18 (by decide)).trans h3_18))
    obtain ⟨s7, c7, pc7, m7, r7_24, r7⟩ := ex_addi (by omega) .x24 .x0 (by decide) 1
      (codeSlice_at_eq sl.p005 6 (by decide) rfl) s6 pc6
    obtain ⟨s8, c8, pc8, m8, r8⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_W3_LS_DIRECT; omega)
      (codeSlice_at_eq sl.p005 7 (by decide) rfl) s7 pc7
    have hm08 : s8.mem = s0.mem := m8.trans (m7.trans (m6.trans (m5.trans (m4.trans hm03))))
    refine ⟨s8, _, w3Words, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8,
      by omega, pc8, hreal0.of_mem_eq hm08,
      fun _ => ⟨rfl,
        (r8 .x21).trans ((r7 .x21 (by decide)).trans ((r6 .x21 (by decide)).trans ((r5 .x21 (by decide)).trans (r4_21.trans hWSB)))),
        (r8 .x22).trans ((r7 .x22 (by decide)).trans ((r6 .x22 (by decide)).trans (r5_22.trans hWSS))),
        (r8 .x23).trans ((r7 .x23 (by decide)).trans (r6_23.trans hWInD)),
        by rw [(r8 .x24).trans r7_24, MachineState.getReg_x0]; rfl⟩,
      (fun h => by cases h), (fun h => by cases h), CellControl64.of_memory hm08,
      (r8 .x29).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29)))),
      (r8 .x30).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30))))⟩
  | false =>
    have heq : ¬ (s2.getReg .x21 ≠ s2.getReg .x0) := by rw [r2_21, show w3Words ⟨.w3Persist, 0 + 6⟩ = BitVec.ofNat 64 (if rep then 1 else 0) from hWRep, hrep, MachineState.getReg_x0]; decide
    rw [ite_eq_right heq] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_21, r4⟩ := ex_w3_load_word_off (k := 4) (by omega) .x21 .x18 (by decide) (by decide)
      (codeSlice_at_eq sl.p005 8 (by decide) rfl) s3 pc3 (hreal0.of_mem_eq hm03) acc .w3Persist (w3Persist_placed 4 (by decide)) h3_18
    obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_AN_OUTER; omega)
      .x21 .x0 (codeSlice_at_eq sl.p005 9 (by decide) rfl) (codeSlice_at_eq sl.p005 10 (by decide) rfl) s4 pc4
    have hm05 : s5.mem = s0.mem := m5.trans (m4.trans hm03)
    have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 sp := r4_21.trans hWSp
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (r5 .x29).trans ((r4 .x29 (by decide)).trans h3_29)
    have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (r5 .x30).trans ((r4 .x30 (by decide)).trans h3_30)
    by_cases hsp0 : sp = 0
    · subst hsp0
      have heq0 : ¬ (s4.getReg .x21 ≠ s4.getReg .x0) := by rw [h4_21, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq0] at pc5
      obtain ⟨t, w3W', hcT, hpcT, hrT, hA, hP, hO, hcfT, h29T, h30T⟩ :=
        blk44_anOuter_at hw3 hpos hWPos acc s5 pc5 ((r5 .x18).trans ((r4 .x18 (by decide)).trans h3_18)) h5_29 (hreal0.of_mem_eq hm05)
      refine ⟨t, _, w3W', c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans hcT, by omega, hpcT, hrT,
        (fun h => by cases h), fun _ _ => ⟨hA, hP, hO⟩, fun _ h => absurd rfl h,
        (CellControl64.of_memory hm05).trans hcfT, h29T, h30T.trans h5_30⟩
    · have hne0 : s4.getReg .x21 ≠ s4.getReg .x0 := by
        rw [h4_21, MachineState.getReg_x0]
        have : sp = 1 ∨ sp = 2 := by omega
        rcases this with rfl | rfl <;> decide
      rw [ite_eq_left hne0] at pc5
      obtain ⟨s6, c6, pc6, m6, r6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_FRAME_STEP; omega)
        (codeSlice_at_eq sl.p005 11 (by decide) rfl) s5 pc5
      refine ⟨s6, _, w3Words, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6, by omega,
        by rw [ite_eq_right hsp0]; exact pc6, hreal0.of_mem_eq (m6.trans hm05),
        (fun h => by cases h), fun _ h => absurd h hsp0, fun _ _ => rfl,
        CellControl64.of_memory (m6.trans hm05), (r6 .x29).trans h5_29, (r6 .x30).trans h5_30⟩

/-- `blk44_afterFinal` (`IDX_W3_FS_AFTER_FINAL = 8494..8530`):
if `lastChanged ∧ fr.rep = 1`, restarts the frame at `IDX_W3_FRAME_START`; else jumps to `IDX_W3_FRAME_POP`! -/
theorem blk44_afterFinal_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp : Nat} (fr : W3Frame) {lastChanged : Bool}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hrep : fr.rep = 0 ∨ fr.rep = 1)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWLC : w3Words ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastChanged then 1 else 0))
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_FS_AFTER_FINAL)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs,
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 40 ∧
      t.pc = pcAt (if lastChanged ∧ fr.rep = 1 then IDX_W3_FRAME_START else IDX_W3_FRAME_POP) ∧
      t.mem = s0.mem ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  obtain ⟨s1, c1, pc1, m1, r1_19, r1⟩ := ex_loadWordAddrConst (by omega) .x19 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 9 (w3Persist_lt hcfg 9 (by decide)) sl.p109 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word (by omega) .x21 .x19 (by decide)
    (codeSlice_at_eq sl.p110 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc ⟨.w3Persist, W3P_RET_FLAG⟩ (w3Persist_placed 9 (by decide)) r1_19
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_FRAME_POP; omega)
    .x21 .x0 (codeSlice_at_eq sl.p110 1 (by decide) rfl) (codeSlice_at_eq sl.p110 2 (by decide) rfl) s2 pc2
  have hm03 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
  cases hlc : lastChanged with
  | false =>
    have heq : ¬ (s2.getReg .x21 ≠ s2.getReg .x0) := by rw [r2_21, hWLC, hlc, MachineState.getReg_x0]; decide
    rw [ite_eq_right heq] at pc3
    exact ⟨s3, _, c1.trans c2 |>.trans c3, by omega, by simp [pc3], hm03, h3_29, h3_30⟩
  | true =>
    have hne : s2.getReg .x21 ≠ s2.getReg .x0 := by rw [r2_21, hWLC, hlc, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_18, r4⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
      sl.p111 sl.p112 sl.p113 s3 pc3 h3_29 (hreal0.of_mem_eq hm03) acc hWSp
    obtain ⟨s5, c5, pc5, m5, r5_22, r5⟩ := ex_w3_load_word_off (k := 7) (by omega) .x22 .x18 (by decide) (by decide)
      (codeSlice_at_eq sl.p114 0 (by decide) rfl) s4 pc4 (hreal0.of_mem_eq (m4.trans hm03)) acc .w3Persist
      (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE, W3P_FRAME_STRIDE]; omega)) r4_18
    obtain ⟨s6, bs6, c6, hbs6, pc6, m6, r6⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_FRAME_POP; omega)
      .x22 .x0 (codeSlice_at_eq sl.p114 1 (by decide) rfl) (codeSlice_at_eq sl.p114 2 (by decide) rfl) s5 pc5
    have hm06 : s6.mem = s0.mem := m6.trans (m5.trans (m4.trans hm03))
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (r6 .x29).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide) (by decide) (by decide)).trans h3_29))
    have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (r6 .x30).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide) (by decide) (by decide)).trans h3_30))
    have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 fr.rep := r5_22.trans hFr.2.2.2.2.2.2.2
    rcases hrep with hr0 | hr1
    · have heq0 : ¬ (s5.getReg .x22 ≠ s5.getReg .x0) := by rw [h5_22, hr0, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq0] at pc6
      exact ⟨s6, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6, by omega, by simp [hr0, pc6], hm06, h6_29, h6_30⟩
    · have hne0 : s5.getReg .x22 ≠ s5.getReg .x0 := by rw [h5_22, hr1, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne0] at pc6
      obtain ⟨s7, c7, pc7, m7, r7⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_FRAME_START; omega)
        (codeSlice_at_eq sl.p114 3 (by decide) rfl) s6 pc6
      exact ⟨s7, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7, by omega,
        by simp [hr1, pc7], m7.trans hm06, (r7 .x29).trans h6_29, (r7 .x30).trans h6_30⟩

/-- `blk44_framePop` (`IDX_W3_FRAME_POP = 8531..8544`):
decrements `W3P_SP := sp - 1`; if `sp = 1` (now `0`), runs `blk44_anOuter_at` (`W3P_ACTIVE := 1`, `pos += 1`,
`IDX_W3_OUTER_LOOP`); if `sp = 2` (now `1`), jumps to `IDX_W3_FRAME_STEP`! -/
theorem blk44_framePop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp pos : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hpos : pos < 2 ^ 63)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 pos)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_FRAME_POP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 24 ∧
      t.pc = pcAt (if sp = 1 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 (sp - 1) ∧
      (sp = 1 →
        w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (pos + 1) ∧
        (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_SP⟩ → w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ →
          w ≠ ⟨.w3Persist, W3P_OUTER_POS⟩ → w3Words' w = w3Words w)) ∧
      (sp ≠ 1 → ∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_SP⟩ → w3Words' w = w3Words w) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 0 (w3Persist_lt hcfg 0 (by decide)) sl.p115 s0 hpc0 h29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word_off (k := 4) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p116 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist (w3Persist_placed 4 (by decide)) r1_18
  obtain ⟨s3, c3, pc3, m3, r3_21, r3⟩ := ex_addi (by omega) .x21 .x21 (by decide) (-1)
    (codeSlice_at_eq sl.p116 1 (by decide) rfl) s2 pc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (sp - 1) := by
    rw [r3_21, r2_21, show w3Words ⟨.w3Persist, 0 + 4⟩ = BitVec.ofNat 64 sp from hWSp]; exact bv_sub_one hsp1 (by omega)
  have h3_18 : s3.getReg .x18 = (W3Word.mk .w3Persist 0).address cfg heap :=
    (r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans r1_18)
  obtain ⟨s4, c4, pc4, hr4, hcf4, r4⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x21 (by decide)
    (codeSlice_at_eq sl.p116 2 (by decide) rfl) s3 pc3 (hreal0.of_mem_eq (m3.trans (m2.trans m1))) acc .w3Persist (w3Persist_placed 4 (by decide)) h3_18
  obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_AN_OUTER; omega)
    .x21 .x0 (codeSlice_at_eq sl.p116 3 (by decide) rfl) (codeSlice_at_eq sl.p116 4 (by decide) rfl) s4 pc4
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 (sp - 1) := (r4 .x21).trans h3_21
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap :=
    (r5 .x29).trans ((r4 .x29).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))))
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 :=
    (r5 .x30).trans ((r4 .x30).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))))
  have hcf0_5 : ControlFrame s0 s5 heap := fun slot hs64 =>
    (getMem_of_mem_eq m5 _).trans ((hcf4 slot hs64).trans (getMem_of_mem_eq (m3.trans (m2.trans m1)) _))
  by_cases hsp_eq1 : sp = 1
  · subst hsp_eq1
    have heq : ¬ (s4.getReg .x21 ≠ s4.getReg .x0) := by rw [h4_21, MachineState.getReg_x0]; decide
    rw [ite_eq_right heq] at pc5
    obtain ⟨t, w3W', hcT, hpcT, hrT, hA, hP, hO, hcfT, h29T, h30T⟩ :=
      blk44_anOuter_at hw3 hpos (by unfold updateMap; rw [ite_eq_right (by unfold W3P_OUTER_POS; decide)]; exact hWPos) acc s5 pc5
        ((r5 .x18).trans ((r4 .x18).trans h3_18)) h5_29 (hr4.of_mem_eq m5)
    refine ⟨t, _, w3W', c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans hcT, by omega, hpcT, hrT,
      by rw [hO _ (by decide) (by decide)]; simp [updateMap, W3P_SP, h3_21],
      fun _ => ⟨hA, hP, fun w h4 h0 h2 => by rw [hO w h0 h2]; unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 4⟩ from h4)]⟩,
      fun h => absurd rfl h, hcf0_5.trans hcfT, h29T, h30T.trans h5_30⟩
  · have hsp_eq2 : sp = 2 := by omega
    subst hsp_eq2
    have hne : s4.getReg .x21 ≠ s4.getReg .x0 := by rw [h4_21, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne] at pc5
    obtain ⟨s6, c6, pc6, m6, r6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_FRAME_STEP; omega)
      (codeSlice_at_eq sl.p116 5 (by decide) rfl) s5 pc5
    refine ⟨s6, _, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6, by omega,
      by simp [pc6], hr4.of_mem_eq (m6.trans m5),
      by simp [updateMap, W3P_SP, h3_21], fun h => by omega,
      fun _ w h4 => by unfold updateMap; rw [ite_eq_right (show w ≠ ⟨.w3Persist, 0 + 4⟩ from h4)],
      hcf0_5.trans (CellControl64.of_memory m6), (r6 .x29).trans h5_29, (r6 .x30).trans h5_30⟩

/-- Helper for the 3 boundary-determinant drop checks in `blk44_frameStep`:
given `x18 = det[detIdx].pointer` and `x22 = sdIdx`, loads `w3SavedDet[sdIdx]`, runs
`det[detIdx] - w3SavedDet[sdIdx] → wide[0]`, tests `isNegativeX20`:
jumps to `IDX_W3_FRAME_START` if `det[detIdx] < savedDet[sdIdx]`, else falls through to `start + 41`! -/
private theorem ex_w3_det_lt_savedDet {cfg : BkzConfig} {regions : Option MemoryRegions}
    {start heap L detIdx sdIdx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hb : start + 42 < 2 ^ 18)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hDetIdx : detIdx ≤ 1024) (hSdIdx : sdIdx < 6)
    (hLiveSd : w3Live ⟨.w3SavedDet, sdIdx⟩)
    (hDetB : (cells (.base ⟨.determinant, detIdx⟩)).natAbs < 2 ^ (32 * L))
    (hSdB : (w3Cells ⟨.w3SavedDet, sdIdx⟩).natAbs < 2 ^ (32 * L))
    (hP2 : CodeSlice (bkzImage cfg) start (loadCellPtrReg .x19 .x22 (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg)))
    (hP3 : CodeSlice (bkzImage cfg) (start + 15) (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0))
    (hSub : ((bkzImage cfg).code[start + 23]?).bind decodeInstruction = some (.base (.JAL .x1 (jalOff (start + 23) LEAF_SUB))))
    (hP4 : CodeSlice (bkzImage cfg) (start + 24) (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0))
    (hNeg : CodeSlice (bkzImage cfg) (start + 32) isNegativeX20)
    (hBeq : ((bkzImage cfg).code[start + 39]?).bind decodeInstruction = some (.base (.BEQ .x2 .x0 8)))
    (hJal : ((bkzImage cfg).code[start + 40]?).bind decodeInstruction = some (.base (.JAL .x0 (jalOff (start + 40) IDX_W3_FRAME_START))))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt start)
    (h18 : s0.getReg .x18 = (Cell.mk .determinant detIdx).pointer heap)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 sdIdx)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs bc cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ 30 * L + 140 ∧ bc ≤ 30 * L + 140 ∧
      t.pc = pcAt (if cells (.base ⟨.determinant, detIdx⟩) < w3Cells ⟨.w3SavedDet, sdIdx⟩ then IDX_W3_FRAME_START else start + 41) ∧
      W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words ∧
      BaseNonWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hL_wide : L + 1 ≤ Kind.wide.capacity := by
    have h1 := detLimbBound_le_35137 hcfg.2.1; change L + 1 ≤ 18022400; omega
  obtain ⟨s2, c2, pc2, m2, r2_19, r2⟩ := ex_loadCellPtrReg (by omega) .x19 .x22
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (W3CellKind.w3SavedDet.base cfg) (W3CellKind.w3SavedDet.stride cfg) (w3SavedDet_base_lt hcfg) (w3SavedDet_stride_lt hcfg)
    hP2 s0 hpc0 h29 h22
  obtain ⟨s3, c3, pc3, m3, r3_20, r3⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
    Kind.wide.base Kind.wide.stride 0 (by decide) hP3 s2 pc2 ((r2 .x29 (by decide) (by decide)).trans h29)
  have hm03 : s3.mem = s0.mem := m3.trans m2
  have hreal3 := hreal0.of_mem_eq hm03
  have hlen1 : Digit32Cell.usedLength s3 ((Cell.mk .determinant detIdx).pointer heap) ≤ L :=
    hreal3.usedLength_le_base ⟨.determinant, detIdx⟩ (det_placed_of_le hDetIdx) hLpos hDetB
  have hlen2 : Digit32Cell.usedLength s3 ((W3Cell.mk .w3SavedDet sdIdx).pointer cfg heap) ≤ L :=
    hreal3.usedLength_le_w3 ⟨.w3SavedDet, sdIdx⟩ (by change sdIdx < 6; omega) hLiveSd hLpos hSdB
  have hmaxL : max (Digit32Cell.usedLength s3 ((Cell.mk .determinant detIdx).pointer heap))
      (Digit32Cell.usedLength s3 ((W3Cell.mk .w3SavedDet sdIdx).pointer cfg heap)) + 1 ≤ L + 1 := by omega
  obtain ⟨s4, cy4, hres4, hcb4⟩ := w3_call_add_sub true (by omega) hSub s3 pc3 hreal3 acc
    (.bkz (.base ⟨.determinant, detIdx⟩)) (.w3 ⟨.w3SavedDet, sdIdx⟩) (.bkz (.base ⟨.wide, 0⟩))
    (det_placed_of_le hDetIdx) trivial (by change sdIdx < 6; omega) hLiveSd (wide_placed_of_lt (by decide))
    (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (by intro h; cases h)
    ((r3 .x18 (by decide)).trans ((r2 .x18 (by decide) (by decide)).trans h18))
    ((r3 .x19 (by decide)).trans r2_19) r3_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres4.registers .x29 (Or.inl rfl)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide) (by decide)).trans h29))
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 :=
    (hres4.registers .x30 (Or.inr rfl)).trans ((r3 .x30 (by decide)).trans (r2 .x30 (by decide) (by decide)))
  obtain ⟨s5, c5, pc5, m5, r5_20, r5⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
    Kind.wide.base Kind.wide.stride 0 (by decide) hP4 s4 hres4.pc h4_29
  obtain ⟨s6, c6, pc6, m6, r6_2, r6⟩ := ex_w3_isNeg_x20 (by omega) hNeg s5 pc5
    (hres4.realizes.of_mem_eq m5) acc (.base ⟨.wide, 0⟩) (wide_placed_of_lt (by decide)) trivial r5_20
  obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7⟩ := ex_beq_jal (by omega) (by unfold IDX_W3_FRAME_START; omega)
    .x2 .x0 hBeq hJal s6 pc6
  have hw0_val : updateBkzCells cells (.bkz (.base ⟨.wide, 0⟩))
      (w3CellVal cells w3Cells (.bkz (.base ⟨.determinant, detIdx⟩)) - w3CellVal cells w3Cells (.w3 ⟨.w3SavedDet, sdIdx⟩))
      (.base ⟨.wide, 0⟩) = cells (.base ⟨.determinant, detIdx⟩) - w3Cells ⟨.w3SavedDet, sdIdx⟩ := by
    simp [updateBkzCells, updateMap, w3CellVal]
  have hpc7' : s7.pc = pcAt (if cells (.base ⟨.determinant, detIdx⟩) < w3Cells ⟨.w3SavedDet, sdIdx⟩ then IDX_W3_FRAME_START else start + 41) := by
    rw [pc7, r6_2]; simp only [↓reduceIte]; rw [hw0_val, MachineState.getReg_x0]
    by_cases hlt : cells (.base ⟨.determinant, detIdx⟩) < w3Cells ⟨.w3SavedDet, sdIdx⟩
    · have hneg : cells (.base ⟨.determinant, detIdx⟩) - w3Cells ⟨.w3SavedDet, sdIdx⟩ < 0 := by omega
      rw [ite_eq_left hneg, ite_eq_right (by decide : ¬ ((1 : Word) = 0#64)), ite_eq_left hlt]
    · have hnn : ¬ (cells (.base ⟨.determinant, detIdx⟩) - w3Cells ⟨.w3SavedDet, sdIdx⟩ < 0) := by omega
      rw [ite_eq_right hnn, ite_eq_left (by rfl : (0 : Word) = 0#64), ite_eq_right hlt]
  have hreal7 := hres4.realizes.of_mem_eq (m7.trans (m6.trans m5))
  have hw3_eq : ∀ v : Int, updateW3Cells w3Cells (.bkz (.base ⟨.wide, 0⟩)) v = w3Cells := fun _ => rfl
  rw [hw3_eq] at hreal7
  have hbd : cy4 ≤ 28 * L + 85 := by dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcb4; omega
  refine ⟨s7, _, _, _, c2.trans c3 |>.trans hres4.execution |>.trans c5 |>.trans c6 |>.trans c7,
    by omega, by omega, hpc7', hreal7,
    fun c hnw => by
      have hne : AnyCell.base c ≠ .base ⟨.wide, 0⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
      simp [updateBkzCells, updateMap, hne],
    fun c => by simp [updateBkzCells, updateMap],
    fun slot hs64 => (getMem_of_mem_eq (m7.trans (m6.trans m5)) _).trans ((hres4.controls slot hs64).trans (getMem_of_mem_eq hm03 _)),
    (r7 .x29).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans h4_29)),
    (r7 .x30).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans h4_30))⟩

/-- `blk44_frameStep_phase4` (`7632..7657`): when `fr.phase = 4`, jumps immediately to `IDX_W3_FS_AFTER_FINAL`! -/
theorem blk44_frameStep_phase4_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hph4 : fr.phase = 4)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_FRAME_STEP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs,
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 28 ∧
      t.pc = pcAt IDX_W3_FS_AFTER_FINAL ∧
      t.mem = s0.mem ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
    sl.p006 sl.p007 sl.p008 s0 hpc0 h29 hreal0 acc hWSp
  obtain ⟨s2, c2, pc2, m2, r2_24, r2⟩ := ex_w3_load_word_off (k := 4) (by omega) .x24 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p009 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist
    (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE, W3P_FRAME_STRIDE]; omega)) r1_18
  obtain ⟨s3, c3, pc3, m3, r3_25, r3⟩ := ex_addi (by omega) .x25 .x0 (by decide) 4
    (codeSlice_at_eq sl.p009 1 (by decide) rfl) s2 pc2
  obtain ⟨s4, bs4, c4, hbs4, pc4, m4, r4⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_FS_AFTER_FINAL; omega)
    .x24 .x25 (codeSlice_at_eq sl.p009 2 (by decide) rfl) (codeSlice_at_eq sl.p009 3 (by decide) rfl) s3 pc3
  have h3_24 : s3.getReg .x24 = BitVec.ofNat 64 4 := by
    rw [r3 .x24 (by decide), r2_24, hFr.2.2.2.2.1, hph4]
  have h3_25 : s3.getReg .x25 = BitVec.ofNat 64 4 := by rw [r3_25, MachineState.getReg_x0]; rfl
  have heq : ¬ (s3.getReg .x24 ≠ s3.getReg .x25) := by rw [h3_24, h3_25]; decide
  rw [ite_eq_right heq] at pc4
  exact ⟨s4, _, c1.trans c2 |>.trans c3 |>.trans c4, by omega, pc4, m4.trans (m3.trans (m2.trans m1)),
    (r4 .x29).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide) (by decide)).trans h29))),
    (r4 .x30).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide) (by decide) (by decide))))⟩

/-- `blk44_frameStep_boundary` (`7632..7859`, `fr.phase < 4`):
checks whether ANY of the 3 boundary determinants (`det[base]`, `det[cut]`, `det[stop]`) strictly dropped
below `w3SavedDet[3*(sp-1) + {0, 1, 2}]`:
- If ANY dropped: jumps to `IDX_W3_FRAME_START` (`7389`);
- Else (all 3 `≥` saved): lands at PC `7859` (ready for `blk44_phase{0,1,2,3}_at`)! -/
theorem blk44_frameStep_boundary_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap L sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hph : fr.phase < 4)
    (hmode : fr.mode = 0 ∨ fr.mode = 1) (hb1 : fr.b1 < fr.stop - fr.base) (hstop : fr.stop ≤ 1024)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (hLiveSd0 : w3Live ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩)
    (hLiveSd1 : w3Live ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩)
    (hLiveSd2 : w3Live ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩)
    (hDetBase : (cells (.base ⟨.determinant, fr.base⟩)).natAbs < 2 ^ (32 * L))
    (hDetCut : (cells (.base ⟨.determinant, if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1⟩)).natAbs < 2 ^ (32 * L))
    (hDetStop : (cells (.base ⟨.determinant, fr.stop⟩)).natAbs < 2 ^ (32 * L))
    (hSdBase : (w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩).natAbs < 2 ^ (32 * L))
    (hSdCut : (w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩).natAbs < 2 ^ (32 * L))
    (hSdStop : (w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩).natAbs < 2 ^ (32 * L))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_FRAME_STEP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let cut := if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1
    let sd0 := 3 * (sp - 1)
    let dropped : Bool :=
      decide (cells (.base ⟨.determinant, fr.base⟩) < w3Cells ⟨.w3SavedDet, sd0 + 0⟩) ||
      decide (cells (.base ⟨.determinant, cut⟩) < w3Cells ⟨.w3SavedDet, sd0 + 1⟩) ||
      decide (cells (.base ⟨.determinant, fr.stop⟩) < w3Cells ⟨.w3SavedDet, sd0 + 2⟩)
    ∃ t bs bc cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ 95 * L + 600 ∧ bc ≤ 95 * L + 600 ∧
      t.pc = pcAt (if dropped then IDX_W3_FRAME_START else 7859) ∧
      W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words ∧
      BaseNonWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  intro cut sd0 dropped
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hcut_le : cut ≤ 1024 := by dsimp [cut]; split_ifs <;> omega
  -- `7632..7657`: phase ≠ 4 falls through to `7658`
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
    sl.p006 sl.p007 sl.p008 s0 hpc0 h29 hreal0 acc hWSp
  obtain ⟨s2, c2, pc2, m2, r2_24, r2⟩ := ex_w3_load_word_off (k := 4) (by omega) .x24 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p009 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist
    (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE, W3P_FRAME_STRIDE]; omega)) r1_18
  obtain ⟨s3, c3, pc3, m3, r3_25, r3⟩ := ex_addi (by omega) .x25 .x0 (by decide) 4
    (codeSlice_at_eq sl.p009 1 (by decide) rfl) s2 pc2
  obtain ⟨s4, bs4, c4, hbs4, pc4, m4, r4⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_FS_AFTER_FINAL; omega)
    .x24 .x25 (codeSlice_at_eq sl.p009 2 (by decide) rfl) (codeSlice_at_eq sl.p009 3 (by decide) rfl) s3 pc3
  have h3_24 : s3.getReg .x24 = BitVec.ofNat 64 fr.phase := by rw [r3 .x24 (by decide), r2_24, hFr.2.2.2.2.1]
  have h3_25 : s3.getReg .x25 = BitVec.ofNat 64 4 := by rw [r3_25, MachineState.getReg_x0]; rfl
  have hne4 : s3.getReg .x24 ≠ s3.getReg .x25 := by
    rw [h3_24, h3_25]; have : fr.phase = 0 ∨ fr.phase = 1 ∨ fr.phase = 2 ∨ fr.phase = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  rw [ite_eq_left hne4] at pc4
  have hm04 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
  have h4_18 : s4.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap :=
    (r4 .x18).trans ((r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans r1_18))
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap :=
    (r4 .x29).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide) (by decide)).trans h29)))
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 :=
    (r4 .x30).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide) (by decide) (by decide))))
  -- `7658..7683`: compute `sd0 = 3*(sp-1)` → `SLOT_W3_TMP2`, `base → TMP0`, `stop → TMP1`, `cut → W3_I`, `x21 := base`
  obtain ⟨s5, c5, pc5, m5, r5_19, r5⟩ := ex_loadWordAddrConst (by omega) .x19 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 4 (w3Persist_lt hcfg 4 (by decide)) sl.p010 s4 pc4 h4_29
  obtain ⟨s6, c6, pc6, m6, r6_21, r6⟩ := ex_w3_load_word (by omega) .x21 .x19 (by decide)
    (codeSlice_at_eq sl.p011 0 (by decide) rfl) s5 pc5 (hreal0.of_mem_eq (m5.trans hm04)) acc ⟨.w3Persist, W3P_SP⟩ (w3Persist_placed 4 (by decide)) r5_19
  obtain ⟨s7, c7, pc7, m7, r7_21, r7⟩ := ex_addi (by omega) .x21 .x21 (by decide) (-1) (codeSlice_at_eq sl.p011 1 (by decide) rfl) s6 pc6
  have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 (sp - 1) := by rw [r7_21, r6_21, hWSp]; exact bv_sub_one hsp1 (by omega)
  obtain ⟨s8, c8, pc8, m8, r8_22, r8⟩ := ex_add (by omega) .x22 .x21 .x21 (by decide) (codeSlice_at_eq sl.p011 2 (by decide) rfl) s7 pc7
  obtain ⟨s9, c9, pc9, m9, r9_21, r9⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide) (codeSlice_at_eq sl.p011 3 (by decide) rfl) s8 pc8
  have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 sd0 := by
    rw [r9_21, r8 .x21 (by decide), r8_22, h7_21, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp [sd0]; omega)
  have h9_18 : s9.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap :=
    (r9 .x18 (by decide)).trans ((r8 .x18 (by decide)).trans ((r7 .x18 (by decide)).trans ((r6 .x18 (by decide)).trans ((r5 .x18 (by decide)).trans h4_18))))
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap :=
    (r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans h4_29))))
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 :=
    (r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans h4_30))))
  have hm4_9 : s9.mem = s4.mem := m9.trans (m8.trans (m7.trans (m6.trans m5)))
  obtain ⟨s10, c10, pc10, hr10, hSd0_10, hsl10, r10⟩ := ex_w3_store_slot (slot := SLOT_W3_TMP2) (by omega) .x21
    (by unfold SLOT_W3_TMP2; decide) (codeSlice_at_eq sl.p011 4 (by decide) rfl) s9 pc9 h9_29 (hreal0.of_mem_eq (hm4_9.trans hm04)) acc
  obtain ⟨s11, c11, pc11, m11, r11_21, r11⟩ := ex_w3_load_word_off (k := 1) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p011 5 (by decide) rfl) s10 pc10 hr10 acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) ((r10 .x18).trans h9_18)
  obtain ⟨s12, c12, pc12, m12, r12_22, r12⟩ := ex_w3_load_word_off (k := 2) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p011 6 (by decide) rfl) s11 pc11 (hr10.of_mem_eq m11) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) ((r11 .x18 (by decide)).trans ((r10 .x18).trans h9_18))
  obtain ⟨s13, c13, pc13, m13, r13_23, r13⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p011 7 (by decide) rfl) s12 pc12 (hr10.of_mem_eq (m12.trans m11)) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) ((r12 .x18 (by decide)).trans ((r11 .x18 (by decide)).trans ((r10 .x18).trans h9_18)))
  obtain ⟨s14, c14, pc14, m14, r14_24, r14⟩ := ex_w3_load_word_off (k := 0) (by omega) .x24 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p011 8 (by decide) rfl) s13 pc13 (hr10.of_mem_eq (m13.trans (m12.trans m11))) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) ((r13 .x18 (by decide)).trans ((r12 .x18 (by decide)).trans ((r11 .x18 (by decide)).trans ((r10 .x18).trans h9_18))))
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap :=
    (r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans ((r10 .x29).trans h9_29))))
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 :=
    (r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide)).trans ((r10 .x30).trans h9_30))))
  have h14_21 : s14.getReg .x21 = BitVec.ofNat 64 fr.base :=
    (r14 .x21 (by decide)).trans ((r13 .x21 (by decide)).trans ((r12 .x21 (by decide)).trans (r11_21.trans hFr.2.1)))
  have h14_22 : s14.getReg .x22 = BitVec.ofNat 64 fr.stop :=
    (r14 .x22 (by decide)).trans ((r13 .x22 (by decide)).trans (r12_22.trans hFr.2.2.1))
  have h14_23 : s14.getReg .x23 = BitVec.ofNat 64 fr.b1 := (r14 .x23 (by decide)).trans (r13_23.trans hFr.2.2.2.1)
  have h14_24 : s14.getReg .x24 = BitVec.ofNat 64 fr.mode := r14_24.trans hFr.1
  have hm10_14 : s14.mem = s10.mem := m14.trans (m13.trans (m12.trans m11))
  obtain ⟨s15, c15, pc15, hr15, hT0_15, hsl15, r15⟩ := ex_w3_store_slot (slot := SLOT_TMP0) (by omega) .x21
    (by unfold SLOT_TMP0; decide) (codeSlice_at_eq sl.p011 9 (by decide) rfl) s14 pc14 h14_29 (hr10.of_mem_eq hm10_14) acc
  obtain ⟨s16, c16, pc16, hr16, hT1_16, hsl16, r16⟩ := ex_w3_store_slot (slot := SLOT_TMP1) (by omega) .x22
    (by unfold SLOT_TMP1; decide) (codeSlice_at_eq sl.p011 10 (by decide) rfl) s15 pc15 ((r15 .x29).trans h14_29) hr15 acc
  obtain ⟨s17, bs17, c17, hbs17, pc17, m17, r17⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_BW_CUT_SLIDE; omega)
    .x24 .x0 (codeSlice_at_eq sl.p011 11 (by decide) rfl) (codeSlice_at_eq sl.p011 12 (by decide) rfl) s16 pc16
  have h16_24 : s16.getReg .x24 = BitVec.ofNat 64 fr.mode := (r16 .x24).trans ((r15 .x24).trans h14_24)
  have h17_21 : s17.getReg .x21 = BitVec.ofNat 64 fr.base := (r17 .x21).trans ((r16 .x21).trans ((r15 .x21).trans h14_21))
  have h17_22 : s17.getReg .x22 = BitVec.ofNat 64 fr.stop := (r17 .x22).trans ((r16 .x22).trans ((r15 .x22).trans h14_22))
  have h17_23 : s17.getReg .x23 = BitVec.ofNat 64 fr.b1 := (r17 .x23).trans ((r16 .x23).trans ((r15 .x23).trans h14_23))
  have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 heap := (r17 .x29).trans ((r16 .x29).trans ((r15 .x29).trans h14_29))
  have h17_30 : s17.getReg .x30 = s0.getReg .x30 := (r17 .x30).trans ((r16 .x30).trans ((r15 .x30).trans h14_30))
  have hCut : ∃ sC bsC, Cps (bkzImage cfg) regions s17 sC bsC bsC ∧ bsC ≤ 2 ∧
      sC.pc = pcAt IDX_W3_BW_CUT_DONE ∧ sC.mem = s17.mem ∧
      sC.getReg .x25 = BitVec.ofNat 64 cut ∧ sC.getReg .x29 = BitVec.ofNat 64 heap ∧ sC.getReg .x30 = s0.getReg .x30 := by
    rcases hmode with hm0 | hm1
    · have heq : ¬ (s16.getReg .x24 ≠ s16.getReg .x0) := by rw [h16_24, hm0, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq] at pc17
      obtain ⟨sc1, cc1, pcc1, mc1, rc1_25, rc1⟩ := ex_add (by omega) .x25 .x21 .x23 (by decide)
        (codeSlice_at_eq sl.p011 15 (by decide) rfl) s17 pc17
      exact ⟨sc1, 1, cc1, by omega, pcc1, mc1, by rw [rc1_25, h17_21, h17_23, ← BitVec.ofNat_add]; dsimp [cut]; rw [hm0]; rfl,
        (rc1 .x29 (by decide)).trans h17_29, (rc1 .x30 (by decide)).trans h17_30⟩
    · have hne : s16.getReg .x24 ≠ s16.getReg .x0 := by rw [h16_24, hm1, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne] at pc17
      obtain ⟨sc1, cc1, pcc1, mc1, rc1_25, rc1⟩ := ex_sub (by omega) .x25 .x22 .x23 (by decide)
        (codeSlice_at_eq sl.p011 13 (by decide) rfl) s17 pc17
      obtain ⟨sc2, cc2, pcc2, mc2, rc2⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_BW_CUT_DONE; omega)
        (codeSlice_at_eq sl.p011 14 (by decide) rfl) sc1 pcc1
      have hsc_25 : sc2.getReg .x25 = BitVec.ofNat 64 cut := by
        rw [rc2 .x25, rc1_25, h17_22, h17_23]; dsimp [cut]; rw [hm1]; simp only [↓reduceIte]
        exact bv_sub_ofNat (by omega) (by omega)
      exact ⟨sc2, 2, cc1.trans cc2, by omega, pcc2, mc2.trans mc1, hsc_25,
        (rc2 .x29).trans ((rc1 .x29 (by decide)).trans h17_29), (rc2 .x30).trans ((rc1 .x30 (by decide)).trans h17_30)⟩
  obtain ⟨sC, bsC, hcC, hbsC, hpcC, hmC, hC25, hC29, hC30⟩ := hCut
  obtain ⟨s18, c18, pc18, hr18, hCut_18, hsl18, r18⟩ := ex_w3_store_slot (slot := SLOT_W3_I) (by omega) .x25
    (by unfold SLOT_W3_I; decide) (codeSlice_at_eq sl.p011 16 (by decide) rfl) sC hpcC hC29 (hr16.of_mem_eq (hmC.trans m17)) acc
  obtain ⟨s19, c19, pc19, m19, r19_21, r19⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x21 (by decide)
    (by unfold SLOT_TMP0; decide) (codeSlice_at_eq sl.p011 17 (by decide) rfl) s18 pc18 ((r18 .x29).trans hC29) acc.toBkz
  have h18_sd0 : s18.getMem (slotAddress heap SLOT_W3_TMP2) = BitVec.ofNat 64 sd0 :=
    (hsl18 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide) (by decide)).trans ((getMem_of_mem_eq (hmC.trans m17) _).trans
      ((hsl16 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide) (by decide)).trans ((hsl15 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide) (by decide)).trans
        ((getMem_of_mem_eq hm10_14 _).trans (hSd0_10.trans h9_21)))))
  have h18_t0 : s18.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 fr.base :=
    (hsl18 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans ((getMem_of_mem_eq (hmC.trans m17) _).trans
      ((hsl16 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans (hT0_15.trans h14_21)))
  have h18_t1 : s18.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 fr.stop :=
    (hsl18 SLOT_TMP1 (by unfold SLOT_TMP1; decide) (by decide)).trans ((getMem_of_mem_eq (hmC.trans m17) _).trans (hT1_16.trans ((r15 .x22).trans h14_22)))
  have h18_cut : s18.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 cut := hCut_18.trans hC25
  have hsl_0_18 : SlotsBelowEq heap 54 s0 s18 := fun slot hsl => by
    have hs64 : slot < 64 := by omega
    exact (hsl18 slot hs64 (by unfold SLOT_W3_I; omega)).trans ((getMem_of_mem_eq (hmC.trans m17) _).trans
      ((hsl16 slot hs64 (by unfold SLOT_TMP1; omega)).trans ((hsl15 slot hs64 (by unfold SLOT_TMP0; omega)).trans
        ((getMem_of_mem_eq hm10_14 _).trans ((hsl10 slot hs64 (by unfold SLOT_W3_TMP2; omega)).trans (getMem_of_mem_eq (hm4_9.trans hm04) _))))))
  have hcps_19 := c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8 |>.trans c9 |>.trans c10 |>.trans c11 |>.trans c12 |>.trans c13 |>.trans c14 |>.trans c15 |>.trans c16 |>.trans c17 |>.trans hcC |>.trans c18 |>.trans c19
  -- Check 1 (`7684..7740`): `det[base] < savedDet[sd0 + 0]`
  obtain ⟨s20, c20, pc20, m20, r20_18, r20⟩ := ex_loadCellPtrReg (by omega) .x18 .x21
    (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
    sl.p012 s19 pc19 ((r19 .x29 (by decide)).trans ((r18 .x29).trans hC29)) (r19_21.trans h18_t0)
  obtain ⟨s21, c21, pc21, m21, r21_22, r21⟩ := ex_load_slot (slot := SLOT_W3_TMP2) (by omega) .x22 (by decide)
    (by unfold SLOT_W3_TMP2; decide) (codeSlice_at_eq sl.p013 0 (by decide) rfl) s20 pc20
    ((r20 .x29 (by decide) (by decide)).trans ((r19 .x29 (by decide)).trans ((r18 .x29).trans hC29))) acc.toBkz
  have hm18_21 : s21.mem = s18.mem := m21.trans (m20.trans m19)
  have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 heap :=
    (r21 .x29 (by decide)).trans ((r20 .x29 (by decide) (by decide)).trans ((r19 .x29 (by decide)).trans ((r18 .x29).trans hC29)))
  have h21_30 : s21.getReg .x30 = s0.getReg .x30 :=
    (r21 .x30 (by decide)).trans ((r20 .x30 (by decide) (by decide)).trans ((r19 .x30 (by decide)).trans ((r18 .x30).trans hC30)))
  obtain ⟨s22, bs22, bc22, cells22, c22, hbs22, hbc22, pc22, hr22, hbnw22, hbkz22, hcf22, h22_29, h22_30⟩ :=
    ex_w3_det_lt_savedDet hcfg (by omega) hLpos hLLe (by omega) (by dsimp [sd0]; omega) hLiveSd0 hDetBase hSdBase
      sl.p014 sl.p015 (codeSlice_at_eq sl.p016 0 (by decide) rfl) sl.p017
      (codeSlice_prefix (xs := isNegativeX20) (ys := [.BEQ .x2 .x0 8, .JAL .x0 (jalOff 7740 IDX_W3_FRAME_START), .LD .x21 .x29 496]) sl.p018) (codeSlice_at_eq sl.p018 7 (by decide) rfl) (codeSlice_at_eq sl.p018 8 (by decide) rfl)
      acc s21 pc21 ((r21 .x18 (by decide)).trans r20_18)
      (by rw [r21_22, getMem_of_mem_eq (m20.trans m19) _, h18_sd0]; rfl) h21_29 (hr18.of_mem_eq hm18_21)
  have hsl_0_22 : SlotsBelowEq heap 54 s0 s22 :=
    hsl_0_18.trans (fun slot hsl => (hcf22 slot (by omega)).trans (getMem_of_mem_eq hm18_21 _))
  by_cases hd0 : cells (.base ⟨.determinant, fr.base⟩) < w3Cells ⟨.w3SavedDet, sd0 + 0⟩
  · have hdr : dropped = true := by dsimp [dropped]; simp only [Nat.add_zero] at hd0; rw [decide_eq_true hd0]; rfl
    rw [ite_eq_left hd0] at pc22
    exact ⟨s22, _, _, cells22, hcps_19.trans c20 |>.trans c21 |>.trans c22, by omega, by omega,
      by rw [hdr]; exact pc22, hr22, hbnw22, hbkz22, hsl_0_22, h22_29, h22_30.trans h21_30⟩
  · rw [ite_eq_right hd0] at pc22
    -- Check 2 (`7741..7799`): `det[cut] < savedDet[sd0 + 1]`
    obtain ⟨s23, c23, pc23, m23, r23_21, r23⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x21 (by decide)
      (by unfold SLOT_W3_I; decide) (codeSlice_at_eq sl.p018 9 (by decide) rfl) s22 pc22 h22_29 acc.toBkz
    obtain ⟨s24, c24, pc24, m24, r24_18, r24⟩ := ex_loadCellPtrReg (by omega) .x18 .x21
      (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
      sl.p019 s23 pc23 ((r23 .x29 (by decide)).trans h22_29)
      (r23_21.trans ((hcf22 SLOT_W3_I (by unfold SLOT_W3_I; decide)).trans ((getMem_of_mem_eq hm18_21 _).trans h18_cut)))
    obtain ⟨s25, c25, pc25, m25, r25_22, r25⟩ := ex_load_slot (slot := SLOT_W3_TMP2) (by omega) .x22 (by decide)
      (by unfold SLOT_W3_TMP2; decide) (codeSlice_at_eq sl.p020 0 (by decide) rfl) s24 pc24
      ((r24 .x29 (by decide) (by decide)).trans ((r23 .x29 (by decide)).trans h22_29)) acc.toBkz
    obtain ⟨s26, c26, pc26, m26, r26_22, r26⟩ := ex_addi (by omega) .x22 .x22 (by decide) 1
      (codeSlice_at_eq sl.p020 1 (by decide) rfl) s25 pc25
    have hm22_26 : s26.mem = s22.mem := m26.trans (m25.trans (m24.trans m23))
    have h26_22 : s26.getReg .x22 = BitVec.ofNat 64 (sd0 + 1) := by
      rw [r26_22, r25_22, getMem_of_mem_eq (m24.trans m23) _, hcf22 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide),
          getMem_of_mem_eq hm18_21 _, h18_sd0, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    have h26_29 : s26.getReg .x29 = BitVec.ofNat 64 heap :=
      (r26 .x29 (by decide)).trans ((r25 .x29 (by decide)).trans ((r24 .x29 (by decide) (by decide)).trans ((r23 .x29 (by decide)).trans h22_29)))
    have h26_30 : s26.getReg .x30 = s0.getReg .x30 :=
      (r26 .x30 (by decide)).trans ((r25 .x30 (by decide)).trans ((r24 .x30 (by decide) (by decide)).trans ((r23 .x30 (by decide)).trans (h22_30.trans h21_30))))
    have hDetCut22 : (cells22 (.base ⟨.determinant, cut⟩)).natAbs < 2 ^ (32 * L) := by
      rw [hbnw22 ⟨.determinant, cut⟩ (by intro h; cases h)]; exact hDetCut
    obtain ⟨s27, bs27, bc27, cells27, c27, hbs27, hbc27, pc27, hr27, hbnw27, hbkz27, hcf27, h27_29, h27_30⟩ :=
      ex_w3_det_lt_savedDet hcfg (by omega) hLpos hLLe hcut_le (by omega) hLiveSd1 hDetCut22 hSdCut
        sl.p021 sl.p022 (codeSlice_at_eq sl.p023 0 (by decide) rfl) sl.p024
        (codeSlice_prefix (xs := isNegativeX20) (ys := [.BEQ .x2 .x0 8, .JAL .x0 (jalOff 7799 IDX_W3_FRAME_START), .LD .x21 .x29 472]) sl.p025) (codeSlice_at_eq sl.p025 7 (by decide) rfl) (codeSlice_at_eq sl.p025 8 (by decide) rfl)
        acc s26 pc26 ((r26 .x18 (by decide)).trans ((r25 .x18 (by decide)).trans r24_18)) h26_22 h26_29 (hr22.of_mem_eq hm22_26)
    have hbnw_0_27 := hbnw22.trans hbnw27
    have hbkz_0_27 : ∀ c : BkzCell, cells27 (.bkz c) = cells (.bkz c) := fun c => (hbkz27 c).trans (hbkz22 c)
    have hsl_0_27 : SlotsBelowEq heap 54 s0 s27 :=
      hsl_0_22.trans (fun slot hsl => (hcf27 slot (by omega)).trans (getMem_of_mem_eq hm22_26 _))
    rw [hbnw22 ⟨.determinant, cut⟩ (by intro h; cases h)] at pc27
    by_cases hd1 : cells (.base ⟨.determinant, cut⟩) < w3Cells ⟨.w3SavedDet, sd0 + 1⟩
    · have hdr : dropped = true := by dsimp [dropped]; simp [hd0, hd1]
      rw [ite_eq_left hd1] at pc27
      exact ⟨s27, _, _, cells27, hcps_19.trans c20 |>.trans c21 |>.trans c22 |>.trans c23 |>.trans c24 |>.trans c25 |>.trans c26 |>.trans c27,
        by omega, by omega, by rw [hdr]; exact pc27, hr27, hbnw_0_27, hbkz_0_27, hsl_0_27, h27_29, h27_30.trans h26_30⟩
    · rw [ite_eq_right hd1] at pc27
      -- Check 3 (`7800..7858`): `det[stop] < savedDet[sd0 + 2]`
      obtain ⟨s28, c28, pc28, m28, r28_21, r28⟩ := ex_load_slot (slot := SLOT_TMP1) (by omega) .x21 (by decide)
        (by unfold SLOT_TMP1; decide) (codeSlice_at_eq sl.p025 9 (by decide) rfl) s27 pc27 h27_29 acc.toBkz
      obtain ⟨s29, c29, pc29, m29, r29_18, r29⟩ := ex_loadCellPtrReg (by omega) .x18 .x21
        (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
        sl.p026 s28 pc28 ((r28 .x29 (by decide)).trans h27_29)
        (r28_21.trans ((hcf27 SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans ((getMem_of_mem_eq hm22_26 _).trans ((hcf22 SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans ((getMem_of_mem_eq hm18_21 _).trans h18_t1)))))
      obtain ⟨s30, c30, pc30, m30, r30_22, r30⟩ := ex_load_slot (slot := SLOT_W3_TMP2) (by omega) .x22 (by decide)
        (by unfold SLOT_W3_TMP2; decide) (codeSlice_at_eq sl.p027 0 (by decide) rfl) s29 pc29
        ((r29 .x29 (by decide) (by decide)).trans ((r28 .x29 (by decide)).trans h27_29)) acc.toBkz
      obtain ⟨s31, c31, pc31, m31, r31_22, r31⟩ := ex_addi (by omega) .x22 .x22 (by decide) 2
        (codeSlice_at_eq sl.p027 1 (by decide) rfl) s30 pc30
      have hm27_31 : s31.mem = s27.mem := m31.trans (m30.trans (m29.trans m28))
      have h31_22 : s31.getReg .x22 = BitVec.ofNat 64 (sd0 + 2) := by
        rw [r31_22, r30_22, getMem_of_mem_eq (m29.trans m28) _, hcf27 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide),
            getMem_of_mem_eq hm22_26 _, hcf22 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide),
            getMem_of_mem_eq hm18_21 _, h18_sd0, show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
      have h31_29 : s31.getReg .x29 = BitVec.ofNat 64 heap :=
        (r31 .x29 (by decide)).trans ((r30 .x29 (by decide)).trans ((r29 .x29 (by decide) (by decide)).trans ((r28 .x29 (by decide)).trans h27_29)))
      have h31_30 : s31.getReg .x30 = s0.getReg .x30 :=
        (r31 .x30 (by decide)).trans ((r30 .x30 (by decide)).trans ((r29 .x30 (by decide) (by decide)).trans ((r28 .x30 (by decide)).trans (h27_30.trans h26_30))))
      have hDetStop27 : (cells27 (.base ⟨.determinant, fr.stop⟩)).natAbs < 2 ^ (32 * L) := by
        rw [hbnw_0_27 ⟨.determinant, fr.stop⟩ (by intro h; cases h)]; exact hDetStop
      obtain ⟨s32, bs32, bc32, cells32, c32, hbs32, hbc32, pc32, hr32, hbnw32, hbkz32, hcf32, h32_29, h32_30⟩ :=
        ex_w3_det_lt_savedDet hcfg (by omega) hLpos hLLe hstop (by omega) hLiveSd2 hDetStop27 hSdStop
          sl.p028 sl.p029 (codeSlice_at_eq sl.p030 0 (by decide) rfl) sl.p031
          (codeSlice_prefix (xs := isNegativeX20) (ys := [.BEQ .x2 .x0 8, .JAL .x0 (jalOff 7858 IDX_W3_FRAME_START)]) sl.p032) (codeSlice_at_eq sl.p032 7 (by decide) rfl) (codeSlice_at_eq sl.p032 8 (by decide) rfl)
          acc s31 pc31 ((r31 .x18 (by decide)).trans ((r30 .x18 (by decide)).trans r29_18)) h31_22 h31_29 (hr27.of_mem_eq hm27_31)
      rw [hbnw_0_27 ⟨.determinant, fr.stop⟩ (by intro h; cases h)] at pc32
      have hpc32' : s32.pc = pcAt (if dropped then IDX_W3_FRAME_START else 7859) := by
        rw [pc32]; dsimp only [dropped, sd0] at hd0 hd1 ⊢; simp only [Nat.add_zero] at hd0 ⊢; by_cases hd2 : cells (.base ⟨.determinant, fr.stop⟩) < w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ <;> simp [hd0, hd1, hd2]
      exact ⟨s32, _, _, cells32,
        hcps_19.trans c20 |>.trans c21 |>.trans c22 |>.trans c23 |>.trans c24 |>.trans c25 |>.trans c26 |>.trans c27 |>.trans c28 |>.trans c29 |>.trans c30 |>.trans c31 |>.trans c32,
        by omega, by omega, hpc32', hr32, hbnw_0_27.trans hbnw32, fun c => (hbkz32 c).trans (hbkz_0_27 c),
        hsl_0_27.trans (fun slot hsl => (hcf32 slot (by omega)).trans (getMem_of_mem_eq hm27_31 _)),
        h32_29, h32_30.trans h31_30⟩

/-- Shared Phase-2 launch helper (`IDX_W3_PH_2_LAUNCH = 7941..7987`):
- if `2 ≤ fr.k`, launches `[base+1, base+k+1)` Dual (`mode = 0`) or `[stop-1-k, stop-1)` Primal (`mode = 1`), `rep = 1`;
- if `fr.k < 2`, sets `fr.phase := 3` and launches Phase-3 (`len = min (2*b1 - 1) (stop - base)`):
  `[base+b1-1, base+len)` Primal (`mode = 0`) or `[stop-len, stop-b1+1)` Dual (`mode = 1`), `rep = 0`! -/
private theorem w3_signExtend12_ofNat_lt2048 (v : Nat) (hv : v < 2048) :
    signExtend12 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  unfold signExtend12
  have hmsb : (BitVec.ofNat 12 v).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem blk44_ph2Launch_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hmode : fr.mode = 0 ∨ fr.mode = 1) (hb1_2 : 2 ≤ fr.b1) (hb1 : fr.b1 < fr.stop - fr.base)
    (hstop : fr.stop ≤ 1024) (hk : fr.k ≤ fr.b1)
    (hbL1_64 : fr.k < 2 → cfg.betaLvl1 ≤ 64)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_PH_2_LAUNCH)
    (h18 : s0.getReg .x18 = (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * (sp - 1))).address cfg heap)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let len := min (fr.b1 + cfg.betaLvl1 - 1) (fr.stop - fr.base)
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 24 ∧
      t.pc = pcAt IDX_W3_LAUNCH_SUB ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      (2 ≤ fr.k →
        w3Words' = w3Words ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + 1 else fr.stop - 1 - fr.k) ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.k + 1 else fr.stop - 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      (fr.k < 2 →
        HasW3Frame w3Words' (sp - 1) { fr with phase := 3 } ∧
        (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 4⟩ → w3Words' w = w3Words w) ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.b1 - 1 else fr.stop - len) ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + len else fr.stop - fr.b1 + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 0 else 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 0) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  intro len
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hfb_ok : ∀ d < 8, (W3Word.mk .w3Persist (fb + d)).placed cfg := fun d hd =>
    w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)
  obtain ⟨s1, c1, pc1, m1, r1_22, r1⟩ := ex_w3_load_word_off (k := 5) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p038 43 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s0 hpc0 hreal0 acc .w3Persist (hfb_ok 5 (by decide)) h18
  obtain ⟨s2, c2, pc2, m2, r2_23, r2⟩ := ex_addi (by omega) .x23 .x0 (by decide) 2
    (codeSlice_at_eq sl.p038 44 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s1 pc1
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_PH_2_DO; omega)
    .x22 .x23 (codeSlice_at_eq sl.p038 45 (by simp only [List.length_cons, List.length_nil]; decide) rfl) (codeSlice_at_eq sl.p038 46 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s2 pc2
  have hm03 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 fr.k := (r2 .x22 (by decide)).trans (r1_22.trans hFr.2.2.2.2.2.1)
  have h2_23 : s2.getReg .x23 = BitVec.ofNat 64 2 := by rw [r2_23, MachineState.getReg_x0]; rfl
  have h3_18 : s3.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r3 .x18).trans ((r2 .x18 (by decide)).trans ((r1 .x18 (by decide)).trans h18))
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 fr.k := (r3 .x22).trans h2_22
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
  by_cases hk2 : 2 ≤ fr.k
  · have hnot : ¬ ((s2.getReg .x22).toNat < (s2.getReg .x23).toNat) := by
      rw [h2_22, h2_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_25, r4⟩ := ex_w3_load_word_off (k := 0) (by omega) .x25 .x18 (by decide) (by decide)
      (codeSlice_at_eq sl.p038 48 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s3 pc3 (hreal0.of_mem_eq hm03) acc .w3Persist (hfb_ok 0 (by decide)) h3_18
    obtain ⟨s5, c5, pc5, m5, r5_26, r5⟩ := ex_w3_load_word_off (k := 1) (by omega) .x26 .x18 (by decide) (by decide)
      (codeSlice_at_eq sl.p038 49 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s4 pc4 (hreal0.of_mem_eq (m4.trans hm03)) acc .w3Persist (hfb_ok 1 (by decide)) ((r4 .x18 (by decide)).trans h3_18)
    obtain ⟨s6, c6, pc6, m6, r6_27, r6⟩ := ex_w3_load_word_off (k := 2) (by omega) .x27 .x18 (by decide) (by decide)
      (codeSlice_at_eq sl.p038 50 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s5 pc5 (hreal0.of_mem_eq (m5.trans (m4.trans hm03))) acc .w3Persist (hfb_ok 2 (by decide)) ((r5 .x18 (by decide)).trans ((r4 .x18 (by decide)).trans h3_18))
    obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_PH_2_SLIDE; omega)
      .x25 .x0 (codeSlice_at_eq sl.p038 51 (by simp only [List.length_cons, List.length_nil]; decide) rfl) (codeSlice_at_eq sl.p038 52 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s6 pc6
    have hm07 : s7.mem = s0.mem := m7.trans (m6.trans (m5.trans (m4.trans hm03)))
    have h6_25 : s6.getReg .x25 = BitVec.ofNat 64 fr.mode := (r6 .x25 (by decide)).trans ((r5 .x25 (by decide)).trans (r4_25.trans hFr.1))
    have h7_22 : s7.getReg .x22 = BitVec.ofNat 64 fr.k := (r7 .x22).trans ((r6 .x22 (by decide)).trans ((r5 .x22 (by decide)).trans ((r4 .x22 (by decide)).trans h3_22)))
    have h7_26 : s7.getReg .x26 = BitVec.ofNat 64 fr.base := (r7 .x26).trans ((r6 .x26 (by decide)).trans (r5_26.trans hFr.2.1))
    have h7_27 : s7.getReg .x27 = BitVec.ofNat 64 fr.stop := (r7 .x27).trans (r6_27.trans hFr.2.2.1)
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (r7 .x29).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29)))
    have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (r7 .x30).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30)))
    rcases hmode with hm0 | hm1
    · have heq : ¬ (s6.getReg .x25 ≠ s6.getReg .x0) := by rw [h6_25, hm0, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq] at pc7
      obtain ⟨b1, cb1, pcb1, mb1, rb1_21, rb1⟩ := ex_addi (by omega) .x21 .x26 (by decide) 1 (codeSlice_at_eq sl.p038 59 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s7 pc7
      obtain ⟨b2, cb2, pcb2, mb2, rb2_22, rb2⟩ := ex_add (by omega) .x22 .x26 .x22 (by decide) (codeSlice_at_eq sl.p038 60 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b1 pcb1
      obtain ⟨b3, cb3, pcb3, mb3, rb3_22, rb3⟩ := ex_addi (by omega) .x22 .x22 (by decide) 1 (codeSlice_at_eq sl.p038 61 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b2 pcb2
      obtain ⟨b4, cb4, pcb4, mb4, rb4_23, rb4⟩ := ex_addi (by omega) .x23 .x0 (by decide) 1 (codeSlice_at_eq sl.p038 62 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b3 pcb3
      obtain ⟨b5, cb5, pcb5, mb5, rb5_24, rb5⟩ := ex_addi (by omega) .x24 .x0 (by decide) 1 (codeSlice_at_eq sl.p038 63 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b4 pcb4
      obtain ⟨b6, cb6, pcb6, mb6, rb6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_LAUNCH_SUB; omega) (codeSlice_at_eq sl.p038 64 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b5 pcb5
      have hm0b : b6.mem = s0.mem := mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans (mb1.trans hm07)))))
      refine ⟨b6, _, w3Words, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans cb1 |>.trans cb2 |>.trans cb3 |>.trans cb4 |>.trans cb5 |>.trans cb6,
        by omega, pcb6, hreal0.of_mem_eq hm0b, fun _ => ⟨rfl,
        by rw [(rb6 .x21).trans ((rb5 .x21 (by decide)).trans ((rb4 .x21 (by decide)).trans ((rb3 .x21 (by decide)).trans ((rb2 .x21 (by decide)).trans rb1_21)))), h7_26, hm0, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; rfl,
        by rw [(rb6 .x22).trans ((rb5 .x22 (by decide)).trans ((rb4 .x22 (by decide)).trans rb3_22)), rb2_22, (rb1 .x26 (by decide)).trans h7_26, (rb1 .x22 (by decide)).trans h7_22, hm0, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; rfl,
        by rw [(rb6 .x23).trans ((rb5 .x23 (by decide)).trans rb4_23), MachineState.getReg_x0, hm0]; rfl,
        by rw [(rb6 .x24).trans rb5_24, MachineState.getReg_x0]; rfl⟩,
        fun h => by omega, CellControl64.of_memory hm0b,
        (rb6 .x29).trans ((rb5 .x29 (by decide)).trans ((rb4 .x29 (by decide)).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h7_29))))),
        (rb6 .x30).trans ((rb5 .x30 (by decide)).trans ((rb4 .x30 (by decide)).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans h7_30)))))⟩
    · have hne : s6.getReg .x25 ≠ s6.getReg .x0 := by rw [h6_25, hm1, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne] at pc7
      obtain ⟨b1, cb1, pcb1, mb1, rb1_21, rb1⟩ := ex_addi (by omega) .x21 .x27 (by decide) (-1) (codeSlice_at_eq sl.p038 53 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s7 pc7
      obtain ⟨b2, cb2, pcb2, mb2, rb2_21, rb2⟩ := ex_sub (by omega) .x21 .x21 .x22 (by decide) (codeSlice_at_eq sl.p038 54 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b1 pcb1
      obtain ⟨b3, cb3, pcb3, mb3, rb3_22, rb3⟩ := ex_addi (by omega) .x22 .x27 (by decide) (-1) (codeSlice_at_eq sl.p038 55 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b2 pcb2
      obtain ⟨b4, cb4, pcb4, mb4, rb4_23, rb4⟩ := ex_addi (by omega) .x23 .x0 (by decide) 0 (codeSlice_at_eq sl.p038 56 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b3 pcb3
      obtain ⟨b5, cb5, pcb5, mb5, rb5_24, rb5⟩ := ex_addi (by omega) .x24 .x0 (by decide) 1 (codeSlice_at_eq sl.p038 57 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b4 pcb4
      obtain ⟨b6, cb6, pcb6, mb6, rb6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_LAUNCH_SUB; omega) (codeSlice_at_eq sl.p038 58 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b5 pcb5
      have hm0b : b6.mem = s0.mem := mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans (mb1.trans hm07)))))
      have hb1_21 : b1.getReg .x21 = BitVec.ofNat 64 (fr.stop - 1) := by rw [rb1_21, h7_27]; exact bv_sub_one (by omega) (by omega)
      have hb2_21 : b2.getReg .x21 = BitVec.ofNat 64 (fr.stop - 1 - fr.k) := by
        rw [rb2_21, hb1_21, (rb1 .x22 (by decide)).trans h7_22]; exact bv_sub_ofNat (by omega) (by omega)
      have hb3_22 : b3.getReg .x22 = BitVec.ofNat 64 (fr.stop - 1) := by
        rw [rb3_22, (rb2 .x27 (by decide)).trans ((rb1 .x27 (by decide)).trans h7_27)]; exact bv_sub_one (by omega) (by omega)
      refine ⟨b6, _, w3Words, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans cb1 |>.trans cb2 |>.trans cb3 |>.trans cb4 |>.trans cb5 |>.trans cb6,
        by omega, pcb6, hreal0.of_mem_eq hm0b, fun _ => ⟨rfl,
        by rw [(rb6 .x21).trans ((rb5 .x21 (by decide)).trans ((rb4 .x21 (by decide)).trans ((rb3 .x21 (by decide)).trans hb2_21))), hm1]; rfl,
        by rw [(rb6 .x22).trans ((rb5 .x22 (by decide)).trans ((rb4 .x22 (by decide)).trans hb3_22)), hm1]; rfl,
        by rw [(rb6 .x23).trans ((rb5 .x23 (by decide)).trans rb4_23), MachineState.getReg_x0, hm1]; rfl,
        by rw [(rb6 .x24).trans rb5_24, MachineState.getReg_x0]; rfl⟩,
        fun h => by omega, CellControl64.of_memory hm0b,
        (rb6 .x29).trans ((rb5 .x29 (by decide)).trans ((rb4 .x29 (by decide)).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h7_29))))),
        (rb6 .x30).trans ((rb5 .x30 (by decide)).trans ((rb4 .x30 (by decide)).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans h7_30)))))⟩
  · -- `fr.k < 2`: transition to Phase 3 (`7945 → 7963`)
    have hlt2 : (s2.getReg .x22).toNat < (s2.getReg .x23).toNat := by
      rw [h2_22, h2_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_left hlt2] at pc3
    obtain ⟨s4, c4, pc4, m4, r4⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_PH_2_TO_3; omega)
      (codeSlice_at_eq sl.p038 47 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s3 pc3
    obtain ⟨s5, c5, pc5, m5, r5_24, r5⟩ := ex_addi (by omega) .x24 .x0 (by decide) 3 (codeSlice_at_eq sl.p038 65 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s4 pc4
    have h5_24 : s5.getReg .x24 = BitVec.ofNat 64 3 := by rw [r5_24, MachineState.getReg_x0]; rfl
    have h5_18 : s5.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r5 .x18 (by decide)).trans ((r4 .x18).trans h3_18)
    obtain ⟨s6, c6, pc6, hr6, hcf6, r6⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x24 (by decide)
      (codeSlice_at_eq sl.p038 66 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s5 pc5 (hreal0.of_mem_eq (m5.trans (m4.trans hm03))) acc .w3Persist (hfb_ok 4 (by decide)) h5_18
    have h6_18 : s6.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r6 .x18).trans h5_18
    obtain ⟨s7, c7, pc7, m7, r7_25, r7⟩ := ex_w3_load_word_off (k := 0) (by omega) .x25 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p038 67 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s6 pc6 hr6 acc .w3Persist (hfb_ok 0 (by decide)) h6_18
    obtain ⟨s8, c8, pc8, m8, r8_26, r8⟩ := ex_w3_load_word_off (k := 1) (by omega) .x26 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p038 68 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s7 pc7 (hr6.of_mem_eq m7) acc .w3Persist (hfb_ok 1 (by decide)) ((r7 .x18 (by decide)).trans h6_18)
    obtain ⟨s9, c9, pc9, m9, r9_27, r9⟩ := ex_w3_load_word_off (k := 2) (by omega) .x27 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p038 69 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s8 pc8 (hr6.of_mem_eq (m8.trans m7)) acc .w3Persist (hfb_ok 2 (by decide)) ((r8 .x18 (by decide)).trans ((r7 .x18 (by decide)).trans h6_18))
    obtain ⟨s10, c10, pc10, m10, r10_23, r10⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p038 70 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s9 pc9 (hr6.of_mem_eq (m9.trans (m8.trans m7))) acc .w3Persist (hfb_ok 3 (by decide)) ((r9 .x18 (by decide)).trans ((r8 .x18 (by decide)).trans ((r7 .x18 (by decide)).trans h6_18)))
    have h10_25 : s10.getReg .x25 = BitVec.ofNat 64 fr.mode := by
      rw [r10 .x25 (by decide), r9 .x25 (by decide), r8 .x25 (by decide), r7_25]
      unfold updateMap; rw [ite_eq_right (by intro h; injection h; omega)]; exact hFr.1
    have h10_26 : s10.getReg .x26 = BitVec.ofNat 64 fr.base := by
      rw [r10 .x26 (by decide), r9 .x26 (by decide), r8_26]
      unfold updateMap; rw [ite_eq_right (by intro h; injection h; omega)]; exact hFr.2.1
    have h10_27 : s10.getReg .x27 = BitVec.ofNat 64 fr.stop := by
      rw [r10 .x27 (by decide), r9_27]
      unfold updateMap; rw [ite_eq_right (by intro h; injection h; omega)]; exact hFr.2.2.1
    have h10_23 : s10.getReg .x23 = BitVec.ofNat 64 fr.b1 := by
      rw [r10_23]
      unfold updateMap; rw [ite_eq_right (by intro h; injection h; omega)]; exact hFr.2.2.2.1
    have hcfgL1_64 : cfg.betaLvl1 ≤ 64 := hbL1_64 (by omega)
    obtain ⟨s11, c11, pc11, m11, r11_28, r11⟩ := ex_addi (by omega) .x28 .x23 (by decide) (BitVec.ofNat 12 cfg.betaLvl1) (codeSlice_at_eq sl.p038 71 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s10 pc10
    obtain ⟨s12, c12, pc12, m12, r12_28, r12⟩ := ex_addi (by omega) .x28 .x28 (by decide) (-1) (codeSlice_at_eq sl.p038 72 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s11 pc11
    obtain ⟨s13, c13, pc13, m13, r13_22, r13⟩ := ex_sub (by omega) .x22 .x27 .x26 (by decide) (codeSlice_at_eq sl.p038 73 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s12 pc12
    have h13_28 : s13.getReg .x28 = BitVec.ofNat 64 (fr.b1 + cfg.betaLvl1 - 1) := by
      rw [r13 .x28 (by decide), r12_28, r11_28, h10_23, w3_signExtend12_ofNat_lt2048 cfg.betaLvl1 (by omega), ← BitVec.ofNat_add]
      exact bv_sub_one (by omega) (by omega)
    have h13_22 : s13.getReg .x22 = BitVec.ofNat 64 (fr.stop - fr.base) := by
      rw [r13_22, (r12 .x27 (by decide)).trans ((r11 .x27 (by decide)).trans h10_27), (r12 .x26 (by decide)).trans ((r11 .x26 (by decide)).trans h10_26)]
      exact bv_sub_ofNat (by omega) (by omega)
    -- `7972..7973`: `x28 := min (b1 + cfg.betaLvl1 - 1) (stop - base)` via `ex_bltu_min`!
    obtain ⟨sM, bsM, hcM, hbsM, hpcM, hmM, hM28, hMr⟩ := ex_bltu_min (by omega) .x28 .x22 (by decide)
      (fr.b1 + cfg.betaLvl1 - 1) (fr.stop - fr.base)
      (codeSlice_at_eq sl.p038 74 (by simp only [List.length_cons, List.length_nil]; decide) rfl) (codeSlice_at_eq sl.p038 75 (by simp only [List.length_cons, List.length_nil]; decide) rfl)
      s13 pc13 h13_28 h13_22 (by omega) (by omega)
    obtain ⟨s15, bs15, c15, hbs15, pc15, m15, r15⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_PH_3_SLIDE; omega)
      .x25 .x0 (codeSlice_at_eq sl.p038 76 (by simp only [List.length_cons, List.length_nil]; decide) rfl) (codeSlice_at_eq sl.p038 77 (by simp only [List.length_cons, List.length_nil]; decide) rfl) sM hpcM
    have hm6_15 : s15.mem = s6.mem := m15.trans (hmM.trans (m13.trans (m12.trans (m11.trans (m10.trans (m9.trans (m8.trans m7)))))))
    have hM25 : sM.getReg .x25 = BitVec.ofNat 64 fr.mode := (hMr .x25 (by decide)).trans ((r13 .x25 (by decide)).trans ((r12 .x25 (by decide)).trans ((r11 .x25 (by decide)).trans h10_25)))
    have h15_23 : s15.getReg .x23 = BitVec.ofNat 64 fr.b1 := (r15 .x23).trans ((hMr .x23 (by decide)).trans ((r13 .x23 (by decide)).trans ((r12 .x23 (by decide)).trans ((r11 .x23 (by decide)).trans h10_23))))
    have h15_26 : s15.getReg .x26 = BitVec.ofNat 64 fr.base := (r15 .x26).trans ((hMr .x26 (by decide)).trans ((r13 .x26 (by decide)).trans ((r12 .x26 (by decide)).trans ((r11 .x26 (by decide)).trans h10_26))))
    have h15_27 : s15.getReg .x27 = BitVec.ofNat 64 fr.stop := (r15 .x27).trans ((hMr .x27 (by decide)).trans ((r13 .x27 (by decide)).trans ((r12 .x27 (by decide)).trans ((r11 .x27 (by decide)).trans h10_27))))
    have h15_28 : s15.getReg .x28 = BitVec.ofNat 64 len := (r15 .x28).trans hM28
    have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (r15 .x29).trans ((hMr .x29 (by decide)).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29).trans ((r5 .x29 (by decide)).trans ((r4 .x29).trans h3_29)))))))))))
    have h15_30 : s15.getReg .x30 = s0.getReg .x30 := (r15 .x30).trans ((hMr .x30 (by decide)).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30).trans ((r5 .x30 (by decide)).trans ((r4 .x30).trans h3_30)))))))))))
    have hFr3 : HasW3Frame (updateMap w3Words ⟨.w3Persist, fb + 4⟩ (s5.getReg .x24)) (sp - 1) { fr with phase := 3 } := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hne : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        simp [updateMap, hne, fb]; exact hFr.1
      · have hne : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        simp [updateMap, hne, fb]; exact hFr.2.1
      · have hne : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        simp [updateMap, hne, fb]; exact hFr.2.2.1
      · have hne : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        simp [updateMap, hne, fb]; exact hFr.2.2.2.1
      · simp [updateMap, fb, h5_24]
      · have hne : (W3Word.mk .w3Persist (fb + 5)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.1
      · have hne : (W3Word.mk .w3Persist (fb + 6)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.2.1
      · have hne : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.2.2
    have hcf0_15 : ControlFrame s0 s15 heap := fun slot hs64 =>
      (getMem_of_mem_eq hm6_15 _).trans ((hcf6 slot hs64).trans (getMem_of_mem_eq (m5.trans (m4.trans hm03)) _))
    have hcps_15 := c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8 |>.trans c9 |>.trans c10 |>.trans c11 |>.trans c12 |>.trans c13 |>.trans hcM |>.trans c15
    rcases hmode with hm0 | hm1
    · have heq : ¬ (sM.getReg .x25 ≠ sM.getReg .x0) := by rw [hM25, hm0, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq] at pc15
      obtain ⟨b1, cb1, pcb1, mb1, rb1_21, rb1⟩ := ex_add (by omega) .x21 .x26 .x23 (by decide) (codeSlice_at_eq sl.p038 84 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s15 pc15
      obtain ⟨b2, cb2, pcb2, mb2, rb2_21, rb2⟩ := ex_addi (by omega) .x21 .x21 (by decide) (-1) (codeSlice_at_eq sl.p038 85 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b1 pcb1
      obtain ⟨b3, cb3, pcb3, mb3, rb3_22, rb3⟩ := ex_add (by omega) .x22 .x26 .x28 (by decide) (codeSlice_at_eq sl.p038 86 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b2 pcb2
      obtain ⟨b4, cb4, pcb4, mb4, rb4_23, rb4⟩ := ex_addi (by omega) .x23 .x0 (by decide) 0 (codeSlice_at_eq sl.p038 87 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b3 pcb3
      obtain ⟨b5, cb5, pcb5, mb5, rb5_24, rb5⟩ := ex_addi (by omega) .x24 .x0 (by decide) 0 (codeSlice_at_eq sl.p038 88 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b4 pcb4
      obtain ⟨b6, cb6, pcb6, mb6, rb6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_LAUNCH_SUB; omega) (codeSlice_at_eq sl.p038 89 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b5 pcb5
      have hmb : b6.mem = s15.mem := mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans mb1))))
      have hb2_21 : b2.getReg .x21 = BitVec.ofNat 64 (fr.base + fr.b1 - 1) := by
        rw [rb2_21, rb1_21, h15_26, h15_23, ← BitVec.ofNat_add]; exact bv_sub_one (by omega) (by omega)
      refine ⟨b6, _, _, hcps_15.trans cb1 |>.trans cb2 |>.trans cb3 |>.trans cb4 |>.trans cb5 |>.trans cb6, by omega, pcb6,
        hr6.of_mem_eq (hmb.trans hm6_15), fun h => by omega,
        fun _ => ⟨hFr3, fun w hne => by simp only [updateMap, fb]; rw [ite_eq_right hne],
        by rw [(rb6 .x21).trans ((rb5 .x21 (by decide)).trans ((rb4 .x21 (by decide)).trans ((rb3 .x21 (by decide)).trans hb2_21))), hm0]; rfl,
        by rw [(rb6 .x22).trans ((rb5 .x22 (by decide)).trans ((rb4 .x22 (by decide)).trans rb3_22)), (rb2 .x26 (by decide)).trans ((rb1 .x26 (by decide)).trans h15_26), (rb2 .x28 (by decide)).trans ((rb1 .x28 (by decide)).trans h15_28), ← BitVec.ofNat_add, hm0]; rfl,
        by rw [(rb6 .x23).trans ((rb5 .x23 (by decide)).trans rb4_23), MachineState.getReg_x0, hm0]; rfl,
        by rw [(rb6 .x24).trans rb5_24, MachineState.getReg_x0]; rfl⟩,
        hcf0_15.trans (CellControl64.of_memory hmb),
        (rb6 .x29).trans ((rb5 .x29 (by decide)).trans ((rb4 .x29 (by decide)).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h15_29))))),
        (rb6 .x30).trans ((rb5 .x30 (by decide)).trans ((rb4 .x30 (by decide)).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans h15_30)))))⟩
    · have hne : sM.getReg .x25 ≠ sM.getReg .x0 := by rw [hM25, hm1, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne] at pc15
      obtain ⟨b1, cb1, pcb1, mb1, rb1_21, rb1⟩ := ex_sub (by omega) .x21 .x27 .x28 (by decide) (codeSlice_at_eq sl.p038 78 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s15 pc15
      obtain ⟨b2, cb2, pcb2, mb2, rb2_22, rb2⟩ := ex_sub (by omega) .x22 .x27 .x23 (by decide) (codeSlice_at_eq sl.p038 79 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b1 pcb1
      obtain ⟨b3, cb3, pcb3, mb3, rb3_22, rb3⟩ := ex_addi (by omega) .x22 .x22 (by decide) 1 (codeSlice_at_eq sl.p038 80 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b2 pcb2
      obtain ⟨b4, cb4, pcb4, mb4, rb4_23, rb4⟩ := ex_addi (by omega) .x23 .x0 (by decide) 1 (codeSlice_at_eq sl.p038 81 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b3 pcb3
      obtain ⟨b5, cb5, pcb5, mb5, rb5_24, rb5⟩ := ex_addi (by omega) .x24 .x0 (by decide) 0 (codeSlice_at_eq sl.p038 82 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b4 pcb4
      obtain ⟨b6, cb6, pcb6, mb6, rb6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_LAUNCH_SUB; omega) (codeSlice_at_eq sl.p038 83 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b5 pcb5
      have hmb : b6.mem = s15.mem := mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans mb1))))
      have hlen_le : len ≤ fr.stop - fr.base := Nat.min_le_right _ _
      have hb1_21 : b1.getReg .x21 = BitVec.ofNat 64 (fr.stop - len) := by
        rw [rb1_21, h15_27, h15_28]; exact bv_sub_ofNat (by omega) (by omega)
      have hb3_22 : b3.getReg .x22 = BitVec.ofNat 64 (fr.stop - fr.b1 + 1) := by
        rw [rb3_22, rb2_22, (rb1 .x27 (by decide)).trans h15_27, (rb1 .x23 (by decide)).trans h15_23,
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl]
        have hsub : BitVec.ofNat 64 fr.stop - BitVec.ofNat 64 fr.b1 = BitVec.ofNat 64 (fr.stop - fr.b1) := by
          exact bv_sub_ofNat (by omega) (by omega)
        rw [hsub, ← BitVec.ofNat_add]
      refine ⟨b6, _, _, hcps_15.trans cb1 |>.trans cb2 |>.trans cb3 |>.trans cb4 |>.trans cb5 |>.trans cb6, by omega, pcb6,
        hr6.of_mem_eq (hmb.trans hm6_15), fun h => by omega,
        fun _ => ⟨hFr3, fun w hne => by simp only [updateMap, fb]; rw [ite_eq_right hne],
        by rw [(rb6 .x21).trans ((rb5 .x21 (by decide)).trans ((rb4 .x21 (by decide)).trans ((rb3 .x21 (by decide)).trans ((rb2 .x21 (by decide)).trans hb1_21)))), hm1]; rfl,
        by rw [(rb6 .x22).trans ((rb5 .x22 (by decide)).trans ((rb4 .x22 (by decide)).trans hb3_22)), hm1]; rfl,
        by rw [(rb6 .x23).trans ((rb5 .x23 (by decide)).trans rb4_23), MachineState.getReg_x0, hm1]; rfl,
        by rw [(rb6 .x24).trans rb5_24, MachineState.getReg_x0]; rfl⟩,
        hcf0_15.trans (CellControl64.of_memory hmb),
        (rb6 .x29).trans ((rb5 .x29 (by decide)).trans ((rb4 .x29 (by decide)).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h15_29))))),
        (rb6 .x30).trans ((rb5 .x30 (by decide)).trans ((rb4 .x30 (by decide)).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans h15_30)))))⟩

/-- Shared Phase-1 launch helper (`IDX_W3_PH_1_LAUNCH = 7913..7937`, transitioning into `blk44_ph2Launch_at` if `fr.k ≤ fr.b1`). -/
private theorem blk44_ph1Launch_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hmode : fr.mode = 0 ∨ fr.mode = 1) (hb1_2 : 2 ≤ fr.b1) (hb1 : fr.b1 < fr.stop - fr.base)
    (hstop : fr.stop ≤ 1024) (hk : fr.k < fr.stop - fr.base)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_PH_1_LAUNCH)
    (h18 : s0.getReg .x18 = (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * (sp - 1))).address cfg heap)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 36 ∧
      t.pc = pcAt IDX_W3_LAUNCH_SUB ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      (fr.b1 < fr.k →
        w3Words' = w3Words ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.b1 else fr.stop - 1 - fr.k) ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.k + 1 else fr.stop - fr.b1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      (fr.k ≤ fr.b1 →
        HasW3Frame w3Words' (sp - 1) { fr with phase := 2, k := fr.b1 } ∧
        (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 4⟩ →
          w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 5⟩ → w3Words' w = w3Words w) ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + 1 else fr.stop - 1 - fr.b1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.b1 + 1 else fr.stop - 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hfb_ok : ∀ d < 8, (W3Word.mk .w3Persist (fb + d)).placed cfg := fun d hd =>
    w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)
  obtain ⟨s1, c1, pc1, m1, r1_22, r1⟩ := ex_w3_load_word_off (k := 5) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p038 15 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s0 hpc0 hreal0 acc .w3Persist (hfb_ok 5 (by decide)) h18
  obtain ⟨s2, c2, pc2, m2, r2_23, r2⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p038 16 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist (hfb_ok 3 (by decide)) ((r1 .x18 (by decide)).trans h18)
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_PH_1_TO_2; omega)
    .x23 .x22 (codeSlice_at_eq sl.p038 17 (by simp only [List.length_cons, List.length_nil]; decide) rfl) (codeSlice_at_eq sl.p038 18 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s2 pc2
  have hm03 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 fr.k := (r2 .x22 (by decide)).trans (r1_22.trans hFr.2.2.2.2.2.1)
  have h2_23 : s2.getReg .x23 = BitVec.ofNat 64 fr.b1 := r2_23.trans hFr.2.2.2.1
  have h3_18 : s3.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r3 .x18).trans ((r2 .x18 (by decide)).trans ((r1 .x18 (by decide)).trans h18))
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 fr.k := (r3 .x22).trans h2_22
  have h3_23 : s3.getReg .x23 = BitVec.ofNat 64 fr.b1 := (r3 .x23).trans h2_23
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
  by_cases hgt : fr.b1 < fr.k
  · have hlt' : (s2.getReg .x23).toNat < (s2.getReg .x22).toNat := by
      rw [h2_23, h2_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hgt
    rw [ite_eq_left hlt'] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_25, r4⟩ := ex_w3_load_word_off (k := 0) (by omega) .x25 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p038 19 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s3 pc3 (hreal0.of_mem_eq hm03) acc .w3Persist (hfb_ok 0 (by decide)) h3_18
    obtain ⟨s5, c5, pc5, m5, r5_26, r5⟩ := ex_w3_load_word_off (k := 1) (by omega) .x26 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p038 20 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s4 pc4 (hreal0.of_mem_eq (m4.trans hm03)) acc .w3Persist (hfb_ok 1 (by decide)) ((r4 .x18 (by decide)).trans h3_18)
    obtain ⟨s6, c6, pc6, m6, r6_27, r6⟩ := ex_w3_load_word_off (k := 2) (by omega) .x27 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p038 21 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s5 pc5 (hreal0.of_mem_eq (m5.trans (m4.trans hm03))) acc .w3Persist (hfb_ok 2 (by decide)) ((r5 .x18 (by decide)).trans ((r4 .x18 (by decide)).trans h3_18))
    obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_PH_1_SLIDE; omega)
      .x25 .x0 (codeSlice_at_eq sl.p038 22 (by simp only [List.length_cons, List.length_nil]; decide) rfl) (codeSlice_at_eq sl.p038 23 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s6 pc6
    have hm07 : s7.mem = s0.mem := m7.trans (m6.trans (m5.trans (m4.trans hm03)))
    have h6_25 : s6.getReg .x25 = BitVec.ofNat 64 fr.mode := (r6 .x25 (by decide)).trans ((r5 .x25 (by decide)).trans (r4_25.trans hFr.1))
    have h7_22 : s7.getReg .x22 = BitVec.ofNat 64 fr.k := (r7 .x22).trans ((r6 .x22 (by decide)).trans ((r5 .x22 (by decide)).trans ((r4 .x22 (by decide)).trans h3_22)))
    have h7_23 : s7.getReg .x23 = BitVec.ofNat 64 fr.b1 := (r7 .x23).trans ((r6 .x23 (by decide)).trans ((r5 .x23 (by decide)).trans ((r4 .x23 (by decide)).trans h3_23)))
    have h7_26 : s7.getReg .x26 = BitVec.ofNat 64 fr.base := (r7 .x26).trans ((r6 .x26 (by decide)).trans (r5_26.trans hFr.2.1))
    have h7_27 : s7.getReg .x27 = BitVec.ofNat 64 fr.stop := (r7 .x27).trans (r6_27.trans hFr.2.2.1)
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (r7 .x29).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29)))
    have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (r7 .x30).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30)))
    rcases hmode with hm0 | hm1
    · have heq : ¬ (s6.getReg .x25 ≠ s6.getReg .x0) := by rw [h6_25, hm0, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq] at pc7
      obtain ⟨b1, cb1, pcb1, mb1, rb1_21, rb1⟩ := ex_add (by omega) .x21 .x26 .x23 (by decide) (codeSlice_at_eq sl.p038 30 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s7 pc7
      obtain ⟨b2, cb2, pcb2, mb2, rb2_22, rb2⟩ := ex_add (by omega) .x22 .x26 .x22 (by decide) (codeSlice_at_eq sl.p038 31 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b1 pcb1
      obtain ⟨b3, cb3, pcb3, mb3, rb3_22, rb3⟩ := ex_addi (by omega) .x22 .x22 (by decide) 1 (codeSlice_at_eq sl.p038 32 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b2 pcb2
      obtain ⟨b4, cb4, pcb4, mb4, rb4_23, rb4⟩ := ex_addi (by omega) .x23 .x0 (by decide) 1 (codeSlice_at_eq sl.p038 33 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b3 pcb3
      obtain ⟨b5, cb5, pcb5, mb5, rb5_24, rb5⟩ := ex_addi (by omega) .x24 .x0 (by decide) 1 (codeSlice_at_eq sl.p038 34 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b4 pcb4
      obtain ⟨b6, cb6, pcb6, mb6, rb6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_LAUNCH_SUB; omega) (codeSlice_at_eq sl.p038 35 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b5 pcb5
      have hm0b : b6.mem = s0.mem := mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans (mb1.trans hm07)))))
      refine ⟨b6, _, w3Words, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans cb1 |>.trans cb2 |>.trans cb3 |>.trans cb4 |>.trans cb5 |>.trans cb6,
        by omega, pcb6, hreal0.of_mem_eq hm0b, fun _ => ⟨rfl,
        by rw [(rb6 .x21).trans ((rb5 .x21 (by decide)).trans ((rb4 .x21 (by decide)).trans ((rb3 .x21 (by decide)).trans ((rb2 .x21 (by decide)).trans rb1_21)))), h7_26, h7_23, ← BitVec.ofNat_add, hm0]; rfl,
        by rw [(rb6 .x22).trans ((rb5 .x22 (by decide)).trans ((rb4 .x22 (by decide)).trans rb3_22)), rb2_22, (rb1 .x26 (by decide)).trans h7_26, (rb1 .x22 (by decide)).trans h7_22, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hm0]; rfl,
        by rw [(rb6 .x23).trans ((rb5 .x23 (by decide)).trans rb4_23), MachineState.getReg_x0, hm0]; rfl,
        by rw [(rb6 .x24).trans rb5_24, MachineState.getReg_x0]; rfl⟩,
        fun h => by omega, CellControl64.of_memory hm0b,
        (rb6 .x29).trans ((rb5 .x29 (by decide)).trans ((rb4 .x29 (by decide)).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h7_29))))),
        (rb6 .x30).trans ((rb5 .x30 (by decide)).trans ((rb4 .x30 (by decide)).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans h7_30)))))⟩
    · have hne : s6.getReg .x25 ≠ s6.getReg .x0 := by rw [h6_25, hm1, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne] at pc7
      obtain ⟨b1, cb1, pcb1, mb1, rb1_21, rb1⟩ := ex_addi (by omega) .x21 .x27 (by decide) (-1) (codeSlice_at_eq sl.p038 24 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s7 pc7
      obtain ⟨b2, cb2, pcb2, mb2, rb2_21, rb2⟩ := ex_sub (by omega) .x21 .x21 .x22 (by decide) (codeSlice_at_eq sl.p038 25 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b1 pcb1
      obtain ⟨b3, cb3, pcb3, mb3, rb3_22, rb3⟩ := ex_sub (by omega) .x22 .x27 .x23 (by decide) (codeSlice_at_eq sl.p038 26 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b2 pcb2
      obtain ⟨b4, cb4, pcb4, mb4, rb4_23, rb4⟩ := ex_addi (by omega) .x23 .x0 (by decide) 0 (codeSlice_at_eq sl.p038 27 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b3 pcb3
      obtain ⟨b5, cb5, pcb5, mb5, rb5_24, rb5⟩ := ex_addi (by omega) .x24 .x0 (by decide) 1 (codeSlice_at_eq sl.p038 28 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b4 pcb4
      obtain ⟨b6, cb6, pcb6, mb6, rb6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_LAUNCH_SUB; omega) (codeSlice_at_eq sl.p038 29 (by simp only [List.length_cons, List.length_nil]; decide) rfl) b5 pcb5
      have hm0b : b6.mem = s0.mem := mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans (mb1.trans hm07)))))
      have hb1_21 : b1.getReg .x21 = BitVec.ofNat 64 (fr.stop - 1) := by rw [rb1_21, h7_27]; exact bv_sub_one (by omega) (by omega)
      have hb2_21 : b2.getReg .x21 = BitVec.ofNat 64 (fr.stop - 1 - fr.k) := by
        rw [rb2_21, hb1_21, (rb1 .x22 (by decide)).trans h7_22]; exact bv_sub_ofNat (by omega) (by omega)
      have hb3_22 : b3.getReg .x22 = BitVec.ofNat 64 (fr.stop - fr.b1) := by
        rw [rb3_22, (rb2 .x27 (by decide)).trans ((rb1 .x27 (by decide)).trans h7_27), (rb2 .x23 (by decide)).trans ((rb1 .x23 (by decide)).trans h7_23)]
        exact bv_sub_ofNat (by omega) (by omega)
      refine ⟨b6, _, w3Words, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans cb1 |>.trans cb2 |>.trans cb3 |>.trans cb4 |>.trans cb5 |>.trans cb6,
        by omega, pcb6, hreal0.of_mem_eq hm0b, fun _ => ⟨rfl,
        by rw [(rb6 .x21).trans ((rb5 .x21 (by decide)).trans ((rb4 .x21 (by decide)).trans ((rb3 .x21 (by decide)).trans hb2_21))), hm1]; rfl,
        by rw [(rb6 .x22).trans ((rb5 .x22 (by decide)).trans ((rb4 .x22 (by decide)).trans hb3_22)), hm1]; rfl,
        by rw [(rb6 .x23).trans ((rb5 .x23 (by decide)).trans rb4_23), MachineState.getReg_x0, hm1]; rfl,
        by rw [(rb6 .x24).trans rb5_24, MachineState.getReg_x0]; rfl⟩,
        fun h => by omega, CellControl64.of_memory hm0b,
        (rb6 .x29).trans ((rb5 .x29 (by decide)).trans ((rb4 .x29 (by decide)).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h7_29))))),
        (rb6 .x30).trans ((rb5 .x30 (by decide)).trans ((rb4 .x30 (by decide)).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans h7_30)))))⟩
  · -- `fr.k ≤ fr.b1`: transition to Phase 2 (`phase := 2, k := fr.b1`) via `blk44_ph2Launch_at`!
    have hnot : ¬ ((s2.getReg .x23).toNat < (s2.getReg .x22).toNat) := by
      rw [h2_23, h2_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_24, r4⟩ := ex_addi (by omega) .x24 .x0 (by decide) 2 (codeSlice_at_eq sl.p038 36 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s3 pc3
    have h4_24 : s4.getReg .x24 = BitVec.ofNat 64 2 := by rw [r4_24, MachineState.getReg_x0]; rfl
    have h4_18 : s4.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r4 .x18 (by decide)).trans h3_18
    obtain ⟨s5, c5, pc5, hr5, hcf5, r5⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x24 (by decide)
      (codeSlice_at_eq sl.p038 37 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s4 pc4 (hreal0.of_mem_eq (m4.trans hm03)) acc .w3Persist (hfb_ok 4 (by decide)) h4_18
    obtain ⟨s6, c6, pc6, hr6, hcf6, r6⟩ := ex_w3_store_word_off (k := 5) (by omega) .x18 .x23 (by decide)
      (codeSlice_at_eq sl.p038 38 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s5 pc5 hr5 acc .w3Persist (hfb_ok 5 (by decide)) ((r5 .x18).trans h4_18)
    obtain ⟨s7, c7, pc7, m7, r7⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_PH_2_LAUNCH; omega)
      (codeSlice_at_eq sl.p038 39 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s6 pc6
    have h5_23 : s5.getReg .x23 = BitVec.ofNat 64 fr.b1 := (r5 .x23).trans ((r4 .x23 (by decide)).trans h3_23)
    have hFr2 : HasW3Frame (updateMap (updateMap w3Words ⟨.w3Persist, fb + 4⟩ (s4.getReg .x24)) ⟨.w3Persist, fb + 5⟩ (s5.getReg .x23))
        (sp - 1) { fr with phase := 2, k := fr.b1 } := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        have h2 : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
        simp [updateMap, h1, h2, fb]; exact hFr.1
      · have h1 : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        have h2 : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
        simp [updateMap, h1, h2, fb]; exact hFr.2.1
      · have h1 : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        have h2 : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
        simp [updateMap, h1, h2, fb]; exact hFr.2.2.1
      · have h1 : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        have h2 : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
        simp [updateMap, h1, h2, fb]; exact hFr.2.2.2.1
      · have h2 : (W3Word.mk .w3Persist (fb + 4)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
        simp [updateMap, h2, fb, h4_24]
      · simp [updateMap, fb, h5_23]
      · have h1 : (W3Word.mk .w3Persist (fb + 6)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        have h2 : (W3Word.mk .w3Persist (fb + 6)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
        simp [updateMap, h1, h2, fb]; exact hFr.2.2.2.2.2.2.1
      · have h1 : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
        have h2 : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
        simp [updateMap, h1, h2, fb]; exact hFr.2.2.2.2.2.2.2
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (r7 .x29).trans ((r6 .x29).trans ((r5 .x29).trans ((r4 .x29 (by decide)).trans h3_29)))
    have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (r7 .x30).trans ((r6 .x30).trans ((r5 .x30).trans ((r4 .x30 (by decide)).trans h3_30)))
    obtain ⟨t, bsP, w3W', hcP, hbsP, hpcP, hrP, hGe2, _, hcfP, h29P, h30P⟩ :=
      blk44_ph2Launch_at { fr with phase := 2, k := fr.b1 } hw3 hsp1 hsp2 hmode hb1_2 hb1 hstop le_rfl (fun h => by dsimp only at h; omega) hFr2 acc
        s7 pc7 ((r7 .x18).trans ((r6 .x18).trans ((r5 .x18).trans h4_18))) h7_29 (hr6.of_mem_eq m7)
    obtain ⟨hwEq, hP21, hP22, hP23, hP24⟩ := hGe2 hb1_2
    refine ⟨t, _, w3W', c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans hcP,
      by omega, hpcP, hrP, fun h => by omega,
      fun _ => ⟨hwEq ▸ hFr2, fun w h4 h5 => by rw [hwEq]; simp only [updateMap, fb]; rw [ite_eq_right h5, ite_eq_right h4],
        hP21, hP22, hP23, hP24⟩,
      fun slot hs64 => (hcfP slot hs64).trans ((getMem_of_mem_eq m7 _).trans ((hcf6 slot hs64).trans ((hcf5 slot hs64).trans (getMem_of_mem_eq (m4.trans hm03) _)))),
      h29P, h30P.trans h7_30⟩

/-- Shared dispatch entry at PC `7859..7890`: loads frame ptr `x18` and routes `fr.phase ∈ {0, 1, 2, 3}` to
`IDX_W3_PH_0_DONE (7902)`, `IDX_W3_PH_1_STEP (7910)`, `IDX_W3_PH_2_STEP (7938)`, or `7890`! -/
private theorem blk44_phase_router_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hph : fr.phase < 4)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt 7859)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs,
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 34 ∧
      t.pc = pcAt (match fr.phase with | 0 => IDX_W3_PH_0_DONE | 1 => IDX_W3_PH_1_STEP | 2 => IDX_W3_PH_2_STEP | _ => 7890) ∧
      t.mem = s0.mem ∧
      t.getReg .x18 = (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * (sp - 1))).address cfg heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
    sl.p033 sl.p034 sl.p035 s0 hpc0 h29 hreal0 acc hWSp
  obtain ⟨s2, c2, pc2, m2, r2_24, r2⟩ := ex_w3_load_word_off (k := 4) (by omega) .x24 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p036 0 (by decide) rfl) s1 pc1 (hreal0.of_mem_eq m1) acc .w3Persist
    (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE, W3P_FRAME_STRIDE]; omega)) r1_18
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_PH_0_DONE; omega)
    .x24 .x0 (codeSlice_at_eq sl.p036 1 (by decide) rfl) (codeSlice_at_eq sl.p036 2 (by decide) rfl) s2 pc2
  have h2_24 : s2.getReg .x24 = BitVec.ofNat 64 fr.phase := r2_24.trans hFr.2.2.2.2.1
  have h3_18 : s3.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r3 .x18).trans ((r2 .x18 (by decide)).trans r1_18)
  have h3_24 : s3.getReg .x24 = BitVec.ofNat 64 fr.phase := (r3 .x24).trans h2_24
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide) (by decide)).trans h29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide) (by decide) (by decide)))
  have hm03 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have hph_cases : fr.phase = 0 ∨ fr.phase = 1 ∨ fr.phase = 2 ∨ fr.phase = 3 := by omega
  rcases hph_cases with hp0 | hp1 | hp2 | hp3
  · have heq : ¬ (s2.getReg .x24 ≠ s2.getReg .x0) := by rw [h2_24, hp0, MachineState.getReg_x0]; decide
    rw [ite_eq_right heq] at pc3
    exact ⟨s3, _, c1.trans c2 |>.trans c3, by omega, by rw [hp0]; exact pc3, hm03, h3_18, h3_29, h3_30⟩
  · have hne0 : s2.getReg .x24 ≠ s2.getReg .x0 := by rw [h2_24, hp1, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne0] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_25, r4⟩ := ex_addi (by omega) .x25 .x0 (by decide) 1 (codeSlice_at_eq sl.p036 3 (by decide) rfl) s3 pc3
    obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_PH_1_STEP; omega)
      .x24 .x25 (codeSlice_at_eq sl.p036 4 (by decide) rfl) (codeSlice_at_eq sl.p036 5 (by decide) rfl) s4 pc4
    have heq1 : ¬ (s4.getReg .x24 ≠ s4.getReg .x25) := by rw [r4 .x24 (by decide), h3_24, hp1, r4_25, MachineState.getReg_x0]; decide
    rw [ite_eq_right heq1] at pc5
    exact ⟨s5, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5, by omega, by rw [hp1]; exact pc5,
      m5.trans (m4.trans hm03), (r5 .x18).trans ((r4 .x18 (by decide)).trans h3_18),
      (r5 .x29).trans ((r4 .x29 (by decide)).trans h3_29), (r5 .x30).trans ((r4 .x30 (by decide)).trans h3_30)⟩
  · have hne0 : s2.getReg .x24 ≠ s2.getReg .x0 := by rw [h2_24, hp2, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne0] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_25, r4⟩ := ex_addi (by omega) .x25 .x0 (by decide) 1 (codeSlice_at_eq sl.p036 3 (by decide) rfl) s3 pc3
    obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_PH_1_STEP; omega)
      .x24 .x25 (codeSlice_at_eq sl.p036 4 (by decide) rfl) (codeSlice_at_eq sl.p036 5 (by decide) rfl) s4 pc4
    have hne1 : s4.getReg .x24 ≠ s4.getReg .x25 := by rw [r4 .x24 (by decide), h3_24, hp2, r4_25, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne1] at pc5
    obtain ⟨s6, c6, pc6, m6, r6_25, r6⟩ := ex_addi (by omega) .x25 .x0 (by decide) 2 (codeSlice_at_eq sl.p036 6 (by decide) rfl) s5 pc5
    obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_PH_2_STEP; omega)
      .x24 .x25 (codeSlice_at_eq sl.p036 7 (by decide) rfl) (codeSlice_at_eq sl.p036 8 (by decide) rfl) s6 pc6
    have heq2 : ¬ (s6.getReg .x24 ≠ s6.getReg .x25) := by rw [r6 .x24 (by decide), r5 .x24, r4 .x24 (by decide), h3_24, hp2, r6_25, MachineState.getReg_x0]; decide
    rw [ite_eq_right heq2] at pc7
    exact ⟨s7, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7, by omega, by rw [hp2]; exact pc7,
      m7.trans (m6.trans (m5.trans (m4.trans hm03))),
      (r7 .x18).trans ((r6 .x18 (by decide)).trans ((r5 .x18).trans ((r4 .x18 (by decide)).trans h3_18))),
      (r7 .x29).trans ((r6 .x29 (by decide)).trans ((r5 .x29).trans ((r4 .x29 (by decide)).trans h3_29))),
      (r7 .x30).trans ((r6 .x30 (by decide)).trans ((r5 .x30).trans ((r4 .x30 (by decide)).trans h3_30)))⟩
  · have hne0 : s2.getReg .x24 ≠ s2.getReg .x0 := by rw [h2_24, hp3, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne0] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_25, r4⟩ := ex_addi (by omega) .x25 .x0 (by decide) 1 (codeSlice_at_eq sl.p036 3 (by decide) rfl) s3 pc3
    obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_PH_1_STEP; omega)
      .x24 .x25 (codeSlice_at_eq sl.p036 4 (by decide) rfl) (codeSlice_at_eq sl.p036 5 (by decide) rfl) s4 pc4
    have hne1 : s4.getReg .x24 ≠ s4.getReg .x25 := by rw [r4 .x24 (by decide), h3_24, hp3, r4_25, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne1] at pc5
    obtain ⟨s6, c6, pc6, m6, r6_25, r6⟩ := ex_addi (by omega) .x25 .x0 (by decide) 2 (codeSlice_at_eq sl.p036 6 (by decide) rfl) s5 pc5
    obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_PH_2_STEP; omega)
      .x24 .x25 (codeSlice_at_eq sl.p036 7 (by decide) rfl) (codeSlice_at_eq sl.p036 8 (by decide) rfl) s6 pc6
    have hne2 : s6.getReg .x24 ≠ s6.getReg .x25 := by rw [r6 .x24 (by decide), r5 .x24, r4 .x24 (by decide), h3_24, hp3, r6_25, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne2] at pc7
    exact ⟨s7, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7, by omega, by rw [hp3]; exact pc7,
      m7.trans (m6.trans (m5.trans (m4.trans hm03))),
      (r7 .x18).trans ((r6 .x18 (by decide)).trans ((r5 .x18).trans ((r4 .x18 (by decide)).trans h3_18))),
      (r7 .x29).trans ((r6 .x29 (by decide)).trans ((r5 .x29).trans ((r4 .x29 (by decide)).trans h3_29))),
      (r7 .x30).trans ((r6 .x30 (by decide)).trans ((r5 .x30).trans ((r4 .x30 (by decide)).trans h3_30)))⟩

/-- Phase-0 → Phase-1 transition (`7859 → 7902 → PH_1_LAUNCH`): sets `phase := 1, k := stop - base - 1`
and launches the first Phase-1 sub-block (or Phase-2 directly if `stop - base = b1 + 1`)! -/
theorem blk44_phase0_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hph0 : fr.phase = 0)
    (hmode : fr.mode = 0 ∨ fr.mode = 1) (hb1_2 : 2 ≤ fr.b1) (hb1 : fr.b1 < fr.stop - fr.base)
    (hstop : fr.stop ≤ 1024)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt 7859)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let k0 := fr.stop - fr.base - 1
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 80 ∧
      t.pc = pcAt IDX_W3_LAUNCH_SUB ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 4⟩ →
        w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 5⟩ → w3Words' w = w3Words w) ∧
      (fr.b1 < k0 →
        HasW3Frame w3Words' (sp - 1) { fr with phase := 1, k := k0 } ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.b1 else fr.stop - 1 - k0) ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + k0 + 1 else fr.stop - fr.b1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      (k0 ≤ fr.b1 →
        HasW3Frame w3Words' (sp - 1) { fr with phase := 2, k := fr.b1 } ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + 1 else fr.stop - 1 - fr.b1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.b1 + 1 else fr.stop - 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  intro k0
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hfb_ok : ∀ d < 8, (W3Word.mk .w3Persist (fb + d)).placed cfg := fun d hd =>
    w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)
  obtain ⟨sR, bsR, cR, hbsR, pcR, mR, rR18, rR29, rR30⟩ :=
    blk44_phase_router_at fr hcfg hw3 hsp1 hsp2 (by omega) hWSp hFr acc s0 hpc0 h29 hreal0
  rw [hph0] at pcR
  obtain ⟨s1, c1, pc1, m1, r1_21, r1⟩ := ex_w3_load_word_off (k := 1) (by omega) .x21 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p038 4 (by simp only [List.length_cons, List.length_nil]; decide) rfl) sR pcR (hreal0.of_mem_eq mR) acc .w3Persist (hfb_ok 1 (by decide)) rR18
  obtain ⟨s2, c2, pc2, m2, r2_22, r2⟩ := ex_w3_load_word_off (k := 2) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p038 5 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s1 pc1 (hreal0.of_mem_eq (m1.trans mR)) acc .w3Persist (hfb_ok 2 (by decide)) ((r1 .x18 (by decide)).trans rR18)
  obtain ⟨s3, c3, pc3, m3, r3_22, r3⟩ := ex_sub (by omega) .x22 .x22 .x21 (by decide) (codeSlice_at_eq sl.p038 6 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s2 pc2
  obtain ⟨s4, c4, pc4, m4, r4_22, r4⟩ := ex_addi (by omega) .x22 .x22 (by decide) (-1) (codeSlice_at_eq sl.p038 7 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s3 pc3
  obtain ⟨s5, c5, pc5, m5, r5_23, r5⟩ := ex_addi (by omega) .x23 .x0 (by decide) 1 (codeSlice_at_eq sl.p038 8 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s4 pc4
  have h5_18 : s5.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap :=
    (r5 .x18 (by decide)).trans ((r4 .x18 (by decide)).trans ((r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans ((r1 .x18 (by decide)).trans rR18))))
  have h5_23 : s5.getReg .x23 = BitVec.ofNat 64 1 := by rw [r5_23, MachineState.getReg_x0]; rfl
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 k0 := by
    rw [r4_22, r3_22, r2_22, hFr.2.2.1, (r2 .x21 (by decide)).trans (r1_21.trans hFr.2.1)]
    have hsub : BitVec.ofNat 64 fr.stop - BitVec.ofNat 64 fr.base = BitVec.ofNat 64 (fr.stop - fr.base) := by
      exact bv_sub_ofNat (by omega) (by omega)
    rw [hsub]; exact bv_sub_one (by omega) (by omega)
  have hm05 : s5.mem = s0.mem := m5.trans (m4.trans (m3.trans (m2.trans (m1.trans mR))))
  obtain ⟨s6, c6, pc6, hr6, hcf6, r6⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x23 (by decide)
    (codeSlice_at_eq sl.p038 9 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s5 pc5 (hreal0.of_mem_eq hm05) acc .w3Persist (hfb_ok 4 (by decide)) h5_18
  obtain ⟨s7, c7, pc7, hr7, hcf7, r7⟩ := ex_w3_store_word_off (k := 5) (by omega) .x18 .x22 (by decide)
    (codeSlice_at_eq sl.p038 10 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s6 pc6 hr6 acc .w3Persist (hfb_ok 5 (by decide)) ((r6 .x18).trans h5_18)
  obtain ⟨s8, c8, pc8, m8, r8⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_PH_1_LAUNCH; omega)
    (codeSlice_at_eq sl.p038 11 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s7 pc7
  have h6_22 : s6.getReg .x22 = BitVec.ofNat 64 k0 := (r6 .x22).trans ((r5 .x22 (by decide)).trans h4_22)
  have hFr1 : HasW3Frame (updateMap (updateMap w3Words ⟨.w3Persist, fb + 4⟩ (s5.getReg .x23)) ⟨.w3Persist, fb + 5⟩ (s6.getReg .x22))
      (sp - 1) { fr with phase := 1, k := k0 } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h2 : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, h1, h2, fb]; exact hFr.1
    · have h1 : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h2 : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, h1, h2, fb]; exact hFr.2.1
    · have h1 : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h2 : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, h1, h2, fb]; exact hFr.2.2.1
    · have h1 : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h2 : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, h1, h2, fb]; exact hFr.2.2.2.1
    · have h2 : (W3Word.mk .w3Persist (fb + 4)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, h2, fb, h5_23]
    · simp [updateMap, fb, h6_22]
    · have h1 : (W3Word.mk .w3Persist (fb + 6)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h2 : (W3Word.mk .w3Persist (fb + 6)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, h1, h2, fb]; exact hFr.2.2.2.2.2.2.1
    · have h1 : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h2 : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, h1, h2, fb]; exact hFr.2.2.2.2.2.2.2
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap :=
    (r8 .x29).trans ((r7 .x29).trans ((r6 .x29).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans rR29)))))))
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 :=
    (r8 .x30).trans ((r7 .x30).trans ((r6 .x30).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans rR30)))))))
  obtain ⟨t, bsP, w3W', hcP, hbsP, hpcP, hrP, hGt, hLe, hcfP, h29P, h30P⟩ :=
    blk44_ph1Launch_at { fr with phase := 1, k := k0 } hw3 hsp1 hsp2 hmode hb1_2 hb1 hstop (by dsimp [k0]; omega) hFr1 acc
      s8 pc8 ((r8 .x18).trans ((r7 .x18).trans ((r6 .x18).trans h5_18))) h8_29 (hr7.of_mem_eq m8)
  refine ⟨t, _, w3W', cR.trans c1 |>.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8 |>.trans hcP,
    by omega, hpcP, hrP, ?_, ?_, ?_,
    fun slot hs64 => (hcfP slot hs64).trans ((getMem_of_mem_eq m8 _).trans ((hcf7 slot hs64).trans ((hcf6 slot hs64).trans (getMem_of_mem_eq hm05 _)))),
    h29P, h30P.trans h8_30⟩
  · intro w h4 h5
    by_cases hgt : fr.b1 < k0
    · rw [(hGt hgt).1]; simp only [updateMap, fb]; rw [ite_eq_right h5, ite_eq_right h4]
    · rw [(hLe (by dsimp only; omega)).2.1 w h4 h5]; simp only [updateMap, fb]; rw [ite_eq_right h5, ite_eq_right h4]
  · intro hgt; obtain ⟨hwEq, h21, h22, h23, h24⟩ := hGt hgt; exact ⟨hwEq ▸ hFr1, h21, h22, h23, h24⟩
  · intro hle; obtain ⟨hF2, _, h21, h22, h23, h24⟩ := hLe hle; exact ⟨hF2, h21, h22, h23, h24⟩

/-- Phase-1 step (`7859 → 7910 → PH_1_LAUNCH`): decrements `fr.k := fr.k - 1`, then launches Phase-1 (`k' > b1`)
or transitions to Phase-2 (`k' = b1`, launching `k = b1`)! -/
theorem blk44_phase1_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hph1 : fr.phase = 1)
    (hmode : fr.mode = 0 ∨ fr.mode = 1) (hb1_2 : 2 ≤ fr.b1) (hb1 : fr.b1 < fr.stop - fr.base)
    (hstop : fr.stop ≤ 1024) (hk_lo : fr.b1 < fr.k) (hk_hi : fr.k < fr.stop - fr.base)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt 7859)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let k' := fr.k - 1
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 80 ∧
      t.pc = pcAt IDX_W3_LAUNCH_SUB ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 4⟩ →
        w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 5⟩ → w3Words' w = w3Words w) ∧
      (fr.b1 < k' →
        HasW3Frame w3Words' (sp - 1) { fr with k := k' } ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.b1 else fr.stop - 1 - k') ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + k' + 1 else fr.stop - fr.b1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      (k' ≤ fr.b1 →
        HasW3Frame w3Words' (sp - 1) { fr with phase := 2, k := fr.b1 } ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + 1 else fr.stop - 1 - fr.b1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.b1 + 1 else fr.stop - 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  intro k'
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hfb_ok : ∀ d < 8, (W3Word.mk .w3Persist (fb + d)).placed cfg := fun d hd =>
    w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)
  obtain ⟨sR, bsR, cR, hbsR, pcR, mR, rR18, rR29, rR30⟩ :=
    blk44_phase_router_at fr hcfg hw3 hsp1 hsp2 (by omega) hWSp hFr acc s0 hpc0 h29 hreal0
  rw [hph1] at pcR
  obtain ⟨s1, c1, pc1, m1, r1_22, r1⟩ := ex_w3_load_word_off (k := 5) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p038 12 (by simp only [List.length_cons, List.length_nil]; decide) rfl) sR pcR (hreal0.of_mem_eq mR) acc .w3Persist (hfb_ok 5 (by decide)) rR18
  obtain ⟨s2, c2, pc2, m2, r2_22, r2⟩ := ex_addi (by omega) .x22 .x22 (by decide) (-1) (codeSlice_at_eq sl.p038 13 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s1 pc1
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 k' := by rw [r2_22, r1_22, hFr.2.2.2.2.2.1]; exact bv_sub_one (by omega) (by omega)
  have h2_18 : s2.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r2 .x18 (by decide)).trans ((r1 .x18 (by decide)).trans rR18)
  obtain ⟨s3, c3, pc3, hr3, hcf3, r3⟩ := ex_w3_store_word_off (k := 5) (by omega) .x18 .x22 (by decide)
    (codeSlice_at_eq sl.p038 14 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s2 pc2 (hreal0.of_mem_eq (m2.trans (m1.trans mR))) acc .w3Persist (hfb_ok 5 (by decide)) h2_18
  have hFr' : HasW3Frame (updateMap w3Words ⟨.w3Persist, fb + 5⟩ (s2.getReg .x22)) (sp - 1) { fr with k := k' } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hne : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.1
    · have hne : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 4)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.2.1
    · simp [updateMap, fb, h2_22]
    · have hne : (W3Word.mk .w3Persist (fb + 6)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.2.2
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans rR29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (r3 .x30).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans rR30))
  obtain ⟨t, bsP, w3W', hcP, hbsP, hpcP, hrP, hGt, hLe, hcfP, h29P, h30P⟩ :=
    blk44_ph1Launch_at { fr with k := k' } hw3 hsp1 hsp2 hmode hb1_2 hb1 hstop (by dsimp [k']; omega) hFr' acc
      s3 pc3 ((r3 .x18).trans h2_18) h3_29 hr3
  refine ⟨t, _, w3W', cR.trans c1 |>.trans c2 |>.trans c3 |>.trans hcP, by omega, hpcP, hrP, ?_, ?_, ?_,
    fun slot hs64 => (hcfP slot hs64).trans ((hcf3 slot hs64).trans (getMem_of_mem_eq (m2.trans (m1.trans mR)) _)),
    h29P, h30P.trans h3_30⟩
  · intro w h4 h5
    by_cases hgt : fr.b1 < k'
    · rw [(hGt hgt).1]; simp only [updateMap, fb]; rw [ite_eq_right h5]
    · rw [(hLe (by dsimp only; omega)).2.1 w h4 h5]; simp only [updateMap, fb]; rw [ite_eq_right h5]
  · intro hgt; obtain ⟨hwEq, h21, h22, h23, h24⟩ := hGt hgt; exact ⟨hwEq ▸ hFr', h21, h22, h23, h24⟩
  · intro hle; obtain ⟨hF2, _, h21, h22, h23, h24⟩ := hLe hle; exact ⟨hF2, h21, h22, h23, h24⟩

/-- Phase-2 step (`7859 → 7938 → PH_2_LAUNCH`): decrements `fr.k := fr.k - 1`, then launches Phase-2 (`2 ≤ k'`)
or transitions to Phase-3 (`k' < 2`)! -/
theorem blk44_phase2_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hph2 : fr.phase = 2)
    (hmode : fr.mode = 0 ∨ fr.mode = 1) (hb1_2 : 2 ≤ fr.b1) (hb1 : fr.b1 < fr.stop - fr.base)
    (hstop : fr.stop ≤ 1024) (hk_lo : 2 ≤ fr.k) (hk_hi : fr.k ≤ fr.b1) (hbL1_64 : cfg.betaLvl1 ≤ 64)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt 7859)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let k' := fr.k - 1
    let len := min (fr.b1 + cfg.betaLvl1 - 1) (fr.stop - fr.base)
    ∃ t bs w3Words',
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 70 ∧
      t.pc = pcAt IDX_W3_LAUNCH_SUB ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words' ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 4⟩ →
        w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 5⟩ → w3Words' w = w3Words w) ∧
      (2 ≤ k' →
        HasW3Frame w3Words' (sp - 1) { fr with k := k' } ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + 1 else fr.stop - 1 - k') ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + k' + 1 else fr.stop - 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      (k' < 2 →
        HasW3Frame w3Words' (sp - 1) { fr with phase := 3, k := k' } ∧
        t.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.b1 - 1 else fr.stop - len) ∧
        t.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + len else fr.stop - fr.b1 + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 0 else 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 0) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  intro k' len
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hfb_ok : ∀ d < 8, (W3Word.mk .w3Persist (fb + d)).placed cfg := fun d hd =>
    w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)
  obtain ⟨sR, bsR, cR, hbsR, pcR, mR, rR18, rR29, rR30⟩ :=
    blk44_phase_router_at fr hcfg hw3 hsp1 hsp2 (by omega) hWSp hFr acc s0 hpc0 h29 hreal0
  rw [hph2] at pcR
  obtain ⟨s1, c1, pc1, m1, r1_22, r1⟩ := ex_w3_load_word_off (k := 5) (by omega) .x22 .x18 (by decide) (by decide)
    (codeSlice_at_eq sl.p038 40 (by simp only [List.length_cons, List.length_nil]; decide) rfl) sR pcR (hreal0.of_mem_eq mR) acc .w3Persist (hfb_ok 5 (by decide)) rR18
  obtain ⟨s2, c2, pc2, m2, r2_22, r2⟩ := ex_addi (by omega) .x22 .x22 (by decide) (-1) (codeSlice_at_eq sl.p038 41 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s1 pc1
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 k' := by rw [r2_22, r1_22, hFr.2.2.2.2.2.1]; exact bv_sub_one (by omega) (by omega)
  have h2_18 : s2.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r2 .x18 (by decide)).trans ((r1 .x18 (by decide)).trans rR18)
  obtain ⟨s3, c3, pc3, hr3, hcf3, r3⟩ := ex_w3_store_word_off (k := 5) (by omega) .x18 .x22 (by decide)
    (codeSlice_at_eq sl.p038 42 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s2 pc2 (hreal0.of_mem_eq (m2.trans (m1.trans mR))) acc .w3Persist (hfb_ok 5 (by decide)) h2_18
  have hFr' : HasW3Frame (updateMap w3Words ⟨.w3Persist, fb + 5⟩ (s2.getReg .x22)) (sp - 1) { fr with k := k' } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hne : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.1
    · have hne : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 4)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.2.1
    · simp [updateMap, fb, h2_22]
    · have hne : (W3Word.mk .w3Persist (fb + 6)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.2.1
    · have hne : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 5⟩ := by intro h; injection h; omega
      simp [updateMap, hne, fb]; exact hFr.2.2.2.2.2.2.2
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans rR29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (r3 .x30).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans rR30))
  obtain ⟨t, bsP, w3W', hcP, hbsP, hpcP, hrP, hGe2, hLt2, hcfP, h29P, h30P⟩ :=
    blk44_ph2Launch_at { fr with k := k' } hw3 hsp1 hsp2 hmode hb1_2 hb1 hstop (by dsimp [k']; omega) (fun _ => hbL1_64) hFr' acc
      s3 pc3 ((r3 .x18).trans h2_18) h3_29 hr3
  refine ⟨t, _, w3W', cR.trans c1 |>.trans c2 |>.trans c3 |>.trans hcP, by omega, hpcP, hrP, ?_, ?_, ?_,
    fun slot hs64 => (hcfP slot hs64).trans ((hcf3 slot hs64).trans (getMem_of_mem_eq (m2.trans (m1.trans mR)) _)),
    h29P, h30P.trans h3_30⟩
  · intro w h4 h5
    by_cases h2 : 2 ≤ k'
    · rw [(hGe2 h2).1]; simp only [updateMap, fb]; rw [ite_eq_right h5]
    · rw [(hLt2 (by dsimp only; omega)).2.1 w h4]; simp only [updateMap, fb]; rw [ite_eq_right h5]
  · intro h2; obtain ⟨hwEq, h21, h22, h23, h24⟩ := hGe2 h2; exact ⟨hwEq ▸ hFr', h21, h22, h23, h24⟩
  · intro hlt; obtain ⟨hF3, _, h21, h22, h23, h24⟩ := hLt2 hlt; exact ⟨hF3, h21, h22, h23, h24⟩

/-- Phase-3 completion (`7859 → 7890..7901`):
if `lastChanged = true`, restarts the frame at `IDX_W3_FRAME_START`; else proceeds to `IDX_W3_PH_4_TRIM`! -/
theorem blk44_phase3_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap sp : Nat} (fr : W3Frame) {lastChanged : Bool}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hph3 : fr.phase = 3)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWLC : w3Words ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastChanged then 1 else 0))
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt 7859)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs,
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 48 ∧
      t.pc = pcAt (if lastChanged then IDX_W3_FRAME_START else IDX_W3_PH_4_TRIM) ∧
      t.mem = s0.mem ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  obtain ⟨sR, bsR, cR, hbsR, pcR, mR, _, rR29, rR30⟩ :=
    blk44_phase_router_at fr hcfg hw3 hsp1 hsp2 (by omega) hWSp hFr acc s0 hpc0 h29 hreal0
  rw [hph3] at pcR
  obtain ⟨s1, c1, pc1, m1, r1_19, r1⟩ := ex_loadWordAddrConst (by omega) .x19 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 9 (w3Persist_lt hcfg 9 (by decide)) sl.p037 sR pcR rR29
  obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word (by omega) .x21 .x19 (by decide)
    (codeSlice_at_eq sl.p038 0 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s1 pc1 (hreal0.of_mem_eq (m1.trans mR)) acc ⟨.w3Persist, W3P_RET_FLAG⟩ (w3Persist_placed 9 (by decide)) r1_19
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_beq_jal (by omega) (by unfold IDX_W3_FRAME_START; omega)
    .x21 .x0 (codeSlice_at_eq sl.p038 1 (by simp only [List.length_cons, List.length_nil]; decide) rfl) (codeSlice_at_eq sl.p038 2 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s2 pc2
  have hm03 : s3.mem = s0.mem := m3.trans (m2.trans (m1.trans mR))
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans rR29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (r3 .x30).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans rR30))
  cases hlc : lastChanged with
  | true =>
    have hne : ¬ (s2.getReg .x21 = s2.getReg .x0) := by rw [r2_21, hWLC, hlc, MachineState.getReg_x0]; decide
    rw [ite_eq_right hne] at pc3
    exact ⟨s3, _, cR.trans c1 |>.trans c2 |>.trans c3, by omega, pc3, hm03, h3_29, h3_30⟩
  | false =>
    have heq : s2.getReg .x21 = s2.getReg .x0 := by rw [r2_21, hWLC, hlc, MachineState.getReg_x0]; decide
    rw [ite_eq_left heq] at pc3
    obtain ⟨s4, c4, pc4, m4, r4⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_PH_4_TRIM; omega)
      (codeSlice_at_eq sl.p038 3 (by simp only [List.length_cons, List.length_nil]; decide) rfl) s3 pc3
    exact ⟨s4, _, cR.trans c1 |>.trans c2 |>.trans c3 |>.trans c4, by omega, pc4, m4.trans hm03, (r4 .x29).trans h3_29, (r4 .x30).trans h3_30⟩


/-- Shared determinant-ratio check inside the Phase-4 trim loop (`145` insns, used at PC `8048` for Dual
and PC `8286` for Slide): computes `wide[2] := det[aIdx - 1] * det[bIdx + 1] - det[aIdx] * det[bIdx]`,
tests `isNegativeX20`:
- If `det[aIdx - 1] * det[bIdx + 1] < det[aIdx] * det[bIdx]` (trim condition holds), falls through to `start + 145`;
- Else jumps to `launchIdx`! -/
private theorem ex_w3_trim_det_cmp {cfg : BkzConfig} {regions : Option MemoryRegions}
    {start launchIdx heap L sp i1 i2 aIdx bIdx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hb : start + 146 < 2 ^ 18) (hl : launchIdx < 2 ^ 18)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hi1 : i1 < 8) (hi2 : i2 < 8)
    (ha1 : 1 ≤ aIdx) (ha : aIdx ≤ 1024) (hb1 : bIdx + 1 ≤ 1024)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hW1 : w3Words ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + i1⟩ = BitVec.ofNat 64 bIdx)
    (hW2 : w3Words ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + i2⟩ = BitVec.ofNat 64 aIdx)
    (hDa1 : (cells (.base ⟨.determinant, aIdx - 1⟩)).natAbs < 2 ^ (32 * L))
    (hDb1 : (cells (.base ⟨.determinant, bIdx + 1⟩)).natAbs < 2 ^ (32 * L))
    (hDa : (cells (.base ⟨.determinant, aIdx⟩)).natAbs < 2 ^ (32 * L))
    (hDb : (cells (.base ⟨.determinant, bIdx⟩)).natAbs < 2 ^ (32 * L))
    (hP0 : CodeSlice (bkzImage cfg) start (loadCellPtrReg .x18 .x25 Kind.determinant.base Kind.determinant.stride))
    (hP1 : ((bkzImage cfg).code[start + 15]?).bind decodeInstruction = some (.base (.ADDI .x26 .x21 1)))
    (hP2 : CodeSlice (bkzImage cfg) (start + 16) (loadCellPtrReg .x19 .x26 Kind.determinant.base Kind.determinant.stride))
    (hP3 : CodeSlice (bkzImage cfg) (start + 31) (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0))
    (hMul1 : ((bkzImage cfg).code[start + 39]?).bind decodeInstruction = some (.base (.JAL .x1 (jalOff (start + 39) LEAF_MUL))))
    (hF0 : CodeSlice (bkzImage cfg) (start + 40) (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4))
    (hF1 : CodeSlice (bkzImage cfg) (start + 48) [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
    (hF2 : CodeSlice (bkzImage cfg) (start + 52) (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg)))
    (hLd1 : ((bkzImage cfg).code[start + 62]?).bind decodeInstruction = some (.base (.LD .x21 .x18 (BitVec.ofNat 12 (8 * i1)))))
    (hLd2 : ((bkzImage cfg).code[start + 63]?).bind decodeInstruction = some (.base (.LD .x22 .x18 (BitVec.ofNat 12 (8 * i2)))))
    (hP4 : CodeSlice (bkzImage cfg) (start + 64) (loadCellPtrReg .x18 .x22 Kind.determinant.base Kind.determinant.stride))
    (hP5 : CodeSlice (bkzImage cfg) (start + 79) (loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride))
    (hP6 : CodeSlice (bkzImage cfg) (start + 94) (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1))
    (hMul2 : ((bkzImage cfg).code[start + 102]?).bind decodeInstruction = some (.base (.JAL .x1 (jalOff (start + 102) LEAF_MUL))))
    (hS0 : CodeSlice (bkzImage cfg) (start + 103) (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0))
    (hS1 : CodeSlice (bkzImage cfg) (start + 111) (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 1))
    (hS2 : CodeSlice (bkzImage cfg) (start + 119) (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2))
    (hSub : ((bkzImage cfg).code[start + 127]?).bind decodeInstruction = some (.base (.JAL .x1 (jalOff (start + 127) LEAF_SUB))))
    (hN0 : CodeSlice (bkzImage cfg) (start + 128) (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2))
    (hNeg : CodeSlice (bkzImage cfg) (start + 136) isNegativeX20)
    (hBne : ((bkzImage cfg).code[start + 143]?).bind decodeInstruction = some (.base (.BNE .x2 .x0 8)))
    (hJal : ((bkzImage cfg).code[start + 144]?).bind decodeInstruction = some (.base (.JAL .x0 (jalOff (start + 144) launchIdx))))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt start)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 bIdx)
    (h25 : s0.getReg .x25 = BitVec.ofNat 64 (aIdx - 1))
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs bc cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ 28 * L * L + 130 * L + 320 ∧ bc ≤ 28 * L * L + 130 * L + 320 ∧
      t.pc = pcAt (if cells (.base ⟨.determinant, aIdx - 1⟩) * cells (.base ⟨.determinant, bIdx + 1⟩) <
          cells (.base ⟨.determinant, aIdx⟩) * cells (.base ⟨.determinant, bIdx⟩)
        then start + 145 else launchIdx) ∧
      W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words ∧
      BaseNonWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hL_wide : 2 * L + 2 ≤ Kind.wide.capacity := by
    have h1 := detLimbBound_le_35137 hcfg.2.1; change 2 * L + 2 ≤ 18022400; omega
  have hw0P : (Cell.mk .wide 0).placed := wide_placed_of_lt (by decide)
  have hw1P : (Cell.mk .wide 1).placed := wide_placed_of_lt (by decide)
  have hw2P : (Cell.mk .wide 2).placed := wide_placed_of_lt (by decide)
  have hDa1P : (Cell.mk .determinant (aIdx - 1)).placed := det_placed_of_le (by omega)
  have hDb1P : (Cell.mk .determinant (bIdx + 1)).placed := det_placed_of_le (by omega)
  have hDaP : (Cell.mk .determinant aIdx).placed := det_placed_of_le ha
  have hDbP : (Cell.mk .determinant bIdx).placed := det_placed_of_le (by omega)
  -- `start + 0 .. 39`: `wide[0] := det[aIdx - 1] * det[bIdx + 1]`
  obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_loadCellPtrReg (by omega) .x18 .x25
    (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) hP0 s0 hpc0 h29 h25
  obtain ⟨s2, c2, pc2, m2, r2_26, r2⟩ := ex_addi (by omega) .x26 .x21 (by decide) 1 hP1 s1 pc1
  have h2_26 : s2.getReg .x26 = BitVec.ofNat 64 (bIdx + 1) := by
    rw [r2_26, r1 .x21 (by decide) (by decide), h21, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  obtain ⟨s3, c3, pc3, m3, r3_19, r3⟩ := ex_loadCellPtrReg (by omega) .x19 .x26
    (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) hP2 s2 pc2
    ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans h29)) h2_26
  obtain ⟨s4, c4, pc4, m4, r4_20, r4⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
    Kind.wide.base Kind.wide.stride 0 (by decide) hP3 s3 pc3
    ((r3 .x29 (by decide) (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans h29)))
  have hm04 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
  have hreal4 := hreal0.of_mem_eq hm04
  have hlen_a1 : Digit32Cell.usedLength s4 ((Cell.mk .determinant (aIdx - 1)).pointer heap) ≤ L :=
    hreal4.usedLength_le_base ⟨.determinant, aIdx - 1⟩ hDa1P hLpos hDa1
  have hlen_b1 : Digit32Cell.usedLength s4 ((Cell.mk .determinant (bIdx + 1)).pointer heap) ≤ L :=
    hreal4.usedLength_le_base ⟨.determinant, bIdx + 1⟩ hDb1P hLpos hDb1
  obtain ⟨s5, bs5, bc5, hres5, hsb5, hcb5⟩ := w3_call_mul (by omega) hMul1 s4 pc4 hreal4 acc
    (.bkz (.base ⟨.determinant, aIdx - 1⟩)) (.bkz (.base ⟨.determinant, bIdx + 1⟩)) (.bkz (.base ⟨.wide, 0⟩))
    hDa1P trivial hDb1P trivial hw0P
    (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    ((r4 .x18 (by decide)).trans ((r3 .x18 (by decide) (by decide)).trans ((r2 .x18 (by decide)).trans r1_18)))
    ((r4 .x19 (by decide)).trans r3_19) r4_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres5.registers .x29 (Or.inl rfl)).trans
      ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide) (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans h29))))
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 :=
    (hres5.registers .x30 (Or.inr rfl)).trans
      ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide) (by decide)).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide) (by decide)))))
  -- `start + 40 .. 102`: reload `(x21 := bIdx, x22 := aIdx)` and compute `wide[1] := det[aIdx] * det[bIdx]`
  obtain ⟨s6, c6, pc6, m6, r6_18, r6⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
    hF0 hF1 hF2 s5 hres5.pc h5_29 hres5.realizes acc hWSp
  obtain ⟨s7, c7, pc7, m7, r7_21, r7⟩ := ex_w3_load_word_off (k := i1) (by omega) .x21 .x18 (by decide) (by omega)
    hLd1 s6 pc6 (hres5.realizes.of_mem_eq m6) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) r6_18
  obtain ⟨s8, c8, pc8, m8, r8_22, r8⟩ := ex_w3_load_word_off (k := i2) (by omega) .x22 .x18 (by decide) (by omega)
    hLd2 s7 pc7 (hres5.realizes.of_mem_eq (m7.trans m6)) acc .w3Persist (w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)) ((r7 .x18 (by decide)).trans r6_18)
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap :=
    (r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide) (by decide) (by decide)).trans h5_29))
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 :=
    (r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide) (by decide) (by decide)).trans h5_30))
  obtain ⟨s9, c9, pc9, m9, r9_18, r9⟩ := ex_loadCellPtrReg (by omega) .x18 .x22
    (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) hP4 s8 pc8 h8_29 (r8_22.trans hW2)
  obtain ⟨s10, c10, pc10, m10, r10_19, r10⟩ := ex_loadCellPtrReg (by omega) .x19 .x21
    (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) hP5 s9 pc9
    ((r9 .x29 (by decide) (by decide)).trans h8_29) ((r9 .x21 (by decide) (by decide)).trans ((r8 .x21 (by decide)).trans (r7_21.trans hW1)))
  obtain ⟨s11, c11, pc11, m11, r11_20, r11⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
    Kind.wide.base Kind.wide.stride 1 (by decide) hP6 s10 pc10
    ((r10 .x29 (by decide) (by decide)).trans ((r9 .x29 (by decide) (by decide)).trans h8_29))
  have hm5_11 : s11.mem = s5.mem := m11.trans (m10.trans (m9.trans (m8.trans (m7.trans m6))))
  have hreal11 := hres5.realizes.of_mem_eq hm5_11
  have hlen_a : Digit32Cell.usedLength s11 ((Cell.mk .determinant aIdx).pointer heap) ≤ L := by
    apply hreal11.usedLength_le_base ⟨.determinant, aIdx⟩ hDaP hLpos
    have hne : AnyCell.base ⟨.determinant, aIdx⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by
      intro h; simp only [AnyCell.base.injEq, Cell.mk.injEq, reduceCtorEq, false_and] at h
    simpa only [updateBkzCells, updateMap, hne, ↓reduceIte] using hDa
  have hlen_b : Digit32Cell.usedLength s11 ((Cell.mk .determinant bIdx).pointer heap) ≤ L := by
    apply hreal11.usedLength_le_base ⟨.determinant, bIdx⟩ hDbP hLpos
    have hne : AnyCell.base ⟨.determinant, bIdx⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by
      intro h; simp only [AnyCell.base.injEq, Cell.mk.injEq, reduceCtorEq, false_and] at h
    simpa only [updateBkzCells, updateMap, hne, ↓reduceIte] using hDb
  obtain ⟨s12, bs12, bc12, hres12, hsb12, hcb12⟩ := w3_call_mul (by omega) hMul2 s11 pc11 hreal11 acc
    (.bkz (.base ⟨.determinant, aIdx⟩)) (.bkz (.base ⟨.determinant, bIdx⟩)) (.bkz (.base ⟨.wide, 1⟩))
    hDaP trivial hDbP trivial hw1P
    (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    ((r11 .x18 (by decide)).trans ((r10 .x18 (by decide) (by decide)).trans r9_18))
    ((r11 .x19 (by decide)).trans r10_19) r11_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres12.registers .x29 (Or.inl rfl)).trans
      ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide) (by decide)).trans ((r9 .x29 (by decide) (by decide)).trans h8_29)))
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 :=
    (hres12.registers .x30 (Or.inr rfl)).trans
      ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide) (by decide)).trans ((r9 .x30 (by decide) (by decide)).trans h8_30)))
  -- `start + 103 .. 127`: `wide[2] := wide[0] - wide[1]`
  obtain ⟨s13, c13, pc13, m13, r13_18, r13⟩ := ex_loadCellPtrConst (by omega) .x18 (by decide) (by decide)
    Kind.wide.base Kind.wide.stride 0 (by decide) hS0 s12 hres12.pc h12_29
  obtain ⟨s14, c14, pc14, m14, r14_19, r14⟩ := ex_loadCellPtrConst (by omega) .x19 (by decide) (by decide)
    Kind.wide.base Kind.wide.stride 1 (by decide) hS1 s13 pc13 ((r13 .x29 (by decide)).trans h12_29)
  obtain ⟨s15, c15, pc15, m15, r15_20, r15⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
    Kind.wide.base Kind.wide.stride 2 (by decide) hS2 s14 pc14 ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h12_29))
  have hm12_15 : s15.mem = s12.mem := m15.trans (m14.trans m13)
  have hreal15 := hres12.realizes.of_mem_eq hm12_15
  have hp0_lt : (cells (.base ⟨.determinant, aIdx - 1⟩) * cells (.base ⟨.determinant, bIdx + 1⟩)).natAbs < 2 ^ (32 * (2 * L)) := by
    rw [Int.natAbs_mul, show 32 * (2 * L) = 32 * L + 32 * L by omega, Nat.pow_add]
    exact Nat.mul_lt_mul'' hDa1 hDb1
  have hp1_lt : (cells (.base ⟨.determinant, aIdx⟩) * cells (.base ⟨.determinant, bIdx⟩)).natAbs < 2 ^ (32 * (2 * L)) := by
    rw [Int.natAbs_mul, show 32 * (2 * L) = 32 * L + 32 * L by omega, Nat.pow_add]
    exact Nat.mul_lt_mul'' hDa hDb
  have hlen_w0 : Digit32Cell.usedLength s15 ((Cell.mk .wide 0).pointer heap) ≤ 2 * L := by
    apply hreal15.usedLength_le_base ⟨.wide, 0⟩ hw0P (by omega)
    have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; simp only [AnyCell.base.injEq, Cell.mk.injEq] at h; omega
    simpa only [updateBkzCells, updateMap, hne, ↓reduceIte, w3CellVal] using hp0_lt
  have hlen_w1 : Digit32Cell.usedLength s15 ((Cell.mk .wide 1).pointer heap) ≤ 2 * L := by
    apply hreal15.usedLength_le_base ⟨.wide, 1⟩ hw1P (by omega)
    have h1 : AnyCell.base ⟨.determinant, aIdx⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by
      intro h; simp only [AnyCell.base.injEq, Cell.mk.injEq, reduceCtorEq, false_and] at h
    have h2 : AnyCell.base ⟨.determinant, bIdx⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by
      intro h; simp only [AnyCell.base.injEq, Cell.mk.injEq, reduceCtorEq, false_and] at h
    simpa only [updateBkzCells, updateMap, h1, h2, ↓reduceIte, w3CellVal] using hp1_lt
  obtain ⟨s16, cy16, hres16, hcb16⟩ := w3_call_add_sub true (by omega) hSub s15 pc15 hreal15 acc
    (.bkz (.base ⟨.wide, 0⟩)) (.bkz (.base ⟨.wide, 1⟩)) (.bkz (.base ⟨.wide, 2⟩))
    hw0P trivial hw1P trivial hw2P
    (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega)
    (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega)
    ((r15 .x18 (by decide)).trans ((r14 .x18 (by decide)).trans r13_18))
    ((r15 .x19 (by decide)).trans r14_19) r15_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
  have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres16.registers .x29 (Or.inl rfl)).trans ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h12_29)))
  have h16_30 : s16.getReg .x30 = s0.getReg .x30 :=
    (hres16.registers .x30 (Or.inr rfl)).trans ((r15 .x30 (by decide)).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans h12_30)))
  -- `start + 128 .. 144`: `isNegativeX20` on `wide[2]`; `BNE x2 x0 8`; `JAL x0 launchIdx`
  obtain ⟨s17, c17, pc17, m17, r17_20, r17⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
    Kind.wide.base Kind.wide.stride 2 (by decide) hN0 s16 hres16.pc h16_29
  obtain ⟨s18, c18, pc18, m18, r18_2, r18⟩ := ex_w3_isNeg_x20 (by omega) hNeg s17 pc17
    (hres16.realizes.of_mem_eq m17) acc (.base ⟨.wide, 2⟩) hw2P trivial r17_20
  obtain ⟨s19, bs19, c19, hbs19, pc19, m19, r19⟩ := ex_bne_jal (by omega) hl .x2 .x0 hBne hJal s18 pc18
  let cm0 := updateBkzCells cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base ⟨.determinant, aIdx - 1⟩)) * w3CellVal cells w3Cells (.bkz (.base ⟨.determinant, bIdx + 1⟩)))
  let cm1 := updateBkzCells cm0 (.bkz (.base ⟨.wide, 1⟩)) (w3CellVal cm0 w3Cells (.bkz (.base ⟨.determinant, aIdx⟩)) * w3CellVal cm0 w3Cells (.bkz (.base ⟨.determinant, bIdx⟩)))
  let cm2 := updateBkzCells cm1 (.bkz (.base ⟨.wide, 2⟩)) (w3CellVal cm1 w3Cells (.bkz (.base ⟨.wide, 0⟩)) - w3CellVal cm1 w3Cells (.bkz (.base ⟨.wide, 1⟩)))
  have hw2_val : cm2 (.base ⟨.wide, 2⟩) =
      cells (.base ⟨.determinant, aIdx - 1⟩) * cells (.base ⟨.determinant, bIdx + 1⟩) -
      cells (.base ⟨.determinant, aIdx⟩) * cells (.base ⟨.determinant, bIdx⟩) := by
    have h01 : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; simp only [AnyCell.base.injEq, Cell.mk.injEq] at h; omega
    have ha0 : AnyCell.base ⟨.determinant, aIdx⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; cases h
    have hb0 : AnyCell.base ⟨.determinant, bIdx⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; cases h
    simp only [cm2, cm1, cm0, updateBkzCells, updateMap, w3CellVal, h01, ha0, hb0, ite_true, ↓reduceIte]
  have hpc19' : s19.pc = pcAt (if cells (.base ⟨.determinant, aIdx - 1⟩) * cells (.base ⟨.determinant, bIdx + 1⟩) <
      cells (.base ⟨.determinant, aIdx⟩) * cells (.base ⟨.determinant, bIdx⟩) then start + 145 else launchIdx) := by
    dsimp only [updateW3Cells] at r18_2; rw [pc19, r18_2]; simp only [↓reduceIte]; dsimp only [cm2, cm1, cm0] at hw2_val; rw [hw2_val, MachineState.getReg_x0]
    by_cases hlt : cells (.base ⟨.determinant, aIdx - 1⟩) * cells (.base ⟨.determinant, bIdx + 1⟩) <
        cells (.base ⟨.determinant, aIdx⟩) * cells (.base ⟨.determinant, bIdx⟩)
    · rw [ite_eq_left (sub_lt_zero.mpr hlt), ite_eq_left (by decide : (1 : Word) ≠ 0#64), ite_eq_left hlt]
    · rw [ite_eq_right (not_lt.mpr (sub_nonneg.mpr (le_of_not_gt hlt))), ite_eq_right (by decide : ¬ ((0 : Word) ≠ 0#64)), ite_eq_right hlt]
  dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hsb5 hcb5 hsb12 hcb12
  have hm5_bd : bs5 ≤ 14 * L * L + 32 * L + 18 ∧ bc5 ≤ 14 * L * L + 32 * L + 18 := by
    have h1 : 14 * Digit32Cell.usedLength s4 ((Cell.mk .determinant (aIdx - 1)).pointer heap) *
        Digit32Cell.usedLength s4 ((Cell.mk .determinant (bIdx + 1)).pointer heap) ≤ 14 * L * L := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul hlen_a1 hlen_b1)
    omega
  have hm12_bd : bs12 ≤ 14 * L * L + 32 * L + 18 ∧ bc12 ≤ 14 * L * L + 32 * L + 18 := by
    have h1 : 14 * Digit32Cell.usedLength s11 ((Cell.mk .determinant aIdx).pointer heap) *
        Digit32Cell.usedLength s11 ((Cell.mk .determinant bIdx).pointer heap) ≤ 14 * L * L := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul hlen_a hlen_b)
    omega
  have hsub_bd : cy16 ≤ 56 * L + 85 := by dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcb16; omega
  have hreal19 := hres16.realizes.of_mem_eq (m19.trans (m18.trans m17))
  have hw3_eq : ∀ v0 v1 v2 : Int, updateW3Cells (updateW3Cells (updateW3Cells w3Cells (.bkz (.base ⟨.wide, 0⟩)) v0) (.bkz (.base ⟨.wide, 1⟩)) v1) (.bkz (.base ⟨.wide, 2⟩)) v2 = w3Cells := fun _ _ _ => rfl
  rw [hw3_eq] at hreal19
  have hcps_all := c1.trans c2 |>.trans c3 |>.trans c4 |>.trans hres5.execution |>.trans c6 |>.trans c7 |>.trans c8 |>.trans c9 |>.trans c10 |>.trans c11 |>.trans hres12.execution |>.trans c13 |>.trans c14 |>.trans c15 |>.trans hres16.execution |>.trans c17 |>.trans c18 |>.trans c19
  have h28 : 14 * L * L + 14 * L * L = 28 * L * L := by ring
  refine ⟨s19, _, _, _, hcps_all, by omega, by omega, hpc19', hreal19,
    fun c hnw => by
      have h0 : AnyCell.base c ≠ .base ⟨.wide, 0⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
      have h1 : AnyCell.base c ≠ .base ⟨.wide, 1⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
      have h2 : AnyCell.base c ≠ .base ⟨.wide, 2⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
      simp [updateBkzCells, updateMap, h0, h1, h2],
    fun c => by simp [updateBkzCells, updateMap],
    fun slot hs64 => (getMem_of_mem_eq (m19.trans (m18.trans m17)) _).trans ((hres16.controls slot hs64).trans
      ((getMem_of_mem_eq hm12_15 _).trans ((hres12.controls slot hs64).trans
        ((getMem_of_mem_eq hm5_11 _).trans ((hres5.controls slot hs64).trans (getMem_of_mem_eq hm04 _)))))),
    (r19 .x29).trans ((r18 .x29 (by decide)).trans ((r17 .x29 (by decide)).trans h16_29)),
    (r19 .x30).trans ((r18 .x30 (by decide)).trans ((r17 .x30 (by decide)).trans h16_30))⟩

/-- Phase-4 Dual trim loop (`IDX_W3_PH_4_TRIM = 7988..8255`, `fr.mode = 1`):
sets `fr.phase := 4`, advances `trim` from `fr.base` up to `trimEnd ≤ fr.stop - fr.b1` while
`det[stop - 1] * det[trim + 1] < det[stop] * det[trim]` (`‖b*_{trim}‖² < ‖b*_{stop - 1}‖²`):
- If `trimEnd = fr.stop - fr.b1`: sets `W3P_RET_FLAG := 0` and jumps to `IDX_W3_FRAME_POP`;
- If `trimEnd < fr.stop - fr.b1`: jumps to `IDX_W3_W3_LS_DIRECT` with `[trimEnd, fr.stop)`, `mode = 1 (Dual)`, `rep = 0`,
  and `det[stop] * det[trimEnd] ≤ det[stop - 1] * det[trimEnd + 1]`! -/
theorem blk44_trimLoop_dual_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap L sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hmode : fr.mode = 1)
    (hb1_2 : 2 ≤ fr.b1) (hb1 : fr.b1 < fr.stop - fr.base) (hstop : fr.stop ≤ 1024)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (hDetB : ∀ j, fr.base ≤ j → j ≤ fr.stop → (cells (.base ⟨.determinant, j⟩)).natAbs < 2 ^ (32 * L))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_PH_4_TRIM)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs bc trimEnd cells' w3Words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ (fr.stop - fr.base) * (28 * L * L + 130 * L + 380) + 100 ∧
      bc ≤ (fr.stop - fr.base) * (28 * L * L + 130 * L + 380) + 100 ∧
      fr.base ≤ trimEnd ∧ trimEnd ≤ fr.stop - fr.b1 ∧
      (∀ j, fr.base ≤ j → j < trimEnd →
        cells (.base ⟨.determinant, fr.stop - 1⟩) * cells (.base ⟨.determinant, j + 1⟩) <
        cells (.base ⟨.determinant, fr.stop⟩) * cells (.base ⟨.determinant, j⟩)) ∧
      W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words' ∧
      BaseNonWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      HasW3Frame w3Words' (sp - 1) { fr with phase := 4, trim := trimEnd } ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ →
        w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 4⟩ →
        w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 6⟩ → w3Words' w = w3Words w) ∧
      (trimEnd = fr.stop - fr.b1 →
        t.pc = pcAt IDX_W3_FRAME_POP ∧
        w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 0) ∧
      (trimEnd < fr.stop - fr.b1 →
        t.pc = pcAt IDX_W3_W3_LS_DIRECT ∧
        cells (.base ⟨.determinant, fr.stop⟩) * cells (.base ⟨.determinant, trimEnd⟩) ≤
        cells (.base ⟨.determinant, fr.stop - 1⟩) * cells (.base ⟨.determinant, trimEnd + 1⟩) ∧
        t.getReg .x21 = BitVec.ofNat 64 trimEnd ∧
        t.getReg .x22 = BitVec.ofNat 64 fr.stop ∧
        t.getReg .x23 = BitVec.ofNat 64 1 ∧
        t.getReg .x24 = BitVec.ofNat 64 0) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hfb_ok : ∀ d < 8, (W3Word.mk .w3Persist (fb + d)).placed cfg := fun d hd =>
    w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)
  -- Preamble `7988..8018`: set `fr.phase := 4`, `fr.trim := fr.base`, land at `IDX_W3_TRIM_DUAL_LOOP (8019)`
  obtain ⟨p1, cp1, pcp1, mp1, rp1_18, rp1⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
    sl.p039 sl.p040 sl.p041 s0 hpc0 h29 hreal0 acc hWSp
  obtain ⟨p2, cp2, pcp2, mp2, rp2_24, rp2⟩ := ex_addi (by omega) .x24 .x0 (by decide) 4 (codeSlice_at_eq sl.p042 0 (by decide) rfl) p1 pcp1
  have hp2_24 : p2.getReg .x24 = BitVec.ofNat 64 4 := by rw [rp2_24, MachineState.getReg_x0]; rfl
  have hp2_18 : p2.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (rp2 .x18 (by decide)).trans rp1_18
  obtain ⟨p3, cp3, pcp3, hrp3, hcfp3, rp3⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x24 (by decide)
    (codeSlice_at_eq sl.p042 1 (by decide) rfl) p2 pcp2 (hreal0.of_mem_eq (mp2.trans mp1)) acc .w3Persist (hfb_ok 4 (by decide)) hp2_18
  have hp3_18 : p3.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (rp3 .x18).trans hp2_18
  obtain ⟨p4, cp4, pcp4, mp4, rp4_25, rp4⟩ := ex_w3_load_word_off (k := 0) (by omega) .x25 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p042 2 (by decide) rfl) p3 pcp3 hrp3 acc .w3Persist (hfb_ok 0 (by decide)) hp3_18
  obtain ⟨p5, cp5, pcp5, mp5, rp5_26, rp5⟩ := ex_w3_load_word_off (k := 1) (by omega) .x26 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p042 3 (by decide) rfl) p4 pcp4 (hrp3.of_mem_eq mp4) acc .w3Persist (hfb_ok 1 (by decide)) ((rp4 .x18 (by decide)).trans hp3_18)
  obtain ⟨p6, cp6, pcp6, mp6, rp6_27, rp6⟩ := ex_w3_load_word_off (k := 2) (by omega) .x27 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p042 4 (by decide) rfl) p5 pcp5 (hrp3.of_mem_eq (mp5.trans mp4)) acc .w3Persist (hfb_ok 2 (by decide)) ((rp5 .x18 (by decide)).trans ((rp4 .x18 (by decide)).trans hp3_18))
  obtain ⟨p7, cp7, pcp7, mp7, rp7_23, rp7⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p042 5 (by decide) rfl) p6 pcp6 (hrp3.of_mem_eq (mp6.trans (mp5.trans mp4))) acc .w3Persist (hfb_ok 3 (by decide)) ((rp6 .x18 (by decide)).trans ((rp5 .x18 (by decide)).trans ((rp4 .x18 (by decide)).trans hp3_18)))
  obtain ⟨p8, bsp8, cp8, hbsp8, pcp8, mp8, rp8⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_TRIM_SLIDE_INIT; omega)
    .x25 .x0 (codeSlice_at_eq sl.p042 6 (by decide) rfl) (codeSlice_at_eq sl.p042 7 (by decide) rfl) p7 pcp7
  have hp7_25 : p7.getReg .x25 = BitVec.ofNat 64 1 := by
    rw [rp7 .x25 (by decide), rp6 .x25 (by decide), rp5 .x25 (by decide), rp4_25]; unfold updateMap; rw [ite_eq_right (by intro h; injection h; omega), hFr.1, hmode]
  have hne_m : p7.getReg .x25 ≠ p7.getReg .x0 := by rw [hp7_25, MachineState.getReg_x0]; decide
  rw [ite_eq_left hne_m] at pcp8
  have hp8_26 : p8.getReg .x26 = BitVec.ofNat 64 fr.base := by
    rw [rp8 .x26, rp7 .x26 (by decide), rp6 .x26 (by decide), rp5_26]; simp [updateMap, fb, hFr.2.1]
  have hp8_18 : p8.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap :=
    (rp8 .x18).trans ((rp7 .x18 (by decide)).trans ((rp6 .x18 (by decide)).trans ((rp5 .x18 (by decide)).trans ((rp4 .x18 (by decide)).trans hp3_18))))
  have hmp3_8 : p8.mem = p3.mem := mp8.trans (mp7.trans (mp6.trans (mp5.trans mp4)))
  obtain ⟨p9, cp9, pcp9, hrp9, hcfp9, rp9⟩ := ex_w3_store_word_off (k := 6) (by omega) .x18 .x26 (by decide)
    (codeSlice_at_eq sl.p042 8 (by decide) rfl) p8 pcp8 (hrp3.of_mem_eq hmp3_8) acc .w3Persist (hfb_ok 6 (by decide)) hp8_18
  have hp9_29 : p9.getReg .x29 = BitVec.ofNat 64 heap :=
    (rp9 .x29).trans ((rp8 .x29).trans ((rp7 .x29 (by decide)).trans ((rp6 .x29 (by decide)).trans ((rp5 .x29 (by decide)).trans
      ((rp4 .x29 (by decide)).trans ((rp3 .x29).trans ((rp2 .x29 (by decide)).trans ((rp1 .x29 (by decide) (by decide) (by decide)).trans h29))))))))
  have hp9_30 : p9.getReg .x30 = s0.getReg .x30 :=
    (rp9 .x30).trans ((rp8 .x30).trans ((rp7 .x30 (by decide)).trans ((rp6 .x30 (by decide)).trans ((rp5 .x30 (by decide)).trans
      ((rp4 .x30 (by decide)).trans ((rp3 .x30).trans ((rp2 .x30 (by decide)).trans (rp1 .x30 (by decide) (by decide) (by decide)))))))))
  let w3W0 := updateMap (updateMap w3Words ⟨.w3Persist, fb + 4⟩ (p2.getReg .x24)) ⟨.w3Persist, fb + 6⟩ (p8.getReg .x26)
  have hW0_sp : w3W0 ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp := by
    have h4 : (W3Word.mk .w3Persist W3P_SP) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; dsimp [fb, W3P_SP, W3P_FRAME_BASE] at *; omega
    have h6 : (W3Word.mk .w3Persist W3P_SP) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; dsimp [fb, W3P_SP, W3P_FRAME_BASE] at *; omega
    simp [w3W0, updateMap, h4, h6, hWSp]
  have hFr0 : HasW3Frame w3W0 (sp - 1) { fr with phase := 4, trim := fr.base } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h4 : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.1
    · have h4 : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.1
    · have h4 : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.2.1
    · have h4 : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.2.2.1
    · have h6 : (W3Word.mk .w3Persist (fb + 4)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h6, fb, hp2_24]
    · have h4 : (W3Word.mk .w3Persist (fb + 5)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 5)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.2.2.2.2.1
    · simp [w3W0, updateMap, fb, hp8_26]
    · have h4 : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.2.2.2.2.2.2
  -- Loop induction on `fuel = (fr.stop - fr.b1) - trim`
  have hLoop : ∀ (fuel trim : Nat) (ht1 : fr.base ≤ trim) (hft : trim + fuel = fr.stop - fr.b1)
      (curC : AnyCell → Int) (curW : W3Word → Word) (st : State),
      st.pc = pcAt IDX_W3_TRIM_DUAL_LOOP →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      W3Realizes cfg st heap live w3Live curC w3Cells words curW →
      BaseNonWideEq cells curC →
      curW ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp →
      HasW3Frame curW (sp - 1) { fr with phase := 4, trim := trim } →
      (∀ j, fr.base ≤ j → j < trim →
        cells (.base ⟨.determinant, fr.stop - 1⟩) * cells (.base ⟨.determinant, j + 1⟩) <
        cells (.base ⟨.determinant, fr.stop⟩) * cells (.base ⟨.determinant, j⟩)) →
      ∃ t bs bc trimEnd cells' w3Words',
        Cps (bkzImage cfg) regions st t bs bc ∧
        bs ≤ fuel * (28 * L * L + 130 * L + 380) + 60 ∧
        bc ≤ fuel * (28 * L * L + 130 * L + 380) + 60 ∧
        fr.base ≤ trimEnd ∧ trimEnd ≤ fr.stop - fr.b1 ∧
        (∀ j, fr.base ≤ j → j < trimEnd →
          cells (.base ⟨.determinant, fr.stop - 1⟩) * cells (.base ⟨.determinant, j + 1⟩) <
          cells (.base ⟨.determinant, fr.stop⟩) * cells (.base ⟨.determinant, j⟩)) ∧
        W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words' ∧
        BaseNonWideEq curC cells' ∧
        (∀ c : BkzCell, cells' (.bkz c) = curC (.bkz c)) ∧
        HasW3Frame w3Words' (sp - 1) { fr with phase := 4, trim := trimEnd } ∧
        (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ →
          w ≠ ⟨.w3Persist, fb + 6⟩ → w3Words' w = curW w) ∧
        (trimEnd = fr.stop - fr.b1 →
          t.pc = pcAt IDX_W3_FRAME_POP ∧
          w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 0) ∧
        (trimEnd < fr.stop - fr.b1 →
          t.pc = pcAt IDX_W3_W3_LS_DIRECT ∧
          cells (.base ⟨.determinant, fr.stop⟩) * cells (.base ⟨.determinant, trimEnd⟩) ≤
          cells (.base ⟨.determinant, fr.stop - 1⟩) * cells (.base ⟨.determinant, trimEnd + 1⟩) ∧
          t.getReg .x21 = BitVec.ofNat 64 trimEnd ∧
          t.getReg .x22 = BitVec.ofNat 64 fr.stop ∧
          t.getReg .x23 = BitVec.ofNat 64 1 ∧
          t.getReg .x24 = BitVec.ofNat 64 0) ∧
        ControlFrame st t heap ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = st.getReg .x30 := by
    intro fuel
    induction fuel with
    | zero =>
      intro trim ht1 hft curC curW st hpc h29' hreal' _ hSp' hFr' hTrim'
      obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
        sl.p043 sl.p044 sl.p045 st hpc h29' hreal' acc hSp'
      obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word_off (k := 6) (by omega) .x21 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p046 0 (by decide) rfl) s1 pc1 (hreal'.of_mem_eq m1) acc .w3Persist (hfb_ok 6 (by decide)) r1_18
      obtain ⟨s3, c3, pc3, m3, r3_22, r3⟩ := ex_w3_load_word_off (k := 2) (by omega) .x22 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p046 1 (by decide) rfl) s2 pc2 (hreal'.of_mem_eq (m2.trans m1)) acc .w3Persist (hfb_ok 2 (by decide)) ((r2 .x18 (by decide)).trans r1_18)
      obtain ⟨s4, c4, pc4, m4, r4_23, r4⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p046 2 (by decide) rfl) s3 pc3 (hreal'.of_mem_eq (m3.trans (m2.trans m1))) acc .w3Persist (hfb_ok 3 (by decide)) ((r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans r1_18))
      obtain ⟨s5, c5, pc5, m5, r5_24, r5⟩ := ex_sub (by omega) .x24 .x22 .x21 (by decide) (codeSlice_at_eq sl.p046 3 (by decide) rfl) s4 pc4
      obtain ⟨s6, bs6, c6, hbs6, pc6, m6, r6⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TRIM_DUAL_POP0; omega)
        .x23 .x24 (codeSlice_at_eq sl.p046 4 (by decide) rfl) (codeSlice_at_eq sl.p046 5 (by decide) rfl) s5 pc5
      have h5_24 : s5.getReg .x24 = BitVec.ofNat 64 (fr.stop - trim) := by
        rw [r5_24, r4 .x22 (by decide), r3_22, hFr'.2.2.1, r4 .x21 (by decide), r3 .x21 (by decide), r2_21, hFr'.2.2.2.2.2.2.1]; dsimp only
        exact bv_sub_ofNat (by omega) (by omega)
      have hnotlt : ¬ ((s5.getReg .x23).toNat < (s5.getReg .x24).toNat) := by
        rw [r5 .x23 (by decide), r4_23, hFr'.2.2.2.1, h5_24]; dsimp only; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hnotlt] at pc6
      have hm06 : s6.mem = st.mem := m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))
      have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap :=
        (r6 .x29).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide) (by decide)).trans h29')))))
      have h6_30 : s6.getReg .x30 = st.getReg .x30 :=
        (r6 .x30).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide) (by decide) (by decide))))))
      -- `8219..8228`: `W3P_RET_FLAG := 0; JAL IDX_W3_FRAME_POP`
      obtain ⟨s7, c7, pc7, m7, r7_18, r7⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
        (W3WordKind.w3Persist.base cfg) 9 (w3Persist_lt hcfg 9 (by decide)) sl.p070 s6 pc6 h6_29
      obtain ⟨s8, c8, pc8, hr8, hcf8, r8⟩ := ex_w3_store_word (by omega) .x18 .x0
        (codeSlice_at_eq sl.p071 0 (by decide) rfl) s7 pc7 (hreal'.of_mem_eq (m7.trans hm06)) acc ⟨.w3Persist, W3P_RET_FLAG⟩ (w3Persist_placed 9 (by decide)) r7_18
      obtain ⟨s9, c9, pc9, m9, r9⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_FRAME_POP; omega)
        (codeSlice_at_eq sl.p071 1 (by decide) rfl) s8 pc8
      have hFr_pop : HasW3Frame (updateMap curW ⟨.w3Persist, W3P_RET_FLAG⟩ (s7.getReg .x0)) (sp - 1) { fr with phase := 4, trim := trim } := by
        have hne : ∀ d < 8, (W3Word.mk .w3Persist (fb + d)) ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ := fun d hd h => by
          injection h; dsimp [fb, W3P_RET_FLAG, W3P_FRAME_BASE] at *; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold updateMap; rw [ite_eq_right (hne 0 (by decide))]; exact hFr'.1
        · simp [updateMap, hne 1 (by decide), fb]; exact hFr'.2.1
        · simp [updateMap, hne 2 (by decide), fb]; exact hFr'.2.2.1
        · simp [updateMap, hne 3 (by decide), fb]; exact hFr'.2.2.2.1
        · simp [updateMap, hne 4 (by decide), fb]; exact hFr'.2.2.2.2.1
        · simp [updateMap, hne 5 (by decide), fb]; exact hFr'.2.2.2.2.2.1
        · simp [updateMap, hne 6 (by decide), fb]; exact hFr'.2.2.2.2.2.2.1
        · simp [updateMap, hne 7 (by decide), fb]; exact hFr'.2.2.2.2.2.2.2
      refine ⟨s9, _, _, trim, curC, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8 |>.trans c9,
        by omega, by omega, ht1, by omega, hTrim', hr8.of_mem_eq m9, BaseNonWideEq.refl curC, fun _ => rfl, hFr_pop,
        fun w hlc _ => by simp only [updateMap]; rw [ite_eq_right hlc],
        fun _ => ⟨pc9, by simp [updateMap, MachineState.getReg_x0]⟩,
        fun h => by omega,
        fun slot hs64 => (getMem_of_mem_eq m9 _).trans ((hcf8 slot hs64).trans (getMem_of_mem_eq (m7.trans hm06) _)),
        (r9 .x29).trans ((r8 .x29).trans ((r7 .x29 (by decide)).trans h6_29)),
        (r9 .x30).trans ((r8 .x30).trans ((r7 .x30 (by decide)).trans h6_30))⟩
    | succ fuel ih =>
      intro trim ht1 hft curC curW st hpc h29' hreal' hbnw' hSp' hFr' hTrim'
      obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
        sl.p043 sl.p044 sl.p045 st hpc h29' hreal' acc hSp'
      obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word_off (k := 6) (by omega) .x21 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p046 0 (by decide) rfl) s1 pc1 (hreal'.of_mem_eq m1) acc .w3Persist (hfb_ok 6 (by decide)) r1_18
      obtain ⟨s3, c3, pc3, m3, r3_22, r3⟩ := ex_w3_load_word_off (k := 2) (by omega) .x22 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p046 1 (by decide) rfl) s2 pc2 (hreal'.of_mem_eq (m2.trans m1)) acc .w3Persist (hfb_ok 2 (by decide)) ((r2 .x18 (by decide)).trans r1_18)
      obtain ⟨s4, c4, pc4, m4, r4_23, r4⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p046 2 (by decide) rfl) s3 pc3 (hreal'.of_mem_eq (m3.trans (m2.trans m1))) acc .w3Persist (hfb_ok 3 (by decide)) ((r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans r1_18))
      obtain ⟨s5, c5, pc5, m5, r5_24, r5⟩ := ex_sub (by omega) .x24 .x22 .x21 (by decide) (codeSlice_at_eq sl.p046 3 (by decide) rfl) s4 pc4
      obtain ⟨s6, bs6, c6, hbs6, pc6, m6, r6⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TRIM_DUAL_POP0; omega)
        .x23 .x24 (codeSlice_at_eq sl.p046 4 (by decide) rfl) (codeSlice_at_eq sl.p046 5 (by decide) rfl) s5 pc5
      have h5_24 : s5.getReg .x24 = BitVec.ofNat 64 (fr.stop - trim) := by
        rw [r5_24, r4 .x22 (by decide), r3_22, hFr'.2.2.1, r4 .x21 (by decide), r3 .x21 (by decide), r2_21, hFr'.2.2.2.2.2.2.1]; dsimp only
        exact bv_sub_ofNat (by omega) (by omega)
      have hlt_b1 : (s5.getReg .x23).toNat < (s5.getReg .x24).toNat := by
        rw [r5 .x23 (by decide), r4_23, hFr'.2.2.2.1, h5_24]; dsimp only; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_left hlt_b1] at pc6
      obtain ⟨s7, c7, pc7, m7, r7_25, r7⟩ := ex_addi (by omega) .x25 .x22 (by decide) (-1) (codeSlice_at_eq sl.p046 6 (by decide) rfl) s6 pc6
      have hm07 : s7.mem = st.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))
      have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 trim :=
        (r7 .x21 (by decide)).trans ((r6 .x21).trans ((r5 .x21 (by decide)).trans ((r4 .x21 (by decide)).trans ((r3 .x21 (by decide)).trans (r2_21.trans hFr'.2.2.2.2.2.2.1)))))
      have h7_25 : s7.getReg .x25 = BitVec.ofNat 64 (fr.stop - 1) := by
        rw [r7_25, r6 .x22, r5 .x22 (by decide), r4 .x22 (by decide), r3_22, hFr'.2.2.1]; dsimp only; exact bv_sub_one (by omega) (by omega)
      have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap :=
        (r7 .x29 (by decide)).trans ((r6 .x29).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide) (by decide)).trans h29'))))))
      have h7_30 : s7.getReg .x30 = st.getReg .x30 :=
        (r7 .x30 (by decide)).trans ((r6 .x30).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide) (by decide) (by decide)))))))
      -- Call `ex_w3_trim_det_cmp` (`8048..8192`)!
      have hneg_sl : CodeSlice (bkzImage cfg) 8184 isNegativeX20 :=
        codeSlice_prefix (xs := isNegativeX20) (ys := [.BNE .x2 .x0 8, .JAL .x0 (jalOff 8192 IDX_W3_TRIM_DUAL_LAUNCH)]) sl.p065
      obtain ⟨s8, bs8, bc8, curC1, c8, hbs8, hbc8, pc8, hreal8, hbnw8, hbkz8, hcf8, h8_29, h8_30⟩ :=
        ex_w3_trim_det_cmp (start := 8048) (launchIdx := IDX_W3_TRIM_DUAL_LAUNCH) (i1 := 6) (i2 := 2)
          (aIdx := fr.stop) (bIdx := trim) hcfg (by omega) (by unfold IDX_W3_TRIM_DUAL_LAUNCH; omega)
          hLpos hLLe hsp1 hsp2 (by decide) (by decide) (by omega) hstop (by omega) hSp'
          hFr'.2.2.2.2.2.2.1 hFr'.2.2.1
          (by rw [hbnw' ⟨.determinant, fr.stop - 1⟩ (by simp)]; exact hDetB (fr.stop - 1) (by omega) (by omega))
          (by rw [hbnw' ⟨.determinant, trim + 1⟩ (by simp)]; exact hDetB (trim + 1) (by omega) (by omega))
          (by rw [hbnw' ⟨.determinant, fr.stop⟩ (by simp)]; exact hDetB fr.stop (by omega) le_rfl)
          (by rw [hbnw' ⟨.determinant, trim⟩ (by simp)]; exact hDetB trim ht1 (by omega))
          sl.p047 (codeSlice_at_eq sl.p048 0 (by decide) rfl) sl.p049 sl.p050 (codeSlice_at_eq sl.p051 0 (by decide) rfl)
          sl.p052 sl.p053 sl.p054 (codeSlice_at_eq sl.p055 0 (by decide) rfl) (codeSlice_at_eq sl.p055 1 (by decide) rfl)
          sl.p056 sl.p057 sl.p058 (codeSlice_at_eq sl.p059 0 (by decide) rfl)
          sl.p060 sl.p061 sl.p062 (codeSlice_at_eq sl.p063 0 (by decide) rfl)
          sl.p064 hneg_sl (codeSlice_at_eq sl.p065 7 (by decide) rfl) (codeSlice_at_eq sl.p065 8 (by decide) rfl)
          acc s7 pc7 h7_21 h7_25 h7_29 (hreal'.of_mem_eq hm07)
      rw [hbnw' ⟨.determinant, fr.stop - 1⟩ (by simp), hbnw' ⟨.determinant, trim + 1⟩ (by simp),
          hbnw' ⟨.determinant, fr.stop⟩ (by simp), hbnw' ⟨.determinant, trim⟩ (by simp)] at pc8
      have hcps_08 := c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8
      have hcf_08 : ControlFrame st s8 heap := fun slot hs64 => (hcf8 slot hs64).trans (getMem_of_mem_eq hm07 _)
      by_cases hlt_det : cells (.base ⟨.determinant, fr.stop - 1⟩) * cells (.base ⟨.determinant, trim + 1⟩) <
          cells (.base ⟨.determinant, fr.stop⟩) * cells (.base ⟨.determinant, trim⟩)
      · -- Trim succeeds: increment `fr.trim := trim + 1`, jump back to `IDX_W3_TRIM_DUAL_LOOP`
        rw [ite_eq_left hlt_det] at pc8
        obtain ⟨s9, c9, pc9, m9, r9_18, r9⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
          sl.p066 sl.p067 sl.p068 s8 pc8 h8_29 hreal8 acc hSp'
        obtain ⟨s10, c10, pc10, m10, r10_21, r10⟩ := ex_w3_load_word_off (k := 6) (by omega) .x21 .x18 (by decide) (by decide)
          (codeSlice_at_eq sl.p069 0 (by decide) rfl) s9 pc9 (hreal8.of_mem_eq m9) acc .w3Persist (hfb_ok 6 (by decide)) r9_18
        obtain ⟨s11, c11, pc11, m11, r11_21, r11⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
          (codeSlice_at_eq sl.p069 1 (by decide) rfl) s10 pc10
        have h11_21 : s11.getReg .x21 = BitVec.ofNat 64 (trim + 1) := by
          rw [r11_21, r10_21, hFr'.2.2.2.2.2.2.1, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        have h11_18 : s11.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r11 .x18 (by decide)).trans ((r10 .x18 (by decide)).trans r9_18)
        obtain ⟨s12, c12, pc12, hr12, hcf12, r12⟩ := ex_w3_store_word_off (k := 6) (by omega) .x18 .x21 (by decide)
          (codeSlice_at_eq sl.p069 2 (by decide) rfl) s11 pc11 (hreal8.of_mem_eq (m11.trans (m10.trans m9))) acc .w3Persist (hfb_ok 6 (by decide)) h11_18
        obtain ⟨s13, c13, pc13, m13, r13⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_TRIM_DUAL_LOOP; omega)
          (codeSlice_at_eq sl.p069 3 (by decide) rfl) s12 pc12
        let curW1 := updateMap curW ⟨.w3Persist, fb + 6⟩ (s11.getReg .x21)
        have hSp1 : curW1 ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp := by
          have hne : (W3Word.mk .w3Persist W3P_SP) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; dsimp [fb, W3P_SP, W3P_FRAME_BASE] at *; omega
          simp [curW1, updateMap, hne, hSp']
        have hFr1 : HasW3Frame curW1 (sp - 1) { fr with phase := 4, trim := trim + 1 } := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hne : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.1
          · have hne : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.1
          · have hne : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.1
          · have hne : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.2.1
          · have hne : (W3Word.mk .w3Persist (fb + 4)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.2.2.1
          · have hne : (W3Word.mk .w3Persist (fb + 5)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.2.2.2.1
          · simp [curW1, updateMap, fb, h11_21]
          · have hne : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.2.2.2.2.2
        have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap :=
          (r13 .x29).trans ((r12 .x29).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide) (by decide)).trans h8_29))))
        have h13_30 : s13.getReg .x30 = st.getReg .x30 :=
          (r13 .x30).trans ((r12 .x30).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide) (by decide) (by decide)).trans (h8_30.trans h7_30)))))
        obtain ⟨t, bsI, bcI, trimEnd, cellsF, w3WF, hcI, hbsI, hbcI, hte1, hte2, hTrimF, hrF, hbnwF, hbkzF, hFrF, hWO_F, hPopF, hDirF, hcfF, h29F, h30F⟩ :=
          ih (trim + 1) (by omega) (by omega) curC1 curW1 s13 pc13 h13_29 (hr12.of_mem_eq m13) (hbnw'.trans hbnw8) hSp1 hFr1
            (fun j hj1 hj2 => if hj : j = trim then hj ▸ hlt_det else hTrim' j hj1 (by omega))
        have hfuel_eq : (fuel + 1) * (28 * L * L + 130 * L + 380) = fuel * (28 * L * L + 130 * L + 380) + (28 * L * L + 130 * L + 380) := by ring
        refine ⟨t, _, _, trimEnd, cellsF, w3WF,
          hcps_08.trans c9 |>.trans c10 |>.trans c11 |>.trans c12 |>.trans c13 |>.trans hcI,
          by omega, by omega, hte1, hte2, hTrimF, hrF, hbnw8.trans hbnwF, fun c => (hbkzF c).trans (hbkz8 c),
          hFrF, fun w hlc h6 => by rw [hWO_F w hlc h6]; simp only [curW1, updateMap]; rw [ite_eq_right h6],
          hPopF, hDirF,
          (hcf_08.trans (fun slot hs64 => (getMem_of_mem_eq m13 _).trans ((hcf12 slot hs64).trans (getMem_of_mem_eq (m11.trans (m10.trans m9)) _)))).trans hcfF,
          h29F, h30F.trans h13_30⟩
      · -- Trim stops: launch final direct Dual SVP at `IDX_W3_TRIM_DUAL_LAUNCH (8229..8255)`!
        rw [ite_eq_right hlt_det] at pc8
        obtain ⟨s9, c9, pc9, m9, r9_18, r9⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
          sl.p072 sl.p073 sl.p074 s8 pc8 h8_29 hreal8 acc hSp'
        obtain ⟨s10, c10, pc10, m10, r10_21, r10⟩ := ex_w3_load_word_off (k := 6) (by omega) .x21 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p075 0 (by decide) rfl) s9 pc9 (hreal8.of_mem_eq m9) acc .w3Persist (hfb_ok 6 (by decide)) r9_18
        obtain ⟨s11, c11, pc11, m11, r11_22, r11⟩ := ex_w3_load_word_off (k := 2) (by omega) .x22 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p075 1 (by decide) rfl) s10 pc10 (hreal8.of_mem_eq (m10.trans m9)) acc .w3Persist (hfb_ok 2 (by decide)) ((r10 .x18 (by decide)).trans r9_18)
        obtain ⟨s12, c12, pc12, m12, r12_23, r12⟩ := ex_addi (by omega) .x23 .x0 (by decide) 1 (codeSlice_at_eq sl.p075 2 (by decide) rfl) s11 pc11
        obtain ⟨s13, c13, pc13, m13, r13_24, r13⟩ := ex_addi (by omega) .x24 .x0 (by decide) 0 (codeSlice_at_eq sl.p075 3 (by decide) rfl) s12 pc12
        obtain ⟨s14, c14, pc14, m14, r14⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_W3_LS_DIRECT; omega) (codeSlice_at_eq sl.p075 4 (by decide) rfl) s13 pc13
        have hm8_14 : s14.mem = s8.mem := m14.trans (m13.trans (m12.trans (m11.trans (m10.trans m9))))
        have hfuel_ge : 1 * (28 * L * L + 130 * L + 380) ≤ (fuel + 1) * (28 * L * L + 130 * L + 380) :=
          Nat.mul_le_mul_right _ (by omega)
        refine ⟨s14, _, _, trim, curC1, curW,
          hcps_08.trans c9 |>.trans c10 |>.trans c11 |>.trans c12 |>.trans c13 |>.trans c14,
          by omega, by omega, ht1, by omega, hTrim', hreal8.of_mem_eq hm8_14, hbnw8, hbkz8, hFr',
          fun _ _ _ => rfl, fun h => by omega,
          fun _ => ⟨pc14, by omega,
            (r14 .x21).trans ((r13 .x21 (by decide)).trans ((r12 .x21 (by decide)).trans ((r11 .x21 (by decide)).trans (r10_21.trans hFr'.2.2.2.2.2.2.1)))),
            (r14 .x22).trans ((r13 .x22 (by decide)).trans ((r12 .x22 (by decide)).trans (r11_22.trans hFr'.2.2.1))),
            by rw [(r14 .x23).trans ((r13 .x23 (by decide)).trans r12_23), MachineState.getReg_x0]; rfl,
            by rw [(r14 .x24).trans r13_24, MachineState.getReg_x0]; rfl⟩,
          hcf_08.trans (CellControl64.of_memory hm8_14),
          (r14 .x29).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide) (by decide)).trans h8_29))))),
          (r14 .x30).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide) (by decide) (by decide)).trans (h8_30.trans h7_30))))))⟩
  obtain ⟨t, bsL, bcL, trimEnd, cellsF, w3WF, hcL, hbsL, hbcL, hte1, hte2, hTrimF, hrF, hbnwF, hbkzF, hFrF, hWO_F, hPopF, hDirF, hcfL, h29F, h30F⟩ :=
    hLoop (fr.stop - fr.b1 - fr.base) fr.base le_rfl (by omega) cells w3W0 p9 pcp9 hp9_29 hrp9 (BaseNonWideEq.refl cells) hW0_sp hFr0 (fun _ h1 h2 => by omega)
  have hmul_le : (fr.stop - fr.b1 - fr.base) * (28 * L * L + 130 * L + 380) ≤ (fr.stop - fr.base) * (28 * L * L + 130 * L + 380) :=
    Nat.mul_le_mul_right _ (by omega)
  have hcps_pre := cp1.trans cp2 |>.trans cp3 |>.trans cp4 |>.trans cp5 |>.trans cp6 |>.trans cp7 |>.trans cp8 |>.trans cp9
  have hcf_pre : ControlFrame s0 p9 heap := fun slot hs64 =>
    (hcfp9 slot hs64).trans ((getMem_of_mem_eq hmp3_8 _).trans ((hcfp3 slot hs64).trans (getMem_of_mem_eq (mp2.trans mp1) _)))
  refine ⟨t, _, _, trimEnd, cellsF, w3WF, hcps_pre.trans hcL, by omega, by omega, hte1, hte2, hTrimF, hrF, hbnwF, hbkzF, hFrF,
    fun w hlc h4 h6 => by rw [hWO_F w hlc h6]; simp only [w3W0, updateMap, fb]; rw [ite_eq_right h6, ite_eq_right h4],
    hPopF, hDirF, hcf_pre.trans hcfL, h29F, h30F.trans hp9_30⟩

/-- Phase-4 Slide trim loop (`IDX_W3_PH_4_TRIM = 7988, 8256..8493`, `fr.mode = 0`):
sets `fr.phase := 4`, decrements `trim` from `fr.stop` down to `trimEnd ≥ fr.base + fr.b1` while
`det[trim - 1] * det[base + 1] < det[trim] * det[base]` (`‖b*_{trim - 1}‖² > ‖b*_{base}‖²`):
- If `trimEnd = fr.base + fr.b1`: sets `W3P_RET_FLAG := 0` and jumps to `IDX_W3_FRAME_POP`;
- If `fr.base + fr.b1 < trimEnd`: jumps to `IDX_W3_W3_LS_DIRECT` with `[fr.base, trimEnd)`, `mode = 0 (Primal)`, `rep = 0`,
  and `det[trimEnd] * det[base] ≤ det[trimEnd - 1] * det[base + 1]`! -/
theorem blk44_trimLoop_slide_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap L sp : Nat} (fr : W3Frame)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hmode : fr.mode = 0)
    (hb1_2 : 2 ≤ fr.b1) (hb1 : fr.b1 < fr.stop - fr.base) (hstop : fr.stop ≤ 1024)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (hDetB : ∀ j, fr.base ≤ j → j ≤ fr.stop → (cells (.base ⟨.determinant, j⟩)).natAbs < 2 ^ (32 * L))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_PH_4_TRIM)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs bc trimEnd cells' w3Words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ (fr.stop - fr.base) * (28 * L * L + 130 * L + 380) + 100 ∧
      bc ≤ (fr.stop - fr.base) * (28 * L * L + 130 * L + 380) + 100 ∧
      fr.base + fr.b1 ≤ trimEnd ∧ trimEnd ≤ fr.stop ∧
      (∀ j, trimEnd ≤ j → j < fr.stop →
        cells (.base ⟨.determinant, j⟩) * cells (.base ⟨.determinant, fr.base + 1⟩) <
        cells (.base ⟨.determinant, j + 1⟩) * cells (.base ⟨.determinant, fr.base⟩)) ∧
      W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words' ∧
      BaseNonWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      HasW3Frame w3Words' (sp - 1) { fr with phase := 4, trim := trimEnd } ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ →
        w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 4⟩ →
        w ≠ ⟨.w3Persist, W3P_FRAME_BASE + 8 * (sp - 1) + 6⟩ → w3Words' w = w3Words w) ∧
      (trimEnd = fr.base + fr.b1 →
        t.pc = pcAt IDX_W3_FRAME_POP ∧
        w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 0) ∧
      (fr.base + fr.b1 < trimEnd →
        t.pc = pcAt IDX_W3_W3_LS_DIRECT ∧
        cells (.base ⟨.determinant, trimEnd⟩) * cells (.base ⟨.determinant, fr.base⟩) ≤
        cells (.base ⟨.determinant, trimEnd - 1⟩) * cells (.base ⟨.determinant, fr.base + 1⟩) ∧
        t.getReg .x21 = BitVec.ofNat 64 fr.base ∧
        t.getReg .x22 = BitVec.ofNat 64 trimEnd ∧
        t.getReg .x23 = BitVec.ofNat 64 0 ∧
        t.getReg .x24 = BitVec.ofNat 64 0) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk44Slices cfg hw3
  let fb := W3P_FRAME_BASE + 8 * (sp - 1)
  have hfb_ok : ∀ d < 8, (W3Word.mk .w3Persist (fb + d)).placed cfg := fun d hd =>
    w3Persist_placed _ (by dsimp [fb, W3P_FRAME_BASE]; omega)
  -- Preamble `7988..8017 → 8256`: set `fr.phase := 4`, `fr.trim := fr.stop`, land at `IDX_W3_TRIM_SLIDE_LOOP (8257)`
  obtain ⟨p1, cp1, pcp1, mp1, rp1_18, rp1⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
    sl.p039 sl.p040 sl.p041 s0 hpc0 h29 hreal0 acc hWSp
  obtain ⟨p2, cp2, pcp2, mp2, rp2_24, rp2⟩ := ex_addi (by omega) .x24 .x0 (by decide) 4 (codeSlice_at_eq sl.p042 0 (by decide) rfl) p1 pcp1
  have hp2_24 : p2.getReg .x24 = BitVec.ofNat 64 4 := by rw [rp2_24, MachineState.getReg_x0]; rfl
  have hp2_18 : p2.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (rp2 .x18 (by decide)).trans rp1_18
  obtain ⟨p3, cp3, pcp3, hrp3, hcfp3, rp3⟩ := ex_w3_store_word_off (k := 4) (by omega) .x18 .x24 (by decide)
    (codeSlice_at_eq sl.p042 1 (by decide) rfl) p2 pcp2 (hreal0.of_mem_eq (mp2.trans mp1)) acc .w3Persist (hfb_ok 4 (by decide)) hp2_18
  have hp3_18 : p3.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (rp3 .x18).trans hp2_18
  obtain ⟨p4, cp4, pcp4, mp4, rp4_25, rp4⟩ := ex_w3_load_word_off (k := 0) (by omega) .x25 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p042 2 (by decide) rfl) p3 pcp3 hrp3 acc .w3Persist (hfb_ok 0 (by decide)) hp3_18
  obtain ⟨p5, cp5, pcp5, mp5, rp5_26, rp5⟩ := ex_w3_load_word_off (k := 1) (by omega) .x26 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p042 3 (by decide) rfl) p4 pcp4 (hrp3.of_mem_eq mp4) acc .w3Persist (hfb_ok 1 (by decide)) ((rp4 .x18 (by decide)).trans hp3_18)
  obtain ⟨p6, cp6, pcp6, mp6, rp6_27, rp6⟩ := ex_w3_load_word_off (k := 2) (by omega) .x27 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p042 4 (by decide) rfl) p5 pcp5 (hrp3.of_mem_eq (mp5.trans mp4)) acc .w3Persist (hfb_ok 2 (by decide)) ((rp5 .x18 (by decide)).trans ((rp4 .x18 (by decide)).trans hp3_18))
  obtain ⟨p7, cp7, pcp7, mp7, rp7_23, rp7⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p042 5 (by decide) rfl) p6 pcp6 (hrp3.of_mem_eq (mp6.trans (mp5.trans mp4))) acc .w3Persist (hfb_ok 3 (by decide)) ((rp6 .x18 (by decide)).trans ((rp5 .x18 (by decide)).trans ((rp4 .x18 (by decide)).trans hp3_18)))
  obtain ⟨p8, bsp8, cp8, hbsp8, pcp8, mp8, rp8⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_TRIM_SLIDE_INIT; omega)
    .x25 .x0 (codeSlice_at_eq sl.p042 6 (by decide) rfl) (codeSlice_at_eq sl.p042 7 (by decide) rfl) p7 pcp7
  have hp7_25 : p7.getReg .x25 = BitVec.ofNat 64 0 := by
    rw [rp7 .x25 (by decide), rp6 .x25 (by decide), rp5 .x25 (by decide), rp4_25]; unfold updateMap; rw [ite_eq_right (by intro h; injection h; omega), hFr.1, hmode]
  have heq_m : ¬ (p7.getReg .x25 ≠ p7.getReg .x0) := by rw [hp7_25, MachineState.getReg_x0]; decide
  rw [ite_eq_right heq_m] at pcp8
  have hp8_27 : p8.getReg .x27 = BitVec.ofNat 64 fr.stop := by
    rw [rp8 .x27, rp7 .x27 (by decide), rp6_27]; simp [updateMap, fb, hFr.2.2.1]
  have hp8_18 : p8.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap :=
    (rp8 .x18).trans ((rp7 .x18 (by decide)).trans ((rp6 .x18 (by decide)).trans ((rp5 .x18 (by decide)).trans ((rp4 .x18 (by decide)).trans hp3_18))))
  have hmp3_8 : p8.mem = p3.mem := mp8.trans (mp7.trans (mp6.trans (mp5.trans mp4)))
  obtain ⟨p9, cp9, pcp9, hrp9, hcfp9, rp9⟩ := ex_w3_store_word_off (k := 6) (by omega) .x18 .x27 (by decide)
    (codeSlice_at_eq sl.p075 5 (by decide) rfl) p8 pcp8 (hrp3.of_mem_eq hmp3_8) acc .w3Persist (hfb_ok 6 (by decide)) hp8_18
  have hp9_29 : p9.getReg .x29 = BitVec.ofNat 64 heap :=
    (rp9 .x29).trans ((rp8 .x29).trans ((rp7 .x29 (by decide)).trans ((rp6 .x29 (by decide)).trans ((rp5 .x29 (by decide)).trans
      ((rp4 .x29 (by decide)).trans ((rp3 .x29).trans ((rp2 .x29 (by decide)).trans ((rp1 .x29 (by decide) (by decide) (by decide)).trans h29))))))))
  have hp9_30 : p9.getReg .x30 = s0.getReg .x30 :=
    (rp9 .x30).trans ((rp8 .x30).trans ((rp7 .x30 (by decide)).trans ((rp6 .x30 (by decide)).trans ((rp5 .x30 (by decide)).trans
      ((rp4 .x30 (by decide)).trans ((rp3 .x30).trans ((rp2 .x30 (by decide)).trans (rp1 .x30 (by decide) (by decide) (by decide)))))))))
  let w3W0 := updateMap (updateMap w3Words ⟨.w3Persist, fb + 4⟩ (p2.getReg .x24)) ⟨.w3Persist, fb + 6⟩ (p8.getReg .x27)
  have hW0_sp : w3W0 ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp := by
    have h4 : (W3Word.mk .w3Persist W3P_SP) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; dsimp [fb, W3P_SP, W3P_FRAME_BASE] at *; omega
    have h6 : (W3Word.mk .w3Persist W3P_SP) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; dsimp [fb, W3P_SP, W3P_FRAME_BASE] at *; omega
    simp [w3W0, updateMap, h4, h6, hWSp]
  have hFr0 : HasW3Frame w3W0 (sp - 1) { fr with phase := 4, trim := fr.stop } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h4 : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.1
    · have h4 : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.1
    · have h4 : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.2.1
    · have h4 : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.2.2.1
    · have h6 : (W3Word.mk .w3Persist (fb + 4)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h6, fb, hp2_24]
    · have h4 : (W3Word.mk .w3Persist (fb + 5)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 5)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.2.2.2.2.1
    · simp [w3W0, updateMap, fb, hp8_27]
    · have h4 : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 4⟩ := by intro h; injection h; omega
      have h6 : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
      simp [w3W0, updateMap, h4, h6, fb]; exact hFr.2.2.2.2.2.2.2
  -- Loop induction on `fuel = trim - (fr.base + fr.b1)`
  have hLoop : ∀ (fuel trim : Nat) (hft : fr.base + fr.b1 + fuel = trim) (ht2 : trim ≤ fr.stop)
      (curC : AnyCell → Int) (curW : W3Word → Word) (st : State),
      st.pc = pcAt IDX_W3_TRIM_SLIDE_LOOP →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      W3Realizes cfg st heap live w3Live curC w3Cells words curW →
      BaseNonWideEq cells curC →
      curW ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp →
      HasW3Frame curW (sp - 1) { fr with phase := 4, trim := trim } →
      (∀ j, trim ≤ j → j < fr.stop →
        cells (.base ⟨.determinant, j⟩) * cells (.base ⟨.determinant, fr.base + 1⟩) <
        cells (.base ⟨.determinant, j + 1⟩) * cells (.base ⟨.determinant, fr.base⟩)) →
      ∃ t bs bc trimEnd cells' w3Words',
        Cps (bkzImage cfg) regions st t bs bc ∧
        bs ≤ fuel * (28 * L * L + 130 * L + 380) + 60 ∧
        bc ≤ fuel * (28 * L * L + 130 * L + 380) + 60 ∧
        fr.base + fr.b1 ≤ trimEnd ∧ trimEnd ≤ fr.stop ∧
        (∀ j, trimEnd ≤ j → j < fr.stop →
          cells (.base ⟨.determinant, j⟩) * cells (.base ⟨.determinant, fr.base + 1⟩) <
          cells (.base ⟨.determinant, j + 1⟩) * cells (.base ⟨.determinant, fr.base⟩)) ∧
        W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words' ∧
        BaseNonWideEq curC cells' ∧
        (∀ c : BkzCell, cells' (.bkz c) = curC (.bkz c)) ∧
        HasW3Frame w3Words' (sp - 1) { fr with phase := 4, trim := trimEnd } ∧
        (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ →
          w ≠ ⟨.w3Persist, fb + 6⟩ → w3Words' w = curW w) ∧
        (trimEnd = fr.base + fr.b1 →
          t.pc = pcAt IDX_W3_FRAME_POP ∧
          w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 0) ∧
        (fr.base + fr.b1 < trimEnd →
          t.pc = pcAt IDX_W3_W3_LS_DIRECT ∧
          cells (.base ⟨.determinant, trimEnd⟩) * cells (.base ⟨.determinant, fr.base⟩) ≤
          cells (.base ⟨.determinant, trimEnd - 1⟩) * cells (.base ⟨.determinant, fr.base + 1⟩) ∧
          t.getReg .x21 = BitVec.ofNat 64 fr.base ∧
          t.getReg .x22 = BitVec.ofNat 64 trimEnd ∧
          t.getReg .x23 = BitVec.ofNat 64 0 ∧
          t.getReg .x24 = BitVec.ofNat 64 0) ∧
        ControlFrame st t heap ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = st.getReg .x30 := by
    intro fuel
    induction fuel with
    | zero =>
      intro trim hft ht2 curC curW st hpc h29' hreal' _ hSp' hFr' hTrim'
      obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
        sl.p076 sl.p077 sl.p078 st hpc h29' hreal' acc hSp'
      obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word_off (k := 1) (by omega) .x21 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p079 0 (by decide) rfl) s1 pc1 (hreal'.of_mem_eq m1) acc .w3Persist (hfb_ok 1 (by decide)) r1_18
      obtain ⟨s3, c3, pc3, m3, r3_22, r3⟩ := ex_w3_load_word_off (k := 6) (by omega) .x22 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p079 1 (by decide) rfl) s2 pc2 (hreal'.of_mem_eq (m2.trans m1)) acc .w3Persist (hfb_ok 6 (by decide)) ((r2 .x18 (by decide)).trans r1_18)
      obtain ⟨s4, c4, pc4, m4, r4_23, r4⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p079 2 (by decide) rfl) s3 pc3 (hreal'.of_mem_eq (m3.trans (m2.trans m1))) acc .w3Persist (hfb_ok 3 (by decide)) ((r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans r1_18))
      obtain ⟨s5, c5, pc5, m5, r5_24, r5⟩ := ex_sub (by omega) .x24 .x22 .x21 (by decide) (codeSlice_at_eq sl.p079 3 (by decide) rfl) s4 pc4
      obtain ⟨s6, bs6, c6, hbs6, pc6, m6, r6⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TRIM_SLIDE_POP0; omega)
        .x23 .x24 (codeSlice_at_eq sl.p079 4 (by decide) rfl) (codeSlice_at_eq sl.p079 5 (by decide) rfl) s5 pc5
      have h5_24 : s5.getReg .x24 = BitVec.ofNat 64 (trim - fr.base) := by
        rw [r5_24, r4 .x22 (by decide), r3_22, hFr'.2.2.2.2.2.2.1, r4 .x21 (by decide), r3 .x21 (by decide), r2_21, hFr'.2.1]; dsimp only
        exact bv_sub_ofNat (by omega) (by omega)
      have hnotlt : ¬ ((s5.getReg .x23).toNat < (s5.getReg .x24).toNat) := by
        rw [r5 .x23 (by decide), r4_23, hFr'.2.2.2.1, h5_24]; dsimp only; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hnotlt] at pc6
      have hm06 : s6.mem = st.mem := m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))
      have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap :=
        (r6 .x29).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide) (by decide)).trans h29')))))
      have h6_30 : s6.getReg .x30 = st.getReg .x30 :=
        (r6 .x30).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide) (by decide) (by decide))))))
      -- `8457..8466`: `W3P_RET_FLAG := 0; JAL IDX_W3_FRAME_POP`
      obtain ⟨s7, c7, pc7, m7, r7_18, r7⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
        (W3WordKind.w3Persist.base cfg) 9 (w3Persist_lt hcfg 9 (by decide)) sl.p103 s6 pc6 h6_29
      obtain ⟨s8, c8, pc8, hr8, hcf8, r8⟩ := ex_w3_store_word (by omega) .x18 .x0
        (codeSlice_at_eq sl.p104 0 (by decide) rfl) s7 pc7 (hreal'.of_mem_eq (m7.trans hm06)) acc ⟨.w3Persist, W3P_RET_FLAG⟩ (w3Persist_placed 9 (by decide)) r7_18
      obtain ⟨s9, c9, pc9, m9, r9⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_FRAME_POP; omega)
        (codeSlice_at_eq sl.p104 1 (by decide) rfl) s8 pc8
      have hFr_pop : HasW3Frame (updateMap curW ⟨.w3Persist, W3P_RET_FLAG⟩ (s7.getReg .x0)) (sp - 1) { fr with phase := 4, trim := trim } := by
        have hne : ∀ d < 8, (W3Word.mk .w3Persist (fb + d)) ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ := fun d hd h => by
          injection h; dsimp [fb, W3P_RET_FLAG, W3P_FRAME_BASE] at *; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold updateMap; rw [ite_eq_right (hne 0 (by decide))]; exact hFr'.1
        · simp [updateMap, hne 1 (by decide), fb]; exact hFr'.2.1
        · simp [updateMap, hne 2 (by decide), fb]; exact hFr'.2.2.1
        · simp [updateMap, hne 3 (by decide), fb]; exact hFr'.2.2.2.1
        · simp [updateMap, hne 4 (by decide), fb]; exact hFr'.2.2.2.2.1
        · simp [updateMap, hne 5 (by decide), fb]; exact hFr'.2.2.2.2.2.1
        · simp [updateMap, hne 6 (by decide), fb]; exact hFr'.2.2.2.2.2.2.1
        · simp [updateMap, hne 7 (by decide), fb]; exact hFr'.2.2.2.2.2.2.2
      refine ⟨s9, _, _, trim, curC, _, c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8 |>.trans c9,
        by omega, by omega, by omega, ht2, hTrim', hr8.of_mem_eq m9, BaseNonWideEq.refl curC, fun _ => rfl, hFr_pop,
        fun w hlc _ => by simp only [updateMap]; rw [ite_eq_right hlc],
        fun _ => ⟨pc9, by simp [updateMap, MachineState.getReg_x0]⟩,
        fun h => by omega,
        fun slot hs64 => (getMem_of_mem_eq m9 _).trans ((hcf8 slot hs64).trans (getMem_of_mem_eq (m7.trans hm06) _)),
        (r9 .x29).trans ((r8 .x29).trans ((r7 .x29 (by decide)).trans h6_29)),
        (r9 .x30).trans ((r8 .x30).trans ((r7 .x30 (by decide)).trans h6_30))⟩
    | succ fuel ih =>
      intro trim hft ht2 curC curW st hpc h29' hreal' hbnw' hSp' hFr' hTrim'
      obtain ⟨s1, c1, pc1, m1, r1_18, r1⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
        sl.p076 sl.p077 sl.p078 st hpc h29' hreal' acc hSp'
      obtain ⟨s2, c2, pc2, m2, r2_21, r2⟩ := ex_w3_load_word_off (k := 1) (by omega) .x21 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p079 0 (by decide) rfl) s1 pc1 (hreal'.of_mem_eq m1) acc .w3Persist (hfb_ok 1 (by decide)) r1_18
      obtain ⟨s3, c3, pc3, m3, r3_22, r3⟩ := ex_w3_load_word_off (k := 6) (by omega) .x22 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p079 1 (by decide) rfl) s2 pc2 (hreal'.of_mem_eq (m2.trans m1)) acc .w3Persist (hfb_ok 6 (by decide)) ((r2 .x18 (by decide)).trans r1_18)
      obtain ⟨s4, c4, pc4, m4, r4_23, r4⟩ := ex_w3_load_word_off (k := 3) (by omega) .x23 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p079 2 (by decide) rfl) s3 pc3 (hreal'.of_mem_eq (m3.trans (m2.trans m1))) acc .w3Persist (hfb_ok 3 (by decide)) ((r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans r1_18))
      obtain ⟨s5, c5, pc5, m5, r5_24, r5⟩ := ex_sub (by omega) .x24 .x22 .x21 (by decide) (codeSlice_at_eq sl.p079 3 (by decide) rfl) s4 pc4
      obtain ⟨s6, bs6, c6, hbs6, pc6, m6, r6⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TRIM_SLIDE_POP0; omega)
        .x23 .x24 (codeSlice_at_eq sl.p079 4 (by decide) rfl) (codeSlice_at_eq sl.p079 5 (by decide) rfl) s5 pc5
      have h5_24 : s5.getReg .x24 = BitVec.ofNat 64 (trim - fr.base) := by
        rw [r5_24, r4 .x22 (by decide), r3_22, hFr'.2.2.2.2.2.2.1, r4 .x21 (by decide), r3 .x21 (by decide), r2_21, hFr'.2.1]; dsimp only
        exact bv_sub_ofNat (by omega) (by omega)
      have hlt_b1 : (s5.getReg .x23).toNat < (s5.getReg .x24).toNat := by
        rw [r5 .x23 (by decide), r4_23, hFr'.2.2.2.1, h5_24]; dsimp only; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_left hlt_b1] at pc6
      obtain ⟨s7, c7, pc7, m7, r7_25, r7⟩ := ex_addi (by omega) .x25 .x22 (by decide) (-1) (codeSlice_at_eq sl.p079 6 (by decide) rfl) s6 pc6
      have hm07 : s7.mem = st.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))
      have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 fr.base :=
        (r7 .x21 (by decide)).trans ((r6 .x21).trans ((r5 .x21 (by decide)).trans ((r4 .x21 (by decide)).trans ((r3 .x21 (by decide)).trans (r2_21.trans hFr'.2.1)))))
      have h7_25 : s7.getReg .x25 = BitVec.ofNat 64 (trim - 1) := by
        rw [r7_25, r6 .x22, r5 .x22 (by decide), r4 .x22 (by decide), r3_22, hFr'.2.2.2.2.2.2.1]; dsimp only; exact bv_sub_one (by omega) (by omega)
      have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap :=
        (r7 .x29 (by decide)).trans ((r6 .x29).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide) (by decide)).trans h29'))))))
      have h7_30 : s7.getReg .x30 = st.getReg .x30 :=
        (r7 .x30 (by decide)).trans ((r6 .x30).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide) (by decide) (by decide)))))))
      -- Call `ex_w3_trim_det_cmp` (`8286..8430`)!
      have hneg_sl : CodeSlice (bkzImage cfg) 8422 isNegativeX20 :=
        codeSlice_prefix (xs := isNegativeX20) (ys := [.BNE .x2 .x0 8, .JAL .x0 (jalOff 8430 IDX_W3_TRIM_SLIDE_LAUNCH)]) sl.p098
      obtain ⟨s8, bs8, bc8, curC1, c8, hbs8, hbc8, pc8, hreal8, hbnw8, hbkz8, hcf8, h8_29, h8_30⟩ :=
        ex_w3_trim_det_cmp (start := 8286) (launchIdx := IDX_W3_TRIM_SLIDE_LAUNCH) (i1 := 1) (i2 := 6)
          (aIdx := trim) (bIdx := fr.base) hcfg (by omega) (by unfold IDX_W3_TRIM_SLIDE_LAUNCH; omega)
          hLpos hLLe hsp1 hsp2 (by decide) (by decide) (by omega) (by omega) (by omega) hSp'
          hFr'.2.1 hFr'.2.2.2.2.2.2.1
          (by rw [hbnw' ⟨.determinant, trim - 1⟩ (by simp)]; exact hDetB (trim - 1) (by omega) (by omega))
          (by rw [hbnw' ⟨.determinant, fr.base + 1⟩ (by simp)]; exact hDetB (fr.base + 1) (by omega) (by omega))
          (by rw [hbnw' ⟨.determinant, trim⟩ (by simp)]; exact hDetB trim (by omega) ht2)
          (by rw [hbnw' ⟨.determinant, fr.base⟩ (by simp)]; exact hDetB fr.base le_rfl (by omega))
          sl.p080 (codeSlice_at_eq sl.p081 0 (by decide) rfl) sl.p082 sl.p083 (codeSlice_at_eq sl.p084 0 (by decide) rfl)
          sl.p085 sl.p086 sl.p087 (codeSlice_at_eq sl.p088 0 (by decide) rfl) (codeSlice_at_eq sl.p088 1 (by decide) rfl)
          sl.p089 sl.p090 sl.p091 (codeSlice_at_eq sl.p092 0 (by decide) rfl)
          sl.p093 sl.p094 sl.p095 (codeSlice_at_eq sl.p096 0 (by decide) rfl)
          sl.p097 hneg_sl (codeSlice_at_eq sl.p098 7 (by decide) rfl) (codeSlice_at_eq sl.p098 8 (by decide) rfl)
          acc s7 pc7 h7_21 h7_25 h7_29 (hreal'.of_mem_eq hm07)
      rw [hbnw' ⟨.determinant, trim - 1⟩ (by simp), hbnw' ⟨.determinant, fr.base + 1⟩ (by simp),
          hbnw' ⟨.determinant, trim⟩ (by simp), hbnw' ⟨.determinant, fr.base⟩ (by simp)] at pc8
      have hcps_08 := c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8
      have hcf_08 : ControlFrame st s8 heap := fun slot hs64 => (hcf8 slot hs64).trans (getMem_of_mem_eq hm07 _)
      by_cases hlt_det : cells (.base ⟨.determinant, trim - 1⟩) * cells (.base ⟨.determinant, fr.base + 1⟩) <
          cells (.base ⟨.determinant, trim⟩) * cells (.base ⟨.determinant, fr.base⟩)
      · -- Trim succeeds: decrement `fr.trim := trim - 1`, jump back to `IDX_W3_TRIM_SLIDE_LOOP`
        rw [ite_eq_left hlt_det] at pc8
        obtain ⟨s9, c9, pc9, m9, r9_18, r9⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
          sl.p099 sl.p100 sl.p101 s8 pc8 h8_29 hreal8 acc hSp'
        obtain ⟨s10, c10, pc10, m10, r10_22, r10⟩ := ex_w3_load_word_off (k := 6) (by omega) .x22 .x18 (by decide) (by decide)
          (codeSlice_at_eq sl.p102 0 (by decide) rfl) s9 pc9 (hreal8.of_mem_eq m9) acc .w3Persist (hfb_ok 6 (by decide)) r9_18
        obtain ⟨s11, c11, pc11, m11, r11_22, r11⟩ := ex_addi (by omega) .x22 .x22 (by decide) (-1)
          (codeSlice_at_eq sl.p102 1 (by decide) rfl) s10 pc10
        have h11_22 : s11.getReg .x22 = BitVec.ofNat 64 (trim - 1) := by
          rw [r11_22, r10_22, hFr'.2.2.2.2.2.2.1]; dsimp only; exact bv_sub_one (by omega) (by omega)
        have h11_18 : s11.getReg .x18 = (W3Word.mk .w3Persist fb).address cfg heap := (r11 .x18 (by decide)).trans ((r10 .x18 (by decide)).trans r9_18)
        obtain ⟨s12, c12, pc12, hr12, hcf12, r12⟩ := ex_w3_store_word_off (k := 6) (by omega) .x18 .x22 (by decide)
          (codeSlice_at_eq sl.p102 2 (by decide) rfl) s11 pc11 (hreal8.of_mem_eq (m11.trans (m10.trans m9))) acc .w3Persist (hfb_ok 6 (by decide)) h11_18
        obtain ⟨s13, c13, pc13, m13, r13⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_TRIM_SLIDE_LOOP; omega)
          (codeSlice_at_eq sl.p102 3 (by decide) rfl) s12 pc12
        let curW1 := updateMap curW ⟨.w3Persist, fb + 6⟩ (s11.getReg .x22)
        have hSp1 : curW1 ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp := by
          have hne : (W3Word.mk .w3Persist W3P_SP) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; dsimp [fb, W3P_SP, W3P_FRAME_BASE] at *; omega
          simp [curW1, updateMap, hne, hSp']
        have hFr1 : HasW3Frame curW1 (sp - 1) { fr with phase := 4, trim := trim - 1 } := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hne : (W3Word.mk .w3Persist (fb + 0)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.1
          · have hne : (W3Word.mk .w3Persist (fb + 1)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.1
          · have hne : (W3Word.mk .w3Persist (fb + 2)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.1
          · have hne : (W3Word.mk .w3Persist (fb + 3)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.2.1
          · have hne : (W3Word.mk .w3Persist (fb + 4)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.2.2.1
          · have hne : (W3Word.mk .w3Persist (fb + 5)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.2.2.2.1
          · simp [curW1, updateMap, fb, h11_22]
          · have hne : (W3Word.mk .w3Persist (fb + 7)) ≠ ⟨.w3Persist, fb + 6⟩ := by intro h; injection h; omega
            simp [curW1, updateMap, hne, fb]; exact hFr'.2.2.2.2.2.2.2
        have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap :=
          (r13 .x29).trans ((r12 .x29).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide) (by decide)).trans h8_29))))
        have h13_30 : s13.getReg .x30 = st.getReg .x30 :=
          (r13 .x30).trans ((r12 .x30).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide) (by decide) (by decide)).trans (h8_30.trans h7_30)))))
        obtain ⟨t, bsI, bcI, trimEnd, cellsF, w3WF, hcI, hbsI, hbcI, hte1, hte2, hTrimF, hrF, hbnwF, hbkzF, hFrF, hWO_F, hPopF, hDirF, hcfF, h29F, h30F⟩ :=
          ih (trim - 1) (by omega) (by omega) curC1 curW1 s13 pc13 h13_29 (hr12.of_mem_eq m13) (hbnw'.trans hbnw8) hSp1 hFr1
            (fun j hj1 hj2 => by
              by_cases hj : j = trim - 1
              · subst hj; rw [show trim - 1 + 1 = trim by omega]; exact hlt_det
              · exact hTrim' j (by omega) hj2)
        have hfuel_eq : (fuel + 1) * (28 * L * L + 130 * L + 380) = fuel * (28 * L * L + 130 * L + 380) + (28 * L * L + 130 * L + 380) := by ring
        refine ⟨t, _, _, trimEnd, cellsF, w3WF,
          hcps_08.trans c9 |>.trans c10 |>.trans c11 |>.trans c12 |>.trans c13 |>.trans hcI,
          by omega, by omega, hte1, hte2, hTrimF, hrF, hbnw8.trans hbnwF, fun c => (hbkzF c).trans (hbkz8 c),
          hFrF, fun w hlc h6 => by rw [hWO_F w hlc h6]; simp only [curW1, updateMap]; rw [ite_eq_right h6],
          hPopF, hDirF,
          (hcf_08.trans (fun slot hs64 => (getMem_of_mem_eq m13 _).trans ((hcf12 slot hs64).trans (getMem_of_mem_eq (m11.trans (m10.trans m9)) _)))).trans hcfF,
          h29F, h30F.trans h13_30⟩
      · -- Trim stops: launch final direct Primal SVP at `IDX_W3_TRIM_SLIDE_LAUNCH (8467..8493)`!
        rw [ite_eq_right hlt_det] at pc8
        obtain ⟨s9, c9, pc9, m9, r9_18, r9⟩ := ex_w3_load_frame_ptr8 hcfg (by omega) hsp1 hsp2
          sl.p105 sl.p106 sl.p107 s8 pc8 h8_29 hreal8 acc hSp'
        obtain ⟨s10, c10, pc10, m10, r10_21, r10⟩ := ex_w3_load_word_off (k := 1) (by omega) .x21 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p108 0 (by decide) rfl) s9 pc9 (hreal8.of_mem_eq m9) acc .w3Persist (hfb_ok 1 (by decide)) r9_18
        obtain ⟨s11, c11, pc11, m11, r11_22, r11⟩ := ex_w3_load_word_off (k := 6) (by omega) .x22 .x18 (by decide) (by decide) (codeSlice_at_eq sl.p108 1 (by decide) rfl) s10 pc10 (hreal8.of_mem_eq (m10.trans m9)) acc .w3Persist (hfb_ok 6 (by decide)) ((r10 .x18 (by decide)).trans r9_18)
        obtain ⟨s12, c12, pc12, m12, r12_23, r12⟩ := ex_addi (by omega) .x23 .x0 (by decide) 0 (codeSlice_at_eq sl.p108 2 (by decide) rfl) s11 pc11
        obtain ⟨s13, c13, pc13, m13, r13_24, r13⟩ := ex_addi (by omega) .x24 .x0 (by decide) 0 (codeSlice_at_eq sl.p108 3 (by decide) rfl) s12 pc12
        obtain ⟨s14, c14, pc14, m14, r14⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_W3_LS_DIRECT; omega) (codeSlice_at_eq sl.p108 4 (by decide) rfl) s13 pc13
        have hm8_14 : s14.mem = s8.mem := m14.trans (m13.trans (m12.trans (m11.trans (m10.trans m9))))
        have hfuel_ge : 1 * (28 * L * L + 130 * L + 380) ≤ (fuel + 1) * (28 * L * L + 130 * L + 380) :=
          Nat.mul_le_mul_right _ (by omega)
        refine ⟨s14, _, _, trim, curC1, curW,
          hcps_08.trans c9 |>.trans c10 |>.trans c11 |>.trans c12 |>.trans c13 |>.trans c14,
          by omega, by omega, by omega, ht2, hTrim', hreal8.of_mem_eq hm8_14, hbnw8, hbkz8, hFr',
          fun _ _ _ => rfl, fun h => by omega,
          fun _ => ⟨pc14, by omega,
            (r14 .x21).trans ((r13 .x21 (by decide)).trans ((r12 .x21 (by decide)).trans ((r11 .x21 (by decide)).trans (r10_21.trans hFr'.2.1)))),
            (r14 .x22).trans ((r13 .x22 (by decide)).trans ((r12 .x22 (by decide)).trans (r11_22.trans hFr'.2.2.2.2.2.2.1))),
            by rw [(r14 .x23).trans ((r13 .x23 (by decide)).trans r12_23), MachineState.getReg_x0]; rfl,
            by rw [(r14 .x24).trans r13_24, MachineState.getReg_x0]; rfl⟩,
          hcf_08.trans (CellControl64.of_memory hm8_14),
          (r14 .x29).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide) (by decide)).trans h8_29))))),
          (r14 .x30).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide) (by decide) (by decide)).trans (h8_30.trans h7_30))))))⟩
  obtain ⟨t, bsL, bcL, trimEnd, cellsF, w3WF, hcL, hbsL, hbcL, hte1, hte2, hTrimF, hrF, hbnwF, hbkzF, hFrF, hWO_F, hPopF, hDirF, hcfL, h29F, h30F⟩ :=
    hLoop (fr.stop - (fr.base + fr.b1)) fr.stop (by omega) le_rfl cells w3W0 p9 pcp9 hp9_29 hrp9 (BaseNonWideEq.refl cells) hW0_sp hFr0 (fun _ h1 h2 => by omega)
  have hmul_le : (fr.stop - (fr.base + fr.b1)) * (28 * L * L + 130 * L + 380) ≤ (fr.stop - fr.base) * (28 * L * L + 130 * L + 380) :=
    Nat.mul_le_mul_right _ (by omega)
  have hcps_pre := cp1.trans cp2 |>.trans cp3 |>.trans cp4 |>.trans cp5 |>.trans cp6 |>.trans cp7 |>.trans cp8 |>.trans cp9
  have hcf_pre : ControlFrame s0 p9 heap := fun slot hs64 =>
    (hcfp9 slot hs64).trans ((getMem_of_mem_eq hmp3_8 _).trans ((hcfp3 slot hs64).trans (getMem_of_mem_eq (mp2.trans mp1) _)))
  refine ⟨t, _, _, trimEnd, cellsF, w3WF, hcps_pre.trans hcL, by omega, by omega, hte1, hte2, hTrimF, hrF, hbnwF, hbkzF, hFrF,
    fun w hlc h4 h6 => by rw [hWO_F w hlc h6]; simp only [w3W0, updateMap, fb]; rw [ite_eq_right h6, ite_eq_right h4],
    hPopF, hDirF, hcf_pre.trans hcfL, h29F, h30F.trans hp9_30⟩

end HermiteSVP.Bkz.W3ControlBlocks

#print axioms HermiteSVP.Bkz.W3ControlBlocks.w3_hook_entry_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.w3_hook_enumDone_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.w3_hook_afterInsert_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.w3_hook_afterNoImp_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.w3_reenter_lll_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk40_w3Entry_dispatch_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk40_w3Entry_first_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk41_w3OuterLoop_step_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk41_w3OuterLoop_end_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk42_w3LaunchSub_direct_entry_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk42_w3LaunchSub_push_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk43_w3FrameStart_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_afterInsert_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_afterNoImp_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_subResume_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_afterFinal_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_framePop_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_frameStep_phase4_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_frameStep_boundary_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_phase0_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_phase1_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_phase2_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_phase3_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_trimLoop_dual_at
#print axioms HermiteSVP.Bkz.W3ControlBlocks.blk44_trimLoop_slide_at
