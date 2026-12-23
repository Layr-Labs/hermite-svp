import Submission.Bkz.BkzW3LiveState
import Submission.W4.W4Layout
import Submission.W4.W4Encode

/-!
# Wave-4 Image Extension, Zero-Reproof Wave-3 Transport & `W4Realizes` (`Submission/W4/W4Transport.lean`)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HermiteSVP.W4.Transport

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellHeap64 CellClear64 Digit32MemorySplice
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.W3LiveState
open HermiteSVP.W4.Layout HermiteSVP.W4.Encode

/-! ## Section 1: `W4PatchedImage` & `transport_w3_to_w4` -/

def W4_PATCH_IDX : Nat := IDX_EXIT + 1 -- `5382`

structure W4PatchedImage (cfg : BkzConfig) (ext : Image) : Prop where
  w3_on      : cfg.w3Mode = true
  data_empty : ext.data = []
  agree_w3   : ∀ i < W3_TOTAL_CODE_LEN, i ≠ W4_PATCH_IDX → ext.code[i]? = (bkzImage cfg).code[i]?

theorem W4PatchedImage.toPatchedImage {cfg : BkzConfig} {ext : Image}
    (hp : W4PatchedImage cfg ext) : PatchedImage ext where
  data_empty := hp.data_empty
  agree := fun i hi hne => by
    have h1 := hp.agree_w3 i (by unfold W3_TOTAL_CODE_LEN; omega) (by unfold W4_PATCH_IDX IDX_EXIT; omega)
    rw [h1]
    exact (bkzImage_patched cfg).agree i hi hne

private theorem w4_cps_zero_eq {img : Image} {regs : Option MemoryRegions}
    {s t : State} {cycles : Nat} (h : Cps img regs s t 0 cycles) : t = s ∧ cycles = 0 := by
  have h0 := h 0
  simp only [execute, Execution.charge] at h0
  injection h0 with _ hst hcy
  exact ⟨hst.symm, by omega⟩

private theorem w4_execute_ordinary_step {img : Image} {regs : Option MemoryRegions}
    {s next : State} {instr : Instruction} {fuel : Nat}
    (hfetch : fetch img s = some instr) (hne : instr ≠ .base .ECALL)
    (hallow : instructionMemoryAllowed regs img s instr = true)
    (hord : ordinaryStep s instr = some next) :
    execute img (fuel + 1) s regs = (execute img fuel next regs).charge (instructionCycles instr) := by
  conv_lhs => unfold execute
  rw [hfetch]
  cases instr with
  | base op =>
    cases op with
    | ECALL => exact absurd rfl hne
    | _ => simp [hallow, hord]
  | word _ | sraiw _ => simp [hallow, hord]

private theorem fetch_bkz_of_outputTrap {cfg : BkzConfig} {s : State} (htrap : OutputTrap s) :
    fetch (bkzImage cfg) s = fetch CellImage64.image s :=
  outputTrap_fetch_eq (bkzImage_patched cfg) htrap

private theorem outputTrap_bkz_cps {cfg : BkzConfig} {regs : Option MemoryRegions}
    {s t : State} {steps cycles : Nat}
    (htrap : OutputTrap s) (hcps : Cps (bkzImage cfg) regs s t steps cycles) :
    OutputTrap t := by
  induction steps generalizing s cycles with
  | zero =>
    obtain ⟨rfl, _⟩ := w4_cps_zero_eq hcps
    exact htrap
  | succ k ih =>
    obtain ⟨instr, next, cycles', hfetch, hne, _, hord, _, hrest⟩ := cps_peel_step hcps
    rw [fetch_bkz_of_outputTrap htrap] at hfetch
    exact ih (outputTrap_step htrap hfetch hne hord) hrest

private theorem fetch_at_idx (img : Image) (s : State) (i : Nat) (hi : i < 2 ^ 30) (hpc : s.pc = pcAt i) :
    fetch img s = (img.code[i]?).bind decodeInstruction := by
  unfold fetch
  have hpc_nat : s.pc.toNat = 4096 + 4 * i := by
    rw [hpc]; unfold pcAt; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hpc_nat]
  have h1 : (0x1000 : Nat) ≤ 4096 + 4 * i ∧ (4096 + 4 * i) % 4 = 0 := by omega
  have h2 : (4096 + 4 * i - 0x1000) / 4 = i := by omega
  rw [ite_eq_left h1, h2]
  cases img.code[i]? <;> rfl

private theorem fetch_bkz_5382 (cfg : BkzConfig) (s : State) (hpc : s.pc = pcAt W4_PATCH_IDX) :
    fetch (bkzImage cfg) s = some (.base (.JAL .x0 (jalOff 5382 RESUME_OUTPUT_IDX))) := by
  rw [fetch_at_idx (bkzImage cfg) s 5382 (by decide) hpc]
  exact (bkzBlockSlices cfg).b22 1 (by decide)

private theorem fetch_w4_of_ne_5382 {cfg : BkzConfig} {ext : Image}
    (hp : W4PatchedImage cfg ext) {s : State} {instr : Instruction}
    (hfetch : fetch (bkzImage cfg) s = some instr) (hne : s.pc ≠ pcAt W4_PATCH_IDX) :
    fetch ext s = some instr := by
  unfold fetch at hfetch ⊢
  split at hfetch
  · rename_i halign
    have hidx_lt : (s.pc.toNat - 0x1000) / 4 < W3_TOTAL_CODE_LEN := by
      cases hget : (bkzImage cfg).code[(s.pc.toNat - 0x1000) / 4]? with
      | none => rw [hget] at hfetch; cases hfetch
      | some _ =>
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        rw [bkzImage_length_eq cfg, hp.w3_on] at hlt
        simpa using hlt
    have hidx_ne : (s.pc.toNat - 0x1000) / 4 ≠ W4_PATCH_IDX := by
      intro heq
      apply hne
      apply BitVec.eq_of_toNat_eq
      have : (pcAt W4_PATCH_IDX).toNat = 4096 + 4 * 5382 := by unfold W4_PATCH_IDX IDX_EXIT pcAt; rfl
      unfold W4_PATCH_IDX IDX_EXIT at heq
      omega
    rw [ite_eq_left halign, hp.agree_w3 _ hidx_lt hidx_ne]
    exact hfetch
  · cases hfetch

private theorem jal_5382_pc :
    pcAt W4_PATCH_IDX + signExtend21 (jalOff 5382 RESUME_OUTPUT_IDX) = pcAt 2990 := by
  unfold W4_PATCH_IDX IDX_EXIT RESUME_OUTPUT_IDX jalOff pcAt; decide

/-- **Zero-Reproof Wave-3 → Wave-4 Transport + Automatic Memory Framing**:
ANY `Cps (bkzImage cfg) (some w3Regs) s t steps cycles` ending outside `OutputTrap`
transports verbatim to `Cps ext (some w4Regs) s t steps cycles`, AND leaves EVERY memory
address outside `w3Regs` (including ALL Wave-4 words and cells!) bit-for-bit untouched! -/
theorem transport_w3_to_w4 {cfg : BkzConfig} {ext : Image} {w3Regs w4Regs : MemoryRegions}
    {s t : State} {steps cycles : Nat}
    (hp : W4PatchedImage cfg ext) (hsub : RegionsSub w3Regs w4Regs)
    (hcps : Cps (bkzImage cfg) (some w3Regs) s t steps cycles)
    (hnot_trap : ¬ OutputTrap t) :
    Cps ext (some w4Regs) s t steps cycles ∧
    (∀ target, OutsideRegions w3Regs target → t.getMem target = s.getMem target) := by
  have hdata_bkz : (bkzImage cfg).data = [] := rfl
  induction steps generalizing s cycles with
  | zero =>
    obtain ⟨rfl, rfl⟩ := w4_cps_zero_eq hcps
    refine ⟨fun fuel => by simp [Execution.charge], fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨instr, next, cycles', hfetch, hne, hallow, hord, rfl, hrest⟩ := cps_peel_step hcps
    have hpc_ne : s.pc ≠ pcAt W4_PATCH_IDX := by
      intro heq
      have hf := fetch_bkz_5382 cfg s heq
      rw [hf] at hfetch
      injection hfetch with hi; subst hi
      have hnext : next = execInstrBr s (.JAL .x0 (jalOff 5382 RESUME_OUTPUT_IDX)) := by
        unfold ordinaryStep at hord
        simp only [memoryArgumentsValid, memAccess, ite_true, Option.some.injEq] at hord
        exact hord.symm
      have htrap_next : OutputTrap next := by
        left; refine ⟨2990, by omega, by omega, ?_⟩
        rw [hnext]; simp only [execInstrBr, MachineState.setPC, MachineState.setReg, heq]
        exact jal_5382_pc
      exact hnot_trap (outputTrap_bkz_cps htrap_next hrest)
    have hfetch_ext := fetch_w4_of_ne_5382 hp hfetch hpc_ne
    have hallow_ext := instructionMemoryAllowed_mono hsub hdata_bkz hp.data_empty s instr hallow
    obtain ⟨hrest_ext, hrest_frame⟩ := ih hrest
    refine ⟨?_, ?_⟩
    · intro fuel
      rw [show k + 1 + fuel = (k + fuel) + 1 by omega]
      rw [w4_execute_ordinary_step hfetch_ext hne hallow_ext hord]
      rw [hrest_ext fuel]
      cases execute ext fuel t (some w4Regs)
      simp only [Execution.charge, Execution.mk.injEq, true_and]; omega
    · intro target hout
      exact (hrest_frame target hout).trans
        (ordinaryStep_frame_outside hdata_bkz hallow hord hout)

theorem not_outputTrap_of_ge_3600 {s : State} {j : Nat} (hj1 : 3600 ≤ j) (hj2 : j < 2 ^ 30)
    (hpc : s.pc = pcAt j) : ¬ OutputTrap s := by
  intro htrap
  have hpc_eq : ∀ i < 3600, pcAt j = pcAt i → j = i := by
    intro i hi h
    have hnat := congrArg BitVec.toNat h
    simp only [pcAt, BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  rcases htrap with ⟨i, _, h2, hi⟩ | ⟨i, _, h2, hi, _⟩
  · have := hpc_eq i (by omega) (hpc.symm.trans hi); omega
  · have := hpc_eq i (by omega) (hpc.symm.trans hi); omega

/-! ## Section 2: Transported Base Leaf Subroutines on Any `W4PatchedImage` -/

theorem w4_leaf_copy_placed {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    Digit32CellCopy.Placed ext LEAF_COPY := by
  intro j hj
  rw [hp.agree_w3 (LEAF_COPY + j) (by unfold LEAF_COPY W3_TOTAL_CODE_LEN; omega)
    (by unfold LEAF_COPY W4_PATCH_IDX IDX_EXIT; omega)]
  exact leaf_copy_placed cfg j hj

theorem w4_leaf_copy_return {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    (ext.code[LEAF_COPY + 12]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [hp.agree_w3 (LEAF_COPY + 12) (by unfold LEAF_COPY W3_TOTAL_CODE_LEN; decide)
    (by unfold LEAF_COPY W4_PATCH_IDX IDX_EXIT; decide)]
  exact leaf_copy_return cfg

theorem w4_leaf_mul_placed {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    ∀ j < 53, ext.code[LEAF_MUL + j]? = Digit32FullMultiply.image.code[j]? := by
  intro j hj
  rw [hp.agree_w3 (LEAF_MUL + j) (by unfold LEAF_MUL W3_TOTAL_CODE_LEN; omega)
    (by unfold LEAF_MUL W4_PATCH_IDX IDX_EXIT; omega)]
  exact leaf_mul_placed cfg j hj

theorem w4_leaf_mul_return {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    (ext.code[LEAF_MUL + 53]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [hp.agree_w3 (LEAF_MUL + 53) (by unfold LEAF_MUL W3_TOTAL_CODE_LEN; decide)
    (by unfold LEAF_MUL W4_PATCH_IDX IDX_EXIT; decide)]
  exact leaf_mul_return cfg

theorem w4_leaf_add_placed {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    Digit32SignedAdd.Placed ext LEAF_ADD := by
  intro j hj
  rw [hp.agree_w3 (LEAF_ADD + j) (by unfold LEAF_ADD W3_TOTAL_CODE_LEN; omega)
    (by unfold LEAF_ADD W4_PATCH_IDX IDX_EXIT; omega)]
  exact leaf_add_placed cfg j hj

theorem w4_leaf_add_return {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    (ext.code[LEAF_ADD + 121]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [hp.agree_w3 (LEAF_ADD + 121) (by unfold LEAF_ADD W3_TOTAL_CODE_LEN; decide)
    (by unfold LEAF_ADD W4_PATCH_IDX IDX_EXIT; decide)]
  exact leaf_add_return cfg

theorem w4_leaf_floor_placed {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    Digit32FloorEntry.Placed ext LEAF_FLOOR := by
  intro j hj
  rw [hp.agree_w3 (LEAF_FLOOR + j) (by unfold LEAF_FLOOR W3_TOTAL_CODE_LEN; omega)
    (by unfold LEAF_FLOOR W4_PATCH_IDX IDX_EXIT; omega)]
  exact leaf_floor_placed cfg j hj

theorem w4_leaf_floor_return {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    (ext.code[LEAF_FLOOR + 251]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [hp.agree_w3 (LEAF_FLOOR + 251) (by unfold LEAF_FLOOR W3_TOTAL_CODE_LEN; decide)
    (by unfold LEAF_FLOOR W4_PATCH_IDX IDX_EXIT; decide)]
  exact leaf_floor_return cfg

/-! ## Section 3: `W4Access` & `W4Realizes` -/

structure W4Access (w4 : W4Config) (image : Image) (regions : Option MemoryRegions) (heap : Nat) : Prop where
  aligned : heap % 8 = 0
  space   : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64
  word    : ∀ offset < w4TotalScratchBytes w4, offset % 8 = 0 →
    NormalizedQuotientSafety.ReadWrite image regions (BitVec.ofNat 64 (heap + offset))

theorem W4Access.toW3 {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) :
    W3Access w4.bkzCfg image regions heap where
  aligned := acc.aligned
  space := Nat.le_trans (Nat.add_le_add_left (w3TotalScratchBytes_le_w4Total w4) heap) acc.space
  word := fun off hoff hmod =>
    acc.word off (Nat.lt_of_lt_of_le hoff (w3TotalScratchBytes_le_w4Total w4)) hmod

theorem W4Access.w4Word {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) (w : W4Word) (hp : w.placed w4) :
    NormalizedQuotientSafety.ReadWrite image regions (w.address w4 heap) := by
  have hb := w.bounds w4 hp
  have hmod : w.offset w4 % 8 = 0 := by
    unfold W4Word.offset W4WordKind.base
    have h1 := w.kind.toRegion.base_mod8 w4
    omega
  exact acc.word (w.offset w4) (by omega) hmod

theorem W4Access.w4Cell_word {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) (c : W4Cell) (hp : c.placed w4)
    (i : Nat) (hi : i < c.kind.capacity w4 + 2) :
    NormalizedQuotientSafety.ReadWrite image regions (c.wordAddress w4 heap i) := by
  have hb := c.bounds w4 hp
  have hst := c.kind.stride_eq w4
  unfold W4Cell.finish at hb
  have hmod : (c.offset w4 + 8 * i) % 8 = 0 := by
    unfold W4Cell.offset W4CellKind.base W4CellKind.stride
    have h1 := c.kind.toRegion.base_mod8 w4
    have h2 := c.kind.toRegion.stride_mod8 w4
    have hmul : (c.index * c.kind.toRegion.stride w4) % 8 = 0 := by
      rw [Nat.mul_mod, h2, Nat.mul_zero, Nat.zero_mod]
    omega
  have h := acc.word (c.offset w4 + 8 * i) (by omega) hmod
  simpa only [W4Cell.wordAddress, Nat.add_assoc] using h

private theorem w4_cell_frame_preserves {s t : State} {ptr : Word} {cap : Nat}
    (hprior : Digit32Cell.Valid s ptr cap)
    (hlen : t.getMem (ptr - 16) = s.getMem (ptr - 16))
    (hsgn : t.getMem (ptr - 8) = s.getMem (ptr - 8))
    (hdig : ∀ j < cap, t.getMem (atOffset ptr j) = s.getMem (atOffset ptr j)) :
    Digit32Cell.Valid t ptr cap ∧ Digit32Cell.value t ptr = Digit32Cell.value s ptr := by
  have hlenEq : Digit32Cell.usedLength t ptr = Digit32Cell.usedLength s ptr := by
    unfold Digit32Cell.usedLength; rw [hlen]
  have hsgnEq : Digit32Cell.sign t ptr = Digit32Cell.sign s ptr := by
    unfold Digit32Cell.sign; rw [hsgn]
  have hreadW : ∀ (n : Nat) (q : Word),
      (∀ j < n, t.getMem (atOffset q j) = s.getMem (atOffset q j)) →
      MachineState.readWords t q n = MachineState.readWords s q n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro q hq
      have h0 : t.getMem q = s.getMem q := by
        have := hq 0 (Nat.zero_lt_succ n)
        simpa [atOffset] using this
      have hrest : ∀ j < n, t.getMem (atOffset (q + 8) j) = s.getMem (atOffset (q + 8) j) := by
        intro j hj
        have := hq (j + 1) (Nat.succ_lt_succ hj)
        have ha : atOffset (q + 8) j = atOffset q (j + 1) := by
          unfold atOffset
          rw [show 8 * (j + 1) = 8 + 8 * j by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl
        rwa [ha]
      simp only [MachineState.readWords, h0, ih (q + 8) hrest]
  have hwords : Digit32Cell.words t ptr = Digit32Cell.words s ptr := by
    unfold Digit32Cell.words
    rw [hlenEq]
    exact hreadW _ ptr (fun j hj => hdig j (Nat.lt_of_lt_of_le hj hprior.fits))
  have hval : Digit32Cell.Valid t ptr cap :=
    { positive := by rw [hlenEq]; exact hprior.positive
      fits := by rw [hlenEq]; exact hprior.fits
      signBit := by rw [hsgn]; exact hprior.signBit
      digits := by rw [hwords]; exact hprior.digits
      canonical := by rw [hwords]; exact hprior.canonical }
  have hveq : Digit32Cell.value t ptr = Digit32Cell.value s ptr := by
    unfold Digit32Cell.value Digit32Cell.signedValue
    rw [hsgnEq, hwords]
  exact ⟨hval, hveq⟩

structure W4Realizes (w4 : W4Config) (s : State) (heap : Nat)
    (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
    (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word) : Prop where
  w3 : W3Realizes w4.bkzCfg s heap live w3Live cells w3Cells words w3Words
  w4CellValid : ∀ c, c.placed w4 → w4Live c →
    Digit32Cell.Valid s (c.pointer w4 heap) (c.kind.capacity w4) ∧
    Digit32Cell.value s (c.pointer w4 heap) = w4Cells c
  w4WordVal : ∀ w, w.placed w4 → s.getMem (w.address w4 heap) = w4Words w

theorem W4Realizes.of_mem_eq {w4 : W4Config} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (r : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hm : t.mem = s.mem) :
    W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words where
  w3 := r.w3.of_mem_eq hm
  w4CellValid := fun c hp hl => by
    have h := r.w4CellValid c hp hl
    have hpres := w4_cell_frame_preserves h.1 (congrFun hm _) (congrFun hm _) (fun _ _ => congrFun hm _)
    exact ⟨hpres.1, hpres.2.trans h.2⟩
  w4WordVal := fun w hp => (congrFun hm _).trans (r.w4WordVal w hp)

theorem W4Realizes.of_w3_frame {w4 : W4Config} {s t : State} {heap : Nat}
    {live live' : BkzCell → Prop} {w3Live w3Live' : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells cells' : AnyCell → Int} {w3Cells w3Cells' : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words words' : BkzWord → Word} {w3Words w3Words' : W3Word → Word} {w4Words : W4Word → Word}
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (r0 : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (r1 : W3Realizes w4.bkzCfg t heap live' w3Live' cells' w3Cells' words' w3Words')
    (hframe : ∀ addr : Word, heap + w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES ≤ addr.toNat →
      t.getMem addr = s.getMem addr) :
    W4Realizes w4 t heap live' w3Live' w4Live cells' w3Cells' w4Cells words' w3Words' w4Words where
  w3 := r1
  w4CellValid := fun c hp hl => by
    have h0 := r0.w4CellValid c hp hl
    have hsame : ∀ i < c.kind.capacity w4 + 2,
        t.getMem (c.wordAddress w4 heap i) = s.getMem (c.wordAddress w4 heap i) := fun i hi =>
      hframe _ (w4Cell_word_outside_w3Scratch_gap w4 heap c hp space i hi)
    have hlen_eq : t.getMem (c.pointer w4 heap - 16) = s.getMem (c.pointer w4 heap - 16) := by
      have h := hsame 0 (by omega)
      have ha : c.wordAddress w4 heap 0 = c.pointer w4 heap - 16 := by
        unfold W4Cell.wordAddress W4Cell.pointer
        rw [Nat.mul_zero, Nat.add_zero]
        have hsub := BitVec.add_sub_cancel (BitVec.ofNat 64 (heap + c.offset w4)) (16#64)
        rw [← BitVec.ofNat_add] at hsub
        exact hsub.symm
      rwa [ha] at h
    have hsgn_eq : t.getMem (c.pointer w4 heap - 8) = s.getMem (c.pointer w4 heap - 8) := by
      have h := hsame 1 (by omega)
      have ha : c.wordAddress w4 heap 1 = c.pointer w4 heap - 8 := by
        unfold W4Cell.wordAddress W4Cell.pointer
        rw [Nat.mul_one, show heap + c.offset w4 + 16 = (heap + c.offset w4 + 8) + 8 by omega]
        have hsub := BitVec.add_sub_cancel (BitVec.ofNat 64 (heap + c.offset w4 + 8)) (8#64)
        rw [← BitVec.ofNat_add] at hsub
        exact hsub.symm
      rwa [ha] at h
    have hdig_eq : ∀ j < c.kind.capacity w4,
        t.getMem (atOffset (c.pointer w4 heap) j) = s.getMem (atOffset (c.pointer w4 heap) j) := by
      intro j hj
      have h := hsame (j + 2) (by omega)
      have ha : c.wordAddress w4 heap (j + 2) = atOffset (c.pointer w4 heap) j := by
        unfold W4Cell.wordAddress W4Cell.pointer atOffset
        rw [show heap + c.offset w4 + 8 * (j + 2) = (heap + c.offset w4 + 16) + 8 * j by omega, BitVec.ofNat_add]
      rwa [ha] at h
    have hpres := w4_cell_frame_preserves h0.1 hlen_eq hsgn_eq hdig_eq
    exact ⟨hpres.1, hpres.2.trans h0.2⟩
  w4WordVal := fun w hp =>
    (hframe _ (w4Word_outside_w3Scratch_gap w4 heap w hp space)).trans (r0.w4WordVal w hp)

end HermiteSVP.W4.Transport

#print axioms HermiteSVP.W4.Transport.W4PatchedImage.toPatchedImage
#print axioms HermiteSVP.W4.Transport.transport_w3_to_w4
#print axioms HermiteSVP.W4.Transport.W4Realizes.of_w3_frame
