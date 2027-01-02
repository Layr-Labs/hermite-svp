import Submission.W6.W6Program
import Submission.CellStartup64Input
import Submission.CellOuter64Output
import Submission.CellImage64Leaves
import Submission.CellAbi64Return
import Submission.CellAbi64

/-!
# Wave-6 Core Memory Access, Code Fetch, Canonical Stepping, and Hook Verification (`W6ExecBase`)

Proves:
1. `W6SpaceOk`: parametric ABI geometry (`w6Heap`, `w6ExtRegs`, `DimensionLayoutValid`, `tightRegions_sub`,
   `CellPorts64.Access` on both `tightRegions` and `w6ExtRegs`, `w6_rw`, `slot_rw`, `input_data`,
   `output_data`, `w6_loaded_stores`, `w6_initial_extra_zero`).
2. Code-fetch & leaf-placement lemmas for `w6Image cfg`: all 5 patched hook sites
   `{988, 2077, 2081, 2978, 2989}`, appended instructions (`w6AppendedInstrs cfg`), and
   `CellImage64` leaf routines (`copy`, `mul`, `add/sub`).
3. Canonical zero-blowup single-step lemmas (`w6_step_addi`, `w6_step_ld`, `w6_step_sd`,
   `w6_step_jal_x0`, `w6_step_jalr_x0`, `w6_step_bne_false`, `w6_step_bne_true`, `w6_loadW6Base_at`).
4. Complete hook verification:
   - `w6_interior_hooks_pass_through`: `InteriorHooksPassThrough (w6Image cfg) ...` (`10 ≤ 12` steps/cycles!)
   - All 7 non-passthrough hook specs (`w6_hook_988_ret`, `w6_hook_2077_ret`, `w6_hook_2081_ret`,
     `w6_hook_2081_swap`, `w6_hook_2978_ret`, `w6_hook_2989_entry`, `w6_hook_2989_ret`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.W6.ExecBase

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellControl64 ControlLoop64 StraightExecution
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Encode HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program

/-! ## Section 1: Image Length, Byte Size, and `W6SpaceOk` ABI Geometry -/

theorem w6StaticInstrs_length (cfg : W6Config) : (w6StaticInstrs cfg).length = 3003 := by
  unfold w6StaticInstrs blkSolveBlock
  simp only [List.length_append, List.length_singleton]
  have h1 : blkHooks.length = 79 := rfl
  have h2 : blkWrappers.length = 28 := rfl
  have h3 : blkLocalLLL.length = 190 := rfl
  have h4 : blkFloatMath.length = 159 := rfl
  have h5 : blkFp128Prep.length = 332 := rfl
  have h6 : blkFp128Enum.length = 297 := rfl
  have h7 : blkEuclid128.length = 1587 := rfl
  have h8 : blkSolveBlock_p0.length = 36 := rfl
  have h9 : blkSolveBlock_p1.length = 1 := rfl
  have h10 : blkSolveBlock_p2.length = 2 := rfl
  have h11 : blkSolveBlock_p3.length = 13 := rfl
  have h12 : blkSolveBlock_p4.length = 257 := rfl
  have h13 : blkW8Stubs.length = 18 := rfl
  omega

theorem ceStoreAll_length (beta : Nat) : (ceStoreAll beta).length = 12 * beta := by
  unfold ceStoreAll
  rw [List.length_flatMap]
  have hmap : (List.range' 1 beta).map (fun r => (ceStoreOne r).length) = List.replicate beta 12 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate]
      unfold ceStoreOne li64Fixed; rfl
  rw [hmap, List.sum_replicate, smul_eq_mul]; omega

theorem w6PrefixInstrs_length (cfg : W6Config) :
    (w6PrefixInstrs cfg).length = 3010 + 12 * cfg.beta := by
  unfold w6PrefixInstrs w6EntryPre
  simp only [List.length_append, w6StaticInstrs_length, ceStoreAll_length, List.length_cons, List.length_nil]

theorem w6Tail_length (cfg : W6Config) :
    (cfg.tail.getD ((w6EntryLoop cfg).map w6EncodeInstr)).length = (cfg.tail.map List.length).getD 29 := by
  cases h : cfg.tail with
  | none =>
    simp only [Option.getD_none, Option.map_none, List.length_map]
    unfold w6EntryLoop; dsimp only; split_ifs <;> rfl
  | some t => simp

theorem blkW6Entry_length (cfg : W6Config) : (blkW6Entry cfg).length = 36 + 12 * cfg.beta := by
  unfold blkW6Entry w6EntryPre w6EntryLoop
  simp only [List.length_append, ceStoreAll_length, List.length_cons, List.length_nil]
  omega

theorem w6AppendedInstrs_length (cfg : W6Config) :
    (w6AppendedInstrs cfg).length = 3039 + 12 * cfg.beta := by
  unfold w6AppendedInstrs
  rw [List.length_append, w6StaticInstrs_length, blkW6Entry_length]
  omega

theorem w6Image_code_length (cfg : W6Config) :
    (w6Image cfg).code.length = 6572 + 12 * cfg.beta + (cfg.tail.map List.length).getD 29 := by
  unfold w6Image
  simp only [List.length_append, w6BasePatched_length, List.length_map, w6PrefixInstrs_length, w6Tail_length]
  omega

theorem w6Image_byteSize (cfg : W6Config) :
    (w6Image cfg).byteSize = 4 * (6572 + 12 * cfg.beta + (cfg.tail.map List.length).getD 29) := by
  unfold Image.byteSize
  rw [w6Image_code_length, (w6Image_patched cfg).data_empty]
  simp only [List.length_nil, Nat.add_zero]

def w6Heap (cfg : W6Config) (p k a b : Nat) : Nat :=
  riscvDimensionOutputBase p k + outputBytes p k a b + cfg.heapOff

def w6TightRegs (cfg : W6Config) (p k a b : Nat) : MemoryRegions :=
  { input := (DIMENSION_INPUT_BASE, inputBytes p k)
    output := (riscvDimensionOutputBase p k, outputBytes p k a b)
    scratch := (w6Heap cfg p k a b, scratchBytes) }

def w6ExtRegs (cfg : W6Config) (p k S a b : Nat) : MemoryRegions :=
  if cfg.heapOff = 0 then
    dimensionRegions p k (w6Image cfg) S a b
  else
    { input := (DIMENSION_INPUT_BASE, inputBytes p k)
      output := (riscvDimensionOutputBase p k, outputBytes p k a b)
      scratch := (w6Heap cfg p k a b, w6TotalScratchBytes) }

theorem w6Heap_zero (cfg : W6Config) (h0 : cfg.heapOff = 0) (p k a b : Nat) :
    w6Heap cfg p k a b = riscvDimensionOutputBase p k + outputBytes p k a b := by
  unfold w6Heap; rw [h0, Nat.add_zero]

theorem w6ExtRegs_zero (cfg : W6Config) (h0 : cfg.heapOff = 0) (p k S a b : Nat) :
    w6ExtRegs cfg p k S a b = dimensionRegions p k (w6Image cfg) S a b := by
  unfold w6ExtRegs; rw [if_pos h0]

theorem w6Heap_aligned (cfg : W6Config) (hmod : cfg.heapOff % 8 = 0) (p k a b : Nat) :
    w6Heap cfg p k a b % 8 = 0 := by
  unfold w6Heap outputBytes
  have h1 : riscvDimensionOutputBase p k % 8 = 0 := CellAbi64.output_aligned p k
  rw [Nat.mul_assoc]; omega

theorem w6TightRegs_outside_above {cfg : W6Config} {p k a b : Nat} {target : Word}
    (habove : w6Heap cfg p k a b + scratchBytes ≤ target.toNat) :
    OutsideRegions (w6TightRegs cfg p k a b) target := by
  apply outsideRegions_of_above (bound := w6Heap cfg p k a b + scratchBytes)
  · dsimp only [w6TightRegs]; unfold w6Heap riscvDimensionOutputBase; omega
  · dsimp only [w6TightRegs]; unfold w6Heap; omega
  · dsimp only [w6TightRegs]; omega
  · exact habove

theorem w6Addr_outside_tightRegs {cfg : W6Config} {p k a b off : Nat}
    (hoff : off + 8 ≤ W6_EXTRA_BYTES)
    (_halign : off % 8 = 0)
    (hspace : w6Heap cfg p k a b + w6TotalScratchBytes ≤ 2 ^ 64) :
    OutsideRegions (w6TightRegs cfg p k a b) (w6Addr (w6Heap cfg p k a b) off) := by
  have hlt : w6Heap cfg p k a b + scratchBytes + off < 2 ^ 64 := by
    unfold w6TotalScratchBytes at hspace; omega
  apply w6TightRegs_outside_above
  unfold w6Addr W6_BASE_OFF
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

/-- For any shifted config `cfg2 = { cfg1 with heapOff := H }` (`H > 0`, `H % 8 = 0`),
`w6ExtRegs cfg2` is a sub-region of the host `dimensionRegions` whenever `H + w6TotalScratchBytes ≤ scratch.2`. -/
theorem w6ExtRegs_sub_host {cfg1 cfg2 : W6Config} {p k S a b : Nat}
    (himg : w6Image cfg2 = w6Image cfg1)
    (h0 : cfg1.heapOff = 0) (hne : cfg2.heapOff ≠ 0)
    (hfit : cfg2.heapOff + w6TotalScratchBytes ≤ (dimensionRegions p k (w6Image cfg1) S a b).scratch.2) :
    RegionsSub (w6ExtRegs cfg2 p k S a b) (w6ExtRegs cfg1 p k S a b) := by
  rw [w6ExtRegs_zero cfg1 h0]
  unfold w6ExtRegs; rw [if_neg hne]
  intro addr width h
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · left; left; exact h
  · left; right; exact h
  · right
    simp only [regionContains, decide_eq_true_eq] at h ⊢
    unfold w6Heap at h
    have hbase : (dimensionRegions p k (w6Image cfg1) S a b).scratch.1 =
        riscvDimensionOutputBase p k + outputBytes p k a b := rfl
    rw [hbase]
    omega

private theorem bv_mask7_eq (addr : Nat) (hlt : addr < 2 ^ 64) :
    (BitVec.ofNat 64 addr &&& ~~~7#64) = BitVec.ofNat 64 (8 * (addr / 8)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have ht7 : Nat.testBit 7 i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [ht7, Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]
    have : (8 * (addr / 8)) / 2 ^ i % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    exact (decide_eq_false (by omega)).symm
  · have ht7 : Nat.testBit 7 i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 8 ≤ 2 ^ i := calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; decide
    rw [ht7, Bool.not_false, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

private theorem toNat_mask7_ge_of_aligned_le {addr bound : Nat}
    (hbound8 : bound % 8 = 0) (hge : bound ≤ addr) (hlt : addr < 2 ^ 64) :
    bound ≤ (BitVec.ofNat 64 addr &&& ~~~7#64).toNat := by
  rw [bv_mask7_eq addr hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Every 8-byte-aligned address in `[heap1, heap2)` (ALL of host `heap1`, `w6Base1`, and `compArena`)
lies strictly `OutsideRegions (w6ExtRegs cfg2 p k S a b)`! -/
theorem w6ExtRegs_outside_between {cfg2 : W6Config} {p k S a b addr : Nat}
    (hne : cfg2.heapOff ≠ 0) (hmod : cfg2.heapOff % 8 = 0)
    (hlo : riscvDimensionOutputBase p k + outputBytes p k a b ≤ addr)
    (hhi : addr < w6Heap cfg2 p k a b)
    (hspace : w6Heap cfg2 p k a b + w6TotalScratchBytes ≤ 2 ^ 64) :
    OutsideRegions (w6ExtRegs cfg2 p k S a b) (BitVec.ofNat 64 addr) := by
  unfold w6ExtRegs; rw [if_neg hne]
  intro a' width hperm hpos _ _ heq
  simp only [Bool.or_eq_true, regionContains, decide_eq_true_eq] at hperm
  have haddr_lt : addr < 2 ^ 64 := by omega
  have hto := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr_lt] at hto
  rcases hperm with (⟨_, h1⟩ | ⟨_, h2⟩) | ⟨h3, h4⟩
  · have ha'_lt : a' < 2 ^ 64 := by unfold riscvDimensionOutputBase at hlo; omega
    rw [bv_mask7_eq a' ha'_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
    unfold riscvDimensionOutputBase at hlo; omega
  · have ha'_lt : a' < 2 ^ 64 := by omega
    rw [bv_mask7_eq a' ha'_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
    omega
  · have hge := toNat_mask7_ge_of_aligned_le (w6Heap_aligned cfg2 hmod p k a b) h3 (by omega)
    omega

private theorem outputLimbs_pos (p a b : Nat) : 1 ≤ outputLimbs p a b := by
  by_contra h0
  have hz : outputLimbs p a b = 0 := by omega
  have h := (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l
    (riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT)
  change _ ≤ WORD_BITS * outputLimbs p a b at h
  rw [hz, Nat.mul_zero] at h
  unfold SIGN_BIT_COUNT at h
  omega

private theorem outputLimbs_mono_p {p₁ p₂ a b : Nat} (hp : p₁ ≤ p₂) :
    outputLimbs p₁ a b ≤ outputLimbs p₂ a b := by
  unfold outputLimbs
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mpr
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits
    have hq : p₁ ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ p₂ ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l p₂))
    omega
  exact (by omega : _ ≤ riscvDimensionEntryBits p₂ + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT).trans
    ((gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _)

private theorem inputLimbs_mono_p {p₁ p₂ : Nat} (hp : p₁ ≤ p₂) :
    inputLimbs p₁ ≤ inputLimbs p₂ := by
  unfold inputLimbs
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mpr
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits
    have hq : p₁ ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ p₂ ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l p₂))
    omega
  exact (by omega : _ ≤ riscvDimensionEntryBits p₂ + SIGN_BIT_COUNT).trans
    ((gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _)

theorem w6FixedSpaceBits_mono (cfg : W6Config) {p k maxDim a b : Nat}
    (hkp : k ≤ p) (hp : p ≤ maxDim) :
    fixedSpaceBits p k (w6Image cfg) a b ≤ fixedSpaceBits maxDim maxDim (w6Image cfg) a b := by
  unfold fixedSpaceBits inputBytes outputBytes
  have hk : k ≤ maxDim := hkp.trans hp
  have hi : inputLimbs p ≤ inputLimbs maxDim := inputLimbs_mono_p hp
  have ho : outputLimbs p a b ≤ outputLimbs maxDim a b := outputLimbs_mono_p hp
  have h1 : k * k ≤ maxDim * maxDim := Nat.mul_le_mul hk hk
  have h2 : k * k * inputLimbs p ≤ maxDim * maxDim * inputLimbs maxDim := Nat.mul_le_mul h1 hi
  have h3 : k * outputLimbs p a b ≤ maxDim * outputLimbs maxDim a b := Nat.mul_le_mul hk ho
  rw [Nat.mul_assoc 8 k, Nat.mul_assoc 8 maxDim]
  omega

/-- Complete space-and-ABI hypothesis for a W6 target on `dim-maxDim`. -/
structure W6SpaceOk (maxDim : Nat) (cfg : W6Config) (S a b : Nat) : Prop where
  maxDim_le : maxDim ≤ 1024
  dim_le_cfg : maxDim ≤ cfg.maxDim
  cfg_valid : cfg.valid
  outLimbs_le : outputLimbs maxDim a b ≤ 9
  space_ge : fixedSpaceBits maxDim maxDim (w6Image cfg) a b + 8 * (w6TotalScratchBytes + cfg.heapOff) + 8 ≤ S
  space_lt : S < 2 ^ 60

theorem W6SpaceOk.heap_lt_2p40 {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    w6Heap cfg p k a b < 2 ^ 40 := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hin_le : inputLimbs p ≤ 5 := (CellAbi64.widths p hp1024).2.1
  have hout_le : outputLimbs p a b ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hkk : k * k * inputLimbs p ≤ 1024 * 1024 * 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul hk1024 hk1024) hin_le
  have hko : k * outputLimbs p a b ≤ 1024 * 9 := Nat.mul_le_mul hk1024 hout_le
  have hoff_le : cfg.heapOff ≤ 2 ^ 39 := hs.cfg_valid.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold w6Heap riscvDimensionOutputBase inputBytes outputBytes DIMENSION_INPUT_BASE
  rw [Nat.mul_assoc 8 k (outputLimbs p a b)]; omega

theorem W6SpaceOk.layout_facts {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    fixedSpaceBits p k (w6Image cfg) a b ≤ S ∧
    w6TotalScratchBytes ≤ (w6ExtRegs cfg p k S a b).scratch.2 ∧
    w6Heap cfg p k a b + (w6ExtRegs cfg p k S a b).scratch.2 ≤ 2 ^ 64 ∧
    w6Heap cfg p k a b + w6TotalScratchBytes ≤ 2 ^ 64 ∧
    w6Heap cfg p k a b + scratchBytes ≤ 2 ^ 64 := by
  have hfix := w6FixedSpaceBits_mono cfg (a := a) (b := b) hkp hp
  have hge := hs.space_ge
  have hlt := hs.space_lt
  have htot : w6TotalScratchBytes = 297132359760 + 621240 := by
    unfold w6TotalScratchBytes scratchBytes; rw [w6_extra_bytes_val]
  have hheap_lt : w6Heap cfg p k a b < 2 ^ 40 := hs.heap_lt_2p40 hkp hp
  have hscratch_ge : w6TotalScratchBytes ≤ (w6ExtRegs cfg p k S a b).scratch.2 := by
    unfold w6ExtRegs; split_ifs with h0
    · unfold dimensionRegions; dsimp only; omega
    · exact le_rfl
  have hreg_lt : (w6ExtRegs cfg p k S a b).scratch.2 ≤ S / 8 := by
    unfold w6ExtRegs; split_ifs with h0
    · unfold dimensionRegions; dsimp only; omega
    · dsimp only; omega
  refine ⟨by omega, hscratch_ge, by omega, by omega, ?_⟩
  unfold w6TotalScratchBytes at *; omega

theorem W6SpaceOk.dimensionLayoutValid {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    DimensionLayoutValid p k (w6Image cfg) S a b := by
  have hf := hs.layout_facts hkp hp
  have hdb : dataBase (w6Image cfg) = 2 ^ 64 := by
    unfold dataBase; rw [(w6Image_patched cfg).data_empty]; rfl
  have hβ : cfg.beta ≤ 180 := hs.cfg_valid.2.2.2.2.2.2.1
  have htlen : (cfg.tail.map List.length).getD 29 ≤ 65536 := hs.cfg_valid.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt := hs.space_lt
  have hheap_lt : w6Heap cfg p k a b < 2 ^ 40 := hs.heap_lt_2p40 hkp hp
  refine ⟨?_, hf.1, ?_⟩
  · rw [w6Image_byteSize]; unfold MAX_PROGRAM_BYTES; omega
  · rw [hdb]
    unfold dimensionRegions; dsimp only
    unfold w6Heap at hheap_lt; omega

theorem W6SpaceOk.tightRegions_sub {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    RegionsSub (w6TightRegs cfg p k a b) (w6ExtRegs cfg p k S a b) := by
  have hf := hs.layout_facts hkp hp
  have hsc : scratchBytes ≤ w6TotalScratchBytes := Nat.le_add_right _ _
  unfold w6ExtRegs; split_ifs with h0
  · exact regionsSub_of_scratch_le rfl rfl
      (by dsimp only [w6TightRegs, dimensionRegions]; rw [w6Heap_zero cfg h0])
      (by have h2 := hf.2.1; unfold w6ExtRegs at h2; rw [if_pos h0] at h2; dsimp only [w6TightRegs]; exact hsc.trans h2)
  · exact regionsSub_of_scratch_le rfl rfl rfl hsc

theorem W6SpaceOk.tight_ports {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    CellPorts64.Access CellImage64.image (some (w6TightRegs cfg p k a b)) (w6Heap cfg p k a b) := by
  have hf := hs.layout_facts hkp hp
  have hal := w6Heap_aligned cfg hs.cfg_valid.2.2.2.2.2.2.2.2.2.2.2.2.1 p k a b
  refine ⟨hal, fun offset hlt hmod => ?_⟩
  have hbound : w6Heap cfg p k a b + offset < 2 ^ 64 := by omega
  have hroom : w6Heap cfg p k a b + offset + 8 ≤ 2 ^ 64 := by
    have : scratchBytes % 8 = 0 := by decide
    omega
  have hcont : regionContains (w6TightRegs cfg p k a b).scratch (w6Heap cfg p k a b + offset) 8 = true := by
    apply decide_eq_true
    change w6Heap cfg p k a b ≤ w6Heap cfg p k a b + offset ∧
      w6Heap cfg p k a b + offset + 8 ≤ w6Heap cfg p k a b + scratchBytes
    have : scratchBytes % 8 = 0 := by decide
    omega
  have hval := CellAbi64.aligned_valid (w6Heap cfg p k a b + offset) hroom (by omega)
  refine ⟨?_, ?_, hval⟩
  all_goals
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound, MemoryRegions.permits,
      hcont, Bool.or_true, Bool.true_or]

theorem W6SpaceOk.ext_ports {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    CellPorts64.Access (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) (w6Heap cfg p k a b) := by
  have hf := hs.layout_facts hkp hp
  have hsc : scratchBytes ≤ w6TotalScratchBytes := Nat.le_add_right _ _
  have hal := w6Heap_aligned cfg hs.cfg_valid.2.2.2.2.2.2.2.2.2.2.2.2.1 p k a b
  refine ⟨hal, fun offset hlt hmod => ?_⟩
  have hbound : w6Heap cfg p k a b + offset < 2 ^ 64 := by omega
  have hroom : w6Heap cfg p k a b + offset + 8 ≤ 2 ^ 64 := by
    have : scratchBytes % 8 = 0 := by decide
    omega
  have hbase_eq : (w6ExtRegs cfg p k S a b).scratch.1 = w6Heap cfg p k a b := by
    unfold w6ExtRegs; split_ifs with h0
    · dsimp only [dimensionRegions]; rw [w6Heap_zero cfg h0]
    · rfl
  have hcont : regionContains (w6ExtRegs cfg p k S a b).scratch (w6Heap cfg p k a b + offset) 8 = true := by
    apply decide_eq_true
    rw [hbase_eq]
    have : scratchBytes % 8 = 0 := by decide
    omega
  have hval := CellAbi64.aligned_valid (w6Heap cfg p k a b + offset) hroom (by omega)
  refine ⟨?_, ?_, hval⟩
  all_goals
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound, MemoryRegions.permits,
      hcont, Bool.or_true, Bool.true_or]

theorem W6SpaceOk.w6_rw {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim)
    {off : Nat} (hoff : off + 8 ≤ W6_EXTRA_BYTES) (halign : off % 8 = 0) :
    NormalizedQuotientSafety.ReadWrite (w6Image cfg) (some (w6ExtRegs cfg p k S a b))
      (w6Addr (w6Heap cfg p k a b) off) := by
  have hf := hs.layout_facts hkp hp
  have hlt : w6Heap cfg p k a b + scratchBytes + off < 2 ^ 64 := by
    unfold w6TotalScratchBytes at hf; omega
  have hroom : w6Heap cfg p k a b + W6_BASE_OFF + off + 8 ≤ 2 ^ 64 := by
    unfold W6_BASE_OFF w6TotalScratchBytes at *; omega
  have hal : (w6Heap cfg p k a b + W6_BASE_OFF + off) % 8 = 0 := by
    have h1 := w6Heap_aligned cfg hs.cfg_valid.2.2.2.2.2.2.2.2.2.2.2.2.1 p k a b
    have h2 : W6_BASE_OFF % 8 = 0 := by decide
    omega
  have hbase_eq : (w6ExtRegs cfg p k S a b).scratch.1 = w6Heap cfg p k a b := by
    unfold w6ExtRegs; split_ifs with h0
    · dsimp only [dimensionRegions]; rw [w6Heap_zero cfg h0]
    · rfl
  have hcont : regionContains (w6ExtRegs cfg p k S a b).scratch
      (w6Addr (w6Heap cfg p k a b) off).toNat 8 = true := by
    unfold w6Addr W6_BASE_OFF regionContains
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hbase_eq, decide_eq_true_eq]
    unfold w6TotalScratchBytes at hf; omega
  have hval := CellAbi64.aligned_valid (w6Heap cfg p k a b + W6_BASE_OFF + off) hroom hal
  refine ⟨?_, ?_, hval⟩
  all_goals
    simp only [MemoryCopy.allows, MemoryRegions.permits]
    rw [hcont]; simp

theorem W6SpaceOk.slot_rw {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim)
    {slot : Nat} (hslot : slot < 64) :
    NormalizedQuotientSafety.ReadWrite (w6Image cfg) (some (w6ExtRegs cfg p k S a b))
      (slotAddress (w6Heap cfg p k a b) slot) :=
  (hs.ext_ports hkp hp).words (8 * slot) (by unfold scratchBytes; omega) (by omega)

theorem W6SpaceOk.input_data {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hoff0 : cfg.heapOff = 0) {p k : Nat} (basis : Basis k)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    CellStartup64.Data (some (w6TightRegs cfg p k a b))
      (riscvDimensionInitial p (w6Image cfg) basis S a b)
      (w6Heap cfg p k a b) DIMENSION_INPUT_BASE k (inputLimbs p) := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hf := hs.layout_facts hkp hp
  have hw := CellAbi64.widths p hp1024
  have hh0 := w6Heap_zero cfg hoff0 p k a b
  have hbase_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 + 8 * k * k * inputLimbs p := by
    unfold riscvDimensionOutputBase inputBytes; ring
  refine ⟨rfl, by rw [hh0]; rfl, rfl, rfl, hk1, hk1024, hf.2.2.2.2, hs.tight_ports hkp hp,
    hw.1, hw.2.1, by rw [hh0, ← hbase_eq]; exact Nat.le_add_right _ _, by rw [← hbase_eq]; rfl, ?_, ?_⟩
  · intro i hi j hj l hl
    have hoff := CellAbi64.input_offset k i j hi hj
    have hlim := Nat.mul_le_mul_right (inputLimbs p) (show k * j + i + 1 ≤ k * k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hlim
    let addr := DIMENSION_INPUT_BASE + 8 * (1 + (k * j + i) * inputLimbs p + l)
    have hin : DIMENSION_INPUT_BASE ≤ addr ∧ addr + 8 ≤ DIMENSION_INPUT_BASE + inputBytes p k := by
      unfold addr inputBytes; omega
    have hlt : addr < 2 ^ 64 := by
      have : DIMENSION_INPUT_BASE + inputBytes p k ≤ w6Heap cfg p k a b := by rw [hh0]; exact Nat.le_add_right _ _
      omega
    have hval := CellAbi64.aligned_valid addr (by
      have : DIMENSION_INPUT_BASE + inputBytes p k ≤ w6Heap cfg p k a b := by rw [hh0]; exact Nat.le_add_right _ _
      omega) (by simp [addr, DIMENSION_INPUT_BASE, Nat.add_mod])
    have hcont : regionContains (w6TightRegs cfg p k a b).input addr 8 = true := decide_eq_true hin
    change NormalizedQuotientSafety.Read CellImage64.image (some (w6TightRegs cfg p k a b)) (BitVec.ofNat 64 addr)
    refine ⟨?_, hval⟩
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, MemoryRegions.permits, hcont, Bool.true_or]
  · intro i hi j hj l hl
    have hoff := CellAbi64.input_offset k i j hi hj
    have hlim := Nat.mul_le_mul_right (inputLimbs p) (show k * j + i + 1 ≤ k * k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hlim
    let addr := DIMENSION_INPUT_BASE + 8 * (1 + (k * j + i) * inputLimbs p + l)
    have hin : addr + 8 ≤ DIMENSION_INPUT_BASE + inputBytes p k := by unfold addr inputBytes; omega
    have hle : DIMENSION_INPUT_BASE + inputBytes p k ≤ w6Heap cfg p k a b := by rw [hh0]; exact Nat.le_add_right _ _
    have hlt : addr < 2 ^ 64 := by omega
    change CellIo64.External (w6Heap cfg p k a b) (BitVec.ofNat 64 addr)
    apply Or.inl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega

theorem W6SpaceOk.output_data {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hoff0 : cfg.heapOff = 0) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (h29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 k)
    (hdest : s.getMem (slotAddress (w6Heap cfg p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
    (hdim : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 k) :
    CellIo64.Loops.OutputData CellImage64.image (some (w6TightRegs cfg p k a b)) s
      (w6Heap cfg p k a b) (riscvDimensionOutputBase p k) k (outputLimbs p a b) := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hf := hs.layout_facts hkp hp
  have hout_pos : 0 < outputLimbs p a b := outputLimbs_pos p a b
  have hout_le : outputLimbs p a b ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hh0 := w6Heap_zero cfg hoff0 p k a b
  have hgeom : w6Heap cfg p k a b = riscvDimensionOutputBase p k + 8 * (k * outputLimbs p a b) := by
    rw [hh0]; unfold outputBytes; ring
  have hbase_al : riscvDimensionOutputBase p k % 8 = 0 := CellAbi64.output_aligned p k
  refine ⟨hk1024, h29, h30, hdest, hdim, hf.2.2.2.2, hout_pos, hout_le, hgeom, hs.tight_ports hkp hp, ?_, ?_⟩
  · intro j hj
    let addr := riscvDimensionOutputBase p k + 8 * j
    have hlt : addr < 2 ^ 64 := by omega
    have hcont : regionContains (w6TightRegs cfg p k a b).output addr 8 = true := by
      apply decide_eq_true
      change riscvDimensionOutputBase p k ≤ addr ∧
        addr + 8 ≤ riscvDimensionOutputBase p k + outputBytes p k a b
      unfold outputBytes addr; rw [Nat.mul_assoc]; omega
    have hval := CellAbi64.aligned_valid addr (by omega) (by simp [addr, hbase_al, Nat.add_mod])
    change Digit32OutputWord.Write CellImage64.image (some (w6TightRegs cfg p k a b)) (BitVec.ofNat 64 addr)
    refine ⟨?_, hval⟩
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, MemoryRegions.permits,
      hcont, Bool.or_true, Bool.true_or]
  · intro j hj
    let addr := riscvDimensionOutputBase p k + 8 * j
    have hlt : addr < 2 ^ 64 := by omega
    apply Or.inl
    change (BitVec.ofNat 64 addr).toNat < w6Heap cfg p k a b
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

theorem w6_loaded_stores {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (basis : Basis k)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis) :
    Initializer64.StoresBasis
      (CellPlan64.project (CellStartup64.loadedValues
        (riscvDimensionInitial p (w6Image cfg) basis S a b) DIMENSION_INPUT_BASE k (inputLimbs p)))
      (LLLInputBasis.fromBasis basis) := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  refine CellIo64.inputRows_encoded_stores
    (riscvDimensionInitial p (w6Image cfg) basis S a b) DIMENSION_INPUT_BASE (inputLimbs p)
    CellStartup64.initialValues hk1024 _ ?_ (CellAbi64.widths p hp1024).1 ?_
  · intro i j l hl
    have hread := dimensionInitial_limb (by omega : p ≤ 1024) hkp (w6Image cfg) basis S a b j i l hl
    simpa only [CellIo64.inputWideAddress, LLLInputBasis.entry_fromBasis, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using hread
  · intro i j
    rw [LLLInputBasis.entry_fromBasis]
    have hwidth : riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p :=
      (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
    have hval := (hinput.2 j i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show riscvDimensionEntryBits p ≤ 64 * inputLimbs p - 1 by omega))
    have hab : |basis j i| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hval
    exact ⟨(abs_lt.mp hab).1.le, (abs_lt.mp hab).2⟩

private theorem riscvDimensionInitial_getMem_zero {p k S a b : Nat} (img : Image) (basis : Basis k)
    (hdata : img.data = []) (addr : Word) (hge : riscvDimensionOutputBase p k ≤ addr.toNat) :
    (riscvDimensionInitial p img basis S a b).getMem addr = 0#64 := by
  have hdb : Riscv.dataBase img = 2 ^ 64 := by unfold Riscv.dataBase; rw [hdata]; rfl
  have hlt : addr.toNat < Riscv.dataBase img := by rw [hdb]; exact addr.isLt
  unfold riscvDimensionInitial
  simp only [MachineState.getMem, MachineState.setReg]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

theorem w6_initial_extra_zero {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (basis : Basis k)
    (hkp : k ≤ p) (hp : p ≤ maxDim) {off : Nat} (hoff : off + 8 ≤ W6_EXTRA_BYTES) :
    (riscvDimensionInitial p (w6Image cfg) basis S a b).getMem (w6Addr (w6Heap cfg p k a b) off) = 0#64 := by
  have hf := hs.layout_facts hkp hp
  have hlt : w6Heap cfg p k a b + W6_BASE_OFF + off < 2 ^ 64 := by
    unfold W6_BASE_OFF w6TotalScratchBytes at *; omega
  have hnat : (w6Addr (w6Heap cfg p k a b) off).toNat = w6Heap cfg p k a b + W6_BASE_OFF + off := by
    unfold w6Addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact riscvDimensionInitial_getMem_zero (w6Image cfg) basis (w6Image_patched cfg).data_empty _
    (by rw [hnat]; unfold w6Heap; omega)

/-! ## Section 2: Code Fetch, Leaf Placement, and Zero-Blowup Canonical Stepping -/

private theorem w6_code_patch_helper (cfg : W6Config) (idx : Nat) (op : Instr)
    (hget : w6BasePatched[idx]? = some (w6EncodeInstr op))
    (hidx : idx < 3562) (henc : W6Encodable op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  unfold w6Image
  rw [List.append_assoc, List.getElem?_append_left (by rw [w6BasePatched_length]; omega), hget]
  exact decode_w6Encode op henc

theorem w6_code_patch_988 (cfg : W6Config) :
    ((w6Image cfg).code[988]?).bind decodeInstruction = some (.base (jalTo .x0 988 LBL_hook_988)) := by
  apply w6_code_patch_helper cfg 988 _ _ (by omega)
    (by unfold jalTo W6Encodable HermiteSVP.Bkz.Encode.Encodable; decide)
  unfold w6BasePatched
  have hlen : CellImage64.image.code.length = 3562 := CellImage64.code_length
  rw [List.getElem?_set_ne (by omega : 2989 ≠ 988), List.getElem?_set_ne (by omega : 2978 ≠ 988),
    List.getElem?_set_ne (by omega : 2081 ≠ 988), List.getElem?_set_ne (by omega : 2077 ≠ 988),
    List.getElem?_set_self (by omega)]

theorem w6_code_patch_2077 (cfg : W6Config) :
    ((w6Image cfg).code[2077]?).bind decodeInstruction = some (.base (jalTo .x0 2077 LBL_hook_2077)) := by
  apply w6_code_patch_helper cfg 2077 _ _ (by omega)
    (by unfold jalTo W6Encodable HermiteSVP.Bkz.Encode.Encodable; decide)
  unfold w6BasePatched
  have hlen : CellImage64.image.code.length = 3562 := CellImage64.code_length
  rw [List.getElem?_set_ne (by omega : 2989 ≠ 2077), List.getElem?_set_ne (by omega : 2978 ≠ 2077),
    List.getElem?_set_ne (by omega : 2081 ≠ 2077),
    List.getElem?_set_self (by rw [List.length_set]; omega)]

theorem w6_code_patch_2081 (cfg : W6Config) :
    ((w6Image cfg).code[2081]?).bind decodeInstruction = some (.base (jalTo .x0 2081 LBL_hook_2081)) := by
  apply w6_code_patch_helper cfg 2081 _ _ (by omega)
    (by unfold jalTo W6Encodable HermiteSVP.Bkz.Encode.Encodable; decide)
  unfold w6BasePatched
  have hlen : CellImage64.image.code.length = 3562 := CellImage64.code_length
  rw [List.getElem?_set_ne (by omega : 2989 ≠ 2081), List.getElem?_set_ne (by omega : 2978 ≠ 2081),
    List.getElem?_set_self (by rw [List.length_set, List.length_set]; omega)]

theorem w6_code_patch_2978 (cfg : W6Config) :
    ((w6Image cfg).code[2978]?).bind decodeInstruction = some (.base (jalTo .x0 2978 LBL_hook_2978)) := by
  apply w6_code_patch_helper cfg 2978 _ _ (by omega)
    (by unfold jalTo W6Encodable HermiteSVP.Bkz.Encode.Encodable; decide)
  unfold w6BasePatched
  have hlen : CellImage64.image.code.length = 3562 := CellImage64.code_length
  rw [List.getElem?_set_ne (by omega : 2989 ≠ 2978),
    List.getElem?_set_self (by rw [List.length_set, List.length_set, List.length_set]; omega)]

theorem w6_code_patch_2989 (cfg : W6Config) :
    ((w6Image cfg).code[2989]?).bind decodeInstruction = some (.base (jalTo .x0 2989 LBL_hook_2989)) := by
  apply w6_code_patch_helper cfg 2989 _ _ (by omega)
    (by unfold jalTo W6Encodable HermiteSVP.Bkz.Encode.Encodable; decide)
  unfold w6BasePatched
  have hlen : CellImage64.image.code.length = 3562 := CellImage64.code_length
  rw [List.getElem?_set_self (by rw [List.length_set, List.length_set, List.length_set, List.length_set]; omega)]

theorem w6_code_leaf_eq (cfg : W6Config) {i : Nat} (hlo : 3025 ≤ i) (hhi : i < 3562) :
    (w6Image cfg).code[i]? = CellImage64.image.code[i]? :=
  (w6Image_patched cfg).agree i hhi (by omega) (by omega) (by omega) (by omega) (by omega)

theorem w6_leaf_copy_placed (cfg : W6Config) : Digit32CellCopy.Placed (w6Image cfg) 3052 := by
  intro i hi; rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.digit32_copy_placed i hi

theorem w6_leaf_copy_return (cfg : W6Config) :
    ((w6Image cfg).code[3064]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.digit32_copy_return

theorem w6_leaf_mul_placed (cfg : W6Config) :
    ∀ i < 53, (w6Image cfg).code[3065 + i]? = Digit32FullMultiply.image.code[i]? := by
  intro i hi; rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.digit32_mul_placed i hi

theorem w6_leaf_mul_return (cfg : W6Config) :
    ((w6Image cfg).code[3118]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.digit32_mul_return

theorem w6_leaf_add_placed (cfg : W6Config) : Digit32SignedAdd.Placed (w6Image cfg) 3119 := by
  intro i hi; rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.digit32_add_placed i hi

theorem w6_leaf_add_return (cfg : W6Config) :
    ((w6Image cfg).code[3240]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.digit32_add_return

theorem w6_leaf_floor_placed (cfg : W6Config) : Digit32FloorEntry.Placed (w6Image cfg) 3241 := by
  intro i hi; rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.digit32_floor_placed i hi

theorem w6_leaf_floor_return (cfg : W6Config) :
    ((w6Image cfg).code[3492]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.digit32_floor_return

theorem w6_leaf_set_small_placed (cfg : W6Config) :
    ∀ i < 4, (w6Image cfg).code[3025 + i]? = CellSetSmall64.image.code[i]? := by
  intro i hi; rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.cell_set_small_placed i hi

theorem w6_leaf_set_small_return (cfg : W6Config) :
    ((w6Image cfg).code[3029]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [w6_code_leaf_eq cfg (by omega) (by omega)]; exact CellImage64.cell_set_small_return

theorem w6_code_prefix (cfg : W6Config) (k : Nat) (hk : k < (w6PrefixInstrs cfg).length) :
    ((w6Image cfg).code[3562 + k]?).bind decodeInstruction =
      some (.base ((w6PrefixInstrs cfg)[k])) := by
  unfold w6Image
  rw [List.getElem?_append_left (by simp only [List.length_append, w6BasePatched_length, List.length_map]; omega)]
  rw [List.getElem?_append_right (by rw [w6BasePatched_length]; omega)]
  rw [w6BasePatched_length, Nat.add_sub_cancel_left]
  rw [List.getElem?_map, List.getElem?_eq_getElem hk]
  simp only [Option.map_some]
  exact decode_w6Encode _ (w6PrefixInstrs_encodable cfg _ (List.getElem_mem hk))

theorem w6_code_appended (cfg : W6Config) (htail : cfg.tail = none) (k : Nat) (hk : k < (w6AppendedInstrs cfg).length) :
    ((w6Image cfg).code[3562 + k]?).bind decodeInstruction =
      some (.base ((w6AppendedInstrs cfg)[k])) := by
  have hcode : (w6Image cfg).code = w6BasePatched ++ (w6AppendedInstrs cfg).map w6EncodeInstr := by
    unfold w6Image w6PrefixInstrs w6AppendedInstrs blkW6Entry
    rw [htail]; simp [Option.getD, List.append_assoc, List.map_append]
  rw [hcode]
  rw [List.getElem?_append_right (by rw [w6BasePatched_length]; omega)]
  rw [w6BasePatched_length, Nat.add_sub_cancel_left]
  rw [List.getElem?_map, List.getElem?_eq_getElem hk]
  simp only [Option.map_some]
  exact decode_w6Encode _ (w6AppendedInstrs_encodable cfg _ (List.getElem_mem hk))

theorem w6_code_hook (cfg : W6Config) (k : Nat) (hk : k < blkHooks.length) :
    ((w6Image cfg).code[3562 + k]?).bind decodeInstruction = some (.base (blkHooks[k])) := by
  have hk' : k < (w6PrefixInstrs cfg).length := by
    have h79 : blkHooks.length = 79 := rfl
    rw [w6PrefixInstrs_length]; omega
  rw [w6_code_prefix cfg k hk']
  congr 2
  unfold w6PrefixInstrs w6StaticInstrs
  simp only [List.append_assoc]
  rw [List.getElem_append_left hk]

theorem w6_code_hook_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 3562 + k)
    (hk : k < blkHooks.length) (op : Instr) (hop : blkHooks[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hidx; subst hop; exact w6_code_hook cfg k hk

theorem pcAt_succ (idx : Nat) : pcAt idx + 4 = pcAt (idx + 1) := by
  unfold pcAt; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem pcAt_even (idx : Nat) : pcAt idx &&& ~~~1#64 = pcAt idx := by
  unfold pcAt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_zero]
    have h0 : (4096 + 4 * idx) % 2 = 0 := by omega
    simp [h0]
  | succ k =>
    have hk : (~~~1#64).getLsbD (k + 1) = true := by
      rw [BitVec.getLsbD_not]
      simp [hi]
    rw [hk, Bool.and_true]

@[simp] theorem getReg_x0 (s : State) : s.getReg .x0 = 0#64 := by cases s; rfl
@[simp] theorem setReg_x0 (s : State) (v : Word) : s.setReg .x0 v = s := by
  cases s; simp [MachineState.setReg]

private theorem setReg_ne_x0 (s : State) {r : Reg} (hr : r ≠ .x0) (v : Word) :
    s.setReg r v = { s with regs := fun r' => if r' == r then v else s.regs r' } := by
  cases r <;> first | exact absurd rfl hr | rfl

private theorem getReg_ne_x0 (s : State) {r : Reg} (hr : r ≠ .x0) :
    s.getReg r = s.regs r := by
  cases r <;> first | exact absurd rfl hr | rfl

@[simp] theorem pc_setPC (s : State) (pc : Word) : (s.setPC pc).pc = pc := by cases s; rfl
@[simp] theorem mem_setPC (s : State) (pc : Word) : (s.setPC pc).mem = s.mem := by cases s; rfl
@[simp] theorem mem_setReg_eq (s : State) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> (cases s; rfl)
@[simp] theorem getReg_setPC (s : State) (pc : Word) (r : Reg) : (s.setPC pc).getReg r = s.getReg r := by cases s; rfl
@[simp] theorem getMem_setPC (s : State) (pc a : Word) : (s.setPC pc).getMem a = s.getMem a := by cases s; rfl
@[simp] theorem getMem_setReg (s : State) (r : Reg) (v a : Word) : (s.setReg r v).getMem a = s.getMem a := by
  by_cases hr : r = .x0
  · subst hr; rw [setReg_x0]
  · rw [setReg_ne_x0 s hr]; rfl
@[simp] theorem getReg_setMem (s : State) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by cases s; rfl
@[simp] theorem setPC_overwrite (s : State) (p1 p2 : Word) : (s.setPC p1).setPC p2 = s.setPC p2 := by cases s; rfl
@[simp] theorem setPC_setReg_comm (s : State) (r : Reg) (v pc : Word) :
    (s.setPC pc).setReg r v = (s.setReg r v).setPC pc := by
  by_cases hr : r = .x0
  · subst hr; rw [setReg_x0, setReg_x0]
  · rw [setReg_ne_x0 _ hr, setReg_ne_x0 _ hr]; rfl
@[simp] theorem setPC_setMem_comm (s : State) (a v pc : Word) :
    (s.setPC pc).setMem a v = (s.setMem a v).setPC pc := by cases s; rfl
@[simp] theorem setReg_overwrite (s : State) (r : Reg) (v1 v2 : Word) :
    (s.setReg r v1).setReg r v2 = s.setReg r v2 := by
  by_cases hr : r = .x0
  · subst hr; simp only [setReg_x0]
  · rw [setReg_ne_x0 _ hr, setReg_ne_x0 _ hr, setReg_ne_x0 _ hr]
    cases s; simp only [MachineState.mk.injEq, and_true]
    funext r'; by_cases h : r' = r <;> simp [h]

theorem getReg_setReg_self (s : State) (r : Reg) (hr : r ≠ .x0) (v : Word) :
    (s.setReg r v).getReg r = v := by
  rw [getReg_ne_x0 _ hr, setReg_ne_x0 _ hr]; simp

theorem getReg_setReg_ne (s : State) (r1 r2 : Reg) (hne : r1 ≠ r2) (v : Word) :
    (s.setReg r1 v).getReg r2 = s.getReg r2 := by
  by_cases h1 : r1 = .x0
  · subst h1; rw [setReg_x0]
  · by_cases h2 : r2 = .x0
    · subst h2; rfl
    · rw [getReg_ne_x0 _ h2, getReg_ne_x0 _ h2, setReg_ne_x0 _ h1]
      simp [hne.symm]

theorem getMem_setMem_ne (s : State) (a1 a2 v : Word) (hne : a2 ≠ a1) :
    (s.setMem a1 v).getMem a2 = s.getMem a2 := by
  simp [MachineState.getMem, MachineState.setMem, hne]

/-- Core 1-step execution lemma (non-ECALL base instruction). -/
theorem w6_step_at {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (op : Instr) (hne : op ≠ .ECALL)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base op))
    (s : State) (hpc : s.pc = pcAt idx)
    (hallow : instructionMemoryAllowed regions whole s (.base op) = true)
    (hord : ordinaryStep s (.base op) = some (execInstrBr s op)) :
    Cps whole regions s (execInstrBr s op) 1 (instructionCycles (.base op)) := by
  have hfetch : fetch whole s = some (.base op) := by
    unfold fetch; rw [hpc]
    have hnat : (pcAt idx).toNat = 4096 + 4 * idx := by
      unfold pcAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcond : 0x1000 ≤ (pcAt idx).toNat ∧ (pcAt idx).toNat % 4 = 0 := by omega
    have hdiv : ((pcAt idx).toNat - 0x1000) / 4 = idx := by omega
    simp only [hcond, and_self, ↓reduceIte, hdiv]
    cases hget : whole.code[idx]? <;> simp [hget] at hcode ⊢
    exact hcode
  intro fuel
  rw [Nat.add_comm 1 fuel]
  cases op with
  | ECALL => exact absurd rfl hne
  | _ =>
    (conv_lhs => unfold execute)
    rw [hfetch]; dsimp only; rw [hallow, hord]

/-- Canonical `ADDI rd, rs, imm` step (zero nested `execInstrBr`!). -/
theorem w6_step_addi {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (imm : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs imm)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : s.getReg rs + signExtend12 imm = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.ADDI rd rs imm) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.ADDI rd rs imm) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

/-- Canonical `LD rd, rs, off` step. -/
theorem w6_step_ld {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (off : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs off)))
    (s : State) (hpc : s.pc = pcAt idx) {addr val : Word}
    (haddr : s.getReg rs + signExtend12 off = addr)
    (hrw : NormalizedQuotientSafety.ReadWrite whole regions addr)
    (hval : s.getMem addr = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h : Cps whole regions s (execInstrBr s (.LD rd rs off)) 1 1 := by
    apply w6_step_at (regions := regions) hb (.LD rd rs off) (by intro h; cases h) hcode s hpc
    · cases regions with
      | none => rfl
      | some reg => simpa only [instructionMemoryAllowed, memAccess, MemoryCopy.allows, haddr] using hrw.1
    · change (if accessValid (s.getReg rs + signExtend12 off) 8 then some _ else none) = _
      rw [haddr, hrw.2.2]; rfl
  have heq : execInstrBr s (.LD rd rs off) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, haddr, hval, hpc, pcAt_succ]
  rwa [heq] at h

/-- Canonical `SD rs, rt, off` step. -/
theorem w6_step_sd {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs rt : Reg) (off : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SD rs rt off)))
    (s : State) (hpc : s.pc = pcAt idx) {addr val : Word}
    (haddr : s.getReg rs + signExtend12 off = addr)
    (hrw : NormalizedQuotientSafety.ReadWrite whole regions addr)
    (hval : s.getReg rt = val) :
    Cps whole regions s ((s.setMem addr val).setPC (pcAt (idx + 1))) 1 1 := by
  have h : Cps whole regions s (execInstrBr s (.SD rs rt off)) 1 1 := by
    apply w6_step_at (regions := regions) hb (.SD rs rt off) (by intro h; cases h) hcode s hpc
    · cases regions with
      | none => rfl
      | some reg => simpa only [instructionMemoryAllowed, memAccess, MemoryCopy.allows, haddr] using hrw.2.1
    · change (if accessValid (s.getReg rs + signExtend12 off) 8 then some _ else none) = _
      rw [haddr, hrw.2.2]; rfl
  have heq : execInstrBr s (.SD rs rt off) = (s.setMem addr val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, haddr, hval, hpc, pcAt_succ]
  rwa [heq] at h

/-- Canonical `JAL x0, off` step. -/
theorem w6_step_jal_x0 {whole : Image} {regions : Option MemoryRegions} {idx target : Nat}
    (hb : idx < 2 ^ 40) (off : BitVec 21)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.JAL .x0 off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (htgt : pcAt idx + signExtend21 off = pcAt target) :
    Cps whole regions s (s.setPC (pcAt target)) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.JAL .x0 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.JAL .x0 off) = s.setPC (pcAt target) := by
    simp only [execInstrBr, setReg_x0, hpc, htgt]
  rwa [heq] at h

/-- Canonical `JALR x0, rs, 0` step. -/
theorem w6_step_jalr_x0 {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.JALR .x0 rs (BitVec.ofNat 12 0))))
    (s : State) (hpc : s.pc = pcAt idx) {target : Word}
    (hreg : s.getReg rs = target) (heven : target &&& ~~~1#64 = target) :
    Cps whole regions s (s.setPC target) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.JALR .x0 rs (BitVec.ofNat 12 0)) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.JALR .x0 rs (BitVec.ofNat 12 0)) = s.setPC target := by
    simp only [execInstrBr, setReg_x0, hreg]
    have h0 : target + signExtend12 (BitVec.ofNat 12 0) = target := by simp [signExtend12]
    rw [h0, heven]
  rwa [heq] at h

/-- Canonical `BNE rs1, rs2, off` step (NOT taken). -/
theorem w6_step_bne_eq {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (heq_reg : s.getReg rs1 = s.getReg rs2) :
    Cps whole regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BNE rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BNE rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, heq_reg, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hpc, pcAt_succ]
  rwa [heq] at h

/-- Canonical `BNE rs1, rs2, off` step (TAKEN). -/
theorem w6_step_bne_ne {whole : Image} {regions : Option MemoryRegions} {idx target : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (hne_reg : s.getReg rs1 ≠ s.getReg rs2)
    (htgt : pcAt idx + signExtend13 off = pcAt target) :
    Cps whole regions s (s.setPC (pcAt target)) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BNE rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BNE rs1 rs2 off) = s.setPC (pcAt target) := by
    simp only [execInstrBr, bne_iff_ne.mpr hne_reg, ↓reduceIte, hpc, htgt]
  rwa [heq] at h

theorem loadW6Base_val :
    (((((BitVec.ofNat 20 17710).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 1920))
      <<< (BitVec.ofNat 6 12).toNat) + signExtend12 (BitVec.ofNat 12 80)) =
      BitVec.ofNat 64 W6_BASE_OFF := by decide

/-- Exact 5-step execution of `load_w6_base rd x29` (zero nested `execInstrBr`!). -/
theorem w6_loadW6Base_at {whole : Image} {regions : Option MemoryRegions} {idx heap : Nat}
    {rd : Reg} (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hb : idx + 5 < 2 ^ 40)
    (h0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.LUI rd (BitVec.ofNat 20 17710))))
    (h1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI rd rd (BitVec.ofNat 12 1920))))
    (h2 : (whole.code[idx + 2]?).bind decodeInstruction = some (.base (.SLLI rd rd (BitVec.ofNat 6 12))))
    (h3 : (whole.code[idx + 3]?).bind decodeInstruction = some (.base (.ADDI rd rd (BitVec.ofNat 12 80))))
    (h4 : (whole.code[idx + 4]?).bind decodeInstruction = some (.base (.ADD rd .x29 rd)))
    (s : State) (hpc : s.pc = pcAt idx) (hx29 : s.getReg .x29 = BitVec.ofNat 64 heap) :
    Cps whole regions s ((s.setReg rd (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt (idx + 5))) 5 5 := by
  let v0 : Word := ((BitVec.ofNat 20 17710).zeroExtend 32 <<< 12).signExtend 64
  let v1 : Word := v0 + signExtend12 (BitVec.ofNat 12 1920)
  let v2 : Word := v1 <<< (BitVec.ofNat 6 12).toNat
  let v3 : Word := v2 + signExtend12 (BitVec.ofNat 12 80)
  have c0 : Cps whole regions s ((s.setReg rd v0).setPC (pcAt (idx + 1))) 1 1 := by
    have h := w6_step_at (regions := regions) (by omega) (.LUI rd (BitVec.ofNat 20 17710)) (by intro h; cases h) h0 s hpc
      (by cases regions <;> rfl) rfl
    have heq : execInstrBr s (.LUI rd (BitVec.ofNat 20 17710)) = (s.setReg rd v0).setPC (pcAt (idx + 1)) := by
      simp only [execInstrBr, hpc, pcAt_succ, v0]
    rwa [heq] at h
  have c1 : Cps whole regions ((s.setReg rd v0).setPC (pcAt (idx + 1)))
      ((s.setReg rd v1).setPC (pcAt (idx + 2))) 1 1 := by
    have h := w6_step_addi (regions := regions) (by omega) rd rd _ h1 ((s.setReg rd v0).setPC (pcAt (idx + 1))) rfl (val := v1)
      (by rw [getReg_setPC, getReg_setReg_self _ _ hrd0])
    simpa only [setPC_setReg_comm, setPC_overwrite, setReg_overwrite] using h
  have c2 : Cps whole regions ((s.setReg rd v1).setPC (pcAt (idx + 2)))
      ((s.setReg rd v2).setPC (pcAt (idx + 3))) 1 1 := by
    have h := w6_step_at (regions := regions) (by omega) (.SLLI rd rd (BitVec.ofNat 6 12)) (by intro h; cases h) h2
      ((s.setReg rd v1).setPC (pcAt (idx + 2))) rfl (by cases regions <;> rfl) rfl
    have heq : execInstrBr ((s.setReg rd v1).setPC (pcAt (idx + 2))) (.SLLI rd rd (BitVec.ofNat 6 12)) =
        (s.setReg rd v2).setPC (pcAt (idx + 3)) := by
      simp only [execInstrBr, pc_setPC, getReg_setPC, getReg_setReg_self _ _ hrd0, pcAt_succ,
        setPC_setReg_comm, setPC_overwrite, setReg_overwrite, v2]
    rwa [heq] at h
  have c3 : Cps whole regions ((s.setReg rd v2).setPC (pcAt (idx + 3)))
      ((s.setReg rd v3).setPC (pcAt (idx + 4))) 1 1 := by
    have h := w6_step_addi (regions := regions) (by omega) rd rd _ h3 ((s.setReg rd v2).setPC (pcAt (idx + 3))) rfl (val := v3)
      (by rw [getReg_setPC, getReg_setReg_self _ _ hrd0])
    simpa only [setPC_setReg_comm, setPC_overwrite, setReg_overwrite] using h
  have c4 : Cps whole regions ((s.setReg rd v3).setPC (pcAt (idx + 4)))
      ((s.setReg rd (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt (idx + 5))) 1 1 := by
    have h := w6_step_at (regions := regions) (by omega) (.ADD rd .x29 rd) (by intro h; cases h) h4
      ((s.setReg rd v3).setPC (pcAt (idx + 4))) rfl (by cases regions <;> rfl) rfl
    have hsum : BitVec.ofNat 64 heap + v3 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [show v3 = BitVec.ofNat 64 W6_BASE_OFF from loadW6Base_val, ← BitVec.ofNat_add]
    have heq : execInstrBr ((s.setReg rd v3).setPC (pcAt (idx + 4))) (.ADD rd .x29 rd) =
        (s.setReg rd (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt (idx + 5)) := by
      simp only [execInstrBr, pc_setPC, getReg_setPC, getReg_setReg_ne _ _ _ hrd29, getReg_setReg_self _ _ hrd0,
        hx29, hsum, pcAt_succ, setPC_setReg_comm, setPC_overwrite, setReg_overwrite]
    rwa [heq] at h
  exact (((c0.trans c1).trans c2).trans c3).trans c4

/-! ## Section 3: Complete Hook Verification (Passthrough + 7 Non-Passthrough Specs) -/

theorem signExtend12_ofNat_small {v : Nat} (hv : v < 2048) :
    signExtend12 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  unfold signExtend12
  have h12 : v < 2 ^ 12 := by omega
  have h64 : v < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 12 v).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h12]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h12, Nat.mod_eq_of_lt h64]

theorem cps_chain {whole : Image} {regions : Option MemoryRegions} {s t1 t2 u : State} {n1 c1 n2 c2 : Nat}
    (h1 : Cps whole regions s t1 n1 c1) (h2 : Cps whole regions t2 u n2 c2) (hmid : t1 = t2) :
    Cps whole regions s u (n1 + n2) (c1 + c2) := by
  subst hmid; exact h1.trans h2

theorem cps_finish {whole : Image} {regions : Option MemoryRegions} {s t t' : State} {n c n' c' : Nat}
    (h : Cps whole regions s t n c) (ht : t = t') (hn : n = n') (hc : c = c') :
    Cps whole regions s t' n' c' := by
  subst ht; subst hn; subst hc; exact h

theorem w6_ctrl_addr_eq (heap idx : Nat) (hidx : idx < 64) :
    BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 (idx * 8)) =
      w6CtrlAddr heap idx := by
  rw [signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]
  unfold w6CtrlAddr w6Addr W6_CTRL_OFF; simp only [Nat.zero_add]

theorem w6_slot_addr_eq (heap slot : Nat) (hslot : slot < 64) :
    BitVec.ofNat 64 heap + signExtend12 (BitVec.ofNat 12 (slot * 8)) = slotAddress heap slot := by
  rw [signExtend12_ofNat_small (by omega), ← BitVec.ofNat_add]
  unfold slotAddress; congr 1; omega

theorem w6_ctrl_ne {heap i j : Nat} (hi : i < 64) (hj : j < 64) (hne : i ≠ j)
    (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    w6CtrlAddr heap i ≠ w6CtrlAddr heap j := by
  intro heq
  have hex := w6_extra_bytes_val
  have htot : w6TotalScratchBytes = W6_BASE_OFF + W6_EXTRA_BYTES := rfl
  have hlt1 : heap + W6_BASE_OFF + i * 8 < 2 ^ 64 := by omega
  have hlt2 : heap + W6_BASE_OFF + j * 8 < 2 ^ 64 := by omega
  have hnat := congrArg BitVec.toNat heq
  simp only [w6CtrlAddr, w6Addr, W6_CTRL_OFF, BitVec.toNat_ofNat, Nat.zero_add] at hnat
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnat; omega

private theorem w6_hook_prefix {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (idx hidx : Nat) (hbd : hidx + 10 < 3641) (hj_tgt : pcAt idx + signExtend21 (BitVec.ofInt 21 (((hidx : Int) - (idx : Int)) * 4)) = pcAt hidx)
    (hj : ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base (jalTo .x0 idx hidx)))
    (hc0 : ((w6Image cfg).code[hidx]?).bind decodeInstruction = some (.base (.LUI .x21 (BitVec.ofNat 20 17710))))
    (hc1 : ((w6Image cfg).code[hidx + 1]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (BitVec.ofNat 12 1920))))
    (hc2 : ((w6Image cfg).code[hidx + 2]?).bind decodeInstruction = some (.base (.SLLI .x21 .x21 (BitVec.ofNat 6 12))))
    (hc3 : ((w6Image cfg).code[hidx + 3]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (BitVec.ofNat 12 80))))
    (hc4 : ((w6Image cfg).code[hidx + 4]?).bind decodeInstruction = some (.base (.ADD .x21 .x29 .x21)))
    (hc5 : ((w6Image cfg).code[hidx + 5]?).bind decodeInstruction = some (.base (.LD .x21 .x21 (BitVec.ofNat 12 0))))
    (s : State) (hpc : s.pc = pcAt idx) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    {modeVal : Word} (hmode : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) = modeVal)
    (hidx_lt : idx < 2 ^ 40) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      ((s.setReg .x21 modeVal).setPC (pcAt (hidx + 6))) 7 7 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hrw_mode := hs.w6_rw hkp hp (off := CTRL_MODE * 8) (by decide) (by decide)
  have haddr0 : BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 0) =
      w6CtrlAddr heap CTRL_MODE :=
    w6_ctrl_addr_eq heap CTRL_MODE (by decide)
  have c_jal := w6_step_jal_x0 (regions := regs) (target := hidx) hidx_lt _ hj s hpc hj_tgt
  have c_base := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := hidx) (heap := heap)
    (rd := .x21) (by decide) (by decide) (by omega) hc0 hc1 hc2 hc3 hc4 (s.setPC (pcAt hidx)) rfl hx29
  have c_ld := w6_step_ld (regions := regs) (by omega) .x21 .x21 _ hc5
    ((s.setReg .x21 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt (hidx + 5)))
    rfl (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact haddr0) hrw_mode hmode
  exact cps_finish
    (cps_chain (c_jal.trans c_base) c_ld (by rw [setPC_setReg_comm, setPC_overwrite]))
    (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]) rfl rfl

/-- All 4 interior hooks `{988, 2077, 2081, 2978}` pass through identically in `10 ≤ 12` steps when `CTRL_MODE = 0`! -/
theorem w6_interior_hooks_pass_through {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    InteriorHooksPassThrough (w6Image cfg) (w6ExtRegs cfg p k S a b) (w6Heap cfg p k a b) := by
  intro idx s next instr hih hpc hx29 hmode hfetch hord
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  unfold isInteriorHook at hih
  simp only [Bool.or_eq_true, beq_iff_eq] at hih
  rcases hih with ((rfl | rfl) | rfl) | rfl
  · -- idx = 988 (`ADDI x21, x0, 1` -> `pcAt 989`)
    have hf988 : fetch CellImage64.image s = some (.base (.ADDI .x21 .x0 1)) := by
      unfold fetch; rw [hpc]
      have h1 : 0x1000 ≤ (pcAt 988).toNat ∧ (pcAt 988).toNat % 4 = 0 := by decide
      have h2 : ((pcAt 988).toNat - 0x1000) / 4 = 988 := by decide
      simp only [h1, and_self, ↓reduceIte, h2]; rfl
    rw [hf988] at hfetch; injection hfetch with hi; subst hi
    have hnext : next = execInstrBr s (.ADDI .x21 .x0 1) := by
      change some (execInstrBr s (.ADDI .x21 .x0 1)) = some next at hord
      exact (Option.some.inj hord).symm
    subst hnext
    have c1 := w6_hook_prefix hs hkp hp 988 LBL_hook_988 (by decide) (by decide) (w6_code_patch_988 cfg)
      (w6_code_hook_at cfg LBL_hook_988 0 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_988 + 1) 1 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_988 + 2) 2 rfl (by decide) _ rfl)
      (w6_code_hook_at cfg (LBL_hook_988 + 3) 3 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_988 + 4) 4 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_988 + 5) 5 rfl (by decide) _ rfl)
      s hpc hx29 hmode (by decide)
    have c2 := w6_step_bne_eq (regions := regs) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_988 + 6) 6 rfl (by decide) _ rfl)
      ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_988 + 6))) rfl
      (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; rfl)
    have c3 := w6_step_addi (regions := regs) (by decide) .x21 .x0 (BitVec.ofNat 12 1)
      (w6_code_hook_at cfg (LBL_hook_988 + 7) 7 rfl (by decide) _ rfl) ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_988 + 7))) rfl
      (val := 0#64 + signExtend12 (BitVec.ofNat 12 1)) rfl
    have c4 := w6_step_jal_x0 (regions := regs) (target := 989) (by decide) (BitVec.ofNat 21 2086828)
      (w6_code_hook_at cfg (LBL_hook_988 + 8) 8 rfl (by decide) _ rfl)
      ((s.setReg .x21 (0#64 + signExtend12 (BitVec.ofNat 12 1))).setPC (pcAt (LBL_hook_988 + 8))) rfl (by decide)
    have hfin : (s.setReg .x21 (0#64 + signExtend12 (BitVec.ofNat 12 1))).setPC (pcAt 989) =
        execInstrBr s (.ADDI .x21 .x0 1) := by
      simp only [execInstrBr, hpc, pcAt_succ]; rfl
    have c123 := cps_chain (c1.trans c2) c3 (by rw [setPC_overwrite])
    have htot : Cps (w6Image cfg) regs s (execInstrBr s (.ADDI .x21 .x0 1)) 10 10 :=
      cps_finish (cps_chain c123 c4 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]))
        (by rw [setPC_overwrite]; exact hfin) rfl rfl
    exact ⟨10, 10, htot, by omega, by omega⟩
  · -- idx = 2077 (`LD x21, 24(x29)` -> `pcAt 2078`)
    have hf2077 : fetch CellImage64.image s = some (.base (.LD .x21 .x29 24)) := by
      unfold fetch; rw [hpc]
      have h1 : 0x1000 ≤ (pcAt 2077).toNat ∧ (pcAt 2077).toNat % 4 = 0 := by decide
      have h2 : ((pcAt 2077).toNat - 0x1000) / 4 = 2077 := by decide
      simp only [h1, and_self, ↓reduceIte, h2]; rfl
    rw [hf2077] at hfetch; injection hfetch with hi; subst hi
    have hnext : next = execInstrBr s (.LD .x21 .x29 24) := by
      change (if memoryArgumentsValid s (.LD .x21 .x29 24) then some (execInstrBr s (.LD .x21 .x29 24)) else none) = some next at hord
      split at hord
      · exact (Option.some.inj hord).symm
      · cases hord
    subst hnext
    have c1 := w6_hook_prefix hs hkp hp 2077 LBL_hook_2077 (by decide) (by decide) (w6_code_patch_2077 cfg)
      (w6_code_hook_at cfg LBL_hook_2077 16 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2077 + 1) 17 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2077 + 2) 18 rfl (by decide) _ rfl)
      (w6_code_hook_at cfg (LBL_hook_2077 + 3) 19 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2077 + 4) 20 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2077 + 5) 21 rfl (by decide) _ rfl)
      s hpc hx29 hmode (by decide)
    have c2 := w6_step_bne_eq (regions := regs) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2077 + 6) 22 rfl (by decide) _ rfl)
      ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_2077 + 6))) rfl
      (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; rfl)
    have ha3 : BitVec.ofNat 64 heap + signExtend12 24 = slotAddress heap 3 := w6_slot_addr_eq heap 3 (by decide)
    have c3 := w6_step_ld (regions := regs) (by decide) .x21 .x29 (BitVec.ofNat 12 24)
      (w6_code_hook_at cfg (LBL_hook_2077 + 7) 23 rfl (by decide) _ rfl) ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_2077 + 7))) rfl
      (addr := slotAddress heap 3) (val := s.getMem (slotAddress heap 3))
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx29]; exact ha3)
      (hs.slot_rw hkp hp (by decide)) (by rw [getMem_setPC, getMem_setReg])
    have c4 := w6_step_jal_x0 (regions := regs) (target := 2078) (by decide) (BitVec.ofNat 21 2091120)
      (w6_code_hook_at cfg (LBL_hook_2077 + 8) 24 rfl (by decide) _ rfl)
      ((s.setReg .x21 (s.getMem (slotAddress heap 3))).setPC (pcAt (LBL_hook_2077 + 8))) rfl (by decide)
    have hfin : (s.setReg .x21 (s.getMem (slotAddress heap 3))).setPC (pcAt 2078) =
        execInstrBr s (.LD .x21 .x29 24) := by
      simp only [execInstrBr, hx29, hpc, pcAt_succ]; rw [ha3]
    have c123 := cps_chain (c1.trans c2) c3 (by rw [setPC_overwrite])
    have htot : Cps (w6Image cfg) regs s (execInstrBr s (.LD .x21 .x29 24)) 10 10 :=
      cps_finish (cps_chain c123 c4 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]))
        (by rw [setPC_overwrite]; exact hfin) rfl rfl
    exact ⟨10, 10, htot, by omega, by omega⟩
  · -- idx = 2081 (`LD x21, 88(x29)` -> `pcAt 2082`)
    have hf2081 : fetch CellImage64.image s = some (.base (.LD .x21 .x29 88)) := by
      unfold fetch; rw [hpc]
      have h1 : 0x1000 ≤ (pcAt 2081).toNat ∧ (pcAt 2081).toNat % 4 = 0 := by decide
      have h2 : ((pcAt 2081).toNat - 0x1000) / 4 = 2081 := by decide
      simp only [h1, and_self, ↓reduceIte, h2]; rfl
    rw [hf2081] at hfetch; injection hfetch with hi; subst hi
    have hnext : next = execInstrBr s (.LD .x21 .x29 88) := by
      change (if memoryArgumentsValid s (.LD .x21 .x29 88) then some (execInstrBr s (.LD .x21 .x29 88)) else none) = some next at hord
      split at hord
      · exact (Option.some.inj hord).symm
      · cases hord
    subst hnext
    have c1 := w6_hook_prefix hs hkp hp 2081 LBL_hook_2081 (by decide) (by decide) (w6_code_patch_2081 cfg)
      (w6_code_hook_at cfg LBL_hook_2081 33 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 1) 34 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 2) 35 rfl (by decide) _ rfl)
      (w6_code_hook_at cfg (LBL_hook_2081 + 3) 36 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 4) 37 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 5) 38 rfl (by decide) _ rfl)
      s hpc hx29 hmode (by decide)
    have c2 := w6_step_bne_eq (regions := regs) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2081 + 6) 39 rfl (by decide) _ rfl)
      ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_2081 + 6))) rfl
      (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; rfl)
    have ha11 : BitVec.ofNat 64 heap + signExtend12 88 = slotAddress heap 11 := w6_slot_addr_eq heap 11 (by decide)
    have c3 := w6_step_ld (regions := regs) (by decide) .x21 .x29 (BitVec.ofNat 12 88)
      (w6_code_hook_at cfg (LBL_hook_2081 + 7) 40 rfl (by decide) _ rfl) ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_2081 + 7))) rfl
      (addr := slotAddress heap 11) (val := s.getMem (slotAddress heap 11))
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx29]; exact ha11)
      (hs.slot_rw hkp hp (by decide)) (by rw [getMem_setPC, getMem_setReg])
    have c4 := w6_step_jal_x0 (regions := regs) (target := 2082) (by decide) (BitVec.ofNat 21 2091068)
      (w6_code_hook_at cfg (LBL_hook_2081 + 8) 41 rfl (by decide) _ rfl)
      ((s.setReg .x21 (s.getMem (slotAddress heap 11))).setPC (pcAt (LBL_hook_2081 + 8))) rfl (by decide)
    have hfin : (s.setReg .x21 (s.getMem (slotAddress heap 11))).setPC (pcAt 2082) =
        execInstrBr s (.LD .x21 .x29 88) := by
      simp only [execInstrBr, hx29, hpc, pcAt_succ]; rw [ha11]
    have c123 := cps_chain (c1.trans c2) c3 (by rw [setPC_overwrite])
    have htot : Cps (w6Image cfg) regs s (execInstrBr s (.LD .x21 .x29 88)) 10 10 :=
      cps_finish (cps_chain c123 c4 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]))
        (by rw [setPC_overwrite]; exact hfin) rfl rfl
    exact ⟨10, 10, htot, by omega, by omega⟩
  · -- idx = 2978 (`LD x21, 24(x29)` -> `pcAt 2979`)
    have hf2978 : fetch CellImage64.image s = some (.base (.LD .x21 .x29 24)) := by
      unfold fetch; rw [hpc]
      have h1 : 0x1000 ≤ (pcAt 2978).toNat ∧ (pcAt 2978).toNat % 4 = 0 := by decide
      have h2 : ((pcAt 2978).toNat - 0x1000) / 4 = 2978 := by decide
      simp only [h1, and_self, ↓reduceIte, h2]; rfl
    rw [hf2978] at hfetch; injection hfetch with hi; subst hi
    have hnext : next = execInstrBr s (.LD .x21 .x29 24) := by
      change (if memoryArgumentsValid s (.LD .x21 .x29 24) then some (execInstrBr s (.LD .x21 .x29 24)) else none) = some next at hord
      split at hord
      · exact (Option.some.inj hord).symm
      · cases hord
    subst hnext
    have c1 := w6_hook_prefix hs hkp hp 2978 LBL_hook_2978 (by decide) (by decide) (w6_code_patch_2978 cfg)
      (w6_code_hook_at cfg LBL_hook_2978 53 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2978 + 1) 54 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2978 + 2) 55 rfl (by decide) _ rfl)
      (w6_code_hook_at cfg (LBL_hook_2978 + 3) 56 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2978 + 4) 57 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2978 + 5) 58 rfl (by decide) _ rfl)
      s hpc hx29 hmode (by decide)
    have c2 := w6_step_bne_eq (regions := regs) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2978 + 6) 59 rfl (by decide) _ rfl)
      ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_2978 + 6))) rfl
      (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; rfl)
    have ha3 : BitVec.ofNat 64 heap + signExtend12 24 = slotAddress heap 3 := w6_slot_addr_eq heap 3 (by decide)
    have c3 := w6_step_ld (regions := regs) (by decide) .x21 .x29 (BitVec.ofNat 12 24)
      (w6_code_hook_at cfg (LBL_hook_2978 + 7) 60 rfl (by decide) _ rfl) ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_2978 + 7))) rfl
      (addr := slotAddress heap 3) (val := s.getMem (slotAddress heap 3))
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx29]; exact ha3)
      (hs.slot_rw hkp hp (by decide)) (by rw [getMem_setPC, getMem_setReg])
    have c4 := w6_step_jal_x0 (regions := regs) (target := 2979) (by decide) (BitVec.ofNat 21 2094576)
      (w6_code_hook_at cfg (LBL_hook_2978 + 8) 61 rfl (by decide) _ rfl)
      ((s.setReg .x21 (s.getMem (slotAddress heap 3))).setPC (pcAt (LBL_hook_2978 + 8))) rfl (by decide)
    have hfin : (s.setReg .x21 (s.getMem (slotAddress heap 3))).setPC (pcAt 2979) =
        execInstrBr s (.LD .x21 .x29 24) := by
      simp only [execInstrBr, hx29, hpc, pcAt_succ]; rw [ha3]
    have c123 := cps_chain (c1.trans c2) c3 (by rw [setPC_overwrite])
    have htot : Cps (w6Image cfg) regs s (execInstrBr s (.LD .x21 .x29 24)) 10 10 :=
      cps_finish (cps_chain c123 c4 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]))
        (by rw [setPC_overwrite]; exact hfin) rfl rfl
    exact ⟨10, 10, htot, by omega, by omega⟩

/-- Shared 7-step return tail (`loadW6Base x28` + `LD x2, CTRL_RET_PC` + `JALR x0, x2, 0`). -/
private theorem w6_hook_ret_tail {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (ridx : Nat) (hbd : ridx + 7 ≤ 3641)
    (hc0 : ((w6Image cfg).code[ridx]?).bind decodeInstruction = some (.base (.LUI .x28 (BitVec.ofNat 20 17710))))
    (hc1 : ((w6Image cfg).code[ridx + 1]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 1920))))
    (hc2 : ((w6Image cfg).code[ridx + 2]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 12))))
    (hc3 : ((w6Image cfg).code[ridx + 3]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 80))))
    (hc4 : ((w6Image cfg).code[ridx + 4]?).bind decodeInstruction = some (.base (.ADD .x28 .x29 .x28)))
    (hc5 : ((w6Image cfg).code[ridx + 5]?).bind decodeInstruction = some (.base (.LD .x2 .x28 (BitVec.ofNat 12 8))))
    (hc6 : ((w6Image cfg).code[ridx + 6]?).bind decodeInstruction = some (.base (.JALR .x0 .x2 (BitVec.ofNat 12 0))))
    (s : State) (hpc : s.pc = pcAt ridx) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    {retPC : Word} (hret : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_RET_PC) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      (((s.setReg .x28 (BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))).setReg .x2 retPC).setPC retPC) 7 7 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have haddr1 := w6_ctrl_addr_eq heap CTRL_RET_PC (by decide)
  have c_base := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := ridx) (heap := heap)
    (rd := .x28) (by decide) (by decide) (by omega) hc0 hc1 hc2 hc3 hc4 s hpc hx29
  have c_ld := w6_step_ld (regions := regs) (by omega) .x2 .x28 _ hc5
    ((s.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt (ridx + 5))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact haddr1)
    (hs.w6_rw hkp hp (off := CTRL_RET_PC * 8) (by decide) (by decide)) hret
  have c_jalr := w6_step_jalr_x0 (regions := regs) (by omega) .x2 hc6
    (((s.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setReg .x2 retPC).setPC (pcAt (ridx + 6))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) hret_even
  exact cps_finish
    (cps_chain (c_base.trans c_ld) c_jalr (by rw [setPC_setReg_comm, setPC_overwrite]))
    (by rw [setPC_overwrite]) rfl rfl

theorem w6_hook_988_ret {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (hpc : s.pc = pcAt 988) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    {modeVal retPC : Word}
    (hmode : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) = modeVal) (hne0 : modeVal ≠ 0#64)
    (hret : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_RET_PC) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      ((((s.setReg .x21 modeVal).setReg .x28 (BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))).setReg .x2 retPC).setPC retPC)
      15 15 := by
  let regs := some (w6ExtRegs cfg p k S a b)
  have c1 := w6_hook_prefix hs hkp hp 988 LBL_hook_988 (by decide) (by decide) (w6_code_patch_988 cfg)
    (w6_code_hook_at cfg LBL_hook_988 0 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_988 + 1) 1 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_988 + 2) 2 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg (LBL_hook_988 + 3) 3 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_988 + 4) 4 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_988 + 5) 5 rfl (by decide) _ rfl)
    s hpc hx29 hmode (by decide)
  have c2 := w6_step_bne_ne (regions := regs) (target := LBL_hook_988 + 9) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_988 + 6) 6 rfl (by decide) _ rfl)
    ((s.setReg .x21 modeVal).setPC (pcAt (LBL_hook_988 + 6))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact hne0) (by decide)
  have c3 := w6_hook_ret_tail hs hkp hp (LBL_hook_988 + 9) (by decide)
    (w6_code_hook_at cfg (LBL_hook_988 + 9) 9 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_988 + 9) + 1) 10 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_988 + 9) + 2) 11 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg ((LBL_hook_988 + 9) + 3) 12 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_988 + 9) + 4) 13 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_988 + 9) + 5) 14 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg ((LBL_hook_988 + 9) + 6) 15 rfl (by decide) _ rfl) ((s.setReg .x21 modeVal).setPC (pcAt (LBL_hook_988 + 9))) rfl
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hx29) hret hret_even
  exact cps_finish (cps_chain (c1.trans c2) c3 (by rw [setPC_overwrite]))
    (by rw [setPC_setReg_comm, setPC_setReg_comm, setPC_overwrite]) rfl rfl

theorem w6_hook_2077_ret {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (hpc : s.pc = pcAt 2077) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    {modeVal retPC : Word}
    (hmode : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) = modeVal) (hne0 : modeVal ≠ 0#64)
    (hret : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_RET_PC) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      (((((s.setReg .x21 modeVal).setReg .x28 (BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))).setMem
          (w6CtrlAddr (w6Heap cfg p k a b) CTRL_LOVASZ_RES) 0#64).setReg .x2 retPC).setPC retPC)
      16 16 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have haddr2 := w6_ctrl_addr_eq heap CTRL_LOVASZ_RES (by decide)
  have haddr1 := w6_ctrl_addr_eq heap CTRL_RET_PC (by decide)
  have hne_a := w6_ctrl_ne (heap := heap) (i := CTRL_RET_PC) (j := CTRL_LOVASZ_RES) (by decide) (by decide) (by decide) hf.2.2.2.1
  have c1 := w6_hook_prefix hs hkp hp 2077 LBL_hook_2077 (by decide) (by decide) (w6_code_patch_2077 cfg)
    (w6_code_hook_at cfg LBL_hook_2077 16 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2077 + 1) 17 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2077 + 2) 18 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg (LBL_hook_2077 + 3) 19 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2077 + 4) 20 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2077 + 5) 21 rfl (by decide) _ rfl)
    s hpc hx29 hmode (by decide)
  have c2 := w6_step_bne_ne (regions := regs) (target := LBL_hook_2077 + 9) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2077 + 6) 22 rfl (by decide) _ rfl)
    ((s.setReg .x21 modeVal).setPC (pcAt (LBL_hook_2077 + 6))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact hne0) (by decide)
  have c3 := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := LBL_hook_2077 + 9) (heap := heap)
    (rd := .x28) (by decide) (by decide) (by decide)
    (w6_code_hook_at cfg (LBL_hook_2077 + 9) 25 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2077 + 9) + 1) 26 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2077 + 9) + 2) 27 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg ((LBL_hook_2077 + 9) + 3) 28 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2077 + 9) + 4) 29 rfl (by decide) _ rfl)
    ((s.setReg .x21 modeVal).setPC (pcAt (LBL_hook_2077 + 9))) rfl
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hx29)
  let s1 := (s.setReg .x21 modeVal).setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))
  have c4 := w6_step_sd (regions := regs) (by decide) .x28 .x0 _ (w6_code_hook_at cfg (LBL_hook_2077 + 14) 30 rfl (by decide) _ rfl)
    (s1.setPC (pcAt (LBL_hook_2077 + 14))) rfl (addr := w6CtrlAddr heap CTRL_LOVASZ_RES) (val := 0#64)
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact haddr2)
    (hs.w6_rw hkp hp (off := CTRL_LOVASZ_RES * 8) (by decide) (by decide)) rfl
  let s2 := s1.setMem (w6CtrlAddr heap CTRL_LOVASZ_RES) 0#64
  have c5 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _ (w6_code_hook_at cfg (LBL_hook_2077 + 15) 31 rfl (by decide) _ rfl)
    (s2.setPC (pcAt (LBL_hook_2077 + 15))) rfl (addr := w6CtrlAddr heap CTRL_RET_PC) (val := retPC)
    (by rw [getReg_setPC, getReg_setMem, getReg_setReg_self _ _ (by decide)]; exact haddr1)
    (hs.w6_rw hkp hp (off := CTRL_RET_PC * 8) (by decide) (by decide))
    (by dsimp only [s2]; rw [getMem_setPC, getMem_setMem_ne _ _ _ _ hne_a]; exact hret)
  have c6 := w6_step_jalr_x0 (regions := regs) (by decide) .x2 (w6_code_hook_at cfg (LBL_hook_2077 + 16) 32 rfl (by decide) _ rfl)
    ((s2.setReg .x2 retPC).setPC (pcAt (LBL_hook_2077 + 16))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) hret_even
  have p123 := cps_chain (c1.trans c2) c3 (by rw [setPC_overwrite])
  have p1234 := cps_chain p123 c4 (by dsimp only [s1]; rw [setPC_setReg_comm, setPC_overwrite])
  have p12345 := cps_chain p1234 c5 (by dsimp only [s2]; rw [setPC_setMem_comm, setPC_overwrite])
  exact cps_finish (cps_chain p12345 c6 (by rw [setPC_setReg_comm, setPC_overwrite]))
    (by dsimp only [s2, s1]; rw [setPC_overwrite]) rfl rfl

theorem w6_hook_2081_ret {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (hpc : s.pc = pcAt 2081) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    {retPC : Word}
    (hmode : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) = 2#64)
    (hret : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_RET_PC) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      (((((s.setReg .x21 0#64).setReg .x28 (BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))).setMem
          (w6CtrlAddr (w6Heap cfg p k a b) CTRL_LOVASZ_RES) 1#64).setReg .x2 retPC).setPC retPC)
      19 19 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have haddr2 := w6_ctrl_addr_eq heap CTRL_LOVASZ_RES (by decide)
  have haddr1 := w6_ctrl_addr_eq heap CTRL_RET_PC (by decide)
  have hne_a := w6_ctrl_ne (heap := heap) (i := CTRL_RET_PC) (j := CTRL_LOVASZ_RES) (by decide) (by decide) (by decide) hf.2.2.2.1
  have c1 := w6_hook_prefix hs hkp hp 2081 LBL_hook_2081 (by decide) (by decide) (w6_code_patch_2081 cfg)
    (w6_code_hook_at cfg LBL_hook_2081 33 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 1) 34 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 2) 35 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg (LBL_hook_2081 + 3) 36 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 4) 37 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 5) 38 rfl (by decide) _ rfl)
    s hpc hx29 hmode (by decide)
  have c2 := w6_step_bne_ne (regions := regs) (target := LBL_hook_2081 + 9) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2081 + 6) 39 rfl (by decide) _ rfl)
    ((s.setReg .x21 2#64).setPC (pcAt (LBL_hook_2081 + 6))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), getReg_x0]; decide) (by decide)
  have c3 := w6_step_addi (regions := regs) (by decide) .x21 .x21 (BitVec.ofNat 12 4094)
    (w6_code_hook_at cfg (LBL_hook_2081 + 9) 42 rfl (by decide) _ rfl) ((s.setReg .x21 2#64).setPC (pcAt (LBL_hook_2081 + 9))) rfl (val := 0#64)
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; decide)
  have c4 := w6_step_bne_eq (regions := regs) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2081 + 10) 43 rfl (by decide) _ rfl)
    ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_2081 + 10))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; rfl)
  have c5 := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := LBL_hook_2081 + 11) (heap := heap)
    (rd := .x28) (by decide) (by decide) (by decide)
    (w6_code_hook_at cfg (LBL_hook_2081 + 11) 44 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2081 + 11) + 1) 45 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2081 + 11) + 2) 46 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg ((LBL_hook_2081 + 11) + 3) 47 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2081 + 11) + 4) 48 rfl (by decide) _ rfl)
    ((s.setReg .x21 0#64).setPC (pcAt (LBL_hook_2081 + 11))) rfl
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hx29)
  let s1 := (s.setReg .x21 0#64).setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))
  have c6 := w6_step_addi (regions := regs) (by decide) .x2 .x0 (BitVec.ofNat 12 1)
    (w6_code_hook_at cfg (LBL_hook_2081 + 16) 49 rfl (by decide) _ rfl) (s1.setPC (pcAt (LBL_hook_2081 + 16))) rfl (val := 1#64) (by rw [getReg_x0]; decide)
  have c7 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _ (w6_code_hook_at cfg (LBL_hook_2081 + 17) 50 rfl (by decide) _ rfl)
    ((s1.setReg .x2 1#64).setPC (pcAt (LBL_hook_2081 + 17))) rfl (addr := w6CtrlAddr heap CTRL_LOVASZ_RES) (val := 1#64)
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_self _ _ (by decide)]; exact haddr2)
    (hs.w6_rw hkp hp (off := CTRL_LOVASZ_RES * 8) (by decide) (by decide))
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  have c8 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _ (w6_code_hook_at cfg (LBL_hook_2081 + 18) 51 rfl (by decide) _ rfl)
    (((s1.setReg .x2 1#64).setMem (w6CtrlAddr heap CTRL_LOVASZ_RES) 1#64).setPC (pcAt (LBL_hook_2081 + 18))) rfl
    (addr := w6CtrlAddr heap CTRL_RET_PC) (val := retPC)
    (by rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_self _ _ (by decide)]; exact haddr1)
    (hs.w6_rw hkp hp (off := CTRL_RET_PC * 8) (by decide) (by decide))
    (by rw [getMem_setPC, getMem_setMem_ne _ _ _ _ hne_a, getMem_setReg]; exact hret)
  have hcomm : ((s1.setReg .x2 1#64).setMem (w6CtrlAddr heap CTRL_LOVASZ_RES) 1#64).setReg .x2 retPC =
      (s1.setMem (w6CtrlAddr heap CTRL_LOVASZ_RES) 1#64).setReg .x2 retPC := by
    cases s1; simp only [MachineState.setReg, MachineState.setMem, MachineState.mk.injEq, and_true]
    funext r'; by_cases h : r' = .x2 <;> simp [h]
  have c9 := w6_step_jalr_x0 (regions := regs) (by decide) .x2 (w6_code_hook_at cfg (LBL_hook_2081 + 19) 52 rfl (by decide) _ rfl)
    (((s1.setMem (w6CtrlAddr heap CTRL_LOVASZ_RES) 1#64).setReg .x2 retPC).setPC (pcAt (LBL_hook_2081 + 19))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) hret_even
  have p3 := cps_chain (c1.trans c2) c3 (by rw [setPC_overwrite])
  have p4 := cps_chain p3 c4 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
  have p5 := cps_chain p4 c5 (by rw [setPC_overwrite])
  have p6 := cps_chain p5 c6 (by dsimp only [s1]; rw [setPC_setReg_comm, setPC_overwrite])
  have p7 := cps_chain p6 c7 (by rw [setPC_setReg_comm, setPC_overwrite])
  have p8 := cps_chain p7 c8 (by rw [setPC_setMem_comm, setPC_overwrite])
  exact cps_finish (cps_chain p8 c9 (by rw [setPC_setReg_comm, setPC_overwrite, hcomm]))
    (by dsimp only [s1]; rw [setPC_overwrite]) rfl rfl

theorem w6_hook_2081_swap {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (hpc : s.pc = pcAt 2081) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hmode : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) = 3#64) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      (execInstrBr s (.LD .x21 .x29 (BitVec.ofNat 12 88))) 12 12 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have ha11 : BitVec.ofNat 64 heap + signExtend12 (BitVec.ofNat 12 88) = slotAddress heap 11 := w6_slot_addr_eq heap 11 (by decide)
  have c1 := w6_hook_prefix hs hkp hp 2081 LBL_hook_2081 (by decide) (by decide) (w6_code_patch_2081 cfg)
    (w6_code_hook_at cfg LBL_hook_2081 33 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 1) 34 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 2) 35 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg (LBL_hook_2081 + 3) 36 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 4) 37 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2081 + 5) 38 rfl (by decide) _ rfl)
    s hpc hx29 hmode (by decide)
  have c2 := w6_step_bne_ne (regions := regs) (target := LBL_hook_2081 + 9) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2081 + 6) 39 rfl (by decide) _ rfl)
    ((s.setReg .x21 3#64).setPC (pcAt (LBL_hook_2081 + 6))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), getReg_x0]; decide) (by decide)
  have c3 := w6_step_addi (regions := regs) (by decide) .x21 .x21 (BitVec.ofNat 12 4094)
    (w6_code_hook_at cfg (LBL_hook_2081 + 9) 42 rfl (by decide) _ rfl) ((s.setReg .x21 3#64).setPC (pcAt (LBL_hook_2081 + 9))) rfl (val := 1#64)
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; decide)
  have c4 := w6_step_bne_ne (regions := regs) (target := LBL_hook_2081 + 7) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2081 + 10) 43 rfl (by decide) _ rfl)
    ((s.setReg .x21 1#64).setPC (pcAt (LBL_hook_2081 + 10))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), getReg_x0]; decide) (by decide)
  have c5 := w6_step_ld (regions := regs) (by decide) .x21 .x29 (BitVec.ofNat 12 88)
    (w6_code_hook_at cfg (LBL_hook_2081 + 7) 40 rfl (by decide) _ rfl) ((s.setReg .x21 1#64).setPC (pcAt (LBL_hook_2081 + 7))) rfl
    (addr := slotAddress heap 11) (val := s.getMem (slotAddress heap 11))
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx29]; exact ha11)
    (hs.slot_rw hkp hp (by decide)) (by rw [getMem_setPC, getMem_setReg])
  have c6 := w6_step_jal_x0 (regions := regs) (target := 2082) (by decide) (BitVec.ofNat 21 2091068)
    (w6_code_hook_at cfg (LBL_hook_2081 + 8) 41 rfl (by decide) _ rfl)
    ((s.setReg .x21 (s.getMem (slotAddress heap 11))).setPC (pcAt (LBL_hook_2081 + 8))) rfl (by decide)
  have hfin : (s.setReg .x21 (s.getMem (slotAddress heap 11))).setPC (pcAt 2082) =
      execInstrBr s (.LD .x21 .x29 (BitVec.ofNat 12 88)) := by
    simp only [execInstrBr, hx29, hpc, pcAt_succ]; rw [ha11]
  have p3 := cps_chain (c1.trans c2) c3 (by rw [setPC_overwrite])
  have p4 := cps_chain p3 c4 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
  have p5 := cps_chain p4 c5 (by rw [setPC_overwrite])
  exact cps_finish (cps_chain p5 c6 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]))
    (by rw [setPC_overwrite]; exact hfin) rfl rfl

theorem w6_hook_2978_ret {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (hpc : s.pc = pcAt 2978) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    {modeVal retPC : Word}
    (hmode : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) = modeVal) (hne0 : modeVal ≠ 0#64)
    (hret : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_RET_PC) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      ((((s.setReg .x21 modeVal).setReg .x28 (BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))).setReg .x2 retPC).setPC retPC)
      15 15 := by
  let regs := some (w6ExtRegs cfg p k S a b)
  have c1 := w6_hook_prefix hs hkp hp 2978 LBL_hook_2978 (by decide) (by decide) (w6_code_patch_2978 cfg)
    (w6_code_hook_at cfg LBL_hook_2978 53 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2978 + 1) 54 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2978 + 2) 55 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg (LBL_hook_2978 + 3) 56 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2978 + 4) 57 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2978 + 5) 58 rfl (by decide) _ rfl)
    s hpc hx29 hmode (by decide)
  have c2 := w6_step_bne_ne (regions := regs) (target := LBL_hook_2978 + 9) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2978 + 6) 59 rfl (by decide) _ rfl)
    ((s.setReg .x21 modeVal).setPC (pcAt (LBL_hook_2978 + 6))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact hne0) (by decide)
  have c3 := w6_hook_ret_tail hs hkp hp (LBL_hook_2978 + 9) (by decide)
    (w6_code_hook_at cfg (LBL_hook_2978 + 9) 62 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2978 + 9) + 1) 63 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2978 + 9) + 2) 64 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg ((LBL_hook_2978 + 9) + 3) 65 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2978 + 9) + 4) 66 rfl (by decide) _ rfl) (w6_code_hook_at cfg ((LBL_hook_2978 + 9) + 5) 67 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg ((LBL_hook_2978 + 9) + 6) 68 rfl (by decide) _ rfl) ((s.setReg .x21 modeVal).setPC (pcAt (LBL_hook_2978 + 9))) rfl
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hx29) hret hret_even
  exact cps_finish (cps_chain (c1.trans c2) c3 (by rw [setPC_overwrite]))
    (by rw [setPC_setReg_comm, setPC_setReg_comm, setPC_overwrite]) rfl rfl

theorem w6_hook_2989_entry {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (hpc : s.pc = pcAt 2989) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hphase : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_PHASE) = 0#64) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      (((s.setReg .x28 (BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))).setReg .x21 0#64).setPC (pcAt LBL_w6_entry))
      9 9 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have haddr_ph := w6_ctrl_addr_eq heap CTRL_PHASE (by decide)
  have c1 := w6_step_jal_x0 (regions := regs) (target := LBL_hook_2989) (by decide) _ (w6_code_patch_2989 cfg) s hpc (by decide)
  have c2 := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := LBL_hook_2989) (heap := heap)
    (rd := .x28) (by decide) (by decide) (by decide)
    (w6_code_hook_at cfg LBL_hook_2989 69 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2989 + 1) 70 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2989 + 2) 71 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg (LBL_hook_2989 + 3) 72 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2989 + 4) 73 rfl (by decide) _ rfl) (s.setPC (pcAt LBL_hook_2989)) rfl hx29
  have c3 := w6_step_ld (regions := regs) (by decide) .x21 .x28 (BitVec.ofNat 12 168)
    (w6_code_hook_at cfg (LBL_hook_2989 + 5) 74 rfl (by decide) _ rfl)
    ((s.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt (LBL_hook_2989 + 5))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact haddr_ph)
    (hs.w6_rw hkp hp (off := CTRL_PHASE * 8) (by decide) (by decide)) hphase
  let s1 := (s.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setReg .x21 0#64
  have c4 := w6_step_bne_eq (regions := regs) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2989 + 6) 75 rfl (by decide) _ rfl)
    (s1.setPC (pcAt (LBL_hook_2989 + 6))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; rfl)
  have c5 := w6_step_jal_x0 (regions := regs) (target := LBL_w6_entry) (by decide) (BitVec.ofNat 21 11708)
    (w6_code_hook_at cfg (LBL_hook_2989 + 7) 76 rfl (by decide) _ rfl) (s1.setPC (pcAt (LBL_hook_2989 + 7))) rfl (by decide)
  have p3 := cps_chain (c1.trans c2) c3 (by rw [setPC_setReg_comm, setPC_overwrite])
  have p4 := cps_chain p3 c4 (by dsimp only [s1]; rw [setPC_setReg_comm, setPC_overwrite])
  exact cps_finish (cps_chain p4 c5 (by rw [setPC_overwrite]))
    (by dsimp only [s1]; rw [setPC_overwrite]) rfl rfl

theorem w6_hook_2989_ret {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (hpc : s.pc = pcAt 2989) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    {phVal retPC : Word}
    (hphase : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_PHASE) = phVal) (hne0 : phVal ≠ 0#64)
    (hret : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_RET_PC) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      ((((s.setReg .x28 (BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))).setReg .x21 phVal).setReg .x2 retPC).setPC retPC)
      10 10 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have haddr_ph := w6_ctrl_addr_eq heap CTRL_PHASE (by decide)
  have haddr_ret := w6_ctrl_addr_eq heap CTRL_RET_PC (by decide)
  have c1 := w6_step_jal_x0 (regions := regs) (target := LBL_hook_2989) (by decide) _ (w6_code_patch_2989 cfg) s hpc (by decide)
  have c2 := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := LBL_hook_2989) (heap := heap)
    (rd := .x28) (by decide) (by decide) (by decide)
    (w6_code_hook_at cfg LBL_hook_2989 69 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2989 + 1) 70 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2989 + 2) 71 rfl (by decide) _ rfl)
    (w6_code_hook_at cfg (LBL_hook_2989 + 3) 72 rfl (by decide) _ rfl) (w6_code_hook_at cfg (LBL_hook_2989 + 4) 73 rfl (by decide) _ rfl) (s.setPC (pcAt LBL_hook_2989)) rfl hx29
  have c3 := w6_step_ld (regions := regs) (by decide) .x21 .x28 (BitVec.ofNat 12 168)
    (w6_code_hook_at cfg (LBL_hook_2989 + 5) 74 rfl (by decide) _ rfl)
    ((s.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt (LBL_hook_2989 + 5))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact haddr_ph)
    (hs.w6_rw hkp hp (off := CTRL_PHASE * 8) (by decide) (by decide)) hphase
  let s1 := (s.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setReg .x21 phVal
  have c4 := w6_step_bne_ne (regions := regs) (target := LBL_hook_2989 + 8) (by decide) .x21 .x0 _ (w6_code_hook_at cfg (LBL_hook_2989 + 6) 75 rfl (by decide) _ rfl)
    (s1.setPC (pcAt (LBL_hook_2989 + 6))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact hne0) (by decide)
  have c5 := w6_step_ld (regions := regs) (by decide) .x2 .x28 (BitVec.ofNat 12 8)
    (w6_code_hook_at cfg (LBL_hook_2989 + 8) 77 rfl (by decide) _ rfl) (s1.setPC (pcAt (LBL_hook_2989 + 8))) rfl
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_self _ _ (by decide)]; exact haddr_ret)
    (hs.w6_rw hkp hp (off := CTRL_RET_PC * 8) (by decide) (by decide)) hret
  have c6 := w6_step_jalr_x0 (regions := regs) (by decide) .x2 (w6_code_hook_at cfg (LBL_hook_2989 + 9) 78 rfl (by decide) _ rfl)
    ((s1.setReg .x2 retPC).setPC (pcAt (LBL_hook_2989 + 9))) rfl
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) hret_even
  have p3 := cps_chain (c1.trans c2) c3 (by rw [setPC_setReg_comm, setPC_overwrite])
  have p4 := cps_chain p3 c4 (by dsimp only [s1]; rw [setPC_setReg_comm, setPC_overwrite])
  have p5 := cps_chain p4 c5 (by rw [setPC_overwrite])
  exact cps_finish (cps_chain p5 c6 (by rw [setPC_setReg_comm, setPC_overwrite]))
    (by dsimp only [s1]; rw [setPC_overwrite]) rfl rfl

#print axioms w6_interior_hooks_pass_through
#print axioms w6_hook_988_ret
#print axioms w6_hook_2077_ret
#print axioms w6_hook_2081_ret
#print axioms w6_hook_2081_swap
#print axioms w6_hook_2978_ret
#print axioms w6_hook_2989_entry
#print axioms w6_hook_2989_ret

/-! ## Section 5: Tight-Region CPS Lifting, Block Code-Fetch, and Extended RV64IM Stepping -/

/-- `w6Image cfg` shares the exact same `CellPorts64.Access` on `tightRegions` as `CellImage64.image`,
allowing `CellInvoke64` (`copy`, `multiply`, `signed_add_sub`, `floor`) to run directly inside
`tightRegions` and lift automatically with full frame preservation over `W6` extra scratch memory! -/
theorem W6SpaceOk.w6_tight_ports {maxDim S a b : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    CellPorts64.Access (w6Image cfg) (some (w6TightRegs cfg p k a b)) (w6Heap cfg p k a b) := by
  have hf := hs.layout_facts hkp hp
  have hal := w6Heap_aligned cfg hs.cfg_valid.2.2.2.2.2.2.2.2.2.2.2.2.1 p k a b
  refine ⟨hal, fun offset hlt hmod => ?_⟩
  have hbound : w6Heap cfg p k a b + offset < 2 ^ 64 := by omega
  have hroom : w6Heap cfg p k a b + offset + 8 ≤ 2 ^ 64 := by
    have : scratchBytes % 8 = 0 := by decide
    omega
  have hcont : regionContains (w6TightRegs cfg p k a b).scratch (w6Heap cfg p k a b + offset) 8 = true := by
    apply decide_eq_true
    change w6Heap cfg p k a b ≤ w6Heap cfg p k a b + offset ∧
      w6Heap cfg p k a b + offset + 8 ≤ w6Heap cfg p k a b + scratchBytes
    have : scratchBytes % 8 = 0 := by decide
    omega
  have hval := CellAbi64.aligned_valid (w6Heap cfg p k a b + offset) hroom (by omega)
  refine ⟨?_, ?_, hval⟩
  all_goals
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound, MemoryRegions.permits,
      hcont, Bool.or_true, Bool.true_or]

private theorem w6_exec_ordinary_step_local {img : Image} {regs : Option MemoryRegions}
    {s next : State} {instr : Instruction}
    (hfetch : fetch img s = some instr) (hne : instr ≠ .base .ECALL)
    (hallow : instructionMemoryAllowed regs img s instr = true)
    (hord : ordinaryStep s instr = some next) (fuel : Nat) :
    execute img (fuel + 1) s regs = (execute img fuel next regs).charge (instructionCycles instr) := by
  cases instr with
  | base op =>
    cases op with
    | ECALL => exact absurd rfl hne
    | _ => (conv_lhs => unfold execute); rw [hfetch]; dsimp only; rw [hallow, hord]
  | word _ _ _ _ => (conv_lhs => unfold execute); rw [hfetch]; dsimp only; rw [hallow, hord]
  | sraiw _ _ _ => (conv_lhs => unfold execute); rw [hfetch]; dsimp only; rw [hallow, hord]

/-- Any `Cps (w6Image cfg) (some base)` lifts identically to `some extRegs` (when `RegionsSub base extRegs`)
AND automatically preserves EVERY memory word outside `base` (including the entire W6 extra region!). -/
theorem w6_lift_regions_cps {cfg : W6Config} {base extRegs : MemoryRegions}
    {s t : State} {steps cycles : Nat}
    (hsub : RegionsSub base extRegs)
    (hcps : Cps (w6Image cfg) (some base) s t steps cycles) :
    Cps (w6Image cfg) (some extRegs) s t steps cycles ∧
    (∀ target, OutsideRegions base target → t.getMem target = s.getMem target) := by
  induction steps generalizing s cycles with
  | zero =>
    have h0 := hcps 0
    simp only [execute, Execution.charge] at h0
    cases h0
    exact ⟨fun _ => by simp [Execution.charge], fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨instr, next, cycles', hfetch, hne, hallow, hord, rfl, hrest⟩ := cps_peel_step hcps
    have hdata : (w6Image cfg).data = [] := (w6Image_patched cfg).data_empty
    have hallow_ext := instructionMemoryAllowed_mono hsub hdata hdata s instr hallow
    obtain ⟨hrest_ext, hrest_frame⟩ := ih hrest
    refine ⟨?_, ?_⟩
    · intro fuel
      rw [show n + 1 + fuel = (n + fuel) + 1 by omega]
      rw [w6_exec_ordinary_step_local hfetch hne hallow_ext hord, hrest_ext fuel]
      cases execute (w6Image cfg) fuel t (some extRegs)
      simp only [Execution.charge, Execution.mk.injEq, true_and]; omega
    · intro target hout
      exact (hrest_frame target hout).trans (ordinaryStep_frame_outside hdata hallow hord hout)

/-! ### Exact-Index Static Block Code Fetch Lemmas (`blkWrappers`, `blkLocalLLL`, `blkFloatMath`, `blkFp128Prep`, `blkFp128Enum`, `blkEuclid128`) -/

private theorem w6_code_subblock (cfg : W6Config) (off k : Nat) (blk : List Instr)
    (hk : k < blk.length)
    (hget : (w6StaticInstrs cfg)[off + k]? = some blk[k]) :
    ((w6Image cfg).code[3562 + (off + k)]?).bind decodeInstruction = some (.base blk[k]) := by
  have hk_static : off + k < (w6StaticInstrs cfg).length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at hget; cases hget
  have hk_pre : off + k < (w6PrefixInstrs cfg).length := by
    unfold w6PrefixInstrs; simp only [List.length_append]; omega
  rw [w6_code_prefix cfg (off + k) hk_pre]
  congr 2
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hk_pre]
  unfold w6PrefixInstrs
  rw [List.append_assoc, List.getElem?_append_left hk_static]
  exact hget

theorem w6_code_wrappers_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 3641 + k)
    (hk : k < blkWrappers.length) (op : Instr) (hop : blkWrappers[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (79 + k) := by omega
  rw [h]
  apply w6_code_subblock cfg 79 k blkWrappers hk
  unfold w6StaticInstrs
  have h1 : blkHooks.length = 79 := rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), h1, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

theorem w6_code_localLLL_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 3669 + k)
    (hk : k < blkLocalLLL.length) (op : Instr) (hop : blkLocalLLL[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (107 + k) := by omega
  rw [h]
  apply w6_code_subblock cfg 107 k blkLocalLLL hk
  unfold w6StaticInstrs
  have h1 : blkHooks.length = 79 := rfl
  have h2 : blkWrappers.length = 28 := rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), h1,
      List.getElem?_append_right (by omega), h2,
      show 107 + k - 79 - 28 = k by omega,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

theorem w6_code_floatMath_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 3859 + k)
    (hk : k < blkFloatMath.length) (op : Instr) (hop : blkFloatMath[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (297 + k) := by omega
  rw [h]
  apply w6_code_subblock cfg 297 k blkFloatMath hk
  unfold w6StaticInstrs
  have h1 : blkHooks.length = 79 := rfl
  have h2 : blkWrappers.length = 28 := rfl
  have h3 : blkLocalLLL.length = 190 := rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), h1,
      List.getElem?_append_right (by omega), h2,
      List.getElem?_append_right (by omega), h3,
      show 297 + k - 79 - 28 - 190 = k by omega,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

theorem w6_code_fp128Prep_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 4018 + k)
    (hk : k < blkFp128Prep.length) (op : Instr) (hop : blkFp128Prep[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (456 + k) := by omega
  rw [h]
  apply w6_code_subblock cfg 456 k blkFp128Prep hk
  unfold w6StaticInstrs
  have h1 : blkHooks.length = 79 := rfl
  have h2 : blkWrappers.length = 28 := rfl
  have h3 : blkLocalLLL.length = 190 := rfl
  have h4 : blkFloatMath.length = 159 := rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), h1,
      List.getElem?_append_right (by omega), h2,
      List.getElem?_append_right (by omega), h3,
      List.getElem?_append_right (by omega), h4,
      show 456 + k - 79 - 28 - 190 - 159 = k by omega,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

theorem w6_code_fp128Enum_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 4350 + k)
    (hk : k < blkFp128Enum.length) (op : Instr) (hop : blkFp128Enum[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (788 + k) := by omega
  rw [h]
  apply w6_code_subblock cfg 788 k blkFp128Enum hk
  unfold w6StaticInstrs
  have h1 : blkHooks.length = 79 := rfl
  have h2 : blkWrappers.length = 28 := rfl
  have h3 : blkLocalLLL.length = 190 := rfl
  have h4 : blkFloatMath.length = 159 := rfl
  have h5 : blkFp128Prep.length = 332 := rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), h1,
      List.getElem?_append_right (by omega), h2,
      List.getElem?_append_right (by omega), h3,
      List.getElem?_append_right (by omega), h4,
      List.getElem?_append_right (by omega), h5,
      show 788 + k - 79 - 28 - 190 - 159 - 332 = k by omega,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

theorem w6_code_euclid128_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 4647 + k)
    (hk : k < blkEuclid128.length) (op : Instr) (hop : blkEuclid128[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (1085 + k) := by omega
  rw [h]
  apply w6_code_subblock cfg 1085 k blkEuclid128 hk
  unfold w6StaticInstrs
  have h1 : blkHooks.length = 79 := rfl
  have h2 : blkWrappers.length = 28 := rfl
  have h3 : blkLocalLLL.length = 190 := rfl
  have h4 : blkFloatMath.length = 159 := rfl
  have h5 : blkFp128Prep.length = 332 := rfl
  have h6 : blkFp128Enum.length = 297 := rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), h1,
      List.getElem?_append_right (by omega), h2,
      List.getElem?_append_right (by omega), h3,
      List.getElem?_append_right (by omega), h4,
      List.getElem?_append_right (by omega), h5,
      List.getElem?_append_right (by omega), h6,
      show 1085 + k - 79 - 28 - 190 - 159 - 332 - 297 = k by omega,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

theorem blkSolveBlock_length (cfg : W6Config) : (blkSolveBlock cfg).length = 313 := by
  unfold blkSolveBlock
  simp only [List.length_append, List.length_singleton]
  have h8 : blkSolveBlock_p0.length = 36 := rfl
  have h9 : blkSolveBlock_p1.length = 1 := rfl
  have h10 : blkSolveBlock_p2.length = 2 := rfl
  have h11 : blkSolveBlock_p3.length = 13 := rfl
  have h12 : blkSolveBlock_p4.length = 257 := rfl
  omega

theorem w6_code_solveBlock_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 6234 + k)
    (hk : k < (blkSolveBlock cfg).length) (op : Instr) (hop : (blkSolveBlock cfg)[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (2672 + k) := by omega
  rw [h]
  apply w6_code_subblock cfg 2672 k (blkSolveBlock cfg) hk
  unfold w6StaticInstrs
  have h1 : blkHooks.length = 79 := rfl
  have h2 : blkWrappers.length = 28 := rfl
  have h3 : blkLocalLLL.length = 190 := rfl
  have h4 : blkFloatMath.length = 159 := rfl
  have h5 : blkFp128Prep.length = 332 := rfl
  have h6 : blkFp128Enum.length = 297 := rfl
  have h7 : blkEuclid128.length = 1587 := rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), h1,
      List.getElem?_append_right (by omega), h2,
      List.getElem?_append_right (by omega), h3,
      List.getElem?_append_right (by omega), h4,
      List.getElem?_append_right (by omega), h5,
      List.getElem?_append_right (by omega), h6,
      List.getElem?_append_right (by omega), h7,
      show 2672 + k - 79 - 28 - 190 - 159 - 332 - 297 - 1587 = k by omega,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

theorem w6_code_w8Stubs_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 6547 + k)
    (hk : k < blkW8Stubs.length) (op : Instr) (hop : blkW8Stubs[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (2985 + k) := by omega
  rw [h]
  apply w6_code_subblock cfg 2985 k blkW8Stubs hk
  unfold w6StaticInstrs
  have h1 : blkHooks.length = 79 := rfl
  have h2 : blkWrappers.length = 28 := rfl
  have h3 : blkLocalLLL.length = 190 := rfl
  have h4 : blkFloatMath.length = 159 := rfl
  have h5 : blkFp128Prep.length = 332 := rfl
  have h6 : blkFp128Enum.length = 297 := rfl
  have h7 : blkEuclid128.length = 1587 := rfl
  have h8 : (blkSolveBlock cfg).length = 313 := blkSolveBlock_length cfg
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), h1,
      List.getElem?_append_right (by omega), h2,
      List.getElem?_append_right (by omega), h3,
      List.getElem?_append_right (by omega), h4,
      List.getElem?_append_right (by omega), h5,
      List.getElem?_append_right (by omega), h6,
      List.getElem?_append_right (by omega), h7,
      List.getElem?_append_right (by omega), h8,
      show 2985 + k - 79 - 28 - 190 - 159 - 332 - 297 - 1587 - 313 = k by omega,
      List.getElem?_eq_getElem hk]

theorem w6_code_w6Entry_prefix_at (cfg : W6Config) (idx k : Nat) (hidx : idx = LBL_w6_entry + k)
    (hk : k < (w6EntryPre ++ ceStoreAll cfg.beta).length) (op : Instr)
    (hop : (w6EntryPre ++ ceStoreAll cfg.beta)[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (3003 + k) := by unfold LBL_w6_entry at hidx; omega
  rw [h]
  have hk_pre : 3003 + k < (w6PrefixInstrs cfg).length := by
    have hpre : (w6EntryPre ++ ceStoreAll cfg.beta).length = 7 + 12 * cfg.beta := by
      unfold w6EntryPre; simp [ceStoreAll_length]; omega
    rw [w6PrefixInstrs_length]; omega
  rw [w6_code_prefix cfg (3003 + k) hk_pre]
  congr 2
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hk_pre]
  unfold w6PrefixInstrs
  have hge : (w6StaticInstrs cfg).length ≤ 3003 + k := by rw [w6StaticInstrs_length]; omega
  rw [List.append_assoc, List.getElem?_append_right hge, w6StaticInstrs_length,
    show 3003 + k - 3003 = k by omega, List.getElem?_eq_getElem hk]

theorem w6_code_w6Entry_at (cfg : W6Config) (htail : cfg.tail = none) (idx k : Nat) (hidx : idx = LBL_w6_entry + k)
    (hk : k < (blkW6Entry cfg).length) (op : Instr) (hop : (blkW6Entry cfg)[k] = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  subst hop
  have h : idx = 3562 + (3003 + k) := by unfold LBL_w6_entry at hidx; omega
  rw [h]
  have hk_app : 3003 + k < (w6AppendedInstrs cfg).length := by
    rw [w6AppendedInstrs_length, blkW6Entry_length] at *; omega
  rw [w6_code_appended cfg htail (3003 + k) hk_app]
  congr 2
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hk_app]
  unfold w6AppendedInstrs
  have hge : (w6StaticInstrs cfg).length ≤ 3003 + k := by rw [w6StaticInstrs_length]; omega
  rw [List.getElem?_append_right hge, w6StaticInstrs_length, show 3003 + k - 3003 = k by omega,
    List.getElem?_eq_getElem hk]

/-! ### Extended Canonical RV64IM Single-Step Lemmas -/

theorem w6_step_jal_x1 {whole : Image} {regions : Option MemoryRegions} {idx target : Nat}
    (hb : idx < 2 ^ 40) (off : BitVec 21)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (htgt : pcAt idx + signExtend21 off = pcAt target) :
    Cps whole regions s ((s.setReg .x1 (pcAt (idx + 1))).setPC (pcAt target)) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.JAL .x1 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.JAL .x1 off) = (s.setReg .x1 (pcAt (idx + 1))).setPC (pcAt target) := by
    simp only [execInstrBr, hpc, pcAt_succ, htgt]
  rwa [heq] at h

theorem w6_step_jal_x2 {whole : Image} {regions : Option MemoryRegions} {idx target : Nat}
    (hb : idx < 2 ^ 40) (off : BitVec 21)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.JAL .x2 off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (htgt : pcAt idx + signExtend21 off = pcAt target) :
    Cps whole regions s ((s.setReg .x2 (pcAt (idx + 1))).setPC (pcAt target)) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.JAL .x2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.JAL .x2 off) = (s.setReg .x2 (pcAt (idx + 1))).setPC (pcAt target) := by
    simp only [execInstrBr, hpc, pcAt_succ, htgt]
  rwa [heq] at h

theorem w6_step_beq_eq {whole : Image} {regions : Option MemoryRegions} {idx target : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (heq_reg : s.getReg rs1 = s.getReg rs2)
    (htgt : pcAt idx + signExtend13 off = pcAt target) :
    Cps whole regions s (s.setPC (pcAt target)) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BEQ rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BEQ rs1 rs2 off) = s.setPC (pcAt target) := by
    simp only [execInstrBr, heq_reg, beq_self_eq_true, ↓reduceIte, hpc, htgt]
  rwa [heq] at h

theorem w6_step_beq_ne {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (hne_reg : s.getReg rs1 ≠ s.getReg rs2) :
    Cps whole regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BEQ rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BEQ rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, beq_iff_eq, hne_reg, ↓reduceIte, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_bge_ge {whole : Image} {regions : Option MemoryRegions} {idx target : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (hge : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false)
    (htgt : pcAt idx + signExtend13 off = pcAt target) :
    Cps whole regions s (s.setPC (pcAt target)) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BGE rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BGE rs1 rs2 off) = s.setPC (pcAt target) := by
    simp only [execInstrBr, hge, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, hpc, htgt]
  rwa [heq] at h

theorem w6_step_bge_lt {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (hlt : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true) :
    Cps whole regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BGE rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BGE rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hlt, not_true_eq_false, ↓reduceIte, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_blt_lt {whole : Image} {regions : Option MemoryRegions} {idx target : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (hlt : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true)
    (htgt : pcAt idx + signExtend13 off = pcAt target) :
    Cps whole regions s (s.setPC (pcAt target)) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BLT rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BLT rs1 rs2 off) = s.setPC (pcAt target) := by
    simp only [execInstrBr, hlt, ↓reduceIte, hpc, htgt]
  rwa [heq] at h

theorem w6_step_blt_ge {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (hge : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false) :
    Cps whole regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BLT rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BLT rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hge, Bool.false_eq_true, ↓reduceIte, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_lui {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd : Reg) (imm : BitVec 20)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.LUI rd imm)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : (imm.zeroExtend 32 <<< 12).signExtend 64 = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.LUI rd imm) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.LUI rd imm) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_add {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : s.getReg rs1 + s.getReg rs2 = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.ADD rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.ADD rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_sub {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : s.getReg rs1 - s.getReg rs2 = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.SUB rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.SUB rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_mul {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : s.getReg rs1 * s.getReg rs2 = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 2 := by
  have h := w6_step_at (regions := regions) hb (.MUL rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.MUL rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_slli {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (sh : BitVec 6)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs sh)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : s.getReg rs <<< sh.toNat = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.SLLI rd rs sh) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.SLLI rd rs sh) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_srli {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (sh : BitVec 6)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs sh)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : s.getReg rs >>> sh.toNat = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.SRLI rd rs sh) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.SRLI rd rs sh) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_or {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : (s.getReg rs1 ||| s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.OR rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.OR rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_and {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.AND rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : (s.getReg rs1 &&& s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.AND rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.AND rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_andi {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (imm : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.ANDI rd rs imm)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : (s.getReg rs &&& signExtend12 imm) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.ANDI rd rs imm) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.ANDI rd rs imm) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_ori {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (imm : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.ORI rd rs imm)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : (s.getReg rs ||| signExtend12 imm) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.ORI rd rs imm) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.ORI rd rs imm) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_sltu {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SLTU rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : (if BitVec.ult (s.getReg rs1) (s.getReg rs2) then (1 : Word) else 0) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.SLTU rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.SLTU rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hpc, pcAt_succ]; rw [hval]
  rwa [heq] at h

theorem w6_step_bltu_lt {whole : Image} {regions : Option MemoryRegions} {idx target : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (hlt : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true)
    (htgt : pcAt idx + signExtend13 off = pcAt target) :
    Cps whole regions s (s.setPC (pcAt target)) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BLTU rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BLTU rs1 rs2 off) = s.setPC (pcAt target) := by
    simp only [execInstrBr, hlt, ↓reduceIte, hpc, htgt]
  rwa [heq] at h

theorem w6_step_bltu_ge {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (hge : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false) :
    Cps whole regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BLTU rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BLTU rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hge, Bool.false_eq_true, ↓reduceIte, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_bgeu_ge {whole : Image} {regions : Option MemoryRegions} {idx target : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BGEU rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (hge : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false)
    (htgt : pcAt idx + signExtend13 off = pcAt target) :
    Cps whole regions s (s.setPC (pcAt target)) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BGEU rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BGEU rs1 rs2 off) = s.setPC (pcAt target) := by
    simp only [execInstrBr, hge, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, hpc, htgt]
  rwa [heq] at h

theorem w6_step_bgeu_lt {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BGEU rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx) (hlt : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true) :
    Cps whole regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.BGEU rs1 rs2 off) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.BGEU rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hlt, not_true_eq_false, ↓reduceIte, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_xor {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.XOR rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : (s.getReg rs1 ^^^ s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.XOR rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.XOR rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_xori {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (imm : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.XORI rd rs imm)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : (s.getReg rs ^^^ signExtend12 imm) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.XORI rd rs imm) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.XORI rd rs imm) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_srai {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (sh : BitVec 6)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SRAI rd rs sh)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : BitVec.sshiftRight (s.getReg rs) sh.toNat = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.SRAI rd rs sh) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.SRAI rd rs sh) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_sll {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SLL rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : s.getReg rs1 <<< ((s.getReg rs2).toNat % 64) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.SLL rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.SLL rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_srl {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SRL rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : s.getReg rs1 >>> ((s.getReg rs2).toNat % 64) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 1 := by
  have h := w6_step_at (regions := regions) hb (.SRL rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.SRL rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_mulhu {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.MULHU rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : rv64_mulhu (s.getReg rs1) (s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 2 := by
  have h := w6_step_at (regions := regions) hb (.MULHU rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.MULHU rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_mulh {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.MULH rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : rv64_mulh (s.getReg rs1) (s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 2 := by
  have h := w6_step_at (regions := regions) hb (.MULH rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.MULH rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_mulhsu {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.MULHSU rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : rv64_mulhsu (s.getReg rs1) (s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 2 := by
  have h := w6_step_at (regions := regions) hb (.MULHSU rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.MULHSU rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_div {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.DIV rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : rv64_div (s.getReg rs1) (s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 4 := by
  have h := w6_step_at (regions := regions) hb (.DIV rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.DIV rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_divu {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.DIVU rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : rv64_divu (s.getReg rs1) (s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 4 := by
  have h := w6_step_at (regions := regions) hb (.DIVU rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.DIVU rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_rem {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.REM rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : rv64_rem (s.getReg rs1) (s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 4 := by
  have h := w6_step_at (regions := regions) hb (.REM rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.REM rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

theorem w6_step_remu {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.REMU rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) {val : Word}
    (hval : rv64_remu (s.getReg rs1) (s.getReg rs2) = val) :
    Cps whole regions s ((s.setReg rd val).setPC (pcAt (idx + 1))) 1 4 := by
  have h := w6_step_at (regions := regions) hb (.REMU rd rs1 rs2) (by intro h; cases h) hcode s hpc
    (by cases regions <;> rfl) rfl
  have heq : execInstrBr s (.REMU rd rs1 rs2) = (s.setReg rd val).setPC (pcAt (idx + 1)) := by
    simp only [execInstrBr, hval, hpc, pcAt_succ]
  rwa [heq] at h

#print axioms w6_lift_regions_cps

end HermiteSVP.W6.ExecBase
