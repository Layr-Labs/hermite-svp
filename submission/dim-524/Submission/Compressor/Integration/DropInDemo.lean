import Submission.Compressor.Common
import Submission.Compressor.Babai.Contract
import Submission.Compressor.Primal.Contract

/-!
# Drop-In Integration Demo (`Compressor.Integration.DropInDemo`)

Demonstrates that the formally verified, 100%-relocatable RV64IM compressor libraries
(`Compressor.Common`, `Compressor.Babai.Contract`, `Compressor.Primal.Contract`) drop into
an arbitrary Yukon `Riscv.Image` at non-trivial base PCs with **ZERO edits** to any
compressor library!

Provides:
1. **Generic Zero-Edit Drop-In Combinators:**
   - `sliceAt_embed`: discharges `SliceAt` for ANY subroutine embedded inside
     `encodeProgram (pre ++ sub ++ suf)` in one line via `sliceAt_of_encodeProgram` + `SliceAt.subslice`.
   - `babaiBundleCode` (357 instrs) & `babaiPrimalBundleCode` (1,912 instrs) + `BabaiPrimalSlices`.
2. **Single Combined `Riscv.Image` (`demoProgram` / `demoImage`, 1,931 instrs):**
   - `demoCallerStub` (19 instrs at `0..18`): a real executable Yukon RV64IM caller that invokes
     the spliced `babaiEncodeCode` (base `134`, `0x1218`) and `babaiDecodeCode` (base `254`, `0x13f8`)
     via `JAL` and halts cleanly via `ECALL` (`t0 = 1, a0 = 0`).
   - Full `babaiInitCode` (base `19`), `babaiEncodeCode` (base `134`), `babaiDecodeCode` (base `254`),
     and `primalPipelineCode` (base `376`, all 7 stages, 1,555 instrs) coexisting in ONE image.
   - `demo_callerStub_babai_roundtrip_halt`: end-to-end `HermiteSVP.Riscv.execute` proof from
     `pc = 0x1000` to `Exit.success` on `demoImage`!
3. **Zero-Boilerplate Drop-In Instantiations inside `demoImage`:**
   - **(a) Babai (`Compressor.Babai.Contract`):** `demo_babai_roundtrip`, `demo_babai_canonical_eq`,
     `demo_babai_ball_nonoverflow`, `demo_babai_d64_d80_metrics`.
   - **(b) Primal (`Compressor.Primal.Contract`):** `demo_primal_prefix_select`,
     `demo_primal_compress_core`, `demo_primal_lift_hsvp_transfer`, `demo_primal_yukon_metrics`.
4. **Composed Primal Basis Compression + Babai Vector Compression (`(1) + (2)` Composition):**
   - `upperTriangular_gsNorm_eq_l2Norm` & `upperTriangular_prod_diag_eq_abs_det`: exact bridge
     between `Compressor.Primal.l2Norm (castIntMatrix Z *ᵥ realVec w)` and `Compressor.Babai.gsNorm`.
   - `primal_babai_forward_ball_and_det_stability`: proves forward ball inclusion, reverse norm
     transfer, and near-zero (`≤ k · log₂(1/(1 - η_diag))`) Babai slot-budget shift under Primal
     Basis Compression `L → Z`.
   - `demo_primal_babai_composed_rv64`: full RV64IM execution chain inside `demoImage`
     (`babaiInitCode → babaiEncodeCode → babaiDecodeCode → primalLiftVecCode`, sharing `z_ptr`
     with zero intermediate copy) lifting a Babai-compressed vector of `Z` back to `L(B) \ {0}`
     with the sharpened Primal HSVP transfer bound!
-/

namespace Compressor.Integration

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Babai Compressor.Primal
open scoped Matrix

-- =====================================================================
-- Section 1: Generic Zero-Edit Drop-In Splicing Combinators
-- =====================================================================

/-- **One-Line Universal Drop-In Lemma:**
Embedding any encodable subroutine `sub` between arbitrary encodable caller code `pre` and `suf`
automatically discharges `SliceAt` at offset `pre.length` via `sliceAt_of_encodeProgram` +
`SliceAt.subslice`. -/
theorem sliceAt_embed {data : List Byte} {pre sub suf : List Instruction}
    (hbound : (pre ++ sub ++ suf).length ≤ 2 ^ 40)
    (hpre : pre.all isEncodable = true)
    (hsub : sub.all isEncodable = true)
    (hsuf : suf.all isEncodable = true) :
    SliceAt { code := encodeProgram (pre ++ sub ++ suf), data := data } pre.length sub := by
  have hall : (pre ++ sub ++ suf).all isEncodable = true := by
    simp only [List.all_append, hpre, hsub, hsuf, Bool.and_self]
  have hfull := sliceAt_of_encodeProgram (data := data) hbound hall
  have hsub' := hfull.subslice (off := pre.length) (len := sub.length)
    (by simp only [List.length_append]; omega)
  have heq : (((pre ++ sub ++ suf).drop pre.length).take sub.length) = sub := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  rw [Nat.zero_add, heq] at hsub'
  exact hsub'

/-- Contiguous relocatable Babai RV64IM bundle (`init` + `encode` + `decode`, 357 instrs). -/
def babaiBundleCode : List Instruction :=
  babaiInitCode ++ babaiEncodeCode ++ babaiDecodeCode

def babaiOffInit : Nat := 0
def babaiOffEnc  : Nat := 115
def babaiOffDec  : Nat := 235

theorem babaiBundleCode_length : babaiBundleCode.length = 357 := by
  unfold babaiBundleCode
  simp only [List.length_append, babaiInitCode_length, babaiEncodeCode_length,
    babaiDecodeCode_length]

theorem babaiBundleCode_encodable : babaiBundleCode.all isEncodable = true := by
  unfold babaiBundleCode
  simp only [List.all_append, babaiInitCode_encodable, babaiEncodeCode_encodable,
    babaiDecodeCode_encodable, Bool.and_self]

/-- Contiguous relocatable Babai + Primal RV64IM bundle (357 + 1,555 = 1,912 instrs). -/
def babaiPrimalBundleCode : List Instruction :=
  babaiBundleCode ++ primalPipelineCode

def bpOffBabaiInit : Nat := 0
def bpOffBabaiEnc  : Nat := 115
def bpOffBabaiDec  : Nat := 235
def bpOffPrimal    : Nat := 357

theorem babaiPrimalBundleCode_length : babaiPrimalBundleCode.length = 1912 := by
  unfold babaiPrimalBundleCode
  simp only [List.length_append, babaiBundleCode_length, primalPipelineCode_length]

theorem babaiPrimalBundleCode_encodable : babaiPrimalBundleCode.all isEncodable = true := by
  unfold babaiPrimalBundleCode
  simp only [List.all_append, babaiBundleCode_encodable, primalPipelineCode_encodable,
    Bool.and_self]

/-- Bundled `SliceAt` witnesses for Babai (`init`, `encode`, `decode`) and Primal (`7-stage`)
spliced at an arbitrary instruction index `base` inside any `image : Image`. -/
structure BabaiPrimalSlices (image : Image) (base : Nat) : Prop where
  slBabaiInit : SliceAt image (base + bpOffBabaiInit) babaiInitCode
  slBabaiEnc  : SliceAt image (base + bpOffBabaiEnc) babaiEncodeCode
  slBabaiDec  : SliceAt image (base + bpOffBabaiDec) babaiDecodeCode
  slPrimal    : SliceAt image (base + bpOffPrimal) primalPipelineCode

/-- Extract all 4 `SliceAt` witnesses from a single `SliceAt image base babaiPrimalBundleCode`. -/
theorem BabaiPrimalSlices.ofBundle {image : Image} {base : Nat}
    (h : SliceAt image base babaiPrimalBundleCode) :
    BabaiPrimalSlices image base := by
  have hB : SliceAt image base babaiBundleCode := h.left
  have hP : SliceAt image (base + babaiBundleCode.length) primalPipelineCode := h.right
  rw [babaiBundleCode_length] at hP
  have hBI : SliceAt image base babaiInitCode := hB.left.left
  have hBE : SliceAt image (base + babaiInitCode.length) babaiEncodeCode := hB.left.right
  have hBD : SliceAt image (base + (babaiInitCode ++ babaiEncodeCode).length) babaiDecodeCode :=
    hB.right
  rw [babaiInitCode_length] at hBE
  rw [List.length_append, babaiInitCode_length, babaiEncodeCode_length] at hBD
  exact ⟨by unfold bpOffBabaiInit; rwa [Nat.add_zero], hBE, hBD, hP⟩

/-- Zero-boilerplate drop-in theorem for ANY host program `pre ++ babaiPrimalBundleCode ++ suf`. -/
theorem BabaiPrimalSlices.of_embed {data : List Byte} {pre suf : List Instruction}
    (hbound : (pre ++ babaiPrimalBundleCode ++ suf).length ≤ 2 ^ 40)
    (hpre : pre.all isEncodable = true) (hsuf : suf.all isEncodable = true) :
    BabaiPrimalSlices { code := encodeProgram (pre ++ babaiPrimalBundleCode ++ suf), data := data }
      pre.length :=
  BabaiPrimalSlices.ofBundle (sliceAt_embed hbound hpre babaiPrimalBundleCode_encodable hsuf)

-- =====================================================================
-- Section 2: Concrete Combined `Riscv.Image` with Executable Caller Stub
-- =====================================================================

/-- Non-trivial odd base PC index `19` (`pc = 0x104c`) where the spliced compressors start. -/
def demoBaseCompressors : Nat := 19
def demoBaseBabaiInit   : Nat := 19
def demoBaseBabaiEnc    : Nat := 134
def demoBaseBabaiDec    : Nat := 254
def demoBasePrimal      : Nat := 376

/-- Concrete 19-instruction executable Yukon RV64IM caller stub (`0..18`):
reads `(statePtr, wPtr, outPtr, wOutPtr)` from callee-saved `(s0=x8, s1=x9, s2=x18, s3=x19)`,
calls spliced `babaiEncodeCode` (at `134`) via `JAL`, checks `a0 == 1`, calls spliced
`babaiDecodeCode` (at `254`) via `JAL`, checks `a0 == 1`, and halts cleanly via `ECALL`
(`t0 = 1, a0 = 0`, or `a0 = 1` on error at idx `16..18`). -/
def demoCallerStub : List Instruction := [
  .base (.ADDI .x10 .x8 0#12),                                 -- 0: a0 := s0 (statePtr)
  .base (.ADDI .x11 .x9 0#12),                                 -- 1: a1 := s1 (wPtr)
  .base (.ADDI .x12 .x18 0#12),                                -- 2: a2 := s2 (outPtr)
  .base (.JAL .x1 (relJalOff 3 demoBaseBabaiEnc)),             -- 3: call babaiEncodeCode
  .base (.ADDI .x6 .x0 1#12),                                  -- 4: t1 := 1
  .base (.BNE .x10 .x6 (relBranchOff 5 16)),                   -- 5: if a0 ≠ 1 goto fail
  .base (.ADDI .x10 .x8 0#12),                                 -- 6: a0 := s0 (statePtr)
  .base (.ADDI .x11 .x18 0#12),                                -- 7: a1 := s2 (outPtr)
  .base (.ADDI .x12 .x19 0#12),                                -- 8: a2 := s3 (wOutPtr)
  .base (.JAL .x1 (relJalOff 9 demoBaseBabaiDec)),             -- 9: call babaiDecodeCode
  .base (.ADDI .x6 .x0 1#12),                                  -- 10: t1 := 1
  .base (.BNE .x10 .x6 (relBranchOff 11 16)),                  -- 11: if a0 ≠ 1 goto fail
  .base (.ADDI .x5 .x0 1#12),                                  -- 12: t0 := 1 (halt)
  .base (.ADDI .x10 .x0 0#12),                                 -- 13: a0 := 0 (success)
  .base .ECALL,                                                -- 14: ECALL success
  .base (.ADDI .x0 .x0 0#12),                                  -- 15: NOP
  .base (.ADDI .x5 .x0 1#12),                                  -- 16: fail: t0 := 1
  .base (.ADDI .x10 .x0 1#12),                                 -- 17: a0 := 1 (failure)
  .base .ECALL                                                 -- 18: ECALL failure
]

theorem demoCallerStub_length : demoCallerStub.length = 19 := rfl

theorem demoCallerStub_encodable : demoCallerStub.all isEncodable = true := by
  decide

/-- Single combined RV64IM program containing `demoCallerStub` (19) + `babaiInitCode` (115) +
`babaiEncodeCode` (120) + `babaiDecodeCode` (122) + `primalPipelineCode` (1,555) = 1,931 instrs. -/
def demoProgram : List Instruction :=
  demoCallerStub ++ babaiPrimalBundleCode

theorem demoProgram_length : demoProgram.length = 1931 := by
  unfold demoProgram
  simp only [List.length_append, demoCallerStub_length, babaiPrimalBundleCode_length]

theorem demoProgram_encodable : demoProgram.all isEncodable = true := by
  unfold demoProgram
  simp only [List.all_append, demoCallerStub_encodable, babaiPrimalBundleCode_encodable,
    Bool.and_self]

/-- Single assembled `Riscv.Image` built via `SliceAt.encodeProgram` (7,724 code bytes). -/
def demoImage (data : List Byte := []) : Image :=
  { code := encodeProgram demoProgram, data := data }

theorem demoImage_slice_full (data : List Byte) :
    SliceAt (demoImage data) 0 demoProgram :=
  sliceAt_of_encodeProgram (data := data) (by rw [demoProgram_length]; decide) demoProgram_encodable

theorem demoImage_slice_stub (data : List Byte) :
    SliceAt (demoImage data) 0 demoCallerStub :=
  (demoImage_slice_full data).left

theorem demoImage_slices (data : List Byte) :
    BabaiPrimalSlices (demoImage data) demoBaseCompressors := by
  have h := (demoImage_slice_full data).right
  rw [Nat.zero_add, demoCallerStub_length] at h
  exact BabaiPrimalSlices.ofBundle h

theorem demoImage_slice_babaiInit (data : List Byte) :
    SliceAt (demoImage data) demoBaseBabaiInit babaiInitCode :=
  (demoImage_slices data).slBabaiInit

theorem demoImage_slice_babaiEncode (data : List Byte) :
    SliceAt (demoImage data) demoBaseBabaiEnc babaiEncodeCode :=
  (demoImage_slices data).slBabaiEnc

theorem demoImage_slice_babaiDecode (data : List Byte) :
    SliceAt (demoImage data) demoBaseBabaiDec babaiDecodeCode :=
  (demoImage_slices data).slBabaiDec

theorem demoImage_slice_primal (data : List Byte) :
    SliceAt (demoImage data) demoBasePrimal primalPipelineCode :=
  (demoImage_slices data).slPrimal

-- =====================================================================
-- Section 2b: End-to-End `execute` Proof of `demoCallerStub` on `demoImage`
-- =====================================================================

private theorem demoCaller_step_call_enc {regions : MemoryRegions} {data : List Byte}
    {s0 : State} (hpc0 : s0.pc = pcAt 0) :
    ∃ s1 : State, GuardedRuns regions (demoImage data) s0 s1 4 4 ∧
      s1.pc = pcAt demoBaseBabaiEnc ∧ s1.mem = s0.mem ∧
      s1.getReg .x1 = pcAt 4 ∧
      s1.getReg .x10 = s0.getReg .x8 ∧ s1.getReg .x11 = s0.getReg .x9 ∧
      s1.getReg .x12 = s0.getReg .x18 ∧
      s1.getReg .x8 = s0.getReg .x8 ∧ s1.getReg .x18 = s0.getReg .x18 ∧
      s1.getReg .x19 = s0.getReg .x19 := by
  have hsl := demoImage_slice_stub data
  obtain ⟨u1, r1, hp1, hm1, h10_1, ho1⟩ :=
    step_mv_ex (regions := regions) (hsl.fetch_eq (k := 0) (by decide) rfl hpc0) hpc0 (by decide)
  obtain ⟨u2, r2, hp2, hm2, h11_2, ho2⟩ :=
    step_mv_ex (regions := regions) (hsl.fetch_eq (k := 1) (by decide) rfl hp1) hp1 (by decide)
  obtain ⟨u3, r3, hp3, hm3, h12_3, ho3⟩ :=
    step_mv_ex (regions := regions) (hsl.fetch_eq (k := 2) (by decide) rfl hp2) hp2 (by decide)
  have hjal_pc : pcAt 3 + signExtend21 (relJalOff 3 demoBaseBabaiEnc) = pcAt demoBaseBabaiEnc :=
    pcAt_add_signExtend21_rel (base := 0) (fromIdx := 3) (toIdx := demoBaseBabaiEnc)
      (by decide) (by decide)
  obtain ⟨u4, r4, hp4, hm4, h1_4, ho4⟩ :=
    step_jal_ex (regions := regions) (hsl.fetch_eq (k := 3) (by decide) rfl hp3) hp3 hjal_pc (by decide)
  refine ⟨u4, ((r1.thenDo r2).thenDo r3).thenDo r4, hp4,
    hm4.trans (hm3.trans (hm2.trans hm1)), h1_4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho4 .x10 (by decide), ho3 .x10 (by decide), ho2 .x10 (by decide), h10_1]
  · rw [ho4 .x11 (by decide), ho3 .x11 (by decide), h11_2, ho1 .x9 (by decide)]
  · rw [ho4 .x12 (by decide), h12_3, ho2 .x18 (by decide), ho1 .x18 (by decide)]
  · rw [ho4 .x8 (by decide), ho3 .x8 (by decide), ho2 .x8 (by decide), ho1 .x8 (by decide)]
  · rw [ho4 .x18 (by decide), ho3 .x18 (by decide), ho2 .x18 (by decide), ho1 .x18 (by decide)]
  · rw [ho4 .x19 (by decide), ho3 .x19 (by decide), ho2 .x19 (by decide), ho1 .x19 (by decide)]

private theorem demoCaller_step_call_dec {regions : MemoryRegions} {data : List Byte}
    {s1 : State} (hpc1 : s1.pc = pcAt 4) (ha0 : s1.getReg .x10 = 1#64) :
    ∃ s2 : State, GuardedRuns regions (demoImage data) s1 s2 6 6 ∧
      s2.pc = pcAt demoBaseBabaiDec ∧ s2.mem = s1.mem ∧
      s2.getReg .x1 = pcAt 10 ∧
      s2.getReg .x10 = s1.getReg .x8 ∧ s2.getReg .x11 = s1.getReg .x18 ∧
      s2.getReg .x12 = s1.getReg .x19 := by
  have hsl := demoImage_slice_stub data
  obtain ⟨u1, r1, hp1, hm1, h6_1, ho1⟩ :=
    step_li12_ex (regions := regions) (hsl.fetch_eq (k := 4) (by decide) rfl hpc1) hpc1 (by decide)
  have heq_a0 : u1.getReg .x10 = u1.getReg .x6 := by
    rw [ho1 .x10 (by decide), ha0, h6_1]; decide
  obtain ⟨u2, r2, hp2, hm2, ho2⟩ :=
    step_bne_nt_ex (regions := regions) (hsl.fetch_eq (k := 5) (by decide) rfl hp1) hp1 heq_a0
  obtain ⟨u3, r3, hp3, hm3, h10_3, ho3⟩ :=
    step_mv_ex (regions := regions) (hsl.fetch_eq (k := 6) (by decide) rfl hp2) hp2 (by decide)
  obtain ⟨u4, r4, hp4, hm4, h11_4, ho4⟩ :=
    step_mv_ex (regions := regions) (hsl.fetch_eq (k := 7) (by decide) rfl hp3) hp3 (by decide)
  obtain ⟨u5, r5, hp5, hm5, h12_5, ho5⟩ :=
    step_mv_ex (regions := regions) (hsl.fetch_eq (k := 8) (by decide) rfl hp4) hp4 (by decide)
  have hjal_pc : pcAt 9 + signExtend21 (relJalOff 9 demoBaseBabaiDec) = pcAt demoBaseBabaiDec :=
    pcAt_add_signExtend21_rel (base := 0) (fromIdx := 9) (toIdx := demoBaseBabaiDec)
      (by decide) (by decide)
  obtain ⟨u6, r6, hp6, hm6, h1_6, ho6⟩ :=
    step_jal_ex (regions := regions) (hsl.fetch_eq (k := 9) (by decide) rfl hp5) hp5 hjal_pc (by decide)
  refine ⟨u6, ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6, hp6,
    hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), h1_6, ?_, ?_, ?_⟩
  · rw [ho6 .x10 (by decide), ho5 .x10 (by decide), ho4 .x10 (by decide), h10_3, ho2 .x8, ho1 .x8 (by decide)]
  · rw [ho6 .x11 (by decide), ho5 .x11 (by decide), h11_4, ho3 .x18 (by decide), ho2 .x18, ho1 .x18 (by decide)]
  · rw [ho6 .x12 (by decide), h12_5, ho4 .x19 (by decide), ho3 .x19 (by decide), ho2 .x19, ho1 .x19 (by decide)]

private theorem demoCaller_step_to_ecall {regions : MemoryRegions} {data : List Byte}
    {s2 : State} (hpc2 : s2.pc = pcAt 10) (ha0 : s2.getReg .x10 = 1#64) :
    ∃ sf : State, GuardedRuns regions (demoImage data) s2 sf 4 4 ∧
      sf.pc = pcAt 14 ∧ sf.mem = s2.mem ∧
      sf.getReg .x5 = 1#64 ∧ sf.getReg .x10 = 0#64 := by
  have hsl := demoImage_slice_stub data
  obtain ⟨u1, r1, hp1, hm1, h6_1, ho1⟩ :=
    step_li12_ex (regions := regions) (hsl.fetch_eq (k := 10) (by decide) rfl hpc2) hpc2 (by decide)
  have heq_a0 : u1.getReg .x10 = u1.getReg .x6 := by
    rw [ho1 .x10 (by decide), ha0, h6_1]; decide
  obtain ⟨u2, r2, hp2, hm2, _⟩ :=
    step_bne_nt_ex (regions := regions) (hsl.fetch_eq (k := 11) (by decide) rfl hp1) hp1 heq_a0
  obtain ⟨u3, r3, hp3, hm3, h5_3, ho3⟩ :=
    step_li12_ex (regions := regions) (hsl.fetch_eq (k := 12) (by decide) rfl hp2) hp2 (by decide)
  obtain ⟨u4, r4, hp4, hm4, h10_4, ho4⟩ :=
    step_li12_ex (regions := regions) (hsl.fetch_eq (k := 13) (by decide) rfl hp3) hp3 (by decide)
  refine ⟨u4, ((r1.thenDo r2).thenDo r3).thenDo r4, hp4,
    hm4.trans (hm3.trans (hm2.trans hm1)), ?_, ?_⟩
  · rw [ho4 .x5 (by decide), h5_3]; decide
  · rw [h10_4]; decide

/-- **Full Top-Level Yukon `execute` Proof on `demoImage`:**
Starting at `pc = 0x1000` (`pcAt 0`) with `(statePtr, wPtr, outPtr, wOutPtr)` in callee-saved
`(s0, s1, s2, s3)`, executing `demoImage data` invokes spliced `babaiEncodeCode` (base `134`)
and `babaiDecodeCode` (base `254`) via `JAL` and halts via `ECALL` with `Exit.success` in
`≤ 15 + encodeCycles d st.B + decodeCycles d st.B` cycles, writing canonical `PackedVec p` at
`outPtr` and recovering `w` identically at `wOutPtr`! -/
theorem demo_callerStub_babai_roundtrip_halt {regions : MemoryRegions} {data : List Byte}
    {statePtr wPtr outPtr wOutPtr d W : Nat}
    {st : Babai2MParams d} {w : Fin d → Int} {p : st.PackedVec} {s0 : State}
    (hStBuf : BufOk regions (demoImage data) statePtr (stateWords d) false)
    (hWBuf : BufOk regions (demoImage data) wPtr d false)
    (hOutBufW : BufOk regions (demoImage data) outPtr (wordsPerVec st.B) true)
    (hOutBufR : BufOk regions (demoImage data) outPtr (wordsPerVec st.B) false)
    (hWOutBuf : BufOk regions (demoImage data) wOutPtr d true)
    (hwEnd_lt : wPtr + 8 * d < 2 ^ 64) (hwOutEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hDisjEncSt : outPtr + 8 * wordsPerVec st.B ≤ statePtr ∨ statePtr + stateBytes d ≤ outPtr)
    (hDisjEncW : outPtr + 8 * wordsPerVec st.B ≤ wPtr ∨ wPtr + 8 * d ≤ outPtr)
    (hDisjDecSt : wOutPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ wOutPtr)
    (hDisjDecPack : wOutPtr + 8 * d ≤ outPtr ∨ outPtr + 8 * wordsPerVec st.B ≤ wOutPtr)
    (hsv : StateValid s0 statePtr st) (hw_mem : readIntVec s0 wPtr d = w)
    (hsafe : Tier1Safe st w) (henc : st.encode w = some p)
    (hpc0 : s0.pc = pcAt 0)
    (hx8 : s0.getReg .x8 = BitVec.ofNat 64 statePtr)
    (hx9 : s0.getReg .x9 = BitVec.ofNat 64 wPtr)
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 outPtr)
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 wOutPtr)
    (hW : 15 + encodeCycles d st.B + decodeCycles d st.B ≤ W) :
    let res := execute (demoImage data) W s0 (some regions)
    res.exit = .success ∧
    res.cycles ≤ W ∧
    PackedMemEq res.state outPtr st.B p ∧
    readIntVec res.state wOutPtr d = w := by
  obtain ⟨u1, r1, hp1, hm1, hra1, h10_1, h11_1, h12_1, h8_1, h18_1, h19_1⟩ :=
    demoCaller_step_call_enc (regions := regions) (data := data) hpc0
  have hsv1 : StateValid u1 statePtr st :=
    hsv.of_mem_eq fun _ _ => by unfold rdW MachineState.getMem; rw [hm1]
  have hw1 : readIntVec u1 wPtr d = w := by
    funext k; unfold readIntVec rdW MachineState.getMem; rw [hm1]; exact congrFun hw_mem k
  obtain ⟨u2, rEnc, _, hp2, ha0_2, _, hsaved2, hpack2, hdec⟩ :=
    rv64_babai_roundtrip (retEnc := 4) (retDec := 10)
      (demoImage_slice_babaiEncode data) (demoImage_slice_babaiDecode data)
      (by decide) (by decide) hStBuf hWBuf hOutBufW hOutBufR hWOutBuf
      hwEnd_lt hwOutEnd_lt hDisjEncSt hDisjEncW hDisjDecSt hDisjDecPack
      hsv1 hw1 hsafe henc hp1 hra1 (h10_1.trans hx8) (h11_1.trans hx9) (h12_1.trans hx18)
  obtain ⟨u3, r3, hp3, hm3, hra3, h10_3, h11_3, h12_3⟩ :=
    demoCaller_step_call_dec (regions := regions) (data := data) hp2 ha0_2
  have h8_2 : u2.getReg .x8 = BitVec.ofNat 64 statePtr :=
    (hsaved2 .x8 (by decide)).trans (h8_1.trans hx8)
  have h18_2 : u2.getReg .x18 = BitVec.ofNat 64 outPtr :=
    (hsaved2 .x18 (by decide)).trans (h18_1.trans hx18)
  have h19_2 : u2.getReg .x19 = BitVec.ofNat 64 wOutPtr :=
    (hsaved2 .x19 (by decide)).trans (h19_1.trans hx19)
  obtain ⟨u4, rDec, _, hp4, ha0_4, hmo4, _, hw4⟩ :=
    hdec u3 (fun _ _ => by unfold rdW MachineState.getMem; rw [hm3])
      (fun _ _ => by unfold rdW MachineState.getMem; rw [hm3])
      hp3 hra3 (h10_3.trans h8_2) (h11_3.trans h18_2) (h12_3.trans h19_2)
  obtain ⟨sf, r5, hpf, hmf, h5f, h10f⟩ :=
    demoCaller_step_to_ecall (regions := regions) (data := data) hp4 ha0_4
  have hrun := ((((GuardedRunsLe.of_exact r1).thenDo rEnc).thenDo
    (GuardedRunsLe.of_exact r3)).thenDo rDec).thenDo (GuardedRunsLe.of_exact r5)
  have hfetch_ecall : fetch (demoImage data) sf = some (.base .ECALL) :=
    (demoImage_slice_stub data).fetch_eq (k := 14) (by decide) rfl hpf
  obtain ⟨hexit, hst, hcyc⟩ :=
    hrun.halt_success (W := W) (by omega) (by omega) hfetch_ecall h5f h10f
  refine ⟨hexit, hcyc, ?_, ?_⟩
  · rw [hst]
    intro i hi b hb
    have hmem_eq : rdW sf (outPtr + 8 * i) = rdW u2 (outPtr + 8 * i) := by
      have h1 : rdW sf (outPtr + 8 * i) = rdW u4 (outPtr + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hmf]
      have h2 : rdW u4 (outPtr + 8 * i) = rdW u3 (outPtr + 8 * i) :=
        hmo4 (outPtr + 8 * i) (by have := hOutBufR.lt_pow64; omega) (by omega)
      have h3 : rdW u3 (outPtr + 8 * i) = rdW u2 (outPtr + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hm3]
      exact h1.trans (h2.trans h3)
    rw [hmem_eq]; exact hpack2 i hi b hb
  · rw [hst]
    funext k; unfold readIntVec rdW MachineState.getMem; rw [hmf]; exact congrFun hw4 k

-- =====================================================================
-- Section 3: Drop-In Instantiations inside `demoImage` (Babai & Primal)
-- =====================================================================

/-- **(a) Babai Drop-In Roundtrip inside `demoImage`:**
Zero `SliceAt` boilerplate — directly instantiates `rv64_babai_roundtrip` at relocated
bases `demoBaseBabaiEnc = 134` and `demoBaseBabaiDec = 254`. -/
theorem demo_babai_roundtrip {regions : MemoryRegions} {data : List Byte}
    {retEnc retDec statePtr wPtr outPtr wOutPtr d : Nat}
    {st : Babai2MParams d} {w : Fin d → Int} {p : st.PackedVec} {sEnc : State}
    (hretEnc : 0x1000 + 4 * retEnc < 2 ^ 64) (hretDec : 0x1000 + 4 * retDec < 2 ^ 64)
    (hStBuf : BufOk regions (demoImage data) statePtr (stateWords d) false)
    (hWBuf : BufOk regions (demoImage data) wPtr d false)
    (hOutBuf : BufOk regions (demoImage data) outPtr (wordsPerVec st.B) true)
    (hOutBufR : BufOk regions (demoImage data) outPtr (wordsPerVec st.B) false)
    (hWOutBuf : BufOk regions (demoImage data) wOutPtr d true)
    (hwEnd_lt : wPtr + 8 * d < 2 ^ 64) (hwOutEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hDisjEncSt : outPtr + 8 * wordsPerVec st.B ≤ statePtr ∨ statePtr + stateBytes d ≤ outPtr)
    (hDisjEncW : outPtr + 8 * wordsPerVec st.B ≤ wPtr ∨ wPtr + 8 * d ≤ outPtr)
    (hDisjDecSt : wOutPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ wOutPtr)
    (hDisjDecPack : wOutPtr + 8 * d ≤ outPtr ∨ outPtr + 8 * wordsPerVec st.B ≤ wOutPtr)
    (hsv : StateValid sEnc statePtr st) (hw_mem : readIntVec sEnc wPtr d = w)
    (hsafe : Tier1Safe st w) (henc : st.encode w = some p)
    (hpcEnc : sEnc.pc = pcAt demoBaseBabaiEnc) (hraEnc : sEnc.getReg .x1 = pcAt retEnc)
    (hx10Enc : sEnc.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11Enc : sEnc.getReg .x11 = BitVec.ofNat 64 wPtr)
    (hx12Enc : sEnc.getReg .x12 = BitVec.ofNat 64 outPtr) :
    ∃ s1 : State,
      GuardedRunsLe regions (demoImage data) sEnc s1 (encodeCycles d st.B) (encodeCycles d st.B) ∧
      GuardedRunsLe regions (demoImage data) sEnc s1
        (encodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))
        (encodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift)) ∧
      s1.pc = pcAt retEnc ∧ s1.getReg .x10 = 1#64 ∧
      MemOnlyIn sEnc s1 outPtr (outPtr + 8 * wordsPerVec st.B) ∧
      (∀ r, IsBabaiSaved r → s1.getReg r = sEnc.getReg r) ∧
      PackedMemEq s1 outPtr st.B p ∧
      ∀ (sDec : State),
        (∀ i, i < stateWords d → rdW sDec (statePtr + 8 * i) = rdW s1 (statePtr + 8 * i)) →
        (∀ i, i < wordsPerVec st.B → rdW sDec (outPtr + 8 * i) = rdW s1 (outPtr + 8 * i)) →
        sDec.pc = pcAt demoBaseBabaiDec → sDec.getReg .x1 = pcAt retDec →
        sDec.getReg .x10 = BitVec.ofNat 64 statePtr →
        sDec.getReg .x11 = BitVec.ofNat 64 outPtr →
        sDec.getReg .x12 = BitVec.ofNat 64 wOutPtr →
        ∃ s2 : State,
          GuardedRunsLe regions (demoImage data) sDec s2 (decodeCycles d st.B) (decodeCycles d st.B) ∧
          GuardedRunsLe regions (demoImage data) sDec s2
            (decodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))
            (decodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift)) ∧
          s2.pc = pcAt retDec ∧ s2.getReg .x10 = 1#64 ∧
          MemOnlyIn sDec s2 wOutPtr (wOutPtr + 8 * d) ∧
          (∀ r, IsBabaiSaved r → s2.getReg r = sDec.getReg r) ∧
          readIntVec s2 wOutPtr d = w :=
  rv64_babai_roundtrip (demoImage_slice_babaiEncode data) (demoImage_slice_babaiDecode data)
    hretEnc hretDec hStBuf hWBuf hOutBuf hOutBufR hWOutBuf hwEnd_lt hwOutEnd_lt
    hDisjEncSt hDisjEncW hDisjDecSt hDisjDecPack hsv hw_mem hsafe henc
    hpcEnc hraEnc hx10Enc hx11Enc hx12Enc

/-- **(a) Babai Drop-In Canonical Bit-Equality:** word-for-word equality of zero-padded
`PackedVec` slots in RV64IM memory iff `w₁ = w₂`. -/
theorem demo_babai_canonical_eq {d : Nat} {st : Babai2MParams d}
    {s₁ s₂ : State} {outPtr₁ outPtr₂ : Nat} {w₁ w₂ : Fin d → Int} {p₁ p₂ : st.PackedVec}
    (h1 : st.encode w₁ = some p₁) (h2 : st.encode w₂ = some p₂)
    (hm1 : PackedMemEq s₁ outPtr₁ st.B p₁) (hm2 : PackedMemEq s₂ outPtr₂ st.B p₂) :
    (∀ i, i < wordsPerVec st.B → rdW s₁ (outPtr₁ + 8 * i) = rdW s₂ (outPtr₂ + 8 * i)) ↔
      w₁ = w₂ :=
  rv64_babai_canonical_eq h1 h2 hm1 hm2

/-- **(a) Babai Drop-In Full Deterministic Ball Non-Overflow inside `demoImage`:**
Executes `babaiInitCode` (`19`) → `babaiEncodeCode` (`134`) → `babaiDecodeCode` (`254`)
inside `demoImage` with exact `379/126` zero-`+1`-slack slot-size bound. -/
theorem demo_babai_ball_nonoverflow {regions : MemoryRegions} {data : List Byte}
    {retInit retEnc retDec statePtr muPtr dPtr d csSq : Nat}
    {M : Fin d → Fin d → Int} {D : Fin d → Nat}
    {r : Fin d → ℝ} {mu : Fin d → Fin d → ℝ} {r_min s c : ℝ} {s0 : State}
    (hretInit : 0x1000 + 4 * retInit < 2 ^ 64)
    (hretEnc : 0x1000 + 4 * retEnc < 2 ^ 64) (hretDec : 0x1000 + 4 * retDec < 2 ^ 64)
    (hStBufW : BufOk regions (demoImage data) statePtr (stateWords d) true)
    (hStBufR : BufOk regions (demoImage data) statePtr (stateWords d) false)
    (hMuBuf : BufOk regions (demoImage data) muPtr (d * d) false)
    (hDBuf : BufOk regions (demoImage data) dPtr d false)
    (hDisjMu : muPtr + 8 * (d * d) ≤ statePtr ∨ statePtr + stateBytes d ≤ muPtr)
    (hDisjD : dPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ dPtr)
    (hd_pos : 0 < d) (hd_lt : d < 2 ^ 20) (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hD_mem : ∀ k : Fin d, rdW s0 (dPtr + 8 * k.val) = BitVec.ofNat 64 (D k))
    (hD_bounds : ∀ k : Fin d, 0 < D k ∧ D k < 2 ^ 42)
    (hM_mem : ∀ k j : Fin d, k < j → (rdW s0 (muPtr + 8 * (j.val * d + k.val))).toInt = M j k)
    (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k) (hs : 0 < s) (hc : 0 < c)
    (hratio : ∀ k, (D k : ℝ) / (csSq : ℝ) = (r k) ^ 2 / (c * s) ^ 2)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2)
    (hM : ∀ j k : Fin d, k < j → |(M j k : ℝ) / (2 : ℝ) ^ 63 - mu j k| ≤ 1 / (2 : ℝ) ^ 64)
    (hP_suff : (3 / 2 : ℝ) ^ (d - 1) * ((c * Real.sqrt (d : ℝ) * s) / r_min) ≤
      Real.sqrt 5 * (2 : ℝ) ^ 63 / 16)
    (hpc0 : s0.pc = pcAt demoBaseBabaiInit) (hra0 : s0.getReg .x1 = pcAt retInit)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 muPtr)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 dPtr)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 d)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 csSq) :
    let st := initParams M D csSq
    (st.B : ℝ) ≤
      Real.logb 2 (s ^ d / ∏ k : Fin d, r k) +
      (∑ k : Fin d, max 0 (Real.logb 2 (r k / ((c / 2) * s)))) +
      (Real.logb 2 c + 379 / 126) * (d : ℝ) ∧
    ∃ sInit : State,
      GuardedRunsLe regions (demoImage data) s0 sInit (initCycles d) (initCycles d) ∧
      sInit.pc = pcAt retInit ∧ sInit.getReg .x10 = BitVec.ofNat 64 st.B ∧
      MemOnlyIn s0 sInit statePtr (statePtr + stateBytes d) ∧
      (∀ reg, IsBabaiSaved reg → sInit.getReg reg = s0.getReg reg) ∧
      StateValid sInit statePtr st ∧
      ∀ (w : Fin d → Int), gsNorm r mu w ≤ c * Real.sqrt (d : ℝ) * s →
        ∃ p : st.PackedVec, st.encode w = some p ∧
          ∀ (wPtr outPtr wOutPtr : Nat) (sEnc : State),
            BufOk regions (demoImage data) wPtr d false →
            BufOk regions (demoImage data) outPtr (wordsPerVec st.B) true →
            BufOk regions (demoImage data) outPtr (wordsPerVec st.B) false →
            BufOk regions (demoImage data) wOutPtr d true →
            wPtr + 8 * d < 2 ^ 64 → wOutPtr + 8 * d < 2 ^ 64 →
            (outPtr + 8 * wordsPerVec st.B ≤ statePtr ∨ statePtr + stateBytes d ≤ outPtr) →
            (outPtr + 8 * wordsPerVec st.B ≤ wPtr ∨ wPtr + 8 * d ≤ outPtr) →
            (wOutPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ wOutPtr) →
            (wOutPtr + 8 * d ≤ outPtr ∨ outPtr + 8 * wordsPerVec st.B ≤ wOutPtr) →
            (∀ i, i < stateWords d → rdW sEnc (statePtr + 8 * i) = rdW sInit (statePtr + 8 * i)) →
            readIntVec sEnc wPtr d = w →
            sEnc.pc = pcAt demoBaseBabaiEnc → sEnc.getReg .x1 = pcAt retEnc →
            sEnc.getReg .x10 = BitVec.ofNat 64 statePtr →
            sEnc.getReg .x11 = BitVec.ofNat 64 wPtr →
            sEnc.getReg .x12 = BitVec.ofNat 64 outPtr →
            ∃ s1 : State,
              GuardedRunsLe regions (demoImage data) sEnc s1 (encodeCycles d st.B) (encodeCycles d st.B) ∧
              s1.pc = pcAt retEnc ∧ s1.getReg .x10 = 1#64 ∧
              MemOnlyIn sEnc s1 outPtr (outPtr + 8 * wordsPerVec st.B) ∧
              PackedMemEq s1 outPtr st.B p ∧
              ∀ (sDec : State),
                (∀ i, i < stateWords d → rdW sDec (statePtr + 8 * i) = rdW s1 (statePtr + 8 * i)) →
                (∀ i, i < wordsPerVec st.B → rdW sDec (outPtr + 8 * i) = rdW s1 (outPtr + 8 * i)) →
                sDec.pc = pcAt demoBaseBabaiDec → sDec.getReg .x1 = pcAt retDec →
                sDec.getReg .x10 = BitVec.ofNat 64 statePtr →
                sDec.getReg .x11 = BitVec.ofNat 64 outPtr →
                sDec.getReg .x12 = BitVec.ofNat 64 wOutPtr →
                ∃ s2 : State,
                  GuardedRunsLe regions (demoImage data) sDec s2 (decodeCycles d st.B) (decodeCycles d st.B) ∧
                  s2.pc = pcAt retDec ∧ s2.getReg .x10 = 1#64 ∧
                  MemOnlyIn sDec s2 wOutPtr (wOutPtr + 8 * d) ∧
                  readIntVec s2 wOutPtr d = w :=
  rv64_babai_ball_nonoverflow (demoImage_slice_babaiInit data) (demoImage_slice_babaiEncode data)
    (demoImage_slice_babaiDecode data) hretInit hretEnc hretDec hStBufW hStBufR hMuBuf hDBuf
    hDisjMu hDisjD hd_pos hd_lt hcs0 hcs_lt hD_mem hD_bounds hM_mem hrmin hr hs hc hratio
    hmu hM hP_suff hpc0 hra0 hx10 hx11 hx12 hx13 hx14

/-- Concrete Babai `d = 64` and `d = 80` RV64IM cycle, state-space, and code-size bounds. -/
theorem demo_babai_d64_d80_metrics :
    babaiBundleCode.length = 357 ∧ 4 * babaiBundleCode.length = 1428 ∧
    stateBits 64 = 133376 ∧ initCycles 64 = 28636 ∧
    encodeCycles 64 320 = 32841 ∧ decodeCycles 64 320 = 33462 ∧
    encodeCycles 64 320 < 2 ^ 17 ∧ decodeCycles 64 320 < 2 ^ 17 ∧
    stateBits 80 = 207616 ∧ initCycles 80 = 39628 ∧
    encodeCycles 80 448 = 49849 ∧ decodeCycles 80 448 = 50622 ∧
    encodeCycles 80 448 < 2 ^ 17 ∧ decodeCycles 80 448 < 2 ^ 17 :=
  ⟨babaiBundleCode_length, by rw [babaiBundleCode_length],
    babai_d64_metrics.1, babai_d64_metrics.2.1, babai_d64_metrics.2.2.1,
    babai_d64_metrics.2.2.2.1, babai_d64_metrics.2.2.2.2.1, babai_d64_metrics.2.2.2.2.2,
    babai_d80_metrics.1, babai_d80_metrics.2.1, babai_d80_metrics.2.2.1,
    babai_d80_metrics.2.2.2.1, babai_d80_metrics.2.2.2.2.1, babai_d80_metrics.2.2.2.2.2⟩

/-- **(b) Primal Drop-In Stage 1 (`prefixSelectCode`) inside `demoImage`:** -/
theorem demo_primal_prefix_select {regions : MemoryRegions} {data : List Byte}
    {D_ptr t L_D ret1 : Nat} {s0 : State}
    (hD_buf : BufOk regions (demoImage data) D_ptr (t * L_D) false)
    (ht_pos : 1 ≤ t) (ht_le : t ≤ 2048) (hLD_pos : 0 < L_D) (hLD_le : L_D ≤ 2048)
    (hD_pos : ∀ i, i < t → 0 < getU s0 (D_ptr + 8 * (i * L_D)) L_D)
    (hret1 : 0x1000 + 4 * ret1 < 2 ^ 64)
    (hpc0 : s0.pc = pcAt (demoBasePrimal + primalOffPrefixSelect))
    (hra0 : s0.getReg .x1 = pcAt ret1) (hx10_0 : s0.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11_0 : s0.getReg .x11 = BitVec.ofNat 64 t) (hx12_0 : s0.getReg .x12 = BitVec.ofNat 64 L_D)
    (A_orig : Square t) (hpos_orig : ∀ i : Fin t, 0 < A_orig i i)
    {P : ℕ} {ε_D : ℝ} (hε0 : 0 ≤ ε_D) (hε1 : ε_D < 1)
    (hD_lo : ∀ i : Fin t, (1 - ε_D) * (A_orig i i) ^ 2 ≤ (getU s0 (D_ptr + 8 * (i.val * L_D)) L_D : ℝ) / (2 : ℝ) ^ P)
    (hD_hi : ∀ i : Fin t, (getU s0 (D_ptr + 8 * (i.val * L_D)) L_D : ℝ) / (2 : ℝ) ^ P ≤ (1 + ε_D) * (A_orig i i) ^ 2) :
    let logs := fun i => intLog2BinSq (getU s0 (D_ptr + 8 * (i * L_D)) L_D) 24
    let k := prefixSelectRef logs t
    ∃ s1 : State,
      GuardedRunsLe regions (demoImage data) s0 s1 (10 + t * (555 + 6 * L_D)) (prefixSelectTotalCyc t L_D) ∧
      s1.pc = pcAt ret1 ∧ s1.mem = s0.mem ∧
      (∀ r, IsCalleeSaved r → s1.getReg r = s0.getReg r) ∧
      s1.getReg .x10 = BitVec.ofNat 64 k ∧ 1 ≤ k ∧ k ≤ t ∧
      (∀ j, 1 ≤ j → j ≤ t →
        prefixGeoMean (fun i => A_orig i i) k ≤
          (2 : ℝ) ^ (((1 : ℝ) / (2 : ℝ) ^ 24 + 1 / (2 : ℝ) ^ 60) / 2) *
            Real.sqrt ((1 + ε_D) / (1 - ε_D)) * prefixGeoMean (fun i => A_orig i i) j) :=
  primal_rv64_prefix_select_contract (demoImage_slice_primal data) hD_buf ht_pos ht_le hLD_pos hLD_le
    hD_pos hret1 hpc0 hra0 hx10_0 hx11_0 hx12_0 A_orig hpos_orig hε0 hε1 hD_lo hD_hi

/-- **(b) Primal Drop-In Stages 2–5 (`diagIsqrt → diagFloorMax → diagScale → compRoundTri`)
inside `demoImage`:** -/
theorem demo_primal_compress_core {regions : MemoryRegions} {data : List Byte}
    {ci : DiagIsqrtCfg} {mi : DiagIsqrtMem} {si0 : State} {reti : Nat}
    (hci : ci.Valid) (hmi : mi.Ok regions (demoImage data) ci) (hdesci : mi.DescMatches ci si0)
    (hreti : 0x1000 + 4 * reti < 2 ^ 64) (hpci : si0.pc = pcAt (demoBasePrimal + primalOffDiagIsqrt))
    (hrai : si0.getReg .x1 = pcAt reti) (hx10i : si0.getReg .x10 = BitVec.ofNat 64 mi.desc_ptr)
    {cf : DiagFloorCfg} {mf : DiagFloorMem} {sf0 : State} {retf : Nat}
    (hcf : cf.Valid) (hmf : mf.Ok regions (demoImage data) cf) (hdescf : mf.DescMatches cf sf0)
    (hretf : 0x1000 + 4 * retf < 2 ^ 64) (hpcf : sf0.pc = pcAt (demoBasePrimal + primalOffDiagFloorMax))
    (hraf : sf0.getReg .x1 = pcAt retf) (hx10f : sf0.getReg .x10 = BitVec.ofNat 64 mf.desc_ptr)
    {cs : DiagScaleCfg} {ms : DiagScaleMem} {ss0 : State} {rets : Nat}
    (hcs : cs.Valid) (hms : ms.Ok regions (demoImage data) cs) (hdescs : ms.DescMatches cs ss0)
    (hrets : 0x1000 + 4 * rets < 2 ^ 64) (hpcs : ss0.pc = pcAt (demoBasePrimal + primalOffDiagScale))
    (hras : ss0.getReg .x1 = pcAt rets) (hx10s : ss0.getReg .x10 = BitVec.ofNat 64 ms.desc_ptr)
    (hM_pos : 0 < getU ss0 ms.m_ptr cs.L_r)
    (hscale_fit : ∀ i < cs.k, diagScaleRef (getU ss0 ms.h_ptr cs.L_r) (getU ss0 ms.m_ptr cs.L_r) cs.L_res (getU ss0 (ms.rflEntry cs i) cs.L_r) < 2 ^ (64 * cs.L_u0 - 1))
    {cc : CompRoundCfg} {mc : CompRoundMem} {sc0 : State} {retc : Nat}
    (hcc : cc.Valid) (hmc : mc.Ok regions (demoImage data) cc) (hdescc : mc.DescMatches cc sc0)
    (hretc : 0x1000 + 4 * retc < 2 ^ 64) (hpcc : sc0.pc = pcAt (demoBasePrimal + primalOffCompRoundTri))
    (hrac : sc0.getReg .x1 = pcAt retc) (hx10c : sc0.getReg .x10 = BitVec.ofNat 64 mc.desc_ptr)
    (hcfit : CompRoundFit cc
      (fun i => getS sc0 (mc.dEntry cc i) cc.L_u0)
      (fun i j => getS sc0 (mc.uHiEntry cc i j) cc.L_mu_hi)
      (fun i j => getS sc0 (mc.uLoEntry cc i j) cc.L_mu_lo))
    (hd_pos : ∀ i : Fin cc.k, 0 < getS sc0 (mc.dEntry cc i.val) cc.L_u0)
    (U_hi : Square cc.k) (hU_tri : U_hi.IsUpperTriangular) (hU_diag : ∀ i : Fin cc.k, U_hi i i = 1)
    (hU_hi_eq : ∀ i j : Fin cc.k, i < j →
      U_hi i j = (getS sc0 (mc.uHiEntry cc i.val j.val) cc.L_mu_hi : ℝ) / (2 : ℝ) ^ (64 * cc.w_hi)) :
    (∃ si1 : State, GuardedRunsLe regions (demoImage data) si0 si1 (diagIsqrtTotalCyc ci) (diagIsqrtTotalCyc ci) ∧
      si1.pc = pcAt reti ∧ (∀ r, IsCalleeSaved r → si1.getReg r = si0.getReg r) ∧
      MemExcept si0 si1 (mi.ModRange ci) ∧
      (∀ i < ci.k, getU si1 (mi.rEntry ci i) ci.L_r = Nat.sqrt (getU si0 (mi.dEntry ci i) ci.L_D * 2 ^ (64 * ci.shiftQ)))) ∧
    (∃ sf1 : State, GuardedRunsLe regions (demoImage data) sf0 sf1 (diagFloorTotalCyc cf) (diagFloorTotalCyc cf) ∧
      sf1.pc = pcAt retf ∧ (∀ r, IsCalleeSaved r → sf1.getReg r = sf0.getReg r) ∧
      MemExcept sf0 sf1 (mf.ModRange cf) ∧
      (∀ i < cf.k, getU sf1 (mf.rFlEntry cf i) cf.L_r = max (getU sf0 (mf.rInEntry cf i) cf.L_r) (getU sf0 mf.tau_ptr cf.L_r)) ∧
      (∀ i < cf.k, max (getU sf0 (mf.rInEntry cf i) cf.L_r) (getU sf0 mf.tau_ptr cf.L_r) ≤ getU sf1 mf.m_out_ptr cf.L_r) ∧
      (∃ i₀ < cf.k, getU sf1 mf.m_out_ptr cf.L_r = max (getU sf0 (mf.rInEntry cf i₀) cf.L_r) (getU sf0 mf.tau_ptr cf.L_r))) ∧
    (∃ ss1 : State, GuardedRunsLe regions (demoImage data) ss0 ss1 (diagScaleTotalCyc cs) (diagScaleTotalCyc cs) ∧
      ss1.pc = pcAt rets ∧ (∀ r, IsCalleeSaved r → ss1.getReg r = ss0.getReg r) ∧
      MemExcept ss0 ss1 (ms.ModRange cs) ∧
      (∀ i < cs.k, getS ss1 (ms.dEntry cs i) cs.L_u0 =
        (diagScaleRef (getU ss0 ms.h_ptr cs.L_r) (getU ss0 ms.m_ptr cs.L_r) cs.L_res (getU ss0 (ms.rflEntry cs i) cs.L_r) : Int))) ∧
    (let scale_r : ℝ := (2 : ℝ) ^ (64 * cc.L_res)
     let d_fn := fun i => getS sc0 (mc.dEntry cc i) cc.L_u0
     let uhi_fn := fun i j => getS sc0 (mc.uHiEntry cc i j) cc.L_mu_hi
     let ulo_fn := fun i j => getS sc0 (mc.uLoEntry cc i j) cc.L_mu_lo
     let d_real : Fin cc.k → ℝ := fun i => (d_fn i.val : ℝ) / scale_r
     ∃ sc1 : State, GuardedRunsLe regions (demoImage data) sc0 sc1 (compRoundTotalCyc cc) (compRoundTotalCyc cc) ∧
      sc1.pc = pcAt retc ∧ (∀ r, IsCalleeSaved r → sc1.getReg r = sc0.getReg r) ∧
      MemExcept sc0 sc1 (mc.ModRange cc) ∧
      let Z : IntMatrix cc.k := Matrix.of fun i j => getS sc1 (mc.zEntry cc i.val j.val) cc.L_Z
      let F_round : Square cc.k := Matrix.of fun i j =>
        (-(compRoundENegRef cc d_fn uhi_fn ulo_fn i.val j.val : ℝ) / scale_r) / d_real j
      let E_acc : Square cc.k := castIntMatrix Z - (1 + F_round) * (Matrix.diagonal d_real * U_hi)
      Z.IsUpperTriangular ∧ F_round.IsUpperTriangular ∧
      (∀ i j : Fin cc.k, |F_round i j| ≤ 1 / (2 * d_real j)) ∧
      (∀ i j : Fin cc.k, j ≤ i → E_acc i j = 0) ∧
      (∀ i j : Fin cc.k, i < j →
        |E_acc i j| ≤ 1 / scale_r +
          (1 / 2) * ∑ l ∈ Finset.Ico i.val j.val,
            |(ulo_fn l j.val : ℝ) / (2 : ℝ) ^ (64 * cc.w_lo) -
             (uhi_fn l j.val : ℝ) / (2 : ℝ) ^ (64 * cc.w_hi)|)) :=
  primal_rv64_compress_core_spec (demoImage_slice_primal data)
    (by rw [primalPipelineCode_length]; decide)
    hci hmi hdesci hreti hpci hrai hx10i
    hcf hmf hdescf hretf hpcf hraf hx10f
    hcs hms hdescs hrets hpcs hras hx10s hM_pos hscale_fit
    hcc hmc hdescc hretc hpcc hrac hx10c hcfit hd_pos U_hi hU_tri hU_diag hU_hi_eq

/-- **(b) Primal Drop-In Stages 6–7 (`triBacksubCode → primalLiftVecCode`) inside `demoImage`:** -/
theorem demo_primal_lift_hsvp_transfer {regions : MemoryRegions} {data : List Byte}
    {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t)
    (B Q A_orig : Square t) (U B_red : IntMatrix t)
    (hQ : Qᵀ * Q = 1) (hU : |(U.det : ℝ)| = 1)
    (hfac : B * castIntMatrix U = Q * A_orig) (hBred : castIntMatrix B_red = B * castIntMatrix U)
    (htri_orig : A_orig.IsUpperTriangular) (hpos_orig : ∀ i : Fin t, 0 < A_orig i i)
    {α_sel : ℝ} (hg : prefixGeoMean (fun i => A_orig i i) k ≤ α_sel * prefixGeoMean (fun i => A_orig i i) t)
    (τ : ℝ) (Z : IntMatrix k) (hZ_tri : Z.IsUpperTriangular) (F_tot : Square k)
    {s γ η δ_det : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ_eq : castIntMatrix Z = (1 + F_tot) * (s • diagonalFloor (leading A_orig hkt) τ))
    (hFtri : F_tot.IsUpperTriangular) (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    (havg : (∑ i : Fin k, |F_tot i i|) / (k : ℝ) ≤ δ_det)
    {z_ex : Fin k → ℤ} (hz_ne : z_ex ≠ 0)
    (hshort : l2Norm (castIntMatrix Z *ᵥ realVec z_ex) ≤ γ * rootDet |(castIntMatrix Z).det| k)
    {cb : TriBacksubCfg} {mb : TriBacksubMem} {sb0 : State} {retb : Nat}
    (hcb_k : cb.k = k) (hcb : cb.Valid) (hmb : mb.Ok regions (demoImage data) cb)
    (hdescb : mb.DescMatches cb sb0) (hretb : 0x1000 + 4 * retb < 2 ^ 64)
    (hpcb : sb0.pc = pcAt (demoBasePrimal + primalOffTriBacksub)) (hrab : sb0.getReg .x1 = pcAt retb)
    (hx10b : sb0.getReg .x10 = BitVec.ofNat 64 mb.desc_ptr)
    (hZ_mem : ∀ i : Fin k, ∀ j : Fin k, getS sb0 (mb.zMatEntry cb i.val j.val) cb.L_Z = Z i j)
    (hZ_diag_pos : ∀ i : Fin k, 0 < Z i i)
    (hvZ_mem : ∀ i : Fin k, getS sb0 (mb.vEntry cb i.val) cb.L_v = (Z *ᵥ z_ex) i)
    (hfit_rhs : ∀ i < cb.k, ∀ m' ≤ cb.k - (i + 1),
      let rem := getS sb0 (mb.vEntry cb i) cb.L_v -
        ∑ r ∈ Finset.range m', getS sb0 (mb.zMatEntry cb i (i + 1 + r)) cb.L_Z *
          (if h : i + 1 + r < k then z_ex ⟨i + 1 + r, h⟩ else 0);
      -(2 ^ (64 * cb.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * cb.L_acc - 1) : Int))
    (hz_fit : ∀ i : Fin k, -(2 ^ (64 * cb.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * cb.L_z - 1) : Int))
    {cl : LiftVecCfg} {ml : LiftVecMem} {retl : Nat}
    (hcl_t : cl.t = t) (hcl_k : cl.k = k) (hcl_Lz : cl.L_z = cb.L_z) (hml_z : ml.z_ptr = mb.z_vec_ptr)
    (hcl : cl.Valid) (hml : ml.Ok regions (demoImage data) cl) (hretl : 0x1000 + 4 * retl < 2 ^ 64)
    (hB_disj_b : CompRoundMem.Disj mb.z_vec_ptr (8 * (cb.k * cb.L_z)) ml.b_ptr (8 * (cl.t * cl.t * cl.L_B)))
    (hB_disj_s : CompRoundMem.Disj mb.scratch_ptr (8 * cb.scratchWords) ml.b_ptr (8 * (cl.t * cl.t * cl.L_B)))
    (hdescl_sb0 : ∀ idx < 10, ¬mb.ModRange cb (ml.desc_ptr + 8 * idx))
    (hdescl : ml.DescMatches cl sb0)
    (hB_mem : ∀ r : Fin t, ∀ j : Fin t, getS sb0 (ml.bEntry cl r.val j.val) cl.L_B = B_red r j)
    (hfit_v : ∀ r : Fin t, ∀ m' ≤ k,
      -(2 ^ (64 * cl.L_v - 1) : Int) ≤ (∑ j ∈ Finset.range m', if h : j < k then B_red r ⟨j, lt_of_lt_of_le h hkt⟩ * z_ex ⟨j, h⟩ else 0) ∧
      (∑ j ∈ Finset.range m', if h : j < k then B_red r ⟨j, lt_of_lt_of_le h hkt⟩ * z_ex ⟨j, h⟩ else 0) < (2 ^ (64 * cl.L_v - 1) : Int)) :
    let d := floorFactor (fun i : Fin k => (leading A_orig hkt) i i) τ
    ∃ sb1 : State,
      GuardedRunsLe regions (demoImage data) sb0 sb1 (triBacksubTotalCyc cb) (triBacksubTotalCyc cb) ∧
      sb1.pc = pcAt retb ∧ (∀ r, IsCalleeSaved r → sb1.getReg r = sb0.getReg r) ∧
      MemExcept sb0 sb1 (mb.ModRange cb) ∧
      (∀ i : Fin k, getS sb1 (mb.zVecEntry cb i.val) cb.L_z = z_ex i) ∧
      ∀ sl0 : State, sl0.mem = sb1.mem → sl0.pc = pcAt (demoBasePrimal + primalOffPrimalLift) →
        sl0.getReg .x1 = pcAt retl → sl0.getReg .x10 = BitVec.ofNat 64 ml.desc_ptr →
        ∃ sl1 : State,
          GuardedRunsLe regions (demoImage data) sl0 sl1 (liftVecTotalCyc cl) (liftVecTotalCyc cl) ∧
          sl1.pc = pcAt retl ∧ (∀ r, IsCalleeSaved r → sl1.getReg r = sl0.getReg r) ∧
          MemExcept sl0 sl1 (ml.ModRange cl) ∧
          let w_rv64 : Fin t → ℤ := fun r => getS sl1 (ml.vEntry cl r.val) cl.L_v
          Z.det ≠ 0 ∧
          realVec w_rv64 = B *ᵥ realVec (U *ᵥ padVec hkt z_ex) ∧
          w_rv64 ≠ 0 ∧
          l2Norm (realVec w_rv64) ≤
            ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * α_sel * γ *
              rootDet |B.det| t :=
  primal_rv64_end_to_end_lift_hsvp_transfer (demoImage_slice_primal data)
    (by rw [primalPipelineCode_length]; decide)
    hk0 hkt B Q A_orig U B_red hQ hU hfac hBred htri_orig hpos_orig hg τ Z hZ_tri F_tot
    hs hγ hZ_eq hFtri hF hη havg hz_ne hshort hcb_k hcb hmb hdescb hretb hpcb hrab hx10b
    hZ_mem hZ_diag_pos hvZ_mem hfit_rhs hz_fit hcl_t hcl_k hcl_Lz hml_z hcl hml hretl
    hB_disj_b hB_disj_s hdescl_sb0 hdescl hB_mem hfit_v

/-- Concrete Primal Yukon cycle/space bounds (`k ∈ {16, 64, 256, 1024}`) + combined image size. -/
theorem demo_primal_yukon_metrics :
    primalPipelineCode.length = 1555 ∧ 4 * primalPipelineCode.length = 6220 ∧
    demoProgram.length = 1931 ∧ 4 * demoProgram.length = 7724 ∧
    (primalTotalCycles 16 4 ⟨16, 4, 0, 2⟩ ⟨16, 2⟩ ⟨16, 2, 1, 2⟩
      ⟨16, 1, 1, 2, 1, 2, 1, 4⟩ ⟨16, 1, 1, 1, 3⟩ ⟨16, 16, 1, 1, 2⟩ < 2 ^ 24 ∧
     primalPipelineBytes ⟨16, 4, 0, 2⟩ ⟨16, 2, 1, 2⟩
      ⟨16, 1, 1, 2, 1, 2, 1, 4⟩ ⟨16, 1, 1, 1, 3⟩ ⟨16, 16, 1, 1, 2⟩ < 2 ^ 16 ∧
     primalTotalCycles 64 6 ⟨64, 6, 0, 3⟩ ⟨64, 3⟩ ⟨64, 3, 2, 3⟩
      ⟨64, 1, 2, 2, 1, 2, 1, 5⟩ ⟨64, 1, 2, 2, 5⟩ ⟨64, 64, 1, 2, 4⟩ < 2 ^ 29 ∧
     primalPipelineBytes ⟨64, 6, 0, 3⟩ ⟨64, 3, 2, 3⟩
      ⟨64, 1, 2, 2, 1, 2, 1, 5⟩ ⟨64, 1, 2, 2, 5⟩ ⟨64, 64, 1, 2, 4⟩ < 2 ^ 17 ∧
     primalTotalCycles 256 16 ⟨256, 16, 0, 8⟩ ⟨256, 8⟩ ⟨256, 8, 3, 4⟩
      ⟨256, 1, 3, 5, 4, 5, 4, 10⟩ ⟨256, 1, 4, 4, 9⟩ ⟨256, 256, 2, 4, 8⟩ < 2 ^ 37 ∧
     primalPipelineBytes ⟨256, 16, 0, 8⟩ ⟨256, 8, 3, 4⟩
      ⟨256, 1, 3, 5, 4, 5, 4, 10⟩ ⟨256, 1, 4, 4, 9⟩ ⟨256, 256, 2, 4, 8⟩ < 2 ^ 20 ∧
     primalTotalCycles 1024 59 ⟨1024, 59, 1, 30⟩ ⟨1024, 30⟩ ⟨1024, 30, 10, 14⟩
      ⟨1024, 4, 10, 14, 13, 14, 13, 28⟩ ⟨1024, 4, 14, 14, 29⟩ ⟨1024, 1024, 5, 14, 28⟩ < 2 ^ 45 ∧
     primalPipelineBytes ⟨1024, 59, 1, 30⟩ ⟨1024, 30, 10, 14⟩
      ⟨1024, 4, 10, 14, 13, 14, 13, 28⟩ ⟨1024, 4, 14, 14, 29⟩ ⟨1024, 1024, 5, 14, 28⟩ < 2 ^ 26) :=
  ⟨primalPipelineCode_length, by rw [primalPipelineCode_length],
    demoProgram_length, by rw [demoProgram_length], primal_yukon_metrics⟩

-- =====================================================================
-- Section 4: Composed Primal Basis Compression + Babai Vector Compression
-- =====================================================================

/-- Exact Gram-Schmidt diagonal `r_Z i = Z i i` of an upper-triangular integer basis `Z`. -/
def upperTriGSNorms {k : ℕ} (Z : IntMatrix k) : Fin k → ℝ :=
  fun i => (Z i i : ℝ)

/-- Exact Gram-Schmidt coefficients `μ_Z j i = Z i j / Z i i` of an upper-triangular basis `Z`. -/
noncomputable def upperTriGSMu {k : ℕ} (Z : IntMatrix k) : Fin k → Fin k → ℝ :=
  fun j i => (Z i j : ℝ) / (Z i i : ℝ)

/-- Exact coordinate equivalence: for any upper-triangular `Z` with positive diagonal, Babai's
Gram-Schmidt coordinate `gsCoord` equals the `i`-th entry of `castIntMatrix Z *ᵥ realVec w`. -/
theorem upperTriangular_gsCoord_eq_mulVec {k : ℕ} (Z : IntMatrix k)
    (hZ_tri : Z.IsUpperTriangular) (hZ_pos : ∀ i : Fin k, 0 < Z i i)
    (w : Fin k → ℤ) (i : Fin k) :
    gsCoord (upperTriGSNorms Z) (upperTriGSMu Z) w i = (castIntMatrix Z *ᵥ realVec w) i := by
  have hposR : (0 : ℝ) < (Z i i : ℝ) := Int.cast_pos.mpr (hZ_pos i)
  unfold gsCoord upperTriGSNorms upperTriGSMu
  rw [mul_add, Finset.mul_sum]
  have hsum_gt :
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (Z i i : ℝ) * ((Z i j : ℝ) / (Z i i : ℝ) * (w j : ℝ))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (Z i j : ℝ) * (w j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hposR.ne']
  rw [hsum_gt]
  simp only [Matrix.mulVec, dotProduct, castIntMatrix, Matrix.map_apply, realVec]
  have hsplit : (∑ j : Fin k, (Z i j : ℝ) * (w j : ℝ)) =
      ∑ j ∈ Finset.Ici i, (Z i j : ℝ) * (w j : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
    have hlt : j < i := lt_of_not_ge (Finset.mem_Ici.not.mp hnot)
    rw [hZ_tri hlt, Int.cast_zero, zero_mul]
  rw [hsplit]
  have hIci : Finset.Ici i = insert i (Finset.univ.filter (fun j : Fin k => i < j)) := by
    ext j
    simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      le_iff_eq_or_lt, eq_comm]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin k => i < j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  rw [hIci, Finset.sum_insert hnotmem]

/-- Exact Euclidean-norm equivalence: for any upper-triangular `Z` with positive diagonal,
`gsNorm (upperTriGSNorms Z) (upperTriGSMu Z) w = l2Norm (castIntMatrix Z *ᵥ realVec w)`. -/
theorem upperTriangular_gsNorm_eq_l2Norm {k : ℕ} (Z : IntMatrix k)
    (hZ_tri : Z.IsUpperTriangular) (hZ_pos : ∀ i : Fin k, 0 < Z i i) (w : Fin k → ℤ) :
    gsNorm (upperTriGSNorms Z) (upperTriGSMu Z) w = l2Norm (castIntMatrix Z *ᵥ realVec w) := by
  rw [gsNorm, l2Norm_eq_sqrt]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [upperTriangular_gsCoord_eq_mulVec Z hZ_tri hZ_pos w i]

/-- Exact determinant equivalence: `∏ i, upperTriGSNorms Z i = |(castIntMatrix Z).det|`. -/
theorem upperTriangular_prod_diag_eq_abs_det {k : ℕ} (Z : IntMatrix k)
    (hZ_tri : Z.IsUpperTriangular) (hZ_pos : ∀ i : Fin k, 0 < Z i i) :
    (∏ i : Fin k, upperTriGSNorms Z i) = |(castIntMatrix Z).det| := by
  have htriR : (castIntMatrix Z).IsUpperTriangular := fun i j hij => by
    simp only [castIntMatrix, Matrix.map_apply, hZ_tri hij, Int.cast_zero]
  rw [Matrix.det_of_isUpperTriangular htriR]
  have hprod_pos : 0 < ∏ i : Fin k, (castIntMatrix Z) i i :=
    Finset.prod_pos fun i _ => Int.cast_pos.mpr (hZ_pos i)
  rw [abs_of_pos hprod_pos]
  rfl

/-- Exact single-limb RV64IM memory bridge (`L_z = 1`): `getS s ptr 1 = (rdW s ptr).toInt`. -/
theorem getS_one_eq_rdW_toInt (s : State) (ptr : Nat) :
    getS s ptr 1 = (rdW s ptr).toInt := by
  rw [getS_eq_getU_sub_sign s ptr 1 (by decide), bv64_toInt_eq]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, getU_succ, getU_zero, Nat.zero_add,
    Nat.pow_zero, Nat.mul_one, Nat.mul_one]
  split_ifs <;> rfl

/-- **Pure-Math `(1) + (2)` Composition Theorem (Primal Basis Compression + Babai Compression):**
When a large-bit-length lattice prefix `A_orig` is Primal-compressed (with optional diagonal
flooring `τ`) to a small-bit-length upper-triangular integer basis `Z` satisfying
`castIntMatrix Z = (1 + F_tot) * (s_comp • A_fl)` (`‖F_tot‖ ≤ η < 1`, `|F_tot i i| ≤ η_diag < 1`):
1. **Forward ball inclusion:** Every `w` with `‖A_fl *ᵥ w‖₂ ≤ R_A` lies in `Z`'s Babai ball
   `gsNorm rZ muZ w = ‖Z *ᵥ w‖₂ ≤ (1 + η) * s_comp * R_A`.
2. **Reverse norm transfer:** Every `w` satisfies
   `‖A_orig *ᵥ pad(w)‖₂ ≤ ‖A_fl *ᵥ w‖₂ ≤ gsNorm rZ muZ w / (s_comp * (1 - η))`.
3. **Babai slot-budget stability:** Scaling the Babai parameter `s_Z = s_comp * s_orig` leaves
   the leading entropy term `log₂(s_Z^k / ∏ rZ_i)` invariant up to at most
   `k * log₂(1 / (1 - η_diag))` bits (`< 0.015` bits/coord at `η_diag ≤ 1/100`!). -/
theorem primal_babai_forward_ball_and_det_stability {t k : ℕ} (hkt : k ≤ t)
    (A_orig : Square t) (htri : A_orig.IsUpperTriangular) (hpos : ∀ i : Fin t, 0 < A_orig i i)
    (τ : ℝ) (Z : IntMatrix k) (hZ_tri : Z.IsUpperTriangular) (hZ_pos : ∀ i : Fin k, 0 < Z i i)
    (F_tot : Square k) {s_comp η η_diag : ℝ} (hs : 0 < s_comp)
    (hZ_eq : castIntMatrix Z = (1 + F_tot) * (s_comp • diagonalFloor (leading A_orig hkt) τ))
    (hFtri : F_tot.IsUpperTriangular) (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    (hdiag : ∀ i : Fin k, |F_tot i i| ≤ η_diag) (hηd : η_diag < 1) :
    let A_fl := diagonalFloor (leading A_orig hkt) τ
    (∀ (w : Fin k → ℤ) (R_A : ℝ), l2Norm (A_fl *ᵥ realVec w) ≤ R_A →
      gsNorm (upperTriGSNorms Z) (upperTriGSMu Z) w ≤ (1 + η) * s_comp * R_A) ∧
    (∀ (w : Fin k → ℤ),
      l2Norm (A_orig *ᵥ realVec (padVec hkt w)) ≤
        gsNorm (upperTriGSNorms Z) (upperTriGSMu Z) w / (s_comp * (1 - η))) ∧
    (∀ (s_orig : ℝ), 0 < s_orig →
      Real.logb 2 ((s_comp * s_orig) ^ k / ∏ i : Fin k, upperTriGSNorms Z i) ≤
        Real.logb 2 (s_orig ^ k / |A_fl.det|) + (k : ℝ) * Real.logb 2 (1 / (1 - η_diag))) := by
  intro A_fl
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  have h1mη_pos : 0 < 1 - η := by linarith
  have h1mηd_pos : 0 < 1 - η_diag := by linarith
  have hpre_pos : ∀ i : Fin k, 0 < (leading A_orig hkt) i i := fun i => hpos (Fin.castLE hkt i)
  have hfl_tri : A_fl.IsUpperTriangular :=
    diagonalFloor_isUpperTriangular _ τ (leading_isUpperTriangular A_orig htri hkt)
  have hfl_det_pos : 0 < A_fl.det := by
    rw [Matrix.det_of_isUpperTriangular hfl_tri]
    exact Finset.prod_pos fun i _ => diagonalFloor_diag_pos _ hpre_pos τ i
  have haction_eq : ∀ w : Fin k → ℤ,
      action (castIntMatrix Z) (WithLp.toLp 2 (realVec w)) =
        action (s_comp • A_fl) (WithLp.toLp 2 (realVec w)) +
        action F_tot (action (s_comp • A_fl) (WithLp.toLp 2 (realVec w))) := by
    intro w
    have hmap : action (castIntMatrix Z) =
        (1 + action F_tot) * action (s_comp • A_fl) := by
      rw [hZ_eq]
      simp only [action, map_mul, map_add, map_one, A_fl]
    rw [hmap]
    rfl
  have hnorm_y : ∀ w : Fin k → ℤ,
      ‖action (s_comp • A_fl) (WithLp.toLp 2 (realVec w))‖ = s_comp * l2Norm (A_fl *ᵥ realVec w) := by
    intro w
    rw [← l2Norm_mulVec, Matrix.smul_mulVec, l2Norm, l2Norm]
    have hpi : WithLp.toLp 2 (s_comp • (A_fl *ᵥ realVec w)) =
        s_comp • WithLp.toLp 2 (A_fl *ᵥ realVec w) := rfl
    rw [hpi, norm_smul, Real.norm_of_nonneg hs.le]
  refine ⟨?_, ?_, ?_⟩
  · intro w R_A hRA
    rw [upperTriangular_gsNorm_eq_l2Norm Z hZ_tri hZ_pos w, l2Norm_mulVec, haction_eq w]
    set y := action (s_comp • A_fl) (WithLp.toLp 2 (realVec w))
    have hFy : ‖action F_tot y‖ ≤ η * ‖y‖ :=
      (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg y))
    have htri_y : ‖y + action F_tot y‖ ≤ (1 + η) * ‖y‖ := by
      have := norm_add_le y (action F_tot y); linarith
    have hy_le : ‖y‖ ≤ s_comp * R_A := by
      rw [hnorm_y]; exact mul_le_mul_of_nonneg_left hRA hs.le
    calc ‖y + action F_tot y‖ ≤ (1 + η) * ‖y‖ := htri_y
      _ ≤ (1 + η) * (s_comp * R_A) := mul_le_mul_of_nonneg_left hy_le (by linarith)
      _ = (1 + η) * s_comp * R_A := by ring
  · intro w
    have hlift : l2Norm (A_orig *ᵥ realVec (padVec hkt w)) ≤ l2Norm (A_fl *ᵥ realVec w) := by
      rw [leading_mulVec_pad_norm A_orig htri hkt w]
      exact diagonalScale_lift_norm_int _ (one_le_floorFactor _ τ) (leading A_orig hkt) w
    rw [upperTriangular_gsNorm_eq_l2Norm Z hZ_tri hZ_pos w]
    conv_rhs => rw [l2Norm_mulVec, haction_eq w]
    set y := action (s_comp • A_fl) (WithLp.toLp 2 (realVec w))
    have hFy : ‖action F_tot y‖ ≤ η * ‖y‖ :=
      (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg y))
    have hrev : ‖y‖ - ‖action F_tot y‖ ≤ ‖y + action F_tot y‖ := by
      have := norm_add_le (y + action F_tot y) (-action F_tot y)
      rw [add_neg_cancel_right, norm_neg] at this; linarith
    have h1 : s_comp * (1 - η) * l2Norm (A_orig *ᵥ realVec (padVec hkt w)) ≤ ‖y + action F_tot y‖ := by
      have hy_ge : s_comp * l2Norm (A_orig *ᵥ realVec (padVec hkt w)) ≤ ‖y‖ := by
        rw [hnorm_y]; exact mul_le_mul_of_nonneg_left hlift hs.le
      nlinarith
    rw [le_div_iff₀ (mul_pos hs h1mη_pos)]
    linarith
  · intro s_orig hs_orig
    rw [upperTriangular_prod_diag_eq_abs_det Z hZ_tri hZ_pos]
    have h1F_tri : (1 + F_tot).IsUpperTriangular := fun i j hij => by
      have hne : i ≠ j := ne_of_gt (show j < i from hij)
      simp only [Matrix.add_apply, Matrix.one_apply_ne hne, hFtri hij, add_zero]
    have h1F_det : (1 + F_tot).det = ∏ i : Fin k, (1 + F_tot i i) := by
      rw [Matrix.det_of_isUpperTriangular h1F_tri]
      refine Finset.prod_congr rfl fun i _ => by simp only [Matrix.add_apply, Matrix.one_apply_eq]
    have h1F_ge : (1 - η_diag) ^ k ≤ (1 + F_tot).det := by
      rw [h1F_det]
      have hterm : ∀ i : Fin k, 1 - η_diag ≤ 1 + F_tot i i := fun i => by
        have := (abs_le.mp (hdiag i)).1; linarith
      calc (1 - η_diag) ^ k = ∏ _i : Fin k, (1 - η_diag) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin k, (1 + F_tot i i) :=
            Finset.prod_le_prod₀ (fun _ _ => h1mηd_pos.le) (fun i _ => hterm i)
    have h1F_pos : 0 < (1 + F_tot).det := lt_of_lt_of_le (pow_pos h1mηd_pos k) h1F_ge
    have hdetZ_eq : |(castIntMatrix Z).det| = (1 + F_tot).det * s_comp ^ k * |A_fl.det| := by
      rw [hZ_eq, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_mul,
        abs_of_pos h1F_pos, abs_of_pos (pow_pos hs k), mul_assoc]
    have hdetZ_pos : 0 < |(castIntMatrix Z).det| := by
      rw [hdetZ_eq]; exact mul_pos (mul_pos h1F_pos (pow_pos hs k)) (abs_pos.mpr hfl_det_pos.ne')
    have hdetZ_ge : (1 - η_diag) ^ k * s_comp ^ k * |A_fl.det| ≤ |(castIntMatrix Z).det| := by
      rw [hdetZ_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1F_ge (pow_nonneg hs.le k)) (abs_nonneg _)
    have hfrac_le : (s_comp * s_orig) ^ k / |(castIntMatrix Z).det| ≤
        (s_orig ^ k / |A_fl.det|) * (1 / (1 - η_diag)) ^ k := by
      have hden_pos : 0 < (1 - η_diag) ^ k * s_comp ^ k * |A_fl.det| :=
        mul_pos (mul_pos (pow_pos h1mηd_pos k) (pow_pos hs k)) (abs_pos.mpr hfl_det_pos.ne')
      have h1 : (s_comp * s_orig) ^ k / |(castIntMatrix Z).det| ≤
          (s_comp * s_orig) ^ k / ((1 - η_diag) ^ k * s_comp ^ k * |A_fl.det|) :=
        div_le_div_of_nonneg_left (pow_nonneg (mul_pos hs hs_orig).le k) hden_pos hdetZ_ge
      refine h1.trans_eq ?_
      rw [mul_pow, div_pow, one_pow]
      have hsc_ne : s_comp ^ k ≠ 0 := (pow_pos hs k).ne'
      have hrew : (1 - η_diag) ^ k * s_comp ^ k * |A_fl.det| =
          s_comp ^ k * (|A_fl.det| * (1 - η_diag) ^ k) := by ring
      rw [hrew, mul_div_mul_left _ _ hsc_ne, div_mul_div_comm, mul_one]
    have hlog_le : Real.logb 2 ((s_comp * s_orig) ^ k / |(castIntMatrix Z).det|) ≤
        Real.logb 2 ((s_orig ^ k / |A_fl.det|) * (1 / (1 - η_diag)) ^ k) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos (pow_pos (mul_pos hs hs_orig) k) hdetZ_pos) hfrac_le
    refine hlog_le.trans_eq ?_
    have hp1 : 0 < s_orig ^ k / |A_fl.det| := div_pos (pow_pos hs_orig k) (abs_pos.mpr hfl_det_pos.ne')
    have hp2 : 0 < (1 / (1 - η_diag)) ^ k := pow_pos (div_pos one_pos h1mηd_pos) k
    rw [Real.logb_mul hp1.ne' hp2.ne', Real.logb_pow]

/-- **End-to-End RV64IM Composed `(1) + (2)` Theorem inside `demoImage`:**
Starting from a Primal-compressed size-reduced upper-triangular integer lattice `Z`
(of an arbitrary huge-bit-length lattice `B` with `B * U = Q * A_orig`, `castIntMatrix B_red = B * U`,
and `castIntMatrix Z = (1 + F_tot) * (s_comp • diagonalFloor (leading A_orig hkt) τ)`),
executing inside ONE single `demoImage`:
1. **`babaiInitCode` (`19`)** initializes `BabaiState` directly from `Z`'s GSO data in
   `≤ initCycles k` cycles with exact slot-size bound
   `st.B ≤ log₂(s_Z^k / |(castIntMatrix Z).det|) + ∑ max(0, log₂(Z_{ii}/((c/2)s_Z))) + (log₂ c + 379/126) k`.
2. For EVERY nonzero short vector `w : Fin k → ℤ` in `Z`'s ball `‖Z *ᵥ w‖₂ ≤ c * √k * s_Z`
   (which is HSVP-short `‖Z *ᵥ w‖₂ ≤ γ * rootDet |(castIntMatrix Z).det| k`):
   - **`babaiEncodeCode` (`134`)** packs `w` into canonical zero-padded `PackedVec p` (`a0 = 1`) in
     `≤ encodeCycles k st.B` cycles;
   - **`babaiDecodeCode` (`254`)** recovers `w` losslessly (`a0 = 1`) in `≤ decodeCycles k st.B`
     cycles directly into `ml.z_ptr` (`cl.L_z = 1`, zero intermediate copy!);
   - **`primalLiftVecCode` (`1700`)** lifts `w` in `≤ liftVecTotalCyc cl` cycles to `w_L ∈ L(B) \ {0}`
     satisfying `realVec w_L = B *ᵥ realVec (U *ᵥ padVec hkt w)` and the sharpened Primal HSVP bound! -/
theorem demo_primal_babai_composed_rv64 {regions : MemoryRegions} {data : List Byte}
    {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t) (hk_lt : k < 2 ^ 20)
    -- Primal basis compression parameters (L -> Z)
    (B Q A_orig : Square t) (U B_red : IntMatrix t)
    (hQ : Qᵀ * Q = 1) (hU : |(U.det : ℝ)| = 1)
    (hfac : B * castIntMatrix U = Q * A_orig) (hBred : castIntMatrix B_red = B * castIntMatrix U)
    (htri_orig : A_orig.IsUpperTriangular) (hpos_orig : ∀ i : Fin t, 0 < A_orig i i)
    {α_sel : ℝ} (hg : prefixGeoMean (fun i => A_orig i i) k ≤ α_sel * prefixGeoMean (fun i => A_orig i i) t)
    (τ : ℝ) (Z : IntMatrix k) (hZ_tri : Z.IsUpperTriangular) (hZ_pos : ∀ i : Fin k, 0 < Z i i)
    (F_tot : Square k) {s_comp γ η δ_det : ℝ} (hs_comp : 0 < s_comp) (hγ : 0 ≤ γ)
    (hZ_eq : castIntMatrix Z = (1 + F_tot) * (s_comp • diagonalFloor (leading A_orig hkt) τ))
    (hFtri : F_tot.IsUpperTriangular) (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    (havg : (∑ i : Fin k, |F_tot i i|) / (k : ℝ) ≤ δ_det)
    -- Babai vector compression parameters on compressed basis Z
    {retInit retEnc retDec statePtr muPtr dPtr csSq : Nat}
    {M_Z : Fin k → Fin k → Int} {D_Z : Fin k → Nat} {r_min s_Z c : ℝ} {s0 : State}
    (hretInit : 0x1000 + 4 * retInit < 2 ^ 64)
    (hretEnc : 0x1000 + 4 * retEnc < 2 ^ 64) (hretDec : 0x1000 + 4 * retDec < 2 ^ 64)
    (hStBufW : BufOk regions (demoImage data) statePtr (stateWords k) true)
    (hStBufR : BufOk regions (demoImage data) statePtr (stateWords k) false)
    (hMuBuf : BufOk regions (demoImage data) muPtr (k * k) false)
    (hDBuf : BufOk regions (demoImage data) dPtr k false)
    (hDisjMu : muPtr + 8 * (k * k) ≤ statePtr ∨ statePtr + stateBytes k ≤ muPtr)
    (hDisjD : dPtr + 8 * k ≤ statePtr ∨ statePtr + stateBytes k ≤ dPtr)
    (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hD_mem : ∀ i : Fin k, rdW s0 (dPtr + 8 * i.val) = BitVec.ofNat 64 (D_Z i))
    (hD_bounds : ∀ i : Fin k, 0 < D_Z i ∧ D_Z i < 2 ^ 42)
    (hM_mem : ∀ i j : Fin k, i < j → (rdW s0 (muPtr + 8 * (j.val * k + i.val))).toInt = M_Z j i)
    (hrmin : 0 < r_min) (hrZ : ∀ i : Fin k, r_min ≤ (Z i i : ℝ)) (hsZ : 0 < s_Z) (hc : 0 < c)
    (hratio : ∀ i : Fin k, (D_Z i : ℝ) / (csSq : ℝ) = (Z i i : ℝ) ^ 2 / (c * s_Z) ^ 2)
    (hZ_sr : ∀ j i : Fin k, i < j → |(Z i j : ℝ) / (Z i i : ℝ)| ≤ 1 / 2)
    (hM_Z : ∀ j i : Fin k, i < j →
      |(M_Z j i : ℝ) / (2 : ℝ) ^ 63 - (Z i j : ℝ) / (Z i i : ℝ)| ≤ 1 / (2 : ℝ) ^ 64)
    (hP_suff : (3 / 2 : ℝ) ^ (k - 1) * ((c * Real.sqrt (k : ℝ) * s_Z) / r_min) ≤
      Real.sqrt 5 * (2 : ℝ) ^ 63 / 16)
    (hpc0 : s0.pc = pcAt demoBaseBabaiInit) (hra0 : s0.getReg .x1 = pcAt retInit)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 muPtr)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 dPtr)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 csSq) :
    let st := initParams M_Z D_Z csSq
    let d_fl := floorFactor (fun i : Fin k => (leading A_orig hkt) i i) τ
    (st.B : ℝ) ≤
      Real.logb 2 (s_Z ^ k / |(castIntMatrix Z).det|) +
      (∑ i : Fin k, max 0 (Real.logb 2 ((Z i i : ℝ) / ((c / 2) * s_Z)))) +
      (Real.logb 2 c + 379 / 126) * (k : ℝ) ∧
    ∃ sInit : State,
      GuardedRunsLe regions (demoImage data) s0 sInit (initCycles k) (initCycles k) ∧
      sInit.pc = pcAt retInit ∧ sInit.getReg .x10 = BitVec.ofNat 64 st.B ∧
      MemOnlyIn s0 sInit statePtr (statePtr + stateBytes k) ∧
      StateValid sInit statePtr st ∧
      ∀ (w : Fin k → ℤ), w ≠ 0 →
        l2Norm (castIntMatrix Z *ᵥ realVec w) ≤ c * Real.sqrt (k : ℝ) * s_Z →
        l2Norm (castIntMatrix Z *ᵥ realVec w) ≤ γ * rootDet |(castIntMatrix Z).det| k →
        ∃ p : st.PackedVec, st.encode w = some p ∧
          ∀ {wPtr outPtr retl : Nat} {cl : LiftVecCfg} {ml : LiftVecMem} {sEnc : State},
            cl.t = t → cl.k = k → cl.L_z = 1 → cl.Valid → ml.Ok regions (demoImage data) cl →
            0x1000 + 4 * retl < 2 ^ 64 →
            BufOk regions (demoImage data) wPtr k false →
            BufOk regions (demoImage data) outPtr (wordsPerVec st.B) true →
            BufOk regions (demoImage data) outPtr (wordsPerVec st.B) false →
            BufOk regions (demoImage data) ml.z_ptr k true →
            wPtr + 8 * k < 2 ^ 64 → ml.z_ptr + 8 * k < 2 ^ 64 →
            (outPtr + 8 * wordsPerVec st.B ≤ statePtr ∨ statePtr + stateBytes k ≤ outPtr) →
            (outPtr + 8 * wordsPerVec st.B ≤ wPtr ∨ wPtr + 8 * k ≤ outPtr) →
            (ml.z_ptr + 8 * k ≤ statePtr ∨ statePtr + stateBytes k ≤ ml.z_ptr) →
            (ml.z_ptr + 8 * k ≤ outPtr ∨ outPtr + 8 * wordsPerVec st.B ≤ ml.z_ptr) →
            (∀ i, i < stateWords k → rdW sEnc (statePtr + 8 * i) = rdW sInit (statePtr + 8 * i)) →
            readIntVec sEnc wPtr k = w →
            sEnc.pc = pcAt demoBaseBabaiEnc → sEnc.getReg .x1 = pcAt retEnc →
            sEnc.getReg .x10 = BitVec.ofNat 64 statePtr →
            sEnc.getReg .x11 = BitVec.ofNat 64 wPtr →
            sEnc.getReg .x12 = BitVec.ofNat 64 outPtr →
            ∃ s1 : State,
              GuardedRunsLe regions (demoImage data) sEnc s1 (encodeCycles k st.B) (encodeCycles k st.B) ∧
              s1.pc = pcAt retEnc ∧ s1.getReg .x10 = 1#64 ∧
              MemOnlyIn sEnc s1 outPtr (outPtr + 8 * wordsPerVec st.B) ∧
              PackedMemEq s1 outPtr st.B p ∧
              ∀ (sDec : State),
                (∀ i, i < stateWords k → rdW sDec (statePtr + 8 * i) = rdW s1 (statePtr + 8 * i)) →
                (∀ i, i < wordsPerVec st.B → rdW sDec (outPtr + 8 * i) = rdW s1 (outPtr + 8 * i)) →
                sDec.pc = pcAt demoBaseBabaiDec → sDec.getReg .x1 = pcAt retDec →
                sDec.getReg .x10 = BitVec.ofNat 64 statePtr →
                sDec.getReg .x11 = BitVec.ofNat 64 outPtr →
                sDec.getReg .x12 = BitVec.ofNat 64 ml.z_ptr →
                ∃ s2 : State,
                  GuardedRunsLe regions (demoImage data) sDec s2 (decodeCycles k st.B) (decodeCycles k st.B) ∧
                  s2.pc = pcAt retDec ∧ s2.getReg .x10 = 1#64 ∧
                  MemOnlyIn sDec s2 ml.z_ptr (ml.z_ptr + 8 * k) ∧
                  readIntVec s2 ml.z_ptr k = w ∧
                  ∀ (sl0 : State),
                    sl0.mem = s2.mem → ml.DescMatches cl sl0 →
                    (∀ r : Fin t, ∀ j : Fin t, getS sl0 (ml.bEntry cl r.val j.val) cl.L_B = B_red r j) →
                    (∀ r : Fin t, ∀ m' ≤ k,
                      -(2 ^ (64 * cl.L_v - 1) : Int) ≤ (∑ j ∈ Finset.range m', if h : j < k then B_red r ⟨j, lt_of_lt_of_le h hkt⟩ * w ⟨j, h⟩ else 0) ∧
                      (∑ j ∈ Finset.range m', if h : j < k then B_red r ⟨j, lt_of_lt_of_le h hkt⟩ * w ⟨j, h⟩ else 0) < (2 ^ (64 * cl.L_v - 1) : Int)) →
                    sl0.pc = pcAt (demoBasePrimal + primalOffPrimalLift) →
                    sl0.getReg .x1 = pcAt retl →
                    sl0.getReg .x10 = BitVec.ofNat 64 ml.desc_ptr →
                    ∃ sl1 : State,
                      GuardedRunsLe regions (demoImage data) sl0 sl1 (liftVecTotalCyc cl) (liftVecTotalCyc cl) ∧
                      sl1.pc = pcAt retl ∧ (∀ r, IsCalleeSaved r → sl1.getReg r = sl0.getReg r) ∧
                      MemExcept sl0 sl1 (ml.ModRange cl) ∧
                      let w_L : Fin t → ℤ := fun r => getS sl1 (ml.vEntry cl r.val) cl.L_v
                      Z.det ≠ 0 ∧
                      realVec w_L = B *ᵥ realVec (U *ᵥ padVec hkt w) ∧
                      w_L ≠ 0 ∧
                      l2Norm (realVec w_L) ≤
                        ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d_fl i) k * α_sel * γ *
                          rootDet |B.det| t := by
  dsimp only
  obtain ⟨hB_formula, sInit, rInit, hpcInit, ha0Init, hmoInit, _, hsvInit, hball⟩ :=
    demo_babai_ball_nonoverflow (regions := regions) (data := data)
      (r := upperTriGSNorms Z) (mu := upperTriGSMu Z) (r_min := r_min) (s := s_Z) (c := c)
      hretInit hretEnc hretDec hStBufW hStBufR hMuBuf hDBuf hDisjMu hDisjD
      hk0 hk_lt hcs0 hcs_lt hD_mem hD_bounds hM_mem hrmin hrZ hsZ hc hratio hZ_sr hM_Z hP_suff
      hpc0 hra0 hx10 hx11 hx12 hx13 hx14
  rw [upperTriangular_prod_diag_eq_abs_det Z hZ_tri hZ_pos] at hB_formula
  refine ⟨hB_formula, sInit, rInit, hpcInit, ha0Init, hmoInit, hsvInit, ?_⟩
  intro w hw_ne hw_ball hw_hsvp
  have hgs_ball : gsNorm (upperTriGSNorms Z) (upperTriGSMu Z) w ≤ c * Real.sqrt (k : ℝ) * s_Z := by
    rwa [upperTriangular_gsNorm_eq_l2Norm Z hZ_tri hZ_pos w]
  obtain ⟨p, hp, hEncRun⟩ := hball w hgs_ball
  obtain ⟨hZdet, hBne, hBnorm⟩ :=
    primal_hsvp_transfer_approx_prefix_upperTriangular_of_qr hk0 hkt B Q A_orig U hQ hU hfac
      htri_orig hpos_orig hg (floorFactor (fun i : Fin k => (leading A_orig hkt) i i) τ)
      (one_le_floorFactor _ τ) Z F_tot hs_comp hγ hZ_eq hFtri hF hη havg hw_ne hw_hsvp
  refine ⟨p, hp, ?_⟩
  intro wPtr outPtr retl cl ml sEnc hcl_t hcl_k hcl_Lz hcl hml hretl hWBuf hOutBufW hOutBufR
    hZOutBuf hwEnd hzEnd hD1 hD2 hD3 hD4 hmemSt hw_mem hpcEnc hraEnc hx10E hx11E hx12E
  obtain ⟨s1, r1, hpc1, ha0_1, hmo1, hpack1, hDecRun⟩ :=
    hEncRun wPtr outPtr ml.z_ptr sEnc hWBuf hOutBufW hOutBufR hZOutBuf hwEnd hzEnd
      hD1 hD2 hD3 hD4 hmemSt hw_mem hpcEnc hraEnc hx10E hx11E hx12E
  refine ⟨s1, r1, hpc1, ha0_1, hmo1, hpack1, ?_⟩
  intro sDec hmemSt1 hmemPack1 hpcDec hraDec hx10D hx11D hx12D
  obtain ⟨s2, r2, hpc2, ha0_2, hmo2, hw_rec⟩ :=
    hDecRun sDec hmemSt1 hmemPack1 hpcDec hraDec hx10D hx11D hx12D
  refine ⟨s2, r2, hpc2, ha0_2, hmo2, hw_rec, ?_⟩
  intro sl0 hmem_sl0 hdescl hB_mem hfit_v hpcl hral hx10l
  have hz_sl0 : ∀ j : Fin k, getS sl0 (ml.zEntry cl j.val) cl.L_z = w j := fun j => by
    have h1 : ml.zEntry cl j.val = ml.z_ptr + 8 * j.val := by
      unfold LiftVecMem.zEntry; rw [hcl_Lz, Nat.mul_one]
    rw [h1, hcl_Lz, getS_one_eq_rdW_toInt]
    have h2 : rdW sl0 (ml.z_ptr + 8 * j.val) = rdW s2 (ml.z_ptr + 8 * j.val) := by
      unfold rdW MachineState.getMem; rw [hmem_sl0]
    rw [h2]
    exact congrFun hw_rec j
  have hfit_v' : ∀ r < cl.t, ∀ m' ≤ cl.k,
      -(2 ^ (64 * cl.L_v - 1) : Int) ≤ (∑ j ∈ Finset.range m', getS sl0 (ml.bEntry cl r j) cl.L_B * getS sl0 (ml.zEntry cl j) cl.L_z) ∧
      (∑ j ∈ Finset.range m', getS sl0 (ml.bEntry cl r j) cl.L_B * getS sl0 (ml.zEntry cl j) cl.L_z) < (2 ^ (64 * cl.L_v - 1) : Int) := by
    intro r hr m' hm'
    have hrt : r < t := by omega
    have hsum : (∑ j ∈ Finset.range m', getS sl0 (ml.bEntry cl r j) cl.L_B * getS sl0 (ml.zEntry cl j) cl.L_z) =
        ∑ j ∈ Finset.range m', (if h : j < k then B_red ⟨r, hrt⟩ ⟨j, lt_of_lt_of_le h hkt⟩ * w ⟨j, h⟩ else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := by have := Finset.mem_range.mp hj; omega
      rw [dite_eq_left hjk, hB_mem ⟨r, hrt⟩ ⟨j, lt_of_lt_of_le hjk hkt⟩, hz_sl0 ⟨j, hjk⟩]
    rw [hsum]; exact hfit_v ⟨r, hrt⟩ m' (by omega)
  have hsl_lift := primalSlice_primalLift (demoImage_slice_primal data)
  obtain ⟨sl1, rl1, hpl1, hcsl1, hmeml1, hvl1⟩ :=
    primalLiftVec_spec hsl_lift hcl hml hdescl
      (by rw [primalLiftVecCode_length]; decide) hretl hpcl hral hx10l hfit_v'
  have hwL_eq : realVec (fun r : Fin t => getS sl1 (ml.vEntry cl r.val) cl.L_v) =
      B *ᵥ realVec (U *ᵥ padVec hkt w) := by
    have h1 : realVec (fun r : Fin t => getS sl1 (ml.vEntry cl r.val) cl.L_v) =
        castIntMatrix B_red *ᵥ realVec (padVec hkt w) := by
      refine primalLiftVec_eq_mulVec_pad hkt B_red w _ fun r => ?_
      rw [hvl1 r.val (by omega), hcl_k]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [dite_eq_left hjk, hB_mem r ⟨j, lt_of_lt_of_le hjk hkt⟩, hz_sl0 ⟨j, hjk⟩]
    rw [h1, hBred, ← Matrix.mulVec_mulVec, ← castIntMatrix_mulVec]
  refine ⟨sl1, rl1, hpl1, hcsl1, hmeml1, hZdet, hwL_eq, ?_, by rw [hwL_eq]; exact hBnorm⟩
  intro hw0; apply hBne
  rw [← hwL_eq, hw0]; ext i; simp only [realVec, Pi.zero_apply, Int.cast_zero]

end Compressor.Integration
