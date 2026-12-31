import Submission.Compressor.Integration.DropInDemo
import Submission.Compressor.Dual.Contract

/-!
# Full 3-Compressor Drop-In Integration (`Compressor.Integration.DropInDual`)

Extends `Compressor.Integration.DropInDemo` by splicing ALL THREE verified, 100%-relocatable
RV64IM compressor libraries — **Babai (`357` instrs)**, **Primal (`1,555` instrs)**, and
**Dual Mode A + Mode B + Mode C (`1,198 + 1,414 + 142 = 2,754` instrs)** — together with
the executable Yukon `demoCallerStub` (`19` instrs) into a **SINGLE combined `Riscv.Image`**
(`fullSuiteProgram` / `fullSuiteImage`, **4,685 instructions = 18,740 bytes**) with **ZERO edits**
to any compressor library!

Provides:
1. **Unified Relocatable Combinators (`dualSuiteCode`, `fullCompressorsCode`, `FullSuiteSlices`):**
   - `FullSuiteSlices.ofBundle` & `FullSuiteSlices.of_embed`: one-line drop-in `SliceAt`
     discharge for ANY host program `pre ++ fullCompressorsCode ++ suf` at arbitrary `base` PC.
2. **Single Combined 4,685-Instruction `Riscv.Image` (`fullSuiteImage`):**
   - Preserves `demoProgram` (caller stub + Babai + Primal) at identical PCs `0..1930`,
     while placing Dual Mode A at `1931` (`0x2e2c`), Dual Mode B at `3129` (`0x40e4`),
     and Dual Mode C at `4543` (`0x56fc`).
   - `fullSuite_shared_compRound_dedup`: proves Mode A and Mode B can share Primal's single
     `compRoundTriCode` at offset `959`, saving `2 × 365 = 730` instructions (`2,920` bytes)
     in deduplicated Yukon deployments (`15,744` bytes total library code).
3. **Zero-Boilerplate Drop-In Instantiations inside `fullSuiteImage`:**
   - Babai (`fullSuite_babai_roundtrip`), Primal (`fullSuite_primal_prefix_select`),
   - Dual Suffix Selection + Capping (`fullSuite_dual_select_and_cap`),
   - Dual Mode A (`fullSuite_dual_modeA_prep`, `fullSuite_dual_modeA_transfer`,
     `fullSuite_dual_modeA_matvec_transfer`),
   - Dual Mode B (`fullSuite_dual_modeB_wtu_scale`, `fullSuite_dual_modeB_transfer`),
   - Dual Mode C (`fullSuite_dual_modeC_trichotomy`, `fullSuite_dual_modeC_simultaneous`),
   - Unified Suite Metrics (`fullSuite_metrics`).
-/

namespace Compressor.Integration

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Dual
open scoped Matrix

-- =====================================================================
-- Section 1: Unified All-3-Compressors Bundle & Relocatable `FullSuiteSlices`
-- =====================================================================

/-- Contiguous relocatable Dual suite (`Mode A` + `Mode B` + `Mode C`, 2,754 instrs). -/
def dualSuiteCode : List Instruction :=
  modeACodeBundle ++ modeBCodeBundle ++ modeCSelectCode

def dualOffModeA : Nat := 0
def dualOffModeB : Nat := 1198
def dualOffModeC : Nat := 2612

theorem dualSuiteCode_length : dualSuiteCode.length = 2754 := by
  unfold dualSuiteCode
  simp only [List.length_append, modeACodeBundle_length, modeBCodeBundle_length,
    modeCSelectCode_length]

theorem dualSuiteCode_encodable : dualSuiteCode.all isEncodable = true := by
  unfold dualSuiteCode
  simp only [List.all_append, modeACodeBundle_encodable, modeBCodeBundle_encodable,
    modeCSelectCode_encodable, Bool.and_self]

/-- Contiguous relocatable all-3-compressors library bundle
(`Babai` 357 + `Primal` 1,555 + `Dual` 2,754 = **4,666 instructions = 18,664 bytes**). -/
def fullCompressorsCode : List Instruction :=
  babaiPrimalBundleCode ++ dualSuiteCode

def fcOffBabaiPrimal : Nat := 0
def fcOffModeA       : Nat := 1912
def fcOffModeB       : Nat := 3110
def fcOffModeC       : Nat := 4524

theorem fullCompressorsCode_length : fullCompressorsCode.length = 4666 := by
  unfold fullCompressorsCode
  simp only [List.length_append, babaiPrimalBundleCode_length, dualSuiteCode_length]

theorem fullCompressorsCode_encodable : fullCompressorsCode.all isEncodable = true := by
  unfold fullCompressorsCode
  simp only [List.all_append, babaiPrimalBundleCode_encodable, dualSuiteCode_encodable,
    Bool.and_self]

/-- Complete relocatable `SliceAt` bundle for ALL THREE compressors
(Babai, Primal 7-stage, Dual Mode A, Dual Mode B, Dual Mode C) placed at arbitrary `base`. -/
structure FullSuiteSlices (image : Image) (base : Nat) : Prop where
  bp      : BabaiPrimalSlices image base
  modeA   : ModeASlices image (ModeABases.fromBundle (base + fcOffModeA))
  modeB   : ModeBSlices image (ModeBBases.fromBundle (base + fcOffModeB))
  slModeC : SliceAt image (base + fcOffModeC) modeCSelectCode

/-- Extract all 3 compressor slice maps from a single `SliceAt image base fullCompressorsCode`. -/
theorem FullSuiteSlices.ofBundle {image : Image} {base : Nat}
    (h : SliceAt image base fullCompressorsCode) :
    FullSuiteSlices image base := by
  have hBP : SliceAt image base babaiPrimalBundleCode := h.left
  have hD : SliceAt image (base + babaiPrimalBundleCode.length) dualSuiteCode := h.right
  rw [babaiPrimalBundleCode_length] at hD
  have hA : SliceAt image (base + fcOffModeA) modeACodeBundle := hD.left.left
  have hB : SliceAt image (base + fcOffModeA + modeACodeBundle.length) modeBCodeBundle :=
    hD.left.right
  have hC : SliceAt image (base + fcOffModeA + (modeACodeBundle ++ modeBCodeBundle).length)
      modeCSelectCode := hD.right
  rw [modeACodeBundle_length, Nat.add_assoc] at hB
  rw [List.length_append, modeACodeBundle_length, modeBCodeBundle_length, Nat.add_assoc] at hC
  exact ⟨BabaiPrimalSlices.ofBundle hBP, ModeASlices.ofBundle hA, ModeBSlices.ofBundle hB, hC⟩

/-- **One-Line Universal All-3-Compressors Drop-In Theorem:**
Any host Yukon program `pre ++ fullCompressorsCode ++ suf` automatically discharges
`FullSuiteSlices` at instruction offset `pre.length` with zero edits to any compressor! -/
theorem FullSuiteSlices.of_embed {data : List Byte} {pre suf : List Instruction}
    (hbound : (pre ++ fullCompressorsCode ++ suf).length ≤ 2 ^ 40)
    (hpre : pre.all isEncodable = true) (hsuf : suf.all isEncodable = true) :
    FullSuiteSlices { code := encodeProgram (pre ++ fullCompressorsCode ++ suf), data := data }
      pre.length :=
  FullSuiteSlices.ofBundle (sliceAt_embed hbound hpre fullCompressorsCode_encodable hsuf)

-- =====================================================================
-- Section 2: Single Unified 4,685-Instruction `Riscv.Image` (`fullSuiteImage`)
-- =====================================================================

def fullBaseCompressors : Nat := 19
def fullBaseBabaiInit   : Nat := 19
def fullBaseBabaiEnc    : Nat := 134
def fullBaseBabaiDec    : Nat := 254
def fullBasePrimal      : Nat := 376
def fullBaseDualModeA   : Nat := 1931
def fullBaseDualModeB   : Nat := 3129
def fullBaseDualModeC   : Nat := 4543

/-- Single unified RV64IM program containing:
- `demoCallerStub` (19 instrs, `0..18`, `0x1000..0x1048`),
- `babaiBundleCode` (357 instrs, `19..375`, `0x104c..0x15dc`),
- `primalPipelineCode` (1,555 instrs, `376..1930`, `0x15e0..0x2e28`),
- `modeACodeBundle` (1,198 instrs, `1931..3128`, `0x2e2c..0x40e0`),
- `modeBCodeBundle` (1,414 instrs, `3129..4542`, `0x40e4..0x56f8`),
- `modeCSelectCode` (142 instrs, `4543..4684`, `0x56fc..0x5930`).
Total: **4,685 instructions = 18,740 bytes**. -/
def fullSuiteProgram : List Instruction :=
  demoProgram ++ dualSuiteCode

theorem fullSuiteProgram_length : fullSuiteProgram.length = 4685 := by
  unfold fullSuiteProgram
  simp only [List.length_append, demoProgram_length, dualSuiteCode_length]

theorem fullSuiteProgram_encodable : fullSuiteProgram.all isEncodable = true := by
  unfold fullSuiteProgram
  simp only [List.all_append, demoProgram_encodable, dualSuiteCode_encodable, Bool.and_self]

/-- Single assembled `Riscv.Image` hosting ALL THREE verified compressors + caller stub. -/
def fullSuiteImage (data : List Byte := []) : Image :=
  { code := encodeProgram fullSuiteProgram, data := data }

theorem fullSuiteImage_slice_full (data : List Byte) :
    SliceAt (fullSuiteImage data) 0 fullSuiteProgram :=
  sliceAt_of_encodeProgram (data := data) (by rw [fullSuiteProgram_length]; decide)
    fullSuiteProgram_encodable

/-- `demoProgram` (caller stub + Babai + Primal) sits untouched at identical PCs `0..1930`
inside `fullSuiteImage`. -/
theorem fullSuiteImage_slice_demoProgram (data : List Byte) :
    SliceAt (fullSuiteImage data) 0 demoProgram :=
  (fullSuiteImage_slice_full data).left

theorem fullSuiteImage_slices (data : List Byte) :
    FullSuiteSlices (fullSuiteImage data) fullBaseCompressors := by
  have hfull : SliceAt (fullSuiteImage data) 0 (demoCallerStub ++ fullCompressorsCode) := by
    have h := fullSuiteImage_slice_full data
    unfold fullSuiteProgram demoProgram at h
    unfold fullCompressorsCode
    rwa [List.append_assoc] at h
  have hright := hfull.right
  rw [Nat.zero_add, demoCallerStub_length] at hright
  exact FullSuiteSlices.ofBundle hright

theorem fullSuiteImage_slice_babaiPrimal (data : List Byte) :
    BabaiPrimalSlices (fullSuiteImage data) fullBaseCompressors :=
  (fullSuiteImage_slices data).bp

theorem fullSuiteImage_slice_modeA (data : List Byte) :
    ModeASlices (fullSuiteImage data) (ModeABases.fromBundle fullBaseDualModeA) :=
  (fullSuiteImage_slices data).modeA

theorem fullSuiteImage_slice_modeB (data : List Byte) :
    ModeBSlices (fullSuiteImage data) (ModeBBases.fromBundle fullBaseDualModeB) :=
  (fullSuiteImage_slices data).modeB

theorem fullSuiteImage_slice_modeC (data : List Byte) :
    SliceAt (fullSuiteImage data) fullBaseDualModeC modeCSelectCode :=
  (fullSuiteImage_slices data).slModeC

/-- **Cross-Compressor Shared `compRoundTriCode` Deduplication Proof:**
Inside `fullSuiteImage`, BOTH Dual Mode A and Dual Mode B can point their `bCR` slot directly
at Primal's single shared `compRoundTriCode` at instruction index `959` (`376 + 583`),
saving `2 × 365 = 730` instructions (`2,920` bytes) in deduplicated Yukon deployments! -/
theorem fullSuite_shared_compRound_dedup (data : List Byte) :
    let sharedCR := fullBasePrimal + Compressor.Primal.primalOffCompRoundTri
    ModeASlices (fullSuiteImage data)
      { ModeABases.fromBundle fullBaseDualModeA with bCR := sharedCR } ∧
    ModeBSlices (fullSuiteImage data)
      { ModeBBases.fromBundle fullBaseDualModeB with bCR := sharedCR } := by
  have hA := fullSuiteImage_slice_modeA data
  have hB := fullSuiteImage_slice_modeB data
  have hCR : SliceAt (fullSuiteImage data)
      (fullBasePrimal + Compressor.Primal.primalOffCompRoundTri)
      Compressor.Primal.compRoundTriCode :=
    Compressor.Primal.primalSlice_compRoundTri (fullSuiteImage_slice_babaiPrimal data).slPrimal
  exact ⟨{ hA with slCR := hCR }, { hB with slCR := hCR }⟩

-- =====================================================================
-- Section 3: Zero-Boilerplate Drop-In Contracts inside `fullSuiteImage`
-- =====================================================================

/-- **Babai Drop-In Roundtrip inside `fullSuiteImage` (`134` / `254`):** -/
theorem fullSuite_babai_roundtrip {regions : MemoryRegions} {data : List Byte}
    {retEnc retDec statePtr wPtr outPtr wOutPtr d : Nat}
    {st : Compressor.Babai.Babai2MParams d} {w : Fin d → Int} {p : st.PackedVec} {s0 : State}
    (hretEnc : 0x1000 + 4 * retEnc < 2 ^ 64) (hretDec : 0x1000 + 4 * retDec < 2 ^ 64)
    (hStBuf : BufOk regions (fullSuiteImage data) statePtr (Compressor.Babai.stateWords d) false)
    (hWBuf : BufOk regions (fullSuiteImage data) wPtr d false)
    (hOutBufW : BufOk regions (fullSuiteImage data) outPtr (Compressor.Babai.wordsPerVec st.B) true)
    (hOutBufR : BufOk regions (fullSuiteImage data) outPtr (Compressor.Babai.wordsPerVec st.B) false)
    (hWOutBuf : BufOk regions (fullSuiteImage data) wOutPtr d true)
    (hwEnd_lt : wPtr + 8 * d < 2 ^ 64) (hwOutEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hDisjEncSt : outPtr + 8 * Compressor.Babai.wordsPerVec st.B ≤ statePtr ∨
      statePtr + Compressor.Babai.stateBytes d ≤ outPtr)
    (hDisjEncW : outPtr + 8 * Compressor.Babai.wordsPerVec st.B ≤ wPtr ∨ wPtr + 8 * d ≤ outPtr)
    (hDisjDecSt : wOutPtr + 8 * d ≤ statePtr ∨ statePtr + Compressor.Babai.stateBytes d ≤ wOutPtr)
    (hDisjDecPack : wOutPtr + 8 * d ≤ outPtr ∨ outPtr + 8 * Compressor.Babai.wordsPerVec st.B ≤ wOutPtr)
    (hsv : Compressor.Babai.StateValid s0 statePtr st)
    (hw_mem : Compressor.Babai.readIntVec s0 wPtr d = w)
    (hsafe : Compressor.Babai.Tier1Safe st w) (henc : st.encode w = some p)
    (hpcEnc : s0.pc = pcAt fullBaseBabaiEnc) (hraEnc : s0.getReg .x1 = pcAt retEnc)
    (hx10Enc : s0.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11Enc : s0.getReg .x11 = BitVec.ofNat 64 wPtr)
    (hx12Enc : s0.getReg .x12 = BitVec.ofNat 64 outPtr) :
    ∃ s1 : State,
      GuardedRunsLe regions (fullSuiteImage data) s0 s1
        (Compressor.Babai.encodeCycles d st.B) (Compressor.Babai.encodeCycles d st.B) ∧
      GuardedRunsLe regions (fullSuiteImage data) s0 s1
        (Compressor.Babai.encodeCyclesTight d st.B (∑ k, (st.ps k).shift))
        (Compressor.Babai.encodeCyclesTight d st.B (∑ k, (st.ps k).shift)) ∧
      s1.pc = pcAt retEnc ∧ s1.getReg .x10 = 1#64 ∧
      MemOnlyIn s0 s1 outPtr (outPtr + 8 * Compressor.Babai.wordsPerVec st.B) ∧
      (∀ reg, Compressor.Babai.IsBabaiSaved reg → s1.getReg reg = s0.getReg reg) ∧
      Compressor.Babai.PackedMemEq s1 outPtr st.B p ∧
      ∀ (sDec : State),
        (∀ i, i < Compressor.Babai.stateWords d → rdW sDec (statePtr + 8 * i) = rdW s1 (statePtr + 8 * i)) →
        (∀ i, i < Compressor.Babai.wordsPerVec st.B → rdW sDec (outPtr + 8 * i) = rdW s1 (outPtr + 8 * i)) →
        sDec.pc = pcAt fullBaseBabaiDec → sDec.getReg .x1 = pcAt retDec →
        sDec.getReg .x10 = BitVec.ofNat 64 statePtr →
        sDec.getReg .x11 = BitVec.ofNat 64 outPtr →
        sDec.getReg .x12 = BitVec.ofNat 64 wOutPtr →
        ∃ s2 : State,
          GuardedRunsLe regions (fullSuiteImage data) sDec s2
            (Compressor.Babai.decodeCycles d st.B) (Compressor.Babai.decodeCycles d st.B) ∧
          GuardedRunsLe regions (fullSuiteImage data) sDec s2
            (Compressor.Babai.decodeCyclesTight d st.B (∑ k, (st.ps k).shift))
            (Compressor.Babai.decodeCyclesTight d st.B (∑ k, (st.ps k).shift)) ∧
          s2.pc = pcAt retDec ∧ s2.getReg .x10 = 1#64 ∧
          MemOnlyIn sDec s2 wOutPtr (wOutPtr + 8 * d) ∧
          (∀ reg, Compressor.Babai.IsBabaiSaved reg → s2.getReg reg = sDec.getReg reg) ∧
          Compressor.Babai.readIntVec s2 wOutPtr d = w :=
  Compressor.Babai.rv64_babai_roundtrip
    (fullSuiteImage_slice_babaiPrimal data).slBabaiEnc
    (fullSuiteImage_slice_babaiPrimal data).slBabaiDec
    hretEnc hretDec hStBuf hWBuf hOutBufW hOutBufR hWOutBuf hwEnd_lt hwOutEnd_lt
    hDisjEncSt hDisjEncW hDisjDecSt hDisjDecPack hsv hw_mem hsafe henc
    hpcEnc hraEnc hx10Enc hx11Enc hx12Enc

/-- **Primal Drop-In Prefix Selection inside `fullSuiteImage` (`376`):** -/
theorem fullSuite_primal_prefix_select {regions : MemoryRegions} {data : List Byte}
    {D_ptr t L_D ret1 : Nat} {s0 : State}
    (hD_buf : BufOk regions (fullSuiteImage data) D_ptr (t * L_D) false)
    (ht_pos : 1 ≤ t) (ht_le : t ≤ 2048) (hLD_pos : 0 < L_D) (hLD_le : L_D ≤ 2048)
    (hD_pos : ∀ i, i < t → 0 < getU s0 (D_ptr + 8 * (i * L_D)) L_D)
    (hret1 : 0x1000 + 4 * ret1 < 2 ^ 64)
    (hpc0 : s0.pc = pcAt (fullBasePrimal + Compressor.Primal.primalOffPrefixSelect))
    (hra0 : s0.getReg .x1 = pcAt ret1) (hx10_0 : s0.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11_0 : s0.getReg .x11 = BitVec.ofNat 64 t) (hx12_0 : s0.getReg .x12 = BitVec.ofNat 64 L_D)
    (A_orig : Compressor.Primal.Square t) (hpos_orig : ∀ i : Fin t, 0 < A_orig i i)
    {P : ℕ} {ε_D : ℝ} (hε0 : 0 ≤ ε_D) (hε1 : ε_D < 1)
    (hD_lo : ∀ i : Fin t, (1 - ε_D) * (A_orig i i) ^ 2 ≤ (getU s0 (D_ptr + 8 * (i.val * L_D)) L_D : ℝ) / (2 : ℝ) ^ P)
    (hD_hi : ∀ i : Fin t, (getU s0 (D_ptr + 8 * (i.val * L_D)) L_D : ℝ) / (2 : ℝ) ^ P ≤ (1 + ε_D) * (A_orig i i) ^ 2) :
    let logs := fun i => Compressor.Primal.intLog2BinSq (getU s0 (D_ptr + 8 * (i * L_D)) L_D) 24
    let k := Compressor.Primal.prefixSelectRef logs t
    ∃ s1 : State,
      GuardedRunsLe regions (fullSuiteImage data) s0 s1
        (10 + t * (555 + 6 * L_D)) (Compressor.Primal.prefixSelectTotalCyc t L_D) ∧
      s1.pc = pcAt ret1 ∧ s1.mem = s0.mem ∧
      (∀ r, IsCalleeSaved r → s1.getReg r = s0.getReg r) ∧
      s1.getReg .x10 = BitVec.ofNat 64 k ∧ 1 ≤ k ∧ k ≤ t ∧
      (∀ j, 1 ≤ j → j ≤ t →
        Compressor.Primal.prefixGeoMean (fun i => A_orig i i) k ≤
          (2 : ℝ) ^ (((1 : ℝ) / (2 : ℝ) ^ 24 + 1 / (2 : ℝ) ^ 60) / 2) *
            Real.sqrt ((1 + ε_D) / (1 - ε_D)) * Compressor.Primal.prefixGeoMean (fun i => A_orig i i) j) :=
  Compressor.Primal.primal_rv64_prefix_select_contract
    (fullSuiteImage_slice_babaiPrimal data).slPrimal hD_buf ht_pos ht_le hLD_pos hLD_le
    hD_pos hret1 hpc0 hra0 hx10_0 hx11_0 hx12_0 A_orig hpos_orig hε0 hε1 hD_lo hD_hi

/-- **Dual Suffix Selection + Spread Transfer + Optional Dual Capping inside `fullSuiteImage`:** -/
theorem fullSuite_dual_select_and_cap {regions : MemoryRegions} {data : List Byte}
    {D_ptr L t logBuf regSave retSel : Nat} {s : State}
    (hD : BufOk regions (fullSuiteImage data) D_ptr (t * L) false)
    (hlog : BufOk regions (fullSuiteImage data) logBuf t true)
    (hsave : BufOk regions (fullSuiteImage data) regSave 8 true)
    (hdisj_DL : D_ptr + 8 * (t * L) ≤ logBuf ∨ logBuf + 8 * t ≤ D_ptr)
    (hdisj_DS : D_ptr + 8 * (t * L) ≤ regSave ∨ regSave + 64 ≤ D_ptr)
    (hdisj_LS : logBuf + 8 * t ≤ regSave ∨ regSave + 64 ≤ logBuf)
    (htpos : 0 < t) (hL : L < 2 ^ 28) (ht : t < 2 ^ 20)
    (hprod_lt : t * t * (64 * L * 2 ^ 24) < 2 ^ 64)
    (hDpos : ∀ i, i < t → 0 < getU s (D_ptr + 8 * L * i) L)
    (hretSel : 0x1000 + 4 * retSel < 2 ^ 64)
    (hpc : s.pc = pcAt (fullBaseDualModeA + modeAOffSel)) (hra : s.getReg .x1 = pcAt retSel)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 logBuf)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 regSave)
    (P : Nat) {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : Nat), i + 1 < t →
      Real.sqrt ((getU s (D_ptr + 8 * L * i) L : ℝ) / ((2 : ℝ) ^ P)) ≤
        q * Real.sqrt ((getU s (D_ptr + 8 * L * (i + 1)) L : ℝ) / ((2 : ℝ) ^ P))) :
    let δ : ℝ := 1 / ((2 ^ 25 : Nat) : ℝ) + 1 / ((2 ^ 61 : Nat) : ℝ)
    let r : Fin t → ℝ := fun i => Real.sqrt ((getU s (D_ptr + 8 * L * i.val) L : ℝ) / ((2 : ℝ) ^ P))
    ∃ (s' : State) (s₀ : Nat),
      GuardedRunsLe regions (fullSuiteImage data) s s' (40 + t * (664 + 7 * L)) (40 + t * (716 + 7 * L)) ∧
      s'.pc = pcAt retSel ∧
      MemOnlyIn2 s s' logBuf (logBuf + 8 * t) regSave (regSave + 64) ∧
      (∀ reg, IsCalleeSaved reg → s'.getReg reg = s.getReg reg) ∧
      s₀ < t ∧ s'.getReg .x10 = BitVec.ofNat 64 s₀ ∧ s'.getReg .x11 = BitVec.ofNat 64 (t - s₀) ∧
      dualSuffixScale r s₀ ≤ (2 : ℝ) ^ δ * dualSuffixScale r 0 ∧
      (∀ a b : Fin t, s₀ ≤ a.val → s₀ ≤ b.val →
        r a / r b ≤ (2 : ℝ) ^ δ * ((2 : ℝ) ^ δ * q) ^ (t - s₀ - 1)) ∧
      (∀ {R_ptr tau_ptr L_c retCap : Nat} {sc : State},
        BufOk regions (fullSuiteImage data) R_ptr ((t - s₀) * L_c) true →
        BufOk regions (fullSuiteImage data) tau_ptr L_c false →
        (R_ptr + 8 * ((t - s₀) * L_c) ≤ tau_ptr ∨ tau_ptr + 8 * L_c ≤ R_ptr) →
        L_c < 2 ^ 28 → 0x1000 + 4 * retCap < 2 ^ 64 →
        sc.pc = pcAt (fullBaseDualModeA + modeAOffCap) → sc.getReg .x1 = pcAt retCap →
        sc.getReg .x10 = BitVec.ofNat 64 R_ptr → sc.getReg .x11 = BitVec.ofNat 64 tau_ptr →
        sc.getReg .x12 = BitVec.ofNat 64 (t - s₀) → sc.getReg .x13 = BitVec.ofNat 64 L_c →
        ∃ sc' : State,
          GuardedRunsLe regions (fullSuiteImage data) sc sc'
            (5 + (t - s₀) * (17 + 18 * L_c)) (5 + (t - s₀) * (17 + 18 * L_c)) ∧
          sc'.pc = pcAt retCap ∧
          (∀ reg, IsCalleeSaved reg → sc'.getReg reg = sc.getReg reg) ∧
          MemOnlyIn sc sc' R_ptr (R_ptr + 8 * ((t - s₀) * L_c)) ∧
          (∀ i < t - s₀, getU sc' (R_ptr + 8 * L_c * i) L_c =
            min (getU sc (R_ptr + 8 * L_c * i) L_c) (getU sc tau_ptr L_c))) :=
  dual_select_and_cap_contract
    (fullSuiteImage_slice_modeA data).slSel (fullSuiteImage_slice_modeA data).slCap
    hD hlog hsave hdisj_DL hdisj_DS hdisj_LS htpos hL ht hprod_lt hDpos hretSel
    (by decide) hpc hra hx10 hx11 hx12 hx13 hx14 P hq hstep

/-- **Dual Mode A Pre-Rounding RV64IM Stages (ZERO matrix inversion) inside `fullSuiteImage`:** -/
theorem fullSuite_dual_modeA_prep {regions : MemoryRegions} {data : List Byte}
    {t s₀ : Nat} (hs₀ : s₀ < t) (ht : t ≤ 2 ^ 16)
    {sc : ScaleCfg} {sm : ScaleMem} {pdesc : PrepULoDesc}
    (hmodeA : sc.modeB = 0)
    (hsc_v : sc.Valid) (hsm_ok : sm.Ok regions (fullSuiteImage data) sc)
    (hp_ok : pdesc.Ok regions (fullSuiteImage data))
    {mu_src : Nat}
    (huhi_w : BufOk regions (fullSuiteImage data) pdesc.u_hi_ptr ((t - s₀) * (t - s₀) * pdesc.L_hi) true)
    (hmu_buf : BufOk regions (fullSuiteImage data) mu_src (t * t * pdesc.L_hi) false)
    (hdisj_uhi_mu : pdesc.u_hi_ptr + 8 * ((t - s₀) * (t - s₀) * pdesc.L_hi) ≤ mu_src ∨
      mu_src + 8 * (t * t * pdesc.L_hi) ≤ pdesc.u_hi_ptr)
    {s_ext s_sc s_eu s_pl : State} {retExt retSc retEU retPL : Nat}
    (hretExt : 0x1000 + 4 * retExt < 2 ^ 64) (hretSc : 0x1000 + 4 * retSc < 2 ^ 64)
    (hretEU : 0x1000 + 4 * retEU < 2 ^ 64) (hretPL : 0x1000 + 4 * retPL < 2 ^ 64)
    (hpc_ext : s_ext.pc = pcAt (fullBaseDualModeA + modeAOffExt)) (hra_ext : s_ext.getReg .x1 = pcAt retExt)
    (hx10_ext : s_ext.getReg .x10 = BitVec.ofNat 64 sm.D_ptr)
    (hx11_ext : s_ext.getReg .x11 = BitVec.ofNat 64 sc.k)
    (hx12_ext : s_ext.getReg .x12 = BitVec.ofNat 64 sc.L_D)
    (hx13_ext : s_ext.getReg .x13 = BitVec.ofNat 64 0)
    (hsm_desc : sm.DescMatches sc s_sc)
    (hpc_sc : s_sc.pc = pcAt (fullBaseDualModeA + modeAOffScale)) (hra_sc : s_sc.getReg .x1 = pcAt retSc)
    (hx10_sc : s_sc.getReg .x10 = BitVec.ofNat 64 sm.desc_ptr)
    (hH_pos : 0 < getU s_sc sm.H_ptr sc.L_Z) (hH_lt : getU s_sc sm.H_ptr sc.L_Z < 2 ^ (64 * sc.L_Z - 1))
    (hD_pos : ∀ i < sc.k, 0 < getU s_sc (sm.dEntry sc i) sc.L_D)
    (hdref_pos : 0 < getU s_sc sm.d_ref_ptr sc.L_D)
    (hD_le_max : ∀ i < sc.k, getU s_sc (sm.dEntry sc i) sc.L_D ≤ getU s_sc sm.d_ref_ptr sc.L_D)
    (hpc_eu : s_eu.pc = pcAt (fullBaseDualModeA + modeAOffExtU)) (hra_eu : s_eu.getReg .x1 = pcAt retEU)
    (hx10_eu : s_eu.getReg .x10 = BitVec.ofNat 64 pdesc.u_hi_ptr)
    (hx11_eu : s_eu.getReg .x11 = BitVec.ofNat 64 mu_src)
    (hx12_eu : s_eu.getReg .x12 = BitVec.ofNat 64 t)
    (hx13_eu : s_eu.getReg .x13 = BitVec.ofNat 64 s₀)
    (hx14_eu : s_eu.getReg .x14 = BitVec.ofNat 64 pdesc.L_hi)
    (hp_desc : pdesc.Matches s_pl)
    (hpc_pl : s_pl.pc = pcAt (fullBaseDualModeA + modeAOffPrepLo)) (hra_pl : s_pl.getReg .x1 = pcAt retPL)
    (hx10_pl : s_pl.getReg .x10 = BitVec.ofNat 64 pdesc.desc_ptr)
    (hp_fit : ∀ i < pdesc.k, ∀ j < pdesc.k, i < j →
      -(2 ^ (64 * pdesc.L_lo - 1) : Int) ≤ Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh ∧
      Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh < (2 ^ (64 * pdesc.L_lo - 1) : Int)) :
    (∃ (s_ext' : State) (best : Nat),
      GuardedRunsLe regions (fullSuiteImage data) s_ext s_ext' (findExtremumCyc sc.k sc.L_D) (findExtremumCyc sc.k sc.L_D) ∧
      s_ext'.pc = pcAt retExt ∧ s_ext'.mem = s_ext.mem ∧
      (∀ r, IsCalleeSaved r → s_ext'.getReg r = s_ext.getReg r) ∧
      best < sc.k ∧ s_ext'.getReg .x10 = BitVec.ofNat 64 best ∧
      s_ext'.getReg .x11 = BitVec.ofNat 64 (sm.D_ptr + 8 * sc.L_D * best) ∧
      (∀ i < sc.k, getU s_ext (sm.D_ptr + 8 * sc.L_D * i) sc.L_D ≤ getU s_ext (sm.D_ptr + 8 * sc.L_D * best) sc.L_D)) ∧
    (∃ s_sc' : State,
      GuardedRunsLe regions (fullSuiteImage data) s_sc s_sc' (scaleTotalCyc sc) (scaleTotalCyc sc) ∧
      s_sc'.pc = pcAt retSc ∧ (∀ r, IsCalleeSaved r → s_sc'.getReg r = s_sc.getReg r) ∧
      MemExcept s_sc s_sc' (sm.ModRange sc) ∧
      (∀ i < sc.k,
        let d_real : ℝ := (getS s_sc' (sm.outEntry sc i) sc.L_u0 : ℝ) / (2 : ℝ) ^ (64 * sc.L_res)
        let d_ideal : ℝ := (getU s_sc sm.H_ptr sc.L_Z : ℝ) *
          Real.sqrt ((getU s_sc (sm.dEntry sc i) sc.L_D : ℝ) / (getU s_sc sm.d_ref_ptr sc.L_D : ℝ))
        d_real ≤ d_ideal ∧
        |d_real / d_ideal - 1| ≤
          Real.sqrt ((getU s_sc sm.d_ref_ptr sc.L_D : ℝ) / (getU s_sc (sm.dEntry sc i) sc.L_D : ℝ)) /
            (2 : ℝ) ^ (64 * sc.w_sqrt))) ∧
    (∃ s_eu' : State,
      GuardedRunsLe regions (fullSuiteImage data) s_eu s_eu' (extractSuffixUCyc (t - s₀) pdesc.L_hi) (extractSuffixUCyc (t - s₀) pdesc.L_hi) ∧
      s_eu'.pc = pcAt retEU ∧ (∀ r, IsCalleeSaved r → s_eu'.getReg r = s_eu.getReg r) ∧
      MemOnlyIn s_eu s_eu' pdesc.u_hi_ptr (pdesc.u_hi_ptr + 8 * ((t - s₀) * (t - s₀) * pdesc.L_hi)) ∧
      (∀ i < t - s₀, ∀ j < t - s₀, i < j →
        getS s_eu' (pdesc.u_hi_ptr + 8 * ((i * (t - s₀) + j) * pdesc.L_hi)) pdesc.L_hi =
        getS s_eu (mu_src + 8 * (((s₀ + i) * t + (s₀ + j)) * pdesc.L_hi)) pdesc.L_hi)) ∧
    (∃ s_pl' : State,
      GuardedRunsLe regions (fullSuiteImage data) s_pl s_pl' (prepULoCyc pdesc.k pdesc.L_lo) (prepULoCyc pdesc.k pdesc.L_lo) ∧
      s_pl'.pc = pcAt retPL ∧ (∀ r, IsCalleeSaved r → s_pl'.getReg r = s_pl.getReg r) ∧
      MemExcept s_pl s_pl' pdesc.ModRange ∧
      (∀ i < pdesc.k, ∀ j < pdesc.k, i < j →
        getS s_pl' (pdesc.u_lo_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_lo)) pdesc.L_lo =
        Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh)) :=
  modeA_rv64_prep_stages_spec (fullSuiteImage_slice_modeA data) hs₀ ht hmodeA hsc_v hsm_ok hp_ok
    huhi_w hmu_buf hdisj_uhi_mu
    (by simp only [ModeABases.fromBundle, dualScalePrepCode_length]; decide)
    (by simp only [ModeABases.fromBundle, dualPrepULoCode_length]; decide)
    hretExt hretSc hretEU hretPL hpc_ext hra_ext hx10_ext hx11_ext hx12_ext hx13_ext
    hsm_desc hpc_sc hra_sc hx10_sc hH_pos hH_lt hD_pos hdref_pos hD_le_max
    hpc_eu hra_eu hx10_eu hx11_eu hx12_eu hx13_eu hx14_eu hp_desc hpc_pl hra_pl hx10_pl hp_fit

/-- **Dual Mode A Compression + Direct Zero-Padded Dual HSVP Transfer inside `fullSuiteImage`:** -/
theorem fullSuite_dual_modeA_transfer {regions : MemoryRegions} {data : List Byte}
    {t s₀ : Nat} (ht : 0 < t) (hs₀ : s₀ < t)
    (B Q A : Square t) (U_lll : IntMat t)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (U_true U_hi : Square (t - s₀)) (r_cap : Fin (t - s₀) → ℝ)
    (hr_pos : ∀ i, 0 < r_cap i)
    (hUtri : U_true.IsUpperTriangular) (hUdiag : ∀ i, U_true i i = 1)
    (hUhi_tri : U_hi.IsUpperTriangular) (hUhi_diag : ∀ i, U_hi i i = 1)
    (hAcap : dualCapMatrix d (suffixBlock A s₀ hs₀.le) = Matrix.diagonal r_cap * U_true)
    {cr : Compressor.Primal.CompRoundCfg} {cm : Compressor.Primal.CompRoundMem}
    (hk_eq : cr.k = t - s₀)
    (hcr_v : cr.Valid) (hcm_ok : cm.Ok regions (fullSuiteImage data) cr)
    {s_cr : State} {retCR : Nat} (hretCR : 0x1000 + 4 * retCR < 2 ^ 64)
    (hcm_desc : cm.DescMatches cr s_cr)
    (hpc_cr : s_cr.pc = pcAt (fullBaseDualModeA + modeAOffCR)) (hra_cr : s_cr.getReg .x1 = pcAt retCR)
    (hx10_cr : s_cr.getReg .x10 = BitVec.ofNat 64 cm.desc_ptr)
    (hcr_fit : Compressor.Primal.CompRoundFit cr
      (fun i => getS s_cr (cm.dEntry cr i) cr.L_u0)
      (fun i j => getS s_cr (cm.uHiEntry cr i j) cr.L_mu_hi)
      (fun i j => getS s_cr (cm.uLoEntry cr i j) cr.L_mu_lo))
    (hd_pos_cr : ∀ i : Fin cr.k, 0 < getS s_cr (cm.dEntry cr i.val) cr.L_u0)
    (hU_hi_eq : ∀ i j : Fin cr.k, i < j →
      U_hi ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        (getS s_cr (cm.uHiEntry cr i.val j.val) cr.L_mu_hi : ℝ) / (2 : ℝ) ^ (64 * cr.w_hi))
    {s η_fp η_round γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    {y_dst y_src L_y retPad : Nat} {s_pad : State}
    (hy_dst : BufOk regions (fullSuiteImage data) y_dst (t * L_y) true)
    (hy_src : BufOk regions (fullSuiteImage data) y_src ((t - s₀) * L_y) false)
    (hdisj_y : y_dst + 8 * (t * L_y) ≤ y_src ∨ y_src + 8 * ((t - s₀) * L_y) ≤ y_dst)
    (hLy_pos : 0 < L_y) (htLy : t * L_y < 2 ^ 61)
    (hretPad : 0x1000 + 4 * retPad < 2 ^ 64)
    (hpc_pad : s_pad.pc = pcAt (fullBaseDualModeA + modeAOffPad)) (hra_pad : s_pad.getReg .x1 = pcAt retPad)
    (hx10_pad : s_pad.getReg .x10 = BitVec.ofNat 64 y_dst)
    (hx11_pad : s_pad.getReg .x11 = BitVec.ofNat 64 y_src)
    (hx12_pad : s_pad.getReg .x12 = BitVec.ofNat 64 s₀)
    (hx13_pad : s_pad.getReg .x13 = BitVec.ofNat 64 (t - s₀))
    (hx14_pad : s_pad.getReg .x14 = BitVec.ofNat 64 L_y)
    (hy_nz : readVecS s_pad y_src L_y (t - s₀) ≠ 0) :
    ∃ (s_cr' s_pad' : State),
      GuardedRunsLe regions (fullSuiteImage data) s_cr s_cr'
        (Compressor.Primal.compRoundTotalCyc cr) (Compressor.Primal.compRoundTotalCyc cr) ∧
      s_cr'.pc = pcAt retCR ∧
      (∀ r, IsCalleeSaved r → s_cr'.getReg r = s_cr.getReg r) ∧
      MemExcept s_cr s_cr' (cm.ModRange cr) ∧
      GuardedRunsLe regions (fullSuiteImage data) s_pad s_pad'
        (9 + 6 * (s₀ * L_y) + 8 * ((t - s₀) * L_y)) (modeALiftDirectCyc s₀ t L_y) ∧
      s_pad'.pc = pcAt retPad ∧
      (∀ r, IsCalleeSaved r → s_pad'.getReg r = s_pad.getReg r) ∧
      MemOnlyIn s_pad s_pad' y_dst (y_dst + 8 * (t * L_y)) ∧
      let Z : IntMat (t - s₀) := Matrix.of fun i j => getS s_cr' (cm.zEntry cr i.val j.val) cr.L_Z
      let d_real : Fin (t - s₀) → ℝ := fun i => (getS s_cr (cm.dEntry cr i.val) cr.L_u0 : ℝ) / (2 : ℝ) ^ (64 * cr.L_res)
      let δ : Fin (t - s₀) → ℝ := fun i => d_real i / (s * r_cap i) - 1
      let A_approx : Square (t - s₀) := s⁻¹ • (Matrix.diagonal d_real * U_hi)
      let E_fp : Square (t - s₀) := Matrix.diagonal δ +
        (1 + Matrix.diagonal δ) *
          (Matrix.diagonal r_cap * ((U_hi - U_true) * U_true⁻¹) * Matrix.diagonal (fun i => (r_cap i)⁻¹))
      let F_eff : Square (t - s₀) := castBasis Z * (s • A_approx)⁻¹ - 1
      Z.IsUpperTriangular ∧
      readVecS s_pad' y_dst L_y t = padSuffixInt s₀ hs₀.le (readVecS s_pad y_src L_y (t - s₀)) ∧
      (‖action E_fp‖ ≤ η_fp → ‖action F_eff‖ ≤ η_round →
        ‖action ((castBasis Z)⁻¹)ᵀ (intCoords (readVecS s_pad y_src L_y (t - s₀)))‖ ≤
          γ * rootDet |((castBasis Z)⁻¹)ᵀ.det| (t - s₀) →
        let η_tot := η_round + η_fp + η_round * η_fp
        let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS s_pad' y_dst L_y t)))
        w_B ∈ dualLattice (realColumnLattice B) ∧
        w_B ≠ 0 ∧
        ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
          rootDet |(B⁻¹)ᵀ.det| t) :=
  modeA_rv64_full_dual_hsvp_transfer (fullSuiteImage_slice_modeA data) ht hs₀ B Q A U_lll
    hQ hUlll hfac htri hpos hcovol d hd_pos hd_le U_true U_hi r_cap hr_pos hUtri hUdiag
    hUhi_tri hUhi_diag hAcap hk_eq hcr_v hcm_ok
    (by simp only [ModeABases.fromBundle, Compressor.Primal.compRoundTriCode_length]; decide)
    hretCR hcm_desc hpc_cr hra_cr hx10_cr hcr_fit hd_pos_cr hU_hi_eq hs hγ hη_tot
    hy_dst hy_src hdisj_y hLy_pos htLy hretPad hpc_pad hra_pad
    hx10_pad hx11_pad hx12_pad hx13_pad hx14_pad hy_nz

/-- **Dual Mode A Ambient Lift (`y = Zᵀ u` + Zero-Pad) inside `fullSuiteImage`:** -/
theorem fullSuite_dual_modeA_matvec_transfer {regions : MemoryRegions} {data : List Byte}
    {t s₀ L_Z : Nat} (ht : 0 < t) (hs₀ : s₀ < t) (hLZ_pos : 0 < L_Z)
    (B Q A : Square t) (U_lll : IntMat t)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    {y_ptr Z_ptr u_ptr prod_ptr regSave y_pad_ptr retMV retPad : Nat} {s_mv : State}
    (hy : BufOk regions (fullSuiteImage data) y_ptr ((t - s₀) * (2 * L_Z)) true)
    (hZ : BufOk regions (fullSuiteImage data) Z_ptr ((t - s₀) * (t - s₀) * L_Z) false)
    (hu : BufOk regions (fullSuiteImage data) u_ptr ((t - s₀) * L_Z) false)
    (hprod : BufOk regions (fullSuiteImage data) prod_ptr (2 * L_Z) true)
    (hsave : BufOk regions (fullSuiteImage data) regSave 10 true)
    (hy_pad : BufOk regions (fullSuiteImage data) y_pad_ptr (t * (2 * L_Z)) true)
    (hdisj_yZ : y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ Z_ptr ∨ Z_ptr + 8 * ((t - s₀) * (t - s₀) * L_Z) ≤ y_ptr)
    (hdisj_yu : y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ u_ptr ∨ u_ptr + 8 * ((t - s₀) * L_Z) ≤ y_ptr)
    (hdisj_yp : y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ prod_ptr ∨ prod_ptr + 16 * L_Z ≤ y_ptr)
    (hdisj_yS : y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ regSave ∨ regSave + 80 ≤ y_ptr)
    (hdisj_pZ : prod_ptr + 16 * L_Z ≤ Z_ptr ∨ Z_ptr + 8 * ((t - s₀) * (t - s₀) * L_Z) ≤ prod_ptr)
    (hdisj_pu : prod_ptr + 16 * L_Z ≤ u_ptr ∨ u_ptr + 8 * ((t - s₀) * L_Z) ≤ prod_ptr)
    (hdisj_pS : prod_ptr + 16 * L_Z ≤ regSave ∨ regSave + 80 ≤ prod_ptr)
    (hdisj_ZS : Z_ptr + 8 * ((t - s₀) * (t - s₀) * L_Z) ≤ regSave ∨ regSave + 80 ≤ Z_ptr)
    (hdisj_uS : u_ptr + 8 * ((t - s₀) * L_Z) ≤ regSave ∨ regSave + 80 ≤ u_ptr)
    (hdisj_pad : y_pad_ptr + 8 * (t * (2 * L_Z)) ≤ y_ptr ∨ y_ptr + 8 * ((t - s₀) * (2 * L_Z)) ≤ y_pad_ptr)
    (hkkL : (t - s₀) * (t - s₀) * L_Z < 2 ^ 59) (ht2L : t * (2 * L_Z) < 2 ^ 61)
    (hretMV : 0x1000 + 4 * retMV < 2 ^ 64) (hretPad : 0x1000 + 4 * retPad < 2 ^ 64)
    (hZ_tri : (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀)).IsUpperTriangular)
    (hno_ovf : ∀ j : Fin (t - s₀),
      -(2 ^ (64 * (2 * L_Z) - 1) : Int) ≤ ((readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀)) j ∧
      ((readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀)) j < (2 ^ (64 * (2 * L_Z) - 1) : Int))
    (hpc_mv : s_mv.pc = pcAt (fullBaseDualModeA + modeAOffMatVec)) (hra_mv : s_mv.getReg .x1 = pcAt retMV)
    (hx10_mv : s_mv.getReg .x10 = BitVec.ofNat 64 y_ptr)
    (hx11_mv : s_mv.getReg .x11 = BitVec.ofNat 64 Z_ptr)
    (hx12_mv : s_mv.getReg .x12 = BitVec.ofNat 64 u_ptr)
    (hx13_mv : s_mv.getReg .x13 = BitVec.ofNat 64 (t - s₀))
    (hx14_mv : s_mv.getReg .x14 = BitVec.ofNat 64 L_Z)
    (hx15_mv : s_mv.getReg .x15 = BitVec.ofNat 64 prod_ptr)
    (hx16_mv : s_mv.getReg .x16 = BitVec.ofNat 64 regSave)
    (A_approx E_fp F_round : Square (t - s₀)) {s η_fp η_round γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hApprox : A_approx = (1 + E_fp) * dualCapMatrix d (suffixBlock A s₀ hs₀.le))
    (hZ_mat : castBasis (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀)) = (1 + F_round) * (s • A_approx))
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFround : ‖action F_round‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (hy_nz : (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀) ≠ 0)
    (hshort : ‖action ((castBasis (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀)))⁻¹)ᵀ
      (intCoords ((readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀)))‖ ≤
      γ * rootDet |((castBasis (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀)))⁻¹)ᵀ.det| (t - s₀)) :
    ∃ s_mv' : State,
      GuardedRunsLe regions (fullSuiteImage data) s_mv s_mv'
        (30 + (t - s₀) * (13 + 12 * L_Z) + upperTriCount (t - s₀) * (54 + 72 * L_Z + L_Z * (13 + 19 * L_Z)))
        (30 + (t - s₀) * (14 + 12 * L_Z) + upperTriCount (t - s₀) * (58 + 72 * L_Z + L_Z * (13 + 21 * L_Z))) ∧
      s_mv'.pc = pcAt retMV ∧
      (∀ r, IsCalleeSaved r → s_mv'.getReg r = s_mv.getReg r) ∧
      readVecS s_mv' y_ptr (2 * L_Z) (t - s₀) =
        (readRowMajorIntMat s_mv Z_ptr L_Z (t - s₀))ᵀ *ᵥ readVecS s_mv u_ptr L_Z (t - s₀) ∧
      (∀ s_p : State, s_p.mem = s_mv'.mem →
        s_p.pc = pcAt (fullBaseDualModeA + modeAOffPad) → s_p.getReg .x1 = pcAt retPad →
        s_p.getReg .x10 = BitVec.ofNat 64 y_pad_ptr →
        s_p.getReg .x11 = BitVec.ofNat 64 y_ptr →
        s_p.getReg .x12 = BitVec.ofNat 64 s₀ →
        s_p.getReg .x13 = BitVec.ofNat 64 (t - s₀) →
        s_p.getReg .x14 = BitVec.ofNat 64 (2 * L_Z) →
        ∃ s_p' : State,
          GuardedRunsLe regions (fullSuiteImage data) s_p s_p'
            (9 + 6 * (s₀ * (2 * L_Z)) + 8 * ((t - s₀) * (2 * L_Z))) (modeALiftDirectCyc s₀ t (2 * L_Z)) ∧
          s_p'.pc = pcAt retPad ∧
          (∀ r, IsCalleeSaved r → s_p'.getReg r = s_p.getReg r) ∧
          MemOnlyIn s_p s_p' y_pad_ptr (y_pad_ptr + 8 * (t * (2 * L_Z))) ∧
          let η_tot := η_round + η_fp + η_round * η_fp
          let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS s_p' y_pad_ptr (2 * L_Z) t)))
          w_B ∈ dualLattice (realColumnLattice B) ∧
          w_B ≠ 0 ∧
          ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
            rootDet |(B⁻¹)ᵀ.det| t) :=
  modeA_rv64_matvec_lift_transfer (fullSuiteImage_slice_modeA data) ht hs₀ hLZ_pos B Q A U_lll
    hQ hUlll hfac htri hpos hcovol d hd_pos hd_le hy hZ hu hprod hsave hy_pad
    hdisj_yZ hdisj_yu hdisj_yp hdisj_yS hdisj_pZ hdisj_pu hdisj_pS hdisj_ZS hdisj_uS hdisj_pad
    hkkL ht2L hretMV (by decide) hretPad hZ_tri hno_ovf hpc_mv hra_mv
    hx10_mv hx11_mv hx12_mv hx13_mv hx14_mv hx15_mv hx16_mv
    A_approx E_fp F_round hs hγ hApprox hZ_mat hEfp hFround hη_tot hy_nz hshort

/-- **Dual Mode B Pre-Rounding (`W * T_hat = U` + Reversed Reciprocal Scale) inside `fullSuiteImage`:** -/
theorem fullSuite_dual_modeB_wtu_scale {regions : MemoryRegions} {data : List Byte}
    {t s₀ : Nat} (hs₀ : s₀ < t) (ht : t ≤ 2 ^ 16)
    {wc : WtuCfg} {wm : WtuMem} {sc : ScaleCfg} {sm : ScaleMem} {pdesc : PrepULoDesc}
    (hmodeB : sc.modeB = 1)
    (hwc_v : wc.Valid) (hwm_ok : wm.Ok regions (fullSuiteImage data) wc)
    (hsc_v : sc.Valid) (hsm_ok : sm.Ok regions (fullSuiteImage data) sc)
    (hp_ok : pdesc.Ok regions (fullSuiteImage data))
    {mu_src : Nat}
    (hW_w : BufOk regions (fullSuiteImage data) wm.W_ptr ((t - s₀) * (t - s₀) * wc.L_inv) true)
    (hmu_buf : BufOk regions (fullSuiteImage data) mu_src (t * t * wc.L_inv) false)
    (hdisj_W_mu : wm.W_ptr + 8 * ((t - s₀) * (t - s₀) * wc.L_inv) ≤ mu_src ∨
      mu_src + 8 * (t * t * wc.L_inv) ≤ wm.W_ptr)
    {s_rw s_wtu s_ext s_sc s_pl : State} {retRW retWtu retExt retSc retPL : Nat}
    (hretRW : 0x1000 + 4 * retRW < 2 ^ 64) (hretWtu : 0x1000 + 4 * retWtu < 2 ^ 64)
    (hretExt : 0x1000 + 4 * retExt < 2 ^ 64) (hretSc : 0x1000 + 4 * retSc < 2 ^ 64)
    (hretPL : 0x1000 + 4 * retPL < 2 ^ 64)
    (hpc_rw : s_rw.pc = pcAt (fullBaseDualModeB + modeBOffRevW)) (hra_rw : s_rw.getReg .x1 = pcAt retRW)
    (hx10_rw : s_rw.getReg .x10 = BitVec.ofNat 64 wm.W_ptr)
    (hx11_rw : s_rw.getReg .x11 = BitVec.ofNat 64 mu_src)
    (hx12_rw : s_rw.getReg .x12 = BitVec.ofNat 64 t)
    (hx13_rw : s_rw.getReg .x13 = BitVec.ofNat 64 s₀)
    (hx14_rw : s_rw.getReg .x14 = BitVec.ofNat 64 wc.L_inv)
    (hwm_desc : wm.DescMatches wc s_wtu)
    (hpc_wtu : s_wtu.pc = pcAt (fullBaseDualModeB + modeBOffWtu)) (hra_wtu : s_wtu.getReg .x1 = pcAt retWtu)
    (hx10_wtu : s_wtu.getReg .x10 = BitVec.ofNat 64 wm.desc_ptr)
    (hW_bnd : ∀ r col, r < col → col < wc.k →
      -(2 ^ (64 * wc.w_inv - 1) : Int) ≤ getS s_wtu (wm.wEntry wc r col) wc.L_inv ∧
      getS s_wtu (wm.wEntry wc r col) wc.L_inv ≤ (2 ^ (64 * wc.w_inv - 1) : Int))
    (A_cap M_rev : Square wc.k) (r_rev : Fin wc.k → ℝ)
    (hr : ∀ i, r_rev i ≠ 0) (hMtri : M_rev.IsUpperTriangular) (hMdiag : ∀ i, M_rev i i = 1)
    (hMsize : ∀ i j : Fin wc.k, i < j → |M_rev i j| ≤ 1 / 2)
    (hB : reversedTranspose A_cap = M_rev * Matrix.diagonal r_rev)
    {ε_μ : ℝ} (hε : 0 ≤ ε_μ)
    (hW_err : ∀ i j : Fin wc.k, i < j →
      |M_rev i j - (getS s_wtu (wm.wEntry wc i.val j.val) wc.L_inv : ℝ) / ((2 : ℝ) ^ (64 * wc.w_inv))| ≤ ε_μ)
    (hpc_ext : s_ext.pc = pcAt (fullBaseDualModeB + modeBOffExt)) (hra_ext : s_ext.getReg .x1 = pcAt retExt)
    (hx10_ext : s_ext.getReg .x10 = BitVec.ofNat 64 sm.D_ptr)
    (hx11_ext : s_ext.getReg .x11 = BitVec.ofNat 64 sc.k)
    (hx12_ext : s_ext.getReg .x12 = BitVec.ofNat 64 sc.L_D)
    (hx13_ext : s_ext.getReg .x13 = BitVec.ofNat 64 1)
    (hsm_desc : sm.DescMatches sc s_sc)
    (hpc_sc : s_sc.pc = pcAt (fullBaseDualModeB + modeBOffScale)) (hra_sc : s_sc.getReg .x1 = pcAt retSc)
    (hx10_sc : s_sc.getReg .x10 = BitVec.ofNat 64 sm.desc_ptr)
    (hH_pos : 0 < getU s_sc sm.H_ptr sc.L_Z) (hH_lt : getU s_sc sm.H_ptr sc.L_Z < 2 ^ (64 * sc.L_Z - 1))
    (hD_pos : ∀ i < sc.k, 0 < getU s_sc (sm.dEntry sc i) sc.L_D)
    (hdref_pos : 0 < getU s_sc sm.d_ref_ptr sc.L_D)
    (hmin_le_D : ∀ i < sc.k, getU s_sc sm.d_ref_ptr sc.L_D ≤ getU s_sc (sm.dEntry sc (sc.k - 1 - i)) sc.L_D)
    (hp_desc : pdesc.Matches s_pl)
    (hpc_pl : s_pl.pc = pcAt (fullBaseDualModeB + modeBOffPrepLo)) (hra_pl : s_pl.getReg .x1 = pcAt retPL)
    (hx10_pl : s_pl.getReg .x10 = BitVec.ofNat 64 pdesc.desc_ptr)
    (hp_fit : ∀ i < pdesc.k, ∀ j < pdesc.k, i < j →
      -(2 ^ (64 * pdesc.L_lo - 1) : Int) ≤ Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh ∧
      Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh < (2 ^ (64 * pdesc.L_lo - 1) : Int)) :
    (∃ s_rw' : State,
      GuardedRunsLe regions (fullSuiteImage data) s_rw s_rw' (reverseWCyc (t - s₀) wc.L_inv) (reverseWCyc (t - s₀) wc.L_inv) ∧
      s_rw'.pc = pcAt retRW ∧ (∀ r, IsCalleeSaved r → s_rw'.getReg r = s_rw.getReg r) ∧
      MemOnlyIn s_rw s_rw' wm.W_ptr (wm.W_ptr + 8 * ((t - s₀) * (t - s₀) * wc.L_inv)) ∧
      (∀ i < t - s₀, ∀ j < t - s₀, i < j →
        getS s_rw' (wm.W_ptr + 8 * ((i * (t - s₀) + j) * wc.L_inv)) wc.L_inv =
        getS s_rw (mu_src + 8 * (((s₀ + ((t - s₀) - 1 - j)) * t + (s₀ + ((t - s₀) - 1 - i))) * wc.L_inv)) wc.L_inv)) ∧
    (∃ s_wtu' : State,
      GuardedRunsLe regions (fullSuiteImage data) s_wtu s_wtu' (wtuTotalCyc wc) (wtuTotalCyc wc) ∧
      s_wtu'.pc = pcAt retWtu ∧ (∀ r, IsCalleeSaved r → s_wtu'.getReg r = s_wtu.getReg r) ∧
      MemExcept s_wtu s_wtu' (wm.ModRange wc) ∧
      let scale : ℝ := (2 : ℝ) ^ (64 * wc.w_inv)
      let T_hat : Square wc.k := Matrix.of fun i j =>
        if i.val ≤ j.val then (getS s_wtu' (wm.tEntry wc i.val j.val) wc.L_inv : ℝ) / scale else 0
      let U : IntMat wc.k := readUnitUpperH16Mat s_wtu' wm.U_ptr wc.k
      let R : Square wc.k := M_rev * T_hat - castBasis U
      let G_inv : Square wc.k := Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * T_hat⁻¹) * Matrix.diagonal r_rev
      T_hat.IsUpperTriangular ∧ (∀ i, T_hat i i = 1) ∧
      (∀ i j : Fin wc.k, i < j → |T_hat i j| ≤ 1 / 2) ∧
      U.det = 1 ∧
      reversedDual A_cap * castBasis U = (1 - G_inv) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat) ∧
      (∀ a b : Fin wc.k, b ≤ a → G_inv a b = 0) ∧ (1 - G_inv).det = 1) ∧
    (∃ (s_ext' : State) (best : Nat),
      GuardedRunsLe regions (fullSuiteImage data) s_ext s_ext' (findExtremumCyc sc.k sc.L_D) (findExtremumCyc sc.k sc.L_D) ∧
      s_ext'.pc = pcAt retExt ∧ s_ext'.mem = s_ext.mem ∧
      (∀ r, IsCalleeSaved r → s_ext'.getReg r = s_ext.getReg r) ∧
      best < sc.k ∧ s_ext'.getReg .x10 = BitVec.ofNat 64 best ∧
      s_ext'.getReg .x11 = BitVec.ofNat 64 (sm.D_ptr + 8 * sc.L_D * best) ∧
      (∀ i < sc.k, getU s_ext (sm.D_ptr + 8 * sc.L_D * best) sc.L_D ≤ getU s_ext (sm.D_ptr + 8 * sc.L_D * i) sc.L_D)) ∧
    (∃ s_sc' : State,
      GuardedRunsLe regions (fullSuiteImage data) s_sc s_sc' (scaleTotalCyc sc) (scaleTotalCyc sc) ∧
      s_sc'.pc = pcAt retSc ∧ (∀ r, IsCalleeSaved r → s_sc'.getReg r = s_sc.getReg r) ∧
      MemExcept s_sc s_sc' (sm.ModRange sc) ∧
      (∀ i < sc.k,
        let d_real : ℝ := (getS s_sc' (sm.outEntry sc i) sc.L_u0 : ℝ) / (2 : ℝ) ^ (64 * sc.L_res)
        let d_ideal : ℝ := (getU s_sc sm.H_ptr sc.L_Z : ℝ) *
          Real.sqrt ((getU s_sc sm.d_ref_ptr sc.L_D : ℝ) / (getU s_sc (sm.dEntry sc (sc.k - 1 - i)) sc.L_D : ℝ))
        d_real ≤ d_ideal ∧
        |d_real / d_ideal - 1| ≤
          Real.sqrt ((getU s_sc (sm.dEntry sc (sc.k - 1 - i)) sc.L_D : ℝ) / (getU s_sc sm.d_ref_ptr sc.L_D : ℝ)) /
            (2 : ℝ) ^ (64 * sc.w_sqrt))) ∧
    (∃ s_pl' : State,
      GuardedRunsLe regions (fullSuiteImage data) s_pl s_pl' (prepULoCyc pdesc.k pdesc.L_lo) (prepULoCyc pdesc.k pdesc.L_lo) ∧
      s_pl'.pc = pcAt retPL ∧ (∀ r, IsCalleeSaved r → s_pl'.getReg r = s_pl.getReg r) ∧
      MemExcept s_pl s_pl' pdesc.ModRange ∧
      (∀ i < pdesc.k, ∀ j < pdesc.k, i < j →
        getS s_pl' (pdesc.u_lo_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_lo)) pdesc.L_lo =
        Compressor.Primal.roundShiftWords (getS s_pl (pdesc.u_hi_ptr + 8 * ((i * pdesc.k + j) * pdesc.L_hi)) pdesc.L_hi) pdesc.sh)) :=
  modeB_rv64_wtu_and_scale_spec (fullSuiteImage_slice_modeB data) hs₀ ht hmodeB
    hwc_v hwm_ok hsc_v hsm_ok hp_ok hW_w hmu_buf hdisj_W_mu
    (by simp only [ModeBBases.fromBundle, dualWtuSolveCode_length]; decide)
    (by simp only [ModeBBases.fromBundle, dualScalePrepCode_length]; decide)
    (by simp only [ModeBBases.fromBundle, dualPrepULoCode_length]; decide)
    hretRW hretWtu hretExt hretSc hretPL
    hpc_rw hra_rw hx10_rw hx11_rw hx12_rw hx13_rw hx14_rw
    hwm_desc hpc_wtu hra_wtu hx10_wtu hW_bnd A_cap M_rev r_rev hr hMtri hMdiag hMsize hB hε hW_err
    hpc_ext hra_ext hx10_ext hx11_ext hx12_ext hx13_ext
    hsm_desc hpc_sc hra_sc hx10_sc hH_pos hH_lt hD_pos hdref_pos hmin_le_D
    hp_desc hpc_pl hra_pl hx10_pl hp_fit

/-- **Dual Mode B Compression + Exact `y = P (U z)` Dual-to-Primal Transfer inside `fullSuiteImage`:** -/
theorem fullSuite_dual_modeB_transfer {regions : MemoryRegions} {data : List Byte}
    {t s₀ : Nat} (ht : 0 < t) (hs₀ : s₀ < t)
    (B Q A : Square t) (U_lll : IntMat t)
    (hQ : Qᵀ * Q = 1) (hUlll : |U_lll.det| = 1) (hfac : B * castBasis U_lll = Q * A)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (T_hat G_inv : Square (t - s₀)) (r_rev : Fin (t - s₀) → ℝ)
    (hr_pos : ∀ i, 0 < r_rev i)
    (hTtri : T_hat.IsUpperTriangular) (hTdiag : ∀ i, T_hat i i = 1)
    (hGdet : (1 - G_inv).det = 1)
    {cr : Compressor.Primal.CompRoundCfg} {cm : Compressor.Primal.CompRoundMem}
    (hk_eq : cr.k = t - s₀)
    (hcr_v : cr.Valid) (hcm_ok : cm.Ok regions (fullSuiteImage data) cr)
    {s_cr : State} {retCR : Nat} (hretCR : 0x1000 + 4 * retCR < 2 ^ 64)
    (hcm_desc : cm.DescMatches cr s_cr)
    (hpc_cr : s_cr.pc = pcAt (fullBaseDualModeB + modeBOffCR)) (hra_cr : s_cr.getReg .x1 = pcAt retCR)
    (hx10_cr : s_cr.getReg .x10 = BitVec.ofNat 64 cm.desc_ptr)
    (hcr_fit : Compressor.Primal.CompRoundFit cr
      (fun i => getS s_cr (cm.dEntry cr i) cr.L_u0)
      (fun i j => getS s_cr (cm.uHiEntry cr i j) cr.L_mu_hi)
      (fun i j => getS s_cr (cm.uLoEntry cr i j) cr.L_mu_lo))
    (hd_pos_cr : ∀ i : Fin cr.k, 0 < getS s_cr (cm.dEntry cr i.val) cr.L_u0)
    (hT_hi_eq : ∀ i j : Fin cr.k, i < j →
      T_hat ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        (getS s_cr (cm.uHiEntry cr i.val j.val) cr.L_mu_hi : ℝ) / (2 : ℝ) ^ (64 * cr.w_hi))
    {y_ptr U_ptr z_ptr L_y regSave y_pad_ptr retLift retPad : Nat} {s_lift : State}
    (hy : BufOk regions (fullSuiteImage data) y_ptr ((t - s₀) * L_y) true)
    (hU : HalfBufOk regions (fullSuiteImage data) U_ptr (colUpperCount (t - s₀)) false)
    (hz : BufOk regions (fullSuiteImage data) z_ptr ((t - s₀) * L_y) false)
    (hsave : BufOk regions (fullSuiteImage data) regSave 9 true)
    (hy_pad : BufOk regions (fullSuiteImage data) y_pad_ptr (t * L_y) true)
    (hdisj_yz : y_ptr + 8 * ((t - s₀) * L_y) ≤ z_ptr ∨ z_ptr + 8 * ((t - s₀) * L_y) ≤ y_ptr)
    (hdisj_yU : y_ptr + 8 * ((t - s₀) * L_y) ≤ U_ptr ∨ U_ptr + 8 * halfWordsFor (colUpperCount (t - s₀)) ≤ y_ptr)
    (hdisj_yS : y_ptr + 8 * ((t - s₀) * L_y) ≤ regSave ∨ regSave + 72 ≤ y_ptr)
    (hdisj_zS : z_ptr + 8 * ((t - s₀) * L_y) ≤ regSave ∨ regSave + 72 ≤ z_ptr)
    (hdisj_US : U_ptr + 8 * halfWordsFor (colUpperCount (t - s₀)) ≤ regSave ∨ regSave + 72 ≤ U_ptr)
    (hdisj_pad : y_pad_ptr + 8 * (t * L_y) ≤ y_ptr ∨ y_ptr + 8 * ((t - s₀) * L_y) ≤ y_pad_ptr)
    (hLy_pos : 0 < L_y) (htLy : t * L_y < 2 ^ 61)
    (hretLift : 0x1000 + 4 * retLift < 2 ^ 64) (hretPad : 0x1000 + 4 * retPad < 2 ^ 64)
    (hback : reversedDual (dualCapMatrix d (suffixBlock A s₀ hs₀.le)) *
      castBasis (readUnitUpperH16Mat s_lift U_ptr (t - s₀)) =
      (1 - G_inv) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat))
    (hno_ovf : ∀ r : Fin (t - s₀),
      -(2 ^ (64 * L_y - 1) : Int) ≤
        ((readUnitUpperH16Mat s_lift U_ptr (t - s₀)) *ᵥ readVecS s_lift z_ptr L_y (t - s₀)) r ∧
      ((readUnitUpperH16Mat s_lift U_ptr (t - s₀)) *ᵥ readVecS s_lift z_ptr L_y (t - s₀)) r <
        (2 ^ (64 * L_y - 1) : Int))
    (hpc_lift : s_lift.pc = pcAt (fullBaseDualModeB + modeBOffLift)) (hra_lift : s_lift.getReg .x1 = pcAt retLift)
    (hx10_lift : s_lift.getReg .x10 = BitVec.ofNat 64 y_ptr)
    (hx11_lift : s_lift.getReg .x11 = BitVec.ofNat 64 U_ptr)
    (hx12_lift : s_lift.getReg .x12 = BitVec.ofNat 64 z_ptr)
    (hx13_lift : s_lift.getReg .x13 = BitVec.ofNat 64 (t - s₀))
    (hx14_lift : s_lift.getReg .x14 = BitVec.ofNat 64 L_y)
    (hx15_lift : s_lift.getReg .x15 = BitVec.ofNat 64 regSave)
    (hz_nz : readVecS s_lift z_ptr L_y (t - s₀) ≠ 0)
    {s η_fp η_round γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1) :
    ∃ (s_cr' s_lift' : State),
      GuardedRunsLe regions (fullSuiteImage data) s_cr s_cr'
        (Compressor.Primal.compRoundTotalCyc cr) (Compressor.Primal.compRoundTotalCyc cr) ∧
      s_cr'.pc = pcAt retCR ∧
      (∀ r, IsCalleeSaved r → s_cr'.getReg r = s_cr.getReg r) ∧
      MemExcept s_cr s_cr' (cm.ModRange cr) ∧
      GuardedRunsLe regions (fullSuiteImage data) s_lift s_lift'
        (30 + (t - s₀) * (21 + 8 * L_y) + colUpperCount (t - s₀) * (22 + 17 * L_y))
        (30 + (t - s₀) * (23 + 8 * L_y) + colUpperCount (t - s₀) * (25 + 19 * L_y)) ∧
      s_lift'.pc = pcAt retLift ∧
      (∀ r, IsCalleeSaved r → s_lift'.getReg r = s_lift.getReg r) ∧
      MemOnlyInPair s_lift s_lift' y_ptr (y_ptr + 8 * ((t - s₀) * L_y)) regSave (regSave + 72) ∧
      let Z' : IntMat (t - s₀) := Matrix.of fun i j => getS s_cr' (cm.zEntry cr i.val j.val) cr.L_Z
      let U : IntMat (t - s₀) := readUnitUpperH16Mat s_lift U_ptr (t - s₀)
      let d_real : Fin (t - s₀) → ℝ := fun i => (getS s_cr (cm.dEntry cr i.val) cr.L_u0 : ℝ) / (2 : ℝ) ^ (64 * cr.L_res)
      let δ : Fin (t - s₀) → ℝ := fun i => d_real i / (s * (r_rev i)⁻¹) - 1
      let D'_hat : Square (t - s₀) := s⁻¹ • (Matrix.diagonal d_real * T_hat)
      let E_fp : Square (t - s₀) := (1 + Matrix.diagonal δ) * (1 - G_inv)⁻¹ - 1
      let F_eff : Square (t - s₀) := castBasis Z' * (s • D'_hat)⁻¹ - 1
      Z'.IsUpperTriangular ∧ U.det = 1 ∧
      readVecS s_lift' y_ptr L_y (t - s₀) = revVec (U *ᵥ readVecS s_lift z_ptr L_y (t - s₀)) ∧
      (‖action E_fp‖ ≤ η_fp → ‖action F_eff‖ ≤ η_round →
        ‖action (castBasis Z') (intCoords (readVecS s_lift z_ptr L_y (t - s₀)))‖ ≤
          γ * rootDet |(castBasis Z').det| (t - s₀) →
        ∀ s_p : State, s_p.mem = s_lift'.mem →
          s_p.pc = pcAt (fullBaseDualModeB + modeBOffPad) → s_p.getReg .x1 = pcAt retPad →
          s_p.getReg .x10 = BitVec.ofNat 64 y_pad_ptr →
          s_p.getReg .x11 = BitVec.ofNat 64 y_ptr →
          s_p.getReg .x12 = BitVec.ofNat 64 s₀ →
          s_p.getReg .x13 = BitVec.ofNat 64 (t - s₀) →
          s_p.getReg .x14 = BitVec.ofNat 64 L_y →
          ∃ s_p' : State,
            GuardedRunsLe regions (fullSuiteImage data) s_p s_p'
              (9 + 6 * (s₀ * L_y) + 8 * ((t - s₀) * L_y)) (11 + 6 * (s₀ * L_y) + 8 * ((t - s₀) * L_y)) ∧
            s_p'.pc = pcAt retPad ∧
            (∀ r, IsCalleeSaved r → s_p'.getReg r = s_p.getReg r) ∧
            MemOnlyIn s_p s_p' y_pad_ptr (y_pad_ptr + 8 * (t * L_y)) ∧
            let η_tot := η_round + η_fp + η_round * η_fp
            let w_B := action Q (action (A⁻¹)ᵀ (intCoords (readVecS s_p' y_pad_ptr L_y t)))
            readVecS s_lift' y_ptr L_y (t - s₀) ≠ 0 ∧
            w_B ∈ dualLattice (realColumnLattice B) ∧
            w_B ≠ 0 ∧
            ‖w_B‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
              rootDet |(B⁻¹)ᵀ.det| t) :=
  modeB_rv64_full_dual_hsvp_transfer (fullSuiteImage_slice_modeB data) ht hs₀ B Q A U_lll
    hQ hUlll hfac htri hpos hcovol d hd_pos hd_le T_hat G_inv r_rev hr_pos hTtri hTdiag hGdet
    hk_eq hcr_v hcm_ok
    (by simp only [ModeBBases.fromBundle, Compressor.Primal.compRoundTriCode_length]; decide)
    hretCR hcm_desc hpc_cr hra_cr hx10_cr hcr_fit hd_pos_cr hT_hi_eq
    hy hU hz hsave hy_pad hdisj_yz hdisj_yU hdisj_yS hdisj_zS hdisj_US hdisj_pad
    hLy_pos htLy hretLift (by decide) hretPad hback hno_ovf
    hpc_lift hra_lift hx10_lift hx11_lift hx12_lift hx13_lift hx14_lift hx15_lift hz_nz hs hγ hη_tot

/-- **Dual Mode C Self-Dual Trichotomy Selector (`modeCSelectCode`, 142 instrs) inside `fullSuiteImage`:** -/
theorem fullSuite_dual_modeC_trichotomy {regions : MemoryRegions} {data : List Byte}
    {D_ptr L t logBuf regSave ret : Nat} {s : State}
    (hD : BufOk regions (fullSuiteImage data) D_ptr (t * L) false)
    (hlog : BufOk regions (fullSuiteImage data) logBuf t true)
    (hsave : BufOk regions (fullSuiteImage data) regSave 8 true)
    (hdisj_DL : D_ptr + 8 * (t * L) ≤ logBuf ∨ logBuf + 8 * t ≤ D_ptr)
    (hdisj_DS : D_ptr + 8 * (t * L) ≤ regSave ∨ regSave + 64 ≤ D_ptr)
    (hdisj_LS : logBuf + 8 * t ≤ regSave ∨ regSave + 64 ≤ logBuf)
    (htpos : 0 < t) (hL : L < 2 ^ 28) (ht : t < 2 ^ 20)
    (hprod_lt : t * t * (64 * L * 2 ^ 24) < 2 ^ 64)
    (hDpos : ∀ i, i < t → 0 < getU s (D_ptr + 8 * L * i) L)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt fullBaseDualModeC) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 logBuf)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 regSave) :
    let logs : Nat → Nat := fun i => if i < t then intLog2BinSqSpec (getU s (D_ptr + 8 * L * i) L) else 0
    ∃ (s' : State) (k_pref s₀ : Nat),
      GuardedRunsLe regions (fullSuiteImage data) s s' (57 + t * (676 + 7 * L)) (modeCSelectCyc t L) ∧
      s'.pc = pcAt ret ∧
      MemOnlyIn2 s s' logBuf (logBuf + 8 * t) regSave (regSave + 64) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      1 ≤ k_pref ∧ k_pref ≤ t ∧ s₀ < t ∧
      s'.getReg .x10 = BitVec.ofNat 64 k_pref ∧
      s'.getReg .x11 = BitVec.ofNat 64 s₀ ∧
      s'.getReg .x12 = BitVec.ofNat 64 (if k_pref = t ∧ s₀ = 0 then 1 else 0) ∧
      ((k_pref = t ∧ s₀ = 0) ∨ k_pref ≤ s₀) ∧
      (∀ j ∈ Finset.Icc 1 t, prefixScale (logQuantDiag (t := t) logs) k_pref ≤
        prefixScale (logQuantDiag (t := t) logs) j) ∧
      (∀ u ∈ Finset.range t, suffixScale (logQuantDiag (t := t) logs) u ≤
        suffixScale (logQuantDiag (t := t) logs) s₀) :=
  modeC_self_dual_contract (fullSuiteImage_slice_modeC data) hD hlog hsave
    hdisj_DL hdisj_DS hdisj_LS htpos hL ht hprod_lt hDpos hret (by decide)
    hpc hra hx10 hx11 hx12 hx13 hx14

/-- **Dual Mode C Simultaneous Primal + Dual HSVP Transfer** (single compressed basis `Z` when `x12 = 1`). -/
theorem fullSuite_dual_modeC_simultaneous {t : ℕ} (ht : 0 < t)
    (A Z F : Square t) {s η η_diag γ_p γ_d : ℝ}
    (hs : 0 < s) (hγp : 0 ≤ γ_p) (hγd : 0 ≤ γ_d) (hA : A.det ≠ 0)
    (hZ : Z = (1 + F) * (s • A)) (hFtri : F.IsUpperTriangular)
    (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (hdiag : ∀ i, |F i i| ≤ η_diag) (hηd : η_diag < 1)
    (x y : Space t)
    (hshort_p : ‖action Z x‖ ≤ γ_p * rootDet |Z.det| t)
    (hshort_d : ‖action (Z⁻¹)ᵀ y‖ ≤ γ_d * rootDet |(Z⁻¹)ᵀ.det| t) :
    Z.det ≠ 0 ∧
    ‖action A x‖ ≤ ((1 + η_diag) / (1 - η)) * γ_p * rootDet |A.det| t ∧
    ‖action (A⁻¹)ᵀ y‖ ≤ ((1 + η) / (1 - η_diag)) * γ_d * rootDet |(A⁻¹)ᵀ.det| t :=
  modeC_simultaneous_primal_dual_transfer ht A Z F hs hγp hγd hA hZ hFtri hF hη hdiag hηd
    x y hshort_p hshort_d

-- =====================================================================
-- Section 4: Unified All-3-Compressors Suite Metrics
-- =====================================================================

/-- Concrete verified code sizes (full + shared-`compRoundTriCode`-deduplicated),
compact `int16_t` `U` table footprints, and non-vacuous Dual config witnesses across
all 3 compressor libraries inside `fullSuiteImage`. -/
theorem fullSuite_metrics :
    babaiBundleCode.length = 357 ∧
    Compressor.Primal.primalPipelineCode.length = 1555 ∧
    modeACodeBundle.length = 1198 ∧
    modeBCodeBundle.length = 1414 ∧
    modeCSelectCode.length = 142 ∧
    fullCompressorsCode.length = 4666 ∧
    4 * fullCompressorsCode.length = 18664 ∧
    fullSuiteProgram.length = 4685 ∧
    4 * fullSuiteProgram.length = 18740 ∧
    4 * (fullCompressorsCode.length - 2 * Compressor.Primal.compRoundTriCode.length) = 15744 ∧
    WtuCfg.Valid { k := 16, w_inv := 2 } ∧
    ScaleCfg.Valid { k := 32, L_D := 4, L_Z := 2, w_sqrt := 2, L_res := 2, modeB := 0 } ∧
    ScaleCfg.Valid { k := 32, L_D := 4, L_Z := 2, w_sqrt := 2, L_res := 2, modeB := 1 } :=
  ⟨babaiBundleCode_length, Compressor.Primal.primalPipelineCode_length,
    modeACodeBundle_length, modeBCodeBundle_length, modeCSelectCode_length,
    fullCompressorsCode_length, by rw [fullCompressorsCode_length],
    fullSuiteProgram_length, by rw [fullSuiteProgram_length],
    by rw [fullCompressorsCode_length, Compressor.Primal.compRoundTriCode_length],
    dual_wtuCfg_valid_examples.1,
    dual_scaleCfg_valid_examples.1, dual_scaleCfg_valid_examples.2⟩

end Compressor.Integration
