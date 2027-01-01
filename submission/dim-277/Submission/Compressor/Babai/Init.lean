import Submission.Compressor.Babai.InitSelect

/-!
# Project 3: Babai Compression — Relocatable RV64IM Parameter Initializer (`Init`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`.
Zero floating-point, zero `sqrt`, zero `log₂`, zero callee-saved register clobbers (`IsBabaiSaved`),
zero stack/scratch memory: writes ONLY to `[statePtr, statePtr + stateBytes d)`.

Provides:
- `babaiInitCode` (115 instructions):
  - Calling convention:
    - `a0 (x10) = statePtr` (writable `stateWords d` 64-bit words)
    - `a1 (x11) = muPtr` (readable `d * d` row-major `int64` words `MU[j * d + k] = M[j, k]`, `P = 63`)
    - `a2 (x12) = dPtr` (readable `d` `uint64` squared GSO norms `D_k = r_k^2 * scale`, `0 < D_k < 2^42`)
    - `a3 (x13) = d` (`1 ≤ d < 2^20`)
    - `a4 (x14) = csSq` (`(c * s)^2 * scale`, `0 < csSq < 2^42`)
    - `ra (x1)  = pcAt ret`
  - Returns `a0 (x10) = B` (`initBudget D csSq`) and populates `BabaiState` at `statePtr` so that
    `StateValid sf statePtr (initParams M D csSq)` holds!
- Exact cycle bound: `initCycles d = 6 * triWords d + 258 * d + 28`
  (`28,636` cycles at `d = 64`, `39,628` cycles at `d = 80`).
-/

namespace Compressor.Babai

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Cycle Bound & Relocatable `babaiInitCode` (115 Instrs)
-- =====================================================================

/-- Exact worst-case RV64IM cycle bound for `babaiInitCode`:
`6 * triWords d + 258 * d + 28` (`28,636` at `d = 64`, `39,628` at `d = 80`). -/
def initCycles (d : Nat) : Nat :=
  6 * triWords d + 258 * d + 28

/-- Prologue [0..3] (4 instrs): `x15 = 9 * csSq`, `x16 = statePtr + 32`, `x17 = 0`. -/
def initPrologueCode : List Instruction :=
  [ .base (.SLLI .x15 .x14 (3#6))                   -- 0: 8 * csSq
  , .base (.ADD  .x15 .x15 .x14)                    -- 1: 9 * csSq
  , .base (.ADDI .x16 .x10 (32 : BitVec 12))        -- 2: metaCur = statePtr + 32
  , .base (.ADDI .x17 .x0  (0 : BitVec 12))         -- 3: phiSum = 0
  ]

/-- Loop 1 head [4..4] (1 instr): load `D_k = *dCur`. -/
def initLoadDCode : List Instruction :=
  [ .base (.LD   .x5  .x12 (0 : BitVec 12))         -- 4: x5 = D_k
  ]

/-- Loop 1 footer [73..80] (8 instrs): store `meta[k]`, accumulate `phiSum`, advance & loop. -/
def initLoop1FooterCode : List Instruction :=
  [ .base (.SD   .x16 .x6  (0 : BitVec 12))         -- 73: *metaCur = meta[k]
  , .base (.ADD  .x17 .x17 .x7)                     -- 74: phiSum += phi_k
  , .base (.ADDI .x16 .x16 (8 : BitVec 12))         -- 75: metaCur += 8
  , .base (.ADDI .x12 .x12 (8 : BitVec 12))         -- 76: dCur += 8
  , .base (.SLLI .x28 .x13 (3#6))                   -- 77: 8 * d
  , .base (.ADD  .x28 .x28 .x10)                    -- 78: statePtr + 8 * d
  , .base (.ADDI .x28 .x28 (32 : BitVec 12))        -- 79: mBase = statePtr + 32 + 8 * d
  , .base (.BNE  .x16 .x28 (relBranchOff 80 4))     -- 80: if metaCur != mBase goto 4
  ]

/-- Header computation & writes [81..96] (16 instrs, 20 cyc): compute `B`, `W`, write `(d, B, W, 63)`. -/
def initHeaderCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (13 : BitVec 12))        -- 81: 13
  , .base (.MUL  .x5  .x5  .x13)                    -- 82: 13 * d (2 cyc)
  , .base (.SLLI .x5  .x5  (9#6))                   -- 83: 13 * 512 * d
  , .base (.SLLI .x6  .x17 (3#6))                   -- 84: 8 * phiSum
  , .base (.ADD  .x6  .x6  .x17)                    -- 85: 9 * phiSum
  , .base (.ADD  .x5  .x5  .x6)                     -- 86: 13*512*d + 9*phiSum
  , .base (.ADDI .x6  .x0  (9 : BitVec 12))         -- 87: 9
  , .base (.SLLI .x6  .x6  (10#6))                  -- 88: 9216
  , .base (.DIVU .x5  .x5  .x6)                     -- 89: B (4 cyc)
  , .base (.ADDI .x6  .x5  (63 : BitVec 12))        -- 90: B + 63
  , .base (.SRLI .x6  .x6  (6#6))                   -- 91: W = (B + 63) / 64
  , .base (.ADDI .x7  .x0  (63 : BitVec 12))        -- 92: P = 63
  , .base (.SD   .x10 .x13 (0 : BitVec 12))         -- 93: hdr[0] = d
  , .base (.SD   .x10 .x5  (8 : BitVec 12))         -- 94: hdr[1] = B
  , .base (.SD   .x10 .x6  (16 : BitVec 12))        -- 95: hdr[2] = W
  , .base (.SD   .x10 .x7  (24 : BitVec 12))        -- 96: hdr[3] = 63
  ]

/-- Loop 2 upper-triangle copy [97..112] (16 instrs): copy `MU[j*d + k]` (`k < j < d`) to `mBase`. -/
def initCopyCode : List Instruction :=
  [ .base (.SLLI .x12 .x13 (3#6))                   -- 97: rowStride = 8 * d
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))         -- 98: k = 0
  , .base (.ADDI .x15 .x14 (1 : BitVec 12))         -- 99: j = k + 1
  , .base (.BGEU .x15 .x13 (relBranchOff 100 111))  -- 100: if j >= d goto 111
  , .base (.MUL  .x17 .x15 .x13)                    -- 101: j * d (2 cyc)
  , .base (.ADD  .x17 .x17 .x14)                    -- 102: j * d + k
  , .base (.SLLI .x17 .x17 (3#6))                   -- 103: 8 * (j * d + k)
  , .base (.ADD  .x17 .x17 .x11)                    -- 104: src = muPtr + 8*(j*d + k)
  , .base (.LD   .x28 .x17 (0 : BitVec 12))         -- 105: val = *src
  , .base (.SD   .x16 .x28 (0 : BitVec 12))         -- 106: *dst = val
  , .base (.ADDI .x16 .x16 (8 : BitVec 12))         -- 107: dst += 8
  , .base (.ADD  .x17 .x17 .x12)                    -- 108: src += 8 * d
  , .base (.ADDI .x15 .x15 (1 : BitVec 12))         -- 109: j += 1
  , .base (.BLTU .x15 .x13 (relBranchOff 110 105))  -- 110: if j < d goto 105
  , .base (.ADDI .x14 .x14 (1 : BitVec 12))         -- 111: k += 1
  , .base (.BLTU .x14 .x13 (relBranchOff 112 99))   -- 112: if k < d goto 99
  ]

/-- Epilogue [113..114] (2 instrs): return `a0 = B`. -/
def initEpilogueCode : List Instruction :=
  [ .base (.ADDI .x10 .x5  (0 : BitVec 12))         -- 113: a0 = B
  , .base (.JALR .x0  .x1  (0 : BitVec 12))         -- 114: ret
  ]

/-- Complete 115-instruction relocatable RV64IM Tier-1 `2M-Adapt` Babai initializer. -/
def babaiInitCode : List Instruction :=
  initPrologueCode ++         -- [0..3]     (4)
  initLoadDCode ++            -- [4..4]     (1)
  initSelectCoordCode ++      -- [5..72]    (68)
  initLoop1FooterCode ++      -- [73..80]   (8)
  initHeaderCode ++           -- [81..96]   (16)
  initCopyCode ++             -- [97..112]  (16)
  initEpilogueCode            -- [113..114] (2)

theorem babaiInitCode_length : babaiInitCode.length = 115 := rfl

theorem babaiInitCode_encodable : babaiInitCode.all isEncodable = true := by
  unfold babaiInitCode initPrologueCode initLoadDCode initLoop1FooterCode
    initHeaderCode initCopyCode initEpilogueCode
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, initSelectCoordCode_encodable⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · decide
  · decide
  · simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even]; rfl
  · decide
  · simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even]; rfl
  · decide

-- =====================================================================
-- Section 2: Subslice Extractors & Small Arithmetic Helpers
-- =====================================================================

private theorem init_slice_prologue {image : Image} {base : Nat}
    (h : SliceAt image base babaiInitCode) : SliceAt image (base + 0) initPrologueCode :=
  h.of_subslice_eq (by decide) rfl

private theorem init_slice_loadD {image : Image} {base : Nat}
    (h : SliceAt image base babaiInitCode) : SliceAt image (base + 4) initLoadDCode :=
  h.of_subslice_eq (by decide) rfl

private theorem init_slice_select {image : Image} {base : Nat}
    (h : SliceAt image base babaiInitCode) : SliceAt image (base + 5) initSelectCoordCode :=
  h.of_subslice_eq (by decide) rfl

private theorem init_slice_l1foot {image : Image} {base : Nat}
    (h : SliceAt image base babaiInitCode) : SliceAt image (base + 73) initLoop1FooterCode :=
  h.of_subslice_eq (by decide) rfl

private theorem init_slice_header {image : Image} {base : Nat}
    (h : SliceAt image base babaiInitCode) : SliceAt image (base + 81) initHeaderCode :=
  h.of_subslice_eq (by decide) rfl

private theorem init_slice_copy {image : Image} {base : Nat}
    (h : SliceAt image base babaiInitCode) : SliceAt image (base + 97) initCopyCode :=
  h.of_subslice_eq (by decide) rfl

private theorem init_slice_epilogue {image : Image} {base : Nat}
    (h : SliceAt image base babaiInitCode) : SliceAt image (base + 113) initEpilogueCode :=
  h.of_subslice_eq (by decide) rfl

private theorem memOnlyIn_widen {s1 s2 : State} {lo hi lo' hi' : Nat}
    (h : MemOnlyIn s1 s2 lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    MemOnlyIn s1 s2 lo' hi' :=
  fun a ha hdisj => h a ha (by omega)

private theorem rowOff_mono {d a b : Nat} (hab : a ≤ b) (hb : b ≤ d) :
    rowOff d a ≤ rowOff d b := by
  suffices ∀ m, a + m ≤ d → rowOff d a ≤ rowOff d (a + m) by
    have h := this (b - a) (by omega)
    rwa [show a + (b - a) = b by omega] at h
  intro m; induction m with
  | zero => intro _; exact le_rfl
  | succ m ihm =>
    intro hm
    have h1 := ihm (by omega)
    have h2 := rowOff_succ (d := d) (k := a + m) (by omega)
    rw [show a + (m + 1) = (a + m) + 1 by omega, h2]; omega

-- =====================================================================
-- Section 3: Header Computation & Writes [81..96]
-- =====================================================================

/-- Header computation & writes [81..96] (16 steps, 20 cycles). -/
private theorem init_header_spec {regions : MemoryRegions} {image : Image}
    {base statePtr d phiSum : Nat} {s : State}
    (hslice : SliceAt image base babaiInitCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) true)
    (hd_pos : 0 < d) (hd_lt : d < 2 ^ 20) (hphi_le : phiSum ≤ 24576 * d)
    (hpc : s.pc = pcAt (base + 81))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 d)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 phiSum) :
    let B := (13 * 512 * d + 9 * phiSum) / 9216
    ∃ sf : State, GuardedRuns regions image s sf 16 20 ∧
      sf.pc = pcAt (base + 97) ∧
      MemOnlyIn s sf statePtr (statePtr + 32) ∧
      rdW sf (statePtr + 0) = BitVec.ofNat 64 d ∧
      rdW sf (statePtr + 8) = BitVec.ofNat 64 B ∧
      rdW sf (statePtr + 16) = BitVec.ofNat 64 (wordsPerVec B) ∧
      rdW sf (statePtr + 24) = BitVec.ofNat 64 63 ∧
      sf.getReg .x5 = BitVec.ofNat 64 B ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → sf.getReg r = s.getReg r) := by
  dsimp only
  set B := (13 * 512 * d + 9 * phiSum) / 9216
  have hh := init_slice_header hslice
  have hpc0 : s.pc = pcAt (base + 81 + 0) := hpc
  have hge4 : 4 ≤ stateWords d := by unfold stateWords; omega
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hh (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hh (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hh (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hh (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hh (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hh (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hh (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hh (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ :=
    step_divu_ex (regions := regions) (fetch_of_slice hh (k := 8) (by decide) hpc8) hpc8 (by decide)
  have hx5_9_val : s9.getReg .x5 = BitVec.ofNat 64 B := by
    have h2 : s2.getReg .x5 = BitVec.ofNat 64 (13 * d) := by
      rw [hx5_2, hx5_1, show signExtend12 (13 : BitVec 12) = BitVec.ofNat 64 13 by decide,
          hr1 .x13 (by decide), hx13, ← BitVec.ofNat_mul]
    have h3 : s3.getReg .x5 = BitVec.ofNat 64 (13 * 512 * d) := by
      rw [hx5_3, h2, bv64_sll_nat (a := 13 * d) (k := 9) (by decide) (by omega)]; congr 1; ring
    have h17_3 : s3.getReg .x17 = BitVec.ofNat 64 phiSum :=
      (hr3 .x17 (by decide)).trans ((hr2 .x17 (by decide)).trans ((hr1 .x17 (by decide)).trans hx17))
    have h4 : s4.getReg .x6 = BitVec.ofNat 64 (8 * phiSum) := by
      rw [hx6_4, h17_3, bv64_sll_nat (a := phiSum) (k := 3) (by decide) (by omega)]; congr 1; ring
    have h5 : s5.getReg .x6 = BitVec.ofNat 64 (9 * phiSum) := by
      rw [hx6_5, h4, hr4 .x17 (by decide), h17_3, bv64_add]; congr 1; omega
    have h6 : s6.getReg .x5 = BitVec.ofNat 64 (13 * 512 * d + 9 * phiSum) := by
      rw [hx5_6, hr5 .x5 (by decide), hr4 .x5 (by decide), h3, h5, bv64_add]
    have h8 : s8.getReg .x6 = BitVec.ofNat 64 9216 := by
      rw [hx6_8, hx6_7, show signExtend12 (9 : BitVec 12) = BitVec.ofNat 64 9 by decide,
          bv64_sll_nat (a := 9) (k := 10) (by decide) (by decide)]; rfl
    rw [hx5_9, hr8 .x5 (by decide), hr7 .x5 (by decide), h6, h8,
        bv64_divu_nat (by omega) (by decide) (by decide)]
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hh (k := 9) (by decide) hpc9) hpc9 (by decide) hx5_9_val (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hh (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hh (k := 11) (by decide) hpc11) hpc11 (by decide)
  have hkeep12 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s12.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr12 r h7).trans ((hr11 r h6).trans ((hr10 r h6).trans ((hr9 r h5).trans ((hr8 r h6).trans
      ((hr7 r h6).trans ((hr6 r h5).trans ((hr5 r h6).trans ((hr4 r h6).trans ((hr3 r h5).trans
        ((hr2 r h5).trans (hr1 r h5)))))))))))
  have hmem12 : s12.mem = s.mem :=
    hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans
      (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
  have h10_12 : s12.getReg .x10 = BitVec.ofNat 64 statePtr :=
    (hkeep12 .x10 (by decide) (by decide) (by decide)).trans hx10
  obtain ⟨s13, r13, hpc13, hwr13, hoth13, hr13⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hh (k := 12) (by decide) hpc12) hpc12
      hStBuf (by omega : 0 < stateWords d) (by rw [h10_12, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨s14, r14, hpc14, hwr14, hoth14, hr14⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hh (k := 13) (by decide) hpc13) hpc13
      hStBuf (by omega : 1 < stateWords d)
      (by rw [hr13 .x10, h10_12, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add])
  obtain ⟨s15, r15, hpc15, hwr15, hoth15, hr15⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hh (k := 14) (by decide) hpc14) hpc14
      hStBuf (by omega : 2 < stateWords d)
      (by rw [hr14 .x10, hr13 .x10, h10_12, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add])
  obtain ⟨s16, r16, hpc16, hwr16, hoth16, hr16⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hh (k := 15) (by decide) hpc15) hpc15
      hStBuf (by omega : 3 < stateWords d)
      (by rw [hr15 .x10, hr14 .x10, hr13 .x10, h10_12, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 by decide, bv64_add])
  have hB_le : B ≤ 25 * d := by
    dsimp only [B]; rw [Nat.div_le_iff_le_mul_add_pred (by decide)]; omega
  have hx6_11_val : s11.getReg .x6 = BitVec.ofNat 64 (wordsPerVec B) := by
    rw [hx6_11, hx6_10]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (show B + 63 < 2 ^ 64 by omega),
        show (6#6).toNat = 6 from rfl, Nat.shiftRight_eq_div_pow, show (2 ^ 6 : Nat) = 64 from rfl,
        bv64_toNat_eq (show wordsPerVec B < 2 ^ 64 by unfold wordsPerVec; omega)]
    rfl
  have hst_lt : statePtr + 8 * stateWords d ≤ 2 ^ 64 := hStBuf.lt_pow64
  have hmo : MemOnlyIn s s16 statePtr (statePtr + 32) := by
    intro a ha hdisj
    rw [hoth16 a ha (by omega), hoth15 a ha (by omega), hoth14 a ha (by omega), hoth13 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmem12]
  have r16_all : GuardedRuns regions image s s16 16 20 :=
    (((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16)
  refine ⟨s16, r16_all, by simpa only [Nat.add_assoc] using hpc16, hmo,
    by rw [hoth16 _ (by omega) (by omega), hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega),
           show statePtr + 0 = statePtr + 8 * 0 by omega, hwr13,
           hkeep12 .x13 (by decide) (by decide) (by decide), hx13],
    by rw [hoth16 _ (by omega) (by omega), hoth15 _ (by omega) (by omega),
           show statePtr + 8 = statePtr + 8 * 1 by omega, hwr14, hr13 .x5,
           hr12 .x5 (by decide), hr11 .x5 (by decide), hr10 .x5 (by decide), hx5_9_val],
    by rw [hoth16 _ (by omega) (by omega), show statePtr + 16 = statePtr + 8 * 2 by omega, hwr15,
           hr14 .x6, hr13 .x6, hr12 .x6 (by decide), hx6_11_val],
    by rw [show statePtr + 24 = statePtr + 8 * 3 by omega, hwr16, hr15 .x7, hr14 .x7, hr13 .x7, hx7_12,
           show signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 by decide],
    (hr16 .x5).trans ((hr15 .x5).trans ((hr14 .x5).trans ((hr13 .x5).trans
      ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans hx5_9_val)))))),
    fun r h5 h6 h7 => (hr16 r).trans ((hr15 r).trans ((hr14 r).trans ((hr13 r).trans (hkeep12 r h5 h6 h7))))⟩

-- =====================================================================
-- Section 4: Upper-Triangle Copy Loop [97..112]
-- =====================================================================

/-- Inner loop of upper-triangle copy [105..110]: copies `MU[j*d + k]` for `j = k+1 .. d-1`. -/
private theorem init_copy_inner_spec {regions : MemoryRegions} {image : Image}
    {base statePtr muPtr d k : Nat} {s : State}
    (hslice : SliceAt image base babaiInitCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) true)
    (hMuBuf : BufOk regions image muPtr (d * d) false)
    (hDisj : muPtr + 8 * (d * d) ≤ statePtr ∨ statePtr + stateBytes d ≤ muPtr)
    (hd_lt : d < 2 ^ 20) (hk : k + 1 < d)
    (hpc : s.pc = pcAt (base + 105))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (8 * d))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 d)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (k + 1))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 (muPtr + 8 * ((k + 1) * d + k))) :
    ∃ sf : State, GuardedRuns regions image s sf (6 * (d - 1 - k)) (6 * (d - 1 - k)) ∧
      sf.pc = pcAt (base + 111) ∧
      MemOnlyIn s sf (mBase statePtr d + 8 * rowOff d k) (mBase statePtr d + 8 * rowOff d (k + 1)) ∧
      (∀ j : Fin d, k < j.val →
        rdW sf (mEntryAddr statePtr d k j.val) = rdW s (muPtr + 8 * (j.val * d + k))) ∧
      sf.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d (k + 1)) ∧
      (∀ r, r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x28 → sf.getReg r = s.getReg r) := by
  have hc := init_slice_copy hslice
  have hst_lt : statePtr + 8 * stateWords d ≤ 2 ^ 64 := hStBuf.lt_pow64
  have hmu_lt : muPtr + 8 * (d * d) ≤ 2 ^ 64 := hMuBuf.lt_pow64
  have hrow_le : rowOff d (k + 1) ≤ triWords d := rowOff_le_triWords (by omega)
  have hrow_succ := rowOff_succ (d := d) (k := k) (by omega)
  let Inv : Nat → State → Prop := fun cnt st =>
    st.pc = pcAt (base + if cnt < d - 1 - k then 105 else 111) ∧
    MemOnlyIn s st (mBase statePtr d + 8 * rowOff d k) (mBase statePtr d + 8 * rowOff d (k + 1)) ∧
    (∀ i, i < cnt →
      rdW st (mBase statePtr d + 8 * (rowOff d k + i)) = rdW s (muPtr + 8 * ((k + 1 + i) * d + k))) ∧
    st.getReg .x15 = BitVec.ofNat 64 (k + 1 + cnt) ∧
    st.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d + 8 * (rowOff d k + cnt)) ∧
    st.getReg .x17 = BitVec.ofNat 64 (muPtr + 8 * ((k + 1 + cnt) * d + k)) ∧
    (∀ r, r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x28 → st.getReg r = s.getReg r)
  have hloop : ∀ cnt, cnt ≤ d - 1 - k →
      ∃ sm, GuardedRuns regions image s sm (6 * cnt) (6 * cnt) ∧ Inv cnt sm := by
    intro cnt hcnt
    induction cnt with
    | zero =>
      exact ⟨s, GuardedRuns.zero regions image s,
        by simp only [show 0 < d - 1 - k by omega, ↓reduceIte]; exact hpc,
        MemOnlyIn.refl _ _ _, fun _ hi => absurd hi (Nat.not_lt_zero _),
        hx15, by simpa only [Nat.add_zero] using hx16, by simpa only [Nat.add_zero] using hx17,
        fun _ _ _ _ _ => rfl⟩
    | succ c ihc =>
      obtain ⟨sm, rm, hpcm, hmom, hcopym, hx15m, hx16m, hx17m, hregm⟩ := ihc (Nat.le_of_succ_le hcnt)
      have hc_lt : c < d - 1 - k := hcnt
      have hpc8 : sm.pc = pcAt (base + 97 + 8) := by
        have h1 : sm.pc = pcAt (base + 105) := by simpa only [hc_lt, ↓reduceIte] using hpcm
        exact h1
      have hmu_idx : (k + 1 + c) * d + k < d * d := by
        have h1 : k + 1 + c + 1 ≤ d := by omega
        nlinarith
      have hdst_idx : 4 + d + (rowOff d k + c) < stateWords d := by unfold stateWords; omega
      obtain ⟨t1, rt1, hpct1, hmt1, hx28_1, hrt1⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hc (k := 8) (by decide) hpc8) hpc8
          hMuBuf hmu_idx (by rw [hx17m, sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨t2, rt2, hpct2, hwr2, hoth2, hrt2⟩ :=
        step_sd_buf_ex (regions := regions) (fetch_of_slice hc (k := 9) (by decide) hpct1) hpct1
          hStBuf hdst_idx (by rw [hrt1 .x16 (by decide), hx16m, sext12_zero, BitVec.add_zero]; dsimp only [mBase]; congr 1; omega)
      obtain ⟨t3, rt3, hpct3, hmt3, hx16_3, hrt3⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hc (k := 10) (by decide) hpct2) hpct2
          (by decide) ((hrt2 .x16).trans ((hrt1 .x16 (by decide)).trans hx16m)) (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx17_4, hrt4⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hc (k := 11) (by decide) hpct3) hpct3 (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hx15_5, hrt5⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hc (k := 12) (by decide) hpct4) hpct4
          (by decide) ((hrt4 .x15 (by decide)).trans ((hrt3 .x15 (by decide)).trans
            ((hrt2 .x15).trans ((hrt1 .x15 (by decide)).trans hx15m)))) (by decide)
      have hmem5 : t5.mem = t2.mem := hmt5.trans (hmt4.trans hmt3)
      have hmo5 : MemOnlyIn s t5 (mBase statePtr d + 8 * rowOff d k) (mBase statePtr d + 8 * rowOff d (k + 1)) := by
        refine hmom.trans ?_
        intro a ha hdisj
        have h1 : rdW t5 a = rdW t2 a := by unfold rdW MachineState.getMem; rw [hmem5]
        have h2 : rdW t1 a = rdW sm a := by unfold rdW MachineState.getMem; rw [hmt1]
        rw [h1, hoth2 a ha (by dsimp only [mBase] at hdisj ⊢; omega), h2]
      have hsrc_orig : rdW sm (muPtr + 8 * ((k + 1 + c) * d + k)) =
          rdW s (muPtr + 8 * ((k + 1 + c) * d + k)) := by
        refine hmom (muPtr + 8 * ((k + 1 + c) * d + k)) (by omega) ?_
        dsimp only [mBase]; unfold stateBytes stateWords at hDisj; omega
      have hcopy5 : ∀ i, i < c + 1 →
          rdW t5 (mBase statePtr d + 8 * (rowOff d k + i)) = rdW s (muPtr + 8 * ((k + 1 + i) * d + k)) := by
        intro i hi
        have h1 : rdW t5 (mBase statePtr d + 8 * (rowOff d k + i)) =
            rdW t2 (mBase statePtr d + 8 * (rowOff d k + i)) := by unfold rdW MachineState.getMem; rw [hmem5]
        rw [h1]
        by_cases hic : i = c
        · subst hic
          have heq : mBase statePtr d + 8 * (rowOff d k + i) = statePtr + 8 * (4 + d + (rowOff d k + i)) := by
            dsimp only [mBase]; omega
          rw [heq, hwr2, hx28_1, hsrc_orig]
        · rw [hoth2 _ (by dsimp only [mBase]; unfold stateWords at hst_lt; omega) (by dsimp only [mBase]; omega)]
          have h2 : rdW t1 (mBase statePtr d + 8 * (rowOff d k + i)) =
              rdW sm (mBase statePtr d + 8 * (rowOff d k + i)) := by unfold rdW MachineState.getMem; rw [hmt1]
          rw [h2]; exact hcopym i (by omega)
      have hx15_5' : t5.getReg .x15 = BitVec.ofNat 64 (k + 1 + (c + 1)) := by
        rw [hx15_5]; congr 1
      have hx16_5 : t5.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d + 8 * (rowOff d k + (c + 1))) := by
        rw [hrt5 .x16 (by decide), hrt4 .x16 (by decide), hx16_3]; congr 1
      have hx17_5 : t5.getReg .x17 = BitVec.ofNat 64 (muPtr + 8 * ((k + 1 + (c + 1)) * d + k)) := by
        rw [hrt5 .x17 (by decide), hx17_4, hrt3 .x17 (by decide), hrt2 .x17, hrt1 .x17 (by decide), hx17m,
            hrt3 .x12 (by decide), hrt2 .x12, hrt1 .x12 (by decide),
            hregm .x12 (by decide) (by decide) (by decide) (by decide), hx12, bv64_add]
        congr 1; ring
      have hreg5 : ∀ r, r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x28 → t5.getReg r = s.getReg r :=
        fun r h15 h16 h17 h28 => (hrt5 r h15).trans ((hrt4 r h17).trans ((hrt3 r h16).trans
          ((hrt2 r).trans ((hrt1 r h28).trans (hregm r h15 h16 h17 h28)))))
      have r5_all : GuardedRuns regions image sm t5 5 5 := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5
      have hx13_5 : t5.getReg .x13 = BitVec.ofNat 64 d :=
        (hreg5 .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13
      have hpct5' : t5.pc = pcAt (base + 110) := by simpa only [Nat.add_assoc] using hpct5
      have hst_eq : 6 * c + 6 = 6 * (c + 1) := by omega
      by_cases hmore : c + 1 < d - 1 - k
      · have hlt_c : (t5.getReg .x15).toNat < (t5.getReg .x13).toNat := by
          rw [hx15_5', hx13_5, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
          step_bltu_taken_ex (regions := regions) (fetch_of_slice hc (k := 13) (by decide) hpct5) hpct5' hlt_c
            (pcAt_add_signExtend13_rel (base := base) (fromIdx := 110) (toIdx := 105) (by omega) (by omega))
        exact ⟨t6, hst_eq ▸ rm.thenDo (r5_all.thenDo rt6), by simp only [hmore, ↓reduceIte]; exact hpct6,
          hmo5.trans (MemOnlyIn.of_mem_eq hmt6 _ _),
          fun i hi => by
            have hmem6 : rdW t6 (mBase statePtr d + 8 * (rowOff d k + i)) =
                rdW t5 (mBase statePtr d + 8 * (rowOff d k + i)) := by
              unfold rdW MachineState.getMem; rw [hmt6]
            rw [hmem6]; exact hcopy5 i hi,
          (hrt6 .x15).trans hx15_5', (hrt6 .x16).trans hx16_5, (hrt6 .x17).trans hx17_5,
          fun r h15 h16 h17 h28 => (hrt6 r).trans (hreg5 r h15 h16 h17 h28)⟩
      · have hge_c : (t5.getReg .x13).toNat ≤ (t5.getReg .x15).toNat := by
          rw [hx13_5, hx15_5', bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
          step_bltu_nt_ex (regions := regions) (fetch_of_slice hc (k := 13) (by decide) hpct5) hpct5 hge_c
        exact ⟨t6, hst_eq ▸ rm.thenDo (r5_all.thenDo rt6),
          by simp only [hmore, ↓reduceIte]; exact by simpa only [Nat.add_assoc] using hpct6,
          hmo5.trans (MemOnlyIn.of_mem_eq hmt6 _ _),
          fun i hi => by
            have hmem6 : rdW t6 (mBase statePtr d + 8 * (rowOff d k + i)) =
                rdW t5 (mBase statePtr d + 8 * (rowOff d k + i)) := by
              unfold rdW MachineState.getMem; rw [hmt6]
            rw [hmem6]; exact hcopy5 i hi,
          (hrt6 .x15).trans hx15_5', (hrt6 .x16).trans hx16_5, (hrt6 .x17).trans hx17_5,
          fun r h15 h16 h17 h28 => (hrt6 r).trans (hreg5 r h15 h16 h17 h28)⟩
  obtain ⟨sf, rf, hpcf, hmof, hcopyf, _, hx16f, _, hregf⟩ := hloop (d - 1 - k) le_rfl
  refine ⟨sf, rf, by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcf, hmof, ?_,
    by rw [hx16f, hrow_succ], hregf⟩
  intro j hkj
  have hi_lt : j.val - k - 1 < d - 1 - k := by have := j.isLt; omega
  have h := hcopyf (j.val - k - 1) hi_lt
  have hidx : k + 1 + (j.val - k - 1) = j.val := by omega
  rwa [hidx] at h

/-- One outer iteration [99..112] of upper-triangle copy for row `k < d`. -/
private theorem init_copy_outer_step {regions : MemoryRegions} {image : Image}
    {base statePtr muPtr d k : Nat} {s sm : State}
    (hslice : SliceAt image base babaiInitCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) true)
    (hMuBuf : BufOk regions image muPtr (d * d) false)
    (hDisj : muPtr + 8 * (d * d) ≤ statePtr ∨ statePtr + stateBytes d ≤ muPtr)
    (hd_lt : d < 2 ^ 20) (hk : k < d)
    (hpcm : sm.pc = pcAt (base + 99))
    (hmom : MemOnlyIn s sm (mBase statePtr d) (statePtr + stateBytes d))
    (hcopym : ∀ (k' j : Fin d), k'.val < k → k' < j →
      rdW sm (mEntryAddr statePtr d k'.val j.val) = rdW s (muPtr + 8 * (j.val * d + k'.val)))
    (hx11m : sm.getReg .x11 = BitVec.ofNat 64 muPtr)
    (hx12m : sm.getReg .x12 = BitVec.ofNat 64 (8 * d))
    (hx13m : sm.getReg .x13 = BitVec.ofNat 64 d)
    (hx14m : sm.getReg .x14 = BitVec.ofNat 64 k)
    (hx16m : sm.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k))
    (hx5m : sm.getReg .x5 = s.getReg .x5)
    (hsavedm : ∀ r, IsBabaiSaved r → sm.getReg r = s.getReg r) :
    ∃ sf : State, GuardedRunsLe regions image sm sf (6 * (d - 1 - k) + 9) (6 * (d - 1 - k) + 9) ∧
      sf.pc = pcAt (base + if k + 1 < d then 99 else 113) ∧
      MemOnlyIn s sf (mBase statePtr d) (statePtr + stateBytes d) ∧
      (∀ (k' j : Fin d), k'.val < k + 1 → k' < j →
        rdW sf (mEntryAddr statePtr d k'.val j.val) = rdW s (muPtr + 8 * (j.val * d + k'.val))) ∧
      sf.getReg .x11 = BitVec.ofNat 64 muPtr ∧ sf.getReg .x12 = BitVec.ofNat 64 (8 * d) ∧
      sf.getReg .x13 = BitVec.ofNat 64 d ∧ sf.getReg .x14 = BitVec.ofNat 64 (k + 1) ∧
      sf.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d (k + 1)) ∧
      sf.getReg .x5 = s.getReg .x5 ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  have hc := init_slice_copy hslice
  have hpc99 : sm.pc = pcAt (base + 97 + 2) := hpcm
  obtain ⟨t1, rt1, hpct1, hmt1, hx15_1, hrt1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hc (k := 2) (by decide) hpc99) hpc99
      (by decide) hx14m (by decide)
  have hx13_1 : t1.getReg .x13 = BitVec.ofNat 64 d := (hrt1 .x13 (by decide)).trans hx13m
  have hpct1' : t1.pc = pcAt (base + 100) := by simpa only [Nat.add_assoc] using hpct1
  have hjoin : ∃ st : State, GuardedRunsLe regions image t1 st
      (6 * (d - 1 - k) + 6) (6 * (d - 1 - k) + 6) ∧
      st.pc = pcAt (base + 111) ∧
      MemOnlyIn s st (mBase statePtr d) (statePtr + stateBytes d) ∧
      (∀ (k' j : Fin d), k'.val < k + 1 → k' < j →
        rdW st (mEntryAddr statePtr d k'.val j.val) = rdW s (muPtr + 8 * (j.val * d + k'.val))) ∧
      st.getReg .x11 = BitVec.ofNat 64 muPtr ∧ st.getReg .x12 = BitVec.ofNat 64 (8 * d) ∧
      st.getReg .x13 = BitVec.ofNat 64 d ∧ st.getReg .x14 = BitVec.ofNat 64 k ∧
      st.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d (k + 1)) ∧
      st.getReg .x5 = s.getReg .x5 ∧
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r) := by
    by_cases hlt_k : k + 1 < d
    · have hlt_c : (t1.getReg .x15).toNat < (t1.getReg .x13).toNat := by
        rw [hx15_1, hx13_1, bv64_toNat_eq (show k + 1 < 2 ^ 64 by omega),
            bv64_toNat_eq (show d < 2 ^ 64 by omega)]; exact hlt_k
      obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hc (k := 3) (by decide) hpct1) hpct1 hlt_c
      obtain ⟨t3, rt3, hpct3, hmt3, hx17_3, hrt3⟩ :=
        step_mul_ex (regions := regions) (fetch_of_slice hc (k := 4) (by decide) hpct2) hpct2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx17_4, hrt4⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hc (k := 5) (by decide) hpct3) hpct3 (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hx17_5, hrt5⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hc (k := 6) (by decide) hpct4) hpct4 (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hx17_6, hrt6⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hc (k := 7) (by decide) hpct5) hpct5 (by decide)
      have hkeep6 : ∀ r, r ≠ .x17 → t6.getReg r = t1.getReg r := fun r h17 =>
        (hrt6 r h17).trans ((hrt5 r h17).trans ((hrt4 r h17).trans ((hrt3 r h17).trans (hrt2 r))))
      have hmem6 : t6.mem = sm.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
      have hx17_6_val : t6.getReg .x17 = BitVec.ofNat 64 (muPtr + 8 * ((k + 1) * d + k)) := by
        have h3 : t3.getReg .x17 = BitVec.ofNat 64 ((k + 1) * d) := by
          rw [hx17_3, hrt2 .x15, hx15_1, hrt2 .x13, hx13_1, ← BitVec.ofNat_mul]
        have h4 : t4.getReg .x17 = BitVec.ofNat 64 ((k + 1) * d + k) := by
          rw [hx17_4, h3, hrt3 .x14 (by decide), hrt2 .x14, hrt1 .x14 (by decide), hx14m, bv64_add]
        have h5 : t5.getReg .x17 = BitVec.ofNat 64 (8 * ((k + 1) * d + k)) := by
          rw [hx17_5, h4]; exact slli3_eq_mul8 (by nlinarith)
        rw [hx17_6, h5, hrt5 .x11 (by decide), hrt4 .x11 (by decide), hrt3 .x11 (by decide),
            hrt2 .x11, hrt1 .x11 (by decide), hx11m, bv64_add]; congr 1; omega
      have hpct6' : t6.pc = pcAt (base + 105) := by simpa only [Nat.add_assoc] using hpct6
      obtain ⟨t7, rt7, hpc111, hmo7, hcopy7, hx16_7, hreg7⟩ :=
        init_copy_inner_spec hslice hStBuf hMuBuf hDisj hd_lt hlt_k hpct6'
          ((hkeep6 .x12 (by decide)).trans ((hrt1 .x12 (by decide)).trans hx12m))
          ((hkeep6 .x13 (by decide)).trans hx13_1)
          ((hkeep6 .x15 (by decide)).trans hx15_1)
          ((hkeep6 .x16 (by decide)).trans ((hrt1 .x16 (by decide)).trans hx16m))
          hx17_6_val
      have r6_all : GuardedRuns regions image t1 t6 5 6 :=
        (((rt2.thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
      have hrow_le := rowOff_le_triWords (d := d) (k := k + 1) (by omega)
      have hmo_tot : MemOnlyIn s t7 (mBase statePtr d) (statePtr + stateBytes d) :=
        hmom.trans ((MemOnlyIn.of_mem_eq hmem6 _ _).trans
          (memOnlyIn_widen hmo7 (by omega) (by dsimp only [mBase]; unfold stateBytes stateWords; omega)))
      have hst_lt : statePtr + 8 * stateWords d ≤ 2 ^ 64 := hStBuf.lt_pow64
      have hcopy_tot : ∀ (k' j : Fin d), k'.val < k + 1 → k' < j →
          rdW t7 (mEntryAddr statePtr d k'.val j.val) = rdW s (muPtr + 8 * (j.val * d + k'.val)) := by
        intro k' j hk' hkj
        by_cases heq : k'.val = k
        · rw [heq, hcopy7 j (by have : k'.val < j.val := hkj; omega)]
          have h1 : rdW t6 (muPtr + 8 * (j.val * d + k)) = rdW sm (muPtr + 8 * (j.val * d + k)) := by
            unfold rdW MachineState.getMem; rw [hmem6]
          rw [h1]
          have hmu_lt : muPtr + 8 * (d * d) ≤ 2 ^ 64 := hMuBuf.lt_pow64
          have hidx : j.val * d + k < d * d := by have := j.isLt; nlinarith
          have hmb_ge : statePtr ≤ mBase statePtr d := by dsimp only [mBase]; omega
          refine hmom _ (by omega) ?_
          omega
        · have hk'_lt : k'.val < k := by omega
          have hro : rowOff d k'.val + (j.val - k'.val - 1) < rowOff d k := by
            have h1 := rowOff_succ (d := d) (k := k'.val) k'.isLt
            have h2 := rowOff_mono (d := d) (by omega : k'.val + 1 ≤ k) (by omega)
            have := j.isLt; omega
          have haddr_lt : mEntryAddr statePtr d k'.val j.val < 2 ^ 64 := by
            have := rowOff_le_triWords (d := d) (k := k) (by omega)
            dsimp only [mEntryAddr, mBase]; unfold stateWords at hst_lt; omega
          rw [hmo7 _ haddr_lt (Or.inl (by dsimp only [mEntryAddr]; omega))]
          have h1 : rdW t6 (mEntryAddr statePtr d k'.val j.val) = rdW sm (mEntryAddr statePtr d k'.val j.val) := by
            unfold rdW MachineState.getMem; rw [hmem6]
          rw [h1]; exact hcopym k' j hk'_lt hkj
      refine ⟨t7, (GuardedRunsLe.of_exact (r6_all.thenDo rt7)).mono (by omega) (by omega),
        hpc111, hmo_tot, hcopy_tot,
        (hreg7 .x11 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep6 .x11 (by decide)).trans ((hrt1 .x11 (by decide)).trans hx11m)),
        (hreg7 .x12 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep6 .x12 (by decide)).trans ((hrt1 .x12 (by decide)).trans hx12m)),
        (hreg7 .x13 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep6 .x13 (by decide)).trans hx13_1),
        (hreg7 .x14 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep6 .x14 (by decide)).trans ((hrt1 .x14 (by decide)).trans hx14m)),
        hx16_7,
        (hreg7 .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hkeep6 .x5 (by decide)).trans ((hrt1 .x5 (by decide)).trans hx5m)),
        fun r hr => ?_⟩
      have hne : r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 := by
        unfold IsBabaiSaved at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hreg7 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2).trans ((hkeep6 r hne.2.2.1).trans ((hrt1 r hne.1).trans (hsavedm r hr)))
    · have hge_c : (t1.getReg .x13).toNat ≤ (t1.getReg .x15).toNat := by
        rw [hx13_1, hx15_1, bv64_toNat_eq (show d < 2 ^ 64 by omega),
            bv64_toNat_eq (show k + 1 < 2 ^ 64 by omega)]; omega
      obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice hc (k := 3) (by decide) hpct1) hpct1' hge_c
          (pcAt_add_signExtend13_rel (base := base) (fromIdx := 100) (toIdx := 111) (by omega) (by omega))
      have hrow_eq : rowOff d (k + 1) = rowOff d k := by rw [rowOff_succ hk]; omega
      refine ⟨t2, (GuardedRunsLe.of_exact rt2).mono (by omega) (by omega), hpct2,
        hmom.trans (MemOnlyIn.of_mem_eq (hmt2.trans hmt1) _ _),
        fun k' j hk' hkj => ?_,
        (hrt2 .x11).trans ((hrt1 .x11 (by decide)).trans hx11m),
        (hrt2 .x12).trans ((hrt1 .x12 (by decide)).trans hx12m),
        (hrt2 .x13).trans hx13_1,
        (hrt2 .x14).trans ((hrt1 .x14 (by decide)).trans hx14m),
        by rw [hrt2 .x16, hrt1 .x16 (by decide), hx16m, hrow_eq],
        (hrt2 .x5).trans ((hrt1 .x5 (by decide)).trans hx5m),
        fun r hr => (hrt2 r).trans ((hrt1 r (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hsavedm r hr))⟩
      have hk'_lt : k'.val < k := by
        have hjlt := j.isLt; have hlt : k'.val < j.val := hkj; omega
      have hmem2 : rdW t2 (mEntryAddr statePtr d k'.val j.val) =
          rdW sm (mEntryAddr statePtr d k'.val j.val) := by unfold rdW MachineState.getMem; rw [hmt2, hmt1]
      rw [hmem2]; exact hcopym k' j hk'_lt hkj
  obtain ⟨st, rst, hpc111, hmost, hcopyst, hx11st, hx12st, hx13st, hx14st, hx16st, hx5st, hsavedst⟩ := hjoin
  have hpc111' : st.pc = pcAt (base + 97 + 14) := hpc111
  obtain ⟨u1, ru1, hpcu1, hmu1, hx14_u1, hru1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hc (k := 14) (by decide) hpc111') hpc111'
      (by decide) hx14st (by decide)
  have hx13_u1 : u1.getReg .x13 = BitVec.ofNat 64 d := (hru1 .x13 (by decide)).trans hx13st
  have hpcu1' : u1.pc = pcAt (base + 112) := by simpa only [Nat.add_assoc] using hpcu1
  have r_step := ((GuardedRunsLe.of_exact rt1).thenDo rst).thenDo (GuardedRunsLe.of_exact ru1)
  by_cases hmore : k + 1 < d
  · have hlt_c : (u1.getReg .x14).toNat < (u1.getReg .x13).toNat := by
      rw [hx14_u1, hx13_u1, bv64_toNat_eq (show k + 1 < 2 ^ 64 by omega),
          bv64_toNat_eq (show d < 2 ^ 64 by omega)]; exact hmore
    obtain ⟨u2, ru2, hpcu2, hmu2, hru2⟩ :=
      step_bltu_taken_ex (regions := regions) (fetch_of_slice hc (k := 15) (by decide) hpcu1) hpcu1' hlt_c
        (pcAt_add_signExtend13_rel (base := base) (fromIdx := 112) (toIdx := 99) (by omega) (by omega))
    refine ⟨u2, (r_step.thenDo (GuardedRunsLe.of_exact ru2)).mono (by omega) (by omega),
      by simp only [hmore, ↓reduceIte]; exact hpcu2,
      hmost.trans (MemOnlyIn.of_mem_eq (hmu2.trans hmu1) _ _),
      fun k' j hk' hkj => by
        have hmem2 : rdW u2 (mEntryAddr statePtr d k'.val j.val) =
            rdW st (mEntryAddr statePtr d k'.val j.val) := by unfold rdW MachineState.getMem; rw [hmu2, hmu1]
        rw [hmem2]; exact hcopyst k' j hk' hkj,
      (hru2 .x11).trans ((hru1 .x11 (by decide)).trans hx11st),
      (hru2 .x12).trans ((hru1 .x12 (by decide)).trans hx12st),
      (hru2 .x13).trans hx13_u1, (hru2 .x14).trans hx14_u1,
      (hru2 .x16).trans ((hru1 .x16 (by decide)).trans hx16st),
      (hru2 .x5).trans ((hru1 .x5 (by decide)).trans hx5st),
      fun r hr => (hru2 r).trans ((hru1 r (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hsavedst r hr))⟩
  · have hge_c : (u1.getReg .x13).toNat ≤ (u1.getReg .x14).toNat := by
      rw [hx13_u1, hx14_u1, bv64_toNat_eq (show d < 2 ^ 64 by omega),
          bv64_toNat_eq (show k + 1 < 2 ^ 64 by omega)]; omega
    obtain ⟨u2, ru2, hpcu2, hmu2, hru2⟩ :=
      step_bltu_nt_ex (regions := regions) (fetch_of_slice hc (k := 15) (by decide) hpcu1) hpcu1 hge_c
    refine ⟨u2, (r_step.thenDo (GuardedRunsLe.of_exact ru2)).mono (by omega) (by omega),
      by simp only [hmore, ↓reduceIte]; exact by simpa only [Nat.add_assoc] using hpcu2,
      hmost.trans (MemOnlyIn.of_mem_eq (hmu2.trans hmu1) _ _),
      fun k' j hk' hkj => by
        have hmem2 : rdW u2 (mEntryAddr statePtr d k'.val j.val) =
            rdW st (mEntryAddr statePtr d k'.val j.val) := by unfold rdW MachineState.getMem; rw [hmu2, hmu1]
        rw [hmem2]; exact hcopyst k' j hk' hkj,
      (hru2 .x11).trans ((hru1 .x11 (by decide)).trans hx11st),
      (hru2 .x12).trans ((hru1 .x12 (by decide)).trans hx12st),
      (hru2 .x13).trans hx13_u1, (hru2 .x14).trans hx14_u1,
      (hru2 .x16).trans ((hru1 .x16 (by decide)).trans hx16st),
      (hru2 .x5).trans ((hru1 .x5 (by decide)).trans hx5st),
      fun r hr => (hru2 r).trans ((hru1 r (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hsavedst r hr))⟩

/-- Complete upper-triangle copy [97..112]: copies all `MU[j*d + k]` (`k < j < d`) into `mBase`. -/
private theorem init_copy_spec {regions : MemoryRegions} {image : Image}
    {base statePtr muPtr d : Nat} {s : State}
    (hslice : SliceAt image base babaiInitCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) true)
    (hMuBuf : BufOk regions image muPtr (d * d) false)
    (hDisj : muPtr + 8 * (d * d) ≤ statePtr ∨ statePtr + stateBytes d ≤ muPtr)
    (hd_pos : 0 < d) (hd_lt : d < 2 ^ 20)
    (hpc : s.pc = pcAt (base + 97))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 muPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 d)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d)) :
    ∃ sf : State, GuardedRunsLe regions image s sf
        (6 * triWords d + 9 * d + 2) (6 * triWords d + 9 * d + 2) ∧
      sf.pc = pcAt (base + 113) ∧
      MemOnlyIn s sf (mBase statePtr d) (statePtr + stateBytes d) ∧
      (∀ (k j : Fin d), k < j →
        rdW sf (mEntryAddr statePtr d k.val j.val) = rdW s (muPtr + 8 * (j.val * d + k.val))) ∧
      sf.getReg .x5 = s.getReg .x5 ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  have hc := init_slice_copy hslice
  have hpc0 : s.pc = pcAt (base + 97 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx12_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hc (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hc (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hmem2 : s2.mem = s.mem := hm2.trans hm1
  have hkeep2 : ∀ r, r ≠ .x12 → r ≠ .x14 → s2.getReg r = s.getReg r := fun r h12 h14 =>
    (hr2 r h14).trans (hr1 r h12)
  have hx12_2 : s2.getReg .x12 = BitVec.ofNat 64 (8 * d) := by
    rw [hr2 .x12 (by decide), hx12_1, hx13]; exact slli3_eq_mul8 (by omega)
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + if k < d then 99 else 113) ∧
    MemOnlyIn s st (mBase statePtr d) (statePtr + stateBytes d) ∧
    (∀ (k' j : Fin d), k'.val < k → k' < j →
      rdW st (mEntryAddr statePtr d k'.val j.val) = rdW s (muPtr + 8 * (j.val * d + k'.val))) ∧
    st.getReg .x11 = BitVec.ofNat 64 muPtr ∧ st.getReg .x12 = BitVec.ofNat 64 (8 * d) ∧
    st.getReg .x13 = BitVec.ofNat 64 d ∧ st.getReg .x14 = BitVec.ofNat 64 k ∧
    st.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k) ∧
    st.getReg .x5 = s.getReg .x5 ∧ (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
  have hloop : ∀ n, n ≤ d →
      ∃ sm, GuardedRunsLe regions image s2 sm
          (∑ k ∈ Finset.range n, (6 * (d - 1 - k) + 9))
          (∑ k ∈ Finset.range n, (6 * (d - 1 - k) + 9)) ∧ Inv n sm := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨s2, by rw [Finset.sum_range_zero]; exact GuardedRunsLe.zero regions image s2,
        by simp only [hd_pos, ↓reduceIte]; exact by simpa only [Nat.add_assoc] using hpc2,
        MemOnlyIn.of_mem_eq hmem2 _ _, fun _ _ hk' _ => absurd hk' (Nat.not_lt_zero _),
        (hkeep2 .x11 (by decide) (by decide)).trans hx11, hx12_2,
        (hkeep2 .x13 (by decide) (by decide)).trans hx13, hx14_2.trans sext12_zero,
        by rw [hkeep2 .x16 (by decide) (by decide), hx16, rowOff_zero, Nat.mul_zero, Nat.add_zero],
        hkeep2 .x5 (by decide) (by decide),
        fun r hr => hkeep2 r (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩
    | succ k ihk =>
      obtain ⟨sm, rm, hpcm, hmom, hcopym, hx11m, hx12m, hx13m, hx14m, hx16m, hx5m, hsavedm⟩ :=
        ihk (Nat.le_of_succ_le hn)
      have hk : k < d := hn
      obtain ⟨sf, rf, hpcf, hmof, hcopyf, hx11f, hx12f, hx13f, hx14f, hx16f, hx5f, hsavedf⟩ :=
        init_copy_outer_step hslice hStBuf hMuBuf hDisj hd_lt hk
          (by simpa only [hk, ↓reduceIte] using hpcm)
          hmom hcopym hx11m hx12m hx13m hx14m hx16m hx5m hsavedm
      refine ⟨sf, (rm.thenDo rf).mono (by rw [Finset.sum_range_succ]) (by rw [Finset.sum_range_succ]),
        hpcf, hmof, hcopyf, hx11f, hx12f, hx13f, hx14f, hx16f, hx5f, hsavedf⟩
  obtain ⟨sf, rf, hpcf, hmof, hcopyf, _, _, _, _, _, hx5f, hsavedf⟩ := hloop d le_rfl
  have hsum : ∑ k ∈ Finset.range d, (6 * (d - 1 - k) + 9) = 6 * triWords d + 9 * d := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rev_range, Finset.sum_const,
        Finset.card_range, smul_eq_mul, mul_comm d 9]
  exact ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rf).mono (by rw [hsum]; omega) (by rw [hsum]; omega),
    by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcf, hmof, fun k j hkj => hcopyf k j k.isLt hkj, hx5f, hsavedf⟩

-- =====================================================================
-- Section 5: Loop 1 (Metadata & `phiSum`) & Master `babaiInit_spec`
-- =====================================================================

/-- One iteration [4..80] of Loop 1 (metadata + `phiSum`) for coordinate `k < d`. -/
private theorem init_loop1_step {regions : MemoryRegions} {image : Image}
    {base statePtr muPtr dPtr d csSq k : Nat} {D : Fin d → Nat} {s sm : State}
    (hslice : SliceAt image base babaiInitCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) true)
    (hDBuf : BufOk regions image dPtr d false)
    (hDisjD : dPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ dPtr)
    (hd_lt : d < 2 ^ 20) (hk : k < d) (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hD_mem : ∀ i : Fin d, rdW s (dPtr + 8 * i.val) = BitVec.ofNat 64 (D i))
    (hD_bounds : ∀ i : Fin d, 0 < D i ∧ D i < 2 ^ 42)
    (hpcm : sm.pc = pcAt (base + 4))
    (hmom : MemOnlyIn s sm (metaAddr statePtr 0) (mBase statePtr d))
    (hmetam : ∀ i : Fin d, i.val < k →
      rdW sm (metaAddr statePtr i.val) = packCoordParam (initSelectCoord (D i) csSq).1)
    (hx10m : sm.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11m : sm.getReg .x11 = BitVec.ofNat 64 muPtr)
    (hx12m : sm.getReg .x12 = BitVec.ofNat 64 (dPtr + 8 * k))
    (hx13m : sm.getReg .x13 = BitVec.ofNat 64 d)
    (hx14m : sm.getReg .x14 = BitVec.ofNat 64 csSq)
    (hx15m : sm.getReg .x15 = BitVec.ofNat 64 (9 * csSq))
    (hx16m : sm.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr k))
    (hx17m : sm.getReg .x17 = BitVec.ofNat 64
      (∑ i ∈ Finset.range k, if h : i < d then (initSelectCoord (D ⟨i, h⟩) csSq).2 else 0))
    (hsavedm : ∀ r, IsBabaiSaved r → sm.getReg r = s.getReg r) :
    ∃ sf : State, GuardedRunsLe regions image sm sf 249 249 ∧
      sf.pc = pcAt (base + if k + 1 < d then 4 else 81) ∧
      MemOnlyIn s sf (metaAddr statePtr 0) (mBase statePtr d) ∧
      (∀ i : Fin d, i.val < k + 1 →
        rdW sf (metaAddr statePtr i.val) = packCoordParam (initSelectCoord (D i) csSq).1) ∧
      sf.getReg .x10 = BitVec.ofNat 64 statePtr ∧ sf.getReg .x11 = BitVec.ofNat 64 muPtr ∧
      sf.getReg .x12 = BitVec.ofNat 64 (dPtr + 8 * (k + 1)) ∧ sf.getReg .x13 = BitVec.ofNat 64 d ∧
      sf.getReg .x14 = BitVec.ofNat 64 csSq ∧ sf.getReg .x15 = BitVec.ofNat 64 (9 * csSq) ∧
      sf.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr (k + 1)) ∧
      sf.getReg .x17 = BitVec.ofNat 64
        (∑ i ∈ Finset.range (k + 1), if h : i < d then (initSelectCoord (D ⟨i, h⟩) csSq).2 else 0) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  have hld := init_slice_loadD hslice
  have hsel := init_slice_select hslice
  have hft := init_slice_l1foot hslice
  have hst_lt : statePtr + 8 * stateWords d ≤ 2 ^ 64 := hStBuf.lt_pow64
  let kf : Fin d := ⟨k, hk⟩
  have hpc4 : sm.pc = pcAt (base + 4 + 0) := hpcm
  obtain ⟨t1, rt1, hpct1, hmt1, hx5_1, hrt1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hld (k := 0) (by decide) hpc4) hpc4
      hDBuf hk (by rw [hx12m, sext12_zero, BitVec.add_zero]) (by decide)
  have hDk_val : t1.getReg .x5 = BitVec.ofNat 64 (D kf) := by
    rw [hx5_1]
    have hfr : rdW sm (dPtr + 8 * k) = rdW s (dPtr + 8 * k) := by
      have hd_lt2 : dPtr + 8 * d ≤ 2 ^ 64 := hDBuf.lt_pow64
      refine hmom _ (by omega) ?_
      dsimp only [metaAddr, mBase]; unfold stateBytes stateWords at hDisjD; omega
    rw [hfr]; exact hD_mem kf
  have hpc5 : t1.pc = pcAt (base + 5) := by simpa only [Nat.add_assoc] using hpct1
  obtain ⟨t2, rt2, hpc73, hmt2, hx6_2, hx7_2, hpres2⟩ :=
    initSelectCoord_spec hsel (hD_bounds kf).1 (hD_bounds kf).2 hcs0 hcs_lt hpc5 hDk_val
      ((hrt1 .x14 (by decide)).trans hx14m) ((hrt1 .x15 (by decide)).trans hx15m)
  have hkeep2 : ∀ r, InitSelectPreserved r → t2.getReg r = sm.getReg r := fun r hr =>
    (hpres2 r hr).trans (hrt1 r hr.1)
  have hpc73_0 : t2.pc = pcAt (base + 73 + 0) := by simpa only [Nat.add_assoc] using hpc73
  have hmeta_idx : 4 + k < stateWords d := by unfold stateWords; omega
  obtain ⟨t3, rt3, hpct3, hwr3, hoth3, hrt3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hft (k := 0) (by decide) hpc73_0) hpc73_0
      hStBuf hmeta_idx (by rw [hkeep2 .x16 (by decide), hx16m, sext12_zero, BitVec.add_zero]; dsimp only [metaAddr]; congr 1; omega)
  obtain ⟨t4, rt4, hpct4, hmt4, hx17_4, hrt4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hft (k := 1) (by decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx16_5, hrt5⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hft (k := 2) (by decide) hpct4) hpct4
      (by decide) ((hrt4 .x16 (by decide)).trans ((hrt3 .x16).trans ((hkeep2 .x16 (by decide)).trans hx16m))) (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx12_6, hrt6⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hft (k := 3) (by decide) hpct5) hpct5
      (by decide) ((hrt5 .x12 (by decide)).trans ((hrt4 .x12 (by decide)).trans
        ((hrt3 .x12).trans ((hkeep2 .x12 (by decide)).trans hx12m)))) (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx28_7, hrt7⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hft (k := 4) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx28_8, hrt8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hft (k := 5) (by decide) hpct7) hpct7 (by decide)
  have hx28_8_val : t8.getReg .x28 = BitVec.ofNat 64 (statePtr + 8 * d) := by
    have h7 : t7.getReg .x28 = BitVec.ofNat 64 (8 * d) := by
      rw [hx28_7, hrt6 .x13 (by decide), hrt5 .x13 (by decide), hrt4 .x13 (by decide),
          hrt3 .x13, hkeep2 .x13 (by decide), hx13m]; exact slli3_eq_mul8 (by omega)
    rw [hx28_8, h7, hrt7 .x10 (by decide), hrt6 .x10 (by decide), hrt5 .x10 (by decide),
        hrt4 .x10 (by decide), hrt3 .x10, hkeep2 .x10 (by decide), hx10m, bv64_add]
    congr 1; omega
  obtain ⟨t9, rt9, hpct9, hmt9, hx28_9, hrt9⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hft (k := 6) (by decide) hpct8) hpct8
      (by decide) hx28_8_val (by decide)
  have hmem2 : t2.mem = sm.mem := hmt2.trans hmt1
  have hmem9 : t9.mem = t3.mem := hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans hmt4))))
  have hmo9 : MemOnlyIn s t9 (metaAddr statePtr 0) (mBase statePtr d) := by
    refine hmom.trans ?_
    intro a ha hdisj
    have h1 : rdW t9 a = rdW t3 a := by unfold rdW MachineState.getMem; rw [hmem9]
    have h2 : rdW t2 a = rdW sm a := by unfold rdW MachineState.getMem; rw [hmem2]
    rw [h1, hoth3 a ha (by dsimp only [metaAddr, mBase] at hdisj ⊢; omega), h2]
  have hmeta9 : ∀ i : Fin d, i.val < k + 1 →
      rdW t9 (metaAddr statePtr i.val) = packCoordParam (initSelectCoord (D i) csSq).1 := by
    intro i hi
    have h1 : rdW t9 (metaAddr statePtr i.val) = rdW t3 (metaAddr statePtr i.val) := by
      unfold rdW MachineState.getMem; rw [hmem9]
    rw [h1]
    by_cases hik : i.val = k
    · have heqi : i = kf := Fin.ext hik
      subst heqi
      have haddr : metaAddr statePtr k = statePtr + 8 * (4 + k) := by dsimp only [metaAddr]; omega
      rw [haddr, hwr3, hx6_2]
    · have hi_lt : i.val < d := i.isLt
      rw [hoth3 _ (by dsimp only [metaAddr]; unfold stateWords at hst_lt; omega)
            (by dsimp only [metaAddr]; omega)]
      have h2 : rdW t2 (metaAddr statePtr i.val) = rdW sm (metaAddr statePtr i.val) := by
        unfold rdW MachineState.getMem; rw [hmem2]
      rw [h2]; exact hmetam i (by omega)
  have hx16_9 : t9.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr (k + 1)) := by
    rw [hrt9 .x16 (by decide), hrt8 .x16 (by decide), hrt7 .x16 (by decide),
        hrt6 .x16 (by decide), hx16_5]; dsimp only [metaAddr]; congr 1
  have hx28_9' : t9.getReg .x28 = BitVec.ofNat 64 (mBase statePtr d) := by
    rw [hx28_9]; dsimp only [mBase]; congr 1; omega
  have hx12_9 : t9.getReg .x12 = BitVec.ofNat 64 (dPtr + 8 * (k + 1)) := by
    rw [hrt9 .x12 (by decide), hrt8 .x12 (by decide), hrt7 .x12 (by decide), hx12_6]; congr 1
  have hx17_9 : t9.getReg .x17 = BitVec.ofNat 64
      (∑ i ∈ Finset.range (k + 1), if h : i < d then (initSelectCoord (D ⟨i, h⟩) csSq).2 else 0) := by
    rw [hrt9 .x17 (by decide), hrt8 .x17 (by decide), hrt7 .x17 (by decide), hrt6 .x17 (by decide),
        hrt5 .x17 (by decide), hx17_4, hrt3 .x17, hkeep2 .x17 (by decide), hx17m,
        hrt3 .x7, hx7_2, bv64_add, Finset.sum_range_succ]
    simp only [hk, ↓reduceDIte]; rfl
  have hreg9 : ∀ r, r ≠ .x12 → r ≠ .x16 → r ≠ .x17 → InitSelectPreserved r → t9.getReg r = sm.getReg r :=
    fun r h12 h16 h17 hr =>
      (hrt9 r hr.2.2.2.1).trans ((hrt8 r hr.2.2.2.1).trans ((hrt7 r hr.2.2.2.1).trans
        ((hrt6 r h12).trans ((hrt5 r h16).trans ((hrt4 r h17).trans ((hrt3 r).trans (hkeep2 r hr)))))))
  have r_ft : GuardedRuns regions image t2 t9 7 7 :=
    (((((rt3.thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9
  have r_pre := ((GuardedRunsLe.of_exact rt1).thenDo rt2).thenDo (GuardedRunsLe.of_exact r_ft)
  have hpct9' : t9.pc = pcAt (base + 80) := by simpa only [Nat.add_assoc] using hpct9
  by_cases hmore : k + 1 < d
  · have htri_pos : 1 ≤ triWords d := by
      unfold triWords
      have : 2 ≤ d * (d - 1) := by
        have h2 : 2 ≤ d := by omega
        have h1 : 1 ≤ d - 1 := by omega
        nlinarith
      omega
    have hne : t9.getReg .x16 ≠ t9.getReg .x28 := by
      rw [hx16_9, hx28_9']; intro h
      have := congrArg BitVec.toNat h
      have h1 : metaAddr statePtr (k + 1) < 2 ^ 64 := by dsimp only [metaAddr]; unfold stateWords at hst_lt; omega
      have h2 : mBase statePtr d < 2 ^ 64 := by dsimp only [mBase]; unfold stateWords at hst_lt; omega
      rw [bv64_toNat_eq h1, bv64_toNat_eq h2] at this; dsimp only [metaAddr, mBase] at this; omega
    obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hft (k := 7) (by decide) hpct9) hpct9' hne
        (pcAt_add_signExtend13_rel (base := base) (fromIdx := 80) (toIdx := 4) (by omega) (by omega))
    refine ⟨t10, (r_pre.thenDo (GuardedRunsLe.of_exact rt10)).mono (by omega) (by omega),
      by simp only [hmore, ↓reduceIte]; exact hpct10,
      hmo9.trans (MemOnlyIn.of_mem_eq hmt10 _ _),
      fun i hi => by
        have hmem10 : rdW t10 (metaAddr statePtr i.val) = rdW t9 (metaAddr statePtr i.val) := by
          unfold rdW MachineState.getMem; rw [hmt10]
        rw [hmem10]; exact hmeta9 i hi,
      (hrt10 .x10).trans ((hreg9 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10m),
      (hrt10 .x11).trans ((hreg9 .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11m),
      (hrt10 .x12).trans hx12_9,
      (hrt10 .x13).trans ((hreg9 .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13m),
      (hrt10 .x14).trans ((hreg9 .x14 (by decide) (by decide) (by decide) (by decide)).trans hx14m),
      (hrt10 .x15).trans ((hreg9 .x15 (by decide) (by decide) (by decide) (by decide)).trans hx15m),
      (hrt10 .x16).trans hx16_9, (hrt10 .x17).trans hx17_9,
      fun r hr => ?_⟩
    have hne_s : r ≠ .x12 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ InitSelectPreserved r := by
      unfold IsBabaiSaved at hr; unfold InitSelectPreserved
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt10 r).trans ((hreg9 r hne_s.1 hne_s.2.1 hne_s.2.2.1 hne_s.2.2.2).trans (hsavedm r hr))
  · have heq : t9.getReg .x16 = t9.getReg .x28 := by
      rw [hx16_9, hx28_9', show k + 1 = d by omega]
    obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hft (k := 7) (by decide) hpct9) hpct9 heq
    refine ⟨t10, (r_pre.thenDo (GuardedRunsLe.of_exact rt10)).mono (by omega) (by omega),
      by simp only [hmore, ↓reduceIte]; exact by simpa only [Nat.add_assoc] using hpct10,
      hmo9.trans (MemOnlyIn.of_mem_eq hmt10 _ _),
      fun i hi => by
        have hmem10 : rdW t10 (metaAddr statePtr i.val) = rdW t9 (metaAddr statePtr i.val) := by
          unfold rdW MachineState.getMem; rw [hmt10]
        rw [hmem10]; exact hmeta9 i hi,
      (hrt10 .x10).trans ((hreg9 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10m),
      (hrt10 .x11).trans ((hreg9 .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11m),
      (hrt10 .x12).trans hx12_9,
      (hrt10 .x13).trans ((hreg9 .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13m),
      (hrt10 .x14).trans ((hreg9 .x14 (by decide) (by decide) (by decide) (by decide)).trans hx14m),
      (hrt10 .x15).trans ((hreg9 .x15 (by decide) (by decide) (by decide) (by decide)).trans hx15m),
      (hrt10 .x16).trans hx16_9, (hrt10 .x17).trans hx17_9,
      fun r hr => ?_⟩
    have hne_s : r ≠ .x12 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ InitSelectPreserved r := by
      unfold IsBabaiSaved at hr; unfold InitSelectPreserved
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt10 r).trans ((hreg9 r hne_s.1 hne_s.2.1 hne_s.2.2.1 hne_s.2.2.2).trans (hsavedm r hr))

/-- Helper: Loop 1 (metadata + `phiSum`) over `[4..80]`. -/
private theorem init_loop1_spec {regions : MemoryRegions} {image : Image}
    {base statePtr muPtr dPtr d csSq : Nat} {D : Fin d → Nat} {s : State}
    (hslice : SliceAt image base babaiInitCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) true)
    (hDBuf : BufOk regions image dPtr d false)
    (hDisjD : dPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ dPtr)
    (hd_pos : 0 < d) (hd_lt : d < 2 ^ 20)
    (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hD_mem : ∀ k : Fin d, rdW s (dPtr + 8 * k.val) = BitVec.ofNat 64 (D k))
    (hD_bounds : ∀ k : Fin d, 0 < D k ∧ D k < 2 ^ 42)
    (hpc : s.pc = pcAt (base + 4))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 muPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 dPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 d)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 csSq)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (9 * csSq))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr 0))
    (hx17 : s.getReg .x17 = 0#64) :
    ∃ sf : State, GuardedRunsLe regions image s sf (249 * d) (249 * d) ∧
      sf.pc = pcAt (base + 81) ∧
      MemOnlyIn s sf (metaAddr statePtr 0) (mBase statePtr d) ∧
      (∀ k : Fin d, rdW sf (metaAddr statePtr k.val) = packCoordParam (initSelectCoord (D k) csSq).1) ∧
      sf.getReg .x10 = BitVec.ofNat 64 statePtr ∧ sf.getReg .x11 = BitVec.ofNat 64 muPtr ∧
      sf.getReg .x13 = BitVec.ofNat 64 d ∧ sf.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d) ∧
      sf.getReg .x17 = BitVec.ofNat 64 (initPhiSum D csSq) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + if k < d then 4 else 81) ∧
    MemOnlyIn s st (metaAddr statePtr 0) (mBase statePtr d) ∧
    (∀ i : Fin d, i.val < k →
      rdW st (metaAddr statePtr i.val) = packCoordParam (initSelectCoord (D i) csSq).1) ∧
    st.getReg .x10 = BitVec.ofNat 64 statePtr ∧ st.getReg .x11 = BitVec.ofNat 64 muPtr ∧
    st.getReg .x12 = BitVec.ofNat 64 (dPtr + 8 * k) ∧ st.getReg .x13 = BitVec.ofNat 64 d ∧
    st.getReg .x14 = BitVec.ofNat 64 csSq ∧ st.getReg .x15 = BitVec.ofNat 64 (9 * csSq) ∧
    st.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr k) ∧
    st.getReg .x17 = BitVec.ofNat 64 (∑ i ∈ Finset.range k, if h : i < d then (initSelectCoord (D ⟨i, h⟩) csSq).2 else 0) ∧
    (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
  have hloop : ∀ n, n ≤ d → ∃ sm, GuardedRunsLe regions image s sm (249 * n) (249 * n) ∧ Inv n sm := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨s, GuardedRunsLe.zero regions image s,
        by simp only [hd_pos, ↓reduceIte]; exact hpc,
        MemOnlyIn.refl _ _ _, fun _ hi => absurd hi (Nat.not_lt_zero _),
        hx10, hx11, by simpa only [Nat.mul_zero, Nat.add_zero] using hx12,
        hx13, hx14, hx15, hx16, by rw [Finset.sum_range_zero]; exact hx17, fun _ _ => rfl⟩
    | succ k ihk =>
      obtain ⟨sm, rm, hpcm, hmom, hmetam, hx10m, hx11m, hx12m, hx13m, hx14m, hx15m, hx16m, hx17m, hsavedm⟩ :=
        ihk (Nat.le_of_succ_le hn)
      have hk : k < d := hn
      obtain ⟨sf, rf, hpcf, hmof, hmetaf, hx10f, hx11f, hx12f, hx13f, hx14f, hx15f, hx16f, hx17f, hsavedf⟩ :=
        init_loop1_step hslice hStBuf hDBuf hDisjD hd_lt hk hcs0 hcs_lt hD_mem hD_bounds
          (by simpa only [hk, ↓reduceIte] using hpcm)
          hmom hmetam hx10m hx11m hx12m hx13m hx14m hx15m hx16m hx17m hsavedm
      exact ⟨sf, (rm.thenDo rf).mono (by omega) (by omega),
        hpcf, hmof, hmetaf, hx10f, hx11f, hx12f, hx13f, hx14f, hx15f, hx16f, hx17f, hsavedf⟩
  obtain ⟨sf, rf, hpcf, hmof, hmetaf, hx10f, hx11f, _, hx13f, _, _, hx16f, hx17f, hsavedf⟩ := hloop d le_rfl
  have hsum_eq : (∑ i ∈ Finset.range d, if h : i < d then (initSelectCoord (D ⟨i, h⟩) csSq).2 else 0) =
      initPhiSum D csSq := by
    unfold initPhiSum
    refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ heq; exact congrArg Fin.val heq
    · intro k _; exact ⟨k.val, Finset.mem_range.mpr k.isLt, Fin.ext rfl⟩
    · intro i hi; simp only [Finset.mem_range.mp hi, ↓reduceDIte]
  exact ⟨sf, rf, by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcf, hmof,
    fun k => hmetaf k k.isLt, hx10f, hx11f, hx13f, hx16f, by rwa [hsum_eq] at hx17f, hsavedf⟩

/-- **Master RV64IM `babaiInitCode` Verification Theorem:**
Builds a complete valid `BabaiState` at `statePtr` matching `st := initParams M D csSq`
in `≤ initCycles d = 6 * triWords d + 258 * d + 28` cycles (`28,636` at `d = 64`, `39,628` at `d = 80`),
with strict memory framing `MemOnlyIn s sf statePtr (statePtr + stateBytes d)`,
full `IsBabaiSaved` preservation, `a0 = BitVec.ofNat 64 st.B`, and `StateValid sf statePtr st`! -/
theorem babaiInit_spec {regions : MemoryRegions} {image : Image}
    {base ret statePtr muPtr dPtr d csSq : Nat}
    {M : Fin d → Fin d → Int} {D : Fin d → Nat} {s : State}
    (hslice : SliceAt image base babaiInitCode)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hStBuf : BufOk regions image statePtr (stateWords d) true)
    (hMuBuf : BufOk regions image muPtr (d * d) false)
    (hDBuf : BufOk regions image dPtr d false)
    (hDisjMu : muPtr + 8 * (d * d) ≤ statePtr ∨ statePtr + stateBytes d ≤ muPtr)
    (hDisjD : dPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ dPtr)
    (hd_pos : 0 < d) (hd_lt : d < 2 ^ 20)
    (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hD_mem : ∀ k : Fin d, rdW s (dPtr + 8 * k.val) = BitVec.ofNat 64 (D k))
    (hD_bounds : ∀ k : Fin d, 0 < D k ∧ D k < 2 ^ 42)
    (hM_bounds : ∀ j k : Fin d, k < j → -(2 ^ 63 : Int) ≤ M j k ∧ M j k < 2 ^ 63)
    (hM_mem : ∀ k j : Fin d, k < j → (rdW s (muPtr + 8 * (j.val * d + k.val))).toInt = M j k)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 muPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 dPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 d)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 csSq) :
    let st := initParams M D csSq
    ∃ sf : State,
      GuardedRunsLe regions image s sf (initCycles d) (initCycles d) ∧
      sf.pc = pcAt ret ∧
      sf.getReg .x10 = BitVec.ofNat 64 st.B ∧
      MemOnlyIn s sf statePtr (statePtr + stateBytes d) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      StateValid sf statePtr st := by
  dsimp only
  set st := initParams M D csSq
  have hpr := init_slice_prologue hslice
  have hpc0 : s.pc = pcAt (base + 0 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx15_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hpr (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx15_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hpr (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx16_3, hr3⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hpr (k := 2) (by decide) hpc2) hpc2 (by decide)
      ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx17_4, hr4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hpr (k := 3) (by decide) hpc3) hpc3 (by decide)
  have hmem4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hkeep4 : ∀ r, r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → s4.getReg r = s.getReg r := fun r h15 h16 h17 =>
    (hr4 r h17).trans ((hr3 r h16).trans ((hr2 r h15).trans (hr1 r h15)))
  have hx15_4 : s4.getReg .x15 = BitVec.ofNat 64 (9 * csSq) := by
    have h1 : s1.getReg .x15 = BitVec.ofNat 64 (8 * csSq) := by
      rw [hx15_1, hx14, bv64_sll_nat (a := csSq) (k := 3) (by decide) (by omega)]; congr 1; ring
    rw [hr4 .x15 (by decide), hr3 .x15 (by decide), hx15_2, h1, hr1 .x14 (by decide), hx14, bv64_add]
    congr 1; omega
  have hsaved4 : ∀ r, IsBabaiSaved r → s4.getReg r = s.getReg r := fun r hr =>
    hkeep4 r (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have r_pro : GuardedRuns regions image s s4 4 4 := ((r1.thenDo r2).thenDo r3).thenDo r4
  -- Loop 1 [4..80]
  obtain ⟨s5, r5, hpc81, hmo5, hmeta5, hx10_5, hx11_5, hx13_5, hx16_5, hx17_5, hsaved5⟩ :=
    init_loop1_spec hslice hStBuf hDBuf hDisjD hd_pos hd_lt hcs0 hcs_lt
      (fun k => by
        have hm : rdW s4 (dPtr + 8 * k.val) = rdW s (dPtr + 8 * k.val) := by
          unfold rdW MachineState.getMem; rw [hmem4]
        rw [hm]; exact hD_mem k) hD_bounds
      (by simpa only [Nat.add_assoc] using hpc4)
      ((hkeep4 .x10 (by decide) (by decide) (by decide)).trans hx10)
      ((hkeep4 .x11 (by decide) (by decide) (by decide)).trans hx11)
      ((hkeep4 .x12 (by decide) (by decide) (by decide)).trans hx12)
      ((hkeep4 .x13 (by decide) (by decide) (by decide)).trans hx13)
      ((hkeep4 .x14 (by decide) (by decide) (by decide)).trans hx14)
      hx15_4 ((hr4 .x16 (by decide)).trans hx16_3)
      (hx17_4.trans sext12_zero)
  have hphi_le : initPhiSum D csSq ≤ 24576 * d := by
    unfold initPhiSum
    calc ∑ k : Fin d, (initSelectCoord (D k) csSq).2
        ≤ ∑ _ : Fin d, 24576 := Finset.sum_le_sum fun k _ => (initSelectCoord_shift_le (hD_bounds k).1 hcs0 hcs_lt).2.2
      _ = 24576 * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  -- Header [81..96]
  obtain ⟨s6, r6, hpc97, hmo6, hhdr0, hhdr1, hhdr2, hhdr3, hx5_6, hkeep6⟩ :=
    init_header_spec hslice hStBuf hd_pos hd_lt hphi_le hpc81 hx10_5 hx13_5 hx17_5
  -- Upper-triangle copy [97..112]
  obtain ⟨s7, r7, hpc113, hmo7, hcopy7, hx5_7, hsaved7⟩ :=
    init_copy_spec hslice hStBuf hMuBuf hDisjMu hd_pos hd_lt hpc97
      ((hkeep6 .x11 (by decide) (by decide) (by decide)).trans hx11_5)
      ((hkeep6 .x13 (by decide) (by decide) (by decide)).trans hx13_5)
      ((hkeep6 .x16 (by decide) (by decide) (by decide)).trans hx16_5)
  -- Epilogue [113..114]
  have hep := init_slice_epilogue hslice
  have hpc113_0 : s7.pc = pcAt (base + 113 + 0) := hpc113
  obtain ⟨s8, r8, hpc114, hm8, hx10_8, hr8⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hep (k := 0) (by decide) hpc113_0) hpc113_0 (by decide)
  have hsaved6 : ∀ r, IsBabaiSaved r → s6.getReg r = s.getReg r := fun r hr =>
    (hkeep6 r (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hsaved5 r hr).trans (hsaved4 r hr))
  have hra8 : s8.getReg .x1 = pcAt ret :=
    (hr8 .x1 (by decide)).trans ((hsaved7 .x1 (by decide)).trans ((hsaved6 .x1 (by decide)).trans hra))
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hep (k := 1) (by decide) hpc114) hpc114 hra8 hret
  have hst_lt : statePtr + 8 * stateWords d ≤ 2 ^ 64 := hStBuf.lt_pow64
  have hmu_lt : muPtr + 8 * (d * d) ≤ 2 ^ 64 := hMuBuf.lt_pow64
  have hmo5_w : MemOnlyIn s4 s5 statePtr (statePtr + stateBytes d) :=
    memOnlyIn_widen hmo5 (by dsimp only [metaAddr]; omega)
      (by dsimp only [mBase]; unfold stateBytes stateWords; omega)
  have hmo6_w : MemOnlyIn s5 s6 statePtr (statePtr + stateBytes d) :=
    memOnlyIn_widen hmo6 le_rfl (by unfold stateBytes stateWords; omega)
  have hmo7_w : MemOnlyIn s6 s7 statePtr (statePtr + stateBytes d) :=
    memOnlyIn_widen hmo7 (by dsimp only [mBase]; omega) le_rfl
  have hmo65 : MemOnlyIn s s6 statePtr (statePtr + stateBytes d) :=
    (MemOnlyIn.of_mem_eq hmem4 _ _).trans (hmo5_w.trans hmo6_w)
  have hmo_all : MemOnlyIn s sf statePtr (statePtr + stateBytes d) :=
    hmo65.trans (hmo7_w.trans (MemOnlyIn.of_mem_eq (hmf.trans hm8) _ _))
  have hrun := ((((GuardedRunsLe.of_exact r_pro).thenDo r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo
    (GuardedRunsLe.of_exact (r8.thenDo rf))
  have hB_lt : st.B < 2 ^ 58 := by
    change initBudget D csSq < 2 ^ 58; unfold initBudget
    have : (13 * 512 * d + 9 * initPhiSum D csSq) / 9216 ≤ 25 * d := by
      rw [Nat.div_le_iff_le_mul_add_pred (by decide)]; omega
    omega
  have hmem_sf7 : sf.mem = s7.mem := hmf.trans hm8
  have hsv : StateValid sf statePtr st := by
    refine ⟨hd_pos, hd_lt, rfl, hB_lt,
      fun k => Nat.lt_of_le_of_lt (initSelectCoord_shift_le (hD_bounds k).1 hcs0 hcs_lt).1 (by decide),
      hM_bounds, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : rdW sf (statePtr + 0) = rdW s7 (statePtr + 0) := by unfold rdW MachineState.getMem; rw [hmem_sf7]
      rw [this, hmo7 _ (by unfold stateWords at hst_lt; omega) (Or.inl (by dsimp only [mBase]; omega)), hhdr0]
    · have : rdW sf (statePtr + 8) = rdW s7 (statePtr + 8) := by unfold rdW MachineState.getMem; rw [hmem_sf7]
      rw [this, hmo7 _ (by unfold stateWords at hst_lt; omega) (Or.inl (by dsimp only [mBase]; omega)), hhdr1]; rfl
    · have : rdW sf (statePtr + 16) = rdW s7 (statePtr + 16) := by unfold rdW MachineState.getMem; rw [hmem_sf7]
      rw [this, hmo7 _ (by unfold stateWords at hst_lt; omega) (Or.inl (by dsimp only [mBase]; omega)), hhdr2]; rfl
    · have : rdW sf (statePtr + 24) = rdW s7 (statePtr + 24) := by unfold rdW MachineState.getMem; rw [hmem_sf7]
      rw [this, hmo7 _ (by unfold stateWords at hst_lt; omega) (Or.inl (by dsimp only [mBase]; omega)), hhdr3]
    · intro k
      have : rdW sf (metaAddr statePtr k.val) = rdW s7 (metaAddr statePtr k.val) := by
        unfold rdW MachineState.getMem; rw [hmem_sf7]
      have ha_lt : metaAddr statePtr k.val < 2 ^ 64 := by
        have := k.isLt; dsimp only [metaAddr]; unfold stateWords at hst_lt; omega
      rw [this, hmo7 _ ha_lt (Or.inl (by have := k.isLt; dsimp only [metaAddr, mBase]; omega)),
          hmo6 _ ha_lt (Or.inr (by dsimp only [metaAddr]; omega)), hmeta5 k]; rfl
    · intro k j hkj
      have : rdW sf (mEntryAddr statePtr d k.val j.val) = rdW s7 (mEntryAddr statePtr d k.val j.val) := by
        unfold rdW MachineState.getMem; rw [hmem_sf7]
      rw [this, hcopy7 k j hkj]
      have ha_lt : muPtr + 8 * (j.val * d + k.val) < 2 ^ 64 := by
        have := j.isLt; have := k.isLt; have : j.val * d + k.val < d * d := by nlinarith
        omega
      have hdisj_a : muPtr + 8 * (j.val * d + k.val) < statePtr ∨
          statePtr + stateBytes d ≤ muPtr + 8 * (j.val * d + k.val) := by
        have := j.isLt; have := k.isLt; have : j.val * d + k.val < d * d := by nlinarith
        omega
      rw [hmo65 _ ha_lt hdisj_a]; exact hM_mem k j hkj
  refine ⟨sf, hrun.mono (by unfold initCycles; omega) (by unfold initCycles; omega),
    hpcf, by rw [hrf .x10, hx10_8, hx5_7, hx5_6]; rfl, hmo_all, fun r hr => ?_, hsv⟩
  have hne10 : r ≠ .x10 := by
    unfold IsBabaiSaved at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (hrf r).trans ((hr8 r hne10).trans ((hsaved7 r hr).trans (hsaved6 r hr)))

end Compressor.Babai
