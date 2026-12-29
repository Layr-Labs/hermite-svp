import Submission.Klein.KleinDefs

/-!
# `dim-65` Relocatable RV64IM 1D Shifted Discrete Gaussian Sampler (`klein1DCode`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`,
zero hardcoded PCs, zero `.rodata`, zero `CTZ` opcode, zero memory writes (`s'.mem = s.mem`).

Implements `B2 + B6 + S10` (`dim65-spec.md §4.2`):
- Weighted-tick 256-bit counter `qcnt256Val` in `(s4, s5, s6, s7)` = `(x20, x21, x22, x23)`
- Outer proposal (`5` ticks ≤ `140` cyc; actual `≤ 112` cyc): `G ≥ 24` immediate reject,
  20-cyc binary-search `swCtz24Code`, `S10` single-`uint64` `d_fp`, exact 7-mul `128×128 >> 132`,
  borrow-safe clamped `E_fp`, `E_int ≥ 96` reject
- Integer `Bern(1/e)^{E_int}` (`1` tick ≤ `28` cyc/iter; actual `≤ 23` cyc)
- Fractional Von Neumann `Bern(exp(-p_frac))` (`1` tick ≤ `28` cyc/iter; actual `≤ 25` cyc)
- `Bern(1/k)` for `3 ≤ k < 64` (`2` ticks ≤ `56` cyc/iter; actual `≤ 36` cyc), deterministic `k ≥ 64` reject
- Exact `z_j ∈ [-2^56, 2^56)` (`⊂ [-2^58, 2^58)`) 4-instruction range guard

Main theorem: `klein1D_randCps` proving exact `RandCps` + `ProbEq` agreement with `klein1DModel`
and strict worst-case cycle bound `cy ≤ 28 * (q - q') + (if accepted then 0 else 10)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Submission.Klein

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Rand
open OracleComp

-- =====================================================================
-- Section 1: Relocatable `klein1DCode` Instruction Blocks (192 instrs)
-- =====================================================================

-- Fixed relative labels inside `klein1DCode` (192 instructions total):
def K1D_OUTER_IDX    : Nat := 0
def K1D_CTZ_IDX      : Nat := 17
def K1D_OUTERC_IDX   : Nat := 37
def K1D_D2TERM1_IDX  : Nat := 58
def K1D_EFP_IDX      : Nat := 87
def K1D_BERNE_IDX    : Nat := 107
def K1D_VNSTART_IDX  : Nat := 129
def K1D_VNLOOP_IDX   : Nat := 130
def K1D_BERNK_IDX    : Nat := 159
def K1D_VNDONE_IDX   : Nat := 182
def K1D_VNACCEPT_IDX : Nat := 184
def K1D_ABORT_IDX    : Nat := 191
def K1D_EXIT_IDX     : Nat := 192

/-- Block A `[0..16]` (17 instrs): `qcnt -= 5`, `w0 ← RAND64`, reject if `(w0 <<< 40) == 0`. -/
def klein1DOuterACode : List Instruction :=
  qcntSubCode 5 K1D_ABORT_IDX ++
  [ .base (.ADDI .x5 .x0 (2 : BitVec 12))                      -- 13: syscall = RAND64
  , .base .ECALL                                               -- 14: x10 = w0
  , .base (.SLLI .x6 .x10 (40#6))                              -- 15: low 24 bits to top
  , .base (.BEQ  .x6 .x0 (relBranchOff 16 K1D_OUTER_IDX))      -- 16: G >= 24 -> reject
  ]

/-- Block B `[17..36]` (20 instrs): exact software `ctz24(x10)` into `x11 ∈ [0, 23]`. -/
def swCtz24Code : List Instruction :=
  [ .base (.ADDI .x11 .x0 (0 : BitVec 12)) ] ++                -- 17: g = 0
  ctzStepCode 16 ++                                            -- 18..21
  ctzStepCode 8 ++                                             -- 22..25
  ctzStepCode 4 ++                                             -- 26..29
  ctzStepCode 2 ++                                             -- 30..33
  [ .base (.ANDI .x6  .x10 (1 : BitVec 12))                    -- 34: bit0
  , .base (.XORI .x6  .x6  (1 : BitVec 12))                    -- 35: 1 - bit0
  , .base (.ADD  .x11 .x11 .x6)                                -- 36: g += 1 - bit0
  ]

/-- Block C `[37..57]` (21 instrs): `w2 ← RAND64`, load `m_j`, compute `y, z_cand (x17), d_fp (x10)`. -/
def klein1DOuterCCode : List Instruction :=
  [ .base .ECALL                                               -- 37: x10 = w2 (x5 still 2)
  , .base (.LD   .x12 .x9  (24 : BitVec 12))                   -- 38: m_j = param[3]
  , .base (.ANDI .x13 .x10 (1 : BitVec 12))                    -- 39: s_bit = w2 & 1
  , .base (.SRLI .x14 .x10 (1#6))                              -- 40: w2 >>> 1
  , .base (.ADDI .x6  .x0  (1 : BitVec 12))                    -- 41: 1
  , .base (.SLL  .x6  .x6  .x12)                               -- 42: 1 << m_j
  , .base (.ADDI .x6  .x6  (BitVec.ofInt 12 (-1)))             -- 43: (1 << m_j) - 1
  , .base (.AND  .x14 .x14 .x6)                                -- 44: r
  , .base (.SLL  .x15 .x11 .x12)                               -- 45: G << m_j
  , .base (.ADD  .x15 .x15 .x14)                               -- 46: y = (G << m_j) + r
  , .base (.SLLI .x10 .x15 (46#6))                             -- 47: y << 46
  , .base (.BNE  .x13 .x0  (relBranchOff 48 52))               -- 48: if s_bit != 0 goto 52
  , .base (.SUB  .x17 .x16 .x15)                               -- 49: z_cand = z_base - y
  , .base (.ADD  .x10 .x10 .x27)                               -- 50: d_fp = (y << 46) + c_fp
  , .base (.JAL  .x0  (relJalOff 51 58))                       -- 51: goto 58
  , .base (.ADD  .x17 .x16 .x15)                               -- 52: z_base + y
  , .base (.ADDI .x17 .x17 (1 : BitVec 12))                    -- 53: z_cand = z_base + y + 1
  , .base (.ADDI .x6  .x0  (1 : BitVec 12))                    -- 54: 1
  , .base (.SLLI .x6  .x6  (46#6))                             -- 55: 2^46
  , .base (.SUB  .x6  .x6  .x27)                               -- 56: 2^46 - c_fp
  , .base (.ADD  .x10 .x10 .x6)                                -- 57: d_fp = (y << 46) + (2^46 - c_fp)
  ]

/-- Block D `[58..86]` (29 instrs, 38 cyc): `d2 = d_fp^2`, `term1 = (d2 * I) >> 132` into `(x12, x13)`. -/
def d2Term1Code : List Instruction :=
  [ .base (.MUL   .x12 .x10 .x10)                              -- 58: d2_lo
  , .base (.MULHU .x13 .x10 .x10)                              -- 59: d2_hi
  , .base (.LD    .x14 .x9  (0 : BitVec 12))                   -- 60: I_lo
  , .base (.LD    .x15 .x9  (8 : BitVec 12))                   -- 61: I_hi
  , .base (.MULHU .x6  .x12 .x14)                              -- 62: hi00
  , .base (.MUL   .x7  .x12 .x15)                              -- 63: lo01
  , .base (.MULHU .x28 .x12 .x15)                              -- 64: hi01
  , .base (.MUL   .x29 .x13 .x14)                              -- 65: lo10
  , .base (.MULHU .x30 .x13 .x14)                              -- 66: hi10
  , .base (.MUL   .x31 .x13 .x15)                              -- 67: lo11
  , .base (.MULHU .x10 .x13 .x15)                              -- 68: hi11
  , .base (.ADD   .x6  .x6  .x7)                               -- 69: s1a
  , .base (.SLTU  .x12 .x6  .x7)                               -- 70: c1a
  , .base (.ADD   .x6  .x6  .x29)                              -- 71: p1
  , .base (.SLTU  .x13 .x6  .x29)                              -- 72: c1b
  , .base (.ADD   .x12 .x12 .x13)                              -- 73: c12
  , .base (.ADD   .x12 .x12 .x28)                              -- 74: t2a
  , .base (.SLTU  .x13 .x12 .x28)                              -- 75: c2a
  , .base (.ADD   .x12 .x12 .x30)                              -- 76: t2b
  , .base (.SLTU  .x14 .x12 .x30)                              -- 77: c2b
  , .base (.ADD   .x13 .x13 .x14)                              -- 78: c23a
  , .base (.ADD   .x12 .x12 .x31)                              -- 79: p2
  , .base (.SLTU  .x14 .x12 .x31)                              -- 80: c2c
  , .base (.ADD   .x13 .x13 .x14)                              -- 81: c23
  , .base (.ADD   .x10 .x10 .x13)                              -- 82: p3
  , .base (.SRLI  .x12 .x12 (4#6))                             -- 83: p2 >>> 4
  , .base (.SLLI  .x13 .x10 (60#6))                            -- 84: p3 <<< 60
  , .base (.OR    .x12 .x12 .x13)                              -- 85: term1_lo
  , .base (.SRLI  .x13 .x10 (4#6))                             -- 86: term1_hi
  ]

/-- Block E `[87..106]` (20 instrs): `E_fp = max(0, term1 + C_max_fp - G * LN2_FP)`,
reject if `E_int >= 96`, jump to `vn_start` if `E_int == 0`, else load `INV_E_LO/HI`. -/
def eFpClampCode : List Instruction :=
  [ .base (.LD    .x14 .x9  (16 : BitVec 12))                  -- 87: C_max_fp
  , .base (.ADD   .x12 .x12 .x14)                              -- 88: s_lo
  , .base (.SLTU  .x6  .x12 .x14)                              -- 89: carry
  , .base (.ADD   .x13 .x13 .x6)                               -- 90: s_hi
  , .base (.LD    .x14 .x26 (96 : BitVec 12))                  -- 91: LN2_FP
  , .base (.MUL   .x6  .x11 .x14)                              -- 92: g_lo
  , .base (.MULHU .x7  .x11 .x14)                              -- 93: g_hi
  , .base (.SLTU  .x14 .x12 .x6)                               -- 94: b0
  , .base (.SUB   .x12 .x12 .x6)                               -- 95: E_lo
  , .base (.ADD   .x7  .x7  .x14)                              -- 96: g_hi' = g_hi + b0
  , .base (.BGEU  .x13 .x7  (relBranchOff 97 101))             -- 97: if s_hi >= g_hi' goto 101
  , .base (.ADDI  .x12 .x0  (0 : BitVec 12))                   -- 98: clamp E_lo = 0
  , .base (.ADDI  .x13 .x0  (0 : BitVec 12))                   -- 99: clamp E_hi = 0
  , .base (.JAL   .x0  (relJalOff 100 K1D_VNSTART_IDX))        -- 100: goto vn_start
  , .base (.SUB   .x13 .x13 .x7)                               -- 101: E_hi = E_int
  , .base (.SLTIU .x6  .x13 (96 : BitVec 12))                  -- 102: E_int < 96?
  , .base (.BEQ   .x6  .x0  (relBranchOff 103 K1D_OUTER_IDX))  -- 103: E_int >= 96 -> reject
  , .base (.BEQ   .x13 .x0  (relBranchOff 104 K1D_VNSTART_IDX))-- 104: E_int == 0 -> vn_start
  , .base (.LD    .x14 .x26 (104 : BitVec 12))                 -- 105: INV_E_LO
  , .base (.LD    .x15 .x26 (112 : BitVec 12))                 -- 106: INV_E_HI
  ]

/-- Block F `[107..128]` (22 instrs): `Bern(1/e)^{E_int}` loop (`1` tick/iter ≤ `28` cyc). -/
def klein1DBernECode : List Instruction :=
  qcntSubCode 1 (K1D_ABORT_IDX - K1D_BERNE_IDX) ++             -- 107..119
  [ .base (.ADDI .x5  .x0  (2 : BitVec 12))                    -- 120: syscall = RAND64
  , .base .ECALL                                               -- 121: u_lo in x10
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                    -- 122: u_lo in x11
  , .base .ECALL                                               -- 123: u_hi in x10
  , .base (.BLTU .x10 .x15 (relBranchOff 124 127))             -- 124: u_hi < INV_E_HI -> ok
  , .base (.BNE  .x10 .x15 (relBranchOff 125 K1D_OUTER_IDX))   -- 125: u_hi > INV_E_HI -> reject
  , .base (.BGEU .x11 .x14 (relBranchOff 126 K1D_OUTER_IDX))   -- 126: u_lo >= INV_E_LO -> reject
  , .base (.ADDI .x13 .x13 (BitVec.ofInt 12 (-1)))             -- 127: E_int -= 1
  , .base (.BNE  .x13 .x0  (relBranchOff 128 K1D_BERNE_IDX))   -- 128: loop while E_int != 0
  ]

/-- Block G `[129..158]` (30 instrs): `vn_start` + Von Neumann `Bern(exp(-p_frac))` loop. -/
def klein1DVNCode : List Instruction :=
  [ .base (.ADDI .x15 .x0 (1 : BitVec 12)) ] ++                -- 129: k = 1
  qcntSubCode 1 (K1D_ABORT_IDX - K1D_VNLOOP_IDX) ++            -- 130..142
  [ .base (.ADDI  .x5  .x0  (2 : BitVec 12))                   -- 143: syscall = RAND64
  , .base .ECALL                                               -- 144: u_1 in x10
  , .base (.BGEU  .x10 .x12 (relBranchOff 145 K1D_VNDONE_IDX)) -- 145: u_1 >= p_frac -> vn_done
  , .base (.ADDI  .x6  .x0  (1 : BitVec 12))                   -- 146: 1
  , .base (.BNE   .x15 .x6  (relBranchOff 147 150))            -- 147: if k != 1 goto 150
  , .base (.ADDI  .x15 .x0  (2 : BitVec 12))                   -- 148: k = 2
  , .base (.JAL   .x0  (relJalOff 149 K1D_VNLOOP_IDX))         -- 149: goto vn_loop
  , .base (.ADDI  .x6  .x0  (2 : BitVec 12))                   -- 150: 2
  , .base (.BNE   .x15 .x6  (relBranchOff 151 157))            -- 151: if k != 2 goto 157
  , .base .ECALL                                               -- 152: u_2 in x10 (x5 still 2)
  , .base (.ANDI  .x6  .x10 (1 : BitVec 12))                   -- 153: u_2 & 1
  , .base (.BNE   .x6  .x0  (relBranchOff 154 K1D_OUTER_IDX))  -- 154: odd -> reject (k=2 even!)
  , .base (.ADDI  .x15 .x0  (3 : BitVec 12))                   -- 155: k = 3
  , .base (.JAL   .x0  (relJalOff 156 K1D_VNLOOP_IDX))         -- 156: goto vn_loop
  , .base (.SLTIU .x6  .x15 (64 : BitVec 12))                  -- 157: k < 64?
  , .base (.BEQ   .x6  .x0  (relBranchOff 158 K1D_OUTER_IDX))  -- 158: k >= 64 -> reject
  ]

/-- Block H `[159..181]` (23 instrs): `Bern(1/k)` sub-loop (`3 ≤ k < 64`, `2` ticks/iter ≤ `56` cyc). -/
def klein1DBernKCode : List Instruction :=
  qcntSubCode 2 (K1D_ABORT_IDX - K1D_BERNK_IDX) ++             -- 159..171
  [ .base (.ADDI .x6  .x0  (BitVec.ofInt 12 (-1)))             -- 172: 2^64 - 1
  , .base (.REMU .x7  .x6  .x15)                               -- 173: (2^64 - 1) % k
  , .base (.SUB  .x7  .x6  .x7)                                -- 174: lim
  , .base (.ADDI .x5  .x0  (2 : BitVec 12))                    -- 175: syscall = RAND64
  , .base .ECALL                                               -- 176: u_2 in x10
  , .base (.BGEU .x10 .x7  (relBranchOff 177 K1D_BERNK_IDX))   -- 177: u_2 >= lim -> retry
  , .base (.REMU .x6  .x10 .x15)                               -- 178: u_2 % k
  , .base (.BNE  .x6  .x0  (relBranchOff 179 K1D_VNDONE_IDX))  -- 179: u_2 % k != 0 -> vn_done
  , .base (.ADDI .x15 .x15 (1 : BitVec 12))                    -- 180: k += 1
  , .base (.JAL  .x0  (relJalOff 181 K1D_VNLOOP_IDX))          -- 181: goto vn_loop
  ]

/-- Block I `[182..191]` (10 instrs): parity check (`vn_done`), `z ∈ [-2^56, 2^56)` guard, exit/abort. -/
def klein1DDoneCode : List Instruction :=
  [ .base (.ANDI  .x6  .x15 (1 : BitVec 12))                   -- 182: k & 1
  , .base (.BEQ   .x6  .x0  (relBranchOff 183 K1D_OUTER_IDX))  -- 183: k even -> reject
  , .base (.SRAI  .x6  .x17 (56#6))                            -- 184: z_cand >>a 56
  , .base (.ADDI  .x6  .x6  (1 : BitVec 12))                   -- 185: + 1
  , .base (.SLTIU .x7  .x6  (2 : BitVec 12))                   -- 186: <u 2?
  , .base (.BEQ   .x7  .x0  (relBranchOff 187 K1D_ABORT_IDX))  -- 187: out of range -> abort
  , .base (.ADDI  .x10 .x0  (1 : BitVec 12))                   -- 188: a0 = 1 (accept!)
  , .base (.ADDI  .x11 .x17 (0 : BitVec 12))                   -- 189: a1 = z_cand
  , .base (.JAL   .x0  (relJalOff 190 K1D_EXIT_IDX))           -- 190: goto exit (192)
  , .base (.ADDI  .x10 .x0  (0 : BitVec 12))                   -- 191: abort: a0 = 0
  ]

/-- Complete relocatable 192-instruction RV64IM 1D discrete Gaussian sampler (`klein1DCode`). -/
def klein1DCode : List Instruction :=
  klein1DOuterACode ++    -- [0..16]    (17)
  swCtz24Code ++          -- [17..36]   (20)
  klein1DOuterCCode ++    -- [37..57]   (21)
  d2Term1Code ++          -- [58..86]   (29)
  eFpClampCode ++         -- [87..106]  (20)
  klein1DBernECode ++     -- [107..128] (22)
  klein1DVNCode ++        -- [129..158] (30)
  klein1DBernKCode ++     -- [159..181] (23)
  klein1DDoneCode         -- [182..191] (10)

private theorem klein1DOuterACode_length : klein1DOuterACode.length = 17 := rfl
private theorem swCtz24Code_length : swCtz24Code.length = 20 := rfl
private theorem klein1DOuterCCode_length : klein1DOuterCCode.length = 21 := rfl
private theorem d2Term1Code_length : d2Term1Code.length = 29 := rfl
private theorem eFpClampCode_length : eFpClampCode.length = 20 := rfl
private theorem klein1DBernECode_length : klein1DBernECode.length = 22 := rfl
private theorem klein1DVNCode_length : klein1DVNCode.length = 30 := rfl
private theorem klein1DBernKCode_length : klein1DBernKCode.length = 23 := rfl
private theorem klein1DDoneCode_length : klein1DDoneCode.length = 10 := rfl

theorem klein1DCode_length : klein1DCode.length = 192 := by
  unfold klein1DCode
  simp only [List.length_append, klein1DOuterACode_length, swCtz24Code_length,
    klein1DOuterCCode_length, d2Term1Code_length, eFpClampCode_length,
    klein1DBernECode_length, klein1DVNCode_length, klein1DBernKCode_length,
    klein1DDoneCode_length]

theorem klein1DCode_encodable : klein1DCode.all isEncodable = true := by
  unfold klein1DCode
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · unfold klein1DOuterACode
    rw [List.all_append, qcntSubCode_encodable]; rfl
  · unfold swCtz24Code
    simp only [List.all_append, ctzStepCode_encodable, Bool.and_true, Bool.true_and]; rfl
  · unfold klein1DOuterCCode
    simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even, relJalOff_even]; rfl
  · decide
  · unfold eFpClampCode
    simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even, relJalOff_even]; rfl
  · unfold klein1DBernECode
    rw [List.all_append, qcntSubCode_encodable]
    simp only [Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even]; rfl
  · unfold klein1DVNCode
    simp only [List.all_append, qcntSubCode_encodable, Bool.and_true, Bool.true_and]
    simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even, relJalOff_even]; rfl
  · unfold klein1DBernKCode
    rw [List.all_append, qcntSubCode_encodable]
    simp only [Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even, relJalOff_even]; rfl
  · unfold klein1DDoneCode
    simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even, relJalOff_even]; rfl

-- O(1) structural subslice extractors for `klein1DCode` (`++` is left-associative!):
theorem slice_k1d_done {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 182) klein1DDoneCode := by
  have h1 := h.right
  simp only [List.length_append, klein1DOuterACode_length, swCtz24Code_length,
    klein1DOuterCCode_length, d2Term1Code_length, eFpClampCode_length,
    klein1DBernECode_length, klein1DVNCode_length, klein1DBernKCode_length] at h1
  exact h1

theorem slice_k1d_bernK {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 159) klein1DBernKCode := by
  have h1 := h.left.right
  simp only [List.length_append, klein1DOuterACode_length, swCtz24Code_length,
    klein1DOuterCCode_length, d2Term1Code_length, eFpClampCode_length,
    klein1DBernECode_length, klein1DVNCode_length] at h1
  exact h1

theorem slice_k1d_qsub2_bk {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 159) (qcntSubCode 2 (K1D_ABORT_IDX - K1D_BERNK_IDX)) :=
  (slice_k1d_bernK h).left

theorem slice_k1d_vn {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 129) klein1DVNCode := by
  have h1 := h.left.left.right
  simp only [List.length_append, klein1DOuterACode_length, swCtz24Code_length,
    klein1DOuterCCode_length, d2Term1Code_length, eFpClampCode_length,
    klein1DBernECode_length] at h1
  exact h1

theorem slice_k1d_qsub1_vn {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 130) (qcntSubCode 1 (K1D_ABORT_IDX - K1D_VNLOOP_IDX)) := by
  have h1 := (slice_k1d_vn h).left.right
  rwa [List.length_singleton, Nat.add_assoc] at h1

theorem slice_k1d_bernE {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 107) klein1DBernECode := by
  have h1 := h.left.left.left.right
  simp only [List.length_append, klein1DOuterACode_length, swCtz24Code_length,
    klein1DOuterCCode_length, d2Term1Code_length, eFpClampCode_length] at h1
  exact h1

theorem slice_k1d_qsub1_e {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 107) (qcntSubCode 1 (K1D_ABORT_IDX - K1D_BERNE_IDX)) :=
  (slice_k1d_bernE h).left

theorem slice_k1d_eFp {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 87) eFpClampCode := by
  have h1 := h.left.left.left.left.right
  simp only [List.length_append, klein1DOuterACode_length, swCtz24Code_length,
    klein1DOuterCCode_length, d2Term1Code_length] at h1
  exact h1

theorem slice_k1d_d2Term1 {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 58) d2Term1Code := by
  have h1 := h.left.left.left.left.left.right
  simp only [List.length_append, klein1DOuterACode_length, swCtz24Code_length,
    klein1DOuterCCode_length] at h1
  exact h1

theorem slice_k1d_outerC {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 37) klein1DOuterCCode := by
  have h1 := h.left.left.left.left.left.left.right
  simp only [List.length_append, klein1DOuterACode_length, swCtz24Code_length] at h1
  exact h1

theorem slice_k1d_ctz {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 17) swCtz24Code := by
  have h1 := h.left.left.left.left.left.left.left.right
  rwa [klein1DOuterACode_length] at h1

theorem slice_k1d_outerA {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 0) klein1DOuterACode := by
  simpa only [Nat.add_zero] using h.left.left.left.left.left.left.left.left

theorem slice_k1d_qsub5 {image : Image} {base : Nat} (h : SliceAt image base klein1DCode) :
    SliceAt image (base + 0) (qcntSubCode 5 K1D_ABORT_IDX) :=
  (slice_k1d_outerA h).left

/-- O(1) fetch helper via a small subslice `sub` located at `base + off`. -/
theorem fetch_k1d_at {image : Image} {base off k : Nat} {sub : List Instruction} {s : State}
    (hsub : SliceAt image (base + off) sub) (hk : k < sub.length)
    (hpc : s.pc = pcAt (base + (off + k))) :
    fetch image s = some sub[k] :=
  fetch_of_slice hsub hk (by rw [hpc, Nat.add_assoc])

/-- O(1) decoded-instruction helper via a small subslice `sub` located at `base + off`. -/
theorem decoded_k1d_at {image : Image} {base off k : Nat} {sub : List Instruction}
    (hsub : SliceAt image (base + off) sub) (hk : k < sub.length) :
    (image.code[base + (off + k)]?).bind decodeInstruction = some sub[k] := by
  rw [← Nat.add_assoc]; exact hsub.decoded_at hk

-- =====================================================================
-- Section 2: Invariants, Preserved Registers & `RandCps` Combinator Helpers
-- =====================================================================

/-- Registers preserved untouched by `klein1DCode` (all ABI/loop registers except `s4..s7` and temps). -/
def Klein1DPreserved (r : Reg) : Prop :=
  r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨
  r = .x8 ∨ r = .x9 ∨ r = .x16 ∨ r = .x18 ∨ r = .x19 ∨
  r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27

/-- Memory validity for `klein1DCode`: readable `kleinParams[j]` (4 words at `paramPtr = x9`)
and readable `(LN2_FP, INV_E_LO, INV_E_HI)` (at `savePtr + 96, 104, 112` where `savePtr = x26`). -/
def Klein1DMemValid (regions : MemoryRegions) (image : Image) (s : State)
    (paramPtr savePtr : Nat) (p : KleinCoordParam) : Prop :=
  BufOk regions image paramPtr 4 false ∧
  BufOk regions image savePtr 15 false ∧
  rdW s (paramPtr + 0)  = p.invSig2Lo ∧
  rdW s (paramPtr + 8)  = p.invSig2Hi ∧
  rdW s (paramPtr + 16) = p.cMaxFp ∧
  rdW s (paramPtr + 24) = BitVec.ofNat 64 p.m_j ∧
  rdW s (savePtr + 96)  = BitVec.ofNat 64 LN2_FP ∧
  rdW s (savePtr + 104) = BitVec.ofNat 64 INV_E_LO ∧
  rdW s (savePtr + 112) = BitVec.ofNat 64 INV_E_HI

theorem Klein1DMemValid.of_mem_eq {regions : MemoryRegions} {image : Image}
    {s s' : State} {paramPtr savePtr : Nat} {p : KleinCoordParam}
    (h : Klein1DMemValid regions image s paramPtr savePtr p) (hm : s'.mem = s.mem) :
    Klein1DMemValid regions image s' paramPtr savePtr p := by
  have hrd : ∀ a, rdW s' a = rdW s a := fun a => by unfold rdW MachineState.getMem; rw [hm]
  exact ⟨h.1, h.2.1, (hrd _).trans h.2.2.1, (hrd _).trans h.2.2.2.1,
    (hrd _).trans h.2.2.2.2.1, (hrd _).trans h.2.2.2.2.2.1,
    (hrd _).trans h.2.2.2.2.2.2.1, (hrd _).trans h.2.2.2.2.2.2.2.1,
    (hrd _).trans h.2.2.2.2.2.2.2.2⟩

/-- Extract `(Option Int, q')` from a final `klein1DCode` result tuple. -/
def klein1DExtract (res : State × Nat × Nat) : Option Int × Nat :=
  let s' := res.1
  let q' := qcnt256Val (s'.getReg .x20) (s'.getReg .x21) (s'.getReg .x22) (s'.getReg .x23)
  (if s'.getReg .x10 = 1#64 then some (s'.getReg .x11).toInt else none, q')

/-- Helper: map a state-only projection `f` through a `RandCps.bind` composition. -/
theorem map_fst_randCps_bind {α : Type} (f : State → α)
    (comp1 : ProbComp (State × Nat × Nat)) (comp2 : State → ProbComp (State × Nat × Nat)) :
    (fun r : State × Nat × Nat => f r.1) <$>
      (do
        let r1 ← comp1
        let r2 ← comp2 r1.1
        pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)) =
    (do
      let r1 ← comp1
      (fun r2 : State × Nat × Nat => f r2.1) <$> comp2 r1.1) := by
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

/-- Every ordinary RV64IM instruction costs at least 1 cycle. -/
theorem instructionCycles_ge_one (i : Instruction) : 1 ≤ instructionCycles i := by
  cases i with
  | base b => cases b <;> (dsimp only [instructionCycles]; omega)
  | word op _ _ _ => cases op <;> (dsimp only [instructionCycles]; omega)
  | sraiw _ _ _ => dsimp only [instructionCycles]; omega

/-- Any `GuardedRuns` execution satisfies `steps ≤ cycles`. -/
theorem guardedRuns_steps_le_cycles {regions : MemoryRegions} {image : Image}
    {s t : State} {st cy : Nat} (h : GuardedRuns regions image s t st cy) : st ≤ cy := by
  have h0 := h 0
  simp only [Nat.add_zero, execute, Execution.charge] at h0
  clear h
  induction st generalizing s cy with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [execute] at h0
    split at h0
    · unfold fetchFault at h0; split at h0 <;> cases h0
    · unfold haltResult at h0; split at h0 <;> cases h0
    · rename_i instr _ _
      split at h0
      · split at h0
        · cases h0
        · rename_i next hord
          cases hrec : execute image k next (some regions) with
          | mk ex st' cy' =>
            rw [hrec] at h0
            simp only [Execution.charge, Execution.mk.injEq] at h0
            rcases h0 with ⟨rfl, rfl, rfl⟩
            have hih := ih (s := next) (cy := cy') hrec
            have h1 := instructionCycles_ge_one instr
            omega
      · cases h0

/-- Helper: prepend a deterministic `GuardedRunsLe` prefix onto a `RandCps` block. -/
theorem randCps_pre_guardedLe {regions : MemoryRegions} {image : Image}
    {s0 s1 : State} {st0 cy0 st1 cy1 : Nat} {comp1 : ProbComp (State × Nat × Nat)}
    (h0 : GuardedRunsLe regions image s0 s1 st0 cy0)
    (h1 : RandCps image (some regions) s1 comp1 st1 cy1) :
    ∃ comp : ProbComp (State × Nat × Nat),
      RandCps image (some regions) s0 comp (st0 + st1) (cy0 + cy1) ∧
      (∀ r ∈ support comp, ∃ r1 ∈ support comp1,
        r.1 = r1.1 ∧ r.2.1 ≤ st0 + r1.2.1 ∧ r.2.2 ≤ cy0 + r1.2.2 ∧
        (r1.2.1 ≤ r1.2.2 → r.2.1 ≤ r.2.2)) ∧
      ∀ {α : Type} (f : State → α),
        (fun r : State × Nat × Nat => f r.1) <$> comp =
        (fun r1 : State × Nat × Nat => f r1.1) <$> comp1 := by
  rcases h0 with ⟨a0, c0, ha0, hc0, hr0⟩
  have hle0 : a0 ≤ c0 := guardedRuns_steps_le_cycles hr0
  let comp := do
    let r1 ← pure (s1, a0, c0)
    let r2 ← comp1
    pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)
  have hrc : RandCps image (some regions) s0 comp (st0 + st1) (cy0 + cy1) :=
    ((RandCps.of_guardedRuns hr0).mono ha0 hc0).bind (comp2 := fun _ => comp1) (fun res hres => by
      simp only [support_pure, Set.mem_singleton_iff] at hres
      subst hres; exact h1)
  refine ⟨comp, hrc, ?_, ?_⟩
  · intro r hr
    simp only [comp, pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
    rcases hr with ⟨r1, hr1, rfl⟩
    refine ⟨r1, hr1, rfl, ?_, ?_, fun hle => ?_⟩ <;> dsimp only <;> omega
  · intro α f
    simp only [comp, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl

/-- Helper: prepend an exact deterministic `GuardedRuns` prefix onto a `RandCps` block. -/
theorem randCps_pre_exact {regions : MemoryRegions} {image : Image}
    {s0 s1 : State} {st0 cy0 st1 cy1 : Nat} {comp1 : ProbComp (State × Nat × Nat)}
    (h0 : GuardedRuns regions image s0 s1 st0 cy0)
    (h1 : RandCps image (some regions) s1 comp1 st1 cy1) :
    ∃ comp : ProbComp (State × Nat × Nat),
      RandCps image (some regions) s0 comp (st0 + st1) (cy0 + cy1) ∧
      (∀ r ∈ support comp, ∃ r1 ∈ support comp1,
        r.1 = r1.1 ∧ r.2.1 = st0 + r1.2.1 ∧ r.2.2 = cy0 + r1.2.2) ∧
      ∀ {α : Type} (f : State → α),
        (fun r : State × Nat × Nat => f r.1) <$> comp =
        (fun r1 : State × Nat × Nat => f r1.1) <$> comp1 := by
  let comp := do
    let r1 ← pure (s1, st0, cy0)
    let r2 ← comp1
    pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)
  have hrc : RandCps image (some regions) s0 comp (st0 + st1) (cy0 + cy1) :=
    (RandCps.of_guardedRuns h0).bind (comp2 := fun _ => comp1) (fun res hres => by
      simp only [support_pure, Set.mem_singleton_iff] at hres
      subst hres; exact h1)
  refine ⟨comp, hrc, ?_, ?_⟩
  · intro r hr
    simp only [comp, pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
    rcases hr with ⟨r1, hr1, rfl⟩
    exact ⟨r1, hr1, rfl, rfl, rfl⟩
  · intro α f
    simp only [comp, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl

/-- Helper: `RAND64` followed by a continuation `RandCps` for each drawn `BitVec 64`. -/
theorem randCps_rand64_bind {regions : MemoryRegions} {image : Image}
    {idx st1 cy1 : Nat} (hidx : idx < 2 ^ 40) {s : State}
    (hpc : s.pc = pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 2#64)
    {comp2 : BitVec 64 → ProbComp (State × Nat × Nat)}
    (h2 : ∀ w : BitVec 64,
      RandCps image (some regions) ((s.setReg .x10 w).setPC (pcAt (idx + 1))) (comp2 w) st1 cy1) :
    let comp := do
      let w ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      let r2 ← comp2 w
      pure (r2.1, 1 + r2.2.1, 1 + r2.2.2)
    RandCps image (some regions) s comp (1 + st1) (1 + cy1) := by
  dsimp only
  have h1 := RandCps.of_rand64 (regions := some regions) hidx hpc hcode hx5
  have hbind := h1.bind (comp2 := fun st => comp2 (st.getReg .x10)) (fun res hres => by
    simp only [support_map, Set.mem_image] at hres
    rcases hres with ⟨w, _, rfl⟩
    have hreg : ((s.setReg .x10 w).setPC (pcAt (idx + 1))).getReg .x10 = w := by
      rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
    rw [hreg]; exact h2 w)
  have heq : (do
      let r1 ← (fun word => ((s.setReg .x10 word).setPC (pcAt (idx + 1)), 1, 1)) <$>
        ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      let r2 ← comp2 (r1.1.getReg .x10)
      pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)) =
    (do
      let w ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      let r2 ← comp2 w
      pure (r2.1, 1 + r2.2.1, 1 + r2.2.2)) := by
    rw [bind_map_left]
    apply congrArg (Bind.bind ($ᵗ BitVec 64))
    funext w
    have hreg : ((s.setReg .x10 w).setPC (pcAt (idx + 1))).getReg .x10 = w := by
      rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
    rw [hreg]
  rwa [heq] at hbind

-- =====================================================================
-- Section 3: Deterministic Chunk Specs (`swCtz24`, `OuterC`, `d2Term1`, `eFpClamp`, `vnAccept`)
-- =====================================================================

/-- Exact spec of `swCtz24Code` (20 instrs, `≤ 20` steps/cyc): computes `x11 = ctz24(w0) < 24`. -/
theorem swCtz24_spec {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    (hslice : SliceAt image base swCtz24Code)
    (hpc : s.pc = pcAt base)
    (hne : (s.getReg .x10).toNat % 2 ^ 24 ≠ 0) :
    ∃ s' : State, GuardedRunsLe regions image s s' 20 20 ∧
      s'.pc = pcAt (base + 20) ∧ s'.mem = s.mem ∧
      s'.getReg .x11 = BitVec.ofNat 64 (ctz24 (s.getReg .x10)) ∧
      (∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → s'.getReg r = s.getReg r) := by
  set w0 := s.getReg .x10
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  have h1_11 : (s1.getReg .x11).toNat = 0 := by rw [hv1, sext12_zero]; rfl
  have h1_10 : s1.getReg .x10 = w0 := hr1 .x10 (by decide)
  have hsl16 : SliceAt image (base + 1) (ctzStepCode 16) := hslice.of_subslice_eq (by decide) rfl
  have hsl8  : SliceAt image (base + 5) (ctzStepCode 8)  := hslice.of_subslice_eq (by decide) rfl
  have hsl4  : SliceAt image (base + 9) (ctzStepCode 4)  := hslice.of_subslice_eq (by decide) rfl
  have hsl2  : SliceAt image (base + 13) (ctzStepCode 2) := hslice.of_subslice_eq (by decide) rfl
  obtain ⟨s2, r2, hpc2, hm2, hr2, hne2, hctz2, hg2⟩ :=
    ctzStep_spec (regions := regions) (k := 16) (n := 24) (by decide) (by decide) (by decide)
      hsl16 hpc1 (by omega) (by rw [h1_10]; exact hne)
  rw [show max 16 (24 - 16) = 16 from rfl] at hne2 hctz2
  rw [show base + 1 + 4 = base + 5 by omega] at hpc2
  obtain ⟨s3, r3, hpc3, hm3, hr3, hne3, hctz3, hg3⟩ :=
    ctzStep_spec (regions := regions) (k := 8) (n := 16) (by decide) (by decide) (by decide)
      hsl8 hpc2 (by omega) hne2
  rw [show max 8 (16 - 8) = 8 from rfl] at hne3 hctz3
  rw [show base + 5 + 4 = base + 9 by omega] at hpc3
  obtain ⟨s4, r4, hpc4, hm4, hr4, hne4, hctz4, hg4⟩ :=
    ctzStep_spec (regions := regions) (k := 4) (n := 8) (by decide) (by decide) (by decide)
      hsl4 hpc3 (by omega) hne3
  rw [show max 4 (8 - 4) = 4 from rfl] at hne4 hctz4
  rw [show base + 9 + 4 = base + 13 by omega] at hpc4
  obtain ⟨s5, r5, hpc5, hm5, hr5, hne5, hctz5, hg5⟩ :=
    ctzStep_spec (regions := regions) (k := 2) (n := 4) (by decide) (by decide) (by decide)
      hsl2 hpc4 (by omega) hne4
  rw [show max 2 (4 - 2) = 2 from rfl] at hne5 hctz5
  rw [show base + 13 + 4 = base + 17 by omega] at hpc5
  obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
    step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc7) hpc7 (by decide)
  have hbit : (s7.getReg .x6).toNat = ctzNat 2 (s5.getReg .x10).toNat := by
    rw [hv7, hv6, sext12_one]
    have h1 : (s5.getReg .x10 &&& 1#64).toNat = (s5.getReg .x10).toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have hxor : ((s5.getReg .x10 &&& 1#64) ^^^ 1#64).toNat = 1 - (s5.getReg .x10).toNat % 2 := by
      have hcases : (s5.getReg .x10 &&& 1#64) = 0#64 ∨ (s5.getReg .x10 &&& 1#64) = 1#64 := by
        rcases Nat.mod_two_eq_zero_or_one (s5.getReg .x10).toNat with h0 | h1'
        · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h1, h0]; rfl))
        · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [h1, h1']; rfl))
      rcases hcases with h0 | h1'
      · rw [h0] at h1 ⊢; have : (s5.getReg .x10).toNat % 2 = 0 := by rw [← h1]; rfl
        rw [this]; decide
      · rw [h1'] at h1 ⊢; have : (s5.getReg .x10).toNat % 2 = 1 := by rw [← h1]; rfl
        rw [this]; decide
    rw [hxor]
    unfold ctzNat
    by_cases hodd : (s5.getReg .x10).toNat % 2 = 1
    · simp only [hodd, ↓reduceIte]
    · simp only [hodd, ↓reduceIte]
      have hdiv2 : ((s5.getReg .x10).toNat / 2) % 2 = 1 := by omega
      unfold ctzNat
      simp only [hdiv2, ↓reduceIte]; omega
  have h8_11 : s8.getReg .x11 = BitVec.ofNat 64 (ctz24 w0) := by
    apply BitVec.eq_of_toNat_eq
    rw [hv8, hr7 .x11 (by decide), hr6 .x11 (by decide), BitVec.toNat_add, hbit]
    have htot : (s5.getReg .x11).toNat + ctzNat 2 (s5.getReg .x10).toNat = ctz24 w0 := by
      unfold ctz24
      rw [hctz5, hctz4, hctz3, hctz2, h1_11, h1_10, Nat.zero_add]
    have hlt24 : ctz24 w0 < 24 := ctzNat_lt hne
    rw [htot, Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
  have hrun : GuardedRunsLe regions image s s8 20 20 :=
    (((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo
      (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      (GuardedRunsLe.of_exact r8)
  refine ⟨s8, hrun, hpc8, ?_, h8_11, ?_⟩
  · rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  · intro r h6 h10 h11
    exact (hr8 r h11).trans ((hr7 r h6).trans ((hr6 r h6).trans ((hr5 r h6 h10 h11).trans
      ((hr4 r h6 h10 h11).trans ((hr3 r h6 h10 h11).trans ((hr2 r h6 h10 h11).trans (hr1 r h11)))))))

/-- Spec of Block C tail `[1..20]` (after `ECALL` draws `w2` into `x10`):
computes `x17 = z_cand` and `x10 = d_fp` in `≤ 17` steps / `≤ 17` cycles! -/
theorem outerCTail_spec {regions : MemoryRegions} {image : Image} {base paramPtr savePtr : Nat}
    {p : KleinCoordParam} {s : State} {G c_fp : Nat} {z_base : Int}
    (hslice : SliceAt image base klein1DOuterCCode)
    (hmem : Klein1DMemValid regions image s paramPtr savePtr p)
    (hpc : s.pc = pcAt (base + 1))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 paramPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 G) (hG : G < 24)
    (hx16 : (s.getReg .x16).toInt = z_base)
    (hzb_lo : -(2 ^ 62 : Int) ≤ z_base) (hzb_hi : z_base ≤ (2 ^ 62 : Int))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 c_fp) (hcfp : c_fp < 2 ^ 46) :
    let w2 := s.getReg .x10
    let sBit := w2.toNat % 2 = 1
    let r := (w2.toNat / 2) % 2 ^ p.m_j
    let y := G * 2 ^ p.m_j + r
    let zCand : Int := if !sBit then z_base - (y : Int) else z_base + (y : Int) + 1
    let dFp := y * 2 ^ 46 + (if !sBit then c_fp else 2 ^ 46 - c_fp)
    ∃ s' : State, GuardedRunsLe regions image s s' 17 17 ∧
      s'.pc = pcAt (base + 21) ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = BitVec.ofNat 64 dFp ∧
      s'.getReg .x11 = BitVec.ofNat 64 G ∧
      (s'.getReg .x17).toInt = zCand ∧
      dFp < 2 ^ 64 ∧
      (∀ r, Klein1DPreserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x20 = s.getReg .x20 ∧ s'.getReg .x21 = s.getReg .x21 ∧
      s'.getReg .x22 = s.getReg .x22 ∧ s'.getReg .x23 = s.getReg .x23 := by
  dsimp only
  set w2 := s.getReg .x10
  have hmj : p.m_j ≤ 13 := p.hm_j
  have hpow_mj : 2 ^ p.m_j ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hmj
  have hpow_mj_pos : 0 < 2 ^ p.m_j := by positivity
  -- Steps 1..10 (10 steps, 10 cycles): LD m_j, s_bit, r, y, y << 46
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc) hpc
      hmem.1 (by decide : 3 < 4)
      (by rw [hx9, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 from rfl, bv64_add]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hv9, hr9⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hv11, hr11⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  have h2_12 : s2.getReg .x12 = BitVec.ofNat 64 p.m_j := by
    rw [hv2, show paramPtr + 8 * 3 = paramPtr + 24 by omega]; exact hmem.2.2.2.2.2.1
  have h3_13 : s3.getReg .x13 = BitVec.ofNat 64 (w2.toNat % 2) := by
    rw [hv3, hr2 .x10 (by decide), sext12_one]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod,
        bv64_toNat_eq (by omega)]
  have h4_14 : s4.getReg .x14 = BitVec.ofNat 64 (w2.toNat / 2) := by
    rw [hv4, hr3 .x10 (by decide), hr2 .x10 (by decide), show (1#6).toNat = 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        bv64_toNat_eq (by have := w2.isLt; omega)]
  have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 (2 ^ p.m_j) := by
    rw [hv6, hv5, sext12_one, hr5 .x12 (by decide), hr4 .x12 (by decide), hr3 .x12 (by decide),
        h2_12, bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
  have h7_6 : s7.getReg .x6 = BitVec.ofNat 64 (2 ^ p.m_j - 1) := by
    rw [hv7, h6_6, bv64_sub_one hpow_mj_pos (by omega)]
  have h8_14 : s8.getReg .x14 = BitVec.ofNat 64 ((w2.toNat / 2) % 2 ^ p.m_j) := by
    rw [hv8, hr7 .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide), h4_14, h7_6]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv64_toNat_eq (by have := w2.isLt; omega), bv64_toNat_eq (by omega),
        Nat.and_two_pow_sub_one_eq_mod, bv64_toNat_eq (by have := Nat.mod_lt (w2.toNat / 2) hpow_mj_pos; omega)]
  have h9_15 : s9.getReg .x15 = BitVec.ofNat 64 (G * 2 ^ p.m_j) := by
    rw [hv9, hr8 .x11 (by decide), hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide),
        hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hx11,
        hr8 .x12 (by decide), hr7 .x12 (by decide), hr6 .x12 (by decide), hr5 .x12 (by decide),
        hr4 .x12 (by decide), hr3 .x12 (by decide), h2_12,
        bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
    have hGm_lt : G * 2 ^ p.m_j < 2 ^ 64 := by nlinarith
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt hGm_lt, bv64_toNat_eq hGm_lt]
  set rv := (w2.toNat / 2) % 2 ^ p.m_j
  set y := G * 2 ^ p.m_j + rv
  have hrv_lt : rv < 2 ^ p.m_j := Nat.mod_lt _ hpow_mj_pos
  have hy_lt : y < 24 * 2 ^ 13 := by
    have : G * 2 ^ p.m_j + rv < (G + 1) * 2 ^ p.m_j := by nlinarith
    have : (G + 1) * 2 ^ p.m_j ≤ 24 * 2 ^ 13 := Nat.mul_le_mul (by omega) hpow_mj
    omega
  have h10_15 : s10.getReg .x15 = BitVec.ofNat 64 y := by
    rw [hv10, h9_15, hr9 .x14 (by decide), h8_14, bv64_add]
  have h11_10 : s11.getReg .x10 = BitVec.ofNat 64 (y * 2 ^ 46) := by
    rw [hv11, h10_15, show (46#6).toNat = 46 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
  have h11_oth : ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      s11.getReg r = s.getReg r := fun r h6 h10 h12 h13 h14 h15 =>
    (hr11 r h10).trans ((hr10 r h15).trans ((hr9 r h15).trans ((hr8 r h14).trans
      ((hr7 r h6).trans ((hr6 r h6).trans ((hr5 r h6).trans ((hr4 r h14).trans
        ((hr3 r h13).trans (hr2 r h12)))))))))
  have h11_13 : s11.getReg .x13 = BitVec.ofNat 64 (w2.toNat % 2) := by
    rw [hr11 .x13 (by decide), hr10 .x13 (by decide), hr9 .x13 (by decide), hr8 .x13 (by decide),
        hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hr4 .x13 (by decide), h3_13]
  have h11_15 : s11.getReg .x15 = BitVec.ofNat 64 y := (hr11 .x15 (by decide)).trans h10_15
  have hrun10 : GuardedRuns regions image s s11 10 10 :=
    ((((((((r2.thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo
      r10).thenDo r11
  have hmem11 : s11.mem = s.mem := by rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2]
  have hy_toInt : (BitVec.ofNat 64 y).toInt = (y : Int) := by
    rw [bv64_toInt_eq, bv64_toNat_eq (by omega), if_pos (by omega)]
  have h11_16 : (s11.getReg .x16).toInt = z_base := by
    rw [h11_oth .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx16]
  have h11_27 : s11.getReg .x27 = BitVec.ofNat 64 c_fp := by
    rw [h11_oth .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx27]
  by_cases hsbit : w2.toNat % 2 = 1
  · -- s_bit == 1: branch taken at index 11 -> index 15..20 (7 more steps, total 17 steps/cyc)
    have hne0 : s11.getReg .x13 ≠ s11.getReg .x0 := by
      rw [h11_13, hsbit, getReg_x0]; decide
    obtain ⟨s12, r12, hpc12, hm12, hr12⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11
        hne0 (by
          have hrel := pcAt_add_signExtend13_rel (base := base + 11) (fromIdx := 0) (toIdx := 4)
            (by decide) (by decide)
          have hbo : relBranchOff 48 52 = relBranchOff 0 4 := rfl
          rw [hbo]; simpa only [Nat.add_zero, show base + 11 + 4 = base + 15 by omega] using hrel)
    obtain ⟨s13, r13, hpc13, hm13, hv13, hr13⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc12) hpc12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hv14, hr14⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc13) hpc13 (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hv15, hr15⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc14) hpc14 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hv16, hr16⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc15) hpc15 (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hv17, hr17⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc16) hpc16 (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hv18, hr18⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc17) hpc17 (by decide)
    have h14_17 : (s14.getReg .x17).toInt = z_base + (y : Int) + 1 := by
      rw [hv14, hv13, hr12 .x16, hr12 .x15, h11_15, sext12_one]
      have hadd1 : (s11.getReg .x16 + BitVec.ofNat 64 y).toInt = z_base + (y : Int) := by
        rw [BitVec.toInt_add, h11_16, hy_toInt]
        exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
      rw [BitVec.toInt_add, hadd1, show (1#64).toInt = 1 from rfl]
      exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
    have h16_6 : s16.getReg .x6 = BitVec.ofNat 64 (2 ^ 46) := by
      rw [hv16, hv15, sext12_one, show (46#6).toNat = 46 from rfl]
      decide
    have h17_6 : s17.getReg .x6 = BitVec.ofNat 64 (2 ^ 46 - c_fp) := by
      rw [hv17, h16_6, hr16 .x27 (by decide), hr15 .x27 (by decide), hr14 .x27 (by decide),
          hr13 .x27 (by decide), hr12 .x27, h11_27]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          bv64_toNat_eq (by omega)]; omega
    have h18_10 : s18.getReg .x10 = BitVec.ofNat 64 (y * 2 ^ 46 + (2 ^ 46 - c_fp)) := by
      rw [hv18, hr17 .x10 (by decide), hr16 .x10 (by decide), hr15 .x10 (by decide),
          hr14 .x10 (by decide), hr13 .x10 (by decide), hr12 .x10, h11_10, h17_6, bv64_add]
    have h18_oth : ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x17 →
        s18.getReg r = s.getReg r := fun r h6 h10 h12 h13 h14 h15 h17 =>
      (hr18 r h10).trans ((hr17 r h6).trans ((hr16 r h6).trans ((hr15 r h6).trans
        ((hr14 r h17).trans ((hr13 r h17).trans ((hr12 r).trans
          (h11_oth r h6 h10 h12 h13 h14 h15)))))))
    have hrun17 : GuardedRuns regions image s s18 17 17 :=
      ((((((hrun10.thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18
    simp only [hsbit, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨s18, GuardedRunsLe.of_exact hrun17, hpc18,
      by rw [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hmem11],
      h18_10,
      by rw [h18_oth .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx11],
      by rw [hr18 .x17 (by decide), hr17 .x17 (by decide), hr16 .x17 (by decide), hr15 .x17 (by decide), h14_17],
      by omega,
      fun r hp => by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact h18_oth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h18_oth .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h18_oth .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h18_oth .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h18_oth .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · -- s_bit == 0: branch not taken at index 11 -> 12..14 -> JAL to 21 (4 more steps, total 14 steps/cyc)
    have hmod0 : w2.toNat % 2 = 0 := by omega
    have heq0 : s11.getReg .x13 = s11.getReg .x0 := by
      rw [h11_13, hmod0, getReg_x0]
    obtain ⟨s12, r12, hpc12, hm12, hr12⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 heq0
    obtain ⟨s13, r13, hpc13, hm13, hv13, hr13⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12) hpc12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hv14, hr14⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc13) hpc13 (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hr15⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14) hpc14
        (by
          have hrel := pcAt_add_signExtend21_rel (base := base + 14) (fromIdx := 0) (toIdx := 7)
            (by decide) (by decide)
          have hjo : relJalOff 51 58 = relJalOff 0 7 := rfl
          rw [hjo]; simpa only [Nat.add_zero, show base + 14 + 7 = base + 21 by omega] using hrel)
    have h13_17 : (s13.getReg .x17).toInt = z_base - (y : Int) := by
      rw [hv13, hr12 .x16, hr12 .x15, h11_15, BitVec.toInt_sub, h11_16, hy_toInt]
      exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
    have h14_10 : s14.getReg .x10 = BitVec.ofNat 64 (y * 2 ^ 46 + c_fp) := by
      rw [hv14, hr13 .x10 (by decide), hr12 .x10, h11_10, hr13 .x27 (by decide), hr12 .x27,
          h11_27, bv64_add]
    have h15_oth : ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x17 →
        s15.getReg r = s.getReg r := fun r h6 h10 h12 h13 h14 h15 h17 =>
      (hr15 r).trans ((hr14 r h10).trans ((hr13 r h17).trans ((hr12 r).trans
        (h11_oth r h6 h10 h12 h13 h14 h15))))
    have hrun14 : GuardedRuns regions image s s15 14 14 :=
      (((hrun10.thenDo r12).thenDo r13).thenDo r14).thenDo r15
    simp only [hsbit, decide_false, Bool.not_false, ↓reduceIte]
    refine ⟨s15, (GuardedRunsLe.of_exact hrun14).mono (by decide) (by decide), hpc15,
      by rw [hm15, hm14, hm13, hm12, hmem11],
      by rw [hr15 .x10, h14_10],
      by rw [h15_oth .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx11],
      by rw [hr15 .x17, hr14 .x17 (by decide), h13_17],
      by omega,
      fun r hp => by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact h15_oth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h15_oth .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h15_oth .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h15_oth .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h15_oth .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Chunk 1 of `d2Term1Code` (`[0..10]`, 11 steps, 20 cycles): `d2 = d_fp^2`, load `I_lo/I_hi`, 7 muls. -/
private theorem d2Term1_part1 {regions : MemoryRegions} {image : Image} {base paramPtr savePtr : Nat}
    {p : KleinCoordParam} {s : State}
    (hslice : SliceAt image base d2Term1Code)
    (hmem : Klein1DMemValid regions image s paramPtr savePtr p)
    (hpc : s.pc = pcAt base)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 paramPtr) :
    let dFp := s.getReg .x10
    let d2Lo := dFp * dFp; let d2Hi := rv64_mulhu dFp dFp
    let iLo := p.invSig2Lo; let iHi := p.invSig2Hi
    ∃ s' : State, GuardedRuns regions image s s' 11 20 ∧
      s'.pc = pcAt (base + 11) ∧ s'.mem = s.mem ∧
      s'.getReg .x6  = rv64_mulhu d2Lo iLo ∧
      s'.getReg .x7  = d2Lo * iHi ∧
      s'.getReg .x28 = rv64_mulhu d2Lo iHi ∧
      s'.getReg .x29 = d2Hi * iLo ∧
      s'.getReg .x30 = rv64_mulhu d2Hi iLo ∧
      s'.getReg .x31 = d2Hi * iHi ∧
      s'.getReg .x10 = rv64_mulhu d2Hi iHi ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  dsimp only
  set dFp := s.getReg .x10
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2
      hmem.1 (by decide : 0 < 4)
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hx9, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3
      hmem.1 (by decide : 1 < 4)
      (by rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hx9,
              show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 from rfl, bv64_add]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hv9, hr9⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hv11, hr11⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  have h4_12 : s4.getReg .x12 = dFp * dFp := by
    rw [hr4 .x12 (by decide), hr3 .x12 (by decide), hr2 .x12 (by decide), hv1]
  have h4_13 : s4.getReg .x13 = rv64_mulhu dFp dFp := by
    rw [hr4 .x13 (by decide), hr3 .x13 (by decide), hv2, hr1 .x10 (by decide)]
  have h4_14 : s4.getReg .x14 = p.invSig2Lo := by
    rw [hr4 .x14 (by decide), hv3, show paramPtr + 8 * 0 = paramPtr + 0 by omega]
    have hrm : rdW s2 (paramPtr + 0) = rdW s (paramPtr + 0) := by
      unfold rdW MachineState.getMem; rw [hm2, hm1]
    exact hrm.trans hmem.2.2.1
  have h4_15 : s4.getReg .x15 = p.invSig2Hi := by
    rw [hv4, show paramPtr + 8 * 1 = paramPtr + 8 by omega]
    have hrm : rdW s3 (paramPtr + 8) = rdW s (paramPtr + 8) := by
      unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
    exact hrm.trans hmem.2.2.2.1
  have hrun : GuardedRuns regions image s s11 11 20 :=
    (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo
      r9).thenDo r10).thenDo r11
  refine ⟨s11, hrun, hpc11, by rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr11 .x6 (by decide), hr10 .x6 (by decide), hr9 .x6 (by decide), hr8 .x6 (by decide),
        hr7 .x6 (by decide), hr6 .x6 (by decide), hv5, h4_12, h4_14]
  · rw [hr11 .x7 (by decide), hr10 .x7 (by decide), hr9 .x7 (by decide), hr8 .x7 (by decide),
        hr7 .x7 (by decide), hv6, hr5 .x12 (by decide), hr5 .x15 (by decide), h4_12, h4_15]
  · rw [hr11 .x28 (by decide), hr10 .x28 (by decide), hr9 .x28 (by decide), hr8 .x28 (by decide),
        hv7, hr6 .x12 (by decide), hr5 .x12 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide),
        h4_12, h4_15]
  · rw [hr11 .x29 (by decide), hr10 .x29 (by decide), hr9 .x29 (by decide), hv8,
        hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide),
        hr7 .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide), h4_13, h4_14]
  · rw [hr11 .x30 (by decide), hr10 .x30 (by decide), hv9,
        hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide),
        hr8 .x14 (by decide), hr7 .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide),
        h4_13, h4_14]
  · rw [hr11 .x31 (by decide), hv10,
        hr9 .x13 (by decide), hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide),
        hr9 .x15 (by decide), hr8 .x15 (by decide), hr7 .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide),
        h4_13, h4_15]
  · rw [hv11,
        hr10 .x13 (by decide), hr9 .x13 (by decide), hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide),
        hr10 .x15 (by decide), hr9 .x15 (by decide), hr8 .x15 (by decide), hr7 .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide),
        h4_13, h4_15]
  · intro r h6 h7 h10 h12 h13 h14 h15 h28 h29 h30 h31
    exact (hr11 r h10).trans ((hr10 r h31).trans ((hr9 r h30).trans ((hr8 r h29).trans
      ((hr7 r h28).trans ((hr6 r h7).trans ((hr5 r h6).trans ((hr4 r h15).trans
        ((hr3 r h14).trans ((hr2 r h13).trans (hr1 r h12))))))))))

/-- Chunk 2 of `d2Term1Code` (`[11..28]`, 18 steps, 18 cycles): carry chain + shift right by 4. -/
private theorem d2Term1_part2 {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    (hslice : SliceAt image base d2Term1Code)
    (hpc : s.pc = pcAt (base + 11)) :
    let hi00 := s.getReg .x6;  let lo01 := s.getReg .x7
    let hi01 := s.getReg .x28; let lo10 := s.getReg .x29
    let hi10 := s.getReg .x30; let lo11 := s.getReg .x31; let hi11 := s.getReg .x10
    let s1a := hi00 + lo01
    let c1a := if BitVec.ult s1a lo01 then 1#64 else 0#64
    let p1 := s1a + lo10
    let c1b := if BitVec.ult p1 lo10 then 1#64 else 0#64
    let c12 := c1a + c1b
    let t2a := c12 + hi01
    let c2a := if BitVec.ult t2a hi01 then 1#64 else 0#64
    let t2b := t2a + hi10
    let c2b := if BitVec.ult t2b hi10 then 1#64 else 0#64
    let c23a := c2a + c2b
    let p2 := t2b + lo11
    let c2c := if BitVec.ult p2 lo11 then 1#64 else 0#64
    let c23 := c23a + c2c
    let p3 := hi11 + c23
    ∃ s' : State, GuardedRuns regions image s s' 18 18 ∧
      s'.pc = pcAt (base + 29) ∧ s'.mem = s.mem ∧
      s'.getReg .x12 = (p2 >>> 4) ||| (p3 <<< 60) ∧
      s'.getReg .x13 = p3 >>> 4 ∧
      (∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → s'.getReg r = s.getReg r) := by
  dsimp only
  set hi00 := s.getReg .x6;  set lo01 := s.getReg .x7
  set hi01 := s.getReg .x28; set lo10 := s.getReg .x29
  set hi10 := s.getReg .x30; set lo11 := s.getReg .x31; set hi11 := s.getReg .x10
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hv9, hr9⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hv11, hr11⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hv12, hr12⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hv13, hr13⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hv14, hr14⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hv15, hr15⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hv16, hr16⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpc15) hpc15 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hv17, hr17⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc16) hpc16 (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hv18, hr18⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpc17) hpc17 (by decide)
  have h13_oth : ∀ r, r ≠ .x6 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → s13.getReg r = s.getReg r :=
    fun r h6 h12 h13 h14 =>
      (hr13 r h13).trans ((hr12 r h14).trans ((hr11 r h12).trans ((hr10 r h13).trans
        ((hr9 r h14).trans ((hr8 r h12).trans ((hr7 r h13).trans ((hr6 r h12).trans
          ((hr5 r h12).trans ((hr4 r h13).trans ((hr3 r h6).trans ((hr2 r h12).trans (hr1 r h6))))))))))))
  have hc1a : s2.getReg .x12 = if BitVec.ult (hi00 + lo01) lo01 then 1#64 else 0#64 := by
    rw [hv2, hv1, hr1 .x7 (by decide)]
  have hp1 : s3.getReg .x6 = hi00 + lo01 + lo10 := by
    rw [hv3, hr2 .x6 (by decide), hv1, hr2 .x29 (by decide), hr1 .x29 (by decide)]
  have hc1b : s4.getReg .x13 = if BitVec.ult (hi00 + lo01 + lo10) lo10 then 1#64 else 0#64 := by
    rw [hv4, hp1, hr3 .x29 (by decide), hr2 .x29 (by decide), hr1 .x29 (by decide)]
  have hc12 : s5.getReg .x12 = s2.getReg .x12 + s4.getReg .x13 := by
    rw [hv5, hr4 .x12 (by decide), hr3 .x12 (by decide)]
  have ht2a : s6.getReg .x12 = s5.getReg .x12 + hi01 := by
    rw [hv6, hr5 .x28 (by decide), hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28 (by decide)]
  have hc2a : s7.getReg .x13 = if BitVec.ult (s6.getReg .x12) hi01 then 1#64 else 0#64 := by
    rw [hv7, hr6 .x28 (by decide), hr5 .x28 (by decide), hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28 (by decide)]
  have ht2b : s8.getReg .x12 = s6.getReg .x12 + hi10 := by
    rw [hv8, hr7 .x12 (by decide), hr7 .x30 (by decide), hr6 .x30 (by decide), hr5 .x30 (by decide),
        hr4 .x30 (by decide), hr3 .x30 (by decide), hr2 .x30 (by decide), hr1 .x30 (by decide)]
  have hc2b : s9.getReg .x14 = if BitVec.ult (s8.getReg .x12) hi10 then 1#64 else 0#64 := by
    rw [hv9, hr8 .x30 (by decide), hr7 .x30 (by decide), hr6 .x30 (by decide), hr5 .x30 (by decide),
        hr4 .x30 (by decide), hr3 .x30 (by decide), hr2 .x30 (by decide), hr1 .x30 (by decide)]
  have hc23a : s10.getReg .x13 = s7.getReg .x13 + s9.getReg .x14 := by
    rw [hv10, hr9 .x13 (by decide), hr8 .x13 (by decide)]
  have hp2 : s11.getReg .x12 = s8.getReg .x12 + lo11 := by
    rw [hv11, hr10 .x12 (by decide), hr9 .x12 (by decide), hr10 .x31 (by decide), hr9 .x31 (by decide),
        hr8 .x31 (by decide), hr7 .x31 (by decide), hr6 .x31 (by decide), hr5 .x31 (by decide),
        hr4 .x31 (by decide), hr3 .x31 (by decide), hr2 .x31 (by decide), hr1 .x31 (by decide)]
  have hc2c : s12.getReg .x14 = if BitVec.ult (s11.getReg .x12) lo11 then 1#64 else 0#64 := by
    rw [hv12, hr11 .x31 (by decide), hr10 .x31 (by decide), hr9 .x31 (by decide), hr8 .x31 (by decide),
        hr7 .x31 (by decide), hr6 .x31 (by decide), hr5 .x31 (by decide), hr4 .x31 (by decide),
        hr3 .x31 (by decide), hr2 .x31 (by decide), hr1 .x31 (by decide)]
  have hc23 : s13.getReg .x13 = s10.getReg .x13 + s12.getReg .x14 := by
    rw [hv13, hr12 .x13 (by decide), hr11 .x13 (by decide)]
  have hp3 : s14.getReg .x10 = hi11 + s13.getReg .x13 := by
    rw [hv14, h13_oth .x10 (by decide) (by decide) (by decide) (by decide)]
  have h14_12 : s14.getReg .x12 = s11.getReg .x12 := by
    rw [hr14 .x12 (by decide), hr13 .x12 (by decide), hr12 .x12 (by decide)]
  have h18_12 : s18.getReg .x12 = (s11.getReg .x12 >>> 4) ||| (s14.getReg .x10 <<< 60) := by
    rw [hr18 .x12 (by decide), hv17, hr16 .x12 (by decide), hv15, h14_12, hv16,
        hr15 .x10 (by decide), show (4#6).toNat = 4 from rfl, show (60#6).toNat = 60 from rfl]
  have h18_13 : s18.getReg .x13 = s14.getReg .x10 >>> 4 := by
    rw [hv18, hr17 .x10 (by decide), hr16 .x10 (by decide), hr15 .x10 (by decide),
        show (4#6).toNat = 4 from rfl]
  have hrun : GuardedRuns regions image s s18 18 18 :=
    ((((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo
      r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo
      r17).thenDo r18
  refine ⟨s18, hrun, hpc18,
    by rw [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    ?_, ?_, ?_⟩
  · rw [h18_12, hp3, hc23, hc2c, hp2, hc23a, hc2b, ht2b, hc2a, ht2a, hc12, hc1b, hc1a]
  · rw [h18_13, hp3, hc23, hc2c, hp2, hc23a, hc2b, ht2b, hc2a, ht2a, hc12, hc1b, hc1a]
  · intro r h6 h10 h12 h13 h14
    exact (hr18 r h13).trans ((hr17 r h12).trans ((hr16 r h13).trans ((hr15 r h12).trans
      ((hr14 r h10).trans (h13_oth r h6 h12 h13 h14)))))

/-- Complete exact spec of `d2Term1Code` (29 steps, 38 cycles):
`(x12, x13) = ⌊(d_fp^2 * inv_sig2) / 2^132⌋` with `x13 < 2^60`! -/
theorem d2Term1_spec {regions : MemoryRegions} {image : Image} {base paramPtr savePtr : Nat}
    {p : KleinCoordParam} {s : State}
    (hslice : SliceAt image base d2Term1Code)
    (hmem : Klein1DMemValid regions image s paramPtr savePtr p)
    (hpc : s.pc = pcAt base)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 paramPtr) :
    let dFp := s.getReg .x10
    ∃ s' : State, GuardedRuns regions image s s' 29 38 ∧
      s'.pc = pcAt (base + 29) ∧ s'.mem = s.mem ∧
      (s'.getReg .x12).toNat + (s'.getReg .x13).toNat * 2 ^ 64 =
        (dFp.toNat * dFp.toNat * p.invSig2) / 2 ^ 132 ∧
      (s'.getReg .x13).toNat < 2 ^ 60 ∧
      (∀ r, Klein1DPreserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x11 = s.getReg .x11 ∧ s'.getReg .x17 = s.getReg .x17 ∧
      s'.getReg .x20 = s.getReg .x20 ∧ s'.getReg .x21 = s.getReg .x21 ∧
      s'.getReg .x22 = s.getReg .x22 ∧ s'.getReg .x23 = s.getReg .x23 := by
  dsimp only
  set dFp := s.getReg .x10
  obtain ⟨s1, r1, hpc1, hm1, h6, h7, h28, h29, h30, h31, h10, hoth1⟩ :=
    d2Term1_part1 (regions := regions) hslice hmem hpc hx9
  obtain ⟨s2, r2, hpc2, hm2, h12, h13, hoth2⟩ :=
    d2Term1_part2 (regions := regions) hslice hpc1
  have harith := mul128_shr132_arith dFp p.invSig2Lo p.invSig2Hi
  have h12_eq : (s2.getReg .x12).toNat + (s2.getReg .x13).toNat * 2 ^ 64 =
      (dFp.toNat * dFp.toNat * p.invSig2) / 2 ^ 132 := by
    rw [h12, h13, h6, h7, h28, h29, h30, h31, h10]
    exact harith.1
  have h13_lt : (s2.getReg .x13).toNat < 2 ^ 60 := by
    rw [h13, h6, h7, h28, h29, h30, h31, h10]; exact harith.2
  have hoth : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s2.getReg r = s.getReg r :=
    fun r h6 h7 h10 h12 h13 h14 h15 h28 h29 h30 h31 =>
      (hoth2 r h6 h10 h12 h13 h14).trans (hoth1 r h6 h7 h10 h12 h13 h14 h15 h28 h29 h30 h31)
  refine ⟨s2, r1.thenDo r2, hpc2, hm2.trans hm1, h12_eq, h13_lt,
    fun r hp => by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hoth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
    hoth .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hoth .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hoth .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hoth .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hoth .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hoth .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Exact spec of `eFpClampCode` (`[87..106]`, `≤ 19` steps, `≤ 21` cycles):
computes `E_fp = max(0, term1 + C_max_fp - G * LN2_FP)` and dispatches to:
- `base + 0` (outer reject) if `96 ≤ E_int`,
- `base + 129` (`vn_start`, with `x12 = p_frac`) if `E_int = 0`,
- `base + 107` (`bern_e_loop`, with `x12 = p_frac`, `x13 = E_int`, `x14 = INV_E_LO`, `x15 = INV_E_HI`) if `1 ≤ E_int < 96`. -/
theorem eFpClamp_spec {regions : MemoryRegions} {image : Image} {base paramPtr savePtr : Nat}
    {p : KleinCoordParam} {s : State} {G : Nat}
    (hslice : SliceAt image base klein1DCode)
    (hmem : Klein1DMemValid regions image s paramPtr savePtr p)
    (hpc : s.pc = pcAt (base + 87))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 paramPtr)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 savePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 G) (hG : G < 24)
    (hx13_lt : (s.getReg .x13).toNat < 2 ^ 60) :
    let term1 := (s.getReg .x12).toNat + (s.getReg .x13).toNat * 2 ^ 64
    let sumE := term1 + p.cMaxFp.toNat
    let gLn2 := G * LN2_FP
    let eFp := if sumE < gLn2 then 0 else sumE - gLn2
    let eInt := eFp / 2 ^ 64
    let pFrac := eFp % 2 ^ 64
    ∃ s' : State, GuardedRunsLe regions image s s' 19 21 ∧ s'.mem = s.mem ∧
      (∀ r, Klein1DPreserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x17 = s.getReg .x17 ∧
      s'.getReg .x20 = s.getReg .x20 ∧ s'.getReg .x21 = s.getReg .x21 ∧
      s'.getReg .x22 = s.getReg .x22 ∧ s'.getReg .x23 = s.getReg .x23 ∧
      (96 ≤ eInt → s'.pc = pcAt (base + K1D_OUTER_IDX)) ∧
      (eInt = 0 → s'.pc = pcAt (base + K1D_VNSTART_IDX) ∧ s'.getReg .x12 = BitVec.ofNat 64 pFrac) ∧
      (0 < eInt → eInt < 96 →
        s'.pc = pcAt (base + K1D_BERNE_IDX) ∧
        s'.getReg .x12 = BitVec.ofNat 64 pFrac ∧
        s'.getReg .x13 = BitVec.ofNat 64 eInt ∧
        s'.getReg .x14 = BitVec.ofNat 64 INV_E_LO ∧
        s'.getReg .x15 = BitVec.ofNat 64 INV_E_HI) := by
  dsimp only
  have hslE := slice_k1d_eFp hslice
  set tLo := s.getReg .x12; set tHi := s.getReg .x13
  set term1 := tLo.toNat + tHi.toNat * 2 ^ 64
  set sumE := term1 + p.cMaxFp.toNat
  set gLn2 := G * LN2_FP
  have hpc0 : s.pc = pcAt (base + 87 + 0) := hpc
  -- First 10 steps (87..96, 10 steps, 12 cycles): s = term1 + C_max_fp, g = G * LN2_FP, b0, E_lo, g_hi'
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslE (k := 0) (by decide) hpc0) hpc0
      hmem.1 (by decide : 2 < 4)
      (by rw [hx9, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 from rfl, bv64_add]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslE (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslE (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslE (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslE (k := 4) (by decide) hpc4) hpc4
      hmem.2.1 (by decide : 12 < 15)
      (by rw [hr4 .x26 (by decide), hr3 .x26 (by decide), hr2 .x26 (by decide), hr1 .x26 (by decide),
              hx26, show signExtend12 (96 : BitVec 12) = BitVec.ofNat 64 96 from rfl, bv64_add]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslE (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslE (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslE (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hv9, hr9⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslE (k := 8) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslE (k := 9) (by decide) hpc9) hpc9 (by decide)
  have h1_14 : s1.getReg .x14 = p.cMaxFp := by
    rw [hv1, show paramPtr + 8 * 2 = paramPtr + 16 by omega]; exact hmem.2.2.2.2.1
  have h2_12 : s2.getReg .x12 = tLo + p.cMaxFp := by rw [hv2, hr1 .x12 (by decide), h1_14]
  have h3_6 : s3.getReg .x6 = if BitVec.ult (tLo + p.cMaxFp) p.cMaxFp then 1#64 else 0#64 := by
    rw [hv3, h2_12, hr2 .x14 (by decide), h1_14]
  have h4_13 : s4.getReg .x13 = tHi + s3.getReg .x6 := by
    rw [hv4, hr3 .x13 (by decide), hr2 .x13 (by decide), hr1 .x13 (by decide)]
  have hsum_eq : (s2.getReg .x12).toNat + (s4.getReg .x13).toNat * 2 ^ 64 = sumE := by
    have hc := bv64_add_carry_nat tLo p.cMaxFp
    have hcle : (s3.getReg .x6).toNat ≤ 1 := by rw [h3_6]; split_ifs <;> decide
    have h4nat : (s4.getReg .x13).toNat = tHi.toNat + (s3.getReg .x6).toNat := by
      rw [h4_13, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [h2_12, h4nat, h3_6]
    dsimp only [sumE, term1]; nlinarith
  have h5_14 : s5.getReg .x14 = BitVec.ofNat 64 LN2_FP := by
    rw [hv5, show savePtr + 8 * 12 = savePtr + 96 by omega]
    have hrm : rdW s4 (savePtr + 96) = rdW s (savePtr + 96) := by
      unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]
    exact hrm.trans hmem.2.2.2.2.2.2.1
  have h5_11 : s5.getReg .x11 = BitVec.ofNat 64 G := by
    rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide),
        hr1 .x11 (by decide), hx11]
  have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 G * BitVec.ofNat 64 LN2_FP := by
    rw [hv6, h5_11, h5_14]
  have h7_7 : s7.getReg .x7 = rv64_mulhu (BitVec.ofNat 64 G) (BitVec.ofNat 64 LN2_FP) := by
    rw [hv7, hr6 .x11 (by decide), hr6 .x14 (by decide), h5_11, h5_14]
  have hgln2_eq : (s6.getReg .x6).toNat + (s7.getReg .x7).toNat * 2 ^ 64 = gLn2 := by
    rw [h6_6, h7_7, rv64_mul_mulhu_combine, bv64_toNat_eq (by omega),
        bv64_toNat_eq (by unfold LN2_FP; decide)]
  have h7_lt : (s7.getReg .x7).toNat < 24 := by
    have hlt : gLn2 < 24 * 2 ^ 64 := by dsimp only [gLn2]; unfold LN2_FP; omega
    omega
  set sLo := s2.getReg .x12; set sHi := s4.getReg .x13
  set gLo := s6.getReg .x6;  set gHi := s7.getReg .x7
  have h7_12 : s7.getReg .x12 = sLo := by
    rw [hr7 .x12 (by decide), hr6 .x12 (by decide), hr5 .x12 (by decide), hr4 .x12 (by decide), hr3 .x12 (by decide)]
  have h8_14 : s8.getReg .x14 = if BitVec.ult sLo gLo then 1#64 else 0#64 := by
    rw [hv8, h7_12, hr7 .x6 (by decide)]
  have h9_12 : s9.getReg .x12 = sLo - gLo := by
    rw [hv9, hr8 .x12 (by decide), h7_12, hr8 .x6 (by decide), hr7 .x6 (by decide)]
  have h10_7 : s10.getReg .x7 = gHi + s8.getReg .x14 := by
    rw [hv10, hr9 .x7 (by decide), hr8 .x7 (by decide), hr9 .x14 (by decide)]
  have h10_13 : s10.getReg .x13 = sHi := by
    rw [hr10 .x13 (by decide), hr9 .x13 (by decide), hr8 .x13 (by decide), hr7 .x13 (by decide),
        hr6 .x13 (by decide), hr5 .x13 (by decide)]
  have h10_12 : s10.getReg .x12 = sLo - gLo := (hr10 .x12 (by decide)).trans h9_12
  have h10_7_nat : (s10.getReg .x7).toNat = gHi.toNat + (s8.getReg .x14).toNat := by
    have hb0_le : (s8.getReg .x14).toNat ≤ 1 := by rw [h8_14]; split_ifs <;> decide
    rw [h10_7, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hb0_rel := bv64_sub_borrow_eq sLo gLo
  rw [← h8_14] at hb0_rel
  have hcmp_iff : (s10.getReg .x7).toNat ≤ (s10.getReg .x13).toNat ↔ gLn2 ≤ sumE := by
    rw [h10_7_nat, h10_13, ← hsum_eq, ← hgln2_eq]
    have hsLo := sLo.isLt; have hgLo := gLo.isLt
    by_cases hlt : BitVec.ult sLo gLo = true
    · have h1 : (s8.getReg .x14).toNat = 1 := by rw [h8_14, if_pos hlt]; rfl
      have hsl : sLo.toNat < gLo.toNat := BitVec.ult_iff_toNat_lt.mp hlt
      rw [h1]; omega
    · have hf : BitVec.ult sLo gLo = false := Bool.eq_false_iff.mpr hlt
      have h0 : (s8.getReg .x14).toNat = 0 := by rw [h8_14, hf]; rfl
      have hsl : gLo.toNat ≤ sLo.toNat := Nat.le_of_not_lt fun h => hlt (BitVec.ult_iff_toNat_lt.mpr h)
      rw [h0]; omega
  have h10_oth : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → s10.getReg r = s.getReg r :=
    fun r h6 h7 h12 h13 h14 =>
      (hr10 r h7).trans ((hr9 r h12).trans ((hr8 r h14).trans ((hr7 r h7).trans
        ((hr6 r h6).trans ((hr5 r h14).trans ((hr4 r h13).trans ((hr3 r h6).trans
          ((hr2 r h12).trans (hr1 r h14)))))))))
  have hrun10 : GuardedRuns regions image s s10 10 12 :=
    ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo
      r9).thenDo r10
  have hmem10 : s10.mem = s.mem := by rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  by_cases hlt_sum : sumE < gLn2
  · -- Clamp to 0 (branch at k=10 NOT taken -> k=11,12,13 -> JAL to 129; 14 steps, 16 cycles)
    have hlt_reg : (s10.getReg .x13).toNat < (s10.getReg .x7).toNat := by
      by_contra hge; exact (Nat.not_le.mpr hlt_sum) (hcmp_iff.mp (Nat.le_of_not_lt hge))
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslE (k := 10) (by decide) hpc10) hpc10 hlt_reg
    obtain ⟨s12, r12, hpc12, hm12, hv12, hr12⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslE (k := 11) (by decide) hpc11) hpc11 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hv13, hr13⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslE (k := 12) (by decide) hpc12) hpc12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslE (k := 13) (by decide) hpc13) hpc13
        (by
          have hrel := pcAt_add_signExtend21_rel (base := base + 100) (fromIdx := 0) (toIdx := 29)
            (by decide) (by decide)
          have hjo : relJalOff 100 K1D_VNSTART_IDX = relJalOff 0 29 := rfl
          rw [hjo, show base + 87 + 13 = base + 100 by omega]
          simpa only [Nat.add_zero, show base + 100 + 29 = base + K1D_VNSTART_IDX by unfold K1D_VNSTART_IDX; omega] using hrel)
    have h14_oth : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → s14.getReg r = s.getReg r :=
      fun r h6 h7 h12 h13 h14 =>
        (hr14 r).trans ((hr13 r h13).trans ((hr12 r h12).trans ((hr11 r).trans (h10_oth r h6 h7 h12 h13 h14))))
    simp only [hlt_sum, ↓reduceIte, Nat.zero_div, Nat.zero_mod]
    refine ⟨s14, (GuardedRunsLe.of_exact ((((hrun10.thenDo r11).thenDo r12).thenDo r13).thenDo r14)).mono
        (by decide) (by decide),
      by rw [hm14, hm13, hm12, hm11, hmem10],
      fun r hp => by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact h14_oth _ (by decide) (by decide) (by decide) (by decide) (by decide),
      h14_oth .x17 (by decide) (by decide) (by decide) (by decide) (by decide),
      h14_oth .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
      h14_oth .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
      h14_oth .x22 (by decide) (by decide) (by decide) (by decide) (by decide),
      h14_oth .x23 (by decide) (by decide) (by decide) (by decide) (by decide),
      fun h96 => by omega,
      fun _ => ⟨hpc14, by rw [hr14 .x12, hr13 .x12 (by decide), hv12, sext12_zero]⟩,
      fun h0 => by omega⟩
  · -- Normal case: gLn2 ≤ sumE (branch taken at k=10 -> k=14)
    have hge_sum : gLn2 ≤ sumE := Nat.le_of_not_lt hlt_sum
    have hge_reg : (s10.getReg .x7).toNat ≤ (s10.getReg .x13).toNat := hcmp_iff.mpr hge_sum
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslE (k := 10) (by decide) hpc10) hpc10 hge_reg
        (by
          have hrel := pcAt_add_signExtend13_rel (base := base + 97) (fromIdx := 0) (toIdx := 4)
            (by decide) (by decide)
          have hbo : relBranchOff 97 101 = relBranchOff 0 4 := rfl
          rw [hbo, show base + 87 + 10 = base + 97 by omega]
          simpa only [Nat.add_zero, show base + 97 + 4 = base + 87 + 14 by omega] using hrel)
    obtain ⟨s12, r12, hpc12, hm12, hv12, hr12⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslE (k := 14) (by decide) hpc11) hpc11 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hv13, hr13⟩ :=
      step_sltiu_ex (regions := regions) (fetch_of_slice hslE (k := 15) (by decide) hpc12) hpc12 (by decide)
    have hsub_eq : (s10.getReg .x12).toNat + (s12.getReg .x13).toNat * 2 ^ 64 = sumE - gLn2 := by
      have h12nat : (s12.getReg .x13).toNat = (s10.getReg .x13).toNat - (s10.getReg .x7).toNat := by
        rw [hv12, hr11 .x13, hr11 .x7, BitVec.toNat_sub]
        have := (s10.getReg .x13).isLt; omega
      rw [h10_12, h12nat, h10_13, h10_7_nat, ← hsum_eq, ← hgln2_eq]
      have : (sLo - gLo).toNat + (sHi.toNat - (gHi.toNat + (s8.getReg .x14).toNat)) * 2 ^ 64 +
          (gLo.toNat + gHi.toNat * 2 ^ 64) = sLo.toNat + sHi.toNat * 2 ^ 64 := by
        have hsub_mul : (sHi.toNat - (gHi.toNat + (s8.getReg .x14).toNat)) * 2 ^ 64 =
            sHi.toNat * 2 ^ 64 - (gHi.toNat + (s8.getReg .x14).toNat) * 2 ^ 64 := Nat.sub_mul _ _ _
        have hle_mul : (gHi.toNat + (s8.getReg .x14).toNat) * 2 ^ 64 ≤ sHi.toNat * 2 ^ 64 :=
          Nat.mul_le_mul_right _ (by rw [← h10_13, ← h10_7_nat]; exact hge_reg)
        omega
      omega
    have hE_hi : (s12.getReg .x13).toNat = (sumE - gLn2) / 2 ^ 64 := by
      rw [← hsub_eq, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (s10.getReg .x12).isLt, Nat.zero_add]
    have hE_lo : s10.getReg .x12 = BitVec.ofNat 64 ((sumE - gLn2) % 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [← hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (s10.getReg .x12).isLt,
          bv64_toNat_eq (s10.getReg .x12).isLt]
    have h13_6 : s13.getReg .x6 = if (sumE - gLn2) / 2 ^ 64 < 96 then 1#64 else 0#64 := by
      rw [hv13, show signExtend12 (96 : BitVec 12) = 96#64 from rfl]
      simp only [BitVec.ult_iff_toNat_lt, show (96#64).toNat = 96 from rfl, hE_hi]
    have hrun13 : GuardedRuns regions image s s13 13 15 :=
      ((hrun10.thenDo r11).thenDo r12).thenDo r13
    have hmem13 : s13.mem = s.mem := by rw [hm13, hm12, hm11, hmem10]
    have h13_oth : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → s13.getReg r = s.getReg r :=
      fun r h6 h7 h12 h13 h14 =>
        (hr13 r h6).trans ((hr12 r h13).trans ((hr11 r).trans (h10_oth r h6 h7 h12 h13 h14)))
    simp only [hlt_sum, ↓reduceIte]
    by_cases h96 : 96 ≤ (sumE - gLn2) / 2 ^ 64
    · -- Reject: E_int >= 96 (branch taken at k=16 -> base + 0; 14 steps, 16 cycles)
      have hx6_0 : s13.getReg .x6 = s13.getReg .x0 := by
        rw [h13_6, ite_eq_right_iff.mpr (fun h => by omega), getReg_x0]
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslE (k := 16) (by decide) hpc13) hpc13 hx6_0
          (by
            have hrel := pcAt_add_signExtend13_rel (base := base) (fromIdx := 103) (toIdx := 0)
              (by decide) (by decide)
            rw [show base + 87 + 16 = base + 103 by omega]; exact hrel)
      refine ⟨s14, (GuardedRunsLe.of_exact (hrun13.thenDo r14)).mono (by decide) (by decide),
        by rw [hm14, hmem13],
        fun r hp => by
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact (hr14 _).trans (h13_oth _ (by decide) (by decide) (by decide) (by decide) (by decide)),
        (hr14 .x17).trans (h13_oth .x17 (by decide) (by decide) (by decide) (by decide) (by decide)),
        (hr14 .x20).trans (h13_oth .x20 (by decide) (by decide) (by decide) (by decide) (by decide)),
        (hr14 .x21).trans (h13_oth .x21 (by decide) (by decide) (by decide) (by decide) (by decide)),
        (hr14 .x22).trans (h13_oth .x22 (by decide) (by decide) (by decide) (by decide) (by decide)),
        (hr14 .x23).trans (h13_oth .x23 (by decide) (by decide) (by decide) (by decide) (by decide)),
        fun _ => hpc14, fun h0 => by omega, fun _ hlt => by omega⟩
    · -- E_int < 96: branch NOT taken at k=16
      have hx6_1 : s13.getReg .x6 ≠ s13.getReg .x0 := by
        rw [h13_6, ite_eq_left_iff.mpr (fun h => by omega), getReg_x0]; decide
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslE (k := 16) (by decide) hpc13) hpc13 hx6_1
      have h14_13 : s14.getReg .x13 = BitVec.ofNat 64 ((sumE - gLn2) / 2 ^ 64) := by
        rw [hr14 .x13, hr13 .x13 (by decide)]
        apply BitVec.eq_of_toNat_eq; rw [hE_hi, bv64_toNat_eq (by omega)]
      have h14_12 : s14.getReg .x12 = BitVec.ofNat 64 ((sumE - gLn2) % 2 ^ 64) := by
        rw [hr14 .x12, hr13 .x12 (by decide), hr12 .x12 (by decide), hr11 .x12, hE_lo]
      by_cases he0 : (sumE - gLn2) / 2 ^ 64 = 0
      · -- E_int == 0 -> branch taken at k=17 -> vn_start (15 steps, 17 cycles)
        obtain ⟨s15, r15, hpc15, hm15, hr15⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslE (k := 17) (by decide) hpc14) hpc14
            (by rw [h14_13, he0, getReg_x0])
            (by
              have hrel := pcAt_add_signExtend13_rel (base := base + 104) (fromIdx := 0) (toIdx := 25)
                (by decide) (by decide)
              have hbo : relBranchOff 104 K1D_VNSTART_IDX = relBranchOff 0 25 := rfl
              rw [hbo, show base + 87 + 17 = base + 104 by omega]
              simpa only [Nat.add_zero, show base + 104 + 25 = base + K1D_VNSTART_IDX by unfold K1D_VNSTART_IDX; omega] using hrel)
        refine ⟨s15, (GuardedRunsLe.of_exact ((hrun13.thenDo r14).thenDo r15)).mono (by decide) (by decide),
          by rw [hm15, hm14, hmem13],
          fun r hp => by
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact (hr15 _).trans ((hr14 _).trans (h13_oth _ (by decide) (by decide) (by decide) (by decide) (by decide))),
          (hr15 .x17).trans ((hr14 .x17).trans (h13_oth .x17 (by decide) (by decide) (by decide) (by decide) (by decide))),
          (hr15 .x20).trans ((hr14 .x20).trans (h13_oth .x20 (by decide) (by decide) (by decide) (by decide) (by decide))),
          (hr15 .x21).trans ((hr14 .x21).trans (h13_oth .x21 (by decide) (by decide) (by decide) (by decide) (by decide))),
          (hr15 .x22).trans ((hr14 .x22).trans (h13_oth .x22 (by decide) (by decide) (by decide) (by decide) (by decide))),
          (hr15 .x23).trans ((hr14 .x23).trans (h13_oth .x23 (by decide) (by decide) (by decide) (by decide) (by decide))),
          fun h => by omega, fun _ => ⟨hpc15, by rw [hr15 .x12, h14_12]⟩, fun h => by omega⟩
      · -- 1 <= E_int < 96: branch NOT taken at k=17 -> load INV_E_LO, INV_E_HI -> fall to 107 (17 steps, 19 cycles)
        have hne0 : s14.getReg .x13 ≠ s14.getReg .x0 := by
          rw [h14_13, getReg_x0]
          intro h
          have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this
          exact he0 this
        obtain ⟨s15, r15, hpc15, hm15, hr15⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslE (k := 17) (by decide) hpc14) hpc14 hne0
        have h15_26 : s15.getReg .x26 = BitVec.ofNat 64 savePtr := by
          rw [hr15 .x26, hr14 .x26, h13_oth .x26 (by decide) (by decide) (by decide) (by decide) (by decide), hx26]
        obtain ⟨s16, r16, hpc16, hm16, hv16, hr16⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslE (k := 18) (by decide) hpc15) hpc15
            hmem.2.1 (by decide : 13 < 15)
            (by rw [h15_26, show signExtend12 (104 : BitVec 12) = BitVec.ofNat 64 104 from rfl, bv64_add]) (by decide)
        obtain ⟨s17, r17, hpc17, hm17, hv17, hr17⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslE (k := 19) (by decide) hpc16) hpc16
            hmem.2.1 (by decide : 14 < 15)
            (by rw [hr16 .x26 (by decide), h15_26, show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 from rfl, bv64_add]) (by decide)
        have h17_14 : s17.getReg .x14 = BitVec.ofNat 64 INV_E_LO := by
          rw [hr17 .x14 (by decide), hv16, show savePtr + 8 * 13 = savePtr + 104 by omega]
          have hrm : rdW s15 (savePtr + 104) = rdW s (savePtr + 104) := by
            unfold rdW MachineState.getMem; rw [hm15, hm14, hmem13]
          exact hrm.trans hmem.2.2.2.2.2.2.2.1
        have h17_15 : s17.getReg .x15 = BitVec.ofNat 64 INV_E_HI := by
          rw [hv17, show savePtr + 8 * 14 = savePtr + 112 by omega]
          have hrm : rdW s16 (savePtr + 112) = rdW s (savePtr + 112) := by
            unfold rdW MachineState.getMem; rw [hm16, hm15, hm14, hmem13]
          exact hrm.trans hmem.2.2.2.2.2.2.2.2
        have h17_oth : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
            s17.getReg r = s.getReg r := fun r h6 h7 h12 h13 h14 h15 =>
          (hr17 r h15).trans ((hr16 r h14).trans ((hr15 r).trans ((hr14 r).trans
            (h13_oth r h6 h7 h12 h13 h14))))
        refine ⟨s17, (GuardedRunsLe.of_exact ((((hrun13.thenDo r14).thenDo r15).thenDo r16).thenDo r17)).mono
            (by decide) (by decide),
          by rw [hm17, hm16, hm15, hm14, hmem13],
          fun r hp => by
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact h17_oth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h17_oth .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h17_oth .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h17_oth .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h17_oth .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h17_oth .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fun h => by omega, fun h => by omega,
          fun _ _ => ⟨by rw [hpc17]; congr 1,
            by rw [hr17 .x12 (by decide), hr16 .x12 (by decide), hr15 .x12, h14_12],
            by rw [hr17 .x13 (by decide), hr16 .x13 (by decide), hr15 .x13, h14_13],
            h17_14, h17_15⟩⟩

end Submission.Klein
