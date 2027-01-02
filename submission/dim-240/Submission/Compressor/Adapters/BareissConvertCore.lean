import Submission.Compressor.Adapters.BareissDivRound

/-!
# Relocatable RV64IM Bareiss `(D_r, ν) → (D, MU)` Cholesky Converter & Primal/Dual Bridges

Converts exact strided `[a, a + k)` Bareiss minor matrices `M` (stored in row-major `n × n`
layout with `L_in` signed 64-bit two's-complement limbs per entry, matching `GenBareiss` /
`CellLayout64`: `D_0 = 1`, `M[j][j] = D_{j+1} > 0`, `M[i][j] = ν_{i,j} = D_{j+1} * μ_{i,j}`
for `i > j`) into word-aligned fixed-point Cholesky tables `(D_out, MU_out)` at precision
`P = 64 * P_words`, reusing audited `Compressor.Primal.BigIntDiv.biDivRemUCode` via
`bareissDivRoundSCode`:

- `bareissToCholeskyCode` (361 RV64IM instructions, `JALR x0, ra, 0` wrapped, zero stack):
  - Input: `x10 = desc_ptr` pointing to 11 contiguous 64-bit descriptor words:
    `[n, a, k, L_in, P_words, L_D, L_MU, M_ptr, D_out_ptr, MU_out_ptr, scratch_ptr]`.
  - Preserves **`sp` (`x2`) + all 13 `IsCalleeSaved` (`IsFullCalleeSaved`)** and returns to ANY
    4-byte-aligned `retPC : BitVec 64`.
  - Writes ONLY `D_out`, `MU_out`, and `scratch` (`28 + 3 * P_words + 5 * L_in` words).
  - Outputs:
    - `D_out[i]` (`0 ≤ i < k`, `L_D` unsigned limbs): `bareissRoundU P_words D_{a+i+1} D_{a+i}`
      (handling `a + i = 0` cleanly via `D_0 = 1` in `oneBuf`).
    - `MU_out[i, j]` (`0 ≤ j < i < k`) AND mirrored upper-triangular `MU_out[j, i]` (`0 ≤ j < i < k`,
      `L_MU` signed limbs): `bareissRoundS P_words ν_{a+i, a+j} D_{a+j+1}` — directly feeding BOTH
      lower-triangular consumers AND audited `Compressor.Primal` / `Compressor.Dual`!
- Also re-exports `Compressor.Adapters.BareissCellConvert` (`cellLayout64ToCholeskyCode`, 411 instrs)
  and provides direct end-to-end **Primal & Dual Bridge Theorems** discharging `Compressor.Primal`
  and `Compressor.Dual` fixed-point Cholesky error hypotheses directly from RV64IM post-states!
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

-- =====================================================================
-- Section 1: Code Definition (361 instrs) & Static Properties
-- =====================================================================

def btcOffDiv  : Nat := 119
def btcOffZero : Nat := btcOffDiv + divOffZero
def btcOffCopy : Nat := btcOffDiv + divOffCopy

/-- 118-instruction body of `bareissToCholeskyCode`. -/
def btcBodyPart1 : List Instruction :=
  -- Part 1: Prologue (0..30)
  [ .base (.LD   .x5  .x10 (80 : BitVec 12))          -- 0:  scratch_ptr
  , .base (.SD   .x5  .x1  (0 : BitVec 12))           -- 1:  save ra
  , .base (.SD   .x5  .x8  (8 : BitVec 12))           -- 2:  save s0
  , .base (.SD   .x5  .x9  (16 : BitVec 12))          -- 3:  save s1
  , .base (.SD   .x5  .x18 (24 : BitVec 12))          -- 4:  save s2
  , .base (.SD   .x5  .x19 (32 : BitVec 12))          -- 5:  save s3
  , .base (.SD   .x5  .x20 (40 : BitVec 12))          -- 6:  save s4
  , .base (.SD   .x5  .x21 (48 : BitVec 12))          -- 7:  save s5
  , .base (.SD   .x5  .x22 (56 : BitVec 12))          -- 8:  save s6
  , .base (.SD   .x5  .x23 (64 : BitVec 12))          -- 9:  save s7
  , .base (.SD   .x5  .x24 (72 : BitVec 12))          -- 10: save s8
  , .base (.SD   .x5  .x25 (80 : BitVec 12))          -- 11: save s9
  , .base (.SD   .x5  .x26 (88 : BitVec 12))          -- 12: save s10
  , .base (.SD   .x5  .x27 (96 : BitVec 12))          -- 13: save s11
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))           -- 14: s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0 : BitVec 12))           -- 15: s1 = scratch_ptr
  , .base (.LD   .x18 .x8  (0 : BitVec 12))           -- 16: s2 = n
  , .base (.LD   .x19 .x8  (8 : BitVec 12))           -- 17: s3 = a
  , .base (.LD   .x20 .x8  (16 : BitVec 12))          -- 18: s4 = k
  , .base (.LD   .x21 .x8  (24 : BitVec 12))          -- 19: s5 = L_in
  , .base (.LD   .x22 .x8  (32 : BitVec 12))          -- 20: s6 = P_words
  , .base (.LD   .x23 .x8  (40 : BitVec 12))          -- 21: s7 = L_D
  , .base (.LD   .x24 .x8  (48 : BitVec 12))          -- 22: s8 = L_MU
  , .base (.ADDI .x10 .x9  (104 : BitVec 12))         -- 23: oneBuf = scratch + 104
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))           -- 24: L_in
  , .base (.JAL  .x1  (relJalOff 25 btcOffZero))      -- 25: biZero(oneBuf, L_in)
  , .base (.ADDI .x5  .x0  (1 : BitVec 12))           -- 26: 1
  , .base (.SD   .x9  .x5  (104 : BitVec 12))         -- 27: oneBuf[0] = 1
  , .base (.ADDI .x5  .x9  (104 : BitVec 12))         -- 28: oneBuf
  , .base (.SLLI .x6  .x21 (3#6))                     -- 29: 8 * L_in
  , .base (.ADD  .x25 .x5  .x6)                       -- 30: s9 = divWorkPtr
  -- Part 2: D_out loop (31..59)
  , .base (.ADDI .x26 .x0  (0 : BitVec 12))           -- 31: s10 = i = 0
  , .base (.BGEU .x26 .x20 (relBranchOff 32 60))      -- 32: if i >= k goto 60
  , .base (.MUL  .x5  .x26 .x23)                      -- 33: i * L_D
  , .base (.SLLI .x5  .x5  (3#6))                     -- 34: 8 * i * L_D
  , .base (.LD   .x6  .x8  (64 : BitVec 12))          -- 35: D_out_ptr
  , .base (.ADD  .x10 .x6  .x5)                       -- 36: out_ptr = D_out[i]
  , .base (.ADD  .x5  .x19 .x26)                      -- 37: idx = a + i
  , .base (.MUL  .x6  .x5  .x18)                      -- 38: idx * n
  , .base (.ADD  .x6  .x6  .x5)                       -- 39: idx * n + idx
  , .base (.MUL  .x6  .x6  .x21)                      -- 40: (idx * n + idx) * L_in
  , .base (.SLLI .x6  .x6  (3#6))                     -- 41: 8 * ...
  , .base (.LD   .x7  .x8  (56 : BitVec 12))          -- 42: M_ptr
  , .base (.ADD  .x11 .x7  .x6)                       -- 43: num_ptr = M[idx][idx]
  , .base (.ADDI .x12 .x9  (104 : BitVec 12))         -- 44: den_ptr = oneBuf
  , .base (.BEQ  .x5  .x0  (relBranchOff 45 53))      -- 45: if idx == 0 goto 53
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))    -- 46: prev = idx - 1
  , .base (.MUL  .x6  .x5  .x18)                      -- 47: prev * n
  , .base (.ADD  .x6  .x6  .x5)                       -- 48: prev * n + prev
  , .base (.MUL  .x6  .x6  .x21)                      -- 49: (prev * n + prev) * L_in
  , .base (.SLLI .x6  .x6  (3#6))                     -- 50: 8 * ...
  , .base (.LD   .x7  .x8  (56 : BitVec 12))          -- 51: M_ptr
  , .base (.ADD  .x12 .x7  .x6)                       -- 52: den_ptr = M[prev][prev]
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))           -- 53: L_in
  , .base (.ADDI .x14 .x22 (0 : BitVec 12))           -- 54: P_words
  , .base (.ADDI .x15 .x23 (0 : BitVec 12))           -- 55: L_D
  , .base (.ADDI .x16 .x25 (0 : BitVec 12))           -- 56: divWorkPtr
  , .base (.JAL  .x1  (relJalOff 57 btcOffDiv))       -- 57: bareissDivRoundS
  , .base (.ADDI .x26 .x26 (1 : BitVec 12))           -- 58: i++
  , .base (.JAL  .x0  (relJalOff 59 32))              -- 59: goto 32
  ]

def btcBodyPart2 : List Instruction :=
  -- Part 3: MU_out nested loop (60..104, local indices 0..44)
  [ .base (.ADDI .x26 .x0  (0 : BitVec 12))           -- 60: s10 = i = 0
  , .base (.BGEU .x26 .x20 (relBranchOff 61 105))     -- 61: if i >= k goto 105
  , .base (.ADDI .x27 .x0  (0 : BitVec 12))           -- 62: s11 = j = 0
  , .base (.BGEU .x27 .x26 (relBranchOff 63 103))     -- 63: if j >= i goto 103
  , .base (.MUL  .x5  .x26 .x20)                      -- 64: i * k
  , .base (.ADD  .x5  .x5  .x27)                      -- 65: i * k + j
  , .base (.MUL  .x5  .x5  .x24)                      -- 66: (i * k + j) * L_MU
  , .base (.SLLI .x5  .x5  (3#6))                     -- 67: 8 * ...
  , .base (.LD   .x6  .x8  (72 : BitVec 12))          -- 68: MU_out_ptr
  , .base (.ADD  .x10 .x6  .x5)                       -- 69: out_lo_ptr = MU_out[i, j]
  , .base (.ADD  .x5  .x19 .x26)                      -- 70: ri = a + i
  , .base (.ADD  .x6  .x19 .x27)                      -- 71: cj = a + j
  , .base (.MUL  .x5  .x5  .x18)                      -- 72: ri * n
  , .base (.ADD  .x5  .x5  .x6)                       -- 73: ri * n + cj
  , .base (.MUL  .x5  .x5  .x21)                      -- 74: (ri * n + cj) * L_in
  , .base (.SLLI .x5  .x5  (3#6))                     -- 75: 8 * ...
  , .base (.LD   .x7  .x8  (56 : BitVec 12))          -- 76: M_ptr
  , .base (.ADD  .x11 .x7  .x5)                       -- 77: num_ptr = M[ri][cj]
  , .base (.MUL  .x5  .x6  .x18)                      -- 78: cj * n
  , .base (.ADD  .x5  .x5  .x6)                       -- 79: cj * n + cj
  , .base (.MUL  .x5  .x5  .x21)                      -- 80: (cj * n + cj) * L_in
  , .base (.SLLI .x5  .x5  (3#6))                     -- 81: 8 * ...
  , .base (.ADD  .x12 .x7  .x5)                       -- 82: den_ptr = M[cj][cj]
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))           -- 83: L_in
  , .base (.ADDI .x14 .x22 (0 : BitVec 12))           -- 84: P_words
  , .base (.ADDI .x15 .x24 (0 : BitVec 12))           -- 85: L_MU
  , .base (.ADDI .x16 .x25 (0 : BitVec 12))           -- 86: divWorkPtr
  , .base (.JAL  .x1  (relJalOff 87 btcOffDiv))       -- 87: bareissDivRoundS
  , .base (.MUL  .x5  .x27 .x20)                      -- 88: j * k
  , .base (.ADD  .x5  .x5  .x26)                      -- 89: j * k + i
  , .base (.MUL  .x5  .x5  .x24)                      -- 90: (j * k + i) * L_MU
  , .base (.SLLI .x5  .x5  (3#6))                     -- 91: 8 * ...
  , .base (.LD   .x6  .x8  (72 : BitVec 12))          -- 92: MU_out_ptr
  , .base (.ADD  .x10 .x6  .x5)                       -- 93: out_hi_ptr = MU_out[j, i]
  , .base (.MUL  .x5  .x26 .x20)                      -- 94: i * k
  , .base (.ADD  .x5  .x5  .x27)                      -- 95: i * k + j
  , .base (.MUL  .x5  .x5  .x24)                      -- 96: (i * k + j) * L_MU
  , .base (.SLLI .x5  .x5  (3#6))                     -- 97: 8 * ...
  , .base (.ADD  .x11 .x6  .x5)                       -- 98: out_lo_ptr = MU_out[i, j]
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))           -- 99: L_MU
  , .base (.JAL  .x1  (relJalOff 100 btcOffCopy))     -- 100: biCopy(MU_out[j, i], MU_out[i, j], L_MU)
  , .base (.ADDI .x27 .x27 (1 : BitVec 12))           -- 101: j++
  , .base (.JAL  .x0  (relJalOff 102 63))             -- 102: goto 63
  , .base (.ADDI .x26 .x26 (1 : BitVec 12))           -- 103: i++
  , .base (.JAL  .x0  (relJalOff 104 61))             -- 104: goto 61
  -- Part 4: Epilogue (105..117)
  , .base (.LD   .x1  .x9  (0 : BitVec 12))           -- 105: restore ra
  , .base (.LD   .x8  .x9  (8 : BitVec 12))           -- 106: restore s0
  , .base (.LD   .x18 .x9  (24 : BitVec 12))          -- 107: restore s2
  , .base (.LD   .x19 .x9  (32 : BitVec 12))          -- 108: restore s3
  , .base (.LD   .x20 .x9  (40 : BitVec 12))          -- 109: restore s4
  , .base (.LD   .x21 .x9  (48 : BitVec 12))          -- 110: restore s5
  , .base (.LD   .x22 .x9  (56 : BitVec 12))          -- 111: restore s6
  , .base (.LD   .x23 .x9  (64 : BitVec 12))          -- 112: restore s7
  , .base (.LD   .x24 .x9  (72 : BitVec 12))          -- 113: restore s8
  , .base (.LD   .x25 .x9  (80 : BitVec 12))          -- 114: restore s9
  , .base (.LD   .x26 .x9  (88 : BitVec 12))          -- 115: restore s10
  , .base (.LD   .x27 .x9  (96 : BitVec 12))          -- 116: restore s11
  , .base (.LD   .x9  .x9  (16 : BitVec 12))          -- 117: restore s1 LAST
  ]

/-- 118-instruction body of `bareissToCholeskyCode` (`btcBodyPart1 ++ btcBodyPart2`). -/
def bareissToCholeskyBodyCode : List Instruction :=
  btcBodyPart1 ++ btcBodyPart2

/-- Full 361-instruction relocatable `JALR`-returning Bareiss-to-Cholesky converter. -/
def bareissToCholeskyCode : List Instruction :=
  jalrWrapCode bareissToCholeskyBodyCode ++ bareissDivRoundSCode

theorem btcBodyPart1_length : btcBodyPart1.length = 60 := rfl
theorem btcBodyPart2_length : btcBodyPart2.length = 58 := rfl

theorem bareissToCholeskyBodyCode_length : bareissToCholeskyBodyCode.length = 118 := by
  simp only [bareissToCholeskyBodyCode, List.length_append, btcBodyPart1_length, btcBodyPart2_length]

theorem bareissToCholeskyCode_length : bareissToCholeskyCode.length = 361 := by
  simp only [bareissToCholeskyCode, jalrWrapCode, List.length_append, List.length_singleton,
    bareissToCholeskyBodyCode_length, bareissDivRoundSCode_length]

theorem btcBodyPart1_encodable : btcBodyPart1.all isEncodable = true := by decide
theorem btcBodyPart2_encodable : btcBodyPart2.all isEncodable = true := by decide

theorem bareissToCholeskyBodyCode_encodable :
    bareissToCholeskyBodyCode.all isEncodable = true := by
  unfold bareissToCholeskyBodyCode
  rw [List.all_append, btcBodyPart1_encodable, btcBodyPart2_encodable]; rfl

theorem bareissToCholeskyCode_encodable :
    bareissToCholeskyCode.all isEncodable = true := by
  unfold bareissToCholeskyCode
  rw [List.all_append, jalrWrapCode_encodable bareissToCholeskyBodyCode_encodable,
      bareissDivRoundSCode_encodable]; rfl

theorem btcBodyPart1_preservesSp : codePreservesSp btcBodyPart1 = true := by decide
theorem btcBodyPart2_preservesSp : codePreservesSp btcBodyPart2 = true := by decide

theorem bareissToCholeskyBodyCode_preservesSp :
    codePreservesSp bareissToCholeskyBodyCode = true :=
  codePreservesSp_append btcBodyPart1_preservesSp btcBodyPart2_preservesSp

theorem bareissToCholeskyCode_preservesSp :
    codePreservesSp bareissToCholeskyCode = true :=
  codePreservesSp_append (jalrWrapCode_preservesSp bareissToCholeskyBodyCode_preservesSp)
    bareissDivRoundSCode_preservesSp

/-- Scratch words required by `bareissToCholeskyCode` (`28 + 3 * P_words + 5 * L_in`). -/
def bareissConvertScratchWords (L_in P_words : Nat) : Nat :=
  13 + L_in + divWorkWords L_in P_words

/-- Proven RV64IM cycle upper bound for `bareissToCholeskyCode`. -/
def bareissConvertCyc (k L_in P_words L_D L_MU : Nat) : Nat :=
  55 + 6 * L_in + k * (39 + divRoundSCyc L_in P_words L_D) +
    k * k * (54 + 8 * L_MU + divRoundSCyc L_in P_words L_MU)

-- =====================================================================
-- Section 2: Configuration, Bareiss Minor Semantics & Slice Extractors
-- =====================================================================

/-- Memory configuration for `bareissToCholeskyCode`. -/
structure BareissConvertCfg where
  n        : Nat
  a        : Nat
  k        : Nat
  L_in     : Nat
  P_words  : Nat
  L_D      : Nat
  L_MU     : Nat
  M_ptr    : Nat
  D_out    : Nat
  MU_out   : Nat
  scratch  : Nat
  desc_ptr : Nat

def BareissConvertCfg.mEntryPtr (c : BareissConvertCfg) (r col : Nat) : Nat :=
  c.M_ptr + 8 * ((r * c.n + col) * c.L_in)

def BareissConvertCfg.dOutPtr (c : BareissConvertCfg) (i : Nat) : Nat :=
  c.D_out + 8 * (i * c.L_D)

def BareissConvertCfg.muOutPtr (c : BareissConvertCfg) (r col : Nat) : Nat :=
  c.MU_out + 8 * ((r * c.k + col) * c.L_MU)

def BareissConvertCfg.oneBufPtr (c : BareissConvertCfg) : Nat :=
  c.scratch + 104

def BareissConvertCfg.divWorkPtr (c : BareissConvertCfg) : Nat :=
  c.scratch + 104 + 8 * c.L_in

/-- Exact Bareiss principal minor `D_r`: `D_0 = 1`, `D_{r+1} = getU s (M[r][r]) L_in`. -/
def BareissConvertCfg.denVal (c : BareissConvertCfg) (s : State) (r : Nat) : Nat :=
  match r with
  | 0     => 1
  | r + 1 => getU s (c.mEntryPtr r r) c.L_in

/-- Exact Bareiss subdiagonal minor `ν_{r, col} = getS s (M[r][col]) L_in`. -/
def BareissConvertCfg.nuVal (c : BareissConvertCfg) (s : State) (r col : Nat) : Int :=
  getS s (c.mEntryPtr r col) c.L_in

def BareissConvertCfg.ModRange (c : BareissConvertCfg) (addr : Nat) : Prop :=
  InRange addr c.D_out (c.D_out + 8 * (c.k * c.L_D)) ∨
  InRange addr c.MU_out (c.MU_out + 8 * (c.k * c.k * c.L_MU)) ∨
  InRange addr c.scratch (c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words)

/-- Descriptor table matching the 11-word ABI at `c.desc_ptr`. -/
def BareissConvertCfg.DescMatches (c : BareissConvertCfg) (s : State) : Prop :=
  rdW s (c.desc_ptr + 0)  = BitVec.ofNat 64 c.n ∧
  rdW s (c.desc_ptr + 8)  = BitVec.ofNat 64 c.a ∧
  rdW s (c.desc_ptr + 16) = BitVec.ofNat 64 c.k ∧
  rdW s (c.desc_ptr + 24) = BitVec.ofNat 64 c.L_in ∧
  rdW s (c.desc_ptr + 32) = BitVec.ofNat 64 c.P_words ∧
  rdW s (c.desc_ptr + 40) = BitVec.ofNat 64 c.L_D ∧
  rdW s (c.desc_ptr + 48) = BitVec.ofNat 64 c.L_MU ∧
  rdW s (c.desc_ptr + 56) = BitVec.ofNat 64 c.M_ptr ∧
  rdW s (c.desc_ptr + 64) = BitVec.ofNat 64 c.D_out ∧
  rdW s (c.desc_ptr + 72) = BitVec.ofNat 64 c.MU_out ∧
  rdW s (c.desc_ptr + 80) = BitVec.ofNat 64 c.scratch

/-- Complete memory/validity preconditions for `bareissToCholeskyCode`. -/
structure BareissConvertCfg.Ok (c : BareissConvertCfg) (regions : MemoryRegions)
    (image : Image) (s0 : State) : Prop where
  hak       : c.a + c.k ≤ c.n
  hLin_pos  : 1 ≤ c.L_in
  hLD_pos   : 1 ≤ c.L_D
  hLMU_pos  : 1 ≤ c.L_MU
  hL_bnd    : c.L_in + c.P_words + c.L_D + c.L_MU < 2 ^ 20
  hn_bnd    : c.n < 2 ^ 20
  hdesc     : BufOk regions image c.desc_ptr 11 false
  hM        : BufOk regions image c.M_ptr (c.n * c.n * c.L_in) false
  hDout     : BufOk regions image c.D_out (c.k * c.L_D) true
  hMUout    : BufOk regions image c.MU_out (c.k * c.k * c.L_MU) true
  hscratch  : BufOk regions image c.scratch (bareissConvertScratchWords c.L_in c.P_words) true
  hdisj_DM  : c.D_out + 8 * (c.k * c.L_D) ≤ c.MU_out ∨ c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.D_out
  hdisj_DS  : c.D_out + 8 * (c.k * c.L_D) ≤ c.scratch ∨ c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.D_out
  hdisj_MS  : c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.scratch ∨ c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.MU_out
  hdisj_dD  : c.desc_ptr + 88 ≤ c.D_out ∨ c.D_out + 8 * (c.k * c.L_D) ≤ c.desc_ptr
  hdisj_dM  : c.desc_ptr + 88 ≤ c.MU_out ∨ c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.desc_ptr
  hdisj_dS  : c.desc_ptr + 88 ≤ c.scratch ∨ c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.desc_ptr
  hdisj_MD  : c.M_ptr + 8 * (c.n * c.n * c.L_in) ≤ c.D_out ∨ c.D_out + 8 * (c.k * c.L_D) ≤ c.M_ptr
  hdisj_MM  : c.M_ptr + 8 * (c.n * c.n * c.L_in) ≤ c.MU_out ∨ c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.M_ptr
  hdisj_MSr : c.M_ptr + 8 * (c.n * c.n * c.L_in) ≤ c.scratch ∨ c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.M_ptr
  hD_pos    : ∀ r, r ≤ c.k → 0 < c.denVal s0 (c.a + r)
  hD_hi     : ∀ r, r ≤ c.k → c.denVal s0 (c.a + r) < 2 ^ (64 * c.L_in - 1)
  hfit_D    : ∀ i, i < c.k →
      bareissRoundU c.P_words (c.denVal s0 (c.a + i + 1)) (c.denVal s0 (c.a + i)) < 2 ^ (64 * c.L_D)
  hfit_MU   : ∀ i j, j < i → i < c.k →
      bareissRoundU c.P_words (c.nuVal s0 (c.a + i) (c.a + j)).natAbs
        (c.denVal s0 (c.a + j + 1)) < 2 ^ (64 * c.L_MU - 1)

theorem btc_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem btc_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem btcSlice_body {image : Image} {base : Nat}
    (h : SliceAt image base bareissToCholeskyCode) :
    SliceAt image base bareissToCholeskyBodyCode :=
  jalrWrap_body h.left

theorem btcSlice_p1 {image : Image} {base : Nat}
    (h : SliceAt image base bareissToCholeskyCode) :
    SliceAt image base btcBodyPart1 :=
  (btcSlice_body h).left

theorem btcSlice_p2 {image : Image} {base : Nat}
    (h : SliceAt image base bareissToCholeskyCode) :
    SliceAt image (base + 60) btcBodyPart2 := by
  have hr := (btcSlice_body h).right
  rwa [btcBodyPart1_length] at hr

theorem btcSlice_ret {image : Image} {base : Nat}
    (h : SliceAt image base bareissToCholeskyCode) :
    SliceAt image (base + 118) [.base (.JALR .x0 .x1 (0 : BitVec 12))] :=
  jalrWrap_ret h.left

theorem btcSlice_div {image : Image} {base : Nat}
    (h : SliceAt image base bareissToCholeskyCode) :
    SliceAt image (base + btcOffDiv) bareissDivRoundSCode := by
  have hr := h.right
  have heq : base + (jalrWrapCode bareissToCholeskyBodyCode).length = base + btcOffDiv := by
    simp only [jalrWrapCode, List.length_append, List.length_singleton,
      bareissToCholeskyBodyCode_length, btcOffDiv]
  rwa [heq] at hr

theorem btcSlice_zero {image : Image} {base : Nat}
    (h : SliceAt image base bareissToCholeskyCode) :
    SliceAt image (base + btcOffZero) biZeroCode := by
  have hz := divSlice_zero (btcSlice_div h)
  have heq : base + btcOffDiv + divOffZero = base + btcOffZero := by unfold btcOffZero; omega
  rwa [heq] at hz

theorem btcSlice_copy {image : Image} {base : Nat}
    (h : SliceAt image base bareissToCholeskyCode) :
    SliceAt image (base + btcOffCopy) biCopyCode := by
  have hc := divSlice_copy (btcSlice_div h)
  have heq : base + btcOffDiv + divOffCopy = base + btcOffCopy := by unfold btcOffCopy; omega
  rwa [heq] at hc

theorem btc_slot_disj {muBase k L r1 c1 r2 c2 : Nat}
    (hc1 : c1 < k) (hc2 : c2 < k) (hne : r1 ≠ r2 ∨ c1 ≠ c2) :
    (muBase + 8 * ((r1 * k + c1) * L)) + 8 * L ≤ muBase + 8 * ((r2 * k + c2) * L) ∨
    (muBase + 8 * ((r2 * k + c2) * L)) + 8 * L ≤ muBase + 8 * ((r1 * k + c1) * L) := by
  have hidx_ne : r1 * k + c1 ≠ r2 * k + c2 := by
    intro heq
    have hq := congrArg (· / k) heq
    have hr := congrArg (· % k) heq
    have hk : 0 < k := by omega
    rw [Nat.mul_comm r1 k, Nat.mul_comm r2 k, Nat.mul_add_div hk, Nat.mul_add_div hk,
        Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2, Nat.add_zero, Nat.add_zero] at hq
    rw [Nat.mul_comm r1 k, Nat.mul_comm r2 k, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hr
    rcases hne with h | h <;> exact h (by assumption)
  rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
  · left
    have : (r1 * k + c1) * L + L ≤ (r2 * k + c2) * L := by nlinarith
    omega
  · right
    have : (r2 * k + c2) * L + L ≤ (r1 * k + c1) * L := by nlinarith
    omega

-- =====================================================================
-- Section 3: Context & Loop Invariant for `bareissToCholeskyBodyCode`
-- =====================================================================

structure BTCCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : BareissConvertCfg) (s0 : State) : Prop where
  hsl   : SliceAt image base bareissToCholeskyCode
  hok   : c.Ok regions image s0
  hdesc : c.DescMatches s0
  hbase : 0x1000 + 4 * (base + 361) < 2 ^ 64

structure BTCInv (c : BareissConvertCfg) (s0 st : State) : Prop where
  hs0   : st.getReg .x8  = BitVec.ofNat 64 c.desc_ptr
  hs1   : st.getReg .x9  = BitVec.ofNat 64 c.scratch
  hs2   : st.getReg .x18 = BitVec.ofNat 64 c.n
  hs3   : st.getReg .x19 = BitVec.ofNat 64 c.a
  hs4   : st.getReg .x20 = BitVec.ofNat 64 c.k
  hs5   : st.getReg .x21 = BitVec.ofNat 64 c.L_in
  hs6   : st.getReg .x22 = BitVec.ofNat 64 c.P_words
  hs7   : st.getReg .x23 = BitVec.ofNat 64 c.L_D
  hs8   : st.getReg .x24 = BitVec.ofNat 64 c.L_MU
  hs9   : st.getReg .x25 = BitVec.ofNat 64 c.divWorkPtr
  hone  : getU st c.oneBufPtr c.L_in = 1
  hsave : rdW st (c.scratch + 0)  = s0.getReg .x1  ∧ rdW st (c.scratch + 8)  = s0.getReg .x8  ∧
          rdW st (c.scratch + 16) = s0.getReg .x9  ∧ rdW st (c.scratch + 24) = s0.getReg .x18 ∧
          rdW st (c.scratch + 32) = s0.getReg .x19 ∧ rdW st (c.scratch + 40) = s0.getReg .x20 ∧
          rdW st (c.scratch + 48) = s0.getReg .x21 ∧ rdW st (c.scratch + 56) = s0.getReg .x22 ∧
          rdW st (c.scratch + 64) = s0.getReg .x23 ∧ rdW st (c.scratch + 72) = s0.getReg .x24 ∧
          rdW st (c.scratch + 80) = s0.getReg .x25 ∧ rdW st (c.scratch + 88) = s0.getReg .x26 ∧
          rdW st (c.scratch + 96) = s0.getReg .x27
  hmem  : MemExcept s0 st c.ModRange

theorem BTCInv.desc_eq {regions image base c s0 st}
    (ctx : BTCCtx regions image base c s0) (hinv : BTCInv c s0 st) :
    c.DescMatches st := by
  have hr : ∀ i, i < 11 → rdW st (c.desc_ptr + 8 * i) = rdW s0 (c.desc_ptr + 8 * i) := fun i hi =>
    hinv.hmem.rdW_eq (by have := ctx.hok.hdesc.lt_pow64; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases ctx.hok.hdisj_dD with h | h <;> omega
      · rcases ctx.hok.hdisj_dM with h | h <;> omega
      · rcases ctx.hok.hdisj_dS with h | h <;> omega)
  exact ⟨(hr 0 (by decide)).trans ctx.hdesc.1, (hr 1 (by decide)).trans ctx.hdesc.2.1,
    (hr 2 (by decide)).trans ctx.hdesc.2.2.1, (hr 3 (by decide)).trans ctx.hdesc.2.2.2.1,
    (hr 4 (by decide)).trans ctx.hdesc.2.2.2.2.1, (hr 5 (by decide)).trans ctx.hdesc.2.2.2.2.2.1,
    (hr 6 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1, (hr 7 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.1,
    (hr 8 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.1, (hr 9 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.1,
    (hr 10 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2⟩

theorem BTCInv.m_entry_eq {regions image base c s0 st}
    (ctx : BTCCtx regions image base c s0) (hinv : BTCInv c s0 st)
    {r col : Nat} (hr : r < c.n) (hcol : col < c.n) :
    getU st (c.mEntryPtr r col) c.L_in = getU s0 (c.mEntryPtr r col) c.L_in ∧
    getS st (c.mEntryPtr r col) c.L_in = getS s0 (c.mEntryPtr r col) c.L_in := by
  have hidx : (r * c.n + col) * c.L_in + c.L_in ≤ c.n * c.n * c.L_in := by
    have h1 : (r * c.n + col + 1) * c.L_in ≤ c.n * c.n * c.L_in := Nat.mul_le_mul_right _ (by nlinarith)
    rwa [Nat.add_mul, Nat.one_mul] at h1
  have hw : ∀ l, l < c.L_in → rdW st (c.mEntryPtr r col + 8 * l) = rdW s0 (c.mEntryPtr r col + 8 * l) := fun l hl =>
    hinv.hmem.rdW_eq (by have := ctx.hok.hM.lt_pow64; dsimp only [BareissConvertCfg.mEntryPtr]; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · dsimp only [BareissConvertCfg.mEntryPtr] at h1 h2; rcases ctx.hok.hdisj_MD with h | h <;> omega
      · dsimp only [BareissConvertCfg.mEntryPtr] at h1 h2; rcases ctx.hok.hdisj_MM with h | h <;> omega
      · dsimp only [BareissConvertCfg.mEntryPtr] at h1 h2; rcases ctx.hok.hdisj_MSr with h | h <;> omega)
  exact ⟨getU_congr hw, getS_congr hw⟩

theorem BTCInv.preserve {c s0 st1 st2} (hinv : BTCInv c s0 st1)
    (hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x26 → r ≠ .x27 → st2.getReg r = st1.getReg r)
    (hsave_eq : ∀ q, q < 13 → rdW st2 (c.scratch + 8 * q) = rdW st1 (c.scratch + 8 * q))
    (hone_eq : ∀ l, l < c.L_in → rdW st2 (c.oneBufPtr + 8 * l) = rdW st1 (c.oneBufPtr + 8 * l))
    (hstep_mem : MemExcept st1 st2 c.ModRange) :
    BTCInv c s0 st2 :=
  { hs0  := (hcs .x8  (by decide) (by decide) (by decide) (by decide)).trans hinv.hs0
    hs1  := (hcs .x9  (by decide) (by decide) (by decide) (by decide)).trans hinv.hs1
    hs2  := (hcs .x18 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs2
    hs3  := (hcs .x19 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs3
    hs4  := (hcs .x20 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs4
    hs5  := (hcs .x21 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs5
    hs6  := (hcs .x22 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs6
    hs7  := (hcs .x23 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs7
    hs8  := (hcs .x24 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs8
    hs9  := (hcs .x25 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs9
    hone := (getU_congr hone_eq).trans hinv.hone
    hsave := ⟨(hsave_eq 0 (by decide)).trans hinv.hsave.1,
      (hsave_eq 1 (by decide)).trans hinv.hsave.2.1,
      (hsave_eq 2 (by decide)).trans hinv.hsave.2.2.1,
      (hsave_eq 3 (by decide)).trans hinv.hsave.2.2.2.1,
      (hsave_eq 4 (by decide)).trans hinv.hsave.2.2.2.2.1,
      (hsave_eq 5 (by decide)).trans hinv.hsave.2.2.2.2.2.1,
      (hsave_eq 6 (by decide)).trans hinv.hsave.2.2.2.2.2.2.1,
      (hsave_eq 7 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.1,
      (hsave_eq 8 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.1,
      (hsave_eq 9 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.2.1,
      (hsave_eq 10 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.2.2.1,
      (hsave_eq 11 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsave_eq 12 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.2.2.2.2⟩
    hmem := hinv.hmem.trans hstep_mem }

theorem BTCCtx.buf_oneBuf {regions image base c s0} (ctx : BTCCtx regions image base c s0) :
    BufOk regions image c.oneBufPtr c.L_in true :=
  ctx.hok.hscratch.sub (off := 13) (n := c.L_in)
    (by unfold bareissConvertScratchWords divWorkWords; omega)

theorem BTCCtx.buf_divWork {regions image base c s0} (ctx : BTCCtx regions image base c s0) :
    BufOk regions image c.divWorkPtr (divWorkWords c.L_in c.P_words) true := by
  have h := ctx.hok.hscratch.sub (off := 13 + c.L_in) (n := divWorkWords c.L_in c.P_words)
    (by unfold bareissConvertScratchWords; omega)
  have heq : c.scratch + 8 * (13 + c.L_in) = c.divWorkPtr := by
    unfold BareissConvertCfg.divWorkPtr; omega
  rwa [heq] at h

theorem BTCCtx.buf_mEntry {regions image base c s0} (ctx : BTCCtx regions image base c s0)
    {r col : Nat} (hr : r < c.n) (hcol : col < c.n) :
    BufOk regions image (c.mEntryPtr r col) c.L_in false := by
  have hidx : r * c.n + col + 1 ≤ c.n * c.n := by nlinarith
  exact ctx.hok.hM.sub (off := (r * c.n + col) * c.L_in) (n := c.L_in) (by nlinarith)

theorem BTCCtx.buf_dOut {regions image base c s0} (ctx : BTCCtx regions image base c s0)
    {i : Nat} (hi : i < c.k) :
    BufOk regions image (c.dOutPtr i) c.L_D true :=
  ctx.hok.hDout.sub (off := i * c.L_D) (n := c.L_D) (by nlinarith)

theorem BTCCtx.buf_muOut {regions image base c s0} (ctx : BTCCtx regions image base c s0)
    {r col : Nat} (hr : r < c.k) (hcol : col < c.k) :
    BufOk regions image (c.muOutPtr r col) c.L_MU true := by
  have hidx : r * c.k + col + 1 ≤ c.k * c.k := by nlinarith
  exact ctx.hok.hMUout.sub (off := (r * c.k + col) * c.L_MU) (n := c.L_MU) (by nlinarith)

-- =====================================================================
-- Section 4: Chunked Proofs (Prologue, D Loop, MU Loop, Epilogue)
-- =====================================================================

/-- Part 1a (`0..15`, 16 steps): load `scratch_ptr`, save `ra, s0..s11`, set `s0 = desc, s1 = scratch`. -/
theorem btc_prologue_save {regions image base c s0}
    (ctx : BTCCtx regions image base c s0)
    (hpc : s0.pc = pcAt base) (h10 : s0.getReg .x10 = BitVec.ofNat 64 c.desc_ptr) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 16 16 ∧
      s1.pc = pcAt (base + 16) ∧ MemOnlyIn s0 s1 c.scratch (c.scratch + 104) ∧
      s1.getReg .x8 = BitVec.ofNat 64 c.desc_ptr ∧ s1.getReg .x9 = BitVec.ofNat 64 c.scratch ∧
      (rdW s1 (c.scratch + 0)  = s0.getReg .x1  ∧ rdW s1 (c.scratch + 8)  = s0.getReg .x8  ∧
       rdW s1 (c.scratch + 16) = s0.getReg .x9  ∧ rdW s1 (c.scratch + 24) = s0.getReg .x18 ∧
       rdW s1 (c.scratch + 32) = s0.getReg .x19 ∧ rdW s1 (c.scratch + 40) = s0.getReg .x20 ∧
       rdW s1 (c.scratch + 48) = s0.getReg .x21 ∧ rdW s1 (c.scratch + 56) = s0.getReg .x22 ∧
       rdW s1 (c.scratch + 64) = s0.getReg .x23 ∧ rdW s1 (c.scratch + 72) = s0.getReg .x24 ∧
       rdW s1 (c.scratch + 80) = s0.getReg .x25 ∧ rdW s1 (c.scratch + 88) = s0.getReg .x26 ∧
       rdW s1 (c.scratch + 96) = s0.getReg .x27) := by
  have hsl := btcSlice_p1 ctx.hsl
  have hsd_addr : ∀ (q : Nat) (hq : q < 13),
      BitVec.ofNat 64 c.scratch + signExtend12 (BitVec.ofNat 12 (8 * q)) =
        BitVec.ofNat 64 (c.scratch + 8 * q) := fun q hq => bv64_add_sext12_nat (by omega)
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨u0, r0, hp0, hm0, hx5_0, hr0⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hok.hdesc (i := 10) (by decide)
    (by rw [h10]; exact bv64_add_sext12_nat (off := 80) (by decide)) (by decide)
  have hx5_v : u0.getReg .x5 = BitVec.ofNat 64 c.scratch := hx5_0.trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2
  have hs_n : 13 ≤ bareissConvertScratchWords c.L_in c.P_words := by unfold bareissConvertScratchWords; omega
  obtain ⟨u1, r1, hp1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp0) hp0 ctx.hok.hscratch (i := 0) (by omega) (by rw [hx5_v]; exact hsd_addr 0 (by decide))
  obtain ⟨u2, r2, hp2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp1) hp1 ctx.hok.hscratch (i := 1) (by omega) (by rw [hr1 .x5, hx5_v]; exact hsd_addr 1 (by decide))
  obtain ⟨u3, r3, hp3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp2) hp2 ctx.hok.hscratch (i := 2) (by omega) (by rw [hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 2 (by decide))
  obtain ⟨u4, r4, hp4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp3) hp3 ctx.hok.hscratch (i := 3) (by omega) (by rw [hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 3 (by decide))
  obtain ⟨u5, r5, hp5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp4) hp4 ctx.hok.hscratch (i := 4) (by omega) (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 4 (by decide))
  obtain ⟨u6, r6, hp6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp5) hp5 ctx.hok.hscratch (i := 5) (by omega) (by rw [hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 5 (by decide))
  obtain ⟨u7, r7, hp7, hw7, hf7, hr7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp6) hp6 ctx.hok.hscratch (i := 6) (by omega) (by rw [hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 6 (by decide))
  obtain ⟨u8, r8, hp8, hw8, hf8, hr8⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp7) hp7 ctx.hok.hscratch (i := 7) (by omega) (by rw [hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 7 (by decide))
  obtain ⟨u9, r9, hp9, hw9, hf9, hr9⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp8) hp8 ctx.hok.hscratch (i := 8) (by omega) (by rw [hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 8 (by decide))
  obtain ⟨u10, r10, hp10, hw10, hf10, hr10⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp9) hp9 ctx.hok.hscratch (i := 9) (by omega) (by rw [hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 9 (by decide))
  obtain ⟨u11, r11, hp11, hw11, hf11, hr11⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp10) hp10 ctx.hok.hscratch (i := 10) (by omega) (by rw [hr10 .x5, hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 10 (by decide))
  obtain ⟨u12, r12, hp12, hw12, hf12, hr12⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp11) hp11 ctx.hok.hscratch (i := 11) (by omega) (by rw [hr11 .x5, hr10 .x5, hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 11 (by decide))
  obtain ⟨u13, r13, hp13, hw13, hf13, hr13⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp12) hp12 ctx.hok.hscratch (i := 12) (by omega) (by rw [hr12 .x5, hr11 .x5, hr10 .x5, hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 12 (by decide))
  have hr_u13 : ∀ r, u13.getReg r = u0.getReg r := fun r =>
    (hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))))))))))
  obtain ⟨v1, rv1, hpv1, hmv1, hx8_1, hrv1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp13) hp13 (by decide)
  obtain ⟨v2, rv2, hpv2, hmv2, hx9_2, hrv2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hpv1) hpv1 (by decide)
  have hm_v2 : v2.mem = u13.mem := hmv2.trans hmv1
  have hmem : MemOnlyIn s0 v2 c.scratch (c.scratch + 104) := fun a ha hd => by
    rw [show rdW v2 a = rdW u13 a by unfold rdW MachineState.getMem; rw [hm_v2]]
    rw [hf13 a ha (by omega), hf12 a ha (by omega), hf11 a ha (by omega), hf10 a ha (by omega),
        hf9 a ha (by omega), hf8 a ha (by omega), hf7 a ha (by omega), hf6 a ha (by omega),
        hf5 a ha (by omega), hf4 a ha (by omega), hf3 a ha (by omega), hf2 a ha (by omega),
        hf1 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hm0]
  have hsv : ∀ a, rdW v2 a = rdW u13 a := fun a => by unfold rdW MachineState.getMem; rw [hm_v2]
  have r_all : GuardedRuns regions image s0 v2 16 16 :=
    (((((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo rv1).thenDo rv2)
  have hlt_sc : c.scratch + 104 ≤ 2 ^ 64 := by have := ctx.hok.hscratch.lt_pow64; dsimp only [bareissConvertScratchWords, divWorkWords] at *; omega
  refine ⟨v2, r_all, hpv2, hmem,
    (hrv2 .x8 (by decide)).trans (hx8_1.trans ((hr_u13 .x10).trans ((hr0 .x10 (by decide)).trans h10))),
    hx9_2.trans ((hrv1 .x5 (by decide)).trans ((hr_u13 .x5).trans hx5_v)), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show c.scratch + 0 = c.scratch + 8 * 0 by omega, hw1, hr0 .x1 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show c.scratch + 8 = c.scratch + 8 * 1 by omega, hw2, hr1 .x8, hr0 .x8 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show c.scratch + 16 = c.scratch + 8 * 2 by omega, hw3, hr2 .x9, hr1 .x9, hr0 .x9 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show c.scratch + 24 = c.scratch + 8 * 3 by omega, hw4, hr3 .x18, hr2 .x18, hr1 .x18, hr0 .x18 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show c.scratch + 32 = c.scratch + 8 * 4 by omega, hw5, hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19, hr0 .x19 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show c.scratch + 40 = c.scratch + 8 * 5 by omega, hw6, hr5 .x20, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20, hr0 .x20 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show c.scratch + 48 = c.scratch + 8 * 6 by omega, hw7, hr6 .x21, hr5 .x21, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hr0 .x21 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), show c.scratch + 56 = c.scratch + 8 * 7 by omega, hw8, hr7 .x22, hr6 .x22, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hr0 .x22 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), show c.scratch + 64 = c.scratch + 8 * 8 by omega, hw9, hr8 .x23, hr7 .x23, hr6 .x23, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23, hr0 .x23 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), show c.scratch + 72 = c.scratch + 8 * 9 by omega, hw10, hr9 .x24, hr8 .x24, hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24, hr3 .x24, hr2 .x24, hr1 .x24, hr0 .x24 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), show c.scratch + 80 = c.scratch + 8 * 10 by omega, hw11, hr10 .x25, hr9 .x25, hr8 .x25, hr7 .x25, hr6 .x25, hr5 .x25, hr4 .x25, hr3 .x25, hr2 .x25, hr1 .x25, hr0 .x25 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), show c.scratch + 88 = c.scratch + 8 * 11 by omega, hw12, hr11 .x26, hr10 .x26, hr9 .x26, hr8 .x26, hr7 .x26, hr6 .x26, hr5 .x26, hr4 .x26, hr3 .x26, hr2 .x26, hr1 .x26, hr0 .x26 (by decide)]
  · rw [hsv, show c.scratch + 96 = c.scratch + 8 * 12 by omega, hw13, hr12 .x27, hr11 .x27, hr10 .x27, hr9 .x27, hr8 .x27, hr7 .x27, hr6 .x27, hr5 .x27, hr4 .x27, hr3 .x27, hr2 .x27, hr1 .x27, hr0 .x27 (by decide)]

/-- Part 1b (`16..31`): load descriptor scalars, initialize `oneBuf := 1` (`L_in` limbs), set `s9 = divWorkPtr`. -/
theorem btc_prologue_init {regions image base c s0 s1}
    (ctx : BTCCtx regions image base c s0)
    (hpc : s1.pc = pcAt (base + 16)) (hm1 : MemOnlyIn s0 s1 c.scratch (c.scratch + 104))
    (hs0 : s1.getReg .x8 = BitVec.ofNat 64 c.desc_ptr) (hs1 : s1.getReg .x9 = BitVec.ofNat 64 c.scratch)
    (hsave : rdW s1 (c.scratch + 0)  = s0.getReg .x1  ∧ rdW s1 (c.scratch + 8)  = s0.getReg .x8  ∧
             rdW s1 (c.scratch + 16) = s0.getReg .x9  ∧ rdW s1 (c.scratch + 24) = s0.getReg .x18 ∧
             rdW s1 (c.scratch + 32) = s0.getReg .x19 ∧ rdW s1 (c.scratch + 40) = s0.getReg .x20 ∧
             rdW s1 (c.scratch + 48) = s0.getReg .x21 ∧ rdW s1 (c.scratch + 56) = s0.getReg .x22 ∧
             rdW s1 (c.scratch + 64) = s0.getReg .x23 ∧ rdW s1 (c.scratch + 72) = s0.getReg .x24 ∧
             rdW s1 (c.scratch + 80) = s0.getReg .x25 ∧ rdW s1 (c.scratch + 88) = s0.getReg .x26 ∧
             rdW s1 (c.scratch + 96) = s0.getReg .x27) :
    ∃ s2 : State, GuardedRunsLe regions image s1 s2 (19 + 6 * c.L_in) (19 + 6 * c.L_in) ∧
      s2.pc = pcAt (base + 31) ∧ BTCInv c s0 s2 := by
  have hsl := btcSlice_p1 ctx.hsl
  have hld_addr : ∀ (q : Nat) (hq : q < 7),
      BitVec.ofNat 64 c.desc_ptr + signExtend12 (BitVec.ofNat 12 (8 * q)) =
        BitVec.ofNat 64 (c.desc_ptr + 8 * q) := fun q hq => bv64_add_sext12_nat (by omega)
  have hdesc1 : ∀ q, q < 7 → rdW s1 (c.desc_ptr + 8 * q) = rdW s0 (c.desc_ptr + 8 * q) := fun q hq =>
    hm1.rdW_eq (by have := ctx.hok.hdesc.lt_pow64; omega)
      (by rcases ctx.hok.hdisj_dS with h | h <;> (try dsimp only [bareissConvertScratchWords, divWorkWords] at h) <;> omega)
  obtain ⟨u1, r1, hp1, hm_1, hx18, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpc) hpc ctx.hok.hdesc (i := 0) (by decide) (by rw [hs0]; exact hld_addr 0 (by decide)) (by decide)
  obtain ⟨u2, r2, hp2, hm_2, hx19, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hp1) hp1 ctx.hok.hdesc (i := 1) (by decide) (by rw [hr1 .x8 (by decide), hs0]; exact hld_addr 1 (by decide)) (by decide)
  obtain ⟨u3, r3, hp3, hm_3, hx20, hr3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp2) hp2 ctx.hok.hdesc (i := 2) (by decide) (by rw [hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 2 (by decide)) (by decide)
  obtain ⟨u4, r4, hp4, hm_4, hx21, hr4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hp3) hp3 ctx.hok.hdesc (i := 3) (by decide) (by rw [hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 3 (by decide)) (by decide)
  obtain ⟨u5, r5, hp5, hm_5, hx22, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp4) hp4 ctx.hok.hdesc (i := 4) (by decide) (by rw [hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 4 (by decide)) (by decide)
  obtain ⟨u6, r6, hp6, hm_6, hx23, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hp5) hp5 ctx.hok.hdesc (i := 5) (by decide) (by rw [hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 5 (by decide)) (by decide)
  obtain ⟨u7, r7, hp7, hm_7, hx24, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hp6) hp6 ctx.hok.hdesc (i := 6) (by decide) (by rw [hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 6 (by decide)) (by decide)
  have hu7_9 : u7.getReg .x9 = BitVec.ofNat 64 c.scratch :=
    (hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))))))
  have hv_x21 : u4.getReg .x21 = BitVec.ofNat 64 c.L_in := by
    rw [hx21, show rdW u3 (c.desc_ptr + 8 * 3) = rdW s1 (c.desc_ptr + 8 * 3) by unfold rdW MachineState.getMem; rw [hm_3, hm_2, hm_1], hdesc1 3 (by decide)]; exact ctx.hdesc.2.2.2.1
  obtain ⟨u8, r8, hp8, hm_8, hx10, hr8⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hp7) hp7 (by decide) hu7_9 (by decide)
  obtain ⟨u9, r9, hp9, hm_9, hx11, hr9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hp8) hp8 (by decide)
  obtain ⟨u10, r10, hp10, hm_10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp9) hp9 (btc_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_u10 : u10.mem = s1.mem := hm_10.trans (hm_9.trans (hm_8.trans (hm_7.trans (hm_6.trans (hm_5.trans (hm_4.trans (hm_3.trans (hm_2.trans hm_1))))))))
  have hret26 : 0x1000 + 4 * (base + 26) < 2 ^ 64 := by have := ctx.hbase; omega
  obtain ⟨z1, rz1, hpz1, hntz1, hmz1, hvalz1⟩ := biZero_spec (ret := base + 26) (btcSlice_zero ctx.hsl) ctx.buf_oneBuf
    (by have := ctx.hok.hL_bnd; omega) hret26 hp10 (by rw [hx1_10])
    ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10))
    ((hr10 .x11 (by decide)).trans (hx11.trans ((hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans hv_x21))))))
  have hz1_u7 : ∀ r, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      z1.getReg r = u7.getReg r := fun r h1 h5 h6 h7 h10 h11 h28 h29 h30 h31 =>
    (hntz1 r ⟨h5, h6, h7, h28, h29, h30, h31⟩).trans ((hr10 r h1).trans ((hr9 r h11).trans (hr8 r h10)))
  have hz1_9 : z1.getReg .x9 = BitVec.ofNat 64 c.scratch := (hz1_u7 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu7_9
  obtain ⟨v1, rv1, hpv1, hmv1, hx5_1, hrv1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hpz1) hpz1 (by decide)
  rw [sext12_one] at hx5_1
  obtain ⟨v2, rv2, hpv2, hwv2, hfv2, hrv2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hpv1) hpv1 ctx.hok.hscratch (i := 13)
    (by unfold bareissConvertScratchWords divWorkWords; have := ctx.hok.hLin_pos; omega)
    (by rw [hrv1 .x9 (by decide), hz1_9]; exact bv64_add_sext12_nat (off := 104) (by decide))
  obtain ⟨v3, rv3, hpv3, hmv3, hx5_3, hrv3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hpv2) hpv2 (by decide) ((hrv2 .x9).trans ((hrv1 .x9 (by decide)).trans hz1_9)) (by decide)
  obtain ⟨v4, rv4, hpv4, hmv4, hx6_4, hrv4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 29) (by decide) hpv3) hpv3 (by decide)
  obtain ⟨v5, rv5, hpv5, hmv5, hx25_5, hrv5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 30) (by decide) hpv4) hpv4 (by decide)
  have hm_v5 : v5.mem = v2.mem := hmv5.trans (hmv4.trans hmv3)
  have hv5_z1 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x25 → v5.getReg r = z1.getReg r := fun r h5 h6 h25 =>
    (hrv5 r h25).trans ((hrv4 r h6).trans ((hrv3 r h5).trans ((hrv2 r).trans (hrv1 r h5))))
  have hone_v5 : getU v5 c.oneBufPtr c.L_in = 1 := by
    have hsp := getU_split_at v5 c.oneBufPtr c.L_in 1 ctx.hok.hLin_pos
    have h0_rd : rdW v5 c.oneBufPtr = 1#64 := by
      rw [show rdW v5 c.oneBufPtr = rdW v2 c.oneBufPtr by unfold rdW MachineState.getMem; rw [hm_v5],
          show c.oneBufPtr = c.scratch + 8 * 13 by unfold BareissConvertCfg.oneBufPtr; omega, hwv2, hx5_1]
    have h1_eq : getU v5 c.oneBufPtr 1 = 1 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, h0_rd]
      decide
    have hhi_eq : getU v5 (c.oneBufPtr + 8 * 1) (c.L_in - 1) = 0 := by
      have hcon : getU v5 (c.oneBufPtr + 8 * 1) (c.L_in - 1) = getU z1 (c.oneBufPtr + 8 * 1) (c.L_in - 1) :=
        getU_congr fun q hq => by
          rw [show rdW v5 (c.oneBufPtr + 8 * 1 + 8 * q) = rdW v2 (c.oneBufPtr + 8 * 1 + 8 * q) by unfold rdW MachineState.getMem; rw [hm_v5],
              hfv2 _ (by have := ctx.buf_oneBuf.lt_pow64; dsimp only [BareissConvertCfg.oneBufPtr] at *; omega) (by unfold BareissConvertCfg.oneBufPtr; omega)]
          unfold rdW MachineState.getMem; rw [hmv1]
      rw [hcon]; apply (getU_eq_zero_iff z1 _ _).mpr; intro q hq
      have hq' := (getU_eq_zero_iff z1 c.oneBufPtr c.L_in).mp hvalz1 (1 + q) (by omega)
      rwa [show c.oneBufPtr + 8 * (1 + q) = c.oneBufPtr + 8 * 1 + 8 * q by omega] at hq'
    rw [hsp, h1_eq, hhi_eq, Nat.zero_mul, Nat.add_zero]
  have hmem_s1v5 : MemOnlyIn s1 v5 c.oneBufPtr (c.oneBufPtr + 8 * c.L_in) := by
    have h1 : MemOnlyIn s1 z1 c.oneBufPtr (c.oneBufPtr + 8 * c.L_in) := (MemOnlyIn.of_mem_eq hm_u10 _ _).trans hmz1
    have h2 : MemOnlyIn z1 v5 c.oneBufPtr (c.oneBufPtr + 8 * c.L_in) := fun a ha hd => by
      rw [show rdW v5 a = rdW v2 a by unfold rdW MachineState.getMem; rw [hm_v5],
          hfv2 a ha (by unfold BareissConvertCfg.oneBufPtr at *; have := ctx.hok.hLin_pos; omega)]
      unfold rdW MachineState.getMem; rw [hmv1]
    exact h1.trans h2
  have hmem_ex : MemExcept s0 v5 c.ModRange :=
    (MemExcept.of_memOnlyIn hm1 fun _ h1 h2 => Or.inr (Or.inr ⟨h1, by unfold bareissConvertScratchWords divWorkWords; omega⟩)).trans
      (MemExcept.of_memOnlyIn hmem_s1v5 fun _ h1 h2 => Or.inr (Or.inr
        ⟨by unfold BareissConvertCfg.oneBufPtr at h1; omega, by unfold BareissConvertCfg.oneBufPtr bareissConvertScratchWords divWorkWords at *; omega⟩))
  have hsave_v5 : ∀ q, q < 13 → rdW v5 (c.scratch + 8 * q) = rdW s1 (c.scratch + 8 * q) := fun q hq =>
    hmem_s1v5.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [bareissConvertScratchWords, divWorkWords] at *; omega) (by unfold BareissConvertCfg.oneBufPtr; omega)
  have r_pre := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
  have r_post := (((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5
  refine ⟨v5, (((GuardedRunsLe.of_exact r_pre).thenDo rz1).thenDo (GuardedRunsLe.of_exact r_post)).mono (by omega) (by omega),
    hpv5,
    { hs0  := (hv5_z1 .x8 (by decide) (by decide) (by decide)).trans ((hz1_u7 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0))))))))
      hs1  := (hv5_z1 .x9 (by decide) (by decide) (by decide)).trans hz1_9
      hs2  := (hv5_z1 .x18 (by decide) (by decide) (by decide)).trans ((hz1_u7 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans (hx18.trans ((hdesc1 0 (by decide)).trans ctx.hdesc.1)))))))))
      hs3  := (hv5_z1 .x19 (by decide) (by decide) (by decide)).trans ((hz1_u7 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans (hx19.trans ((show rdW u1 (c.desc_ptr + 8 * 1) = rdW s1 (c.desc_ptr + 8 * 1) by unfold rdW MachineState.getMem; rw [hm_1]).trans ((hdesc1 1 (by decide)).trans ctx.hdesc.2.1)))))))))
      hs4  := (hv5_z1 .x20 (by decide) (by decide) (by decide)).trans ((hz1_u7 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans (hx20.trans ((show rdW u2 (c.desc_ptr + 8 * 2) = rdW s1 (c.desc_ptr + 8 * 2) by unfold rdW MachineState.getMem; rw [hm_2, hm_1]).trans ((hdesc1 2 (by decide)).trans ctx.hdesc.2.2.1))))))))
      hs5  := (hv5_z1 .x21 (by decide) (by decide) (by decide)).trans ((hz1_u7 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans hv_x21))))
      hs6  := (hv5_z1 .x22 (by decide) (by decide) (by decide)).trans ((hz1_u7 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans (hx22.trans ((show rdW u4 (c.desc_ptr + 8 * 4) = rdW s1 (c.desc_ptr + 8 * 4) by unfold rdW MachineState.getMem; rw [hm_4, hm_3, hm_2, hm_1]).trans ((hdesc1 4 (by decide)).trans ctx.hdesc.2.2.2.2.1))))))
      hs7  := (hv5_z1 .x23 (by decide) (by decide) (by decide)).trans ((hz1_u7 .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr7 .x23 (by decide)).trans (hx23.trans ((show rdW u5 (c.desc_ptr + 8 * 5) = rdW s1 (c.desc_ptr + 8 * 5) by unfold rdW MachineState.getMem; rw [hm_5, hm_4, hm_3, hm_2, hm_1]).trans ((hdesc1 5 (by decide)).trans ctx.hdesc.2.2.2.2.2.1)))))
      hs8  := (hv5_z1 .x24 (by decide) (by decide) (by decide)).trans ((hz1_u7 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hx24.trans ((show rdW u6 (c.desc_ptr + 8 * 6) = rdW s1 (c.desc_ptr + 8 * 6) by unfold rdW MachineState.getMem; rw [hm_6, hm_5, hm_4, hm_3, hm_2, hm_1]).trans ((hdesc1 6 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1))))
      hs9  := by
        rw [hx25_5, hrv4 .x5 (by decide), hx5_3, hx6_4, hrv3 .x21 (by decide), hrv2 .x21, hrv1 .x21 (by decide),
            hz1_u7 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hr7 .x21 (by decide), hr6 .x21 (by decide), hr5 .x21 (by decide), hv_x21,
            slli3_eq_mul8' (by have := ctx.hok.hL_bnd; omega), bv64_add]; rfl
      hone := hone_v5
      hsave := ⟨(hsave_v5 0 (by decide)).trans hsave.1, (hsave_v5 1 (by decide)).trans hsave.2.1,
        (hsave_v5 2 (by decide)).trans hsave.2.2.1, (hsave_v5 3 (by decide)).trans hsave.2.2.2.1,
        (hsave_v5 4 (by decide)).trans hsave.2.2.2.2.1, (hsave_v5 5 (by decide)).trans hsave.2.2.2.2.2.1,
        (hsave_v5 6 (by decide)).trans hsave.2.2.2.2.2.2.1, (hsave_v5 7 (by decide)).trans hsave.2.2.2.2.2.2.2.1,
        (hsave_v5 8 (by decide)).trans hsave.2.2.2.2.2.2.2.2.1, (hsave_v5 9 (by decide)).trans hsave.2.2.2.2.2.2.2.2.2.1,
        (hsave_v5 10 (by decide)).trans hsave.2.2.2.2.2.2.2.2.2.2.1, (hsave_v5 11 (by decide)).trans hsave.2.2.2.2.2.2.2.2.2.2.2.1,
        (hsave_v5 12 (by decide)).trans hsave.2.2.2.2.2.2.2.2.2.2.2.2⟩
      hmem := hmem_ex }⟩

/-- Part 2a (`32..53`): compute `x10 = D_out[i]`, `x11 = M[a+i][a+i]`, and `x12 = den_ptr`
(`oneBuf` if `a + i = 0`, else `M[a+i-1][a+i-1]`). -/
private theorem btc_d_setup {regions image base c s0 st i}
    (ctx : BTCCtx regions image base c s0) (hi : i < c.k)
    (hpc : st.pc = pcAt (base + 32)) (hx26 : st.getReg .x26 = BitVec.ofNat 64 i)
    (hinv : BTCInv c s0 st) :
    let denPtr := if c.a + i = 0 then c.oneBufPtr else c.mEntryPtr (c.a + i - 1) (c.a + i - 1)
    ∃ st' : State, GuardedRunsLe regions image st st' 26 26 ∧
      st'.pc = pcAt (base + 53) ∧ st'.mem = st.mem ∧
      (∀ r, IsCalleeSaved r → st'.getReg r = st.getReg r) ∧
      st'.getReg .x10 = BitVec.ofNat 64 (c.dOutPtr i) ∧
      st'.getReg .x11 = BitVec.ofNat 64 (c.mEntryPtr (c.a + i) (c.a + i)) ∧
      st'.getReg .x12 = BitVec.ofNat 64 denPtr := by
  dsimp only
  have hsl := btcSlice_p1 ctx.hsl
  have hd_eq := hinv.desc_eq ctx
  have hk_lt : c.k < 2 ^ 64 := by have := ctx.hok.hak; have := ctx.hok.hn_bnd; omega
  have hlt_i : (st.getReg .x26).toNat < (st.getReg .x20).toNat := by
    rw [hx26, hinv.hs4, bv64_toNat_eq (by omega), bv64_toNat_eq hk_lt]; exact hi
  obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 32) (by decide) hpc) hpc hlt_i
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 33) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 34) (by decide) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx6_4, hra4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 35) (by decide) hpa3) hpa3 ctx.hok.hdesc (i := 8) (by decide) (by rw [hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hinv.hs0]; exact bv64_add_sext12_nat (off := 64) (by decide)) (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx10_5, hra5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 36) (by decide) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx5_6, hra6⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 37) (by decide) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx6_7, hra7⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 38) (by decide) hpa6) hpa6 (by decide)
  obtain ⟨a8, ra8, hpa8, hma8, hx6_8, hra8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 39) (by decide) hpa7) hpa7 (by decide)
  obtain ⟨a9, ra9, hpa9, hma9, hx6_9, hra9⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 40) (by decide) hpa8) hpa8 (by decide)
  obtain ⟨a10, ra10, hpa10, hma10, hx6_10, hra10⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 41) (by decide) hpa9) hpa9 (by decide)
  obtain ⟨a11, ra11, hpa11, hma11, hx7_11, hra11⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 42) (by decide) hpa10) hpa10 ctx.hok.hdesc (i := 7) (by decide) (by rw [hra10 .x8 (by decide), hra9 .x8 (by decide), hra8 .x8 (by decide), hra7 .x8 (by decide), hra6 .x8 (by decide), hra5 .x8 (by decide), hra4 .x8 (by decide), hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hinv.hs0]; exact bv64_add_sext12_nat (off := 56) (by decide)) (by decide)
  obtain ⟨a12, ra12, hpa12, hma12, hx11_12, hra12⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 43) (by decide) hpa11) hpa11 (by decide)
  obtain ⟨a13, ra13, hpa13, hma13, hx12_13, hra13⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 44) (by decide) hpa12) hpa12 (by decide) (by rw [hra12 .x9 (by decide), hra11 .x9 (by decide), hra10 .x9 (by decide), hra9 .x9 (by decide), hra8 .x9 (by decide), hra7 .x9 (by decide), hra6 .x9 (by decide), hra5 .x9 (by decide), hra4 .x9 (by decide), hra3 .x9 (by decide), hra2 .x9 (by decide), hra1 .x9, hinv.hs1]) (by decide)
  have hm_a13 : a13.mem = st.mem := hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))))
  have ha13_cs : ∀ r, IsCalleeSaved r → a13.getReg r = st.getReg r := fun r hr => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hra13 r hn.2.2.2.2.2).trans ((hra12 r hn.2.2.2.2.1).trans ((hra11 r hn.2.2.1).trans ((hra10 r hn.2.1).trans
      ((hra9 r hn.2.1).trans ((hra8 r hn.2.1).trans ((hra7 r hn.2.1).trans ((hra6 r hn.1).trans
        ((hra5 r hn.2.2.2.1).trans ((hra4 r hn.2.1).trans ((hra3 r hn.1).trans ((hra2 r hn.1).trans (hra1 r))))))))))))
  have hm_idx_lt : ∀ r, r < c.n → (r * c.n + r) * c.L_in < 2 ^ 61 := fun r hr => by
    have h1 : r * c.n + r < c.n * c.n := by nlinarith
    have h2 : c.n < 2 ^ 20 := ctx.hok.hn_bnd
    have h3 : c.L_in < 2 ^ 20 := by have := ctx.hok.hL_bnd; omega
    have hnn : c.n * c.n < 2 ^ 40 := by nlinarith
    nlinarith
  have ha13_5 : a13.getReg .x5 = BitVec.ofNat 64 (c.a + i) := by
    rw [hra13 .x5 (by decide), hra12 .x5 (by decide), hra11 .x5 (by decide), hra10 .x5 (by decide),
        hra9 .x5 (by decide), hra8 .x5 (by decide), hra7 .x5 (by decide), hx5_6,
        hra5 .x19 (by decide), hra4 .x19 (by decide), hra3 .x19 (by decide), hra2 .x19 (by decide), hra1 .x19, hinv.hs3,
        hra5 .x26 (by decide), hra4 .x26 (by decide), hra3 .x26 (by decide), hra2 .x26 (by decide), hra1 .x26, hx26, bv64_add]
  have ha13_10 : a13.getReg .x10 = BitVec.ofNat 64 (c.dOutPtr i) := by
    have hmul_lt : i * c.L_D < 2 ^ 61 := by
      have := ctx.hok.hak; have := ctx.hok.hn_bnd; have := ctx.hok.hL_bnd; nlinarith
    rw [hra13 .x10 (by decide), hra12 .x10 (by decide), hra11 .x10 (by decide), hra10 .x10 (by decide),
        hra9 .x10 (by decide), hra8 .x10 (by decide), hra7 .x10 (by decide), hra6 .x10 (by decide),
        hx10_5, hx6_4, show rdW a3 (c.desc_ptr + 8 * 8) = rdW st (c.desc_ptr + 8 * 8) by unfold rdW MachineState.getMem; rw [hma3, hma2, hma1],
        hd_eq.2.2.2.2.2.2.2.2.1, hra4 .x5 (by decide), hx5_3, hx5_2, hra1 .x26, hx26, hra1 .x23, hinv.hs7,
        bv64_mul_nat, slli3_eq_mul8' hmul_lt, bv64_add]; rfl
  have ha13_11 : a13.getReg .x11 = BitVec.ofNat 64 (c.mEntryPtr (c.a + i) (c.a + i)) := by
    have hidx_n : c.a + i < c.n := by have := ctx.hok.hak; omega
    have hx5_6_eq : a6.getReg .x5 = BitVec.ofNat 64 (c.a + i) := by
      rw [hx5_6, hra5 .x19 (by decide), hra4 .x19 (by decide), hra3 .x19 (by decide), hra2 .x19 (by decide), hra1 .x19, hinv.hs3,
          hra5 .x26 (by decide), hra4 .x26 (by decide), hra3 .x26 (by decide), hra2 .x26 (by decide), hra1 .x26, hx26, bv64_add]
    rw [hra13 .x11 (by decide), hx11_12, hx7_11,
        show rdW a10 (c.desc_ptr + 8 * 7) = rdW st (c.desc_ptr + 8 * 7) by unfold rdW MachineState.getMem; rw [hma10, hma9, hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1],
        hd_eq.2.2.2.2.2.2.2.1, hra11 .x6 (by decide), hx6_10, hx6_9, hx6_8, hx6_7, hx5_6_eq,
        hra6 .x18 (by decide), hra5 .x18 (by decide), hra4 .x18 (by decide), hra3 .x18 (by decide), hra2 .x18 (by decide), hra1 .x18, hinv.hs2,
        hra7 .x5 (by decide), hx5_6_eq,
        hra8 .x21 (by decide), hra7 .x21 (by decide), hra6 .x21 (by decide), hra5 .x21 (by decide), hra4 .x21 (by decide), hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21, hinv.hs5,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (hm_idx_lt (c.a + i) hidx_n), bv64_add]; rfl
  have r13 := (((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13
  by_cases h0 : c.a + i = 0
  · have heq0 : a13.getReg .x5 = a13.getReg .x0 := by rw [ha13_5, h0, getReg_x0]
    obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl (k := 45) (by decide) hpa13) hpa13 heq0 (btc_pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨b1, (GuardedRunsLe.of_exact (r13.thenDo rb1)).mono (by omega) (by omega), hpb1, hmb1.trans hm_a13,
      fun r hr => (hrb1 r).trans (ha13_cs r hr), (hrb1 .x10).trans ha13_10, (hrb1 .x11).trans ha13_11, ?_⟩
    simp only [h0, ↓reduceIte]; exact (hrb1 .x12).trans hx12_13
  · have hne0 : a13.getReg .x5 ≠ a13.getReg .x0 := by
      rw [ha13_5, getReg_x0]; intro heq
      have htn := congrArg BitVec.toNat heq
      have hlt : c.a + i < 2 ^ 64 := by have := ctx.hok.hak; have := ctx.hok.hn_bnd; omega
      rw [bv64_toNat_eq hlt] at htn; exact h0 htn
    obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 45) (by decide) hpa13) hpa13 hne0
    obtain ⟨b2, rb2, hpb2, hmb2, hx5_b2, hrb2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 46) (by decide) hpb1) hpb1 (by decide)
    have hprev_eq : b2.getReg .x5 = BitVec.ofNat 64 (c.a + i - 1) := by
      have hlt : c.a + i < 2 ^ 64 := by have := ctx.hok.hak; have := ctx.hok.hn_bnd; omega
      rw [hx5_b2, hrb1 .x5, ha13_5, bv64_sub_one (by omega) hlt]
    obtain ⟨b3, rb3, hpb3, hmb3, hx6_b3, hrb3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 47) (by decide) hpb2) hpb2 (by decide)
    obtain ⟨b4, rb4, hpb4, hmb4, hx6_b4, hrb4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 48) (by decide) hpb3) hpb3 (by decide)
    obtain ⟨b5, rb5, hpb5, hmb5, hx6_b5, hrb5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 49) (by decide) hpb4) hpb4 (by decide)
    obtain ⟨b6, rb6, hpb6, hmb6, hx6_b6, hrb6⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 50) (by decide) hpb5) hpb5 (by decide)
    obtain ⟨b7, rb7, hpb7, hmb7, hx7_b7, hrb7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 51) (by decide) hpb6) hpb6 ctx.hok.hdesc (i := 7) (by decide) (by rw [hrb6 .x8 (by decide), hrb5 .x8 (by decide), hrb4 .x8 (by decide), hrb3 .x8 (by decide), hrb2 .x8 (by decide), hrb1 .x8, ha13_cs .x8 (by decide), hinv.hs0]; exact bv64_add_sext12_nat (off := 56) (by decide)) (by decide)
    obtain ⟨b8, rb8, hpb8, hmb8, hx12_b8, hrb8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 52) (by decide) hpb7) hpb7 (by decide)
    have hm_b8 : b8.mem = st.mem := hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hm_a13)))))))
    have hb8_cs : ∀ r, IsCalleeSaved r → b8.getReg r = st.getReg r := fun r hr => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x12 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrb8 r hn.2.2.2).trans ((hrb7 r hn.2.2.1).trans ((hrb6 r hn.2.1).trans ((hrb5 r hn.2.1).trans
        ((hrb4 r hn.2.1).trans ((hrb3 r hn.2.1).trans ((hrb2 r hn.1).trans ((hrb1 r).trans (ha13_cs r hr))))))))
    have hprev_lt : c.a + i - 1 < c.n := by have := ctx.hok.hak; omega
    have rb_all := ((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8
    refine ⟨b8, (GuardedRunsLe.of_exact (r13.thenDo rb_all)).mono (by omega) (by omega), hpb8, hm_b8, hb8_cs,
      (hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10).trans ha13_10))))))),
      (hrb8 .x11 (by decide)).trans ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans ((hrb4 .x11 (by decide)).trans ((hrb3 .x11 (by decide)).trans ((hrb2 .x11 (by decide)).trans ((hrb1 .x11).trans ha13_11))))))),
      ?_⟩
    simp only [h0, ↓reduceIte]
    rw [hx12_b8, hx7_b7, show rdW b6 (c.desc_ptr + 8 * 7) = rdW st (c.desc_ptr + 8 * 7) by unfold rdW MachineState.getMem; rw [hmb6, hmb5, hmb4, hmb3, hmb2, hmb1, hm_a13],
        hd_eq.2.2.2.2.2.2.2.1, hrb7 .x6 (by decide), hx6_b6, hx6_b5, hx6_b4, hx6_b3, hprev_eq,
        hrb2 .x18 (by decide), hrb1 .x18, ha13_cs .x18 (by decide), hinv.hs2,
        hrb3 .x5 (by decide), hprev_eq,
        hrb4 .x21 (by decide), hrb3 .x21 (by decide), hrb2 .x21 (by decide), hrb1 .x21, ha13_cs .x21 (by decide), hinv.hs5,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (hm_idx_lt (c.a + i - 1) hprev_lt), bv64_add]; rfl

/-- Part 2 (`31..60`): full `D_out` loop computing `D_out[0..k-1]`. -/
theorem btc_d_loop {regions image base c s0 s2}
    (ctx : BTCCtx regions image base c s0) (hpc : s2.pc = pcAt (base + 31)) (hinv : BTCInv c s0 s2) :
    ∃ s3 : State,
      GuardedRunsLe regions image s2 s3
        (2 + c.k * (34 + divRoundSCyc c.L_in c.P_words c.L_D))
        (2 + c.k * (34 + divRoundSCyc c.L_in c.P_words c.L_D)) ∧
      s3.pc = pcAt (base + 60) ∧ BTCInv c s0 s3 ∧
      ∀ i, i < c.k → getU s3 (c.dOutPtr i) c.L_D =
        bareissRoundU c.P_words (c.denVal s0 (c.a + i + 1)) (c.denVal s0 (c.a + i)) := by
  have hsl := btcSlice_p1 ctx.hsl
  obtain ⟨u0, r0, hp0, hm0, hx26_0, hr0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 31) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx26_0
  have hinv0 : BTCInv c s0 u0 := hinv.preserve (fun r _ _ h26 _ => hr0 r h26)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm0])
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm0]) (MemExcept.of_mem_eq hm0 _)
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 32) ∧ st.getReg .x26 = BitVec.ofNat 64 i ∧ BTCInv c s0 st ∧
    ∀ q, q < i → getU st (c.dOutPtr q) c.L_D =
      bareissRoundU c.P_words (c.denVal s0 (c.a + q + 1)) (c.denVal s0 (c.a + q))
  have h0 : Inv 0 u0 := ⟨hp0, hx26_0, hinv0, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩
  have hstep_d : ∀ i st, i < c.k → Inv i st →
      ∃ d3, GuardedRunsLe regions image st d3
        (34 + divRoundSCyc c.L_in c.P_words c.L_D) (34 + divRoundSCyc c.L_in c.P_words c.L_D) ∧
        True ∧ Inv (i + 1) d3 := fun i st hi ⟨hp, hx, hin, hprev⟩ => by
        obtain ⟨s1, r1, hp1, hm1, hcs1, h10, h11, h12⟩ := btc_d_setup ctx hi hp hx hin
        obtain ⟨c1, rc1, hpc1, hmc1, hx13, hrc1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 53) (by decide) hp1) hp1 (by decide)
        obtain ⟨c2, rc2, hpc2, hmc2, hx14, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 54) (by decide) hpc1) hpc1 (by decide)
        obtain ⟨c3, rc3, hpc3, hmc3, hx15, hrc3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 55) (by decide) hpc2) hpc2 (by decide)
        obtain ⟨c4, rc4, hpc4, hmc4, hx16, hrc4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 56) (by decide) hpc3) hpc3 (by decide)
        obtain ⟨c5, rc5, hpc5, hmc5, hx1_5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 57) (by decide) hpc4) hpc4 (btc_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
        have hm_c5 : c5.mem = st.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hm1))))
        have hc5_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → c5.getReg r = st.getReg r := fun r hr h1 => by
          have hn : r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hrc5 r h1).trans ((hrc4 r hn.2.2.2).trans ((hrc3 r hn.2.2.1).trans ((hrc2 r hn.2.1).trans ((hrc1 r hn.1).trans (hcs1 r hr)))))
        have hidx_n : c.a + i < c.n := by have := ctx.hok.hak; omega
        set denPtr := if c.a + i = 0 then c.oneBufPtr else c.mEntryPtr (c.a + i - 1) (c.a + i - 1)
        have hden_buf : BufOk regions image denPtr c.L_in false := by
          dsimp only [denPtr]; split_ifs with h0
          · exact ctx.buf_oneBuf.toRead
          · exact ctx.buf_mEntry (by omega) (by omega)
        have hdisj_ds_i : c.dOutPtr i + 8 * c.L_D ≤ c.scratch ∨
            c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.dOutPtr i := by
          have : (i + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right _ (by omega)
          rcases ctx.hok.hdisj_DS with h | h <;> [left; right] <;> dsimp only [BareissConvertCfg.dOutPtr] at * <;> nlinarith
        have hdisj_md_i : c.dOutPtr i + 8 * c.L_D ≤ c.M_ptr ∨
            c.M_ptr + 8 * (c.n * c.n * c.L_in) ≤ c.dOutPtr i := by
          have : (i + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right _ (by omega)
          rcases ctx.hok.hdisj_MD with h | h <;> [right; left] <;> dsimp only [BareissConvertCfg.dOutPtr] at * <;> nlinarith
        have hdisj_m_entry : ∀ r, r < c.n →
            (c.dOutPtr i + 8 * c.L_D ≤ c.mEntryPtr r r ∨ c.mEntryPtr r r + 8 * c.L_in ≤ c.dOutPtr i) ∧
            (c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words ≤ c.mEntryPtr r r ∨ c.mEntryPtr r r + 8 * c.L_in ≤ c.divWorkPtr) := fun r hr => by
          have hle : (r * c.n + r) * c.L_in + c.L_in ≤ c.n * c.n * c.L_in := by
            have h1 : (r * c.n + r + 1) * c.L_in ≤ c.n * c.n * c.L_in := Nat.mul_le_mul_right _ (by nlinarith)
            rwa [Nat.add_mul, Nat.one_mul] at h1
          refine ⟨by rcases hdisj_md_i with h | h <;> [left; right] <;> dsimp only [BareissConvertCfg.mEntryPtr] at * <;> omega,
            by rcases ctx.hok.hdisj_MSr with h | h <;> [right; left] <;> dsimp only [BareissConvertCfg.mEntryPtr, BareissConvertCfg.divWorkPtr, bareissConvertScratchWords] at * <;> omega⟩
        have hnum_u : getU c5 (c.mEntryPtr (c.a + i) (c.a + i)) c.L_in = c.denVal s0 (c.a + i + 1) := by
          have h1 := getU_congr (s := st) (s' := c5) (ptr := c.mEntryPtr (c.a + i) (c.a + i)) (L := c.L_in) fun _ _ => by unfold rdW MachineState.getMem; rw [hm_c5]
          exact h1.trans (hin.m_entry_eq ctx hidx_n hidx_n).1
        have hnum_lt : c.denVal s0 (c.a + i + 1) < 2 ^ (64 * c.L_in - 1) := by
          have := ctx.hok.hD_hi (i + 1) (by omega); rwa [← Nat.add_assoc] at this
        have hnum_s : getS c5 (c.mEntryPtr (c.a + i) (c.a + i)) c.L_in = (c.denVal s0 (c.a + i + 1) : Int) := by
          unfold getS; dsimp only; rw [hnum_u]; simp only [hnum_lt, ↓reduceIte]
        have hden_u : getU c5 denPtr c.L_in = c.denVal s0 (c.a + i) := by
          dsimp only [denPtr]; split_ifs with h0
          · have hcon : getU c5 c.oneBufPtr c.L_in = getU st c.oneBufPtr c.L_in := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_c5]
            rw [hcon, hin.hone, h0]; rfl
          · have hprev_n : c.a + i - 1 < c.n := by omega
            have h1 := getU_congr (s := st) (s' := c5) (ptr := c.mEntryPtr (c.a + i - 1) (c.a + i - 1)) (L := c.L_in) fun _ _ => by unfold rdW MachineState.getMem; rw [hm_c5]
            rw [h1, (hin.m_entry_eq ctx hprev_n hprev_n).1]
            have hsu : c.a + i = (c.a + i - 1) + 1 := by omega
            rw [hsu]; rfl
        have hdisj_od : c.dOutPtr i + 8 * c.L_D ≤ denPtr ∨ denPtr + 8 * c.L_in ≤ c.dOutPtr i := by
          dsimp only [denPtr]; split_ifs with h0
          · dsimp only [BareissConvertCfg.oneBufPtr, bareissConvertScratchWords, divWorkWords] at *; rcases hdisj_ds_i with h | h <;> omega
          · exact (hdisj_m_entry (c.a + i - 1) (by omega)).1
        have hdisj_wd : c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words ≤ denPtr ∨ denPtr + 8 * c.L_in ≤ c.divWorkPtr := by
          dsimp only [denPtr]; split_ifs with h0
          · right; unfold BareissConvertCfg.oneBufPtr BareissConvertCfg.divWorkPtr; omega
          · exact (hdisj_m_entry (c.a + i - 1) (by omega)).2
        obtain ⟨d1, rd1, hpd1, hfull1, hmem1, hpos1, _⟩ := bareissDivRoundS_spec (btcSlice_div ctx.hsl)
          (ctx.buf_dOut hi) (ctx.buf_mEntry hidx_n hidx_n) hden_buf ctx.buf_divWork
          (hdisj_m_entry (c.a + i) hidx_n).1 hdisj_od
          (by dsimp only [BareissConvertCfg.divWorkPtr, bareissConvertScratchWords] at *; rcases hdisj_ds_i with h | h <;> omega)
          (hdisj_m_entry (c.a + i) hidx_n).2 hdisj_wd
          ctx.hok.hLin_pos ctx.hok.hLD_pos (by have := ctx.hok.hL_bnd; omega)
          (by have := ctx.hbase; unfold btcOffDiv; omega)
          (by rw [hden_u]; exact ctx.hok.hD_pos i (by omega))
          (by rw [hden_u]; exact ctx.hok.hD_hi i (by omega))
          (by rw [hnum_s, hden_u, Int.natAbs_natCast]; exact ctx.hok.hfit_D i hi)
          (pcAt_aligned4 (base + 58)) hpc5 (by rw [hx1_5])
          ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans ((hrc1 .x10 (by decide)).trans h10)))))
          ((hrc5 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans ((hrc2 .x11 (by decide)).trans ((hrc1 .x11 (by decide)).trans h11)))))
          ((hrc5 .x12 (by decide)).trans ((hrc4 .x12 (by decide)).trans ((hrc3 .x12 (by decide)).trans ((hrc2 .x12 (by decide)).trans ((hrc1 .x12 (by decide)).trans h12)))))
          ((hrc5 .x13 (by decide)).trans ((hrc4 .x13 (by decide)).trans ((hrc3 .x13 (by decide)).trans ((hrc2 .x13 (by decide)).trans (hx13.trans ((hcs1 .x21 (by decide)).trans hin.hs5))))))
          ((hrc5 .x14 (by decide)).trans ((hrc4 .x14 (by decide)).trans ((hrc3 .x14 (by decide)).trans (hx14.trans ((hrc1 .x22 (by decide)).trans ((hcs1 .x22 (by decide)).trans hin.hs6))))))
          ((hrc5 .x15 (by decide)).trans ((hrc4 .x15 (by decide)).trans (hx15.trans ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans ((hcs1 .x23 (by decide)).trans hin.hs7))))))
          ((hrc5 .x16 (by decide)).trans (hx16.trans ((hrc3 .x25 (by decide)).trans ((hrc2 .x25 (by decide)).trans ((hrc1 .x25 (by decide)).trans ((hcs1 .x25 (by decide)).trans hin.hs9))))))
        have hd1_26 : d1.getReg .x26 = BitVec.ofNat 64 i :=
          (hfull1 .x26 (by decide)).trans ((hc5_cs .x26 (by decide) (by decide)).trans hx)
        obtain ⟨d2, rd2, hpd2, hmd2, hx26_2, hrd2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 58) (by decide) hpd1) hpd1 (by decide) hd1_26 (by decide)
        obtain ⟨d3, rd3, hpd3, hmd3, hrd3⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 59) (by decide) hpd2) hpd2 (btc_pcAt_jl base (by omega) (by decide) (by decide))
        have hmem_step : MemExcept st d3 (fun a => InRange a (c.dOutPtr i) (c.dOutPtr i + 8 * c.L_D) ∨
            InRange a c.divWorkPtr (c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words)) :=
          ((MemExcept.of_mem_eq hm_c5 _).trans hmem1).trans (MemExcept.of_mem_eq (hmd3.trans hmd2) _)
        have hmem_mod : MemExcept st d3 c.ModRange := hmem_step.mono fun a ha => by
          rcases ha with ⟨p1, p2⟩ | ⟨p1, p2⟩
          · left; refine ⟨?_, ?_⟩ <;> (dsimp only [BareissConvertCfg.dOutPtr] at *; have : (i + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right _ (by omega); nlinarith)
          · right; right; refine ⟨?_, ?_⟩ <;> (dsimp only [BareissConvertCfg.divWorkPtr, bareissConvertScratchWords] at *; omega)
        have hinv_d3 : BTCInv c s0 d3 := hin.preserve
          (fun r hr h1 h26 _ => (hrd3 r).trans ((hrd2 r h26).trans ((hfull1 r (Or.inr hr)).trans (hc5_cs r hr h1))))
          (fun q hq => hmem_step.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [bareissConvertScratchWords, divWorkWords] at *; omega) (by
            rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
            · dsimp only [bareissConvertScratchWords, divWorkWords] at *; rcases hdisj_ds_i with h | h <;> omega
            · unfold BareissConvertCfg.divWorkPtr at p1; omega))
          (fun l hl => hmem_step.rdW_eq (by have := ctx.buf_oneBuf.lt_pow64; dsimp only [BareissConvertCfg.oneBufPtr] at *; omega) (by
            rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
            · dsimp only [BareissConvertCfg.oneBufPtr, bareissConvertScratchWords, divWorkWords] at *; rcases hdisj_ds_i with h | h <;> omega
            · unfold BareissConvertCfg.oneBufPtr BareissConvertCfg.divWorkPtr at *; omega))
          hmem_mod
        have r_mid := (((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5
        refine ⟨d3, (((r1.thenDo (GuardedRunsLe.of_exact r_mid)).thenDo rd1).thenDo (GuardedRunsLe.of_exact (rd2.thenDo rd3))).mono (by omega) (by omega),
          trivial, hpd3, (hrd3 .x26).trans hx26_2, hinv_d3, fun q hq => ?_⟩
        by_cases hqi : q = i
        · subst hqi
          have hcon := getU_congr (s := d1) (s' := d3) (ptr := c.dOutPtr q) (L := c.L_D) fun _ _ => by unfold rdW MachineState.getMem; rw [hmd3, hmd2]
          rw [hcon, hpos1 (by rw [hnum_s]; omega), hnum_s, hden_u, Int.natAbs_natCast]
        · have hqlt : q < i := by omega
          have hdisj_qi : c.dOutPtr q + 8 * c.L_D ≤ c.dOutPtr i ∨ c.dOutPtr i + 8 * c.L_D ≤ c.dOutPtr q := by
            unfold BareissConvertCfg.dOutPtr; left; nlinarith
          have hdisj_qs : c.dOutPtr q + 8 * c.L_D ≤ c.scratch ∨
              c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.dOutPtr q := by
            have : (q + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right _ (by omega)
            rcases ctx.hok.hdisj_DS with h | h <;> [left; right] <;> dsimp only [BareissConvertCfg.dOutPtr] at * <;> nlinarith
          have hcon := getU_congr (s := st) (s' := d3) (ptr := c.dOutPtr q) (L := c.L_D) fun l hl =>
            hmem_step.rdW_eq (by have := (ctx.buf_dOut (i := q) (by omega)).lt_pow64; dsimp only [BareissConvertCfg.dOutPtr] at *; omega) (by
              rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
              · rcases hdisj_qi with h | h <;> omega
              · dsimp only [BareissConvertCfg.divWorkPtr, bareissConvertScratchWords] at *; rcases hdisj_qs with h | h <;> omega)
          exact hcon.trans (hprev q hqlt)
  obtain ⟨u1, rloop, _, hp1, hx26_1, hinv1, hD1⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) c.k hstep_d h0
  have hge : (u1.getReg .x20).toNat ≤ (u1.getReg .x26).toNat := by rw [hx26_1, hinv1.hs4]
  obtain ⟨u2, rex, hp2, hm2, hr2⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 32) (by decide) hp1) hp1 hge (btc_pcAt_br base (by omega) (by decide) (by decide))
  have hinv2 : BTCInv c s0 u2 := hinv1.preserve (fun r _ _ _ _ => hr2 r)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm2])
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]) (MemExcept.of_mem_eq hm2 _)
  refine ⟨u2, (((GuardedRunsLe.of_exact r0).thenDo rloop).thenDo (GuardedRunsLe.of_exact rex)).mono (by omega) (by omega),
    hp2, hinv2, fun i hi => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]).trans (hD1 i hi)⟩

end Compressor.Adapters
