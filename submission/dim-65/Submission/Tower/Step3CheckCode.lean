import Submission.Tower.Layout
import Submission.Tower.Step3ArithCode
import Submission.Tower.Step3AbsCode
import Submission.Tower.Step3DivCode

/-!
# Step 3 Complete Level-1 Consumer (`Step3CheckCode`, `B4, B8, B9`)

100% relocatable RV64IM subroutine (`step3CheckCode`, 304 instrs = 1,216 B, zero hardcoded PCs,
zero `DIVU`/`REMU`, zero `by simp`, preserves ALL `IsCalleeSaved` `ra, s0..s11`):

Links the 5 verified leaf blocks (`vecNonzeroCode`, `mac4x1SignedCode`, `normSq192LeCode`,
`abs6LimbCode`, `udivrem6x4Code`) plus the 18-instr strided dot-product helper `step3DotHelperCode`
via `SliceAt` concatenation to perform the complete Level-1 check on `w ∈ ℤ^m`:
1. **`w ≠ 0`** (`vecNonzeroCode`)
2. **`⟨ψ, w⟩ ≡ 0 (mod p)`** (`step3DotHelperCode` + `abs6LimbCode` + `udivrem6x4Code`)
3. **Exact 4-limb integer reconstruction `v_i = ((p · B_0^{LLL}) w)_i / p ∈ ℤ`** for `i = 0..k-1`
   with exact divisibility (`rem = 0`) and signed `int64` range check (`B8`)
4. **`v ≠ 0` AND exact 192-bit squared-norm check `∑ v_i^2 ≤ T_sq`** (`B4, B9`, zero wrap-around!)
5. **Copies `v[0..k-1]` to `outPtr`** ONLY on success and returns `a0 = 1#64` (else `a0 = 0#64`
   leaving `outPtr` completely untouched!).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

-- =====================================================================
-- Section 1: Step 3 Scratch Sub-Offsets & Relocatable Code Layout
-- =====================================================================

def OFF_S3_VOUT : Nat := OFF_STEP3_SCRATCH         -- 0x46B000 (65w = 520 B)
def OFF_S3_ACC  : Nat := OFF_STEP3_SCRATCH + 768   -- 0x46B300 (6w = 48 B)
def OFF_S3_Q    : Nat := OFF_STEP3_SCRATCH + 832   -- 0x46B340 (6w = 48 B)
def OFF_S3_REM  : Nat := OFF_STEP3_SCRATCH + 896   -- 0x46B380 (5w = 40 B)
def OFF_S3_SAVE : Nat := OFF_STEP3_SCRATCH + 1024  -- 0x46B400 (12w = 96 B)

-- Fixed relative instruction offsets inside `step3CheckCode` (100% relocatable via `SliceAt`):
def S3_OFF_DOT    : Nat := 114  -- step3DotHelperCode (18)
def S3_OFF_VEC_NZ : Nat := 132  -- vecNonzeroCode (10)
def S3_OFF_MAC4X1 : Nat := 142  -- mac4x1SignedCode (34)
def S3_OFF_NORMSQ : Nat := 176  -- normSq192LeCode (29)
def S3_OFF_ABS6   : Nat := 205  -- abs6LimbCode (17)
def S3_OFF_UDIV   : Nat := 222  -- udivrem6x4Code (82)

/-- Internal 18-instruction strided signed 4×1→6 dot-product helper (placed at `base + 114`).
Inputs: `s0 (x8) = wPtr`, `s1 (x9) = m`, `s5 (x21) = sb + OFF_S3_VOUT`, `s6 (x22) = xBase`,
`s7 (x23) = stride`, `s10 (x26) = pcAt ret`.
Zeroes `acc[0..5]` (`s5 + 768`) and accumulates `∑_{j=0}^{m-1} getS (xBase + j * stride) 4 * w[j]`. -/
def step3DotHelperCode : List Instruction :=
  [ .base (.ADDI .x5  .x21 (BitVec.ofNat 12 768))    -- 0:  accPtr = s5 + 768
  , .base (.SD   .x5  .x0  (0 : BitVec 12))          -- 1:  acc[0] = 0
  , .base (.SD   .x5  .x0  (BitVec.ofNat 12 8))      -- 2:  acc[1] = 0
  , .base (.SD   .x5  .x0  (BitVec.ofNat 12 16))     -- 3:  acc[2] = 0
  , .base (.SD   .x5  .x0  (BitVec.ofNat 12 24))     -- 4:  acc[3] = 0
  , .base (.SD   .x5  .x0  (BitVec.ofNat 12 32))     -- 5:  acc[4] = 0
  , .base (.SD   .x5  .x0  (BitVec.ofNat 12 40))     -- 6:  acc[5] = 0
  , .base (.ADDI .x25 .x0  (0 : BitVec 12))          -- 7:  j = 0
  -- loop [8..16]:
  , .base (.ADDI .x10 .x21 (BitVec.ofNat 12 768))    -- 8:  x10 = accPtr
  , .base (.ADDI .x11 .x22 (0 : BitVec 12))          -- 9:  x11 = curXPtr
  , .base (.SLLI .x5  .x25 (3 : BitVec 6))           -- 10: 8 * j
  , .base (.ADD  .x5  .x8  .x5)                      -- 11: wPtr + 8 * j
  , .base (.LD   .x12 .x5  (0 : BitVec 12))          -- 12: w[j]
  , .base (.JAL  .x1  (relJalOff 13 28))             -- 13: call mac4x1SignedCode (18 + 10 = 28)
  , .base (.ADD  .x22 .x22 .x23)                     -- 14: curXPtr += stride
  , .base (.ADDI .x25 .x25 (BitVec.ofNat 12 1))      -- 15: j += 1
  , .base (.BLTU .x25 .x9  (relBranchOff 16 8))      -- 16: if j < m goto 8
  , .base (.JALR .x0  .x26 (0 : BitVec 12))          -- 17: ret via s10
  ]

/-- 114-instruction Step 3 Level-1 consumer driver (placed at `base + 0`).
Calling convention:
- `a0 (x10) = wPtr`, `a1 (x11) = m` (`1 ≤ m ≤ 65`), `a2 (x12) = k` (`1 ≤ k ≤ 65`),
  `a3 (x13) = outPtr`, `s11 (x27) = sb` (`scratchBase`), `ra (x1) = pcAt ret`.
- Returns `a0 = 1#64` (valid short lattice vector written to `outPtr`) or `a0 = 0#64` (`outPtr` untouched).
- Preserves ALL `IsCalleeSaved` (`ra, s0..s11`)! -/
def step3DriverCode : List Instruction :=
  -- Prologue [0..21]: save ra, s0..s10 at sb + OFF_S3_SAVE
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x46B))       -- 0:  0x46B000
  , .base (.ADD  .x5  .x27 .x5)                      -- 1:  s3Base = sb + 0x46B000
  , .base (.ADDI .x6  .x5  (BitVec.ofNat 12 1024))   -- 2:  savePtr = s3Base + 1024
  , .base (.SD   .x6  .x1  (0 : BitVec 12))          -- 3:  save ra
  , .base (.SD   .x6  .x8  (BitVec.ofNat 12 8))      -- 4:  save s0
  , .base (.SD   .x6  .x9  (BitVec.ofNat 12 16))     -- 5:  save s1
  , .base (.SD   .x6  .x18 (BitVec.ofNat 12 24))     -- 6:  save s2
  , .base (.SD   .x6  .x19 (BitVec.ofNat 12 32))     -- 7:  save s3
  , .base (.SD   .x6  .x20 (BitVec.ofNat 12 40))     -- 8:  save s4
  , .base (.SD   .x6  .x21 (BitVec.ofNat 12 48))     -- 9:  save s5
  , .base (.SD   .x6  .x22 (BitVec.ofNat 12 56))     -- 10: save s6
  , .base (.SD   .x6  .x23 (BitVec.ofNat 12 64))     -- 11: save s7
  , .base (.SD   .x6  .x24 (BitVec.ofNat 12 72))     -- 12: save s8
  , .base (.SD   .x6  .x25 (BitVec.ofNat 12 80))     -- 13: save s9
  , .base (.SD   .x6  .x26 (BitVec.ofNat 12 88))     -- 14: save s10
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))          -- 15: s0 = wPtr
  , .base (.ADDI .x9  .x11 (0 : BitVec 12))          -- 16: s1 = m
  , .base (.ADDI .x18 .x12 (0 : BitVec 12))          -- 17: s2 = k
  , .base (.ADDI .x19 .x13 (0 : BitVec 12))          -- 18: s3 = outPtr
  , .base (.ADDI .x21 .x5  (0 : BitVec 12))          -- 19: s5 = s3Base
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x464))       -- 20: 0x464000
  , .base (.ADD  .x20 .x27 .x5)                      -- 21: s4 = pBase = sb + 0x464000
  -- Check 1: w ≠ 0 [22..25]
  , .base (.ADDI .x10 .x8  (0 : BitVec 12))          -- 22: wPtr
  , .base (.ADDI .x11 .x9  (0 : BitVec 12))          -- 23: m
  , .base (.JAL  .x1  (relJalOff 24 S3_OFF_VEC_NZ))  -- 24: call vecNonzeroCode
  , .base (.BEQ  .x10 .x0  (relBranchOff 25 99))     -- 25: if w == 0 goto ret0 (99)
  -- Check 2: ⟨ψ, w⟩ ≡ 0 (mod p) [26..36]
  , .base (.ADDI .x22 .x20 (BitVec.ofNat 12 32))     -- 26: s6 = psiPtr = pBase + 32
  , .base (.ADDI .x23 .x0  (BitVec.ofNat 12 32))     -- 27: s7 = stride = 32
  , .base (.JAL  .x26 (relJalOff 28 S3_OFF_DOT))     -- 28: acc = ∑ ψ_j * w_j
  , .base (.ADDI .x10 .x21 (BitVec.ofNat 12 768))    -- 29: accPtr
  , .base (.JAL  .x1  (relJalOff 30 S3_OFF_ABS6))    -- 30: acc = |⟨ψ, w⟩|
  , .base (.ADDI .x10 .x21 (BitVec.ofNat 12 768))    -- 31: numPtr = accPtr
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))          -- 32: pPtr = pBase
  , .base (.ADDI .x12 .x21 (BitVec.ofNat 12 832))    -- 33: qPtr
  , .base (.ADDI .x13 .x21 (BitVec.ofNat 12 896))    -- 34: remPtr
  , .base (.JAL  .x1  (relJalOff 35 S3_OFF_UDIV))    -- 35: udivrem6x4Code
  , .base (.BEQ  .x10 .x0  (relBranchOff 36 99))     -- 36: if rem ≠ 0 goto ret0 (99)
  -- Check 3: reconstruct v[i] = ((p * B_0^{LLL}) w)_i / p for i = 0..k-1 [37..77]
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))          -- 37: s8 = i = 0
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x001))       -- 38: 0x001000 = OFF_PB0
  , .base (.ADD  .x5  .x27 .x5)                      -- 39: sb + OFF_PB0
  , .base (.SLLI .x6  .x24 (5 : BitVec 6))           -- 40: 32 * i
  , .base (.ADD  .x22 .x5  .x6)                      -- 41: s6 = pb0Ptr + 32 * i
  , .base (.SLLI .x23 .x18 (5 : BitVec 6))           -- 42: s7 = stride = 32 * k
  , .base (.JAL  .x26 (relJalOff 43 S3_OFF_DOT))     -- 43: acc = S_i
  , .base (.ADDI .x10 .x21 (BitVec.ofNat 12 768))    -- 44: accPtr
  , .base (.JAL  .x1  (relJalOff 45 S3_OFF_ABS6))    -- 45: acc = |S_i|, a0 = sgn
  , .base (.ADDI .x25 .x10 (0 : BitVec 12))          -- 46: s9 = sgn
  , .base (.ADDI .x10 .x21 (BitVec.ofNat 12 768))    -- 47: numPtr
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))          -- 48: pPtr
  , .base (.ADDI .x12 .x21 (BitVec.ofNat 12 832))    -- 49: qPtr
  , .base (.ADDI .x13 .x21 (BitVec.ofNat 12 896))    -- 50: remPtr
  , .base (.JAL  .x1  (relJalOff 51 S3_OFF_UDIV))    -- 51: udivrem6x4Code
  , .base (.BEQ  .x10 .x0  (relBranchOff 52 99))     -- 52: if rem ≠ 0 goto ret0 (99)
  , .base (.ADDI .x5  .x21 (BitVec.ofNat 12 832))    -- 53: qPtr
  , .base (.LD   .x6  .x5  (BitVec.ofNat 12 8))      -- 54: q[1]
  , .base (.LD   .x7  .x5  (BitVec.ofNat 12 16))     -- 55: q[2]
  , .base (.OR   .x6  .x6  .x7)                      -- 56
  , .base (.LD   .x7  .x5  (BitVec.ofNat 12 24))     -- 57: q[3]
  , .base (.OR   .x6  .x6  .x7)                      -- 58
  , .base (.LD   .x7  .x5  (BitVec.ofNat 12 32))     -- 59: q[4]
  , .base (.OR   .x6  .x6  .x7)                      -- 60
  , .base (.LD   .x7  .x5  (BitVec.ofNat 12 40))     -- 61: q[5]
  , .base (.OR   .x6  .x6  .x7)                      -- 62
  , .base (.BNE  .x6  .x0  (relBranchOff 63 99))     -- 63: if q ≥ 2^64 goto ret0 (99)
  , .base (.LD   .x6  .x5  (0 : BitVec 12))          -- 64: q0 = q[0]
  , .base (.BNE  .x25 .x0  (relBranchOff 65 69))     -- 65: if sgn ≠ 0 goto neg_chk (69)
  , .base (.SRLI .x7  .x6  (63 : BitVec 6))          -- 66: q0 >>> 63
  , .base (.BNE  .x7  .x0  (relBranchOff 67 99))     -- 67: if q0 ≥ 2^63 goto ret0 (99)
  , .base (.JAL  .x0  (relJalOff 68 73))             -- 68: goto store_v (73)
  , .base (.ADDI .x7  .x6  (BitVec.ofInt 12 (-1)))   -- 69: q0 - 1 (note q0 ≥ 1 since S_i < 0)
  , .base (.SRLI .x7  .x7  (63 : BitVec 6))          -- 70: (q0 - 1) >>> 63
  , .base (.BNE  .x7  .x0  (relBranchOff 71 99))     -- 71: if q0 > 2^63 goto ret0 (99)
  , .base (.SUB  .x6  .x0  .x6)                      -- 72: v_i = -q0
  , .base (.SLLI .x7  .x24 (3 : BitVec 6))           -- 73: 8 * i
  , .base (.ADD  .x7  .x21 .x7)                      -- 74: vOut + 8 * i
  , .base (.SD   .x7  .x6  (0 : BitVec 12))          -- 75: vOut[i] = v_i
  , .base (.ADDI .x24 .x24 (BitVec.ofNat 12 1))      -- 76: i += 1
  , .base (.BLTU .x24 .x18 (relBranchOff 77 38))     -- 77: if i < k goto 38
  -- Check 4: v ≠ 0 AND N_sq ≤ T_sq [78..88]
  , .base (.ADDI .x10 .x21 (0 : BitVec 12))          -- 78: vOut
  , .base (.ADDI .x11 .x18 (0 : BitVec 12))          -- 79: k
  , .base (.JAL  .x1  (relJalOff 80 S3_OFF_VEC_NZ))  -- 80: vecNonzeroCode
  , .base (.BEQ  .x10 .x0  (relBranchOff 81 99))     -- 81: if v == 0 goto ret0 (99)
  , .base (.ADDI .x10 .x21 (0 : BitVec 12))          -- 82: vOut
  , .base (.ADDI .x11 .x18 (0 : BitVec 12))          -- 83: k
  , .base (.ADDI .x5  .x20 (BitVec.ofNat 12 2000))   -- 84: pBase + 2000
  , .base (.LD   .x12 .x5  (BitVec.ofNat 12 112))    -- 85: tsqLo = *(sb + OFF_T_SQ)
  , .base (.LD   .x13 .x5  (BitVec.ofNat 12 120))    -- 86: tsqHi = *(sb + OFF_T_SQ + 8)
  , .base (.JAL  .x1  (relJalOff 87 S3_OFF_NORMSQ))  -- 87: normSq192LeCode
  , .base (.BEQ  .x10 .x0  (relBranchOff 88 99))     -- 88: if N_sq > T_sq goto ret0 (99)
  -- Check 5: copy vOut[0..k-1] -> outPtr[0..k-1], return 1 [89..98]
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 89: i = 0
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 90: 8 * i
  , .base (.ADD  .x7  .x21 .x6)                      -- 91: vOut + 8 * i
  , .base (.LD   .x14 .x7  (0 : BitVec 12))          -- 92: v[i]
  , .base (.ADD  .x7  .x19 .x6)                      -- 93: outPtr + 8 * i
  , .base (.SD   .x7  .x14 (0 : BitVec 12))          -- 94: outPtr[i] = v[i]
  , .base (.ADDI .x5  .x5  (BitVec.ofNat 12 1))      -- 95: i += 1
  , .base (.BLTU .x5  .x18 (relBranchOff 96 90))     -- 96: if i < k goto 90
  , .base (.ADDI .x10 .x0  (BitVec.ofNat 12 1))      -- 97: a0 = 1 (SUCCESS!)
  , .base (.JAL  .x0  (relJalOff 98 100))            -- 98: goto epilogue (100)
  -- ret0 [99] & Epilogue [100..113]: restore ra, s0..s10, ret
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 99: a0 = 0
  , .base (.ADDI .x6  .x21 (BitVec.ofNat 12 1024))   -- 100: savePtr
  , .base (.LD   .x1  .x6  (0 : BitVec 12))          -- 101: restore ra
  , .base (.LD   .x8  .x6  (BitVec.ofNat 12 8))      -- 102: restore s0
  , .base (.LD   .x9  .x6  (BitVec.ofNat 12 16))     -- 103: restore s1
  , .base (.LD   .x18 .x6  (BitVec.ofNat 12 24))     -- 104: restore s2
  , .base (.LD   .x19 .x6  (BitVec.ofNat 12 32))     -- 105: restore s3
  , .base (.LD   .x20 .x6  (BitVec.ofNat 12 40))     -- 106: restore s4
  , .base (.LD   .x21 .x6  (BitVec.ofNat 12 48))     -- 107: restore s5
  , .base (.LD   .x22 .x6  (BitVec.ofNat 12 56))     -- 108: restore s6
  , .base (.LD   .x23 .x6  (BitVec.ofNat 12 64))     -- 109: restore s7
  , .base (.LD   .x24 .x6  (BitVec.ofNat 12 72))     -- 110: restore s8
  , .base (.LD   .x25 .x6  (BitVec.ofNat 12 80))     -- 111: restore s9
  , .base (.LD   .x26 .x6  (BitVec.ofNat 12 88))     -- 112: restore s10
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 113: ret
  ]

/-- Complete relocatable 304-instruction (`1,216` B) Step 3 Level-1 consumer block. -/
def step3CheckCode : List Instruction :=
  (((((step3DriverCode ++ step3DotHelperCode) ++ vecNonzeroCode) ++ mac4x1SignedCode) ++
    normSq192LeCode) ++ abs6LimbCode) ++ udivrem6x4Code

theorem step3DriverCode_length : step3DriverCode.length = 114 := rfl
theorem step3DotHelperCode_length : step3DotHelperCode.length = 18 := rfl
theorem step3CheckCode_length : step3CheckCode.length = 304 := by
  unfold step3CheckCode
  simp only [List.length_append, step3DriverCode_length, step3DotHelperCode_length,
    vecNonzeroCode_length, mac4x1SignedCode_length, normSq192LeCode_length,
    abs6LimbCode_length, udivrem6x4Code_length]

theorem step3CheckCode_encodable : step3CheckCode.all isEncodable = true := by
  have hdrv : step3DriverCode.all isEncodable = true := by
    simp only [step3DriverCode, S3_OFF_DOT, S3_OFF_VEC_NZ, S3_OFF_NORMSQ,
      S3_OFF_ABS6, S3_OFF_UDIV, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
      encodeInstr?, relBranchOff_even, relJalOff_even]
    rfl
  have hdot : step3DotHelperCode.all isEncodable = true := by
    simp only [step3DotHelperCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
      encodeInstr?, relBranchOff_even, relJalOff_even]
    rfl
  unfold step3CheckCode
  simp only [List.all_append, hdrv, hdot, vecNonzeroCode_encodable, mac4x1SignedCode_encodable,
    normSq192LeCode_encodable, abs6LimbCode_encodable, udivrem6x4Code_encodable, Bool.and_self]

-- =====================================================================
-- Section 2: Pure Semantic Definitions & Helper Lemmas
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

/-- Exact strided 4-limb signed inner product `∑_{j=0}^{m-1} getS s (xBase + j * stride) 4 * w[j]`. -/
def stridedDotS4 (s : State) (xBase stride wPtr : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => stridedDotS4 s xBase stride wPtr m +
      getS s (xBase + m * stride) 4 * (rdW s (wPtr + 8 * m)).toInt

theorem stridedDotS4_abs_le (s : State) (xBase stride wPtr m : Nat) :
    (stridedDotS4 s xBase stride wPtr m).natAbs ≤ m * 2 ^ 318 := by
  induction m with
  | zero => simp only [stridedDotS4, Int.natAbs_zero, Nat.zero_mul, le_refl]
  | succ j ih =>
    unfold stridedDotS4
    have hXabs : (getS s (xBase + j * stride) 4).natAbs ≤ 2 ^ 255 := by
      dsimp only [getS]; have hlt := getU_lt s (xBase + j * stride) 4
      rw [show 64 * 4 - 1 = 255 by decide, show 64 * 4 = 256 by decide]
      rw [show 64 * 4 = 256 by decide] at hlt
      split_ifs with h
      · rw [Int.natAbs_natCast]; exact Nat.le_of_lt h
      · have h256 : 2 ^ 256 = 2 ^ 255 + 2 ^ 255 := by
          rw [show (256 : Nat) = 255 + 1 by decide, Nat.pow_succ, Nat.mul_two]
        have haux : ∀ (u P : Nat), u < P + P → ¬(u < P) → ((u : Int) - ((P + P : Nat) : Int)).natAbs ≤ P := by
          intro u P hu hge; omega
        rw [h256] at hlt ⊢; exact haux _ _ hlt h
    have hWlo := (rdW s (wPtr + 8 * j)).le_toInt
    have hWhi := (rdW s (wPtr + 8 * j)).toInt_lt
    have hWabs : (rdW s (wPtr + 8 * j)).toInt.natAbs ≤ 2 ^ 63 := by omega
    have hprod : (getS s (xBase + j * stride) 4 * (rdW s (wPtr + 8 * j)).toInt).natAbs ≤ 2 ^ 318 := by
      rw [Int.natAbs_mul]
      calc (getS s (xBase + j * stride) 4).natAbs * (rdW s (wPtr + 8 * j)).toInt.natAbs
          ≤ 2 ^ 255 * 2 ^ 63 := Nat.mul_le_mul hXabs hWabs
        _ = 2 ^ 318 := by rw [← Nat.pow_add]
    have htri := Int.natAbs_add_le (stridedDotS4 s xBase stride wPtr j)
      (getS s (xBase + j * stride) 4 * (rdW s (wPtr + 8 * j)).toInt)
    have hmul : (j + 1) * 2 ^ 318 = j * 2 ^ 318 + 2 ^ 318 := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul]; exact le_trans htri (Nat.add_le_add ih hprod)

theorem getS6_eq_of_mod384 {s : State} {accPtr : Nat} {val : Int}
    (hlo : -((2 ^ 383 : Nat) : Int) ≤ val) (hhi : val < ((2 ^ 383 : Nat) : Int))
    (hmod : (getS s accPtr 6 - val) % ((2 ^ 384 : Nat) : Int) = 0) :
    getS s accPtr 6 = val := by
  have h384 : 2 ^ 384 = 2 ^ 383 + 2 ^ 383 := by
    rw [show (384 : Nat) = 383 + 1 by decide, Nat.pow_succ, Nat.mul_two]
  have hgLoHi : -((2 ^ 383 : Nat) : Int) ≤ getS s accPtr 6 ∧ getS s accPtr 6 < ((2 ^ 383 : Nat) : Int) := by
    dsimp only [getS]; have hlt := getU_lt s accPtr 6
    rw [show 64 * 6 - 1 = 383 by decide, show 64 * 6 = 384 by decide]
    rw [show 64 * 6 = 384 by decide] at hlt
    split_ifs with h
    · exact ⟨le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _), by exact_mod_cast h⟩
    · have haux : ∀ (u P : Nat), u < P + P → ¬(u < P) → -(P : Int) ≤ (u : Int) - ((P + P : Nat) : Int) ∧
          (u : Int) - ((P + P : Nat) : Int) < (P : Int) := by intro u P hu hge; omega
      rw [h384] at hlt ⊢; exact haux _ _ hlt h
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hpos : (0 : Int) < ((2 ^ 383 : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos 383
  have h384Z : ((2 ^ 384 : Nat) : Int) = 2 * ((2 ^ 383 : Nat) : Int) := by
    rw [h384, Nat.cast_add, two_mul]
  rw [h384Z] at hq
  have haux2 : ∀ (g v P q : Int), -P ≤ v → v < P → (-P ≤ g ∧ g < P) → 0 < P → g - v = 2 * P * q → g = v := by
    intro g v P q h1 h2 h3 h4 h5
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at h5; linarith
  exact haux2 (getS s accPtr 6) val ((2 ^ 383 : Nat) : Int) q hlo hhi hgLoHi hpos hq

/-- Pure exactness predicate for a single reconstructed coordinate `i`. -/
def step3CoordValid (s : State) (sb wPtr k m i : Nat) (v : BitVec 64) : Prop :=
  (getU s (sb + OFF_P_LIMBS) 4 : Int) * v.toInt =
    stridedDotS4 s (sb + OFF_PB0 + 32 * i) (32 * k) wPtr m

/-- Pure predicate asserting `w` passes ALL Step 3 verification checks and produces `v : Fin k → BitVec 64`. -/
def Step3Verified (s : State) (sb wPtr k m : Nat) (v : Fin k → BitVec 64) : Prop :=
  (∃ j, j < m ∧ rdW s (wPtr + 8 * j) ≠ 0#64) ∧
  ((getU s (sb + OFF_P_LIMBS) 4 : Int) ∣ stridedDotS4 s (sb + OFF_PSI_ARR) 32 wPtr m) ∧
  (∀ i : Fin k, step3CoordValid s sb wPtr k m i.val (v i)) ∧
  (∃ i : Fin k, v i ≠ 0#64) ∧
  (∑ i : Fin k, (v i).toInt.natAbs ^ 2) ≤
    (rdW s (sb + OFF_T_SQ)).toNat + (rdW s (sb + OFF_T_SQ + 8)).toNat * 2 ^ 64

/-- Slice decomposition bundle for `step3CheckCode`. -/
structure Step3Slices (image : Image) (base : Nat) : Prop where
  drv : SliceAt image base step3DriverCode
  dot : SliceAt image (base + S3_OFF_DOT) step3DotHelperCode
  nz  : SliceAt image (base + S3_OFF_VEC_NZ) vecNonzeroCode
  mac : SliceAt image (base + S3_OFF_MAC4X1) mac4x1SignedCode
  nsq : SliceAt image (base + S3_OFF_NORMSQ) normSq192LeCode
  abs : SliceAt image (base + S3_OFF_ABS6) abs6LimbCode
  div : SliceAt image (base + S3_OFF_UDIV) udivrem6x4Code

theorem step3Slices_of_slice {image : Image} {base : Nat}
    (h : SliceAt image base step3CheckCode) : Step3Slices image base := by
  have h5 := h.left; have hdiv := h.right
  have h4 := h5.left; have habs := h5.right
  have h3 := h4.left; have hnsq := h4.right
  have h2 := h3.left; have hmac := h3.right
  have h1 := h2.left; have hnz := h2.right
  have hdrv := h1.left; have hdot := h1.right
  exact ⟨hdrv, hdot, hnz, hmac, hnsq, habs, hdiv⟩

-- =====================================================================
-- Section 3: Prologue, Epilogue, Copy-Out & Dot-Product Helper Proofs
-- =====================================================================

/-- Helper 1: Prologue `[0..21] → 22` (`22` steps): saves `ra, s0..s10` at `sb + OFF_S3_SAVE`. -/
theorem s3_prologue {regions : MemoryRegions} {image : Image}
    {base sb wPtr m k outPtr : Nat} {s : State}
    (h : Step3Slices image base)
    (hSaveBuf : BufOk regions image (sb + OFF_S3_SAVE) 12 true)
    (hsbEnd : sb + OFF_VEC_SCRATCH_END < 2 ^ 64)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 wPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 outPtr)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 sb) :
    ∃ s' : State, GuardedRuns regions image s s' 22 22 ∧
      s'.pc = pcAt (base + 22) ∧
      MemOnlyIn s s' (sb + OFF_S3_SAVE) (sb + OFF_S3_SAVE + 96) ∧
      rdW s' (sb + OFF_S3_SAVE + 0) = s.getReg .x1 ∧
      rdW s' (sb + OFF_S3_SAVE + 8) = s.getReg .x8 ∧
      rdW s' (sb + OFF_S3_SAVE + 16) = s.getReg .x9 ∧
      rdW s' (sb + OFF_S3_SAVE + 24) = s.getReg .x18 ∧
      rdW s' (sb + OFF_S3_SAVE + 32) = s.getReg .x19 ∧
      rdW s' (sb + OFF_S3_SAVE + 40) = s.getReg .x20 ∧
      rdW s' (sb + OFF_S3_SAVE + 48) = s.getReg .x21 ∧
      rdW s' (sb + OFF_S3_SAVE + 56) = s.getReg .x22 ∧
      rdW s' (sb + OFF_S3_SAVE + 64) = s.getReg .x23 ∧
      rdW s' (sb + OFF_S3_SAVE + 72) = s.getReg .x24 ∧
      rdW s' (sb + OFF_S3_SAVE + 80) = s.getReg .x25 ∧
      rdW s' (sb + OFF_S3_SAVE + 88) = s.getReg .x26 ∧
      s'.getReg .x8 = BitVec.ofNat 64 wPtr ∧
      s'.getReg .x9 = BitVec.ofNat 64 m ∧
      s'.getReg .x18 = BitVec.ofNat 64 k ∧
      s'.getReg .x19 = BitVec.ofNat 64 outPtr ∧
      s'.getReg .x20 = BitVec.ofNat 64 (sb + OFF_P_LIMBS) ∧
      s'.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT) ∧
      s'.getReg .x27 = BitVec.ofNat 64 sb ∧
      s'.getReg .x2 = s.getReg .x2 ∧ s'.getReg .x3 = s.getReg .x3 ∧ s'.getReg .x4 = s.getReg .x4 := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice h.drv (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice h.drv (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 2) (by decide) hpc2) hpc2 (by decide)
  have hx5_2eq : s2.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S3_VOUT) := by
    rw [hx5_2, hr1 .x27 (by decide), hx27, hx5_1,
        show ((BitVec.ofNat 20 0x46B).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_S3_VOUT by decide,
        bv64_add]
  have hx6_3eq : s3.getReg .x6 = BitVec.ofNat 64 (sb + OFF_S3_SAVE) := by
    rw [hx6_3, hx5_2eq, bv64_add_sext12_nat (by decide)]; congr 1
  have hoth3 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 → s3.getReg r = s.getReg r := fun r hr =>
    (hr3 r hr.2).trans ((hr2 r hr.1).trans (hr1 r hr.1))
  have hm3s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hSA : ∀ j : Nat, j < 12 →
      BitVec.ofNat 64 (sb + OFF_S3_SAVE) + signExtend12 (BitVec.ofNat 12 (8 * j)) =
        BitVec.ofNat 64 (sb + OFF_S3_SAVE + 8 * j) := fun j hj => bv64_add_sext12_nat (by omega)
  obtain ⟨s4, r4, hpc4, hrd4, hoth4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 3) (by decide) hpc3) hpc3 hSaveBuf (i := 0) (by decide)
      (by rw [hx6_3eq, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨s5, r5, hpc5, hrd5, hoth5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 4) (by decide) hpc4) hpc4 hSaveBuf (i := 1) (by decide)
      (by rw [hr4 .x6, hx6_3eq]; exact hSA 1 (by decide))
  obtain ⟨s6, r6, hpc6, hrd6, hoth6, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 5) (by decide) hpc5) hpc5 hSaveBuf (i := 2) (by decide)
      (by rw [hr5 .x6, hr4 .x6, hx6_3eq]; exact hSA 2 (by decide))
  obtain ⟨s7, r7, hpc7, hrd7, hoth7, hr7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 6) (by decide) hpc6) hpc6 hSaveBuf (i := 3) (by decide)
      (by rw [hr6 .x6, hr5 .x6, hr4 .x6, hx6_3eq]; exact hSA 3 (by decide))
  obtain ⟨s8, r8, hpc8, hrd8, hoth8, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 7) (by decide) hpc7) hpc7 hSaveBuf (i := 4) (by decide)
      (by rw [hr7 .x6, hr6 .x6, hr5 .x6, hr4 .x6, hx6_3eq]; exact hSA 4 (by decide))
  obtain ⟨s9, r9, hpc9, hrd9, hoth9, hr9⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 8) (by decide) hpc8) hpc8 hSaveBuf (i := 5) (by decide)
      (by rw [hr8 .x6, hr7 .x6, hr6 .x6, hr5 .x6, hr4 .x6, hx6_3eq]; exact hSA 5 (by decide))
  have hr49 : ∀ r, s9.getReg r = s3.getReg r := fun r =>
    (hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans (hr4 r)))))
  obtain ⟨s10, r10, hpc10, hrd10, hoth10, hr10⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 9) (by decide) hpc9) hpc9 hSaveBuf (i := 6) (by decide)
      (by rw [hr49 .x6, hx6_3eq]; exact hSA 6 (by decide))
  obtain ⟨s11, r11, hpc11, hrd11, hoth11, hr11⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 10) (by decide) hpc10) hpc10 hSaveBuf (i := 7) (by decide)
      (by rw [hr10 .x6, hr49 .x6, hx6_3eq]; exact hSA 7 (by decide))
  obtain ⟨s12, r12, hpc12, hrd12, hoth12, hr12⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 11) (by decide) hpc11) hpc11 hSaveBuf (i := 8) (by decide)
      (by rw [hr11 .x6, hr10 .x6, hr49 .x6, hx6_3eq]; exact hSA 8 (by decide))
  obtain ⟨s13, r13, hpc13, hrd13, hoth13, hr13⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 12) (by decide) hpc12) hpc12 hSaveBuf (i := 9) (by decide)
      (by rw [hr12 .x6, hr11 .x6, hr10 .x6, hr49 .x6, hx6_3eq]; exact hSA 9 (by decide))
  obtain ⟨s14, r14, hpc14, hrd14, hoth14, hr14⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 13) (by decide) hpc13) hpc13 hSaveBuf (i := 10) (by decide)
      (by rw [hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr49 .x6, hx6_3eq]; exact hSA 10 (by decide))
  obtain ⟨s15, r15, hpc15, hrd15, hoth15, hr15⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 14) (by decide) hpc14) hpc14 hSaveBuf (i := 11) (by decide)
      (by rw [hr14 .x6, hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr49 .x6, hx6_3eq]; exact hSA 11 (by decide))
  have hr415 : ∀ r, s15.getReg r = s3.getReg r := fun r =>
    (hr15 r).trans ((hr14 r).trans ((hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans (hr49 r))))))
  obtain ⟨s16, r16, hpc16, hm16, hx8_16, hr16⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 15) (by decide) hpc15) hpc15 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx9_17, hr17⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 16) (by decide) hpc16) hpc16 (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx18_18, hr18⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 17) (by decide) hpc17) hpc17 (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx19_19, hr19⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 18) (by decide) hpc18) hpc18 (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx21_20, hr20⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 19) (by decide) hpc19) hpc19 (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx5_21, hr21⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice h.drv (k := 20) (by decide) hpc20) hpc20 (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx20_22, hr22⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice h.drv (k := 21) (by decide) hpc21) hpc21 (by decide)
  have r1_9 := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have r10_15 := ((((r10.thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15
  have r16_22 := (((((r16.thenDo r17).thenDo r18).thenDo r19).thenDo r20).thenDo r21).thenDo r22
  have hm22_15 : s22.mem = s15.mem := hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16)))))
  have hoth16_22 : ∀ r, r ≠ .x5 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 →
      s22.getReg r = s3.getReg r := fun r hr =>
    (hr22 r hr.2.2.2.2.2.1).trans ((hr21 r hr.1).trans ((hr20 r hr.2.2.2.2.2.2).trans
      ((hr19 r hr.2.2.2.2.1).trans ((hr18 r hr.2.2.2.1).trans ((hr17 r hr.2.2.1).trans
        ((hr16 r hr.2.1).trans (hr415 r)))))))
  have hrd22 : ∀ a, rdW s22 a = rdW s15 a := fun a => by unfold rdW MachineState.getMem; rw [hm22_15]
  have hSavLt : sb + OFF_S3_SAVE + 96 < 2 ^ 64 := by
    unfold OFF_S3_SAVE OFF_STEP3_SCRATCH OFF_VEC_SCRATCH_END at *; omega
  have hmo22 : MemOnlyIn s s22 (sb + OFF_S3_SAVE) (sb + OFF_S3_SAVE + 96) := fun a ha hdisj => by
    rw [hrd22, hoth15 a ha (by omega), hoth14 a ha (by omega), hoth13 a ha (by omega),
        hoth12 a ha (by omega), hoth11 a ha (by omega), hoth10 a ha (by omega),
        hoth9 a ha (by omega), hoth8 a ha (by omega), hoth7 a ha (by omega),
        hoth6 a ha (by omega), hoth5 a ha (by omega), hoth4 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm3s]
  refine ⟨s22, (r1_9.thenDo r10_15).thenDo r16_22, hpc22, hmo22,
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hoth13 _ (by omega) (by omega),
           hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
           hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hrd4, hoth3 .x1 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hoth13 _ (by omega) (by omega),
           hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
           hoth6 _ (by omega) (by omega), hrd5, hr4 .x8, hoth3 .x8 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hoth13 _ (by omega) (by omega),
           hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
           hrd6, hr5 .x9, hr4 .x9, hoth3 .x9 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hoth13 _ (by omega) (by omega),
           hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hrd7, hr6 .x18, hr5 .x18, hr4 .x18, hoth3 .x18 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hoth13 _ (by omega) (by omega),
           hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hrd8, hr7 .x19, hr6 .x19, hr5 .x19, hr4 .x19, hoth3 .x19 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hoth13 _ (by omega) (by omega),
           hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hrd9, hr8 .x20, hr7 .x20, hr6 .x20, hr5 .x20, hr4 .x20, hoth3 .x20 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hoth13 _ (by omega) (by omega),
           hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hrd10, hr49 .x21, hoth3 .x21 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hoth13 _ (by omega) (by omega),
           hoth12 _ (by omega) (by omega), hrd11, hr10 .x22, hr49 .x22, hoth3 .x22 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hoth13 _ (by omega) (by omega),
           hrd12, hr11 .x23, hr10 .x23, hr49 .x23, hoth3 .x23 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hoth14 _ (by omega) (by omega), hrd13, hr12 .x24, hr11 .x24, hr10 .x24, hr49 .x24, hoth3 .x24 (by decide)],
    by rw [hrd22, hoth15 _ (by omega) (by omega), hrd14, hr13 .x25, hr12 .x25, hr11 .x25, hr10 .x25, hr49 .x25, hoth3 .x25 (by decide)],
    by rw [hrd22, hrd15, hr14 .x26, hr13 .x26, hr12 .x26, hr11 .x26, hr10 .x26, hr49 .x26, hoth3 .x26 (by decide)],
    by rw [hr22 .x8 (by decide), hr21 .x8 (by decide), hr20 .x8 (by decide), hr19 .x8 (by decide),
           hr18 .x8 (by decide), hr17 .x8 (by decide), hx8_16, hr415 .x10, hoth3 .x10 (by decide), hx10],
    by rw [hr22 .x9 (by decide), hr21 .x9 (by decide), hr20 .x9 (by decide), hr19 .x9 (by decide),
           hr18 .x9 (by decide), hx9_17, hr16 .x11 (by decide), hr415 .x11, hoth3 .x11 (by decide), hx11],
    by rw [hr22 .x18 (by decide), hr21 .x18 (by decide), hr20 .x18 (by decide), hr19 .x18 (by decide),
           hx18_18, hr17 .x12 (by decide), hr16 .x12 (by decide), hr415 .x12, hoth3 .x12 (by decide), hx12],
    by rw [hr22 .x19 (by decide), hr21 .x19 (by decide), hr20 .x19 (by decide), hx19_19,
           hr18 .x13 (by decide), hr17 .x13 (by decide), hr16 .x13 (by decide), hr415 .x13, hoth3 .x13 (by decide), hx13],
    by rw [hx20_22, hr21 .x27 (by decide), hr20 .x27 (by decide), hr19 .x27 (by decide), hr18 .x27 (by decide),
           hr17 .x27 (by decide), hr16 .x27 (by decide), hr415 .x27, hoth3 .x27 (by decide), hx27, hx5_21,
           show ((BitVec.ofNat 20 0x464).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_P_LIMBS by decide,
           bv64_add],
    by rw [hr22 .x21 (by decide), hr21 .x21 (by decide), hx21_20, hr19 .x5 (by decide), hr18 .x5 (by decide),
           hr17 .x5 (by decide), hr16 .x5 (by decide), hr415 .x5, hr3 .x5 (by decide), hx5_2eq],
    (hoth16_22 .x27 (by decide)).trans ((hoth3 .x27 (by decide)).trans hx27),
    (hoth16_22 .x2 (by decide)).trans (hoth3 .x2 (by decide)),
    (hoth16_22 .x3 (by decide)).trans (hoth3 .x3 (by decide)),
    (hoth16_22 .x4 (by decide)).trans (hoth3 .x4 (by decide))⟩

/-- Helper 2: Epilogue `[100..113] → ret` (`14` steps): restores `ra, s0..s10` and returns `x10` unchanged! -/
theorem s3_epilogue {regions : MemoryRegions} {image : Image}
    {base sb ret : Nat} {s s0 : State}
    (h : Step3Slices image base)
    (hSaveBuf : BufOk regions image (sb + OFF_S3_SAVE) 12 false)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (base + 100))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT))
    (hra0 : s0.getReg .x1 = pcAt ret)
    (hsav_mem : rdW s (sb + OFF_S3_SAVE + 0) = s0.getReg .x1 ∧
      rdW s (sb + OFF_S3_SAVE + 8) = s0.getReg .x8 ∧
      rdW s (sb + OFF_S3_SAVE + 16) = s0.getReg .x9 ∧
      rdW s (sb + OFF_S3_SAVE + 24) = s0.getReg .x18 ∧
      rdW s (sb + OFF_S3_SAVE + 32) = s0.getReg .x19 ∧
      rdW s (sb + OFF_S3_SAVE + 40) = s0.getReg .x20 ∧
      rdW s (sb + OFF_S3_SAVE + 48) = s0.getReg .x21 ∧
      rdW s (sb + OFF_S3_SAVE + 56) = s0.getReg .x22 ∧
      rdW s (sb + OFF_S3_SAVE + 64) = s0.getReg .x23 ∧
      rdW s (sb + OFF_S3_SAVE + 72) = s0.getReg .x24 ∧
      rdW s (sb + OFF_S3_SAVE + 80) = s0.getReg .x25 ∧
      rdW s (sb + OFF_S3_SAVE + 88) = s0.getReg .x26)
    (hx27 : s.getReg .x27 = s0.getReg .x27)
    (hsp : s.getReg .x2 = s0.getReg .x2 ∧ s.getReg .x3 = s0.getReg .x3 ∧ s.getReg .x4 = s0.getReg .x4) :
    ∃ sf : State, GuardedRuns regions image s sf 14 14 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧ sf.getReg .x10 = s.getReg .x10 ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s0.getReg r) := by
  have hSA : ∀ j : Nat, j < 12 →
      BitVec.ofNat 64 (sb + OFF_S3_SAVE) + signExtend12 (BitVec.ofNat 12 (8 * j)) =
        BitVec.ofNat 64 (sb + OFF_S3_SAVE + 8 * j) := fun j hj => bv64_add_sext12_nat (by omega)
  obtain ⟨e1, re1, hpce1, hme1, hx6_1, hre1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 100) (by decide) hpc) hpc (by decide)
  have hx6_1eq : e1.getReg .x6 = BitVec.ofNat 64 (sb + OFF_S3_SAVE) := by
    rw [hx6_1, hx21, bv64_add_sext12_nat (by decide)]; congr 1
  obtain ⟨e2, re2, hpce2, hme2, hx1_2, hre2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 101) (by decide) hpce1) hpce1 hSaveBuf (i := 0) (by decide)
      (by rw [hx6_1eq, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx8_3, hre3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 102) (by decide) hpce2) hpce2 hSaveBuf (i := 1) (by decide)
      (by rw [hre2 .x6 (by decide), hx6_1eq]; exact hSA 1 (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx9_4, hre4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 103) (by decide) hpce3) hpce3 hSaveBuf (i := 2) (by decide)
      (by rw [hre3 .x6 (by decide), hre2 .x6 (by decide), hx6_1eq]; exact hSA 2 (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx18_5, hre5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 104) (by decide) hpce4) hpce4 hSaveBuf (i := 3) (by decide)
      (by rw [hre4 .x6 (by decide), hre3 .x6 (by decide), hre2 .x6 (by decide), hx6_1eq]; exact hSA 3 (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx19_6, hre6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 105) (by decide) hpce5) hpce5 hSaveBuf (i := 4) (by decide)
      (by rw [hre5 .x6 (by decide), hre4 .x6 (by decide), hre3 .x6 (by decide), hre2 .x6 (by decide), hx6_1eq]; exact hSA 4 (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx20_7, hre7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 106) (by decide) hpce6) hpce6 hSaveBuf (i := 5) (by decide)
      (by rw [hre6 .x6 (by decide), hre5 .x6 (by decide), hre4 .x6 (by decide), hre3 .x6 (by decide),
          hre2 .x6 (by decide), hx6_1eq]; exact hSA 5 (by decide)) (by decide)
  have hx6_7 : e7.getReg .x6 = BitVec.ofNat 64 (sb + OFF_S3_SAVE) :=
    (hre7 .x6 (by decide)).trans ((hre6 .x6 (by decide)).trans ((hre5 .x6 (by decide)).trans
      ((hre4 .x6 (by decide)).trans ((hre3 .x6 (by decide)).trans ((hre2 .x6 (by decide)).trans hx6_1eq)))))
  have hm7s : e7.mem = s.mem :=
    hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))
  obtain ⟨e8, re8, hpce8, hme8, hx21_8, hre8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 107) (by decide) hpce7) hpce7 hSaveBuf (i := 6) (by decide)
      (by rw [hx6_7]; exact hSA 6 (by decide)) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx22_9, hre9⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 108) (by decide) hpce8) hpce8 hSaveBuf (i := 7) (by decide)
      (by rw [hre8 .x6 (by decide), hx6_7]; exact hSA 7 (by decide)) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx23_10, hre10⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 109) (by decide) hpce9) hpce9 hSaveBuf (i := 8) (by decide)
      (by rw [hre9 .x6 (by decide), hre8 .x6 (by decide), hx6_7]; exact hSA 8 (by decide)) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx24_11, hre11⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 110) (by decide) hpce10) hpce10 hSaveBuf (i := 9) (by decide)
      (by rw [hre10 .x6 (by decide), hre9 .x6 (by decide), hre8 .x6 (by decide), hx6_7]; exact hSA 9 (by decide)) (by decide)
  obtain ⟨e12, re12, hpce12, hme12, hx25_12, hre12⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 111) (by decide) hpce11) hpce11 hSaveBuf (i := 10) (by decide)
      (by rw [hre11 .x6 (by decide), hre10 .x6 (by decide), hre9 .x6 (by decide), hre8 .x6 (by decide), hx6_7]; exact hSA 10 (by decide)) (by decide)
  obtain ⟨e13, re13, hpce13, hme13, hx26_13, hre13⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 112) (by decide) hpce12) hpce12 hSaveBuf (i := 11) (by decide)
      (by rw [hre12 .x6 (by decide), hre11 .x6 (by decide), hre10 .x6 (by decide), hre9 .x6 (by decide),
          hre8 .x6 (by decide), hx6_7]; exact hSA 11 (by decide)) (by decide)
  have hx1_13 : e13.getReg .x1 = pcAt ret := by
    rw [hre13 .x1 (by decide), hre12 .x1 (by decide), hre11 .x1 (by decide), hre10 .x1 (by decide),
        hre9 .x1 (by decide), hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide),
        hre5 .x1 (by decide), hre4 .x1 (by decide), hre3 .x1 (by decide), hx1_2]
    unfold rdW MachineState.getMem; rw [hme1]; exact hsav_mem.1.trans hra0
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice h.drv (k := 113) (by decide) hpce13) hpce13 hx1_13 hret
  have r17 := (((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7
  have r814 := (((((re8.thenDo re9).thenDo re10).thenDo re11).thenDo re12).thenDo re13).thenDo rf
  have hmf_s : sf.mem = s.mem :=
    hmf.trans (hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans hm7s))))))
  have hoth_all : ∀ r, r ≠ .x1 ∧ r ≠ .x6 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧
      r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 → sf.getReg r = s.getReg r := fun r hr =>
    (hrf r).trans ((hre13 r hr.2.2.2.2.2.2.2.2.2.2.2.2).trans ((hre12 r hr.2.2.2.2.2.2.2.2.2.2.2.1).trans
      ((hre11 r hr.2.2.2.2.2.2.2.2.2.2.1).trans ((hre10 r hr.2.2.2.2.2.2.2.2.2.1).trans
        ((hre9 r hr.2.2.2.2.2.2.2.2.1).trans ((hre8 r hr.2.2.2.2.2.2.2.1).trans
          ((hre7 r hr.2.2.2.2.2.2.1).trans ((hre6 r hr.2.2.2.2.2.1).trans ((hre5 r hr.2.2.2.2.1).trans
            ((hre4 r hr.2.2.2.1).trans ((hre3 r hr.2.2.1).trans ((hre2 r hr.1).trans (hre1 r hr.2.1)))))))))))))
  refine ⟨sf, r17.thenDo r814, hpcf, hmf_s, hoth_all .x10 (by decide), fun r hr => ?_⟩
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getReg_x0, getReg_x0]
  · rw [hrf .x1, hx1_13, hra0]
  · exact (hoth_all .x2 (by decide)).trans hsp.1
  · exact (hoth_all .x3 (by decide)).trans hsp.2.1
  · exact (hoth_all .x4 (by decide)).trans hsp.2.2
  · rw [hrf .x8, hre13 .x8 (by decide), hre12 .x8 (by decide), hre11 .x8 (by decide), hre10 .x8 (by decide),
        hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide),
        hre5 .x8 (by decide), hre4 .x8 (by decide), hx8_3]; unfold rdW MachineState.getMem; rw [hme2, hme1]; exact hsav_mem.2.1
  · rw [hrf .x9, hre13 .x9 (by decide), hre12 .x9 (by decide), hre11 .x9 (by decide), hre10 .x9 (by decide),
        hre9 .x9 (by decide), hre8 .x9 (by decide), hre7 .x9 (by decide), hre6 .x9 (by decide),
        hre5 .x9 (by decide), hx9_4]; unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]; exact hsav_mem.2.2.1
  · rw [hrf .x18, hre13 .x18 (by decide), hre12 .x18 (by decide), hre11 .x18 (by decide), hre10 .x18 (by decide),
        hre9 .x18 (by decide), hre8 .x18 (by decide), hre7 .x18 (by decide), hre6 .x18 (by decide),
        hx18_5]; unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1]; exact hsav_mem.2.2.2.1
  · rw [hrf .x19, hre13 .x19 (by decide), hre12 .x19 (by decide), hre11 .x19 (by decide), hre10 .x19 (by decide),
        hre9 .x19 (by decide), hre8 .x19 (by decide), hre7 .x19 (by decide), hx19_6]
    unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1]; exact hsav_mem.2.2.2.2.1
  · rw [hrf .x20, hre13 .x20 (by decide), hre12 .x20 (by decide), hre11 .x20 (by decide), hre10 .x20 (by decide),
        hre9 .x20 (by decide), hre8 .x20 (by decide), hx20_7]
    unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1]; exact hsav_mem.2.2.2.2.2.1
  · rw [hrf .x21, hre13 .x21 (by decide), hre12 .x21 (by decide), hre11 .x21 (by decide), hre10 .x21 (by decide),
        hre9 .x21 (by decide), hx21_8]; unfold rdW MachineState.getMem; rw [hm7s]; exact hsav_mem.2.2.2.2.2.2.1
  · rw [hrf .x22, hre13 .x22 (by decide), hre12 .x22 (by decide), hre11 .x22 (by decide), hre10 .x22 (by decide),
        hx22_9]; unfold rdW MachineState.getMem; rw [hme8, hm7s]; exact hsav_mem.2.2.2.2.2.2.2.1
  · rw [hrf .x23, hre13 .x23 (by decide), hre12 .x23 (by decide), hre11 .x23 (by decide), hx23_10]
    unfold rdW MachineState.getMem; rw [hme9, hme8, hm7s]; exact hsav_mem.2.2.2.2.2.2.2.2.1
  · rw [hrf .x24, hre13 .x24 (by decide), hre12 .x24 (by decide), hx24_11]
    unfold rdW MachineState.getMem; rw [hme10, hme9, hme8, hm7s]; exact hsav_mem.2.2.2.2.2.2.2.2.2.1
  · rw [hrf .x25, hre13 .x25 (by decide), hx25_12]
    unfold rdW MachineState.getMem; rw [hme11, hme10, hme9, hme8, hm7s]; exact hsav_mem.2.2.2.2.2.2.2.2.2.2.1
  · rw [hrf .x26, hx26_13]
    unfold rdW MachineState.getMem; rw [hme12, hme11, hme10, hme9, hme8, hm7s]; exact hsav_mem.2.2.2.2.2.2.2.2.2.2.2
  · exact (hoth_all .x27 (by decide)).trans hx27

/-- Congruence of `getS` under word-for-word memory agreement on `[ptr, ptr + 8 * L)`. -/
theorem getS_congr {s s' : State} {ptr L : Nat}
    (h : ∀ i, i < L → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    getS s' ptr L = getS s ptr L := by
  dsimp only [getS]
  rw [getU_congr h]

/-- Helper 3: `step3DotHelperCode` exact specification (`≤ 160 * m + 12` cycles).
Zeroes `acc[0..5]` at `sb + OFF_S3_ACC` and computes exact signed 6-limb inner product
`getS sf (sb + OFF_S3_ACC) 6 = stridedDotS4 s xBase stride wPtr m` for ALL `1 ≤ m ≤ 65`! -/
theorem s3_dotHelper_spec {regions : MemoryRegions} {image : Image}
    {base sb wPtr xBase stride m ret : Nat} {s : State}
    (h : Step3Slices image base)
    (hAccBuf : BufOk regions image (sb + OFF_S3_ACC) 6 true)
    (hwBuf : BufOk regions image wPtr m false)
    (hxBuf : ∀ j, j < m → BufOk regions image (xBase + j * stride) 4 false)
    (hdisjAX : ∀ j, j < m → sb + OFF_S3_ACC + 48 ≤ xBase + j * stride ∨ xBase + j * stride + 32 ≤ sb + OFF_S3_ACC)
    (hdisjAW : sb + OFF_S3_ACC + 48 ≤ wPtr ∨ wPtr + 8 * m ≤ sb + OFF_S3_ACC)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hretCall : 0x1000 + 4 * (base + S3_OFF_DOT + 14) < 2 ^ 64)
    (hpc : s.pc = pcAt (base + S3_OFF_DOT))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 wPtr)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 m)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 xBase)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 stride)
    (hx26 : s.getReg .x26 = pcAt ret) :
    ∃ sf : State, GuardedRunsLe regions image s sf (150 * m + 10) (162 * m + 10) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf (sb + OFF_S3_ACC) (sb + OFF_S3_ACC + 48) ∧
      getS sf (sb + OFF_S3_ACC) 6 = stridedDotS4 s xBase stride wPtr m ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x25 → sf.getReg r = s.getReg r) := by
  have hAccLt := hAccBuf.lt_pow64; have hwLt := hwBuf.lt_pow64
  have hpc0 : s.pc = pcAt (base + S3_OFF_DOT + 0) := hpc
  obtain ⟨u0, ru0, hpcu0, hmu0, hx5_0, hru0⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice h.dot (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hx5_0eq : u0.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S3_ACC) := by
    rw [hx5_0, hx21, bv64_add_sext12_nat (by decide)]; congr 1
  have hAA : ∀ j : Nat, j < 6 →
      BitVec.ofNat 64 (sb + OFF_S3_ACC) + signExtend12 (BitVec.ofNat 12 (8 * j)) =
        BitVec.ofNat 64 (sb + OFF_S3_ACC + 8 * j) := fun j hj => bv64_add_sext12_nat (by omega)
  obtain ⟨u1, ru1, hpcu1, hrd1, hoth1, hru1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.dot (k := 1) (by decide) hpcu0) hpcu0 hAccBuf (i := 0) (by decide)
      (by rw [hx5_0eq, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u2, ru2, hpcu2, hrd2, hoth2, hru2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.dot (k := 2) (by decide) hpcu1) hpcu1 hAccBuf (i := 1) (by decide)
      (by rw [hru1 .x5, hx5_0eq]; exact hAA 1 (by decide))
  obtain ⟨u3, ru3, hpcu3, hrd3, hoth3, hru3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.dot (k := 3) (by decide) hpcu2) hpcu2 hAccBuf (i := 2) (by decide)
      (by rw [hru2 .x5, hru1 .x5, hx5_0eq]; exact hAA 2 (by decide))
  obtain ⟨u4, ru4, hpcu4, hrd4, hoth4, hru4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.dot (k := 4) (by decide) hpcu3) hpcu3 hAccBuf (i := 3) (by decide)
      (by rw [hru3 .x5, hru2 .x5, hru1 .x5, hx5_0eq]; exact hAA 3 (by decide))
  obtain ⟨u5, ru5, hpcu5, hrd5, hoth5, hru5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.dot (k := 5) (by decide) hpcu4) hpcu4 hAccBuf (i := 4) (by decide)
      (by rw [hru4 .x5, hru3 .x5, hru2 .x5, hru1 .x5, hx5_0eq]; exact hAA 4 (by decide))
  obtain ⟨u6, ru6, hpcu6, hrd6, hoth6, hru6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice h.dot (k := 6) (by decide) hpcu5) hpcu5 hAccBuf (i := 5) (by decide)
      (by rw [hru5 .x5, hru4 .x5, hru3 .x5, hru2 .x5, hru1 .x5, hx5_0eq]; exact hAA 5 (by decide))
  obtain ⟨u7, ru7, hpcu7, hmu7, hx25_7, hru7⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice h.dot (k := 7) (by decide) hpcu6) hpcu6 (by decide)
  have r07 := ((((((ru0.thenDo ru1).thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7
  have hmo7 : MemOnlyIn s u7 (sb + OFF_S3_ACC) (sb + OFF_S3_ACC + 48) := fun a ha hd => by
    have : rdW u7 a = rdW u6 a := by unfold rdW MachineState.getMem; rw [hmu7]
    rw [this, hoth6 a ha (by omega), hoth5 a ha (by omega), hoth4 a ha (by omega),
        hoth3 a ha (by omega), hoth2 a ha (by omega), hoth1 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmu0]
  have hacc0 : getS u7 (sb + OFF_S3_ACC) 6 = 0 := by
    have hzero : ∀ j, j < 6 → rdW u7 (sb + OFF_S3_ACC + 8 * j) = 0#64 := fun j hj => by
      have : rdW u7 (sb + OFF_S3_ACC + 8 * j) = rdW u6 (sb + OFF_S3_ACC + 8 * j) := by
        unfold rdW MachineState.getMem; rw [hmu7]
      rw [this]; interval_cases j
      · rw [hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
            hoth3 _ (by omega) (by omega), hoth2 _ (by omega) (by omega), hrd1, getReg_x0]
      · rw [hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
            hoth3 _ (by omega) (by omega), hrd2, getReg_x0]
      · rw [hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega), hrd3, getReg_x0]
      · rw [hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hrd4, getReg_x0]
      · rw [hoth6 _ (by omega) (by omega), hrd5, getReg_x0]
      · rw [hrd6, getReg_x0]
    have hgu0 : getU u7 (sb + OFF_S3_ACC) 6 = 0 := by
      have : ∀ L, L ≤ 6 → getU u7 (sb + OFF_S3_ACC) L = 0 := by
        intro L; induction L with
        | zero => intro _; exact getU_zero _ _
        | succ t ih => intro ht; rw [getU_succ, ih (by omega), hzero t (by omega), show (0#64).toNat = 0 from rfl, Nat.zero_mul]
      exact this 6 (le_refl _)
    dsimp only [getS]; rw [hgu0, ite_eq_left_iff.mpr (fun h => absurd (Nat.two_pow_pos 383) h)]; exact Int.ofNat_zero
  have hoth_u7 : ∀ r, r ≠ .x5 ∧ r ≠ .x25 → u7.getReg r = s.getReg r := fun r hr =>
    (hru7 r hr.2).trans ((hru6 r).trans ((hru5 r).trans ((hru4 r).trans ((hru3 r).trans
      ((hru2 r).trans ((hru1 r).trans (hru0 r hr.1)))))))
  -- Loop `j = 0..m`
  let Inv : Nat → State → Prop := fun j st =>
    st.pc = (if j < m then pcAt (base + S3_OFF_DOT + 8) else pcAt (base + S3_OFF_DOT + 17)) ∧
    MemOnlyIn s st (sb + OFF_S3_ACC) (sb + OFF_S3_ACC + 48) ∧
    getS st (sb + OFF_S3_ACC) 6 = stridedDotS4 s xBase stride wPtr j ∧
    st.getReg .x8 = BitVec.ofNat 64 wPtr ∧ st.getReg .x9 = BitVec.ofNat 64 m ∧
    st.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT) ∧
    st.getReg .x22 = BitVec.ofNat 64 (xBase + j * stride) ∧
    st.getReg .x23 = BitVec.ofNat 64 stride ∧ st.getReg .x25 = BitVec.ofNat 64 j ∧
    st.getReg .x26 = pcAt ret ∧
    (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x25 → st.getReg r = s.getReg r)
  obtain ⟨sm, rm, hInvm⟩ :=
    loop_iter_le (regions := regions) (image := image) (Inv := Inv) (cSt := 148) (cCy := 160) m
      (fun j hj st ⟨hpcj, hmoj, hdotj, hx8j, hx9j, hx21j, hx22j, hx23j, hx25j, hx26j, hsavj⟩ => by
        have hpc8 : st.pc = pcAt (base + S3_OFF_DOT + 8) := by simpa only [hj, ↓reduceIte] using hpcj
        obtain ⟨v1, rv1, hpc1, hm1, hx10_1, hr1⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice h.dot (k := 8) (by decide) hpc8) hpc8 (by decide)
        obtain ⟨v2, rv2, hpc2, hm2, hx11_2, hr2⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice h.dot (k := 9) (by decide) hpc1) hpc1 (by decide)
        obtain ⟨v3, rv3, hpc3, hm3, hx5_3, hr3⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice h.dot (k := 10) (by decide) hpc2) hpc2 (by decide)
        obtain ⟨v4, rv4, hpc4, hm4, hx5_4, hr4⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice h.dot (k := 11) (by decide) hpc3) hpc3 (by decide)
        have haddrW : v4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (wPtr + 8 * j) := by
          rw [sext12_zero, BitVec.add_zero, hx5_4, hr3 .x8 (by decide), hr2 .x8 (by decide),
              hr1 .x8 (by decide), hx8j, hx5_3, hr2 .x25 (by decide), hr1 .x25 (by decide), hx25j,
              slli3_eq_mul8 (by omega), bv64_add]
        obtain ⟨v5, rv5, hpc5, hm5, hx12_5, hr5⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice h.dot (k := 12) (by decide) hpc4)
            hpc4 hwBuf (i := j) hj haddrW (by decide)
        have hpcMac : pcAt (base + S3_OFF_DOT + 13) + signExtend21 (relJalOff 13 28) = pcAt (base + S3_OFF_MAC4X1) := by
          have h1 := pcAt_jl (base + S3_OFF_DOT) (a := base + S3_OFF_DOT + 13) (fromIdx := 13) (toIdx := 28) rfl (by decide) (by decide)
          rw [h1]; congr 1
        obtain ⟨v6, rv6, hpc6, hm6, hx1_6, hr6⟩ :=
          step_jal_ex (regions := regions) (fetch_of_slice h.dot (k := 13) (by decide) hpc5) hpc5 hpcMac (by decide)
        have r16 := ((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6
        have hm6st : v6.mem = st.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
        have hoth6 : ∀ r, r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 → v6.getReg r = st.getReg r := fun r hr =>
          (hr6 r hr.1).trans ((hr5 r hr.2.2.2.2).trans ((hr4 r hr.2.1).trans ((hr3 r hr.2.1).trans
            ((hr2 r hr.2.2.2.1).trans (hr1 r hr.2.2.1)))))
        have hwj_eq : v6.getReg .x12 = rdW s (wPtr + 8 * j) := by
          rw [hr6 .x12 (by decide), hx12_5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]
          exact hmoj (wPtr + 8 * j) (by omega) (by omega)
        obtain ⟨v7, rv7, hpc7, hmo7v, hsav7, hmod7⟩ :=
          mac4x1Signed_spec (regions := regions) h.mac hAccBuf (hxBuf j hj) (hdisjAX j hj) hretCall
            hpc6 hx1_6
            (by rw [hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide),
                    hr2 .x10 (by decide), hx10_1, hx21j, bv64_add_sext12_nat (by decide)]; congr 1)
            (by rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide),
                    hx11_2, hr1 .x22 (by decide), hx22j])
            hwj_eq
        have hgetS_v6_acc : getS v6 (sb + OFF_S3_ACC) 6 = stridedDotS4 s xBase stride wPtr j :=
          (getS_congr fun t _ => by unfold rdW MachineState.getMem; rw [hm6st]).trans hdotj
        have hgetS_v6_x : getS v6 (xBase + j * stride) 4 = getS s (xBase + j * stride) 4 :=
          getS_congr fun t ht => by
            unfold rdW MachineState.getMem; rw [hm6st]
            have hxLt := (hxBuf j hj).lt_pow64
            have hdx := hdisjAX j hj
            exact hmoj (xBase + j * stride + 8 * t) (by omega) (by omega)
        rw [hgetS_v6_acc, hgetS_v6_x] at hmod7
        have hbound : (stridedDotS4 s xBase stride wPtr (j + 1)).natAbs < 2 ^ 383 := by
          have hb := (stridedDotS4_abs_le s xBase stride wPtr (j + 1)).trans (Nat.mul_le_mul_right _ (by omega : j + 1 ≤ 65))
          have h383 : 2 ^ 383 = 2 ^ 65 * 2 ^ 318 := by
            rw [show (383 : Nat) = 65 + 318 by decide, Nat.pow_add]
          have h65 : 65 < 2 ^ 65 := by decide
          exact lt_of_le_of_lt hb (by rw [h383]; exact Nat.mul_lt_mul_of_pos_right h65 (Nat.two_pow_pos 318))
        have hdot7 : getS v7 (sb + OFF_S3_ACC) 6 = stridedDotS4 s xBase stride wPtr (j + 1) := by
          have hna : ∀ z : Int, -(z.natAbs : Int) ≤ z ∧ z ≤ (z.natAbs : Int) := fun z => by omega
          have ⟨hlo, hhi⟩ := hna (stridedDotS4 s xBase stride wPtr (j + 1))
          have hltI : ((stridedDotS4 s xBase stride wPtr (j + 1)).natAbs : Int) < ((2 ^ 383 : Nat) : Int) :=
            Int.ofNat_lt.mpr hbound
          exact getS6_eq_of_mod384 (by linarith) (by linarith) hmod7
        obtain ⟨v8, rv8, hpc8', hm8, hx22_8, hr8⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice h.dot (k := 14) (by decide) hpc7) hpc7 (by decide)
        obtain ⟨v9, rv9, hpc9, hm9, hx25_9, hr9⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice h.dot (k := 15) (by decide) hpc8') hpc8' (by decide)
        have hmo9 : MemOnlyIn s v9 (sb + OFF_S3_ACC) (sb + OFF_S3_ACC + 48) :=
          hmoj.trans ((MemOnlyIn.of_mem_eq hm6st _ _).trans (hmo7v.trans (MemOnlyIn.of_mem_eq (hm9.trans hm8) _ _)))
        have hdot9 : getS v9 (sb + OFF_S3_ACC) 6 = stridedDotS4 s xBase stride wPtr (j + 1) :=
          (getS_congr fun t _ => by unfold rdW MachineState.getMem; rw [hm9, hm8]).trans hdot7
        have hx22_9eq : v9.getReg .x22 = BitVec.ofNat 64 (xBase + (j + 1) * stride) := by
          rw [hr9 .x22 (by decide), hx22_8, hsav7 .x22 (by decide), hoth6 .x22 (by decide), hx22j,
              hsav7 .x23 (by decide), hoth6 .x23 (by decide), hx23j, bv64_add]
          congr 1; ring
        have hx25_9eq : v9.getReg .x25 = BitVec.ofNat 64 (j + 1) := by
          rw [hx25_9, hr8 .x25 (by decide), hsav7 .x25 (by decide), hoth6 .x25 (by decide), hx25j,
              bv64_add_sext12_nat (by decide)]
        have hx9_9 : v9.getReg .x9 = BitVec.ofNat 64 m :=
          (hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hsav7 .x9 (by decide)).trans ((hoth6 .x9 (by decide)).trans hx9j)))
        have hsav9 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x25 → v9.getReg r = s.getReg r := fun r hr h1 h22 h25 =>
          (hr9 r h25).trans ((hr8 r h22).trans ((hsav7 r hr).trans ((hoth6 r ⟨h1, by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl <;> decide⟩).trans (hsavj r hr h1 h22 h25))))
        have rAll := ((GuardedRunsLe.of_exact r16).thenDo rv7).thenDo (GuardedRunsLe.of_exact (rv8.thenDo rv9))
        by_cases hnext : j + 1 < m
        · obtain ⟨v10, rv10, hpc10, hm10, hr10⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice h.dot (k := 16) (by decide) hpc9) hpc9
              (by rw [hx25_9eq, hx9_9, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hnext)
              (pcAt_br (base + S3_OFF_DOT) (by omega) (by decide) (by decide))
          refine ⟨v10, (rAll.thenDo (GuardedRunsLe.of_exact rv10)).mono (by decide) (by decide),
            by simp only [hnext, ↓reduceIte]; exact hpc10,
            hmo9.trans (MemOnlyIn.of_mem_eq hm10 _ _),
            (getS_congr fun t _ => by unfold rdW MachineState.getMem; rw [hm10]).trans hdot9,
            (hr10 .x8).trans ((hsav9 .x8 (by decide) (by decide) (by decide) (by decide)).trans hx8),
            (hr10 .x9).trans hx9_9,
            (hr10 .x21).trans ((hsav9 .x21 (by decide) (by decide) (by decide) (by decide)).trans hx21),
            (hr10 .x22).trans hx22_9eq,
            (hr10 .x23).trans ((hsav9 .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23),
            (hr10 .x25).trans hx25_9eq,
            (hr10 .x26).trans ((hsav9 .x26 (by decide) (by decide) (by decide) (by decide)).trans hx26),
            fun r hr h1 h22 h25 => (hr10 r).trans (hsav9 r hr h1 h22 h25)⟩
        · obtain ⟨v10, rv10, hpc10, hm10, hr10⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice h.dot (k := 16) (by decide) hpc9) hpc9
              (by rw [hx25_9eq, hx9_9, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          refine ⟨v10, (rAll.thenDo (GuardedRunsLe.of_exact rv10)).mono (by decide) (by decide),
            by simp only [hnext, ↓reduceIte]; exact hpc10,
            hmo9.trans (MemOnlyIn.of_mem_eq hm10 _ _),
            (getS_congr fun t _ => by unfold rdW MachineState.getMem; rw [hm10]).trans hdot9,
            (hr10 .x8).trans ((hsav9 .x8 (by decide) (by decide) (by decide) (by decide)).trans hx8),
            (hr10 .x9).trans hx9_9,
            (hr10 .x21).trans ((hsav9 .x21 (by decide) (by decide) (by decide) (by decide)).trans hx21),
            (hr10 .x22).trans hx22_9eq,
            (hr10 .x23).trans ((hsav9 .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23),
            (hr10 .x25).trans hx25_9eq,
            (hr10 .x26).trans ((hsav9 .x26 (by decide) (by decide) (by decide) (by decide)).trans hx26),
            fun r hr h1 h22 h25 => (hr10 r).trans (hsav9 r hr h1 h22 h25)⟩)
      ⟨by simp only [show 0 < m by omega, ↓reduceIte]; exact hpcu7, hmo7, hacc0,
       (hoth_u7 .x8 (by decide)).trans hx8, (hoth_u7 .x9 (by decide)).trans hx9,
       (hoth_u7 .x21 (by decide)).trans hx21,
       by rw [hoth_u7 .x22 (by decide), hx22, Nat.zero_mul, Nat.add_zero],
       (hoth_u7 .x23 (by decide)).trans hx23, by rw [hx25_7, sext12_zero],
       (hoth_u7 .x26 (by decide)).trans hx26,
       fun r hr _ _ h25 => hoth_u7 r ⟨by
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl | rfl | rfl <;> decide, h25⟩⟩
  rcases hInvm with ⟨hpcm, hmom, hdotm, _, _, _, _, _, _, hx26m, hsavm⟩
  have hpc17 : sm.pc = pcAt (base + S3_OFF_DOT + 17) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcm
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_jalr_x0_ex (regions := regions) (fetch_of_slice h.dot (k := 17) (by decide) hpc17) hpc17
      (by rw [hx26m, pc_ret_val hret])
  refine ⟨sf, (((GuardedRunsLe.of_exact r07).thenDo rm).thenDo (GuardedRunsLe.of_exact rf)).mono
      (by omega) (by omega),
    hpcf, hmom.trans (MemOnlyIn.of_mem_eq hmf _ _),
    (getS_congr fun t _ => by unfold rdW MachineState.getMem; rw [hmf]).trans hdotm,
    fun r hr h1 h22 h25 => (hrf r).trans (hsavm r hr h1 h22 h25)⟩

end Submission.Tower
