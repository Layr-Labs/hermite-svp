import Submission.Compressor.Common.BigIntLeaf
import Submission.Compressor.Common.BigIntMul
import Submission.Compressor.Primal.CompRoundHelpers

/-!
# Shared Relocatable Division-Free High/Low-Split `comp_round_tri` Kernel

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`
via `SliceAt image base compRoundTriCode`. Zero hardcoded addresses or PCs.

Reused identically by:
- **Project 1 (Primal Basis Compression)**
- **Project 2 (Dual Compression — Mode A & Mode B)**

## Calling Convention
- Input: `x10 (a0) = desc_ptr` (13-dword descriptor satisfying `CompRoundMem.DescMatches`),
  `x1 (ra) = pcAt ret`.
- Preserves ALL `IsCalleeSaved` (`x1, x8, x9, x18..x27`), saving/restoring in `scratch_ptr[0..12]`
  (with `s1 = x9` restored last).
- Memory framing: modifies ONLY `CompRoundMem.ModRange c m` (`z_ptr` and `scratch_ptr`).
- Output: `∀ i < k, ∀ j < k, getS s' (m.zEntry c i j) c.L_Z = compRoundZRef c d u_hi u_lo i j`.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common
open Matrix

-- =====================================================================
-- Section 1: Code Definition (`compRoundMainCode` + `compRoundTriCode`)
-- =====================================================================

/-- Sub-routine entry offsets within `compRoundTriCode`. -/
def compRoundOffZero    : Nat := 190
def compRoundOffAdd     : Nat := 198
def compRoundOffSub     : Nat := 217
def compRoundOffMulS    : Nat := 236
def compRoundOffSignExt : Nat := 327
def compRoundOffRShift  : Nat := 344

/-- Main control body of `comp_round_tri` (190 instructions). -/
def crPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (BitVec.ofNat 12 96))                                  -- 0:   x5 = scratch_ptr
  , .base (.SD   .x5  .x1  (BitVec.ofNat 12 0))                                   -- 1:   save ra
  , .base (.SD   .x5  .x8  (BitVec.ofNat 12 8))                                   -- 2:   save s0
  , .base (.SD   .x5  .x9  (BitVec.ofNat 12 16))                                  -- 3:   save s1
  , .base (.SD   .x5  .x18 (BitVec.ofNat 12 24))                                  -- 4:   save s2
  , .base (.SD   .x5  .x19 (BitVec.ofNat 12 32))                                  -- 5:   save s3
  , .base (.SD   .x5  .x20 (BitVec.ofNat 12 40))                                  -- 6:   save s4
  , .base (.SD   .x5  .x21 (BitVec.ofNat 12 48))                                  -- 7:   save s5
  , .base (.SD   .x5  .x22 (BitVec.ofNat 12 56))                                  -- 8:   save s6
  , .base (.SD   .x5  .x23 (BitVec.ofNat 12 64))                                  -- 9:   save s7
  , .base (.SD   .x5  .x24 (BitVec.ofNat 12 72))                                  -- 10:  save s8
  , .base (.SD   .x5  .x25 (BitVec.ofNat 12 80))                                  -- 11:  save s9
  , .base (.SD   .x5  .x26 (BitVec.ofNat 12 88))                                  -- 12:  save s10
  , .base (.SD   .x5  .x27 (BitVec.ofNat 12 96))                                  -- 13:  save s11
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))                                       -- 14:  s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0 : BitVec 12))                                       -- 15:  s1 = scratch_ptr
  , .base (.LD   .x18 .x8  (BitVec.ofNat 12 0))                                   -- 16:  s2 = k
  , .base (.LD   .x19 .x8  (BitVec.ofNat 12 8))                                   -- 17:  s3 = L_Z
  , .base (.LD   .x20 .x8  (BitVec.ofNat 12 16))                                  -- 18:  s4 = L_res
  , .base (.ADD  .x21 .x19 .x20)                                                  -- 19:  s5 = L_u0
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 24))                                  -- 20:  x6 = L_mu_hi
  , .base (.ADDI .x22 .x21 (0 : BitVec 12))                                       -- 21:  s6 = L_u0
  , .base (.BGEU .x22 .x6  (relBranchOff 22 24))                                  -- 22:  if L_u0 >= L_mu_hi skip
  , .base (.ADDI .x22 .x6  (0 : BitVec 12))                                       -- 23:  s6 = L_mu_hi
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 40))                                  -- 24:  x6 = L_mu_lo
  , .base (.ADDI .x23 .x20 (0 : BitVec 12))                                       -- 25:  s7 = L_res
  , .base (.BGEU .x23 .x6  (relBranchOff 26 28))                                  -- 26:  if L_res >= L_mu_lo skip
  , .base (.ADDI .x23 .x6  (0 : BitVec 12))                                       -- 27:  s7 = L_mu_lo
  , .base (.ADDI .x27 .x9  (BitVec.ofNat 12 168))                                 -- 28:  s11 = scratch + 8*21
  , .base (.MUL  .x5  .x18 .x23)                                                  -- 29:  k * L_mul_lo
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 30:  8*(k * L_mul_lo)
  , .base (.ADD  .x5  .x27 .x5)                                                   -- 31:  tmpA_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 104))                                 -- 32:  scratch[13] = tmpA_ptr
  , .base (.SLLI .x6  .x22 (3#6))                                                 -- 33:  8*L_mul_hi
  , .base (.ADD  .x5  .x5  .x6)                                                   -- 34:  tmpB_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 112))                                 -- 35:  scratch[14] = tmpB_ptr
  , .base (.ADDI .x7  .x22 (0 : BitVec 12))                                       -- 36:  x7 = L_mul_hi
  , .base (.BGEU .x7  .x23 (relBranchOff 37 39))                                  -- 37:  if L_mul_hi >= L_mul_lo skip
  , .base (.ADDI .x7  .x23 (0 : BitVec 12))                                       -- 38:  x7 = L_mul_lo
  , .base (.SLLI .x7  .x7  (3#6))                                                 -- 39:  8*max(L_mul_hi, L_mul_lo)
  , .base (.ADD  .x5  .x5  .x7)                                                   -- 40:  prod_hi_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 120))                                 -- 41:  scratch[15] = prod_hi_ptr
  , .base (.SLLI .x6  .x22 (4#6))                                                 -- 42:  16*L_mul_hi
  , .base (.ADD  .x5  .x5  .x6)                                                   -- 43:  u0_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 128))                                 -- 44:  scratch[16] = u0_ptr
  , .base (.SLLI .x6  .x21 (3#6))                                                 -- 45:  8*L_u0
  , .base (.ADD  .x5  .x5  .x6)                                                   -- 46:  acc_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 136))                                 -- 47:  scratch[17] = acc_ptr
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 56))                                  -- 48:  L_acc
  , .base (.SLLI .x7  .x7  (3#6))                                                 -- 49:  8*L_acc
  , .base (.ADD  .x5  .x5  .x7)                                                   -- 50:  prod_lo_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 144))                                 -- 51:  scratch[18] = prod_lo_ptr
  , .base (.ADD  .x5  .x5  .x7)                                                   -- 52:  corr_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 152))                                 -- 53:  scratch[19] = corr_ptr
  , .base (.ADD  .x5  .x5  .x6)                                                   -- 54:  u_cur_ptr
  , .base (.SD   .x9  .x5  (BitVec.ofNat 12 160))                                 -- 55:  scratch[20] = u_cur_ptr
  ]
theorem crPrologueCode_length : crPrologueCode.length = 56 := rfl
theorem crPrologueCode_encodable : crPrologueCode.all isEncodable = true := by decide

def crRowInitCode : List Instruction :=
  [ .base (.ADDI .x24 .x0  (0 : BitVec 12))                                       -- 56:  i = 0
  , .base (.BGEU .x24 .x18 (relBranchOff 57 176))                                 -- 57:  if i >= k goto epilogue
  , .base (.ADDI .x25 .x0  (0 : BitVec 12))                                       -- 58:  j = 0
  , .base (.BGEU .x25 .x24 (relBranchOff 59 70))                                  -- 59:  if j >= i goto diag
  , .base (.MUL  .x5  .x24 .x18)                                                  -- 60:  i * k
  , .base (.ADD  .x5  .x5  .x25)                                                  -- 61:  i * k + j
  , .base (.MUL  .x5  .x5  .x19)                                                  -- 62:  (i * k + j) * L_Z
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 63:  8*((i*k+j)*L_Z)
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 88))                                  -- 64:  z_ptr
  , .base (.ADD  .x10 .x6  .x5)                                                   -- 65:  zEntry(i, j)
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))                                       -- 66:  L_Z
  , .base (.JAL  .x1  (relJalOff 67 compRoundOffZero))                            -- 67:  biZero(zEntry(i,j), L_Z)
  , .base (.ADDI .x25 .x25 (1 : BitVec 12))                                       -- 68:  j++
  , .base (.JAL  .x0  (relJalOff 69 59))                                          -- 69:  goto 59
  , .base (.MUL  .x5  .x24 .x21)                                                  -- 70:  i * L_u0
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 71:  8*(i * L_u0)
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 64))                                  -- 72:  d_ptr
  , .base (.ADD  .x11 .x6  .x5)                                                   -- 73:  dEntry(i)
  , .base (.MUL  .x5  .x24 .x18)                                                  -- 74:  i * k
  , .base (.ADD  .x5  .x5  .x24)                                                  -- 75:  i * k + i
  , .base (.MUL  .x5  .x5  .x19)                                                  -- 76:  (i * k + i) * L_Z
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 77:  byte off
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 88))                                  -- 78:  z_ptr
  , .base (.ADD  .x10 .x6  .x5)                                                   -- 79:  zEntry(i, i)
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))                                       -- 80:  L_res
  , .base (.ADDI .x13 .x19 (0 : BitVec 12))                                       -- 81:  L_Z
  , .base (.JAL  .x1  (relJalOff 82 compRoundOffRShift))                          -- 82:  Z[i,i] = roundShift(d[i], L_res, L_Z)
  , .base (.MUL  .x5  .x24 .x23)                                                  -- 83:  i * L_mul_lo
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 84:  byte off
  , .base (.ADD  .x10 .x27 .x5)                                                   -- 85:  eNegEntry(i)
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                                       -- 86:  L_mul_lo
  , .base (.JAL  .x1  (relJalOff 87 compRoundOffSignExt))                         -- 87:  e_neg[i] = signExt(d[i], L_res, L_mul_lo)
  , .base (.ADDI .x25 .x24 (1 : BitVec 12))                                       -- 88:  j = i + 1
  , .base (.BGEU .x25 .x18 (relBranchOff 89 174))                                 -- 89:  if j >= k goto next_i
  ]
theorem crRowInitCode_length : crRowInitCode.length = 34 := rfl
theorem crRowInitCode_encodable : crRowInitCode.all isEncodable = true := by decide

def crU0Code : List Instruction :=
  [ .base (.LD   .x10 .x9  (BitVec.ofNat 12 104))                                 -- 90:  tmpA_ptr
  , .base (.MUL  .x5  .x24 .x21)                                                  -- 91:  i * L_u0
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 92:  byte off
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 64))                                  -- 93:  d_ptr
  , .base (.ADD  .x11 .x6  .x5)                                                   -- 94:  dEntry(i)
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                       -- 95:  L_u0
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))                                       -- 96:  L_mul_hi
  , .base (.JAL  .x1  (relJalOff 97 compRoundOffSignExt))                         -- 97:  tmpA = signExt(d[i], L_u0, L_mul_hi)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 112))                                 -- 98:  tmpB_ptr
  , .base (.MUL  .x5  .x24 .x18)                                                  -- 99:  i * k
  , .base (.ADD  .x5  .x5  .x25)                                                  -- 100: i * k + j
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 24))                                  -- 101: L_mu_hi
  , .base (.MUL  .x5  .x5  .x12)                                                  -- 102: (i * k + j) * L_mu_hi
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 103: byte off
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 72))                                  -- 104: u_hi_ptr
  , .base (.ADD  .x11 .x6  .x5)                                                   -- 105: uHiEntry(i, j)
  , .base (.JAL  .x1  (relJalOff 106 compRoundOffSignExt))                        -- 106: tmpB = signExt(U_hi[i,j], L_mu_hi, L_mul_hi)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 120))                                 -- 107: prod_hi_ptr
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 104))                                 -- 108: tmpA_ptr
  , .base (.LD   .x12 .x9  (BitVec.ofNat 12 112))                                 -- 109: tmpB_ptr
  , .base (.JAL  .x1  (relJalOff 110 compRoundOffMulS))                           -- 110: prod_hi = biMulS(tmpA, tmpB, L_mul_hi)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 128))                                 -- 111: u0_ptr
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 120))                                 -- 112: prod_hi_ptr
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 32))                                  -- 113: w_hi
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))                                       -- 114: L_u0
  , .base (.JAL  .x1  (relJalOff 115 compRoundOffRShift))                         -- 115: u0 = roundShift(prod_hi, w_hi, L_u0)
  ]
theorem crU0Code_length : crU0Code.length = 26 := rfl
theorem crU0Code_encodable : crU0Code.all isEncodable = true := by decide

def crMacCode : List Instruction :=
  [ .base (.LD   .x10 .x9  (BitVec.ofNat 12 136))                                 -- 116: acc_ptr
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 56))                                  -- 117: L_acc
  , .base (.JAL  .x1  (relJalOff 118 compRoundOffZero))                           -- 118: biZero(acc, L_acc)
  , .base (.ADDI .x26 .x24 (0 : BitVec 12))                                       -- 119: l = i
  , .base (.BGEU .x26 .x25 (relBranchOff 120 148))                                -- 120: if l >= j goto combine
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 112))                                 -- 121: tmpB_ptr
  , .base (.MUL  .x5  .x26 .x18)                                                  -- 122: l * k
  , .base (.ADD  .x5  .x5  .x25)                                                  -- 123: l * k + j
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 40))                                  -- 124: L_mu_lo
  , .base (.MUL  .x5  .x5  .x12)                                                  -- 125: (l * k + j) * L_mu_lo
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 126: byte off
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 80))                                  -- 127: u_lo_ptr
  , .base (.ADD  .x11 .x6  .x5)                                                   -- 128: uLoEntry(l, j)
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                                       -- 129: L_mul_lo
  , .base (.JAL  .x1  (relJalOff 130 compRoundOffSignExt))                        -- 130: tmpB = signExt(U_lo[l,j], L_mu_lo, L_mul_lo)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 144))                                 -- 131: prod_lo_ptr
  , .base (.MUL  .x5  .x26 .x23)                                                  -- 132: l * L_mul_lo
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 133: byte off
  , .base (.ADD  .x11 .x27 .x5)                                                   -- 134: eNegEntry(l)
  , .base (.LD   .x12 .x9  (BitVec.ofNat 12 112))                                 -- 135: tmpB_ptr
  , .base (.JAL  .x1  (relJalOff 136 compRoundOffMulS))                           -- 136: prod_lo = biMulS(eNeg[l], tmpB, L_mul_lo)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 144))                                 -- 137: prod_lo_ptr
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                       -- 138: prod_lo_ptr (in-place)
  , .base (.SLLI .x12 .x23 (1#6))                                                 -- 139: 2 * L_mul_lo
  , .base (.LD   .x13 .x8  (BitVec.ofNat 12 56))                                  -- 140: L_acc
  , .base (.JAL  .x1  (relJalOff 141 compRoundOffSignExt))                        -- 141: prod_lo = signExt(prod_lo, 2*L_mul_lo, L_acc)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 136))                                 -- 142: acc_ptr
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                       -- 143: acc_ptr (in-place)
  , .base (.LD   .x12 .x9  (BitVec.ofNat 12 144))                                 -- 144: prod_lo_ptr
  , .base (.JAL  .x1  (relJalOff 145 compRoundOffAdd))                            -- 145: acc += prod_lo (L_acc limbs)
  , .base (.ADDI .x26 .x26 (1 : BitVec 12))                                       -- 146: l++
  , .base (.JAL  .x0  (relJalOff 147 120))                                        -- 147: goto 120
  ]
theorem crMacCode_length : crMacCode.length = 32 := rfl
theorem crMacCode_encodable : crMacCode.all isEncodable = true := by decide

def crCombineCode : List Instruction :=
  [ .base (.LD   .x10 .x9  (BitVec.ofNat 12 152))                                 -- 148: corr_ptr
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 136))                                 -- 149: acc_ptr
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 48))                                  -- 150: w_lo
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))                                       -- 151: L_u0
  , .base (.JAL  .x1  (relJalOff 152 compRoundOffRShift))                         -- 152: corr = roundShift(acc, w_lo, L_u0)
  , .base (.LD   .x10 .x9  (BitVec.ofNat 12 160))                                 -- 153: u_cur_ptr
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 128))                                 -- 154: u0_ptr
  , .base (.LD   .x12 .x9  (BitVec.ofNat 12 152))                                 -- 155: corr_ptr
  , .base (.JAL  .x1  (relJalOff 156 compRoundOffSub))                            -- 156: u_cur = u0 - corr (L_u0 limbs)
  , .base (.MUL  .x5  .x24 .x18)                                                  -- 157: i * k
  , .base (.ADD  .x5  .x5  .x25)                                                  -- 158: i * k + j
  , .base (.MUL  .x5  .x5  .x19)                                                  -- 159: (i * k + j) * L_Z
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 160: byte off
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 88))                                  -- 161: z_ptr
  , .base (.ADD  .x10 .x6  .x5)                                                   -- 162: zEntry(i, j)
  , .base (.LD   .x11 .x9  (BitVec.ofNat 12 160))                                 -- 163: u_cur_ptr
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))                                       -- 164: L_res
  , .base (.ADDI .x13 .x19 (0 : BitVec 12))                                       -- 165: L_Z
  , .base (.JAL  .x1  (relJalOff 166 compRoundOffRShift))                         -- 166: Z[i,j] = roundShift(u_cur, L_res, L_Z)
  , .base (.MUL  .x5  .x25 .x23)                                                  -- 167: j * L_mul_lo
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 168: byte off
  , .base (.ADD  .x10 .x27 .x5)                                                   -- 169: eNegEntry(j)
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                                       -- 170: L_mul_lo
  , .base (.JAL  .x1  (relJalOff 171 compRoundOffSignExt))                        -- 171: e_neg[j] = signExt(u_cur, L_res, L_mul_lo)
  , .base (.ADDI .x25 .x25 (1 : BitVec 12))                                       -- 172: j++
  , .base (.JAL  .x0  (relJalOff 173 89))                                         -- 173: goto 89 (j_loop)
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))                                       -- 174: i++
  , .base (.JAL  .x0  (relJalOff 175 57))                                         -- 175: goto 57 (i_loop)
  ]
theorem crCombineCode_length : crCombineCode.length = 28 := rfl
theorem crCombineCode_encodable : crCombineCode.all isEncodable = true := by decide

def crEpilogueCode : List Instruction :=
  [ .base (.LD   .x1  .x9  (BitVec.ofNat 12 0))                                   -- 176: restore ra
  , .base (.LD   .x8  .x9  (BitVec.ofNat 12 8))                                   -- 177: restore s0
  , .base (.LD   .x18 .x9  (BitVec.ofNat 12 24))                                  -- 178: restore s2
  , .base (.LD   .x19 .x9  (BitVec.ofNat 12 32))                                  -- 179: restore s3
  , .base (.LD   .x20 .x9  (BitVec.ofNat 12 40))                                  -- 180: restore s4
  , .base (.LD   .x21 .x9  (BitVec.ofNat 12 48))                                  -- 181: restore s5
  , .base (.LD   .x22 .x9  (BitVec.ofNat 12 56))                                  -- 182: restore s6
  , .base (.LD   .x23 .x9  (BitVec.ofNat 12 64))                                  -- 183: restore s7
  , .base (.LD   .x24 .x9  (BitVec.ofNat 12 72))                                  -- 184: restore s8
  , .base (.LD   .x25 .x9  (BitVec.ofNat 12 80))                                  -- 185: restore s9
  , .base (.LD   .x26 .x9  (BitVec.ofNat 12 88))                                  -- 186: restore s10
  , .base (.LD   .x27 .x9  (BitVec.ofNat 12 96))                                  -- 187: restore s11
  , .base (.LD   .x9  .x9  (BitVec.ofNat 12 16))                                  -- 188: restore s1 LAST
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                                       -- 189: ret
  ]
theorem crEpilogueCode_length : crEpilogueCode.length = 14 := rfl
theorem crEpilogueCode_encodable : crEpilogueCode.all isEncodable = true := by decide

/-- Main control body of `comp_round_tri` (190 instructions). -/
def compRoundMainCode : List Instruction :=
  crPrologueCode ++ crRowInitCode ++ crU0Code ++ crMacCode ++ crCombineCode ++ crEpilogueCode

/-- Self-contained, 100% relocatable High/Low-split `comp_round_tri` RV64IM kernel (365 instrs). -/
def compRoundTriCode : List Instruction :=
  compRoundMainCode ++ biZeroCode ++ biAddCode ++ biSubCode ++ biMulSCode ++
  biSignExtCode ++ biRoundShiftWordsCode

private theorem biZeroCode_len : biZeroCode.length = 8 := rfl
private theorem biAddCode_len : biAddCode.length = 19 := rfl
private theorem biSubCode_len : biSubCode.length = 19 := rfl
private theorem biMulSCode_len : biMulSCode.length = 91 := by
  unfold biMulSCode biMulUCore biSubHiIfNegCode; decide
private theorem biSignExtCode_len : biSignExtCode.length = 17 := rfl
private theorem biRoundShiftWordsCode_len : biRoundShiftWordsCode.length = 21 := rfl

theorem compRoundMainCode_length : compRoundMainCode.length = 190 := by
  simp only [compRoundMainCode, List.length_append, crPrologueCode_length, crRowInitCode_length,
    crU0Code_length, crMacCode_length, crCombineCode_length, crEpilogueCode_length]

theorem compRoundTriCode_length : compRoundTriCode.length = 365 := by
  simp only [compRoundTriCode, List.length_append, compRoundMainCode_length, biZeroCode_len,
    biAddCode_len, biSubCode_len, biMulSCode_len, biSignExtCode_len, biRoundShiftWordsCode_len]

theorem compRoundTriCode_encodable : compRoundTriCode.all isEncodable = true := by
  simp only [compRoundTriCode, compRoundMainCode, List.all_append, Bool.and_eq_true,
    crPrologueCode_encodable, crRowInitCode_encodable, crU0Code_encodable, crMacCode_encodable,
    crCombineCode_encodable, crEpilogueCode_encodable, biZeroCode_encodable, biAddCode_encodable,
    biSubCode_encodable, biMulSCode_encodable, biSignExtCode_encodable,
    biRoundShiftWordsCode_encodable, and_self]

-- =====================================================================
-- Section 2: Overflow-Freedom Spec, Context, and Persistent Invariant
-- =====================================================================

/-- Exact limb-fit (overflow-freedom) conditions for `compRoundTriCode`. -/
structure CompRoundFit (c : CompRoundCfg) (d_tilde : Nat → Int)
    (u_hi u_lo : Nat → Nat → Int) : Prop where
  hdiag_z : ∀ i < c.k,
    -(2 ^ (64 * c.L_Z - 1) : Int) ≤ roundShiftWords (d_tilde i) c.L_res ∧
    roundShiftWords (d_tilde i) c.L_res < (2 ^ (64 * c.L_Z - 1) : Int)
  hu0 : ∀ i < c.k, ∀ j < c.k, i < j →
    -(2 ^ (64 * c.L_u0 - 1) : Int) ≤ roundShiftWords (d_tilde i * u_hi i j) c.w_hi ∧
    roundShiftWords (d_tilde i * u_hi i j) c.w_hi < (2 ^ (64 * c.L_u0 - 1) : Int)
  hacc : ∀ i < c.k, ∀ j < c.k, i < j → ∀ m, i ≤ m → m ≤ j →
    -(2 ^ (64 * c.L_acc - 1) : Int) ≤
      (∑ l ∈ Finset.Ico i m, (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i j).2 l * u_lo l j) ∧
    (∑ l ∈ Finset.Ico i m, (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i j).2 l * u_lo l j) <
      (2 ^ (64 * c.L_acc - 1) : Int)
  hcorr : ∀ i < c.k, ∀ j < c.k, i < j →
    -(2 ^ (64 * c.L_u0 - 1) : Int) ≤
      roundShiftWords (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i j).2 l * u_lo l j) c.w_lo ∧
    roundShiftWords (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i j).2 l * u_lo l j) c.w_lo <
      (2 ^ (64 * c.L_u0 - 1) : Int)
  hucur : ∀ i < c.k, ∀ j < c.k, i < j →
    -(2 ^ (64 * c.L_u0 - 1) : Int) ≤
      (roundShiftWords (d_tilde i * u_hi i j) c.w_hi -
       roundShiftWords (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i j).2 l * u_lo l j) c.w_lo) ∧
    (roundShiftWords (d_tilde i * u_hi i j) c.w_hi -
     roundShiftWords (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i j).2 l * u_lo l j) c.w_lo) <
      (2 ^ (64 * c.L_u0 - 1) : Int) ∧
    -(2 ^ (64 * c.L_Z - 1) : Int) ≤
      roundShiftWords (roundShiftWords (d_tilde i * u_hi i j) c.w_hi -
        roundShiftWords (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i j).2 l * u_lo l j) c.w_lo) c.L_res ∧
    roundShiftWords (roundShiftWords (d_tilde i * u_hi i j) c.w_hi -
      roundShiftWords (∑ l ∈ Finset.Ico i j, (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i j).2 l * u_lo l j) c.w_lo) c.L_res <
      (2 ^ (64 * c.L_Z - 1) : Int)

/-- Explicit worst-case cycle budget per row/matrix call (polynomial in `k`, limb widths). -/
def compRoundAccStepCyc (c : CompRoundCfg) : Nat :=
  (5 + 8 * c.L_mu_lo + 6 * (c.L_mul_lo - c.L_mu_lo)) +
  (28 + 42 * c.L_mul_lo + c.L_mul_lo * (13 + 21 * c.L_mul_lo)) +
  (5 + 8 * (2 * c.L_mul_lo) + 6 * (c.L_acc - 2 * c.L_mul_lo)) +
  (5 + 15 * c.L_acc) + 36

def compRoundOffDiagCyc (c : CompRoundCfg) : Nat :=
  (5 + 8 * c.L_u0 + 6 * (c.L_mul_hi - c.L_u0)) +
  (5 + 8 * c.L_mu_hi + 6 * (c.L_mul_hi - c.L_mu_hi)) +
  (28 + 42 * c.L_mul_hi + c.L_mul_hi * (13 + 21 * c.L_mul_hi)) +
  (12 + 10 * c.L_u0) + (3 + 6 * c.L_acc) + c.k * compRoundAccStepCyc c +
  (12 + 10 * c.L_u0) + (5 + 15 * c.L_u0) + (12 + 10 * c.L_Z) +
  (5 + 8 * c.L_res + 6 * (c.L_mul_lo - c.L_res)) + 72

def compRoundRowCyc (c : CompRoundCfg) : Nat :=
  c.k * (16 + 6 * c.L_Z) + (12 + 10 * c.L_Z) +
  (5 + 8 * c.L_res + 6 * (c.L_mul_lo - c.L_res)) +
  c.k * compRoundOffDiagCyc c + 40

def compRoundTotalCyc (c : CompRoundCfg) : Nat :=
  90 + c.k * compRoundRowCyc c

structure CRCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : CompRoundCfg) (m : CompRoundMem) (s0 : State) : Prop where
  hslice : SliceAt image base compRoundTriCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 365) < 2 ^ 64

/-- Prefix sub-buffer at offset 0 (`ptr` unchanged). -/
theorem BufOk.prefix {regions : MemoryRegions} {image : Image} {ptr L n : Nat} {w : Bool}
    (h : BufOk regions image ptr L w) (hn : n ≤ L) : BufOk regions image ptr n w :=
  ⟨h.1, by have := h.2.1; omega, fun i hi => h.2.2 i (by omega)⟩

/-- Persistent saved registers tracked by `CRInv` (`s0..s7, s11`, excluding loop counters `s8..s10`). -/
def CRReg (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x27

instance instDecCRReg (r : Reg) : Decidable (CRReg r) := by unfold CRReg; infer_instance

theorem CRReg.toCalleeSaved {r : Reg} (h : CRReg r) : IsCalleeSaved r ∧ r ≠ .x1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

structure CRInv (c : CompRoundCfg) (m : CompRoundMem) (s0 st : State) : Prop where
  hs0  : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1  : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2  : st.getReg .x18 = BitVec.ofNat 64 c.k
  hs3  : st.getReg .x19 = BitVec.ofNat 64 c.L_Z
  hs4  : st.getReg .x20 = BitVec.ofNat 64 c.L_res
  hs5  : st.getReg .x21 = BitVec.ofNat 64 c.L_u0
  hs6  : st.getReg .x22 = BitVec.ofNat 64 c.L_mul_hi
  hs7  : st.getReg .x23 = BitVec.ofNat 64 c.L_mul_lo
  hs11 : st.getReg .x27 = BitVec.ofNat 64 (m.scratch_ptr + 8 * c.offENeg)
  hsave_ra  : rdW st (m.scratch_ptr + 0)   = s0.getReg .x1
  hsave_s0  : rdW st (m.scratch_ptr + 8)   = s0.getReg .x8
  hsave_s1  : rdW st (m.scratch_ptr + 16)  = s0.getReg .x9
  hsave_s2  : rdW st (m.scratch_ptr + 24)  = s0.getReg .x18
  hsave_s3  : rdW st (m.scratch_ptr + 32)  = s0.getReg .x19
  hsave_s4  : rdW st (m.scratch_ptr + 40)  = s0.getReg .x20
  hsave_s5  : rdW st (m.scratch_ptr + 48)  = s0.getReg .x21
  hsave_s6  : rdW st (m.scratch_ptr + 56)  = s0.getReg .x22
  hsave_s7  : rdW st (m.scratch_ptr + 64)  = s0.getReg .x23
  hsave_s8  : rdW st (m.scratch_ptr + 72)  = s0.getReg .x24
  hsave_s9  : rdW st (m.scratch_ptr + 80)  = s0.getReg .x25
  hsave_s10 : rdW st (m.scratch_ptr + 88)  = s0.getReg .x26
  hsave_s11 : rdW st (m.scratch_ptr + 96)  = s0.getReg .x27
  hptr_tmpA   : rdW st (m.scratch_ptr + 104) = BitVec.ofNat 64 (m.tmpAPtr c)
  hptr_tmpB   : rdW st (m.scratch_ptr + 112) = BitVec.ofNat 64 (m.tmpBPtr c)
  hptr_prodHi : rdW st (m.scratch_ptr + 120) = BitVec.ofNat 64 (m.prodHiPtr c)
  hptr_u0     : rdW st (m.scratch_ptr + 128) = BitVec.ofNat 64 (m.u0Ptr c)
  hptr_acc    : rdW st (m.scratch_ptr + 136) = BitVec.ofNat 64 (m.accPtr c)
  hptr_prodLo : rdW st (m.scratch_ptr + 144) = BitVec.ofNat 64 (m.prodLoPtr c)
  hptr_corr   : rdW st (m.scratch_ptr + 152) = BitVec.ofNat 64 (m.corrPtr c)
  hptr_uCur   : rdW st (m.scratch_ptr + 160) = BitVec.ofNat 64 (m.uCurPtr c)
  hmod : MemExcept s0 st (m.ModRange c)

theorem bv64_mul_nat (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul a b).symm

private theorem slli4_eq_mul16' {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< (4#6).toNat = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
      show (4#6).toNat = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  ring

private theorem slice_shift {image : Image} {a b : Nat} {code : List Instruction}
    (h : SliceAt image a code) (hab : a = b) : SliceAt image b code := hab ▸ h

private theorem CRCtx.sl_main {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image base compRoundMainCode :=
  ctx.hslice.left.left.left.left.left.left

theorem CRCtx.sl_pro {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + 0) crPrologueCode :=
  slice_shift ctx.sl_main.left.left.left.left.left (Nat.add_zero base).symm

theorem CRCtx.sl_row {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + 56) crRowInitCode :=
  slice_shift ctx.sl_main.left.left.left.left.right (by rw [crPrologueCode_length])

theorem CRCtx.sl_u0 {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + 90) crU0Code :=
  slice_shift ctx.sl_main.left.left.left.right (by simp only [List.length_append, crPrologueCode_length, crRowInitCode_length])

theorem CRCtx.sl_mac {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + 116) crMacCode :=
  slice_shift ctx.sl_main.left.left.right (by simp only [List.length_append, crPrologueCode_length, crRowInitCode_length, crU0Code_length])

theorem CRCtx.sl_comb {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + 148) crCombineCode :=
  slice_shift ctx.sl_main.left.right (by simp only [List.length_append, crPrologueCode_length, crRowInitCode_length, crU0Code_length, crMacCode_length])

theorem CRCtx.sl_epi {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + 176) crEpilogueCode :=
  slice_shift ctx.sl_main.right (by simp only [List.length_append, crPrologueCode_length, crRowInitCode_length, crU0Code_length, crMacCode_length, crCombineCode_length])

theorem CRCtx.sl_zero {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + compRoundOffZero) biZeroCode :=
  slice_shift ctx.hslice.left.left.left.left.left.right (by rw [compRoundMainCode_length]; rfl)

theorem CRCtx.sl_add {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + compRoundOffAdd) biAddCode :=
  slice_shift ctx.hslice.left.left.left.left.right (by simp only [List.length_append, compRoundMainCode_length, biZeroCode_len]; rfl)

theorem CRCtx.sl_sub {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + compRoundOffSub) biSubCode :=
  slice_shift ctx.hslice.left.left.left.right (by simp only [List.length_append, compRoundMainCode_length, biZeroCode_len, biAddCode_len]; rfl)

theorem CRCtx.sl_muls {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + compRoundOffMulS) biMulSCode :=
  slice_shift ctx.hslice.left.left.right (by simp only [List.length_append, compRoundMainCode_length, biZeroCode_len, biAddCode_len, biSubCode_len]; rfl)

theorem CRCtx.sl_sext {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + compRoundOffSignExt) biSignExtCode :=
  slice_shift ctx.hslice.left.right (by simp only [List.length_append, compRoundMainCode_length, biZeroCode_len, biAddCode_len, biSubCode_len, biMulSCode_len]; rfl)

theorem CRCtx.sl_rsh {regions image base c m s0} (ctx : CRCtx regions image base c m s0) :
    SliceAt image (base + compRoundOffRShift) biRoundShiftWordsCode :=
  slice_shift ctx.hslice.right (by simp only [List.length_append, compRoundMainCode_length, biZeroCode_len, biAddCode_len, biSubCode_len, biMulSCode_len, biSignExtCode_len]; rfl)

/-- Fast O(1) instruction fetch helper on any sub-slice `SliceAt image (base + off) sub`. -/
theorem fetch_sub {image : Image} {base off k a : Nat} {sub : List Instruction} {instr : Instruction} {s : State}
    (hsl : SliceAt image (base + off) sub) (hk : k < sub.length)
    (heq : sub[k] = instr) (ha : a = base + (off + k)) (hpc : s.pc = pcAt a) :
    fetch image s = some instr :=
  hsl.fetch_eq hk heq (by rw [hpc, ha, Nat.add_assoc])

theorem CRInv.desc_rdW {regions image base c m s0 st}
    (ctx : CRCtx regions image base c m s0) (inv : CRInv c m s0 st) {idx : Nat} (hidx : idx < 13) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
    intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases ctx.hm.hdisj_zdesc with h' | h' <;> omega
    · rcases ctx.hm.hdisj_scrdesc with h' | h' <;> omega)

theorem CRInv.d_getS {regions image base c m s0 st}
    (ctx : CRCtx regions image base c m s0) (inv : CRInv c m s0 st) {i : Nat} (hi : i < c.k) :
    getS st (m.dEntry c i) c.L_u0 = getS s0 (m.dEntry c i) c.L_u0 := by
  refine getS_congr_ptr fun j hj => ?_
  have hbuf := ctx.hm.dEntry_buf hi
  have hle : i * c.L_u0 + j < c.k * c.L_u0 := by
    have : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi
    rw [Nat.succ_mul] at this; omega
  exact inv.hmod.rdW_eq (by have := hbuf.lt_pow64; omega) (by
    intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases ctx.hm.hdisj_zd with h' | h' <;> unfold CompRoundMem.dEntry at * <;> omega
    · rcases ctx.hm.hdisj_scrd with h' | h' <;> unfold CompRoundMem.dEntry at * <;> omega)

theorem CRInv.uhi_getS {regions image base c m s0 st}
    (ctx : CRCtx regions image base c m s0) (inv : CRInv c m s0 st)
    {i j : Nat} (hi : i < c.k) (hj : j < c.k) :
    getS st (m.uHiEntry c i j) c.L_mu_hi = getS s0 (m.uHiEntry c i j) c.L_mu_hi := by
  refine getS_congr_ptr fun w hw => ?_
  have hbuf := ctx.hm.uHiEntry_buf hi hj
  have hle : (i * c.k + j) * c.L_mu_hi + w < c.k * c.k * c.L_mu_hi := by
    have h1 : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi
    rw [Nat.succ_mul] at h1
    have h2 : (i * c.k + j + 1) * c.L_mu_hi ≤ c.k * c.k * c.L_mu_hi :=
      Nat.mul_le_mul_right c.L_mu_hi (by omega)
    rw [Nat.succ_mul] at h2; omega
  exact inv.hmod.rdW_eq (by have := hbuf.lt_pow64; omega) (by
    intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases ctx.hm.hdisj_zhi with h' | h' <;> unfold CompRoundMem.uHiEntry at * <;> omega
    · rcases ctx.hm.hdisj_scrhi with h' | h' <;> unfold CompRoundMem.uHiEntry at * <;> omega)

theorem CRInv.ulo_getS {regions image base c m s0 st}
    (ctx : CRCtx regions image base c m s0) (inv : CRInv c m s0 st)
    {i j : Nat} (hi : i < c.k) (hj : j < c.k) :
    getS st (m.uLoEntry c i j) c.L_mu_lo = getS s0 (m.uLoEntry c i j) c.L_mu_lo := by
  refine getS_congr_ptr fun w hw => ?_
  have hbuf := ctx.hm.uLoEntry_buf hi hj
  have hle : (i * c.k + j) * c.L_mu_lo + w < c.k * c.k * c.L_mu_lo := by
    have h1 : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi
    rw [Nat.succ_mul] at h1
    have h2 : (i * c.k + j + 1) * c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo :=
      Nat.mul_le_mul_right c.L_mu_lo (by omega)
    rw [Nat.succ_mul] at h2; omega
  exact inv.hmod.rdW_eq (by have := hbuf.lt_pow64; omega) (by
    intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases ctx.hm.hdisj_zlo with h' | h' <;> unfold CompRoundMem.uLoEntry at * <;> omega
    · rcases ctx.hm.hdisj_scrlo with h' | h' <;> unfold CompRoundMem.uLoEntry at * <;> omega)

/-- Any subroutine preserving `s0..s7, s11` and modifying ONLY `[lo, hi)` inside `ModRange`
and disjoint from `scratch_ptr[0..20]` preserves `CRInv`! -/
theorem CRInv.preserve {regions image base c m s0 st st'}
    (ctx : CRCtx regions image base c m s0) (inv : CRInv c m s0 st)
    {lo hi : Nat} (hmem : MemOnlyIn st st' lo hi)
    (hin : ∀ a, lo ≤ a → a < hi → m.ModRange c a)
    (hnohdr : hi ≤ m.scratch_ptr ∨ m.scratch_ptr + 168 ≤ lo)
    (hreg : ∀ r, CRReg r → st'.getReg r = st.getReg r) :
    CRInv c m s0 st' := by
  have hhdr : ∀ j < 21, rdW st' (m.scratch_ptr + 8 * j) = rdW st (m.scratch_ptr + 8 * j) := fun j hj =>
    hmem.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold CompRoundCfg.scratchWords at this; omega)
      (by rcases hnohdr with h | h <;> omega)
  exact
    { hs0  := (hreg .x8  (by decide)).trans inv.hs0
    , hs1  := (hreg .x9  (by decide)).trans inv.hs1
    , hs2  := (hreg .x18 (by decide)).trans inv.hs2
    , hs3  := (hreg .x19 (by decide)).trans inv.hs3
    , hs4  := (hreg .x20 (by decide)).trans inv.hs4
    , hs5  := (hreg .x21 (by decide)).trans inv.hs5
    , hs6  := (hreg .x22 (by decide)).trans inv.hs6
    , hs7  := (hreg .x23 (by decide)).trans inv.hs7
    , hs11 := (hreg .x27 (by decide)).trans inv.hs11
    , hsave_ra    := (hhdr 0  (by decide)).trans inv.hsave_ra
    , hsave_s0    := (hhdr 1  (by decide)).trans inv.hsave_s0
    , hsave_s1    := (hhdr 2  (by decide)).trans inv.hsave_s1
    , hsave_s2    := (hhdr 3  (by decide)).trans inv.hsave_s2
    , hsave_s3    := (hhdr 4  (by decide)).trans inv.hsave_s3
    , hsave_s4    := (hhdr 5  (by decide)).trans inv.hsave_s4
    , hsave_s5    := (hhdr 6  (by decide)).trans inv.hsave_s5
    , hsave_s6    := (hhdr 7  (by decide)).trans inv.hsave_s6
    , hsave_s7    := (hhdr 8  (by decide)).trans inv.hsave_s7
    , hsave_s8    := (hhdr 9  (by decide)).trans inv.hsave_s8
    , hsave_s9    := (hhdr 10 (by decide)).trans inv.hsave_s9
    , hsave_s10   := (hhdr 11 (by decide)).trans inv.hsave_s10
    , hsave_s11   := (hhdr 12 (by decide)).trans inv.hsave_s11
    , hptr_tmpA   := (hhdr 13 (by decide)).trans inv.hptr_tmpA
    , hptr_tmpB   := (hhdr 14 (by decide)).trans inv.hptr_tmpB
    , hptr_prodHi := (hhdr 15 (by decide)).trans inv.hptr_prodHi
    , hptr_u0     := (hhdr 16 (by decide)).trans inv.hptr_u0
    , hptr_acc    := (hhdr 17 (by decide)).trans inv.hptr_acc
    , hptr_prodLo := (hhdr 18 (by decide)).trans inv.hptr_prodLo
    , hptr_corr   := (hhdr 19 (by decide)).trans inv.hptr_corr
    , hptr_uCur   := (hhdr 20 (by decide)).trans inv.hptr_uCur
    , hmod        := inv.hmod.trans (MemExcept.of_memOnlyIn hmem hin) }

theorem CRInv.preserve_mem_eq {c m s0 st st'} (inv : CRInv c m s0 st)
    (hm : st'.mem = st.mem)
    (hreg : ∀ r, CRReg r → st'.getReg r = st.getReg r) :
    CRInv c m s0 st' := by
  have hW : ∀ a, rdW st' a = rdW st a := fun a => by unfold rdW MachineState.getMem; rw [hm]
  exact
    { hs0  := (hreg .x8  (by decide)).trans inv.hs0
    , hs1  := (hreg .x9  (by decide)).trans inv.hs1
    , hs2  := (hreg .x18 (by decide)).trans inv.hs2
    , hs3  := (hreg .x19 (by decide)).trans inv.hs3
    , hs4  := (hreg .x20 (by decide)).trans inv.hs4
    , hs5  := (hreg .x21 (by decide)).trans inv.hs5
    , hs6  := (hreg .x22 (by decide)).trans inv.hs6
    , hs7  := (hreg .x23 (by decide)).trans inv.hs7
    , hs11 := (hreg .x27 (by decide)).trans inv.hs11
    , hsave_ra    := (hW _).trans inv.hsave_ra
    , hsave_s0    := (hW _).trans inv.hsave_s0
    , hsave_s1    := (hW _).trans inv.hsave_s1
    , hsave_s2    := (hW _).trans inv.hsave_s2
    , hsave_s3    := (hW _).trans inv.hsave_s3
    , hsave_s4    := (hW _).trans inv.hsave_s4
    , hsave_s5    := (hW _).trans inv.hsave_s5
    , hsave_s6    := (hW _).trans inv.hsave_s6
    , hsave_s7    := (hW _).trans inv.hsave_s7
    , hsave_s8    := (hW _).trans inv.hsave_s8
    , hsave_s9    := (hW _).trans inv.hsave_s9
    , hsave_s10   := (hW _).trans inv.hsave_s10
    , hsave_s11   := (hW _).trans inv.hsave_s11
    , hptr_tmpA   := (hW _).trans inv.hptr_tmpA
    , hptr_tmpB   := (hW _).trans inv.hptr_tmpB
    , hptr_prodHi := (hW _).trans inv.hptr_prodHi
    , hptr_u0     := (hW _).trans inv.hptr_u0
    , hptr_acc    := (hW _).trans inv.hptr_acc
    , hptr_prodLo := (hW _).trans inv.hptr_prodLo
    , hptr_corr   := (hW _).trans inv.hptr_corr
    , hptr_uCur   := (hW _).trans inv.hptr_uCur
    , hmod        := inv.hmod.trans (MemExcept.of_mem_eq hm _) }

theorem zEntry_in_mod {c : CompRoundCfg} {m : CompRoundMem} {i j a : Nat}
    (hi : i < c.k) (hj : j < c.k) (ha1 : m.zEntry c i j ≤ a)
    (ha2 : a < m.zEntry c i j + 8 * c.L_Z) : m.ModRange c a := by
  left
  have h1 : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi
  rw [Nat.succ_mul] at h1
  have h2 : (i * c.k + j + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
  rw [Nat.succ_mul] at h2
  unfold CompRoundMem.zEntry at ha1 ha2
  exact ⟨by omega, by omega⟩

theorem zEntry_nohdr {c : CompRoundCfg} {m : CompRoundMem} {regions image i j}
    (hok : m.Ok regions image c) (hi : i < c.k) (hj : j < c.k) :
    m.zEntry c i j + 8 * c.L_Z ≤ m.scratch_ptr ∨ m.scratch_ptr + 168 ≤ m.zEntry c i j := by
  have h1 : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi
  rw [Nat.succ_mul] at h1
  have h2 : (i * c.k + j + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
  rw [Nat.succ_mul] at h2
  have hsw : 21 ≤ c.scratchWords := by unfold CompRoundCfg.scratchWords; omega
  rcases hok.hdisj_zscr with h | h <;> [left; right] <;> unfold CompRoundMem.zEntry <;> omega

theorem scr_sub_in_mod {c : CompRoundCfg} {m : CompRoundMem} {off len a : Nat}
    (hle : off + len ≤ c.scratchWords)
    (ha1 : m.scratch_ptr + 8 * off ≤ a) (ha2 : a < m.scratch_ptr + 8 * off + 8 * len) :
    m.ModRange c a :=
  Or.inr ⟨by omega, by omega⟩

/-- Helper: `LD rd, (8*i)(rs)` with `8 * i < 2048`. -/
theorem step_ld_off {regions : MemoryRegions} {image : Image} {s : State}
    {idx ptr L : Nat} {rd rs1 : Reg} {i : Nat}
    (hfetch : fetch image s = some (.base (.LD rd rs1 (BitVec.ofNat 12 (8 * i)))))
    (hpc : s.pc = pcAt idx) (hbuf : BufOk regions image ptr L false) (hi : i < L)
    (hrs : s.getReg rs1 = BitVec.ofNat 64 ptr) (holt : 8 * i < 2048)
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rdW s (ptr + 8 * i) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_ld_buf_ex hfetch hpc hbuf hi (by rw [hrs, bv64_add_sext12_nat holt]) hrd

/-- Helper: `SD rs1, rs2, (8*i)` with `8 * i < 2048`. -/
theorem step_sd_off {regions : MemoryRegions} {image : Image} {s : State}
    {idx ptr L : Nat} {rs1 rs2 : Reg} {i : Nat}
    (hfetch : fetch image s = some (.base (.SD rs1 rs2 (BitVec.ofNat 12 (8 * i)))))
    (hpc : s.pc = pcAt idx) (hbuf : BufOk regions image ptr L true) (hi : i < L)
    (hrs : s.getReg rs1 = BitVec.ofNat 64 ptr) (holt : 8 * i < 2048) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧
      rdW s' (ptr + 8 * i) = s.getReg rs2 ∧
      (∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * i → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_sd_buf_ex hfetch hpc hbuf hi (by rw [hrs, bv64_add_sext12_nat holt])

-- =====================================================================
-- Section 3: Prologue (0..55) & Epilogue (176..189)
-- =====================================================================

private theorem compRound_prologue_save {regions image base c m s0}
    (ctx : CRCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 16 16 ∧
      s1.pc = pcAt (base + 16) ∧
      s1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr ∧
      s1.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr ∧
      rdW s1 (m.scratch_ptr + 0)  = s0.getReg .x1 ∧
      rdW s1 (m.scratch_ptr + 8)  = s0.getReg .x8 ∧
      rdW s1 (m.scratch_ptr + 16) = s0.getReg .x9 ∧
      rdW s1 (m.scratch_ptr + 24) = s0.getReg .x18 ∧
      rdW s1 (m.scratch_ptr + 32) = s0.getReg .x19 ∧
      rdW s1 (m.scratch_ptr + 40) = s0.getReg .x20 ∧
      rdW s1 (m.scratch_ptr + 48) = s0.getReg .x21 ∧
      rdW s1 (m.scratch_ptr + 56) = s0.getReg .x22 ∧
      rdW s1 (m.scratch_ptr + 64) = s0.getReg .x23 ∧
      rdW s1 (m.scratch_ptr + 72) = s0.getReg .x24 ∧
      rdW s1 (m.scratch_ptr + 80) = s0.getReg .x25 ∧
      rdW s1 (m.scratch_ptr + 88) = s0.getReg .x26 ∧
      rdW s1 (m.scratch_ptr + 96) = s0.getReg .x27 ∧
      MemOnlyIn s0 s1 m.scratch_ptr (m.scratch_ptr + 104) := by
  have hsw : 21 ≤ c.scratchWords := by unfold CompRoundCfg.scratchWords; omega
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨t0, r0, hp0, hm0, hx5_0, hr0⟩ :=
    step_ld_off (i := 12) (fetch_sub ctx.sl_pro (k := 0) (by decide) rfl (by omega) hpc0) hpc0 ctx.hm.hdesc (by decide)
      hx10 (by decide) (by decide)
  have hscr_x5 : t0.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr := hx5_0.trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.2.2
  have hlt64 : m.scratch_ptr + 96 < 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
  obtain ⟨t1, r1, hp1, hw1, hne1, hr1⟩ :=
    step_sd_off (i := 0) (fetch_sub ctx.sl_pro (k := 1) (by decide) rfl (by omega) hp0) hp0 ctx.hm.hscr (by omega) hscr_x5 (by decide)
  obtain ⟨t2, r2, hp2, hw2, hne2, hr2⟩ :=
    step_sd_off (i := 1) (fetch_sub ctx.sl_pro (k := 2) (by decide) rfl (by omega) hp1) hp1 ctx.hm.hscr (by omega) ((hr1 .x5).trans hscr_x5) (by decide)
  obtain ⟨t3, r3, hp3, hw3, hne3, hr3⟩ :=
    step_sd_off (i := 2) (fetch_sub ctx.sl_pro (k := 3) (by decide) rfl (by omega) hp2) hp2 ctx.hm.hscr (by omega) ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5)) (by decide)
  obtain ⟨t4, r4, hp4, hw4, hne4, hr4⟩ :=
    step_sd_off (i := 3) (fetch_sub ctx.sl_pro (k := 4) (by decide) rfl (by omega) hp3) hp3 ctx.hm.hscr (by omega) ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5))) (by decide)
  obtain ⟨t5, r5, hp5, hw5, hne5, hr5⟩ :=
    step_sd_off (i := 4) (fetch_sub ctx.sl_pro (k := 5) (by decide) rfl (by omega) hp4) hp4 ctx.hm.hscr (by omega) ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5)))) (by decide)
  obtain ⟨t6, r6, hp6, hw6, hne6, hr6⟩ :=
    step_sd_off (i := 5) (fetch_sub ctx.sl_pro (k := 6) (by decide) rfl (by omega) hp5) hp5 ctx.hm.hscr (by omega) ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5))))) (by decide)
  obtain ⟨t7, r7, hp7, hw7, hne7, hr7⟩ :=
    step_sd_off (i := 6) (fetch_sub ctx.sl_pro (k := 7) (by decide) rfl (by omega) hp6) hp6 ctx.hm.hscr (by omega) ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5)))))) (by decide)
  obtain ⟨t8, r8, hp8, hw8, hne8, hr8⟩ :=
    step_sd_off (i := 7) (fetch_sub ctx.sl_pro (k := 8) (by decide) rfl (by omega) hp7) hp7 ctx.hm.hscr (by omega) ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5))))))) (by decide)
  obtain ⟨t9, r9, hp9, hw9, hne9, hr9⟩ :=
    step_sd_off (i := 8) (fetch_sub ctx.sl_pro (k := 9) (by decide) rfl (by omega) hp8) hp8 ctx.hm.hscr (by omega) ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5)))))))) (by decide)
  obtain ⟨t10, r10, hp10, hw10, hne10, hr10⟩ :=
    step_sd_off (i := 9) (fetch_sub ctx.sl_pro (k := 10) (by decide) rfl (by omega) hp9) hp9 ctx.hm.hscr (by omega) ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5))))))))) (by decide)
  obtain ⟨t11, r11, hp11, hw11, hne11, hr11⟩ :=
    step_sd_off (i := 10) (fetch_sub ctx.sl_pro (k := 11) (by decide) rfl (by omega) hp10) hp10 ctx.hm.hscr (by omega) ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5)))))))))) (by decide)
  obtain ⟨t12, r12, hp12, hw12, hne12, hr12⟩ :=
    step_sd_off (i := 11) (fetch_sub ctx.sl_pro (k := 12) (by decide) rfl (by omega) hp11) hp11 ctx.hm.hscr (by omega) ((hr11 .x5).trans ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5))))))))))) (by decide)
  obtain ⟨t13, r13, hp13, hw13, hne13, hr13⟩ :=
    step_sd_off (i := 12) (fetch_sub ctx.sl_pro (k := 13) (by decide) rfl (by omega) hp12) hp12 ctx.hm.hscr (by omega) ((hr12 .x5).trans ((hr11 .x5).trans ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5)))))))))))) (by decide)
  obtain ⟨t14, r14, hp14, hm14, hx8_14, hr14⟩ :=
    step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 14) (by decide) rfl (by omega) hp13) hp13 (by decide)
  obtain ⟨t15, r15, hp15, hm15, hx9_15, hr15⟩ :=
    step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 15) (by decide) rfl (by omega) hp14) hp14 (by decide)
  have hreg_t : ∀ r, r ≠ .x5 → t13.getReg r = s0.getReg r := fun r hr =>
    (hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans
      ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans
        ((hr1 r).trans (hr0 r hr)))))))))))))
  have h13_x5 : t13.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr :=
    (hr13 .x5).trans ((hr12 .x5).trans ((hr11 .x5).trans ((hr10 .x5).trans ((hr9 .x5).trans
      ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans
        ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hscr_x5))))))))))))
  have hmeq : ∀ a, rdW t15 a = rdW t13 a := fun a => by unfold rdW MachineState.getMem; rw [hm15, hm14]
  have hrun := ((((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo
    r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15
  refine ⟨t15, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hp15,
    (hr15 .x8 (by decide)).trans (hx8_14.trans ((hreg_t .x10 (by decide)).trans hx10)),
    hx9_15.trans ((hr14 .x5 (by decide)).trans h13_x5),
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega), hne8 _ (by omega) (by omega),
      hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega), hne5 _ (by omega) (by omega),
      hne4 _ (by omega) (by omega), hne3 _ (by omega) (by omega), hne2 _ (by omega) (by omega), hw1, hr0 .x1 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega), hne8 _ (by omega) (by omega),
      hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega), hne5 _ (by omega) (by omega),
      hne4 _ (by omega) (by omega), hne3 _ (by omega) (by omega), hw2, hr1 .x8, hr0 .x8 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega), hne8 _ (by omega) (by omega),
      hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega), hne5 _ (by omega) (by omega),
      hne4 _ (by omega) (by omega), hw3, hr2 .x9, hr1 .x9, hr0 .x9 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega), hne8 _ (by omega) (by omega),
      hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega), hne5 _ (by omega) (by omega),
      hw4, hr3 .x18, hr2 .x18, hr1 .x18, hr0 .x18 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega), hne8 _ (by omega) (by omega),
      hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega),
      hw5, hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19, hr0 .x19 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega), hne8 _ (by omega) (by omega),
      hne7 _ (by omega) (by omega), hw6, hr5 .x20, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20, hr0 .x20 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega), hne8 _ (by omega) (by omega),
      hw7, hr6 .x21, hr5 .x21, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hr0 .x21 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega),
      hw8, hr7 .x22, hr6 .x22, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hr0 .x22 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hne10 _ (by omega) (by omega),
      hw9, hr8 .x23, hr7 .x23, hr6 .x23, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23, hr0 .x23 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega), hne11 _ (by omega) (by omega),
      hw10, hr9 .x24, hr8 .x24, hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24, hr3 .x24, hr2 .x24, hr1 .x24, hr0 .x24 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
      hw11, hr10 .x25, hr9 .x25, hr8 .x25, hr7 .x25, hr6 .x25, hr5 .x25, hr4 .x25, hr3 .x25, hr2 .x25, hr1 .x25, hr0 .x25 (by decide)],
    by rw [hmeq, hne13 _ (by omega) (by omega),
      hw12, hr11 .x26, hr10 .x26, hr9 .x26, hr8 .x26, hr7 .x26, hr6 .x26, hr5 .x26, hr4 .x26, hr3 .x26, hr2 .x26, hr1 .x26, hr0 .x26 (by decide)],
    by rw [hmeq, hw13, hr12 .x27, hr11 .x27, hr10 .x27, hr9 .x27, hr8 .x27, hr7 .x27, hr6 .x27, hr5 .x27, hr4 .x27, hr3 .x27, hr2 .x27, hr1 .x27, hr0 .x27 (by decide)],
    fun a ha hdisj => by
      rw [hmeq, hne13 a ha (by omega), hne12 a ha (by omega), hne11 a ha (by omega), hne10 a ha (by omega),
          hne9 a ha (by omega), hne8 a ha (by omega), hne7 a ha (by omega), hne6 a ha (by omega),
          hne5 a ha (by omega), hne4 a ha (by omega), hne3 a ha (by omega), hne2 a ha (by omega),
          hne1 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hm0]⟩

private theorem compRound_prologue_dims {regions image base c m s0 s1}
    (ctx : CRCtx regions image base c m s0)
    (hpc : s1.pc = pcAt (base + 16))
    (hs0 : s1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr)
    (hs1 : s1.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr)
    (hdesc1 : m.DescMatches c s1) :
    ∃ s2 : State, GuardedRunsLe regions image s1 s2 13 13 ∧
      s2.pc = pcAt (base + 29) ∧ s2.mem = s1.mem ∧
      s2.getReg .x8 = BitVec.ofNat 64 m.desc_ptr ∧
      s2.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr ∧
      s2.getReg .x18 = BitVec.ofNat 64 c.k ∧
      s2.getReg .x19 = BitVec.ofNat 64 c.L_Z ∧
      s2.getReg .x20 = BitVec.ofNat 64 c.L_res ∧
      s2.getReg .x21 = BitVec.ofNat 64 c.L_u0 ∧
      s2.getReg .x22 = BitVec.ofNat 64 c.L_mul_hi ∧
      s2.getReg .x23 = BitVec.ofNat 64 c.L_mul_lo ∧
      s2.getReg .x27 = BitVec.ofNat 64 (m.scratch_ptr + 8 * c.offENeg) := by
  have hLb := ctx.hc.hL_bound
  obtain ⟨t1, r1, hp1, hm1, hx18, hr1⟩ :=
    step_ld_off (i := 0) (fetch_sub ctx.sl_pro (k := 16) (by decide) rfl (by omega) hpc) hpc ctx.hm.hdesc (by decide) hs0 (by decide) (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx19, hr2⟩ :=
    step_ld_off (i := 1) (fetch_sub ctx.sl_pro (k := 17) (by decide) rfl (by omega) hp1) hp1 ctx.hm.hdesc (by decide) ((hr1 .x8 (by decide)).trans hs0) (by decide) (by decide)
  obtain ⟨t3, r3, hp3, hm3, hx20, hr3⟩ :=
    step_ld_off (i := 2) (fetch_sub ctx.sl_pro (k := 18) (by decide) rfl (by omega) hp2) hp2 ctx.hm.hdesc (by decide) ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)) (by decide) (by decide)
  obtain ⟨t4, r4, hp4, hm4, hx21, hr4⟩ :=
    step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 19) (by decide) rfl (by omega) hp3) hp3 (by decide)
  have h21_eq : t4.getReg .x21 = BitVec.ofNat 64 c.L_u0 := by
    rw [hx21, hr3 .x19 (by decide), hx19, hx20]
    have hd1 : rdW t1 (m.desc_ptr + 8) = BitVec.ofNat 64 c.L_Z := by unfold rdW MachineState.getMem; rw [hm1]; exact hdesc1.2.1
    have hd2 : rdW t2 (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_res := by unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hdesc1.2.2.1
    rw [hd1, hd2, bv64_add]
  obtain ⟨t5, r5, hp5, hm5, hx6_5, hr5⟩ :=
    step_ld_off (i := 3) (fetch_sub ctx.sl_pro (k := 20) (by decide) rfl (by omega) hp4) hp4 ctx.hm.hdesc (by decide)
      ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)))) (by decide) (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx22_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 21) (by decide) rfl (by omega) hp5) hp5 (by decide)
  have ht6_m : t6.mem = s1.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have ht6_22 : t6.getReg .x22 = BitVec.ofNat 64 c.L_u0 := hx22_6.trans ((hr5 .x21 (by decide)).trans h21_eq)
  have ht6_6 : t6.getReg .x6 = BitVec.ofNat 64 c.L_mu_hi := by
    rw [hr6 .x6 (by decide), hx6_5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact hdesc1.2.2.2.1
  have hmax1 : ∃ t7 : State, GuardedRunsLe regions image t6 t7 2 2 ∧
      t7.pc = pcAt (base + 24) ∧ t7.mem = s1.mem ∧
      t7.getReg .x22 = BitVec.ofNat 64 c.L_mul_hi ∧
      (∀ r, r ≠ .x22 → t7.getReg r = t6.getReg r) := by
    by_cases hge : c.L_mu_hi ≤ c.L_u0
    · have hcmp : (t6.getReg .x6).toNat ≤ (t6.getReg .x22).toNat := by
        rw [ht6_6, ht6_22, bv64_toNat_eq (by omega), bv64_toNat_eq (by unfold CompRoundCfg.L_u0; omega)]; exact hge
      obtain ⟨u, ru, hpu, hmu, hru⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 22) (by decide) rfl (by omega) hp6) hp6 hcmp
          (pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨u, (GuardedRunsLe.of_exact ru).mono (by omega) (by omega), hpu, hmu.trans ht6_m,
        by rw [hru .x22, ht6_22]; congr 1; unfold CompRoundCfg.L_mul_hi; omega, fun r _ => hru r⟩
    · have hlt : (t6.getReg .x22).toNat < (t6.getReg .x6).toNat := by
        rw [ht6_6, ht6_22, bv64_toNat_eq (by unfold CompRoundCfg.L_u0; omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨u1, ru1, hpu1, hmu1, hru1⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 22) (by decide) rfl (by omega) hp6) hp6 hlt
      obtain ⟨u2, ru2, hpu2, hmu2, hx22_u2, hru2⟩ :=
        step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 23) (by decide) rfl (by omega) hpu1) hpu1 (by decide)
      exact ⟨u2, GuardedRunsLe.of_exact (ru1.thenDo ru2), hpu2, hmu2.trans (hmu1.trans ht6_m),
        by rw [hx22_u2, hru1 .x6, ht6_6]; congr 1; unfold CompRoundCfg.L_mul_hi; omega,
        fun r hr => (hru2 r hr).trans (hru1 r)⟩
  obtain ⟨t7, r7, hp7, hm7, hx22_7, hr7⟩ := hmax1
  have ht7_8 : t7.getReg .x8 = BitVec.ofNat 64 m.desc_ptr :=
    (hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans
      ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0))))))
  obtain ⟨t8, r8, hp8, hm8, hx6_8, hr8⟩ :=
    step_ld_off (i := 5) (fetch_sub ctx.sl_pro (k := 24) (by decide) rfl (by omega) hp7) hp7 ctx.hm.hdesc (by decide) ht7_8 (by decide) (by decide)
  obtain ⟨t9, r9, hp9, hm9, hx23_9, hr9⟩ :=
    step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 25) (by decide) rfl (by omega) hp8) hp8 (by decide)
  have ht9_m : t9.mem = s1.mem := hm9.trans (hm8.trans hm7)
  have ht9_23 : t9.getReg .x23 = BitVec.ofNat 64 c.L_res := by
    rw [hx23_9, hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide), hr5 .x20 (by decide),
        hr4 .x20 (by decide), hx20]; unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hdesc1.2.2.1
  have ht9_6 : t9.getReg .x6 = BitVec.ofNat 64 c.L_mu_lo := by
    rw [hr9 .x6 (by decide), hx6_8]; unfold rdW MachineState.getMem; rw [hm7]; exact hdesc1.2.2.2.2.2.1
  have hmax2 : ∃ t10 : State, GuardedRunsLe regions image t9 t10 2 2 ∧
      t10.pc = pcAt (base + 28) ∧ t10.mem = s1.mem ∧
      t10.getReg .x23 = BitVec.ofNat 64 c.L_mul_lo ∧
      (∀ r, r ≠ .x23 → t10.getReg r = t9.getReg r) := by
    by_cases hge : c.L_mu_lo ≤ c.L_res
    · have hcmp : (t9.getReg .x6).toNat ≤ (t9.getReg .x23).toNat := by
        rw [ht9_6, ht9_23, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hge
      obtain ⟨u, ru, hpu, hmu, hru⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 26) (by decide) rfl (by omega) hp9) hp9 hcmp
          (pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨u, (GuardedRunsLe.of_exact ru).mono (by omega) (by omega), hpu, hmu.trans ht9_m,
        by rw [hru .x23, ht9_23]; congr 1; unfold CompRoundCfg.L_mul_lo; omega, fun r _ => hru r⟩
    · have hlt : (t9.getReg .x23).toNat < (t9.getReg .x6).toNat := by
        rw [ht9_6, ht9_23, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨u1, ru1, hpu1, hmu1, hru1⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 26) (by decide) rfl (by omega) hp9) hp9 hlt
      obtain ⟨u2, ru2, hpu2, hmu2, hx23_u2, hru2⟩ :=
        step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 27) (by decide) rfl (by omega) hpu1) hpu1 (by decide)
      exact ⟨u2, GuardedRunsLe.of_exact (ru1.thenDo ru2), hpu2, hmu2.trans (hmu1.trans ht9_m),
        by rw [hx23_u2, hru1 .x6, ht9_6]; congr 1; unfold CompRoundCfg.L_mul_lo; omega,
        fun r hr => (hru2 r hr).trans (hru1 r)⟩
  obtain ⟨t10, r10, hp10, hm10, hx23_10, hr10⟩ := hmax2
  have ht10_9 : t10.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr :=
    (hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans
      ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans
        ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))))))))
  obtain ⟨t11, r11, hp11, hm11, hx27_11, hr11⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 28) (by decide) rfl (by omega) hp10) hp10
      (by decide) ht10_9 (by decide)
  have hrun := ((((GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).thenDo
    r7).thenDo (GuardedRunsLe.of_exact (r8.thenDo r9))).thenDo r10).thenDo (GuardedRunsLe.of_exact r11)
  refine ⟨t11, hrun.mono (by omega) (by omega), hp11, hm11.trans hm10,
    (hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ht7_8))),
    (hr11 .x9 (by decide)).trans ht10_9,
    by rw [hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide),
      hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide),
      hr3 .x18 (by decide), hr2 .x18 (by decide), hx18]; exact hdesc1.1,
    by rw [hr11 .x19 (by decide), hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide),
      hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), hr4 .x19 (by decide),
      hr3 .x19 (by decide), hx19]; unfold rdW MachineState.getMem; rw [hm1]; exact hdesc1.2.1,
    by rw [hr11 .x20 (by decide), hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide),
      hr7 .x20 (by decide), hr6 .x20 (by decide), hr5 .x20 (by decide), hr4 .x20 (by decide),
      hx20]; unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hdesc1.2.2.1,
    (hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans
      ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans h21_eq)))))),
    (hr11 .x22 (by decide)).trans ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans hx22_7))),
    (hr11 .x23 (by decide)).trans hx23_10,
    by rw [hx27_11]; rfl⟩

private theorem compRound_prologue_ptrs1 {regions image base c m s0 s2}
    (ctx : CRCtx regions image base c m s0)
    (hpc : s2.pc = pcAt (base + 29))
    (hs1 : s2.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr)
    (hs2 : s2.getReg .x18 = BitVec.ofNat 64 c.k)
    (hs6 : s2.getReg .x22 = BitVec.ofNat 64 c.L_mul_hi)
    (hs7 : s2.getReg .x23 = BitVec.ofNat 64 c.L_mul_lo)
    (hs11 : s2.getReg .x27 = BitVec.ofNat 64 (m.scratch_ptr + 8 * c.offENeg)) :
    ∃ s3 : State, GuardedRunsLe regions image s2 s3 13 14 ∧
      s3.pc = pcAt (base + 42) ∧
      (∀ r, IsCalleeSaved r → s3.getReg r = s2.getReg r) ∧
      s3.getReg .x5 = BitVec.ofNat 64 (m.prodHiPtr c) ∧
      rdW s3 (m.scratch_ptr + 104) = BitVec.ofNat 64 (m.tmpAPtr c) ∧
      rdW s3 (m.scratch_ptr + 112) = BitVec.ofNat 64 (m.tmpBPtr c) ∧
      rdW s3 (m.scratch_ptr + 120) = BitVec.ofNat 64 (m.prodHiPtr c) ∧
      MemOnlyIn s2 s3 (m.scratch_ptr + 104) (m.scratch_ptr + 128) := by
  have hsw : 21 ≤ c.scratchWords := by unfold CompRoundCfg.scratchWords; omega
  have hkl : c.k * c.L_mul_lo < 2 ^ 40 := by
    have hk := ctx.hc.hk_bound; have hl := ctx.hc.L_mul_lo_lt
    have := Nat.mul_le_mul hk hl.le; omega
  have hlt64 : m.scratch_ptr + 120 < 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
  have hlhi := ctx.hc.L_mul_hi_lt
  have hllo := ctx.hc.L_mul_lo_lt
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 29) (by decide) rfl (by omega) hpc) hpc (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx5_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 30) (by decide) rfl (by omega) hp1) hp1 (by decide)
  obtain ⟨t3, r3, hp3, hm3, hx5_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 31) (by decide) rfl (by omega) hp2) hp2 (by decide)
  have ht3_5 : t3.getReg .x5 = BitVec.ofNat 64 (m.tmpAPtr c) := by
    rw [hx5_3, hr2 .x27 (by decide), hr1 .x27 (by decide), hs11, hx5_2, hx5_1, hs2, hs7,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]
    congr 1; unfold CompRoundMem.tmpAPtr CompRoundCfg.offTmpA CompRoundCfg.offENeg; omega
  obtain ⟨t4, r4, hp4, hw4, hne4, hr4⟩ :=
    step_sd_off (i := 13) (fetch_sub ctx.sl_pro (k := 32) (by decide) rfl (by omega) hp3) hp3 ctx.hm.hscr (by omega)
      ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))) (by decide)
  obtain ⟨t5, r5, hp5, hm5, hx6_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 33) (by decide) rfl (by omega) hp4) hp4 (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx5_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 34) (by decide) rfl (by omega) hp5) hp5 (by decide)
  have ht6_5 : t6.getReg .x5 = BitVec.ofNat 64 (m.tmpBPtr c) := by
    rw [hx5_6, hr5 .x5 (by decide), hr4 .x5, ht3_5, hx6_5, hr4 .x22, hr3 .x22 (by decide),
        hr2 .x22 (by decide), hr1 .x22 (by decide), hs6, slli3_eq_mul8' (by omega), bv64_add]
    congr 1; unfold CompRoundMem.tmpBPtr CompRoundMem.tmpAPtr CompRoundCfg.offTmpB; omega
  obtain ⟨t7, r7, hp7, hw7, hne7, hr7⟩ :=
    step_sd_off (i := 14) (fetch_sub ctx.sl_pro (k := 35) (by decide) rfl (by omega) hp6) hp6 ctx.hm.hscr (by omega)
      ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))))) (by decide)
  obtain ⟨t8, r8, hp8, hm8, hx7_8, hr8⟩ :=
    step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 36) (by decide) rfl (by omega) hp7) hp7 (by decide)
  have ht8_cs : ∀ r, IsCalleeSaved r → t8.getReg r = s2.getReg r := fun r hcs => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr8 r hne.2.2).trans ((hr7 r).trans ((hr6 r hne.1).trans ((hr5 r hne.2.1).trans
      ((hr4 r).trans ((hr3 r hne.1).trans ((hr2 r hne.1).trans (hr1 r hne.1)))))))
  have ht8_7 : t8.getReg .x7 = BitVec.ofNat 64 c.L_mul_hi := by
    rw [hx7_8, hr7 .x22, hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22, hr3 .x22 (by decide),
        hr2 .x22 (by decide), hr1 .x22 (by decide), hs6]
  have hmax3 : ∃ t9 : State, GuardedRunsLe regions image t8 t9 2 2 ∧
      t9.pc = pcAt (base + 39) ∧ t9.mem = t8.mem ∧
      t9.getReg .x7 = BitVec.ofNat 64 (max c.L_mul_hi c.L_mul_lo) ∧
      (∀ r, r ≠ .x7 → t9.getReg r = t8.getReg r) := by
    by_cases hge : c.L_mul_lo ≤ c.L_mul_hi
    · have hcmp : (t8.getReg .x23).toNat ≤ (t8.getReg .x7).toNat := by
        rw [(ht8_cs .x23 (by decide)).trans hs7, ht8_7, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hge
      obtain ⟨u, ru, hpu, hmu, hru⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 37) (by decide) rfl (by omega) hp8) hp8 hcmp
          (pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨u, (GuardedRunsLe.of_exact ru).mono (by omega) (by omega), hpu, hmu,
        by rw [hru .x7, ht8_7]; congr 1; omega, fun r _ => hru r⟩
    · have hlt : (t8.getReg .x7).toNat < (t8.getReg .x23).toNat := by
        rw [(ht8_cs .x23 (by decide)).trans hs7, ht8_7, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨u1, ru1, hpu1, hmu1, hru1⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 37) (by decide) rfl (by omega) hp8) hp8 hlt
      obtain ⟨u2, ru2, hpu2, hmu2, hx7_u2, hru2⟩ :=
        step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 38) (by decide) rfl (by omega) hpu1) hpu1 (by decide)
      exact ⟨u2, GuardedRunsLe.of_exact (ru1.thenDo ru2), hpu2, hmu2.trans hmu1,
        by rw [hx7_u2, hru1 .x23, (ht8_cs .x23 (by decide)).trans hs7]; congr 1; omega,
        fun r hr => (hru2 r hr).trans (hru1 r)⟩
  obtain ⟨t9, r9, hp9, hm9, hx7_9, hr9⟩ := hmax3
  obtain ⟨t10, r10, hp10, hm10, hx7_10, hr10⟩ :=
    step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 39) (by decide) rfl (by omega) hp9) hp9 (by decide)
  obtain ⟨t11, r11, hp11, hm11, hx5_11, hr11⟩ :=
    step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 40) (by decide) rfl (by omega) hp10) hp10 (by decide)
  have ht11_5 : t11.getReg .x5 = BitVec.ofNat 64 (m.prodHiPtr c) := by
    rw [hx5_11, hr10 .x5 (by decide), hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5, ht6_5,
        hx7_10, hx7_9, slli3_eq_mul8' (by omega), bv64_add]
    congr 1; unfold CompRoundMem.prodHiPtr CompRoundMem.tmpBPtr CompRoundCfg.offProdHi; omega
  obtain ⟨t12, r12, hp12, hw12, hne12, hr12⟩ :=
    step_sd_off (i := 15) (fetch_sub ctx.sl_pro (k := 41) (by decide) rfl (by omega) hp11) hp11 ctx.hm.hscr (by omega)
      ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((ht8_cs .x9 (by decide)).trans hs1)))) (by decide)
  have hrun := ((GuardedRunsLe.of_exact (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).thenDo
    r9).thenDo (GuardedRunsLe.of_exact ((r10.thenDo r11).thenDo r12))
  have hm11_7 : t11.mem = t7.mem := hm11.trans (hm10.trans (hm9.trans hm8))
  have hm6_4 : t6.mem = t4.mem := hm6.trans hm5
  have hm3_0 : t3.mem = s2.mem := hm3.trans (hm2.trans hm1)
  refine ⟨t12, hrun.mono (by omega) (by omega), hp12,
    fun r hcs => by
      have hne : r ≠ .x5 ∧ r ≠ .x7 := by
        rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hr12 r).trans ((hr11 r hne.1).trans ((hr10 r hne.2).trans ((hr9 r hne.2).trans (ht8_cs r hcs)))),
    (hr12 .x5).trans ht11_5,
    by rw [hne12 _ (by omega) (by omega), show rdW t11 (m.scratch_ptr + 104) = rdW t7 (m.scratch_ptr + 104) by unfold rdW MachineState.getMem; rw [hm11_7],
      hne7 _ (by omega) (by omega), show rdW t6 (m.scratch_ptr + 104) = rdW t4 (m.scratch_ptr + 104) by unfold rdW MachineState.getMem; rw [hm6_4],
      hw4, ht3_5],
    by rw [hne12 _ (by omega) (by omega), show rdW t11 (m.scratch_ptr + 112) = rdW t7 (m.scratch_ptr + 112) by unfold rdW MachineState.getMem; rw [hm11_7],
      hw7, ht6_5],
    hw12.trans ht11_5,
    fun a ha hdisj => by
      rw [hne12 a ha (by omega), show rdW t11 a = rdW t7 a by unfold rdW MachineState.getMem; rw [hm11_7],
          hne7 a ha (by omega), show rdW t6 a = rdW t4 a by unfold rdW MachineState.getMem; rw [hm6_4],
          hne4 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hm3_0]⟩

private theorem compRound_prologue_ptrs2 {regions image base c m s0 s3}
    (ctx : CRCtx regions image base c m s0)
    (hpc : s3.pc = pcAt (base + 42))
    (hs0 : s3.getReg .x8 = BitVec.ofNat 64 m.desc_ptr)
    (hs1 : s3.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr)
    (hs5 : s3.getReg .x21 = BitVec.ofNat 64 c.L_u0)
    (hs6 : s3.getReg .x22 = BitVec.ofNat 64 c.L_mul_hi)
    (hx5 : s3.getReg .x5 = BitVec.ofNat 64 (m.prodHiPtr c))
    (hLacc : rdW s3 (m.desc_ptr + 56) = BitVec.ofNat 64 c.L_acc) :
    ∃ s4 : State, GuardedRunsLe regions image s3 s4 14 14 ∧
      s4.pc = pcAt (base + 56) ∧
      (∀ r, IsCalleeSaved r → s4.getReg r = s3.getReg r) ∧
      rdW s4 (m.scratch_ptr + 128) = BitVec.ofNat 64 (m.u0Ptr c) ∧
      rdW s4 (m.scratch_ptr + 136) = BitVec.ofNat 64 (m.accPtr c) ∧
      rdW s4 (m.scratch_ptr + 144) = BitVec.ofNat 64 (m.prodLoPtr c) ∧
      rdW s4 (m.scratch_ptr + 152) = BitVec.ofNat 64 (m.corrPtr c) ∧
      rdW s4 (m.scratch_ptr + 160) = BitVec.ofNat 64 (m.uCurPtr c) ∧
      MemOnlyIn s3 s4 (m.scratch_ptr + 128) (m.scratch_ptr + 168) := by
  have hsw : 21 ≤ c.scratchWords := by unfold CompRoundCfg.scratchWords; omega
  have hlt64 : m.scratch_ptr + 160 < 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
  have hLb := ctx.hc.hL_bound
  have hlhi := ctx.hc.L_mul_hi_lt
  obtain ⟨t1, r1, hp1, hm1, hx6_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 42) (by decide) rfl (by omega) hpc) hpc (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx5_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 43) (by decide) rfl (by omega) hp1) hp1 (by decide)
  have ht2_5 : t2.getReg .x5 = BitVec.ofNat 64 (m.u0Ptr c) := by
    rw [hx5_2, hr1 .x5 (by decide), hx5, hx6_1, hs6, slli4_eq_mul16' (by omega), bv64_add]
    congr 1; unfold CompRoundMem.u0Ptr CompRoundMem.prodHiPtr CompRoundCfg.offU0; omega
  obtain ⟨t3, r3, hp3, hw3, hne3, hr3⟩ :=
    step_sd_off (i := 16) (fetch_sub ctx.sl_pro (k := 44) (by decide) rfl (by omega) hp2) hp2 ctx.hm.hscr (by omega)
      ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)) (by decide)
  obtain ⟨t4, r4, hp4, hm4, hx6_4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 45) (by decide) rfl (by omega) hp3) hp3 (by decide)
  have ht4_6 : t4.getReg .x6 = BitVec.ofNat 64 (8 * c.L_u0) := by
    rw [hx6_4, hr3 .x21, hr2 .x21 (by decide), hr1 .x21 (by decide), hs5,
        slli3_eq_mul8' (by unfold CompRoundCfg.L_u0; omega)]
  obtain ⟨t5, r5, hp5, hm5, hx5_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 46) (by decide) rfl (by omega) hp4) hp4 (by decide)
  have ht5_5 : t5.getReg .x5 = BitVec.ofNat 64 (m.accPtr c) := by
    rw [hx5_5, hr4 .x5 (by decide), hr3 .x5, ht2_5, ht4_6, bv64_add]
    congr 1; unfold CompRoundMem.accPtr CompRoundMem.u0Ptr CompRoundCfg.offAcc; omega
  obtain ⟨t6, r6, hp6, hw6, hne6, hr6⟩ :=
    step_sd_off (i := 17) (fetch_sub ctx.sl_pro (k := 47) (by decide) rfl (by omega) hp5) hp5 ctx.hm.hscr (by omega)
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))))) (by decide)
  have ht6_8 : t6.getReg .x8 = BitVec.ofNat 64 m.desc_ptr :=
    (hr6 .x8).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)))))
  obtain ⟨t7, r7, hp7, hm7, hx7_7, hr7⟩ :=
    step_ld_off (i := 7) (fetch_sub ctx.sl_pro (k := 48) (by decide) rfl (by omega) hp6) hp6 ctx.hm.hdesc (by decide) ht6_8 (by decide) (by decide)
  have ht7_7 : t7.getReg .x7 = BitVec.ofNat 64 c.L_acc := by
    rw [hx7_7]
    have hne_a : m.desc_ptr + 56 ≠ m.scratch_ptr + 136 ∧ m.desc_ptr + 56 ≠ m.scratch_ptr + 128 := by
      rcases ctx.hm.hdisj_scrdesc with h | h <;> constructor <;> omega
    have hlt_d : m.desc_ptr + 56 < 2 ^ 64 := by have := ctx.hm.hdesc.lt_pow64; omega
    rw [hne6 _ hlt_d hne_a.1, show rdW t5 (m.desc_ptr + 56) = rdW t3 (m.desc_ptr + 56) by unfold rdW MachineState.getMem; rw [hm5, hm4],
        hne3 _ hlt_d hne_a.2, show rdW t2 (m.desc_ptr + 56) = rdW s3 (m.desc_ptr + 56) by unfold rdW MachineState.getMem; rw [hm2, hm1], hLacc]
  obtain ⟨t8, r8, hp8, hm8, hx7_8, hr8⟩ :=
    step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 49) (by decide) rfl (by omega) hp7) hp7 (by decide)
  have ht8_7 : t8.getReg .x7 = BitVec.ofNat 64 (8 * c.L_acc) := by
    rw [hx7_8, ht7_7, slli3_eq_mul8' (by omega)]
  obtain ⟨t9, r9, hp9, hm9, hx5_9, hr9⟩ :=
    step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 50) (by decide) rfl (by omega) hp8) hp8 (by decide)
  have ht9_5 : t9.getReg .x5 = BitVec.ofNat 64 (m.prodLoPtr c) := by
    rw [hx5_9, hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5, ht5_5, ht8_7, bv64_add]
    congr 1; unfold CompRoundMem.prodLoPtr CompRoundMem.accPtr CompRoundCfg.offProdLo; omega
  have ht9_9 : t9.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr :=
    (hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9).trans
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))))))))
  obtain ⟨t10, r10, hp10, hw10, hne10, hr10⟩ :=
    step_sd_off (i := 18) (fetch_sub ctx.sl_pro (k := 51) (by decide) rfl (by omega) hp9) hp9 ctx.hm.hscr (by omega) ht9_9 (by decide)
  obtain ⟨t11, r11, hp11, hm11, hx5_11, hr11⟩ :=
    step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 52) (by decide) rfl (by omega) hp10) hp10 (by decide)
  have ht11_5 : t11.getReg .x5 = BitVec.ofNat 64 (m.corrPtr c) := by
    rw [hx5_11, hr10 .x5, ht9_5, hr10 .x7, hr9 .x7 (by decide), ht8_7, bv64_add]
    congr 1; unfold CompRoundMem.corrPtr CompRoundMem.prodLoPtr CompRoundCfg.offCorr; omega
  obtain ⟨t12, r12, hp12, hw12, hne12, hr12⟩ :=
    step_sd_off (i := 19) (fetch_sub ctx.sl_pro (k := 53) (by decide) rfl (by omega) hp11) hp11 ctx.hm.hscr (by omega)
      ((hr11 .x9 (by decide)).trans ((hr10 .x9).trans ht9_9)) (by decide)
  obtain ⟨t13, r13, hp13, hm13, hx5_13, hr13⟩ :=
    step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 54) (by decide) rfl (by omega) hp12) hp12 (by decide)
  have ht13_5 : t13.getReg .x5 = BitVec.ofNat 64 (m.uCurPtr c) := by
    rw [hx5_13, hr12 .x5, ht11_5, hr12 .x6, hr11 .x6 (by decide), hr10 .x6, hr9 .x6 (by decide),
        hr8 .x6 (by decide), hr7 .x6 (by decide), hr6 .x6, hr5 .x6 (by decide), ht4_6, bv64_add]
    congr 1; unfold CompRoundMem.uCurPtr CompRoundMem.corrPtr CompRoundCfg.offUCur; omega
  obtain ⟨t14, r14, hp14, hw14, hne14, hr14⟩ :=
    step_sd_off (i := 20) (fetch_sub ctx.sl_pro (k := 55) (by decide) rfl (by omega) hp13) hp13 ctx.hm.hscr (by omega)
      ((hr13 .x9 (by decide)).trans ((hr12 .x9).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9).trans ht9_9)))) (by decide)
  have hrun := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
    r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14
  have hmem_step : ∀ a, a < 2 ^ 64 →
      a ≠ m.scratch_ptr + 160 → a ≠ m.scratch_ptr + 152 → a ≠ m.scratch_ptr + 144 →
      a ≠ m.scratch_ptr + 136 → a ≠ m.scratch_ptr + 128 → rdW t14 a = rdW s3 a := fun a ha h1 h2 h3 h4 h5 => by
    rw [hne14 a ha h1, show rdW t13 a = rdW t12 a by unfold rdW MachineState.getMem; rw [hm13],
        hne12 a ha h2, show rdW t11 a = rdW t10 a by unfold rdW MachineState.getMem; rw [hm11],
        hne10 a ha h3, show rdW t9 a = rdW t6 a by unfold rdW MachineState.getMem; rw [hm9, hm8, hm7],
        hne6 a ha h4, show rdW t5 a = rdW t3 a by unfold rdW MachineState.getMem; rw [hm5, hm4],
        hne3 a ha h5]; unfold rdW MachineState.getMem; rw [hm2, hm1]
  refine ⟨t14, GuardedRunsLe.of_exact hrun, hp14,
    fun r hcs => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
        rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hr14 r).trans ((hr13 r hne.1).trans ((hr12 r).trans ((hr11 r hne.1).trans ((hr10 r).trans
        ((hr9 r hne.1).trans ((hr8 r hne.2.2).trans ((hr7 r hne.2.2).trans ((hr6 r).trans
          ((hr5 r hne.1).trans ((hr4 r hne.2.1).trans ((hr3 r).trans ((hr2 r hne.1).trans (hr1 r hne.2.1))))))))))))),
    by rw [hne14 _ (by omega) (by omega), show rdW t13 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [hm13],
      hne12 _ (by omega) (by omega), show rdW t11 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm11],
      hne10 _ (by omega) (by omega), show rdW t9 _ = rdW t6 _ by unfold rdW MachineState.getMem; rw [hm9, hm8, hm7],
      hne6 _ (by omega) (by omega), show rdW t5 _ = rdW t3 _ by unfold rdW MachineState.getMem; rw [hm5, hm4], hw3, ht2_5],
    by rw [hne14 _ (by omega) (by omega), show rdW t13 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [hm13],
      hne12 _ (by omega) (by omega), show rdW t11 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm11],
      hne10 _ (by omega) (by omega), show rdW t9 _ = rdW t6 _ by unfold rdW MachineState.getMem; rw [hm9, hm8, hm7], hw6, ht5_5],
    by rw [hne14 _ (by omega) (by omega), show rdW t13 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [hm13],
      hne12 _ (by omega) (by omega), show rdW t11 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm11], hw10, ht9_5],
    by rw [hne14 _ (by omega) (by omega), show rdW t13 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [hm13], hw12, ht11_5],
    hw14.trans ht13_5,
    fun a ha hdisj => hmem_step a ha (by omega) (by omega) (by omega) (by omega) (by omega)⟩

theorem compRound_prologue {regions image base c m s0}
    (ctx : CRCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ s4 : State, GuardedRunsLe regions image s0 s4 56 57 ∧
      s4.pc = pcAt (base + 56) ∧ CRInv c m s0 s4 := by
  have hsw : 21 ≤ c.scratchWords := by unfold CompRoundCfg.scratchWords; omega
  obtain ⟨s1, r1, hp1, hs0_1, hs1_1, hva1, hs0s, hs1s, hs2s, hs3s, hs4s, hs5s, hs6s, hs7s,
          hs8s, hs9s, hs10s, hs11s, hm1⟩ := compRound_prologue_save ctx hpc hx10
  have hdesc1 : m.DescMatches c s1 := by
    have hd : ∀ j < 13, rdW s1 (m.desc_ptr + 8 * j) = rdW s0 (m.desc_ptr + 8 * j) := fun j hj =>
      hm1.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hdisj_scrdesc with h | h <;> omega)
    exact ⟨(hd 0 (by decide)).trans ctx.hdesc.1, (hd 1 (by decide)).trans ctx.hdesc.2.1,
      (hd 2 (by decide)).trans ctx.hdesc.2.2.1, (hd 3 (by decide)).trans ctx.hdesc.2.2.2.1,
      (hd 4 (by decide)).trans ctx.hdesc.2.2.2.2.1, (hd 5 (by decide)).trans ctx.hdesc.2.2.2.2.2.1,
      (hd 6 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1, (hd 7 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.1,
      (hd 8 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.1, (hd 9 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.1,
      (hd 10 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.1, (hd 11 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.2.1,
      (hd 12 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨s2, r2, hp2, hm2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hs6_2, hs7_2, hs11_2⟩ :=
    compRound_prologue_dims ctx hp1 hs0_1 hs1_1 hdesc1
  obtain ⟨s3, r3, hp3, hcs3, hx5_3, hpA, hpB, hpPH, hm3⟩ :=
    compRound_prologue_ptrs1 ctx hp2 hs1_2 hs2_2 hs6_2 hs7_2 hs11_2
  have hLacc3 : rdW s3 (m.desc_ptr + 56) = BitVec.ofNat 64 c.L_acc := by
    rw [hm3.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hdisj_scrdesc with h | h <;> omega)]
    unfold rdW MachineState.getMem; rw [hm2]; exact hdesc1.2.2.2.2.2.2.2.1
  obtain ⟨s4, r4, hp4, hcs4, hpU0, hpAcc, hpPL, hpCr, hpUC, hm4⟩ :=
    compRound_prologue_ptrs2 ctx hp3 ((hcs3 .x8 (by decide)).trans hs0_2) ((hcs3 .x9 (by decide)).trans hs1_2)
      ((hcs3 .x21 (by decide)).trans hs5_2) ((hcs3 .x22 (by decide)).trans hs6_2) hx5_3 hLacc3
  have hsv : ∀ j < 13, rdW s4 (m.scratch_ptr + 8 * j) = rdW s1 (m.scratch_ptr + 8 * j) := fun j hj => by
    have hlt64 : m.scratch_ptr + 8 * j < 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
    rw [hm4.rdW_eq hlt64 (by omega), hm3.rdW_eq hlt64 (by omega)]; unfold rdW MachineState.getMem; rw [hm2]
  have hp3 : ∀ j, 13 ≤ j → j < 16 → rdW s4 (m.scratch_ptr + 8 * j) = rdW s3 (m.scratch_ptr + 8 * j) := fun j hj1 hj2 =>
    hm4.rdW_eq (by have := ctx.hm.hscr.lt_pow64; omega) (by omega)
  have hmod : MemExcept s0 s4 (m.ModRange c) :=
    (((MemExcept.of_memOnlyIn hm1 (fun _ h1 h2 => Or.inr ⟨h1, by omega⟩)).trans
      (MemExcept.of_mem_eq hm2 _)).trans
      (MemExcept.of_memOnlyIn hm3 (fun _ h1 h2 => Or.inr ⟨by omega, by omega⟩))).trans
      (MemExcept.of_memOnlyIn hm4 (fun _ h1 h2 => Or.inr ⟨by omega, by omega⟩))
  exact ⟨s4, (((r1.thenDo r2).thenDo r3).thenDo r4).mono (by omega) (by omega), hp4,
    { hs0 := (hcs4 .x8 (by decide)).trans ((hcs3 .x8 (by decide)).trans hs0_2)
    , hs1 := (hcs4 .x9 (by decide)).trans ((hcs3 .x9 (by decide)).trans hs1_2)
    , hs2 := (hcs4 .x18 (by decide)).trans ((hcs3 .x18 (by decide)).trans hs2_2)
    , hs3 := (hcs4 .x19 (by decide)).trans ((hcs3 .x19 (by decide)).trans hs3_2)
    , hs4 := (hcs4 .x20 (by decide)).trans ((hcs3 .x20 (by decide)).trans hs4_2)
    , hs5 := (hcs4 .x21 (by decide)).trans ((hcs3 .x21 (by decide)).trans hs5_2)
    , hs6 := (hcs4 .x22 (by decide)).trans ((hcs3 .x22 (by decide)).trans hs6_2)
    , hs7 := (hcs4 .x23 (by decide)).trans ((hcs3 .x23 (by decide)).trans hs7_2)
    , hs11 := (hcs4 .x27 (by decide)).trans ((hcs3 .x27 (by decide)).trans hs11_2)
    , hsave_ra := (hsv 0 (by decide)).trans hva1, hsave_s0 := (hsv 1 (by decide)).trans hs0s
    , hsave_s1 := (hsv 2 (by decide)).trans hs1s, hsave_s2 := (hsv 3 (by decide)).trans hs2s
    , hsave_s3 := (hsv 4 (by decide)).trans hs3s, hsave_s4 := (hsv 5 (by decide)).trans hs4s
    , hsave_s5 := (hsv 6 (by decide)).trans hs5s, hsave_s6 := (hsv 7 (by decide)).trans hs6s
    , hsave_s7 := (hsv 8 (by decide)).trans hs7s, hsave_s8 := (hsv 9 (by decide)).trans hs8s
    , hsave_s9 := (hsv 10 (by decide)).trans hs9s, hsave_s10 := (hsv 11 (by decide)).trans hs10s
    , hsave_s11 := (hsv 12 (by decide)).trans hs11s
    , hptr_tmpA := (hp3 13 (by decide) (by decide)).trans hpA
    , hptr_tmpB := (hp3 14 (by decide) (by decide)).trans hpB
    , hptr_prodHi := (hp3 15 (by decide) (by decide)).trans hpPH
    , hptr_u0 := hpU0, hptr_acc := hpAcc, hptr_prodLo := hpPL, hptr_corr := hpCr, hptr_uCur := hpUC
    , hmod := hmod }⟩

theorem compRound_epilogue {regions image base c m s0 st ret}
    (ctx : CRCtx regions image base c m s0) (inv : CRInv c m s0 st)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hra : s0.getReg .x1 = pcAt ret)
    (hpc : st.pc = pcAt (base + 176)) :
    ∃ sf : State, GuardedRunsLe regions image st sf 14 14 ∧
      sf.pc = pcAt ret ∧ sf.mem = st.mem ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hsw : 21 ≤ c.scratchWords := by unfold CompRoundCfg.scratchWords; omega
  have hs1 := inv.hs1
  obtain ⟨t1, r1, hp1, hm1, h1, hr1⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_epi (k := 0) (by decide) rfl (by omega) hpc) hpc ctx.hm.hscr.toRead (by omega) hs1 (by decide) (by decide)
  obtain ⟨t2, r2, hp2, hm2, h2, hr2⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_epi (k := 1) (by decide) rfl (by omega) hp1) hp1 ctx.hm.hscr.toRead (by omega) ((hr1 .x9 (by decide)).trans hs1) (by decide) (by decide)
  obtain ⟨t3, r3, hp3, hm3, h3, hr3⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_epi (k := 2) (by decide) rfl (by omega) hp2) hp2 ctx.hm.hscr.toRead (by omega) ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)) (by decide) (by decide)
  obtain ⟨t4, r4, hp4, hm4, h4, hr4⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_epi (k := 3) (by decide) rfl (by omega) hp3) hp3 ctx.hm.hscr.toRead (by omega) ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))) (by decide) (by decide)
  obtain ⟨t5, r5, hp5, hm5, h5, hr5⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_epi (k := 4) (by decide) rfl (by omega) hp4) hp4 ctx.hm.hscr.toRead (by omega) ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))) (by decide) (by decide)
  obtain ⟨t6, r6, hp6, hm6, h6, hr6⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_epi (k := 5) (by decide) rfl (by omega) hp5) hp5 ctx.hm.hscr.toRead (by omega) ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))))) (by decide) (by decide)
  obtain ⟨t7, r7, hp7, hm7, h7, hr7⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_epi (k := 6) (by decide) rfl (by omega) hp6) hp6 ctx.hm.hscr.toRead (by omega) ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))))) (by decide) (by decide)
  obtain ⟨t8, r8, hp8, hm8, h8, hr8⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_epi (k := 7) (by decide) rfl (by omega) hp7) hp7 ctx.hm.hscr.toRead (by omega) ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))))))) (by decide) (by decide)
  obtain ⟨t9, r9, hp9, hm9, h9, hr9⟩ := step_ld_off (i := 9) (fetch_sub ctx.sl_epi (k := 8) (by decide) rfl (by omega) hp8) hp8 ctx.hm.hscr.toRead (by omega) ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))))))) (by decide) (by decide)
  obtain ⟨t10, r10, hp10, hm10, h10, hr10⟩ := step_ld_off (i := 10) (fetch_sub ctx.sl_epi (k := 9) (by decide) rfl (by omega) hp9) hp9 ctx.hm.hscr.toRead (by omega) ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))))))))) (by decide) (by decide)
  obtain ⟨t11, r11, hp11, hm11, h11, hr11⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_epi (k := 10) (by decide) rfl (by omega) hp10) hp10 ctx.hm.hscr.toRead (by omega) ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))))))))) (by decide) (by decide)
  obtain ⟨t12, r12, hp12, hm12, h12, hr12⟩ := step_ld_off (i := 12) (fetch_sub ctx.sl_epi (k := 11) (by decide) rfl (by omega) hp11) hp11 ctx.hm.hscr.toRead (by omega) ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))))))))))) (by decide) (by decide)
  obtain ⟨t13, r13, hp13, hm13, h13, hr13⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_epi (k := 12) (by decide) rfl (by omega) hp12) hp12 ctx.hm.hscr.toRead (by omega) ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))))))))))) (by decide) (by decide)
  have hm_all : t13.mem = st.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))
  have h13_ra : t13.getReg .x1 = pcAt ret := by
    rw [hr13 .x1 (by decide), hr12 .x1 (by decide), hr11 .x1 (by decide), hr10 .x1 (by decide),
        hr9 .x1 (by decide), hr8 .x1 (by decide), hr7 .x1 (by decide), hr6 .x1 (by decide),
        hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), h1, inv.hsave_ra, hra]
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_sub ctx.sl_epi (k := 13) (by decide) rfl (by omega) hp13) hp13 h13_ra hret
  have hrun := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
    r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo rsf
  refine ⟨sf, GuardedRunsLe.of_exact hrun, hpf, hmf.trans hm_all, fun r hcs => ?_⟩
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hrf .x1).trans (h13_ra.trans hra.symm)
  · rw [hrf .x8, hr13 .x8 (by decide), hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), h2]; unfold rdW MachineState.getMem; rw [hm1]; exact inv.hsave_s0
  · rw [hrf .x9, h13]; unfold rdW MachineState.getMem; rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact inv.hsave_s1
  · rw [hrf .x18, hr13 .x18 (by decide), hr12 .x18 (by decide), hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), h3]; unfold rdW MachineState.getMem; rw [hm2, hm1]; exact inv.hsave_s2
  · rw [hrf .x19, hr13 .x19 (by decide), hr12 .x19 (by decide), hr11 .x19 (by decide), hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), h4]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]; exact inv.hsave_s3
  · rw [hrf .x20, hr13 .x20 (by decide), hr12 .x20 (by decide), hr11 .x20 (by decide), hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide), h5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact inv.hsave_s4
  · rw [hrf .x21, hr13 .x21 (by decide), hr12 .x21 (by decide), hr11 .x21 (by decide), hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide), h6]; unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]; exact inv.hsave_s5
  · rw [hrf .x22, hr13 .x22 (by decide), hr12 .x22 (by decide), hr11 .x22 (by decide), hr10 .x22 (by decide), hr9 .x22 (by decide), hr8 .x22 (by decide), h7]; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact inv.hsave_s6
  · rw [hrf .x23, hr13 .x23 (by decide), hr12 .x23 (by decide), hr11 .x23 (by decide), hr10 .x23 (by decide), hr9 .x23 (by decide), h8]; unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact inv.hsave_s7
  · rw [hrf .x24, hr13 .x24 (by decide), hr12 .x24 (by decide), hr11 .x24 (by decide), hr10 .x24 (by decide), h9]; unfold rdW MachineState.getMem; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact inv.hsave_s8
  · rw [hrf .x25, hr13 .x25 (by decide), hr12 .x25 (by decide), hr11 .x25 (by decide), h10]; unfold rdW MachineState.getMem; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact inv.hsave_s9
  · rw [hrf .x26, hr13 .x26 (by decide), hr12 .x26 (by decide), h11]; unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact inv.hsave_s10
  · rw [hrf .x27, hr13 .x27 (by decide), h12]; unfold rdW MachineState.getMem; rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact inv.hsave_s11

-- =====================================================================

end Compressor.Primal
