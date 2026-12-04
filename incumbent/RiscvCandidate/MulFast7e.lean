import RiscvCandidate.MulFastBits

/-!
Definitions shared by the eighth `mul64` fast path modules: immediate extensions, the column
words and carries of the four-word × four-word schedule, and the length expression.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

theorem ext16k : signExtend12 (16 : BitVec 12) = 16#64 := by decide
theorem ext24k : signExtend12 (24 : BitVec 12) = 24#64 := by decide
theorem ext32k : signExtend12 (32 : BitVec 12) = 32#64 := by decide
theorem ext40k : signExtend12 (40 : BitVec 12) = 40#64 := by decide
theorem ext48k : signExtend12 (48 : BitVec 12) = 48#64 := by decide
theorem ext56k : signExtend12 (56 : BitVec 12) = 56#64 := by decide
theorem ext64k : signExtend12 (64 : BitVec 12) = 64#64 := by decide
theorem ext72k : signExtend12 (72 : BitVec 12) = 72#64 := by decide
theorem ext80k : signExtend12 (80 : BitVec 12) = 80#64 := by decide
theorem ext88k : signExtend12 (88 : BitVec 12) = 88#64 := by decide
theorem ext96k : signExtend12 (96 : BitVec 12) = 96#64 := by decide
theorem ext104k : signExtend12 (104 : BitVec 12) = 104#64 := by decide
theorem ext112k : signExtend12 (112 : BitVec 12) = 112#64 := by decide
theorem ext120k : signExtend12 (120 : BitVec 12) = 120#64 := by decide
theorem ext128k : signExtend12 (128 : BitVec 12) = 128#64 := by decide
theorem ext136k : signExtend12 (136 : BitVec 12) = 136#64 := by decide
theorem ext0k : signExtend12 (0 : BitVec 12) = 0#64 := by decide
theorem ext8k : signExtend12 (8 : BitVec 12) = 8#64 := by decide

def fW1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := colW (rv64_mulhu a0 b0) (a0 * b1) [a1 * b0]
def fC1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := colC (rv64_mulhu a0 b0) (a0 * b1) [a1 * b0]
def fT2 (a0 a1 a2 b0 b1 b2 : BitVec 64) : List (BitVec 64) := [rv64_mulhu a1 b0, a0 * b2, a1 * b1, a2 * b0]
def fW2 (a0 a1 a2 b0 b1 b2 : BitVec 64) : BitVec 64 := colW (rv64_mulhu a0 b1) (fC1 a0 a1 b0 b1) (fT2 a0 a1 a2 b0 b1 b2)
def fC2 (a0 a1 a2 b0 b1 b2 : BitVec 64) : BitVec 64 := colC (rv64_mulhu a0 b1) (fC1 a0 a1 b0 b1) (fT2 a0 a1 a2 b0 b1 b2)
def fT3 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : List (BitVec 64) :=
  [rv64_mulhu a1 b1, rv64_mulhu a2 b0, a0 * b3, a1 * b2, a2 * b1, a3 * b0]
def fW3 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : BitVec 64 :=
  colW (rv64_mulhu a0 b2) (fC2 a0 a1 a2 b0 b1 b2) (fT3 a0 a1 a2 a3 b0 b1 b2 b3)
def fC3 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : BitVec 64 :=
  colC (rv64_mulhu a0 b2) (fC2 a0 a1 a2 b0 b1 b2) (fT3 a0 a1 a2 a3 b0 b1 b2 b3)


def fT4 (a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : List (BitVec 64) :=
  [rv64_mulhu a1 b2, rv64_mulhu a2 b1, rv64_mulhu a3 b0, a1 * b3, a2 * b2, a3 * b1]
def fW4 (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 := colW (rv64_mulhu a0 b3) c (fT4 a1 a2 a3 b0 b1 b2 b3)
def fC4 (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 := colC (rv64_mulhu a0 b3) c (fT4 a1 a2 a3 b0 b1 b2 b3)
def fT5 (a2 a3 b1 b2 b3 : BitVec 64) : List (BitVec 64) := [rv64_mulhu a2 b2, rv64_mulhu a3 b1, a2 * b3, a3 * b2]
def fW5 (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  colW (rv64_mulhu a1 b3) (fC4 a0 a1 a2 a3 b0 b1 b2 b3 c) (fT5 a2 a3 b1 b2 b3)
def fC5 (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  colC (rv64_mulhu a1 b3) (fC4 a0 a1 a2 a3 b0 b1 b2 b3 c) (fT5 a2 a3 b1 b2 b3)
def fW6 (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  colW (rv64_mulhu a2 b3) (fC5 a0 a1 a2 a3 b0 b1 b2 b3 c) [rv64_mulhu a3 b2, a3 * b3]
def fC6 (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  colC (rv64_mulhu a2 b3) (fC5 a0 a1 a2 a3 b0 b1 b2 b3 c) [rv64_mulhu a3 b2, a3 * b3]
def fW7 (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  rv64_mulhu a3 b3 + fC6 a0 a1 a2 a3 b0 b1 b2 b3 c

/-- The length the tail computes from the top two words. -/
def ffLenE (w6 w7 : BitVec 64) : BitVec 64 :=
  (((if (0#64).ult (BitVec.ofNat 64 (w6.toNat / 2 ^ 32) ||| w7) = true then (1 : BitVec 64) else 0) + (if (0#64).ult (w7) = true then (1 : BitVec 64) else 0)) + (if (0#64).ult (BitVec.ofNat 64 (w7.toNat / 2 ^ 32)) = true then (1 : BitVec 64) else 0)) + signExtend12 13

end HermiteSVP.RiscvCandidate.MulWide
