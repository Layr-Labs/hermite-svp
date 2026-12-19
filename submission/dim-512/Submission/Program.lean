import InputLayout
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumn

open Riscv RiscvCandidate RiscvZkvm.Rv64

/-- Gather the first basis column and sign-extend each entry into its output slot. -/
def program : Image := ⟨[
  0x00369913, -- 0  slli s2, a3, 3
  0x03260933, -- 1  mul  s2, a2, s2
  0x00850493, -- 2  addi s1, a0, 8
  0x00058513, -- 3  addi a0, a1, 0
  0x00060593, -- 4  addi a1, a2, 0
  0x00048993, -- 5  addi s3, s1, 0       row_loop
  0x00050a13, -- 6  addi s4, a0, 0
  0x00068413, -- 7  addi s0, a3, 0
  0x0009b383, -- 8  ld   t2, 0(s3)       copy_loop
  0x007a3023, -- 9  sd   t2, 0(s4)
  0x00898993, -- 10 addi s3, s3, 8
  0x008a0a13, -- 11 addi s4, s4, 8
  0xfff40413, -- 12 addi s0, s0, -1
  0xfe0416e3, -- 13 bne  s0, zero, copy_loop
  0xff89b383, -- 14 ld   t2, -8(s3)
  0x43f3da93, -- 15 srai s5, t2, 63
  0x40d70b33, -- 16 sub  s6, a4, a3
  0x000b0a63, -- 17 beq  s6, zero, row_done  fill_test
  0x015a3023, -- 18 sd   s5, 0(s4)
  0x008a0a13, -- 19 addi s4, s4, 8
  0xfffb0b13, -- 20 addi s6, s6, -1
  0xff1ff06f, -- 21 jal  zero, fill_test
  0x012484b3, -- 22 add  s1, s1, s2     row_done
  0x000a0513, -- 23 addi a0, s4, 0
  0xfff58593, -- 24 addi a1, a1, -1
  0xfa0598e3, -- 25 bne  a1, zero, row_loop
  0x00100293, -- 26 addi t0, zero, 1
  0x00000513, -- 27 addi a0, zero, 0
  0x00000073  -- 28 ecall
], []⟩

abbrev word := BitVec.ofNat 64

/-- Byte address of limb `t` of the first-column entry in row `i`. -/
def src (p k i t : Nat) : Nat :=
  DIMENSION_INPUT_BASE + 8 * ((k * i) * inputLimbs p + t + 1)

/-- Byte address of output limb `u` in row `i`. -/
def dst (p k a b i u : Nat) : Nat :=
  riscvDimensionOutputBase p k + 8 * (i * outputLimbs p a b + u)

def stride (p k : Nat) : Nat := 8 * (k * inputLimbs p)

@[simp] theorem program_byteSize : program.byteSize = 116 := by decide

theorem program_dataBase : Riscv.dataBase program = 2^64 := by
  unfold Riscv.dataBase Riscv.MEMORY_BYTES
  have h : program.data.length = 0 := rfl
  rw [h]
  norm_num

end HermiteSVP.FirstColumn
