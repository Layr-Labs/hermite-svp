import RiscvMachine

/-! Kernel-checked regressions for the reused RV64IM executor. -/

namespace HermiteSVP.Riscv.Tests

open RiscvZkvm.Rv64

private def haltImage : Image := { code := [0x00000073], data := [] }

private def haltReady : State :=
  initialMachine.setReg .x5 1

/-! HALT consumes one cycle. A nonzero exit code and the removed oracle/random
syscalls fail, rather than becoming silent no-ops. -/

example : (execute haltImage 1 haltReady).exit = .success ∧
    (execute haltImage 1 haltReady).cycles = 1 := by
  decide

example : (execute haltImage 0 haltReady).exit = .unfinished := by
  decide

example : (execute haltImage 1 (haltReady.setReg .x10 1)).exit = .failure := by
  decide

example : (execute haltImage 1 initialMachine).exit = .failure := by
  decide

example : (execute haltImage 1 (initialMachine.setReg .x5 2)).exit = .failure := by
  decide

example : decodeInstruction 0x00101073 = none := by
  rfl

example : (execute { code := [0x00100073], data := [] } 1 haltReady).exit = .failure := by
  decide

example : (execute { code := [], data := [] } 1 haltReady).exit = .failure := by
  decide

/-! x0 is fixed at zero even if a program tries to write it. Data accesses must
be naturally aligned and lie entirely below the 64-GiB memory ceiling. -/

example (state : State) : state.setReg .x0 999 = state := by
  rfl

example (state : State) : (state.setReg .x0 999).getReg .x0 = 0 := by
  rfl

example : ordinaryStep (initialMachine.setReg .x11 1)
    (.base (.LD .x10 .x11 0)) = none := by
  rfl

example : ordinaryStep (initialMachine.setReg .x11 (BitVec.ofNat 64 MEMORY_BYTES))
    (.base (.LD .x10 .x11 0)) = none := by
  rfl

example : accessValid (BitVec.ofNat 64 (MEMORY_BYTES - 8)) 8 = true ∧
    accessValid (BitVec.ofNat 64 (MEMORY_BYTES - 4)) 8 = false := by
  decide

/-! `mul t1,t2,s0; ecall`: multiplication changes the register and charges four
cycles; the successful HALT adds one. One instruction of fuel cannot finish. -/

private def multiplyThenHalt : Image :=
  { code := [0x02838333, 0x00000073], data := [] }

private def multiplyInput : State :=
  (haltReady.setReg .x7 7).setReg .x8 9

example : (execute multiplyThenHalt 2 multiplyInput).exit = .success ∧
    (execute multiplyThenHalt 2 multiplyInput).cycles = 5 ∧
    (execute multiplyThenHalt 2 multiplyInput).state.getReg .x6 = 63 := by
  decide

example : (execute multiplyThenHalt 1 multiplyInput).exit = .unfinished ∧
    (execute multiplyThenHalt 1 multiplyInput).cycles = 4 := by
  decide

/-! The reference's word-operation division-by-zero corrections are retained. -/

example : wordResult .div 7 0 = BitVec.allOnes 32 ∧
    wordResult .rem 7 0 = 7 := by
  decide

end HermiteSVP.Riscv.Tests
