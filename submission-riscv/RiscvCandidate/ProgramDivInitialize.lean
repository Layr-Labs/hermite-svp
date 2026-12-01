import RiscvCandidate.ProgramDivPrepare

/-! The actual division setup clears the quotient and remainder before scanning. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def remainderCallEnd (state : State) : State :=
  execInstrBr (execInstrBr state (.LUI .x10 536)) (.JAL .x1 (-1400))

theorem run_remainderCall (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 866)) :
    Runs Program.image state (remainderCallEnd state) 2 2 := by
  let middle := execInstrBr state (.LUI .x10 536)
  have first : Runs Program.image state middle 1 1 := by
    apply Runs.ordinary (instruction := .base (.LUI .x10 536))
    · exact fetch_of_code Program.image state 866 _ (by decide) pc (by rfl)
    · rfl
  have second : Runs Program.image middle (remainderCallEnd state) 1 1 := by
    apply Runs.ordinary (instruction := .base (.JAL .x1 (-1400)))
    · apply fetch_of_code Program.image middle 867 _ (by decide)
      · simp [middle, execInstrBr, MachineState.setPC, pc]
      · rfl
    · rfl
  exact first.thenDo second

theorem remainderCallEnd_target (state : State) :
    (remainderCallEnd state).getReg .x10 = remainderAddress := rfl

theorem remainderCallEnd_return (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 866)) :
    (remainderCallEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 868) := by
  simp [remainderCallEnd, execInstrBr, MachineState.setReg, MachineState.getReg,
    MachineState.setPC, pc]

theorem remainderCallEnd_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 866)) :
    (remainderCallEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 517) := by
  simp [remainderCallEnd, execInstrBr, MachineState.setReg, MachineState.setPC, pc,
    signExtend21]

theorem remainderCallEnd_registers (state : State) (reg : Reg)
    (h1 : reg ≠ .x1) (h10 : reg ≠ .x10) :
    (remainderCallEnd state).getReg reg = state.getReg reg := by
  simp [remainderCallEnd, execInstrBr, MachineState.setReg, MachineState.getReg,
    MachineState.setPC, h1, h10]

theorem remainderCallEnd_memory (state : State) (address : Word) :
    (remainderCallEnd state).getMem address = state.getMem address := rfl

def initializeEnd (state : State) : State :=
  zeroEnd (remainderCallEnd (zeroEnd (prepareEnd state)))

theorem quotientZero_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 854))
    (positive : state.getMem (state.getReg .x12 + 8) ≠ 0)
    (unsigned : state.getMem (state.getReg .x12) = 0) :
    (zeroEnd (prepareEnd state)).pc = BitVec.ofNat 64 (4096 + 4 * 866) := by
  rw [zeroEnd_pc, prepareEnd_return state pc positive unsigned]
  rfl

theorem run_initialize (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 854))
    (quotientSafe : SlotSafe (state.getReg .x10))
    (numeratorSafe : SlotSafe (state.getReg .x11))
    (denominatorSafe : SlotSafe (state.getReg .x12))
    (remainderSafe : SlotSafe remainderAddress)
    (positive : state.getMem (state.getReg .x12 + 8) ≠ 0)
    (unsigned : state.getMem (state.getReg .x12) = 0) :
    Runs Program.image state (initializeEnd state) 20 20 := by
  have prepare := run_prepare state pc numeratorSafe denominatorSafe positive unsigned
  have quotient := run_zero (prepareEnd state) (prepareEnd_pc state pc positive unsigned)
    (by
      rw [prepareEnd_register state .x10 (by decide)]
      simpa [prepareRegister, wordAddress] using slotWord_access quotientSafe 0 (by decide))
    (by
      rw [prepareEnd_register state .x10 (by decide)]
      simpa [prepareRegister, wordAddress] using slotWord_access quotientSafe 1 (by decide))
  have call := run_remainderCall (zeroEnd (prepareEnd state))
    (quotientZero_pc state pc positive unsigned)
  have remainder := run_zero (remainderCallEnd (zeroEnd (prepareEnd state)))
    (remainderCallEnd_pc _ (quotientZero_pc state pc positive unsigned))
    (by rw [remainderCallEnd_target]; simpa [wordAddress] using slotWord_access remainderSafe 0 (by decide))
    (by rw [remainderCallEnd_target]; simpa [wordAddress] using slotWord_access remainderSafe 1 (by decide))
  exact ((prepare.thenDo quotient).thenDo call).thenDo remainder

theorem initializeEnd_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 854))
    (positive : state.getMem (state.getReg .x12 + 8) ≠ 0)
    (unsigned : state.getMem (state.getReg .x12) = 0) :
    (initializeEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 868) := by
  rw [initializeEnd, zeroEnd_pc, remainderCallEnd_return _
    (quotientZero_pc state pc positive unsigned)]
  rfl

theorem initializeEnd_register (state : State) (reg : Reg)
    (h1 : reg ≠ .x1) (h10 : reg ≠ .x10) :
    (initializeEnd state).getReg reg = prepareRegister state 12 reg := by
  rw [initializeEnd, zeroEnd_registers, remainderCallEnd_registers _ reg h1 h10,
    zeroEnd_registers, prepareEnd_register state reg h1]

theorem initializeEnd_memory (state : State) (address : Word) :
    (initializeEnd state).getMem address =
      if address = remainderAddress + 8 ∨ address = remainderAddress ∨
        address = state.getReg .x10 + 8 ∨ address = state.getReg .x10 then 0
      else state.getMem address := by
  rw [initializeEnd, zeroEnd_memory, remainderCallEnd_target, remainderCallEnd_memory,
    zeroEnd_memory, prepareEnd_memory, prepareEnd_register state .x10 (by decide)]
  simp only [prepareRegister]
  split_ifs <;> simp_all

theorem initializeEnd_remainder (state : State) :
    Stores (initializeEnd state) remainderAddress false [] := by
  rw [initializeEnd]
  simpa only [remainderCallEnd_target] using
    zeroEnd_stores (remainderCallEnd (zeroEnd (prepareEnd state)))

theorem initializeEnd_quotient (state : State) :
    Stores (initializeEnd state) (state.getReg .x10) false [] := by
  simp [Stores, initializeEnd_memory, ValidLimbs]

theorem initializeEnd_counter (state : State) (negative : Bool) (digits : List Nat)
    (stored : Stores state (state.getReg .x11) negative digits) :
    (initializeEnd state).getReg .x20 = BitVec.ofNat 64 (32 * digits.length) := by
  rw [initializeEnd_register state .x20 (by decide) (by decide)]
  simp only [prepareRegister, if_pos (by decide : 6 ≤ 12), stored.2.1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have room := stored.2.2.1
  have bound : digits.length < 2 ^ 64 := by change digits.length ≤ 256 at room; omega
  rw [Nat.mod_eq_of_lt bound]
  congr 1
  omega

attribute [irreducible] remainderCallEnd initializeEnd

end HermiteSVP.RiscvCandidate.ProgramDiv
