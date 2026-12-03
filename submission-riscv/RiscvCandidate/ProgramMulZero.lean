import RiscvCandidate.ProgramMulPrepare
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory
set_option maxRecDepth 4096

def zeroCallFirst (state : State) : State := execInstrBr state (.ADDI .x10 .x16 0)
def zeroCallEnd (state : State) : State :=
  execInstrBr (zeroCallFirst state) (.JAL .x1 (-1044))

theorem zeroCall_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 777)) :
    (zeroCallEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 517) := by
  simp [zeroCallEnd, zeroCallFirst, execInstrBr, MachineState.setPC, signExtend21, pc]

theorem zeroCall_return (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 777)) :
    (zeroCallEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 779) := by
  simp [zeroCallEnd, zeroCallFirst, execInstrBr, MachineState.setPC,
    MachineState.setReg, MachineState.getReg, pc]

theorem zeroCall_destination (state : State) :
    (zeroCallEnd state).getReg .x10 = state.getReg .x16 := by
  simp [zeroCallEnd, zeroCallFirst, execInstrBr, MachineState.setPC,
    MachineState.setReg, MachineState.getReg, signExtend12]

theorem zeroCall_memory (state : State) (address : BitVec 64) :
    (zeroCallEnd state).getMem address = state.getMem address := rfl

theorem zeroCall_register_frame (state : State) (reg : Reg)
    (h1 : reg ≠ .x1) (h10 : reg ≠ .x10) :
    (zeroCallEnd state).getReg reg = state.getReg reg := by
  simp [zeroCallEnd, zeroCallFirst, execInstrBr, MachineState.setPC,
    MachineState.setReg, MachineState.getReg, h1, h10]

theorem run_zeroCall (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 777)) :
    Runs Program.image state (zeroCallEnd state) 2 2 := by
  have first : Runs Program.image state (zeroCallFirst state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image state 777 (.base (.ADDI .x10 .x16 0))
      (by decide) pc (by rfl)) (by rfl)
  have second : Runs Program.image (zeroCallFirst state) (zeroCallEnd state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image (zeroCallFirst state) 778
      (.base (.JAL .x1 (-1044))) (by decide)
      (by simp [zeroCallFirst, execInstrBr, MachineState.setPC, pc]) (by rfl)) (by rfl)
  exact first.thenDo second

theorem run_zeroTail (state : State) (leftSign rightSign : Bool) (leftDigits rightDigits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 777))
    (safe : SlotSafe (state.getReg .x16))
    (value : signedLimbValue leftSign leftDigits * signedLimbValue rightSign rightDigits = 0) :
    Runs Program.image state (ProgramMemory.zeroEnd (zeroCallEnd state)) 5 5 ∧
    ProductResult state (ProgramMemory.zeroEnd (zeroCallEnd state)) (state.getReg .x16)
      leftSign rightSign leftDigits rightDigits := by
  refine ⟨(run_zeroCall state pc).thenDo (ProgramMemory.run_zero (zeroCallEnd state)
    (zeroCall_pc state pc)
    (by rw [zeroCall_destination]; simpa [wordAddress] using slotWord_access safe 0 (by decide))
    (by rw [zeroCall_destination]; exact slotWord_access safe 1 (by decide))),
    ⟨false, [], ?_, ?_, by simp⟩, ?_, ?_, ?_⟩
  · simpa only [zeroCall_destination] using ProgramMemory.zeroEnd_stores (zeroCallEnd state)
  · rw [value]
    rfl
  · rw [ProgramMemory.zeroEnd_pc, zeroCall_return state pc]
    rfl
  · rw [ProgramMemory.zeroEnd_registers, zeroCall_register_frame _ .x2 (by decide) (by decide)]
  · intro address outside
    rw [ProgramMemory.zeroEnd_memory, zeroCall_destination,
      if_neg (show ¬(address = state.getReg .x16 + 8 ∨ address = state.getReg .x16) from
        not_or_intro outside.header.2 outside.header.1), zeroCall_memory]

theorem nonzeroFirst_zero_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 730))
    (zero : state.getReg .x19 = 0#64) :
    (nonzeroFirst state).pc = BitVec.ofNat 64 (4096 + 4 * 777) := by
  simp [nonzeroFirst, execInstrBr, MachineState.setPC, signExtend13, pc,
    show state.getReg .x0 = 0#64 from rfl, zero]

theorem nonzeroEnd_zero_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 730))
    (left : state.getReg .x19 ≠ 0#64) (zero : state.getReg .x20 = 0#64) :
    (nonzeroEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 777) := by
  have branch (s : State) (zero : s.getReg .x20 = 0#64) :
      (execInstrBr s (.BEQ .x20 .x0 184)).pc = s.pc + signExtend13 184 := by
    simp [execInstrBr, MachineState.setPC, show s.getReg .x0 = 0#64 from rfl, zero]
  rw [nonzeroEnd, branch _ (by rw [nonzeroFirst, beq_register]; exact zero),
    nonzeroFirst_pc _ left, pc]
  rfl

theorem run_zeroDispatch (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 730))
    (zero : state.getReg .x19 = 0#64 ∨ state.getReg .x20 = 0#64) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 2 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 777) ∧
      (∀ reg, finish.getReg reg = state.getReg reg) ∧
      (∀ address, finish.getMem address = state.getMem address) := by
  by_cases left : state.getReg .x19 = 0#64
  · refine ⟨nonzeroFirst state, 1,
      Runs.ordinary (fetch_fast Program.image state 730 (.base (.BEQ .x19 .x0 188))
        (by decide) pc (by rfl)) (by rfl), by decide,
      nonzeroFirst_zero_pc state pc left, ?_, ?_⟩
    · intro reg
      exact beq_register state .x19 .x0 reg 188
    · intro address
      exact beq_memory state .x19 .x0 188 address
  · exact ⟨nonzeroEnd state, 2, run_nonzero state pc left, le_refl _,
      nonzeroEnd_zero_pc state pc left (zero.resolve_left left),
      nonzeroEnd_registers state, nonzeroEnd_memory state⟩

theorem run_zero_body (state : State) (leftSign rightSign : Bool)
    (leftDigits rightDigits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 725))
    (zero : leftDigits = [] ∨ rightDigits = [])
    (destinationSafe : SlotSafe (state.getReg .x10))
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12))
    (leftStored : Stores state (state.getReg .x11) leftSign leftDigits)
    (rightStored : Stores state (state.getReg .x12) rightSign rightDigits) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 12 ∧
      ProductResult state finish (state.getReg .x10) leftSign rightSign leftDigits rightDigits := by
  have regs := loadEnd_registers state
  have loadedPC : (loadEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 730) := by
    rw [loadEnd_pc, pc]
    rfl
  obtain ⟨middle, steps, dispatch, budget, middlePC, middleRegs, middleMemory⟩ :=
    run_zeroDispatch (loadEnd state) loadedPC (by
      rcases zero with left | right
      · left
        rw [regs.2.2.2.1, leftStored.2.1, left]
        rfl
      · right
        rw [regs.2.2.2.2, rightStored.2.1, right]
        rfl)
  have destination : middle.getReg .x16 = state.getReg .x10 :=
    (middleRegs .x16).trans regs.1
  obtain ⟨tailRun, result⟩ := run_zeroTail middle leftSign rightSign leftDigits rightDigits middlePC
    (by rw [destination]; exact destinationSafe) (by
      rcases zero with left | right
      · simp [left, signedLimbValue, limbValue]
      · simp [right, signedLimbValue, limbValue])
  refine ⟨_, 5 + steps + 5, ((run_load state pc leftSafe rightSafe).thenDo dispatch).thenDo tailRun,
    by omega, ?_, result.pc, ?_, ?_⟩
  · simpa only [destination] using result.stored
  · exact (result.sp.trans (middleRegs .x2)).trans
      (loadEnd_register_frame state .x2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro address outside
    rw [result.frame address (by rwa [destination]), middleMemory, loadEnd_memory]

end HermiteSVP.RiscvCandidate.ProgramMul
