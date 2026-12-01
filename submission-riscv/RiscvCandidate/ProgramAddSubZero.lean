import RiscvCandidate.ProgramAddSubChoice

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def zeroCallInstructions : List Instr := [.ADDI .x10 .x16 0, .JAL .x1 (-680)]
def zeroCall (state : State) : State := zeroCallInstructions.foldl execInstrBr state

theorem zeroCall_fields (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 686)) :
    (zeroCall state).pc = BitVec.ofNat 64 (4096 + 4 * 517) ∧
      (zeroCall state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 688) ∧
      (zeroCall state).getReg .x10 = state.getReg .x16 ∧
      (∀ reg, reg ≠ .x1 → reg ≠ .x10 → (zeroCall state).getReg reg = state.getReg reg) ∧
      (∀ address, (zeroCall state).getMem address = state.getMem address) := by
  simp [zeroCall, zeroCallInstructions, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.getMem, MachineState.setPC, pc, signExtend12, signExtend21]
  intro reg h1 h10
  cases reg <;> simp_all

theorem run_zeroCall (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 686)) :
    Runs Program.image state (zeroCall state) 2 2 := by
  apply run_path zeroCallInstructions [686,687] state rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> simp [zeroCallInstructions, execInstrBr, MachineState.setPC, pc]
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

theorem run_zeroSelected (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 686))
    (slot : SlotSafe (state.getReg .x16)) :
    ∃ finish, Runs Program.image state finish 5 5 ∧
      Stores finish (state.getReg .x16) false [] ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 688) ∧
      finish.getReg .x2 = state.getReg .x2 ∧
      (∀ address, OutsideSlot address (state.getReg .x16) →
        finish.getMem address = state.getMem address) := by
  have fields := zeroCall_fields state pc
  have calledSafe : SlotSafe ((zeroCall state).getReg .x10) := by
    rw [fields.2.2.1]
    exact slot
  refine ⟨ProgramMemory.zeroEnd (zeroCall state),
    (run_zeroCall state pc).thenDo (ProgramMemory.run_zero _ fields.1
      (by simpa [wordAddress] using slotWord_access calledSafe 0 (by decide))
      (slotWord_access calledSafe 1 (by decide))), ?_, ?_, ?_, ?_⟩
  · simpa only [fields.2.2.1] using zeroEnd_stores (zeroCall state)
  · rw [ProgramMemory.zeroEnd_pc, fields.2.1]
    rfl
  · rw [ProgramMemory.zeroEnd_registers]
    exact fields.2.2.2.1 .x2 (by decide) (by decide)
  · intro address outside
    rw [ProgramMemory.zeroEnd_memory, fields.2.2.1, if_neg, fields.2.2.2.2]
    simpa [wordAddress, or_comm] using
      not_or.mpr ⟨outside 0 (by decide), outside 8 (by decide)⟩

attribute [irreducible] zeroCall

end HermiteSVP.RiscvCandidate.ProgramAddSub
