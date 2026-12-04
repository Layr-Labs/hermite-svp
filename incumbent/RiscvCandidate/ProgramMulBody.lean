import RiscvCandidate.ProgramMulZero

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

theorem run_nonzero_body (state : State) (leftSign rightSign : Bool)
    (leftDigits rightDigits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 725))
    (leftPositive : 0 < leftDigits.length) (rightPositive : 0 < rightDigits.length)
    (fit : leftDigits.length + rightDigits.length ≤ Program.limbCapacity)
    (destinationSafe : SlotSafe (state.getReg .x10))
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12))
    (leftDisjoint : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightDisjoint : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftStored : Stores state (state.getReg .x11) leftSign leftDigits)
    (rightStored : Stores state (state.getReg .x12) rightSign rightDigits) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤
      coreCycles leftDigits.length rightDigits.length +
        8 * (leftDigits.length + rightDigits.length) + 27 ∧
      ProductResult state finish (state.getReg .x10) leftSign rightSign leftDigits rightDigits := by
  obtain ⟨prepareRun, prepared⟩ := run_prepare state leftSign rightSign leftDigits rightDigits
    pc leftPositive rightPositive fit destinationSafe leftSafe rightSafe leftDisjoint rightDisjoint
    leftStored rightStored
  obtain ⟨finish, steps, cycles, coreRun, budget, result⟩ :=
    run_core_product (prepareEnd state) leftSign rightSign leftDigits rightDigits leftPositive fit
      prepared.pc prepared.pointer prepared.counter prepared.leftLength prepared.rightLength
      (by rw [prepared.left]; exact leftSafe)
      (by rw [prepared.right]; exact rightSafe)
      (by rw [prepared.destination]; exact destinationSafe)
      (by rw [prepared.left, prepared.destination]; exact leftDisjoint)
      (by rw [prepared.right, prepared.destination]; exact rightDisjoint)
      prepared.leftStored prepared.rightStored prepared.sign prepared.length
  refine ⟨finish, 17 + steps, 17 + cycles, prepareRun.thenDo coreRun, ?_,
    ?_, result.pc, result.sp.trans prepared.sp, ?_⟩
  · omega
  · simpa only [prepared.destination] using result.stored
  · intro address outside
    rw [result.frame address (by rwa [prepared.destination])]
    exact prepared.frame address outside.header.1 outside.header.2

/-- All successful multiplication paths, including either zero operand, have
the same canonical product and caller-frame preservation postcondition. -/
theorem run_body (state : State) (leftSign rightSign : Bool)
    (leftDigits rightDigits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 725))
    (fit : leftDigits.length + rightDigits.length ≤ Program.limbCapacity)
    (destinationSafe : SlotSafe (state.getReg .x10))
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12))
    (leftDisjoint : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightDisjoint : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftStored : Stores state (state.getReg .x11) leftSign leftDigits)
    (rightStored : Stores state (state.getReg .x12) rightSign rightDigits) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤
      coreCycles leftDigits.length rightDigits.length +
        8 * (leftDigits.length + rightDigits.length) + 27 ∧
      ProductResult state finish (state.getReg .x10) leftSign rightSign leftDigits rightDigits := by
  by_cases zero : leftDigits = [] ∨ rightDigits = []
  · obtain ⟨finish, steps, run, bound, result⟩ := run_zero_body state leftSign rightSign
      leftDigits rightDigits pc zero destinationSafe leftSafe rightSafe leftStored rightStored
    exact ⟨finish, steps, steps, run, by omega, result⟩
  · exact run_nonzero_body state leftSign rightSign leftDigits rightDigits pc
      (by rcases leftDigits with _ | ⟨_, _⟩ <;> simp_all)
      (by rcases rightDigits with _ | ⟨_, _⟩ <;> simp_all)
      fit destinationSafe leftSafe rightSafe leftDisjoint rightDisjoint leftStored rightStored

end HermiteSVP.RiscvCandidate.ProgramMul
