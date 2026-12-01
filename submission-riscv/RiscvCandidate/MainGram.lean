import RiscvCandidate.MainGramMatrix
import RiscvCandidate.MainStartup

/-! Concrete initialization through the complete Gram matrix at Bareiss instruction 78. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gramBegin (state : State) : State :=
  execInstrBr (execInstrBr state (.ADDI .x19 .x0 0)) (.ADDI .x20 .x0 0)
def mainGramEnd (state : State) (n : Nat) : State := gramLoopState (gramBegin state) n (n*n)

theorem run_gramBegin (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 41)) :
    Runs Program.image state (gramBegin state) 2 2 := by
  apply run_path [.ADDI .x19 .x0 0, .ADDI .x20 .x0 0] [41,42] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [execInstrBr, MachineState.setPC, pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem gramBegin_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 41)) :
    (gramBegin state).pc = BitVec.ofNat 64 (4096 + 4 * 43) ∧
    (gramBegin state).getReg .x19 = 0#64 ∧ (gramBegin state).getReg .x20 = 0#64 ∧
    (∀ address, (gramBegin state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x19 → reg ≠ .x20 → (gramBegin state).getReg reg = state.getReg reg) := by
  simp only [gramBegin, execInstrBr, MachineState.setPC, MachineState.getReg,
    MachineState.setReg, MachineState.getMem, signExtend12, pc, reduceCtorEq, ↓reduceIte]
  refine ⟨by decide, rfl, rfl, (by intro address; trivial), ?_⟩
  intro reg h19 h20
  cases reg <;> simp_all

theorem run_mainGram {n : Nat} (state : State) (basis : Basis n)
    (hn : 0 < n) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 41))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (words : ∀ i j : Fin n, InitialWordStored state (basisSlot i.val j.val) (basis j i))
    (fits : EntriesFit riscvEntryBits basis) :
    ∃ steps cycles, Runs Program.image state (mainGramEnd state n) steps cycles ∧
      cycles ≤ 14850 ∧ (mainGramEnd state n).pc = BitVec.ofNat 64 (4096 + 4 * 78) ∧
      (mainGramEnd state n).getReg .x18 = BitVec.ofNat 64 n ∧
      (mainGramEnd state n).getReg .x2 = state.getReg .x2 ∧
      BasisStored (mainGramEnd state n) (hexBasis basis) ∧
      GramStored (mainGramEnd state n) (Hex.Matrix.gramMatrix (hexBasis basis)) ∧
      (∀ index < 288, (index < 128 ∨ 192 ≤ index) →
        SlotMemoryEq state (mainGramEnd state n) (workSlot index)) := by
  have beginFields := gramBegin_fields state pc
  have dimension' := (beginFields.2.2.2.2 .x18 (by decide) (by decide)).trans dimension
  have nonempty : 0 < n*n := Nat.mul_pos hn hn
  have control : GramControl (gramBegin state) n 0 := by
    refine ⟨dimension', ?_, ?_⟩
    · simpa [nonempty] using beginFields.1
    · intro _
      simpa using And.intro beginFields.2.1 beginFields.2.2.1
  have words' : ∀ i j : Fin n,
      InitialWordStored (gramBegin state) (basisSlot i.val j.val) (basis j i) := by
    intro i j
    exact (words i j).frame (fun offset inside => beginFields.2.2.2.1 _)
  obtain ⟨steps, cycles, matrixRun, budget, finishPC, finishDim, finishSP, basisStored, gramStored, frame⟩ :=
    gramMatrix_complete (gramBegin state) basis hn nle control words' fits
  refine ⟨2 + steps, 2 + cycles, (run_gramBegin state pc).thenDo matrixRun, by omega,
    finishPC, finishDim, ?_, basisStored, gramStored, ?_⟩
  · exact finishSP.trans (beginFields.2.2.2.2 .x2 (by decide) (by decide))
  · intro index inside outside offset bound
    exact (frame index inside outside offset bound).trans (beginFields.2.2.2.1 _)

def initialGramEnd {n : Nat} (basis : Basis n) : State := mainGramEnd (mainBasisEnd basis) n

theorem run_initialGramEnd {n : Nat} (basis : Basis n) (input : RiscvInput basis) (notOne : n ≠ 1) :
    ∃ steps cycles, Runs Program.image (riscvInitial Program.image basis) (initialGramEnd basis) steps cycles ∧
      cycles ≤ 17437 ∧ (initialGramEnd basis).pc = BitVec.ofNat 64 (4096 + 4 * 78) ∧
      (initialGramEnd basis).getReg .x2 = BitVec.ofNat 64 Program.stackTop ∧
      (initialGramEnd basis).getReg .x18 = BitVec.ofNat 64 n ∧
      ProgramConstants (initialGramEnd basis) ∧ BasisStored (initialGramEnd basis) (hexBasis basis) ∧
      GramStored (initialGramEnd basis) (Hex.Matrix.gramMatrix (hexBasis basis)) := by
  obtain ⟨inputSteps, inputCycles, inputRun, inputBudget, pc, sp, dimension, constants, basisStored, words⟩ :=
    run_mainBasisEnd basis input notOne
  obtain ⟨gramSteps, gramCycles, gramRun, gramBudget, finishPC, finishDim, finishSP,
      finishBasis, finishGram, frame⟩ :=
    run_mainGram (mainBasisEnd basis) basis input.1 input.2.1 pc dimension words input.2.2.2
  refine ⟨inputSteps + gramSteps, inputCycles + gramCycles, inputRun.thenDo gramRun, by omega,
    finishPC, finishSP.trans sp, finishDim, ?_, finishBasis, finishGram⟩
  intro index
  apply (constants index).frame
  rw [temporarySlot_work]
  apply frame
  · have hi := index.isLt; omega
  · right; omega

attribute [irreducible] gramBegin mainGramEnd initialGramEnd

end HermiteSVP.RiscvCandidate.MainExecution
