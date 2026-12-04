import RiscvCandidate.MainEliminationBegin
import RiscvCandidate.MainEliminationInvariant

namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace Elimination

theorem elimination_frame {n : Nat} {start finish : State} {registers : List Reg}
    {basis : Hex.Matrix Int n n} {count : Nat} (nle : n ≤ 8)
    (stored : EliminationStored start basis count)
    (effect : LoopEffect start finish registers []) : EliminationStored finish basis count := by
  have columns : RecordedColumns start basis count := ⟨stored.coefficients,stored.determinants⟩
  have finalColumns := columns.frame nle effect (by simp)
  exact ⟨basis_frame nle effect stored.basis_mem (by simp),
    gram_frame nle effect stored.gram (by simp),
    finalColumns.coefficients,finalColumns.determinants⟩

/-- The next recorded pivot has one square trailing block to clear. -/
def eliminationCycleBudget (k : Nat) : Nat → Nat
  | 0 => 0
  | remaining + 1 =>
    5 + (copyCallBudget (cellOperandBits k) + 18) + (copyCallBudget (cellOperandBits k) + 15) * (remaining + 1) +
      ((cellCycleBudget k+2) * remaining + 12) * remaining +
      eliminationCycleBudget (k+1) remaining

theorem eliminationCycleBudget_le {n : Nat} (bound : n ≤ 8) :
    eliminationCycleBudget 0 n ≤ 279171 := by
  interval_cases n <;> decide

theorem run_suffix {n : Nat} (basis : Hex.Matrix Int n n) (nle : n ≤ 8)
    (independent : basis.independent)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis)) (remaining : Nat) :
    ∀ (state : State) (k : Nat), k+remaining=n → k < n →
      state.pc = BitVec.ofNat 64 (4096+4*82) →
      state.getReg .x18 = BitVec.ofNat 64 n →
      state.getReg .x19 = BitVec.ofNat 64 k →
      state.getReg .x2 = BitVec.ofNat 64 Program.stackTop →
      EliminationStored state basis k → ProgramConstants state →
      ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
        cycles ≤ eliminationCycleBudget k remaining ∧
        finish.pc = BitVec.ofNat 64 (4096+4*2390) ∧
        finish.getReg .x18 = BitVec.ofNat 64 n ∧ finish.getReg .x19 = 1#64 ∧
        finish.getReg .x23 = BitVec.ofNat 64 28672 ∧
        finish.getReg .x2 = BitVec.ofNat 64 Program.stackTop ∧
        NativeStoredC finish (LLLState.ofBasis basis) ∧ ProgramConstants finish := by
  induction remaining with
  | zero =>
    intro state k total inside
    omega
  | succ remaining induction =>
    intro state k total inside pc dimension pivot sp stored constants
    obtain ⟨s0,t0,run0,budget0,pc0,row0,basis0,gram0,columns0,effect0⟩ :=
      run_record state basis k nle inside independent fits pc dimension pivot sp stored
    rw [show n - k = remaining + 1 by omega] at budget0
    have dimension0 := (effect0.main .x18 (by simp [MainRegister]) (by decide)).trans dimension
    have pivot0 := (effect0.main .x19 (by simp [MainRegister]) (by decide)).trans pivot
    have sp0 := (effect0.main .x2 (by simp [MainRegister]) (by decide)).trans sp
    have constants0 : ProgramConstants s0 := constants_frame effect0 constants (by
      intro i
      rw [mem_recordWrites]
      rintro (equal | ⟨row,hi,after,equal⟩) <;> have hi:=i.isLt <;> omega)
    have decisionRun := run_outerBlock .decision s0 pc0
    have decisionFields := outerDecision_fields s0 n k nle (by omega) pc0 dimension0 pivot0
    have decisionEffect := outerEnd_effect .decision s0
    have decisionDimension :=
      (decisionEffect.main .x18 (by simp [MainRegister]) (by decide)).trans dimension0
    have decisionPivot :=
      (decisionEffect.main .x19 (by simp [MainRegister]) (by decide)).trans pivot0
    have decisionSP := (decisionEffect.main .x2 (by simp [MainRegister]) (by decide)).trans sp0
    have decisionBasis := basis_frame nle decisionEffect basis0 (by simp)
    have decisionGram := gram_frame nle decisionEffect gram0 (by simp)
    have decisionColumns := columns0.frame nle decisionEffect (by simp)
    have decisionConstants := constants_frame decisionEffect constants0 (by simp)
    by_cases hasRows : k+1 < n
    · have decisionPC : (outerEnd .decision s0).pc=BitVec.ofNat 64 (4096+4*115) := by
        simpa [hasRows] using decisionFields.1
      have one : StoresInt (outerEnd .decision s0) (workSlot 282) 1 := by
        simpa [temporarySlot_work,initialConstant] using decisionConstants ⟨0,by decide⟩
      obtain ⟨s1,t1,c1,run1,budget1,pc1,stored1,effect1⟩ :=
        run_sweepRecorded (outerEnd .decision s0) basis k nle inside hasRows independent fits
          decisionPC decisionDimension decisionPivot decisionFields.2 decisionSP
          decisionBasis decisionGram decisionColumns one
      have dimension1 :=
        (effect1.main .x18 (by simp [MainRegister]) (by decide)).trans decisionDimension
      have pivot1 :=
        (effect1.main .x19 (by simp [MainRegister]) (by decide)).trans decisionPivot
      have sp1 := (effect1.main .x2 (by simp [MainRegister]) (by decide)).trans decisionSP
      have constants1 : ProgramConstants s1 := constants_frame effect1 decisionConstants (by
        intro i
        exact sweepWrites_outside _ (Or.inr (Or.inr (by omega))))
      have advanceRun := run_outerBlock .advance s1 pc1
      have advanceFields := outerAdvance_fields s1 k pc1 pivot1
      have advanceEffect := outerEnd_effect .advance s1
      obtain ⟨finish,t2,c2,run2,budget2,finishFields⟩ :=
        induction (outerEnd .advance s1) (k+1) (by omega) hasRows advanceFields.1
          ((advanceEffect.main .x18 (by simp [MainRegister]) (by decide)).trans dimension1)
          advanceFields.2
          ((advanceEffect.main .x2 (by simp [MainRegister]) (by decide)).trans sp1)
          (elimination_frame nle stored1 advanceEffect)
          (constants_frame advanceEffect constants1 (by simp))
      have trailing : n - (k + 1) = remaining := by omega
      rw [trailing] at budget1
      refine ⟨finish,t0+2+t1+2+t2,t0+2+c1+2+c2,
        (((run0.thenDo decisionRun).thenDo run1).thenDo advanceRun).thenDo run2,
        by rw [eliminationCycleBudget]; omega,finishFields⟩
    · have finalCount : k+1=n := by omega
      have empty : remaining = 0 := by omega
      subst remaining
      have decisionPC : (outerEnd .decision s0).pc=BitVec.ofNat 64 (4096+4*169) := by
        simpa [hasRows] using decisionFields.1
      have finishRun := run_outerBlock .finish (outerEnd .decision s0) decisionPC
      have finishFields := outerFinish_fields (outerEnd .decision s0) decisionPC
      have finishEffect := outerEnd_effect .finish (outerEnd .decision s0)
      have finalColumns := decisionColumns.frame nle finishEffect (by simp)
      refine ⟨outerEnd .finish (outerEnd .decision s0),t0+2+3,t0+2+3,
        (run0.thenDo decisionRun).thenDo finishRun,by norm_num [eliminationCycleBudget]; omega,finishFields.1,
        (finishEffect.main .x18 (by simp [MainRegister]) (by decide)).trans decisionDimension,
        finishFields.2.1,finishFields.2.2,
        (finishEffect.main .x2 (by simp [MainRegister]) (by decide)).trans decisionSP,
        ?_,constants_frame finishEffect decisionConstants (by simp)⟩
      constructor
      · exact basis_frame nle finishEffect decisionBasis (by simp)
      · intro i j below
        exact finalColumns.coefficients i j (by have hj:=j.isLt; omega) below
      · intro i
        exact finalColumns.determinants i (by have hi:=i.isLt; omega)

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
