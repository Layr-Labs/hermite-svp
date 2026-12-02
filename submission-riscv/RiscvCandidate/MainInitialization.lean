import RiscvCandidate.MainEliminationLoop

/-! Exact execution from the serialized input to the first LLL iteration. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem hexBasis_fits {n : Nat} (basis : Basis n)
    (fits : EntriesFit riscvEntryBits basis) :
    EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv (hexBasis basis)) := by
  have equal : HexMatrixTheory.matrixEquiv (hexBasis basis)=basis.transpose :=
    HexMatrixTheory.matrixEquiv.apply_symm_apply basis.transpose
  rw [equal]
  intro i j
  exact fits j i

theorem run_initialization {n : Nat} (basis : Basis n) (input : RiscvInput basis)
    (notOne : n ≠ 1) :
    ∃ finish steps cycles, Runs Program.image (riscvInitial Program.image basis) finish steps cycles ∧
      cycles ≤ 11277212 ∧ finish.pc = BitVec.ofNat 64 (4096+4*172) ∧
      finish.getReg .x18 = BitVec.ofNat 64 n ∧ finish.getReg .x19 = 1#64 ∧
      finish.getReg .x23 = BitVec.ofNat 64 16808 ∧
      finish.getReg .x2 = BitVec.ofNat 64 Program.stackTop ∧
      NativeStored finish (LLLState.ofBasis (hexBasis basis)) ∧ ProgramConstants finish := by
  obtain ⟨t0,c0,run0,budget0,pc0,sp0,dimension0,constants0,basis0,gram0⟩ :=
    run_initialGramEnd basis input notOne
  obtain ⟨s1,t1,run1,budget1,pc1,dimension1,pivot1,sp1,stored1,constants1,_effect1⟩ :=
    Elimination.run_begin (initialGramEnd basis) (hexBasis basis) input.2.1
      pc0 dimension0 sp0 basis0 gram0 constants0
  obtain ⟨finish,t2,c2,run2,budget2,fields⟩ :=
    Elimination.run_suffix (hexBasis basis) input.2.1
      (hexBasis_independent basis input.2.2.1) (hexBasis_fits basis input.2.2.2)
      n s1 0 (by omega) input.1 pc1 dimension1 pivot1 sp1 stored1 constants1
  refine ⟨finish,t0+t1+t2,c0+t1+c2,(run0.thenDo run1).thenDo run2,?_,fields⟩
  have elims := Elimination.eliminationCycleBudget_le input.2.1
  omega

end HermiteSVP.RiscvCandidate.MainExecution
