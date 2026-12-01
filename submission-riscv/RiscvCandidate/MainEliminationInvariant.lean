import RiscvCandidate.MainEliminationSweep
import RiscvCandidate.MainEliminationNext

namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Elimination

theorem sweepWrites_outside (index : Nat)
    (outside : index < 128 ∨ (192 ≤ index ∧ index < 256) ∨ 282 ≤ index) :
    index ∉ sweepWrites := by
  simp only [sweepWrites_mem,List.mem_cons,List.not_mem_nil]
  rintro (⟨low,high⟩ | equal | equal | equal | equal | equal | equal | impossible) <;>
    rcases outside with first | second | third <;> omega

theorem basis_frame {n : Nat} {start finish : State} {registers : List Reg} {slots : List Nat}
    {basis : Hex.Matrix Int n n} (nle : n ≤ 8)
    (effect : LoopEffect start finish registers slots) (stored : BasisStored start basis)
    (outside : ∀ index, index < 64 → index ∉ slots) : BasisStored finish basis := by
  intro i j
  have bound : 8*i.val+j.val < 64 := by have hi:=i.isLt; have hj:=j.isLt; omega
  rw [basisSlot_work]
  exact effect.frame _ (by omega) (outside _ bound)
    (by simpa only [basisSlot_work] using stored i j)

theorem gram_frame {n : Nat} {start finish : State} {registers : List Reg} {slots : List Nat}
    {matrix : Hex.Matrix Int n n} (nle : n ≤ 8)
    (effect : LoopEffect start finish registers slots) (stored : GramStored start matrix)
    (outside : ∀ index, 128 ≤ index → index < 192 → index ∉ slots) :
    GramStored finish matrix := by
  intro i j
  have bound : 128+8*i.val+j.val < 192 := by have hi:=i.isLt; have hj:=j.isLt; omega
  rw [gramSlot_work]
  exact effect.frame _ (by omega) (outside _ (by omega) bound)
    (by simpa only [gramSlot_work] using stored i j)

theorem RecordedColumns.frame {n : Nat} {start finish : State}
    {registers : List Reg} {slots : List Nat} {basis : Hex.Matrix Int n n} {count : Nat}
    (nle : n ≤ 8) (stored : RecordedColumns start basis count)
    (effect : LoopEffect start finish registers slots)
    (outside : ∀ index, ((64 ≤ index ∧ index < 128) ∨ (192 ≤ index ∧ index < 201)) →
      index ∉ slots) : RecordedColumns finish basis count := by
  constructor
  · intro i j before below
    have bound : 64+8*i.val+j.val < 128 := by have hi:=i.isLt; have hj:=j.isLt; omega
    rw [coefficientSlot_work]
    exact effect.frame _ (by omega) (outside _ (Or.inl ⟨by omega,bound⟩))
      (by simpa only [coefficientSlot_work] using stored.coefficients i j before below)
  · intro i before
    have bound : 192+i.val < 201 := by have hi:=i.isLt; omega
    rw [determinantSlot_work]
    exact effect.frame _ (by omega) (outside _ (Or.inr ⟨by omega,bound⟩))
      (by simpa only [determinantSlot_work] using stored.determinants i before)

theorem run_sweepRecorded {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (k : Nat) (nle : n ≤ 8) (hk : k < n) (next : k+1 < n)
    (independent : basis.independent)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (pc : state.pc = BitVec.ofNat 64 (4096+4*115))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (pivot : state.getReg .x19 = BitVec.ofNat 64 k)
    (row : state.getReg .x20 = BitVec.ofNat 64 (k+1))
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (basisStored : BasisStored state basis)
    (gramStored : GramStored state (currentMatrix basis k))
    (columns : RecordedColumns state basis (k+1))
    (one : StoresInt state (workSlot 282) 1) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 7000000000 ∧ finish.pc = BitVec.ofNat 64 (4096+4*167) ∧
      EliminationStored finish basis (k+1) ∧
      LoopEffect state finish [.x20,.x21] sweepWrites := by
  have bounds : LiveBound (fun i j => (currentMatrix basis k)[i][j]) ⟨k,hk⟩ := by
    intro i j hi hj
    exact elimination_trailing_bound nle basis fits independent k hk i j hi hj
  have previousStored : StoresInt state (workSlot (determinantIndex k))
      (previousValue basis k hk) := by
    simpa only [determinantSlot_index,previousValue] using
      columns.determinants ⟨k,Nat.lt_succ_of_lt hk⟩ (Nat.le_succ k)
  obtain ⟨finish,steps,cycles,run,budget,result⟩ :=
    run_sweep nle (fun i j => (currentMatrix basis k)[i][j]) ⟨k,hk⟩ next
      (previousValue basis k hk) bounds (previousValue_bound basis nle fits k hk)
      (previousValue_positive basis independent k hk) state pc dimension pivot row sp
      ((gramStored_iff_values state _).mp gramStored) previousStored one
  have recorded : RecordedColumns finish basis (k+1) :=
    columns.frame nle result.effect (by
      intro index inside
      apply sweepWrites_outside
      rcases inside with first | second
      · exact Or.inl first.2
      · exact Or.inr (Or.inl ⟨second.1,by omega⟩))
  have budget' : cycles ≤ 1000000000*(n-(k+1)) := budget
  refine ⟨finish,steps,cycles,run,by omega,result.pc,?_,result.effect⟩
  constructor
  · exact basis_frame nle result.effect basisStored (by
      intro index inside
      exact sweepWrites_outside index (Or.inl (by omega)))
  · have gram := result.gram
    change GramStored finish (Hex.Matrix.stepMatrix (currentMatrix basis k) k
      (currentValues basis k ⟨k,hk⟩ ⟨k,hk⟩) (previousValue basis k hk)) at gram
    rw [← currentMatrix_next basis independent k hk next] at gram
    exact gram
  · exact recorded.coefficients
  · exact recorded.determinants

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
