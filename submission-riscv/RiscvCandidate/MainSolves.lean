import RiscvCandidate.MainInitialization
import RiscvCandidate.MainOuterLoop
import RiscvCandidate.MainFinalOutput
import RiscvCandidate.MainDimensionOne
import RiscvCandidate.ExecutionFuel

/-! A universal cycle certificate for the actual RV64 image. -/
namespace HermiteSVP.RiscvCandidate
open Riscv RiscvZkvm.Rv64 MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def baselineCycleBound : Nat := 20760754

/-- Input decoding, exact integer LLL, output serialization, and successful HALT
all run within one fixed cycle bound over the complete admitted input family. -/
theorem solves : RiscvSolvesWithin Program.image baselineCycleBound := by
  intro n basis input
  by_cases one : n=1
  · subst n
    have result := One.solves_dimensionOne basis input (baselineCycleBound-7)
    rw [Nat.add_sub_of_le (by decide : 7≤baselineCycleBound)] at result
    exact ⟨result.1,result.2.1,by rw [result.2.2]; decide⟩
  · obtain ⟨initialized,t0,c0,run0,cost0,pc0,dimension0,index0,fuel0,stack0,native0,constants0⟩ :=
      run_initialization basis input one
    obtain ⟨reduced,t1,c1,run1,cost1,terminal⟩ :=
      run_outerLoop_of_initial initialized (hexBasis basis) input.1 input.2.1
        (hexBasis_fits basis input.2.2.2) (hexBasis_independent basis input.2.2.1)
        pc0 dimension0 index0 fuel0 stack0 native0 constants0
    obtain ⟨finish,c2,run2,cost2,short⟩ :=
      execute_finalOutput basis input reduced terminal.pc terminal.dimension terminal.native
    have runPrefix := run0.thenDo run1
    have halt : execute Program.image (t0+t1+c2) (riscvInitial Program.image basis) =
        {exit:=.success,state:=finish,cycles:=c0+c1+c2} := by
      rw [runPrefix]
      have output := run2 0
      rw [Nat.add_zero] at output
      rw [output]
      rfl
    have budget : c0+c1+c2≤baselineCycleBound := by
      unfold baselineCycleBound
      omega
    have enough : t0+t1+c2≤baselineCycleBound := by
      have fuelBound := runPrefix.steps_le_cycles
      omega
    have extended := execute_of_finished_le Program.image (t0+t1+c2) baselineCycleBound
      (riscvInitial Program.image basis) enough (by
        rw [halt]
        change Exit.success ≠ Exit.unfinished
        decide)
    change (execute Program.image baselineCycleBound (riscvInitial Program.image basis)).exit =
        .success ∧
      ShortVector basis
        (riscvOutput (execute Program.image baselineCycleBound (riscvInitial Program.image basis)).state) ∧
      (execute Program.image baselineCycleBound (riscvInitial Program.image basis)).cycles≤baselineCycleBound
    rw [extended,halt]
    exact ⟨rfl,short,budget⟩

set_option maxRecDepth 40000 in
theorem certificate : RiscvCertificate Program.image baselineCycleBound := by
  exact ⟨by decide,Program.image_valid,by decide,by decide,solves⟩

end HermiteSVP.RiscvCandidate
