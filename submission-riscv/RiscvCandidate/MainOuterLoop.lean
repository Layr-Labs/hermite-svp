import RiscvCandidate.MainOuterIteration
import RiscvCandidate.InitialPotentialHadamard

/-! The complete RV64 LLL outer loop, with exact terminal native state. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem run_outerLoop {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (stored : OuterStored state basis hn 0) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles≤74777453654 ∧ OuterFinished finish basis hn := by
  obtain ⟨finish, instructions, cycles, iterations, swaps, run, cost, trace, terminal⟩ :=
    run_outerRemaining_of_step basis hn nle fits independent
      (fun state processed within running stored =>
        run_outerIteration state basis hn nle fits independent processed within running stored)
      16808 state 0 (by decide) stored
  have initial := native_initial_potential_hadamard nle basis fits independent
  have positive := nativeProgressRules.positive _ (nativeOuter_good basis hn independent 16808)
  have swapsBound := finite_swaps_lt initial positive trace.potential_decay
  have advanceBudget := advancePrefixCost_le nle
  have initialCost : advancePrefixCost (nativeOuter basis hn 0).index = 0 := rfl
  rw [initialCost, Nat.add_zero] at cost
  exact ⟨finish,instructions,cycles,run,by omega,terminal⟩

theorem run_outerLoop_of_initial {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*172))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (index : state.getReg .x19 = 1#64)
    (fuel : state.getReg .x23 = BitVec.ofNat 64 16808)
    (stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (native : NativeStored state (LLLState.ofBasis basis)) (constants : ProgramConstants state) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles≤74777453654 ∧ OuterFinished finish basis hn := by
  apply run_outerLoop state basis hn nle fits independent
  exact ⟨pc,dimension,index,fuel,native,constants,stack⟩

end HermiteSVP.RiscvCandidate.MainExecution
