import RiscvCandidate.MainOuterAdvance
import RiscvCandidate.MainSwapRaw
import RiscvCandidate.MainOuterSwapState

/-! One complete concrete LLL iteration agrees with the native successor. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem run_outerIteration {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (within : processed<16808)
    (running : (nativeOuter basis hn processed).index<n)
    (stored : OuterStored state basis hn processed) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles≤5000000000 ∧ OuterStored finish basis hn (processed+1) := by
  let position := nativeOuter basis hn processed
  let k : Fin n := currentRow position running
  let reduced := position.state.sizeReduce k.val
  have kpos : 0<k.val := position.index_pos
  obtain ⟨tested,testSteps,testCycles,testRun,testCost,testResult⟩ :=
    run_outerIterationTest state basis hn nle fits independent processed within running stored
  by_cases fails : leftValue reduced k < rightValue reduced k
  · have pc : tested.pc = BitVec.ofNat 64 (4096+4*339) := by
      have condition : leftValue ((nativeOuter basis hn processed).state.sizeReduce
          (nativeOuter basis hn processed).index) (currentRow _ running) <
          rightValue ((nativeOuter basis hn processed).state.sizeReduce
          (nativeOuter basis hn processed).index) (currentRow _ running) := fails
      simpa only [condition,ite_true] using testResult.pc
    obtain ⟨determinantBound,pivotPositive,coefficientBound⟩ :=
      outerReduced_bounds basis hn nle fits independent processed running
    obtain ⟨finish,swapSteps,swapCycles,swapRun,swapCost,swapPc,swapIndex,swapRegs,swapOutput⟩ :=
      MainSwap.run_swap tested n k.val (NativeSwap.valuesOf reduced) kpos k.isLt nle pc
        testResult.control testResult.dimension (NativeSwap.input_of_native tested reduced testResult.native)
        (by
          rw [NativeSwap.numerator_values]
          exact testResult.numerator)
        (constants_one testResult.constants) determinantBound pivotPositive coefficientBound
    exact ⟨finish,testSteps+swapSteps,testCycles+swapCycles,testRun.thenDo swapRun,by omega,
      outer_swapStored tested finish basis hn nle processed running testResult fails
        swapPc swapIndex swapRegs swapOutput⟩
  · obtain ⟨run,stored⟩ := run_outerAdvance tested basis hn nle processed running testResult fails
    exact ⟨advanceEnd tested,testSteps+2,testCycles+2,testRun.thenDo run,by omega,stored⟩

end HermiteSVP.RiscvCandidate.MainExecution
