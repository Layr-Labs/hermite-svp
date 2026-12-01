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
    ∃ (finish : State) (instructions cycles swaps : Nat),
      Runs Program.image state finish instructions cycles ∧
      cycles + advancePrefixCost (nativeOuter basis hn processed).index ≤
        15348790 * swaps + advancePrefixCost (nativeOuter basis hn (processed + 1)).index ∧
      ProgressTrace n (nativeOuter basis hn processed).state.potential
        (nativeOuter basis hn processed).index
        (nativeOuter basis hn (processed+1)).state.potential
        (nativeOuter basis hn (processed+1)).index 1 swaps ∧
      OuterStored finish basis hn (processed+1) := by
  let position := nativeOuter basis hn processed
  let k : Fin n := currentRow position running
  let reduced := position.state.sizeReduce k.val
  have kpos : 0<k.val := position.index_pos
  obtain ⟨tested,testSteps,testCycles,testRun,testCost,testResult⟩ :=
    run_outerIterationTest state basis hn nle fits independent processed within running stored
  change testCycles ≤ 942003 * k.val + 17377 at testCost
  by_cases fails : leftValue reduced k < rightValue reduced k
  · have pc : tested.pc = BitVec.ofNat 64 (4096+4*339) := by
      have condition : leftValue ((nativeOuter basis hn processed).state.sizeReduce
          (nativeOuter basis hn processed).index) (currentRow _ running) <
          rightValue ((nativeOuter basis hn processed).state.sizeReduce
          (nativeOuter basis hn processed).index) (currentRow _ running) := fails
      simpa only [condition,ite_true] using testResult.pc
    obtain ⟨determinantBound,pivotPositive,coefficientBound,pivotCoefficientBound⟩ :=
      outerReduced_bounds basis hn nle fits independent processed running
    obtain ⟨finish,swapSteps,swapCycles,swapRun,swapCost,swapPc,swapIndex,swapRegs,swapOutput⟩ :=
      MainSwap.run_swap tested n k.val (NativeSwap.valuesOf reduced) kpos k.isLt nle pc
        testResult.control testResult.dimension (NativeSwap.input_of_native tested reduced testResult.native)
        (by
          rw [NativeSwap.numerator_values]
          exact testResult.numerator)
        (constants_one testResult.constants) determinantBound pivotPositive coefficientBound pivotCoefficientBound
    have next := nativeNext_swap position running fails
    have successor := nativeOuter_succ basis hn processed _ next
    obtain ⟨_, _, progress⟩ :=
      nativeProgressRules.step _ _ (nativeOuter_good basis hn independent processed) next
    have decay : 96 * (reduced.swapStep k.val).potential ≤ 77 * position.state.potential := by
      rcases progress with ⟨_, advance⟩ | swap
      · change max (position.index - 1) 1 = position.index + 1 at advance
        have positive := position.index_pos
        omega
      · exact swap.1
    refine ⟨finish,testSteps+swapSteps,testCycles+swapCycles,1,testRun.thenDo swapRun,?_,?_,
      outer_swapStored tested finish basis hn nle processed running testResult fails
        swapPc swapIndex swapRegs swapOutput⟩
    · rw [successor]
      change testCycles + swapCycles + advancePrefixCost k.val ≤
        15348790 * 1 + advancePrefixCost (max (k.val - 1) 1)
      have indexCost := swap_index_cost kpos k.isLt nle
      omega
    · rw [successor]
      exact ProgressTrace.swap running decay (ProgressTrace.refl _ _)
  · obtain ⟨run,stored⟩ := run_outerAdvance tested basis hn nle processed running testResult fails
    have next := nativeNext_advance position running fails
    have successor := nativeOuter_succ basis hn processed _ next
    refine ⟨advanceEnd tested,testSteps+2,testCycles+2,0,testRun.thenDo run,?_,?_,stored⟩
    · rw [successor]
      change testCycles + 2 + advancePrefixCost k.val ≤
        15348790 * 0 + advancePrefixCost (k.val + 1)
      rw [advancePrefixCost_succ _ kpos]
      omega
    · rw [successor]
      change ProgressTrace n position.state.potential position.index reduced.potential
        (position.index+1) 1 0
      rw [LLLState.sizeReduce_potential]
      exact ProgressTrace.advance running (ProgressTrace.refl _ _)

end HermiteSVP.RiscvCandidate.MainExecution
