import RiscvCandidate.MainOuterAdvance
import RiscvCandidate.MainSwapRaw
import RiscvCandidate.MainOuterSwapState
import RiscvCandidate.NativeSwapDivisible

/-! One complete concrete LLL iteration agrees with the native successor. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem run_outerIteration {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (within : processed<28008)
    (running : (nativeOuter basis hn processed).index<n)
    (stored : OuterStored state basis hn processed) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles + outerCredit state basis hn processed +
        advancePrefixCost (nativeOuter basis hn processed).index +
          pivotPotential (nativeOuter basis hn (processed + 1)).state ≤
        advancePrefixCost (nativeOuter basis hn (processed + 1)).index +
          pivotPotential (nativeOuter basis hn processed).state +
          outerCredit finish basis hn (processed+1) ∧
      OuterStored finish basis hn (processed+1) := by
  let position := nativeOuter basis hn processed
  let k : Fin n := currentRow position running
  let reduced := position.state.sizeReduce k.val
  have kpos : 0<k.val := position.index_pos
  obtain ⟨tested,testSteps,testCycles,testRun,testCost,testResult⟩ :=
    run_outerIterationTest state basis hn nle fits independent processed within running stored
  change testCycles + outerCredit state basis hn processed ≤
    reductionSweepBudget k.val k.val + outerLovaszBudget k.val at testCost
  by_cases fails : leftValue reduced k < rightValue reduced k
  · have pc : tested.pc = BitVec.ofNat 64 (4096+4*339) := by
      have condition : leftValue ((nativeOuter basis hn processed).state.sizeReduce
          (nativeOuter basis hn processed).index) (currentRow _ running) <
          rightValue ((nativeOuter basis hn processed).state.sizeReduce
          (nativeOuter basis hn processed).index) (currentRow _ running) := fails
      simpa only [condition,ite_true] using testResult.pc
    let den := position.state.d.get ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    let denBits := chargedDivisorBits k.val den
    have denRoom : denBits ≤ gramDetBits k.val := chargedDivisorBits_rank _ _
    have denBound : (NativeSwap.valuesOf reduced).determinant k.val =
        (den : Int) := by
      rw [NativeSwap.values_determinant reduced ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩]
      simp only [reduced, LLLState.sizeReduce_d, den]
    have cap : den ≤ 2 ^ denBits :=
      chargedDivisorBits_bound (nativeOuter_gramDet_bound basis hn nle fits independent processed _)
    have denCap : ((NativeSwap.valuesOf reduced).determinant k.val).natAbs ≤ 2 ^ denBits := by
      rw [denBound, Int.natAbs_natCast]
      exact cap
    obtain ⟨determinantBound,pivotPositive,coefficientBound,pivotCoefficientBound⟩ :=
      outerReduced_bounds basis hn nle fits independent processed running denBits cap
    have quotientBounds := outer_swap_quotient_caps basis hn nle fits independent processed running denBits cap fails
    have goodNow := nativeOuter_good basis hn independent processed
    have divisible := NativeSwap.reduced_swap_divisible position.state goodNow.1 goodNow.2 k kpos
    have rowBounds := native_swap_row_bounds hn nle basis fits independent processed k rfl
    have basisSmall : ∀ c, c<n →
        ((NativeSwap.valuesOf reduced).basis k.val c).natAbs ≤ 2^19 ∧
        ((NativeSwap.valuesOf reduced).basis (k.val-1) c).natAbs ≤ 2^19 := by
      intro c hc
      constructor
      · rw [show (NativeSwap.valuesOf reduced).basis k.val c =
          (reduced.b.getRow k).get ⟨c,hc⟩ from NativeSwap.values_basis reduced k ⟨c,hc⟩]
        exact rowBounds.1 k ⟨c,hc⟩
      · rw [show (NativeSwap.valuesOf reduced).basis (k.val-1) c =
          (reduced.b.getRow ⟨k.val-1,by omega⟩).get ⟨c,hc⟩ from
            NativeSwap.values_basis reduced ⟨k.val-1,by omega⟩ ⟨c,hc⟩]
        exact rowBounds.1 ⟨k.val-1,by omega⟩ ⟨c,hc⟩
    have prefixSmall : ∀ c, c<k.val-1 →
        ((NativeSwap.valuesOf reduced).coefficient k.val c).natAbs ≤ 2^210 ∧
        ((NativeSwap.valuesOf reduced).coefficient (k.val-1) c).natAbs ≤ 2^210 := by
      intro c hc
      have cn : c < n := by omega
      constructor
      · rw [show (NativeSwap.valuesOf reduced).coefficient k.val c =
          (reduced.ν.getRow k).get ⟨c,cn⟩ from NativeSwap.values_coefficient reduced k ⟨c,cn⟩]
        exact rowBounds.2 k le_rfl ⟨c,cn⟩ (by change c < k.val; omega) (by change c+1 < k.val; omega)
      · rw [show (NativeSwap.valuesOf reduced).coefficient (k.val-1) c =
          (reduced.ν.getRow ⟨k.val-1,by omega⟩).get ⟨c,cn⟩ from
            NativeSwap.values_coefficient reduced ⟨k.val-1,by omega⟩ ⟨c,cn⟩]
        exact rowBounds.2 ⟨k.val-1,by omega⟩ (by change k.val-1 ≤ k.val; omega) ⟨c,cn⟩
          (by change c < k.val-1; omega) (by change c+1 < k.val; omega)
    have numeratorNonzero : MainSwap.numerator (NativeSwap.valuesOf reduced) k.val ≠ 0 := by
      rw [NativeSwap.numerator_values]
      have p1 := stored_gram_positive position.state goodNow.1 goodNow.2 ⟨k.val+1, Nat.succ_lt_succ k.isLt⟩
      have p2 := stored_gram_positive position.state goodNow.1 goodNow.2
        ⟨k.val-1, Nat.lt_succ_of_lt (previousRow k).isLt⟩
      have e1 : nextDeterminant reduced k = position.state.d.get ⟨k.val+1, Nat.succ_lt_succ k.isLt⟩ := by
        simp only [nextDeterminant, reduced, LLLState.sizeReduce_d]
      have e2 : previousDeterminant reduced k =
          position.state.d.get ⟨k.val-1, Nat.lt_succ_of_lt (previousRow k).isLt⟩ := by
        simp only [previousDeterminant, reduced, LLLState.sizeReduce_d]
      unfold MainLovasz.numerator
      rw [e1, e2]
      have sq := mul_self_nonneg (pivotCoefficient reduced k)
      have pos : (0:Int) < (position.state.d.get ⟨k.val+1, Nat.succ_lt_succ k.isLt⟩ : Int) *
          (position.state.d.get ⟨k.val-1, Nat.lt_succ_of_lt (previousRow k).isLt⟩ : Int) := by
        exact mul_pos (by exact_mod_cast p1) (by exact_mod_cast p2)
      omega
    obtain ⟨finish,swapSteps,swapCycles,swapRun,swapCost,swapPc,swapIndex,swapRegs,swapOutput⟩ :=
      MainSwap.run_swap tested n k.val (NativeSwap.valuesOf reduced) denBits denRoom kpos k.isLt nle pc
        testResult.control testResult.dimension (NativeSwap.input_of_native tested reduced testResult.native)
        (by
          rw [NativeSwap.numerator_values]
          exact testResult.numerator)
        (constants_one testResult.constants) determinantBound quotientBounds.1 denCap pivotPositive coefficientBound pivotCoefficientBound
        quotientBounds.2.1 quotientBounds.2.2 divisible.1 numeratorNonzero divisible.2 basisSmall prefixSmall
    have next := nativeNext_swap position running fails
    have successor := nativeOuter_succ basis hn processed _ next
    have good := nativeOuter_good basis hn independent processed
    let after := reduced.swapStep k.val
    have afterGood : after.Valid ∧ after.b.independent :=
      (nativeProgressRules.step position _ good next).1
    have beforePos := stored_gram_positive position.state good.1 good.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have afterPos := stored_gram_positive after afterGood.1 afterGood.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have reducedPositive : 0 < reduced.d.get ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
      simpa only [reduced, LLLState.sizeReduce_d] using beforePos
    have failure := fails
    rw [(values_lovasz reduced k).1, (values_lovasz reduced k).2] at failure
    have ratio := swapStep_pivot_ratio reduced k.val kpos k.isLt reducedPositive failure
    have contraction : pivotPotential after + swapAllowanceAt k.val denBits ≤ pivotPotential position.state := by
      apply pivotPotential_swap position.state after k.val kpos k.isLt nle
        (fun i => nativeNext_d_le position _ good next i) beforePos afterPos
      simpa only [reduced, LLLState.sizeReduce_d] using ratio
    have nextIndex : (nativeOuter basis hn (processed+1)).index = max (k.val-1) 1 := by
      rw [successor]; rfl
    have ready : 1 < position.index → SkipReady basis hn (processed+1) := by
      intro moves
      have moves' : 1 < k.val := moves
      have nextRunning : (nativeOuter basis hn (processed+1)).index < n := by
        rw [nextIndex]; omega
      refine ⟨nextRunning,?_⟩
      have rowEq : currentRow (nativeOuter basis hn (processed+1)) nextRunning = previousRow k :=
        Fin.ext (by
          change (nativeOuter basis hn (processed+1)).index = (previousRow k).val
          rw [nextIndex]; change max (k.val-1) 1 = k.val-1; omega)
      have stateEq : (nativeOuter basis hn (processed+1)).state = after := congrArg NativePosition.state successor
      rw [rowEq,stateEq]
      exact movedRowNoops position.state k kpos good.1 good.2
    refine ⟨finish,testSteps+swapSteps,testCycles+swapCycles,testRun.thenDo swapRun,?_,
      outer_swapStored tested finish basis hn nle processed running testResult fails
        swapPc ready swapIndex swapRegs swapOutput⟩
    have nextCredit : guaranteedRetreatCredit k.val ≤
        outerCredit finish basis hn (processed+1) := by
      by_cases moves : 1 < k.val
      · have other : ¬ k.val = 1 := by omega
        have skipPc : finish.pc = BitVec.ofNat 64 (4096+4*179) := by
          simpa only [other,ite_false] using swapPc
        rw [outerCredit_skip finish basis hn (processed+1) skipPc,nextIndex]
        simp [guaranteedRetreatCredit,moves,show max (k.val-1) 1 = k.val-1 by omega]
      · simp [guaranteedRetreatCredit,moves]
    rw [successor]
    change testCycles + swapCycles + outerCredit state basis hn processed +
      advancePrefixCost k.val + pivotPotential after ≤
      advancePrefixCost (max (k.val - 1) 1) + pivotPotential position.state +
        outerCredit finish basis hn (processed+1)
    have indexCost := swap_cost_with_prefix denBits kpos k.isLt nle
    omega
  · obtain ⟨run,stored,mainPc⟩ := run_outerAdvance tested basis hn nle processed running testResult fails
    have next := nativeNext_advance position running fails
    have successor := nativeOuter_succ basis hn processed _ next
    refine ⟨advanceEnd tested,testSteps+2,testCycles+2,testRun.thenDo run,?_,stored⟩
    rw [successor]
    rw [outerCredit_main _ basis hn (processed+1) mainPc]
    change testCycles + 2 + outerCredit state basis hn processed + advancePrefixCost k.val + pivotPotential reduced ≤
      advancePrefixCost (k.val + 1) + pivotPotential position.state + nativeReductionCredit _
    rw [advancePrefixCost_succ _ kpos,
      pivotPotential_eq_of_d_eq (LLLState.sizeReduce_d position.state k.val)]
    omega

end HermiteSVP.RiscvCandidate.MainExecution
