import RiscvCandidate.MainOuterState

/-! Complete running-iteration prefix: guard, size reduction, and Lovász test. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure OuterTestResult {n : Nat} (finish : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (processed : Nat) (running : (nativeOuter basis hn processed).index<n) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*
    if leftValue ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
        (currentRow (nativeOuter basis hn processed) running) <
      rightValue ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
        (currentRow (nativeOuter basis hn processed) running) then 339 else 337)
  dimension : finish.getReg .x18 = BitVec.ofNat 64 n
  control : MainLovasz.Control finish (nativeOuter basis hn processed).index
  fuel : finish.getReg .x23 = BitVec.ofNat 64 (28008-(processed+1))
  native : NativeStored finish
    ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
  constants : ProgramConstants finish
  numerator : StoresInt finish (workSlot 278)
    (MainLovasz.numerator
      ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running))

theorem constants_one {state : State} (constants : ProgramConstants state) :
    StoresInt state (workSlot 282) 1 := by
  simpa [temporarySlot_work,initialConstant] using constants 0
theorem constants_deltaNumerator {state : State} (constants : ProgramConstants state) :
    StoresInt state (workSlot 284) 77 := by
  simpa [temporarySlot_work,initialConstant] using constants 2
theorem constants_deltaDenominator {state : State} (constants : ProgramConstants state) :
    StoresInt state (workSlot 285) 96 := by
  simpa [temporarySlot_work,initialConstant] using constants 3

theorem native_sizeReduced_gramDet_bound {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed k : Nat) (i : Fin (n+1)) :
    ((nativeOuter basis hn processed).state.sizeReduce k).d.get i ≤ 2 ^ (35 * i.val) := by
  rw [LLLState.sizeReduce_d]
  exact nativeOuter_gramDet_bound basis hn nle fits independent processed i

theorem native_sizeReduced_pivot_bound {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (k : Fin n) (positive : 0 < k.val) :
    (pivotCoefficient ((nativeOuter basis hn processed).state.sizeReduce k.val) k).natAbs ≤ 2 ^ (35*k.val-1) := by
  let before := nativeOuter basis hn processed
  have good := nativeOuter_good basis hn independent processed
  have raw := LLLState.sizeReduce_ν_bound before.state k.val k.isLt good.1 good.2
    (k.val - 1) (by omega)
  have determinant := nativeOuter_gramDet_bound basis hn nle fits independent processed
    ⟨k.val - 1 + 1, Nat.succ_lt_succ (previousRow k).isLt⟩
  have indexWidth : 35 * (k.val - 1 + 1) = (35*k.val-1)+1 := by omega
  change _ ≤ 2 ^ (35 * (k.val - 1 + 1)) at determinant
  rw [indexWidth, pow_succ, Nat.mul_comm (2^(35*k.val-1)) 2] at determinant
  change 2 * (pivotCoefficient (before.state.sizeReduce k.val) k).natAbs ≤ _ at raw
  exact Nat.le_of_mul_le_mul_left (raw.trans determinant) (by decide)

theorem run_outerIterationTestMain {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (within : processed<28008)
    (running : (nativeOuter basis hn processed).index<n)
    (stored : OuterStored state basis hn processed)
    (mainPc : state.pc = BitVec.ofNat 64 (4096+4*172))
    (b : Nat)
    (pivotCap : pivotDeterminant ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running) ≤ 2^b)
    (coefficientCap : (pivotCoefficient ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running)).natAbs ≤ 2^(b-1))
    (nextPositive : 0 < nextDeterminant ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running))
    (previousPositive : 0 < previousDeterminant ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running)) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles + nativeReductionCredit (nativeOuter basis hn processed) ≤ reductionSweepBudget (nativeOuter basis hn processed).index (nativeOuter basis hn processed).index + outerLovaszBudget (nativeOuter basis hn processed).index ∧
      (leftValue ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
          (currentRow (nativeOuter basis hn processed) running) <
        rightValue ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
          (currentRow (nativeOuter basis hn processed) running) →
        cycles + nativeReductionCredit (nativeOuter basis hn processed) ≤ reductionSweepBudget (nativeOuter basis hn processed).index (nativeOuter basis hn processed).index + lovaszSwapBudget (nativeOuter basis hn processed).index b) ∧
      OuterTestResult finish basis hn processed running := by
  let position := nativeOuter basis hn processed
  let k : Fin n := currentRow position running
  have kpos : 0<k.val := position.index_pos
  have guard := run_outerContinue state n k.val (28008-processed) mainPc stored.dimension
    stored.index stored.fuel nle kpos running (by omega) (by omega)
  let guardEnd := outerFuelEnd (outerTest state)
  have guardNative : NativeStored guardEnd position.state :=
    stored.native.workFrame nle (fun index hi => guard.2.2.2.2.memory index (by omega) (by simp))
  have guardConstants : ProgramConstants guardEnd := by
    intro index
    have constant := stored.constants index
    rw [temporarySlot_work] at constant ⊢
    exact guard.2.2.2.2.frame _ (by have := index.isLt; omega) (by simp) constant
  have guardDimension := (guard.2.2.2.2.main .x18 (by simp [MainRegister]) (by simp)).trans stored.dimension
  have guardIndex := (guard.2.2.2.2.main .x19 (by simp [MainRegister]) (by simp)).trans stored.index
  have guardStack := (guard.2.2.2.2.main .x2 (by simp [MainRegister]) (by simp)).trans stored.stack
  have guardFuel : guardEnd.getReg .x23 = BitVec.ofNat 64 (28008-(processed+1)) := by
    convert guard.2.2.2.1 using 1 <;> congr 1 <;> omega
  classical
  let skip := decide (RowNoops position.state k)
  have already (enabled : skip = true) : RowNoops position.state k := of_decide_eq_true enabled
  have price : pricedReductionSweep k.val k.val skip + nativeReductionCredit position ≤
      reductionSweepBudget k.val k.val := by
    by_cases inert : RowNoops position.state k
    · have enabled : skip = true := decide_eq_true inert
      rw [enabled,nativeReductionCredit_of_noops position running inert]
      simp only [pricedReductionSweep,if_true,reductionCredit]
      have le := reductionNoopBudget_le k.val k.val
      change reductionNoopBudget k.val k.val +
        (reductionSweepBudget k.val k.val - reductionNoopBudget k.val k.val) ≤ reductionSweepBudget k.val k.val
      omega
    · have disabled : skip = false := decide_eq_false inert
      rw [disabled,nativeReductionCredit_of_active position running inert]
      simp [pricedReductionSweep]
  obtain ⟨reducedEnd,reduceSteps,reduceCycles,reduceRun,reduceCost,reduceResult⟩ :=
    run_sizeReduce guardEnd basis hn nle fits independent processed k kpos rfl skip already guard.2.1
      guardDimension guardIndex guard.2.2.1 guardNative (constants_one guardConstants) guardStack
  have reducedIndex := (reduceResult.registers .x19 (by simp [MainRegister])
    (by decide) (by decide) (by decide)).trans guardIndex
  have reducedDimension := (reduceResult.registers .x18 (by simp [MainRegister])
    (by decide) (by decide) (by decide)).trans guardDimension
  have reducedStack := (reduceResult.registers .x2 (by simp [MainRegister])
    (by decide) (by decide) (by decide)).trans guardStack
  have reducedFuel := (reduceResult.registers .x23 (by simp [MainRegister])
    (by decide) (by decide) (by decide)).trans guardFuel
  have reducedConstants := reduceResult.memory.constants (by have := k.isLt; omega) guardConstants
  obtain ⟨finish,testSteps,testCycles,testRun,testCost,testSwap,testPC,testControl,testNative,testNumerator,testEffect⟩ :=
    run_lovaszSwap reducedEnd (position.state.sizeReduce k.val) k b kpos nle reduceResult.pc reducedIndex
      reducedStack reduceResult.native (constants_deltaNumerator reducedConstants) (constants_deltaDenominator reducedConstants)
      (native_sizeReduced_gramDet_bound basis hn nle fits independent processed k.val) (native_sizeReduced_pivot_bound basis hn nle fits independent processed k kpos)
      pivotCap coefficientCap nextPositive previousPositive
  have initial := initialEnd_fields reducedEnd k.val kpos reduceResult.pc reducedIndex reducedStack
  have testDimension : finish.getReg .x18 = reducedEnd.getReg .x18 :=
    (testEffect.main .x18 (by simp [MainRegister])).trans
      (initial.2.2.2 .x18 (by decide) (by decide))
  have testFuel : finish.getReg .x23 = reducedEnd.getReg .x23 :=
    (testEffect.main .x23 (by simp [MainRegister])).trans
      (initial.2.2.2 .x23 (by decide) (by decide))
  have testConstants : ProgramConstants finish := by
    intro index
    have original := reducedConstants index
    have atInitial : StoresInt (initialEnd reducedEnd) (temporarySlot (26+index.val)) (initialConstant index) :=
      original.frame (fun _ _ => initial.2.2.1 _)
    rw [temporarySlot_work] at atInitial ⊢
    apply testEffect.frame _ (by have := index.isLt; omega) _ atInitial
    simp; omega
  change reduceCycles ≤ pricedReductionSweep (nativeOuter basis hn processed).index
    (nativeOuter basis hn processed).index skip at reduceCost
  change pricedReductionSweep (nativeOuter basis hn processed).index (nativeOuter basis hn processed).index skip +
    nativeReductionCredit (nativeOuter basis hn processed) ≤
    reductionSweepBudget (nativeOuter basis hn processed).index (nativeOuter basis hn processed).index at price
  change testCycles ≤ outerLovaszBudget (nativeOuter basis hn processed).index - 4 at testCost
  have enough : 4 ≤ outerLovaszBudget (nativeOuter basis hn processed).index := by unfold outerLovaszBudget; omega
  have enoughSwap : 4 ≤ lovaszSwapBudget (nativeOuter basis hn processed).index b := by
    unfold lovaszSwapBudget lovaszSwapRaw outerLovaszBudget; omega
  exact ⟨finish,4+reduceSteps+testSteps,4+reduceCycles+testCycles,
    (guard.1.thenDo reduceRun).thenDo testRun,by omega,fun h => by have := testSwap h; change testCycles ≤ lovaszSwapBudget (nativeOuter basis hn processed).index b - 4 at this; omega,testPC,
    testDimension.trans reducedDimension,testControl,testFuel.trans reducedFuel,
    testNative,testConstants,testNumerator⟩

theorem run_outerIterationTestSkip {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (within : processed<28008)
    (running : (nativeOuter basis hn processed).index<n)
    (stored : OuterStored state basis hn processed)
    (skipPc : state.pc = BitVec.ofNat 64 (4096+4*179))
    (noops : RowNoops (nativeOuter basis hn processed).state (currentRow (nativeOuter basis hn processed) running))
    (b : Nat)
    (pivotCap : pivotDeterminant ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running) ≤ 2^b)
    (coefficientCap : (pivotCoefficient ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running)).natAbs ≤ 2^(b-1))
    (nextPositive : 0 < nextDeterminant ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running))
    (previousPositive : 0 < previousDeterminant ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running)) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles ≤ outerLovaszBudget (nativeOuter basis hn processed).index ∧
      (leftValue ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
          (currentRow (nativeOuter basis hn processed) running) <
        rightValue ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
          (currentRow (nativeOuter basis hn processed) running) →
        cycles ≤ lovaszSwapBudget (nativeOuter basis hn processed).index b) ∧
      OuterTestResult finish basis hn processed running := by
  let position := nativeOuter basis hn processed
  let k : Fin n := currentRow position running
  have kpos : 0<k.val := position.index_pos
  have unchanged : position.state.sizeReduce k.val = position.state := sizeReduce_of_noops k _ noops
  have skipRun := run_outerSkip state (28008-processed) skipPc stored.fuel (by omega) (by omega)
  have skipFields := outerSkipEnd_fields state (28008-processed) skipPc stored.fuel (by omega) (by omega)
  let skipEnd := outerSkipEnd state
  have skipNative : NativeStored skipEnd (position.state.sizeReduce k.val) := by
    rw [unchanged]
    exact stored.native.workFrame nle (fun index hi => skipFields.2.2.memory index (by omega) (by simp))
  have skipConstants : ProgramConstants skipEnd := by
    intro index
    have constant := stored.constants index
    rw [temporarySlot_work] at constant ⊢
    exact skipFields.2.2.frame _ (by have := index.isLt; omega) (by simp) constant
  have skipDimension := (skipFields.2.2.main .x18 (by simp [MainRegister]) (by simp)).trans stored.dimension
  have skipIndex := (skipFields.2.2.main .x19 (by simp [MainRegister]) (by simp)).trans stored.index
  have skipStack := (skipFields.2.2.main .x2 (by simp [MainRegister]) (by simp)).trans stored.stack
  have skipFuel : skipEnd.getReg .x23 = BitVec.ofNat 64 (28008-(processed+1)) := by
    convert skipFields.2.1 using 1 <;> congr 1 <;> omega
  obtain ⟨finish,testSteps,testCycles,testRun,testCost,testSwap,testPC,testControl,testNative,testNumerator,testEffect⟩ :=
    run_lovaszSwap skipEnd (position.state.sizeReduce k.val) k b kpos nle skipFields.1 skipIndex
      skipStack skipNative (constants_deltaNumerator skipConstants) (constants_deltaDenominator skipConstants)
      (native_sizeReduced_gramDet_bound basis hn nle fits independent processed k.val) (native_sizeReduced_pivot_bound basis hn nle fits independent processed k kpos)
      pivotCap coefficientCap nextPositive previousPositive
  have initial := initialEnd_fields skipEnd k.val kpos skipFields.1 skipIndex skipStack
  have testDimension : finish.getReg .x18 = skipEnd.getReg .x18 :=
    (testEffect.main .x18 (by simp [MainRegister])).trans
      (initial.2.2.2 .x18 (by decide) (by decide))
  have testFuel : finish.getReg .x23 = skipEnd.getReg .x23 :=
    (testEffect.main .x23 (by simp [MainRegister])).trans
      (initial.2.2.2 .x23 (by decide) (by decide))
  have testConstants : ProgramConstants finish := by
    intro index
    have original := skipConstants index
    have atInitial : StoresInt (initialEnd skipEnd) (temporarySlot (26+index.val)) (initialConstant index) :=
      original.frame (fun _ _ => initial.2.2.1 _)
    rw [temporarySlot_work] at atInitial ⊢
    apply testEffect.frame _ (by have := index.isLt; omega) _ atInitial
    simp; omega
  change testCycles ≤ outerLovaszBudget (nativeOuter basis hn processed).index - 4 at testCost
  have enough : 4 ≤ outerLovaszBudget (nativeOuter basis hn processed).index := by unfold outerLovaszBudget; omega
  have enoughSwap : 4 ≤ lovaszSwapBudget (nativeOuter basis hn processed).index b := by
    unfold lovaszSwapBudget lovaszSwapRaw outerLovaszBudget; omega
  exact ⟨finish,3+testSteps,3+testCycles,skipRun.thenDo testRun,by omega,fun h => by have := testSwap h; change testCycles ≤ lovaszSwapBudget (nativeOuter basis hn processed).index b - 4 at this; omega,testPC,
    testDimension.trans skipDimension,testControl,testFuel.trans skipFuel,
    testNative,testConstants,testNumerator⟩

theorem run_outerIterationTest {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (within : processed<28008)
    (running : (nativeOuter basis hn processed).index<n)
    (stored : OuterStored state basis hn processed)
    (b : Nat)
    (pivotCap : pivotDeterminant ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running) ≤ 2^b)
    (coefficientCap : (pivotCoefficient ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running)).natAbs ≤ 2^(b-1))
    (nextPositive : 0 < nextDeterminant ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running))
    (previousPositive : 0 < previousDeterminant ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
      (currentRow (nativeOuter basis hn processed) running)) :
    ∃ finish instructions cycles, Runs Program.image state finish instructions cycles ∧
      cycles + outerCredit state basis hn processed ≤ reductionSweepBudget (nativeOuter basis hn processed).index (nativeOuter basis hn processed).index + outerLovaszBudget (nativeOuter basis hn processed).index ∧
      (leftValue ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
          (currentRow (nativeOuter basis hn processed) running) <
        rightValue ((nativeOuter basis hn processed).state.sizeReduce (nativeOuter basis hn processed).index)
          (currentRow (nativeOuter basis hn processed) running) →
        cycles + outerCredit state basis hn processed ≤ reductionSweepBudget (nativeOuter basis hn processed).index (nativeOuter basis hn processed).index + lovaszSwapBudget (nativeOuter basis hn processed).index b) ∧
      OuterTestResult finish basis hn processed running := by
  rcases stored.pc with mainPc | ⟨skipPc, _, noops⟩
  · rw [outerCredit_main state basis hn processed mainPc]
    exact run_outerIterationTestMain state basis hn nle fits independent processed within running stored mainPc
      b pivotCap coefficientCap nextPositive previousPositive
  · rw [outerCredit_skip state basis hn processed skipPc]
    obtain ⟨finish,instructions,cycles,run,cost,swapCost,result⟩ :=
      run_outerIterationTestSkip state basis hn nle fits independent processed within running stored skipPc noops
        b pivotCap coefficientCap nextPositive previousPositive
    exact ⟨finish,instructions,cycles,run,by omega,fun h => by have := swapCost h; omega,result⟩

end HermiteSVP.RiscvCandidate.MainExecution
