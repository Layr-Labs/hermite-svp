import RiscvCandidate.MainReduceQuotientBlocks
import RiscvCandidate.ReductionCycles

/-! Actual machine computation of the nearest quotient used by native LLL. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem quotientReturn (stage : QuotientStage) :
    BitVec.ofNat 64 (4096 + 4 * (quotientIndex stage + quotientCount stage)) &&& ~~~(1#64) =
      BitVec.ofNat 64 (4096 + 4 * (quotientIndex stage + quotientCount stage)) := by
  cases stage <;> decide

theorem nearestQuotient_ediv (a : Int) (d : Nat) :
    LLLState.nearestQuotient a d = (2*a+(d:Int))/(2*(d:Int)) := by
  unfold LLLState.nearestQuotient
  exact Int.fdiv_eq_ediv_of_nonneg _ (Int.mul_nonneg (by decide) (Int.natCast_nonneg d))

structure QuotientResult (start finish : State) (value : Int) : Prop where
  stored : StoresInt finish (workSlot 272) value
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * 214)
  effect : WorkEffect start finish [257,258,272,280,281]

theorem run_nearestQuotient (state : State) (index rank : Nat) (a : Int) (d : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 196))
    (counter : state.getReg .x24 = BitVec.ofNat 64 index)
    (indexBound : index ≤ 8) (rankBound : rank ≤ 7)
    (doubleStored : StoresInt state (workSlot 256) (2*a))
    (dStored : StoresInt state (workSlot (192+index)) (d:Int))
    (oneStored : StoresInt state (workSlot 282) 1)
    (doubleBound : (2*a).natAbs ≤ 2^(reductionCoefficientBits rank index+1))
    (numeratorBound : (2*a+(d:Int)).natAbs ≤ 2 ^ reductionDividendBits rank index)
    (quotientBound : (LLLState.nearestQuotient a d).natAbs ≤ 2 ^ reductionPrefixBits rank index)
    (dBound : d ≤ 2 ^ (35 * index)) (positive : 0 < d)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionDivisionBudget rank index + reductionQuotientPrepBudget rank index ∧
      QuotientResult state finish (LLLState.nearestQuotient a d) := by
  have divisorBound : (d:Int).natAbs ≤ 2^(35*index) := by simpa using dBound
  have divisorNum : (d:Int).natAbs ≤ 2^(reductionCoefficientBits rank index+1) := by
    apply divisorBound.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold reductionCoefficientBits
    omega
  have numCapacity : (reductionCoefficientBits rank index+1)/32+1 < 256 := by
    have h := reductionDividendBits_le rankBound indexBound
    unfold reductionDividendBits at h
    omega
  have doubleDivisorBound : ((d:Int)+(d:Int)).natAbs ≤ 2 ^ reductionDivisorBits index := by
    have double : 2*d ≤ 2 ^ reductionDivisorBits index := by
      calc 2*d ≤ 2*2^(35*index) := Nat.mul_le_mul_left 2 dBound
           _ = _ := by rw [reductionDivisorBits, pow_succ]; omega
    rw [← Int.natCast_add, Int.natAbs_natCast]
    simpa only [two_mul] using double
  let numStart := quotientSetup .numerator state
  have numFields := quotientSetup_fields .numerator state index pc counter
  have numSetup := quotientSetup_effect .numerator state
  obtain ⟨numEnd,numSteps,numRun,numCost,numResult⟩ :=
    run_workAddSubBounded numStart 257 256 (192+index) (2*a) (d:Int) false
      (reductionCoefficientBits rank index+1) numFields.1
      numFields.2.2.1 numFields.2.2.2.1 numFields.2.2.2.2
      (numSetup.frame 256 (by decide) (by simp) doubleStored)
      (numSetup.frame _ (by omega) (by simp) dStored)
      (by decide) (by decide) (by omega) (by decide) (by omega) doubleBound divisorNum numCapacity
      ((numSetup.main .x2 (by simp [MainRegister])).trans sp)
  have numEffect : WorkEffect state numEnd [257] := by simpa using numSetup.trans numResult.effect
  have numPc : numEnd.pc = BitVec.ofNat 64 (4096+4*202) := by
    rw [numResult.pc,numFields.2.1,quotientReturn]
    rfl
  let denStart := quotientSetup .denominator numEnd
  have denCounter := (numEffect.main .x24 (by simp [MainRegister])).trans counter
  have denFields := quotientSetup_fields .denominator numEnd index numPc denCounter
  have denSetup := quotientSetup_effect .denominator numEnd
  have divisor1 := numEffect.frame (192+index) (by omega) (by simp; omega) dStored
  have divisor2 := denSetup.frame (192+index) (by omega) (by simp) divisor1
  obtain ⟨denEnd,denSteps,denRun,denCost,denResult⟩ :=
    run_workAddSubBounded denStart 258 (192+index) (192+index) (d:Int) (d:Int) false
      (35*index) denFields.1
      denFields.2.2.1 denFields.2.2.2.1 denFields.2.2.2.2 divisor2 divisor2
      (by decide) (by omega) (by omega) (by omega) (by omega) divisorBound divisorBound (by omega)
      ((denSetup.main .x2 (by simp [MainRegister])).trans
        ((numEffect.main .x2 (by simp [MainRegister])).trans sp))
  have denEffect : WorkEffect state denEnd [257,258] := by
    simpa using (numEffect.trans denSetup).trans denResult.effect
  have denPc : denEnd.pc = BitVec.ofNat 64 (4096+4*210) := by
    rw [denResult.pc,denFields.2.1,quotientReturn]
    rfl
  let divStart := quotientSetup .divide denEnd
  have divCounter := (denEffect.main .x24 (by simp [MainRegister])).trans counter
  have divFields := quotientSetup_fields .divide denEnd index denPc divCounter
  have divSetup := quotientSetup_effect .divide denEnd
  have numerator1 := denSetup.frame 257 (by decide) (by simp) numResult.stored
  have numerator2 := denResult.effect.frame 257 (by decide) (by simp) numerator1
  have numerator3 := divSetup.frame 257 (by decide) (by simp) numerator2
  have divisor3 := divSetup.frame 258 (by decide) (by simp) denResult.stored
  have one3 := divSetup.frame 282 (by decide) (by simp)
    (denEffect.frame 282 (by decide) (by simp) oneStored)
  have absQuotientBound : (2*a+(d:Int)).natAbs / ((d:Int)+(d:Int)).natAbs ≤ 2 ^ reductionPrefixBits rank index := by
    have doubleDen : (2 : Int)*(d:Int) = (d:Int)+(d:Int) := two_mul _
    rw [nearestQuotient_ediv, doubleDen, Int.natAbs_ediv] at quotientBound
    exact (Nat.le_add_right _ _).trans quotientBound
  obtain ⟨finish,divSteps,divCycles,divRun,divCost,divResult⟩ :=
    run_workDivWithQuotient divStart 272 257 258 (2*a+(d:Int)) ((d:Int)+(d:Int)) (reductionDividendBits rank index) (reductionDivisorBits index) (reductionPrefixBits rank index) divFields.1
      divFields.2.2.1 divFields.2.2.2.1 divFields.2.2.2.2
      numerator3 divisor3 one3 (by decide) (by decide) (by decide) (by decide) (by decide)
      numeratorBound doubleDivisorBound absQuotientBound (reductionDividendBits_le rankBound indexBound) (by unfold reductionDivisorBits; omega) (by exact_mod_cast Nat.add_pos_left positive d)
      ((divSetup.main .x2 (by simp [MainRegister])).trans
        ((denEffect.main .x2 (by simp [MainRegister])).trans sp))
  change divCycles ≤ reductionDivisionBudget rank index at divCost
  have fullRun := ((((run_quotientSetup .numerator state pc).thenDo numRun).thenDo
    (run_quotientSetup .denominator numEnd numPc)).thenDo denRun).thenDo
    ((run_quotientSetup .divide denEnd denPc).thenDo divRun)
  refine ⟨finish,6+numSteps+8+denSteps+(4+divSteps),6+numSteps+8+denSteps+(4+divCycles),fullRun,by unfold reductionQuotientPrepBudget; omega,?_,?_,?_⟩
  · simpa only [nearestQuotient_ediv, two_mul] using divResult.stored
  · rw [divResult.pc,divFields.2.1,quotientReturn]
    rfl
  · simpa using (denEffect.trans divSetup).trans divResult.effect

end HermiteSVP.RiscvCandidate.MainExecution
