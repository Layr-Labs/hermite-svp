import RiscvCandidate.MainReducePivotBlocks

/-! The concrete final coefficient update of one size-reduction column. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem pivotReturn (stage : ReduceRowStage) :
    BitVec.ofNat 64 (4096+4*(pivotIndex stage+pivotCount stage)) &&& ~~~(1#64) =
      BitVec.ofNat 64 (4096+4*(pivotIndex stage+pivotCount stage)) := by
  cases stage <;> decide

structure PivotResult (start finish : State) (k j : Nat) (value : Int) : Prop where
  stored : StoresInt finish (coefficientSlot k j) value
  pc : finish.pc = BitVec.ofNat 64 (4096+4*288)
  effect : WorkEffect start finish [259,260,reduceRowWork true k j]

theorem run_pivot (state : State) (k j index : Nat) (quotient divisor target : Int)
    (divisorBits updateBits : Nat) (divisorCap : divisorBits ≤ 245) (updateCap : updateBits ≤ 274)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*267))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 index)
    (hk : k < 8) (hj : j < 8) (hi : index ≤ 8)
    (qStored : StoresInt state (workSlot 272) quotient)
    (dStored : StoresInt state (workSlot (192+index)) divisor)
    (targetStored : StoresInt state (coefficientSlot k j) target)
    (qBound : quotient.natAbs ≤ 2^29) (dBound : divisor.natAbs ≤ 2^divisorBits)
    (targetBound : target.natAbs ≤ 2^updateBits) (productBound : (quotient*divisor).natAbs ≤ 2^updateBits)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ pivotCycleBudget divisorBits updateBits ∧
      PivotResult state finish k j (target-quotient*divisor) := by
  have targetIndex := reduceRowWork_lt true k j hk hj
  have target0 : StoresInt state (workSlot (reduceRowWork true k j)) target := by
    simpa only [coefficientSlot_work,reduceRowWork,ite_true] using targetStored
  let mulStart := pivotSetup .multiply state
  have mulFields := pivotSetup_fields .multiply state k j index pc rk rj rnext
  have mulSetup := pivotSetup_effect .multiply state
  obtain ⟨mulEnd,mulSteps,mulCycles,mulRun,mulCost,mulResult⟩ :=
    run_workMul mulStart 259 272 (192+index) quotient divisor 29 divisorBits mulFields.1
      mulFields.2.2.1 mulFields.2.2.2.1 mulFields.2.2.2.2
      (mulSetup.frame 272 (by decide) (by simp) qStored)
      (mulSetup.frame _ (by omega) (by simp) dStored)
      (by decide) (by decide) (by omega) (by decide) (by omega) qBound dBound (by omega)
      ((mulSetup.main .x2 (by simp [MainRegister])).trans sp)
  have mulEffect : WorkEffect state mulEnd [259] := by simpa using mulSetup.trans mulResult.effect
  have mulPc : mulEnd.pc = BitVec.ofNat 64 (4096+4*273) := by
    rw [mulResult.pc,mulFields.2.1,pivotReturn]; rfl
  have mulK := (mulEffect.main .x19 (by simp [MainRegister])).trans rk
  have mulJ := (mulEffect.main .x20 (by simp [MainRegister])).trans rj
  have mulNext := (mulEffect.main .x24 (by simp [MainRegister])).trans rnext
  let subStart := pivotSetup .subtract mulEnd
  have subFields := pivotSetup_fields .subtract mulEnd k j index mulPc mulK mulJ mulNext
  have subSetup := pivotSetup_effect .subtract mulEnd
  have one : (29:Nat)/32+1 = 1 := rfl
  rw [one] at mulCost
  have target1 := mulEffect.frame _ (by omega) (by simp; omega) target0
  obtain ⟨subEnd,subSteps,subRun,subCost,subResult⟩ :=
    run_workAddSubBounded subStart 260 (reduceRowWork true k j) 259 target (quotient*divisor) true updateBits
      subFields.1 subFields.2.2.1 subFields.2.2.2.1 subFields.2.2.2.2
      (subSetup.frame _ (by omega) (by simp) target1)
      (subSetup.frame 259 (by decide) (by simp) mulResult.stored)
      (by decide) (by omega) (by decide) (by omega) (by decide) targetBound productBound (by omega)
      ((subSetup.main .x2 (by simp [MainRegister])).trans
        ((mulEffect.main .x2 (by simp [MainRegister])).trans sp))
  have subEffect : WorkEffect state subEnd [259,260] := by
    simpa using (mulEffect.trans subSetup).trans subResult.effect
  have subPc : subEnd.pc = BitVec.ofNat 64 (4096+4*281) := by
    rw [subResult.pc,subFields.2.1,pivotReturn]; rfl
  have subK := (subEffect.main .x19 (by simp [MainRegister])).trans rk
  have subJ := (subEffect.main .x20 (by simp [MainRegister])).trans rj
  have subNext := (subEffect.main .x24 (by simp [MainRegister])).trans rnext
  let copyStart := pivotSetup .copy subEnd
  have copyFields := pivotSetup_fields .copy subEnd k j index subPc subK subJ subNext
  have copySetup := pivotSetup_effect .copy subEnd
  have outputBound : (target-quotient*divisor).natAbs ≤ 2^(updateBits+1) := by
    simpa only [sub_eq_add_neg, Int.natAbs_neg] using
      add_abs_pow_bound target (-(quotient*divisor)) updateBits targetBound
        (by simpa only [Int.natAbs_neg] using productBound)
  obtain ⟨finish,copySteps,copyRun,copyCost,copyResult⟩ :=
    run_workCopyBounded copyStart (reduceRowWork true k j) 260 (target-quotient*divisor) (updateBits+1)
      copyFields.1 copyFields.2.2.1 copyFields.2.2.2.1
      (copySetup.frame 260 (by decide) (by simp) subResult.stored)
      (by omega) (by decide) (by omega) outputBound
      ((copySetup.main .x2 (by simp [MainRegister])).trans
        ((subEffect.main .x2 (by simp [MainRegister])).trans sp))
  have fullRun := ((((run_pivotSetup .multiply state pc).thenDo mulRun).thenDo
    (run_pivotSetup .subtract mulEnd mulPc)).thenDo subRun).thenDo
    ((run_pivotSetup .copy subEnd subPc).thenDo copyRun)
  refine ⟨finish,6+mulSteps+8+subSteps+(7+copySteps),
    6+mulCycles+8+subSteps+(7+copySteps),fullRun,by unfold pivotCycleBudget; omega,?_,?_,?_⟩
  · simpa only [coefficientSlot_work,reduceRowWork,ite_true] using copyResult.stored
  · rw [copyResult.pc,copyFields.2.1,pivotReturn]; rfl
  · simpa using (subEffect.trans copySetup).trans copyResult.effect

end HermiteSVP.RiscvCandidate.MainExecution
