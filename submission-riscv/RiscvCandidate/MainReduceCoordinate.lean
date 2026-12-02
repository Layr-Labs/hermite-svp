import RiscvCandidate.ReductionCycles
import RiscvCandidate.MainReduceBlocks
import RiscvCandidate.MainWorkCalls
import RiscvCandidate.MainReduceBasisFast

/-! The actual multiply/subtract/copy update of one row coordinate during
LLL size reduction, for either the basis or the scaled coefficients. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem reduceRowSetup_effect (coefficients : Bool) (stage : ReduceRowStage) (state : State) :
    WorkEffect state (reduceRowSetup coefficients stage state) [] :=
  WorkEffect.of_memory (reduceRowSetup_main coefficients stage state)
    (reduceRowSetup_memory coefficients stage state)

private theorem setupReturn (coefficients : Bool) (stage : ReduceRowStage) :
    BitVec.ofNat 64 (4096 + 4 * (reduceRowIndex coefficients stage + reduceRowCount stage)) &&&
      ~~~(1#64) =
    BitVec.ofNat 64 (4096 + 4 * (reduceRowIndex coefficients stage + reduceRowCount stage)) := by
  cases coefficients <;> cases stage <;> decide

structure ReduceCoordinateResult (start finish : State) (coefficients : Bool)
    (k i : Nat) (value : Int) : Prop where
  stored : StoresInt finish (reduceRowSlot coefficients k i) value
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * (reduceRowIndex coefficients .copy + 7))
  effect : WorkEffect start finish [259,260,reduceRowWork coefficients k i]

private theorem run_reduceCoordinateCalls (coefficients : Bool) (state : State)
    (k j i : Nat) (quotient source target : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowIndex coefficients .multiply))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (ri : state.getReg .x21 = BitVec.ofNat 64 i)
    (hk : k < 8) (hj : j < 8) (hi : i < 8)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (sourceStored : StoresInt state (reduceRowSlot coefficients j i) source)
    (targetStored : StoresInt state (reduceRowSlot coefficients k i) target)
    (qBound : quotient.natAbs ≤ 2^29) (sourceBound : source.natAbs ≤ 2^coordinateSourceBits coefficients i)
    (targetBound : target.natAbs ≤ 2^coordinateUpdateBits coefficients i) (productBound : (quotient*source).natAbs ≤ 2^coordinateUpdateBits coefficients i)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) (live : coefficients = true) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ coordinateCycleBudget coefficients i ∧
      ReduceCoordinateResult state finish coefficients k i (target-quotient*source) := by
  have sourceIndex := reduceRowWork_lt coefficients j i hj hi
  have targetIndex := reduceRowWork_lt coefficients k i hk hi
  let mulStart := reduceRowSetup coefficients .multiply state
  have mulFields := reduceRowSetup_fields coefficients .multiply state k j i pc rk rj ri
  have mulSetup := reduceRowSetup_effect coefficients .multiply state
  have mulDestination : mulStart.getReg .x10 = workSlot 259 := by
    exact mulFields.2.2.1.trans (temporarySlot_work 3)
  have mulLeft : mulStart.getReg .x11 = workSlot 272 := by
    exact mulFields.2.2.2.1.trans (temporarySlot_work 16)
  have mulRight : mulStart.getReg .x12 = workSlot (reduceRowWork coefficients j i) :=
    mulFields.2.2.2.2.1.trans (reduceRowSlot_work coefficients j i)
  have quotient0 : StoresInt state (workSlot 272) quotient := by
    simpa only [temporarySlot_work] using qStored
  have source0 : StoresInt state (workSlot (reduceRowWork coefficients j i)) source := by
    simpa only [reduceRowSlot_work] using sourceStored
  have target0 : StoresInt state (workSlot (reduceRowWork coefficients k i)) target := by
    simpa only [reduceRowSlot_work] using targetStored
  obtain ⟨mulEnd,mulSteps,mulCycles,mulRun,mulCost,mulResult⟩ :=
    run_workMul mulStart 259 272 (reduceRowWork coefficients j i) quotient source 29 (coordinateSourceBits coefficients i)
      mulFields.1 mulDestination mulLeft mulRight
      (mulSetup.frame 272 (by decide) (by simp) quotient0)
      (mulSetup.frame _ (by omega) (by simp) source0)
      (by decide) (by decide) (by omega) (by decide) (by omega)
      qBound sourceBound (by cases coefficients <;> simp [coordinateSourceBits] <;> omega)
      ((mulSetup.main .x2 (by simp [MainRegister])).trans sp)
  have mulEffect : WorkEffect state mulEnd [259] := by
    simpa using mulSetup.trans mulResult.effect
  have mulPc : mulEnd.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowIndex coefficients .subtract) := by
    rw [mulResult.pc, mulFields.2.1, setupReturn]
    cases coefficients <;> rfl
  have mulK := (mulEffect.main .x19 (by simp [MainRegister])).trans rk
  have mulJ := (mulEffect.main .x20 (by simp [MainRegister])).trans rj
  have mulI := (mulEffect.main .x21 (by simp [MainRegister])).trans ri
  let subStart := reduceRowSetup coefficients .subtract mulEnd
  have subFields := reduceRowSetup_fields coefficients .subtract mulEnd k j i mulPc mulK mulJ mulI
  have subSetup := reduceRowSetup_effect coefficients .subtract mulEnd
  have subDestination : subStart.getReg .x10 = workSlot 260 :=
    subFields.2.2.1.trans (temporarySlot_work 4)
  have subLeft : subStart.getReg .x11 = workSlot (reduceRowWork coefficients k i) :=
    subFields.2.2.2.1.trans (reduceRowSlot_work coefficients k i)
  have subRight : subStart.getReg .x12 = workSlot 259 :=
    subFields.2.2.2.2.1.trans (temporarySlot_work 3)
  have target1 := mulEffect.frame (reduceRowWork coefficients k i) (by omega) (by simp; omega) target0
  obtain ⟨subEnd,subSteps,subRun,subCost,subResult⟩ :=
    run_workAddSubBounded subStart 260 (reduceRowWork coefficients k i) 259 target (quotient*source) true
      (coordinateUpdateBits coefficients i)
      subFields.1 subDestination subLeft subRight
      (subSetup.frame _ (by omega) (by simp) target1)
      (subSetup.frame 259 (by decide) (by simp) mulResult.stored)
      (by decide) (by omega) (by decide) (by omega) (by decide) targetBound productBound
      (by cases coefficients <;> simp [coordinateUpdateBits] <;> omega)
      ((subSetup.main .x2 (by simp [MainRegister])).trans
        ((mulEffect.main .x2 (by simp [MainRegister])).trans sp))
  have subEffect : WorkEffect state subEnd [259,260] := by
    simpa using (mulEffect.trans subSetup).trans subResult.effect
  have subPc : subEnd.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowIndex coefficients .copy) := by
    rw [subResult.pc, subFields.2.1, setupReturn]
    cases coefficients <;> rfl
  have subK := (subEffect.main .x19 (by simp [MainRegister])).trans rk
  have subJ := (subEffect.main .x20 (by simp [MainRegister])).trans rj
  have subI := (subEffect.main .x21 (by simp [MainRegister])).trans ri
  let copyStart := reduceRowSetup coefficients .copy subEnd
  have copyFields := reduceRowSetup_fields coefficients .copy subEnd k j i subPc subK subJ subI
  have copySetup := reduceRowSetup_effect coefficients .copy subEnd
  have copyDestination : copyStart.getReg .x10 = workSlot (reduceRowWork coefficients k i) :=
    copyFields.2.2.1.trans (reduceRowSlot_work coefficients k i)
  have copyLeft : copyStart.getReg .x11 = workSlot 260 :=
    copyFields.2.2.2.1.trans (temporarySlot_work 4)
  have outputBound : (target-quotient*source).natAbs ≤ 2^(coordinateUpdateBits coefficients i+1) := by
    simpa only [sub_eq_add_neg, Int.natAbs_neg] using
      add_abs_pow_bound target (-(quotient*source)) (coordinateUpdateBits coefficients i)
        targetBound (by simpa only [Int.natAbs_neg] using productBound)
  obtain ⟨finish,copySteps,copyRun,copyCost,copyResult⟩ :=
    run_workCopyBounded copyStart (reduceRowWork coefficients k i) 260 (target-quotient*source)
      (coordinateUpdateBits coefficients i+1)
      copyFields.1 copyDestination copyLeft
      (copySetup.frame 260 (by decide) (by simp) subResult.stored)
      (by omega) (by decide) (by omega) outputBound
      ((copySetup.main .x2 (by simp [MainRegister])).trans
        ((subEffect.main .x2 (by simp [MainRegister])).trans sp))
  have fullRun := ((((run_reduceRowSetup coefficients .multiply state pc live).thenDo mulRun).thenDo
    (run_reduceRowSetup coefficients .subtract mulEnd mulPc live)).thenDo subRun).thenDo
    ((run_reduceRowSetup coefficients .copy subEnd subPc live).thenDo copyRun)
  refine ⟨finish,8+mulSteps+8+subSteps+(7+copySteps),
    8+mulCycles+8+subSteps+(7+copySteps), fullRun, ?_, ?_⟩
  · have one : (29:Nat)/32+1 = 1 := rfl
    rw [one] at mulCost
    subst live
    unfold coordinateCycleBudget
    simp only [↓reduceIte]
    omega
  · refine ⟨by simpa only [reduceRowSlot_work] using copyResult.stored, ?_, ?_⟩
    · rw [copyResult.pc, copyFields.2.1, setupReturn]
      rfl
    · simpa using (subEffect.trans copySetup).trans copyResult.effect

theorem run_reduceCoordinate (coefficients : Bool) (state : State)
    (k j i : Nat) (quotient source target : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowIndex coefficients .multiply))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (ri : state.getReg .x21 = BitVec.ofNat 64 i)
    (hk : k < 8) (hj : j < 8) (hi : i < 8)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (sourceStored : StoresInt state (reduceRowSlot coefficients j i) source)
    (targetStored : StoresInt state (reduceRowSlot coefficients k i) target)
    (qBound : quotient.natAbs ≤ 2^29) (sourceBound : source.natAbs ≤ 2^coordinateSourceBits coefficients i)
    (targetBound : target.natAbs ≤ 2^coordinateUpdateBits coefficients i) (productBound : (quotient*source).natAbs ≤ 2^coordinateUpdateBits coefficients i)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ coordinateCycleBudget coefficients i ∧
      ReduceCoordinateResult state finish coefficients k i (target-quotient*source) := by
  cases coefficients with
  | true =>
    exact run_reduceCoordinateCalls true state k j i quotient source target pc rk rj ri hk hj hi
      qStored sourceStored targetStored qBound sourceBound targetBound productBound sp rfl
  | false =>
    obtain ⟨finish, steps, cycles, run, cost, stored, finishPc, effect⟩ :=
      run_reduceCoordinateFast state k j i quotient source target pc rk rj ri hk hj hi
        qStored sourceStored targetStored qBound sourceBound targetBound productBound
    refine ⟨finish, steps, cycles, run, by simpa [coordinateCycleBudget] using cost,
      ⟨stored, finishPc, ?_⟩⟩
    exact ⟨effect.main, fun index bound outside =>
      effect.memory index bound (fun h => outside (by simp at h; simp [h]))⟩

end HermiteSVP.RiscvCandidate.MainExecution
