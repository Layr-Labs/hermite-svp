import RiscvCandidate.MainSwapPivotCalls

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Save the old pivot and coefficient, divide the retained Lovász numerator
by the old pivot, and copy the new pivot into its determinant slot. -/
theorem run_pivotUpdate (state : State) (k : Nat) (num den coefficient : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (bound : k < 8) (control : Control state k)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 339))
    (numeratorStored : StoresInt state (workSlot 278) num)
    (denominatorStored : StoresInt state (workSlot (192+k)) den)
    (coefficientStored : StoresInt state (workSlot (64+8*k+(k-1))) coefficient)
    (oneStored : StoresInt state (workSlot 282) 1)
    (numBound : num.natAbs ≤ 2 ^ (2*denBits)) (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0 < den)
    (coefficientBound : coefficient.natAbs ≤ 2^(denBits-1))
    (quotientBound : (num/den).natAbs ≤ 2 ^ denBits) (divisible : den ∣ num) (nonzero : num ≠ 0) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ swapPivotDivisionBudget k denBits + swapPivotCopyBudget denBits ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 360) ∧ Control finish k ∧
      StoresInt finish (workSlot (192+k)) (num/den) ∧
      StoresInt finish (workSlot 273) den ∧ StoresInt finish (workSlot 274) coefficient ∧
      WorkEffect state finish [273,274,256,280,281,192+k] ∧ ExactDiv.Prepared finish 273 den := by
  obtain ⟨s1,t1,run1,budget1,result1⟩ :=
    run_pivotCopyCall .savePivot state k den denBits (by simp [IsPivotCopy]) bound pc control denominatorStored denBound
  have coefficient1 : StoresInt s1 (workSlot (64+8*k+(k-1))) coefficient :=
    result1.effect.frame _ (by omega) (by simp [destination]; omega) coefficientStored
  obtain ⟨s2,t2,run2,budget2,result2⟩ :=
    run_pivotCopyCall .saveCoefficient s1 k coefficient (denBits-1) (by simp [IsPivotCopy]) bound
      result1.pc (control.after result1.effect.main) coefficient1 coefficientBound
  have effect12 := result1.effect.trans result2.effect
  have num2 : StoresInt s2 (workSlot 278) num :=
    effect12.frame _ (by decide) (by simp [destination]) numeratorStored
  have den2 : StoresInt s2 (workSlot 273) den :=
    result2.effect.frame _ (by decide) (by simp [destination]) result1.stored
  have one2 : StoresInt s2 (workSlot 282) 1 :=
    effect12.frame _ (by decide) (by simp [destination]) oneStored
  obtain ⟨s3,t3,c3,run3,budget3,pc3,result3,effect3,prepared3⟩ :=
    run_pivotDivideCall s2 k num den denBits denBitsCap bound result2.pc (control.after effect12.main)
      num2 den2 one2 numBound denBound positive quotientBound divisible nonzero
  have effect123 := effect12.trans effect3
  obtain ⟨s4,t4,run4,budget4,result4⟩ :=
    run_pivotCopyCall .pivotCopy s3 k (num/den) denBits (by simp [IsPivotCopy]) bound
      pc3 (control.after effect123.main) result3 quotientBound
  have effect := effect123.trans result4.effect
  have den4 : StoresInt s4 (workSlot 273) den :=
    (effect3.trans result4.effect).frame _ (by decide) (by simp [destination]; omega) den2
  have coefficient4 : StoresInt s4 (workSlot 274) coefficient :=
    (effect3.trans result4.effect).frame _ (by decide) (by simp [destination]; omega) result2.stored
  refine ⟨s4,t1+t2+t3+t4,t1+t2+c3+t4,((run1.thenDo run2).thenDo run3).thenDo run4,by unfold swapPivotCopyBudget; omega,
    result4.pc,control.after effect.main,result4.stored,den4,coefficient4,?_,?_⟩
  · simpa [destination] using effect
  · exact prepared3.frame (result4.effect.memory 273 (by decide) (by simp [destination]; omega))
      (result4.effect.memory 281 (by decide) (by simp [destination]; omega))

end HermiteSVP.RiscvCandidate.MainLovasz
