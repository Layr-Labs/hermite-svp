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
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ swapPivotDivisionBudget k denBits + swapPivotSquareBudget denBits + swapPivotCopyBudget denBits ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 360) ∧ Control finish k ∧
      StoresInt finish (workSlot (192+k)) (num/den) ∧
      StoresInt finish (workSlot (210+k)) (num/den*(num/den)) ∧
      StoresInt finish (workSlot 273) den ∧ StoresInt finish (workSlot 274) coefficient ∧
      WorkEffect state finish [273,274,256,280,281,192+k,210+k] ∧ ExactDiv.Prepared finish 273 den := by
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
  obtain ⟨s3,t3,c3,run3,budget3,pc3,result3,square3,effect3,prepared3⟩ :=
    run_pivotDivideCall s2 k num den denBits denBitsCap bound result2.pc (control.after effect12.main)
      num2 den2 one2 numBound denBound positive quotientBound divisible nonzero
  have effect := effect12.trans effect3
  have den3 : StoresInt s3 (workSlot 273) den :=
    effect3.frame _ (by decide) (by simp; omega) den2
  have coefficient3 : StoresInt s3 (workSlot 274) coefficient :=
    effect3.frame _ (by decide) (by simp; omega) result2.stored
  refine ⟨s3,t1+t2+t3,t1+t2+c3,(run1.thenDo run2).thenDo run3,by unfold swapPivotCopyBudget; omega,
    pc3,control.after effect.main,result3,square3,den3,coefficient3,?_,prepared3⟩
  refine ⟨effect.main, fun index inside outside => effect.memory index inside ?_⟩
  simp [destination] at outside ⊢; omega

end HermiteSVP.RiscvCandidate.MainLovasz
