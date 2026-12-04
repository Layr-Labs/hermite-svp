import RiscvCandidate.MainSwapFrames
import RiscvCandidate.SwapFast

namespace HermiteSVP.RiscvCandidate.MainSwap

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def FrontClean (n k slot : Nat) : Prop :=
  PivotClean k slot ∧ MainSwapRows.Untouched .basis k n slot ∧
    MainSwapRows.Untouched .coefficients k (k-1) slot

structure FrontResult (start finish : State) (n k : Nat) (values : Values) : Prop where
  pc : finish.pc=BitVec.ofNat 64 (4096+4*417)
  control : MainSwapRows.Control finish n k (k-1)
  main : MainSwapRows.MainExceptColumn start finish
  pivot : StoresInt finish (workSlot (192+k)) (numerator values k/values.determinant k)
  square : StoresInt finish (workSlot (210+k))
    (numerator values k/values.determinant k*(numerator values k/values.determinant k))
  basis : ∀ c,c<n →
    finish.getMem (workSlot (8*k+c)) = BitVec.ofInt 64 (values.basis (k-1) c) ∧
    finish.getMem (workSlot (8*(k-1)+c)) = BitVec.ofInt 64 (values.basis k c)
  prefixRows : ∀ c,c<k-1 →
    StoresInt finish (workSlot (64+8*k+c)) (values.coefficient (k-1) c) ∧
    StoresInt finish (workSlot (64+8*(k-1)+c)) (values.coefficient k c)
  stable : MainSwapLater.StableStored finish k (values.determinant (k-1))
    (values.determinant (k+1)) (values.coefficient k (k-1)) (values.determinant k)
  later : ∀ r,r<n → k<r →
    StoresInt finish (workSlot (64+8*r+(k-1))) (values.coefficient r (k-1)) ∧
    StoresInt finish (workSlot (64+8*r+k)) (values.coefficient r k)
  memory : ∀ slot,slot<288 → FrontClean n k slot → SlotMemoryEq start finish (workSlot slot)

theorem run_front (state : State) (n k : Nat) (values : Values) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (positiveIndex : 0<k) (hk : k<n) (hn : n≤8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*339))
    (control : MainLovasz.Control state k)
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (input : InputStored state n values)
    (numStored : StoresInt state (workSlot 278) (numerator values k))
    (oneStored : StoresInt state (workSlot 282) 1)
    (numeratorBound : (numerator values k).natAbs ≤ 2 ^ (2*denBits))
    (denWidth : (values.determinant k).natAbs ≤ 2 ^ denBits)
    (pivotPositive : 0<values.determinant k)
    (coefficientBound : (values.coefficient k (k-1)).natAbs ≤ 2 ^ (denBits-1))
    (pivotQuotientBound : (numerator values k / values.determinant k).natAbs ≤ 2 ^ denBits)
    (pivotDivisible : values.determinant k ∣ numerator values k)
    (numeratorNonzero : numerator values k ≠ 0)
    (basisSmall : ∀ c, c<n →
      (values.basis k c).natAbs ≤ 2^19 ∧ (values.basis (k-1) c).natAbs ≤ 2^19)
    (prefixSmall : ∀ c, c<k-1 →
      (values.coefficient k c).natAbs ≤ 2^(35*c+34) ∧ (values.coefficient (k-1) c).natAbs ≤ 2^(35*c+34)) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ swapPivotDivisionBudget k denBits + swapPivotSquareBudget denBits + swapPivotCopyBudget denBits + swapRowsBudget n k ∧
      FrontResult state finish n k values := by
  have bound : k<8 := by omega
  obtain ⟨s1,t1,c1,run1,budget1,pc1,control1,pivot1,square1,den1,B1,effect1,prepared1⟩ :=
    MainLovasz.run_pivotUpdate state k (numerator values k) (values.determinant k)
      (values.coefficient k (k-1)) denBits denBitsCap bound control pc numStored (input.determinant _ (by omega))
      (input.coefficient k hk (k-1) (by omega)) oneStored numeratorBound
      denWidth pivotPositive coefficientBound pivotQuotientBound pivotDivisible numeratorNonzero
  have dimension1 : s1.getReg .x18=BitVec.ofNat 64 n := by
    rw [effect1.main .x18 (by simp [MainRegister]),dimension]
  have basis1 : ∀c,c<n →
      s1.getMem (workSlot (8*k+c)) = BitVec.ofInt 64 (values.basis k c) ∧
      s1.getMem (workSlot (8*(k-1)+c)) = BitVec.ofInt 64 (values.basis (k-1) c) := by
    intro c hc
    exact ⟨(shadow_of_frame (effect1.memory _ (by omega) (pivotClean_low k _ (by omega)))).trans (input.basis k hk c hc),
      (shadow_of_frame (effect1.memory _ (by omega) (pivotClean_low k _ (by omega)))).trans
        (input.basis (k-1) (by omega) c hc)⟩
  have prefix1 : ∀c,c<k-1 →
      StoresInt s1 (workSlot (64+8*k+c)) (values.coefficient k c) ∧
      StoresInt s1 (workSlot (64+8*(k-1)+c)) (values.coefficient (k-1) c) := by
    intro c hc
    exact ⟨effect1.frame (64+8*k+c) (by omega) (pivotClean_low k _ (by omega))
      (input.coefficient k hk c (by omega)),
      effect1.frame (64+8*(k-1)+c) (by omega) (pivotClean_low k _ (by omega))
      (input.coefficient (k-1) (by omega) c (by omega))⟩
  obtain ⟨s3,t3,c3,run3,budget3,pc3,control3,main3,basis3,prefix3,memory3⟩ :=
    SwapFast.run_swap s1 n k positiveIndex hk hn pc1 control1 dimension1
      (values.basis k) (values.basis (k-1)) basis1 basisSmall
      (values.coefficient k) (values.coefficient (k-1)) prefix1 prefixSmall
  have rowsFrame (slot : Nat) (inside : slot<288) (large : 128 ≤ slot) (different : slot≠265) :
      SlotMemoryEq s1 s3 (workSlot slot) :=
    memory3 slot inside (fun c hc => ⟨by omega,by omega⟩) (fun c hc => ⟨by omega,by omega⟩)
  have stable : MainSwapLater.StableStored s3 k (values.determinant (k-1))
      (values.determinant (k+1)) (values.coefficient k (k-1)) (values.determinant k) := by
    constructor
    · exact (effect1.frame _ (by omega) (pivotClean_determinant k (k-1) (by omega) (by omega))
        (input.determinant _ (by omega))).frame (rowsFrame _ (by omega) (by omega) (by omega))
    · exact (effect1.frame _ (by omega) (pivotClean_determinant k (k+1) (by omega) (by omega))
        (input.determinant _ (by omega))).frame (rowsFrame _ (by omega) (by omega) (by omega))
    · exact B1.frame (rowsFrame _ (by decide) (by decide) (by decide))
    · exact den1.frame (rowsFrame _ (by decide) (by decide) (by decide))
    · exact (effect1.frame _ (by decide) (pivotClean_constant k _ bound (by decide)) oneStored).frame
        (rowsFrame _ (by decide) (by decide) (by decide))
    · exact prepared1.frame (rowsFrame _ (by decide) (by decide) (by decide))
        (rowsFrame _ (by decide) (by decide) (by decide))
  have later3 : ∀r,r<n → k<r →
      StoresInt s3 (workSlot (64+8*r+(k-1))) (values.coefficient r (k-1)) ∧
      StoresInt s3 (workSlot (64+8*r+k)) (values.coefficient r k) := by
    intro r hr later
    have transport (c : Nat) (hc : c<8) (cr : c≤r) :
        StoresInt s3 (workSlot (64+8*r+c)) (values.coefficient r c) := by
      have first := effect1.frame _ (by omega) (pivotClean_low k _ (by omega))
        (input.coefficient r hr c cr)
      exact first.frame (memory3 _ (by omega) (fun c' hc' => ⟨by omega,by omega⟩)
        (fun c' hc' => ⟨by omega,by omega⟩))
    exact ⟨transport (k-1) (by omega) (by omega),transport k bound (by omega)⟩
  refine ⟨s3,t1+t3,c1+c3,run1.thenDo run3,?_,
    ⟨pc3,control3,(MainSwapRows.MainPreserved.exceptColumn effect1.main).trans main3,
      pivot1.frame (rowsFrame _ (by omega) (by omega) (by omega)),
      square1.frame (rowsFrame _ (by omega) (by omega) (by omega)),
      basis3,prefix3,stable,later3,?_⟩⟩
  · unfold swapRowsBudget
    omega
  · intro slot inside clean
    obtain ⟨_,cleanB⟩ := clean.2.1
    obtain ⟨_,cleanC⟩ := clean.2.2
    simp only [MainSwapRows.rowSlot,MainSwapRows.offset,Nat.zero_add] at cleanB cleanC
    exact (effect1.memory slot inside clean.1).trans
      (memory3 slot inside (fun c hc => cleanB c hc) (fun c hc => cleanC c hc))

end HermiteSVP.RiscvCandidate.MainSwap
