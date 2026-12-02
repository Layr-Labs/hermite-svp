import RiscvCandidate.MainSwapFrames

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
  basis : ∀ c,c<n →
    StoresInt finish (workSlot (8*k+c)) (values.basis (k-1) c) ∧
    StoresInt finish (workSlot (8*(k-1)+c)) (values.basis k c)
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
    (basisSmall : ∀ c, c<n →
      (values.basis k c).natAbs ≤ 2^19 ∧ (values.basis (k-1) c).natAbs ≤ 2^19)
    (prefixSmall : ∀ c, c<k-1 →
      (values.coefficient k c).natAbs ≤ 2^210 ∧ (values.coefficient (k-1) c).natAbs ≤ 2^210) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ swapPivotDivisionBudget k denBits + swapPivotCopyBudget denBits + swapRowsBudget n k ∧
      FrontResult state finish n k values := by
  have bound : k<8 := by omega
  obtain ⟨s1,t1,c1,run1,budget1,pc1,control1,pivot1,den1,B1,effect1⟩ :=
    MainLovasz.run_pivotUpdate state k (numerator values k) (values.determinant k)
      (values.coefficient k (k-1)) denBits denBitsCap bound control pc numStored (input.determinant _ (by omega))
      (input.coefficient k hk (k-1) (by omega)) oneStored numeratorBound
      denWidth pivotPositive coefficientBound pivotQuotientBound pivotDivisible
  have dimension1 : s1.getReg .x18=BitVec.ofNat 64 n := by
    rw [effect1.main .x18 (by simp [MainRegister]),dimension]
  have basis1 : ∀c,c<n →
      StoresInt s1 (workSlot (8*k+c)) (values.basis k c) ∧
      StoresInt s1 (workSlot (8*(k-1)+c)) (values.basis (k-1) c) := by
    intro c hc
    exact ⟨effect1.frame _ (by omega) (pivotClean_low k _ (by omega)) (input.basis k hk c hc),
      effect1.frame _ (by omega) (pivotClean_low k _ (by omega)) (input.basis (k-1) (by omega) c hc)⟩
  obtain ⟨s2,t2,run2,budget2,pc2,control2,main2,basis2,memory2⟩ :=
    MainSwapRows.run_rows .basis s1 n k (s1.getReg .x21).toNat (values.basis k) (values.basis (k-1))
      (by omega) positiveIndex bound hn pc1 (rows_control s1 n k control1 dimension1)
      (by simpa only [MainSwapRows.limit,MainSwapRows.rowSlot,MainSwapRows.offset,Nat.zero_add] using basis1)
      (by simpa only [MainSwapRows.limit,MainSwapRows.cellBits] using basisSmall)
  have prefix2 : ∀c,c<k-1 →
      StoresInt s2 (workSlot (64+8*k+c)) (values.coefficient k c) ∧
      StoresInt s2 (workSlot (64+8*(k-1)+c)) (values.coefficient (k-1) c) := by
    intro c hc
    have first := effect1.frame (64+8*k+c) (by omega) (pivotClean_low k _ (by omega))
      (input.coefficient k hk c (by omega))
    have second := effect1.frame (64+8*(k-1)+c) (by omega) (pivotClean_low k _ (by omega))
      (input.coefficient (k-1) (by omega) c (by omega))
    exact ⟨first.frame (memory2 _ (by omega) (basisClean_large n k _ hn bound (by omega) (by omega))),
      second.frame (memory2 _ (by omega) (basisClean_large n k _ hn bound (by omega) (by omega)))⟩
  obtain ⟨s3,t3,run3,budget3,pc3,control3,main3,prefix3,memory3⟩ :=
    MainSwapRows.run_rows .coefficients s2 n k n (values.coefficient k) (values.coefficient (k-1))
      (by omega) positiveIndex bound (by change k-1≤8; omega) pc2 control2
      (by simpa only [MainSwapRows.limit,MainSwapRows.rowSlot,MainSwapRows.offset] using prefix2)
      (by simpa only [MainSwapRows.limit,MainSwapRows.cellBits] using prefixSmall)
  have rowsFrame (slot : Nat) (inside : slot<288) (large : 128 ≤ slot) (different : slot≠265) :
      SlotMemoryEq s1 s3 (workSlot slot) :=
    (memory2 slot inside (basisClean_large n k slot hn bound (by omega) different)).trans
      (memory3 slot inside (prefixClean_large k slot bound large different))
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
  have basis3 : ∀c,c<n →
      StoresInt s3 (workSlot (8*k+c)) (values.basis (k-1) c) ∧
      StoresInt s3 (workSlot (8*(k-1)+c)) (values.basis k c) := by
    intro c hc
    have pair := basis2 c hc
    simp only [MainSwapRows.rowSlot,MainSwapRows.offset,Nat.zero_add] at pair
    exact ⟨pair.1.frame (memory3 _ (by omega) (prefixClean_basis k _ (by omega))),
      pair.2.frame (memory3 _ (by omega) (prefixClean_basis k _ (by omega)))⟩
  have later3 : ∀r,r<n → k<r →
      StoresInt s3 (workSlot (64+8*r+(k-1))) (values.coefficient r (k-1)) ∧
      StoresInt s3 (workSlot (64+8*r+k)) (values.coefficient r k) := by
    intro r hr later
    have transport (c : Nat) (hc : c<8) (cr : c≤r) :
        StoresInt s3 (workSlot (64+8*r+c)) (values.coefficient r c) := by
      have first := effect1.frame _ (by omega) (pivotClean_low k _ (by omega))
        (input.coefficient r hr c cr)
      have second := first.frame (memory2 _ (by omega)
        (basisClean_large n k _ hn bound (by omega) (by omega)))
      exact second.frame (memory3 _ (by omega) (prefixClean_later k r c bound (by omega) later hc))
    exact ⟨transport (k-1) (by omega) (by omega),transport k bound (by omega)⟩
  refine ⟨s3,t1+t2+t3,c1+t2+t3,(run1.thenDo run2).thenDo run3,?_,
    ⟨pc3,control3,(MainSwapRows.MainPreserved.exceptColumn effect1.main).trans (main2.trans main3),
      pivot1.frame (rowsFrame _ (by omega) (by omega) (by omega)),
      basis3,?_,stable,later3,?_⟩⟩
  · change t2≤2+MainSwapRows.iterationBudget .basis*n at budget2
    change t3≤2+MainSwapRows.iterationBudget .coefficients*(k-1) at budget3
    have basisCost : MainSwapRows.iterationBudget .basis = 69 := by decide
    have prefixCost : MainSwapRows.iterationBudget .coefficients = 177 := by decide
    rw [basisCost] at budget2
    rw [prefixCost] at budget3
    unfold swapRowsBudget
    omega
  · simpa only [MainSwapRows.limit,MainSwapRows.rowSlot,MainSwapRows.offset] using prefix3
  · intro slot inside clean
    exact ((effect1.memory slot inside clean.1).trans (memory2 slot inside clean.2.1)).trans
      (memory3 slot inside clean.2.2)

end HermiteSVP.RiscvCandidate.MainSwap
