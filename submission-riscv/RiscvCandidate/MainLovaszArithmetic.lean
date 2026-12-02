import RiscvCandidate.MainLovaszCalls

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Five concrete multiplication calls and one addition compute both integer
sides of the δ=77/96 Lovász condition. The unscaled numerator is retained for
the following pivot update if the comparison selects a swap. -/
theorem run_arithmetic (state : State) (k : Nat) (next previous coefficient pivot : Int)
    (positive : 0 < k) (bound : k < 8) (control : Control state k)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 293))
    (nextStored : StoresInt state (workSlot (192+(k+1))) next)
    (previousStored : StoresInt state (workSlot (192+(k-1))) previous)
    (coefficientStored : StoresInt state (workSlot (64+8*k+(k-1))) coefficient)
    (pivotStored : StoresInt state (workSlot (192+k)) pivot)
    (deltaNumeratorStored : StoresInt state (workSlot 284) 77)
    (deltaDenominatorStored : StoresInt state (workSlot 285) 96)
    (nextBound : next.natAbs ≤ 2^(35*(k+1))) (previousBound : previous.natAbs ≤ 2^(35*(k-1)))
    (coefficientBound : coefficient.natAbs ≤ 2^(35*k-1)) (pivotBound : pivot.natAbs ≤ 2^(35*k)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ lovaszArithmeticBudget k ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 333) ∧ Control finish k ∧
      StoresInt finish (workSlot 278) (next*previous + coefficient*coefficient) ∧
      StoresInt finish (workSlot 258) ((next*previous + coefficient*coefficient)*96) ∧
      StoresInt finish (workSlot 259) ((pivot*pivot)*77) ∧
      WorkEffect state finish [256,257,278,258,256,259] ∧
      ((next*previous + coefficient*coefficient)*96).natAbs ≤ 2 ^ lovaszCompareBits k ∧
      ((pivot*pivot)*77).natAbs ≤ 2 ^ lovaszCompareBits k := by
  have coefficientIndex : 64+8*k+(k-1) < 288 := by omega
  have pivotIndex : 192+k < 288 := by omega
  obtain ⟨s1,t1,c1,run1,budget1,result1⟩ :=
    run_mulCall .adjacent state k next previous (35*(k+1)) (35*(k-1)) (by simp [IsMul]) bound
      pc control nextStored previousStored nextBound previousBound (by omega)
  have coefficient1 : StoresInt s1 (workSlot (64+8*k+(k-1))) coefficient :=
    result1.effect.frame _ coefficientIndex (by simp [destination]; omega) coefficientStored
  obtain ⟨s2,t2,c2,run2,budget2,result2⟩ :=
    run_mulCall .coefficientSquare s1 k coefficient coefficient (35*k-1) (35*k-1) (by simp [IsMul]) bound
      result1.pc (control.after result1.effect.main) coefficient1 coefficient1
      coefficientBound coefficientBound (by omega)
  have effect12 := result1.effect.trans result2.effect
  have product2 : StoresInt s2 (workSlot 256) (next*previous) :=
    result2.effect.frame 256 (by decide) (by simp [destination]) result1.stored
  have adjacentWidth : 35*(k+1) + 35*(k-1) = lovaszProductBits k := by
    unfold lovaszProductBits
    omega
  have productBound := mul_abs_pow_bound next previous (35*(k+1)) (35*(k-1)) nextBound previousBound
  rw [adjacentWidth] at productBound
  have squareBound := mul_abs_pow_bound coefficient coefficient (35*k-1) (35*k-1) coefficientBound coefficientBound
  have squareWide : (coefficient*coefficient).natAbs ≤ 2^lovaszProductBits k :=
    squareBound.trans (Nat.pow_le_pow_right (by decide) (by unfold lovaszProductBits; omega))
  have sumBound := add_abs_pow_bound (next*previous) (coefficient*coefficient) (lovaszProductBits k)
    productBound squareWide
  obtain ⟨s3,t3,run3,budget3,result3⟩ :=
    run_sumCall s2 k (next*previous) (coefficient*coefficient) bound
      result2.pc (control.after effect12.main) product2 result2.stored
      productBound squareWide
  have effect123 := effect12.trans result3.effect
  have deltaDenominator3 : StoresInt s3 (workSlot 285) 96 :=
    effect123.frame 285 (by decide) (by simp [destination]) deltaDenominatorStored
  obtain ⟨s4,t4,c4,run4,budget4,result4⟩ :=
    run_mulCall .timesDeltaDenominator s3 k (next*previous+coefficient*coefficient) 96 (lovaszProductBits k + 1) 7
      (by simp [IsMul]) bound result3.pc (control.after effect123.main)
      result3.stored deltaDenominator3 sumBound (by decide) (by unfold lovaszProductBits; omega)
  have effect1234 := effect123.trans result4.effect
  have pivot4 : StoresInt s4 (workSlot (192+k)) pivot :=
    effect1234.frame _ pivotIndex (by simp [destination]; omega) pivotStored
  obtain ⟨s5,t5,c5,run5,budget5,result5⟩ :=
    run_mulCall .pivotSquare s4 k pivot pivot (35*k) (35*k) (by simp [IsMul]) bound
      result4.pc (control.after effect1234.main) pivot4 pivot4 pivotBound pivotBound (by omega)
  have effect12345 := effect1234.trans result5.effect
  have deltaNumerator5 : StoresInt s5 (workSlot 284) 77 :=
    effect12345.frame 284 (by decide) (by simp [destination]) deltaNumeratorStored
  have pivotWidth : 35*k+35*k = lovaszProductBits k := by unfold lovaszProductBits; omega
  have pivotSquareBound := mul_abs_pow_bound pivot pivot (35*k) (35*k) pivotBound pivotBound
  rw [pivotWidth] at pivotSquareBound
  obtain ⟨s6,t6,c6,run6,budget6,result6⟩ :=
    run_mulCall .timesDeltaNumerator s5 k (pivot*pivot) 77 (lovaszProductBits k) 7 (by simp [IsMul]) bound
      result5.pc (control.after effect12345.main) result5.stored deltaNumerator5
      pivotSquareBound (by decide) (by unfold lovaszProductBits; omega)
  change c1 ≤ lovaszMulBudget (35*(k+1)) (35*(k-1)) at budget1
  change c2 ≤ lovaszMulBudget (35*k-1) (35*k-1) at budget2
  change c4 ≤ lovaszMulBudget (lovaszProductBits k+1) 7 at budget4
  change c5 ≤ lovaszMulBudget (35*k) (35*k) at budget5
  change c6 ≤ lovaszMulBudget (lovaszProductBits k) 7 at budget6
  have effect := effect12345.trans result6.effect
  have sumFinal : StoresInt s6 (workSlot 278) (next*previous+coefficient*coefficient) :=
    ((result4.effect.trans result5.effect).trans result6.effect).frame 278 (by decide)
      (by simp [destination]) result3.stored
  have leftFinal : StoresInt s6 (workSlot 258) ((next*previous+coefficient*coefficient)*96) :=
    (result5.effect.trans result6.effect).frame 258 (by decide)
      (by simp [destination]) result4.stored
  refine ⟨s6,t1+t2+t3+t4+t5+t6,c1+c2+t3+c4+c5+c6,
    ((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6,
    by unfold lovaszArithmeticBudget; omega,result6.pc,control.after effect.main,
    sumFinal,leftFinal,result6.stored,?_,?_,?_⟩
  · simpa [destination] using effect
  · exact mul_abs_pow_bound _ 96 _ 7 sumBound (by decide)
  · exact (mul_abs_pow_bound _ 77 _ 7 pivotSquareBound (by decide)).trans
      (Nat.pow_le_pow_right (by decide) (by unfold lovaszCompareBits; omega))

end HermiteSVP.RiscvCandidate.MainLovasz
