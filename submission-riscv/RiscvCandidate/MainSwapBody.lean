import RiscvCandidate.MainSwapFront

namespace HermiteSVP.RiscvCandidate.MainSwap

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem run_body (state : State) (n k : Nat) (values : Values) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (positiveIndex : 0<k) (hk : k<n) (hn : n≤8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*339))
    (control : MainLovasz.Control state k)
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (input : InputStored state n values)
    (numStored : StoresInt state (workSlot 278) (numerator values k))
    (oneStored : StoresInt state (workSlot 282) 1)
    (detBound : ∀ j,j≤n → (values.determinant j).natAbs ≤ 2 ^ gramDetBits j)
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (pairCap : pB + nB ≤ 2*denBits+1)
    (previousWidth : (values.determinant (k-1)).natAbs ≤ 2 ^ pB) (nextWidth : (values.determinant (k+1)).natAbs ≤ 2 ^ nB)
    (numeratorBound : (numerator values k).natAbs ≤ 2 ^ (2*denBits))
    (denWidth : (values.determinant k).natAbs ≤ 2 ^ denBits)
    (pivotPositive : 0<values.determinant k)
    (coefficientBound : ∀ r,r<n → k<r → ∀ c,c<r → (values.coefficient r c).natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB c)
    (pivotCoefficientBound : (values.coefficient k (k - 1)).natAbs ≤ 2 ^ (denBits-1))
    (pivotQuotientBound : (numerator values k / values.determinant k).natAbs ≤ 2 ^ denBits)
    (laterQuotientBounds : ∀ r, k < r → r < n →
      (previousValue values k r).natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB (k-1) ∧
      (currentValue values k r).natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB k)
    (pivotDivisible : values.determinant k ∣ numerator values k)
    (numeratorNonzero : numerator values k ≠ 0)
    (laterDivisible : ∀ r, k < r → r < n →
      values.determinant k ∣ values.determinant (k-1)*values.coefficient r k+
        values.coefficient k (k-1)*values.coefficient r (k-1) ∧
      values.determinant k ∣ values.determinant (k+1)*values.coefficient r (k-1)-
        values.coefficient k (k-1)*values.coefficient r k)
    (laterWideBounds : (values.determinant (k-1)).natAbs < 2^192 → (values.determinant (k+1)).natAbs < 2^192 →
      (values.determinant k).natAbs < 2^128 → ∀ r, k < r → r < n →
      (previousValue values k r).natAbs ≤ 2^179 ∧ (currentValue values k r).natAbs ≤ 2^179)
    (basisSmall : ∀ c, c<n →
      (values.basis k c).natAbs ≤ 2^19 ∧ (values.basis (k-1) c).natAbs ≤ 2^19)
    (prefixSmall : ∀ c, c<k-1 →
      (values.coefficient k c).natAbs ≤ 2^(35*c+34) ∧ (values.coefficient (k-1) c).natAbs ≤ 2^(35*c+34)) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ swapPivotDivisionBudget k denBits + swapPivotSquareBudget denBits + swapPivotCopyBudget denBits + swapRowsBudget n k + 2 + (if k + 1 < n then 13 else 0) + swapLaterSplitBudget k denBits * (n - (k + 1)) ∧
      finish.pc=BitVec.ofNat 64 (4096+4*485) ∧ MainSwapRows.Control finish n k n ∧
      MainSwapLater.LaterExcept state finish ∧ OutputStored state finish n k values := by
  have bound : k<8 := by omega
  obtain ⟨middle,frontSteps,frontCycles,frontRun,frontBudget,front⟩ :=
    run_front state n k values denBits denBitsCap positiveIndex hk hn pc control dimension input numStored oneStored
      numeratorBound denWidth pivotPositive pivotCoefficientBound pivotQuotientBound pivotDivisible numeratorNonzero
      basisSmall prefixSmall
  obtain ⟨finish,steps,cycles,run,budget,finishPc,finishControl,main,stable,later,memory⟩ :=
    MainSwapLater.run_loop middle n k (k-1) (values.determinant (k-1))
      (values.determinant (k+1)) (values.coefficient k (k-1)) (values.determinant k)
      (fun r => values.coefficient r k) (fun r => values.coefficient r (k-1))
      denBits denBitsCap positiveIndex hk hn front.pc front.control front.stable front.later
      pB nB pBcap nBcap pairCap previousWidth nextWidth pivotCoefficientBound
      denWidth pivotPositive
      (fun r hr lower => coefficientBound r hr lower k lower)
      (fun r hr lower => coefficientBound r hr lower (k-1) (by omega))
      (fun r hr lower => laterQuotientBounds r lower hr)
      (fun r hr lower => laterDivisible r lower hr)
      (fun h1 h2 h3 r hr lower => laterWideBounds h1 h2 h3 r lower hr)
  refine ⟨finish,frontSteps+steps,frontCycles+cycles,frontRun.thenDo run,?_,finishPc,
    finishControl,(MainSwapLater.LaterExcept.of_column front.main).trans main,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have split := Nat.mul_le_mul_right (n - (k + 1)) (swapLaterSplit_le pBcap nBcap pairCap)
    omega
  · exact front.pivot.frame (memory _ (by omega)
      (laterClean_large n k _ hn bound (by omega) (by simp [MainSwapLater.temporaryIndices]; omega)))
  · exact front.square.frame (memory _ (by omega)
      (laterClean_large n k _ hn bound (by omega) (by simp [MainSwapLater.temporaryIndices]; omega)))
  · intro c hc
    exact ⟨(shadow_of_frame (memory _ (by omega) (laterClean_basis n k _ (by omega)))).trans (front.basis c hc).1,
      (shadow_of_frame (memory _ (by omega) (laterClean_basis n k _ (by omega)))).trans (front.basis c hc).2⟩
  · intro c hc
    exact ⟨(front.prefixRows c hc).1.frame (memory _ (by omega)
        (laterClean_lowRow n k k c bound (by omega) (by omega))),
      (front.prefixRows c hc).2.frame (memory _ (by omega)
        (laterClean_lowRow n k (k-1) c bound (by omega) (by omega)))⟩
  · intro r lower upper
    exact later r upper lower
  · intro slot inside outside
    have clean:=clean_of_unaffected n k slot inside outside
    exact (front.memory slot (by omega) ⟨clean.1,clean.2.1,clean.2.2.1⟩).trans
      (memory slot (by omega) clean.2.2.2)
  · intro slot lower upper
    have clean:=clean_constants n k slot hn bound lower
    exact (front.memory slot upper ⟨clean.1,clean.2.1,clean.2.2.1⟩).trans
      (memory slot upper clean.2.2.2)

end HermiteSVP.RiscvCandidate.MainSwap
