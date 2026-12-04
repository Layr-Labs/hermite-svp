import RiscvCandidate.MainSwapBody
import RiscvCandidate.MainSwapRetreat

namespace HermiteSVP.RiscvCandidate.MainSwap

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The complete executed LLL swap, including the index retreat and jump to
the outer guard. The theorem gives a universal cycle bound for all n≤8 inputs
satisfying the proved arithmetic bounds; it does not run or sample the inputs. -/
theorem run_swap (state : State) (n k : Nat) (values : Values) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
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
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ swapContinuationBudget n k denBits ∧
      finish.pc=BitVec.ofNat 64 (4096+4*(if k=1 then 172 else 179)) ∧
      finish.getReg .x19=BitVec.ofNat 64 (max 1 (k-1)) ∧
      (∀ reg,MainRegister reg → reg≠.x19 → reg≠.x21 → reg≠.x25 → reg≠.x26 → reg≠.x27 → reg≠.x28 →
        reg≠.x29 → finish.getReg reg=state.getReg reg) ∧
      OutputStored state finish n k values := by
  obtain ⟨middle,steps,cycles,run,budget,middlePc,middleControl,main,output⟩ :=
    run_body state n k values denBits denBitsCap positiveIndex hk hn pc control dimension input numStored oneStored
      detBound pB nB pBcap nBcap pairCap previousWidth nextWidth numeratorBound denWidth pivotPositive coefficientBound pivotCoefficientBound pivotQuotientBound laterQuotientBounds
      pivotDivisible numeratorNonzero laterDivisible laterWideBounds
      basisSmall prefixSmall
  have test : (middle.getReg .x19=1#64) ↔ decide (k=1)=true := by
    rw [middleControl.index,MainLovasz.one_word k (by omega)]
    simp
  have lastRun:=MainLovasz.run_retreat middle (decide (k=1)) middlePc test
  have fields:=MainLovasz.retreatEnd_fields middle k positiveIndex (by omega) middlePc middleControl.index
  refine ⟨MainLovasz.retreatEnd middle (decide (k=1)),steps+(if decide (k=1) then 2 else 4),
    cycles+(if decide (k=1) then 2 else 4),run.thenDo lastRun,?_,fields.1,fields.2.1,?_,
    output.frame fields.2.2.1⟩
  · unfold swapContinuationBudget
    split <;> omega
  · intro reg saved h19 h21 h25 h26 h27 h28 h29
    exact (fields.2.2.2 reg saved h19).trans (main reg ⟨saved,h21,h25,h26,h27,h28,h29⟩)

end HermiteSVP.RiscvCandidate.MainSwap
