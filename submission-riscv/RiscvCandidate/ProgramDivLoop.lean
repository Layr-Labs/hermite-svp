import RiscvCandidate.ProgramDivIteration
import RiscvCandidate.ProgramDivSeedMath

/-! Iteration of the submitted program's binary division loop, with exact
quotient/remainder values and a proved linear bound in the number of input bits. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDivBody

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

structure LoopResult (start finish : State) (negative : Bool)
    (numerator divisor outputQ outputR : List Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * 868)
  quotientStored : Stores finish (start.getReg .x16) false outputQ
  remainderStored : Stores finish remainderAddress false outputR
  numeratorStored : Stores finish (start.getReg .x17) negative numerator
  divisorStored : Stores finish (start.getReg .x18) false divisor
  quotientValue : limbValue outputQ = limbValue numerator / limbValue divisor
  remainderValue : limbValue outputR = limbValue numerator % limbValue divisor
  registers : LoopPreserved start finish
  counter : finish.getReg .x20 = 0
  memory : ∀ address, OutsideSlot address (start.getReg .x16) →
    OutsideSlot address remainderAddress → OutsideSlot address scratchAddress →
    OutsideStack start address → finish.getMem address = start.getMem address

def divisionLoopBudget (numeratorBits divisorBits quotientBits : Nat) : Nat :=
  phaseSup numeratorBits divisorBits quotientBits

theorem run_remaining (state : State) (negative : Bool)
    (numerator quotient remainder divisor : List Nat) (remaining numeratorBits divisorBits quotientBits : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868))
    (numeratorStored : Stores state (state.getReg .x17) negative numerator)
    (quotientStored : Stores state (state.getReg .x16) false quotient)
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (counter : state.getReg .x20 = BitVec.ofNat 64 remaining)
    (inside : remaining ≤ 32 * numerator.length)
    (numeratorBound : limbValue numerator ≤ 2 ^ numeratorBits)
    (divisorBound : limbValue divisor ≤ 2 ^ divisorBits)
    (quotientBound : limbValue numerator / limbValue divisor ≤ 2 ^ quotientBits)
    (numRoom : numeratorBits ≤ 5506) (denRoom : divisorBits ≤ 5506)
    (invariant : PrefixInvariant (limbValue numerator) (limbValue divisor) remaining
      (limbValue quotient) (limbValue remainder))
    (layout : LoopLayout state) :
    ∃ finish steps outputQ outputR, Runs Program.image state finish steps steps ∧
      steps ≤ phaseBudget numerator.length divisor.length numeratorBits divisorBits quotientBits remaining ∧ LoopResult state finish negative numerator divisor outputQ outputR := by
  induction remaining generalizing state quotient remainder with
  | zero =>
    have values := invariant.finish
    refine ⟨state, 0, quotient, remainder, Runs.zero _ _, Nat.zero_le _, ?_⟩
    exact ⟨pc, quotientStored, remainderStored, numeratorStored, divisorStored,
      values.1, values.2, fun _ _ => rfl, counter, fun _ _ _ _ _ => rfl⟩
  | succ bit ih =>
    have lengths := boundary_lengths (limbValue numerator) (limbValue divisor) (bit + 1) numeratorBits divisorBits
      quotient remainder divisor quotientStored.2.2.2.2.2.1 remainderStored.2.2.2.2.2.1
      divisorStored.2.2.2.2.2.1 rfl numeratorBound divisorBound invariant
    have shifted := headDigits_length state remainder (limbValue divisor) divisorBits
      remainderStored invariant.2 divisorBound
    obtain ⟨next, firstSteps, nextQ, nextR, firstRun, firstBudget, firstResult⟩ :=
      run_iteration state negative numerator quotient remainder divisor bit pc
        numeratorStored quotientStored remainderStored divisorStored counter (by omega)
        (by omega) (by omega) (by omega) (by omega) layout
    have numeratorFits := limbValue_lt_width numerator numeratorStored.2.2.2.1
    have divisorFits := limbValue_lt_width divisor divisorStored.2.2.2.1
    have denominatorPositive : 0 < limbValue divisor := Nat.zero_lt_of_lt invariant.2
    have divisorNonempty : divisor ≠ [] := by
      intro empty
      simp [empty, limbValue] at denominatorPositive
    have divisorLow : 2 ^ (32 * (divisor.length - 1)) ≤ limbValue divisor := by
      simpa only [limbBase, ← pow_mul] using LimbCapacity.high_power_le_value divisor
        divisorNonempty divisorStored.2.2.2.2.2.1
    have qBound := quotient_lt_of_divisor_length numeratorFits divisorLow invariant
    have qLength : quotient.length ≤ numerator.length + 1 - divisor.length :=
      LimbCapacity.length_le_of_lt_capacity quotient _
        quotientStored.2.2.2.2.2.1 qBound
    have quotientCap : quotient.length ≤ quotientBits / 32 + 1 :=
      LimbCapacity.length_le_of_le_pow quotient _ quotientStored.2.2.2.2.2.1
        (invariant.quotient_le_div.trans quotientBound)
    have rLength : remainder.length ≤ divisor.length :=
      LimbCapacity.length_le_of_lt_capacity remainder _
        remainderStored.2.2.2.2.2.1 (invariant.2.trans divisorFits)
    have shiftedValue := headDigits_value state numerator remainder negative bit
      numeratorStored remainderStored counter (by omega)
    have shiftedCanonical := shiftedDigits_canonical remainder (selectedBit state).toNat
      remainderStored.2.2.2.1 (selectedBit_lt_two state) remainderStored.2.2.2.2.2.1
    have shiftedLength : (headDigits state remainder).length ≤ divisor.length + 1 := by
      apply LimbCapacity.length_le_of_lt_capacity _ _ shiftedCanonical
      change limbValue (headDigits state remainder) < 2 ^ (32 * (divisor.length + 1))
      rw [shiftedValue, Nat.mul_add, pow_add]
      have carry : (Nat.testBit (limbValue numerator) bit).toNat < 2 := by
        cases Nat.testBit (limbValue numerator) bit <;> decide
      have remainderFits := invariant.2.trans divisorFits
      omega
    have maxLength : max (headDigits state remainder).length divisor.length ≤
        max divisor.length (min (divisor.length+1) (divisorBits/32+1)) := by
      apply max_le _ (Nat.le_max_left _ _)
      exact (le_min shiftedLength shifted).trans (Nat.le_max_right _ _)
    let cutoff := phaseCutoff numerator.length divisor.length numeratorBits quotientBits
    have newPrefix := prefix_next_bit (limbValue numerator) bit
    have shiftedBelow : limbValue (headDigits state remainder) ≤ limbValue numerator / 2^bit := by
      rw [shiftedValue]
      have equation := invariant.1
      omega
    have quotientEmpty (below : limbValue numerator / 2^bit < limbValue divisor) :
        quotient.length ≤ 0 := by
      have noQuotient : limbValue quotient = 0 := by
        by_contra! nonzero
        have prod : limbValue divisor ≤ limbValue divisor * limbValue quotient :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nonzero)
        have equation := invariant.1
        omega
      apply LimbCapacity.length_le_of_lt_capacity quotient 0 quotientStored.2.2.2.2.2.1
      simp [noQuotient]
    have bitCost : firstSteps ≤ (if bit < cutoff then
        if bit < quotientBits+1 then expensiveBitBudget numerator.length divisor.length divisorBits quotientBits
        else 81+22*divisor.length
        else 81 + 12 * divisor.length) := by
      by_cases reachesWidth : bit < cutoff
      · rw [if_pos reachesWidth]
        by_cases needsSubtract : bit < quotientBits+1
        · rw [if_pos needsSubtract]
          have cap := le_min qLength quotientCap
          unfold expensiveBitBudget
          split at firstBudget
          · omega
          · split at firstBudget <;> omega
        · rw [if_neg needsSubtract]
          have below := prefix_lt_divisor_of_quotient_bits denominatorPositive quotientBound
            (by omega : quotientBits+1 ≤ bit)
          have shiftedLess := shiftedBelow.trans_lt below
          have noQuotient := quotientEmpty below
          have shiftedWidth := LimbCapacity.length_le_of_lt_capacity (headDigits state remainder)
            divisor.length shiftedCanonical (shiftedLess.trans divisorFits)
          have compareWidth := max_le shiftedWidth (le_rfl : divisor.length ≤ divisor.length)
          by_cases shorter : (headDigits state remainder).length < divisor.length <;>
            simp [shorter, shiftedLess] at firstBudget <;> omega
      · have early : cutoff ≤ bit := by omega
        have after : limbValue numerator / 2^bit < 2^(32*(divisor.length-1)) := by
          change min (widthCutoff numerator.length divisor.length)
            (min (numeratorBits + 1 - 32*(divisor.length-1)) (quotientBits+33)) ≤ bit at early
          rcases min_le_iff.mp early with width | other
          · exact prefix_lt_of_bit_ge_cutoff numeratorFits width
          rcases min_le_iff.mp other with bits | q
          · exact prefix_lt_of_num_bits numeratorBound bits
          · exact prefix_lt_of_quotient_bits divisorFits denominatorPositive quotientBound q
        have short := LimbCapacity.length_le_of_lt_capacity (headDigits state remainder)
          _ shiftedCanonical (shiftedBelow.trans_lt after)
        have divisorHasLimb : 0 < divisor.length := List.length_pos_of_ne_nil divisorNonempty
        have shiftShorter : (headDigits state remainder).length < divisor.length := by omega
        have noQuotient := quotientEmpty (after.trans_le divisorLow)
        rw [if_neg reachesWidth]
        simp only [if_pos shiftShorter] at firstBudget
        omega
    have qValue := congrArg Prod.fst firstResult.values
    have rValue := congrArg Prod.snd firstResult.values
    simp only [Prod.fst, Prod.snd] at qValue rValue
    have nextInvariant : PrefixInvariant (limbValue numerator) (limbValue divisor) bit
        (limbValue nextQ) (limbValue nextR) := by
      rw [qValue, rValue]
      exact invariant.step
    have nextNumerator : Stores next (next.getReg .x17) negative numerator := by
      rw [firstResult.registers .x17 (by simp)]
      exact firstResult.numeratorStored
    have nextQuotient : Stores next (next.getReg .x16) false nextQ := by
      rw [firstResult.registers .x16 (by simp)]
      exact firstResult.quotientStored
    have nextDivisor : Stores next (next.getReg .x18) false divisor := by
      rw [firstResult.registers .x18 (by simp)]
      exact firstResult.divisorStored
    obtain ⟨finish, restSteps, outputQ, outputR, restRun, restBudget, restResult⟩ :=
      ih next nextQ nextR firstResult.pc nextNumerator nextQuotient
        firstResult.remainderStored nextDivisor firstResult.counter (by omega) nextInvariant
        (layout.of_registers firstResult.registers)
    refine ⟨finish, firstSteps + restSteps, outputQ, outputR,
      firstRun.thenDo restRun, ?_, ?_⟩
    · rw [phaseBudget_step]
      dsimp only [cutoff] at bitCost
      omega
    refine ⟨restResult.pc, ?_, restResult.remainderStored, ?_, ?_,
      restResult.quotientValue, restResult.remainderValue,
      firstResult.registers.trans restResult.registers, restResult.counter, ?_⟩
    · rw [← firstResult.registers .x16 (by simp)]
      exact restResult.quotientStored
    · rw [← firstResult.registers .x17 (by simp)]
      exact restResult.numeratorStored
    · rw [← firstResult.registers .x18 (by simp)]
      exact restResult.divisorStored
    · intro address outsideQ outsideR outsideS outsideFrame
      rw [restResult.memory address ?_ outsideR outsideS ?_,
        firstResult.memory address outsideQ outsideR outsideS outsideFrame]
      · rw [firstResult.registers .x16 (by simp)]
        exact outsideQ
      · change Outside address (ProgramFrame144.frameBase next) 144
        rw [firstResult.registers.frame]
        exact outsideFrame

/-- The loop scans the stored dividend limbs. Each iteration's cost is
bounded from the dividend and divisor widths and the bits read so far. -/
theorem run_divisionLoop (state : State) (negative : Bool) (numerator divisor : List Nat)
    (numeratorBits divisorBits quotientBits : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868))
    (numeratorStored : Stores state (state.getReg .x17) negative numerator)
    (quotientStored : Stores state (state.getReg .x16) false [])
    (remainderStored : Stores state remainderAddress false (seedDigits numerator divisor))
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (32 * seedSkip numerator divisor))
    (numeratorBound : limbValue numerator ≤ 2 ^ numeratorBits)
    (divisorBound : limbValue divisor ≤ 2 ^ divisorBits)
    (quotientBound : limbValue numerator / limbValue divisor ≤ 2 ^ quotientBits)
    (numRoom : numeratorBits ≤ 5506) (denRoom : divisorBits ≤ 5506) (positive : 0 < limbValue divisor)
    (layout : LoopLayout state) :
    ∃ finish steps outputQ outputR, Runs Program.image state finish steps steps ∧
      steps ≤ divisionLoopBudget numeratorBits divisorBits quotientBits ∧ LoopResult state finish negative numerator divisor outputQ outputR := by
  have initial := seedDigits_invariant numerator divisor numeratorStored.2.2.2.1
    divisorStored.2.2.2.2.2.1 positive
  have skipBound : seedSkip numerator divisor ≤ numerator.length := Nat.sub_le _ _
  obtain ⟨finish, steps, outputQ, outputR, run, budget, result⟩ :=
    run_remaining state negative numerator [] (seedDigits numerator divisor) divisor (32 * seedSkip numerator divisor) numeratorBits divisorBits quotientBits pc
      numeratorStored quotientStored remainderStored divisorStored counter (by omega)
      numeratorBound divisorBound quotientBound numRoom denRoom initial layout
  have length := LimbCapacity.length_le_of_le_pow numerator numeratorBits
    numeratorStored.2.2.2.2.2.1 numeratorBound
  have jointLength := numerator_length_from_quotient numerator divisor quotientBits
    numeratorStored.2.2.2.2.2.1 divisorStored.2.2.2.1 positive quotientBound
  have divisorLength := LimbCapacity.length_le_of_le_pow divisor divisorBits
    divisorStored.2.2.2.2.2.1 divisorBound
  have divisorHasLimb : 0 < divisor.length := by
    apply List.length_pos_of_ne_nil
    intro empty
    simp [empty, limbValue] at positive
  have width : 32 * seedSkip numerator divisor = widthCutoff numerator.length divisor.length := by
    rcases seedSkip_eq numerator divisor with equal | empty
    · rw [equal, widthCutoff]
    · omega
  rw [width] at budget
  exact ⟨finish, steps, outputQ, outputR, run,
    budget.trans (phaseBudget_le_sup (le_min length jointLength) divisorLength divisorHasLimb), result⟩

end HermiteSVP.RiscvCandidate.ProgramDiv
