import RiscvCandidate.ProgramDivBodyCompare
import RiscvCandidate.ProgramDivBodySubtract

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv Inplace

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def quotientBit (remainder divisor : Nat) : Nat := if divisor ≤ remainder then 1 else 0
def reducedRemainder (remainder divisor : Nat) : Nat :=
  if divisor ≤ remainder then remainder - divisor else remainder

/-- The comparison proves both the useful subtraction width and the cycles
already spent reaching that width. -/
private theorem choose_subtraction_width (state : State) (remainder divisor : List Nat)
    (steps : Nat)
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (ordered : limbValue divisor ≤ limbValue remainder)
    (small : limbValue remainder < 2 * limbValue divisor)
    (word : state.getReg .x10 = ProgramCompare.compareWord (limbValue remainder) (limbValue divisor))
    (cost : steps ≤ (if remainder.length = divisor.length then 10*remainder.length+12 else 12))
    (cuts : remainder.length = divisor.length →
      ∃ cut, ProgramCompare.CutResult state remainder divisor (steps-9) cut) :
    ∃ (kind : WidthCase) (cut : Nat),
      cut ≤ remainder.length ∧ cut ≤ divisor.length ∧
      limbValue remainder - limbValue divisor < limbBase^cut ∧
      Choice (blockEnd .subtract state) kind ∧
      widthWord (blockEnd .subtract state) kind = BitVec.ofNat 64 cut ∧
      steps + (20*cut+31) ≤ 20*divisor.length+51 := by
  let ready := blockEnd .subtract state
  have inputs := subtract_inputs state remainder divisor remainderStored divisorStored
  have leftCap : remainder.length ≤ 256 := remainderStored.2.2.1
  have rightCap : divisor.length ≤ 256 := divisorStored.2.2.1
  by_cases same : remainder.length = divisor.length
  · obtain ⟨cut,detail⟩ := cuts same
    have cutRight : cut ≤ divisor.length := detail.within.trans same.le
    have equalLength : rightCount ready = leftCount ready := by
      rw [inputs.2.1,inputs.1,same]
    have smallDiff := difference_below_cut remainder divisor cut remainderStored.2.2.2.1
      detail.within cutRight detail.higher
    have price := detail.budget
    rw [same] at price
    have budget : steps + (20*cut+31) ≤ 20*divisor.length+51 := by omega
    by_cases equal : limbValue remainder = limbValue divisor
    · have isZero := detail.equalCut equal
      have comparisonZero : ready.getReg .x13 = 0#64 := by
        rw [inputs.2.2.1,word]
        simp [ProgramCompare.compareWord,equal]
      exact ⟨.equalZero,cut,detail.within,cutRight,smallDiff,⟨equalLength,comparisonZero⟩,
        by rw [isZero]; rfl,budget⟩
    · have nonzeroCut : cut ≠ 0 := by
        intro zero
        have tails := detail.higher
        rw [zero,List.drop_zero,List.drop_zero] at tails
        exact equal (congrArg limbValue tails)
      have comparisonPositive : ready.getReg .x13 ≠ 0#64 := by
        rw [inputs.2.2.1,word]
        have h : limbValue divisor < limbValue remainder :=
          Nat.lt_of_le_of_ne ordered (Ne.symm equal)
        simp [ProgramCompare.compareWord,h,not_lt.mpr ordered]
      refine ⟨.equalGreater,cut,detail.within,cutRight,smallDiff,
        ⟨equalLength,comparisonPositive⟩,?_,budget⟩
      change ready.getReg .x5 + (1 : Word) = BitVec.ofNat 64 cut
      rw [inputs.2.2.2,detail.index]
      change BitVec.ofNat 64 (cut-1) + BitVec.ofNat 64 1 = _
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
  · have rows := ProgramAddSub.ordered_length remainder divisor remainderStored.2.2.2.1
      divisorStored.2.2.2.2.2.1 ordered
    have divisorFits := limbValue_lt_pow divisor divisorStored.2.2.2.1
    have smallDiff : limbValue remainder - limbValue divisor < limbBase^divisor.length := by omega
    have unequalLength : rightCount ready ≠ leftCount ready := by
      rw [inputs.2.1,inputs.1]
      intro equal
      have sizes := congrArg BitVec.toNat equal
      rw [ProgramDivSeed.wordNat (by omega : divisor.length < 2^64),
        ProgramDivSeed.wordNat (by omega : remainder.length < 2^64)] at sizes
      exact same sizes.symm
    simp only [if_neg same] at cost
    exact ⟨.unequal,divisor.length,rows,le_rfl,smallDiff,unequalLength,inputs.2.1,by omega⟩

theorem run_remainderStage (state : State) (remainder divisor : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 879))
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (remainderSmall : limbValue remainder < 2 * limbValue divisor)
    (remainderSafe : SlotSafe remainderAddress)
    (divisorSafe : SlotSafe (state.getReg .x18))
    (divisorRemainder : SlotsDisjoint (state.getReg .x18) remainderAddress) :
    ∃ finish steps output, Runs Program.image state finish steps steps ∧
      steps ≤ (if remainder.length < divisor.length then 12
        else if limbValue remainder < limbValue divisor then 10 * divisor.length + 12
        else 20 * divisor.length + 51) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 892) ∧
      Stores finish remainderAddress false output ∧
      limbValue output = reducedRemainder (limbValue remainder) (limbValue divisor) ∧
      output.length ≤ remainder.length ∧
      (finish.getReg .x21).toNat = quotientBit (limbValue remainder) (limbValue divisor) ∧
      Preserved state finish ∧
      (∀ address, OutsideSlot address remainderAddress → OutsideSlot address scratchAddress →
        OutsideStack state address → finish.getMem address = state.getMem address) := by
  obtain ⟨compared, compareSteps, compareRun, compareBudget, comparePC, compareBit,
    compareRegs, compareMemory, compareValue, compareCut⟩ :=
    run_compareStage state remainder divisor pc remainderStored divisorStored remainderSafe divisorSafe
  have compareFull : compareSteps ≤ 10 * divisor.length + 12 := by
    split at compareBudget <;> omega
  have comparedR := ProgramAddSubFrame.stores_mem_eq state compared _ false remainder
    remainderStored compareMemory
  by_cases less : limbValue remainder < limbValue divisor
  · have notle : ¬limbValue divisor ≤ limbValue remainder := by omega
    refine ⟨compared, compareSteps, remainder, compareRun, ?_,
      by simpa [less] using comparePC, comparedR, ?_, le_rfl, ?_, compareRegs, ?_⟩
    · split <;> rename_i lengthOrder
      · simpa [Nat.ne_of_lt lengthOrder] using compareBudget
      · simpa only [if_pos less] using compareFull
    · simp [reducedRemainder, notle]
    · simp [compareBit, quotientBit, notle]
    · intro address _ _ _
      exact compareMemory address
  · have ordered : limbValue divisor ≤ limbValue remainder := by omega
    have comparedD : Stores compared (compared.getReg .x18) false divisor := by
      rw [compareRegs.d]
      exact ProgramAddSubFrame.stores_mem_eq state compared _ false divisor divisorStored compareMemory
    have separate : SlotsDisjoint (compared.getReg .x18) remainderAddress := by
      rw [compareRegs.d]
      exact divisorRemainder
    obtain ⟨kind,cut,cutLeft,cutRight,smallDiff,choice,width,price⟩ :=
      choose_subtraction_width compared remainder divisor compareSteps comparedR comparedD
        ordered remainderSmall compareValue compareBudget compareCut
    obtain ⟨finish, subSteps, output, subRun, subBudget, subPC, subStored, subValue,
      subLength, subBit, subRegs, subMemory⟩ :=
      run_subtractCall compared remainder divisor kind cut (by simpa [less] using comparePC)
        comparedR comparedD ordered smallDiff cutLeft cutRight choice width remainderSafe
        (by rw [compareRegs.d]; exact divisorSafe) separate
    refine ⟨finish, compareSteps + subSteps, output, compareRun.thenDo subRun, ?_,
      subPC, subStored, ?_, subLength, ?_, compareRegs.trans subRegs, ?_⟩
    · have notShorter : ¬remainder.length < divisor.length := by
        intro shorter
        exact less (ProgramCompare.value_lt_of_length_lt remainder divisor
          remainderStored.2.2.2.1 divisorStored.2.2.2.2.2.1 shorter)
      simp only [if_neg notShorter, if_neg less]
      omega
    · simpa [reducedRemainder, ordered] using subValue
    · simp [subBit, quotientBit, ordered]
    · intro address outsideR _ _
      rw [subMemory address outsideR, compareMemory]

end HermiteSVP.RiscvCandidate.ProgramDivBody
