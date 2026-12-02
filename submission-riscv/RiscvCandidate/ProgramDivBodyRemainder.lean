import RiscvCandidate.ProgramDivBodyCompare
import RiscvCandidate.ProgramDivBodySubtract

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def quotientBit (remainder divisor : Nat) : Nat := if divisor ≤ remainder then 1 else 0
def reducedRemainder (remainder divisor : Nat) : Nat :=
  if divisor ≤ remainder then remainder - divisor else remainder

theorem run_remainderStage (state : State) (remainder divisor : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 879))
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (remainderRoom : remainder.length < 256) (divisorRoom : divisor.length < 256)
    (remainderSafe : SlotSafe remainderAddress) (scratchSafe : SlotSafe scratchAddress)
    (divisorSafe : SlotSafe (state.getReg .x18))
    (remainderScratch : SlotsDisjoint remainderAddress scratchAddress)
    (divisorScratch : SlotsDisjoint (state.getReg .x18) scratchAddress)
    (stack : RegionSafe (ProgramFrame144.frameBase state) 144)
    (remainderStack : RegionsDisjoint remainderAddress 4096
      (ProgramFrame144.frameBase state) 144)
    (scratchStack : RegionsDisjoint scratchAddress 4096
      (ProgramFrame144.frameBase state) 144)
    (divisorStack : RegionsDisjoint (state.getReg .x18) 4096
      (ProgramFrame144.frameBase state) 144) :
    ∃ finish steps output, Runs Program.image state finish steps steps ∧
      steps ≤ (if remainder.length < divisor.length then 12
        else if limbValue remainder < limbValue divisor then 10 * max remainder.length divisor.length + 12
        else 53 * max remainder.length divisor.length + 124) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 892) ∧
      Stores finish remainderAddress false output ∧
      limbValue output = reducedRemainder (limbValue remainder) (limbValue divisor) ∧
      output.length ≤ remainder.length ∧
      (finish.getReg .x21).toNat = quotientBit (limbValue remainder) (limbValue divisor) ∧
      Preserved state finish ∧
      (∀ address, OutsideSlot address remainderAddress → OutsideSlot address scratchAddress →
        OutsideStack state address → finish.getMem address = state.getMem address) := by
  obtain ⟨compared, compareSteps, compareRun, compareBudget, comparePC, compareBit,
    compareRegs, compareMemory⟩ :=
    run_compareStage state remainder divisor pc remainderStored divisorStored remainderSafe divisorSafe
  have compareFull : compareSteps ≤ 10 * max remainder.length divisor.length + 12 := by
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
    obtain ⟨subtracted, subSteps, output, subRun, subBudget, subPC, subStored, subValue,
      subLength, subRegs, subMemory⟩ :=
      run_subtractCall compared remainder divisor (by simpa [less] using comparePC)
        comparedR comparedD ordered remainderRoom divisorRoom remainderSafe scratchSafe
        (by rw [compareRegs.d]; exact divisorSafe) remainderScratch
        (by rw [compareRegs.d]; exact divisorScratch)
        (by rw [compareRegs.frame]; exact stack)
        (by rw [compareRegs.frame]; exact remainderStack)
        (by rw [compareRegs.frame]; exact scratchStack)
        (by rw [compareRegs.d, compareRegs.frame]; exact divisorStack)
    obtain ⟨copied, copySteps, copyRun, copyBudget, copyPC, copyStored, copyBit,
      copyRegs, copyMemory⟩ :=
      run_copyStage subtracted output subPC subStored remainderSafe scratchSafe remainderScratch.symm
    refine ⟨copied, compareSteps + subSteps + copySteps, output,
      (compareRun.thenDo subRun).thenDo copyRun, ?_, copyPC, copyStored, ?_, subLength,
      ?_, (compareRegs.trans subRegs).trans copyRegs, ?_⟩
    · have notShorter : ¬remainder.length < divisor.length := by
        intro shorter
        exact less (ProgramCompare.value_lt_of_length_lt remainder divisor
          remainderStored.2.2.2.1 divisorStored.2.2.2.2.2.1 shorter)
      simp only [if_neg notShorter, if_neg less]
      have := Nat.le_max_left remainder.length divisor.length
      omega
    · simpa [reducedRemainder, ordered] using subValue
    · simp [copyBit, quotientBit, ordered]
    · intro address outsideR outsideS outsideFrame
      rw [copyMemory address outsideR, subMemory address outsideS ?_, compareMemory]
      change Outside address (ProgramFrame144.frameBase compared) 144
      rw [compareRegs.frame]
      exact outsideFrame

end HermiteSVP.RiscvCandidate.ProgramDivBody
