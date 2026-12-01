import RiscvCandidate.ProgramMulCore

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize

def OutsideSlot (base address : BitVec 64) : Prop :=
  ∀ offset < Program.integerBytes, address ≠ wordAddress base offset

theorem OutsideSlot.header {base address : BitVec 64} (outside : OutsideSlot base address) :
    address ≠ base ∧ address ≠ base + 8#64 := by
  exact ⟨by simpa [wordAddress] using outside 0 (by decide),
    by simpa [wordAddress] using outside 8 (by decide)⟩

theorem outside_slot_from_disjoint {first second : BitVec 64} {bytes : Nat}
    (firstSafe : RegionSafe first bytes) (secondSafe : SlotSafe second)
    (disjoint : RegionsDisjoint first bytes second Program.integerBytes)
    (offset : Nat) (inside : offset < bytes) :
    OutsideSlot second (wordAddress first offset) := by
  intro other small
  exact wordAddress_separate firstSafe secondSafe disjoint offset other inside small

structure ProductResult (initial finish : State) (destination : BitVec 64)
    (leftSign rightSign : Bool) (leftDigits rightDigits : List Nat) : Prop where
  stored : ∃ outSign outDigits, Stores finish destination outSign outDigits ∧
    signedLimbValue outSign outDigits =
      signedLimbValue leftSign leftDigits * signedLimbValue rightSign rightDigits ∧
    outDigits.length ≤ leftDigits.length + rightDigits.length
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * 779)
  sp : finish.getReg .x2 = initial.getReg .x2
  frame : ∀ address, OutsideSlot destination address →
    finish.getMem address = initial.getMem address

/-- The clearing loop, every multiplication row, and normalization compose
to canonical signed multiplication. The assumptions on the two headers are
the postcondition of the separately checked preparation block. -/
theorem run_core_product (state : State) (leftSign rightSign : Bool)
    (leftDigits rightDigits : List Nat)
    (positive : 0 < leftDigits.length)
    (fit : leftDigits.length + rightDigits.length ≤ Program.limbCapacity)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 742))
    (pointer : state.getReg .x5 = wordAddress (state.getReg .x16) 16)
    (counter : state.getReg .x6 = BitVec.ofNat 64 (leftDigits.length + rightDigits.length))
    (leftLength : state.getReg .x19 = BitVec.ofNat 64 leftDigits.length)
    (rightLength : state.getReg .x20 = BitVec.ofNat 64 rightDigits.length)
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destinationSafe : SlotSafe (state.getReg .x16))
    (leftDisjoint : SlotsDisjoint (state.getReg .x17) (state.getReg .x16))
    (rightDisjoint : SlotsDisjoint (state.getReg .x18) (state.getReg .x16))
    (leftStored : Stores state (state.getReg .x17) leftSign leftDigits)
    (rightStored : Stores state (state.getReg .x18) rightSign rightDigits)
    (sign : state.getMem (state.getReg .x16) = if Bool.xor leftSign rightSign then 1 else 0)
    (length : state.getMem (state.getReg .x16 + 8) =
      BitVec.ofNat 64 (leftDigits.length + rightDigits.length)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ coreCycles leftDigits.length rightDigits.length +
        8 * (leftDigits.length + rightDigits.length) + 10 ∧
      ProductResult state finish (state.getReg .x16) leftSign rightSign leftDigits rightDigits := by
  obtain ⟨coreRun, result⟩ := run_core leftDigits.length rightDigits.length state positive fit pc
    pointer counter leftLength rightLength leftSafe rightSafe destinationSafe leftDisjoint rightDisjoint
    (by intro i hi; exact stored_digit_bound leftStored i hi)
    (by intro i hi; exact stored_digit_bound rightStored i hi)
  let middle := clearRowsEnd leftDigits.length rightDigits.length state
  let digits := memoryDigits middle (state.getReg .x16) (leftDigits.length + rightDigits.length)
  have destination : middle.getReg .x16 = state.getReg .x16 :=
    result.registers .x16 (by simp)
  have raw : RawStores middle (middle.getReg .x16) (Bool.xor leftSign rightSign) digits := by
    rw [destination]
    apply memoryDigits_raw
    · rw [result.frame]
      · exact sign
      · intro i hi
        exact Ne.symm (ProgramNormalize.limb_ne_headers destinationSafe i (by
          have capacity : leftDigits.length + rightDigits.length ≤ 256 := fit
          omega)).1
    · rw [result.frame]
      · exact length
      · intro i hi
        exact Ne.symm (ProgramNormalize.limb_ne_headers destinationSafe i (by
          have capacity : leftDigits.length + rightDigits.length ≤ 256 := fit
          omega)).2
    · exact fit
    · intro i hi
      exact result.digits i hi
  have value : limbValue digits = limbValue leftDigits * limbValue rightDigits := by
    rw [memoryDigits_value, result.value, stored_memory_value leftStored,
      stored_memory_value rightStored]
  obtain ⟨finish, normalSteps, normalRun, budget, normalized⟩ :=
    run_normalizedProduct middle (Bool.xor leftSign rightSign) digits result.pc
      (by rw [destination]; exact destinationSafe) raw
  refine ⟨finish, coreInstructions leftDigits.length rightDigits.length + normalSteps,
    coreCycles leftDigits.length rightDigits.length + normalSteps, coreRun.thenDo normalRun,
    ?_, ?_, normalized.2.1, ?_, ?_⟩
  · have length : digits.length = leftDigits.length + rightDigits.length := memoryDigits_length _ _ _
    rw [length] at budget
    omega
  · obtain ⟨outSign, outDigits, stored, equal, length⟩ := normalized.1
    refine ⟨outSign, outDigits, ?_, equal.trans (signed_product _ _ _ _ _ value), ?_⟩
    · simpa only [destination] using stored
    · simpa only [digits, memoryDigits_length] using length
  · exact (normalized.2.2.1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (result.registers .x2 (by simp))
  · intro address outside
    rw [normalized.2.2.2 address
      (by rw [destination]; exact outside.header.1)
      (by rw [destination]; exact outside.header.2)]
    apply result.frame
    intro i hi
    apply outside
    change 16 + 8 * i < 4096
    have capacity : leftDigits.length + rightDigits.length ≤ 256 := fit
    omega

theorem core_product_cycle_bound (leftCount rightCount : Nat) (fit : leftCount + rightCount ≤ 256) :
    coreCycles leftCount rightCount + 8 * (leftCount + rightCount) + 10 ≤ 1120523 := by
  have rowBound := rows_cycle_bound leftCount rightCount fit
  unfold coreCycles
  omega

end HermiteSVP.RiscvCandidate.ProgramMul
