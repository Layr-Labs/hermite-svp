import RiscvCandidate.ProgramAddSubCarry

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def FooterResult (addition : Bool) (start finish : State) (negative : Bool)
    (digits : List Nat) (carry : Nat) : Prop :=
  (∃ outSign outDigits, Stores finish (start.getReg .x16) outSign outDigits ∧
    signedLimbValue outSign outDigits =
      signedLimbValue negative (extendedDigits addition digits carry) ∧
    outDigits.length ≤ digits.length + 1) ∧
  finish.pc = BitVec.ofNat 64 (4096 + 4 * 688) ∧
  (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
    reg ≠ .x24 → finish.getReg reg = start.getReg reg) ∧
  (∀ address, OutsideSlot address (start.getReg .x16) →
    finish.getMem address = start.getMem address)

/-- Complete the magnitude operation after its digit loop, including the real
capacity guard, sign/length writes, normalization and jump to the epilogue. -/
theorem run_footer (addition : Bool) (state : State) (negative : Bool)
    (digits : List Nat) (carry : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * doneIndex addition))
    (slot : SlotSafe (state.getReg .x16))
    (sign : state.getReg .x19 = if negative then 1 else 0)
    (length : state.getReg (headerLength addition) = BitVec.ofNat 64 digits.length)
    (carryWord : state.getReg .x23 = BitVec.ofNat 64 carry)
    (bit : carry < 2) (bound : digits.length ≤ 256)
    (room : addition = true → carry ≠ 0 → digits.length < 256)
    (valid : ValidLimbs digits) (stored : DigitsAt state (state.getReg .x16) digits) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 8 * digits.length + 27 ∧
      FooterResult addition state finish negative digits carry := by
  obtain ⟨prepareRun, prepareBudget, preparePC, destination, prepareSign, prepareLength,
      prepareDigits, prepareRegisters, prepareMemory⟩ :=
    prepare_spec addition state negative digits carry pc slot sign length carryWord bit bound room stored
  have extended := extendedDigits_bounds addition digits carry valid bit bound room
  obtain ⟨finish, steps, headerRun, headerBudget, result⟩ :=
    run_normalizedHeader addition (prepareEnd addition state) negative
      (extendedDigits addition digits carry) preparePC (by rw [destination]; exact slot)
      prepareSign prepareLength extended.2.1 extended.1
      (by rw [destination]; exact prepareDigits)
  refine ⟨finish, prepareSteps addition state + steps, prepareRun.thenDo headerRun,
    by omega, ?_, result.2.1, ?_, ?_⟩
  · obtain ⟨outSign, outDigits, canonical, value, length⟩ := result.1
    refine ⟨outSign, outDigits, ?_, value, length.trans extended.2.2⟩
    rwa [destination] at canonical
  · intro reg h1 h5 h6 h7 h10 h24
    rw [result.2.2.1 reg h1 h5 h6 h7 h10, prepareRegisters reg h5 h24]
  · intro address outside
    rw [result.2.2.2 address ?_ ?_, prepareMemory address outside]
    · rw [destination]
      simpa [wordAddress] using outside 0 (by decide)
    · rw [destination]
      exact outside 8 (by decide)

end HermiteSVP.RiscvCandidate.ProgramAddSub
