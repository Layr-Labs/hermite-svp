import RiscvCandidate.ProgramAddSubHeader

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def NormalizedHeader (start finish : State) (negative : Bool) (digits : List Nat) : Prop :=
  (∃ outSign outDigits, Stores finish (start.getReg .x16) outSign outDigits ∧
    signedLimbValue outSign outDigits = signedLimbValue negative digits ∧
    outDigits.length ≤ digits.length) ∧
  finish.pc = BitVec.ofNat 64 (4096 + 4 * 688) ∧
  (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
    finish.getReg reg = start.getReg reg) ∧
  (∀ address, address ≠ start.getReg .x16 → address ≠ start.getReg .x16 + 8 →
    finish.getMem address = start.getMem address)

/-- Write the selected sign and length, invoke the checked normalizer, and
execute the final jump to the shared signed-arithmetic epilogue. -/
theorem run_normalizedHeader (addition : Bool) (state : State) (negative : Bool)
    (digits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * headerIndex addition))
    (slot : SlotSafe (state.getReg .x16))
    (sign : state.getReg .x19 = if negative then 1 else 0)
    (length : state.getReg (headerLength addition) = BitVec.ofNat 64 digits.length)
    (bounded : digits.length ≤ 256) (valid : ValidLimbs digits)
    (stored : DigitsAt state (state.getReg .x16) digits) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 8 * digits.length + 12 ∧ NormalizedHeader state finish negative digits := by
  have raw : RawStores (headerEnd addition state)
      ((headerEnd addition state).getReg .x10) negative digits := by
    rw [headerEnd_destination]
    exact headerEnd_rawStores addition state negative digits slot sign length bounded valid stored
  obtain ⟨middle, steps, normalRun, budget, result⟩ :=
    run_normalize (headerEnd addition state) negative digits (headerEnd_pc addition state pc) raw
      (by rw [headerEnd_destination]; exact slot)
  have middlePC : middle.pc = BitVec.ofNat 64 (4096 + 4 * afterNormalizeIndex addition) := by
    rw [result.2.2.2, headerEnd_return addition state pc]
    cases addition <;> rfl
  refine ⟨afterNormalizeEnd addition middle, 4 + steps + 1,
    ((run_header addition state pc slot).thenDo normalRun).thenDo
      (run_afterNormalize addition middle middlePC), by omega, ?_, ?_, ?_, ?_⟩
  · obtain ⟨outSign, outDigits, canonical, value, length⟩ := result.1
    refine ⟨outSign, outDigits, ?_, value, length⟩
    simpa only [Stores, headerEnd_destination, afterNormalizeEnd_memory] using canonical
  · exact afterNormalizeEnd_pc addition middle middlePC
  · intro reg h1 h5 h6 h7 h10
    rw [afterNormalizeEnd_registers, result.2.1 reg h5 h6 h7,
      headerEnd_registers addition state reg h1 h10]
  · intro address h0 h8
    rw [afterNormalizeEnd_memory, result.2.2.1 address
      (by simpa only [headerEnd_destination] using h0)
      (by rw [headerEnd_destination]; exact h8),
      headerEnd_memory, if_neg h8, if_neg h0]

end HermiteSVP.RiscvCandidate.ProgramAddSub
