import RiscvCandidate.ProgramAddSubFooter

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def arithmeticValue (addition negative : Bool) (left right : List Nat) : Int :=
  let magnitude := if addition then limbValue left + limbValue right
    else limbValue left - limbValue right
  if negative then -(magnitude : Int) else (magnitude : Int)

theorem prefix_result_value (addition negative : Bool) (left right : List Nat) (count : Nat)
    (leftValid : ValidLimbs left) (rightValid : ValidLimbs right)
    (leftLength : left.length ≤ count) (rightLength : right.length ≤ count)
    (ordered : addition = false → limbValue right ≤ limbValue left) :
    signedLimbValue negative
        (extendedDigits addition (magnitudePrefix addition left right 0 count).1
          (magnitudePrefix addition left right 0 count).2) =
      arithmeticValue addition negative left right := by
  have magnitude :
      limbValue (extendedDigits addition (magnitudePrefix addition left right 0 count).1
          (magnitudePrefix addition left right 0 count).2) =
        if addition then limbValue left + limbValue right else limbValue left - limbValue right := by
    cases addition
    · have value := (magnitudePrefix_sub_borrow_zero left right 0 count
        leftValid rightValid (by decide) leftLength rightLength
        (by simpa using ordered rfl)).2
      simpa [extendedDigits] using value
    · rw [extendedDigits_add_value, magnitudePrefix_length]
      have value := magnitudePrefix_add_value left right 0 count
        leftValid rightValid (by decide)
      simpa only [List.take_of_length_le leftLength, List.take_of_length_le rightLength,
        Nat.add_zero, if_true] using value
  simp only [signedLimbValue, arithmeticValue, magnitude]

def MagnitudeResult (addition : Bool) (start finish : State) (negative : Bool)
    (left right : List Nat) (count : Nat) : Prop :=
  (∃ outSign outDigits, Stores finish (start.getReg .x16) outSign outDigits ∧
    signedLimbValue outSign outDigits = arithmeticValue addition negative left right ∧
    outDigits.length ≤ count + 1) ∧
  finish.pc = BitVec.ofNat 64 (4096 + 4 * 688) ∧
  (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
    reg ≠ .x10 → reg ≠ .x22 → reg ≠ .x23 → reg ≠ .x24 →
    finish.getReg reg = start.getReg reg) ∧
  (∀ address, OutsideSlot address (start.getReg .x16) →
    finish.getMem address = start.getMem address)

/-- The complete concrete magnitude operation, from the first digit guard
through normalized output and the jump to the shared epilogue. -/
theorem run_magnitude (addition : Bool) (state : State) (negative : Bool)
    (leftSign rightSign : Bool) (left right : List Nat) (count : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (counter : state.getReg .x22 = 0) (carryZero : state.getReg .x23 = 0)
    (sign : state.getReg .x19 = if negative then 1 else 0)
    (leftLength : state.getReg .x20 = BitVec.ofNat 64 left.length)
    (rightLength : state.getReg .x21 = BitVec.ofNat 64 right.length)
    (loopLength : state.getReg (digitLimit addition) = BitVec.ofNat 64 count)
    (leftStored : Stores state (state.getReg .x17) leftSign left)
    (rightStored : Stores state (state.getReg .x18) rightSign right)
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destSafe : SlotSafe (state.getReg .x16))
    (leftDisjoint : SlotsDisjoint (state.getReg .x17) (state.getReg .x16))
    (rightDisjoint : SlotsDisjoint (state.getReg .x18) (state.getReg .x16))
    (bound : count ≤ 256)
    (leftCovered : left.length ≤ count) (rightCovered : right.length ≤ count)
    (subtractLength : addition = false → count ≤ left.length)
    (ordered : addition = false → limbValue right ≤ limbValue left)
    (room : addition = true → count < 256) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 27 * count + 28 ∧
      MagnitudeResult addition state finish negative left right count := by
  let loop := loopState addition state count
  let exited := exitEnd addition loop
  let output := magnitudePrefix addition left right 0 count
  have loopRegs (reg : Reg) (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
      (h8 : reg ≠ .x8) (h22 : reg ≠ .x22) (h23 : reg ≠ .x23) :
      loop.getReg reg = state.getReg reg :=
    loopState_preserves_register addition state count reg h5 h6 h7 h8 h22 h23
  have exitedRegs (reg : Reg) (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
      (h8 : reg ≠ .x8) (h22 : reg ≠ .x22) (h23 : reg ≠ .x23) :
      exited.getReg reg = state.getReg reg :=
    (exitEnd_registers addition loop reg).trans (loopRegs reg h5 h6 h7 h8 h22 h23)
  have loopRun := run_loop addition state count 0 count (by omega) bound pc counter
    loopLength destSafe leftSafe rightSafe
  have atGuard := loopState_pc addition state count 0 count (by omega) bound pc counter loopLength
  have finished : loop.getReg .x22 = loop.getReg (digitLimit addition) := by
    rw [loopRegs (digitLimit addition) (by cases addition <;> decide)
      (by cases addition <;> decide) (by cases addition <;> decide)
      (by cases addition <;> decide) (by cases addition <;> decide) (by cases addition <;> decide),
      loopLength]
    change (loopState addition state count).getReg .x22 = _
    rw [loopState_counter, counter]
    change 0#64 + BitVec.ofNat 64 count = BitVec.ofNat 64 count
    exact BitVec.zero_add _
  have exitedPC := exitEnd_pc addition loop atGuard finished
  have prefixBounds := magnitudePrefix_bounds addition left right 0 count
    leftStored.2.2.2.1 rightStored.2.2.2.1 (by decide)
  have initialCarry : (state.getReg .x23).toNat = 0 := by rw [carryZero]; rfl
  have values := loopState_values addition state count 0 leftSign rightSign left right
    counter initialCarry (by decide) leftLength rightLength leftStored rightStored
    leftSafe rightSafe destSafe leftDisjoint rightDisjoint bound subtractLength
  have stored : DigitsAt exited (exited.getReg .x16) output.1 := by
    rw [exitedRegs .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    intro i
    rw [exitEnd_memory]
    exact loopState_stored_digits addition state count 0 leftSign rightSign left right
      counter initialCarry (by decide) leftLength rightLength leftStored rightStored
      leftSafe rightSafe destSafe leftDisjoint rightDisjoint bound subtractLength i
  have prefixWord : exited.getReg .x23 = BitVec.ofNat 64 output.2 := by
    rw [exitEnd_registers]
    apply BitVec.eq_of_toNat_eq
    rw [values.1, word_nat]
    exact prefixBounds.2.trans_le (by decide)
  have prefixLength : exited.getReg (headerLength addition) = BitVec.ofNat 64 output.1.length := by
    rw [exitedRegs (headerLength addition) (by cases addition <;> decide)
      (by cases addition <;> decide) (by cases addition <;> decide)
      (by cases addition <;> decide) (by cases addition <;> decide) (by cases addition <;> decide)]
    change _ = BitVec.ofNat 64 (magnitudePrefix addition left right 0 count).1.length
    rw [magnitudePrefix_length]
    exact loopLength
  obtain ⟨finish, footerSteps, footerRun, footerBudget, result⟩ :=
    run_footer addition exited negative output.1 output.2 exitedPC
      (by rw [exitedRegs .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact destSafe)
      ((exitedRegs .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sign)
      prefixLength prefixWord prefixBounds.2 (by
        change (magnitudePrefix addition left right 0 count).1.length ≤ 256
        rwa [magnitudePrefix_length])
      (fun add _ => by
        change (magnitudePrefix addition left right 0 count).1.length < 256
        rw [magnitudePrefix_length]
        exact room add)
      prefixBounds.1 stored
  have countLength : output.1.length = count := magnitudePrefix_length addition left right 0 count
  have loopBudget := loopSteps_bound addition state count
  refine ⟨finish, loopSteps addition state count + 1 + footerSteps,
    (loopRun.thenDo (run_exit addition loop atGuard finished)).thenDo footerRun,
    by rw [countLength] at footerBudget; omega, ?_, result.2.1, ?_, ?_⟩
  · obtain ⟨outSign, outDigits, canonical, value, length⟩ := result.1
    refine ⟨outSign, outDigits, ?_, value.trans ?_, by simpa only [countLength] using length⟩
    · rwa [exitedRegs .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at canonical
    · exact prefix_result_value addition negative left right count
        leftStored.2.2.2.1 rightStored.2.2.2.1 leftCovered rightCovered ordered
  · intro reg h1 h5 h6 h7 h8 h10 h22 h23 h24
    rw [result.2.2.1 reg h1 h5 h6 h7 h10 h24, exitedRegs reg h5 h6 h7 h8 h22 h23]
  · intro address outside
    have outside' : OutsideSlot address (exited.getReg .x16) := by
      rw [exitedRegs .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact outside
    rw [result.2.2.2 address outside', exitEnd_memory]
    apply loopState_memory_frame addition state count 0 (by omega) counter address
    intro i hi
    exact outside (16 + 8 * (0 + i)) (by omega)

end HermiteSVP.RiscvCandidate.ProgramAddSub
