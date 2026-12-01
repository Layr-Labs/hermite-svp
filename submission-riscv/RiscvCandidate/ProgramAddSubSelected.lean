import RiscvCandidate.ProgramAddSubMagnitude
import RiscvCandidate.ProgramAddSubFrame

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize ProgramAddSubFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def SelectedResult (addition : Bool) (start finish : State) (negative : Bool)
    (left right : List Nat) : Prop :=
  (∃ outSign outDigits, Stores finish (start.getReg .x16) outSign outDigits ∧
    signedLimbValue outSign outDigits = arithmeticValue addition negative left right ∧
    outDigits.length ≤ max left.length right.length + 1) ∧
  finish.pc = BitVec.ofNat 64 (4096 + 4 * 688) ∧
  (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
    reg ≠ .x10 → reg ≠ .x20 → reg ≠ .x21 → reg ≠ .x22 → reg ≠ .x23 → reg ≠ .x24 →
    finish.getReg reg = start.getReg reg) ∧
  (∀ address, OutsideSlot address (start.getReg .x16) →
    finish.getMem address = start.getMem address)

theorem ordered_length (left right : List Nat)
    (leftValid : ValidLimbs left) (rightCanonical : right ≠ [] → right.getLast! ≠ 0)
    (ordered : limbValue right ≤ limbValue left) : right.length ≤ left.length := by
  by_contra notle
  have short := ProgramCompare.value_lt_of_length_lt left right leftValid rightCanonical (by omega)
  omega

theorem run_selected (addition : Bool) (state : State) (negative : Bool)
    (leftSign rightSign : Bool) (left right : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * (if addition then 648 else 622)))
    (sign : state.getReg .x19 = if negative then 1 else 0)
    (leftStored : Stores state (state.getReg .x17) leftSign left)
    (rightStored : Stores state (state.getReg .x18) rightSign right)
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destSafe : SlotSafe (state.getReg .x16))
    (leftDisjoint : SlotsDisjoint (state.getReg .x17) (state.getReg .x16))
    (rightDisjoint : SlotsDisjoint (state.getReg .x18) (state.getReg .x16))
    (leftBound : left.length < 256) (rightBound : right.length < 256)
    (ordered : addition = false → limbValue right ≤ limbValue left) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 27 * max left.length right.length + 35 ∧
      SelectedResult addition state finish negative left right := by
  let count := if addition then max left.length right.length else left.length
  let start := digitStart state addition left.length right.length
  obtain ⟨startSteps, startRun, startBudget, startPC, leftLength, rightLength, counter,
      carryZero, maxLength, memory, registers⟩ :=
    run_digitStart state addition left.length right.length pc leftSafe rightSafe
      (by omega) (by omega) leftStored.2.1 rightStored.2.1
  have count_le : count ≤ max left.length right.length := by
    dsimp [count]
    split <;> omega
  have count_bound : count < 256 := by omega
  have leftCovered : left.length ≤ count := by
    dsimp [count]
    split <;> omega
  have rightCovered : right.length ≤ count := by
    cases add : addition
    · simpa only [count, add, Bool.false_eq_true, if_false] using
        ordered_length left right leftStored.2.2.2.1 rightStored.2.2.2.2.2.1 (ordered add)
    · simp [count, add]
  have subLength : addition = false → count ≤ left.length := by
    intro h
    simp [count, h]
  have startLength : start.getReg (digitLimit addition) = BitVec.ofNat 64 count := by
    cases add : addition
    · simpa only [start, count, add, digitLimit, Bool.false_eq_true, if_false] using leftLength
    · simpa only [start, count, add, digitLimit, if_true] using maxLength add
  have startLeft : Stores start (start.getReg .x17) leftSign left := by
    rw [registers .x17 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact stores_mem_eq state start _ leftSign left leftStored memory
  have startRight : Stores start (start.getReg .x18) rightSign right := by
    rw [registers .x18 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact stores_mem_eq state start _ rightSign right rightStored memory
  obtain ⟨finish, steps, run, budget, result⟩ :=
    run_magnitude addition start negative leftSign rightSign left right count startPC counter carryZero
      ((registers .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sign)
      leftLength rightLength startLength startLeft startRight
      (by rw [registers .x17 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact leftSafe)
      (by rw [registers .x18 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rightSafe)
      (by rw [registers .x16 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact destSafe)
      (by rw [registers .x17 (by decide) (by decide) (by decide) (by decide) (by decide),
          registers .x16 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact leftDisjoint)
      (by rw [registers .x18 (by decide) (by decide) (by decide) (by decide) (by decide),
          registers .x16 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rightDisjoint)
      (by omega) leftCovered rightCovered subLength ordered (fun _ => count_bound)
  refine ⟨finish, startSteps + steps, startRun.thenDo run, by omega,
    ?_, result.2.1, ?_, ?_⟩
  · obtain ⟨outSign, outDigits, canonical, value, length⟩ := result.1
    refine ⟨outSign, outDigits, ?_, value, by omega⟩
    rwa [registers .x16 (by decide) (by decide) (by decide) (by decide) (by decide)] at canonical
  · intro reg h1 h5 h6 h7 h8 h10 h20 h21 h22 h23 h24
    rw [result.2.2.1 reg h1 h5 h6 h7 h8 h10 h22 h23 h24,
      registers reg h20 h21 h22 h23 h24]
  · intro address outside
    rw [result.2.2.2 address ?_, memory address]
    rw [registers .x16 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact outside

end HermiteSVP.RiscvCandidate.ProgramAddSub
