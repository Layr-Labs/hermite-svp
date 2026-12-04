import RiscvCandidate.ProgramMulClear
import RiscvCandidate.ProgramMulNormalize
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize
set_option maxRecDepth 4096

def resetRow (state : State) : State := execInstrBr state (.ADDI .x21 .x0 0)

theorem resetRow_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 746)) :
    (resetRow state).pc = BitVec.ofNat 64 (4096 + 4 * 747) := by
  simp [resetRow, execInstrBr, MachineState.setPC, pc]

theorem resetRow_counter (state : State) : (resetRow state).getReg .x21 = 0 := rfl

theorem resetRow_registers (state : State) (reg : Reg) (h21 : reg ≠ .x21) :
    (resetRow state).getReg reg = state.getReg reg := by
  simp [resetRow, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h21]

theorem resetRow_memory (state : State) (address : BitVec 64) :
    (resetRow state).getMem address = state.getMem address := rfl

theorem run_resetRow (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 746)) :
    Runs Program.image state (resetRow state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 746 (.base (.ADDI .x21 .x0 0))
    (by decide) pc (by rfl)) (by rfl)

def clearRowsEnd (leftCount rightCount : Nat) (state : State) : State :=
  rowsEnd rightCount leftCount (resetRow (clearEnd (leftCount + rightCount) state))

def coreInstructions (leftCount rightCount : Nat) : Nat :=
  4 * (leftCount + rightCount) + 1 + (14 * rightCount + 13) * leftCount

def coreCycles (leftCount rightCount : Nat) : Nat :=
  4 * (leftCount + rightCount) + 1 + (17 * rightCount + 13) * leftCount

def CorePreserved (start finish : State) : Prop :=
  ∀ reg, reg ∈ [.x2, .x16, .x17, .x18, .x19, .x20] → finish.getReg reg = start.getReg reg

theorem rowsEnd_corePreserved (rightCount count : Nat) (state : State) :
    CorePreserved state (rowsEnd rightCount count state) := by
  intro reg member
  induction count generalizing state with
  | zero => rw [rowsEnd_zero]
  | succ count ih =>
    rw [rowsEnd_succ, ih]
    apply rowEnd_register_frame <;> intro equal <;> subst reg <;> simp at member

structure CoreResult (initial finish : State) (leftCount rightCount : Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * 774)
  registers : CorePreserved initial finish
  frame : ∀ address,
    (∀ i < leftCount + rightCount,
      address ≠ wordAddress (initial.getReg .x16) (16 + 8 * i)) →
    finish.getMem address = initial.getMem address
  value : limbMemoryValue finish (wordAddress (initial.getReg .x16) 16)
      (leftCount + rightCount) =
    limbMemoryValue initial (wordAddress (initial.getReg .x17) 16) leftCount *
      limbMemoryValue initial (wordAddress (initial.getReg .x18) 16) rightCount
  digits : ∀ i < leftCount + rightCount,
    (finish.getMem (wordAddress (initial.getReg .x16) (16 + 8 * i))).toNat < limbBase

/-- Execute the destination-clearing loop, reset the row counter, then execute
all actual multiplication rows, with no assumed zero scratch memory. -/
theorem run_core (leftCount rightCount : Nat) (state : State)
    (positive : 0 < leftCount) (fit : leftCount + rightCount ≤ Program.limbCapacity)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 742))
    (pointer : state.getReg .x5 = wordAddress (state.getReg .x16) 16)
    (counter : state.getReg .x6 = BitVec.ofNat 64 (leftCount + rightCount))
    (leftLength : state.getReg .x19 = BitVec.ofNat 64 leftCount)
    (rightLength : state.getReg .x20 = BitVec.ofNat 64 rightCount)
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destinationSafe : SlotSafe (state.getReg .x16))
    (leftDisjoint : SlotsDisjoint (state.getReg .x17) (state.getReg .x16))
    (rightDisjoint : SlotsDisjoint (state.getReg .x18) (state.getReg .x16))
    (leftDigits : ∀ i < leftCount,
      (state.getMem (wordAddress (state.getReg .x17) (16 + 8 * i))).toNat < limbBase)
    (rightDigits : ∀ i < rightCount,
      (state.getMem (wordAddress (state.getReg .x18) (16 + 8 * i))).toNat < limbBase) :
    Runs Program.image state (clearRowsEnd leftCount rightCount state)
      (coreInstructions leftCount rightCount) (coreCycles leftCount rightCount) ∧
    CoreResult state (clearRowsEnd leftCount rightCount state) leftCount rightCount := by
  have capacity : leftCount + rightCount ≤ 256 := fit
  obtain ⟨clearRun, clearPC, zero, clearFrame⟩ :=
    run_clear (leftCount + rightCount) state (state.getReg .x16)
      (by omega) fit destinationSafe pc pointer counter
  let start := resetRow (clearEnd (leftCount + rightCount) state)
  have registers (reg : Reg) (member : reg ∈ [.x2, .x16, .x17, .x18, .x19, .x20]) :
      start.getReg reg = state.getReg reg := by
    rw [resetRow_registers _ reg (by intro equal; subst reg; simp at member)]
    apply clearEnd_register_frame <;> intro equal <;> subst reg <;> simp at member
  have memory (address : BitVec 64)
      (outside : ∀ i < leftCount + rightCount,
        address ≠ wordAddress (state.getReg .x16) (16 + 8 * i)) :
      start.getMem address = state.getMem address := by
    rw [resetRow_memory]
    exact clearFrame address outside
  have otherMemory (base : BitVec 64) (safe : SlotSafe base)
      (disjoint : SlotsDisjoint base (state.getReg .x16)) (i : Nat) (inside : i < 256) :
      start.getMem (wordAddress base (16 + 8 * i)) =
        state.getMem (wordAddress base (16 + 8 * i)) := by
    apply memory
    intro j hj
    exact wordAddress_separate safe destinationSafe disjoint _ _
      (by change 16 + 8 * i < 4096; omega)
      (by change 16 + 8 * j < 4096; omega)
  have otherValue (base : BitVec 64) (safe : SlotSafe base)
      (disjoint : SlotsDisjoint base (state.getReg .x16)) (count : Nat) (bounded : count ≤ 256) :
      limbMemoryValue start (wordAddress base 16) count =
        limbMemoryValue state (wordAddress base 16) count := by
    apply limbMemoryValue_congr
    intro i hi
    rw [wordAddress_add]
    exact otherMemory base safe disjoint i (by omega)
  have startPC : start.pc = BitVec.ofNat 64 (4096 + 4 * 747) :=
    resetRow_pc _ clearPC
  have rowRun := run_rows leftCount rightCount start positive capacity startPC
    (resetRow_counter _) (by rw [registers .x19 (by simp)]; exact leftLength)
    (by rw [registers .x20 (by simp)]; exact rightLength)
    (by rw [registers .x17 (by simp)]; exact leftSafe)
    (by rw [registers .x18 (by simp)]; exact rightSafe)
    (by rw [registers .x16 (by simp)]; exact destinationSafe)
  have rowResult := rowsEnd_correct leftCount rightCount start fit (resetRow_counter _)
    (by rw [registers .x17 (by simp)]; exact leftSafe)
    (by rw [registers .x18 (by simp)]; exact rightSafe)
    (by rw [registers .x16 (by simp)]; exact destinationSafe)
    (by rw [registers .x17 (by simp), registers .x16 (by simp)]; exact leftDisjoint)
    (by rw [registers .x18 (by simp), registers .x16 (by simp)]; exact rightDisjoint)
    (by intro i hi
        rw [registers .x17 (by simp), otherMemory _ leftSafe leftDisjoint i (by omega)]
        exact leftDigits i hi)
    (by intro i hi
        rw [registers .x18 (by simp), otherMemory _ rightSafe rightDisjoint i (by omega)]
        exact rightDigits i hi)
    (by intro i hi
        rw [registers .x16 (by simp), resetRow_memory]
        exact zero i hi)
  refine ⟨(clearRun.thenDo (run_resetRow _ clearPC)).thenDo rowRun.1,
    rowRun.2.1, ?_, ?_, ?_, ?_⟩
  · intro reg member
    exact (rowsEnd_corePreserved rightCount leftCount start reg member).trans (registers reg member)
  · intro address outside
    rw [show (clearRowsEnd leftCount rightCount state).getMem address =
        start.getMem address from rowResult.frame address (by
          simpa only [registers .x16 (by simp)] using outside)]
    exact memory address outside
  · have value := rowResult.value
    rw [registers .x16 (by simp), registers .x17 (by simp), registers .x18 (by simp),
      otherValue _ leftSafe leftDisjoint leftCount (by omega),
      otherValue _ rightSafe rightDisjoint rightCount (by omega)] at value
    exact value
  · intro i hi
    have digit := rowResult.digits i hi
    rw [registers .x16 (by simp)] at digit
    exact digit

end HermiteSVP.RiscvCandidate.ProgramMul
