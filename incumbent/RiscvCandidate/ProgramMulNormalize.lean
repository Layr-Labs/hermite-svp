import RiscvCandidate.ProgramMulStored
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize
set_option maxRecDepth 4096

def normalizeCallFirst (state : State) : State := execInstrBr state (.ADDI .x10 .x16 0)
def normalizeCallEnd (state : State) : State :=
  execInstrBr (normalizeCallFirst state) (.JAL .x1 (-892))

theorem normalizeCall_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 774)) :
    (normalizeCallEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 552) := by
  simp [normalizeCallEnd, normalizeCallFirst, execInstrBr, MachineState.setPC,
    signExtend21, pc]

theorem normalizeCall_return (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 774)) :
    (normalizeCallEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 776) := by
  simp [normalizeCallEnd, normalizeCallFirst, execInstrBr, MachineState.setPC,
    MachineState.setReg, MachineState.getReg, pc]

theorem normalizeCall_destination (state : State) :
    (normalizeCallEnd state).getReg .x10 = state.getReg .x16 := by
  simp [normalizeCallEnd, normalizeCallFirst, execInstrBr, MachineState.setPC,
    MachineState.setReg, MachineState.getReg, signExtend12]

theorem normalizeCall_memory (state : State) (address : BitVec 64) :
    (normalizeCallEnd state).getMem address = state.getMem address := rfl

theorem normalizeCall_register_frame (state : State) (reg : Reg)
    (h1 : reg ≠ .x1) (h10 : reg ≠ .x10) :
    (normalizeCallEnd state).getReg reg = state.getReg reg := by
  simp [normalizeCallEnd, normalizeCallFirst, execInstrBr, MachineState.setPC,
    MachineState.setReg, MachineState.getReg, h1, h10]

theorem run_normalizeCall (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 774)) :
    Runs Program.image state (normalizeCallEnd state) 2 2 := by
  have first : Runs Program.image state (normalizeCallFirst state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image state 774 (.base (.ADDI .x10 .x16 0))
      (by decide) pc (by rfl)) (by rfl)
  have second : Runs Program.image (normalizeCallFirst state) (normalizeCallEnd state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image (normalizeCallFirst state) 775
      (.base (.JAL .x1 (-892))) (by decide)
      (by simp [normalizeCallFirst, execInstrBr, MachineState.setPC, pc]) (by rfl)) (by rfl)
  exact first.thenDo second

def normalizeReturnEnd (state : State) : State := execInstrBr state (.JAL .x0 12)

theorem normalizeReturn_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 776)) :
    (normalizeReturnEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 779) := by
  simp [normalizeReturnEnd, execInstrBr, MachineState.setPC, signExtend21, pc]

theorem normalizeReturn_memory (state : State) (address : BitVec 64) :
    (normalizeReturnEnd state).getMem address = state.getMem address := rfl

theorem normalizeReturn_registers (state : State) (reg : Reg) :
    (normalizeReturnEnd state).getReg reg = state.getReg reg := by
  cases reg <;> rfl

theorem run_normalizeReturn (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 776)) :
    Runs Program.image state (normalizeReturnEnd state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 776 (.base (.JAL .x0 12))
    (by decide) pc (by rfl)) (by rfl)

def NormalizedProduct (start finish : State) (negative : Bool) (digits : List Nat) : Prop :=
  (∃ outSign outDigits, Stores finish (start.getReg .x16) outSign outDigits ∧
    signedLimbValue outSign outDigits = signedLimbValue negative digits ∧
    outDigits.length ≤ digits.length) ∧
  finish.pc = BitVec.ofNat 64 (4096 + 4 * 779) ∧
  (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
    finish.getReg reg = start.getReg reg) ∧
  (∀ address, address ≠ start.getReg .x16 → address ≠ start.getReg .x16 + 8 →
    finish.getMem address = start.getMem address)

/-- Call the actual canonicalizer and take the image's jump to the multiplication
epilogue. Only the two destination headers can change in this phase. -/
theorem run_normalizedProduct (state : State) (negative : Bool) (digits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 774))
    (slot : SlotSafe (state.getReg .x16))
    (raw : RawStores state (state.getReg .x16) negative digits) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 8 * digits.length + 10 ∧ NormalizedProduct state finish negative digits := by
  have transferred : RawStores (normalizeCallEnd state) ((normalizeCallEnd state).getReg .x10)
      negative digits := by
    simpa only [RawStores, normalizeCall_destination, normalizeCall_memory] using raw
  obtain ⟨middle, steps, normalRun, budget, result⟩ := run_normalize (normalizeCallEnd state)
    negative digits (normalizeCall_pc state pc) transferred
    (by rw [normalizeCall_destination]; exact slot)
  have middlePC : middle.pc = BitVec.ofNat 64 (4096 + 4 * 776) := by
    rw [result.2.2.2, normalizeCall_return state pc]
    rfl
  refine ⟨normalizeReturnEnd middle, 2 + steps + 1,
    ((run_normalizeCall state pc).thenDo normalRun).thenDo (run_normalizeReturn middle middlePC),
    by omega, ?_, normalizeReturn_pc middle middlePC, ?_, ?_⟩
  · obtain ⟨outSign, outDigits, canonical, value, length⟩ := result.1
    exact ⟨outSign, outDigits, by
      simpa only [Stores, normalizeCall_destination, normalizeReturn_memory] using canonical,
      value, length⟩
  · intro reg h1 h5 h6 h7 h10
    rw [normalizeReturn_registers, result.2.1 reg h5 h6 h7,
      normalizeCall_register_frame state reg h1 h10]
  · intro address h0 h8
    rw [normalizeReturn_memory, result.2.2.1 address
      (by simpa only [normalizeCall_destination] using h0)
      (by rw [normalizeCall_destination]; exact h8), normalizeCall_memory]

end HermiteSVP.RiscvCandidate.ProgramMul
