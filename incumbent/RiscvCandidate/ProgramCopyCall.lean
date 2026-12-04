import RiscvCandidate.ProgramCopy
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramMemory

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def copyPrologueInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x11 8, .SD .x10 .x5 0,
   .SD .x10 .x6 8, .ADDI .x10 .x10 16, .ADDI .x11 .x11 16,
   .BEQ .x6 .x0 28]

def copyPrologueState (state : State) (i : Nat) : State :=
  (copyPrologueInstructions.take i).foldl execInstrBr state

def copyPrologueEnd (state : State) : State := copyPrologueState state 7

theorem copyPrologueState_next (state : State) (i : Fin 7) :
    copyPrologueState state (i.val + 1) =
      execInstrBr (copyPrologueState state i.val)
        (copyPrologueInstructions[i.val]'(by simp [copyPrologueInstructions])) := by
  simp only [copyPrologueState,
    List.take_succ_eq_append_getElem
      (show i.val < copyPrologueInstructions.length by simp [copyPrologueInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem copyPrologueEnd_eq (state : State) :
    copyPrologueEnd state =
      execInstrBr (copyPrologueState state 6) (.BEQ .x6 .x0 28) :=
  copyPrologueState_next state ⟨6, by decide⟩

private theorem copyPrologue_code :
    ∀ i : Fin 7,
      (fastCode (520 + i.val)).bind decodeInstruction =
        some (.base (copyPrologueInstructions[i.val]'(by simp [copyPrologueInstructions]))) := by
  intro i
  fin_cases i <;> rfl

theorem copyPrologueState_pc (state : State) (i : Fin 7) :
    (copyPrologueState state i.val).pc =
      state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;>
    simp [copyPrologueState, copyPrologueInstructions, execInstrBr, MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

theorem run_copyPrologue (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 520))
    (sourceSign : accessValid (state.getReg .x11) 8 = true)
    (sourceLength : accessValid (state.getReg .x11 + 8) 8 = true)
    (destinationSign : accessValid (state.getReg .x10) 8 = true)
    (destinationLength : accessValid (state.getReg .x10 + 8) 8 = true) :
    Runs Program.image state (copyPrologueEnd state) 7 7 := by
  have trace (i : Fin 7) :
      ∃ instruction, fetch Program.image (copyPrologueState state i.val) = some instruction ∧
        ordinaryStep (copyPrologueState state i.val) instruction =
          some (copyPrologueState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (copyPrologueInstructions[i.val]'(by simp [copyPrologueInstructions])), ?_, ?_, ?_⟩
    · have here : (copyPrologueState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (520 + i.val)) := by
        rw [copyPrologueState_pc state i, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      exact fetch_fast Program.image _ (520 + i.val) _ (by omega) here
        (copyPrologue_code i)
    · rw [copyPrologueState_next state i]
      fin_cases i <;> try rfl
      · change (if accessValid (state.getReg .x11 + 0) 8 then some _ else none) = _
        exact if_pos (by simpa using sourceSign)
      · change (if accessValid (state.getReg .x11 + 8) 8 then some _ else none) = _
        exact if_pos sourceLength
      · change (if accessValid (state.getReg .x10 + 0) 8 then some _ else none) = _
        exact if_pos (by simpa using destinationSign)
      · change (if accessValid (state.getReg .x10 + 8) 8 then some _ else none) = _
        exact if_pos destinationLength
    · fin_cases i <;> rfl
  exact Runs.trace (copyPrologueState state) 7 1 (fun i hi => trace ⟨i, hi⟩)

theorem copyPrologueEnd_beforeBranch_register (state : State) (reg : Reg) :
    (copyPrologueEnd state).getReg reg = (copyPrologueState state 6).getReg reg := by
  rw [copyPrologueEnd_eq]
  exact beq_register _ _ _ _ _

theorem copyPrologueEnd_registers (state : State) :
    (copyPrologueEnd state).getReg .x10 = state.getReg .x10 + 16 ∧
      (copyPrologueEnd state).getReg .x11 = state.getReg .x11 + 16 ∧
      (copyPrologueEnd state).getReg .x6 = state.getMem (state.getReg .x11 + 8) := by
  simp only [copyPrologueEnd_beforeBranch_register]
  simp [copyPrologueState, copyPrologueInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, MachineState.getMem, signExtend12]

theorem copyPrologueEnd_preserves_register (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) :
    (copyPrologueEnd state).getReg reg = state.getReg reg := by
  rw [copyPrologueEnd_beforeBranch_register]
  simp [copyPrologueState, copyPrologueInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, h5, h6, h10, h11]

theorem copyPrologueEnd_pc (state : State) (count : Nat) (bounded : count ≤ 256)
    (length : state.getMem (state.getReg .x11 + 8) = BitVec.ofNat 64 count) :
    (copyPrologueEnd state).pc =
      if count = 0 then state.pc + 52 else state.pc + 28 := by
  have reg : (copyPrologueState state 6).getReg .x6 = BitVec.ofNat 64 count := by
    rw [← copyPrologueEnd_beforeBranch_register, (copyPrologueEnd_registers state).2.2,
      length]
  have position := copyPrologueState_pc state ⟨6, by decide⟩
  rw [copyPrologueEnd_eq]
  generalize copyPrologueState state 6 = before at *
  have zeroIff : BitVec.ofNat 64 count = 0#64 ↔ count = 0 := by
    constructor
    · intro h
      have numeric := congrArg BitVec.toNat h
      change count % 2 ^ 64 = 0 at numeric
      rwa [Nat.mod_eq_of_lt (by omega)] at numeric
    · rintro rfl
      rfl
  simp only [execInstrBr, reg, show before.getReg .x0 = 0#64 from rfl, beq_iff_eq,
    zeroIff]
  split <;> simp_all [MachineState.setPC, signExtend13, BitVec.add_assoc]

theorem copyPrologueEnd_memory (state : State) (address : BitVec 64) :
    (copyPrologueEnd state).getMem address =
      if address = state.getReg .x10 + 8 then state.getMem (state.getReg .x11 + 8)
      else if address = state.getReg .x10 then state.getMem (state.getReg .x11)
      else state.getMem address := by
  rw [copyPrologueEnd_eq, beq_memory]
  rw [copyPrologueState_next state ⟨5, by decide⟩]
  change (execInstrBr (copyPrologueState state 5) (.ADDI .x11 .x11 16)).getMem address = _
  simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  rw [copyPrologueState_next state ⟨4, by decide⟩]
  change (execInstrBr (copyPrologueState state 4) (.ADDI .x10 .x10 16)).getMem address = _
  simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  simp [copyPrologueState, copyPrologueInstructions, execInstrBr,
    MachineState.getMem, MachineState.setMem, MachineState.setPC,
    MachineState.getReg, MachineState.setReg, signExtend12]
  split_ifs <;> simp_all

attribute [irreducible] copyPrologueEnd copyPrologueState

theorem limb_offset (base : BitVec 64) (i : Nat) :
    (base + 16) + BitVec.ofNat 64 (8 * i) = limbAddress base i := by
  unfold limbAddress
  rw [BitVec.ofNat_add]
  change (base + 16#64) + BitVec.ofNat 64 (8 * i) =
    base + (16#64 + BitVec.ofNat 64 (8 * i))
  rw [BitVec.add_assoc]

def copyEnd (state : State) (count : Nat) : State :=
  execInstrBr (copyDigitsEnd (copyPrologueEnd state) count) (.JALR .x0 .x1 0)

/-- Complete callable copy routine, with the exact guards of all memory accesses. -/
theorem run_copy (state : State) (count : Nat) (bounded : count ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * Program.copyIndex))
    (length : state.getMem (state.getReg .x11 + 8) = BitVec.ofNat 64 count)
    (sourceSign : accessValid (state.getReg .x11) 8 = true)
    (sourceLength : accessValid (state.getReg .x11 + 8) 8 = true)
    (destinationSign : accessValid (state.getReg .x10) 8 = true)
    (destinationLength : accessValid (state.getReg .x10 + 8) 8 = true)
    (sourceDigits : ∀ i < count, accessValid (limbAddress (state.getReg .x11) i) 8 = true)
    (destinationDigits : ∀ i < count,
      accessValid (limbAddress (state.getReg .x10) i) 8 = true) :
    Runs Program.image state (copyEnd state count) (8 + 6 * count) (8 + 6 * count) := by
  have prologue := run_copyPrologue state pc sourceSign sourceLength
    destinationSign destinationLength
  have loopPC : 0 < count →
      (copyPrologueEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 527) := by
    intro positive
    rw [copyPrologueEnd_pc state count bounded length, if_neg (by omega), pc]
    rfl
  have loopCounter : (copyPrologueEnd state).getReg .x6 = BitVec.ofNat 64 count := by
    rw [(copyPrologueEnd_registers state).2.2, length]
  have loopSource : ∀ i < count, accessValid
      ((copyPrologueEnd state).getReg .x11 + BitVec.ofNat 64 (8 * i)) 8 = true := by
    intro i hi
    rw [(copyPrologueEnd_registers state).2.1, limb_offset]
    exact sourceDigits i hi
  have loopDestination : ∀ i < count, accessValid
      ((copyPrologueEnd state).getReg .x10 + BitVec.ofNat 64 (8 * i)) 8 = true := by
    intro i hi
    rw [(copyPrologueEnd_registers state).1, limb_offset]
    exact destinationDigits i hi
  have loop := run_copyDigits (copyPrologueEnd state) count bounded loopPC loopCounter
    loopSource loopDestination
  have returnPC : (copyDigitsEnd (copyPrologueEnd state) count).pc =
      BitVec.ofNat 64 (4096 + 4 * 533) := by
    rw [copyDigitsEnd_pc _ count bounded loopCounter,
      copyPrologueEnd_pc state count bounded length, pc]
    by_cases zero : count = 0 <;> simp [zero, Program.copyIndex]
  have fetched := fetch_fast Program.image (copyDigitsEnd (copyPrologueEnd state) count)
    533 (.base (.JALR .x0 .x1 0)) (by decide) returnPC (by rfl)
  have returnRun : Runs Program.image (copyDigitsEnd (copyPrologueEnd state) count)
      (copyEnd state count) 1 1 := Runs.ordinary fetched (by rfl)
  have composed := (prologue.thenDo loop).thenDo returnRun
  have cost : 7 + 6 * count + 1 = 8 + 6 * count := by omega
  simpa only [cost] using composed

theorem copyEnd_registers (state : State) (count : Nat) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) :
    (copyEnd state count).getReg reg = state.getReg reg := by
  have ignoreZero (s : State) (v : BitVec 64) : s.setReg .x0 v = s := rfl
  simp only [copyEnd, execInstrBr, MachineState.getReg_setPC, ignoreZero]
  rw [copyDigitsEnd_preserves_register _ count reg h5 h6 h10 h11,
    copyPrologueEnd_preserves_register state reg h5 h6 h10 h11]

theorem copyEnd_pc (state : State) (count : Nat) :
    (copyEnd state count).pc = state.getReg .x1 &&& ~~~(1 : BitVec 64) := by
  simp only [copyEnd, execInstrBr, MachineState.setPC]
  rw [copyDigitsEnd_preserves_register _ count .x1 (by decide) (by decide)
    (by decide) (by decide),
    copyPrologueEnd_preserves_register state .x1 (by decide) (by decide)
      (by decide) (by decide)]
  simp [signExtend12]

theorem copyEnd_memory (state : State) (count : Nat) (address : BitVec 64) :
    (copyEnd state count).getMem address =
      (copyDigitsEnd (copyPrologueEnd state) count).getMem address := by
  simp [copyEnd, execInstrBr]

attribute [irreducible] copyEnd

end HermiteSVP.RiscvCandidate.ProgramMemory
