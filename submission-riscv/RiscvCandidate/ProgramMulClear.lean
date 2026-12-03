import RiscvCandidate.ProgramMulProduct
import RiscvCandidate.ProgramMemory
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout
set_option maxRecDepth 4096

def clearInstructions : List Instr :=
  [.SD .x5 .x0 0, .ADDI .x5 .x5 8, .ADDI .x6 .x6 (-1), .BNE .x6 .x0 (-12)]

def clearState (state : State) (i : Nat) : State :=
  (clearInstructions.take i).foldl execInstrBr state

def clearStep (state : State) : State := clearState state 4

theorem clear_decodes (i : Fin 4) :
    (fastCode (742 + i.val)).bind decodeInstruction =
      some (.base clearInstructions[i.val]) := by
  fin_cases i <;> rfl

theorem clearState_next (state : State) (i : Fin 4) :
    clearState state (i.val + 1) =
      execInstrBr (clearState state i.val) clearInstructions[i.val] := by
  simp only [clearState,
    List.take_succ_eq_append_getElem
      (show i.val < clearInstructions.length by simp [clearInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem clearState_pc (state : State) (i : Fin 4) :
    (clearState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;> simp [clearState, clearInstructions, execInstrBr,
    MachineState.setPC, BitVec.add_assoc]

theorem clearStep_memory (state : State) (address : BitVec 64) :
    (clearStep state).getMem address =
      if address = state.getReg .x5 then 0 else state.getMem address := by
  rw [show clearStep state = execInstrBr (clearState state 3) (.BNE .x6 .x0 (-12)) from
    clearState_next state ⟨3, by decide⟩, ProgramMemory.bne_memory]
  simp [clearState, clearInstructions, execInstrBr,
    MachineState.setReg, MachineState.getReg, MachineState.setMem, MachineState.getMem,
    MachineState.setPC, signExtend12]
  rfl

theorem clearStep_pointer (state : State) :
    (clearStep state).getReg .x5 = state.getReg .x5 + 8 := by
  rw [show clearStep state = execInstrBr (clearState state 3) (.BNE .x6 .x0 (-12)) from
    clearState_next state ⟨3, by decide⟩, ProgramMemory.bne_register]
  simp [clearState, clearInstructions, execInstrBr, MachineState.setMem,
    MachineState.setReg, MachineState.getReg, MachineState.setPC, signExtend12]

theorem clearStep_counter_raw (state : State) :
    (clearStep state).getReg .x6 = state.getReg .x6 + signExtend12 (-1) := by
  rw [show clearStep state = execInstrBr (clearState state 3) (.BNE .x6 .x0 (-12)) from
    clearState_next state ⟨3, by decide⟩, ProgramMemory.bne_register]
  simp [clearState, clearInstructions, execInstrBr, MachineState.setMem,
    MachineState.setReg, MachineState.getReg, MachineState.setPC]

theorem clearStep_counter (state : State) (count : Nat) (_bounded : count + 1 < 2^64)
    (counter : state.getReg .x6 = BitVec.ofNat 64 (count + 1)) :
    (clearStep state).getReg .x6 = BitVec.ofNat 64 count := by
  have advance : BitVec.ofNat 64 (count + 1) + signExtend12 (-1) = BitVec.ofNat 64 count := by
    rw [show signExtend12 (-1) = -(1 : BitVec 64) by decide,
      BitVec.ofNat_add, ← BitVec.sub_eq_add_neg]
    exact BitVec.add_sub_cancel _ (1#64)
  rw [clearStep_counter_raw, counter]
  exact advance

theorem clearStep_register_frame (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) :
    (clearStep state).getReg reg = state.getReg reg := by
  have branch (s : State) :
      (execInstrBr s (.BNE .x6 .x0 (-12))).getReg reg = s.getReg reg := by
    change (if s.getReg .x6 != s.getReg .x0 then
      s.setPC (s.pc + signExtend13 (-12)) else s.setPC (s.pc + 4)).getReg reg = _
    rw [apply_ite (fun t : State => t.getReg reg)]
    simp only [MachineState.getReg_setPC, ite_self]
  rw [show clearStep state = execInstrBr (clearState state 3) (.BNE .x6 .x0 (-12)) from
    clearState_next state ⟨3, by decide⟩, branch]
  simp [clearState, clearInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem, h5, h6]

theorem clearStep_pc_raw (state : State) :
    (clearStep state).pc = if state.getReg .x6 + signExtend12 (-1) = 0#64
      then state.pc + 16 else state.pc := by
  have branch (s : State) :
      (execInstrBr s (.BNE .x6 .x0 (-12))).pc =
        if s.getReg .x6 = 0#64 then s.pc + 4 else s.pc + signExtend13 (-12) := by
    by_cases zero : s.getReg .x6 = 0#64 <;>
      simp [execInstrBr, MachineState.setPC, show s.getReg .x0 = 0#64 from rfl, zero]
  have counter : (clearState state 3).getReg .x6 = state.getReg .x6 + signExtend12 (-1) := by
    simp [clearState, clearInstructions, execInstrBr,
      MachineState.setReg, MachineState.getReg, MachineState.setPC, MachineState.setMem]
  rw [show clearStep state = execInstrBr (clearState state 3) (.BNE .x6 .x0 (-12)) from
    clearState_next state ⟨3, by decide⟩, branch, counter, clearState_pc state ⟨3, by decide⟩]
  simp [BitVec.add_assoc, signExtend13]

theorem clearStep_pc (state : State) (count : Nat) (bounded : count + 1 < 2^64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 742))
    (counter : state.getReg .x6 = BitVec.ofNat 64 (count + 1)) :
    (clearStep state).pc = BitVec.ofNat 64
      (4096 + 4 * if count = 0 then 746 else 742) := by
  have advance : BitVec.ofNat 64 (count + 1) + signExtend12 (-1) = BitVec.ofNat 64 count := by
    rw [show signExtend12 (-1) = -(1 : BitVec 64) by decide,
      BitVec.ofNat_add, ← BitVec.sub_eq_add_neg]
    exact BitVec.add_sub_cancel _ (1#64)
  have isZero : (BitVec.ofNat 64 count = 0#64) ↔ count = 0 := by
    constructor
    · intro equal
      have equal := congrArg BitVec.toNat equal
      change count % 2^64 = 0 at equal
      simpa only [Nat.mod_eq_of_lt (by omega : count < 2^64)] using equal
    · rintro rfl
      rfl
  rw [clearStep_pc_raw, counter, advance]
  by_cases zero : count = 0 <;> simp [isZero, pc, zero]

theorem clearState_zero (state : State) : clearState state 0 = state := rfl

attribute [irreducible] clearState clearStep

theorem run_clearStep (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 742))
    (safe : accessValid (state.getReg .x5) 8 = true) :
    Runs Program.image state (clearStep state) 4 4 := by
  have trace (i : Fin 4) :
      ∃ instruction, fetch Program.image (clearState state i.val) = some instruction ∧
        ordinaryStep (clearState state i.val) instruction =
          some (clearState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    have fetch := fetch_fast Program.image (clearState state i.val) (742 + i.val)
      (.base clearInstructions[i.val]) (by have := i.isLt; omega)
      (by rw [clearState_pc, pc, ← BitVec.ofNat_add]; congr 1; omega)
      (clear_decodes i)
    have step : ordinaryStep (clearState state i.val) (.base clearInstructions[i.val]) =
        some (clearState state (i.val + 1)) := by
      rw [clearState_next]
      fin_cases i
      · rw [clearState_zero]
        change (if accessValid (state.getReg .x5 + signExtend12 0) 8 then
            some _ else none) = _
        apply if_pos
        simpa [signExtend12] using safe
      · rfl
      · rfl
      · rfl
    exact ⟨_, fetch, step, by fin_cases i <;> rfl⟩
  simpa only [clearState_zero, clearStep, Nat.one_mul] using
    Runs.trace (clearState state) 4 1 (fun i hi => trace ⟨i, hi⟩)

def clearEnd (count : Nat) (state : State) : State := clearStep^[count] state

theorem clearEnd_zero (state : State) : clearEnd 0 state = state := rfl
theorem clearEnd_succ (count : Nat) (state : State) :
    clearEnd (count + 1) state = clearEnd count (clearStep state) :=
  Function.iterate_succ_apply clearStep count state

theorem run_clear (count : Nat) (state : State) (base : BitVec 64)
    (positive : 0 < count) (bounded : count ≤ Program.limbCapacity)
    (safe : SlotSafe base)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 742))
    (pointer : state.getReg .x5 = wordAddress base 16)
    (counter : state.getReg .x6 = BitVec.ofNat 64 count) :
    Runs Program.image state (clearEnd count state) (4 * count) (4 * count) ∧
      (clearEnd count state).pc = BitVec.ofNat 64 (4096 + 4 * 746) ∧
      (∀ i < count, (clearEnd count state).getMem (wordAddress base (16 + 8 * i)) = 0) ∧
      (∀ address, (∀ i < count, address ≠ wordAddress base (16 + 8 * i)) →
        (clearEnd count state).getMem address = state.getMem address) := by
  have bound : count ≤ 256 := bounded
  let ready (remaining : Nat) (s : State) : Prop :=
    remaining ≤ count ∧
    s.pc = BitVec.ofNat 64 (4096 + 4 * if remaining = 0 then 746 else 742) ∧
    s.getReg .x5 = wordAddress base (16 + 8 * (count - remaining)) ∧
    s.getReg .x6 = BitVec.ofNat 64 remaining ∧
    (∀ i < count - remaining, s.getMem (wordAddress base (16 + 8 * i)) = 0) ∧
    (∀ address, (∀ i < count, address ≠ wordAddress base (16 + 8 * i)) →
      s.getMem address = state.getMem address)
  have one (remaining : Nat) (s : State) (initial : ready (remaining + 1) s) :
      Runs Program.image s (clearStep s) 4 4 ∧ ready remaining (clearStep s) := by
    obtain ⟨small, currentPc, currentPointer, currentCounter, cleared, frame⟩ := initial
    have entryPc : s.pc = BitVec.ofNat 64 (4096 + 4 * 742) := by simpa using currentPc
    refine ⟨run_clearStep s entryPc (by
      rw [currentPointer]
      exact slotLimb_access safe (count - (remaining + 1)) (by omega)),
      by omega, clearStep_pc s remaining (by omega) entryPc currentCounter, ?_,
      clearStep_counter s remaining (by omega) currentCounter, ?_, ?_⟩
    · rw [clearStep_pointer, currentPointer]
      change base + BitVec.ofNat 64 (16 + 8 * (count - (remaining + 1))) +
        BitVec.ofNat 64 8 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply congrArg (fun n => wordAddress base n)
      omega
    · intro i hi
      rw [clearStep_memory, currentPointer]
      by_cases last : i = count - (remaining + 1)
      · rw [last, if_pos rfl]
      · rw [if_neg (slotLimb_distinct safe i (count - (remaining + 1))
          (by omega) (by omega) last)]
        exact cleared i (by omega)
    · intro address outside
      rw [clearStep_memory, currentPointer, if_neg (outside (count - (remaining + 1)) (by omega))]
      exact frame address outside
  have initial : ready count state := by
    refine ⟨le_refl _, ?_, ?_, counter, ?_, fun _ _ => rfl⟩
    · simpa only [if_neg (by omega : count ≠ 0)] using pc
    · simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using pointer
    · intro i hi
      omega
  obtain ⟨run, _, exitPc, _, _, cleared, frame⟩ :=
    runs_counted_loop Program.image clearStep clearEnd clearEnd_zero clearEnd_succ
      4 4 ready one count state initial
  exact ⟨run, by simpa using exitPc, by simpa using cleared, frame⟩

theorem clearEnd_register_frame (count : Nat) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) :
    (clearEnd count state).getReg reg = state.getReg reg := by
  induction count generalizing state with
  | zero => rw [clearEnd_zero]
  | succ count ih =>
    rw [clearEnd_succ, ih]
    exact clearStep_register_frame state reg h5 h6

end HermiteSVP.RiscvCandidate.ProgramMul
