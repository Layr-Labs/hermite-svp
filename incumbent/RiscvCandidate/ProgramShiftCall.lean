import RiscvCandidate.ProgramShiftFinish
import RiscvCandidate.ProgramMemory
import RiscvCandidate.ProgramLayout

/-! A complete call to `shift_one`, including stack accesses and loop exit. -/

namespace HermiteSVP.RiscvCandidate.ProgramShift

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def loopEnd (state : State) (count : Nat) : State := iterate count (entryEnd state)

def preReturn (state : State) (count : Nat) : State :=
  finishEnd (exitEnd (loopEnd state count))

def shiftEnd (state : State) (count : Nat) : State := returnEnd (preReturn state count)

def shiftCycles (state : State) (count : Nat) : Nat :=
  12 + 12 * count + 1 + finishCycles (exitEnd (loopEnd state count)) + 8

theorem shiftCycles_bound (state : State) (count : Nat) :
    shiftCycles state count ≤ 27 + 12 * count := by
  have := finishCycles_bound (exitEnd (loopEnd state count))
  unfold shiftCycles
  omega

theorem limb_offset (base : BitVec 64) (i : Nat) :
    base + 16 + BitVec.ofNat 64 (8 * i) = limbAddress base i := by
  unfold limbAddress
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 16 + BitVec.ofNat 64 (8 * i) = _
  rw [← BitVec.ofNat_add]

theorem stack_separate (state : State)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48)
    (offset : Nat) (inside : offset < Program.integerBytes) (i : Fin 6) :
    wordAddress (state.getReg .x10) offset ≠
      frameBase state + BitVec.ofNat 64 (8 * i.val) := by
  exact wordAddress_separate slot stack disjoint offset (8 * i.val) inside (by omega)

theorem loopEnd_register_frame (state : State) (count : Nat) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
    (h10 : reg ≠ .x10) (h11 : reg ≠ .x11)
    (h18 : reg ≠ .x18) (h19 : reg ≠ .x19) :
    (loopEnd state count).getReg reg = (entryEnd state).getReg reg :=
  iterate_register_frame count (entryEnd state) reg h5 h6 h7 h10 h11 h18 h19

theorem loopEnd_index (state : State) (count : Nat) :
    (loopEnd state count).getReg .x18 = BitVec.ofNat 64 count := by
  rw [loopEnd, (iterate_counters count (entryEnd state)).1,
    (entryEnd_registers state).2.2.2.1]
  simp

theorem loopEnd_pointer (state : State) (count : Nat) :
    (loopEnd state count).getReg .x19 = limbAddress (state.getReg .x10) count := by
  rw [loopEnd, (iterate_counters count (entryEnd state)).2,
    (entryEnd_registers state).2.2.2.2, limb_offset]

theorem loopEnd_base (state : State) (count : Nat) :
    (loopEnd state count).getReg .x16 = state.getReg .x10 := by
  rw [loopEnd_register_frame state count .x16 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), (entryEnd_registers state).2.1]

theorem loopEnd_stack (state : State) (count : Nat) :
    (loopEnd state count).getReg .x2 = frameBase state := by
  rw [loopEnd_register_frame state count .x2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), (entryEnd_registers state).1]

theorem loopEnd_length (state : State) (count : Nat)
    (outside : ∀ i : Fin 6, state.getReg .x10 + 8 ≠
      frameBase state + BitVec.ofNat 64 (8 * i.val)) :
    (loopEnd state count).getReg .x17 = state.getMem (state.getReg .x10 + 8) := by
  rw [loopEnd_register_frame state count .x17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), entryEnd_length state outside]

theorem preReturn_stack (state : State) (count : Nat) :
    (preReturn state count).getReg .x2 = frameBase state := by
  rw [preReturn, finishEnd_register_frame _ .x2 (by decide) (by decide),
    exitEnd_registers, loopEnd_stack]

theorem run_shift (state : State) (count : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * Program.shift_oneIndex))
    (length : state.getMem (state.getReg .x10 + 8) = BitVec.ofNat 64 count)
    (room : count < 256)
    (slot : SlotSafe (state.getReg .x10))
    (stack : RegionSafe (frameBase state) 48)
    (disjoint : RegionsDisjoint (state.getReg .x10) Program.integerBytes
      (frameBase state) 48) :
    Runs Program.image state (shiftEnd state count)
      (shiftCycles state count) (shiftCycles state count) := by
  have stackAccess (i : Fin 6) :
      accessValid (frameBase state + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    wordAddress_access stack (8 * i.val) (by omega) (by omega)
  have headerAccess : accessValid (state.getReg .x10 + 8) 8 = true :=
    slotWord_access slot 1 (by decide)
  have headerOutside (i : Fin 6) :
      state.getReg .x10 + 8 ≠ frameBase state + BitVec.ofNat 64 (8 * i.val) :=
    stack_separate state slot stack disjoint 8 (by decide) i
  have countWord : (BitVec.ofNat 64 count).toNat = count := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have entryLength : (entryEnd state).getReg .x17 = BitVec.ofNat 64 count := by
    rw [entryEnd_length state headerOutside, length]
  have remaining : ((entryEnd state).getReg .x18).toNat + count ≤
      ((entryEnd state).getReg .x17).toNat := by
    rw [(entryEnd_registers state).2.2.2.1, entryLength, countWord]
    simp
  have entryPc : (entryEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 810) := by
    rw [entryEnd_pc, pc]
    rfl
  have entryRun := run_entry state pc stackAccess headerAccess
  have loopRun := run_iterate count (entryEnd state) entryPc remaining
    (fun i hi => by
      rw [(entryEnd_registers state).2.2.2.2, limb_offset]
      exact slotLimb_access slot i (by change i < 256; omega))
  have loopPc : (loopEnd state count).pc = BitVec.ofNat 64 (4096 + 4 * 810) := by
    rw [loopEnd, iterate_pc count (entryEnd state) remaining, entryPc]
  have loopLength : (loopEnd state count).getReg .x17 = BitVec.ofNat 64 count := by
    rw [loopEnd_length state count headerOutside, length]
  have finished : (loopEnd state count).getReg .x18 = (loopEnd state count).getReg .x17 := by
    rw [loopEnd_index, loopLength]
  have exitRun := run_exit (loopEnd state count) loopPc
  have exitPc : (exitEnd (loopEnd state count)).pc =
      BitVec.ofNat 64 (4096 + 4 * 822) := by
    rw [exitEnd_pc _ finished, loopPc]
    rfl
  have exitRoom : ((exitEnd (loopEnd state count)).getReg .x17).toNat < 256 := by
    rw [exitEnd_registers, loopLength, countWord]
    exact room
  have finishRun := run_finish (exitEnd (loopEnd state count)) exitPc exitRoom
    (by rw [exitEnd_registers, loopEnd_pointer]; exact slotLimb_access slot count room)
    (by rw [exitEnd_registers, loopEnd_base]; exact headerAccess)
  have returnPc : (preReturn state count).pc =
      BitVec.ofNat 64 (4096 + 4 * 828) := by
    rw [preReturn, finishEnd_pc _ exitRoom, exitPc]
    rfl
  have returnRun := run_return (preReturn state count) returnPc
    (fun i => by rw [preReturn_stack]; exact stackAccess i)
  exact (((entryRun.thenDo loopRun).thenDo exitRun).thenDo finishRun).thenDo returnRun

end HermiteSVP.RiscvCandidate.ProgramShift
