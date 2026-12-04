import RiscvCandidate.Program
import RiscvCandidate.LimbShift
import RiscvCandidate.ProgramFast

/-!
Execution of the concrete image's in-place left shift by one bit.
The digit loop preserves all digits except the one it writes, and uses the
same five-instruction arithmetic block as `LimbShift.lean`.
-/

namespace HermiteSVP.RiscvCandidate.ProgramShift

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def digitInstructions : List Instr :=
  [.BGEU .x18 .x17 48, .LD .x5 .x19 0,
   .SLLI .x7 .x5 1, .ADD .x7 .x7 .x6, .SLLI .x10 .x7 32,
   .SRLI .x10 .x10 32, .SRLI .x11 .x7 32,
   .SD .x19 .x10 0, .ADDI .x6 .x11 0,
   .ADDI .x19 .x19 8, .ADDI .x18 .x18 1, .JAL .x0 (-44)]

def digitState (state : State) (i : Nat) : State :=
  (digitInstructions.take i).foldl execInstrBr state

def digitEnd (state : State) : State := digitState state 12

theorem digit_decodes (i : Fin 12) :
    (fastCode (810 + i.val)).bind decodeInstruction =
      (digitInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

private theorem digitState_next (state : State) (i : Fin 12) :
    digitState state (i.val + 1) =
      execInstrBr (digitState state i.val)
        (digitInstructions[i.val]'(by simp [digitInstructions])) := by
  simp only [digitState,
    List.take_succ_eq_append_getElem
      (show i.val < digitInstructions.length by simp [digitInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem digitState_pc (state : State) (i : Fin 12)
    (running : (state.getReg .x18).toNat < (state.getReg .x17).toNat) :
    (digitState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  have condition : (state.getReg .x18).ult (state.getReg .x17) = true := by
    simpa [BitVec.ult] using running
  fin_cases i <;>
    simp [digitState, digitInstructions, execInstrBr, condition,
      MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

theorem run_digit (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 810))
    (running : (state.getReg .x18).toNat < (state.getReg .x17).toNat)
    (access : accessValid (state.getReg .x19) 8 = true) :
    Runs Program.image state (digitEnd state) 12 12 := by
  have condition : (state.getReg .x18).ult (state.getReg .x17) = true := by
    simpa [BitVec.ult] using running
  have rawCondition : (state.regs .x18).ult (state.regs .x17) = true := condition
  have rawAccess : accessValid (state.regs .x19) 8 = true := access
  have trace (i : Fin 12) :
      ∃ instruction, fetch Program.image (digitState state i.val) = some instruction ∧
        ordinaryStep (digitState state i.val) instruction =
          some (digitState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (digitInstructions[i.val]'(by simp [digitInstructions])), ?_, ?_, ?_⟩
    · have here : (digitState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (810 + i.val)) := by
        rw [digitState_pc state i running, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_fast Program.image _ (810 + i.val) _ (by omega) here
      simpa [List.getElem?_eq_getElem
        (show i.val < digitInstructions.length by simp [digitInstructions])] using digit_decodes i
    · rw [digitState_next state i]
      fin_cases i <;> try rfl
      all_goals
        simp [digitState, digitInstructions, ordinaryStep, memoryArgumentsValid,
          memAccess, execInstrBr, rawCondition, MachineState.getReg, MachineState.setReg,
          MachineState.setPC, signExtend12, rawAccess]
    · fin_cases i <;> rfl
  exact Runs.trace (digitState state) 12 1 (fun i hi => trace ⟨i, hi⟩)

theorem digitEnd_registers (state : State) :
    let total := (state.getMem (state.getReg .x19) <<< 1) + state.getReg .x6
    (digitEnd state).getReg .x6 = total >>> 32 ∧
      (digitEnd state).getReg .x18 = state.getReg .x18 + 1 ∧
      (digitEnd state).getReg .x19 = state.getReg .x19 + 8 := by
  cases condition : (state.regs .x18).ult (state.regs .x17) <;>
    simp [digitEnd, digitState, digitInstructions, execInstrBr, condition,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, MachineState.getMem, signExtend12]

theorem digitEnd_register_frame (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
    (h10 : reg ≠ .x10) (h11 : reg ≠ .x11)
    (h18 : reg ≠ .x18) (h19 : reg ≠ .x19) :
    (digitEnd state).getReg reg = state.getReg reg := by
  cases condition : (state.regs .x18).ult (state.regs .x17) <;>
    simp [digitEnd, digitState, digitInstructions, execInstrBr, condition,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, signExtend12, h5, h6, h7, h10, h11, h18, h19]

theorem digitEnd_memory (state : State) (address : BitVec 64) :
    let total := (state.getMem (state.getReg .x19) <<< 1) + state.getReg .x6
    (digitEnd state).getMem address =
      if address = state.getReg .x19 then (total <<< 32) >>> 32
      else state.getMem address := by
  cases condition : (state.regs .x18).ult (state.regs .x17) <;>
    simp [digitEnd, digitState, digitInstructions, execInstrBr, condition,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, MachineState.getMem, signExtend12]

theorem digitEnd_pc (state : State)
    (running : (state.getReg .x18).toNat < (state.getReg .x17).toNat) :
    (digitEnd state).pc = state.pc := by
  have condition : (state.getReg .x18).ult (state.getReg .x17) = true := by
    simpa [BitVec.ult] using running
  simp [digitEnd, digitState, digitInstructions, execInstrBr, condition,
    MachineState.setPC, MachineState.setReg, signExtend21]
  simp only [BitVec.add_assoc]
  change state.pc + 0 = state.pc
  simp

theorem digitEnd_exact (state : State)
    (digit : (state.getMem (state.getReg .x19)).toNat < limbBase)
    (carry : (state.getReg .x6).toNat < 2) :
    let total := 2 * (state.getMem (state.getReg .x19)).toNat +
      (state.getReg .x6).toNat
    ((digitEnd state).getMem (state.getReg .x19)).toNat = total % limbBase ∧
      ((digitEnd state).getReg .x6).toNat = total / limbBase ∧
      ((digitEnd state).getReg .x6).toNat < 2 := by
  let loaded := state.setReg .x5 (state.getMem (state.getReg .x19))
  have hd : (loaded.getReg .x5).toNat < limbBase := by
    simpa [loaded, MachineState.getReg, MachineState.setReg] using digit
  have hc : (loaded.getReg .x6).toNat < 2 := by
    simpa [loaded, MachineState.getReg, MachineState.setReg] using carry
  obtain ⟨low, high⟩ := limbShiftEnd_exact loaded hd hc
  obtain ⟨lword, hword⟩ := limbShiftEnd_registers loaded
  rw [lword] at low
  rw [hword] at high
  dsimp [loaded, MachineState.getReg, MachineState.setReg] at low high
  dsimp
  rw [digitEnd_memory, if_pos rfl, (digitEnd_registers state).1]
  refine ⟨low, high, ?_⟩
  simp only [MachineState.getReg]
  rw [high]
  apply (Nat.div_lt_iff_lt_mul (show 0 < limbBase by decide)).mpr
  change (state.getMem (state.regs .x19)).toNat < limbBase at digit
  change (state.regs .x6).toNat < 2 at carry
  omega

def iterate : Nat → State → State
  | 0, state => state
  | count + 1, state => iterate count (digitEnd state)

private theorem pointer_succ (pointer : BitVec 64) (i : Nat) :
    pointer + 8 + BitVec.ofNat 64 (8 * i) =
      pointer + BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i) = _
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem iterate_register_frame (count : Nat) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
    (h10 : reg ≠ .x10) (h11 : reg ≠ .x11)
    (h18 : reg ≠ .x18) (h19 : reg ≠ .x19) :
    (iterate count state).getReg reg = state.getReg reg := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
      rw [iterate, ih, digitEnd_register_frame state reg h5 h6 h7 h10 h11 h18 h19]

theorem iterate_counters (count : Nat) (state : State) :
    (iterate count state).getReg .x18 = state.getReg .x18 + BitVec.ofNat 64 count ∧
      (iterate count state).getReg .x19 =
        state.getReg .x19 + BitVec.ofNat 64 (8 * count) := by
  induction count generalizing state with
  | zero => simp [iterate]
  | succ count ih =>
      obtain ⟨index, pointer⟩ := ih (digitEnd state)
      obtain ⟨_, firstIndex, firstPointer⟩ := digitEnd_registers state
      rw [firstIndex] at index
      rw [firstPointer] at pointer
      refine ⟨?_, ?_⟩
      · rw [iterate, index, BitVec.add_assoc]
        congr 1
        change BitVec.ofNat 64 1 + BitVec.ofNat 64 count = _
        rw [← BitVec.ofNat_add]
        congr 1
        omega
      · rw [iterate, pointer, pointer_succ]

theorem iterate_memory_frame (count : Nat) (state : State) (address : BitVec 64)
    (outside : ∀ i < count,
      address ≠ state.getReg .x19 + BitVec.ofNat 64 (8 * i)) :
    (iterate count state).getMem address = state.getMem address := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
      rw [iterate, ih, digitEnd_memory, if_neg]
      · simpa using outside 0 (by omega)
      · intro i hi
        rw [(digitEnd_registers state).2.2, pointer_succ]
        exact outside (i + 1) (by omega)

theorem run_iterate (count : Nat) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 810))
    (remaining : (state.getReg .x18).toNat + count ≤ (state.getReg .x17).toNat)
    (access : ∀ i < count,
      accessValid (state.getReg .x19 + BitVec.ofNat 64 (8 * i)) 8 = true) :
    Runs Program.image state (iterate count state) (12 * count) (12 * count) := by
  induction count generalizing state with
  | zero => exact Runs.zero _ _
  | succ count ih =>
      have running : (state.getReg .x18).toNat < (state.getReg .x17).toNat := by omega
      have first := run_digit state pc running (by simpa using access 0 (by omega))
      have counter : ((digitEnd state).getReg .x18).toNat =
          (state.getReg .x18).toNat + 1 := by
        have noWrap : (state.getReg .x18).toNat + (1 : BitVec 64).toNat < 2 ^ 64 := by
          have bound := (state.getReg .x17).isLt
          change (state.getReg .x18).toNat + 1 < 2 ^ 64
          omega
        rw [(digitEnd_registers state).2.1, BitVec.toNat_add_of_lt noWrap]
        rfl
      have limit : (digitEnd state).getReg .x17 = state.getReg .x17 :=
        digitEnd_register_frame state .x17 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
      have next := ih (digitEnd state) (by rw [digitEnd_pc state running]; exact pc)
        (by rw [counter, limit]; omega)
        (fun i hi => by
          rw [(digitEnd_registers state).2.2, pointer_succ]
          exact access (i + 1) (by omega))
      simpa only [iterate, Nat.mul_succ, Nat.add_comm] using first.thenDo next

def readDigits (state : State) (pointer : BitVec 64) : Nat → List Nat
  | 0 => []
  | count + 1 => (state.getMem pointer).toNat :: readDigits state (pointer + 8) count

theorem readDigits_congr (first second : State) (pointer : BitVec 64) (count : Nat)
    (cells : ∀ i < count, first.getMem (pointer + BitVec.ofNat 64 (8 * i)) =
      second.getMem (pointer + BitVec.ofNat 64 (8 * i))) :
    readDigits first pointer count = readDigits second pointer count := by
  induction count generalizing pointer with
  | zero => rfl
  | succ count ih =>
      simp only [readDigits]
      rw [show first.getMem pointer = second.getMem pointer by
        simpa using cells 0 (by omega)]
      rw [ih (pointer + 8) (fun i hi => by
        rw [pointer_succ]
        exact cells (i + 1) (by omega))]

/-- Every digit and the final carry agree with the unbounded integer shift.
The explicit distinctness premise excludes overlapping or wrapped cells. -/
theorem iterate_correct (count : Nat) (state : State)
    (carry : (state.getReg .x6).toNat < 2)
    (source : ∀ i < count,
      (state.getMem (state.getReg .x19 + BitVec.ofNat 64 (8 * i))).toNat < limbBase)
    (distinct : ∀ i < count, ∀ j < count, i ≠ j →
      state.getReg .x19 + BitVec.ofNat 64 (8 * i) ≠
        state.getReg .x19 + BitVec.ofNat 64 (8 * j)) :
    readDigits (iterate count state) (state.getReg .x19) count =
        (shiftLimbs (readDigits state (state.getReg .x19) count)
          (state.getReg .x6).toNat).1 ∧
      ((iterate count state).getReg .x6).toNat =
        (shiftLimbs (readDigits state (state.getReg .x19) count)
          (state.getReg .x6).toNat).2 := by
  induction count generalizing state with
  | zero => exact ⟨rfl, rfl⟩
  | succ count ih =>
      let next := digitEnd state
      have regs := digitEnd_registers state
      have sourceCell (i : Nat) (hi : i < count) :
          next.getMem (next.getReg .x19 + BitVec.ofNat 64 (8 * i)) =
            state.getMem (state.getReg .x19 + 8 + BitVec.ofNat 64 (8 * i)) := by
        rw [regs.2.2, digitEnd_memory, if_neg]
        rw [pointer_succ]
        simpa using distinct (i + 1) (by omega) 0 (by omega) (by omega)
      obtain ⟨low, high, carryNext⟩ := digitEnd_exact state
        (by simpa using source 0 (by omega)) carry
      obtain ⟨tailDigits, tailCarry⟩ := ih next carryNext
        (fun i hi => by rw [sourceCell i hi, pointer_succ]; exact source (i + 1) (by omega))
        (fun i hi j hj hij => by
          rw [regs.2.2, pointer_succ, pointer_succ]
          exact distinct (i + 1) (by omega) (j + 1) (by omega) (by omega))
      have firstCell :
          (iterate count next).getMem (state.getReg .x19) =
            next.getMem (state.getReg .x19) := by
        apply iterate_memory_frame
        intro i hi
        rw [regs.2.2, pointer_succ]
        simpa using distinct 0 (by omega) (i + 1) (by omega) (by omega)
      have tailRead :
          readDigits next (next.getReg .x19) count =
            readDigits state (state.getReg .x19 + 8) count := by
        rw [regs.2.2]
        apply readDigits_congr
        intro i hi
        simpa only [next, regs.2.2] using sourceCell i hi
      rw [tailRead, high] at tailDigits tailCarry
      refine ⟨?_, tailCarry⟩
      change readDigits (iterate count next) (state.getReg .x19) (count + 1) = _
      simp only [readDigits, shiftLimbs]
      rw [firstCell, low]
      congr 1
      simpa only [next, regs.2.2] using tailDigits

end HermiteSVP.RiscvCandidate.ProgramShift
