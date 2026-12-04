import RiscvCandidate.LimbArithmetic

/-!
# Executable scalar multiply-add over limb arrays

Each limb occupies an aligned 64-bit cell and has value below `2^32`. The loop
updates the destination array in place to `destination + scalar * source`,
propagates a carry, and stores the final carry in the next destination cell.
The program contains only ordinary RV64IM instructions; there are no calls to
external arithmetic. Its array length is a register input.
-/

namespace HermiteSVP.RiscvCandidate

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 4096

/-- The source pointer is `a2`, the destination pointer is `a4`, the number of
remaining limbs is `a5`, the scalar is `t0`, and the carry is `s1`. Registers
`t1`, `t2`, `s0`, `a0`, and `a1` are scratch registers. -/
def limbRowCode : List (BitVec 32) :=
  [0x02078e63, 0x00063303, 0x00073383, 0x02628433,
   0x00740433, 0x00940433, 0x02041513, 0x02055513,
   0x02045593, 0x00a73023, 0x00058493, 0x00860613,
   0x00870713, 0xfff78793, 0xfc0796e3, 0x00973023]

def limbRowBody : List Instr :=
  [.LD .x6 .x12 0, .LD .x7 .x14 0,
   .MUL .x8 .x5 .x6, .ADD .x8 .x8 .x7, .ADD .x8 .x8 .x9,
   .SLLI .x10 .x8 32, .SRLI .x10 .x10 32, .SRLI .x11 .x8 32,
   .SD .x14 .x10 0, .ADDI .x9 .x11 0, .ADDI .x12 .x12 8,
   .ADDI .x14 .x14 8, .ADDI .x15 .x15 (-1), .BNE .x15 .x0 (-52)]

def limbRowInstructions : List Instr :=
  [.BEQ .x15 .x0 60] ++ limbRowBody ++ [.SD .x14 .x9 0]

theorem limbRowCode_decodes (i : Fin 16) :
    (limbRowCode[i.val]?).bind decodeInstruction =
      (limbRowInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

def limbRowBodyState (state : State) (index : Nat) : State :=
  (limbRowBody.take index).foldl execInstrBr state

def limbRowBodyEnd (state : State) : State := limbRowBodyState state 14

private theorem limbRowBodyState_next (state : State) (i : Fin 14) :
    limbRowBodyState state (i.val + 1) =
      execInstrBr (limbRowBodyState state i.val)
        (limbRowBody[i.val]'(by simp [limbRowBody])) := by
  simp only [limbRowBodyState,
    List.take_succ_eq_append_getElem (show i.val < limbRowBody.length by simp [limbRowBody]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem limbRowBodyEnd_eq (state : State) :
    limbRowBodyEnd state =
      execInstrBr (limbRowBodyState state 13) (.BNE .x15 .x0 (-52)) :=
  limbRowBodyState_next state ⟨13, by decide⟩

private theorem pricedTrace (image : Image) (states : Nat → State)
    (prices : Nat → Nat) (count : Nat)
    (trace : ∀ i < count, ∃ instruction,
      fetch image (states i) = some instruction ∧
      ordinaryStep (states i) instruction = some (states (i + 1)) ∧
      instructionCycles instruction = prices i) :
    Runs image (states 0) (states count) count
      (∑ i ∈ Finset.range count, prices i) := by
  induction count with
  | zero => simpa using Runs.zero image (states 0)
  | succ count ih =>
      have initial := ih (fun i hi => trace i (by omega))
      obtain ⟨instruction, fetched, stepped, price⟩ := trace count (by omega)
      have last : Runs image (states count) (states (count + 1)) 1 (prices count) := by
        rw [← price]
        exact Runs.ordinary fetched stepped
      simpa [Finset.sum_range_succ] using initial.thenDo last

private theorem limbRowBodyState_pc (state : State) (i : Fin 14) :
    (limbRowBodyState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;>
    simp [limbRowBodyState, limbRowBody, execInstrBr, MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

private theorem limbRowBodyState_step (state : State) (i : Fin 14)
    (source : accessValid (state.getReg .x12) 8 = true)
    (destination : accessValid (state.getReg .x14) 8 = true) :
    ordinaryStep (limbRowBodyState state i.val)
      (.base (limbRowBody[i.val]'(by simp [limbRowBody]))) =
        some (limbRowBodyState state (i.val + 1)) := by
  rw [limbRowBodyState_next state i]
  fin_cases i <;> try rfl
  · change (if accessValid (state.getReg .x12 + 0) 8 then some _ else none) = _
    exact if_pos (by simpa using source)
  · change (if accessValid (state.getReg .x14 + 0) 8 then some _ else none) = _
    exact if_pos (by simpa using destination)
  · change (if accessValid (state.getReg .x14 + 0) 8 then some _ else none) = _
    exact if_pos (by simpa using destination)

/-- A complete digit iteration, including its actual conditional back edge.
The two memory premises are the checks made by this iteration's loads/store. -/
theorem run_limbRowBody (image : Image) (state : State) (start : Nat)
    (bounded : start + 16 < 2 ^ 40)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * (start + 1)))
    (code : ∀ i : Fin 16, image.code[start + i.val]? = limbRowCode[i.val]?)
    (source : accessValid (state.getReg .x12) 8 = true)
    (destination : accessValid (state.getReg .x14) 8 = true) :
    Runs image state (limbRowBodyEnd state) 14 17 := by
  have rows (i : Fin 16) :
      (image.code[start + i.val]?).bind decodeInstruction =
        (limbRowInstructions[i.val]?).map Instruction.base := by
    rw [code i, limbRowCode_decodes]
  have trace (index : Fin 14) :
      ∃ instruction, fetch image (limbRowBodyState state index.val) = some instruction ∧
        ordinaryStep (limbRowBodyState state index.val) instruction =
          some (limbRowBodyState state (index.val + 1)) ∧
        instructionCycles instruction = if index.val = 2 then 4 else 1 := by
    refine ⟨.base (limbRowBody[index.val]'(by simp [limbRowBody])), ?_,
      limbRowBodyState_step state index source destination, ?_⟩
    · have here : (limbRowBodyState state index.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (start + (index.val + 1))) := by
        rw [limbRowBodyState_pc state index, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_of_code image _ (start + (index.val + 1)) _ (by omega) here
      have row := rows ⟨index.val + 1, by omega⟩
      fin_cases index <;> simpa [limbRowInstructions, limbRowBody] using row
    · fin_cases index <;> rfl
  have result := pricedTrace image (limbRowBodyState state)
    (fun i => if i = 2 then 4 else 1) 14 (fun i hi => trace ⟨i, hi⟩)
  norm_num [Finset.sum_range_succ] at result
  exact result

def limbRowTotal (state : State) : BitVec 64 :=
  state.getReg .x5 * state.getMem (state.getReg .x12) +
    state.getMem (state.getReg .x14) + state.getReg .x9

private theorem bne_register (state : State) (reg : Reg) :
    (execInstrBr state (.BNE .x15 .x0 (-52))).getReg reg = state.getReg reg := by
  change (if state.getReg .x15 != state.getReg .x0 then
    state.setPC (state.pc + signExtend13 (-52)) else state.setPC (state.pc + 4)).getReg reg = _
  rw [apply_ite (fun s : State => s.getReg reg)]
  simp only [MachineState.getReg_setPC, ite_self]

private theorem bne_memory (state : State) (address : BitVec 64) :
    (execInstrBr state (.BNE .x15 .x0 (-52))).getMem address = state.getMem address := by
  change (if state.getReg .x15 != state.getReg .x0 then
    state.setPC (state.pc + signExtend13 (-52)) else state.setPC (state.pc + 4)).getMem address = _
  rw [apply_ite (fun s : State => s.getMem address)]
  simp only [MachineState.getMem_setPC, ite_self]

private theorem bne_pc (state : State) :
    (execInstrBr state (.BNE .x15 .x0 (-52))).pc =
      if state.getReg .x15 ≠ 0#64 then state.pc + (-52) else state.pc + 4 := by
  by_cases zero : state.regs .x15 = 0#64 <;>
    simp [execInstrBr, MachineState.getReg, MachineState.setPC, signExtend13, zero]

theorem limbRowBodyEnd_beforeBranch_register (state : State) (reg : Reg) :
    (limbRowBodyEnd state).getReg reg =
      (limbRowBodyState state 13).getReg reg := by
  exact (congrArg (fun s : State => s.getReg reg) (limbRowBodyEnd_eq state)).trans
    (bne_register (limbRowBodyState state 13) reg)

theorem limbRowBodyEnd_registers (state : State) :
    (limbRowBodyEnd state).getReg .x5 = state.getReg .x5 ∧
    (limbRowBodyEnd state).getReg .x9 = limbRowTotal state >>> 32 ∧
    (limbRowBodyEnd state).getReg .x12 = state.getReg .x12 + 8 ∧
    (limbRowBodyEnd state).getReg .x14 = state.getReg .x14 + 8 ∧
    (limbRowBodyEnd state).getReg .x15 = state.getReg .x15 + (-1) := by
  refine ⟨(limbRowBodyEnd_beforeBranch_register state .x5).trans rfl, ?_,
    (limbRowBodyEnd_beforeBranch_register state .x12).trans rfl,
    (limbRowBodyEnd_beforeBranch_register state .x14).trans rfl,
    (limbRowBodyEnd_beforeBranch_register state .x15).trans rfl⟩
  apply (limbRowBodyEnd_beforeBranch_register state .x9).trans
  change ((state.getReg .x5 * state.getMem (state.getReg .x12 + 0) +
      state.getMem (state.getReg .x14 + 0) + state.getReg .x9) >>> 32) + 0 = _
  simp [limbRowTotal]

theorem limbRowBodyEnd_memory (state : State) (address : BitVec 64) :
    (limbRowBodyEnd state).getMem address =
      if address = state.getReg .x14 then
        (limbRowTotal state <<< 32) >>> 32
      else state.getMem address := by
  have branch : (limbRowBodyEnd state).getMem address =
      (limbRowBodyState state 13).getMem address := by
    exact (congrArg (fun s : State => s.getMem address) (limbRowBodyEnd_eq state)).trans
      (bne_memory (limbRowBodyState state 13) address)
  rw [branch]
  change (if address == state.getReg .x14 + 0 then
    ((state.getReg .x5 * state.getMem (state.getReg .x12 + 0) +
      state.getMem (state.getReg .x14 + 0) + state.getReg .x9) <<< 32) >>> 32
    else state.getMem address) = _
  simp [limbRowTotal]

theorem limbRowBodyEnd_exact (state : State)
    (scalar : (state.getReg .x5).toNat < limbBase)
    (source : (state.getMem (state.getReg .x12)).toNat < limbBase)
    (destination : (state.getMem (state.getReg .x14)).toNat < limbBase)
    (carry : (state.getReg .x9).toNat < limbBase) :
    let total := (state.getReg .x5).toNat * (state.getMem (state.getReg .x12)).toNat +
      (state.getMem (state.getReg .x14)).toNat + (state.getReg .x9).toNat
    ((limbRowBodyEnd state).getMem (state.getReg .x14)).toNat = total % limbBase ∧
      ((limbRowBodyEnd state).getReg .x9).toNat = total / limbBase ∧
      ((limbRowBodyEnd state).getReg .x9).toNat < limbBase := by
  dsimp
  have total := mulAdd32_word_exact (state.getReg .x5)
    (state.getMem (state.getReg .x12)) (state.getMem (state.getReg .x14))
    (state.getReg .x9) scalar source destination carry
  obtain ⟨_, carryBound, _⟩ := mulAdd32_split _ _ _ _ scalar source destination carry
  rw [limbRowBodyEnd_memory, if_pos rfl, (limbRowBodyEnd_registers state).2.1,
    lowLimb32_toNat, highLimb32_toNat]
  change (limbRowTotal state).toNat % limbBase = _ ∧
    (limbRowTotal state).toNat / limbBase = _ ∧
      (limbRowTotal state).toNat / limbBase < limbBase
  simpa [limbRowTotal, total] using carryBound

private theorem word_count_decrement (count : Nat) :
    BitVec.ofNat 64 (count + 1) + (-1) = BitVec.ofNat 64 count := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  simp

theorem word_count_zero (count : Nat) (bounded : count < 2 ^ 64) :
    BitVec.ofNat 64 count = 0#64 ↔ count = 0 := by
  constructor
  · intro equal
    have value := congrArg BitVec.toNat equal
    change count % 2 ^ 64 = 0 at value
    rw [Nat.mod_eq_of_lt bounded] at value
    exact value
  · rintro rfl
    rfl

theorem limbRowBodyEnd_count (state : State) (count : Nat)
    (counter : state.getReg .x15 = BitVec.ofNat 64 (count + 1)) :
    (limbRowBodyEnd state).getReg .x15 = BitVec.ofNat 64 count := by
  rw [(limbRowBodyEnd_registers state).2.2.2.2, counter, word_count_decrement]

theorem limbRowBodyEnd_pc (state : State) (count : Nat)
    (bounded : count < 2 ^ 64)
    (counter : state.getReg .x15 = BitVec.ofNat 64 (count + 1)) :
    (limbRowBodyEnd state).pc =
      if count = 0 then state.pc + 56 else state.pc := by
  have before : (limbRowBodyState state 13).getReg .x15 = BitVec.ofNat 64 count := by
    exact (limbRowBodyEnd_beforeBranch_register state .x15).symm.trans
      (limbRowBodyEnd_count state count counter)
  have programCounter := (congrArg MachineState.pc (limbRowBodyEnd_eq state)).trans
    (bne_pc (limbRowBodyState state 13))
  rw [programCounter, before]
  simp only [ne_eq, word_count_zero count bounded]
  rw [limbRowBodyState_pc state ⟨13, by decide⟩]
  by_cases zero : count = 0 <;> simp [zero, BitVec.add_assoc]

def limbRowIterate (count : Nat) (state : State) : State :=
  limbRowBodyEnd^[count] state

theorem limbRowIterate_zero (state : State) : limbRowIterate 0 state = state := rfl

theorem limbRowIterate_succ (count : Nat) (state : State) :
    limbRowIterate (count + 1) state = limbRowIterate count (limbRowBodyEnd state) :=
  Function.iterate_succ_apply limbRowBodyEnd count state

theorem limb_pointer_succ (pointer : BitVec 64) (i : Nat) :
    pointer + 8 + BitVec.ofNat 64 (8 * i) =
      pointer + BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i) = _
  rw [← BitVec.ofNat_add]
  congr 1
  omega

end HermiteSVP.RiscvCandidate
