import RiscvCandidate.ProgramLeafShiftDigit

namespace HermiteSVP.RiscvCandidate.LeafShift

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory
open ProgramDivSeed (wordSub)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def loopIndex (count : Nat) : Nat := if count=0 then 988 else 979

def SliceStored (state : State) (base : Word) (offset : Nat) (digits : List Nat) : Prop :=
  ∀ i : Fin digits.length, state.getMem (limbAddress base (offset+i.val)) =
    BitVec.ofNat 64 digits[i.val]

structure Position (state : State) (base : Word) (offset : Nat) (digits : List Nat) (carry : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*loopIndex digits.length)
  counter : state.getReg .x5 = BitVec.ofNat 64 digits.length
  pointer : state.getReg .x7 = wordAddress base (8*offset)
  carryWord : state.getReg .x6 = BitVec.ofNat 64 carry
  mask : state.getReg .x15 = 4294967295#64
  digitsStored : SliceStored state base offset digits

structure LoopResult (start finish : State) (base : Word) (offset : Nat)
    (digits : List Nat) (carry : Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*988)
  pointer : finish.getReg .x7 = wordAddress base (8*(offset+digits.length))
  carryWord : finish.getReg .x6 = BitVec.ofNat 64 (shiftLimbs digits carry).2
  lengthReg : finish.getReg .x9 = start.getReg .x9
  stored : SliceStored finish base offset (shiftLimbs digits carry).1
  stable : Stable start finish
  memory : ∀ address, (∀ i < digits.length, address ≠ limbAddress base (offset+i)) →
    finish.getMem address = start.getMem address

private theorem digit_address (base : Word) (offset : Nat) :
    wordAddress base (8*offset) + (16 : Word) = limbAddress base offset := by
  unfold wordAddress limbAddress
  change (base + BitVec.ofNat 64 (8*offset)) + BitVec.ofNat 64 16 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (8*offset) 16]

private theorem pointer_next (base : Word) (offset : Nat) :
    wordAddress base (8*offset) + (8 : Word) = wordAddress base (8*(offset+1)) := by
  simp only [wordAddress,BitVec.ofNat_add,Nat.mul_add,Nat.mul_one,BitVec.add_assoc]
  rfl

structure DigitAdvance (start next : State) (base : Word) (offset digit : Nat)
    (rest : List Nat) (carry : Nat) : Prop where
  run : Runs Program.image start next 9 9
  position : Position next base (offset+1) rest ((2*digit+carry)/limbBase)
  stored : next.getMem (limbAddress base offset) = BitVec.ofNat 64 ((2*digit+carry)%limbBase)
  stable : Stable start next
  lengthReg : next.getReg .x9 = start.getReg .x9
  memory : ∀ address, address ≠ limbAddress base offset → next.getMem address = start.getMem address

private theorem run_advance (state : State) (base : Word) (offset digit : Nat)
    (rest : List Nat) (carry : Nat) (capacity : offset+rest.length+1 ≤ 256)
    (slot : SlotSafe base) (valid : digit < limbBase) (small : carry < 2)
    (position : Position state base offset (digit::rest) carry) :
    DigitAdvance state (digitEnd state) base offset digit rest carry := by
  have pc : state.pc = BitVec.ofNat 64 (4096+4*979) := by simpa [loopIndex] using position.pc
  have counter : state.getReg .x5 = BitVec.ofNat 64 (rest.length+1) := position.counter
  have address : state.getReg .x7 + 16 = limbAddress base offset := by
    rw [position.pointer,digit_address]
  have access : accessValid (state.getReg .x7+16) 8 = true := by
    rw [address]
    exact slotLimb_access slot offset (by change offset<256; omega)
  have input : inputDigit state = BitVec.ofNat 64 digit := by
    rw [inputDigit,address]
    simpa using position.digitsStored ⟨0,by simp⟩
  have words := shiftWord_exact digit carry valid small
  have totalEq : totalWord state = (BitVec.ofNat 64 digit <<< (1:Nat)) + BitVec.ofNat 64 carry := by
    rw [totalWord,input,position.carryWord]
  have nextMemory (location : Word) (outside : location ≠ limbAddress base offset) :
      (digitEnd state).getMem location = state.getMem location := by
    rw [digit_memory,address,if_neg outside]
  have regs := digit_regs state
  refine ⟨digit_run state pc access, ?_, ?_, digit_stable state,
    digit_unchanged state .x9 (by decide) (by decide) (by decide) (by decide), nextMemory⟩
  · refine ⟨digit_pc state rest.length pc counter (by omega),?_,?_,?_,?_,?_⟩
    · rw [regs.1,counter]
      have decrement := wordSub (a := rest.length+1) (b := 1) (by omega) (by omega)
      exact decrement.trans (by rw [Nat.add_sub_cancel])
    · rw [regs.2.1,position.pointer,pointer_next]
    · rw [regs.2.2,totalEq]
      exact words.2
    · rw [digit_unchanged state .x15 (by decide) (by decide) (by decide) (by decide)]
      exact position.mask
    · intro i
      have apart : limbAddress base (offset+1+i.val) ≠ limbAddress base offset := by
        apply slotLimb_distinct slot
        · change offset+1+i.val<256
          have := i.isLt
          omega
        · change offset<256
          omega
        · omega
      rw [nextMemory _ apart]
      have prior := position.digitsStored ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩
      simpa only [Nat.add_assoc,Nat.add_comm 1 i.val,List.getElem_cons_succ] using prior
  · rw [digit_memory,address,if_pos rfl,position.mask,totalEq]
    exact words.1

theorem run_loop (state : State) (base : Word) (offset : Nat)
    (digits : List Nat) (carry : Nat) (capacity : offset+digits.length ≤ 256)
    (slot : SlotSafe base) (valid : ValidLimbs digits) (small : carry < 2)
    (position : Position state base offset digits carry) :
    ∃ finish, Runs Program.image state finish (9*digits.length) (9*digits.length) ∧
      LoopResult state finish base offset digits carry := by
  induction digits generalizing state offset carry with
  | nil =>
    refine ⟨state,Runs.zero _ _,position.pc,?_,position.carryWord,rfl,?_,
      Stable.refl _,fun _ _ => rfl⟩
    · simpa using position.pointer
    · intro ⟨i,hi⟩
      simp [shiftLimbs] at hi
  | cons digit rest ih =>
    let carryNext := (2*digit+carry)/limbBase
    have hDigit := valid digit (by simp)
    have smallNext : carryNext < 2 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0<limbBase)).mpr (by omega)
    have cap : offset+rest.length+1 ≤ 256 := capacity
    have first := run_advance state base offset digit rest carry cap slot hDigit small position
    obtain ⟨finish,run,result⟩ := ih (digitEnd state) (offset+1) carryNext (by omega)
      (fun d member => valid d (by simp [member])) smallNext first.position
    have count : 9 * (digit::rest).length = 9 + 9 * rest.length := by simp; omega
    refine ⟨finish,by rw [count]; exact first.run.thenDo run, result.pc, ?_, result.carryWord,
      result.lengthReg.trans first.lengthReg, ?_, first.stable.trans result.stable, ?_⟩
    · rw [result.pointer,show offset+1+rest.length=offset+(digit::rest).length from by simp; omega]
    · intro i
      rcases i with ⟨j,inside⟩
      cases j with
      | zero =>
        change finish.getMem (limbAddress base (offset+0)) = _
        rw [Nat.add_zero,result.memory]
        · exact first.stored
        · intro t ht
          exact slotLimb_distinct slot _ _ (by change offset<256; omega)
            (by change offset+1+t<256; omega) (by omega)
      | succ t =>
        have insideTail : t < (shiftLimbs rest carryNext).1.length := by
          simpa only [shiftLimbs,List.length_cons,Nat.succ_lt_succ_iff] using inside
        have stored := result.stored ⟨t,insideTail⟩
        change finish.getMem (limbAddress base (offset+Nat.succ t)) =
          BitVec.ofNat 64 (shiftLimbs rest carryNext).1[t]
        rw [show offset+Nat.succ t = offset+1+t by omega]
        exact stored
    · intro address outside
      have tailApart (j : Nat) (inside : j<rest.length) :
          address ≠ limbAddress base (offset+1+j) := by
        have apart := outside (j+1) (Nat.succ_lt_succ inside)
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using apart
      have firstApart : address ≠ limbAddress base offset := by simpa using outside 0 (by simp)
      exact (result.memory address tailApart).trans (first.memory address firstApart)

end HermiteSVP.RiscvCandidate.LeafShift
