import RiscvCandidate.ProgramDivInplaceHeader

namespace HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory
open ProgramDivSeed (wordNat wordSub)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def loopIndex (n : Nat) : Nat := if n=0 then 970 else 958

def SliceStored (state : State) (base : Word) (offset : Nat) (digits : List Nat) : Prop :=
  ∀ i : Fin digits.length, state.getMem (limbAddress base (offset+i.val)) =
    BitVec.ofNat 64 digits[i.val]

structure Position (state : State) (remainder divisor : Word)
    (offset : Nat) (left right : List Nat) (borrow : Nat) : Prop where
  pc : state.pc = BitVec.ofNat 64 (4096+4*loopIndex left.length)
  counter : state.getReg .x6 = BitVec.ofNat 64 left.length
  remainderPointer : state.getReg .x7 = wordAddress remainder (8*offset)
  divisorPointer : state.getReg .x8 = wordAddress divisor (8*offset)
  borrowReg : state.getReg .x9 = BitVec.ofNat 64 borrow
  leftDigits : SliceStored state remainder offset left
  rightDigits : SliceStored state divisor offset right

structure LoopResult (start finish : State) (base : Word) (offset : Nat)
    (left right : List Nat) (borrow : Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*970)
  stored : SliceStored finish base offset (subLimbs left right borrow).1
  registers : Preserved start finish
  resultSlot : finish.getReg .x10 = start.getReg .x10
  frame : ∀ address, (∀ j < left.length, address ≠ limbAddress base (offset+j)) →
    finish.getMem address = start.getMem address

private theorem currentAddress (base : Word) (offset : Nat) :
    wordAddress base (8*offset) + (16 : Word) = limbAddress base offset := by
  unfold limbAddress wordAddress
  change (base + BitVec.ofNat 64 (8*offset)) + BitVec.ofNat 64 16 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (8*offset) 16]

private theorem nextPointer (base : Word) (offset : Nat) :
    wordAddress base (8*offset) + (8 : Word) = wordAddress base (8*(offset+1)) := by
  simp only [wordAddress, BitVec.ofNat_add, Nat.mul_add, Nat.mul_one, BitVec.add_assoc]
  rfl

private theorem cell_disjoint {left right : Word} (leftSafe : SlotSafe left)
    (rightSafe : SlotSafe right) (separate : SlotsDisjoint left right)
    (i j : Nat) (hi : i < 256) (hj : j < 256) :
    limbAddress left i ≠ limbAddress right j :=
  wordAddress_separate leftSafe rightSafe separate (16+8*i) (16+8*j)
    (by change 16+8*i<4096; omega) (by change 16+8*j<4096; omega)

structure PairAdvance (start next : State) (remainder divisor : Word) (offset : Nat)
    (a b : Nat) (left right : List Nat) (borrow : Nat) : Prop where
  run : Runs Program.image start next 12 12
  position : Position next remainder divisor (offset+1) left right (subLimb a b borrow).2
  head : next.getMem (limbAddress remainder offset) = BitVec.ofNat 64 (subLimb a b borrow).1
  registers : Preserved start next
  resultSlot : next.getReg .x10 = start.getReg .x10
  frame : ∀ address, address ≠ limbAddress remainder offset →
    next.getMem address = start.getMem address

private theorem run_advance (state : State) (remainder divisor : Word) (offset a b : Nat)
    (left right : List Nat) (borrow : Nat) (same : left.length = right.length)
    (capacity : offset+left.length+1 ≤ 256)
    (remainderSafe : SlotSafe remainder) (divisorSafe : SlotSafe divisor)
    (separate : SlotsDisjoint remainder divisor)
    (ha : a < limbBase) (hb : b < limbBase) (carry : borrow < 2)
    (position : Position state remainder divisor offset (a::left) (b::right) borrow) :
    PairAdvance state (pairedEnd state) remainder divisor offset a b left right borrow := by
  have pc : state.pc = BitVec.ofNat 64 (4096+4*958) := by simpa [loopIndex] using position.pc
  have tailCounter : state.getReg .x6 = BitVec.ofNat 64 (left.length+1) := position.counter
  have raddress : state.getReg .x7 + 16 = limbAddress remainder offset := by
    rw [position.remainderPointer,currentAddress]
  have daddress : state.getReg .x8 + 16 = limbAddress divisor offset := by
    rw [position.divisorPointer,currentAddress]
  have accessR : accessValid (state.getReg .x7 + 16) 8 = true := by
    rw [raddress]
    exact slotLimb_access remainderSafe offset (by change offset<256; omega)
  have accessD : accessValid (state.getReg .x8 + 16) 8 = true := by
    rw [daddress]
    exact slotLimb_access divisorSafe offset (by change offset<256; omega)
  have leftHead : leftWord state = BitVec.ofNat 64 a := by
    rw [leftWord,raddress]
    simpa using position.leftDigits ⟨0,by simp⟩
  have rightHead : rightWord state = BitVec.ofNat 64 b := by
    rw [rightWord,daddress]
    simpa using position.rightDigits ⟨0,by simp⟩
  have ha64 : (BitVec.ofNat 64 a).toNat = a := wordNat (by change a<2^32 at ha; omega)
  have hb64 : (BitVec.ofNat 64 b).toNat = b := wordNat (by change b<2^32 at hb; omega)
  have hc64 : (BitVec.ofNat 64 borrow).toNat = borrow := wordNat (by omega)
  obtain ⟨result, resultCarry⟩ := paired_exact state
    (by simpa only [leftHead,ha64] using ha) (by simpa only [rightHead,hb64] using hb)
    (by simpa only [position.borrowReg,hc64] using carry)
  rw [leftHead,rightHead,position.borrowReg,ha64,hb64,hc64] at result resultCarry
  have bounds := subLimb_correct a b borrow ha hb carry
  have resultWordEq : resultWord state = BitVec.ofNat 64 (subLimb a b borrow).1 := by
    apply BitVec.eq_of_toNat_eq
    rw [result,wordNat (by have h:=bounds.1; change _<2^32 at h; omega)]
  have resultCarryEq : resultBorrow state = BitVec.ofNat 64 (subLimb a b borrow).2 := by
    apply BitVec.eq_of_toNat_eq
    rw [resultCarry,wordNat (by have h:=bounds.2.1; omega)]
  have fields := paired_registers state
  have sameMemory (address : Word) (different : address ≠ limbAddress remainder offset) :
      (pairedEnd state).getMem address = state.getMem address := by
    rw [paired_memory,raddress,if_neg different]
  have nextCounter : (pairedEnd state).getReg .x6 = BitVec.ofNat 64 left.length := by
    rw [fields.2.2.1,tailCounter]
    have decrement := wordSub (a := left.length+1) (b := 1) (by omega) (by omega)
    exact decrement.trans (by rw [Nat.add_sub_cancel])
  refine ⟨run_paired state pc accessR accessD, ?_, ?_, fields.2.2.2.2.2.2, fields.2.2.2.2.1, sameMemory⟩
  · refine ⟨paired_pc state left.length pc tailCounter (by omega), nextCounter, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fields.1,position.remainderPointer,nextPointer]
    · rw [fields.2.1,position.divisorPointer,nextPointer]
    · rw [fields.2.2.2.2.2.1,resultCarryEq]
    · intro i
      have different : limbAddress remainder (offset+1+i.val) ≠ limbAddress remainder offset := by
        apply slotLimb_distinct remainderSafe
        · change offset + 1 + i.val < 256
          have := i.isLt
          omega
        · change offset < 256
          omega
        · omega
      rw [sameMemory _ different]
      have original := position.leftDigits ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩
      simpa only [Nat.add_assoc, Nat.add_comm 1 i.val, List.getElem_cons_succ] using original
    · intro i
      rw [sameMemory _ (cell_disjoint divisorSafe remainderSafe separate.symm _ _
        (by have := i.isLt; omega) (by omega))]
      have original := position.rightDigits ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩
      simpa only [Nat.add_assoc, Nat.add_comm 1 i.val, List.getElem_cons_succ] using original
  · rw [paired_memory,raddress,if_pos rfl,resultWordEq]

theorem run_loop (state : State) (remainder divisor : Word) (offset : Nat)
    (left right : List Nat) (borrow : Nat)
    (same : left.length = right.length) (capacity : offset + left.length ≤ 256)
    (remainderSafe : SlotSafe remainder) (divisorSafe : SlotSafe divisor)
    (separate : SlotsDisjoint remainder divisor)
    (validLeft : ValidLimbs left) (validRight : ValidLimbs right) (carry : borrow < 2)
    (position : Position state remainder divisor offset left right borrow) :
    ∃ finish, Runs Program.image state finish (12*left.length) (12*left.length) ∧
      LoopResult state finish remainder offset left right borrow := by
  induction left generalizing state offset right borrow with
  | nil =>
    refine ⟨state, Runs.zero _ _, ?_⟩
    exact ⟨position.pc, fun ⟨i,hi⟩ => by simp [subLimbs] at hi, Preserved.refl _, rfl, fun _ _ => rfl⟩
  | cons a left ih =>
    cases right with
    | nil => simp at same
    | cons b right =>
      have sameTail : left.length = right.length := by simpa using same
      have bothCapacity : offset + left.length + 1 ≤ 256 := by simpa [Nat.add_assoc] using capacity
      have ha := validLeft a (by simp)
      have hb := validRight b (by simp)
      have first := run_advance state remainder divisor offset a b left right borrow sameTail
        bothCapacity remainderSafe divisorSafe separate ha hb carry position
      let nextBorrow := (subLimb a b borrow).2
      have borrowBound : nextBorrow < 2 := (subLimb_correct a b borrow ha hb carry).2.1
      obtain ⟨finish, run, result⟩ := ih (pairedEnd state) (offset+1) right nextBorrow sameTail
        (by omega) (fun d m => validLeft d (by simp [m])) (fun d m => validRight d (by simp [m]))
        borrowBound first.position
      have steps : 12 * (a::left).length = 12 + 12 * left.length := by simp; omega
      refine ⟨finish, by rw [steps]; exact first.run.thenDo run,
        result.pc, ?_, first.registers.trans result.registers, result.resultSlot.trans first.resultSlot, ?_⟩
      · intro i
        rcases i with ⟨j,hj⟩
        cases j with
        | zero =>
          change finish.getMem (limbAddress remainder (offset+0)) = _
          rw [Nat.add_zero, result.frame]
          · exact first.head
          · intro t ht
            exact slotLimb_distinct remainderSafe _ _ (by change offset < 256; omega)
              (by change offset + 1 + t < 256; omega) (by omega)
        | succ t =>
          have htail : t < (subLimbs left right nextBorrow).1.length := by
            simpa only [subLimbs,List.headD_cons,List.tail_cons,List.length_cons,Nat.succ_lt_succ_iff]
              using hj
          have stored := result.stored ⟨t,htail⟩
          change finish.getMem (limbAddress remainder (offset+Nat.succ t)) =
            BitVec.ofNat 64 (subLimbs left right nextBorrow).1[t]
          rw [show offset+Nat.succ t = offset+1+t by omega]
          exact stored
      · intro address outside
        have later (j : Nat) (hj : j < left.length) :
            address ≠ limbAddress remainder (offset+1+j) := by
          have different := outside (j+1) (Nat.succ_lt_succ hj)
          simpa only [Nat.add_assoc,Nat.add_comm 1 j] using different
        have headDifferent : address ≠ limbAddress remainder offset := by
          simpa using outside 0 (by simp)
        exact (result.frame address later).trans (first.frame address headDifferent)

end HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace
