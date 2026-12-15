import Submission.Digit32Floor
import Submission.Digit32LoopMemory

namespace HermiteSVP.Lll.Digit32FloorShift
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory SignedMemory
open Digit32ShiftMemory Digit32ShiftMemory.Loop
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def digits (shift : Word) : List Word → Word → List Word × Word
  | [],carry => ([],carry)
  | w::ws,carry =>
    let tail := digits shift ws (leftCarry w carry shift)
    (leftOut w carry shift::tail.1,tail.2)

theorem digits_length (shift : Word) (ws : List Word) (carry : Word) :
    (digits shift ws carry).1.length=ws.length := by
  induction ws generalizing carry with
  | nil => rfl
  | cons w ws ih => simp only [digits,List.length_cons,ih]

theorem digits_spec (shift : Word) (small : shift.toNat≤31) (ws : List Word) (carry : Word)
    (valid : Digits ws) (carrySmall : carry.toNat<2^shift.toNat) :
    Digits (digits shift ws carry).1 ∧ (digits shift ws carry).2.toNat<2^shift.toNat ∧
      value (digits shift ws carry).1+base^ws.length*(digits shift ws carry).2.toNat=
        value ws*2^shift.toNat+carry.toNat := by
  induction ws generalizing carry with
  | nil => simpa [digits,value,Digits] using carrySmall
  | cons w ws ih =>
    have head := left_spec w carry shift small (valid w (by simp)) carrySmall
    have tail := ih (leftCarry w carry shift) (fun v h => valid v (by simp [h])) head.2.1
    simp only [digits]
    refine ⟨?_,tail.2.1,?_⟩
    · intro v h
      rcases List.mem_cons.mp h with h|h
      · subst v;exact head.1
      · exact tail.1 v h
    · have eq := Nat.mod_add_div (w.toNat*2^shift.toNat+carry.toNat) base
      rw [← head.2.2.1,← head.2.2.2] at eq
      simp only [value,List.length_cons,Nat.pow_succ]
      nlinarith [congrArg (fun x : Nat => base*x) tail.2.2]

def result (s : State) (count : Nat) : List Word × Word :=
  digits (s.getReg .x10) (s.readWords (s.getReg .x18) count) (s.getReg .x11)

theorem round_read (s : State) (count : Nat)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) (count+1)) :
    (round .left s).readWords ((round .left s).getReg .x18) count=s.readWords (s.getReg .x18+8) count := by
  rw [(round_pointers .left s).1,readWords_of_mem_eq _ _ (round_memory .left s)]
  change (s.setMem _ _).readWords (s.getReg .x18+8) count=_
  apply readWords_setMem_frame
  intro i hi
  have distinct := (apart 0 (by omega) (i+1) (by omega)).symm
  simpa only [Digit32Loop.next_address,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using distinct

theorem result_tail (s : State) (count : Nat)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) (count+1)) :
    result (round .left s) count=digits (s.getReg .x10) (s.readWords (s.getReg .x18+8) count)
      (leftCarry (s.getMem (s.getReg .x18)) (s.getReg .x11) (s.getReg .x10)) := by
  rw [result,round_read s count apart,round_register .left s .x10 (by simp),round_carry]
  rfl

theorem effect (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) count) :
    (repeatRounds .left count s).mem=(s.writeWords (s.getReg .x20) (result s count).1).mem ∧
    (repeatRounds .left count s).getReg .x11=(result s count).2 := by
  induction count generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ count ih =>
    have nextNoWrap : ((round .left s).getReg .x20).toNat+8*count≤2^64 := by
      rw [(round_pointers .left s).2.1]
      exact Digit32Loop.nowrap_tail _ count nowrap
    have nextApart : Digit32Loop.Separate ((round .left s).getReg .x20) ((round .left s).getReg .x18) count := by
      rw [(round_pointers .left s).2.1,(round_pointers .left s).1]
      exact Digit32Loop.Separate.tail _ _ count apart
    have tail := ih (round .left s) nextNoWrap nextApart
    rw [result_tail s count apart,(round_pointers .left s).2.1] at tail
    unfold result
    rw [MachineState.readWords_succ]
    constructor
    · rw [repeatRounds_succ,tail.1]
      exact Digit32Loop.writeWords_mem_eq _ _ (round_memory .left s) _ _
    · rw [repeatRounds_succ]
      exact tail.2

theorem array (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) count) :
    (repeatRounds .left count s).readWords (s.getReg .x20) count=(result s count).1 := by
  have length : (result s count).1.length=count := by rw [result,digits_length,readWords_length]
  have exact := readWords_of_write_effect s (repeatRounds .left count s) (s.getReg .x20)
    (result s count).1 (effect count s nowrap apart).1 (by simpa only [length] using nowrap)
  simpa only [length] using exact

theorem values (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) count)
    (small : (s.getReg .x10).toNat≤31) (valid : Digits (s.readWords (s.getReg .x18) count))
    (carrySmall : (s.getReg .x11).toNat<2^(s.getReg .x10).toNat) :
    Digits ((repeatRounds .left count s).readWords (s.getReg .x20) count) ∧
    ((repeatRounds .left count s).getReg .x11).toNat<2^(s.getReg .x10).toNat ∧
    value ((repeatRounds .left count s).readWords (s.getReg .x20) count)+
      base^count*((repeatRounds .left count s).getReg .x11).toNat=
      value (s.readWords (s.getReg .x18) count)*2^(s.getReg .x10).toNat+(s.getReg .x11).toNat := by
  rw [array count s nowrap apart,(effect count s nowrap apart).2]
  have spec := digits_spec (s.getReg .x10) small (s.readWords (s.getReg .x18) count) (s.getReg .x11) valid carrySmall
  exact ⟨spec.1,spec.2.1,by simpa only [result,readWords_length] using spec.2.2⟩

theorem fragment (whole : Image) (offset index : Nat) (atIndex : index=63 ∨ index=79)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?) :
    Fragment .left whole (offset+index) := by
  rcases atIndex with rfl|rfl
  · constructor
    · intro i hi;rw [Nat.add_assoc,placed (63+i) (by omega)];interval_cases i <;> rfl
    · intro j hj;rw [show offset+63+7+j=offset+(70+j) by omega,placed (70+j) (by omega)];interval_cases j <;> rfl
    · rw [show offset+63+10=offset+73 by omega,placed 73 (by decide)];rfl
  · constructor
    · intro i hi;rw [Nat.add_assoc,placed (79+i) (by omega)];interval_cases i <;> rfl
    · intro j hj;rw [show offset+79+7+j=offset+(86+j) by omega,placed (86+j) (by omega)];interval_cases j <;> rfl
    · rw [show offset+79+10=offset+89 by omega,placed 89 (by decide)];rfl

theorem run_at (whole : Image) (offset index : Nat) (atIndex : index=63 ∨ index=79)
    (bounded : offset+251<2^40) (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (count : Nat) (positive : 0<count) (countBound : count<2^64)
    (s : State) (counter : s.getReg .x21=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+index)))
    (access : Access .left whole regions (s.getReg .x18) (s.getReg .x20) count) (fuel : Nat) :
    execute whole (11*count+fuel) s regions=
      (execute whole fuel (repeatRounds .left count s) regions).charge (11*count) := by
  apply loop_at .left whole (offset+index) (by rcases atIndex with rfl|rfl <;> omega)
    (fragment whole offset index atIndex placed) regions count countBound s counter
  · simpa only [loopPC,show count≠0 by omega,ite_false] using pc
  · exact access

end HermiteSVP.Lll.Digit32FloorShift
