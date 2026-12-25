import Submission.Digit32LoopControl
import Submission.SignedMemory

namespace HermiteSVP.Lll.Digit32Loop
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory SignedMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def Separate (u v : Word) (count : Nat) : Prop :=
  ∀ i<count, ∀ j<count, u+BitVec.ofNat 64 (8*i)≠v+BitVec.ofNat 64 (8*j)

theorem next_address (base : Word) (i : Nat) :
    (base+8)+BitVec.ofNat 64 (8*i)=base+BitVec.ofNat 64 (8*(i+1)) := by
  have eq : 8+8*i=8*(i+1) := by omega
  simpa [BitVec.ofNat_add,BitVec.add_assoc] using congrArg (fun x => base+BitVec.ofNat 64 x) eq

theorem Separate.tail (u v : Word) (count : Nat) (apart : Separate u v (count+1)) :
    Separate (u+8) (v+8) count := by
  intro i hi j hj
  rw [next_address,next_address]
  exact apart (i+1) (by omega) (j+1) (by omega)

theorem word_apart (u : Word) (count : Nat) (nowrap : u.toNat+8*count≤2^64)
    (i j : Nat) (hi : i<count) (hj : j<count) (different : i≠j) :
    u+BitVec.ofNat 64 (8*i)≠u+BitVec.ofNat 64 (8*j) := by
  intro same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj u).1 same)
  have ibound : 8*i<2^64 := by omega
  have jbound : 8*j<2^64 := by omega
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ibound,Nat.mod_eq_of_lt jbound] at eq
  omega

theorem nowrap_tail (u : Word) (count : Nat) (nowrap : u.toNat+8*(count+1)≤2^64) :
    (u+8).toNat+8*count≤2^64 := by
  by_cases zero : count=0
  · subst count
    have wordBound := (u+8).isLt
    omega
  · have fit : u.toNat+8<2^64 := by omega
    rw [BitVec.toNat_add]
    change (u.toNat+8)%2^64+8*count≤2^64
    rw [Nat.mod_eq_of_lt fit]
    omega

theorem writeWords_mem_eq (s t : State) (same : s.mem=t.mem) (base : Word) (ws : List Word) :
    (s.writeWords base ws).mem=(t.writeWords base ws).mem := by
  induction ws generalizing s t base with
  | nil => exact same
  | cons w ws ih =>
    rw [MachineState.writeWords_cons,MachineState.writeWords_cons]
    apply ih
    simp only [MachineState.setMem,same]

theorem round_readU (kind : Kind) (s : State) (count : Nat)
    (nowrap : (s.getReg .x20).toNat+8*(count+1)≤2^64) :
    (round kind s).readWords ((round kind s).getReg .x20) count=
      s.readWords (s.getReg .x20+8) count := by
  rw [(round_pointers kind s).2.1,readWords_of_mem_eq _ _ (round_memory kind s)]
  apply readWords_setMem_frame
  intro i hi
  have distinct := word_apart (s.getReg .x20) (count+1) nowrap (i+1) 0 (by omega) (by omega) (by omega)
  simpa only [next_address,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using distinct

theorem round_readV (kind : Kind) (s : State) (count : Nat)
    (apart : Separate (s.getReg .x20) (s.getReg .x18) (count+1)) :
    (round kind s).readWords ((round kind s).getReg .x18) count=
      s.readWords (s.getReg .x18+8) count := by
  rw [(round_pointers kind s).1,readWords_of_mem_eq _ _ (round_memory kind s)]
  apply readWords_setMem_frame
  intro i hi
  have distinct := (apart 0 (by omega) (i+1) (by omega)).symm
  simpa only [next_address,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using distinct

theorem array_cons (kind : Kind) (q u v : Word) (us vs : List Word) (carryIn : Word) :
    kind.array q (u::us) (v::vs) carryIn=
      let tail := kind.array q us vs (kind.carry q u v carryIn)
      (kind.out q u v carryIn::tail.1,tail.2) := by cases kind <;> rfl

theorem array_length (kind : Kind) (q : Word) (us vs : List Word) (carryIn : Word)
    (sameLength : us.length=vs.length) :
    (kind.array q us vs carryIn).1.length=us.length := by
  induction us generalizing vs carryIn with
  | nil =>
    have empty : vs=[] := by simpa using sameLength.symm
    subst vs
    cases kind <;> rfl
  | cons u us ih =>
    cases vs with
    | nil => simp at sameLength
    | cons v vs =>
      have same : us.length=vs.length := by simpa using sameLength
      rw [array_cons]
      simp only [List.length_cons,ih vs (kind.carry q u v carryIn) same]

def result (kind : Kind) (s : State) (count : Nat) : List Word × Word :=
  kind.array (s.getReg .x10) (s.readWords (s.getReg .x20) count)
    (s.readWords (s.getReg .x18) count) (s.getReg .x11)

theorem result_length (kind : Kind) (s : State) (count : Nat) : (result kind s count).1.length=count := by
  rw [result,array_length _ _ _ _ _ (by simp [readWords_length]),readWords_length]

/-- The real repeated digit body implements the arbitrary-length list operation in memory. -/
theorem repeat_effect (kind : Kind) (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Separate (s.getReg .x20) (s.getReg .x18) count) :
    (repeatRounds kind count s).mem=(s.writeWords (s.getReg .x20) (result kind s count).1).mem ∧
    (repeatRounds kind count s).getReg .x11=(result kind s count).2 := by
  induction count generalizing s with
  | zero => cases kind <;> exact ⟨rfl,rfl⟩
  | succ count ih =>
    have nextNoWrap : ((round kind s).getReg .x20).toNat+8*count≤2^64 := by
      rw [(round_pointers kind s).2.1]
      exact nowrap_tail _ count nowrap
    have nextApart : Separate ((round kind s).getReg .x20) ((round kind s).getReg .x18) count := by
      rw [(round_pointers kind s).2.1,(round_pointers kind s).1]
      exact Separate.tail _ _ count apart
    have tail := ih (round kind s) nextNoWrap nextApart
    unfold result at tail
    rw [round_readU kind s count nowrap,round_readV kind s count apart,
      round_register kind s .x10 (by simp),round_carry,
      (round_pointers kind s).2.1] at tail
    unfold result
    rw [MachineState.readWords_succ,MachineState.readWords_succ,array_cons]
    constructor
    · rw [repeatRounds_succ,tail.1]
      exact writeWords_mem_eq _ _ (round_memory kind s) _ _
    · rw [repeatRounds_succ]
      exact tail.2

theorem repeat_frame (kind : Kind) (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Separate (s.getReg .x20) (s.getReg .x18) count)
    (address : Word) (outside : ∀ i<count,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)) :
    (repeatRounds kind count s).getMem address=s.getMem address := by
  have effect := (repeat_effect kind count s nowrap apart).1
  have stored := congrArg (fun m => m address) effect
  change (repeatRounds kind count s).getMem address=
    (s.writeWords (s.getReg .x20) (result kind s count).1).getMem address at stored
  rw [stored]
  apply writeWords_frame
  simpa only [result_length] using outside

theorem repeat_array (kind : Kind) (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Separate (s.getReg .x20) (s.getReg .x18) count) :
    (repeatRounds kind count s).readWords (s.getReg .x20) count=(result kind s count).1 := by
  have equation := readWords_of_write_effect s (repeatRounds kind count s) (s.getReg .x20)
    (result kind s count).1 (repeat_effect kind count s nowrap apart).1
    (by simpa only [result_length] using nowrap)
  simpa only [result_length] using equation

end HermiteSVP.Lll.Digit32Loop
