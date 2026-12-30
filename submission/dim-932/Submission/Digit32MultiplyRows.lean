import Submission.Digit32MultiplyRowExecution

namespace HermiteSVP.Lll.Digit32MultiplyRow
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory SignedMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def Apart (output : Word) (outputCount : Nat) (input : Word) (inputCount : Nat) : Prop :=
  ∀ i < outputCount, ∀ j < inputCount,output+BitVec.ofNat 64 (8*i)≠input+BitVec.ofNat 64 (8*j)

def rows (m n : Nat) (s : State) : State := (row n)^[m] s

theorem rows_zero (n : Nat) (s : State) : rows 0 n s=s := rfl

theorem rows_succ (m n : Nat) (s : State) : rows (m+1) n s=rows m n (row n s) :=
  Function.iterate_succ_apply (row n) m s

theorem rows_register (m n : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x10,.x11,.x18,.x20,.x26,.x24,.x27,.x22]) :
    (rows m n s).getReg r=s.getReg r := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [rows_succ,ih,row_register n s r apart]

theorem rows_pointers (m n : Nat) (s : State) :
    (rows m n s).getReg .x24=s.getReg .x24+BitVec.ofNat 64 (8*m) ∧
    (rows m n s).getReg .x27=s.getReg .x27+BitVec.ofNat 64 (8*m) := by
  induction m generalizing s with
  | zero => simp only [rows_zero,Nat.mul_zero,BitVec.add_zero,and_self]
  | succ m ih =>
    rw [rows_succ]
    have h := ih (row n s)
    rw [(row_pointers n s).1,(row_pointers n s).2.1,Digit32Loop.address_next,Digit32Loop.address_next] at h
    exact h

theorem next_nowrap (m n : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*(n+(m+1))≤2^64) :
    ((row n s).getReg .x27).toNat+8*(n+m)≤2^64 := by
  rw [(row_pointers n s).2.1]
  apply Digit32Loop.nowrap_tail _ (n+m)
  simpa only [Nat.add_assoc] using nowrap

theorem next_apartB (m n : Nat) (s : State)
    (apart : Apart (s.getReg .x27) (n+(m+1)) (s.getReg .x25) n) :
    Apart ((row n s).getReg .x27) (n+m) ((row n s).getReg .x25) n := by
  intro i hi j hj
  rw [(row_pointers n s).2.1,row_register n s .x25 (by simp),Digit32Loop.address_next]
  exact apart (i+1) (by omega) j hj

theorem next_apartA (m n : Nat) (s : State)
    (apart : Apart (s.getReg .x27) (n+(m+1)) (s.getReg .x24) (m+1)) :
    Apart ((row n s).getReg .x27) (n+m) ((row n s).getReg .x24) m := by
  intro i hi j hj
  rw [(row_pointers n s).2.1,(row_pointers n s).1,Digit32Loop.address_next,Digit32Loop.address_next]
  exact apart (i+1) (by omega) (j+1) (by omega)

theorem first_separate (m n : Nat) (s : State)
    (apart : Apart (s.getReg .x27) (n+(m+1)) (s.getReg .x25) n) :
    Digit32Loop.Separate (s.getReg .x27) (s.getReg .x25) n := by
  intro i hi j hj
  exact apart i (by omega) j hj

theorem rows_frame (m n : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*(n+m)≤2^64)
    (apartB : Apart (s.getReg .x27) (n+m) (s.getReg .x25) n)
    (address : Word) (outside : ∀i<n+m,address≠s.getReg .x27+BitVec.ofNat 64 (8*i)) :
    (rows m n s).getMem address=s.getMem address := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    have noWrapNext := next_nowrap m n s nowrap
    have apartNext := next_apartB m n s apartB
    have outsideNext : ∀i<n+m,address≠(row n s).getReg .x27+BitVec.ofNat 64 (8*i) := by
      intro i hi
      rw [(row_pointers n s).2.1,Digit32Loop.address_next]
      exact outside (i+1) (by omega)
    have tail := ih (row n s) noWrapNext apartNext outsideNext
    have first := row_frame n s (by omega) (first_separate m n s apartB) address
      (by intro i hi;exact outside i (by omega))
    rw [rows_succ]
    exact tail.trans first

theorem row_reads (n : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*n≤2^64)
    (apartB : Digit32Loop.Separate (s.getReg .x27) (s.getReg .x25) n)
    (pointer : Word) (count : Nat)
    (apart : Apart (s.getReg .x27) (n+1) pointer count) :
    (row n s).readWords pointer count=s.readWords pointer count := by
  apply readWords_of_frame
  intro i hi
  exact row_frame n s nowrap apartB _ (by intro j hj;exact (apart j hj i hi).symm)

private theorem read_tail (s : State) (pointer : Word) (n : Nat) :
    (s.readWords pointer (n+1)).tail=s.readWords (pointer+8) n := rfl

private theorem read_head (s : State) (pointer : Word) (n : Nat) :
    (s.readWords pointer (n+1)).headD 0=s.getMem pointer := rfl

theorem row_tail_array (n : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*(n+1)≤2^64)
    (apartB : Digit32Loop.Separate (s.getReg .x27) (s.getReg .x25) n) :
    (row n s).readWords ((row n s).getReg .x27) n=(rowWords n s).tail := by
  rw [(row_pointers n s).2.1]
  have h := congrArg List.tail (row_array n s nowrap apartB)
  exact (read_tail (row n s) (s.getReg .x27) n).symm.trans h

theorem row_head (n : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*(n+1)≤2^64)
    (apartB : Digit32Loop.Separate (s.getReg .x27) (s.getReg .x25) n) :
    (row n s).getMem (s.getReg .x27)=(rowWords n s).headD 0 := by
  have h := congrArg (fun ws : List Word => ws.headD 0) (row_array n s nowrap apartB)
  exact (read_head (row n s) (s.getReg .x27) n).symm.trans h

/-- Every actual row, including the stored carry, implements the mixed-length schoolbook recurrence. -/
theorem rows_array (m n : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*(n+m)≤2^64)
    (apartA : Apart (s.getReg .x27) (n+m) (s.getReg .x24) m)
    (apartB : Apart (s.getReg .x27) (n+m) (s.getReg .x25) n) :
    (rows m n s).readWords (s.getReg .x27) (m+n)=
      schoolbook (s.readWords (s.getReg .x24) m) (s.readWords (s.getReg .x25) n)
        (s.readWords (s.getReg .x27) n) := by
  induction m generalizing s with
  | zero => simp only [rows_zero,Nat.zero_add,MachineState.readWords_zero,schoolbook]
  | succ m ih =>
    have noWrapNext := next_nowrap m n s nowrap
    have apartNextA := next_apartA m n s apartA
    have apartNextB := next_apartB m n s apartB
    have separate := first_separate m n s apartB
    have firstNoWrap : (s.getReg .x27).toNat+8*(n+1)≤2^64 := by omega
    have inputA : (row n s).readWords ((row n s).getReg .x24) m=s.readWords (s.getReg .x24+8) m := by
      rw [(row_pointers n s).1]
      apply row_reads n s (by omega) separate
      intro i hi j hj
      rw [Digit32Loop.address_next]
      exact apartA i (by omega) (j+1) (by omega)
    have inputB : (row n s).readWords ((row n s).getReg .x25) n=s.readWords (s.getReg .x25) n := by
      rw [row_register n s .x25 (by simp)]
      exact row_reads n s (by omega) separate _ n (by intro i hi j hj;exact apartB i (by omega) j hj)
    have tail := ih (row n s) noWrapNext apartNextA apartNextB
    rw [inputA,inputB,row_tail_array n s firstNoWrap separate,(row_pointers n s).2.1] at tail
    have headFrame := rows_frame m n (row n s) noWrapNext apartNextB (s.getReg .x27) (by
      intro i hi
      rw [(row_pointers n s).2.1,Digit32Loop.address_next]
      have h := Digit32Loop.word_apart (s.getReg .x27) (n+(m+1)) nowrap 0 (i+1) (by omega) (by omega) (by omega)
      simpa only [Nat.mul_zero,BitVec.add_zero] using h)
    rw [rows_succ,show m+1+n=(m+n)+1 by omega,MachineState.readWords_succ,headFrame,
      row_head n s firstNoWrap separate,tail,MachineState.readWords_succ,schoolbook]
    rfl

theorem rows_values (m n : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*(n+m)≤2^64)
    (apartA : Apart (s.getReg .x27) (n+m) (s.getReg .x24) m)
    (apartB : Apart (s.getReg .x27) (n+m) (s.getReg .x25) n)
    (digitsA : Digits (s.readWords (s.getReg .x24) m))
    (digitsB : Digits (s.readWords (s.getReg .x25) n))
    (digitsO : Digits (s.readWords (s.getReg .x27) n)) :
    Digits ((rows m n s).readWords (s.getReg .x27) (m+n)) ∧
    value ((rows m n s).readWords (s.getReg .x27) (m+n))=
      value (s.readWords (s.getReg .x27) n)+
        value (s.readWords (s.getReg .x24) m)*value (s.readWords (s.getReg .x25) n) := by
  rw [rows_array m n s nowrap apartA apartB]
  have h := schoolbook_spec (s.readWords (s.getReg .x24) m) (s.readWords (s.getReg .x25) n)
    (s.readWords (s.getReg .x27) n) (by simp only [readWords_length]) digitsA digitsB digitsO
  exact h.2

end HermiteSVP.Lll.Digit32MultiplyRow
