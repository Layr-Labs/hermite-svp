import Submission.Digit32FloorFinish
import Submission.Digit32MemoryLists

namespace HermiteSVP.Lll.Digit32Floor.Post
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def completed (ws : List Word) (carry : Word) : List Word := if carry=0 then ws else ws++[carry]
def completedLength (count : Nat) (carry : Word) : Nat := if carry=0 then count else count+1

theorem completed_length (ws : List Word) (carry : Word) :
    (completed ws carry).length=completedLength ws.length carry := by
  by_cases zero : carry=0
  · rw [completed,completedLength,if_pos zero,if_pos zero]
  · rw [completed,completedLength,if_neg zero,if_neg zero,List.length_append]
    rfl

theorem completed_value (ws : List Word) (carry : Word) :
    value (completed ws carry)=value ws+base^ws.length*carry.toNat := by
  by_cases zero : carry=0
  · subst carry;simp [completed]
  · rw [completed,if_neg zero,Digit32.value_append]
    simp [value]

theorem completed_digits (ws : List Word) (carry : Word) (valid : Digits ws) (bit : carry.toNat≤1) :
    Digits (completed ws carry) := by
  by_cases zero : carry=0
  · simpa only [completed,if_pos zero] using valid
  · rw [completed,if_neg zero]
    intro w h
    rcases List.mem_append.mp h with member|member
    · exact valid w member
    · have same : w=carry := List.mem_singleton.mp member
      subst w
      change carry.toNat<base
      exact lt_of_le_of_lt bit (by decide)

theorem completed_length_pos (count : Nat) (carry : Word) (positive : 0<count) :
    0<completedLength count carry := by unfold completedLength;split <;> omega

theorem write_end (s : State) (out carry : Word) (count : Nat)
    (nowrap : out.toNat+8*(count+1)≤2^64) :
    (s.setMem (out+BitVec.ofNat 64 (8*count)) carry).readWords out (count+1)=s.readWords out count++[carry] := by
  rw [Digit32MemoryLists.readWords_append]
  have headRead : (s.setMem (out+BitVec.ofNat 64 (8*count)) carry).readWords out count=s.readWords out count := by
    apply readWords_setMem_frame
    intro i hi
    exact Digit32Loop.word_apart out (count+1) nowrap i count (by omega) (by omega) (by omega)
  rw [headRead]
  change _++[(s.setMem _ carry).getMem (out+BitVec.ofNat 64 (8*count))]=_
  rw [MachineState.getMem_setMem_eq]

theorem finish_array (count : Nat) (s : State) (out : Word)
    (pointer : s.getReg .x20=out+BitVec.ofNat 64 (8*count))
    (nowrap : out.toNat+8*completedLength count (s.getReg .x11)≤2^64) :
    (finish s).readWords out (completedLength count (s.getReg .x11))=
      completed (s.readWords out count) (s.getReg .x11) := by
  by_cases zero : s.getReg .x11=0
  · rw [completedLength,if_pos zero,completed,if_pos zero]
    apply readWords_of_mem_eq
    rw [finish_memory,if_pos zero]
  · rw [completedLength,if_neg zero,completed,if_neg zero]
    have memory : (finish s).mem=(s.setMem (out+BitVec.ofNat 64 (8*count)) (s.getReg .x11)).mem := by
      rw [finish_memory,if_neg zero,pointer]
    rw [readWords_of_mem_eq _ _ memory]
    exact write_end s out (s.getReg .x11) count (by simpa only [completedLength,if_neg zero] using nowrap)

theorem finish_counter (count : Nat) (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 count) :
    (finish s).getReg .x31=BitVec.ofNat 64 (completedLength count (s.getReg .x11)) := by
  rw [finish_count,counter,completedLength]
  split
  · rfl
  · exact (BitVec.ofNat_add count 1).symm

theorem finish_last (count : Nat) (s : State) (out : Word) (positive : 0<count)
    (pointer : s.getReg .x20=out+BitVec.ofNat 64 (8*count)) :
    (finish s).getReg .x20=out+BitVec.ofNat 64 (8*(completedLength count (s.getReg .x11)-1)) := by
  rw [finish_pointer,completedLength]
  by_cases zero : s.getReg .x11=0
  · rw [if_pos zero,if_pos zero,pointer]
    have eq : 8*count=8*(count-1)+8 := by omega
    rw [eq,BitVec.ofNat_add,← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  · rw [if_neg zero,if_neg zero,pointer,Nat.add_sub_cancel]

end HermiteSVP.Lll.Digit32Floor.Post
