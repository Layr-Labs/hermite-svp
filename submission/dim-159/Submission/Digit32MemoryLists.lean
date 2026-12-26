import Submission.Digit32MacLoop

namespace HermiteSVP.Lll.Digit32MemoryLists
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory SignedMemory
set_option maxHeartbeats 2000000

theorem writeWords_append (s : State) (address : Word) (xs ys : List Word) :
    s.writeWords address (xs++ys)=
      (s.writeWords address xs).writeWords (address+BitVec.ofNat 64 (8*xs.length)) ys := by
  induction xs generalizing s address with
  | nil => simp only [List.nil_append,List.length_nil,Nat.mul_zero,BitVec.add_zero,MachineState.writeWords_nil]
  | cons x xs ih =>
    rw [List.cons_append,MachineState.writeWords_cons,ih,MachineState.writeWords_cons,List.length_cons]
    rw [Digit32Loop.address_next]

theorem append_one_memory (s : State) (address : Word) (xs : List Word) (last : Word) :
    (s.writeWords address (xs++[last])).mem=
      ((s.writeWords address xs).setMem (address+BitVec.ofNat 64 (8*xs.length)) last).mem := by
  rw [writeWords_append,MachineState.writeWords_cons,MachineState.writeWords_nil]

theorem readWords_append (s : State) (address : Word) (n m : Nat) :
    s.readWords address (n+m)=s.readWords address n++s.readWords (address+BitVec.ofNat 64 (8*n)) m := by
  induction n generalizing address with
  | zero => simp only [Nat.zero_add,MachineState.readWords_zero,List.nil_append,Nat.mul_zero,BitVec.add_zero]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega,MachineState.readWords_succ,ih,MachineState.readWords_succ,List.cons_append]
    rw [Digit32Loop.address_next]

theorem store_same_memory (s t : State) (same : s.mem=t.mem) (address value : Word) :
    (s.setMem address value).mem=(t.setMem address value).mem := by
  simp only [MachineState.setMem,same]

theorem store_read (s : State) (address : Word) : s.setMem address (s.getMem address)=s := by
  cases s
  simp only [MachineState.setMem,MachineState.getMem]
  congr 1
  funext x
  split_ifs with same
  · have eq : x=address := by simpa only [beq_iff_eq] using same
    subst x;rfl
  · rfl

theorem write_read (s : State) (address : Word) (n : Nat) :
    s.writeWords address (s.readWords address n)=s := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih => rw [MachineState.readWords_succ,MachineState.writeWords_cons,store_read,ih]

end HermiteSVP.Lll.Digit32MemoryLists
