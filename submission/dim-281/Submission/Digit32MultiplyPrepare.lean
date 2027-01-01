import Submission.Digit32MultiplyEntry
import Submission.Digit32Cell

namespace HermiteSVP.Lll.Digit32FullMultiply
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution SignedMemory LimbMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def prepareState (m n : Nat) (s : State) : State := Digit32ZeroLoop.run (m+n) (entryState s)
def magnitudeState (m n : Nat) (s : State) : State := Digit32MultiplyRow.rows m n (prepareState m n s)

theorem prepare_pointers (m n : Nat) (s : State) :
    (prepareState m n s).getReg .x24=s.getReg .x18 ∧ (prepareState m n s).getReg .x25=s.getReg .x19 ∧
    (prepareState m n s).getReg .x19=s.getReg .x20 ∧ (prepareState m n s).getReg .x27=s.getReg .x20 := by
  simp only [prepareState,Digit32ZeroLoop.run_register _ _ .x24 (by simp),
    Digit32ZeroLoop.run_register _ _ .x25 (by simp),Digit32ZeroLoop.run_register _ _ .x19 (by simp),
    Digit32ZeroLoop.run_register _ _ .x27 (by simp)]
  exact entry_pointers s

theorem prepare_counts (m n : Nat) (s : State)
    (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n) :
    (prepareState m n s).getReg .x22=BitVec.ofNat 64 m ∧
    (prepareState m n s).getReg .x23=BitVec.ofNat 64 n ∧
    (prepareState m n s).getReg .x31=BitVec.ofNat 64 (m+n) := by
  simp only [prepareState,Digit32ZeroLoop.run_register _ _ .x22 (by simp),
    Digit32ZeroLoop.run_register _ _ .x23 (by simp),Digit32ZeroLoop.run_register _ _ .x31 (by simp)]
  rw [(entry_counts s).1,(entry_counts s).2.1,(entry_counts s).2.2.1,am,bn,BitVec.ofNat_add]
  exact ⟨rfl,rfl,rfl⟩

theorem prepare_register (m n : Nat) (s : State) (r : Reg)
    (apart : r∉[.x19,.x20,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x31]) :
    (prepareState m n s).getReg r=s.getReg r := by
  rw [prepareState,Digit32ZeroLoop.run_register _ _ r (by simp_all),entry_register s r (by simp_all)]

theorem prepare_sign (m n : Nat) (s : State) : (prepareState m n s).getReg .x28=
    LimbArithmetic.bitWord (wordSign (s.getMem (s.getReg .x18-8)) ^^ wordSign (s.getMem (s.getReg .x19-8))) := by
  rw [prepareState,Digit32ZeroLoop.run_register _ _ .x28 (by simp),entry_sign]

theorem prepare_memory (m n : Nat) (s : State) :
    (prepareState m n s).mem=(s.writeWords (s.getReg .x20) (List.replicate (m+n) 0)).mem := by
  rw [prepareState,Digit32ZeroLoop.run_memory,entry_register s .x20 (by simp)]
  exact Digit32Loop.writeWords_mem_eq _ _ (entry_memory s) _ _

theorem prepare_frame (m n : Nat) (s : State) (address : Word)
    (outside : ∀ i<m+n,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)) :
    (prepareState m n s).getMem address=s.getMem address := by
  have h := Digit32ZeroLoop.run_frame (m+n) (entryState s) address
    (by rw [entry_register s .x20 (by simp)];exact outside)
  exact h

theorem prepare_reads (m n : Nat) (s : State) (pointer : Word) (count : Nat)
    (apart : Digit32MultiplyRow.Apart (s.getReg .x20) (m+n) pointer count) :
    (prepareState m n s).readWords pointer count=s.readWords pointer count :=
  readWords_of_frame (prepareState m n s) s pointer count
    (fun i hi => prepare_frame m n s _ (fun j hj => (apart j hj i hi).symm))

theorem readWords_take (s : State) (pointer : Word) (len used : Nat) (le : used≤len) :
    (s.readWords pointer len).take used=s.readWords pointer used := by
  have h := Digit32MemoryLists.readWords_append s pointer used (len-used)
  rw [Nat.add_sub_of_le le] at h
  have h' := congrArg (List.take used) h
  simpa [readWords_length] using h'

theorem prepare_zero_prefix (m n : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*(m+n)≤2^64) (used : Nat) (le : used≤m+n) :
    (prepareState m n s).readWords (s.getReg .x20) used=List.replicate used 0 := by
  have h := readWords_of_write_effect s (prepareState m n s) (s.getReg .x20)
    (List.replicate (m+n) 0) (prepare_memory m n s) (by simpa only [List.length_replicate] using nowrap)
  simp only [List.length_replicate] at h
  have h' := congrArg (List.take used) h
  rw [readWords_take _ _ _ _ le] at h'
  simpa [List.take_replicate,Nat.min_eq_left le] using h'

theorem entry_zero_pc (s : State) (start : Nat) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (entryState s).pc=BitVec.ofNat 64 (4096+4*(start+13)) := by
  rw [entry_pc,pc]
  have eq : 4096+4*start+52=4096+4*(start+13) := by omega
  simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq

theorem entry_zero_counter (m n : Nat) (s : State)
    (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n) :
    (entryState s).getReg .x26=BitVec.ofNat 64 (m+n) := by
  rw [(entry_counts s).2.2.2,am,bn,BitVec.ofNat_add]

theorem prepare_pc (m n : Nat) (positive : 0<m+n) (bound : m+n<2^64)
    (s : State) (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n)
    (start : Nat) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (prepareState m n s).pc=BitVec.ofNat 64 (4096+4*(start+17)) := by
  exact Digit32ZeroLoop.run_pc start (m+n) bound (entryState s) (entry_zero_counter m n s am bn)
    (by simpa only [Digit32ZeroLoop.loopPC,show m+n≠0 by omega,ite_false] using entry_zero_pc s start pc)

theorem prepare_at (outer : Image) (start : Nat) (bounded : start+53<2^40)
    (codeAt : ∀ j<53,outer.code[start+j]?=image.code[j]?)
    (m n : Nat) (positive : 0<m+n) (bound : m+n<2^64)
    (s : State) (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (a : HeaderAccess outer regions (s.getReg .x18)) (b : HeaderAccess outer regions (s.getReg .x19))
    (access : Digit32ZeroLoop.Access outer regions (s.getReg .x20) (m+n)) :
    execute outer (13+4*(m+n)+fuel) s regions=
      (execute outer fuel (prepareState m n s) regions).charge (13+4*(m+n)) := by
  have next := Digit32ZeroLoop.loop_at outer start bounded codeAt regions (m+n) bound (entryState s)
    (entry_zero_counter m n s am bn)
    (by simpa only [Digit32ZeroLoop.loopPC,show m+n≠0 by omega,ite_false] using entry_zero_pc s start pc)
    (by rw [entry_register s .x20 (by simp)];exact access) fuel
  rw [show 13+4*(m+n)+fuel=13+(4*(m+n)+fuel) by omega,entry_at outer start bounded codeAt s pc _ regions a b,next,charge_add]
  rfl

end HermiteSVP.Lll.Digit32FullMultiply
