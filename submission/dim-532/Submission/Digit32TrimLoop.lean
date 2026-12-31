import Submission.Digit32TrimHeader

namespace HermiteSVP.Lll.Digit32Trim
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def ZeroesBefore (s : State) (count : Nat) : Prop :=
  ∀ i<count,s.getMem (s.getReg .x20-BitVec.ofNat 64 (8*i))=0

def BackwardAccess (outer : Image) (regions : Option MemoryRegions) (pointer : Word) (count : Nat) : Prop :=
  ∀ i<count,MemoryCopy.allows regions outer (pointer-BitVec.ofNat 64 (8*i)) false=true ∧
    accessValid (pointer-BitVec.ofNat 64 (8*i)) 8=true

theorem address_prev (pointer : Word) (i : Nat) :
    (pointer-8)-BitVec.ofNat 64 (8*i)=pointer-BitVec.ofNat 64 (8*(i+1)) := by
  rw [BitVec.sub_sub]
  have eq : 8+8*i=8*(i+1) := by omega
  simpa [BitVec.ofNat_add] using congrArg (fun n => pointer-BitVec.ofNat 64 n) eq

theorem discard_getMem (s : State) (address : Word) : (discard s).getMem address=s.getMem address :=
  (discard_data s).getMem address

theorem zeroes_tail (s : State) (count : Nat) (zeroes : ZeroesBefore s (count+1)) :
    ZeroesBefore (discard s) count := by
  intro i hi
  rw [(discard_pointers s).1,address_prev,discard_getMem]
  exact zeroes (i+1) (by omega)

theorem access_tail (outer : Image) (regions : Option MemoryRegions) (s : State) (count : Nat)
    (access : BackwardAccess outer regions (s.getReg .x20) (count+1)) :
    BackwardAccess outer regions ((discard s).getReg .x20) count := by
  intro i hi
  rw [(discard_pointers s).1,address_prev]
  exact access (i+1) (by omega)

theorem more_of_count (s : State) (n count : Nat) (positive : 0<n)
    (bound : n+(count+1)<2^64) (counter : s.getReg .x31=BitVec.ofNat 64 (n+(count+1))) :
    s.getReg .x31≠1 := by
  intro same
  rw [counter] at same
  have eq := congrArg BitVec.toNat same
  change (n+(count+1))%2^64=1 at eq
  rw [Nat.mod_eq_of_lt bound] at eq
  omega

theorem discards_pc (count n : Nat) (positive : 0<n) (bound : n+count<2^64)
    (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 (n+count))
    (start : Nat) (pc : s.pc=atPC start 0) (zeroes : ZeroesBefore s count) :
    (discards count s).pc=atPC start 0 := by
  induction count generalizing s with
  | zero => exact pc
  | succ count ih =>
    have head := zeroes 0 (by omega)
    simp only [Nat.mul_zero,BitVec.sub_zero] at head
    have nextCounter : (discard s).getReg .x31=BitVec.ofNat 64 (n+count) :=
      discard_counter s (n+count) (by simpa only [Nat.add_assoc] using counter)
    rw [discards_succ]
    exact ih (by omega) (discard s) nextCounter
      (discard_pc s start pc head (more_of_count s n count positive bound counter)) (zeroes_tail s count zeroes)

theorem discards_at (outer : Image) (start : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ j<13,outer.code[start+j]?=image.code[j]?)
    (regions : Option MemoryRegions) (count n : Nat) (positive : 0<n) (bound : n+count<2^64)
    (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 (n+count))
    (pc : s.pc=atPC start 0) (zeroes : ZeroesBefore s count)
    (access : BackwardAccess outer regions (s.getReg .x20) count) (fuel : Nat) :
    execute outer (7*count+fuel) s regions=
      (execute outer fuel (discards count s) regions).charge (7*count) := by
  induction count generalizing s with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,discards_zero] using (charge_zero (execute outer fuel s regions)).symm
  | succ count ih =>
    have head := zeroes 0 (by omega)
    simp only [Nat.mul_zero,BitVec.sub_zero] at head
    have first := access 0 (by omega)
    simp only [Nat.mul_zero,BitVec.sub_zero] at first
    have more := more_of_count s n count positive bound counter
    have nextCounter : (discard s).getReg .x31=BitVec.ofNat 64 (n+count) :=
      discard_counter s (n+count) (by simpa only [Nat.add_assoc] using counter)
    have recur := ih (by omega) (discard s) nextCounter (discard_pc s start pc head more)
      (zeroes_tail s count zeroes) (access_tail outer regions s count access)
    rw [show 7*(count+1)+fuel=7+(7*count+fuel) by omega,
      discard_at outer start bounded codeAt s pc head more _ regions first.1 first.2,recur,charge_add]
    simp only [discards_succ,Nat.mul_succ,Nat.add_comm]

end HermiteSVP.Lll.Digit32Trim
