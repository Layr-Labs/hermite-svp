import Submission.Digit32MemoryLists
import Submission.NormalizedPrefixInputMemory

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace HermiteSVP.Lll.Digit32MemorySplice
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32 SignedMemory LimbMemory Digit32MemoryLists

def atOffset (address : Word) (i : Nat) : Word := address+BitVec.ofNat 64 (8*i)

theorem offset_add (address : Word) (i j : Nat) :
    atOffset (atOffset address i) j = atOffset address (i+j) := by
  unfold atOffset
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2
  omega

theorem value_split (s : State) (address : Word) (n m : Nat) :
    value (s.readWords address (n+m)) = value (s.readWords address n)+
      base^n*value (s.readWords (atOffset address n) m) := by
  rw [readWords_append,Digit32.value_append,readWords_length]
  rfl

theorem value_three (s : State) (address : Word) (a b c : Nat) :
    value (s.readWords address (a+b+c)) = value (s.readWords address a)+
      base^a*value (s.readWords (atOffset address a) b)+
      base^(a+b)*value (s.readWords (atOffset address (a+b)) c) := by
  rw [value_split s address (a+b) c,value_split s address a b]

theorem prefix_mod (s : State) (address : Word) (n j : Nat) (inside : j ≤ n)
    (digits : Digits (s.readWords address n)) :
    value (s.readWords address j) = value (s.readWords address n)%base^j := by
  have low := value_bound _ (NormalizedPrefixInputMemory.digits_prefix s address n j inside digits)
  rw [readWords_length] at low
  have split := value_split s address j (n-j)
  rw [Nat.add_sub_of_le inside] at split
  rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]

theorem suffix_div (s : State) (address : Word) (n j : Nat) (inside : j ≤ n)
    (digits : Digits (s.readWords address n)) :
    value (s.readWords (atOffset address j) (n-j)) = value (s.readWords address n)/base^j := by
  have low := value_bound _ (NormalizedPrefixInputMemory.digits_prefix s address n j inside digits)
  rw [readWords_length] at low
  have split := value_split s address j (n-j)
  rw [Nat.add_sub_of_le inside] at split
  rw [split,Nat.add_mul_div_left _ _ (pow_pos (by decide) _),Nat.div_eq_of_lt low,Nat.zero_add]

theorem suffix_zero (s : State) (address : Word) (n j : Nat) (inside : j ≤ n)
    (small : value (s.readWords address n) < base^j) :
    value (s.readWords (atOffset address j) (n-j)) = 0 := by
  have split := value_split s address j (n-j)
  rw [Nat.add_sub_of_le inside] at split
  by_contra nonzero
  have product := Nat.mul_le_mul_left (base^j)
    (show 1 ≤ value (s.readWords (atOffset address j) (n-j)) by omega)
  nlinarith

theorem read_shift_frame (s t : State) (address : Word) (start count : Nat)
    (frame : ∀ i < count, t.getMem (atOffset address (start+i)) = s.getMem (atOffset address (start+i))) :
    t.readWords (atOffset address start) count = s.readWords (atOffset address start) count := by
  apply readWords_of_frame
  intro i hi
  change t.getMem (atOffset (atOffset address start) i) = s.getMem (atOffset (atOffset address start) i)
  rw [offset_add]
  exact frame i hi

/-- Only a contiguous window differs between the two complete buffers. -/
def Outside (s t : State) (address : Word) (n start width : Nat) : Prop :=
  ∀ i < n, (i < start ∨ start+width ≤ i) → t.getMem (atOffset address i) = s.getMem (atOffset address i)

theorem outside_low (s t : State) (address : Word) (n start width : Nat)
    (inside : start+width ≤ n) (outside : Outside s t address n start width) :
    t.readWords address start = s.readWords address start := by
  apply readWords_of_frame
  intro i hi
  exact outside i (by omega) (Or.inl hi)

theorem outside_high (s t : State) (address : Word) (n start width : Nat)
    (inside : start+width ≤ n) (outside : Outside s t address n start width) :
    t.readWords (atOffset address (start+width)) (n-(start+width)) =
      s.readWords (atOffset address (start+width)) (n-(start+width)) := by
  apply read_shift_frame
  intro i hi
  exact outside (start+width+i) (by omega) (Or.inr (by omega))

theorem window_div (s : State) (address : Word) (n start width : Nat)
    (inside : start+width ≤ n) (digits : Digits (s.readWords address n))
    (highZero : value (s.readWords address n) < base^(start+width)) :
    value (s.readWords (atOffset address start) width) = value (s.readWords address n)/base^start := by
  have split := value_split s (atOffset address start) width (n-(start+width))
  rw [show width+(n-(start+width))=n-start by omega,offset_add,
    suffix_zero s address n (start+width) inside highZero,Nat.mul_zero,Nat.add_zero] at split
  rw [← split]
  exact suffix_div s address n start (by omega) digits

/-- Replacing a window above the unchanged low prefix gives exactly the
residual update used by the outer quotient invariant. -/
theorem replace_window (s t : State) (address : Word) (n start width : Nat)
    (inside : start+width ≤ n) (digits : Digits (s.readWords address n))
    (highZero : value (s.readWords address n) < base^(start+width))
    (outside : Outside s t address n start width) :
    value (t.readWords address n) = value (s.readWords address n)%base^start+
      base^start*value (t.readWords (atOffset address start) width) := by
  have split := value_three t address start width (n-(start+width))
  rw [Nat.add_sub_of_le inside,outside_low s t address n start width inside outside,
    outside_high s t address n start width inside outside,
    suffix_zero s address n (start+width) inside highZero,Nat.mul_zero,Nat.add_zero,
    prefix_mod s address n start (by omega) digits] at split
  exact split

theorem single_value (s : State) (address : Word) : value (s.readWords address 1) = (s.getMem address).toNat := by
  simp [MachineState.readWords,value]

/-- Writing a quotient digit into a previously zero slot adds its weighted
value to the already assembled high quotient digits. -/
theorem replace_zero_digit (s t : State) (address : Word) (n index : Nat)
    (inside : index < n) (outside : Outside s t address n index 1)
    (zero : s.getMem (atOffset address index) = 0) :
    value (t.readWords address n) = value (s.readWords address n)+
      base^index*(t.getMem (atOffset address index)).toNat := by
  have before := value_three s address index 1 (n-(index+1))
  have after := value_three t address index 1 (n-(index+1))
  rw [Nat.add_sub_of_le (by omega),single_value,zero,show (0:Word).toNat=0 from rfl,
    Nat.mul_zero,Nat.add_zero] at before
  rw [Nat.add_sub_of_le (by omega),single_value,
    outside_low s t address n index 1 (by omega) outside,
    outside_high s t address n index 1 (by omega) outside] at after
  omega

end HermiteSVP.Lll.Digit32MemorySplice
