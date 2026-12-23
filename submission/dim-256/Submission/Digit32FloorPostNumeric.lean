import Submission.Digit32FloorPostState

namespace HermiteSVP.Lll.Digit32Floor.Post
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem copy_source (m : Nat) (s : State) : (copyInitial m s).getReg .x18=quotient s := (copyInitial_fields m s).2.2.1
theorem copy_out (m : Nat) (s : State) : (copyInitial m s).getReg .x20=out s := (copyInitial_fields m s).2.2.2.1

theorem copied_register (m k : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11,.x12,.x18,.x19,.x20,.x21,.x28,.x31]) :
    (copied m k s).getReg r=s.getReg r :=
  (increment_register k (copyInitial m s) r (by simp_all)).trans (copyInitial_register m s r (by simp_all))

theorem Input.copied_values {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    Digits ((copied m k s).readWords (out s) k) ∧
    ((copied m k s).getReg .x11).toNat≤1 ∧
    value ((copied m k s).readWords (out s) k)+base^k*((copied m k s).getReg .x11).toNat=
      Digit32FloorMath.magnitude negative a d := by
  have initialReads : (copyInitial m s).readWords (quotient s) k=s.readWords (quotient s) k :=
    readWords_of_mem_eq _ _ (copyInitial_memory m s) _ _
  have facts := increment_values k (copyInitial m s)
    (by rw [copy_out];have h:=input.outputSpace;have le:=input.countFits;omega)
    (by rw [copy_out,copy_source];exact input.separated)
    (by rw [copy_source,initialReads];exact input.quotientDigits) input.carry_bit
  rw [copy_out,copy_source,initialReads,input.quotientValue,input.carry_value] at facts
  exact facts

theorem Input.used_le {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    used m k s≤n := by
  unfold used completedLength
  split
  · exact input.countFits
  · rename_i nonzero
    have positive : 0<((copied m k s).getReg .x11).toNat := by
      by_contra no
      have zero : ((copied m k s).getReg .x11).toNat=0 := by omega
      exact nonzero (BitVec.eq_of_toNat_eq zero)
    have fits := Digit32FloorMath.floor_fits negative a d n input.denominator input.numerator
    have room := Digit32FloorMath.append_room _ _ k n _ positive input.copied_values.2.2 fits
    omega

theorem Input.used_positive {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    0<used m k s := completed_length_pos k _ input.kPositive

theorem Input.ready_space {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    (out s).toNat+8*used m k s≤2^64 := by have h:=input.outputSpace;have le:=input.used_le;omega

theorem copied_end (m k : Nat) (s : State) : (copied m k s).getReg .x20=out s+BitVec.ofNat 64 (8*k) := by
  exact (increment_pointers k (copyInitial m s)).2.2.trans (congrArg (fun p : Word=>p+BitVec.ofNat 64 (8*k)) (copy_out m s))

theorem Input.ready_array {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    (ready m k s).readWords (out s) (used m k s)=
      completed ((copied m k s).readWords (out s) k) ((copied m k s).getReg .x11) :=
  finish_array k (copied m k s) (out s) (copied_end m k s) input.ready_space

theorem Input.ready_value {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    value ((ready m k s).readWords (out s) (used m k s))=Digit32FloorMath.magnitude negative a d := by
  rw [input.ready_array,completed_value,readWords_length]
  exact input.copied_values.2.2

theorem Input.ready_digits {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    Digits ((ready m k s).readWords (out s) (used m k s)) := by
  rw [input.ready_array]
  exact completed_digits _ _ input.copied_values.1 input.copied_values.2.1

theorem Input.copied_control {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    (copied m k s).getMem (s.getReg .x17+16)=out s := by
  have frame := increment_frame k (copyInitial m s) (s.getReg .x17+16)
    (by rw [copy_out];exact input.controlOutside)
  have original : (copyInitial m s).getMem (s.getReg .x17+16)=out s := by
    change (copyInitial m s).mem _=s.mem _
    rw [copyInitial_memory]
  exact frame.trans original

theorem Input.ready_base {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    (ready m k s).getReg .x19=out s := by
  rw [ready,finish_base,copied_register m k s .x17 (by simp)]
  exact input.copied_control

theorem Input.ready_count {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    (ready m k s).getReg .x31=BitVec.ofNat 64 (used m k s) := by
  apply finish_counter k (copied m k s)
  rw [copied,increment_register k (copyInitial m s) .x31 (by simp),
    (copyInitial_fields m s).2.2.2.2.2.1,input.kHeader]

theorem Input.ready_last {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    (ready m k s).getReg .x20=(ready m k s).getReg .x19+BitVec.ofNat 64 (8*(used m k s-1)) := by
  rw [input.ready_base]
  exact finish_last k (copied m k s) (out s) input.kPositive (copied_end m k s)

theorem Input.ready_sign {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    (ready m k s).getReg .x28=LimbArithmetic.bitWord negative := by
  rw [ready,finish_register _ .x28 (by simp),copied,increment_register _ _ .x28 (by simp),
    (copyInitial_fields m s).1,input.signHeader]

end HermiteSVP.Lll.Digit32Floor.Post
