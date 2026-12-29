import Submission.Digit32FloorPostNumeric

namespace HermiteSVP.Lll.Digit32Floor.Post
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem Input.run_value {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    Digit32Cell.value (run m k s) (out s)=(Digit32FloorMath.signedNat negative a).fdiv (d : Int) := by
  have exact := Digit32TrimCell.run_value (used m k s) input.used_positive
    (by have h:=input.used_le;have bound:=input.nBound;omega) (ready m k s) input.ready_count input.ready_last
    negative input.ready_sign (by rw [input.ready_base];exact input.outputRoom)
    (by rw [input.ready_base];exact input.ready_space)
  rw [input.ready_base] at exact
  change Digit32Cell.value (run m k s) (out s)=_ at exact
  rw [exact,Digit32Cell.signedValue,input.ready_value]
  exact Digit32FloorMath.floor_exact negative a d input.denominator

theorem Input.run_valid {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    Digit32Cell.Valid (run m k s) (out s) n := by
  have valid := Digit32TrimCell.run_valid (used m k s) n input.used_positive
    (by have h:=input.used_le;have bound:=input.nBound;omega) input.used_le (ready m k s) input.ready_count input.ready_last
    negative input.ready_sign (by rw [input.ready_base];exact input.outputRoom)
    (by rw [input.ready_base];exact input.ready_space) (by rw [input.ready_base];exact input.ready_digits)
  rw [input.ready_base] at valid
  exact valid

theorem run_register (m k : Nat) (s : State) (r : Reg) (reserved : r=.x1 ∨ r=.x17 ∨ r=.x29 ∨ r=.x30) :
    (run m k s).getReg r=s.getReg r := by
  rw [run,Digit32TrimCell.run_register _ _ r (by rcases reserved with rfl|rfl|rfl|rfl <;> simp),
    ready,finish_register _ r (by rcases reserved with rfl|rfl|rfl|rfl <;> simp),
    copied_register m k s r (by rcases reserved with rfl|rfl|rfl|rfl <;> simp)]

theorem Input.run_pointer {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    (run m k s).getReg .x20=out s := by rw [run,Digit32TrimCell.run_pointer,input.ready_base]

theorem Input.steps_bound {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    steps m k s≤5*m+18*k+27 := by
  have finishBound : finishSteps (copied m k s)≤6 := by unfold finishSteps;split <;> omega
  have trimBound := Digit32TrimCell.steps_bound (used m k s) (ready m k s) input.used_positive
  have usedBound : used m k s≤k+1 := by unfold used completedLength;split <;> omega
  unfold steps
  omega

private theorem same_read (s t : State) (address : Word) (same : t.mem=s.mem) : t.getMem address=s.getMem address := by
  change t.mem address=s.mem address
  rw [same]

theorem Input.run_frame {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative)
    (address : Word) (headerLength : address≠out s-16) (headerSign : address≠out s-8)
    (outside : ∀i<n,address≠out s+BitVec.ofNat 64 (8*i)) :
    (run m k s).getMem address=s.getMem address := by
  have trim := Digit32TrimCell.run_frame (used m k s) input.used_positive (ready m k s) input.ready_count address
    (by rw [input.ready_base];exact headerLength) (by rw [input.ready_base];exact headerSign)
  have beforeFinish : (copied m k s).getMem address=s.getMem address := by
    have copyFrame := increment_frame k (copyInitial m s) address
      (by rw [copy_out];intro i hi;exact outside i (lt_of_lt_of_le hi input.countFits))
    exact copyFrame.trans (same_read s (copyInitial m s) address (copyInitial_memory m s))
  have finalFrame : (ready m k s).getMem address=(copied m k s).getMem address := by
    by_cases zero : (copied m k s).getReg .x11=0
    · apply same_read (copied m k s) (ready m k s) address
      rw [ready,finish_memory,if_pos zero]
    · have smaller : k<n := by
        have room := input.used_le
        unfold used completedLength at room
        rw [if_neg zero] at room
        omega
      exact finish_frame (copied m k s) address (by rw [copied_end];exact outside k smaller)
  exact trim.trans (finalFrame.trans beforeFinish)

end HermiteSVP.Lll.Digit32Floor.Post
