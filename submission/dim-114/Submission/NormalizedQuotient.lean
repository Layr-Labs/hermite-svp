import Submission.NormalizedTail
import Submission.NormalizedRoundMemory

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedQuotient
open RiscvZkvm.Rv64 Riscv RiscvCandidate

def reducedState (s : State) (m : Nat) : State :=
  NormalizedRound.state (NormalizedPrefix.state s) m
def state (s : State) (m : Nat) : State := NormalizedTail.state (reducedState s m)
def steps (s : State) (m : Nat) : Nat := NormalizedPrefix.steps s+
  NormalizedRound.steps (NormalizedPrefix.state s) m+NormalizedTail.steps (reducedState s m)
def cycles (s : State) (m : Nat) : Nat := NormalizedPrefix.cycles s+
  NormalizedRound.cycles (NormalizedPrefix.state s) m+NormalizedTail.steps (reducedState s m)

def Reserved (r : Reg) : Prop :=
  r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x10,.x11,.x18,.x20,.x26,.x31]

theorem reduced_reserved (s : State) (m : Nat) (r : Reg) (apart : Reserved r) :
    (reducedState s m).getReg r=s.getReg r := by
  rw [reducedState,NormalizedRoundMemory.state_global _ _ _ (by simp_all [Reserved,NormalizedRoundMemory.Reserved]),
    NormalizedPrefix.state_reserved _ _ (by simp_all [Reserved])]
theorem state_reserved (s : State) (m : Nat) (r : Reg)
    (apart : Reserved r) (tailApart : r≠.x23 ∧ r≠.x24) :
    (state s m).getReg r=s.getReg r := by
  rw [state,NormalizedTail.state_reserved _ _ tailApart,reduced_reserved _ _ _ apart]
theorem done_input (s : State) (m : Nat) : NormalizedTail.done (reducedState s m)=(s.getReg .x23==0) := by
  rw [NormalizedTail.done,reduced_reserved s m .x23 (by simp [Reserved])]
theorem state_counter (s : State) (m : Nat) (more : s.getReg .x23≠0) :
    (state s m).getReg .x23=s.getReg .x23-1 := by
  have control : NormalizedTail.done (reducedState s m)=false := by
    rw [done_input]
    exact Bool.eq_false_iff.mpr (fun same => more (eq_of_beq same))
  rw [state,NormalizedTail.state_counter _ control,reduced_reserved s m .x23 (by simp [Reserved])]
theorem state_window (s : State) (m : Nat) (more : s.getReg .x23≠0) :
    (state s m).getReg .x24=s.getReg .x24-8 := by
  have control : NormalizedTail.done (reducedState s m)=false := by
    rw [done_input]
    exact Bool.eq_false_iff.mpr (fun same => more (eq_of_beq same))
  rw [state,NormalizedTail.state_window _ control,reduced_reserved s m .x24 (by simp [Reserved])]
theorem state_memory (s : State) (m : Nat) : (state s m).mem=(reducedState s m).mem :=
  NormalizedTail.state_memory _

theorem cycles_bound (s : State) (m : Nat) : cycles s m≤30*m+65 := by
  have hp := NormalizedPrefix.cycles_bound s
  have hr := NormalizedRound.cycles_bound (NormalizedPrefix.state s) m
  have ht := NormalizedTail.steps_bound (reducedState s m)
  unfold cycles
  omega
theorem steps_bound (s : State) (m : Nat) : steps s m≤29*m+59 := by
  have hp := NormalizedPrefix.steps_bound s
  have hr := NormalizedRound.steps_bound (NormalizedPrefix.state s) m
  have ht := NormalizedTail.steps_bound (reducedState s m)
  unfold steps
  omega

end HermiteSVP.Lll.NormalizedQuotient

#print axioms HermiteSVP.Lll.NormalizedQuotient.state_counter
#print axioms HermiteSVP.Lll.NormalizedQuotient.state_memory
#print axioms HermiteSVP.Lll.NormalizedQuotient.cycles_bound
