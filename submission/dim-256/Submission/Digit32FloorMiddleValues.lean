import Submission.Digit32FloorMiddleState
import Submission.Digit32FloorAppend

namespace HermiteSVP.Lll.Digit32Floor.Middle
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory
open Digit32ShiftMemory
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem uState_end (n m : Nat) (s : State) (regs : Registers s n m) :
    (uState n s).getReg .x20=s.getReg .x24+BitVec.ofNat 64 (8*n) := by
  have pointers := Loop.repeat_pointers .left n s
  simpa only [uState,Loop.Kind.offset,regs.destination] using pointers.2

theorem vInitial_uArray (n m : Nat) (s : State) (regs : Registers s n m)
    (space : (s.getReg .x24).toNat+8*(n+1)≤2^64) :
    (vInitial n s).readWords (s.getReg .x24) (n+1)=
      (uState n s).readWords (s.getReg .x24) n++[(uState n s).getReg .x11] := by
  have memory : (vInitial n s).mem=((uState n s).setMem (s.getReg .x24+BitVec.ofNat 64 (8*n)) ((uState n s).getReg .x11)).mem := by
    rw [vInitial,afterU_memory,uState_end n m s regs]
  rw [readWords_of_mem_eq _ _ memory]
  exact Digit32Floor.Post.write_end (uState n s) (s.getReg .x24) ((uState n s).getReg .x11) n space

theorem vInitial_uValues (n m : Nat) (s : State) (regs : Registers s n m)
    (space : (s.getReg .x24).toNat+8*(n+1)≤2^64)
    (apart : Digit32Loop.Separate (s.getReg .x24) (s.getReg .x18) n)
    (small : (s.getReg .x10).toNat≤31) (valid : Digits (s.readWords (s.getReg .x18) n))
    (zero : s.getReg .x11=0) :
    Digits ((vInitial n s).readWords (s.getReg .x24) (n+1)) ∧
    value ((vInitial n s).readWords (s.getReg .x24) (n+1))=value (s.readWords (s.getReg .x18) n)*2^(s.getReg .x10).toNat := by
  have shift := Digit32FloorShift.values n s (by rw [regs.destination];omega)
    (by rw [regs.destination];exact apart) small valid
    (by rw [zero];change 0<2^(s.getReg .x10).toNat;exact pow_pos (by decide) _)
  rw [regs.destination,zero] at shift
  rw [vInitial_uArray n m s regs space]
  constructor
  · intro w member
    rcases List.mem_append.mp member with member|member
    · exact shift.1 w member
    · have equal : w=(uState n s).getReg .x11 := List.mem_singleton.mp member
      subst w
      have scale : 2^(s.getReg .x10).toNat≤base := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le shift.2.1 scale
  · rw [Digit32.value_append,readWords_length]
    simpa only [uState,value,Nat.mul_zero,Nat.add_zero,show (0 : Word).toNat=0 from rfl] using shift.2.2

theorem vState_values (n m : Nat) (s : State)
    (space : (s.getReg .x25).toNat+8*m≤2^64)
    (apart : Digit32Loop.Separate (s.getReg .x25) ((vInitial n s).getReg .x18) m)
    (small : (s.getReg .x10).toNat≤31)
    (valid : Digits ((vInitial n s).readWords ((vInitial n s).getReg .x18) m))
    (fits : value ((vInitial n s).readWords ((vInitial n s).getReg .x18) m)*2^(s.getReg .x10).toNat<base^m) :
    Digits ((vState n m s).readWords (s.getReg .x25) m) ∧
    (vState n m s).getReg .x11=0 ∧
    value ((vState n m s).readWords (s.getReg .x25) m)=
      value ((vInitial n s).readWords ((vInitial n s).getReg .x18) m)*2^(s.getReg .x10).toNat := by
  have initialZero : (vInitial n s).getReg .x11=0 := (afterU_fields (uState n s)).2.2.2
  have shift := Digit32FloorShift.values m (vInitial n s)
    (by rw [vInitial_out];exact space) (by rw [vInitial_out];exact apart)
    (by rw [vInitial_register n s .x10 (by simp)];exact small) valid
    (by rw [initialZero];change 0<2^((vInitial n s).getReg .x10).toNat;exact pow_pos (by decide) _)
  rw [vInitial_out,vInitial_register n s .x10 (by simp),initialZero] at shift
  have equation : value ((vState n m s).readWords (s.getReg .x25) m)+
      base^m*((vState n m s).getReg .x11).toNat=
      value ((vInitial n s).readWords ((vInitial n s).getReg .x18) m)*2^(s.getReg .x10).toNat := by
    simpa only [vState,show (0 : Word).toNat=0 from rfl,Nat.add_zero] using shift.2.2
  have carryZero : ((vState n m s).getReg .x11).toNat=0 := by
    have powerPositive : 0<base^m := pow_pos (by decide) _
    nlinarith
  exact ⟨shift.1,BitVec.eq_of_toNat_eq carryZero,by simpa only [carryZero,Nat.mul_zero,Nat.add_zero] using equation⟩

theorem state_qArray (n m : Nat) (s : State) (space : (s.getReg .x26).toNat+8*(n-m+1)≤2^64) :
    (state n m s).readWords (s.getReg .x26) (n-m+1)=List.replicate (n-m+1) 0 := by
  have zeroed := Digit32FloorZero.run_array (n-m+1) (qInitial n m s)
    (by rw [qInitial_out];exact space)
  rw [qInitial_out] at zeroed
  rw [state,readWords_of_mem_eq _ _ (coreSetup_memory (qState n m s))]
  exact zeroed

end HermiteSVP.Lll.Digit32Floor.Middle
