import Submission.Digit32FloorAppend

namespace HermiteSVP.Lll.Digit32Floor.Post
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def orRun (m : Nat) (s : State) : State := Digit32FloorOr.run m (orSetup s)
def copyInitial (m : Nat) (s : State) : State := incrementSetup (orRun m s)
def copied (m k : Nat) (s : State) : State := incrementRun k (copyInitial m s)
def ready (m k : Nat) (s : State) : State := finish (copied m k s)
def used (m k : Nat) (s : State) : Nat := completedLength k ((copied m k s).getReg .x11)
def run (m k : Nat) (s : State) : State := Digit32TrimCell.run (used m k s) (ready m k s)
def steps (m k : Nat) (s : State) : Nat :=
  3+5*m+8+11*k+finishSteps (copied m k s)+Digit32TrimCell.steps (used m k s) (ready m k s)

theorem orRun_memory (m : Nat) (s : State) : (orRun m s).mem=s.mem :=
  (Digit32FloorOr.run_memory m (orSetup s)).trans (orSetup_memory s)

theorem orRun_register (m : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x12,.x18,.x21]) :
    (orRun m s).getReg r=s.getReg r :=
  (Digit32FloorOr.run_register m (orSetup s) r apart).trans (orSetup_register s r (by simp_all))

theorem orRun_read (m : Nat) (s : State) (address : Word) : (orRun m s).getMem address=s.getMem address := by
  change (orRun m s).mem address=s.mem address
  rw [orRun_memory]

theorem orRun_zero (m : Nat) (s : State) :
    (orRun m s).getReg .x12=0 ↔ value (s.readWords (s.getMem (s.getReg .x17+64)) m)=0 := by
  have exact := Digit32FloorOr.run_zero_iff m (orSetup s) (orSetup_fields s).2.2
  rw [(orSetup_fields s).1,readWords_of_mem_eq _ _ (orSetup_memory s)] at exact
  exact exact

theorem copyInitial_memory (m : Nat) (s : State) : (copyInitial m s).mem=s.mem :=
  (incrementSetup_memory (orRun m s)).trans (orRun_memory m s)

theorem copyInitial_fields (m : Nat) (s : State) :
    (copyInitial m s).getReg .x28=s.getMem (s.getReg .x17+40) ∧
    (copyInitial m s).getReg .x11=classified ((orRun m s).getReg .x12) &&& s.getMem (s.getReg .x17+40) ∧
    (copyInitial m s).getReg .x18=s.getMem (s.getReg .x17+80) ∧
    (copyInitial m s).getReg .x20=s.getMem (s.getReg .x17+16) ∧
    (copyInitial m s).getReg .x21=s.getMem (s.getReg .x17+88) ∧
    (copyInitial m s).getReg .x31=s.getMem (s.getReg .x17+88) ∧
    (copyInitial m s).getReg .x19=s.getMem (s.getReg .x17+16) := by
  have fields := incrementSetup_fields (orRun m s)
  simpa only [copyInitial,orRun_register m s .x17 (by simp),orRun_read] using fields

theorem copyInitial_register (m : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x11,.x12,.x18,.x19,.x20,.x21,.x28,.x31]) :
    (copyInitial m s).getReg r=s.getReg r :=
  (incrementSetup_register (orRun m s) r (by simp_all)).trans (orRun_register m s r (by simp_all))

theorem bitWord_and (a b : Bool) : LimbArithmetic.bitWord a &&& LimbArithmetic.bitWord b=LimbArithmetic.bitWord (a && b) := by cases a <;> cases b <;> rfl

theorem copyInitial_carry (m : Nat) (s : State) (negative : Bool)
    (sign : s.getMem (s.getReg .x17+40)=LimbArithmetic.bitWord negative) :
    (copyInitial m s).getReg .x11=LimbArithmetic.bitWord (negative && (value (s.readWords (s.getMem (s.getReg .x17+64)) m) != 0)) := by
  rw [(copyInitial_fields m s).2.1,sign,classify,bitWord_and]
  have boolEq : ((orRun m s).getReg .x12 != 0)=(value (s.readWords (s.getMem (s.getReg .x17+64)) m) != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,ne_eq,orRun_zero]
  rw [boolEq,Bool.and_comm]

def out (s : State) : Word := s.getMem (s.getReg .x17+16)
def quotient (s : State) : Word := s.getMem (s.getReg .x17+80)
def remainder (s : State) : Word := s.getMem (s.getReg .x17+64)

structure Input (s : State) (m k n a d : Nat) (negative : Bool) : Prop where
  mPositive : 0<m
  kPositive : 0<k
  countFits : k≤n
  nBound : n<2^64
  mHeader : s.getMem (s.getReg .x17+32)=BitVec.ofNat 64 m
  kHeader : s.getMem (s.getReg .x17+88)=BitVec.ofNat 64 k
  signHeader : s.getMem (s.getReg .x17+40)=LimbArithmetic.bitWord negative
  quotientDigits : Digits (s.readWords (quotient s) k)
  quotientValue : value (s.readWords (quotient s) k)=a/d
  remainderZero : value (s.readWords (remainder s) m)=0 ↔ a%d=0
  denominator : 0<d
  numerator : a<base^n
  outputRoom : 16≤(out s).toNat
  outputSpace : (out s).toNat+8*n≤2^64
  separated : Digit32Loop.Separate (out s) (quotient s) k
  controlOutside : ∀i<k,s.getReg .x17+16≠out s+BitVec.ofNat 64 (8*i)

theorem Input.carry_value {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    ((copyInitial m s).getReg .x11).toNat=if negative=true ∧ a%d≠0 then 1 else 0 := by
  rw [copyInitial_carry m s negative input.signHeader]
  have eq : (value (s.readWords (remainder s) m) != 0)=(a%d != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,ne_eq,input.remainderZero]
  change (LimbArithmetic.bitWord (negative && (value (s.readWords (remainder s) m) != 0))).toNat=_
  rw [eq]
  cases negative <;> by_cases zero : a%d=0 <;> simp [LimbArithmetic.bitWord,zero]

theorem Input.carry_bit {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative) :
    ((copyInitial m s).getReg .x11).toNat≤1 := by rw [input.carry_value];split <;> omega

end HermiteSVP.Lll.Digit32Floor.Post
