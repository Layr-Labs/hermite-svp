import Submission.Digit32FloorMiddle

namespace HermiteSVP.Lll.Digit32Floor.Middle
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory
open Digit32ShiftMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def uState (n : Nat) (s : State) : State := Loop.repeatRounds .left n s
def vInitial (n : Nat) (s : State) : State := afterU (uState n s)
def vState (n m : Nat) (s : State) : State := Loop.repeatRounds .left m (vInitial n s)
def qInitial (n m : Nat) (s : State) : State := afterV (vState n m s)
def qState (n m : Nat) (s : State) : State := Digit32FloorZero.run (n-m+1) (qInitial n m s)
def state (n m : Nat) (s : State) : State := coreSetup (qState n m s)
def price (n m : Nat) : Nat := 11*n+5+11*m+5+4*(n-m+1)+5

structure Registers (s : State) (n m : Nat) : Prop where
  count : s.getReg .x21=BitVec.ofNat 64 n
  numerator : s.getReg .x22=BitVec.ofNat 64 n
  denominator : s.getReg .x23=BitVec.ofNat 64 m
  destination : s.getReg .x20=s.getReg .x24


theorem uState_register (n : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x4,.x8,.x11,.x18,.x20,.x21]) :
    (uState n s).getReg r=s.getReg r := Loop.repeat_register .left n s r apart

theorem vInitial_register (n : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x4,.x8,.x11,.x18,.x20,.x21]) :
    (vInitial n s).getReg r=s.getReg r :=
  (afterU_register (uState n s) r (by simp_all)).trans (uState_register n s r apart)

theorem vState_register (n m : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x4,.x8,.x11,.x18,.x20,.x21]) :
    (vState n m s).getReg r=s.getReg r :=
  (Loop.repeat_register .left m (vInitial n s) r apart).trans (vInitial_register n s r apart)

theorem qInitial_register (n m : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x4,.x8,.x11,.x18,.x20,.x21,.x31]) :
    (qInitial n m s).getReg r=s.getReg r :=
  (afterV_register (vState n m s) r (by simp_all)).trans (vState_register n m s r (by simp_all))

theorem qState_register (n m : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x4,.x8,.x11,.x18,.x20,.x21,.x31]) :
    (qState n m s).getReg r=s.getReg r :=
  (Digit32FloorZero.run_register _ (qInitial n m s) r (by simp_all)).trans (qInitial_register n m s r apart)

theorem state_register (n m : Nat) (s : State) (r : Reg) (reserved : r=.x1 ∨ r=.x17 ∨ r=.x29 ∨ r=.x30) :
    (state n m s).getReg r=s.getReg r :=
  (coreSetup_register (qState n m s) r (by rcases reserved with rfl|rfl|rfl|rfl <;> simp)).trans
    (qState_register n m s r (by rcases reserved with rfl|rfl|rfl|rfl <;> simp))

theorem vInitial_counter (n m : Nat) (s : State) (regs : Registers s n m) :
    (vInitial n s).getReg .x21=BitVec.ofNat 64 m := by
  rw [vInitial,(afterU_fields _).2.2.1,uState_register n s .x23 (by simp),regs.denominator]

theorem vInitial_out (n : Nat) (s : State) : (vInitial n s).getReg .x20=s.getReg .x25 := by
  rw [vInitial,(afterU_fields _).2.1,uState_register n s .x25 (by simp)]

theorem qInitial_counter (n m : Nat) (s : State) (regs : Registers s n m) (ordered : m≤n) :
    (qInitial n m s).getReg .x21=BitVec.ofNat 64 (n-m+1) := by
  rw [qInitial,(afterV_fields _).1,vState_register n m s .x22 (by simp),vState_register n m s .x23 (by simp),regs.numerator,regs.denominator]
  have equation : n=(n-m)+m := by omega
  conv_lhs => lhs;lhs;rw [equation,BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]
  exact (BitVec.ofNat_add (n-m) 1).symm

theorem qInitial_out (n m : Nat) (s : State) : (qInitial n m s).getReg .x20=s.getReg .x26 := by
  rw [qInitial,(afterV_fields _).2.2,vState_register n m s .x26 (by simp)]

theorem state_fields (n m : Nat) (s : State) (regs : Registers s n m) :
    (state n m s).getReg .x18=s.getReg .x24 ∧ (state n m s).getReg .x19=s.getReg .x25 ∧
    (state n m s).getReg .x20=s.getReg .x26 ∧ (state n m s).getReg .x21=BitVec.ofNat 64 n ∧
    (state n m s).getReg .x22=BitVec.ofNat 64 m := by
  have fields := coreSetup_fields (qState n m s)
  simpa only [state,qState_register n m s .x24 (by simp),qState_register n m s .x25 (by simp),
    qState_register n m s .x26 (by simp),qState_register n m s .x22 (by simp),qState_register n m s .x23 (by simp),
    regs.numerator,regs.denominator] using fields

theorem uState_pc (n m offset : Nat) (s : State) (regs : Registers s n m) (positive : 0<n) (bound : n<2^64)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) :
    (uState n s).pc=BitVec.ofNat 64 (4096+4*(offset+74)) := by
  exact Loop.repeat_pc .left (offset+63) n bound s regs.count
    (by simpa only [Loop.loopPC,show n≠0 by omega,ite_false] using pc)

theorem vInitial_pc (n m offset : Nat) (s : State) (regs : Registers s n m) (positive : 0<n) (bound : n<2^64)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) :
    (vInitial n s).pc=BitVec.ofNat 64 (4096+4*(offset+79)) := by
  rw [vInitial,afterU_pc,uState_pc n m offset s regs positive bound pc];bv_omega

theorem vState_pc (n m offset : Nat) (s : State) (regs : Registers s n m) (positive : 0<m) (ordered : m≤n)
    (bound : n<2^64) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) :
    (vState n m s).pc=BitVec.ofNat 64 (4096+4*(offset+90)) := by
  exact Loop.repeat_pc .left (offset+79) m (by omega) (vInitial n s) (vInitial_counter n m s regs)
    (by simpa only [Loop.loopPC,show m≠0 by omega,ite_false] using vInitial_pc n m offset s regs (by omega) bound pc)

theorem qInitial_pc (n m offset : Nat) (s : State) (regs : Registers s n m) (positive : 0<m) (ordered : m≤n)
    (bound : n<2^64) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) :
    (qInitial n m s).pc=BitVec.ofNat 64 (4096+4*(offset+95)) := by
  rw [qInitial,afterV_pc,vState_pc n m offset s regs positive ordered bound pc];bv_omega

theorem qState_pc (n m offset : Nat) (s : State) (regs : Registers s n m) (positive : 0<m) (ordered : m≤n)
    (bound : n<2^64) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) :
    (qState n m s).pc=BitVec.ofNat 64 (4096+4*(offset+99)) := by
  apply Digit32FloorZero.run_pc offset (n-m+1) (by omega) (qInitial n m s) (qInitial_counter n m s regs ordered)
  simpa only [Digit32FloorZero.loopPC,show n-m+1≠0 by omega,ite_false] using qInitial_pc n m offset s regs positive ordered bound pc

theorem state_pc (n m offset : Nat) (s : State) (regs : Registers s n m) (positive : 0<m) (ordered : m≤n)
    (bound : n<2^64) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) :
    (state n m s).pc=BitVec.ofNat 64 (4096+4*(offset+104)) := by
  rw [state,coreSetup_pc,qState_pc n m offset s regs positive ordered bound pc];bv_omega

end HermiteSVP.Lll.Digit32Floor.Middle
