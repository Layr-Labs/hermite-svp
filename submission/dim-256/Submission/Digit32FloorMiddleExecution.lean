import Submission.Digit32FloorMiddleState

namespace HermiteSVP.Lll.Digit32Floor.Middle
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory
open Digit32ShiftMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

structure Ports (whole : Image) (regions : Option MemoryRegions) (s : State) (n m : Nat) : Prop where
  shiftU : Loop.Access .left whole regions (s.getReg .x18) (s.getReg .x20) n
  guard : Write whole regions ((uState n s).getReg .x20)
  divisorPointer : Read whole regions ((uState n s).getReg .x17+8)
  shiftV : Loop.Access .left whole regions ((vInitial n s).getReg .x18) ((vInitial n s).getReg .x20) m
  saveCount : Write whole regions ((vState n m s).getReg .x17+88)
  zeros : Digit32FloorZero.Access whole regions ((qInitial n m s).getReg .x20) (n-m+1)

theorem vInitial_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (n m : Nat) (s : State) (regs : Registers s n m)
    (positive : 0<m) (ordered : m≤n) (bound : n<2^64) (ports : Ports whole regions s n m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) (fuel : Nat) :
    execute whole ((11*n+5)+fuel) s regions=(execute whole fuel (vInitial n s) regions).charge (11*n+5) := by
  have first := Digit32FloorShift.run_at whole offset 63 (Or.inl rfl) bounded placed regions n (by omega) bound s regs.count pc ports.shiftU (5+fuel)
  have last := afterU_at whole offset bounded placed (uState n s)
    (uState_pc n m offset s regs (by omega) bound pc) fuel regions
    (afterU_safe whole regions (uState n s) ports.guard ports.divisorPointer)
  rw [Nat.add_assoc,first,← uState,last,charge_add]
  rfl

theorem vState_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (n m : Nat) (s : State) (regs : Registers s n m)
    (positive : 0<m) (ordered : m≤n) (bound : n<2^64) (ports : Ports whole regions s n m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) (fuel : Nat) :
    execute whole ((11*n+5+11*m)+fuel) s regions=(execute whole fuel (vState n m s) regions).charge (11*n+5+11*m) := by
  have last := Digit32FloorShift.run_at whole offset 79 (Or.inr rfl) bounded placed regions m positive (by omega)
    (vInitial n s) (vInitial_counter n m s regs) (vInitial_pc n m offset s regs (by omega) bound pc) ports.shiftV fuel
  rw [Nat.add_assoc,vInitial_at whole offset bounded placed regions n m s regs positive ordered bound ports pc,last,charge_add]
  rfl

theorem qInitial_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (n m : Nat) (s : State) (regs : Registers s n m)
    (positive : 0<m) (ordered : m≤n) (bound : n<2^64) (ports : Ports whole regions s n m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) (fuel : Nat) :
    execute whole ((11*n+5+11*m+5)+fuel) s regions=(execute whole fuel (qInitial n m s) regions).charge (11*n+5+11*m+5) := by
  rw [Nat.add_assoc,vState_at whole offset bounded placed regions n m s regs positive ordered bound ports pc,
    afterV_at whole offset bounded placed (vState n m s) (vState_pc n m offset s regs positive ordered bound pc) fuel regions
      (afterV_safe whole regions (vState n m s) ports.saveCount),charge_add]
  rfl

theorem qState_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (n m : Nat) (s : State) (regs : Registers s n m)
    (positive : 0<m) (ordered : m≤n) (bound : n<2^64) (ports : Ports whole regions s n m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) (fuel : Nat) :
    execute whole ((11*n+5+11*m+5+4*(n-m+1))+fuel) s regions=
      (execute whole fuel (qState n m s) regions).charge (11*n+5+11*m+5+4*(n-m+1)) := by
  have last := Digit32FloorZero.loop_at whole offset bounded placed regions (n-m+1) (by omega) (qInitial n m s)
    (qInitial_counter n m s regs ordered)
    (by simpa only [Digit32FloorZero.loopPC,show n-m+1≠0 by omega,ite_false] using qInitial_pc n m offset s regs positive ordered bound pc)
    ports.zeros fuel
  rw [Nat.add_assoc,qInitial_at whole offset bounded placed regions n m s regs positive ordered bound ports pc,last,charge_add]
  rfl

theorem run_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (n m : Nat) (s : State) (regs : Registers s n m)
    (positive : 0<m) (ordered : m≤n) (bound : n<2^64) (ports : Ports whole regions s n m)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) (fuel : Nat) :
    execute whole (price n m+fuel) s regions=(execute whole fuel (state n m s) regions).charge (price n m) := by
  rw [price,Nat.add_assoc,qState_at whole offset bounded placed regions n m s regs positive ordered bound ports pc,
    coreSetup_at whole offset bounded placed (qState n m s) (qState_pc n m offset s regs positive ordered bound pc) fuel regions
      (coreSetup_safe whole regions (qState n m s)),charge_add]
  rfl

end HermiteSVP.Lll.Digit32Floor.Middle
