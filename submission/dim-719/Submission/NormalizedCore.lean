import Submission.NormalizedCoreEntry
import Submission.NormalizedLoopExecution

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedCore
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32 Digit32MemorySplice NormalizedBufferInvariant

def state (s : State) (n m : Nat) : State :=
  NormalizedQuotientMemory.run m (n-m+1) (NormalizedEntry.state s)
def steps (s : State) (n m : Nat) : Nat :=
  NormalizedEntry.steps s+NormalizedLoopExecution.steps m (n-m+1) (NormalizedEntry.state s)
def cycles (s : State) (n m : Nat) : Nat :=
  NormalizedEntry.steps s+NormalizedLoopExecution.cycles m (n-m+1) (NormalizedEntry.state s)

structure Input (s : State) (u v q : Word) (n m : Nat) : Prop where
  layout : Layout u v q m (n-m+1)
  registers : NormalizedCoreEntry.Registers s u v q n m
  ordered : m≤n
  uDigits : Digits (s.readWords u (n+1))
  vDigits : Digits (s.readWords v m)
  qDigits : Digits (s.readWords q (n-m+1))
  qZero : value (s.readWords q (n-m+1))=0
  normalized : base/2≤(s.getMem (atOffset v (m-1))).toNat
  bound : value (s.readWords u (n+1))<value (s.readWords v m)*base^(n-m+1)

theorem Input.initial {s : State} {u v q : Word} {n m : Nat} (input : Input s u v q n m) :
    Invariant (NormalizedEntry.state s) u v q m (n-m+1) (n-m+1)
      (value (s.readWords u (n+1))) (value (s.readWords v m)) :=
  NormalizedCoreEntry.initial input.layout input.registers input.ordered input.uDigits input.vDigits
    input.qDigits input.qZero input.normalized input.bound

theorem state_invariant {s : State} {u v q : Word} {n m : Nat} (input : Input s u v q n m) :
    Invariant (state s n m) u v q m (n-m+1) 0
      (value (s.readWords u (n+1))) (value (s.readWords v m)) :=
  NormalizedQuotientMemory.run_invariant input.layout input.initial

theorem state_exact {s : State} {u v q : Word} {n m : Nat} (input : Input s u v q n m) :
    value ((state s n m).readWords q (n-m+1))=value (s.readWords u (n+1))/value (s.readWords v m) ∧
    value ((state s n m).readWords u (n+1))=value (s.readWords u (n+1))%value (s.readWords v m) := by
  have size : m+(n-m+1)=n+1 := by have h := input.ordered;omega
  simpa only [size] using (state_invariant input).complete

theorem state_digits {s : State} {u v q : Word} {n m : Nat} (input : Input s u v q n m) :
    Digits ((state s n m).readWords q (n-m+1)) ∧ Digits ((state s n m).readWords u (n+1)) := by
  have final := state_invariant input
  have size : m+(n-m+1)=n+1 := by have h := input.ordered;omega
  exact ⟨final.qDigits,by simpa only [size] using final.uDigits⟩

theorem state_divisor {s : State} {u v q : Word} {n m : Nat} (input : Input s u v q n m) :
    (state s n m).readWords v m=s.readWords v m :=
  (NormalizedQuotientMemory.run_divisor input.layout input.initial).trans (NormalizedCoreEntry.state_read s v m)

theorem state_frame {s : State} {u v q : Word} {n m : Nat} (input : Input s u v q n m)
    (address : Word) (outsideU : ∀ i<n+1,address≠atOffset u i)
    (outsideQ : ∀ i<n-m+1,address≠atOffset q i) : (state s n m).getMem address=s.getMem address := by
  have size : m+(n-m+1)=n+1 := by have h := input.ordered;omega
  exact (NormalizedQuotientMemory.run_frame input.layout input.initial address
    (by simpa only [size] using outsideU) outsideQ).trans (NormalizedCoreEntry.state_mem s address)

def Reserved (r : Reg) : Prop :=
  r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x10,.x11,.x18,.x20,.x21,.x23,.x24,.x25,.x26,.x27,.x28,.x31]

theorem state_register (s : State) (n m : Nat) (r : Reg) (apart : Reserved r) :
    (state s n m).getReg r=s.getReg r := by
  rw [state,NormalizedQuotientMemory.run_register _ _ _ r
    (by simp_all [Reserved,NormalizedQuotient.Reserved]) (by simp_all [Reserved]),
    NormalizedEntry.state_reserved s r (by simp_all [Reserved])]

theorem state_pointers {s : State} {u v q : Word} {n m : Nat} (input : Input s u v q n m) :
    (state s n m).getReg .x19=v ∧ (state s n m).getReg .x21=q ∧
    (state s n m).getReg .x22=BitVec.ofNat 64 m := by
  have final := (state_invariant input).header
  exact ⟨final.divisor,final.quotient,final.dimension⟩

theorem steps_bound (s : State) (n m : Nat) : steps s n m≤13+(n-m+1)*(29*m+59) := by
  have entry := NormalizedEntry.steps_bound s
  have body := NormalizedLoopExecution.steps_bound m (n-m+1) (NormalizedEntry.state s)
  unfold steps
  omega

theorem cycles_bound (s : State) (n m : Nat) : cycles s n m≤13+(n-m+1)*(30*m+65) := by
  have entry := NormalizedEntry.steps_bound s
  have body := NormalizedLoopExecution.cycles_bound m (n-m+1) (NormalizedEntry.state s)
  unfold cycles
  omega

theorem budget_bound (s : State) (n m : Nat) : cycles s n m≤16+(n-m+1)*(30*m+100) := by
  have actual := cycles_bound s n m
  have allowance : (n-m+1)*(30*m+65)≤(n-m+1)*(30*m+100) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem entry_loop_pc (s : State) (n m start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (NormalizedEntry.state s).pc=NormalizedLoopExecution.loopPC start (n-m+1) := by
  simpa [NormalizedLoopExecution.loopPC] using NormalizedEntry.state_pc s start pc

theorem state_pc {s : State} {u v q : Word} {n m : Nat} (input : Input s u v q n m) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (state s n m).pc=BitVec.ofNat 64 (4096+4*(start+101)) :=
  NormalizedLoopExecution.run_pc input.layout input.initial (entry_loop_pc s n m start pc)

theorem run_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (regions : Option MemoryRegions) (s : State) (u v q : Word) (n m : Nat)
    (input : Input s u v q n m)
    (buffers : NormalizedQuotientSafety.Buffers image regions u v q m (n-m+1))
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) :
    execute image (steps s n m+fuel) s regions=
      (execute image fuel (state s n m) regions).charge (cycles s n m) := by
  have safe := NormalizedCoreEntry.safe input.registers input.layout.mPositive buffers.divisor
  have runEntry := NormalizedEntry.entry_at image start bounded codeAt s pc
    (NormalizedLoopExecution.steps m (n-m+1) (NormalizedEntry.state s)+fuel) regions safe.1 safe.2
  have runBody := NormalizedLoopExecution.loop_at image start bounded codeAt regions
    (NormalizedEntry.state s) u v q m (n-m+1) (n-m+1)
    (value (s.readWords u (n+1))) (value (s.readWords v m))
    input.layout input.initial buffers (entry_loop_pc s n m start pc) fuel
  rw [steps,Nat.add_assoc,runEntry,runBody,charge_add]
  rfl

end HermiteSVP.Lll.NormalizedCore
