import Submission.Digit32Floor
import Submission.Digit32FloorMath
import Submission.Digit32AddSubArray

namespace HermiteSVP.Lll.Digit32Floor
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory
open Digit32AddSubControl
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def incrementRun (count : Nat) (s : State) : State := repeatRounds .addTail count s

theorem increment_fragment (whole : Image) (offset : Nat)
    (placed : ∀j<251,whole.code[offset+j]?=image.code[j]?) :
    Fragment .addTail whole (offset+221) := by
  constructor
  · intro i hi
    change i<6 at hi
    rw [Nat.add_assoc,placed (221+i) (by omega)]
    interval_cases i <;> rfl
  · intro j hj
    have shift : offset+221+Kind.steps .addTail+j=offset+(227+j) := by change offset+221+6+j=offset+(227+j);omega
    rw [shift,placed (227+j) (by omega)]
    interval_cases j <;> rfl
  · have shift : offset+221+Kind.steps .addTail+4=offset+231 := by change offset+221+6+4=offset+231;omega
    rw [shift,placed 231 (by decide)]
    rfl

theorem increment_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=image.code[j]?)
    (s : State) (count : Nat) (positive : 0<count) (countBound : count<2^64)
    (counter : s.getReg .x21=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+221))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (access : Access .addTail whole regions (s.getReg .x18) (s.getReg .x19) (s.getReg .x20) count) :
    execute whole (11*count+fuel) s regions=
      (execute whole fuel (incrementRun count s) regions).charge (11*count) := by
  exact loop_at .addTail whole (offset+221) (by change offset+221+6+5<2^40;omega)
    (increment_fragment whole offset placed) regions count countBound s counter
    (by simpa only [loopPC,show count≠0 by omega,ite_false] using pc) access fuel

theorem increment_values (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) count)
    (digits : Digits (s.readWords (s.getReg .x18) count)) (bit : (s.getReg .x11).toNat≤1) :
    Digits ((incrementRun count s).readWords (s.getReg .x20) count) ∧
    ((incrementRun count s).getReg .x11).toNat≤1 ∧
    value ((incrementRun count s).readWords (s.getReg .x20) count)+
      base^count*((incrementRun count s).getReg .x11).toNat=
        value (s.readWords (s.getReg .x18) count)+(s.getReg .x11).toNat := by
  have noB : Kind.binary .addTail=true → Digit32Loop.Separate (s.getReg .x20) (s.getReg .x19) count := by simp [Kind.binary]
  have spec := Digit32FloorMath.increment_spec (s.readWords (s.getReg .x18) count) (s.getReg .x11) digits bit
  rw [incrementRun,repeat_array .addTail count s nowrap apart noB,(repeat_effect .addTail count s nowrap apart noB).2]
  exact ⟨spec.2.1,spec.2.2.1,by simpa only [result,Kind.array,readWords_length] using spec.2.2.2⟩

theorem increment_frame (count : Nat) (s : State) (address : Word)
    (outside : ∀i<count,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)) :
    (incrementRun count s).getMem address=s.getMem address :=
  repeat_frame .addTail count s address outside

theorem increment_register (count : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11,.x18,.x19,.x20,.x21]) :
    (incrementRun count s).getReg r=s.getReg r := repeat_register .addTail count s r apart

theorem increment_pointers (count : Nat) (s : State) :
    (incrementRun count s).getReg .x18=s.getReg .x18+BitVec.ofNat 64 (8*count) ∧
    (incrementRun count s).getReg .x19=s.getReg .x19+BitVec.ofNat 64 (8*count) ∧
    (incrementRun count s).getReg .x20=s.getReg .x20+BitVec.ofNat 64 (8*count) :=
  repeat_pointers .addTail count s

theorem increment_pc (offset count : Nat) (countBound : count<2^64) (positive : 0<count) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+221))) :
    (incrementRun count s).pc=BitVec.ofNat 64 (4096+4*(offset+232)) := by
  exact repeat_pc .addTail (offset+221) count countBound s counter
    (by simpa only [loopPC,show count≠0 by omega,ite_false] using pc)

end HermiteSVP.Lll.Digit32Floor
