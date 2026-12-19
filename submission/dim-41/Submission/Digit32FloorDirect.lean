import Submission.Digit32FloorPostComplete

namespace HermiteSVP.Lll.Digit32Floor
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def directRun (s : State) : State := Digit32TrimCell.run 1 s
def directSteps (s : State) : Nat := Digit32TrimCell.steps 1 s

structure DirectInput (s : State) (output : Word) (capacity : Nat) (negative : Bool) (expected : Int) : Prop where
  capacityPositive : 0<capacity
  count : s.getReg .x31=1
  outputBase : s.getReg .x19=output
  outputEnd : s.getReg .x20=output
  sign : s.getReg .x28=LimbArithmetic.bitWord negative
  digit : Digit (s.getMem output)
  value : Digit32FloorMath.signedNat negative (s.getMem output).toNat=expected
  room : 16≤output.toNat
  space : output.toNat+8≤2^64

theorem DirectInput.last {s : State} {output : Word} {capacity : Nat} {negative : Bool} {expected : Int}
    (input : DirectInput s output capacity negative expected) :
    s.getReg .x20=s.getReg .x19+BitVec.ofNat 64 (8*(1-1)) := by
  rw [input.outputEnd,input.outputBase]
  exact (BitVec.add_zero output).symm

theorem DirectInput.run_value {s : State} {output : Word} {capacity : Nat} {negative : Bool} {expected : Int}
    (input : DirectInput s output capacity negative expected) : Digit32Cell.value (directRun s) output=expected := by
  have exact := Digit32TrimCell.run_value 1 (by decide) (by decide) s input.count input.last negative input.sign
    (by rw [input.outputBase];exact input.room) (by rw [input.outputBase];exact input.space)
  rw [input.outputBase] at exact
  change Digit32Cell.value (directRun s) output=Digit32FloorMath.signedNat negative (s.getMem output).toNat at exact
  exact exact.trans input.value

theorem DirectInput.run_valid {s : State} {output : Word} {capacity : Nat} {negative : Bool} {expected : Int}
    (input : DirectInput s output capacity negative expected) : Digit32Cell.Valid (directRun s) output capacity := by
  have exact := Digit32TrimCell.run_valid 1 capacity (by decide) (by decide) (by have h:=input.capacityPositive;omega)
    s input.count input.last negative input.sign (by rw [input.outputBase];exact input.room)
    (by rw [input.outputBase];exact input.space)
    (by
      rw [input.outputBase]
      intro w h
      have same : w=s.getMem output := by
        simpa only [MachineState.readWords_succ,MachineState.readWords_zero,List.mem_singleton] using h
      subst w
      exact input.digit)
  rw [input.outputBase] at exact
  exact exact

theorem direct_register (s : State) (r : Reg) (reserved : r=.x1 ∨ r=.x17 ∨ r=.x29 ∨ r=.x30) :
    (directRun s).getReg r=s.getReg r := Digit32TrimCell.run_register 1 s r
      (by rcases reserved with rfl|rfl|rfl|rfl <;> simp)

theorem DirectInput.run_pointer {s : State} {output : Word} {capacity : Nat} {negative : Bool} {expected : Int}
    (input : DirectInput s output capacity negative expected) : (directRun s).getReg .x20=output := by
  rw [directRun,Digit32TrimCell.run_pointer,input.outputBase]

theorem direct_steps_bound (s : State) : directSteps s≤10 := Digit32TrimCell.steps_bound 1 s (by decide)

theorem DirectInput.run_pc {s : State} {output : Word} {capacity : Nat} {negative : Bool} {expected : Int}
    (input : DirectInput s output capacity negative expected) (offset : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+238))) :
    (directRun s).pc=BitVec.ofNat 64 (4096+4*(offset+251)) :=
  Digit32TrimCell.run_pc 1 (by decide) (by decide) s input.count input.last (offset+238) pc

theorem DirectInput.run_frame {s : State} {output : Word} {capacity : Nat} {negative : Bool} {expected : Int}
    (input : DirectInput s output capacity negative expected) (address : Word)
    (lengthApart : address≠output-16) (signApart : address≠output-8) :
    (directRun s).getMem address=s.getMem address :=
  Digit32TrimCell.run_frame 1 (by decide) s input.count address
    (by rw [input.outputBase];exact lengthApart) (by rw [input.outputBase];exact signApart)

theorem direct_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (s : State) (output : Word) (capacity : Nat) (negative : Bool) (expected : Int)
    (input : DirectInput s output capacity negative expected)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+238)))
    (read : Post.Read whole regions output) (lengthWrite : Post.Write whole regions (output-16))
    (signWrite : Post.Write whole regions (output-8)) (fuel : Nat) :
    execute whole (directSteps s+fuel) s regions=(execute whole fuel (directRun s) regions).charge (directSteps s) := by
  apply Digit32TrimCell.run_at whole (offset+238) (by omega)
    (by intro j hj;rw [Nat.add_assoc,placed (238+j) (by omega)];interval_cases j <;> rfl)
    regions 1 (by decide) (by decide) s input.count input.last pc
  · intro i hi
    have zero : i=0 := by omega
    subst i
    simpa only [Post.Read,input.outputBase,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using read
  · rw [input.outputBase];exact lengthWrite.1
  · rw [input.outputBase];exact signWrite.1
  · rw [input.outputBase];exact lengthWrite.2
  · rw [input.outputBase];exact signWrite.2

end HermiteSVP.Lll.Digit32Floor
