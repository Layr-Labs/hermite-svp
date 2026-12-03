import RiscvCandidate.MainLovaszCompare
import RiscvCandidate.LovaszCycles

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure Control (state : State) (k : Nat) : Prop where
  index : state.getReg .x19 = BitVec.ofNat 64 k
  previous : state.getReg .x20 = BitVec.ofNat 64 (k-1)
  next : state.getReg .x24 = BitVec.ofNat 64 (k+1)
  stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop

theorem Control.after {first second : State} {k : Nat}
    (control : Control first k) (effect : MainPreserved first second) : Control second k :=
  ⟨(effect .x19 (by simp [MainRegister])).trans control.index,
   (effect .x20 (by simp [MainRegister])).trans control.previous,
   (effect .x24 (by simp [MainRegister])).trans control.next,
   (effect .x2 (by simp [MainRegister])).trans control.stack⟩

structure CallResult (start finish : State) (block : CallBlock) (k : Nat) (value : Int) : Prop where
  stored : StoresInt finish (workSlot (destination block k)) value
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * returnIndex block)
  effect : WorkEffect start finish [destination block k]

theorem call_indices (block : CallBlock) (k : Nat) (bound : k < 8) :
    destination block k < 288 ∧ leftIndex block k < 288 ∧ rightIndex block k < 288 := by
  cases block <;> simp [destination,leftIndex,rightIndex] <;> omega

theorem return_aligned (block : CallBlock) :
    BitVec.ofNat 64 (4096 + 4 * returnIndex block) &&& ~~~(1#64) =
      BitVec.ofNat 64 (4096 + 4 * returnIndex block) := by
  cases block <;> rfl

def IsMul (block : CallBlock) : Prop :=
  block = .adjacent ∨ block = .coefficientSquare ∨ block = .pivotSquare

theorem mul_properties (block : CallBlock) (mul : IsMul block) (k : Nat) (bound : k < 8) :
    callTarget block = 707 ∧ block ≠ .compare ∧ block ≠ .savePivot ∧
      block ≠ .saveCoefficient ∧ block ≠ .pivotCopy ∧
      leftIndex block k ≠ destination block k ∧ rightIndex block k ≠ destination block k ∧
      (callInstructions block).length ≤ 12 := by
  rcases mul with rfl|rfl|rfl <;>
    simp [callTarget,leftIndex,rightIndex,destination,callInstructions] <;> omega

theorem run_mulCall (block : CallBlock) (state : State) (k : Nat) (left right : Int)
    (leftBits rightBits : Nat) (mul : IsMul block) (bound : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * callIndex block))
    (control : Control state k)
    (lhs : StoresInt state (workSlot (leftIndex block k)) left)
    (rhs : StoresInt state (workSlot (rightIndex block k)) right)
    (leftBound : left.natAbs ≤ 2^leftBits) (rightBound : right.natAbs ≤ 2^rightBits)
    (capacity : leftBits/32+1 + (rightBits/32+1) ≤ 256) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ ProgramMul.multiplicationCallBudget (leftBits/32+1) (rightBits/32+1) + 12 ∧
      CallResult state finish block k (left*right) := by
  have properties := mul_properties block mul k bound
  have indices := call_indices block k bound
  have args := callEnd_arguments block state k control.index control.previous control.next
  have prepare := callEnd_effect block state
  have fields := callEnd_control block state pc
  obtain ⟨finish,steps,cycles,run,budget,result⟩ :=
    run_workMul (callEnd block state) (destination block k) (leftIndex block k) (rightIndex block k)
      left right leftBits rightBits (by simpa only [properties.1] using fields.1)
      (args.1 properties.2.1) args.2.1
      (args.2.2 properties.2.2.1 properties.2.2.2.1 properties.2.2.2.2.1)
      (prepare.frame _ indices.2.1 (by simp) lhs)
      (prepare.frame _ indices.2.2 (by simp) rhs)
      indices.1 indices.2.1 indices.2.2 properties.2.2.2.2.2.1 properties.2.2.2.2.2.2.1
      leftBound rightBound capacity (control.after prepare.main).stack
  refine ⟨finish,(callInstructions block).length+steps,(callInstructions block).length+cycles,
    (run_callSetup block state pc).thenDo run, by have h:=properties.2.2.2.2.2.2.2; omega,
    ⟨result.stored,?_,?_⟩⟩
  · rw [result.pc,fields.2,return_aligned]
  · simpa [destination] using prepare.trans result.effect

theorem run_sumCallBits (state : State) (k : Nat) (left right : Int) (bits : Nat) (bound : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 313))
    (control : Control state k)
    (lhs : StoresInt state (workSlot 256) left)
    (rhs : StoresInt state (workSlot 257) right)
    (leftBound : left.natAbs ≤ 2^bits) (rightBound : right.natAbs ≤ 2^bits) (cap : bits ≤ 7000) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ addSubCallBudget bits + 4 ∧
      CallResult state finish .sum k (left+right) := by
  have args := callEnd_arguments .sum state k control.index control.previous control.next
  have prepare := callEnd_effect .sum state
  have fields := callEnd_control .sum state pc
  obtain ⟨finish,steps,run,budget,result⟩ :=
    run_workAddSubBounded (callEnd .sum state) 278 256 257 left right false bits
      fields.1 (args.1 (by decide)) args.2.1 (args.2.2 (by decide) (by decide) (by decide))
      (prepare.frame _ (by decide) (by simp) lhs)
      (prepare.frame _ (by decide) (by simp) rhs)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      leftBound rightBound (by omega) (control.after prepare.main).stack
  refine ⟨finish,4+steps,(run_callSetup .sum state pc).thenDo run,by omega,
    ⟨result.stored,?_,?_⟩⟩
  · rw [result.pc,fields.2,return_aligned]
  · simpa [destination] using prepare.trans result.effect


theorem run_sumCall (state : State) (k : Nat) (left right : Int) (bound : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 313))
    (control : Control state k)
    (lhs : StoresInt state (workSlot 256) left)
    (rhs : StoresInt state (workSlot 257) right)
    (leftBound : left.natAbs ≤ 2^lovaszProductBits k) (rightBound : right.natAbs ≤ 2^lovaszProductBits k) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ addSubCallBudget (lovaszProductBits k) + 4 ∧
      CallResult state finish .sum k (left+right) :=
  run_sumCallBits state k left right (lovaszProductBits k) bound pc control lhs rhs leftBound rightBound
    (by unfold lovaszProductBits; omega)

end HermiteSVP.RiscvCandidate.MainLovasz
