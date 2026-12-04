import RiscvCandidate.MainLovaszBlocks
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The actual magnitude comparator, specialized to the main workspace. -/
private theorem run_workCompareWithLength (state : State) (leftSlot rightSlot : Nat) (left right : Int)
    (limbCap : Nat)
    (leftFits : ∀ sign digits, Stores state (workSlot leftSlot) sign digits →
      signedLimbValue sign digits = left → digits.length ≤ limbCap)
    (rightFits : ∀ sign digits, Stores state (workSlot rightSlot) sign digits →
      signedLimbValue sign digits = right → digits.length ≤ limbCap)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 566))
    (lhs : state.getReg .x11 = workSlot leftSlot)
    (rhs : state.getReg .x12 = workSlot rightSlot)
    (leftStored : StoresInt state (workSlot leftSlot) left)
    (rightStored : StoresInt state (workSlot rightSlot) right)
    (leftInside : leftSlot < 288) (rightInside : rightSlot < 288) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 10 * limbCap + 7 ∧
      finish.getReg .x10 = ProgramCompare.compareWord left.natAbs right.natAbs ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ WorkEffect state finish [] := by
  obtain ⟨leftSign,leftDigits,leftStored,leftEq⟩ := leftStored
  obtain ⟨rightSign,rightDigits,rightStored,rightEq⟩ := rightStored
  obtain ⟨finish,steps,run,budget,result⟩ := ProgramCompare.run_compare state leftSign rightSign
    leftDigits rightDigits pc (by rwa [lhs]) (by rwa [rhs])
    (by rw [lhs]; exact workSlot_safe _ leftInside)
    (by rw [rhs]; exact workSlot_safe _ rightInside)
  have leftMagnitude : limbValue leftDigits = left.natAbs := by
    rw [← leftEq, signedLimbValue_natAbs]
  have rightMagnitude : limbValue rightDigits = right.natAbs := by
    rw [← rightEq, signedLimbValue_natAbs]
  refine ⟨finish,steps,run,?_,?_,result.2.2.2,?_⟩
  · have maxLength : max leftDigits.length rightDigits.length ≤ limbCap :=
      max_le (leftFits _ _ leftStored leftEq) (rightFits _ _ rightStored rightEq)
    omega
  · simpa only [leftMagnitude,rightMagnitude] using result.1
  · apply WorkEffect.of_memory ?_ result.2.1
    intro reg main
    apply result.2.2.1 <;> intro equal <;> subst reg <;> simp [MainRegister] at main

/-- The actual magnitude comparator, specialized to the main workspace. -/
theorem run_workCompare (state : State) (leftSlot rightSlot : Nat) (left right : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 566))
    (lhs : state.getReg .x11 = workSlot leftSlot)
    (rhs : state.getReg .x12 = workSlot rightSlot)
    (leftStored : StoresInt state (workSlot leftSlot) left)
    (rightStored : StoresInt state (workSlot rightSlot) right)
    (leftInside : leftSlot < 288) (rightInside : rightSlot < 288) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 2567 ∧
      finish.getReg .x10 = ProgramCompare.compareWord left.natAbs right.natAbs ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ WorkEffect state finish [] := by
  exact run_workCompareWithLength state leftSlot rightSlot left right 256
    (fun _ _ stored _ => stored.2.2.1) (fun _ _ stored _ => stored.2.2.1)
    pc lhs rhs leftStored rightStored leftInside rightInside

theorem run_workCompareBounded (state : State) (leftSlot rightSlot : Nat) (left right : Int)
    (operandBits : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 566))
    (lhs : state.getReg .x11 = workSlot leftSlot)
    (rhs : state.getReg .x12 = workSlot rightSlot)
    (leftStored : StoresInt state (workSlot leftSlot) left)
    (rightStored : StoresInt state (workSlot rightSlot) right)
    (leftBound : left.natAbs ≤ 2^operandBits) (rightBound : right.natAbs ≤ 2^operandBits)
    (leftInside : leftSlot < 288) (rightInside : rightSlot < 288) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 10*(operandBits/32+1)+7 ∧
      finish.getReg .x10 = ProgramCompare.compareWord left.natAbs right.natAbs ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ WorkEffect state finish [] := by
  apply run_workCompareWithLength state leftSlot rightSlot left right (operandBits/32+1)
    _ _ pc lhs rhs leftStored rightStored leftInside rightInside
  · intro sign digits stored equal
    exact LimbCapacity.stored_length_le state _ sign digits operandBits stored (by rwa [equal])
  · intro sign digits stored equal
    exact LimbCapacity.stored_length_le state _ sign digits operandBits stored (by rwa [equal])

def branchEnd (state : State) : State := execInstrBr state (.BLT .x10 .x0 12)

theorem run_branch (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 336)) :
    Runs Program.image state (branchEnd state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 336 (.base (.BLT .x10 .x0 12))
    (by decide) pc (by rfl)) (by rfl)

theorem branchEnd_pc (state : State) (left right : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 336))
    (comparison : state.getReg .x10 = ProgramCompare.compareWord left right) :
    (branchEnd state).pc =
      BitVec.ofNat 64 (4096 + 4 * if left < right then 339 else 337) := by
  by_cases less : left < right <;> by_cases greater : right < left <;>
    simp [branchEnd, execInstrBr, pc_set, reg_zero, comparison, ProgramCompare.compareWord,
      less, greater, pc, signExtend13]

theorem branchEnd_memory (state : State) (address : Word) :
    (branchEnd state).getMem address = state.getMem address := by
  simp only [branchEnd, execInstrBr]
  split <;> rfl

theorem branchEnd_registers (state : State) (reg : Reg) :
    (branchEnd state).getReg reg = state.getReg reg := by
  simp only [branchEnd, execInstrBr]
  split <;> rfl

theorem branchEnd_effect (state : State) : WorkEffect state (branchEnd state) [] :=
  WorkEffect.of_memory (fun reg _ => branchEnd_registers state reg) (branchEnd_memory state)

end HermiteSVP.RiscvCandidate.MainLovasz
