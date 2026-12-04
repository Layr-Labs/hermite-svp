import RiscvCandidate.MainLovaszCalls
import RiscvCandidate.ProgramSetWordStored
import RiscvCandidate.LcmpCode
import RiscvCandidate.ExactDivWork

/-!
Small helpers shared by the Lovász-test proofs. (The former `d_k² · p_k` multiplication
path through instruction 329 is replaced by the fused test block in `LcmpCode`.)
-/
namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ProgramSetWord
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg =
      if reg = .x0 then 0 else if reg = dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg, MachineState.getReg]
private theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc = word := rfl
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg = state.getReg reg := rfl
private theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address = state.getMem address := rfl
private theorem reg_zero (state : State) : state.getReg .x0 = 0#64 := rfl

theorem WorkEffect.mono {a b : State} {small large : List Nat} (effect : WorkEffect a b small)
    (inside : ∀ x ∈ small, x ∈ large) : WorkEffect a b large :=
  ⟨effect.main, fun index bound outside => effect.memory index bound (fun h => outside (inside _ h))⟩

end HermiteSVP.RiscvCandidate.MainLovasz
