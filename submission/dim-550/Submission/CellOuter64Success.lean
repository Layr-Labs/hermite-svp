import Submission.CellIo64WideOutputLoops

set_option autoImplicit false
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution ControlLoop64

def successBlock : List Instr := [.ADDI .x5 .x0 1,.ADDI .x10 .x0 0]
def successState (s : State) : State := runBlock successBlock s

theorem success_memory (s : State) : (successState s).mem=s.mem := rfl
theorem success_register (s : State) (r : Reg) (apart : r≠.x5 ∧ r≠.x10) : (successState s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem success_values (s : State) : (successState s).getReg .x5=1 ∧ (successState s).getReg .x10=0 := ⟨rfl,rfl⟩
theorem success_pc (s : State) (pc : s.pc=pcAt 3019) : (successState s).pc=pcAt 3021 := by
  have advance := block_pc successBlock (SignedControl.advances_of_all _ (by rfl)) s
  change (successState s).pc=s.pc+8 at advance
  rw [advance,pc];rfl

theorem success_at (regions : Option MemoryRegions) (s : State) (pc : s.pc=pcAt 3019) (extra : Nat) :
    execute CellImage64.image (extra+3) s regions={exit:=.success,state:=successState s,cycles:=3} := by
  have front : Cps CellImage64.image regions s (successState s) 2 2 := by
    intro fuel
    exact registerBlock_at successBlock (by simp [successBlock,pureRegister]) CellImage64.image 3019 (by decide)
      (CellImage64.decoded_slice CellImage64.image 3019 successBlock (by rfl)) s pc fuel regions
  have fetch : fetch CellImage64.image (successState s)=some (.base .ECALL) :=
    fetch_of_code CellImage64.image (successState s) 3021 (.base .ECALL) (by decide) (success_pc s pc) (by rfl)
  have halted : execute CellImage64.image (extra+1) (successState s) regions=
      {exit:=.success,state:=successState s,cycles:=1} := by
    simp [execute,fetch,(success_values s).1,(success_values s).2]
  rw [show extra+3=2+(extra+1) by omega,front,halted]
  rfl

end HermiteSVP.Lll.CellOuter64
