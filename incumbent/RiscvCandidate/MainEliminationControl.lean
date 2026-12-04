import RiscvCandidate.MainElimination
import RiscvCandidate.MainLoopEffect
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace Elimination

inductive Tail | cell | coefficient | row deriving DecidableEq

def tailIndex : Tail→Nat | .cell => 157 | .coefficient => 111 | .row => 165
def backIndex : Tail→Nat | .cell => 116 | .coefficient => 100 | .row => 115
def counter : Tail→Reg | .cell => .x21 | _ => .x20

def tailInstructions (phase : Tail) : List Instr :=
  [.ADDI (counter phase) (counter phase) 1,
   .BLTU (counter phase) .x18 (BitVec.ofInt 13 (4*((backIndex phase : Int)-(tailIndex phase+1 : Nat))))]
def tailEnd (phase : Tail) (state : State) : State := (tailInstructions phase).foldl execInstrBr state

theorem run_tail (phase : Tail) (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*tailIndex phase)) :
    Runs Program.image state (tailEnd phase state) 2 2 := by
  apply run_path (tailInstructions phase) [tailIndex phase,tailIndex phase+1] state rfl
  · intro index;cases phase <;> fin_cases index <;> rfl
  · intro index;cases phase <;> fin_cases index <;>
      simp [tailInstructions,counter,tailIndex,execInstrBr,MachineState.setPC,pc]
  · intro index;cases phase <;> fin_cases index <;> decide
  · intro index;cases phase <;> fin_cases index <;> rfl
  · intro index;cases phase <;> fin_cases index <;> rfl

theorem tail_test (phase : Tail) (state : State) (n count : Nat) (hn : n≤8) (hc : count≤8)
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (countReg : state.getReg (counter phase)=BitVec.ofNat 64 count) :
    ((state.getReg (counter phase)+1#64).ult (state.getReg .x18))=decide (count+1<n) := by
  rw [dimension,countReg]
  change ((BitVec.ofNat 64 count+BitVec.ofNat 64 1).ult (BitVec.ofNat 64 n))=_
  rw [←BitVec.ofNat_add]
  simp only [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show count+1<2^64 by omega),
    Nat.mod_eq_of_lt (show n<2^64 by omega)]

theorem tailEnd_fields (phase : Tail) (state : State) (n count : Nat) (hn : n≤8) (hc : count≤8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*tailIndex phase))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (countReg : state.getReg (counter phase)=BitVec.ofNat 64 count) :
    (tailEnd phase state).pc=BitVec.ofNat 64 (4096+4*(if count+1<n then backIndex phase else tailIndex phase+2)) ∧
    (tailEnd phase state).getReg (counter phase)=BitVec.ofNat 64 (count+1) ∧
    LoopEffect state (tailEnd phase state) [counter phase] [] := by
  have test:=tail_test phase state n count hn hc dimension countReg
  have increment : state.getReg (counter phase)+1#64=BitVec.ofNat 64 (count+1) := by
    rw [countReg]
    change BitVec.ofNat 64 count+BitVec.ofNat 64 1=_
    rw [←BitVec.ofNat_add]
  have rawTest : ((state.regs (counter phase)+1#64).ult (state.regs .x18))=decide (count+1<n) := by
    cases phase <;> exact test
  have rawIncrement : state.regs (counter phase)+1#64=BitVec.ofNat 64 (count+1) := by
    cases phase <;> exact increment
  refine ⟨?_,?_,⟨?_,?_⟩⟩
  · by_cases again : count+1<n <;> cases phase <;>
      simp_all [tailEnd,tailInstructions,counter,tailIndex,backIndex,execInstrBr,
        MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12,signExtend13] <;> split_ifs <;> first | omega | exact dimension | rfl
  · by_cases again : count+1<n <;> cases phase <;>
      simp_all [tailEnd,tailInstructions,counter,tailIndex,backIndex,execInstrBr,
        MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12,signExtend13] <;> split_ifs <;> first | omega | exact dimension | rfl
  · intro reg saved outside
    have neq : reg≠counter phase := by simpa using outside
    by_cases again : count+1<n <;> cases phase <;> cases reg <;>
      simp_all [tailEnd,tailInstructions,counter,tailIndex,backIndex,execInstrBr,
        MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12,signExtend13] <;> split_ifs <;> first | omega | exact dimension | rfl
  · intro index inside outside offset room
    by_cases again : count+1<n <;> cases phase <;>
      simp_all [tailEnd,tailInstructions,counter,tailIndex,backIndex,execInstrBr,
        MachineState.getReg,MachineState.setReg,MachineState.setPC,MachineState.getMem,signExtend12,signExtend13] <;> split_ifs <;> first | omega | exact dimension | rfl

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
