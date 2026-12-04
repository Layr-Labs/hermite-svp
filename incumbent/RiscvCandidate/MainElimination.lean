import RiscvCandidate.MainPrimitives

/-! Instruction blocks for the delivered fraction-free Gram elimination. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramFrame144
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem matrixAddress_calc (base row col : Nat) :
    (((BitVec.ofNat 64 row <<< 3)+BitVec.ofNat 64 col) <<< 12)+BitVec.ofNat 64 base=
      matrixSlot base row col := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow]
  change (BitVec.ofNat 64 row*BitVec.ofNat 64 8+BitVec.ofNat 64 col)*
    BitVec.ofNat 64 4096+BitVec.ofNat 64 base=_
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_add]
  unfold matrixSlot indexedSlot
  congr 1
  ring

theorem indexedAddress_calc (base index : Nat) :
    (BitVec.ofNat 64 index <<< 12)+BitVec.ofNat 64 base=indexedSlot base index := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index*BitVec.ofNat 64 4096+BitVec.ofNat 64 base=_
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add]
  unfold indexedSlot
  congr 1
  ring

namespace Elimination
inductive Stage where
  | firstDet | pivot | coefficient | productPivot | productCross | subtract | divide | write | clear
  deriving DecidableEq

def startIndex : Stage → Nat
  | .firstDet => 78 | .pivot => 82 | .coefficient => 100 | .productPivot => 116 | .productCross => 128
  | .subtract => 140 | .divide => 144 | .write => 150 | .clear => 159

def body : Stage → List Instr
  | .firstDet => [.LUI .x10 448,.LUI .x11 538]
  | .pivot => [.ADDI .x20 .x19 1,.SLLI .x10 .x20 12,.LUI .x15 448,.ADD .x10 .x10 .x15,
      .SLLI .x11 .x19 3,.ADD .x11 .x11 .x19,.SLLI .x11 .x11 12,.LUI .x15 384,.ADD .x11 .x11 .x15]
  | .coefficient => [.SLLI .x10 .x20 3,.ADD .x10 .x10 .x19,.SLLI .x10 .x10 12,.LUI .x15 320,.ADD .x10 .x10 .x15,
      .SLLI .x11 .x20 3,.ADD .x11 .x11 .x19,.SLLI .x11 .x11 12,.LUI .x15 384,.ADD .x11 .x11 .x15]
  | .productPivot => [.LUI .x10 512,.SLLI .x11 .x19 3,.ADD .x11 .x11 .x19,.SLLI .x11 .x11 12,
      .LUI .x15 384,.ADD .x11 .x11 .x15,.SLLI .x12 .x20 3,.ADD .x12 .x12 .x21,
      .SLLI .x12 .x12 12,.LUI .x15 384,.ADD .x12 .x12 .x15]
  | .productCross => [.LUI .x10 513,.SLLI .x11 .x20 3,.ADD .x11 .x11 .x19,.SLLI .x11 .x11 12,
      .LUI .x15 384,.ADD .x11 .x11 .x15,.SLLI .x12 .x19 3,.ADD .x12 .x12 .x21,
      .SLLI .x12 .x12 12,.LUI .x15 384,.ADD .x12 .x12 .x15]
  | .subtract => [.LUI .x10 514,.LUI .x11 512,.LUI .x12 513]
  | .divide => [.LUI .x10 515,.LUI .x11 514,.SLLI .x12 .x19 12,.LUI .x15 448,.ADD .x12 .x12 .x15]
  | .write => [.SLLI .x10 .x20 3,.ADD .x10 .x10 .x21,.SLLI .x10 .x10 12,.LUI .x15 384,.ADD .x10 .x10 .x15,.LUI .x11 515]
  | .clear => [.SLLI .x10 .x20 3,.ADD .x10 .x10 .x19,.SLLI .x10 .x10 12,.LUI .x15 384,.ADD .x10 .x10 .x15]

def targetIndex : Stage → Nat
  | .productPivot | .productCross => 707
  | .subtract => 588
  | .divide => 836
  | .clear => 517
  | _ => 520

def setupInstructions (stage : Stage) : List Instr := body stage ++
  [.JAL .x1 (BitVec.ofNat 21 (4*(targetIndex stage-(startIndex stage+(body stage).length))))]
def setupEnd (stage : Stage) (state : State) : State := (setupInstructions stage).foldl execInstrBr state

theorem run_setup (stage : Stage) (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*startIndex stage)) :
    Runs Program.image state (setupEnd stage state) (setupInstructions stage).length (setupInstructions stage).length := by
  apply run_path (setupInstructions stage) ((List.range (setupInstructions stage).length).map (startIndex stage+·)) state (by simp)
  · intro i;cases stage <;> fin_cases i <;> rfl
  · intro i;cases stage <;> fin_cases i <;>
      simp [setupInstructions,body,startIndex,targetIndex,execInstrBr,MachineState.setPC,pc]
  · intro i;cases stage <;> fin_cases i <;> simp [setupInstructions,body,startIndex,targetIndex]
  · intro i;cases stage <;> fin_cases i <;> rfl
  · intro i;cases stage <;> fin_cases i <;> rfl


private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg=
      if reg=.x0 then 0 else if reg=dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg,MachineState.getReg]
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg=state.getReg reg := rfl
private theorem reg_zero (state : State) : state.getReg .x0=0#64 := rfl
private theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc=word := rfl

theorem setupEnd_pc (stage : Stage) (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*startIndex stage)) :
    (setupEnd stage state).pc=BitVec.ofNat 64 (4096+4*targetIndex stage) := by
  cases stage <;> simp [setupEnd,setupInstructions,body,startIndex,targetIndex,execInstrBr,MachineState.setPC,pc] <;> rfl

theorem setupEnd_return (stage : Stage) (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*startIndex stage)) :
    (setupEnd stage state).getReg .x1=BitVec.ofNat 64 (4096+4*(startIndex stage+(setupInstructions stage).length)) := by
  cases stage <;>
    simp only [setupEnd,setupInstructions,body,startIndex,targetIndex,List.cons_append,List.nil_append,
      List.foldl_cons,List.foldl_nil,execInstrBr,reg_pc,reg_set,reduceCtorEq,↓reduceIte,pc_set,pc] <;> rfl

theorem setupEnd_memory (stage : Stage) (state : State) (address : BitVec 64) :
    (setupEnd stage state).getMem address=state.getMem address := by
  cases stage <;> simp [setupEnd,setupInstructions,body,execInstrBr,MachineState.setReg,
    MachineState.setPC,MachineState.getMem]

theorem setupEnd_registers (stage : Stage) (state : State) (reg : Reg)
    (h1 : reg≠.x1) (h10 : reg≠.x10) (h11 : reg≠.x11) (h12 : reg≠.x12)
    (h15 : reg≠.x15) (h20 : reg≠.x20) : (setupEnd stage state).getReg reg=state.getReg reg := by
  cases stage <;>
    simp only [setupEnd,setupInstructions,body,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,
      execInstrBr,reg_pc,reg_set]
  all_goals cases reg <;> simp_all [reg_zero]

def destination (stage : Stage) (k i j : Nat) : BitVec 64 := match stage with
  | .firstDet => determinantSlot 0 | .pivot => determinantSlot (k+1) | .coefficient => coefficientSlot i k
  | .productPivot => temporarySlot 0 | .productCross => temporarySlot 1 | .subtract => temporarySlot 2
  | .divide => temporarySlot 3 | .write => gramSlot i j | .clear => gramSlot i k

def leftAddress (stage : Stage) (state : State) (k i _j : Nat) : BitVec 64 := match stage with
  | .firstDet => temporarySlot 26 | .pivot => gramSlot k k | .coefficient => gramSlot i k
  | .productPivot => gramSlot k k | .productCross => gramSlot i k | .subtract => temporarySlot 0
  | .divide => temporarySlot 2 | .write => temporarySlot 3 | .clear => state.getReg .x11

def rightAddress (stage : Stage) (state : State) (k i j : Nat) : BitVec 64 := match stage with
  | .productPivot => gramSlot i j | .productCross => gramSlot k j | .subtract => temporarySlot 1
  | .divide => determinantSlot k | _ => state.getReg .x12

theorem setupEnd_arguments (stage : Stage) (state : State) (k i j : Nat)
    (pivot : state.getReg .x19=BitVec.ofNat 64 k)
    (row : state.getReg .x20=BitVec.ofNat 64 i)
    (col : state.getReg .x21=BitVec.ofNat 64 j) :
    (setupEnd stage state).getReg .x10=destination stage k i j ∧
    (setupEnd stage state).getReg .x11=leftAddress stage state k i j ∧
    (setupEnd stage state).getReg .x12=rightAddress stage state k i j ∧
    (setupEnd stage state).getReg .x20=BitVec.ofNat 64 (if stage=.pivot then k+1 else i) := by
  cases stage <;>
    simp only [setupEnd,setupInstructions,body,destination,leftAddress,rightAddress,
      List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,execInstrBr,reg_pc,reg_set,
      reduceCtorEq,↓reduceIte,pivot,row,col]
  all_goals repeat' apply And.intro
  all_goals try exact True.intro
  case firstDet.left => rfl
  case firstDet.right.left => rfl
  case pivot.left =>
    change ((BitVec.ofNat 64 k+BitVec.ofNat 64 1) <<< 12)+BitVec.ofNat 64 Program.determinantsBase=_
    rw [←BitVec.ofNat_add]
    exact indexedAddress_calc Program.determinantsBase (k+1)
  case pivot.right.left => exact matrixAddress_calc Program.gramBase k k
  case pivot.right.right.right =>
    change BitVec.ofNat 64 k+BitVec.ofNat 64 1=BitVec.ofNat 64 (k+1)
    rw [BitVec.ofNat_add]
  case coefficient.left => exact matrixAddress_calc Program.coefficientsBase i k
  case coefficient.right.left => exact matrixAddress_calc Program.gramBase i k
  case productPivot.left => rfl
  case productPivot.right.left => exact matrixAddress_calc Program.gramBase k k
  case productPivot.right.right.left => exact matrixAddress_calc Program.gramBase i j
  case productCross.left => rfl
  case productCross.right.left => exact matrixAddress_calc Program.gramBase i k
  case productCross.right.right.left => exact matrixAddress_calc Program.gramBase k j
  case subtract.left => rfl
  case subtract.right.left => rfl
  case subtract.right.right.left => rfl
  case divide.left => rfl
  case divide.right.left => rfl
  case divide.right.right.left => exact indexedAddress_calc Program.determinantsBase k
  case write.left => exact matrixAddress_calc Program.gramBase i j
  case write.right.left => rfl
  case clear.left => exact matrixAddress_calc Program.gramBase i k

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
