import Submission.NormalizedDigitLoops
import Submission.NormalizedPrefixExecution

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedRound
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32Loop

private theorem addAllOnes (w : Word) : w+18446744073709551615#64=w-1#64 := by bv_omega

def quotientAddress (s : State) : Word := (s.getReg .x23 <<< 3)+s.getReg .x21
def setupBlock : List Instr := [
  .SLLI .x2 .x23 3,.ADD .x2 .x2 .x21,.SD .x2 .x10 0,
  .ADDI .x18 .x19 0,.ADDI .x20 .x24 0,.ADDI .x11 .x0 0,.ADDI .x26 .x22 0]
def topBlock : List Instr := [
  .LD .x2 .x20 0,.SLTU .x3 .x2 .x11,.SUB .x4 .x2 .x11,
  .AND .x4 .x4 .x25,.SD .x20 .x4 0]
def negativeBlock : List Instr := [
  .SLLI .x2 .x23 3,.ADD .x2 .x2 .x21,.LD .x10 .x2 0,
  .ADDI .x10 .x10 (-1),.SD .x2 .x10 0,
  .ADDI .x18 .x19 0,.ADDI .x20 .x24 0,.ADDI .x11 .x0 0,.ADDI .x26 .x22 0]
def finishBlock : List Instr := [
  .LD .x2 .x20 0,.ADD .x2 .x2 .x11,.AND .x2 .x2 .x25,.SD .x20 .x2 0]

def setupState (s : State) : State := runBlock setupBlock s
def multiplied (s : State) (m : Nat) : State := repeatRounds .mulSub m (setupState s)
def topState (s : State) : State := runBlock topBlock s
def topBranch (s : State) : State := execInstrBr s (.BEQ .x3 .x0 104)
def negativeState (s : State) : State := runBlock negativeBlock s
def addedBack (s : State) (m : Nat) : State := repeatRounds .addBack m (negativeState s)
def finishState (s : State) : State := runBlock finishBlock s
def needsAddBack (s : State) (m : Nat) : Bool := (topState (multiplied s m)).getReg .x3 != 0
def state (s : State) (m : Nat) : State :=
  let t := topBranch (topState (multiplied s m))
  if needsAddBack s m then finishState (addedBack t m) else t
def steps (s : State) (m : Nat) : Nat := 7+17*m+5+1+
  if needsAddBack s m then 9+12*m+4 else 0
def cycles (s : State) (m : Nat) : Nat := 7+18*m+5+1+
  if needsAddBack s m then 9+12*m+4 else 0

theorem setup_memory (s : State) :
    (setupState s).mem=(s.setMem (quotientAddress s) (s.getReg .x10)).mem := by
  simp [setupState,setupBlock,quotientAddress,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setMem,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]
theorem setup_pointers (s : State) :
    (setupState s).getReg .x18=s.getReg .x19 ∧
    (setupState s).getReg .x20=s.getReg .x24 ∧
    (setupState s).getReg .x11=0 ∧
    (setupState s).getReg .x26=s.getReg .x22 := by
  simp [setupState,setupBlock,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]
theorem setup_reserved (s : State) (r : Reg) (apart : r∉[.x2,.x11,.x18,.x20,.x26]) :
    (setupState s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;>
    simp [setupState,setupBlock,runBlock,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]

theorem top_flag (s : State) : (topState s).getReg .x3=
    if (s.getMem (s.getReg .x20)).ult (s.getReg .x11) then 1 else 0 := by
  simp [topState,topBlock,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.getMem,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]
  split <;> simp_all
theorem top_memory (s : State) : (topState s).mem=
    (s.setMem (s.getReg .x20) ((s.getMem (s.getReg .x20)-s.getReg .x11) &&& s.getReg .x25)).mem := by
  simp [topState,topBlock,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]
theorem top_reserved (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4]) :
    (topState s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;>
    simp [topState,topBlock,runBlock,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]
theorem topBranch_regs (s : State) : (topBranch s).regs=s.regs := by
  simp [topBranch,execInstrBr,MachineState.setPC,apply_ite]
theorem topBranch_memory (s : State) : (topBranch s).mem=s.mem := by
  simp [topBranch,execInstrBr,MachineState.setPC,apply_ite]
theorem topBranch_getReg (s : State) (r : Reg) : (topBranch s).getReg r=s.getReg r := by
  cases r <;> simp [MachineState.getReg,topBranch_regs]

theorem negative_memory (s : State) :
    (negativeState s).mem=(s.setMem (quotientAddress s) (s.getMem (quotientAddress s)-1)).mem := by
  simp [negativeState,negativeBlock,quotientAddress,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]
theorem negative_quotient (s : State) :
    (negativeState s).getReg .x10=s.getMem (quotientAddress s)-1 := by
  simp [negativeState,negativeBlock,quotientAddress,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.getMem,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]
theorem negative_pointers (s : State) :
    (negativeState s).getReg .x18=s.getReg .x19 ∧
    (negativeState s).getReg .x20=s.getReg .x24 ∧
    (negativeState s).getReg .x11=0 ∧
    (negativeState s).getReg .x26=s.getReg .x22 := by
  simp [negativeState,negativeBlock,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]
theorem negative_reserved (s : State) (r : Reg) (apart : r∉[.x2,.x10,.x11,.x18,.x20,.x26]) :
    (negativeState s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;>
    simp [negativeState,negativeBlock,runBlock,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]

theorem finish_memory (s : State) : (finishState s).mem=
    (s.setMem (s.getReg .x20) ((s.getMem (s.getReg .x20)+s.getReg .x11) &&& s.getReg .x25)).mem := by
  simp [finishState,finishBlock,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.getMem,MachineState.setMem,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]
theorem finish_reserved (s : State) (r : Reg) (apart : r≠.x2) :
    (finishState s).getReg r=s.getReg r := by
  cases r <;> simp_all [finishState,finishBlock,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,MachineState.setMem,MachineState.getMem,signExtend12,addAllOnes]

theorem cycles_bound (s : State) (m : Nat) : cycles s m≤30*m+26 := by
  unfold cycles
  split <;> omega
theorem steps_bound (s : State) (m : Nat) : steps s m≤29*m+26 := by
  unfold steps
  split <;> omega

end HermiteSVP.Lll.NormalizedRound

#print axioms HermiteSVP.Lll.NormalizedRound.setup_memory
#print axioms HermiteSVP.Lll.NormalizedRound.top_memory
#print axioms HermiteSVP.Lll.NormalizedRound.negative_memory
#print axioms HermiteSVP.Lll.NormalizedRound.finish_memory
