import Submission.WideOutputPack

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice StraightExecution

variable {whole : Image} {regions : Option MemoryRegions} {leaf : Nat}
variable (bounded : leaf+29<2^40) (placed : Placed whole leaf)

def test (s : State) : State := execInstrBr s (.BNE .x4 .x5 (-60))
def jump (s : State) : State := test (finish s)

theorem test_data (s : State) : MachineData.DataEq (test s) s := MachineData.branch_data s .x4 .x5 (-60)

theorem jump_data (s : State) : MachineData.DataEq (jump s) (finish s) := test_data (finish s)

theorem test_pc (s : State) (pc : s.pc=pcAt (leaf+28)) :
    (test s).pc=if s.getReg .x4=s.getReg .x5 then pcAt (leaf+29) else pcAt (leaf+13) := by
  by_cases h : s.getReg .x4=s.getReg .x5
  · simp only [test,execInstrBr,MachineState.setPC,h,pc,ite_true,bne_self_eq_false,Bool.false_eq_true,ite_false]
    exact pc_add (leaf+28) 1
  · simp only [test,execInstrBr,MachineState.setPC,bne_iff_ne,ne_eq,h,pc,ite_true,ite_false,not_false_eq_true]
    change pcAt (leaf+28)+(-60#64)=pcAt (leaf+13)
    rw [show pcAt (leaf+28)=pcAt (leaf+13)+60#64 from (pc_add (leaf+13) 15).symm,BitVec.add_assoc]
    rw [show (60#64)+(-60#64)=0#64 by decide,BitVec.add_zero]

theorem jump_keep (s : State) (r : Reg) (kept : r∉[.x4,.x7,.x9,.x10,.x11,.x12]) :
    (jump s).getReg r=s.getReg r := ((jump_data s).getReg r).trans (finish_reg s r kept)

theorem jump_fields (s : State) :
    (jump s).getReg .x4=s.getReg .x4+8 ∧ (jump s).getReg .x9=s.getReg .x9+16 ∧
    (jump s).getReg .x10=s.getReg .x10+2 ∧
    (jump s).getReg .x7=nextCarry (s.getReg .x11 ^^^ s.getReg .x8) (s.getReg .x7) := by
  simp only [(jump_data s).getReg]
  refine ⟨rfl,rfl,rfl,?_⟩
  simp [finish,finishBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,nextCarry,MachineState.setMem]
  rfl

theorem jump_mem (s : State) (address : Word) :
    (jump s).getMem address=if address=s.getReg .x4 then (s.getReg .x11 ^^^ s.getReg .x8)+s.getReg .x7 else s.getMem address := by
  rw [(jump_data s).getMem]
  simp [finish,finishBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,
    MachineState.getMem,MachineState.setMem,signExtend12]
  rfl

theorem jump_pc (s : State) (pc : s.pc=pcAt (leaf+21)) :
    (jump s).pc=if s.getReg .x4+8=s.getReg .x5 then pcAt (leaf+29) else pcAt (leaf+13) := by
  have ready : (finish s).pc=pcAt (leaf+28) := by rw [finish_pc,pc];exact pc_add (leaf+21) 7
  have next : (finish s).getReg .x4=s.getReg .x4+8 := rfl
  rw [jump,test_pc _ ready,next,finish_reg s .x5 (by decide)]

include bounded placed in
theorem jump_at (s : State) (pc : s.pc=pcAt (leaf+21))
    (access : Digit32FloorEntry.Write whole regions (s.getReg .x4)) :
    Cps whole regions s (jump s) 8 8 := by
  have ready : (finish s).pc=pcAt (leaf+28) := by rw [finish_pc,pc];exact pc_add (leaf+21) 7
  exact (finish_at bounded placed s pc access).trans
    (instruction_at whole regions (leaf+28) (by omega) (.BNE .x4 .x5 (-60))
      (by rw [placed 28 (by decide)];rfl) rfl (finish s) ready (by cases regions <;> rfl) rfl)

end HermiteSVP.Lll.WideOutput
