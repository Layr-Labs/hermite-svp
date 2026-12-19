import Submission.CellIndex64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellIndex64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution CellControl64 CellLayout64

def pointerBlock (index : Index) (kind : Kind) (arg : CellAddress64.Argument) : List Instr :=
  index.block++CellAddress64.block kind arg
def pointerState (index : Index) (kind : Kind) (arg : CellAddress64.Argument) (s : State) : State :=
  CellAddress64.state kind arg (index.state s)

theorem pointer_runBlock (index : Index) (kind : Kind) (arg : CellAddress64.Argument) (s : State) :
    runBlock (pointerBlock index kind arg) s=pointerState index kind arg s := by
  rw [pointerBlock,append_state]
  rfl

theorem pointer_memory (index : Index) (kind : Kind) (arg : CellAddress64.Argument) (s : State) :
    (pointerState index kind arg s).mem=s.mem :=
  (CellAddress64.state_memory kind arg _).trans (index.state_memory s)

theorem pointer_register (index : Index) (kind : Kind) (arg : CellAddress64.Argument) (s : State)
    (r : Reg) (apart : r≠.x21 ∧ r≠.x31 ∧ r≠arg.reg) :
    (pointerState index kind arg s).getReg r=s.getReg r :=
  (CellAddress64.state_register kind arg _ r ⟨apart.2.2,apart.2.1⟩).trans
    (index.state_register s r ⟨apart.1,apart.2.1⟩)

theorem pointer_value (index : Index) (kind : Kind) (arg : CellAddress64.Argument) (s : State) :
    (pointerState index kind arg s).getReg arg.reg=
      s.getReg .x29+BitVec.ofNat 64 (kind.base+16)+index.evalWord s*BitVec.ofNat 64 kind.stride := by
  rw [pointerState,CellAddress64.state_value,index.state_register s .x29 (by decide),index.state_value]

theorem pointer_exact (index : Index) (kind : Kind) (arg : CellAddress64.Argument)
    (s : State) (heap cellIndex : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (value : index.evalWord s=BitVec.ofNat 64 cellIndex) :
    (pointerState index kind arg s).getReg arg.reg=(Cell.mk kind cellIndex).pointer heap := by
  apply CellAddress64.cell_pointer kind arg (index.state s) heap cellIndex
  · exact (index.state_register s .x29 (by decide)).trans base
  · exact (index.state_value s).trans value

theorem pointer_length (index : Index) (kind : Kind) (arg : CellAddress64.Argument) :
    (pointerBlock index kind arg).length=index.block.length+11 := by
  rw [pointerBlock,List.length_append,CellAddress64.length]

theorem pointer_cycles (index : Index) (kind : Kind) (arg : CellAddress64.Argument) :
    ((pointerBlock index kind arg).map (fun instr => instructionCycles (.base instr))).sum=index.block.length+12 := by
  rw [pointerBlock,List.map_append,List.sum_append,index.cycles,CellAddress64.cycles]

theorem pointer_pc (index : Index) (kind : Kind) (arg : CellAddress64.Argument) (s : State) :
    (pointerState index kind arg s).pc=s.pc+BitVec.ofNat 64 (4*(index.block.length+11)) := by
  rw [pointerState,CellAddress64.state_pc,index.state_pc,BitVec.add_assoc]
  have sum : BitVec.ofNat 64 (4*index.block.length)+44=BitVec.ofNat 64 (4*(index.block.length+11)) := by
    change BitVec.ofNat 64 (4*index.block.length)+BitVec.ofNat 64 44=_
    rw [← BitVec.ofNat_add]
    congr 1
  rw [sum]

theorem pointer_at (index : Index) (kind : Kind) (arg : CellAddress64.Argument)
    (image : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (bounded : start+(pointerBlock index kind arg).length<2^40)
    (placed : ∀ i (hi : i<(pointerBlock index kind arg).length),
      (image.code[start+i]?).bind decodeInstruction=some (.base (pointerBlock index kind arg)[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (reads : index.Reads image regions heap) :
    ControlLoop64.Cps image regions s (pointerState index kind arg s) (index.block.length+11) (index.block.length+12) := by
  have length := pointer_length index kind arg
  have indexCode : ∀ i (hi : i< index.block.length),
      (image.code[start+i]?).bind decodeInstruction=some (.base index.block[i]) := by
    intro i hi
    have result := placed i (by rw [length];omega)
    simpa only [pointerBlock,List.getElem_append_left hi] using result
  have first := index.run_at image regions start heap (by omega) indexCode s pc base reads
  have addressCode : ∀ i (hi : i<(CellAddress64.block kind arg).length),
      (image.code[(start+index.block.length)+i]?).bind decodeInstruction=some (.base (CellAddress64.block kind arg)[i]) := by
    intro i hi
    have result := placed (index.block.length+i) (by rw [pointerBlock,List.length_append];omega)
    simpa only [pointerBlock,List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,Nat.add_assoc] using result
  have nextPC : (index.state s).pc=ControlLoop64.pcAt (start+index.block.length) := by
    rw [index.state_pc,pc,ControlLoop64.pc_add]
  have second : ControlLoop64.Cps image regions (index.state s) (pointerState index kind arg s) 11 12 := by
    intro fuel
    exact CellAddress64.run_at kind arg image (start+index.block.length) (by omega) addressCode
      (index.state s) nextPC fuel regions
  exact first.trans second

end HermiteSVP.Lll.CellIndex64
