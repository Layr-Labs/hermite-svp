import Submission.CellControl64
import Submission.Digit32FloorEntryBase

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.ControlLoop64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution CellControl64

def pcAt (index : Nat) : Word := BitVec.ofNat 64 (4096+4*index)
def immediate (slot : Nat) : BitVec 12 := BitVec.ofNat 12 (8*slot)

theorem immediate_value (slot : Nat) (small : slot<64) :
    signExtend12 (immediate slot)=BitVec.ofNat 64 (8*slot) := by
  interval_cases slot <;> rfl

theorem slot_address (s : State) (heap slot : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : slot<64) : s.getReg .x29+signExtend12 (immediate slot)=slotAddress heap slot := by
  rw [base,immediate_value slot small,← BitVec.ofNat_add]
  rfl

theorem pc_add (index count : Nat) : pcAt index+BitVec.ofNat 64 (4*count)=pcAt (index+count) := by
  unfold pcAt
  rw [← BitVec.ofNat_add]
  congr 1
  omega

def Cps (image : Image) (regions : Option MemoryRegions) (s t : State) (steps cycles : Nat) : Prop :=
  ∀ fuel,execute image (steps+fuel) s regions=(execute image fuel t regions).charge cycles

theorem Cps.trans {image : Image} {regions : Option MemoryRegions} {s t u : State}
    {a b c d : Nat} (first : Cps image regions s t a b) (second : Cps image regions t u c d) :
    Cps image regions s u (a+c) (b+d) := by
  intro fuel
  rw [Nat.add_assoc,first,second,charge_add]

def loadIndex (index : Nat) (s : State) : State := execInstrBr s (.LD .x21 .x29 (immediate index))
def loadBound (index bound : Nat) (s : State) : State :=
  execInstrBr (loadIndex index s) (.LD .x22 .x29 (immediate bound))
def header (index bound : Nat) (s : State) : State :=
  execInstrBr (loadBound index bound s) (.BLTU .x21 .x22 8)
def terminal (index bound : Nat) (exitOffset : BitVec 21) (s : State) : State :=
  Digit32FloorEntry.jump (header index bound s) exitOffset
def tailBlock (index : Nat) : List Instr :=
  [.LD .x21 .x29 (immediate index),.ADDI .x21 .x21 1,.SD .x29 .x21 (immediate index)]
def increment (index : Nat) (s : State) : State := runBlock (tailBlock index) s
def tail (index : Nat) (backOffset : BitVec 21) (s : State) : State :=
  Digit32FloorEntry.jump (increment index s) backOffset

structure Code (image : Image) (head tailStart index bound : Nat) (exitOffset backOffset : BitVec 21) : Prop where
  ordered : head+4≤tailStart
  small : tailStart+4<2^40
  indexSmall : index<64
  boundSmall : bound<64
  loadIndex : (image.code[head]?).bind decodeInstruction=some (.base (.LD .x21 .x29 (immediate index)))
  loadBound : (image.code[head+1]?).bind decodeInstruction=some (.base (.LD .x22 .x29 (immediate bound)))
  branch : (image.code[head+2]?).bind decodeInstruction=some (.base (.BLTU .x21 .x22 8))
  exit : (image.code[head+3]?).bind decodeInstruction=some (.base (.JAL .x0 exitOffset))
  tailLoad : (image.code[tailStart]?).bind decodeInstruction=some (.base (.LD .x21 .x29 (immediate index)))
  tailAdd : (image.code[tailStart+1]?).bind decodeInstruction=some (.base (.ADDI .x21 .x21 1))
  tailStore : (image.code[tailStart+2]?).bind decodeInstruction=some (.base (.SD .x29 .x21 (immediate index)))
  tailJump : (image.code[tailStart+3]?).bind decodeInstruction=some (.base (.JAL .x0 backOffset))
  exitTarget : pcAt (head+3)+signExtend21 exitOffset=pcAt (tailStart+4)
  backTarget : pcAt (tailStart+3)+signExtend21 backOffset=pcAt head

structure Ports (image : Image) (regions : Option MemoryRegions) (heap index bound : Nat) : Prop where
  indexRead : Digit32FloorEntry.Read image regions (slotAddress heap index)
  boundRead : Digit32FloorEntry.Read image regions (slotAddress heap bound)
  indexWrite : Digit32FloorEntry.Write image regions (slotAddress heap index)
  apart : slotAddress heap index≠slotAddress heap bound

structure Input (s : State) (heap index bound current limit : Nat) : Prop where
  base : s.getReg .x29=BitVec.ofNat 64 heap
  indexValue : s.getMem (slotAddress heap index)=BitVec.ofNat 64 current
  boundValue : s.getMem (slotAddress heap bound)=BitVec.ofNat 64 limit

theorem loadIndex_memory (index : Nat) (s : State) : (loadIndex index s).mem=s.mem := rfl
theorem loadIndex_register (index : Nat) (s : State) (r : Reg) (apart : r≠.x21) :
    (loadIndex index s).getReg r=s.getReg r := by
  cases r <;> simp_all [loadIndex,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
theorem loadBound_memory (index bound : Nat) (s : State) : (loadBound index bound s).mem=s.mem := rfl
theorem loadBound_register (index bound : Nat) (s : State) (r : Reg) (apart : r≠.x21 ∧ r≠.x22) :
    (loadBound index bound s).getReg r=s.getReg r := by
  cases r <;> simp_all [loadBound,loadIndex,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
theorem header_memory (index bound : Nat) (s : State) : (header index bound s).mem=s.mem :=
  (Digit32FloorEntry.bltu_data _ .x21 .x22 8).mem.trans (loadBound_memory index bound s)
theorem header_register (index bound : Nat) (s : State) (r : Reg) (apart : r≠.x21 ∧ r≠.x22) :
    (header index bound s).getReg r=s.getReg r :=
  ((Digit32FloorEntry.bltu_data _ .x21 .x22 8).getReg r).trans (loadBound_register index bound s r apart)
theorem terminal_memory (index bound : Nat) (exitOffset : BitVec 21) (s : State) :
    (terminal index bound exitOffset s).mem=s.mem :=
  (Digit32FloorEntry.jump_memory _ _).trans (header_memory index bound s)
theorem terminal_register (index bound : Nat) (exitOffset : BitVec 21) (s : State) (r : Reg)
    (apart : r≠.x21 ∧ r≠.x22) : (terminal index bound exitOffset s).getReg r=s.getReg r :=
  (Digit32FloorEntry.jump_register _ _ r).trans (header_register index bound s r apart)

theorem loadBound_values (index bound heap current limit : Nat) (s : State)
    (indexSmall : index<64) (boundSmall : bound<64) (input : Input s heap index bound current limit) :
    (loadBound index bound s).getReg .x21=BitVec.ofNat 64 current ∧
    (loadBound index bound s).getReg .x22=BitVec.ofNat 64 limit := by
  have left : (loadBound index bound s).getReg .x21=s.getMem (s.getReg .x29+signExtend12 (immediate index)) := rfl
  have right : (loadBound index bound s).getReg .x22=s.getMem (s.getReg .x29+signExtend12 (immediate bound)) := rfl
  rw [slot_address s heap index input.base indexSmall,input.indexValue] at left
  rw [slot_address s heap bound input.base boundSmall,input.boundValue] at right
  exact ⟨left,right⟩

theorem increment_register (index : Nat) (s : State) (r : Reg) (apart : r≠.x21) :
    (increment index s).getReg r=s.getReg r := by
  cases r <;> simp_all [increment,tailBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,MachineState.setMem]
theorem tail_register (index : Nat) (backOffset : BitVec 21) (s : State) (r : Reg) (apart : r≠.x21) :
    (tail index backOffset s).getReg r=s.getReg r :=
  (Digit32FloorEntry.jump_register _ _ r).trans (increment_register index s r apart)
theorem increment_memory (index : Nat) (s : State) :
    (increment index s).mem=(s.setMem (s.getReg .x29+signExtend12 (immediate index))
      (s.getMem (s.getReg .x29+signExtend12 (immediate index))+1)).mem := rfl
theorem tail_memory (index : Nat) (backOffset : BitVec 21) (s : State) :
    (tail index backOffset s).mem=(s.setMem (s.getReg .x29+signExtend12 (immediate index))
      (s.getMem (s.getReg .x29+signExtend12 (immediate index))+1)).mem :=
  (Digit32FloorEntry.jump_memory _ _).trans (increment_memory index s)

theorem tail_frame (index : Nat) (backOffset : BitVec 21) (s : State) (address : Word)
    (apart : address≠s.getReg .x29+signExtend12 (immediate index)) :
    (tail index backOffset s).getMem address=s.getMem address := by
  change (tail index backOffset s).mem address=_
  rw [tail_memory]
  exact MachineState.getMem_setMem_ne apart

theorem tail_input {image : Image} {regions : Option MemoryRegions} {heap index bound current limit : Nat}
    (backOffset : BitVec 21) (s : State) (indexSmall : index<64)
    (ports : Ports image regions heap index bound) (input : Input s heap index bound current limit) :
    Input (tail index backOffset s) heap index bound (current+1) limit := by
  refine ⟨(tail_register index backOffset s .x29 (by decide)).trans input.base,?_,?_⟩
  · change (tail index backOffset s).mem (slotAddress heap index)=_
    rw [tail_memory,slot_address s heap index input.base indexSmall]
    change (s.setMem (slotAddress heap index) (s.getMem (slotAddress heap index)+1)).getMem (slotAddress heap index)=_
    rw [MachineState.getMem_setMem_eq,input.indexValue,BitVec.ofNat_add]
    rfl
  · apply Eq.trans (tail_frame index backOffset s _ ?_) input.boundValue
    rw [slot_address s heap index input.base indexSmall]
    exact ports.apart.symm

end HermiteSVP.Lll.ControlLoop64
