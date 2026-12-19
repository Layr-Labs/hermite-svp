import Submission.Digit32Floor
import Submission.Digit32CompareMath
import Submission.NormalizedCore

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

def Cps (image : Image) (regions : Option MemoryRegions) (s t : State) (cycles : Nat) : Prop :=
  ∀ fuel,execute image (cycles+fuel) s regions=(execute image fuel t regions).charge cycles

theorem Cps.zero (image : Image) (regions : Option MemoryRegions) (s : State) : Cps image regions s s 0 := by
  intro fuel
  rw [Nat.zero_add,charge_zero]

theorem Cps.trans {image : Image} {regions : Option MemoryRegions} {s t u : State} {a b : Nat}
    (first : Cps image regions s t a) (second : Cps image regions t u b) : Cps image regions s u (a+b) := by
  intro fuel
  rw [Nat.add_assoc,first,second,charge_add]

def Placed (whole : Image) (start : Nat) : Prop :=
  ∀ i<251,whole.code[start+i]?=Digit32Floor.image.code[i]?
def pcAt (start index : Nat) : Word := BitVec.ofNat 64 (4096+4*(start+index))

theorem pcAt_add (start i j : Nat) : pcAt start i+BitVec.ofNat 64 (4*j)=pcAt start (i+j) := by
  have equal : 4096+4*(start+i)+4*j=4096+4*(start+(i+j)) := by omega
  simpa only [pcAt,BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) equal

def Read (whole : Image) (regions : Option MemoryRegions) (address : Word) : Prop :=
  MemoryCopy.allows regions whole address false=true ∧ accessValid address 8=true

def Write (whole : Image) (regions : Option MemoryRegions) (address : Word) : Prop :=
  MemoryCopy.allows regions whole address true=true ∧ accessValid address 8=true

theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (rd rs : Reg) (offset : BitVec 12) (access : Read whole regions (s.getReg rs+signExtend12 offset)) :
    instructionMemoryAllowed regions whole s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact access.1
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [access.2]
    rfl

theorem store_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (rs rt : Reg) (offset : BitVec 12) (access : Write whole regions (s.getReg rs+signExtend12 offset)) :
    instructionMemoryAllowed regions whole s (.base (.SD rs rt offset))=true ∧
    ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
  constructor
  · cases regions <;> exact access.1
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [access.2]
    rfl

theorem instruction_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (index : Nat) (inside : index<251) (i : Instr)
    (decoded : (Digit32Floor.image.code[index]?).bind decodeInstruction=some (.base i))
    (cost : instructionCycles (.base i)=1) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start index)
    (allowed : instructionMemoryAllowed regions whole s (.base i)=true)
    (ordinary : ordinaryStep s (.base i)=some (execInstrBr s i)) :
    Cps whole regions s (execInstrBr s i) 1 := by
  have found := fetch_of_code whole s (start+index) (.base i) (by omega) pc
    (by rw [placed index inside];exact decoded)
  intro fuel
  rw [Nat.add_comm 1 fuel]
  simpa only [cost] using ordinary_step whole s fuel regions i found allowed ordinary

theorem block_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (index : Nat) (block : List Instr) (inside : index+block.length≤251)
    (decoded : ∀ j (hj : j<block.length),
      (Digit32Floor.image.code[index+j]?).bind decodeInstruction=some (.base block[j]))
    (advances : ∀ i∈block,Advances i)
    (cost : (block.map (fun i => instructionCycles (.base i))).sum=block.length)
    (regions : Option MemoryRegions) (s : State) (pc : s.pc=pcAt start index)
    (safe : Safe whole regions block s) : Cps whole regions s (runBlock block s) block.length := by
  intro fuel
  have run := block_at block advances whole (start+index) (by omega)
    (by intro j hj;rw [show start+index+j=start+(index+j) by omega,placed (index+j) (by omega)];exact decoded j hj)
    s pc fuel regions safe
  simpa only [cost] using run

theorem block_index (block : List Instr) (advances : ∀ i∈block,Advances i)
    (s : State) (start index : Nat) (pc : s.pc=pcAt start index) :
    (runBlock block s).pc=pcAt start (index+block.length) := by
  rw [block_pc block advances,pc,pcAt_add]

theorem bltu_data (s : State) (rs rt : Reg) (off : BitVec 13) :
    MachineData.DataEq (execInstrBr s (.BLTU rs rt off)) s := by
  simp only [execInstrBr]
  split <;> exact ⟨rfl,rfl⟩

theorem bgeu_data (s : State) (rs rt : Reg) (off : BitVec 13) :
    MachineData.DataEq (execInstrBr s (.BGEU rs rt off)) s := by
  simp only [execInstrBr]
  split <;> exact ⟨rfl,rfl⟩

def jump (s : State) (off : BitVec 21) : State := execInstrBr s (.JAL .x0 off)
theorem jump_memory (s : State) (off : BitVec 21) : (jump s off).mem=s.mem := rfl
theorem jump_register (s : State) (off : BitVec 21) (r : Reg) : (jump s off).getReg r=s.getReg r :=
  (MachineData.jump_data s off).getReg r

end HermiteSVP.Lll.Digit32FloorEntry
