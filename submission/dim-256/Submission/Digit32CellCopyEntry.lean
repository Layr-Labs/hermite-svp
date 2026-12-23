import Submission.Digit32CellCopyLoop
import Submission.Digit32TrimBinding

namespace HermiteSVP.Lll.Digit32CellCopy
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory SignedMemory
open Digit32SignedAdd (Cps pcAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entryBlock : List Instr := [.LD .x21 .x18 (-16),.LD .x3 .x18 (-8),.SD .x20 .x21 (-16),.SD .x20 .x3 (-8),.ADDI .x19 .x20 0]
def entry (s : State) : State := runBlock entryBlock s
def headers (s : State) (source out : Word) : State :=
  (s.setMem (out-16) (s.getMem (source-16))).setMem (out-8) (s.getMem (source-8))

theorem entry_memory (s : State) : (entry s).mem=(headers s (s.getReg .x18) (s.getReg .x20)).mem := by
  simp [entry,entryBlock,headers,runBlock,execInstrBr,MachineState.getReg,MachineState.getMem,MachineState.setReg,MachineState.setMem,
    MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]

theorem entry_register (s : State) (r : Reg) (apart : r∉[.x3,.x19,.x21]) : (entry s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem entry_fields (s : State) : (entry s).getReg .x18=s.getReg .x18 ∧
    (entry s).getReg .x20=s.getReg .x20 ∧ (entry s).getReg .x19=s.getReg .x20 ∧
    (entry s).getReg .x21=s.getMem (s.getReg .x18-16) := by
  simp [entry,entryBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setMem,
    MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]

theorem entry_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 0) : (entry s).pc=pcAt start 5 := by
  have h := block_pc entryBlock (SignedControl.advances_of_all _ (by rfl)) s
  change (entry s).pc=s.pc+20 at h
  rw [h,pc];exact Digit32SignedAdd.pcAt_add start 0 5

theorem entry_self_memory (s : State) (same : s.getReg .x20=s.getReg .x18) : (entry s).mem=s.mem := by
  rw [entry_memory,same,headers,Digit32MemoryLists.store_read,Digit32MemoryLists.store_read]

theorem headers_fields (s : State) (source out : Word) :
    (headers s source out).getMem (out-16)=s.getMem (source-16) ∧
    (headers s source out).getMem (out-8)=s.getMem (source-8) := by
  have apart : out-16≠out-8 := by bv_omega
  simp [headers,MachineState.getMem,MachineState.setMem,apart]

theorem entry_headers (s : State) : (entry s).getMem (s.getReg .x20-16)=s.getMem (s.getReg .x18-16) ∧
    (entry s).getMem (s.getReg .x20-8)=s.getMem (s.getReg .x18-8) := by
  constructor
  · exact (congrFun (entry_memory s) _).trans (headers_fields s _ _).1
  · exact (congrFun (entry_memory s) _).trans (headers_fields s _ _).2

theorem entry_frame (s : State) (address : Word) (apartLength : address≠s.getReg .x20-16) (apartSign : address≠s.getReg .x20-8) :
    (entry s).getMem address=s.getMem address := by
  change (entry s).mem address=s.mem address
  rw [entry_memory]
  simp_all [headers,MachineState.setMem]

/-- The exact source/destination identity is admitted; otherwise the full used cells are disjoint. -/
def CellAlias (out source : Word) (count : Nat) : Prop :=
  out=source ∨ Digit32Loop.Separate (out-16) (source-16) (count+2)

theorem cell_offset (base : Word) (i : Nat) :
    (base-16)+BitVec.ofNat 64 (8*(i+2))=base+BitVec.ofNat 64 (8*i) := by
  rw [Nat.mul_add,BitVec.ofNat_add]
  bv_omega

theorem header_one (base : Word) : (base-16)+BitVec.ofNat 64 (8*1)=base-8 := by bv_omega

theorem CellAlias.digits (out source : Word) (count : Nat) (separation : CellAlias out source count) : Alias out source count := by
  rcases separation with same|apart
  · exact Or.inl same
  · refine Or.inr ?_
    intro i hi j hj
    have h := apart (i+2) (by omega) (j+2) (by omega)
    rw [cell_offset,cell_offset] at h
    exact h

theorem entry_source_words (count : Nat) (s : State) (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count) :
    (entry s).readWords (s.getReg .x18) count=s.readWords (s.getReg .x18) count := by
  rcases separation with same|apart
  · exact readWords_of_mem_eq _ _ (entry_self_memory s same) _ _
  · apply readWords_of_frame
    intro i hi
    have h0 := (apart 0 (by omega) (i+2) (by omega)).symm
    have h1 := (apart 1 (by omega) (i+2) (by omega)).symm
    simp only [Nat.mul_zero,BitVec.add_zero,cell_offset] at h0
    rw [header_one,cell_offset] at h1
    exact entry_frame s _ h0 h1

private theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State) (rd rs : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions whole (s.getReg rs+signExtend12 offset) false=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions whole s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align];rfl

private theorem store_ok (whole : Image) (regions : Option MemoryRegions) (s : State) (rs rt : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions whole (s.getReg rs+signExtend12 offset) true=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions whole s (.base (.SD rs rt offset))=true ∧
    ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align];rfl

def HeaderAccess (whole : Image) (regions : Option MemoryRegions) (source out : Word) : Prop :=
  ∀offset∈[16,8],MemoryCopy.allows regions whole (source-BitVec.ofNat 64 offset) false=true ∧
    MemoryCopy.allows regions whole (out-BitVec.ofNat 64 offset) true=true ∧
    accessValid (source-BitVec.ofNat 64 offset) 8=true ∧ accessValid (out-BitVec.ofNat 64 offset) 8=true

theorem entry_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (access : HeaderAccess whole regions (s.getReg .x18) (s.getReg .x20)) : Safe whole regions entryBlock s := by
  have a16 := access 16 (by simp)
  have a8 := access 8 (by simp)
  have h0 := load_ok whole regions s .x21 .x18 (-16)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using a16.1)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using a16.2.2.1)
  let s1 := execInstrBr s (.LD .x21 .x18 (-16))
  have p1 : s1.getReg .x18=s.getReg .x18 := rfl
  have h1 := load_ok whole regions s1 .x3 .x18 (-8)
    (by rw [p1];simpa [signExtend12,BitVec.sub_eq_add_neg] using a8.1)
    (by rw [p1];simpa [signExtend12,BitVec.sub_eq_add_neg] using a8.2.2.1)
  let s2 := execInstrBr s1 (.LD .x3 .x18 (-8))
  have p2 : s2.getReg .x20=s.getReg .x20 := rfl
  have h2 := store_ok whole regions s2 .x20 .x21 (-16)
    (by rw [p2];simpa [signExtend12,BitVec.sub_eq_add_neg] using a16.2.1)
    (by rw [p2];simpa [signExtend12,BitVec.sub_eq_add_neg] using a16.2.2.2)
  let s3 := execInstrBr s2 (.SD .x20 .x21 (-16))
  have p3 : s3.getReg .x20=s.getReg .x20 := rfl
  have h3 := store_ok whole regions s3 .x20 .x3 (-8)
    (by rw [p3];simpa [signExtend12,BitVec.sub_eq_add_neg] using a8.2.1)
    (by rw [p3];simpa [signExtend12,BitVec.sub_eq_add_neg] using a8.2.2.2)
  let s4 := execInstrBr s3 (.SD .x20 .x3 (-8))
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.ADDI .x19 .x20 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,True.intro⟩

theorem entry_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+12<2^40)
    (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 0)
    (access : HeaderAccess whole regions (s.getReg .x18) (s.getReg .x20)) : Cps whole regions s (entry s) 5 := by
  intro fuel
  apply block_at entryBlock (SignedControl.advances_of_all _ (by rfl)) whole start (by change start+5<2^40;omega)
  · intro i hi
    change i<5 at hi
    rw [placed i (by omega)]
    interval_cases i <;> rfl
  · exact pc
  · exact entry_safe whole regions s access

end HermiteSVP.Lll.Digit32CellCopy
