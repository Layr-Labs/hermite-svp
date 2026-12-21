import Submission.CellIo64Coordinate
import Submission.CellIo64LoopFrame

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64

structure InputData (whole : Image) (regions : Option MemoryRegions) (origin : State) (heap base n limbs : Nat) : Prop where
  positive : 0<n
  cutoff : n≤1024
  global : origin.getReg .x29=BitVec.ofNat 64 heap
  dimensionReg : origin.getReg .x30=BitVec.ofNat 64 n
  source : origin.getMem (slotAddress heap 0)=BitVec.ofNat 64 base
  dimension : origin.getMem (slotAddress heap 2)=BitVec.ofNat 64 n
  space : heap+scratchBytes≤2^64
  access : CellPorts64.Access whole regions heap
  limbPos : 0<limbs
  limbBound : limbs≤5
  before : base+8+8*n*n*limbs≤heap
  destination : origin.getMem (slotAddress heap 1)=BitVec.ofNat 64 (base+8+8*n*n*limbs)
  read : ∀i<n,∀j<n,∀k<limbs,NormalizedQuotientSafety.Read whole regions (inputWideAddress base n limbs i j k)
  external : ∀i<n,∀j<n,∀k<limbs,External heap (inputWideAddress base n limbs i j k)

structure InputCommon (origin s : State) (heap : Nat) : Prop where
  persistent : Persistent origin s heap [6,7]
  external : ExternalFrame origin s heap

theorem InputCommon.refl (s : State) (heap : Nat) : InputCommon s s heap :=
  ⟨Persistent.refl s heap [6,7],ExternalFrame.refl s heap⟩
theorem InputCommon.after {origin s t : State} {heap : Nat} (before : InputCommon origin s heap)
    (persistent : Persistent s t heap [6,7]) (external : ExternalFrame s t heap) : InputCommon origin t heap :=
  ⟨before.persistent.trans persistent,before.external.trans external⟩
theorem InputCommon.memory {origin s t : State} {heap : Nat} (before : InputCommon origin s heap)
    (memory : t.mem=s.mem) (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) : InputCommon origin t heap :=
  before.after (Persistent.of_memory memory registers heap [6,7]) (ExternalFrame.of_memory memory heap)

structure InputRowInvariant (origin s : State) (heap base n limbs i j : Nat) (values : Heap) : Prop where
  common : InputCommon origin s heap
  row : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i
  realizes : Realizes s heap (inputRow (inputValues origin base n limbs) i j (inputRows (inputValues origin base n limbs) n i values))

theorem InputRowInvariant.memory {origin s t : State} {heap base n limbs i j : Nat} {values : Heap}
    (before : InputRowInvariant origin s heap base n limbs i j values)
    (memory : t.mem=s.mem) (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) :
    InputRowInvariant origin t heap base n limbs i j values :=
  ⟨before.common.memory memory registers,(read_memory memory _).trans before.row,realizes_of_memory before.realizes memory⟩

theorem InputRowInvariant.tail {origin s : State} {heap base n limbs i j : Nat} {values : Heap}
    (before : InputRowInvariant origin s heap base n limbs i j values) (back : BitVec 21)
    (global : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64) :
    InputRowInvariant origin (tail 7 back s) heap base n limbs i j values := by
  have memory := tail_store 7 back s heap global (by decide)
  refine ⟨before.common.after (tail_persistent 7 back s heap global space (by decide) [6,7] (by simp))
    (stored_external memory space (by decide)),?_,stored_realizes memory space (by decide) before.realizes⟩
  exact (stored_frame memory _ (slots_apart heap 6 7 space (by decide) (by decide) (by decide))).trans before.row

theorem row_coordinate {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : InputData whole regions origin heap base n limbs) (head leaf i j : Nat) (offset : BitVec 21)
    (site : InputCode whole (head+4) leaf offset) (insideRow : i<n) (insideColumn : j<n)
    (values : Heap) (s : State) (invariant : InputRowInvariant origin s heap base n limbs i j values)
    (input : Input s heap 7 2 j n) (pc : s.pc=pcAt (head+4)) :
    CellCall64.Result whole regions (head+4+23) heap s (inputCoordinate limbs offset s)
      (CellHeap64.assign (inputRow (inputValues origin base n limbs) i j (inputRows (inputValues origin base n limbs) n i values))
        (CellStaging64.basis i j) (inputValues origin base n limbs i j)) (44+19*limbs) (51+20*limbs) ∧
    InputRowInvariant origin (inputCoordinate limbs offset s) heap base n limbs i (j+1) values ∧
    Input (inputCoordinate limbs offset s) heap 7 2 j n := by
  have global := input.base
  have dimensionReg := (invariant.common.persistent.registers .x30 (Or.inr rfl)).trans data.dimensionReg
  have source : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base := by
    rw [global]
    exact (invariant.common.persistent.controls 0 (by decide) (by simp)).trans data.source
  have row : s.getMem (s.getReg .x29+48)=BitVec.ofNat 64 i := by
    rw [show s.getReg .x29+48=slotAddress heap 6 from control_relative s heap 6 global]
    exact invariant.row
  have column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j := by
    rw [show s.getReg .x29+56=slotAddress heap 7 from control_relative s heap 7 global]
    exact input.indexValue
  have destination : s.getMem (slotAddress heap 1)=BitVec.ofNat 64 (base+8+8*n*n*limbs) :=
    (invariant.common.persistent.controls 1 (by decide) (by simp)).trans data.destination
  obtain ⟨completed,external⟩ := input_coordinate_at whole regions (head+4) leaf heap base n limbs i j offset site s pc global source destination dimensionReg row column
    data.cutoff insideRow insideColumn data.limbPos data.limbBound data.before _ invariant.realizes data.space data.access
    (data.read i insideRow j insideColumn) (data.external i insideRow j insideColumn)
  rw [inputValues_congr s origin base n limbs i j (fun k hk => invariant.common.external _ (data.external i insideRow j insideColumn k hk))] at completed
  have persistent := Persistent.of_call completed [6,7]
  refine ⟨completed,⟨invariant.common.after persistent external,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact (completed.controls 6 (by decide)).trans invariant.row
  · exact input_realizes_advance _ heap _ _ i j completed.realizes
  · exact (completed.registers .x29 (Or.inl rfl)).trans input.base
  · exact (completed.controls 7 (by decide)).trans input.indexValue
  · exact (completed.controls 2 (by decide)).trans input.boundValue

theorem input_row_body {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : InputData whole regions origin heap base n limbs) (head leaf i : Nat) (offset exitOffset back : BitVec 21)
    (site : InputCode whole (head+4) leaf offset) (insideRow : i<n) (values : Heap) :
    Body whole regions heap head (head+28) 7 2 n exitOffset back (inputCoordinate limbs offset) (fun _ => 44+19*limbs) (fun _ => 51+20*limbs)
      (fun j s => InputRowInvariant origin s heap base n limbs i j values) := by
  constructor
  · intro j s invariant
    exact invariant.memory (header_memory 7 2 s) (fun r kept => header_register 7 2 s r (by rcases kept with rfl|rfl <;> decide))
  · intro j s invariant
    exact invariant.memory (terminal_memory 7 2 exitOffset s) (fun r kept => terminal_register 7 2 exitOffset s r (by rcases kept with rfl|rfl <;> decide))
  · intro j s active invariant input pc
    exact (row_coordinate data head leaf i j offset site insideRow active values s invariant input pc).1.execution
  · intro j s active invariant input pc
    have result := (row_coordinate data head leaf i j offset site insideRow active values s invariant input pc).1.pc
    simpa only [pcAt,Nat.add_assoc] using result
  · intro j s active invariant input pc
    exact (row_coordinate data head leaf i j offset site insideRow active values s invariant input pc).2.2
  · intro j s active invariant input pc
    have result := row_coordinate data head leaf i j offset site insideRow active values s invariant input pc
    exact result.2.1.tail back result.2.2.base data.space

def inputRowState (n limbs : Nat) (exitOffset back offset : BitVec 21) (s : State) : State :=
  loop (inputCoordinate limbs offset) 7 2 exitOffset back n s

theorem input_row_at {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : InputData whole regions origin heap base n limbs) (head leaf i : Nat) (offset exitOffset back : BitVec 21)
    (code : Code whole head (head+28) 7 2 exitOffset back) (site : InputCode whole (head+4) leaf offset)
    (insideRow : i<n) (values : Heap) (s : State) (input : Input s heap 7 2 0 n)
    (invariant : InputRowInvariant origin s heap base n limbs i 0 values) (pc : s.pc=pcAt head) :
    Cps whole regions s (inputRowState n limbs exitOffset back offset s) ((51+19*limbs)*n+4) ((58+20*limbs)*n+4) ∧
    (inputRowState n limbs exitOffset back offset s).pc=pcAt (head+32) ∧
    Input (inputRowState n limbs exitOffset back offset s) heap 7 2 n n ∧
    InputRowInvariant origin (inputRowState n limbs exitOffset back offset s) heap base n limbs i n values := by
  have result := loop_at code (ports whole regions heap 7 2 data.access data.space (by decide) (by decide) (by decide))
    (input_row_body data head leaf i offset exitOffset back site insideRow values)
    (by have small:=data.cutoff;omega) n 0 (by omega) s input invariant pc
  rw [cost_constant,cost_constant] at result
  have steps : n*((44+19*limbs)+7)+4=(51+19*limbs)*n+4 := by ring
  have cycles : n*((51+20*limbs)+7)+4=(58+20*limbs)*n+4 := by ring
  rw [steps,cycles] at result
  exact result

end HermiteSVP.Lll.CellIo64.Loops
