import Submission.CellIo64InputLoop
import Submission.CellControlAssign64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64

theorem persistent_widen {s t : State} {heap slot : Nat} (before : Persistent s t heap [slot])
    (changed : List Nat) (member : slot∈changed) : Persistent s t heap changed := by
  refine ⟨before.registers,?_⟩
  intro index inside kept
  apply before.controls index inside
  intro contained
  have same : index=slot := List.mem_singleton.mp contained
  subst index
  exact kept member

def zeroCounter (slot : Fin 64) (s : State) : State := CellControlAssign64.state slot (.literal 0) s

structure InputLoopsCode (whole : Image) (start leaf : Nat) (offset exitOuter backOuter exitInner backInner : BitVec 21) : Prop where
  bounded : start+44<2^40
  outer : Code whole (start+2) (start+40) 6 2 exitOuter backOuter
  inner : Code whole (start+8) (start+36) 7 2 exitInner backInner
  coordinate : InputCode whole (start+12) leaf offset
  zeroRow : ∀i (inside : i<2),(whole.code[start+i]?).bind decodeInstruction=
    some (.base (CellControlAssign64.block ⟨6,by decide⟩ (.literal 0))[i])
  zeroColumn : ∀i (inside : i<2),(whole.code[start+6+i]?).bind decodeInstruction=
    some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal 0))[i])

structure InputRowsInvariant (origin s : State) (heap base n limbs current : Nat) (values : Heap) : Prop where
  common : InputCommon origin s heap
  realizes : Realizes s heap (inputRows (inputValues origin base n limbs) n current values)
  column : 0<current → s.getMem (slotAddress heap 7)=BitVec.ofNat 64 n

theorem InputRowsInvariant.memory {origin s t : State} {heap base n limbs current : Nat} {values : Heap}
    (before : InputRowsInvariant origin s heap base n limbs current values) (memory : t.mem=s.mem)
    (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) : InputRowsInvariant origin t heap base n limbs current values :=
  ⟨before.common.memory memory registers,realizes_of_memory before.realizes memory,
    fun positive => (read_memory memory _).trans (before.column positive)⟩
theorem InputRowsInvariant.tail {origin s : State} {heap base n limbs current : Nat} {values : Heap}
    (before : InputRowsInvariant origin s heap base n limbs current values) (back : BitVec 21)
    (global : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64) :
    InputRowsInvariant origin (tail 6 back s) heap base n limbs current values := by
  have memory := tail_store 6 back s heap global (by decide)
  refine ⟨before.common.after (tail_persistent 6 back s heap global space (by decide) [6,7] (by simp))
    (stored_external memory space (by decide)),stored_realizes memory space (by decide) before.realizes,?_⟩
  intro positive
  exact (stored_frame memory _ (slots_apart heap 7 6 space (by decide) (by decide) (by decide))).trans (before.column positive)

def inputRowBody (n limbs : Nat) (exitInner backInner offset : BitVec 21) (s : State) : State :=
  inputRowState n limbs exitInner backInner offset (zeroCounter ⟨7,by decide⟩ s)

theorem input_row_initialized {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : InputData whole regions origin heap base n limbs) (start leaf i : Nat)
    (offset exitOuter backOuter exitInner backInner : BitVec 21)
    (code : InputLoopsCode whole start leaf offset exitOuter backOuter exitInner backInner)
    (inside : i<n) (values : Heap) (s : State) (invariant : InputRowsInvariant origin s heap base n limbs i values)
    (input : Input s heap 6 2 i n) (pc : s.pc=pcAt (start+6)) :
    Cps whole regions s (inputRowBody n limbs exitInner backInner offset s) ((51+19*limbs)*n+6) ((58+20*limbs)*n+6) ∧
    (inputRowBody n limbs exitInner backInner offset s).pc=pcAt (start+40) ∧
    InputRowsInvariant origin (inputRowBody n limbs exitInner backInner offset s) heap base n limbs (i+1) values ∧
    Input (inputRowBody n limbs exitInner backInner offset s) heap 6 2 i n := by
  have initialized := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) whole regions (start+6) heap
    (by change start+6+2<2^40;have bound:=code.bounded;omega) code.zeroColumn s pc input.base
    _ invariant.realizes data.space data.access
  have initialPersistent : Persistent s (zeroCounter ⟨7,by decide⟩ s) heap [6,7] :=
    persistent_widen initialized.persistent [6,7] (by simp)
  have initialRow : (zeroCounter ⟨7,by decide⟩ s).getMem (slotAddress heap 6)=BitVec.ofNat 64 i :=
    (initialized.persistent.controls 6 (by decide) (by simp)).trans input.indexValue
  have initialInput : Input (zeroCounter ⟨7,by decide⟩ s) heap 7 2 0 n :=
    ⟨(initialized.persistent.registers .x29 (Or.inl rfl)).trans input.base,initialized.assigned,
      (initialized.persistent.controls 2 (by decide) (by simp)).trans input.boundValue⟩
  have initialInvariant : InputRowInvariant origin (zeroCounter ⟨7,by decide⟩ s) heap base n limbs i 0 values :=
    ⟨invariant.common.after initialPersistent initialized.external,initialRow,initialized.realizes⟩
  have result := input_row_at data (start+8) leaf i offset exitInner backInner code.inner code.coordinate inside values
    (zeroCounter ⟨7,by decide⟩ s) initialInput initialInvariant initialized.pc
  have execution := initialized.execution.trans result.1
  have countSteps : 2+((51+19*limbs)*n+4)=(51+19*limbs)*n+6 := by omega
  have countCycles : 2+((58+20*limbs)*n+4)=(58+20*limbs)*n+6 := by omega
  change Cps whole regions s (inputRowBody n limbs exitInner backInner offset s) (2+((51+19*limbs)*n+4)) (2+((58+20*limbs)*n+4)) at execution
  rw [countSteps,countCycles] at execution
  exact ⟨execution,result.2.1,
    ⟨result.2.2.2.common,input_realizes_row _ heap _ values n i result.2.2.2.realizes,fun _ => result.2.2.1.indexValue⟩,
    ⟨result.2.2.1.base,result.2.2.2.row,result.2.2.1.boundValue⟩⟩

theorem input_outer_body {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : InputData whole regions origin heap base n limbs) (start leaf : Nat)
    (offset exitOuter backOuter exitInner backInner : BitVec 21)
    (code : InputLoopsCode whole start leaf offset exitOuter backOuter exitInner backInner) (values : Heap) :
    Body whole regions heap (start+2) (start+40) 6 2 n exitOuter backOuter
      (inputRowBody n limbs exitInner backInner offset) (fun _ => (51+19*limbs)*n+6) (fun _ => (58+20*limbs)*n+6)
      (fun i s => InputRowsInvariant origin s heap base n limbs i values) := by
  constructor
  · intro i s invariant
    exact invariant.memory (header_memory 6 2 s) (fun r kept => header_register 6 2 s r (by rcases kept with rfl|rfl <;> decide))
  · intro i s invariant
    exact invariant.memory (terminal_memory 6 2 exitOuter s) (fun r kept => terminal_register 6 2 exitOuter s r (by rcases kept with rfl|rfl <;> decide))
  · intro i s active invariant input pc
    exact (input_row_initialized data start leaf i offset exitOuter backOuter exitInner backInner code active values s invariant input pc).1
  · intro i s active invariant input pc
    exact (input_row_initialized data start leaf i offset exitOuter backOuter exitInner backInner code active values s invariant input pc).2.1
  · intro i s active invariant input pc
    exact (input_row_initialized data start leaf i offset exitOuter backOuter exitInner backInner code active values s invariant input pc).2.2.2
  · intro i s active invariant input pc
    have result := input_row_initialized data start leaf i offset exitOuter backOuter exitInner backInner code active values s invariant input pc
    exact result.2.2.1.tail backOuter result.2.2.2.base data.space

def inputLoopsState (n limbs : Nat) (exitOuter backOuter exitInner backInner offset : BitVec 21) (s : State) : State :=
  loop (inputRowBody n limbs exitInner backInner offset) 6 2 exitOuter backOuter n (zeroCounter ⟨6,by decide⟩ s)

theorem input_loops_at {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : InputData whole regions origin heap base n limbs) (start leaf : Nat)
    (offset exitOuter backOuter exitInner backInner : BitVec 21)
    (code : InputLoopsCode whole start leaf offset exitOuter backOuter exitInner backInner)
    (values : Heap) (realizes : Realizes origin heap values) (pc : origin.pc=pcAt start) :
    Cps whole regions origin (inputLoopsState n limbs exitOuter backOuter exitInner backInner offset origin)
      ((51+19*limbs)*n*n+13*n+6) ((58+20*limbs)*n*n+13*n+6) ∧
    (inputLoopsState n limbs exitOuter backOuter exitInner backInner offset origin).pc=pcAt (start+44) ∧
    Input (inputLoopsState n limbs exitOuter backOuter exitInner backInner offset origin) heap 6 2 n n ∧
    InputRowsInvariant origin (inputLoopsState n limbs exitOuter backOuter exitInner backInner offset origin) heap base n limbs n values := by
  have initialized := CellControlAssign64.complete_at ⟨6,by decide⟩ (.literal 0) whole regions start heap
    (by change start+2<2^40;have bound:=code.bounded;omega) code.zeroRow origin pc data.global
    values realizes data.space data.access
  have initialInput : Input (zeroCounter ⟨6,by decide⟩ origin) heap 6 2 0 n :=
    ⟨(initialized.persistent.registers .x29 (Or.inl rfl)).trans data.global,initialized.assigned,
      (initialized.persistent.controls 2 (by decide) (by simp)).trans data.dimension⟩
  have initialInvariant : InputRowsInvariant origin (zeroCounter ⟨6,by decide⟩ origin) heap base n limbs 0 values :=
    ⟨⟨persistent_widen initialized.persistent [6,7] (by simp),initialized.external⟩,initialized.realizes,by intro h;omega⟩
  have result := loop_at code.outer (ports whole regions heap 6 2 data.access data.space (by decide) (by decide) (by decide))
    (input_outer_body data start leaf offset exitOuter backOuter exitInner backInner code values)
    (by have small:=data.cutoff;omega) n 0 (by omega) (zeroCounter ⟨6,by decide⟩ origin) initialInput initialInvariant initialized.pc
  have execution := initialized.execution.trans result.1
  rw [cost_constant,cost_constant] at execution
  change Cps whole regions origin (inputLoopsState n limbs exitOuter backOuter exitInner backInner offset origin)
    (2+(n*((51+19*limbs)*n+6+7)+4)) (2+(n*((58+20*limbs)*n+6+7)+4)) at execution
  have countSteps : 2+(n*((51+19*limbs)*n+6+7)+4)=(51+19*limbs)*n*n+13*n+6 := by ring
  have countCycles : 2+(n*((58+20*limbs)*n+6+7)+4)=(58+20*limbs)*n*n+13*n+6 := by ring
  rw [countSteps,countCycles] at execution
  exact ⟨execution,result.2.1,result.2.2.1,result.2.2.2⟩

end HermiteSVP.Lll.CellIo64.Loops
