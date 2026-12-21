import Submission.CellIo64LoopFrame

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64

structure OutputData (whole : Image) (regions : Option MemoryRegions) (origin : State) (heap base n : Nat) : Prop where
  cutoff : n ≤ 16
  global : origin.getReg .x29=BitVec.ofNat 64 heap
  dimensionReg : origin.getReg .x30=BitVec.ofNat 64 n
  destination : origin.getMem (slotAddress heap 1)=BitVec.ofNat 64 base
  dimension : origin.getMem (slotAddress heap 2)=BitVec.ofNat 64 n
  space : heap+scratchBytes≤2^64
  outputSpace : base+8*n≤2^64
  access : CellPorts64.Access whole regions heap
  write : ∀j<n,Digit32OutputWord.Write whole regions (outputAddress base j)
  external : ∀j<n,External heap (outputAddress base j)

structure OutputInvariant (origin s : State) (heap base current : Nat) (values : Heap) : Prop where
  persistent : Persistent origin s heap [7]
  realizes : Realizes s heap values
  written : ∀address,External heap address → s.getMem address=
    outputPrefix origin.mem base current (fun j => values (CellStaging64.basis 0 j)) address

theorem OutputInvariant.memory {origin s t : State} {heap base current : Nat} {values : Heap}
    (before : OutputInvariant origin s heap base current values) (memory : t.mem=s.mem)
    (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) : OutputInvariant origin t heap base current values :=
  ⟨before.persistent.trans (Persistent.of_memory memory registers heap [7]),realizes_of_memory before.realizes memory,
    fun address outside => (read_memory memory address).trans (before.written address outside)⟩

theorem OutputInvariant.tail {origin s : State} {heap base current : Nat} {values : Heap}
    (before : OutputInvariant origin s heap base current values) (back : BitVec 21)
    (global : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64) :
    OutputInvariant origin (tail 7 back s) heap base current values := by
  have memory := tail_store 7 back s heap global (by decide)
  exact ⟨before.persistent.trans (tail_persistent 7 back s heap global space (by decide) [7] (by simp)),
    stored_realizes memory space (by decide) before.realizes,
    fun address outside => (stored_external memory space (by decide) address outside).trans (before.written address outside)⟩

def outputBodySteps (offset : BitVec 21) (s : State) : Nat := 19+outputCycles offset (outputPrepared s)
def outputBodyCycles (offset : BitVec 21) (s : State) : Nat := 20+outputCycles offset (outputPrepared s)

theorem output_coordinate {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData whole regions origin heap base n) (head leaf j : Nat) (offset : BitVec 21)
    (site : OutputCode whole (head+4) leaf offset) (inside : j<n) (values : Heap) (s : State)
    (invariant : OutputInvariant origin s heap base j values) (input : Input s heap 7 2 j n) (pc : s.pc=pcAt (head+4)) :
    CellCall64.Result whole regions (head+4+19) heap s (outputCoordinate offset s) values
      (outputBodySteps offset s) (outputBodyCycles offset s) ∧
    OutputInvariant origin (outputCoordinate offset s) heap base (j+1) values ∧
    Input (outputCoordinate offset s) heap 7 2 j n := by
  have global := input.base
  have destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base := by
    rw [show s.getReg .x29+8=slotAddress heap 1 from control_relative s heap 1 global]
    exact (invariant.persistent.controls 1 (by decide) (by simp)).trans data.destination
  have column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j := by
    rw [show s.getReg .x29+56=slotAddress heap 7 from control_relative s heap 7 global]
    exact input.indexValue
  have completed := output_coordinate_at whole regions (head+4) leaf heap base j offset site s pc global destination column
    (by have small:=data.cutoff;omega) values invariant.realizes data.space data.access (data.write j inside) (data.external j inside)
  refine ⟨completed.1,⟨invariant.persistent.trans (Persistent.of_call completed.1 [7]),completed.1.realizes,?_⟩,⟨?_,?_,?_⟩⟩
  · intro address outside
    rw [outputPrefix_succ]
    by_cases same : address=outputAddress base j
    · subst address
      simpa only [writeOutput,ite_true] using completed.2.2.2
    · have frame := output_coordinate_frame offset s heap base j global destination column address same
      simpa only [writeOutput,same,ite_false] using frame.trans (invariant.written address outside)
  · exact (completed.1.registers .x29 (Or.inl rfl)).trans input.base
  · exact (completed.1.controls 7 (by decide)).trans input.indexValue
  · exact (completed.1.controls 2 (by decide)).trans input.boundValue

theorem output_body {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData whole regions origin heap base n) (head leaf : Nat) (offset exitOffset back : BitVec 21)
    (site : OutputCode whole (head+4) leaf offset) (values : Heap) :
    Body whole regions heap head (head+24) 7 2 n exitOffset back (outputCoordinate offset)
      (outputBodySteps offset) (outputBodyCycles offset) (fun j s => OutputInvariant origin s heap base j values) := by
  constructor
  · intro j s invariant
    exact invariant.memory (header_memory 7 2 s) (fun r kept => header_register 7 2 s r (by rcases kept with rfl|rfl <;> decide))
  · intro j s invariant
    exact invariant.memory (terminal_memory 7 2 exitOffset s) (fun r kept => terminal_register 7 2 exitOffset s r (by rcases kept with rfl|rfl <;> decide))
  · intro j s active invariant input pc
    exact (output_coordinate data head leaf j offset site active values s invariant input pc).1.execution
  · intro j s active invariant input pc
    have result := (output_coordinate data head leaf j offset site active values s invariant input pc).1.pc
    simpa only [pcAt,Nat.add_assoc] using result
  · intro j s active invariant input pc
    exact (output_coordinate data head leaf j offset site active values s invariant input pc).2.2
  · intro j s active invariant input pc
    have result := output_coordinate data head leaf j offset site active values s invariant input pc
    exact result.2.1.tail back result.2.2.base data.space

def outputLoopState (n : Nat) (exitOffset back offset : BitVec 21) (s : State) : State :=
  loop (outputCoordinate offset) 7 2 exitOffset back n s
def outputLoopSteps (n : Nat) (back offset : BitVec 21) (s : State) : Nat :=
  cost (outputCoordinate offset) (outputBodySteps offset) 7 2 back n s
def outputLoopCycles (n : Nat) (back offset : BitVec 21) (s : State) : Nat :=
  cost (outputCoordinate offset) (outputBodyCycles offset) 7 2 back n s

theorem output_steps_bound (n : Nat) (back offset : BitVec 21) (s : State) : outputLoopSteps n back offset s≤39*n+4 := by
  have bound (t : State) : outputBodySteps offset t≤32 := by
    have leaf := Digit32OutputWord.cycles_bound (CallExecution.callState offset (outputPrepared t))
    unfold outputBodySteps outputCycles
    omega
  have result := cost_bound (outputCoordinate offset) (outputBodySteps offset) 7 2 back 32 bound n s
  change outputLoopSteps n back offset s≤_ at result
  omega
theorem output_cycles_bound (n : Nat) (back offset : BitVec 21) (s : State) : outputLoopCycles n back offset s≤40*n+4 := by
  have bound (t : State) : outputBodyCycles offset t≤33 := by
    have leaf := Digit32OutputWord.cycles_bound (CallExecution.callState offset (outputPrepared t))
    unfold outputBodyCycles outputCycles
    omega
  have result := cost_bound (outputCoordinate offset) (outputBodyCycles offset) 7 2 back 33 bound n s
  change outputLoopCycles n back offset s≤_ at result
  omega

theorem output_loop_at {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData whole regions origin heap base n) (head leaf : Nat) (offset exitOffset back : BitVec 21)
    (code : Code whole head (head+24) 7 2 exitOffset back) (site : OutputCode whole (head+4) leaf offset)
    (values : Heap) (s : State) (input : Input s heap 7 2 0 n)
    (invariant : OutputInvariant origin s heap base 0 values) (pc : s.pc=pcAt head) :
    Cps whole regions s (outputLoopState n exitOffset back offset s) (outputLoopSteps n back offset s) (outputLoopCycles n back offset s) ∧
    (outputLoopState n exitOffset back offset s).pc=pcAt (head+28) ∧
    Input (outputLoopState n exitOffset back offset s) heap 7 2 n n ∧
    OutputInvariant origin (outputLoopState n exitOffset back offset s) heap base n values := by
  have result := loop_at code (ports whole regions heap 7 2 data.access data.space (by decide) (by decide) (by decide))
    (output_body data head leaf offset exitOffset back site values)
    (by have small:=data.cutoff;omega) n 0 (by omega) s input invariant pc
  simpa only [outputLoopState,outputLoopSteps,outputLoopCycles,Nat.add_assoc] using result

end HermiteSVP.Lll.CellIo64.Loops
