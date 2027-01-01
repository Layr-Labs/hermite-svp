import Submission.ControlLoop64Execution

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.ControlLoop64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellControl64

def next (body : State → State) (index bound : Nat) (backOffset : BitVec 21) (s : State) : State :=
  tail index backOffset (body (header index bound s))

def loop (body : State → State) (index bound : Nat) (exitOffset backOffset : BitVec 21) : Nat → State → State
  | 0,s => terminal index bound exitOffset s
  | remaining+1,s => loop body index bound exitOffset backOffset remaining (next body index bound backOffset s)

def cost (body : State → State) (price : State → Nat) (index bound : Nat) (backOffset : BitVec 21) : Nat → State → Nat
  | 0,_ => 4
  | remaining+1,s => 7+price (header index bound s)+cost body price index bound backOffset remaining (next body index bound backOffset s)

/-- The body contract separates its execution from the semantic invariant.
Header and terminal transports account for their two scratch registers;
nextInvariant is stated after the actual increment and backward jump. -/
structure Body (image : Image) (regions : Option MemoryRegions) (heap head tailStart index bound limit : Nat)
    (exitOffset backOffset : BitVec 21) (body : State → State) (steps cycles : State → Nat)
    (Invariant : Nat → State → Prop) : Prop where
  headerInvariant : ∀ current s,Invariant current s → Invariant current (header index bound s)
  terminalInvariant : ∀ current s,Invariant current s → Invariant current (terminal index bound exitOffset s)
  execute : ∀ current s,current<limit → Invariant current s → Input s heap index bound current limit →
    s.pc=pcAt (head+4) → Cps image regions s (body s) (steps s) (cycles s)
  outputPC : ∀ current s,current<limit → Invariant current s → Input s heap index bound current limit →
    s.pc=pcAt (head+4) → (body s).pc=pcAt tailStart
  outputInput : ∀ current s,current<limit → Invariant current s → Input s heap index bound current limit →
    s.pc=pcAt (head+4) → Input (body s) heap index bound current limit
  nextInvariant : ∀ current s,current<limit → Invariant current s → Input s heap index bound current limit →
    s.pc=pcAt (head+4) → Invariant (current+1) (tail index backOffset (body s))

theorem terminal_input {s : State} {heap index bound current limit : Nat} (exitOffset : BitVec 21)
    (input : Input s heap index bound current limit) :
    Input (terminal index bound exitOffset s) heap index bound current limit := by
  refine ⟨(terminal_register index bound exitOffset s .x29 (by decide)).trans input.base,?_,?_⟩
  · exact (congrArg (fun mem => mem (slotAddress heap index)) (terminal_memory index bound exitOffset s)).trans input.indexValue
  · exact (congrArg (fun mem => mem (slotAddress heap bound)) (terminal_memory index bound exitOffset s)).trans input.boundValue

/-- The generated for-loop executes every remaining index and the terminal test.
Both counters include the actual body,7 active overhead instructions, and4 terminal instructions. -/
theorem loop_at {image : Image} {regions : Option MemoryRegions}
    {heap head tailStart index bound limit : Nat} {exitOffset backOffset : BitVec 21}
    {body : State → State} {bodySteps bodyCycles : State → Nat} {Invariant : Nat → State → Prop}
    (code : Code image head tailStart index bound exitOffset backOffset)
    (ports : Ports image regions heap index bound)
    (contract : Body image regions heap head tailStart index bound limit exitOffset backOffset body bodySteps bodyCycles Invariant)
    (limitSmall : limit<2^64) (remaining current : Nat) (complete : current+remaining=limit)
    (s : State) (input : Input s heap index bound current limit) (invariant : Invariant current s)
    (pc : s.pc=pcAt head) :
    Cps image regions s (loop body index bound exitOffset backOffset remaining s)
      (cost body bodySteps index bound backOffset remaining s) (cost body bodyCycles index bound backOffset remaining s) ∧
    (loop body index bound exitOffset backOffset remaining s).pc=pcAt (tailStart+4) ∧
    Input (loop body index bound exitOffset backOffset remaining s) heap index bound limit limit ∧
    Invariant limit (loop body index bound exitOffset backOffset remaining s) := by
  induction remaining generalizing current s with
  | zero =>
    have currentEq : current=limit := by omega
    subst current
    exact ⟨terminal_at code ports s input limitSmall limitSmall (by omega) pc,
      terminal_pc code s input limitSmall limitSmall (by omega) pc,
      terminal_input exitOffset input,contract.terminalInvariant limit s invariant⟩
  | succ remaining ih =>
    have active : current<limit := by omega
    have currentSmall : current<2^64 := by omega
    let entry := header index bound s
    have entryInput : Input entry heap index bound current limit := header_input input
    have entryInv : Invariant current entry := contract.headerInvariant current s invariant
    have entryPC : entry.pc=pcAt (head+4) := by
      rw [header_pc index bound heap current limit head s code.indexSmall code.boundSmall input currentSmall limitSmall pc,
        ite_eq_left active]
    have bodyRun := contract.execute current entry active entryInv entryInput entryPC
    have bodyPC := contract.outputPC current entry active entryInv entryInput entryPC
    have bodyInput := contract.outputInput current entry active entryInv entryInput entryPC
    have nextInput : Input (next body index bound backOffset s) heap index bound (current+1) limit :=
      tail_input backOffset (body entry) code.indexSmall ports bodyInput
    have nextInv : Invariant (current+1) (next body index bound backOffset s) :=
      contract.nextInvariant current entry active entryInv entryInput entryPC
    have nextPC : (next body index bound backOffset s).pc=pcAt head := tail_pc code (body entry) bodyPC
    have roundRun : Cps image regions s (next body index bound backOffset s) (7+bodySteps entry) (7+bodyCycles entry) := by
      have composed := ((header_at code ports s input.base pc).trans bodyRun).trans
        (tail_at code ports (body entry) bodyInput.base bodyPC)
      have stepsEq : 3+bodySteps entry+4=7+bodySteps entry := by omega
      have cyclesEq : 3+bodyCycles entry+4=7+bodyCycles entry := by omega
      rw [stepsEq,cyclesEq] at composed
      exact composed
    have rest := ih (current+1) (by omega) (next body index bound backOffset s) nextInput nextInv nextPC
    exact ⟨roundRun.trans rest.1,rest.2.1,rest.2.2.1,rest.2.2.2⟩

/-- Constant body upper bounds give the expected linear loop overhead. -/
theorem cost_bound (body : State → State) (price : State → Nat) (index bound : Nat)
    (backOffset : BitVec 21) (boundPerBody : Nat) (bounded : ∀ s,price s≤boundPerBody)
    (remaining : Nat) (s : State) :
    cost body price index bound backOffset remaining s≤remaining*(boundPerBody+7)+4 := by
  induction remaining generalizing s with
  | zero => simp [cost]
  | succ remaining ih =>
    rw [cost]
    have rest := ih (next body index bound backOffset s)
    have current := bounded (header index bound s)
    rw [Nat.succ_mul]
    omega

end HermiteSVP.Lll.ControlLoop64
