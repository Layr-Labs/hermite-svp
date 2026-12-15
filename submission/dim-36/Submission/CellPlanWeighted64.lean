import Submission.CellCallChain64
import Submission.ControlLoop64Weighted
import Submission.CellIo64LoopFrame

/-! A counted machine loop whose arithmetic body advances a semantic heap
sequence. Only the loop counter changes across the complete loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellPlanWeighted64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops

structure Invariant (origin s : State) (heap index : Nat) (values : Nat → Heap) (current : Nat) : Prop where
  persistent : Persistent origin s heap [index]
  realizes : Realizes s heap (values current)

theorem Invariant.memory {origin s t : State} {heap index : Nat} {values : Nat → Heap} {current : Nat}
    (before : Invariant origin s heap index values current) (memory : t.mem=s.mem)
    (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) :
    Invariant origin t heap index values current :=
  ⟨before.persistent.trans (Persistent.of_memory memory registers heap [index]),
    realizes_of_memory before.realizes memory⟩

theorem Invariant.after {whole : Image} {regions : Option MemoryRegions} {exit heap index : Nat}
    {origin s t : State} {values : Nat → Heap} {current steps cycles : Nat}
    (before : Invariant origin s heap index values current)
    (result : CellCallChain64.Result whole regions exit heap s t (values (current+1)) steps cycles) :
    Invariant origin t heap index values (current+1) :=
  ⟨before.persistent.trans ⟨result.registers,ControlsExcept.of_all result.controls [index]⟩,result.realizes⟩

theorem Invariant.tail {origin s : State} {heap index : Nat} {values : Nat → Heap} {current : Nat}
    (before : Invariant origin s heap index values current) (back : BitVec 21)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes ≤ 2^64) (small : index < 64) :
    Invariant origin (tail index back s) heap index values current :=
  ⟨before.persistent.trans (tail_persistent index back s heap base space small [index] (by simp)),
    stored_realizes (tail_store index back s heap base small) space small before.realizes⟩

theorem body_contract {whole : Image} {regions : Option MemoryRegions} {origin : State}
    {heap head tailStart index bound limit : Nat} {stepLimit cycleLimit : Nat → Nat}
    {exitOffset backOffset : BitVec 21} {values : Nat → Heap}
    (indexSmall : index < 64) (boundSmall : bound < 64) (space : heap+scratchBytes ≤ 2^64)
    (body : ∀current s,current < limit → Invariant origin s heap index values current →
      Input s heap index bound current limit → s.pc=pcAt (head+4) →
      ∃t steps cycles,CellCallChain64.Result whole regions tailStart heap s t (values (current+1)) steps cycles ∧
        steps ≤ stepLimit current ∧ cycles ≤ cycleLimit current) :
    WeightedBody whole regions heap head tailStart index bound limit stepLimit cycleLimit exitOffset backOffset
      (fun current s => Invariant origin s heap index values current) := by
  constructor
  · intro current s invariant
    exact invariant.memory (header_memory index bound s)
      (fun r kept => header_register index bound s r (by rcases kept with rfl|rfl  <;> decide))
  · intro current s invariant
    exact invariant.memory (terminal_memory index bound exitOffset s)
      (fun r kept => terminal_register index bound exitOffset s r (by rcases kept with rfl|rfl  <;> decide))
  · intro current s active invariant input pc
    obtain ⟨t,steps,cycles,result,stepBound,cycleBound⟩ := body current s active invariant input pc
    have nextBase := (result.registers .x29 (Or.inl rfl)).trans input.base
    have nextInput : Input t heap index bound current limit :=
      ⟨nextBase,(result.controls index indexSmall).trans input.indexValue,
        (result.controls bound boundSmall).trans input.boundValue⟩
    exact ⟨t,steps,cycles,result.execution,result.pc,nextInput,
      (invariant.after result).tail backOffset nextBase space indexSmall,stepBound,cycleBound⟩

theorem run_at {whole : Image} {regions : Option MemoryRegions}
    {heap head tailStart index bound limit : Nat} {stepLimit cycleLimit : Nat → Nat} {exitOffset backOffset : BitVec 21}
    (code : Code whole head tailStart index bound exitOffset backOffset)
    (ports : Ports whole regions heap index bound) (space : heap+scratchBytes ≤ 2^64)
    (values : Nat → Heap) (s : State) (current remaining : Nat) (complete : current+remaining=limit)
    (input : Input s heap index bound current limit) (realizes : Realizes s heap (values current))
    (limitSmall : limit < 2^64) (pc : s.pc=pcAt head)
    (body : ∀j t,j < limit → Invariant s t heap index values j → Input t heap index bound j limit →
      t.pc=pcAt (head+4) →
      ∃u steps cycles,CellCallChain64.Result whole regions tailStart heap t u (values (j+1)) steps cycles ∧
        steps ≤ stepLimit j ∧ cycles ≤ cycleLimit j) :
    ∃t steps cycles,Cps whole regions s t steps cycles ∧ t.pc=pcAt (tailStart+4) ∧
      Input t heap index bound limit limit ∧ Realizes t heap (values limit) ∧
      Persistent s t heap [index] ∧
      steps ≤ weightedCost stepLimit current remaining ∧ cycles ≤ weightedCost cycleLimit current remaining := by
  obtain ⟨t,steps,cycles,execution,finalPC,finalInput,invariant,stepBound,cycleBound⟩ :=
    weighted_at code ports (body_contract code.indexSmall code.boundSmall space body) limitSmall remaining current complete s input
      ⟨Persistent.refl s heap [index],realizes⟩ pc
  exact ⟨t,steps,cycles,execution,finalPC,finalInput,invariant.realizes,invariant.persistent,stepBound,cycleBound⟩

theorem run_from_at {whole : Image} {regions : Option MemoryRegions}
    {heap head tailStart index bound limit : Nat} {stepLimit cycleLimit : Nat → Nat} {exitOffset backOffset : BitVec 21}
    (code : Code whole head tailStart index bound exitOffset backOffset)
    (ports : Ports whole regions heap index bound) (space : heap+scratchBytes ≤ 2^64)
    (values : Nat → Heap) (s : State) (current remaining : Nat) (complete : current+remaining=limit)
    (input : Input s heap index bound current limit) (realizes : Realizes s heap (values current))
    (limitSmall : limit < 2^64) (pc : s.pc=pcAt head)
    (body : ∀j t,current ≤ j → j < limit → Invariant s t heap index values j → Input t heap index bound j limit →
      t.pc=pcAt (head+4) →
      ∃u steps cycles,CellCallChain64.Result whole regions tailStart heap t u (values (j+1)) steps cycles ∧
        steps ≤ stepLimit j ∧ cycles ≤ cycleLimit j) :
    ∃t steps cycles,Cps whole regions s t steps cycles ∧ t.pc=pcAt (tailStart+4) ∧
      Input t heap index bound limit limit ∧ Realizes t heap (values limit) ∧
      Persistent s t heap [index] ∧
      steps ≤ weightedCost stepLimit current remaining ∧ cycles ≤ weightedCost cycleLimit current remaining := by
  let Inv := fun j t => current ≤ j ∧ Invariant s t heap index values j
  have contract : WeightedBody whole regions heap head tailStart index bound limit stepLimit cycleLimit
      exitOffset backOffset Inv := by
    constructor
    · intro j t invariant
      exact ⟨invariant.1,invariant.2.memory (header_memory index bound t)
        (fun r kept => header_register index bound t r (by rcases kept with rfl|rfl <;> decide))⟩
    · intro j t invariant
      exact ⟨invariant.1,invariant.2.memory (terminal_memory index bound exitOffset t)
        (fun r kept => terminal_register index bound exitOffset t r (by rcases kept with rfl|rfl <;> decide))⟩
    · intro j t active invariant loopInput entryPC
      obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := body j t invariant.1 active invariant.2 loopInput entryPC
      have nextBase := (result.registers .x29 (Or.inl rfl)).trans loopInput.base
      have nextInput : Input u heap index bound j limit :=
        ⟨nextBase,(result.controls index code.indexSmall).trans loopInput.indexValue,
          (result.controls bound code.boundSmall).trans loopInput.boundValue⟩
      exact ⟨u,steps,cycles,result.execution,result.pc,nextInput,
        ⟨by have := invariant.1;omega,(invariant.2.after result).tail backOffset nextBase space code.indexSmall⟩,
        stepBound,cycleBound⟩
  obtain ⟨t,steps,cycles,execution,finalPC,finalInput,invariant,stepBound,cycleBound⟩ :=
    weighted_at code ports contract limitSmall remaining current complete s input
      ⟨Nat.le_refl _,Persistent.refl s heap [index],realizes⟩ pc
  exact ⟨t,steps,cycles,execution,finalPC,finalInput,invariant.2.realizes,invariant.2.persistent,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellPlanWeighted64
