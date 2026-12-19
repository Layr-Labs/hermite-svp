import Submission.ControlLoop64Complete

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.ControlLoop64
open RiscvZkvm.Rv64 Riscv RiscvCandidate

/-- Exact sum of the per-index body ceilings and the literal loop overhead. -/
def weightedCost (price : Nat → Nat) (current : Nat) : Nat → Nat
  | 0 => 4
  | remaining+1 => 7+price current+weightedCost price (current+1) remaining

/-- Existential bodies with a separate certified price at every loop index. -/
structure WeightedBody (image : Image) (regions : Option MemoryRegions)
    (heap head tailStart index bound limit : Nat) (stepLimit cycleLimit : Nat → Nat)
    (exitOffset backOffset : BitVec 21) (Invariant : Nat → State → Prop) : Prop where
  headerInvariant : ∀current s,Invariant current s → Invariant current (header index bound s)
  terminalInvariant : ∀current s,Invariant current s → Invariant current (terminal index bound exitOffset s)
  execute : ∀current s,current<limit → Invariant current s → Input s heap index bound current limit →
    s.pc=pcAt (head+4) → ∃t steps cycles,Cps image regions s t steps cycles ∧
      t.pc=pcAt tailStart ∧ Input t heap index bound current limit ∧
      Invariant (current+1) (tail index backOffset t) ∧ steps ≤ stepLimit current ∧ cycles ≤ cycleLimit current

theorem weighted_at {image : Image} {regions : Option MemoryRegions}
    {heap head tailStart index bound limit : Nat} {stepLimit cycleLimit : Nat → Nat} {exitOffset backOffset : BitVec 21}
    {Invariant : Nat → State → Prop}
    (code : Code image head tailStart index bound exitOffset backOffset)
    (ports : Ports image regions heap index bound)
    (contract : WeightedBody image regions heap head tailStart index bound limit stepLimit cycleLimit exitOffset backOffset Invariant)
    (limitSmall : limit<2^64) (remaining current : Nat) (complete : current+remaining=limit)
    (s : State) (input : Input s heap index bound current limit) (invariant : Invariant current s)
    (pc : s.pc=pcAt head) :
    ∃t steps cycles,Cps image regions s t steps cycles ∧ t.pc=pcAt (tailStart+4) ∧
      Input t heap index bound limit limit ∧ Invariant limit t ∧
      steps ≤ weightedCost stepLimit current remaining ∧ cycles ≤ weightedCost cycleLimit current remaining := by
  induction remaining generalizing current s with
  | zero =>
    have same : current=limit := by omega
    subst current
    refine ⟨terminal index bound exitOffset s,4,4,
      terminal_at code ports s input limitSmall limitSmall (by omega) pc,
      terminal_pc code s input limitSmall limitSmall (by omega) pc,
      terminal_input exitOffset input,contract.terminalInvariant limit s invariant,?_,?_⟩ <;> simp [weightedCost]
  | succ remaining ih =>
    have active : current<limit := by omega
    let entry := header index bound s
    have entryInput : Input entry heap index bound current limit := header_input input
    have entryInvariant : Invariant current entry := contract.headerInvariant current s invariant
    have entryPC : entry.pc=pcAt (head+4) := by
      rw [header_pc index bound heap current limit head s code.indexSmall code.boundSmall input (by omega) limitSmall pc,
        ite_eq_left active]
    obtain ⟨t,bodySteps,bodyCycles,bodyRun,bodyPC,bodyInput,nextInvariant,bodyStepBound,bodyCycleBound⟩ :=
      contract.execute current entry active entryInvariant entryInput entryPC
    have nextInput := tail_input backOffset t code.indexSmall ports bodyInput
    have nextPC := tail_pc code t bodyPC
    obtain ⟨u,restSteps,restCycles,restRun,restPC,restInput,restInvariant,restStepBound,restCycleBound⟩ :=
      ih (current+1) (by omega) (tail index backOffset t) nextInput nextInvariant nextPC
    refine ⟨u,(3+bodySteps+4)+restSteps,(3+bodyCycles+4)+restCycles,
      (((header_at code ports s input.base pc).trans bodyRun).trans
        (tail_at code ports t bodyInput.base bodyPC)).trans restRun,
      restPC,restInput,restInvariant,?_,?_⟩
    · change _ ≤ 7+stepLimit current+weightedCost stepLimit (current+1) remaining
      omega
    · change _ ≤ 7+cycleLimit current+weightedCost cycleLimit (current+1) remaining
      omega

theorem weightedCost_sum (price : Nat → Nat) (current remaining : Nat) :
    weightedCost price current remaining=((List.range' current remaining).map (fun i => 7+price i)).sum+4 := by
  induction remaining generalizing current with
  | zero => simp [weightedCost]
  | succ remaining ih =>
    rw [weightedCost,List.range'_succ,List.map_cons,List.sum_cons,ih]
    omega

end HermiteSVP.Lll.ControlLoop64
