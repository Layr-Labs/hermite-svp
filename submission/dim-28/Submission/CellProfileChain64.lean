import Submission.CellProfiles64
import Submission.CellCallChain64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellProfileCost64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellMachineCall64 CellInitializerSafety64 CellCallChain64

def setupSteps (machine : List Call) : Nat := (machine.map (fun call => call.steps)).sum
def setupCycles (machine : List Call) : Nat := (machine.map (fun call => call.cycles)).sum

/-- Compose actual generated call sites with effective-width bounds at every
integer-state prefix, instead of charging the allocated capacity of each cell. -/
theorem chain_at_profiled (machine : List Call) (annotated : Annotated)
    (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (sites : Sites whole start machine) (s : State) (pc : s.pc=ControlLoop64.pcAt start)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (safe : AllSafe (physicalCalls machine s) values)
    (matching : physicalCalls machine s=calls annotated) (profiled : Profiles annotated values) :
    ∃t steps cycles,Result whole regions (start+span machine) heap s t
      (CellPlan64.executeCalls (physicalCalls machine s) values) steps cycles ∧
      steps≤ setupSteps machine+cost annotated ∧ cycles≤ setupCycles machine+cost annotated := by
  induction machine generalizing annotated start s values with
  | nil =>
    cases annotated with
    | nil =>
      refine ⟨s,0,0,⟨?_,?_,realizes,ControlFrame.refl s heap,fun _ _ => rfl⟩,Nat.le_refl _,Nat.le_refl _⟩
      · intro fuel;simp only [Nat.zero_add,charge_zero]
      · simpa [span] using pc
    | cons pair rest => simp [physicalCalls,calls] at matching
  | cons call machine ih =>
    cases annotated with
    | nil => simp [physicalCalls,calls] at matching
    | cons pair rest =>
      rcases pair with ⟨semantic,widths⟩
      have eqs : call.concrete s=semantic ∧ physicalCalls machine s=calls rest := by
        simpa only [physicalCalls,calls,List.map_cons,List.cons.injEq] using matching
      have headSafe : CellSafety64.CallSafe (call.concrete s) values := safe.1
      have headProfile : Profile (call.concrete s) values widths := by rw [eqs.1];exact profiled.1
      obtain ⟨t,firstSteps,firstCycles,first,firstStepBound,firstCycleBound⟩ :=
        call_at_profiled call whole regions start heap sites.1 s pc base values realizes space ports headSafe widths headProfile
      have nextBase : t.getReg .x29=BitVec.ofNat 64 heap := (first.registers .x29 (Or.inl rfl)).trans base
      have stable := physicalCalls_stable machine s t heap base nextBase first.controls
      have restSafe : AllSafe (physicalCalls machine t) (CellPlan64.executeCall values (call.concrete s)) := by
        rw [stable];exact safe.2
      have restMatching : physicalCalls machine t=calls rest := stable.trans eqs.2
      have restProfiles : Profiles rest (CellPlan64.executeCall values (call.concrete s)) := by
        rw [eqs.1];exact profiled.2
      obtain ⟨u,nextSteps,nextCycles,next,nextStepBound,nextCycleBound⟩ :=
        ih rest (start+call.steps+1) sites.2 t first.pc nextBase _ first.realizes restSafe restMatching restProfiles
      have completed := (Result.of_call first).trans next
      have exitEq : start+call.steps+1+span machine=start+span (call::machine) := by
        simp only [span,List.map_cons,List.sum_cons];omega
      rw [exitEq,stable] at completed
      rw [eqs.1] at firstStepBound firstCycleBound
      refine ⟨u,firstSteps+nextSteps,firstCycles+nextCycles,completed,?_,?_⟩
      · simp only [setupSteps,cost,List.map_cons,List.sum_cons]
        change firstSteps+nextSteps≤call.steps+setupSteps machine+(budget semantic widths+cost rest)
        omega
      · simp only [setupCycles,cost,List.map_cons,List.sum_cons]
        change firstCycles+nextCycles≤call.cycles+setupCycles machine+(budget semantic widths+cost rest)
        omega

end HermiteSVP.Lll.CellProfileCost64
