import Submission.CellMachineBudget64
import Submission.CellInitializerSafety64

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HermiteSVP.Lll.CellCallChain64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellMachineCall64 CellInitializerSafety64

def physicalCalls (calls : List Call) (s : State) : List CellPlan64.Call := calls.map (fun call => call.concrete s)
def span (calls : List Call) : Nat := (calls.map (fun call => call.steps+1)).sum
def stepLimit (calls : List Call) : Nat := (calls.map (fun call => call.steps+call.maxLeafBudget)).sum
def cycleLimit (calls : List Call) : Nat := (calls.map (fun call => call.cycles+call.maxLeafBudget)).sum
def effStepLimit (calls : List Call) : Nat := (calls.map (fun call => call.steps+call.effMaxLeafBudget)).sum
def effCycleLimit (calls : List Call) : Nat := (calls.map (fun call => call.cycles+call.effMaxLeafBudget)).sum
def Sites (whole : Image) : Nat → List Call → Prop
  | _,[] => True
  | start,call::calls => call.Site whole start ∧ Sites whole (start+call.steps+1) calls

structure Result (whole : Image) (regions : Option MemoryRegions) (exit heap : Nat)
    (s t : State) (values : Heap) (steps cycles : Nat) : Prop where
  execution : ControlLoop64.Cps whole regions s t steps cycles
  pc : t.pc=ControlLoop64.pcAt exit
  realizes : Realizes t heap values
  controls : ControlFrame s t heap
  registers : ∀reg,reg=.x29 ∨ reg=.x30 → t.getReg reg=s.getReg reg

theorem Result.of_call {whole : Image} {regions : Option MemoryRegions} {caller heap : Nat}
    {s t : State} {values : Heap} {steps cycles : Nat}
    (result : CellCall64.Result whole regions caller heap s t values steps cycles) :
    Result whole regions (caller+1) heap s t values steps cycles :=
  ⟨result.execution,result.pc,result.realizes,result.controls,result.registers⟩

theorem Result.trans {whole : Image} {regions : Option MemoryRegions} {middle exit heap : Nat}
    {s t u : State} {before after : Heap} {firstSteps firstCycles nextSteps nextCycles : Nat}
    (first : Result whole regions middle heap s t before firstSteps firstCycles)
    (next : Result whole regions exit heap t u after nextSteps nextCycles) :
    Result whole regions exit heap s u after (firstSteps+nextSteps) (firstCycles+nextCycles) :=
  ⟨first.execution.trans next.execution,next.pc,next.realizes,first.controls.trans next.controls,
    fun reg kept => (next.registers reg kept).trans (first.registers reg kept)⟩

theorem physicalCalls_stable (calls : List Call) (s t : State) (heap : Nat)
    (sourceBase : s.getReg .x29=BitVec.ofNat 64 heap) (targetBase : t.getReg .x29=BitVec.ofNat 64 heap)
    (frame : ControlFrame s t heap) : physicalCalls calls t=physicalCalls calls s := by
  unfold physicalCalls
  apply List.map_congr_left
  intro call _
  exact call.concrete_control_stable s t heap sourceBase targetBase frame

/-- Execute a contiguous list of actual generated call sites. The integer
operand choices stay fixed because every leaf preserves the control bank. -/
theorem chain_at (calls : List Call) (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (sites : Sites whole start calls) (s : State) (pc : s.pc=ControlLoop64.pcAt start)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (safe : AllSafe (physicalCalls calls s) values) :
    ∃t steps cycles,Result whole regions (start+span calls) heap s t
      (CellPlan64.executeCalls (physicalCalls calls s) values) steps cycles ∧
      steps ≤ stepLimit calls ∧ cycles≤cycleLimit calls := by
  induction calls generalizing start s values with
  | nil =>
    refine ⟨s,0,0,⟨?_,?_,realizes,ControlFrame.refl s heap,fun _ _ => rfl⟩,Nat.le_refl _,Nat.le_refl _⟩
    · intro fuel
      simp only [Nat.zero_add,charge_zero]
    · simpa [span] using pc
  | cons call calls ih =>
    have headSafe : CellSafety64.CallSafe (call.concrete s) values := safe.1
    obtain ⟨t,firstSteps,firstCycles,first,firstStepBound,firstCycleBound⟩ :=
      call_at_bounded call whole regions start heap sites.1 s pc base values realizes space ports
        (CellSafetyInput64.input call s heap values realizes headSafe)
    have nextBase : t.getReg .x29=BitVec.ofNat 64 heap := (first.registers .x29 (Or.inl rfl)).trans base
    have stable := physicalCalls_stable calls s t heap base nextBase first.controls
    have restSafe : AllSafe (physicalCalls calls t) (CellPlan64.executeCall values (call.concrete s)) := by
      rw [stable]
      exact safe.2
    obtain ⟨u,nextSteps,nextCycles,next,nextStepBound,nextCycleBound⟩ :=
      ih (start+call.steps+1) sites.2 t first.pc nextBase _ first.realizes restSafe
    have completed := (Result.of_call first).trans next
    have exitEq : start+call.steps+1+span calls=start+span (call::calls) := by
      simp only [span,List.map_cons,List.sum_cons]
      omega
    rw [exitEq,stable] at completed
    refine ⟨u,firstSteps+nextSteps,firstCycles+nextCycles,completed,?_,?_⟩
    · change firstSteps+nextSteps≤call.steps+call.maxLeafBudget+stepLimit calls
      omega
    · change firstCycles+nextCycles≤call.cycles+call.maxLeafBudget+cycleLimit calls
      omega

theorem chain_at_eff (calls : List Call) (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (sites : Sites whole start calls) (s : State) (pc : s.pc=ControlLoop64.pcAt start)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (safe : AllSafeEff (physicalCalls calls s) values) :
    ∃t steps cycles,Result whole regions (start+span calls) heap s t
      (CellPlan64.executeCalls (physicalCalls calls s) values) steps cycles ∧
      steps ≤ effStepLimit calls ∧ cycles≤effCycleLimit calls := by
  induction calls generalizing start s values with
  | nil =>
    refine ⟨s,0,0,⟨?_,?_,realizes,ControlFrame.refl s heap,fun _ _ => rfl⟩,Nat.le_refl _,Nat.le_refl _⟩
    · intro fuel
      simp only [Nat.zero_add,charge_zero]
    · simpa [span] using pc
  | cons call calls ih =>
    have headSafe : CellSafety64.CallSafeEff (call.concrete s) values := safe.1
    obtain ⟨t,firstSteps,firstCycles,first,firstStepBound,firstCycleBound⟩ :=
      call_at_eff call whole regions start heap sites.1 s pc base values realizes space ports headSafe
    have nextBase : t.getReg .x29=BitVec.ofNat 64 heap := (first.registers .x29 (Or.inl rfl)).trans base
    have stable := physicalCalls_stable calls s t heap base nextBase first.controls
    have restSafe : AllSafeEff (physicalCalls calls t) (CellPlan64.executeCall values (call.concrete s)) := by
      rw [stable]
      exact safe.2
    obtain ⟨u,nextSteps,nextCycles,next,nextStepBound,nextCycleBound⟩ :=
      ih (start+call.steps+1) sites.2 t first.pc nextBase _ first.realizes restSafe
    have completed := (Result.of_call first).trans next
    have exitEq : start+call.steps+1+span calls=start+span (call::calls) := by
      simp only [span,List.map_cons,List.sum_cons]
      omega
    rw [exitEq,stable] at completed
    refine ⟨u,firstSteps+nextSteps,firstCycles+nextCycles,completed,?_,?_⟩
    · change firstSteps+nextSteps≤call.steps+call.effMaxLeafBudget+effStepLimit calls
      omega
    · change firstCycles+nextCycles≤call.cycles+call.effMaxLeafBudget+effCycleLimit calls
      omega

end HermiteSVP.Lll.CellCallChain64
