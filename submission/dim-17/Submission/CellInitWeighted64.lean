import Submission.CellInitWeightedCost64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitWeighted64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops CellInitExecution64

theorem annotation_stages (n : Nat) : Initializer64Profiles.lift (Initializer64Profiles.plan n)=
    Initializer64Profiles.lift (Initializer64Profiles.gramPlan n)++
    Initializer64Profiles.lift (Initializer64Profiles.zeroNu n)++rowsAnnotations n++
    Initializer64Profiles.lift (Initializer64Profiles.determinantPlan n) := by
  rw [rowsAnnotations_source]
  simp only [Initializer64Profiles.plan,Initializer64Profiles.schurPlan,Initializer64Profiles.lift,
    List.map_append,List.append_assoc]

structure Result (regions : Option MemoryRegions) (s t : State) (heap n : Nat) (values : Heap)
    (steps cycles : Nat) : Prop where
  execution : ControlLoop64.Cps CellImage64.image regions s t steps cycles
  pc : t.pc=ControlLoop64.pcAt 988
  realizes : Realizes t heap (CellPlan64.executeCalls ((Initializer64.plan n).map CellPlan64.liftCall) values)
  persistent : Persistent s t heap [6,5,7,9,8]
  steps_bound : steps ≤ 150000000000
  cycles_bound : cycles ≤ 150000000000

theorem Result.steps_budget {regions : Option MemoryRegions} {s t : State} {heap n : Nat} {values : Heap}
    {steps cycles : Nat} (result : Result regions s t heap n values steps cycles) :
    steps ≤ 14*TargetBudget.initializerPairs+TargetBudget.initializerDivision+TargetFullBudget.initializerOverhead :=
  result.steps_bound.trans target_allowance

theorem Result.cycles_budget {regions : Option MemoryRegions} {s t : State} {heap n : Nat} {values : Heap}
    {steps cycles : Nat} (result : Result regions s t heap n values steps cycles) :
    cycles ≤ 14*TargetBudget.initializerPairs+TargetBudget.initializerDivision+TargetFullBudget.initializerOverhead :=
  result.cycles_bound.trans target_allowance

theorem initializer_at (regions : Option MemoryRegions) (s : State) (heap n : Nat)
    (small : n≤64) (pc : s.pc=ControlLoop64.pcAt 337)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.plan n).map CellPlan64.liftCall) values)
    (profile : CellProfileCost64.Profiles (Initializer64Profiles.lift (Initializer64Profiles.plan n)) values) :
    ∃t steps cycles,Result regions s t heap n values steps cycles := by
  rw [plan_stages,allSafe_append,allSafe_append,allSafe_append] at safe
  simp only [CellPlan64.executeCalls_append] at safe
  rw [annotation_stages,CellProfileCost64.profiles_append,CellProfileCost64.profiles_append,
    CellProfileCost64.profiles_append] at profile
  simp only [CellProfileCost64.calls_append,Initializer64Profiles.lift_calls,
    Initializer64Profiles.gramPlan_calls,Initializer64Profiles.zeroNu_calls,
    rowsAnnotations_calls,CellPlan64.executeCalls_append] at profile
  obtain ⟨a,gramSteps,gramCycles,gramRun,gramPC,gramValues,gramFrame,gramStepBound,gramCycleBound⟩ :=
    gramPlan_at regions s heap n small pc base storedN values realizes space access safe.1.1.1
  have first : Persistent s a heap [6,5,7,9,8] := gramFrame.weaken (by intro slot member;simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢;omega)
  obtain ⟨b,zeroSteps,zeroCycles,zeroRun,zeroPC,zeroValues,zeroFrame,zeroStepBound,zeroCycleBound⟩ :=
    zeroNu_at regions a heap n small gramPC
      ((first.registers .x29 (Or.inl rfl)).trans base)
      ((first.controls 2 (by decide) (by decide)).trans storedN)
      _ gramValues space access safe.1.1.2
  have second : Persistent s b heap [6,5,7,9,8] := first.trans (zeroFrame.weaken (by intro slot member;simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢;omega))
  obtain ⟨c,schurSteps,schurCycles,schurRun,schurPC,schurValues,schurFrame,schurStepBound,schurCycleBound⟩ :=
    schurBody_at regions b heap n small zeroPC
      ((second.registers .x29 (Or.inl rfl)).trans base)
      ((second.controls 2 (by decide) (by decide)).trans storedN)
      _ zeroValues space access safe.1.2 profile.1.2
  have third : Persistent s c heap [6,5,7,9,8] := second.trans (schurFrame.weaken (by intro slot member;simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢;omega))
  obtain ⟨t,detSteps,detCycles,detRun,detPC,detValues,detFrame,detStepBound,detCycleBound⟩ :=
    determinantPlan_at regions c heap n small schurPC
      ((third.registers .x29 (Or.inl rfl)).trans base)
      ((third.controls 2 (by decide) (by decide)).trans storedN)
      _ schurValues space access safe.2
  refine ⟨t,((gramSteps+zeroSteps)+schurSteps)+detSteps,((gramCycles+zeroCycles)+schurCycles)+detCycles,
    ⟨((gramRun.trans zeroRun).trans schurRun).trans detRun,detPC,?_,
      third.trans (detFrame.weaken (by intro slot member;simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢;omega)),?_,?_⟩⟩
  · rw [plan_stages,CellPlan64.executeCalls_append,CellPlan64.executeCalls_append,CellPlan64.executeCalls_append]
    exact detValues
  · have fixed := fixed_stage_bounds n small
    have weighted := schurPrice_bound n small
    omega
  · have fixed := fixed_stage_bounds n small
    have weighted := schurPrice_bound n small
    omega

theorem initializer_native_at {n : Nat} (regions : Option MemoryRegions) (s : State) (heap : Nat)
    (small : n≤64) (pc : s.pc=ControlLoop64.pcAt 337)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (basis : Hex.Matrix Int n n) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (stored : Initializer64.StoresBasis (CellPlan64.project values) basis) :
    (∃t steps cycles,Result regions s t heap n values steps cycles) ∧
    Controller64.NativeView (CellPlan64.project
      (CellPlan64.executeCalls ((Initializer64.plan n).map CellPlan64.liftCall) values)) (Core.initial basis) :=
  ⟨initializer_at regions s heap n small pc base storedN values realizes space access
      (initializer_safe values basis small bounded independent stored)
      (Initializer64Profiles.physical_profile values basis small bounded independent stored),
   CellPlan64.initializer_native values small basis stored⟩

end HermiteSVP.Lll.CellInitWeighted64
