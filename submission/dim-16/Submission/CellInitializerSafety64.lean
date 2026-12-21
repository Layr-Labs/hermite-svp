import Submission.Initializer64SafetyPrefix
import Submission.CellSafetyInput64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellInitializerSafety64
open CellHeap64 CellPlan64

def AllSafe : List Call → Heap → Prop
  | [],_ => True
  | call::calls,values => CellSafety64.CallSafe call values ∧ AllSafe calls (executeCall values call)

theorem allSafe_append (before after : List Call) (values : Heap) :
    AllSafe (before++after) values ↔ AllSafe before values ∧ AllSafe after (executeCalls before values) := by
  induction before generalizing values with
  | nil => simp [AllSafe,executeCalls]
  | cons call calls ih => simp only [List.cons_append,AllSafe,ih,executeCalls,List.foldl_cons,and_assoc]

def AllSafeEff : List Call → Heap → Prop
  | [],_ => True
  | call::calls,values => CellSafety64.CallSafeEff call values ∧ AllSafeEff calls (executeCall values call)

theorem allSafeEff_append (before after : List Call) (values : Heap) :
    AllSafeEff (before++after) values ↔ AllSafeEff before values ∧ AllSafeEff after (executeCalls before values) := by
  induction before generalizing values with
  | nil => simp [AllSafeEff,executeCalls]
  | cons call calls ih => simp only [List.cons_append,AllSafeEff,ih,executeCalls,List.foldl_cons,and_assoc]

theorem AllSafeEff.toAllSafe {calls : List Call} {values : Heap} (h : AllSafeEff calls values) :
    AllSafe calls values := by
  induction calls generalizing values with
  | nil => trivial
  | cons call calls ih => exact ⟨h.1.toCallSafe, ih h.2⟩

theorem allSafe_prefix (calls before after : List Call) (call : Call) (values : Heap)
    (safe : AllSafe calls values) (split : before++call::after=calls) :
    CellSafety64.CallSafe call (executeCalls before values) := by
  rw [← split,allSafe_append] at safe
  exact safe.2.1

theorem numeric_transfer (call : Initializer64.Call) (source target : Initializer64.Heap)
    (safe : Initializer64Safety.NumericSafe call source)
    (same : ∀cell∈call.sources,target cell=source cell) : Initializer64Safety.NumericSafe call target := by
  cases call with
  | zero _ | one _ => trivial
  | copy d a => simpa only [Initializer64Safety.NumericSafe,same a (by simp [Initializer64.Call.sources])] using safe
  | mul d a b | add d a b | sub d a b | floor d a b =>
    simpa only [Initializer64Safety.NumericSafe,same a (by simp [Initializer64.Call.sources]),
      same b (by simp [Initializer64.Call.sources])] using safe

theorem lift_safe (calls : List Initializer64.Call) (physical : Heap) (semantic : Initializer64.Heap)
    (view : Project physical semantic) (safe : Initializer64Safety.SafeCalls calls semantic)
    (allocated : ∀call∈calls,call.allocated)
    (apart : ∀call∈calls,∀source∈call.sources,call.target≠source) :
    AllSafe (calls.map liftCall) physical := by
  induction calls generalizing physical semantic with
  | nil => trivial
  | cons call calls ih =>
    have allocatedHead := allocated call (by simp)
    have current : Initializer64Safety.NumericSafe call (project physical) :=
      numeric_transfer call semantic (project physical) safe.1
        (by intro cell member;exact view cell (allocatedHead.2 cell member))
    refine ⟨Initializer64Safety.numeric_lift call physical current allocatedHead (apart call (by simp)),?_⟩
    exact ih _ _ (lift_execute physical semantic view call allocatedHead) safe.2
      (by intro c hc;exact allocated c (by simp [hc]))
      (by intro c hc;exact apart c (by simp [hc]))

/-- Every source-level prefix of the full physical initializer is safe, starting
from any realized heap containing the eligible basis. Temporary initial values
are unrestricted because the schedule initializes them before reading them. -/
theorem initializer_safe {n : Nat} (values : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 16) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (stored : Initializer64.StoresBasis (project values) basis) :
    AllSafe ((Initializer64.plan n).map liftCall) values := by
  apply lift_safe (Initializer64.plan n) values (project values) (project_refl values)
    (Initializer64Safety.plan_safe (project values) basis small bounded independent stored)
  · exact Initializer64.plan_allocated n (by omega)
  · intro call member source read equal
    apply Initializer64.plan_output_separation n call member
    rw [equal]
    exact read

theorem initializer_prefix_safe {n : Nat} (values : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 16) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (stored : Initializer64.StoresBasis (project values) basis)
    (before after : List Call) (call : Call)
    (split : before++call::after=(Initializer64.plan n).map liftCall) :
    CellSafety64.CallSafe call (executeCalls before values) :=
  allSafe_prefix _ before after call values (initializer_safe values basis small bounded independent stored) split

/-- Direct discharge of the actual machine-call Input obligation at every
initializer prefix. The caller only identifies its concrete decoded operands. -/
theorem initializer_machine_input {n : Nat} (values : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 16) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (stored : Initializer64.StoresBasis (project values) basis)
    (before after : List Call) (call : Call)
    (split : before++call::after=(Initializer64.plan n).map liftCall)
    (machine : CellMachineCall64.Call) (s : HermiteSVP.Riscv.State) (heap : Nat)
    (realizes : Realizes s heap (executeCalls before values)) (concrete : machine.concrete s=call) :
    machine.Input s heap (executeCalls before values) := by
  apply CellSafetyInput64.input machine s heap _ realizes
  rw [concrete]
  exact initializer_prefix_safe values basis small bounded independent stored before after call split

end HermiteSVP.Lll.CellInitializerSafety64
