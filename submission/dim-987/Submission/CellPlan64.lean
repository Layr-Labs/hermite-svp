import Submission.CellHeap64
import Submission.Initializer64Layout
import Submission.Initializer64Native
import Submission.Controller64Native

/-! Exact integer operations on the physical cell allocation. The initializer's
abstract call schedule is transported through the proved injective allocation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellPlan64
open CellLayout64 CellHeap64

inductive Call where
  | small (dst : Cell) (value : Nat) | copy (dst src : Cell)
  | mul (dst left right : Cell) | add (dst left right : Cell) | sub (dst left right : Cell)
  | floor (dst numerator denominator : Cell) | abs (dst : Cell)
  deriving DecidableEq, Repr
def Call.target : Call → Cell
  | .small d _ | .copy d _ | .mul d _ _ | .add d _ _ | .sub d _ _ | .floor d _ _ | .abs d => d
def Call.result (call : Call) (heap : Heap) : Int := match call with
  | .small _ value => value | .copy _ a => heap a | .mul _ a b => heap a*heap b
  | .add _ a b => heap a+heap b | .sub _ a b => heap a-heap b
  | .floor _ a b => heap a / heap b | .abs a => |heap a|
def executeCall (heap : Heap) (call : Call) : Heap := CellHeap64.assign heap call.target (call.result heap)
def executeCalls (calls : List Call) (heap : Heap) : Heap := calls.foldl executeCall heap

@[simp] theorem executeCall_target (heap : Heap) (call : Call) : executeCall heap call call.target=call.result heap := by
  simp [executeCall,CellHeap64.assign]
theorem executeCall_frame (heap : Heap) (call : Call) (cell : Cell) (apart : cell≠call.target) :
    executeCall heap call cell=heap cell := by simp [executeCall,CellHeap64.assign,apart]
theorem executeCalls_append (left right : List Call) (heap : Heap) :
    executeCalls (left++right) heap=executeCalls right (executeCalls left heap) := by
  simp [executeCalls,List.foldl_append]
theorem executeCalls_frame (calls : List Call) (heap : Heap) (cell : Cell)
    (apart : ∀call∈calls,cell≠call.target) : executeCalls calls heap cell=heap cell := by
  induction calls generalizing heap with
  | nil => rfl
  | cons call rest ih =>
    change executeCalls rest (executeCall heap call) cell=heap cell
    rw [ih _ (by intro c hc;exact apart c (by simp [hc])),executeCall_frame heap call cell (apart call (by simp))]

def liftCall : Initializer64.Call → Call
  | .zero d => .small d.toLayout 0 | .one d => .small d.toLayout 1
  | .copy d a => .copy d.toLayout a.toLayout
  | .mul d a b => .mul d.toLayout a.toLayout b.toLayout
  | .add d a b => .add d.toLayout a.toLayout b.toLayout
  | .sub d a b => .sub d.toLayout a.toLayout b.toLayout
  | .floor d a b => .floor d.toLayout a.toLayout b.toLayout

def Project (physical : Heap) (semantic : Initializer64.Heap) : Prop :=
  ∀cell,cell.allocated → physical cell.toLayout=semantic cell
def project (physical : Heap) : Initializer64.Heap := fun cell => physical cell.toLayout

theorem project_refl (physical : Heap) : Project physical (project physical) := fun _ _ => rfl
theorem lift_target (call : Initializer64.Call) : (liftCall call).target=call.target.toLayout := by cases call <;> rfl

theorem lift_result (physical : Heap) (semantic : Initializer64.Heap) (view : Project physical semantic)
    (call : Initializer64.Call) (allocated : call.allocated) :
    (liftCall call).result physical=call.result semantic := by
  cases call with
  | zero d => rfl
  | one d => rfl
  | copy d a => exact view a (allocated.2 a (by simp [Initializer64.Call.sources]))
  | mul d a b | add d a b | sub d a b | floor d a b =>
    have ha := view a (allocated.2 a (by simp [Initializer64.Call.sources]))
    have hb := view b (allocated.2 b (by simp [Initializer64.Call.sources]))
    simp only [liftCall,Call.result,Initializer64.Call.result,ha,hb]

theorem lift_execute (physical : Heap) (semantic : Initializer64.Heap) (view : Project physical semantic)
    (call : Initializer64.Call) (allocated : call.allocated) :
    Project (executeCall physical (liftCall call)) (Initializer64.executeCall semantic call) := by
  intro cell cellAllocated
  by_cases same : cell=call.target
  · subst cell
    rw [← lift_target,executeCall_target,Initializer64.executeCall_target,lift_result physical semantic view call allocated]
  · have apart : cell.toLayout≠(liftCall call).target := by
      rw [lift_target]
      intro equal
      exact same (Initializer64.Cell.toLayout_injective cell call.target cellAllocated allocated.1 equal)
    rw [executeCall_frame physical (liftCall call) cell.toLayout apart,
      Initializer64.executeCall_frame semantic call cell same]
    exact view cell cellAllocated

theorem lift_execute_list (physical : Heap) (semantic : Initializer64.Heap) (view : Project physical semantic)
    (calls : List Initializer64.Call) (allocated : ∀call∈calls,call.allocated) :
    Project (executeCalls (calls.map liftCall) physical) (Initializer64.executeCalls calls semantic) := by
  induction calls generalizing physical semantic with
  | nil => exact view
  | cons call rest ih =>
    change Project (executeCalls (rest.map liftCall) (executeCall physical (liftCall call)))
      (Initializer64.executeCalls rest (Initializer64.executeCall semantic call))
    exact ih _ _ (lift_execute physical semantic view call (allocated call (by simp)))
      (by intro c hc;exact allocated c (by simp [hc]))

theorem initializer_projection (physical : Heap) (n : Nat) (small : n≤1024) :
    Project (executeCalls ((Initializer64.plan n).map liftCall) physical)
      (Initializer64.executeCalls (Initializer64.plan n) (project physical)) :=
  lift_execute_list physical (project physical) (project_refl physical) (Initializer64.plan n)
    (Initializer64.plan_allocated n small)

theorem initializer_native {n : Nat} (physical : Heap) (small : n≤1024)
    (basis : Hex.Matrix Int n n) (stored : Initializer64.StoresBasis (project physical) basis) :
    Controller64.NativeView (project (executeCalls ((Initializer64.plan n).map liftCall) physical))
      (Core.initial basis) := by
  have projection := initializer_projection physical n small
  have represented := Initializer64.plan_initial (project physical) basis stored
  constructor
  · intro i j
    rw [project,projection (.basis i.val j.val) (by simp only [Initializer64.Cell.allocated];omega)]
    exact represented.basisStored i j
  · intro i j lower
    rw [project,projection (.nu i.val j.val) (by simp only [Initializer64.Cell.allocated];omega)]
    exact represented.coefficients i j
  · intro i
    rw [project,projection (.determinant i.val) (by simp only [Initializer64.Cell.allocated];omega)]
    exact represented.determinants i

end HermiteSVP.Lll.CellPlan64
