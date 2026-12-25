import Submission.InitializerSource

/-! Generic exact-integer call schedule for the 64-dimensional initializer.
The old fixed-width initializer is not used. Every arithmetic output is distinct
from its source cells, and the Schur accumulator remains in the wide bank. -/
namespace HermiteSVP.Lll.Initializer64
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

inductive Cell where
  | basis (row col : Nat) | gram (row col : Nat) | nu (row col : Nat)
  | determinant (index : Nat) | wide (index : Nat)
  deriving DecidableEq, Repr
abbrev Heap := Cell → Int
inductive Call where
  | zero (dst : Cell) | one (dst : Cell) | copy (dst src : Cell)
  | mul (dst left right : Cell) | add (dst left right : Cell) | sub (dst left right : Cell)
  | floor (dst numerator denominator : Cell)
  deriving DecidableEq, Repr

def Call.target : Call → Cell
  | .zero d | .one d | .copy d _ | .mul d _ _ | .add d _ _ | .sub d _ _ | .floor d _ _ => d
def Call.sources : Call → List Cell
  | .zero _ | .one _ => [] | .copy _ a => [a]
  | .mul _ a b | .add _ a b | .sub _ a b | .floor _ a b => [a,b]
def Call.result (call : Call) (heap : Heap) : Int := match call with
  | .zero _ => 0 | .one _ => 1 | .copy _ a => heap a
  | .mul _ a b => heap a*heap b | .add _ a b => heap a+heap b | .sub _ a b => heap a-heap b
  | .floor _ a b => heap a / heap b

def executeCall (heap : Heap) (call : Call) : Heap := Function.update heap call.target (call.result heap)
def executeCalls (calls : List Call) (heap : Heap) : Heap := calls.foldl executeCall heap

@[simp] theorem executeCall_target (heap : Heap) (call : Call) : executeCall heap call call.target=call.result heap := by simp [executeCall]
theorem executeCall_frame (heap : Heap) (call : Call) (cell : Cell) (apart : cell≠call.target) : executeCall heap call cell=heap cell := by simp [executeCall,apart]
theorem executeCalls_append (a b : List Call) (heap : Heap) : executeCalls (a++b) heap=executeCalls b (executeCalls a heap) := by simp [executeCalls,List.foldl_append]
theorem executeCalls_frame (calls : List Call) (heap : Heap) (cell : Cell) (apart : ∀call∈calls,cell≠call.target) : executeCalls calls heap cell=heap cell := by
  induction calls generalizing heap with
  | nil => rfl
  | cons call rest ih =>
    change executeCalls rest (executeCall heap call) cell=heap cell
    rw [ih _ (by intro call hc;exact apart call (by simp [hc])),executeCall_frame heap call cell (apart call (by simp))]

def gramStep (i j k : Nat) : List Call :=
  [.mul (.wide 1) (.basis i k) (.basis j k),.add (.wide 2) (.wide 0) (.wide 1),.copy (.wide 0) (.wide 2)]
def gramCell (n i j : Nat) : List Call :=
  [.zero (.wide 0)]++(List.range n).flatMap (gramStep i j)++[.copy (.gram i j) (.wide 0)]
def gramPlan (n : Nat) : List Call := (List.range n).flatMap (fun i => (List.range n).flatMap (gramCell n i))
def sigmaStep (i j p : Nat) : List Call :=
  [.mul (.wide 1) (.nu p p) (.wide 0),.mul (.wide 2) (.nu i p) (.nu j p),
   .add (.wide 3) (.wide 1) (.wide 2),.floor (.wide 0) (.wide 3) (.nu (p-1) (p-1))]
def schurCell (i j : Nat) : List Call :=
  if j=0 then [.copy (.nu i 0) (.gram i 0)]
  else [.mul (.wide 0) (.nu i 0) (.nu j 0)]++(List.range' 1 (j-1)).flatMap (sigmaStep i j)++
    [.mul (.wide 1) (.nu (j-1) (j-1)) (.gram i j),.sub (.wide 2) (.wide 1) (.wide 0),.copy (.nu i j) (.wide 2)]
def zeroNu (n : Nat) : List Call := (List.range n).flatMap (fun i => (List.range n).map (fun j => .zero (.nu i j)))
def schurPlan (n : Nat) : List Call := zeroNu n++(List.range n).flatMap (fun i => (List.range (i+1)).flatMap (schurCell i))
def determinantPlan (n : Nat) : List Call := [.one (.determinant 0)]++(List.range n).map (fun i => .copy (.determinant (i+1)) (.nu i i))
def plan (n : Nat) : List Call := gramPlan n++schurPlan n++determinantPlan n

theorem plan_output_separation (n : Nat) (call : Call) (member : call∈plan n) : call.target∉call.sources := by
  simp only [plan,gramPlan,gramCell,gramStep,schurPlan,zeroNu,schurCell,sigmaStep,determinantPlan,
    List.mem_append,List.mem_flatMap,List.mem_map,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  aesop (add simp [Call.target,Call.sources,sigmaStep])

theorem plan_preserves_basis (n i j : Nat) (heap : Heap) : executeCalls (plan n) heap (.basis i j)=heap (.basis i j) := by
  apply executeCalls_frame
  intro call member
  simp only [plan,gramPlan,gramCell,gramStep,schurPlan,zeroNu,schurCell,sigmaStep,determinantPlan,
    List.mem_append,List.mem_flatMap,List.mem_map,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  aesop (add simp [Call.target,sigmaStep])
end HermiteSVP.Lll.Initializer64
