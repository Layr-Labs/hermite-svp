import Submission.SignedMemory

/-! The concrete buffer-level call schedule for the pinned Gram/Schur initializer.
Each active dimension has a finite straight-line schedule. Calls are bound to the
verified arithmetic images by the machine-refinement layer; this file itself
makes no RISC-V execution claim. -/
namespace HermiteSVP.Lll.InitializerPlan

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

inductive Cell where
  | basis (row col : Nat)
  | gram (row col : Nat)
  | nu (row col : Nat)
  | determinant (index : Nat)
  | wide (index : Nat)
  | small (index : Nat)
  deriving DecidableEq, Repr

def Cell.offset : Cell → Nat
  | .basis i j => 40*(4*i+j)
  | .nu i j => 640+40*(4*i+j)
  | .determinant j => 1280+32*j
  | .wide j => 1856+72*j
  | .small j => 2072+40*j
  | .gram i j => 2176+40*(4*i+j)

def Cell.width : Cell → Nat
  | .wide _ => 8
  | _ => 4

def Cell.unsigned : Cell → Bool
  | .determinant _ => true
  | _ => false

def Cell.bytes (cell : Cell) : Nat := 8*(cell.width+if cell.unsigned then 0 else 1)

def Cell.placed : Cell → Prop
  | .basis i j | .gram i j | .nu i j => i<4 ∧ j<4
  | .determinant j => j<5
  | .wide j => j<3
  | .small j => j<2

inductive Call where
  | zero (dst : Cell)
  | oneD
  | copy4 (dst src : Cell)
  | copy8 (dst src : Cell)
  | mul4 (dst left right : Cell)
  | add8 (dst left right : Cell)
  | sub8 (dst left right : Cell)
  | floor8 (dst numerator denominator : Cell)
  | narrow4 (dst src : Cell)
  | copyD (dstIndex : Nat) (src : Cell)
  deriving DecidableEq, Repr

def Cell.signedWidth (cell : Cell) (width : Nat) : Prop :=
  cell.placed ∧ cell.width=width ∧ cell.unsigned=false

def Call.Typed : Call → Prop
  | .zero dst => dst.placed
  | .oneD => True
  | .copy4 dst src => dst.signedWidth 4 ∧ src.signedWidth 4
  | .copy8 dst src => dst.signedWidth 8 ∧ src.signedWidth 8
  | .mul4 dst a b => dst.signedWidth 8 ∧ a.signedWidth 4 ∧ b.signedWidth 4
  | .add8 dst a b | .sub8 dst a b => dst.signedWidth 8 ∧ a.signedWidth 8 ∧ b.signedWidth 8 ∧ dst≠a ∧ dst≠b
  | .floor8 dst num den => dst.signedWidth 8 ∧ num.signedWidth 8 ∧ den.signedWidth 4
  | .narrow4 dst src => dst.signedWidth 4 ∧ src.signedWidth 8
  | .copyD j src => j<5 ∧ src.signedWidth 4

instance (cell : Cell) : Decidable cell.placed := by
  cases cell <;> unfold Cell.placed <;> infer_instance

instance (cell : Cell) (width : Nat) : Decidable (cell.signedWidth width) := by
  unfold Cell.signedWidth
  infer_instance

instance (call : Call) : Decidable call.Typed := by
  cases call <;> unfold Call.Typed <;> infer_instance

abbrev Heap := Cell → Int

def Call.target : Call → Cell
  | .zero dst | .copy4 dst _ | .copy8 dst _ | .mul4 dst _ _ | .add8 dst _ _ | .sub8 dst _ _
  | .floor8 dst _ _ | .narrow4 dst _ => dst
  | .oneD => .determinant 0
  | .copyD j _ => .determinant j

def Call.result (call : Call) (heap : Heap) : Int :=
  match call with
  | .zero _ => 0
  | .oneD => 1
  | .copy4 _ src | .copy8 _ src | .narrow4 _ src | .copyD _ src => heap src
  | .mul4 _ left right => heap left*heap right
  | .add8 _ left right => heap left+heap right
  | .sub8 _ left right => heap left-heap right
  | .floor8 _ num den => heap num / heap den

def executeCall (heap : Heap) (call : Call) : Heap := Function.update heap call.target (call.result heap)
def executeCalls (calls : List Call) (heap : Heap) : Heap := calls.foldl executeCall heap

/-- Numerical obligations required when binding the finite-width arithmetic image. -/
def Call.Safe (call : Call) (heap : Heap) : Prop :=
  match call with
  | .zero _ | .oneD | .copy4 _ _ | .copy8 _ _ => True
  | .mul4 _ a b => |heap a|<2^256 ∧ |heap b|<2^256
  | .add8 _ a b | .sub8 _ a b => |heap a|+|heap b|<2^512
  | .floor8 _ num den => |heap num|<2^512 ∧ 0<heap den ∧ heap den<2^256
  | .narrow4 _ src => |heap src|<2^256
  | .copyD _ src => 0≤heap src ∧ heap src<2^256

def SafeCalls : List Call → Heap → Prop
  | [],_ => True
  | call::rest,heap => call.Safe heap ∧ SafeCalls rest (executeCall heap call)

/-- One exact integer dot product, accumulated at512 bits before proven-safe narrowing. -/
def gramCell (n i j : Nat) : List Call :=
  [.zero (.wide 0)] ++
    (List.range n).flatMap (fun k =>
      [.mul4 (.wide 1) (.basis i k) (.basis j k),
       .add8 (.wide 2) (.wide 0) (.wide 1),
       .copy8 (.wide 0) (.wide 2)]) ++
    [.narrow4 (.gram i j) (.wide 0)]

def gramPlan (n : Nat) : List Call :=
  (List.range n).flatMap (fun i => (List.range n).flatMap (gramCell n i))

/-- One step of the exact fraction-free sigma recurrence in the pinned source. -/
def sigmaStep (i j p : Nat) : List Call :=
  [.narrow4 (.small 0) (.wide 0),
   .mul4 (.wide 0) (.nu p p) (.small 0),
   .mul4 (.wide 1) (.nu i p) (.nu j p),
   .add8 (.wide 2) (.wide 0) (.wide 1),
       .copy8 (.wide 0) (.wide 2),
   .floor8 (.wide 0) (.wide 0) (.nu (p-1) (p-1))]

def schurCell (i j : Nat) : List Call :=
  if j=0 then [.copy4 (.nu i 0) (.gram i 0)]
  else [.mul4 (.wide 0) (.nu i 0) (.nu j 0)] ++
    (List.range' 1 (j-1)).flatMap (sigmaStep i j) ++
    [.mul4 (.wide 1) (.nu (j-1) (j-1)) (.gram i j),
     .sub8 (.wide 2) (.wide 1) (.wide 0),
     .narrow4 (.nu i j) (.wide 2)]

def zeroNu (n : Nat) : List Call :=
  (List.range n).flatMap (fun i => (List.range n).map (fun j => .zero (.nu i j)))

def schurPlan (n : Nat) : List Call :=
  zeroNu n ++ (List.range n).flatMap (fun i => (List.range (i+1)).flatMap (schurCell i))

def determinantPlan (n : Nat) : List Call :=
  [.oneD] ++ (List.range n).map (fun i => .copyD (i+1) (.nu i i))

def plan (n : Nat) : List Call := gramPlan n ++ schurPlan n ++ determinantPlan n

@[simp] theorem executeCall_target (heap : Heap) (call : Call) :
    executeCall heap call call.target=call.result heap := by simp [executeCall]

theorem executeCall_frame (heap : Heap) (call : Call) (cell : Cell) (apart : cell≠call.target) :
    executeCall heap call cell=heap cell := by simp [executeCall,apart]

theorem executeCalls_append (a b : List Call) (heap : Heap) :
    executeCalls (a++b) heap=executeCalls b (executeCalls a heap) := by
  simp [executeCalls,List.foldl_append]

theorem executeCalls_frame (calls : List Call) (heap : Heap) (cell : Cell)
    (apart : ∀ call∈calls, cell≠call.target) : executeCalls calls heap cell=heap cell := by
  induction calls generalizing heap with
  | nil => rfl
  | cons call rest ih =>
    change executeCalls rest (executeCall heap call) cell=heap cell
    rw [ih _ (by intro call hc; exact apart call (by simp [hc])),
      executeCall_frame heap call cell (apart call (by simp))]

/-- Cell assignments leave the entire original row basis unchanged. -/
theorem plan_preserves_basis (n i j : Nat) (heap : Heap) :
    executeCalls (plan n) heap (.basis i j)=heap (.basis i j) := by
  apply executeCalls_frame
  intro call member
  simp only [plan,gramPlan,gramCell,schurPlan,zeroNu,schurCell,sigmaStep,determinantPlan,
    List.mem_append,List.mem_flatMap,List.mem_map,List.mem_cons,List.mem_singleton] at member
  aesop (add simp [Call.target,sigmaStep])

/-- Exactly four finite schedules are needed; all use the same allocated memory ABI. -/
theorem plan_lengths : (plan 1).length=9 ∧ (plan 2).length=45 ∧
    (plan 3).length=133 ∧ (plan 4).length=297 := by decide

theorem plan_typed (n : Nat) (small : n≤4) : ∀ call∈plan n, call.Typed := by
  interval_cases n <;> decide

/-- Every allocated cell is disjoint from every different allocated cell. -/
theorem Cell.disjoint (a b : Cell) (pa : a.placed) (pb : b.placed) (different : a≠b) :
    a.offset+a.bytes≤b.offset ∨ b.offset+b.bytes≤a.offset := by
  cases a <;> cases b <;>
    simp_all [Cell.placed,Cell.offset,Cell.bytes,Cell.width,Cell.unsigned] <;> omega

theorem Cell.in_heap (cell : Cell) (placed : cell.placed) : cell.offset+cell.bytes≤2816 := by
  cases cell <;> simp_all [Cell.placed,Cell.offset,Cell.bytes,Cell.width,Cell.unsigned] <;> omega

end HermiteSVP.Lll.InitializerPlan
