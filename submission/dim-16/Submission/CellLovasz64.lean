import Submission.CellReduction64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellLovasz64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64 CellReduction64

def constantThree : Cell := ⟨.constant,3⟩
def constantFifty : Cell := ⟨.constant,2⟩
def Constants (v : Heap) : Prop := v constantThree=999 ∧ v constantFifty=500
def plan (k : Nat) : List Call :=
  [.mul (wide 0) (determinant (k+1)) (determinant (k-1)),
   .mul (wide 1) (nu k (k-1)) (nu k (k-1)),
   .add (wide 2) (wide 0) (wide 1),.add (wide 0) (wide 2) (wide 2),
   .mul (wide 1) (wide 0) constantFifty,.mul (wide 0) (determinant k) (determinant k),
   .mul (wide 2) (wide 0) constantThree,.sub (wide 3) (wide 1) (wide 2)]
def state (heap : Heap) (k : Nat) : Heap := executeCalls (plan k) heap

theorem frame (heap : Heap) (k : Nat) (cell : Cell) (persistent : cell.kind≠.wide) :
    state heap k cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro same <;> exact persistent (congrArg Cell.kind same)

theorem difference (heap : Heap) (k : Nat) (three : Constants heap) :
    state heap k (wide 3)=
      1000*(heap (determinant (k-1))*heap (determinant (k+1))+heap (nu k (k-1))^2)-999*heap (determinant k)^2 := by
  have three' : heap ⟨.constant,3⟩=999 := three.1
  have fifty' : heap ⟨.constant,2⟩=500 := three.2
  simp [state,plan,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,
    wide,nu,determinant,constantThree,constantFifty,three',fifty']
  ring

theorem native_view {n : Nat} (heap : Heap) (k : Nat) (native : Core.State n n)
    (view : Controller64.NativeView (project heap) native) :
    Controller64.NativeView (project (state heap k)) native := by
  apply view.transfer
  intro cell relevant
  change state heap k cell.toLayout=heap cell.toLayout
  apply frame
  cases cell <;> simp_all [Controller64.Relevant,Initializer64.Cell.toLayout]

theorem negative_iff_swap (heap : Heap) (k : Nat) (three : Constants heap) :
    state heap k (wide 3)<0 ↔ Controller64.lovaszGuard (project heap) k (999/1000)=false := by
  rw [difference heap k three,Controller64.lovaszGuard_three_quarters]
  have left : Controller64.lovaszLeft (project heap) k=
      1000*(heap (determinant (k-1))*heap (determinant (k+1))+heap (nu k (k-1))^2) := rfl
  have right : Controller64.lovaszRight (project heap) k=999*heap (determinant k)^2 := rfl
  rw [left,right]
  constructor
  · intro negative
    apply decide_eq_false_iff_not.mpr
    omega
  · intro negative
    have failed := decide_eq_false_iff_not.mp negative
    omega

end HermiteSVP.Lll.CellLovasz64
