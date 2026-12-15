import Submission.CellProfileCall64
import Submission.CellPhaseSafetyComplete64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellInitializerSafety64

abbrev Annotated := List (Call×Widths)
def calls (annotated : Annotated) : List Call := annotated.map Prod.fst
def Profiles : Annotated → Heap → Prop
  | [],_ => True
  | (call,widths)::rest,values => Profile call values widths ∧ Profiles rest (executeCall values call)
def cost (annotated : Annotated) : Nat := (annotated.map (fun item => budget item.1 item.2)).sum
def coreCost (annotated : Annotated) : Nat := (annotated.map (fun item => core item.1 item.2)).sum
def extraCost (annotated : Annotated) (width : Nat) : Nat := (annotated.map (fun item => extra item.1 width)).sum

theorem calls_append (left right : Annotated) : calls (left++right)=calls left++calls right := by simp [calls]

theorem profiles_append (left right : Annotated) (values : Heap) :
    Profiles (left++right) values ↔ Profiles left values ∧ Profiles right (executeCalls (calls left) values) := by
  induction left generalizing values with
  | nil => simp [Profiles,calls,executeCalls]
  | cons pair left ih =>
    rcases pair with ⟨call,widths⟩
    simp only [List.cons_append,Profiles,ih,calls,List.map_cons,executeCalls,List.foldl_cons,and_assoc]

theorem profiles_prefix (before after : Annotated) (call : Call) (widths : Widths) (values : Heap)
    (profiled : Profiles (before++(call,widths)::after) values) :
    Profile call (executeCalls (calls before) values) widths :=
  ((profiles_append _ _ _).mp profiled).2.1

theorem cost_append (left right : Annotated) : cost (left++right)=cost left+cost right := by simp [cost]
theorem coreCost_append (left right : Annotated) : coreCost (left++right)=coreCost left+coreCost right := by simp [coreCost]

theorem cost_envelope (annotated : Annotated) (width : Nat)
    (bounded : ∀call widths,(call,widths)∈annotated → widths.left≤width ∧ widths.right≤width) :
    cost annotated≤coreCost annotated+extraCost annotated width := by
  induction annotated with
  | nil => simp [cost,coreCost,extraCost]
  | cons pair rest ih =>
    rcases pair with ⟨call,widths⟩
    have head := bounded call widths (by simp)
    have one := budget_envelope call widths width head.1 head.2
    have tail := ih (by intro call widths member;exact bounded call widths (by simp [member]))
    simp only [cost,coreCost,extraCost,List.map_cons,List.sum_cons] at *
    omega

end HermiteSVP.Lll.CellProfileCost64
