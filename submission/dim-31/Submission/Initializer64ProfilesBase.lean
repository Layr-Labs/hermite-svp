import Submission.CellProfiles64
import Submission.Initializer64SafetyPrefix

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.Initializer64Profiles
open Initializer64
open CellProfileCost64 (Widths)
open CellSafety64 (Digits)

abbrev Annotated := List (Call×Widths)
def calls (items : Annotated) : List Call := items.map Prod.fst
def lift (items : Annotated) : CellProfileCost64.Annotated :=
  items.map (fun item => (CellPlan64.liftCall item.1,item.2))
def Profile (call : Call) (heap : Heap) (widths : Widths) : Prop := match call with
  | .zero _ | .one _ => True
  | .copy _ source => Digits (heap source) widths.left
  | .mul _ left right | .add _ left right | .sub _ left right =>
      Digits (heap left) widths.left ∧ Digits (heap right) widths.right
  | .floor _ left right => Digits (heap left) widths.left ∧ Digits (heap right) widths.right ∧
      Digits ((heap left).fdiv (heap right)) widths.quotient
def Profiles : Annotated → Heap → Prop
  | [],_ => True
  | (call,widths)::rest,heap => Profile call heap widths ∧ Profiles rest (executeCall heap call)

theorem calls_append (left right : Annotated) : calls (left++right)=calls left++calls right := by simp [calls]
theorem lift_calls (items : Annotated) : CellProfileCost64.calls (lift items)=(calls items).map CellPlan64.liftCall := by
  simp [CellProfileCost64.calls,lift,calls,List.map_map,Function.comp_def]
theorem profiles_append (left right : Annotated) (heap : Heap) :
    Profiles (left++right) heap ↔ Profiles left heap ∧ Profiles right (executeCalls (calls left) heap) := by
  induction left generalizing heap with
  | nil => simp [Profiles,calls,executeCalls]
  | cons pair left ih =>
    rcases pair with ⟨call,widths⟩
    simp only [List.cons_append,Profiles,ih,calls,List.map_cons,executeCalls,List.foldl_cons,and_assoc]

theorem profiles_flatMap {α : Type} (items : List α) (body : α → Annotated) (Invariant : Heap → Prop)
    (step : ∀item∈items,∀heap,Invariant heap →
      Profiles (body item) heap ∧ Invariant (executeCalls (calls (body item)) heap))
    (heap : Heap) (invariant : Invariant heap) :
    Profiles (items.flatMap body) heap ∧ Invariant (executeCalls (calls (items.flatMap body)) heap) := by
  induction items generalizing heap with
  | nil => exact ⟨True.intro,invariant⟩
  | cons item items ih =>
    have first := step item (by simp) heap invariant
    have rest := ih (by intro item member;exact step item (by simp [member])) _ first.2
    rw [List.flatMap_cons,profiles_append,calls_append,executeCalls_append]
    exact ⟨⟨first.1,rest.1⟩,rest.2⟩

theorem profile_lift (call : Call) (semantic : Heap) (physical : CellHeap64.Heap)
    (view : CellPlan64.Project physical semantic) (allocated : call.allocated) (widths : Widths)
    (profile : Profile call semantic widths) :
    CellProfileCost64.Profile (CellPlan64.liftCall call) physical widths := by
  have source (cell : Cell) (member : cell∈call.sources) : physical cell.toLayout=semantic cell :=
    view cell (allocated.2 cell member)
  cases call with
  | zero target | one target => trivial
  | copy target src =>
    simpa only [Profile,CellProfileCost64.Profile,CellPlan64.liftCall,source src (by simp [Call.sources])]
      using profile
  | mul target left right | add target left right | sub target left right | floor target left right =>
    simpa only [Profile,CellProfileCost64.Profile,CellPlan64.liftCall,
      source left (by simp [Call.sources]),source right (by simp [Call.sources])] using profile

theorem profiles_lift (items : Annotated) (semantic : Heap) (physical : CellHeap64.Heap)
    (view : CellPlan64.Project physical semantic) (profile : Profiles items semantic)
    (allocated : ∀call∈calls items,call.allocated) : CellProfileCost64.Profiles (lift items) physical := by
  induction items generalizing semantic physical with
  | nil => trivial
  | cons item items ih =>
    rcases item with ⟨call,widths⟩
    have headAllocated := allocated call (by simp [calls])
    refine ⟨profile_lift call semantic physical view headAllocated widths profile.1,?_⟩
    exact ih _ _ (CellPlan64.lift_execute physical semantic view call headAllocated) profile.2
      (by intro call member;exact allocated call (by simp [calls] at member ⊢;exact Or.inr member))

theorem power_digits (value : Int) (exponent : Nat) (bound : |value|≤TargetBounds.A^exponent) :
    Digits value (TargetBudget.determinantDigits exponent) := by
  have strict : |value| < (2:Int)^(70*exponent+1) := by
    apply bound.trans_lt
    rw [TargetBounds.A,← pow_mul]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  refine ⟨by unfold TargetBudget.determinantDigits TargetBudget.digits;omega,?_⟩
  exact (show TargetOperandBounds.Fits value (32*TargetBudget.determinantDigits exponent)
    from by unfold TargetOperandBounds.Fits;exact TargetBudget.fits_digits strict)

theorem sigma_digits (p : Nat) (value : Int) (bound : |value|≤TargetSchurBounds.sigmaCap p) :
    Digits value (TargetBudget.sigmaDigits p) := by
  have strict : |value| < (2:Int)^(70*TargetSchurBounds.sigmaExponent p+p+1) := by
    apply bound.trans_lt
    rw [TargetSchurBounds.sigmaCap,TargetBounds.A,← pow_mul,← pow_add]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  refine ⟨by unfold TargetBudget.sigmaDigits TargetBudget.digits;omega,?_⟩
  unfold TargetOperandBounds.Fits
  exact TargetBudget.fits_digits strict

end HermiteSVP.Lll.Initializer64Profiles
