import Submission.CellColumnProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellReduction64

theorem basis_core (n j : Nat) : coreCost (basisAnnotations n j)=14*73*(2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [basisAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,coreCost_append,update_core]
    change coreCost (basisAnnotations n j)+14*(73*2)=_
    rw [ih];ring

theorem nu_core (count j : Nat) :
    coreCost (nuAnnotations count j)=14*73*(∑l∈Finset.range count,TargetBudget.coefficientDigits l) := by
  induction count with
  | zero => simp [nuAnnotations,coreCost]
  | succ count ih =>
    rw [nuAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,coreCost_append,update_core]
    change coreCost (nuAnnotations count j)+14*(73*TargetBudget.coefficientDigits count)=_
    rw [ih,Finset.sum_range_succ];ring

theorem updateAll_core (n j : Nat) : coreCost (updateAllAnnotations n j)=
    14*(73*(2*n+(∑l∈Finset.range j,TargetBudget.coefficientDigits l)+TargetBudget.determinantDigits (j+1))) := by
  rw [updateAllAnnotations,coreCost_append,coreCost_append,basis_core,nu_core]
  change _+coreCost (updateAnnotations _ _ _ _)=_
  rw [update_core];ring

theorem column_core_bound (values : Heap) (n j : Nat) (small : n ≤ 64) : coreCost (columnAnnotations values n j) ≤
    14*(TargetBudget.quotientDigits*(128+(∑l∈Finset.range j,TargetBudget.coefficientDigits l)+TargetBudget.determinantDigits (j+1)))+
      TargetBudget.divisionCore (TargetBudget.quotientDigits+1) (doubleDigits j) := by
  rw [columnAnnotations,coreCost_append,guard_core,Nat.zero_add]
  split_ifs
  · rw [coreCost_append,quotient_core,updateAll_core]
    have inside : 2*n+(∑l∈Finset.range j,TargetBudget.coefficientDigits l)+TargetBudget.determinantDigits (j+1)≤
        128+(∑l∈Finset.range j,TargetBudget.coefficientDigits l)+TargetBudget.determinantDigits (j+1) := by omega
    have product := Nat.mul_le_mul_left (14*73) inside
    change TargetBudget.divisionCore 74 (doubleDigits j)+14*(73*_)≤14*(73*_)+TargetBudget.divisionCore 74 (doubleDigits j)
    omega
  · exact Nat.zero_le _

def WidthBound (annotated : Annotated) (width : Nat) : Prop :=
  ∀call widths,(call,widths)∈annotated → widths.left≤width ∧ widths.right≤width

theorem widthBound_append (left right : Annotated) (width : Nat)
    (hl : WidthBound left width) (hr : WidthBound right width) : WidthBound (left++right) width := by
  intro call widths member
  rcases List.mem_append.mp member with member|member
  · exact hl call widths member
  · exact hr call widths member

theorem guard_widths (j : Nat) : WidthBound (guardAnnotations j) 300 := by
  intro call widths member
  simp only [guardAnnotations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with equal|equal|equal|equal
  all_goals cases equal
  all_goals decide

theorem quotient_widths (j d double : Nat) (dSmall : d ≤ 141) (doubleSmall : double ≤ 141) :
    WidthBound (quotientAnnotations j d double) 300 := by
  intro call widths member
  simp only [quotientAnnotations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with equal|equal|equal|equal
  all_goals cases equal
  all_goals try dsimp only
  all_goals omega

theorem updateAll_widths (n j : Nat) (small : j < 64) : WidthBound (updateAllAnnotations n j) 300 := by
  apply widthBound_append
  · apply widthBound_append
    · intro call widths member
      obtain ⟨l,hl,member⟩ := List.mem_flatMap.mp member
      exact update_widths _ _ 2 74 (by decide) (by decide) call widths member
    · intro call widths member
      obtain ⟨l,hl,member⟩ := List.mem_flatMap.mp member
      have before := List.mem_range.mp hl
      have bound : TargetBudget.coefficientDigits l ≤ 141 := by
        unfold TargetBudget.coefficientDigits TargetBudget.digits;omega
      exact update_widths _ _ _ 213 bound (by decide) call widths member
  · intro call widths member
    have bound : TargetBudget.determinantDigits (j+1) ≤ 141 := by
      unfold TargetBudget.determinantDigits TargetBudget.digits;omega
    exact update_widths _ _ _ 213 bound (by decide) call widths member

theorem column_widths (values : Heap) (n j : Nat) (small : j < 64) :
    WidthBound (columnAnnotations values n j) 300 := by
  unfold columnAnnotations
  apply widthBound_append _ _ _ (guard_widths j)
  split_ifs
  · exact widthBound_append _ _ _ (quotient_widths j _ _
      (by unfold TargetBudget.determinantDigits TargetBudget.digits;omega)
      (by unfold doubleDigits TargetBudget.digits;omega)) (updateAll_widths n j small)
  · intro call widths member;contradiction

end HermiteSVP.Lll.CellProfileCost64
