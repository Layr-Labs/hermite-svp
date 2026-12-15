import Submission.CellPhaseProfiles64
import Submission.CellLovaszProfiles64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64

theorem stage_widths (k count : Nat) : WidthBound (stageAnnotations k count) 300 := by
  intro call widths member
  obtain ⟨l,hl,member⟩ := List.mem_flatMap.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with equal|equal
  all_goals cases equal
  all_goals decide

theorem commit_widths (k count : Nat) : WidthBound (commitAnnotations k count) 300 := by
  intro call widths member
  obtain ⟨l,hl,member⟩ := List.mem_flatMap.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with equal|equal
  all_goals cases equal
  all_goals decide

theorem phase_widths (values : Heap) (n k : Nat) (small : k ≤ 64) : WidthBound (phaseAnnotations values n k) 300 :=
  widthBound_append _ _ _ (widthBound_append _ _ _ (stage_widths k n) (columns_widths _ n k small)) (commit_widths k n)

theorem phase_lovasz_core_bound (values : Heap) (n k : Nat) (small : n ≤ 64) (inside : k ≤ 63) :
    coreCost (phaseAnnotations values n k)+coreCost (lovaszAnnotations k)≤14*(7708832+282)+10330668 := by
  have phase := phase_core_bound values n k small
  have pairs := TargetBudget.phase_pairs_bound k inside
  have division := TargetBudget.phase_division_bound k inside
  have digits : TargetBudget.determinantDigits k ≤ 141 := by
    unfold TargetBudget.determinantDigits TargetBudget.digits;omega
  rw [lovasz_core]
  omega

end HermiteSVP.Lll.CellProfileCost64
