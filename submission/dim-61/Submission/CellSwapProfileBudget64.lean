import Submission.CellSwapProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellSwap64

def tailPairs (k : Nat) : Nat :=
  TargetBudget.determinantDigits (k-1)*TargetBudget.coefficientDigits k+TargetBudget.coefficientDigits (k-1)^2+
    TargetBudget.determinantDigits (k+1)*TargetBudget.coefficientDigits (k-1)+TargetBudget.coefficientDigits (k-1)*TargetBudget.coefficientDigits k

def tailDivision (k : Nat) : Nat :=
  TargetBudget.divisionCore (TargetBudget.coefficientDigits (k-1)+1) (TargetBudget.determinantDigits k)+
    TargetBudget.divisionCore (TargetBudget.coefficientDigits k+1) (TargetBudget.determinantDigits k)

theorem tailStep_core (k i : Nat) : coreCost (tailStepAnnotations k i)=14*tailPairs k+tailDivision k := by
  rw [tailStepAnnotations,coreCost_append,coreCost_append,previousAnnotations,currentAnnotations,
    quotientBlock_core,quotientBlock_core]
  simp only [coreCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,core,tailPairs,tailDivision]
  ring

theorem tail_core (k count : Nat) : coreCost (tailAnnotations k count)=count*(14*tailPairs k+tailDivision k) := by
  induction count with
  | zero => simp [tailAnnotations,coreCost]
  | succ count ih =>
    rw [tailAnnotations,List.range'_concat,Nat.one_mul,List.flatMap_append,List.flatMap_singleton,coreCost_append,tailStep_core]
    change coreCost (tailAnnotations k count)+(14*tailPairs k+tailDivision k)=_
    rw [ih];ring

theorem swap_core (n k : Nat) : coreCost (swapAnnotations n k)=
    14*(TargetBudget.determinantDigits (k-1)*TargetBudget.determinantDigits (k+1)+TargetBudget.coefficientDigits (k-1)^2+
      (n-(k+1))*tailPairs k)+
    TargetBudget.divisionCore (TargetBudget.determinantDigits k+1) (TargetBudget.determinantDigits k)+
      (n-(k+1))*tailDivision k := by
  rw [swapAnnotations,coreCost_append,coreCost_append,coreCost_append,coreCost_append,
    prepare_core,coordinate_core,coordinate_core,tail_core]
  simp only [coreCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,core]
  ring

theorem swap_core_bound (n k : Nat) (small : n ≤ 64) (positive : 1 ≤ k) (inside : k < n) :
    coreCost (swapAnnotations n k)≤14*745529+11729856 := by
  have count : n-(k+1) ≤ 63-k := by omega
  have pairs := Nat.mul_le_mul_right (tailPairs k) count
  have division := Nat.mul_le_mul_right (tailDivision k) count
  have pairBound := TargetBudget.swap_pairs_bound k positive (by omega)
  have divBound := TargetBudget.swap_division_bound k positive (by omega)
  change TargetBudget.determinantDigits (k-1)*TargetBudget.determinantDigits (k+1)+TargetBudget.coefficientDigits (k-1)^2+
    (63-k)*tailPairs k≤745529 at pairBound
  change TargetBudget.divisionCore (TargetBudget.determinantDigits k+1) (TargetBudget.determinantDigits k)+
    (63-k)*tailDivision k≤11729856 at divBound
  rw [swap_core];omega

theorem saved_widths (k : Nat) (small : k < 64) : WidthBound (savedAnnotations k) 300 := by
  have dp : TargetBudget.determinantDigits (k-1)≤141 := by unfold TargetBudget.determinantDigits TargetBudget.digits;omega
  have dk : TargetBudget.determinantDigits k≤141 := by unfold TargetBudget.determinantDigits TargetBudget.digits;omega
  have dn : TargetBudget.determinantDigits (k+1)≤141 := by unfold TargetBudget.determinantDigits TargetBudget.digits;omega
  have pv : TargetBudget.coefficientDigits (k-1)≤141 := by unfold TargetBudget.coefficientDigits TargetBudget.digits;omega
  intro call widths member
  simp only [savedAnnotations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with equal|equal|equal|equal
  all_goals cases equal
  all_goals try dsimp only
  all_goals omega

theorem prepare_widths (k : Nat) (small : k < 64) : WidthBound (prepareAnnotations k) 300 := by
  apply widthBound_append _ _ _ (saved_widths k small)
  apply quotientBlock_widths
  all_goals simp only [TargetBudget.determinantDigits,TargetBudget.coefficientDigits,TargetBudget.digits]
  all_goals omega

theorem tailStep_widths (k i : Nat) (small : k < 64) : WidthBound (tailStepAnnotations k i) 300 := by
  apply widthBound_append
  · apply widthBound_append
    · apply quotientBlock_widths
      all_goals simp only [TargetBudget.determinantDigits,TargetBudget.coefficientDigits,TargetBudget.digits]
      all_goals omega
    · apply quotientBlock_widths
      all_goals simp only [TargetBudget.determinantDigits,TargetBudget.coefficientDigits,TargetBudget.digits]
      all_goals omega
  · intro call widths member
    simp only [List.mem_singleton] at member
    cases member
    have bound : TargetBudget.coefficientDigits (k-1)≤141 := by unfold TargetBudget.coefficientDigits TargetBudget.digits;omega
    constructor
    · exact bound.trans (by decide)
    · change 0 ≤ 300;decide

theorem tail_widths (k count : Nat) (small : k < 64) : WidthBound (tailAnnotations k count) 300 := by
  intro call widths member
  obtain ⟨i,hi,member⟩ := List.mem_flatMap.mp member
  exact tailStep_widths k i small call widths member

theorem swap_widths (n k : Nat) (small : n ≤ 64) (inside : k < n) : WidthBound (swapAnnotations n k) 300 := by
  have ks : k < 64 := by omega
  apply widthBound_append
  · apply widthBound_append
    · apply widthBound_append
      · exact widthBound_append _ _ _ (prepare_widths k ks)
          (coordinate_widths .basis k n (fun _ => 2) (by intros;decide))
      · exact coordinate_widths .nu k (k-1) TargetBudget.coefficientDigits (by
          intro l hl
          unfold TargetBudget.coefficientDigits TargetBudget.digits
          omega)
    · exact tail_widths k (n-(k+1)) ks
  · intro call widths member
    simp only [List.mem_singleton] at member
    cases member
    have bound : TargetBudget.determinantDigits k≤141 := by unfold TargetBudget.determinantDigits TargetBudget.digits;omega
    exact ⟨bound.trans (by decide),by change 0 ≤ 300;decide⟩

end HermiteSVP.Lll.CellProfileCost64
