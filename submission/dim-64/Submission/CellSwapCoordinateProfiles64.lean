import Submission.CellSwapBlockProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellSwap64
open CellSafety64 (Digits)

def coordinateStepAnnotations (kind : Kind) (k l width : Nat) : Annotated :=
  [(.copy (wide 0) (coordinate kind (k-1) l),⟨width,0,0⟩),
   (.copy (coordinate kind (k-1) l) (coordinate kind k l),⟨width,0,0⟩),
   (.copy (coordinate kind k l) (wide 0),⟨width,0,0⟩)]
def coordinateAnnotations (kind : Kind) (k count : Nat) (width : Nat → Nat) : Annotated :=
  (List.range count).flatMap (fun l => coordinateStepAnnotations kind k l (width l))

theorem coordinateStepAnnotations_calls (kind : Kind) (k l width : Nat) :
    calls (coordinateStepAnnotations kind k l width)=coordinateStep kind k l := rfl

theorem coordinateAnnotations_calls (kind : Kind) (k count : Nat) (width : Nat → Nat) :
    calls (coordinateAnnotations kind k count width)=coordinateCalls kind k count := by
  simp only [coordinateAnnotations,calls,List.map_flatMap];rfl

theorem coordinateStep_profiles (values : Heap) (kind : Kind) (k l width : Nat) (notWide : kind≠.wide)
    (previous : Digits (values (coordinate kind (k-1) l)) width)
    (current : Digits (values (coordinate kind k l)) width) :
    Profiles (coordinateStepAnnotations kind k l width) values := by
  have p0 := coordinate_wide_apart kind (k-1) l notWide
  have q0 := coordinate_wide_apart kind k l notWide
  simp only [coordinateStepAnnotations,Profiles,Profile]
  refine ⟨previous,?_,?_,True.intro⟩
  · rw [executeCall_frame _ (.copy (wide 0) (coordinate kind (k-1) l)) (coordinate kind k l) q0]
    exact current
  · rw [executeCall_frame _ (.copy (coordinate kind (k-1) l) (coordinate kind k l)) (wide 0) (Ne.symm p0)]
    simpa [executeCall,Call.target,Call.result,CellHeap64.assign] using previous

theorem coordinate_profiles (values : Heap) (kind : Kind) (k count : Nat) (width : Nat → Nat)
    (positive : 0 < k) (notWide : kind≠.wide) (small : count ≤ 64)
    (first : ∀l,l < count → Digits (values (coordinate kind (k-1) l)) (width l))
    (second : ∀l,l < count → Digits (values (coordinate kind k l)) (width l)) :
    Profiles (coordinateAnnotations kind k count width) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have initial := ih (by omega) (by intro l hl;exact first l (by omega)) (by intro l hl;exact second l (by omega))
    have old (i : Nat) : coordinates values kind k count (coordinate kind i count)=values (coordinate kind i count) := by
      rw [coordinates_value values kind k count i count positive notWide (by omega) (by omega)]
      simp only [Nat.lt_irrefl,false_and,ite_false]
    have one := coordinateStep_profiles (coordinates values kind k count) kind k count (width count) notWide
      (by rw [old];exact first count (by omega)) (by rw [old];exact second count (by omega))
    rw [coordinateAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,profiles_append]
    change Profiles (coordinateAnnotations kind k count width) values ∧ Profiles _ (executeCalls (calls (coordinateAnnotations kind k count width)) values)
    rw [coordinateAnnotations_calls];exact ⟨initial,one⟩

theorem coordinate_core (kind : Kind) (k count : Nat) (width : Nat → Nat) :
    coreCost (coordinateAnnotations kind k count width)=0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [coordinateAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,coreCost_append]
    change coreCost (coordinateAnnotations kind k count width)+0=0
    omega

theorem coordinate_widths (kind : Kind) (k count : Nat) (width : Nat → Nat)
    (small : ∀l,l < count → width l≤300) : WidthBound (coordinateAnnotations kind k count width) 300 := by
  intro call widths member
  obtain ⟨l,hl,member⟩ := List.mem_flatMap.mp member
  have bounded := small l (List.mem_range.mp hl)
  simp only [coordinateStepAnnotations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with equal|equal|equal
  all_goals cases equal
  all_goals try dsimp only
  all_goals omega

end HermiteSVP.Lll.CellProfileCost64
