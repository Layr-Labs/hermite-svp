import Submission.CellReductionSafety64
import Submission.CellSwap64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellSwapSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellSwap64 CellStaging64
open CellSafety64 (Digits)

theorem saved_placed (i : Nat) (inside : i < 6) : (saved i).placed := inside

theorem coordinate_placed (kind : Kind) (i j : Nat) (kindValid : kind=.basis ∨ kind=.nu)
    (row : i < 256) (column : j < 256) : (coordinate kind i j).placed := by
  rcases kindValid with rfl|rfl <;> change 256*i+j < 65536 <;> omega

theorem coordinateStep_safe (values : Heap) (kind : Kind) (k j : Nat) (positive : 0 < k)
    (kindValid : kind=.basis ∨ kind=.nu) (row : k < 256) (column : j < 256)
    (first : Digits (values (coordinate kind (k-1) j)) (CellSafety64.effCap kind))
    (second : Digits (values (coordinate kind k j)) (CellSafety64.effCap kind)) :
    AllSafeEff (coordinateStep kind k j) values := by
  have kindWide : kind≠.wide := by rcases kindValid with rfl|rfl <;> decide
  have wideFit : CellSafety64.effCap kind≤174 := by rcases kindValid with rfl|rfl <;> decide
  have p := coordinate_placed kind (k-1) j kindValid (by omega) column
  have q := coordinate_placed kind k j kindValid row column
  have w : (wide 0).placed := by change 0 < 4;decide
  have p0 : coordinate kind (k-1) j≠wide 0 := coordinate_wide_apart kind (k-1) j kindWide
  have q0 : coordinate kind k j≠wide 0 := coordinate_wide_apart kind k j kindWide
  have apart := coordinate_rows_apart kind k j positive
  simp only [coordinateStep,AllSafeEff]
  refine ⟨⟨w,p,first.mono (by change CellSafety64.effCap kind ≤ min (CellSafety64.effCap kind) 174;omega)⟩,⟨p,q,?_⟩,⟨q,w,?_⟩,True.intro⟩
  · change Digits (executeCall values (.copy (wide 0) (coordinate kind (k-1) j)) (coordinate kind k j))
      (min (CellSafety64.effCap kind) (CellSafety64.effCap kind))
    rw [executeCall_frame _ _ _ q0,Nat.min_self];exact second
  · have first' := executeCall_target values (.copy (wide 0) (coordinate kind (k-1) j))
    change executeCall values (.copy (wide 0) (coordinate kind (k-1) j)) (wide 0)=values (coordinate kind (k-1) j) at first'
    change Digits (executeCall _ (.copy (coordinate kind (k-1) j) (coordinate kind k j)) (wide 0))
      (min 174 (CellSafety64.effCap kind))
    rw [executeCall_frame _ (.copy (coordinate kind (k-1) j) (coordinate kind k j)) (wide 0) (Ne.symm p0),first']
    exact first.mono (by omega)

theorem coordinates_safe (values : Heap) (kind : Kind) (k count : Nat) (positive : 0 < k)
    (kindValid : kind=.basis ∨ kind=.nu) (row : k < 256) (small : count ≤ 256)
    (first : ∀l,l < count → Digits (values (coordinate kind (k-1) l)) (CellSafety64.effCap kind))
    (second : ∀l,l < count → Digits (values (coordinate kind k l)) (CellSafety64.effCap kind)) :
    AllSafeEff (coordinateCalls kind k count) values := by
  have kindWide : kind≠.wide := by rcases kindValid with rfl|rfl <;> decide
  induction count with
  | zero => trivial
  | succ count ih =>
    have initial := ih (by omega) (by intro l hl;exact first l (by omega)) (by intro l hl;exact second l (by omega))
    have old (i : Nat) : coordinates values kind k count (coordinate kind i count)=values (coordinate kind i count) := by
      rw [coordinates_value values kind k count i count positive kindWide (by omega) (by omega)]
      simp only [Nat.lt_irrefl,false_and,ite_false]
    have one := coordinateStep_safe (coordinates values kind k count) kind k count positive kindValid row (by omega)
      (by rw [old];exact first count (by omega)) (by rw [old];exact second count (by omega))
    rw [coordinateCalls,List.range_succ,List.flatMap_append,List.flatMap_singleton,allSafeEff_append]
    exact ⟨initial,one⟩

end HermiteSVP.Lll.CellSwapSafety64
