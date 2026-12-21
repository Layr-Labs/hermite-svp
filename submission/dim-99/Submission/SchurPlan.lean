import Submission.InitializerPlan
import Submission.Vendor.HexGramSchmidt.Int.Core

namespace HermiteSVP.Lll.InitializerPlan
open Hex.GramSchmidt.Int

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Read an active grid of the concrete cell bank as the pinned native array format. -/
def grid (cell : Nat → Nat → Cell) (n : Nat) (heap : Heap) : Array (Array Int) :=
  Array.ofFn (fun i : Fin n => Array.ofFn (fun j : Fin n => heap (cell i.val j.val)))

theorem grid_entry (cell : Nat → Nat → Cell) (n i j : Nat) (heap : Heap)
    (hi : i < n) (hj : j < n) : getArrayEntry (grid cell n heap) i j=heap (cell i j) := by
  simp [grid,getArrayEntry,hi,hj]

/-- The straight-line cell schedule is exactly the pinned fraction-free Schur entry operation. -/
theorem schurCell_value (n i j : Nat) (small : n ≤ 4) (hi : i < n) (hj : j ≤ i) (heap : Heap) :
    executeCalls (schurCell i j) heap (.nu i j)=
      schurScaledCoeffEntry (grid Cell.nu n heap) (grid Cell.gram n heap) i j := by
  interval_cases n <;> interval_cases i <;> interval_cases j <;>
    simp [schurCell,sigmaStep,executeCalls,executeCall,Call.target,Call.result,
      schurScaledCoeffEntry,schurSigma,Hex.Matrix.exactDiv,HexArith.Int.exactDiv,
      List.range'_succ,grid,getArrayEntry]

theorem schurCell_frame (i j : Nat) (heap : Heap) (cell : Cell)
    (kind : cell ≠ .nu i j ∧ cell ≠ .wide 0 ∧ cell ≠ .wide 1 ∧ cell ≠ .wide 2 ∧ cell ≠ .small 0) :
    executeCalls (schurCell i j) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  by_cases first : j=0
  · subst j
    simp only [schurCell,ite_true,List.mem_singleton] at member
    subst call
    exact kind.1
  · simp only [schurCell,first,ite_false,List.mem_append,List.mem_cons,List.mem_singleton,
      List.mem_flatMap] at member
    aesop (add simp [Call.target,sigmaStep])

end HermiteSVP.Lll.InitializerPlan
