import Submission.CellInitWeightedTools64

set_option autoImplicit false
namespace HermiteSVP.Lll.CellInitWeighted64
open CellInitExecution64

def cellAnnotation (i j : Nat) := Initializer64Profiles.lift (Initializer64Profiles.schurCell i j)
def rowAnnotations (i count : Nat) := (List.range count).flatMap (cellAnnotation i)
def rowsAnnotations (count : Nat) := (List.range count).flatMap (fun i => rowAnnotations i (i+1))

theorem cellAnnotation_calls (i j : Nat) : CellProfileCost64.calls (cellAnnotation i j)=
    (Initializer64.schurCell i j).map CellPlan64.liftCall := by
  rw [cellAnnotation,Initializer64Profiles.lift_calls,Initializer64Profiles.schurCell_calls]
theorem rowAnnotations_calls (i count : Nat) : CellProfileCost64.calls (rowAnnotations i count)=schurRowPrefix i count := by
  unfold rowAnnotations
  simp only [CellProfileCost64.calls,List.map_flatMap]
  change (List.range count).flatMap (fun j => CellProfileCost64.calls (cellAnnotation i j))=_
  simp only [cellAnnotation_calls]
  rfl
theorem rowsAnnotations_calls (count : Nat) : CellProfileCost64.calls (rowsAnnotations count)=schurRowsPrefix count := by
  unfold rowsAnnotations
  simp only [CellProfileCost64.calls,List.map_flatMap]
  change (List.range count).flatMap (fun i => CellProfileCost64.calls (rowAnnotations i (i+1)))=_
  simp only [rowAnnotations_calls]
  rfl
theorem rowsAnnotations_source (count : Nat) : rowsAnnotations count=
    Initializer64Profiles.lift ((List.range count).flatMap (fun i =>
      (List.range (i+1)).flatMap (Initializer64Profiles.schurCell i))) := by
  simp [rowsAnnotations,rowAnnotations,cellAnnotation,Initializer64Profiles.lift,List.map_flatMap]
  rfl

end HermiteSVP.Lll.CellInitWeighted64
