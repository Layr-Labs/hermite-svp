import Submission.CellReductionRow64
import Submission.CellLovasz64
import Submission.CellSwap64

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HermiteSVP.Lll.CellPersistent64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64 CellLovasz64

theorem column_constant (heap : Heap) (n j : Nat) :
    CellReduction64.reducedColumn heap n j constantThree=heap constantThree := by
  unfold CellReduction64.reducedColumn
  split
  · rw [CellReduction64.takenPlan,executeCalls_append,
      CellReduction64.update_frame _ n j constantThree (by simp [constantThree]) (by simp [constantThree]) (by simp [constantThree]),
      CellReduction64.quotient_frame _ j constantThree (by simp [constantThree]) (by simp [constantThree,CellReduction64.quotient])]
    exact CellReduction64.guard_frame heap j constantThree (by simp [constantThree])
  · exact CellReduction64.guard_frame heap j constantThree (by simp [constantThree])

theorem columns_constant (heap : Heap) (n count : Nat) :
    CellReductionRow64.columns heap n count constantThree=heap constantThree := by
  induction count generalizing heap with
  | zero => rfl
  | succ count ih => rw [CellReductionRow64.columns_succ,ih,column_constant]

theorem phase_constant (heap : Heap) (n k : Nat) :
    CellReductionRow64.phase heap n k constantThree=heap constantThree := by
  rw [CellReductionRow64.phase,commit_frame _ k n constantThree
    (by intros;simp [constantThree,basis]) (by intros;simp [constantThree,nu]),columns_constant]
  exact stage_frame heap k n constantThree (by simp [constantThree]) (by simp [constantThree])

theorem lovasz_constant (heap : Heap) (k : Nat) :
    CellLovasz64.state heap k constantThree=heap constantThree :=
  CellLovasz64.frame heap k constantThree (by simp [constantThree])

theorem swap_constant (heap : Heap) (n k : Nat) : CellSwap64.state heap n k constantThree=heap constantThree := by
  rw [CellSwap64.state_parts,executeCall_frame _ _ constantThree (by simp [Call.target,constantThree,CellSwap64.determinant])]
  rw [CellSwap64.tails_frame _ n k constantThree (by simp [constantThree]) (by simp [constantThree])
    (by simp [constantThree,CellSwap64.saved])]
  rw [CellSwap64.coordinates_frame _ .nu k (k-1) constantThree (by simp [constantThree]) (by simp [constantThree]),
    CellSwap64.coordinates_frame _ .basis k n constantThree (by simp [constantThree]) (by simp [constantThree])]
  exact CellSwap64.prepare_frame heap k constantThree (by simp [constantThree]) (by simp [constantThree])

theorem column_fifty (heap : Heap) (n j : Nat) :
    CellReduction64.reducedColumn heap n j constantFifty=heap constantFifty := by
  unfold CellReduction64.reducedColumn
  split
  · rw [CellReduction64.takenPlan,executeCalls_append,
      CellReduction64.update_frame _ n j constantFifty (by simp [constantFifty]) (by simp [constantFifty]) (by simp [constantFifty]),
      CellReduction64.quotient_frame _ j constantFifty (by simp [constantFifty]) (by simp [constantFifty,CellReduction64.quotient])]
    exact CellReduction64.guard_frame heap j constantFifty (by simp [constantFifty])
  · exact CellReduction64.guard_frame heap j constantFifty (by simp [constantFifty])

theorem columns_fifty (heap : Heap) (n count : Nat) :
    CellReductionRow64.columns heap n count constantFifty=heap constantFifty := by
  induction count generalizing heap with
  | zero => rfl
  | succ count ih => rw [CellReductionRow64.columns_succ,ih,column_fifty]

theorem phase_fifty (heap : Heap) (n k : Nat) :
    CellReductionRow64.phase heap n k constantFifty=heap constantFifty := by
  rw [CellReductionRow64.phase,commit_frame _ k n constantFifty
    (by intros;simp [constantFifty,basis]) (by intros;simp [constantFifty,nu]),columns_fifty]
  exact stage_frame heap k n constantFifty (by simp [constantFifty]) (by simp [constantFifty])

theorem lovasz_fifty (heap : Heap) (k : Nat) :
    CellLovasz64.state heap k constantFifty=heap constantFifty :=
  CellLovasz64.frame heap k constantFifty (by simp [constantFifty])

theorem swap_fifty (heap : Heap) (n k : Nat) : CellSwap64.state heap n k constantFifty=heap constantFifty := by
  rw [CellSwap64.state_parts,executeCall_frame _ _ constantFifty (by simp [Call.target,constantFifty,CellSwap64.determinant])]
  rw [CellSwap64.tails_frame _ n k constantFifty (by simp [constantFifty]) (by simp [constantFifty])
    (by simp [constantFifty,CellSwap64.saved])]
  rw [CellSwap64.coordinates_frame _ .nu k (k-1) constantFifty (by simp [constantFifty]) (by simp [constantFifty]),
    CellSwap64.coordinates_frame _ .basis k n constantFifty (by simp [constantFifty]) (by simp [constantFifty])]
  exact CellSwap64.prepare_frame heap k constantFifty (by simp [constantFifty]) (by simp [constantFifty])

theorem phase_constants (heap : Heap) (n k : Nat) (h : Constants heap) : Constants (CellReductionRow64.phase heap n k) :=
  ⟨(phase_constant heap n k).trans h.1, (phase_fifty heap n k).trans h.2⟩

theorem lovasz_constants (heap : Heap) (k : Nat) (h : Constants heap) : Constants (CellLovasz64.state heap k) :=
  ⟨(lovasz_constant heap k).trans h.1, (lovasz_fifty heap k).trans h.2⟩

theorem swap_constants (heap : Heap) (n k : Nat) (h : Constants heap) : Constants (CellSwap64.state heap n k) :=
  ⟨(swap_constant heap n k).trans h.1, (swap_fifty heap n k).trans h.2⟩

end HermiteSVP.Lll.CellPersistent64
