import Submission.CellColumnProfileCost64
import Submission.CellStageProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellReduction64 CellReductionRow64 LLLBounds
open CellSafety64 (Digits)

def columnsAnnotations (values : Heap) (n : Nat) : Nat → Annotated
  | 0 => []
  | count+1 => columnAnnotations values n count++columnsAnnotations (reducedColumn values n count) n count

theorem columnsAnnotations_calls (values : Heap) (n count : Nat) :
    calls (columnsAnnotations values n count)=CellPhaseSafety64.columnsCalls values n count := by
  induction count generalizing values with
  | zero => rfl
  | succ count ih => rw [columnsAnnotations,calls_append,columnAnnotations_calls,ih,CellPhaseSafety64.columnsCalls]

theorem columnAnnotations_state (values : Heap) (n j : Nat) :
    executeCalls (calls (columnAnnotations values n j)) values=reducedColumn values n j := by
  rw [columnAnnotations_calls,CellReductionSafety64.selectedCalls_state]

theorem columnsAnnotations_state (values : Heap) (n count : Nat) :
    executeCalls (calls (columnsAnnotations values n count)) values=columns values n count := by
  rw [columnsAnnotations_calls,CellPhaseSafety64.columnsCalls_state]

theorem native_columns_profiles {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n)
    (count steps : Nat) (small : n ≤ 64) (inside : count ≤ k.val) (budget : steps+count ≤ 63)
    (view : Controller64.NativeView (activeProject values k.val) nativeState)
    (phase : TargetBounds.SizeBounds k (TargetBounds.stageLimit steps) nativeState)
    (gram : TargetBounds.GramGrowth n (dAt nativeState)) : Profiles (columnsAnnotations values n count) values := by
  induction count generalizing values nativeState steps with
  | zero => trivial
  | succ count ih =>
    let j : Fin n := ⟨count,by omega⟩
    have before : j.val < k.val := by change count < k.val;omega
    rw [columnsAnnotations,profiles_append,columnAnnotations_state]
    refine ⟨native_column_profiles values nativeState k j small (by omega) before view phase gram,?_⟩
    exact ih _ _ (steps+1) (by omega) (by omega)
      (reducedColumn_native values nativeState j k view before)
      (CellPhaseSafety64.column_phase nativeState j k before phase)
      (CellPhaseSafety64.column_gram nativeState j k before gram)

theorem columns_core_bound (values : Heap) (n count : Nat) (small : n ≤ 64) :
    coreCost (columnsAnnotations values n count)≤14*TargetBudget.phasePairs count+TargetBudget.phaseDivision count := by
  induction count generalizing values with
  | zero => simp [columnsAnnotations,coreCost,TargetBudget.phasePairs,TargetBudget.phaseDivision]
  | succ count ih =>
    have head := column_core_bound values n count small
    have rest := ih (reducedColumn values n count)
    rw [columnsAnnotations,coreCost_append]
    have split : 14*TargetBudget.phasePairs (count+1)+TargetBudget.phaseDivision (count+1)=
        14*TargetBudget.phasePairs count+TargetBudget.phaseDivision count+
        (14*(TargetBudget.quotientDigits*(128+(∑l∈Finset.range count,TargetBudget.coefficientDigits l)+TargetBudget.determinantDigits (count+1)))+
          TargetBudget.divisionCore (TargetBudget.quotientDigits+1) (doubleDigits count)) := by
      simp only [TargetBudget.phasePairs,TargetBudget.phaseDivision,Finset.sum_range_succ,doubleDigits]
      ring
    rw [split];omega

theorem columns_widths (values : Heap) (n count : Nat) (small : count ≤ 64) :
    WidthBound (columnsAnnotations values n count) 300 := by
  induction count generalizing values with
  | zero => intro call widths member;contradiction
  | succ count ih => exact widthBound_append _ _ _ (column_widths values n count (by omega)) (ih _ (by omega))

def phaseAnnotations (values : Heap) (n k : Nat) : Annotated :=
  stageAnnotations k n++columnsAnnotations (stage values k n) n k++commitAnnotations k n

theorem phaseAnnotations_calls (values : Heap) (n k : Nat) :
    calls (phaseAnnotations values n k)=CellPhaseSafety64.phaseCalls values n k := by
  simp only [phaseAnnotations,calls_append,stageAnnotations_calls,columnsAnnotations_calls,commitAnnotations_calls,
    CellPhaseSafety64.phaseCalls]

theorem native_phase_profiles {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n) (small : n ≤ 64)
    (view : Controller64.NativeView (project values) nativeState) (boundary : TargetBounds.Boundary nativeState)
    (reduced : Hex.prefixLLLReduced nativeState.b k.val (3/4))
    (storedNu : ∀l,l < n → Digits (values (nu k.val l)) 141) : Profiles (phaseAnnotations values n k.val) values := by
  have basisDigits (l : Nat) (hl : l < n) : Digits (values (basis k.val l)) 2 := by
    have eq := view.basis k ⟨l,hl⟩
    change values (basis k.val l)=B nativeState k ⟨l,hl⟩ at eq
    rw [eq];exact CellProfileNativeBounds64.coordinate boundary k ⟨l,hl⟩
  have stagedView := stage_native values k.val nativeState view
  have phaseStart : TargetBounds.SizeBounds k (TargetBounds.stageLimit 0) nativeState := by
    simpa only [TargetBounds.stageLimit,pow_zero,one_mul] using boundary.phase_start small k (3/4) reduced
  have stagedProfiles := stage_profiles values k.val n basisDigits storedNu
  have columnsProfiles := native_columns_profiles (stage values k.val n) nativeState k k.val 0 small (Nat.le_refl _) (by have := k.isLt;omega)
    stagedView phaseStart boundary.gram
  let result := columns (stage values k.val n) n k.val
  have outputView : Controller64.NativeView (activeProject result k.val) (nativeState.sizeReduce k.val) := by
    have out := columns_native (stage values k.val n) nativeState k k.val stagedView (Nat.le_refl _)
    simpa only [Hex.Internal.LLLState.sizeReduce,dite_eq_left k.isLt] using out
  have after := boundary.phase small k
  have commitBasis (l : Nat) (hl : l < n) : Digits (result (activeBasis l)) 2 := by
    rw [CellReductionSafetyNative64.active_basis_eq outputView ⟨l,hl⟩]
    exact CellProfileNativeBounds64.coordinate after k ⟨l,hl⟩
  have commitNu (l : Nat) (hl : l < n) : Digits (result (activeNu l)) 141 := by
    by_cases below : l < k.val
    · rw [CellReductionSafetyNative64.active_nu_eq outputView ⟨l,hl⟩ below]
      exact ⟨by decide,(TargetOperandBounds.permanent_coefficient after small k ⟨l,hl⟩ below).mono (by decide)⟩
    · change Digits (columns (stage values k.val n) n k.val (activeNu l)) 141
      rw [CellPhaseSafety64.columns_upper _ n k.val l (by omega),stage_nu values k.val n l hl]
      exact storedNu l hl
  have commitProfiles := commit_profiles result k.val n commitBasis commitNu
  rw [phaseAnnotations,profiles_append,profiles_append,calls_append,executeCalls_append,stageAnnotations_calls]
  change (Profiles (stageAnnotations k.val n) values ∧ Profiles (columnsAnnotations (stage values k.val n) n k.val) (stage values k.val n)) ∧
    Profiles (commitAnnotations k.val n) (executeCalls (calls (columnsAnnotations (stage values k.val n) n k.val)) (stage values k.val n))
  rw [columnsAnnotations_state]
  exact ⟨⟨stagedProfiles,columnsProfiles⟩,commitProfiles⟩

theorem phase_core_bound (values : Heap) (n k : Nat) (small : n ≤ 64) :
    coreCost (phaseAnnotations values n k)≤14*TargetBudget.phasePairs k+TargetBudget.phaseDivision k := by
  rw [phaseAnnotations,coreCost_append,coreCost_append,stage_core,commit_core,Nat.zero_add,Nat.add_zero]
  exact columns_core_bound (stage values k n) n k small

end HermiteSVP.Lll.CellProfileCost64
