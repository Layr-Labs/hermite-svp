import Submission.CellSwapTailProfiles64
import Submission.CellSwapCoordinateProfiles64
import Submission.CellSwapSafetyNative64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellSwap64 LLLBounds
open CellSafety64 (Digits)

structure SwapProfileBounds (values : Heap) (n k : Nat) : Prop where
  determinant : ∀i,i ≤ n → Digits (values (CellSwap64.determinant i)) (TargetBudget.determinantDigits i)
  positive : 0 < values (CellSwap64.determinant k)
  basis : ∀i,i < n → ∀l,l < n → Digits (values (CellStaging64.basis i l)) 2
  nu : ∀i,i < n → ∀l,l < i → Digits (values (CellStaging64.nu i l)) (TargetBudget.coefficientDigits l)
  newDeterminant : Digits (CellSwap64.newDeterminant values k) (TargetBudget.determinantDigits k)
  previous : ∀i,k < i → i < n → Digits (previousResult (beforeTails values n k) k i) (TargetBudget.coefficientDigits (k-1))
  current : ∀i,k < i → i < n → Digits (currentResult (beforeTails values n k) k i) (TargetBudget.coefficientDigits k)

def swapAnnotations (n k : Nat) : Annotated :=
  prepareAnnotations k++coordinateAnnotations .basis k n (fun _ => 2)++
    coordinateAnnotations .nu k (k-1) TargetBudget.coefficientDigits++tailAnnotations k (n-(k+1))++
      [(.copy (determinant k) (saved 4),⟨TargetBudget.determinantDigits k,0,0⟩)]

theorem swapAnnotations_calls (n k : Nat) : calls (swapAnnotations n k)=plan n k := by
  simp only [swapAnnotations,calls_append,prepareAnnotations_calls,coordinateAnnotations_calls,tailAnnotations_calls]
  rfl

theorem swap_profiles (values : Heap) (n k : Nat) (positive : 0 < k) (inside : k < n) (small : n ≤ 64)
    (bounds : SwapProfileBounds values n k) : Profiles (swapAnnotations n k) values := by
  have ks : k < 64 := by omega
  have prepareProfiles := prepare_profiles values k (bounds.determinant (k-1) (by omega))
    (bounds.determinant k (by omega)) (bounds.determinant (k+1) (by omega))
    (bounds.nu k inside (k-1) (by omega)) bounds.positive bounds.newDeterminant
  have bframe (i l : Nat) : prepare values k (coordinate .basis i l)=values (basis i l) :=
    prepare_frame values k (basis i l) (by simp [basis]) (by simp [basis])
  have basisProfiles := coordinate_profiles (prepare values k) .basis k n (fun _ => 2) positive (by decide) small
    (by intro l hl;rw [bframe];exact bounds.basis (k-1) (by omega) l hl)
    (by intro l hl;rw [bframe];exact bounds.basis k inside l hl)
  have nframe (i l : Nat) : coordinates (prepare values k) .basis k n (coordinate .nu i l)=values (nu i l) := by
    rw [coordinates_frame _ .basis k n (coordinate .nu i l) (by simp [coordinate]) (by simp [coordinate])]
    exact prepare_frame values k (nu i l) (by simp [nu]) (by simp [nu])
  have nuProfiles := coordinate_profiles (coordinates (prepare values k) .basis k n) .nu k (k-1) TargetBudget.coefficientDigits positive (by decide) (by omega)
    (by intro l hl;rw [nframe];exact bounds.nu (k-1) (by omega) l hl)
    (by intro l hl;rw [nframe];exact bounds.nu k inside l (by omega))
  have stored (i : Nat) (hi : i < 4) : Digits (beforeTails values n k (saved i)) (savedWidth k i) := by
    rw [beforeTails_saved values n k i hi]
    interval_cases i
    · exact bounds.determinant (k-1) (by omega)
    · exact bounds.determinant k (by omega)
    · exact bounds.determinant (k+1) (by omega)
    · exact bounds.nu k inside (k-1) (by omega)
  have denPositive : 0 < beforeTails values n k (saved 1) := by
    rw [beforeTails_saved values n k 1 (by decide)];exact bounds.positive
  have previous (i : Nat) (above : k < i) (row : i < n) :
      Digits (beforeTails values n k (nu i (k-1))) (TargetBudget.coefficientDigits (k-1)) := by
    rw [beforeTails_nu_above values n k i (k-1) positive (by omega) (by omega) above]
    exact bounds.nu i row (k-1) (by omega)
  have current (i : Nat) (above : k < i) (row : i < n) :
      Digits (beforeTails values n k (nu i k)) (TargetBudget.coefficientDigits k) := by
    rw [beforeTails_nu_above values n k i k positive (by omega) ks above];exact bounds.nu i row k above
  have tailProfiles : Profiles (tailAnnotations k (n-(k+1))) (beforeTails values n k) :=
    tail_profiles (beforeTails values n k) k (n-(k+1)) positive (by omega) stored
      (by intro i h1 h2;exact previous i h1 (by omega))
      (by intro i h1 h2;exact current i h1 (by omega)) denPositive
      (by intro i h1 h2;exact bounds.previous i h1 (by omega))
      (by intro i h1 h2;exact bounds.current i h1 (by omega))
  have finalProfiles : Profiles [(.copy (determinant k) (saved 4),⟨TargetBudget.determinantDigits k,0,0⟩)] (tails (beforeTails values n k) n k) := by
    refine ⟨?_,True.intro⟩
    change Digits _ _
    rw [tails_frame _ n k (saved 4) (by simp [saved]) (by simp [saved]) (by simp [saved]),beforeTails_newDeterminant]
    exact bounds.newDeterminant
  rw [swapAnnotations,profiles_append,profiles_append,profiles_append,profiles_append]
  simp only [calls_append,executeCalls_append,prepareAnnotations_calls,coordinateAnnotations_calls,tailAnnotations_calls]
  exact ⟨⟨⟨⟨prepareProfiles,basisProfiles⟩,nuProfiles⟩,tailProfiles⟩,finalProfiles⟩

theorem native_swap_bounds {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n)
    (positive : 0 < k.val) (small : n ≤ 64)
    (view : Controller64.NativeView (project values) nativeState) (boundary : TargetBounds.Boundary nativeState)
    (after : TargetBounds.Boundary (nativeState.swapStep k.val)) : SwapProfileBounds values n k.val := by
  have nextView := CellSwap64.native values nativeState k positive small view
  have dOld (i : Nat) (hi : i ≤ n) : Digits (values (determinant i)) (TargetBudget.determinantDigits i) := by
    have eq := view.determinant ⟨i,by omega⟩
    change values (determinant i)=D nativeState ⟨i,by omega⟩ at eq
    rw [eq];exact CellProfileNativeBounds64.determinant boundary ⟨i,by omega⟩
  have nuNew (i l : Nat) (hi : i < n) (hl : l < i) :
      Digits (state values n k.val (nu i l)) (TargetBudget.coefficientDigits l) := by
    have eq := nextView.coefficient ⟨i,hi⟩ ⟨l,by omega⟩ hl
    change state values n k.val (nu i l)=Nu (nativeState.swapStep k.val) ⟨i,hi⟩ ⟨l,by omega⟩ at eq
    rw [eq];exact CellProfileNativeBounds64.coefficient after ⟨i,hi⟩ ⟨l,by omega⟩ hl
  constructor
  · exact dOld
  · have eq := view.determinant k.castSucc
    change values (determinant k.val)=D nativeState k.castSucc at eq
    rw [eq];exact (boundary.determinant k.castSucc).1
  · intro i hi l hl
    have eq := view.basis ⟨i,hi⟩ ⟨l,hl⟩
    change values (basis i l)=B nativeState ⟨i,hi⟩ ⟨l,hl⟩ at eq
    rw [eq];exact CellProfileNativeBounds64.coordinate boundary ⟨i,hi⟩ ⟨l,hl⟩
  · intro i hi l hl
    have eq := view.coefficient ⟨i,hi⟩ ⟨l,by omega⟩ hl
    change values (nu i l)=Nu nativeState ⟨i,hi⟩ ⟨l,by omega⟩ at eq
    rw [eq];exact CellProfileNativeBounds64.coefficient boundary ⟨i,hi⟩ ⟨l,by omega⟩ hl
  · have eq := nextView.determinant k.castSucc
    change state values n k.val (determinant k.val)=D (nativeState.swapStep k.val) k.castSucc at eq
    rw [state_determinant,ite_eq_left rfl] at eq
    rw [eq];exact CellProfileNativeBounds64.determinant after k.castSucc
  · intro i above hi
    have bounds := nuNew i (k.val-1) hi (by omega)
    have entry := state_nu values n k.val i (k.val-1) positive k.isLt small hi (by have := k.isLt;omega)
    simp only [show i≠k.val-1 by omega,show i≠k.val by omega,above,false_and,true_and,ite_false,ite_true] at entry
    rw [entry] at bounds
    rw [beforeTails_previousResult values n k.val i positive (by have := k.isLt;omega) above]
    exact bounds
  · intro i above hi
    have bounds := nuNew i k.val hi above
    have entry := state_nu values n k.val i k.val positive k.isLt small hi (by have := k.isLt;omega)
    simp only [show i≠k.val-1 by omega,show i≠k.val by omega,show k.val≠k.val-1 by omega,above,false_and,true_and,ite_false,ite_true] at entry
    rw [entry] at bounds
    rw [beforeTails_currentResult values n k.val i positive (by have := k.isLt;omega) above]
    exact bounds

theorem native_swap_profiles {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n)
    (positive : 0 < k.val) (small : n ≤ 64)
    (view : Controller64.NativeView (project values) nativeState) (boundary : TargetBounds.Boundary nativeState)
    (failed : 4*(D nativeState k.succ * D nativeState (Hex.GramSchmidt.prevRow k positive).castSucc +
      Nu nativeState k (Hex.GramSchmidt.prevRow k positive)^2) < 3*(D nativeState k.castSucc)^2) :
    Profiles (swapAnnotations n k.val) values :=
  swap_profiles values n k.val positive k.isLt small
    (native_swap_bounds values nativeState k positive small view boundary (boundary.swap k positive failed))

end HermiteSVP.Lll.CellProfileCost64
