import Submission.CellSwapTailSafety64

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellSwapSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellSwap64 CellStaging64
open CellSafety64 (Digits)

structure Bounds (values : Heap) (n k : Nat) : Prop where
  determinant : ∀i,i ≤ n → Digits (values (CellSwap64.determinant i)) 35137
  positive : 0 < values (CellSwap64.determinant k)
  basis : ∀i,i < n → ∀l,l < n → Digits (values (CellStaging64.basis i l)) 19
  nu : ∀i,i < n → ∀l,l < i → Digits (values (CellStaging64.nu i l)) 35137
  newDeterminant : Digits (CellSwap64.newDeterminant values k) 35137
  previous : ∀i,k < i → i < n → Digits (previousResult (beforeTails values n k) k i) 35137
  current : ∀i,k < i → i < n → Digits (currentResult (beforeTails values n k) k i) 35137

theorem plan_safe (values : Heap) (n k : Nat) (positive : 0 < k) (inside : k < n) (small : n ≤ 1024)
    (bounds : Bounds values n k) : AllSafe (plan n k) values := by
  have ks : k < 1024 := by omega
  have prepareSafe := prepare_safe values k positive ks (bounds.determinant (k-1) (by omega))
    (bounds.determinant k (by omega)) (bounds.determinant (k+1) (by omega))
    (bounds.nu k inside (k-1) (by omega)) bounds.positive bounds.newDeterminant
  have bframe (i l : Nat) : prepare values k (coordinate .basis i l)=values (basis i l) :=
    prepare_frame values k (basis i l) (by simp [basis]) (by simp [basis])
  have basisSafe := coordinates_safe (prepare values k) .basis k n positive (Or.inl rfl) ks small
    (by intro l hl;rw [bframe];exact bounds.basis (k-1) (by omega) l hl)
    (by intro l hl;rw [bframe];exact bounds.basis k inside l hl)
  have nframe (i l : Nat) : coordinates (prepare values k) .basis k n (coordinate .nu i l)=values (nu i l) := by
    rw [coordinates_frame _ .basis k n (coordinate .nu i l) (by simp [coordinate]) (by simp [coordinate])]
    exact prepare_frame values k (nu i l) (by simp [nu]) (by simp [nu])
  have nuSafe := coordinates_safe (coordinates (prepare values k) .basis k n) .nu k (k-1) positive (Or.inr rfl) ks (by omega)
    (by intro l hl;rw [nframe];exact bounds.nu (k-1) (by omega) l hl)
    (by intro l hl;rw [nframe];exact bounds.nu k inside l (by omega))
  have stored (i : Nat) (hi : i < 4) : Digits (beforeTails values n k (saved i)) 35137 := by
    rw [beforeTails_saved values n k i hi]
    interval_cases i
    · exact bounds.determinant (k-1) (by omega)
    · exact bounds.determinant k (by omega)
    · exact bounds.determinant (k+1) (by omega)
    · exact bounds.nu k inside (k-1) (by omega)
  have denPositive : 0 < beforeTails values n k (saved 1) := by
    rw [beforeTails_saved values n k 1 (by decide)]
    exact bounds.positive
  have previous (i : Nat) (above : k < i) (row : i < n) : Digits (beforeTails values n k (nu i (k-1))) 35137 := by
    rw [beforeTails_nu_above values n k i (k-1) positive (by omega) (by omega) above]
    exact bounds.nu i row (k-1) (by omega)
  have current (i : Nat) (above : k < i) (row : i < n) : Digits (beforeTails values n k (nu i k)) 35137 := by
    rw [beforeTails_nu_above values n k i k positive (by omega) ks above]
    exact bounds.nu i row k above
  have tailSafe : AllSafe (tailCalls n k) (beforeTails values n k) :=
    tailPrefix_safe (beforeTails values n k) k (n-(k+1)) positive (by omega) stored
      (by intro i h1 h2;exact previous i h1 (by omega))
      (by intro i h1 h2;exact current i h1 (by omega)) denPositive
      (by intro i h1 h2;exact bounds.previous i h1 (by omega))
      (by intro i h1 h2;exact bounds.current i h1 (by omega))
  have finalSafe : AllSafe [.copy (determinant k) (saved 4)] (tails (beforeTails values n k) n k) := by
    refine ⟨⟨CellReductionSafety64.determinant_placed k (by omega),saved_placed 4 (by decide),?_⟩,True.intro⟩
    change Digits _ 35137
    rw [tails_frame _ n k (saved 4) (by simp [saved]) (by simp [saved]) (by simp [saved]),beforeTails_newDeterminant]
    exact bounds.newDeterminant
  rw [plan,allSafe_append,allSafe_append,allSafe_append,allSafe_append]
  simp only [executeCalls_append]
  exact ⟨⟨⟨⟨prepareSafe,basisSafe⟩,nuSafe⟩,tailSafe⟩,finalSafe⟩

end HermiteSVP.Lll.CellSwapSafety64
