import Submission.BKZDepDeleteGSO
namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

/-- Insertion into a padded matrix with one spare row at the end. -/
def depInsertRow {k : Nat} (B : Fin k → Fin k → Int) (a : Nat) (v : Fin k → Int) :
    Fin k → Fin k → Int :=
  fun t => if t.val < a then B t else if t.val = a then v else B ⟨t.val-1, by omega⟩

/-- All old rows preceding an old row j are present before its new
position j+1. The inserted vector is allowed to be dependent. -/
theorem depInsert_span_le {k : Nat} (B : Fin k → Fin k → Int) (a : Nat)
    (v : Fin k → Int) {j : Nat} (ha : a ≤ j) (hj : j+1 < k) :
    depPrefixSpan B j ≤ depPrefixSpan (depInsertRow B a v) (j+1) := by
  apply Submodule.span_le.mpr
  rintro w ⟨t,ht,rfl⟩
  by_cases hta : t.val < a
  · have hh := dep_row_mem (depInsertRow B a v) t (show t.val < j+1 by omega)
    simpa [depInsertRow,hta] using hh
  · let t' : Fin k := ⟨t.val+1,by omega⟩
    have hh := dep_row_mem (depInsertRow B a v) t' (show t'.val < j+1 by dsimp [t']; omega)
    have h1 : ¬t'.val < a := by dsimp [t']; omega
    have h2 : t'.val ≠ a := by dsimp [t']; omega
    have he : (⟨t'.val-1, by omega⟩ : Fin k) = t := by apply Fin.ext; simp [t']
    simpa [depInsertRow,h1,h2,he] using hh

/-- Inserting a shorter projected vector cannot increase the maximum
GSO square, including beyond the inserted block. This holds before
any dependent LLL restoration. -/
theorem depInsert_gso_bound {k : Nat} (B : Fin k → Fin k → Int) {a : Nat}
    (ha : a < k) (v : Fin k → Int) {M : ℚ}
    (hB : ∀ t (ht : t < k), gsSqQ B t ht ≤ M)
    (hnew : gsSqQ (depInsertRow B a v) a ha ≤ M) :
    ∀ t (ht : t < k), gsSqQ (depInsertRow B a v) t ht ≤ M := by
  intro t ht
  by_cases hta : t < a
  · have hrow : ∀ j : Fin k, j.val < a → depInsertRow B a v j = B j := by
      intro j hj; simp [depInsertRow,hj]
    have hs := depPrefixSpan_eq_of_prefix_eq (n := t) (fun j hj => hrow j (by omega))
    have he := dep_bStar_same_prefix ht hs (hrow ⟨t,ht⟩ (by simpa using hta))
    unfold gsSqQ
    rw [he]
    exact hB t ht
  · by_cases he : t = a
    · subst t; exact hnew
    · have h1 : a ≤ t-1 := by omega
      have h2 : t-1+1 < k := by omega
      have hspan := depInsert_span_le B a v h1 h2
      have hEq : t-1+1 = t := by omega
      rw [hEq] at hspan
      have hr : depInsertRow B a v ⟨t,ht⟩ = B ⟨t-1,by omega⟩ := by
        simp [depInsertRow,hta,he]
      have hmin := dep_gso_min (depInsertRow B a v) t ht (bStar B (t-1) (by omega)) (by
        rw [hr]
        exact hspan (dep_residual_mem B (t-1) (by omega)))
      exact hmin.trans (hB (t-1) (by omega))

#print axioms depInsert_gso_bound
end HermiteSVP.FP
