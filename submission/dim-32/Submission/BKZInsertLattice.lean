import Submission.BKZUnpad
namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

def insertBasis {k : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1)) (x : Fin k → Int) :
    Fin (k+1) → Fin k → Int :=
  Fin.insertNth a (fun j => ∑ i, x i * B i j) B

theorem inserted_row {k : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1)) (x : Fin k → Int) :
    padRows (insertBasis B a x) a = fun j => ∑ i : Fin k, x i * padBasis B i.castSucc j := by
  funext j
  by_cases hj : j.val < k <;> simp [insertBasis,padRows,padBasis,extendRows,hj]

theorem inserted_old_row {k : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1)) (x : Fin k → Int) (i : Fin k) :
    padRows (insertBasis B a x) (a.succAbove i) = padBasis B i.castSucc := by
  funext j
  by_cases hj : j.val < k <;> simp [insertBasis,padRows,padBasis,extendRows,hj,i.isLt]

/-- The enlarged physical basis generates exactly the old lattice. -/
theorem insertBasis_sameRowLat {k : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1)) (x : Fin k → Int) :
    SameRowLat (padRows (insertBasis B a x)) (padBasis B) := by
  classical
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · refine ⟨0,fun r => ?_⟩
      simp [padBasis,padRows,extendRows]
    · refine ⟨fun t => if t=a.succAbove i then 1 else 0,fun r => ?_⟩
      rw [Finset.sum_eq_single (a.succAbove i)]
      · simp [inserted_old_row]
      · intro t _ ht; simp [ht]
      · simp
  · intro j
    by_cases hj : j=a
    · subst j
      refine ⟨Fin.insertNth (Fin.last k) 0 x,fun r => ?_⟩
      rw [inserted_row,Fin.sum_univ_castSucc]
      simp
    · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
      refine ⟨fun t => if t=i.castSucc then 1 else 0,fun r => ?_⟩
      rw [Finset.sum_eq_single i.castSucc]
      · simp [inserted_old_row]
      · intro t _ ht; simp [ht]
      · simp

theorem insertBasis_rank {k : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1)) (x : Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) :
    k ≤ Module.finrank ℚ (depPrefixSpan (padRows (insertBasis B a x)) (k+1)) := by
  rw [dep_full_span_eq (insertBasis_sameRowLat B a x)]
  let A : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => (B i j : ℚ)
  have hc : A.det = ((Matrix.of B).det : ℚ) := by rw [Int.cast_det]; congr 1
  have ha : A.det ≠ 0 := by rw [hc]; exact_mod_cast hdet
  have hlin := Matrix.linearIndependent_rows_of_det_ne_zero ha
  let f : (Fin k → ℚ) →ₗ[ℚ] (Fin (k+1) → ℚ) :=
    { toFun := padQ
      map_add' := by intro u v; funext j; by_cases h : j.val < k <;> simp [padQ,h]
      map_smul' := by intro z u; funext j; by_cases h : j.val < k <;> simp [padQ,h] }
  have hf : Function.Injective f := by
    intro u v h; funext j
    have hh := congrFun h j.castSucc
    simpa [f,padQ,j.isLt] using hh
  have hlin2 : LinearIndependent ℚ (fun i : Fin k => f (A i)) := hlin.map' f (LinearMap.ker_eq_bot.mpr hf)
  have hsub : Submodule.span ℚ (Set.range fun i : Fin k => f (A i)) ≤ depPrefixSpan (padBasis B) (k+1) := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    have hh := dep_row_mem (padBasis B) i.castSucc (by omega : i.castSucc.val < k+1)
    have he : f (A i) = fun r => (padBasis B i.castSucc r : ℚ) := by
      funext j
      by_cases hj : j.val < k <;> simp [f,A,padQ,padBasis,padRows,extendRows,i.isLt,hj]
    change f (A i) ∈ depPrefixSpan (padBasis B) (k+1)
    rw [he]; exact hh
  have h := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hlin2,Fintype.card_fin] at h
  exact h

#print axioms insertBasis_sameRowLat
#print axioms insertBasis_rank
end HermiteSVP.FP
