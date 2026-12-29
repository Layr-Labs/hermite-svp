import Submission.BKZDepDeleteGSO
import Submission.BKZDependentRank
namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

/-- An integral row-lattice equality gives equality of rational row spans. -/
theorem dep_full_span_eq {k : Nat} {B C : Fin k → Fin k → Int}
    (h : SameRowLat C B) : depPrefixSpan C k = depPrefixSpan B k := by
  have hh : ∀ {A E : Fin k → Fin k → Int}, (∀ t, InRowLat E (A t)) →
      depPrefixSpan A k ≤ depPrefixSpan E k := by
    intro A E he
    apply Submodule.span_le.mpr
    rintro v ⟨j,hj,rfl⟩
    obtain ⟨coeff, hc⟩ := he j
    have hu : (fun r => (A j r : ℚ)) = ∑ t : Fin k, (coeff t : ℚ) • (fun r => (E t r : ℚ)) := by
      funext r
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hc,Int.cast_sum,Int.cast_mul]
    rw [hu]
    exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (dep_row_mem E t t.isLt))
  exact le_antisymm (hh h.2) (hh h.1)

/-- A zero GSO square means that the row is already in its earlier span. -/
theorem dep_zero_gso_mem {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k)
    (hz : gsSqQ B i hi = 0) : (fun r => (B ⟨i,hi⟩ r : ℚ)) ∈ depPrefixSpan B i := by
  have hb : bStar B i hi = 0 := by
    by_contra h
    have hp := gsDot_self_pos_of_ne h
    change gsDot (bStar B i hi) (bStar B i hi) = 0 at hz
    linarith
  simpa [hb] using dep_residual_mem B i hi

/-- Once a dependent row has been removed the old last slot has zero
GSO square. Full rank of the lattice prevents any active row from
being zero. -/
theorem dep_no_second_zero {k : Nat} (B : Fin (k+1) → Fin (k+1) → Int)
    (hrank : k ≤ Module.finrank ℚ (depPrefixSpan B (k+1)))
    (hlast : gsSqQ B k (by omega) = 0)
    {i : Nat} (hi : i < k) : B ⟨i,by omega⟩ ≠ 0 := by
  intro hz
  let T : Finset (Fin (k+1)) := (Finset.univ.erase (Fin.last k)).erase ⟨i,by omega⟩
  let S : Finset (Fin (k+1) → ℚ) := T.image (fun j => fun r => (B j r : ℚ))
  have hcard : S.card ≤ k-1 := by
    have hne : (⟨i,by omega⟩ : Fin (k+1)) ≠ Fin.last k := by
      intro hh; have := congrArg Fin.val hh; simp at this; omega
    have hm : (⟨i,by omega⟩ : Fin (k+1)) ∈ Finset.univ.erase (Fin.last k) := by simp [hne]
    have hT : T.card = k-1 := by
      simp [T,Finset.card_erase_of_mem hm,Finset.card_erase_of_mem (Finset.mem_univ (Fin.last k))]
    exact Finset.card_image_le.trans_eq hT
  have hpref : depPrefixSpan B k ≤ Submodule.span ℚ (S : Set (Fin (k+1) → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro v ⟨j,hj,rfl⟩
    by_cases hji : j = ⟨i,by omega⟩
    · simp only [hji,hz,Pi.zero_apply,Int.cast_zero]
      exact Submodule.zero_mem _
    · apply Submodule.subset_span
      change (fun r => (B j r : ℚ)) ∈ S
      have hlast : j ≠ Fin.last k := by intro hh; subst j; simp at hj
      exact Finset.mem_image.mpr ⟨j,by simp [T,hji,hlast],rfl⟩
  have hfull : depPrefixSpan B (k+1) ≤ Submodule.span ℚ (S : Set (Fin (k+1) → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro v ⟨j,hj,rfl⟩
    by_cases h : j.val = k
    · have he : j = Fin.last k := Fin.ext h
      rw [he]
      exact hpref (dep_zero_gso_mem B k (by omega) hlast)
    · exact hpref (dep_row_mem B j (by omega))
  have hr := Submodule.finrank_mono hfull
  have hs := finrank_span_finset_le_card (R := ℚ) S
  change Module.finrank ℚ (Submodule.span ℚ (S : Set (Fin (k+1) → ℚ))) ≤ S.card at hs
  omega

/-- An adjacent swap wholly before the stale last row leaves its
zero GSO square unchanged. -/
theorem dep_swap_last_preserved {k : Nat} (B : Fin (k+1) → Fin (k+1) → Int)
    {i : Nat} (hi : 1 ≤ i) (hik : i < k) :
    gsSqQ (rowSwap B ⟨i-1,by omega⟩ ⟨i,by omega⟩) k (by omega) = gsSqQ B k (by omega) := by
  have hs := dep_swap_span B (⟨i-1,by omega⟩ : Fin (k+1)) ⟨i,by omega⟩ k (by change i-1 < k; omega) (by change i < k; omega)
  have he : rowSwap B ⟨i-1,by omega⟩ ⟨i,by omega⟩ ⟨k,by omega⟩ = B ⟨k,by omega⟩ := by
    have h1 : (⟨k,by omega⟩ : Fin (k+1)) ≠ ⟨i-1,by omega⟩ := by intro hh; have := congrArg Fin.val hh; simp at this; omega
    have h2 : (⟨k,by omega⟩ : Fin (k+1)) ≠ ⟨i,by omega⟩ := by intro hh; have := congrArg Fin.val hh; simp at this; omega
    funext r; simp [rowSwap,Equiv.swap_apply_of_ne_of_ne h1 h2]
  unfold gsSqQ
  rw [dep_bStar_same_prefix (by omega) hs he]

theorem dep_swap_suffix_preserved {k : Nat} (B : Fin (k+1) → Fin (k+1) → Int)
    {i t : Nat} (hi : 1 ≤ i) (hit : i < t) (ht : t < k+1) :
    gsSqQ (rowSwap B ⟨i-1,by omega⟩ ⟨i,by omega⟩) t ht = gsSqQ B t ht := by
  have hs := dep_swap_span B (⟨i-1,by omega⟩ : Fin (k+1)) ⟨i,by omega⟩ t (by change i-1 < t; omega) (by change i < t; omega)
  have he : rowSwap B ⟨i-1,by omega⟩ ⟨i,by omega⟩ ⟨t,ht⟩ = B ⟨t,ht⟩ := by
    have h1 : (⟨t,ht⟩ : Fin (k+1)) ≠ ⟨i-1,by omega⟩ := by intro hh; have := congrArg Fin.val hh; simp at this; omega
    have h2 : (⟨t,ht⟩ : Fin (k+1)) ≠ ⟨i,by omega⟩ := by intro hh; have := congrArg Fin.val hh; simp at this; omega
    funext r; simp [rowSwap,Equiv.swap_apply_of_ne_of_ne h1 h2]
  unfold gsSqQ
  rw [dep_bStar_same_prefix (by omega) hs he]

#print axioms dep_full_span_eq
#print axioms dep_no_second_zero
#print axioms dep_swap_last_preserved
end HermiteSVP.FP
