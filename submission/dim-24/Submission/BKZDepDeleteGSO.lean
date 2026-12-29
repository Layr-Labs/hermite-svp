import Submission.BKZDepSwapGSO

namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

/-- The machine shifts the rows after a zero row one position left.
The last slot is left unchanged, so the resulting padded square has
a duplicate last row (outside the active prefix). -/
def depDeleteRow {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) : Fin k → Fin k → Int :=
  fun t => if h : i ≤ t.val ∧ t.val+1 < k then B ⟨t.val+1,h.2⟩ else B t

theorem depDelete_prefix {k : Nat} (B : Fin k → Fin k → Int) {i t : Nat}
    (hi : i < k) (hz : B ⟨i,hi⟩ = 0) (hit : i ≤ t) (ht : t < k) :
    depPrefixSpan (depDeleteRow B i) t = depPrefixSpan B (t+1) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨j,hj,rfl⟩
    change (fun r => (depDeleteRow B i j r : ℚ)) ∈ depPrefixSpan B (t+1)
    by_cases hjlt : j.val < i
    · have hnot : ¬(i ≤ j.val ∧ j.val+1 < k) := by omega
      simpa only [depDeleteRow,dif_neg hnot] using dep_row_mem B j (show j.val < t+1 by omega)
    · have hh : i ≤ j.val ∧ j.val+1 < k := by omega
      simpa only [depDeleteRow,dif_pos hh] using dep_row_mem B ⟨j.val+1,hh.2⟩ (show (⟨j.val+1,hh.2⟩ : Fin k).val < t+1 by simp; omega)
  · apply Submodule.span_le.mpr
    rintro v ⟨j,hj,rfl⟩
    change (fun r => (B j r : ℚ)) ∈ depPrefixSpan (depDeleteRow B i) t
    by_cases hji : j.val = i
    · have he : j = ⟨i,hi⟩ := Fin.ext hji
      rw [he,hz]
      change (0 : Fin k → ℚ) ∈ depPrefixSpan (depDeleteRow B i) t
      exact Submodule.zero_mem _
    · by_cases hjlt : j.val < i
      · have hh : ¬(i ≤ j.val ∧ j.val+1 < k) := by omega
        simpa only [depDeleteRow,dif_neg hh] using dep_row_mem (depDeleteRow B i) j (by omega : j.val < t)
      · let j' : Fin k := ⟨j.val-1,by omega⟩
        have h1 : j'.val < t := by dsimp [j']; omega
        have h2 : i ≤ j'.val ∧ j'.val+1 < k := by dsimp [j']; omega
        have he : (⟨j'.val+1,h2.2⟩ : Fin k) = j := by apply Fin.ext; dsimp [j']; omega
        simpa only [depDeleteRow,dif_pos h2,he] using dep_row_mem (depDeleteRow B i) j' h1

/-- Deletion shifts each active GSO square after the deleted generator,
and leaves all earlier squares unchanged. -/
theorem depDelete_gso {k : Nat} (B : Fin k → Fin k → Int) {i t : Nat}
    (hi : i < k) (hz : B ⟨i,hi⟩ = 0) (ht : t+1 < k) :
    gsSqQ (depDeleteRow B i) t (by omega) =
      gsSqQ B (if t < i then t else t+1) (by split <;> omega) := by
  let C := depDeleteRow B i
  have ht0 : t < k := by omega
  by_cases hlt : t < i
  · simp only [if_pos hlt]
    have hr : ∀ j : Fin k, j.val < i → C j = B j := by
      intro j hj
      have hh : ¬(i ≤ j.val ∧ j.val+1 < k) := by omega
      simp [C,depDeleteRow,hh]
    have hs : depPrefixSpan C t = depPrefixSpan B t :=
      depPrefixSpan_eq_of_prefix_eq (fun j hj => hr j (by omega))
    have he := dep_bStar_same_prefix ht0 hs (hr ⟨t,ht0⟩ (by simpa using hlt))
    change gsSqQ C t ht0 = _
    unfold gsSqQ
    rw [he]
  · simp only [if_neg hlt]
    have hs := depDelete_prefix B hi hz (by omega : i ≤ t) ht0
    have hr : C ⟨t,ht0⟩ = B ⟨t+1,ht⟩ := by
      have hh : i ≤ t ∧ t+1 < k := ⟨by omega,ht⟩
      simp [C,depDeleteRow,hh]
    have he : bStar C t ht0 = bStar B (t+1) ht := by
      symm
      apply dep_bStar_unique C t ht0
      · rw [hs,hr]
        exact dep_residual_mem B (t+1) ht
      · intro v hv
        exact dep_orth_span B (t+1) ht v (by rwa [hs] at hv)
    change gsSqQ C t ht0 = _
    unfold gsSqQ
    rw [he]

/-- The stale final duplicate has zero GSO, because it already occurs
in the preceding span (or is itself zero). -/
theorem depDelete_last_zero {k : Nat} (B : Fin k → Fin k → Int) {i : Nat}
    (hi : i < k) (hz : B ⟨i,hi⟩ = 0) :
    gsSqQ (depDeleteRow B i) (k-1) (by omega) = 0 := by
  let t := k-1
  have ht : t < k := by dsimp [t]; omega
  have hit : i ≤ t := by dsimp [t]; omega
  have hs := depDelete_prefix B hi hz hit ht
  have hr : depDeleteRow B i ⟨t,ht⟩ = B ⟨t,ht⟩ := by
    have hh : ¬(i ≤ t ∧ t+1 < k) := by dsimp [t]; omega
    simp [depDeleteRow,hh]
  have hres : (fun r => (depDeleteRow B i ⟨t,ht⟩ r : ℚ)) - 0 ∈ depPrefixSpan (depDeleteRow B i) t := by
    rw [hs,hr,sub_zero]
    exact dep_row_mem B ⟨t,ht⟩ (by simp)
  have he := dep_bStar_unique (depDeleteRow B i) t ht 0 hres (by intro v _; simp [gsDot])
  change gsDot (bStar (depDeleteRow B i) t ht) (bStar (depDeleteRow B i) t ht) = 0
  rw [← he]
  simp [gsDot]

#print axioms depDelete_gso
#print axioms depDelete_last_zero
end HermiteSVP.FP
