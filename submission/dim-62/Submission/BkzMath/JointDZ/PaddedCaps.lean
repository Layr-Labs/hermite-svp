import Submission.BkzMath.JointDZ.RawCaps
import Submission.BkzMath.JointDZ.WideCaps
import Submission.BkzMath.JointDZ.MidCaps

open scoped BigOperators
namespace JointDZ

private def pad {d : ℕ} (u : Fin d → ℝ) (i : Fin 64) : ℝ :=
  if h : i.val < d then u ⟨i.val, h⟩ else 0

private theorem sum_pad {d : ℕ} (hd : d ≤ 64) (u v : Fin d → ℝ)
    (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) :
    (∑ i : Fin 64, f (pad u i) (pad v i)) = ∑ i : Fin d, f (u i) (v i) := by
  let g (i : ℕ) := if h : i < d then f (u ⟨i,h⟩) (v ⟨i,h⟩) else 0
  calc
    _ = ∑ i ∈ Finset.range 64, g i := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val < d <;> simp [g, pad, h, hf]
    _ = ∑ i ∈ Finset.range d, g i := by
      symm
      apply Finset.sum_subset (Finset.range_mono hd)
      intro i _ hi
      simp [g, show ¬ i < d by simpa using hi]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp [g, i.isLt]

/-- Embed a separated antipodal representative set isometrically in dimension 64. -/
theorem padded_raw_cap {d : ℕ} (hd : d ≤ 64) (b : Fin 25) (N : ℕ)
    (u : Fin N → Fin d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((5001+b.val : Nat) : ℝ)/5000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ fineCounts.getD b.val 0 := by
  apply fine_raw_cap b N (fun i => pad (u i))
  · intro i
    rw [sum_pad hd (u i) (u i) (fun x _ => x^2) (by norm_num)]
    exact hn i
  · intro i j hij
    rw [sum_pad hd (u i) (u j) (fun x y => (x-y)^2) (by norm_num),
        sum_pad hd (u i) (u j) (fun x y => (x+y)^2) (by norm_num)]
    exact hs i j hij

/-- The wide Gegenbauer cap applies to every shorter radial cutoff. -/
theorem padded_wide_cap {d : ℕ} (hd : d ≤ 64) (N : ℕ)
    (u : Fin N → Fin d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (61 : ℝ)/40)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ 154798940143441710 := by
  have hn' : ∀ i, 1 ≤ ∑ a, (pad (u i) a)^2 ∧ (∑ a, (pad (u i) a)^2) ≤ (61 : ℝ)/40 := by
    intro i
    rw [sum_pad hd (u i) (u i) (fun x _ => x^2) (by norm_num)]
    exact hn i
  have hs' : ∀ i j, i ≠ j → 1 ≤ ∑ a, (pad (u i) a-pad (u j) a)^2 ∧ 1 ≤ ∑ a, (pad (u i) a+pad (u j) a)^2 := by
    intro i j hij
    rw [sum_pad hd (u i) (u j) (fun x y => (x-y)^2) (by norm_num),
        sum_pad hd (u i) (u j) (fun x y => (x+y)^2) (by norm_num)]
    exact hs i j hij
  obtain ⟨v, hv, hc⟩ := normalize_code (by norm_num : (1 : ℝ) ≤ 61/40) (by norm_num) (fun i => pad (u i)) hn' hs'
  apply wide_cap v hv
  intro i j hij
  have h := hc i j hij
  norm_num at h ⊢
  exact h

/-- The mid Gegenbauer cap applies to every shorter radial cutoff. -/
theorem padded_mid_cap {d : ℕ} (hd : d ≤ 64) (N : ℕ)
    (u : Fin N → Fin d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (51 : ℝ)/40)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ 284708010779180 := by
  have hn' : ∀ i, 1 ≤ ∑ a, (pad (u i) a)^2 ∧ (∑ a, (pad (u i) a)^2) ≤ (51 : ℝ)/40 := by
    intro i
    rw [sum_pad hd (u i) (u i) (fun x _ => x^2) (by norm_num)]
    exact hn i
  have hs' : ∀ i j, i ≠ j → 1 ≤ ∑ a, (pad (u i) a-pad (u j) a)^2 ∧ 1 ≤ ∑ a, (pad (u i) a+pad (u j) a)^2 := by
    intro i j hij
    rw [sum_pad hd (u i) (u j) (fun x y => (x-y)^2) (by norm_num),
        sum_pad hd (u i) (u j) (fun x y => (x+y)^2) (by norm_num)]
    exact hs i j hij
  obtain ⟨v, hv, hc⟩ := normalize_code (by norm_num : (1 : ℝ) ≤ 51/40) (by norm_num) (fun i => pad (u i)) hn' hs'
  apply mid_cap v hv
  intro i j hij
  have h := hc i j hij
  norm_num at h ⊢
  exact h

end JointDZ
