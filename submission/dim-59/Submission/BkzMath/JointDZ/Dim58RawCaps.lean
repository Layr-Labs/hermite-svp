import Submission.BkzMath.JointDZ.Dim58FineCaps
open scoped BigOperators
namespace JointDZ.Dim58
set_option maxHeartbeats 2000000

-- Normalizing a separated antipodal representative set retains the bound on absolute correlations.
theorem normalize_code {N : ℕ} {S : ℝ} (hS1 : 1 ≤ S) (hS2 : S ≤ 2)
    (u : Fin N → Fin 58 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ S)
    (hsep : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    ∃ v : Fin N → Fin 58 → ℝ, (∀ i, ∑ a, (v i a)^2 = 1) ∧
      ∀ i j, i ≠ j → |∑ a, v i a*v j a| ≤ 1-1/(2*S) := by
  let sq (i : Fin N) := ∑ a, (u i a)^2
  let r (i : Fin N) := Real.sqrt (sq i)
  let R := Real.sqrt S
  have hr1 i : 1 ≤ r i := by
    dsimp [r,sq]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hn i).1
  have hr2 i : r i ≤ R := Real.sqrt_le_sqrt (hn i).2
  have hr_sq i : r i ^ 2 = sq i := Real.sq_sqrt (by dsimp [sq]; linarith [(hn i).1])
  have hR1 : 1 ≤ R := by dsimp [R]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hS1
  have hR2 : R^2 = S := Real.sq_sqrt (by linarith)
  let v : Fin N → Fin 58 → ℝ := fun i a => u i a / r i
  refine ⟨v, ?_, ?_⟩
  · intro i
    dsimp only [v]
    simp only [div_pow, ← Finset.sum_div, hr_sq]
    exact div_self (by dsimp [sq]; linarith [(hn i).1])
  · intro i j hij
    have hposi : 0 < r i := by linarith [hr1 i]
    have hposj : 0 < r j := by linarith [hr1 j]
    have hposR : 0 < R := by linarith
    let ip : ℝ := ∑ a, u i a * u j a
    have hminus : (∑ a, (u i a-u j a)^2) = sq i + sq j - 2*ip := by
      dsimp [sq,ip]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hplus : (∑ a, (u i a+u j a)^2) = sq i + sq j + 2*ip := by
      dsimp [sq,ip]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hsep1 := (hsep i j hij).1
    have hsep2 := (hsep i j hij).2
    rw [hminus] at hsep1; rw [hplus] at hsep2
    have habs : 2 * |ip| ≤ sq i + sq j - 1 := by
      by_cases h : 0 ≤ ip
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg (lt_of_not_ge h)]; linarith
    have hdot : ∑ a, v i a * v j a = ip / (r i * r j) := by
      dsimp [v,ip]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdot, abs_div, abs_of_pos (mul_pos hposi hposj)]
    have hstep : |ip| / (r i*r j) ≤ (r i^2+r j^2-1)/(2*r i*r j) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hr_sq, hr_sq]
      nlinarith [mul_nonneg (show 0 ≤ sq i+sq j-1-2*|ip| by linarith) (show 0 ≤ r i*r j by positivity)]
    have hstep1 : (r i^2+r j^2-1)/(2*r i*r j) ≤ (R^2+r j^2-1)/(2*R*r j) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 ≤ r i*R+1-r j^2 := by
        have h := mul_le_mul (hr1 i) hR1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ r i)
        nlinarith [hr_sq j, (hn j).2]
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*r j by positivity) (sub_nonneg.mpr (hr2 i))) hprod]
    have hstep2 : (R^2+r j^2-1)/(2*R*r j) ≤ (R^2+R^2-1)/(2*R*R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 ≤ r j*R+1-R^2 := by
        have h := mul_le_mul (hr1 j) hR1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ r j)
        nlinarith [hR2]
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*R by positivity) (sub_nonneg.mpr (hr2 j))) hprod]
    have heq : (R^2+R^2-1)/(2*R*R) = 1-1/(2*S) := by
      rw [show 2*R*R=2*R^2 by ring,hR2]
      field_simp [show S ≠ 0 by linarith]
      ring
    exact (hstep.trans (hstep1.trans hstep2)).trans_eq heq

def fineCounts : List Nat := [11200294519, 11259730337, 11319693039, 11380189922, 11441229376, 11502817595, 11564963835, 11627674699, 11690958841, 11754824121, 11819279319, 11884332525, 11949992848, 12016268489, 12083169370, 12150703336, 12218881290, 12287711281, 12357204103, 12427369569, 12498216919, 12569757747, 12642001825, 12714959731, 12788643313]

theorem fine_raw_cap (b : Fin 25) (N : Nat) (u : Fin N → Fin 58 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((5001+b.val : Nat) : ℝ)/5000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ fineCounts.getD b.val 0 := by
  have h1 : (1 : ℝ) ≤ ((5001+b.val : Nat) : ℝ)/5000 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) b.val]
  have h2 : ((5001+b.val : Nat) : ℝ)/5000 ≤ 2 := by
    have hb : (b.val : ℝ) < 25 := by exact_mod_cast b.isLt
    push_cast; linarith
  obtain ⟨v,hv,hcorr⟩ := normalize_code h1 h2 u hn hs
  fin_cases b
  · exact cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap6 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap7 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap8 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap9 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap10 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap11 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap12 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap13 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap14 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap15 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap16 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap17 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap18 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap19 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap20 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap21 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap22 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap23 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap24 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end JointDZ.Dim58
