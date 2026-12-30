import Submission.BkzMath.JointDZ.FineCaps50
import Submission.BkzMath.JointDZ.RawCaps
open scoped BigOperators
namespace JointDZ
set_option maxHeartbeats 2000000

def fineCounts50 : List Nat := [91530477072, 91821613018, 92114284707, 92408285434, 92703734791, 93000757936, 93299365551, 93598960511, 93899817303, 94202289577, 94505782908, 94810646188, 95117056768, 95424894838, 95734396275, 96045014804, 96357194629, 96670954590, 96986224222, 97303212338, 97621898373, 97942302664, 98264357094, 98587576949, 98912326738, 99238374109, 99565774584, 99894938850, 100225641240, 100558178227, 100892538048, 101228648694, 101566040192, 101905056584, 102245893216, 102588643207, 102933260420, 103279815540, 103628252636, 103978394467, 104330257455, 104682909364, 105037338970, 105393787049, 105752097807, 106112270593, 106474508835, 106838830011, 107205180701, 107573385211]

theorem fine_raw_cap50 (b : Fin 50) (N : Nat) (u : Fin N → Fin 64 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((10001+b.val : Nat) : ℝ)/10000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ fineCounts50.getD b.val 0 := by
  have h1 : (1 : ℝ) ≤ ((10001+b.val : Nat) : ℝ)/10000 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) b.val]
  have h2 : ((10001+b.val : Nat) : ℝ)/10000 ≤ 2 := by
    have hb : (b.val : ℝ) < 50 := by exact_mod_cast b.isLt
    push_cast; linarith
  obtain ⟨v,hv,hcorr⟩ := normalize_code h1 h2 u hn hs
  fin_cases b
  · exact cap50_0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_6 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_7 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_8 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_9 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_10 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_11 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_12 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_13 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_14 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_15 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_16 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_17 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_18 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_19 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_20 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_21 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_22 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_23 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_24 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_25 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_26 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_27 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_28 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_29 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_30 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_31 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_32 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_33 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_34 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_35 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_36 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_37 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_38 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_39 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_40 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_41 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_42 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_43 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_44 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_45 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_46 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_47 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_48 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · exact cap50_49 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
end JointDZ
