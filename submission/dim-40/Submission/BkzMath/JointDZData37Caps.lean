import Submission.BkzMath.JointDZData37Base
import Submission.BkzMath.JointDZ.Caps37

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData37
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem radialCaps_ok (b : Fin radialCert.deltas.length) (N : Nat) (u : Fin N → Fin radialCert.d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (radialCert.eNums.getD (b.val+1) 0 : ℝ) / radialCert.eDen)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ radialCert.caps.getD b.val 0 := by
  fin_cases b
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((5001 : ℝ) / 5000) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((5001 : ℝ) / 5000)) (by norm_num : ((5001 : ℝ) / 5000) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2001 : ℝ) / 2000) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((2001 : ℝ) / 2000)) (by norm_num : ((2001 : ℝ) / 2000) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap1 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1001 : ℝ) / 1000) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((1001 : ℝ) / 1000)) (by norm_num : ((1001 : ℝ) / 1000) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap2 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((2003 : ℝ) / 2000) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((2003 : ℝ) / 2000)) (by norm_num : ((2003 : ℝ) / 2000) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap3 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((501 : ℝ) / 500) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((501 : ℝ) / 500)) (by norm_num : ((501 : ℝ) / 500) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap4 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((1003 : ℝ) / 1000) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((1003 : ℝ) / 1000)) (by norm_num : ((1003 : ℝ) / 1000) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap5 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((251 : ℝ) / 250) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((251 : ℝ) / 250)) (by norm_num : ((251 : ℝ) / 250) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap6 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((201 : ℝ) / 200) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((201 : ℝ) / 200)) (by norm_num : ((201 : ℝ) / 200) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap7 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((403 : ℝ) / 400) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((403 : ℝ) / 400)) (by norm_num : ((403 : ℝ) / 400) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap8 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((101 : ℝ) / 100) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((101 : ℝ) / 100)) (by norm_num : ((101 : ℝ) / 100) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D37.cap9 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end HermiteSVP.Bkz.JointDZData37
