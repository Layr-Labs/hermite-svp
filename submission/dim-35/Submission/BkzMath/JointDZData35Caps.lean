import Submission.BkzMath.JointDZData35Base
import Submission.BkzMath.JointDZ.Caps35

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData35
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem radialCaps_ok (b : Fin radialCert.deltas.length) (N : Nat) (u : Fin N → Fin radialCert.d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (radialCert.eNums.getD (b.val+1) 0 : ℝ) / radialCert.eDen)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ radialCert.caps.getD b.val 0 := by
  fin_cases b
  · have hnorm : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((501 : ℝ) / 500) := by
      intro i
      refine ⟨(hn i).1, ?_⟩
      convert (hn i).2 using 1 <;> norm_num [radialCert]
    obtain ⟨v, hv, hcorr⟩ := JointDZ.normalize_code (by norm_num : (1 : ℝ) ≤ ((501 : ℝ) / 500)) (by norm_num : ((501 : ℝ) / 500) ≤ (2 : ℝ)) u hnorm hs
    exact JointDZ.D35.cap0 v hv (by intro i j hij; have h := hcorr i j hij; norm_num at h ⊢; exact h)

end HermiteSVP.Bkz.JointDZData35
