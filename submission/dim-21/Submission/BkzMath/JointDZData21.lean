import Submission.BkzMath.JointDZData21Lag
import Submission.BkzMath.JointDZData21Global
import Submission.BkzMath.JointDZData21Bins0
import Submission.BkzMath.JointDZData21Bins1
import Submission.BkzMath.JointDZData21Bins2
import Submission.BkzMath.JointDZData21Bins3
import Submission.BkzMath.JointDZData21Bins4
import Submission.BkzMath.JointDZData21Bins5
import Submission.BkzMath.JointDZData21Bins6
import Submission.BkzMath.JointDZData21Bins7
import Submission.BkzMath.JointDZData21Bins8
import Submission.BkzMath.JointDZData21Bins9
import Submission.BkzMath.JointDZ.Caps21

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 64000000

namespace HermiteSVP.Bkz.JointDZData21
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem bins_ok : ∀ b, b < cert.gamNums.length → checkZubBinI cert radialP b = true := by
  intro b hb
  match b with
  | 0 => exact bin_ok_0
  | 1 => exact bin_ok_1
  | 2 => exact bin_ok_2
  | 3 => exact bin_ok_3
  | 4 => exact bin_ok_4
  | 5 => exact bin_ok_5
  | 6 => exact bin_ok_6
  | 7 => exact bin_ok_7
  | 8 => exact bin_ok_8
  | 9 => exact bin_ok_9
  | 10 => exact bin_ok_10
  | 11 => exact bin_ok_11
  | 12 => exact bin_ok_12
  | 13 => exact bin_ok_13
  | 14 => exact bin_ok_14
  | 15 => exact bin_ok_15
  | 16 => exact bin_ok_16
  | 17 => exact bin_ok_17
  | 18 => exact bin_ok_18
  | 19 => exact bin_ok_19
  | 20 => exact bin_ok_20
  | 21 => exact bin_ok_21
  | 22 => exact bin_ok_22
  | 23 => exact bin_ok_23
  | 24 => exact bin_ok_24
  | 25 => exact bin_ok_25
  | 26 => exact bin_ok_26
  | 27 => exact bin_ok_27
  | 28 => exact bin_ok_28
  | 29 => exact bin_ok_29
  | 30 => exact bin_ok_30
  | 31 => exact bin_ok_31
  | 32 => exact bin_ok_32
  | 33 => exact bin_ok_33
  | 34 => exact bin_ok_34
  | 35 => exact bin_ok_35
  | 36 => exact bin_ok_36
  | 37 => exact bin_ok_37
  | 38 => exact bin_ok_38
  | 39 => exact bin_ok_39
  | _ + 40 => simp [cert] at hb

theorem caps_ok (b : Fin cert.deltas.length) (N : Nat) (u : Fin N → Fin cert.d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (cert.eNums.getD (b.val+1) 0 : ℝ) / cert.eDen)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ cert.caps.getD b.val 0 := by
  have hb : b.val < 8 := b.isLt
  fin_cases b
  · exact JointDZ.D21.rawCap0 N u (by intro j; have h := hn j; norm_num [cert] at h ⊢; exact h) hs
  · exact JointDZ.D21.rawCap1 N u (by intro j; have h := hn j; norm_num [cert] at h ⊢; exact h) hs
  · exact JointDZ.D21.rawCap2 N u (by intro j; have h := hn j; norm_num [cert] at h ⊢; exact h) hs
  · exact JointDZ.D21.rawCap3 N u (by intro j; have h := hn j; norm_num [cert] at h ⊢; exact h) hs
  · exact JointDZ.D21.rawCap4 N u (by intro j; have h := hn j; norm_num [cert] at h ⊢; exact h) hs
  · exact JointDZ.D21.rawCap5 N u (by intro j; have h := hn j; norm_num [cert] at h ⊢; exact h) hs
  · exact JointDZ.D21.rawCap6 N u (by intro j; have h := hn j; norm_num [cert] at h ⊢; exact h) hs
  · exact JointDZ.D21.rawCap7 N u (by intro j; have h := hn j; norm_num [cert] at h ⊢; exact h) hs

theorem zubBound_21 (R : _root_.Matrix (Fin 21) (Fin 21) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 21 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 21, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((3593799037 : ℝ) / 1000000000) * (∏ i : Fin 21, R i i ^ 2) ^ ((1 : ℝ) / 21) :=
  checkZubCertI_sound_split cert radialP radialQ 3593799037 1000000000
    pq_ok plen_ok meta_ok wp_ok wqr_ok wql_ok bins_ok extra_ok caps_ok R hupper hdiag

#print axioms zubBound_21

end HermiteSVP.Bkz.JointDZData21
