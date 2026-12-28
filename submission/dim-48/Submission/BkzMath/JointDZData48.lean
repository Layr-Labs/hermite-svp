import Submission.BkzMath.JointDZData48PackedPQ
import Submission.BkzMath.JointDZData48PackedMeta
import Submission.BkzMath.JointDZData48PackedWP
import Submission.BkzMath.JointDZData48PackedWQR
import Submission.BkzMath.JointDZData48PackedWQL
import Submission.BkzMath.JointDZData48PackedBins0
import Submission.BkzMath.JointDZData48PackedBins1
import Submission.BkzMath.JointDZData48PackedBins2
import Submission.BkzMath.JointDZData48PackedBins3
import Submission.BkzMath.JointDZData48PackedBins4
import Submission.BkzMath.JointDZData48PackedBins5
import Submission.BkzMath.JointDZ.Cap48_0
import Submission.BkzMath.JointDZ.Cap48_1
import Submission.BkzMath.JointDZ.Cap48_2

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointDZData48
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert
private theorem radialBins_ok : ∀ b, b < radialCert.gamNums.length → checkZubBinI radialCert radialP b = true := by
  intro b hb
  match b with
  | 0 => exact radialBin_ok_0
  | 1 => exact radialBin_ok_1
  | 2 => exact radialBin_ok_2
  | 3 => exact radialBin_ok_3
  | 4 => exact radialBin_ok_4
  | 5 => exact radialBin_ok_5
  | 6 => exact radialBin_ok_6
  | 7 => exact radialBin_ok_7
  | 8 => exact radialBin_ok_8
  | 9 => exact radialBin_ok_9
  | 10 => exact radialBin_ok_10
  | 11 => exact radialBin_ok_11
  | 12 => exact radialBin_ok_12
  | 13 => exact radialBin_ok_13
  | 14 => exact radialBin_ok_14
  | 15 => exact radialBin_ok_15
  | 16 => exact radialBin_ok_16
  | 17 => exact radialBin_ok_17
  | 18 => exact radialBin_ok_18
  | 19 => exact radialBin_ok_19
  | 20 => exact radialBin_ok_20
  | 21 => exact radialBin_ok_21
  | 22 => exact radialBin_ok_22
  | 23 => exact radialBin_ok_23
  | _ + 24 => simp [radialCert] at hb

theorem radialCaps_ok (b : Fin radialCert.deltas.length) (N : Nat) (u : Fin N → Fin radialCert.d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (radialCert.eNums.getD (b.val+1) 0 : ℝ) / radialCert.eDen)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ radialCert.caps.getD b.val 0 := by
  fin_cases b
  · change N ≤ 390085302
    apply JointDZ.D48Cap0.raw_cap N u ?_ hs
    intro j
    have hi := hn j
    change 1 ≤ ∑ a, (u j a)^2 ∧ (∑ a, (u j a)^2) ≤ (12012 : ℝ) / 12000 at hi
    norm_num at hi ⊢
    exact hi
  · change N ≤ 408074236
    apply JointDZ.D48Cap1.raw_cap N u ?_ hs
    intro j
    have hi := hn j
    change 1 ≤ ∑ a, (u j a)^2 ∧ (∑ a, (u j a)^2) ≤ (12036 : ℝ) / 12000 at hi
    norm_num at hi ⊢
    exact hi
  · change N ≤ 437861764
    apply JointDZ.D48Cap2.raw_cap N u ?_ hs
    intro j
    have hi := hn j
    change 1 ≤ ∑ a, (u j a)^2 ∧ (∑ a, (u j a)^2) ≤ (12072 : ℝ) / 12000 at hi
    norm_num at hi ⊢
    exact hi

theorem zubBound_48
    (R : _root_.Matrix (Fin 48) (Fin 48) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 48, 0 < R i i) :
    ∃ v : Fin 48 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 48, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((676712 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 48, R i i ^ 2) ^ ((1 : ℝ) / (48 : ℝ)) :=
  checkZubCertI_sound_split radialCert radialP radialQ 676712 100000
    radialPQ_ok radialPlen_ok radialMeta_ok radialWP_ok radialWQR_ok radialWQL_ok radialBins_ok
    radialExtra_ok radialCaps_ok R hupper hdiag
#print axioms zubBound_48

end HermiteSVP.Bkz.JointDZData48
