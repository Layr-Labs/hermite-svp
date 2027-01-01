import Submission.BkzMath.JointPackedData19P
import Submission.BkzMath.JointPackedData19Q
import Submission.BkzMath.JointPackedData19Meta
import Submission.BkzMath.JointPackedData19Global
import Submission.BkzMath.JointPackedData19Bins0
import Submission.BkzMath.JointPackedData19Bins1
import Submission.BkzMath.JointPackedData19Bins2
import Submission.BkzMath.JointPackedData19Bins3
import Submission.BkzMath.JointDZ.Cap19_0

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData19
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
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
  | _ + 20 => simp [radialCert] at hb

theorem radialCaps_ok (b : Fin radialCert.deltas.length) (N : Nat) (u : Fin N → Fin radialCert.d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (radialCert.eNums.getD (b.val+1) 0 : ℝ) / radialCert.eDen)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ radialCert.caps.getD b.val 0 := by
  have hb := b.isLt
  change b.val < 1 at hb
  have h : b.val = 0 := by omega
  rw [h] at hn ⊢
  change N ≤ 11985
  apply JointDZ.D19Cap0.raw_cap N u ?_ hs
  intro j
  have hi := hn j
  change 1 ≤ ∑ a, (u j a)^2 ∧ (∑ a, (u j a)^2) ≤ (12080 : ℝ) / 12000 at hi
  norm_num at hi ⊢
  exact hi


theorem zubBound_19
    (R : _root_.Matrix (Fin 19) (Fin 19) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 19, 0 < R i i) :
    ∃ v : Fin 19 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 19, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((33143253468 : ℝ) / (10000000000 : ℝ)) * (∏ i : Fin 19, R i i ^ 2) ^ ((1 : ℝ) / (19 : ℝ)) :=
  checkZubCertI_sound_split radialCert radialP radialQ 33143253468 10000000000
    radialP_eq radialQ_eq radialMeta_ok radialWP_ok radialWQR_ok radialWQL_ok radialBins_ok
    radialExtra_ok radialCaps_ok R hupper hdiag
#print axioms zubBound_19

end HermiteSVP.Bkz.JointPackedData19
