import Submission.BkzMath.ZubrilinaData14HighLaguerreP
import Submission.BkzMath.ZubrilinaData14HighLaguerreQ
import Submission.BkzMath.ZubrilinaData14HighMeta
import Submission.BkzMath.ZubrilinaData14HighGlobalP
import Submission.BkzMath.ZubrilinaData14HighGlobalQR
import Submission.BkzMath.ZubrilinaData14HighGlobalQL
import Submission.BkzMath.ZubrilinaData14HighBins0
import Submission.BkzMath.ZubrilinaData14HighBins1
import Submission.BkzMath.ZubrilinaData14HighBins2
import Submission.BkzMath.ZubrilinaData14HighBins3

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData14High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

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
  | _ + 13 => simp [radialCert] at hb

theorem zubBound_14
    (R : _root_.Matrix (Fin 14) (Fin 14) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 14, 0 < R i i) :
    ∃ v : Fin 14 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 14, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((266919 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 14, R i i ^ 2) ^ ((1 : ℝ) / (14 : ℝ)) :=
  checkZubCertI_sound_split radialCert radialP radialQ 266919 100000
    radialP_eq radialQ_eq radialMeta_ok radialWP_ok radialWQR_ok radialWQL_ok radialBins_ok
    R hupper hdiag

#print axioms zubBound_14

end HermiteSVP.Bkz.ZubrilinaData14High
