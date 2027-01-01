import Submission.BkzMath.ZubrilinaData13HighLaguerreP
import Submission.BkzMath.ZubrilinaData13HighLaguerreQ
import Submission.BkzMath.ZubrilinaData13HighMeta
import Submission.BkzMath.ZubrilinaData13HighGlobalP
import Submission.BkzMath.ZubrilinaData13HighGlobalQR
import Submission.BkzMath.ZubrilinaData13HighGlobalQL
import Submission.BkzMath.ZubrilinaData13HighBins0
import Submission.BkzMath.ZubrilinaData13HighBins1
import Submission.BkzMath.ZubrilinaData13HighBins2

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData13High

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
  | _ + 12 => simp [radialCert] at hb

theorem zubBound_13
    (R : _root_.Matrix (Fin 13) (Fin 13) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 13, 0 < R i i) :
    ∃ v : Fin 13 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 13, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((255054 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 13, R i i ^ 2) ^ ((1 : ℝ) / (13 : ℝ)) :=
  checkZubCertI_sound_split radialCert radialP radialQ 255054 100000
    radialP_eq radialQ_eq radialMeta_ok radialWP_ok radialWQR_ok radialWQL_ok radialBins_ok
    R hupper hdiag

#print axioms zubBound_13

end HermiteSVP.Bkz.ZubrilinaData13High
