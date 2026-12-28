import Submission.BkzMath.ZubrilinaData32HighLaguerreP
import Submission.BkzMath.ZubrilinaData32HighLaguerreQ
import Submission.BkzMath.ZubrilinaData32HighMeta
import Submission.BkzMath.ZubrilinaData32HighGlobal
import Submission.BkzMath.ZubrilinaData32HighBins0
import Submission.BkzMath.ZubrilinaData32HighBins1
import Submission.BkzMath.ZubrilinaData32HighBins2
import Submission.BkzMath.ZubrilinaData32HighBins3
import Submission.BkzMath.ZubrilinaData32HighBins4

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData32High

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
  | 13 => exact radialBin_ok_13
  | 14 => exact radialBin_ok_14
  | 15 => exact radialBin_ok_15
  | 16 => exact radialBin_ok_16
  | 17 => exact radialBin_ok_17
  | 18 => exact radialBin_ok_18
  | 19 => exact radialBin_ok_19
  | _ + 20 => simp [radialCert] at hb

theorem zubBound_32
    (R : _root_.Matrix (Fin 32) (Fin 32) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 32, 0 < R i i) :
    ∃ v : Fin 32 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 32, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((4886204075 : ℝ) / (1000000000 : ℝ)) * (∏ i : Fin 32, R i i ^ 2) ^ ((1 : ℝ) / (32 : ℝ)) :=
  checkZubCertI_sound_split radialCert radialP radialQ 4886204075 1000000000
    radialP_eq radialQ_eq radialMeta_ok radialWP_ok radialWQR_ok radialWQL_ok radialBins_ok
    R hupper hdiag

#print axioms zubBound_32

end HermiteSVP.Bkz.ZubrilinaData32High
