import Submission.BkzMath.JointDZData52T0_0
import Submission.BkzMath.JointDZData52T0_1

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData52
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_52 : ∀ b, b < zubCert_52.gamNums.length → checkZubBinI zubCert_52 zubP_52 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_52_0
  | 1 => exact zubBin_ok_52_1
  | 2 => exact zubBin_ok_52_2
  | 3 => exact zubBin_ok_52_3
  | 4 => exact zubBin_ok_52_4
  | 5 => exact zubBin_ok_52_5
  | 6 => exact zubBin_ok_52_6
  | 7 => exact zubBin_ok_52_7
  | 8 => exact zubBin_ok_52_8
  | 9 => exact zubBin_ok_52_9
  | 10 => exact zubBin_ok_52_10
  | 11 => exact zubBin_ok_52_11
  | 12 => exact zubBin_ok_52_12
  | 13 => exact zubBin_ok_52_13
  | 14 => exact zubBin_ok_52_14
  | 15 => exact zubBin_ok_52_15
  | 16 => exact zubBin_ok_52_16
  | 17 => exact zubBin_ok_52_17
  | 18 => exact zubBin_ok_52_18
  | 19 => exact zubBin_ok_52_19
  | 20 => exact zubBin_ok_52_20
  | 21 => exact zubBin_ok_52_21
  | 22 => exact zubBin_ok_52_22
  | 23 => exact zubBin_ok_52_23
  | 24 => exact zubBin_ok_52_24
  | 25 => exact zubBin_ok_52_25
  | 26 => exact zubBin_ok_52_26
  | 27 => exact zubBin_ok_52_27
  | 28 => exact zubBin_ok_52_28
  | 29 => exact zubBin_ok_52_29
  | 30 => exact zubBin_ok_52_30
  | 31 => exact zubBin_ok_52_31
  | 32 => exact zubBin_ok_52_32
  | 33 => exact zubBin_ok_52_33
  | 34 => exact zubBin_ok_52_34
  | 35 => exact zubBin_ok_52_35
  | 36 => exact zubBin_ok_52_36
  | 37 => exact zubBin_ok_52_37
  | 38 => exact zubBin_ok_52_38
  | _ + 39 => simp [zubCert_52] at hb

theorem zubBound_52 (R : _root_.Matrix (Fin 52) (Fin 52) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 52 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 52, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((722794 : ℝ) / 100000) * (∏ i : Fin 52, R i i ^ 2) ^ ((1 : ℝ) / 52) :=
  checkZubCertI_sound_split zubCert_52 zubP_52 zubQ_52 722794 100000
    zubPQ_ok_52 zubPlen_ok_52 zubMeta_ok_52 zubWP_ok_52 zubWQR_ok_52 zubWQL_ok_52 zubBins_ok_52
    zubExtra_ok_52 zubCaps_ok_52 R hupper hdiag

end HermiteSVP.Bkz.JointDZData52
