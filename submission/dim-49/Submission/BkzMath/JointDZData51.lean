import Submission.BkzMath.JointDZData51T0_0
import Submission.BkzMath.JointDZData51T0_1
import Submission.BkzMath.JointDZData51T0_2

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

private theorem zubBins_ok_51 : ∀ b, b < zubCert_51.gamNums.length → checkZubBinI zubCert_51 zubP_51 b = true := by
  intro b hb
  match b with
  | 0 => exact zubBin_ok_51_0
  | 1 => exact zubBin_ok_51_1
  | 2 => exact zubBin_ok_51_2
  | 3 => exact zubBin_ok_51_3
  | 4 => exact zubBin_ok_51_4
  | 5 => exact zubBin_ok_51_5
  | 6 => exact zubBin_ok_51_6
  | 7 => exact zubBin_ok_51_7
  | 8 => exact zubBin_ok_51_8
  | 9 => exact zubBin_ok_51_9
  | 10 => exact zubBin_ok_51_10
  | 11 => exact zubBin_ok_51_11
  | 12 => exact zubBin_ok_51_12
  | 13 => exact zubBin_ok_51_13
  | 14 => exact zubBin_ok_51_14
  | 15 => exact zubBin_ok_51_15
  | 16 => exact zubBin_ok_51_16
  | 17 => exact zubBin_ok_51_17
  | 18 => exact zubBin_ok_51_18
  | 19 => exact zubBin_ok_51_19
  | 20 => exact zubBin_ok_51_20
  | 21 => exact zubBin_ok_51_21
  | 22 => exact zubBin_ok_51_22
  | 23 => exact zubBin_ok_51_23
  | 24 => exact zubBin_ok_51_24
  | 25 => exact zubBin_ok_51_25
  | 26 => exact zubBin_ok_51_26
  | 27 => exact zubBin_ok_51_27
  | 28 => exact zubBin_ok_51_28
  | 29 => exact zubBin_ok_51_29
  | 30 => exact zubBin_ok_51_30
  | 31 => exact zubBin_ok_51_31
  | 32 => exact zubBin_ok_51_32
  | 33 => exact zubBin_ok_51_33
  | 34 => exact zubBin_ok_51_34
  | 35 => exact zubBin_ok_51_35
  | 36 => exact zubBin_ok_51_36
  | 37 => exact zubBin_ok_51_37
  | 38 => exact zubBin_ok_51_38
  | 39 => exact zubBin_ok_51_39
  | 40 => exact zubBin_ok_51_40
  | 41 => exact zubBin_ok_51_41
  | 42 => exact zubBin_ok_51_42
  | 43 => exact zubBin_ok_51_43
  | 44 => exact zubBin_ok_51_44
  | 45 => exact zubBin_ok_51_45
  | 46 => exact zubBin_ok_51_46
  | 47 => exact zubBin_ok_51_47
  | 48 => exact zubBin_ok_51_48
  | 49 => exact zubBin_ok_51_49
  | 50 => exact zubBin_ok_51_50
  | 51 => exact zubBin_ok_51_51
  | 52 => exact zubBin_ok_51_52
  | 53 => exact zubBin_ok_51_53
  | 54 => exact zubBin_ok_51_54
  | _ + 55 => simp [zubCert_51] at hb

theorem zubBound_51 (R : _root_.Matrix (Fin 51) (Fin 51) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    ∃ v : Fin 51 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 51, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((711054 : ℝ) / 100000) * (∏ i : Fin 51, R i i ^ 2) ^ ((1 : ℝ) / 51) :=
  checkZubCertI_sound_split zubCert_51 zubP_51 zubQ_51 711054 100000
    zubPQ_ok_51 zubPlen_ok_51 zubMeta_ok_51 zubWP_ok_51 zubWQR_ok_51 zubWQL_ok_51 zubBins_ok_51
    zubExtra_ok_51 zubCaps_ok_51 R hupper hdiag

end HermiteSVP.Bkz.JointDZData51
