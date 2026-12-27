import Submission.BkzMath.JointDZData62Base
import Submission.BkzMath.JointDZData62S0
import Submission.BkzMath.JointDZData62S1
import Submission.BkzMath.JointDZData62S2
import Submission.BkzMath.JointDZData62S3
import Submission.BkzMath.JointDZData62S4
import Submission.BkzMath.JointDZData62S5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

private theorem jdzBins_ok_62 : ∀ b, b < jdzCert_62.gamNums.length →
    ∃ binLo binHi binDen, checkJointDZBinSlimI jdzCert_62 jdzP_62 b binLo binHi binDen = true := by
  intro b hb
  match b with
  | 0 => exact ⟨4000, 4001, 80, jdzBin_ok_62_0⟩
  | 1 => exact ⟨4001, 4002, 80, jdzBin_ok_62_1⟩
  | 2 => exact ⟨4002, 4003, 80, jdzBin_ok_62_2⟩
  | 3 => exact ⟨4003, 4004, 80, jdzBin_ok_62_3⟩
  | 4 => exact ⟨2002, 2003, 40, jdzBin_ok_62_4⟩
  | 5 => exact ⟨2003, 2004, 40, jdzBin_ok_62_5⟩
  | 6 => exact ⟨2004, 2005, 40, jdzBin_ok_62_6⟩
  | 7 => exact ⟨2005, 2006, 40, jdzBin_ok_62_7⟩
  | 8 => exact ⟨2006, 2007, 40, jdzBin_ok_62_8⟩
  | 9 => exact ⟨2007, 2008, 40, jdzBin_ok_62_9⟩
  | 10 => exact ⟨251, 255, 5, jdzBin_ok_62_10⟩
  | 11 => exact ⟨51, 54, 1, jdzBin_ok_62_11⟩
  | 12 => exact ⟨54, 58, 1, jdzBin_ok_62_12⟩
  | 13 => exact ⟨58, 62, 1, jdzBin_ok_62_13⟩
  | 14 => exact ⟨62, 66, 1, jdzBin_ok_62_14⟩
  | 15 => exact ⟨66, 70, 1, jdzBin_ok_62_15⟩
  | 16 => exact ⟨70, 74, 1, jdzBin_ok_62_16⟩
  | 17 => exact ⟨74, 78, 1, jdzBin_ok_62_17⟩
  | 18 => exact ⟨78, 82, 1, jdzBin_ok_62_18⟩
  | 19 => exact ⟨82, 86, 1, jdzBin_ok_62_19⟩
  | 20 => exact ⟨86, 90, 1, jdzBin_ok_62_20⟩
  | 21 => exact ⟨90, 95, 1, jdzBin_ok_62_21⟩
  | 22 => exact ⟨95, 100, 1, jdzBin_ok_62_22⟩
  | 23 => exact ⟨100, 101, 1, jdzBin_ok_62_23⟩
  | 24 => exact ⟨101, 102, 1, jdzBin_ok_62_24⟩
  | 25 => exact ⟨102, 103, 1, jdzBin_ok_62_25⟩
  | 26 => exact ⟨103, 104, 1, jdzBin_ok_62_26⟩
  | 27 => exact ⟨104, 105, 1, jdzBin_ok_62_27⟩
  | 28 => exact ⟨105, 106, 1, jdzBin_ok_62_28⟩
  | 29 => exact ⟨106, 107, 1, jdzBin_ok_62_29⟩
  | 30 => exact ⟨107, 108, 1, jdzBin_ok_62_30⟩
  | 31 => exact ⟨108, 109, 1, jdzBin_ok_62_31⟩
  | 32 => exact ⟨109, 110, 1, jdzBin_ok_62_32⟩
  | 33 => exact ⟨110, 111, 1, jdzBin_ok_62_33⟩
  | 34 => exact ⟨111, 112, 1, jdzBin_ok_62_34⟩
  | 35 => exact ⟨112, 113, 1, jdzBin_ok_62_35⟩
  | 36 => exact ⟨226, 227, 2, jdzBin_ok_62_36⟩
  | 37 => exact ⟨227, 228, 2, jdzBin_ok_62_37⟩
  | _ + 38 => simp [jdzCert_62] at hb

private theorem jdzShort_ok_62 : ∀ j, j < jdzCert_62.J → checkJointDZShortCapSlimI jdzCert_62 j = true := by
  intro j hj
  match j with
  | 0 => exact jdzShort_ok_62_0
  | 1 => exact jdzShort_ok_62_1
  | 2 => exact jdzShort_ok_62_2
  | 3 => exact jdzShort_ok_62_3
  | 4 => exact jdzShort_ok_62_4
  | 5 => exact jdzShort_ok_62_5
  | 6 => exact jdzShort_ok_62_6
  | 7 => exact jdzShort_ok_62_7
  | 8 => exact jdzShort_ok_62_8
  | 9 => exact jdzShort_ok_62_9
  | 10 => exact jdzShort_ok_62_10
  | 11 => exact jdzShort_ok_62_11
  | 12 => exact jdzShort_ok_62_12
  | 13 => exact jdzShort_ok_62_13
  | 14 => exact jdzShort_ok_62_14
  | 15 => exact jdzShort_ok_62_15
  | 16 => exact jdzShort_ok_62_16
  | 17 => exact jdzShort_ok_62_17
  | 18 => exact jdzShort_ok_62_18
  | 19 => exact jdzShort_ok_62_19
  | 20 => exact jdzShort_ok_62_20
  | 21 => exact jdzShort_ok_62_21
  | 22 => exact jdzShort_ok_62_22
  | _ + 23 => simp [jdzCert_62] at hj

theorem jdzBound_62
    (R : _root_.Matrix (Fin 62) (Fin 62) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 62, 0 < R i i) :
    ∃ v : Fin 62 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 62, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((8368322 : ℝ) / (1000000 : ℝ)) * (∏ i : Fin 62, R i i ^ 2) ^ ((1 : ℝ) / (62 : ℝ)) :=
  checkJointDZCertSlimReducedI_sound jdzCert_62 jdzP_62 jdzQ_62 8368322 1000000 114 1
    jdzLag_62 jdzPlen_62 jdzMeta_62 jdzTauM_62 jdzWP_ok_62 jdzWQR_ok_62 jdzWQL_ok_62 jdzBins_ok_62 jdzShort_ok_62
    R hupper hdiag

end HermiteSVP.Bkz.JointDZData62
