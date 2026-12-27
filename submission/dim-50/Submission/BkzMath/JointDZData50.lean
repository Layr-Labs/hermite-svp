import Submission.BkzMath.JointDZData50Base
import Submission.BkzMath.JointDZData50S0
import Submission.BkzMath.JointDZData50S1
import Submission.BkzMath.JointDZData50S2
import Submission.BkzMath.JointDZData50S3
import Submission.BkzMath.JointDZData50S4
import Submission.BkzMath.JointDZData50S5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

private theorem jdzBins_ok_50 : ∀ b, b < jdzCert_50.gamNums.length →
    ∃ binLo binHi binDen, checkJointDZBinSlimI jdzCert_50 jdzP_50 b binLo binHi binDen = true := by
  intro b hb
  match b with
  | 0 => exact ⟨4000, 4001, 100, jdzBin_ok_50_0⟩
  | 1 => exact ⟨4001, 4002, 100, jdzBin_ok_50_1⟩
  | 2 => exact ⟨4002, 4003, 100, jdzBin_ok_50_2⟩
  | 3 => exact ⟨4003, 4004, 100, jdzBin_ok_50_3⟩
  | 4 => exact ⟨2002, 2003, 50, jdzBin_ok_50_4⟩
  | 5 => exact ⟨2003, 2004, 50, jdzBin_ok_50_5⟩
  | 6 => exact ⟨2004, 2005, 50, jdzBin_ok_50_6⟩
  | 7 => exact ⟨2005, 2006, 50, jdzBin_ok_50_7⟩
  | 8 => exact ⟨2006, 2007, 50, jdzBin_ok_50_8⟩
  | 9 => exact ⟨2007, 2008, 50, jdzBin_ok_50_9⟩
  | 10 => exact ⟨1004, 1025, 25, jdzBin_ok_50_10⟩
  | 11 => exact ⟨41, 44, 1, jdzBin_ok_50_11⟩
  | 12 => exact ⟨44, 47, 1, jdzBin_ok_50_12⟩
  | 13 => exact ⟨47, 50, 1, jdzBin_ok_50_13⟩
  | 14 => exact ⟨50, 53, 1, jdzBin_ok_50_14⟩
  | 15 => exact ⟨53, 56, 1, jdzBin_ok_50_15⟩
  | 16 => exact ⟨56, 59, 1, jdzBin_ok_50_16⟩
  | 17 => exact ⟨59, 62, 1, jdzBin_ok_50_17⟩
  | 18 => exact ⟨62, 65, 1, jdzBin_ok_50_18⟩
  | 19 => exact ⟨65, 68, 1, jdzBin_ok_50_19⟩
  | 20 => exact ⟨68, 71, 1, jdzBin_ok_50_20⟩
  | 21 => exact ⟨71, 74, 1, jdzBin_ok_50_21⟩
  | 22 => exact ⟨74, 77, 1, jdzBin_ok_50_22⟩
  | 23 => exact ⟨77, 80, 1, jdzBin_ok_50_23⟩
  | 24 => exact ⟨80, 81, 1, jdzBin_ok_50_24⟩
  | 25 => exact ⟨81, 82, 1, jdzBin_ok_50_25⟩
  | 26 => exact ⟨82, 83, 1, jdzBin_ok_50_26⟩
  | 27 => exact ⟨83, 84, 1, jdzBin_ok_50_27⟩
  | 28 => exact ⟨84, 85, 1, jdzBin_ok_50_28⟩
  | 29 => exact ⟨85, 86, 1, jdzBin_ok_50_29⟩
  | 30 => exact ⟨86, 87, 1, jdzBin_ok_50_30⟩
  | 31 => exact ⟨87, 88, 1, jdzBin_ok_50_31⟩
  | 32 => exact ⟨88, 89, 1, jdzBin_ok_50_32⟩
  | 33 => exact ⟨89, 90, 1, jdzBin_ok_50_33⟩
  | 34 => exact ⟨90, 91, 1, jdzBin_ok_50_34⟩
  | 35 => exact ⟨91, 92, 1, jdzBin_ok_50_35⟩
  | 36 => exact ⟨184, 185, 2, jdzBin_ok_50_36⟩
  | 37 => exact ⟨185, 186, 2, jdzBin_ok_50_37⟩
  | _ + 38 => simp [jdzCert_50] at hb

private theorem jdzShort_ok_50 : ∀ j, j < jdzCert_50.J → checkJointDZShortCapSlimI jdzCert_50 j = true := by
  intro j hj
  match j with
  | 0 => exact jdzShort_ok_50_0
  | 1 => exact jdzShort_ok_50_1
  | 2 => exact jdzShort_ok_50_2
  | 3 => exact jdzShort_ok_50_3
  | 4 => exact jdzShort_ok_50_4
  | 5 => exact jdzShort_ok_50_5
  | 6 => exact jdzShort_ok_50_6
  | 7 => exact jdzShort_ok_50_7
  | 8 => exact jdzShort_ok_50_8
  | 9 => exact jdzShort_ok_50_9
  | 10 => exact jdzShort_ok_50_10
  | 11 => exact jdzShort_ok_50_11
  | 12 => exact jdzShort_ok_50_12
  | 13 => exact jdzShort_ok_50_13
  | 14 => exact jdzShort_ok_50_14
  | 15 => exact jdzShort_ok_50_15
  | 16 => exact jdzShort_ok_50_16
  | 17 => exact jdzShort_ok_50_17
  | 18 => exact jdzShort_ok_50_18
  | 19 => exact jdzShort_ok_50_19
  | 20 => exact jdzShort_ok_50_20
  | 21 => exact jdzShort_ok_50_21
  | 22 => exact jdzShort_ok_50_22
  | 23 => exact jdzShort_ok_50_23
  | _ + 24 => simp [jdzCert_50] at hj

theorem jdzBound_50
    (R : _root_.Matrix (Fin 50) (Fin 50) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 50, 0 < R i i) :
    ∃ v : Fin 50 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 50, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((6995057 : ℝ) / (1000000 : ℝ)) * (∏ i : Fin 50, R i i ^ 2) ^ ((1 : ℝ) / (50 : ℝ)) :=
  checkJointDZCertSlimReducedI_sound jdzCert_50 jdzP_50 jdzQ_50 6995057 1000000 93 1
    jdzLag_50 jdzPlen_50 jdzMeta_50 jdzTauM_50 jdzWP_ok_50 jdzWQR_ok_50 jdzWQL_ok_50 jdzBins_ok_50 jdzShort_ok_50
    R hupper hdiag

end HermiteSVP.Bkz.JointDZData50
