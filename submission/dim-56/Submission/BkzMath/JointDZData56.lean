import Submission.BkzMath.JointDZData56Base
import Submission.BkzMath.JointDZData56S0
import Submission.BkzMath.JointDZData56S1
import Submission.BkzMath.JointDZData56S2
import Submission.BkzMath.JointDZData56S3
import Submission.BkzMath.JointDZData56S4
import Submission.BkzMath.JointDZData56S5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

private theorem jdzBins_ok_56 : ∀ b, b < jdzCert_56.gamNums.length →
    ∃ binLo binHi binDen, checkJointDZBinSlimI jdzCert_56 jdzP_56 b binLo binHi binDen = true := by
  intro b hb
  match b with
  | 0 => exact ⟨4000, 4001, 80, jdzBin_ok_56_0⟩
  | 1 => exact ⟨4001, 4002, 80, jdzBin_ok_56_1⟩
  | 2 => exact ⟨4002, 4003, 80, jdzBin_ok_56_2⟩
  | 3 => exact ⟨4003, 4004, 80, jdzBin_ok_56_3⟩
  | 4 => exact ⟨2002, 2003, 40, jdzBin_ok_56_4⟩
  | 5 => exact ⟨2003, 2004, 40, jdzBin_ok_56_5⟩
  | 6 => exact ⟨2004, 2005, 40, jdzBin_ok_56_6⟩
  | 7 => exact ⟨2005, 2006, 40, jdzBin_ok_56_7⟩
  | 8 => exact ⟨2006, 2007, 40, jdzBin_ok_56_8⟩
  | 9 => exact ⟨2007, 2008, 40, jdzBin_ok_56_9⟩
  | 10 => exact ⟨251, 255, 5, jdzBin_ok_56_10⟩
  | 11 => exact ⟨51, 54, 1, jdzBin_ok_56_11⟩
  | 12 => exact ⟨54, 58, 1, jdzBin_ok_56_12⟩
  | 13 => exact ⟨58, 62, 1, jdzBin_ok_56_13⟩
  | 14 => exact ⟨62, 66, 1, jdzBin_ok_56_14⟩
  | 15 => exact ⟨66, 70, 1, jdzBin_ok_56_15⟩
  | 16 => exact ⟨70, 74, 1, jdzBin_ok_56_16⟩
  | 17 => exact ⟨74, 78, 1, jdzBin_ok_56_17⟩
  | 18 => exact ⟨78, 82, 1, jdzBin_ok_56_18⟩
  | 19 => exact ⟨82, 86, 1, jdzBin_ok_56_19⟩
  | 20 => exact ⟨86, 90, 1, jdzBin_ok_56_20⟩
  | 21 => exact ⟨90, 95, 1, jdzBin_ok_56_21⟩
  | 22 => exact ⟨95, 100, 1, jdzBin_ok_56_22⟩
  | 23 => exact ⟨100, 101, 1, jdzBin_ok_56_23⟩
  | 24 => exact ⟨101, 102, 1, jdzBin_ok_56_24⟩
  | 25 => exact ⟨102, 103, 1, jdzBin_ok_56_25⟩
  | 26 => exact ⟨103, 104, 1, jdzBin_ok_56_26⟩
  | 27 => exact ⟨104, 105, 1, jdzBin_ok_56_27⟩
  | 28 => exact ⟨105, 106, 1, jdzBin_ok_56_28⟩
  | 29 => exact ⟨106, 107, 1, jdzBin_ok_56_29⟩
  | 30 => exact ⟨107, 108, 1, jdzBin_ok_56_30⟩
  | 31 => exact ⟨108, 109, 1, jdzBin_ok_56_31⟩
  | 32 => exact ⟨109, 110, 1, jdzBin_ok_56_32⟩
  | 33 => exact ⟨110, 111, 1, jdzBin_ok_56_33⟩
  | 34 => exact ⟨111, 112, 1, jdzBin_ok_56_34⟩
  | 35 => exact ⟨112, 113, 1, jdzBin_ok_56_35⟩
  | 36 => exact ⟨113, 114, 1, jdzBin_ok_56_36⟩
  | 37 => exact ⟨228, 229, 2, jdzBin_ok_56_37⟩
  | 38 => exact ⟨229, 230, 2, jdzBin_ok_56_38⟩
  | _ + 39 => simp [jdzCert_56] at hb

private theorem jdzShort_ok_56 : ∀ j, j < jdzCert_56.J → checkJointDZShortCapSlimI jdzCert_56 j = true := by
  intro j hj
  match j with
  | 0 => exact jdzShort_ok_56_0
  | 1 => exact jdzShort_ok_56_1
  | 2 => exact jdzShort_ok_56_2
  | 3 => exact jdzShort_ok_56_3
  | 4 => exact jdzShort_ok_56_4
  | 5 => exact jdzShort_ok_56_5
  | 6 => exact jdzShort_ok_56_6
  | 7 => exact jdzShort_ok_56_7
  | 8 => exact jdzShort_ok_56_8
  | 9 => exact jdzShort_ok_56_9
  | 10 => exact jdzShort_ok_56_10
  | 11 => exact jdzShort_ok_56_11
  | 12 => exact jdzShort_ok_56_12
  | 13 => exact jdzShort_ok_56_13
  | 14 => exact jdzShort_ok_56_14
  | 15 => exact jdzShort_ok_56_15
  | 16 => exact jdzShort_ok_56_16
  | 17 => exact jdzShort_ok_56_17
  | 18 => exact jdzShort_ok_56_18
  | 19 => exact jdzShort_ok_56_19
  | 20 => exact jdzShort_ok_56_20
  | 21 => exact jdzShort_ok_56_21
  | 22 => exact jdzShort_ok_56_22
  | _ + 23 => simp [jdzCert_56] at hj

theorem jdzBound_56
    (R : _root_.Matrix (Fin 56) (Fin 56) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 56, 0 < R i i) :
    ∃ v : Fin 56 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 56, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((7692036 : ℝ) / (1000000 : ℝ)) * (∏ i : Fin 56, R i i ^ 2) ^ ((1 : ℝ) / (56 : ℝ)) :=
  checkJointDZCertSlimReducedI_sound jdzCert_56 jdzP_56 jdzQ_56 7692036 1000000 115 1
    jdzLag_56 jdzPlen_56 jdzMeta_56 jdzTauM_56 jdzWP_ok_56 jdzWQR_ok_56 jdzWQL_ok_56 jdzBins_ok_56 jdzShort_ok_56
    R hupper hdiag

end HermiteSVP.Bkz.JointDZData56
