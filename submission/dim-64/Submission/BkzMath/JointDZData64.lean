import Submission.BkzMath.JointDZData64Base
import Submission.BkzMath.JointDZData64S0
import Submission.BkzMath.JointDZData64S1
import Submission.BkzMath.JointDZData64S2
import Submission.BkzMath.JointDZData64S3
import Submission.BkzMath.JointDZData64S4
import Submission.BkzMath.JointDZData64S5

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

private theorem jdzBins_ok_64 : ∀ b, b < jdzCert_64.gamNums.length →
    ∃ binLo binHi binDen, checkJointDZBinSlimI jdzCert_64 jdzP_64 b binLo binHi binDen = true := by
  intro b hb
  match b with
  | 0 => exact ⟨4000, 4001, 80, jdzBin_ok_64_0⟩
  | 1 => exact ⟨4001, 4002, 80, jdzBin_ok_64_1⟩
  | 2 => exact ⟨4002, 4003, 80, jdzBin_ok_64_2⟩
  | 3 => exact ⟨4003, 4004, 80, jdzBin_ok_64_3⟩
  | 4 => exact ⟨2002, 2003, 40, jdzBin_ok_64_4⟩
  | 5 => exact ⟨2003, 2004, 40, jdzBin_ok_64_5⟩
  | 6 => exact ⟨2004, 2005, 40, jdzBin_ok_64_6⟩
  | 7 => exact ⟨2005, 2006, 40, jdzBin_ok_64_7⟩
  | 8 => exact ⟨2006, 2007, 40, jdzBin_ok_64_8⟩
  | 9 => exact ⟨2007, 2008, 40, jdzBin_ok_64_9⟩
  | 10 => exact ⟨251, 255, 5, jdzBin_ok_64_10⟩
  | 11 => exact ⟨51, 54, 1, jdzBin_ok_64_11⟩
  | 12 => exact ⟨54, 58, 1, jdzBin_ok_64_12⟩
  | 13 => exact ⟨58, 62, 1, jdzBin_ok_64_13⟩
  | 14 => exact ⟨62, 66, 1, jdzBin_ok_64_14⟩
  | 15 => exact ⟨66, 70, 1, jdzBin_ok_64_15⟩
  | 16 => exact ⟨70, 74, 1, jdzBin_ok_64_16⟩
  | 17 => exact ⟨74, 78, 1, jdzBin_ok_64_17⟩
  | 18 => exact ⟨78, 82, 1, jdzBin_ok_64_18⟩
  | 19 => exact ⟨82, 86, 1, jdzBin_ok_64_19⟩
  | 20 => exact ⟨86, 90, 1, jdzBin_ok_64_20⟩
  | 21 => exact ⟨90, 95, 1, jdzBin_ok_64_21⟩
  | 22 => exact ⟨95, 100, 1, jdzBin_ok_64_22⟩
  | 23 => exact ⟨100, 101, 1, jdzBin_ok_64_23⟩
  | 24 => exact ⟨101, 102, 1, jdzBin_ok_64_24⟩
  | 25 => exact ⟨102, 103, 1, jdzBin_ok_64_25⟩
  | 26 => exact ⟨103, 104, 1, jdzBin_ok_64_26⟩
  | 27 => exact ⟨104, 105, 1, jdzBin_ok_64_27⟩
  | 28 => exact ⟨105, 106, 1, jdzBin_ok_64_28⟩
  | 29 => exact ⟨106, 107, 1, jdzBin_ok_64_29⟩
  | 30 => exact ⟨107, 108, 1, jdzBin_ok_64_30⟩
  | 31 => exact ⟨108, 109, 1, jdzBin_ok_64_31⟩
  | 32 => exact ⟨109, 110, 1, jdzBin_ok_64_32⟩
  | 33 => exact ⟨110, 111, 1, jdzBin_ok_64_33⟩
  | 34 => exact ⟨111, 112, 1, jdzBin_ok_64_34⟩
  | 35 => exact ⟨112, 113, 1, jdzBin_ok_64_35⟩
  | 36 => exact ⟨226, 227, 2, jdzBin_ok_64_36⟩
  | 37 => exact ⟨227, 228, 2, jdzBin_ok_64_37⟩
  | _ + 38 => simp [jdzCert_64] at hb

private theorem jdzShort_ok_64 : ∀ j, j < jdzCert_64.J → checkJointDZShortCapSlimI jdzCert_64 j = true := by
  intro j hj
  match j with
  | 0 => exact jdzShort_ok_64_0
  | 1 => exact jdzShort_ok_64_1
  | 2 => exact jdzShort_ok_64_2
  | 3 => exact jdzShort_ok_64_3
  | 4 => exact jdzShort_ok_64_4
  | 5 => exact jdzShort_ok_64_5
  | 6 => exact jdzShort_ok_64_6
  | 7 => exact jdzShort_ok_64_7
  | 8 => exact jdzShort_ok_64_8
  | 9 => exact jdzShort_ok_64_9
  | 10 => exact jdzShort_ok_64_10
  | 11 => exact jdzShort_ok_64_11
  | 12 => exact jdzShort_ok_64_12
  | 13 => exact jdzShort_ok_64_13
  | 14 => exact jdzShort_ok_64_14
  | 15 => exact jdzShort_ok_64_15
  | 16 => exact jdzShort_ok_64_16
  | 17 => exact jdzShort_ok_64_17
  | 18 => exact jdzShort_ok_64_18
  | 19 => exact jdzShort_ok_64_19
  | 20 => exact jdzShort_ok_64_20
  | 21 => exact jdzShort_ok_64_21
  | 22 => exact jdzShort_ok_64_22
  | _ + 23 => simp [jdzCert_64] at hj

theorem jdzBound_64
    (R : _root_.Matrix (Fin 64) (Fin 64) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 64, 0 < R i i) :
    ∃ v : Fin 64 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 64, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((8589636 : ℝ) / (1000000 : ℝ)) * (∏ i : Fin 64, R i i ^ 2) ^ ((1 : ℝ) / (64 : ℝ)) :=
  checkJointDZCertSlimReducedI_sound jdzCert_64 jdzP_64 jdzQ_64 8589636 1000000 114 1
    jdzLag_64 jdzPlen_64 jdzMeta_64 jdzTauM_64 jdzWP_ok_64 jdzWQR_ok_64 jdzWQL_ok_64 jdzBins_ok_64 jdzShort_ok_64
    R hupper hdiag

end HermiteSVP.Bkz.JointDZData64
