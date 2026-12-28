import Submission.BkzMath.JointPackedData30P
import Submission.BkzMath.JointPackedData30Q
import Submission.BkzMath.JointPackedData30Meta
import Submission.BkzMath.JointPackedData30Global
import Submission.BkzMath.JointPackedData30Bins0
import Submission.BkzMath.JointPackedData30Bins1
import Submission.BkzMath.JointPackedData30Bins2
import Submission.BkzMath.JointPackedData30Bins3
import Submission.BkzMath.JointPackedData30Bins4
import Submission.BkzMath.JointPackedData30Bins5
import Submission.BkzMath.JointPackedData30Bins6
import Submission.BkzMath.JointPackedData30Bins7
import Submission.BkzMath.JointPackedData30Bins8
import Submission.BkzMath.JointPackedData30Bins9
import Submission.BkzMath.JointDZ.Cap30

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData30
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
  | 20 => exact radialBin_ok_20
  | 21 => exact radialBin_ok_21
  | 22 => exact radialBin_ok_22
  | 23 => exact radialBin_ok_23
  | 24 => exact radialBin_ok_24
  | 25 => exact radialBin_ok_25
  | 26 => exact radialBin_ok_26
  | 27 => exact radialBin_ok_27
  | 28 => exact radialBin_ok_28
  | 29 => exact radialBin_ok_29
  | 30 => exact radialBin_ok_30
  | 31 => exact radialBin_ok_31
  | 32 => exact radialBin_ok_32
  | 33 => exact radialBin_ok_33
  | 34 => exact radialBin_ok_34
  | 35 => exact radialBin_ok_35
  | 36 => exact radialBin_ok_36
  | 37 => exact radialBin_ok_37
  | 38 => exact radialBin_ok_38
  | 39 => exact radialBin_ok_39
  | 40 => exact radialBin_ok_40
  | 41 => exact radialBin_ok_41
  | 42 => exact radialBin_ok_42
  | 43 => exact radialBin_ok_43
  | 44 => exact radialBin_ok_44
  | 45 => exact radialBin_ok_45
  | 46 => exact radialBin_ok_46
  | 47 => exact radialBin_ok_47
  | 48 => exact radialBin_ok_48
  | 49 => exact radialBin_ok_49
  | _ + 50 => simp [radialCert] at hb

theorem radialCaps_ok (b : Fin radialCert.deltas.length) (N : Nat) (u : Fin N → Fin radialCert.d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (radialCert.eNums.getD (b.val+1) 0 : ℝ) / radialCert.eDen)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ radialCert.caps.getD b.val 0 := by
  have h := b.isLt
  change b.val < 1 at h
  have hb : b.val = 0 := by omega
  rw [hb] at hn ⊢
  change N ≤ 805888
  apply JointDZ.D30.raw_cap N u ?_ hs
  intro i
  have hi := hn i
  change 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (12120 : ℝ) / 12000 at hi
  norm_num at hi ⊢
  exact hi

theorem zubBound_30
    (R : _root_.Matrix (Fin 30) (Fin 30) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 30, 0 < R i i) :
    ∃ v : Fin 30 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 30, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((46546487718 : ℝ) / (10000000000 : ℝ)) * (∏ i : Fin 30, R i i ^ 2) ^ ((1 : ℝ) / (30 : ℝ)) :=
  checkZubCertI_sound_split radialCert radialP radialQ 46546487718 10000000000
    radialP_eq radialQ_eq radialMeta_ok radialWP_ok radialWQR_ok radialWQL_ok radialBins_ok
    radialExtra_ok radialCaps_ok R hupper hdiag
#print axioms zubBound_30

end HermiteSVP.Bkz.JointPackedData30
