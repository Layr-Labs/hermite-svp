import Submission.BkzMath.JointCompactData32P
import Submission.BkzMath.JointCompactData32Q
import Submission.BkzMath.JointCompactData32Meta
import Submission.BkzMath.JointCompactData32Global
import Submission.BkzMath.JointCompactData32Bins0
import Submission.BkzMath.JointCompactData32Bins1
import Submission.BkzMath.JointCompactData32Bins2
import Submission.BkzMath.JointCompactData32Bins3
import Submission.BkzMath.JointCompactData32Bins4
import Submission.BkzMath.JointCompactData32Bins5
import Submission.BkzMath.JointDZ.NewCap32_0
import Submission.BkzMath.JointDZ.NewCap32_1

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointCompactData32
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
  | _ + 26 => simp [radialCert] at hb

theorem radialCaps_ok (b : Fin radialCert.deltas.length) (N : Nat) (u : Fin N → Fin radialCert.d → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ (radialCert.eNums.getD (b.val+1) 0 : ℝ) / radialCert.eDen)
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    N ≤ radialCert.caps.getD b.val 0 := by
  have hb := b.isLt
  change b.val < 5 at hb
  have h : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 := by omega
  rcases h with h | h | h | h | h
  · rw [h] at hn ⊢
    change N ≤ 286193057
    apply JointDZ.D32NewCap1.raw_cap N u ?_ hs
    intro j
    have hi := hn j
    change 1 ≤ ∑ a, (u j a)^2 ∧ (∑ a, (u j a)^2) ≤ (16250 : ℝ) / 12000 at hi
    refine ⟨hi.1, hi.2.trans ?_⟩
    norm_num
  · rw [h] at hn ⊢
    change N ≤ 286193057
    apply JointDZ.D32NewCap1.raw_cap N u ?_ hs
    intro j
    have hi := hn j
    change 1 ≤ ∑ a, (u j a)^2 ∧ (∑ a, (u j a)^2) ≤ (16550 : ℝ) / 12000 at hi
    refine ⟨hi.1, hi.2.trans ?_⟩
    norm_num
  · rw [h] at hn ⊢
    change N ≤ 286193057
    apply JointDZ.D32NewCap1.raw_cap N u ?_ hs
    intro j
    have hi := hn j
    change 1 ≤ ∑ a, (u j a)^2 ∧ (∑ a, (u j a)^2) ≤ (16600 : ℝ) / 12000 at hi
    refine ⟨hi.1, hi.2.trans ?_⟩
    norm_num
  · rw [h] at hn ⊢
    change N ≤ 286193057
    apply JointDZ.D32NewCap1.raw_cap N u ?_ hs
    intro j
    have hi := hn j
    change 1 ≤ ∑ a, (u j a)^2 ∧ (∑ a, (u j a)^2) ≤ (16627 : ℝ) / 12000 at hi
    refine ⟨hi.1, hi.2.trans ?_⟩
    norm_num
  · rw [h] at hn ⊢
    change N ≤ 289370959
    apply JointDZ.D32NewCap0.raw_cap N u ?_ hs
    intro j
    have hi := hn j
    change 1 ≤ ∑ a, (u j a)^2 ∧ (∑ a, (u j a)^2) ≤ (16637 : ℝ) / 12000 at hi
    refine ⟨hi.1, hi.2.trans ?_⟩
    norm_num

theorem zubBound_32
    (R : _root_.Matrix (Fin 32) (Fin 32) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 32, 0 < R i i) :
    ∃ v : Fin 32 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 32, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((48861638055 : ℝ) / (10000000000 : ℝ)) * (∏ i : Fin 32, R i i ^ 2) ^ ((1 : ℝ) / (32 : ℝ)) :=
  checkZubCertI_sound_split radialCert radialP radialQ 48861638055 10000000000
    radialP_eq radialQ_eq radialMeta_ok radialWP_ok radialWQR_ok radialWQL_ok radialBins_ok
    radialExtra_ok radialCaps_ok R hupper hdiag
#print axioms zubBound_32

end HermiteSVP.Bkz.JointCompactData32
