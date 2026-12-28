import Submission.BkzMath.ZubrilinaData9HighLagP
import Submission.BkzMath.ZubrilinaData9HighLagQ
import Submission.BkzMath.ZubrilinaData9HighMeta
import Submission.BkzMath.ZubrilinaData9HighTailP
import Submission.BkzMath.ZubrilinaData9HighTailQ
import Submission.BkzMath.ZubrilinaData9HighBin0
import Submission.BkzMath.ZubrilinaData9HighSignP0
import Submission.BkzMath.ZubrilinaData9HighSignQ0
import Submission.BkzMath.ZubrilinaData9HighSignQ1
import Submission.BkzMath.ZubrilinaData9HighSignQ2

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData9High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

private theorem allBin : ∀ b, b < 15 → binOK b := by
  intro b hb
  match b with
  | 0 => exact checkBin_0
  | 1 => exact checkBin_1
  | 2 => exact checkBin_2
  | 3 => exact checkBin_3
  | 4 => exact checkBin_4
  | 5 => exact checkBin_5
  | 6 => exact checkBin_6
  | 7 => exact checkBin_7
  | 8 => exact checkBin_8
  | 9 => exact checkBin_9
  | 10 => exact checkBin_10
  | 11 => exact checkBin_11
  | 12 => exact checkBin_12
  | 13 => exact checkBin_13
  | 14 => exact checkBin_14
  | _ + 15 => omega

private theorem allSignP : ∀ b, b < 13 → signOK (polyScaleI (-1) radialP) pEdges b := by
  intro b hb
  match b with
  | 0 => exact checkSignP_0
  | 1 => exact checkSignP_1
  | 2 => exact checkSignP_2
  | 3 => exact checkSignP_3
  | 4 => exact checkSignP_4
  | 5 => exact checkSignP_5
  | 6 => exact checkSignP_6
  | 7 => exact checkSignP_7
  | 8 => exact checkSignP_8
  | 9 => exact checkSignP_9
  | 10 => exact checkSignP_10
  | 11 => exact checkSignP_11
  | 12 => exact checkSignP_12
  | _ + 13 => omega

private theorem allSignQ : ∀ b, b < 67 → signOK radialQ qEdges b := by
  intro b hb
  match b with
  | 0 => exact checkSignQ_0
  | 1 => exact checkSignQ_1
  | 2 => exact checkSignQ_2
  | 3 => exact checkSignQ_3
  | 4 => exact checkSignQ_4
  | 5 => exact checkSignQ_5
  | 6 => exact checkSignQ_6
  | 7 => exact checkSignQ_7
  | 8 => exact checkSignQ_8
  | 9 => exact checkSignQ_9
  | 10 => exact checkSignQ_10
  | 11 => exact checkSignQ_11
  | 12 => exact checkSignQ_12
  | 13 => exact checkSignQ_13
  | 14 => exact checkSignQ_14
  | 15 => exact checkSignQ_15
  | 16 => exact checkSignQ_16
  | 17 => exact checkSignQ_17
  | 18 => exact checkSignQ_18
  | 19 => exact checkSignQ_19
  | 20 => exact checkSignQ_20
  | 21 => exact checkSignQ_21
  | 22 => exact checkSignQ_22
  | 23 => exact checkSignQ_23
  | 24 => exact checkSignQ_24
  | 25 => exact checkSignQ_25
  | 26 => exact checkSignQ_26
  | 27 => exact checkSignQ_27
  | 28 => exact checkSignQ_28
  | 29 => exact checkSignQ_29
  | 30 => exact checkSignQ_30
  | 31 => exact checkSignQ_31
  | 32 => exact checkSignQ_32
  | 33 => exact checkSignQ_33
  | 34 => exact checkSignQ_34
  | 35 => exact checkSignQ_35
  | 36 => exact checkSignQ_36
  | 37 => exact checkSignQ_37
  | 38 => exact checkSignQ_38
  | 39 => exact checkSignQ_39
  | 40 => exact checkSignQ_40
  | 41 => exact checkSignQ_41
  | 42 => exact checkSignQ_42
  | 43 => exact checkSignQ_43
  | 44 => exact checkSignQ_44
  | 45 => exact checkSignQ_45
  | 46 => exact checkSignQ_46
  | 47 => exact checkSignQ_47
  | 48 => exact checkSignQ_48
  | 49 => exact checkSignQ_49
  | 50 => exact checkSignQ_50
  | 51 => exact checkSignQ_51
  | 52 => exact checkSignQ_52
  | 53 => exact checkSignQ_53
  | 54 => exact checkSignQ_54
  | 55 => exact checkSignQ_55
  | 56 => exact checkSignQ_56
  | 57 => exact checkSignQ_57
  | 58 => exact checkSignQ_58
  | 59 => exact checkSignQ_59
  | 60 => exact checkSignQ_60
  | 61 => exact checkSignQ_61
  | 62 => exact checkSignQ_62
  | 63 => exact checkSignQ_63
  | 64 => exact checkSignQ_64
  | 65 => exact checkSignQ_65
  | 66 => exact checkSignQ_66
  | _ + 67 => omega

private theorem pSign (u : ℝ) (hu : ((radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0 : Nat) : ℝ) /
    ((radialCert.tau0Den * radialCert.eDen : Nat) : ℝ) ≤ u) : polyEvalR radialP u ≤ 0 := by
  have hv : 0 ≤ polyEvalR (polyScaleI (-1) radialP) u := by
    by_cases h : u ≤ 700
    · apply packedCover_nonneg _ pEdges signDen 13 (by decide) allSignP u
      · have heq : (pEdges.getD 0 0 : ℝ) / signDen =
            ((radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0 : Nat) : ℝ) /
            ((radialCert.tau0Den * radialCert.eDen : Nat) : ℝ) := by norm_num [pEdges, signDen, radialCert]
        rwa [heq]
      · have heq : (pEdges.getD 13 0 : ℝ) / signDen = 700 := by norm_num [pEdges, signDen]
        rwa [heq]
      · decide
    · exact packedTail_nonneg _ 700 (by decide) tailP u (by norm_num; exact le_of_lt (lt_of_not_ge h))
  rw [polyEvalR_scale] at hv
  norm_num at hv
  linarith

private theorem qSign (u : ℝ) (hu : 0 ≤ u) : 0 ≤ polyEvalR radialQ u := by
  by_cases h : u ≤ 700
  · apply packedCover_nonneg _ qEdges signDen 67 (by decide) allSignQ u
    · have heq : (qEdges.getD 0 0 : ℝ) / signDen = 0 := by norm_num [qEdges, signDen]
      rwa [heq]
    · have heq : (qEdges.getD 67 0 : ℝ) / signDen = 700 := by norm_num [qEdges, signDen]
      rwa [heq]
    · decide
  · exact packedTail_nonneg _ 700 (by decide) tailQ u (by norm_num; exact le_of_lt (lt_of_not_ge h))

theorem zubBound_9
    (R : _root_.Matrix (Fin 9) (Fin 9) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 9, 0 < R i i) :
    ∃ v : Fin 9 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 9, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((2106881792 : ℝ) / (1000000000 : ℝ)) * (∏ i : Fin 9, R i i ^ 2) ^ ((1 : ℝ) / (9 : ℝ)) :=
  checkPackedCert_sound radialCert radialP radialQ 2106881792 1000000000
    radialP_eq radialQ_eq radialMeta_ok pSign qSign (fun b hb => allBin b hb) R hupper hdiag

#print axioms zubBound_9

end HermiteSVP.Bkz.ZubrilinaData9High
