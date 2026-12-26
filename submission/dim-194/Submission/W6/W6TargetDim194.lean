import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim194

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-194` Global `#1` Target (`gamma = 7011281/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim194

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim194

def cfg194 : W6Config :=
  { maxDim := 194, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum194 : Nat := 7011281
def gammaDen194 : Nat := 1000000

def cycleBound194 : Nat := w6TotalCycles cfg194 194

def spaceBound194 : Nat :=
  fixedSpaceBits 194 194 (w6Image cfg194) gammaNum194 gammaDen194 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound194_le : cycleBound194 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound194 MAX_CYCLES = true)

private theorem cycleBound194_pos : 0 < cycleBound194 := by
  unfold cycleBound194 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim194 : W6SpaceOk 194 cfg194 spaceBound194 gammaNum194 gammaDen194 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg194 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound194 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim194 :
    RiscvPrefixCertificate 194 (w6Image cfg194) cycleBound194 spaceBound194 gammaNum194 gammaDen194 :=
  w6_prefix_certificate cfg194
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound194_pos)
    (hW_max := cycleBound194_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim194)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim194_all_k)

#print axioms cert_w6_dim194

end HermiteSVP.W6.TargetDim194
