import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim217

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-217` Global `#1` Target (`gamma = 8661400/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim217

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim217

def cfg217 : W6Config :=
  { maxDim := 217, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum217 : Nat := 8661400
def gammaDen217 : Nat := 1000000

def cycleBound217 : Nat := w6TotalCycles cfg217 217

def spaceBound217 : Nat :=
  fixedSpaceBits 217 217 (w6Image cfg217) gammaNum217 gammaDen217 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound217_le : cycleBound217 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound217 MAX_CYCLES = true)

private theorem cycleBound217_pos : 0 < cycleBound217 := by
  unfold cycleBound217 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim217 : W6SpaceOk 217 cfg217 spaceBound217 gammaNum217 gammaDen217 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg217 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound217 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim217 :
    RiscvPrefixCertificate 217 (w6Image cfg217) cycleBound217 spaceBound217 gammaNum217 gammaDen217 :=
  w6_prefix_certificate cfg217
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound217_pos)
    (hW_max := cycleBound217_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim217)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim217_all_k)

#print axioms cert_w6_dim217

end HermiteSVP.W6.TargetDim217
