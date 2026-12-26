import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim180

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-180` Global `#1` Target (`gamma = 6032376/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim180

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim180

def cfg180 : W6Config :=
  { maxDim := 180, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum180 : Nat := 6032376
def gammaDen180 : Nat := 1000000

def cycleBound180 : Nat := w6TotalCycles cfg180 180

def spaceBound180 : Nat :=
  fixedSpaceBits 180 180 (w6Image cfg180) gammaNum180 gammaDen180 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound180_le : cycleBound180 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound180 MAX_CYCLES = true)

private theorem cycleBound180_pos : 0 < cycleBound180 := by
  unfold cycleBound180 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim180 : W6SpaceOk 180 cfg180 spaceBound180 gammaNum180 gammaDen180 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg180 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound180 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim180 :
    RiscvPrefixCertificate 180 (w6Image cfg180) cycleBound180 spaceBound180 gammaNum180 gammaDen180 :=
  w6_prefix_certificate cfg180
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound180_pos)
    (hW_max := cycleBound180_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim180)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim180_all_k)

#print axioms cert_w6_dim180

end HermiteSVP.W6.TargetDim180
