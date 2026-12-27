import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim131

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 131`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-131` Global `#1` Target (`gamma = 3997038/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim131

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim131

def cfg131 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 131, tours := 2, tInner := 25 }

def gammaNum131 : Nat := 3997038
def gammaDen131 : Nat := 1000000

def cycleBound131 : Nat := w6TotalCycles cfg131 131

def spaceBound131 : Nat :=
  fixedSpaceBits 131 131 (w6Image cfg131) gammaNum131 gammaDen131 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound131_le : cycleBound131 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound131 MAX_CYCLES = true)

private theorem cycleBound131_pos : 0 < cycleBound131 := by
  unfold cycleBound131 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim131 : W6SpaceOk 131 cfg131 spaceBound131 gammaNum131 gammaDen131 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg131 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound131 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim131 :
    RiscvPrefixCertificate 131 (w6Image cfg131) cycleBound131 spaceBound131 gammaNum131 gammaDen131 :=
  w6_prefix_certificate cfg131
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound131_pos)
    (hW_max := cycleBound131_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim131)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim131_all_k)

#print axioms cert_w6_dim131

end HermiteSVP.W6.TargetDim131
