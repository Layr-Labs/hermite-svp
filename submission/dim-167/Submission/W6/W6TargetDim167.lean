import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim167

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-167` Global `#1` Target (`gamma = 5089588/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim167

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim167

def cfg167 : W6Config :=
  { maxDim := 167, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum167 : Nat := 5089588
def gammaDen167 : Nat := 1000000

def cycleBound167 : Nat := w6TotalCycles cfg167 167

def spaceBound167 : Nat :=
  fixedSpaceBits 167 167 (w6Image cfg167) gammaNum167 gammaDen167 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound167_le : cycleBound167 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound167 MAX_CYCLES = true)

private theorem cycleBound167_pos : 0 < cycleBound167 := by
  unfold cycleBound167 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim167 : W6SpaceOk 167 cfg167 spaceBound167 gammaNum167 gammaDen167 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg167 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound167 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim167 :
    RiscvPrefixCertificate 167 (w6Image cfg167) cycleBound167 spaceBound167 gammaNum167 gammaDen167 :=
  w6_prefix_certificate cfg167
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound167_pos)
    (hW_max := cycleBound167_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim167)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim167_all_k)

#print axioms cert_w6_dim167

end HermiteSVP.W6.TargetDim167
