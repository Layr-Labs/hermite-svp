import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim78

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 126`, `T = 2`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-78` Global `#1` Target (`gamma = 3186715/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim78

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim78

def cfg78 : W6Config :=
  { maxDim := 160, b0 := 44, b1 := 101, b2 := 125, beta := 126, tours := 2, tInner := 25 }

def gammaNum78 : Nat := 3186715
def gammaDen78 : Nat := 1000000

def cycleBound78 : Nat := w6TotalCycles cfg78 78

def spaceBound78 : Nat :=
  fixedSpaceBits 78 78 (w6Image cfg78) gammaNum78 gammaDen78 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound78_le : cycleBound78 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound78 MAX_CYCLES = true)

private theorem cycleBound78_pos : 0 < cycleBound78 := by
  unfold cycleBound78 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim78 : W6SpaceOk 78 cfg78 spaceBound78 gammaNum78 gammaDen78 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg78 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound78 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim78 :
    RiscvPrefixCertificate 78 (w6Image cfg78) cycleBound78 spaceBound78 gammaNum78 gammaDen78 :=
  w6_prefix_certificate cfg78
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound78_pos)
    (hW_max := cycleBound78_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim78)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim78_all_k)

#print axioms cert_w6_dim78

end HermiteSVP.W6.TargetDim78
