import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim177

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-177` Global `#1` Target (`gamma = 5819752/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim177

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim177

def cfg177 : W6Config :=
  { maxDim := 177, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum177 : Nat := 5819752
def gammaDen177 : Nat := 1000000

def cycleBound177 : Nat := w6TotalCycles cfg177 177

def spaceBound177 : Nat :=
  fixedSpaceBits 177 177 (w6Image cfg177) gammaNum177 gammaDen177 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound177_le : cycleBound177 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound177 MAX_CYCLES = true)

private theorem cycleBound177_pos : 0 < cycleBound177 := by
  unfold cycleBound177 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim177 : W6SpaceOk 177 cfg177 spaceBound177 gammaNum177 gammaDen177 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg177 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound177 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim177 :
    RiscvPrefixCertificate 177 (w6Image cfg177) cycleBound177 spaceBound177 gammaNum177 gammaDen177 :=
  w6_prefix_certificate cfg177
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound177_pos)
    (hW_max := cycleBound177_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim177)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim177_all_k)

#print axioms cert_w6_dim177

end HermiteSVP.W6.TargetDim177
