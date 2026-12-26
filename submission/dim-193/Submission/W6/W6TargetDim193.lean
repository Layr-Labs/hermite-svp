import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim193

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-193` Global `#1` Target (`gamma = 6941476/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim193

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim193

def cfg193 : W6Config :=
  { maxDim := 193, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum193 : Nat := 6941476
def gammaDen193 : Nat := 1000000

def cycleBound193 : Nat := w6TotalCycles cfg193 193

def spaceBound193 : Nat :=
  fixedSpaceBits 193 193 (w6Image cfg193) gammaNum193 gammaDen193 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound193_le : cycleBound193 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound193 MAX_CYCLES = true)

private theorem cycleBound193_pos : 0 < cycleBound193 := by
  unfold cycleBound193 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim193 : W6SpaceOk 193 cfg193 spaceBound193 gammaNum193 gammaDen193 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg193 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound193 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim193 :
    RiscvPrefixCertificate 193 (w6Image cfg193) cycleBound193 spaceBound193 gammaNum193 gammaDen193 :=
  w6_prefix_certificate cfg193
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound193_pos)
    (hW_max := cycleBound193_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim193)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim193_all_k)

#print axioms cert_w6_dim193

end HermiteSVP.W6.TargetDim193
