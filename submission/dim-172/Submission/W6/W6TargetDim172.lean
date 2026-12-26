import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim172

/-!
# Wave-9 v4 (`44 / 88 / 101 / 125 / 158`, `T = 200`, Direct4 + Slack-Collapsed `TOP158` `W9CutTree` + Telescoped `HKZ_TAIL/DROP`) `dim-172` Global `#1` Target (`gamma = 5459915/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim172

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.MathBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim172

def cfg172 : W6Config :=
  { maxDim := 172, b0 := 44, b1 := 101, b2 := 125, beta := 158, tours := 200, tInner := 25 }

def gammaNum172 : Nat := 5459915
def gammaDen172 : Nat := 1000000

def cycleBound172 : Nat := w6TotalCycles cfg172 172

def spaceBound172 : Nat :=
  fixedSpaceBits 172 172 (w6Image cfg172) gammaNum172 gammaDen172 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound172_le : cycleBound172 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound172 MAX_CYCLES = true)

private theorem cycleBound172_pos : 0 < cycleBound172 := by
  unfold cycleBound172 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim172 : W6SpaceOk 172 cfg172 spaceBound172 gammaNum172 gammaDen172 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg172 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound172 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim172 :
    RiscvPrefixCertificate 172 (w6Image cfg172) cycleBound172 spaceBound172 gammaNum172 gammaDen172 :=
  w6_prefix_certificate cfg172
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound172_pos)
    (hW_max := cycleBound172_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim172)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim172_all_k)

#print axioms cert_w6_dim172

end HermiteSVP.W6.TargetDim172
