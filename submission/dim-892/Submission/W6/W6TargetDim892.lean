import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim892

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 77`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-892` Global `#1` Target (`gamma = 30171220/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim892

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim892

def cfg892 : W6Config :=
  { maxDim := 892, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 77, tInner := 25 }

def gammaNum892 : Nat := 30171220
def gammaDen892 : Nat := 10000

def cycleBound892 : Nat := w6TotalCycles cfg892 892

def spaceBound892 : Nat :=
  fixedSpaceBits 892 892 (w6Image cfg892) gammaNum892 gammaDen892 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound892_le : cycleBound892 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound892 MAX_CYCLES = true)

private theorem cycleBound892_pos : 0 < cycleBound892 := by
  unfold cycleBound892 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim892 : W6SpaceOk 892 cfg892 spaceBound892 gammaNum892 gammaDen892 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg892 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound892 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum892 gammaDen892
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim892 :
    RiscvPrefixCertificate 892 (w6Image cfg892) cycleBound892 spaceBound892 gammaNum892 gammaDen892 :=
  w6_prefix_certificate cfg892
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound892_pos)
    (hW_max := cycleBound892_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim892)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim892_all_k)

#print axioms cert_w6_dim892

end HermiteSVP.W6.TargetDim892
