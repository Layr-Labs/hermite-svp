import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim846

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 82`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-846` Global `#1` Target (`gamma = 20007918/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim846

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim846

def cfg846 : W6Config :=
  { maxDim := 846, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 82, tInner := 25 }

def gammaNum846 : Nat := 20007918
def gammaDen846 : Nat := 10000

def cycleBound846 : Nat := w6TotalCycles cfg846 846

def spaceBound846 : Nat :=
  fixedSpaceBits 846 846 (w6Image cfg846) gammaNum846 gammaDen846 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound846_le : cycleBound846 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound846 MAX_CYCLES = true)

private theorem cycleBound846_pos : 0 < cycleBound846 := by
  unfold cycleBound846 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim846 : W6SpaceOk 846 cfg846 spaceBound846 gammaNum846 gammaDen846 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg846 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound846 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum846 gammaDen846
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim846 :
    RiscvPrefixCertificate 846 (w6Image cfg846) cycleBound846 spaceBound846 gammaNum846 gammaDen846 :=
  w6_prefix_certificate cfg846
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound846_pos)
    (hW_max := cycleBound846_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim846)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim846_all_k)

#print axioms cert_w6_dim846

end HermiteSVP.W6.TargetDim846
