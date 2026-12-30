import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim917

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 75`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-917` Global `#1` Target (`gamma = 37725305/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim917

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim917

def cfg917 : W6Config :=
  { maxDim := 917, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 75, tInner := 25 }

def gammaNum917 : Nat := 37725305
def gammaDen917 : Nat := 10000

def cycleBound917 : Nat := w6TotalCycles cfg917 917

def spaceBound917 : Nat :=
  fixedSpaceBits 917 917 (w6Image cfg917) gammaNum917 gammaDen917 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound917_le : cycleBound917 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound917 MAX_CYCLES = true)

private theorem cycleBound917_pos : 0 < cycleBound917 := by
  unfold cycleBound917 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim917 : W6SpaceOk 917 cfg917 spaceBound917 gammaNum917 gammaDen917 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg917 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound917 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum917 gammaDen917
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim917 :
    RiscvPrefixCertificate 917 (w6Image cfg917) cycleBound917 spaceBound917 gammaNum917 gammaDen917 :=
  w6_prefix_certificate cfg917
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound917_pos)
    (hW_max := cycleBound917_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim917)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim917_all_k)

#print axioms cert_w6_dim917

end HermiteSVP.W6.TargetDim917
