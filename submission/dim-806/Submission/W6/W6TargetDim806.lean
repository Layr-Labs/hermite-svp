import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim806

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 87`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-806` Global `#1` Target (`gamma = 14001756/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim806

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim806

def cfg806 : W6Config :=
  { maxDim := 806, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 87, tInner := 25 }

def gammaNum806 : Nat := 14001756
def gammaDen806 : Nat := 10000

def cycleBound806 : Nat := w6TotalCycles cfg806 806

def spaceBound806 : Nat :=
  fixedSpaceBits 806 806 (w6Image cfg806) gammaNum806 gammaDen806 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound806_le : cycleBound806 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound806 MAX_CYCLES = true)

private theorem cycleBound806_pos : 0 < cycleBound806 := by
  unfold cycleBound806 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim806 : W6SpaceOk 806 cfg806 spaceBound806 gammaNum806 gammaDen806 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg806 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound806 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum806 gammaDen806
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim806 :
    RiscvPrefixCertificate 806 (w6Image cfg806) cycleBound806 spaceBound806 gammaNum806 gammaDen806 :=
  w6_prefix_certificate cfg806
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound806_pos)
    (hW_max := cycleBound806_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim806)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim806_all_k)

#print axioms cert_w6_dim806

end HermiteSVP.W6.TargetDim806
