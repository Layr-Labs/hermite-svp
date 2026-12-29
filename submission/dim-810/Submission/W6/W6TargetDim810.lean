import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim810

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 87`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-810` Global `#1` Target (`gamma = 14510492/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim810

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim810

def cfg810 : W6Config :=
  { maxDim := 810, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 87, tInner := 25 }

def gammaNum810 : Nat := 14510492
def gammaDen810 : Nat := 10000

def cycleBound810 : Nat := w6TotalCycles cfg810 810

def spaceBound810 : Nat :=
  fixedSpaceBits 810 810 (w6Image cfg810) gammaNum810 gammaDen810 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound810_le : cycleBound810 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound810 MAX_CYCLES = true)

private theorem cycleBound810_pos : 0 < cycleBound810 := by
  unfold cycleBound810 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim810 : W6SpaceOk 810 cfg810 spaceBound810 gammaNum810 gammaDen810 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg810 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound810 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum810 gammaDen810
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim810 :
    RiscvPrefixCertificate 810 (w6Image cfg810) cycleBound810 spaceBound810 gammaNum810 gammaDen810 :=
  w6_prefix_certificate cfg810
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound810_pos)
    (hW_max := cycleBound810_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim810)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim810_all_k)

#print axioms cert_w6_dim810

end HermiteSVP.W6.TargetDim810
