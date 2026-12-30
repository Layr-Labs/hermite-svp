import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim948

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 72`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-948` Global `#1` Target (`gamma = 49796296/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim948

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim948

def cfg948 : W6Config :=
  { maxDim := 948, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 72, tInner := 25 }

def gammaNum948 : Nat := 49796296
def gammaDen948 : Nat := 10000

def cycleBound948 : Nat := w6TotalCycles cfg948 948

def spaceBound948 : Nat :=
  fixedSpaceBits 948 948 (w6Image cfg948) gammaNum948 gammaDen948 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound948_le : cycleBound948 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound948 MAX_CYCLES = true)

private theorem cycleBound948_pos : 0 < cycleBound948 := by
  unfold cycleBound948 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim948 : W6SpaceOk 948 cfg948 spaceBound948 gammaNum948 gammaDen948 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg948 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound948 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum948 gammaDen948
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim948 :
    RiscvPrefixCertificate 948 (w6Image cfg948) cycleBound948 spaceBound948 gammaNum948 gammaDen948 :=
  w6_prefix_certificate cfg948
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound948_pos)
    (hW_max := cycleBound948_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim948)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim948_all_k)

#print axioms cert_w6_dim948

end HermiteSVP.W6.TargetDim948
