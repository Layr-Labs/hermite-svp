import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim864

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 80`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-864` Global `#1` Target (`gamma = 23495694/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim864

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim864

def cfg864 : W6Config :=
  { maxDim := 864, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 80, tInner := 25 }

def gammaNum864 : Nat := 23495694
def gammaDen864 : Nat := 10000

def cycleBound864 : Nat := w6TotalCycles cfg864 864

def spaceBound864 : Nat :=
  fixedSpaceBits 864 864 (w6Image cfg864) gammaNum864 gammaDen864 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound864_le : cycleBound864 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound864 MAX_CYCLES = true)

private theorem cycleBound864_pos : 0 < cycleBound864 := by
  unfold cycleBound864 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim864 : W6SpaceOk 864 cfg864 spaceBound864 gammaNum864 gammaDen864 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg864 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound864 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum864 gammaDen864
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim864 :
    RiscvPrefixCertificate 864 (w6Image cfg864) cycleBound864 spaceBound864 gammaNum864 gammaDen864 :=
  w6_prefix_certificate cfg864
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound864_pos)
    (hW_max := cycleBound864_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim864)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim864_all_k)

#print axioms cert_w6_dim864

end HermiteSVP.W6.TargetDim864
