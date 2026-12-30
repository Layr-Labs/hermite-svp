import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim963

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 70`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-963` Global `#1` Target (`gamma = 56989216/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim963

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim963

def cfg963 : W6Config :=
  { maxDim := 963, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 70, tInner := 25 }

def gammaNum963 : Nat := 56989216
def gammaDen963 : Nat := 10000

def cycleBound963 : Nat := w6TotalCycles cfg963 963

def spaceBound963 : Nat :=
  fixedSpaceBits 963 963 (w6Image cfg963) gammaNum963 gammaDen963 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound963_le : cycleBound963 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound963 MAX_CYCLES = true)

private theorem cycleBound963_pos : 0 < cycleBound963 := by
  unfold cycleBound963 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim963 : W6SpaceOk 963 cfg963 spaceBound963 gammaNum963 gammaDen963 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg963 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound963 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum963 gammaDen963
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim963 :
    RiscvPrefixCertificate 963 (w6Image cfg963) cycleBound963 spaceBound963 gammaNum963 gammaDen963 :=
  w6_prefix_certificate cfg963
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound963_pos)
    (hW_max := cycleBound963_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim963)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim963_all_k)

#print axioms cert_w6_dim963

end HermiteSVP.W6.TargetDim963
