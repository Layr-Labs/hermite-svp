import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim576

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 135`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-576` Global `#1` Target (`gamma = 1804316/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim576

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim576

def cfg576 : W6Config :=
  { maxDim := 576, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 135, tInner := 25 }

def gammaNum576 : Nat := 1804316
def gammaDen576 : Nat := 10000

def cycleBound576 : Nat := w6TotalCycles cfg576 576

def spaceBound576 : Nat :=
  fixedSpaceBits 576 576 (w6Image cfg576) gammaNum576 gammaDen576 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound576_le : cycleBound576 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound576 MAX_CYCLES = true)

private theorem cycleBound576_pos : 0 < cycleBound576 := by
  unfold cycleBound576 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim576 : W6SpaceOk 576 cfg576 spaceBound576 gammaNum576 gammaDen576 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg576 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound576 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum576 gammaDen576
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim576 :
    RiscvPrefixCertificate 576 (w6Image cfg576) cycleBound576 spaceBound576 gammaNum576 gammaDen576 :=
  w6_prefix_certificate cfg576
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound576_pos)
    (hW_max := cycleBound576_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim576)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim576_all_k)

#print axioms cert_w6_dim576

end HermiteSVP.W6.TargetDim576
