import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim885

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 78`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-885` Global `#1` Target (`gamma = 28342679/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim885

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim885

def cfg885 : W6Config :=
  { maxDim := 885, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 78, tInner := 25 }

def gammaNum885 : Nat := 28342679
def gammaDen885 : Nat := 10000

def cycleBound885 : Nat := w6TotalCycles cfg885 885

def spaceBound885 : Nat :=
  fixedSpaceBits 885 885 (w6Image cfg885) gammaNum885 gammaDen885 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound885_le : cycleBound885 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound885 MAX_CYCLES = true)

private theorem cycleBound885_pos : 0 < cycleBound885 := by
  unfold cycleBound885 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim885 : W6SpaceOk 885 cfg885 spaceBound885 gammaNum885 gammaDen885 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg885 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound885 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum885 gammaDen885
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim885 :
    RiscvPrefixCertificate 885 (w6Image cfg885) cycleBound885 spaceBound885 gammaNum885 gammaDen885 :=
  w6_prefix_certificate cfg885
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound885_pos)
    (hW_max := cycleBound885_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim885)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim885_all_k)

#print axioms cert_w6_dim885

end HermiteSVP.W6.TargetDim885
