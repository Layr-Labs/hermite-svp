import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim690

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 106`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-690` Global `#1` Target (`gamma = 4977493/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim690

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim690

def cfg690 : W6Config :=
  { maxDim := 690, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 106, tInner := 25 }

def gammaNum690 : Nat := 4977493
def gammaDen690 : Nat := 10000

def cycleBound690 : Nat := w6TotalCycles cfg690 690

def spaceBound690 : Nat :=
  fixedSpaceBits 690 690 (w6Image cfg690) gammaNum690 gammaDen690 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound690_le : cycleBound690 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound690 MAX_CYCLES = true)

private theorem cycleBound690_pos : 0 < cycleBound690 := by
  unfold cycleBound690 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim690 : W6SpaceOk 690 cfg690 spaceBound690 gammaNum690 gammaDen690 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg690 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound690 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum690 gammaDen690
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim690 :
    RiscvPrefixCertificate 690 (w6Image cfg690) cycleBound690 spaceBound690 gammaNum690 gammaDen690 :=
  w6_prefix_certificate cfg690
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound690_pos)
    (hW_max := cycleBound690_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim690)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim690_all_k)

#print axioms cert_w6_dim690

end HermiteSVP.W6.TargetDim690
