import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim759

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 94`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-759` Global `#1` Target (`gamma = 9206380/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim759

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim759

def cfg759 : W6Config :=
  { maxDim := 759, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 94, tInner := 25 }

def gammaNum759 : Nat := 9206380
def gammaDen759 : Nat := 10000

def cycleBound759 : Nat := w6TotalCycles cfg759 759

def spaceBound759 : Nat :=
  fixedSpaceBits 759 759 (w6Image cfg759) gammaNum759 gammaDen759 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound759_le : cycleBound759 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound759 MAX_CYCLES = true)

private theorem cycleBound759_pos : 0 < cycleBound759 := by
  unfold cycleBound759 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim759 : W6SpaceOk 759 cfg759 spaceBound759 gammaNum759 gammaDen759 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg759 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound759 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum759 gammaDen759
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim759 :
    RiscvPrefixCertificate 759 (w6Image cfg759) cycleBound759 spaceBound759 gammaNum759 gammaDen759 :=
  w6_prefix_certificate cfg759
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound759_pos)
    (hW_max := cycleBound759_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim759)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim759_all_k)

#print axioms cert_w6_dim759

end HermiteSVP.W6.TargetDim759
