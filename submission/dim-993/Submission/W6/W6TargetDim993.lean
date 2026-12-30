import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim993

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 68`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-993` Global `#1` Target (`gamma = 74729768/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim993

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim993

def cfg993 : W6Config :=
  { maxDim := 993, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 68, tInner := 25 }

def gammaNum993 : Nat := 74729768
def gammaDen993 : Nat := 10000

def cycleBound993 : Nat := w6TotalCycles cfg993 993

def spaceBound993 : Nat :=
  fixedSpaceBits 993 993 (w6Image cfg993) gammaNum993 gammaDen993 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound993_le : cycleBound993 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound993 MAX_CYCLES = true)

private theorem cycleBound993_pos : 0 < cycleBound993 := by
  unfold cycleBound993 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim993 : W6SpaceOk 993 cfg993 spaceBound993 gammaNum993 gammaDen993 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg993 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound993 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum993 gammaDen993
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim993 :
    RiscvPrefixCertificate 993 (w6Image cfg993) cycleBound993 spaceBound993 gammaNum993 gammaDen993 :=
  w6_prefix_certificate cfg993
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound993_pos)
    (hW_max := cycleBound993_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim993)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim993_all_k)

#print axioms cert_w6_dim993

end HermiteSVP.W6.TargetDim993
