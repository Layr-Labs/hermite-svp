import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim687

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 43`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-687` Global `#1` Target (`gamma = 4725697/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim687

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim687

def cfg687 : W6Config :=
  { maxDim := 687, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 43, tInner := 25 }

def gammaNum687 : Nat := 4725697
def gammaDen687 : Nat := 10000

def cycleBound687 : Nat := w6TotalCycles cfg687 687

def spaceBound687 : Nat :=
  fixedSpaceBits 687 687 (w6Image cfg687) gammaNum687 gammaDen687 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound687_le : cycleBound687 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound687 MAX_CYCLES = true)

private theorem cycleBound687_pos : 0 < cycleBound687 := by
  unfold cycleBound687 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim687 : W6SpaceOk 687 cfg687 spaceBound687 gammaNum687 gammaDen687 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg687 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound687 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum687 gammaDen687
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim687 :
    RiscvPrefixCertificate 687 (w6Image cfg687) cycleBound687 spaceBound687 gammaNum687 gammaDen687 :=
  w6_prefix_certificate cfg687
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound687_pos)
    (hW_max := cycleBound687_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim687)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim687_all_k)

#print axioms cert_w6_dim687

end HermiteSVP.W6.TargetDim687
