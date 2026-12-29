import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim744

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 97`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-744` Global `#1` Target (`gamma = 8053570/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim744

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim744

def cfg744 : W6Config :=
  { maxDim := 744, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 97, tInner := 25 }

def gammaNum744 : Nat := 8053570
def gammaDen744 : Nat := 10000

def cycleBound744 : Nat := w6TotalCycles cfg744 744

def spaceBound744 : Nat :=
  fixedSpaceBits 744 744 (w6Image cfg744) gammaNum744 gammaDen744 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound744_le : cycleBound744 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound744 MAX_CYCLES = true)

private theorem cycleBound744_pos : 0 < cycleBound744 := by
  unfold cycleBound744 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim744 : W6SpaceOk 744 cfg744 spaceBound744 gammaNum744 gammaDen744 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg744 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound744 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum744 gammaDen744
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim744 :
    RiscvPrefixCertificate 744 (w6Image cfg744) cycleBound744 spaceBound744 gammaNum744 gammaDen744 :=
  w6_prefix_certificate cfg744
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound744_pos)
    (hW_max := cycleBound744_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim744)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim744_all_k)

#print axioms cert_w6_dim744

end HermiteSVP.W6.TargetDim744
