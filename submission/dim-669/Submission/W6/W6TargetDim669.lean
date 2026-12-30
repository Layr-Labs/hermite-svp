import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim669

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 45`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-669` Global `#1` Target (`gamma = 4028525/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim669

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim669

def cfg669 : W6Config :=
  { maxDim := 669, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 45, tInner := 25 }

def gammaNum669 : Nat := 4028525
def gammaDen669 : Nat := 10000

def cycleBound669 : Nat := w6TotalCycles cfg669 669

def spaceBound669 : Nat :=
  fixedSpaceBits 669 669 (w6Image cfg669) gammaNum669 gammaDen669 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound669_le : cycleBound669 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound669 MAX_CYCLES = true)

private theorem cycleBound669_pos : 0 < cycleBound669 := by
  unfold cycleBound669 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim669 : W6SpaceOk 669 cfg669 spaceBound669 gammaNum669 gammaDen669 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg669 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound669 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum669 gammaDen669
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim669 :
    RiscvPrefixCertificate 669 (w6Image cfg669) cycleBound669 spaceBound669 gammaNum669 gammaDen669 :=
  w6_prefix_certificate cfg669
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound669_pos)
    (hW_max := cycleBound669_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim669)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim669_all_k)

#print axioms cert_w6_dim669

end HermiteSVP.W6.TargetDim669
