import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim692

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 106`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-692` Global `#1` Target (`gamma = 5066922/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim692

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim692

def cfg692 : W6Config :=
  { maxDim := 692, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 106, tInner := 25 }

def gammaNum692 : Nat := 5066922
def gammaDen692 : Nat := 10000

def cycleBound692 : Nat := w6TotalCycles cfg692 692

def spaceBound692 : Nat :=
  fixedSpaceBits 692 692 (w6Image cfg692) gammaNum692 gammaDen692 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound692_le : cycleBound692 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound692 MAX_CYCLES = true)

private theorem cycleBound692_pos : 0 < cycleBound692 := by
  unfold cycleBound692 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim692 : W6SpaceOk 692 cfg692 spaceBound692 gammaNum692 gammaDen692 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg692 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound692 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum692 gammaDen692
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim692 :
    RiscvPrefixCertificate 692 (w6Image cfg692) cycleBound692 spaceBound692 gammaNum692 gammaDen692 :=
  w6_prefix_certificate cfg692
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound692_pos)
    (hW_max := cycleBound692_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim692)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim692_all_k)

#print axioms cert_w6_dim692

end HermiteSVP.W6.TargetDim692
