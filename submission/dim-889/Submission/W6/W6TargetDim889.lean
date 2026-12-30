import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim889

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 77`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-889` Global `#1` Target (`gamma = 29374224/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim889

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim889

def cfg889 : W6Config :=
  { maxDim := 889, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 77, tInner := 25 }

def gammaNum889 : Nat := 29374224
def gammaDen889 : Nat := 10000

def cycleBound889 : Nat := w6TotalCycles cfg889 889

def spaceBound889 : Nat :=
  fixedSpaceBits 889 889 (w6Image cfg889) gammaNum889 gammaDen889 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound889_le : cycleBound889 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound889 MAX_CYCLES = true)

private theorem cycleBound889_pos : 0 < cycleBound889 := by
  unfold cycleBound889 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim889 : W6SpaceOk 889 cfg889 spaceBound889 gammaNum889 gammaDen889 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg889 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound889 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum889 gammaDen889
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim889 :
    RiscvPrefixCertificate 889 (w6Image cfg889) cycleBound889 spaceBound889 gammaNum889 gammaDen889 :=
  w6_prefix_certificate cfg889
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound889_pos)
    (hW_max := cycleBound889_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim889)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim889_all_k)

#print axioms cert_w6_dim889

end HermiteSVP.W6.TargetDim889
