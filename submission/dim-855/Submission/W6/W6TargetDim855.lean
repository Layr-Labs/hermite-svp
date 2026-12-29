import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim855

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 81`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-855` Global `#1` Target (`gamma = 21681652/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim855

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim855

def cfg855 : W6Config :=
  { maxDim := 855, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 81, tInner := 25 }

def gammaNum855 : Nat := 21681652
def gammaDen855 : Nat := 10000

def cycleBound855 : Nat := w6TotalCycles cfg855 855

def spaceBound855 : Nat :=
  fixedSpaceBits 855 855 (w6Image cfg855) gammaNum855 gammaDen855 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound855_le : cycleBound855 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound855 MAX_CYCLES = true)

private theorem cycleBound855_pos : 0 < cycleBound855 := by
  unfold cycleBound855 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim855 : W6SpaceOk 855 cfg855 spaceBound855 gammaNum855 gammaDen855 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg855 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound855 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum855 gammaDen855
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim855 :
    RiscvPrefixCertificate 855 (w6Image cfg855) cycleBound855 spaceBound855 gammaNum855 gammaDen855 :=
  w6_prefix_certificate cfg855
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound855_pos)
    (hW_max := cycleBound855_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim855)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim855_all_k)

#print axioms cert_w6_dim855

end HermiteSVP.W6.TargetDim855
