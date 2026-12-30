import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim959

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 71`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-959` Global `#1` Target (`gamma = 54966034/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim959

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim959

def cfg959 : W6Config :=
  { maxDim := 959, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 71, tInner := 25 }

def gammaNum959 : Nat := 54966034
def gammaDen959 : Nat := 10000

def cycleBound959 : Nat := w6TotalCycles cfg959 959

def spaceBound959 : Nat :=
  fixedSpaceBits 959 959 (w6Image cfg959) gammaNum959 gammaDen959 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound959_le : cycleBound959 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound959 MAX_CYCLES = true)

private theorem cycleBound959_pos : 0 < cycleBound959 := by
  unfold cycleBound959 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim959 : W6SpaceOk 959 cfg959 spaceBound959 gammaNum959 gammaDen959 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg959 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound959 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum959 gammaDen959
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim959 :
    RiscvPrefixCertificate 959 (w6Image cfg959) cycleBound959 spaceBound959 gammaNum959 gammaDen959 :=
  w6_prefix_certificate cfg959
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound959_pos)
    (hW_max := cycleBound959_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim959)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim959_all_k)

#print axioms cert_w6_dim959

end HermiteSVP.W6.TargetDim959
