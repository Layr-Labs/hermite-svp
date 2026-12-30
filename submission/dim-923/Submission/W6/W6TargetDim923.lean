import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim923

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 74`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-923` Global `#1` Target (`gamma = 39806330/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim923

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim923

def cfg923 : W6Config :=
  { maxDim := 923, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 74, tInner := 25 }

def gammaNum923 : Nat := 39806330
def gammaDen923 : Nat := 10000

def cycleBound923 : Nat := w6TotalCycles cfg923 923

def spaceBound923 : Nat :=
  fixedSpaceBits 923 923 (w6Image cfg923) gammaNum923 gammaDen923 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound923_le : cycleBound923 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound923 MAX_CYCLES = true)

private theorem cycleBound923_pos : 0 < cycleBound923 := by
  unfold cycleBound923 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim923 : W6SpaceOk 923 cfg923 spaceBound923 gammaNum923 gammaDen923 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg923 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound923 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum923 gammaDen923
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim923 :
    RiscvPrefixCertificate 923 (w6Image cfg923) cycleBound923 spaceBound923 gammaNum923 gammaDen923 :=
  w6_prefix_certificate cfg923
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound923_pos)
    (hW_max := cycleBound923_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim923)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim923_all_k)

#print axioms cert_w6_dim923

end HermiteSVP.W6.TargetDim923
