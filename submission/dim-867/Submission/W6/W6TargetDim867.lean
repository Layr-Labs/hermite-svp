import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim867

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 80`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-867` Global `#1` Target (`gamma = 24133539/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim867

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim867

def cfg867 : W6Config :=
  { maxDim := 867, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 80, tInner := 25 }

def gammaNum867 : Nat := 24133539
def gammaDen867 : Nat := 10000

def cycleBound867 : Nat := w6TotalCycles cfg867 867

def spaceBound867 : Nat :=
  fixedSpaceBits 867 867 (w6Image cfg867) gammaNum867 gammaDen867 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound867_le : cycleBound867 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound867 MAX_CYCLES = true)

private theorem cycleBound867_pos : 0 < cycleBound867 := by
  unfold cycleBound867 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim867 : W6SpaceOk 867 cfg867 spaceBound867 gammaNum867 gammaDen867 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg867 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound867 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum867 gammaDen867
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim867 :
    RiscvPrefixCertificate 867 (w6Image cfg867) cycleBound867 spaceBound867 gammaNum867 gammaDen867 :=
  w6_prefix_certificate cfg867
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound867_pos)
    (hW_max := cycleBound867_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim867)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim867_all_k)

#print axioms cert_w6_dim867

end HermiteSVP.W6.TargetDim867
