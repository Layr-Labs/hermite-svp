import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim970

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 70`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-970` Global `#1` Target (`gamma = 60686808/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim970

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim970

def cfg970 : W6Config :=
  { maxDim := 970, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 70, tInner := 25 }

def gammaNum970 : Nat := 60686808
def gammaDen970 : Nat := 10000

def cycleBound970 : Nat := w6TotalCycles cfg970 970

def spaceBound970 : Nat :=
  fixedSpaceBits 970 970 (w6Image cfg970) gammaNum970 gammaDen970 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound970_le : cycleBound970 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound970 MAX_CYCLES = true)

private theorem cycleBound970_pos : 0 < cycleBound970 := by
  unfold cycleBound970 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim970 : W6SpaceOk 970 cfg970 spaceBound970 gammaNum970 gammaDen970 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg970 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound970 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum970 gammaDen970
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim970 :
    RiscvPrefixCertificate 970 (w6Image cfg970) cycleBound970 spaceBound970 gammaNum970 gammaDen970 :=
  w6_prefix_certificate cfg970
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound970_pos)
    (hW_max := cycleBound970_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim970)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim970_all_k)

#print axioms cert_w6_dim970

end HermiteSVP.W6.TargetDim970
