import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim700

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 104`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-700` Global `#1` Target (`gamma = 5441062/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim700

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim700

def cfg700 : W6Config :=
  { maxDim := 700, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 104, tInner := 25 }

def gammaNum700 : Nat := 5441062
def gammaDen700 : Nat := 10000

def cycleBound700 : Nat := w6TotalCycles cfg700 700

def spaceBound700 : Nat :=
  fixedSpaceBits 700 700 (w6Image cfg700) gammaNum700 gammaDen700 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound700_le : cycleBound700 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound700 MAX_CYCLES = true)

private theorem cycleBound700_pos : 0 < cycleBound700 := by
  unfold cycleBound700 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim700 : W6SpaceOk 700 cfg700 spaceBound700 gammaNum700 gammaDen700 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg700 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound700 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum700 gammaDen700
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim700 :
    RiscvPrefixCertificate 700 (w6Image cfg700) cycleBound700 spaceBound700 gammaNum700 gammaDen700 :=
  w6_prefix_certificate cfg700
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound700_pos)
    (hW_max := cycleBound700_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim700)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim700_all_k)

#print axioms cert_w6_dim700

end HermiteSVP.W6.TargetDim700
