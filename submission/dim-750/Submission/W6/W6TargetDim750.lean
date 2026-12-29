import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim750

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 96`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-750` Global `#1` Target (`gamma = 8496239/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim750

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim750

def cfg750 : W6Config :=
  { maxDim := 750, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 96, tInner := 25 }

def gammaNum750 : Nat := 8496239
def gammaDen750 : Nat := 10000

def cycleBound750 : Nat := w6TotalCycles cfg750 750

def spaceBound750 : Nat :=
  fixedSpaceBits 750 750 (w6Image cfg750) gammaNum750 gammaDen750 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound750_le : cycleBound750 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound750 MAX_CYCLES = true)

private theorem cycleBound750_pos : 0 < cycleBound750 := by
  unfold cycleBound750 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim750 : W6SpaceOk 750 cfg750 spaceBound750 gammaNum750 gammaDen750 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg750 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound750 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum750 gammaDen750
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim750 :
    RiscvPrefixCertificate 750 (w6Image cfg750) cycleBound750 spaceBound750 gammaNum750 gammaDen750 :=
  w6_prefix_certificate cfg750
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound750_pos)
    (hW_max := cycleBound750_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim750)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim750_all_k)

#print axioms cert_w6_dim750

end HermiteSVP.W6.TargetDim750
