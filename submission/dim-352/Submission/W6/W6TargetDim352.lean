import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim352

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 200`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-352` Global `#1` Target (`gamma = 250332/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim352

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim352

def cfg352 : W6Config :=
  { maxDim := 352, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 200, tInner := 25 }

def gammaNum352 : Nat := 250332
def gammaDen352 : Nat := 10000

def cycleBound352 : Nat := w6TotalCycles cfg352 352

def spaceBound352 : Nat :=
  fixedSpaceBits 352 352 (w6Image cfg352) gammaNum352 gammaDen352 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound352_le : cycleBound352 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound352 MAX_CYCLES = true)

private theorem cycleBound352_pos : 0 < cycleBound352 := by
  unfold cycleBound352 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim352 : W6SpaceOk 352 cfg352 spaceBound352 gammaNum352 gammaDen352 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg352 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound352 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum352 gammaDen352
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim352 :
    RiscvPrefixCertificate 352 (w6Image cfg352) cycleBound352 spaceBound352 gammaNum352 gammaDen352 :=
  w6_prefix_certificate cfg352
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound352_pos)
    (hW_max := cycleBound352_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim352)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim352_all_k)

#print axioms cert_w6_dim352

end HermiteSVP.W6.TargetDim352
