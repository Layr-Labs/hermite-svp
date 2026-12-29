import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim448

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 194`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-448` Global `#1` Target (`gamma = 579150/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim448

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim448

def cfg448 : W6Config :=
  { maxDim := 448, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 194, tInner := 25 }

def gammaNum448 : Nat := 579150
def gammaDen448 : Nat := 10000

def cycleBound448 : Nat := w6TotalCycles cfg448 448

def spaceBound448 : Nat :=
  fixedSpaceBits 448 448 (w6Image cfg448) gammaNum448 gammaDen448 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound448_le : cycleBound448 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound448 MAX_CYCLES = true)

private theorem cycleBound448_pos : 0 < cycleBound448 := by
  unfold cycleBound448 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim448 : W6SpaceOk 448 cfg448 spaceBound448 gammaNum448 gammaDen448 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg448 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound448 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum448 gammaDen448
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim448 :
    RiscvPrefixCertificate 448 (w6Image cfg448) cycleBound448 spaceBound448 gammaNum448 gammaDen448 :=
  w6_prefix_certificate cfg448
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound448_pos)
    (hW_max := cycleBound448_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim448)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim448_all_k)

#print axioms cert_w6_dim448

end HermiteSVP.W6.TargetDim448
