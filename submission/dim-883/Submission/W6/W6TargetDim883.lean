import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim883

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 78`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-883` Global `#1` Target (`gamma = 27840809/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim883

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim883

def cfg883 : W6Config :=
  { maxDim := 883, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 78, tInner := 25 }

def gammaNum883 : Nat := 27840809
def gammaDen883 : Nat := 10000

def cycleBound883 : Nat := w6TotalCycles cfg883 883

def spaceBound883 : Nat :=
  fixedSpaceBits 883 883 (w6Image cfg883) gammaNum883 gammaDen883 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound883_le : cycleBound883 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound883 MAX_CYCLES = true)

private theorem cycleBound883_pos : 0 < cycleBound883 := by
  unfold cycleBound883 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim883 : W6SpaceOk 883 cfg883 spaceBound883 gammaNum883 gammaDen883 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg883 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound883 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum883 gammaDen883
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim883 :
    RiscvPrefixCertificate 883 (w6Image cfg883) cycleBound883 spaceBound883 gammaNum883 gammaDen883 :=
  w6_prefix_certificate cfg883
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound883_pos)
    (hW_max := cycleBound883_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim883)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim883_all_k)

#print axioms cert_w6_dim883

end HermiteSVP.W6.TargetDim883
