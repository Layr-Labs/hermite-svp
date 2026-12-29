import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim749

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 96`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-749` Global `#1` Target (`gamma = 8420803/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim749

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim749

def cfg749 : W6Config :=
  { maxDim := 749, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 96, tInner := 25 }

def gammaNum749 : Nat := 8420803
def gammaDen749 : Nat := 10000

def cycleBound749 : Nat := w6TotalCycles cfg749 749

def spaceBound749 : Nat :=
  fixedSpaceBits 749 749 (w6Image cfg749) gammaNum749 gammaDen749 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound749_le : cycleBound749 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound749 MAX_CYCLES = true)

private theorem cycleBound749_pos : 0 < cycleBound749 := by
  unfold cycleBound749 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim749 : W6SpaceOk 749 cfg749 spaceBound749 gammaNum749 gammaDen749 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg749 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound749 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum749 gammaDen749
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim749 :
    RiscvPrefixCertificate 749 (w6Image cfg749) cycleBound749 spaceBound749 gammaNum749 gammaDen749 :=
  w6_prefix_certificate cfg749
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound749_pos)
    (hW_max := cycleBound749_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim749)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim749_all_k)

#print axioms cert_w6_dim749

end HermiteSVP.W6.TargetDim749
