import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim747

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 96`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-747` Global `#1` Target (`gamma = 8271938/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim747

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim747

def cfg747 : W6Config :=
  { maxDim := 747, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 96, tInner := 25 }

def gammaNum747 : Nat := 8271938
def gammaDen747 : Nat := 10000

def cycleBound747 : Nat := w6TotalCycles cfg747 747

def spaceBound747 : Nat :=
  fixedSpaceBits 747 747 (w6Image cfg747) gammaNum747 gammaDen747 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound747_le : cycleBound747 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound747 MAX_CYCLES = true)

private theorem cycleBound747_pos : 0 < cycleBound747 := by
  unfold cycleBound747 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim747 : W6SpaceOk 747 cfg747 spaceBound747 gammaNum747 gammaDen747 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg747 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound747 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum747 gammaDen747
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim747 :
    RiscvPrefixCertificate 747 (w6Image cfg747) cycleBound747 spaceBound747 gammaNum747 gammaDen747 :=
  w6_prefix_certificate cfg747
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound747_pos)
    (hW_max := cycleBound747_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim747)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim747_all_k)

#print axioms cert_w6_dim747

end HermiteSVP.W6.TargetDim747
