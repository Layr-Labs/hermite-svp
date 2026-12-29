import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim698

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 105`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-698` Global `#1` Target (`gamma = 5345004/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim698

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim698

def cfg698 : W6Config :=
  { maxDim := 698, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 105, tInner := 25 }

def gammaNum698 : Nat := 5345004
def gammaDen698 : Nat := 10000

def cycleBound698 : Nat := w6TotalCycles cfg698 698

def spaceBound698 : Nat :=
  fixedSpaceBits 698 698 (w6Image cfg698) gammaNum698 gammaDen698 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound698_le : cycleBound698 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound698 MAX_CYCLES = true)

private theorem cycleBound698_pos : 0 < cycleBound698 := by
  unfold cycleBound698 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim698 : W6SpaceOk 698 cfg698 spaceBound698 gammaNum698 gammaDen698 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg698 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound698 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum698 gammaDen698
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim698 :
    RiscvPrefixCertificate 698 (w6Image cfg698) cycleBound698 spaceBound698 gammaNum698 gammaDen698 :=
  w6_prefix_certificate cfg698
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound698_pos)
    (hW_max := cycleBound698_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim698)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim698_all_k)

#print axioms cert_w6_dim698

end HermiteSVP.W6.TargetDim698
