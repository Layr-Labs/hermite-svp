import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim684

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 43`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-684` Global `#1` Target (`gamma = 4601616/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim684

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim684

def cfg684 : W6Config :=
  { maxDim := 684, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 43, tInner := 25 }

def gammaNum684 : Nat := 4601616
def gammaDen684 : Nat := 10000

def cycleBound684 : Nat := w6TotalCycles cfg684 684

def spaceBound684 : Nat :=
  fixedSpaceBits 684 684 (w6Image cfg684) gammaNum684 gammaDen684 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound684_le : cycleBound684 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound684 MAX_CYCLES = true)

private theorem cycleBound684_pos : 0 < cycleBound684 := by
  unfold cycleBound684 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim684 : W6SpaceOk 684 cfg684 spaceBound684 gammaNum684 gammaDen684 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg684 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound684 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum684 gammaDen684
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim684 :
    RiscvPrefixCertificate 684 (w6Image cfg684) cycleBound684 spaceBound684 gammaNum684 gammaDen684 :=
  w6_prefix_certificate cfg684
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound684_pos)
    (hW_max := cycleBound684_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim684)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim684_all_k)

#print axioms cert_w6_dim684

end HermiteSVP.W6.TargetDim684
