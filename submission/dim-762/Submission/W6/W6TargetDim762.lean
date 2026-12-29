import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim762

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 94`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-762` Global `#1` Target (`gamma = 9456073/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim762

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim762

def cfg762 : W6Config :=
  { maxDim := 762, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 94, tInner := 25 }

def gammaNum762 : Nat := 9456073
def gammaDen762 : Nat := 10000

def cycleBound762 : Nat := w6TotalCycles cfg762 762

def spaceBound762 : Nat :=
  fixedSpaceBits 762 762 (w6Image cfg762) gammaNum762 gammaDen762 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound762_le : cycleBound762 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound762 MAX_CYCLES = true)

private theorem cycleBound762_pos : 0 < cycleBound762 := by
  unfold cycleBound762 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim762 : W6SpaceOk 762 cfg762 spaceBound762 gammaNum762 gammaDen762 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg762 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound762 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum762 gammaDen762
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim762 :
    RiscvPrefixCertificate 762 (w6Image cfg762) cycleBound762 spaceBound762 gammaNum762 gammaDen762 :=
  w6_prefix_certificate cfg762
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound762_pos)
    (hW_max := cycleBound762_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim762)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim762_all_k)

#print axioms cert_w6_dim762

end HermiteSVP.W6.TargetDim762
