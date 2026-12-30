import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim964

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 70`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-964` Global `#1` Target (`gamma = 57503154/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim964

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim964

def cfg964 : W6Config :=
  { maxDim := 964, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 70, tInner := 25 }

def gammaNum964 : Nat := 57503154
def gammaDen964 : Nat := 10000

def cycleBound964 : Nat := w6TotalCycles cfg964 964

def spaceBound964 : Nat :=
  fixedSpaceBits 964 964 (w6Image cfg964) gammaNum964 gammaDen964 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound964_le : cycleBound964 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound964 MAX_CYCLES = true)

private theorem cycleBound964_pos : 0 < cycleBound964 := by
  unfold cycleBound964 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim964 : W6SpaceOk 964 cfg964 spaceBound964 gammaNum964 gammaDen964 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg964 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound964 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum964 gammaDen964
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim964 :
    RiscvPrefixCertificate 964 (w6Image cfg964) cycleBound964 spaceBound964 gammaNum964 gammaDen964 :=
  w6_prefix_certificate cfg964
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound964_pos)
    (hW_max := cycleBound964_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim964)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim964_all_k)

#print axioms cert_w6_dim964

end HermiteSVP.W6.TargetDim964
