import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim782

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 91`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-782` Global `#1` Target (`gamma = 11302958/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim782

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim782

def cfg782 : W6Config :=
  { maxDim := 782, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 91, tInner := 25 }

def gammaNum782 : Nat := 11302958
def gammaDen782 : Nat := 10000

def cycleBound782 : Nat := w6TotalCycles cfg782 782

def spaceBound782 : Nat :=
  fixedSpaceBits 782 782 (w6Image cfg782) gammaNum782 gammaDen782 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound782_le : cycleBound782 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound782 MAX_CYCLES = true)

private theorem cycleBound782_pos : 0 < cycleBound782 := by
  unfold cycleBound782 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim782 : W6SpaceOk 782 cfg782 spaceBound782 gammaNum782 gammaDen782 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg782 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound782 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum782 gammaDen782
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim782 :
    RiscvPrefixCertificate 782 (w6Image cfg782) cycleBound782 spaceBound782 gammaNum782 gammaDen782 :=
  w6_prefix_certificate cfg782
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound782_pos)
    (hW_max := cycleBound782_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim782)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim782_all_k)

#print axioms cert_w6_dim782

end HermiteSVP.W6.TargetDim782
