import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim678

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 44`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-678` Global `#1` Target (`gamma = 4363069/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim678

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim678

def cfg678 : W6Config :=
  { maxDim := 678, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 44, tInner := 25 }

def gammaNum678 : Nat := 4363069
def gammaDen678 : Nat := 10000

def cycleBound678 : Nat := w6TotalCycles cfg678 678

def spaceBound678 : Nat :=
  fixedSpaceBits 678 678 (w6Image cfg678) gammaNum678 gammaDen678 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound678_le : cycleBound678 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound678 MAX_CYCLES = true)

private theorem cycleBound678_pos : 0 < cycleBound678 := by
  unfold cycleBound678 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim678 : W6SpaceOk 678 cfg678 spaceBound678 gammaNum678 gammaDen678 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg678 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound678 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum678 gammaDen678
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim678 :
    RiscvPrefixCertificate 678 (w6Image cfg678) cycleBound678 spaceBound678 gammaNum678 gammaDen678 :=
  w6_prefix_certificate cfg678
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound678_pos)
    (hW_max := cycleBound678_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim678)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim678_all_k)

#print axioms cert_w6_dim678

end HermiteSVP.W6.TargetDim678
