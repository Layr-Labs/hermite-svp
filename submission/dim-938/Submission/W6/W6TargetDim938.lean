import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim938

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 73`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-938` Global `#1` Target (`gamma = 45526585/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim938

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim938

def cfg938 : W6Config :=
  { maxDim := 938, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 73, tInner := 25 }

def gammaNum938 : Nat := 45526585
def gammaDen938 : Nat := 10000

def cycleBound938 : Nat := w6TotalCycles cfg938 938

def spaceBound938 : Nat :=
  fixedSpaceBits 938 938 (w6Image cfg938) gammaNum938 gammaDen938 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound938_le : cycleBound938 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound938 MAX_CYCLES = true)

private theorem cycleBound938_pos : 0 < cycleBound938 := by
  unfold cycleBound938 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim938 : W6SpaceOk 938 cfg938 spaceBound938 gammaNum938 gammaDen938 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg938 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound938 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum938 gammaDen938
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim938 :
    RiscvPrefixCertificate 938 (w6Image cfg938) cycleBound938 spaceBound938 gammaNum938 gammaDen938 :=
  w6_prefix_certificate cfg938
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound938_pos)
    (hW_max := cycleBound938_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim938)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim938_all_k)

#print axioms cert_w6_dim938

end HermiteSVP.W6.TargetDim938
