import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim240

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 200`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-240` Global `#1` Target (`gamma = 9679071/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim240

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim240

def cfg240 : W6Config :=
  { maxDim := 240, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 200, tInner := 25 }

def gammaNum240 : Nat := 9679071
def gammaDen240 : Nat := 1000000

def cycleBound240 : Nat := w6TotalCycles cfg240 240

def spaceBound240 : Nat :=
  fixedSpaceBits 240 240 (w6Image cfg240) gammaNum240 gammaDen240 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound240_le : cycleBound240 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound240 MAX_CYCLES = true)

private theorem cycleBound240_pos : 0 < cycleBound240 := by
  unfold cycleBound240 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim240 : W6SpaceOk 240 cfg240 spaceBound240 gammaNum240 gammaDen240 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg240 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound240 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum240 gammaDen240
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim240 :
    RiscvPrefixCertificate 240 (w6Image cfg240) cycleBound240 spaceBound240 gammaNum240 gammaDen240 :=
  w6_prefix_certificate cfg240
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound240_pos)
    (hW_max := cycleBound240_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim240)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim240_all_k)

#print axioms cert_w6_dim240

end HermiteSVP.W6.TargetDim240
