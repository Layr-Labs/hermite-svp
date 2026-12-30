import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim935

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 73`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-935` Global `#1` Target (`gamma = 44320479/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim935

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim935

def cfg935 : W6Config :=
  { maxDim := 935, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 73, tInner := 25 }

def gammaNum935 : Nat := 44320479
def gammaDen935 : Nat := 10000

def cycleBound935 : Nat := w6TotalCycles cfg935 935

def spaceBound935 : Nat :=
  fixedSpaceBits 935 935 (w6Image cfg935) gammaNum935 gammaDen935 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound935_le : cycleBound935 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound935 MAX_CYCLES = true)

private theorem cycleBound935_pos : 0 < cycleBound935 := by
  unfold cycleBound935 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim935 : W6SpaceOk 935 cfg935 spaceBound935 gammaNum935 gammaDen935 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg935 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound935 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum935 gammaDen935
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim935 :
    RiscvPrefixCertificate 935 (w6Image cfg935) cycleBound935 spaceBound935 gammaNum935 gammaDen935 :=
  w6_prefix_certificate cfg935
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound935_pos)
    (hW_max := cycleBound935_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim935)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim935_all_k)

#print axioms cert_w6_dim935

end HermiteSVP.W6.TargetDim935
