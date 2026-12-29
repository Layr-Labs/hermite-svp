import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim224

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 200`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-224` Global `#1` Target (`gamma = 8487402/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim224

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim224

def cfg224 : W6Config :=
  { maxDim := 224, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 200, tInner := 25 }

def gammaNum224 : Nat := 8487402
def gammaDen224 : Nat := 1000000

def cycleBound224 : Nat := w6TotalCycles cfg224 224

def spaceBound224 : Nat :=
  fixedSpaceBits 224 224 (w6Image cfg224) gammaNum224 gammaDen224 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound224_le : cycleBound224 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound224 MAX_CYCLES = true)

private theorem cycleBound224_pos : 0 < cycleBound224 := by
  unfold cycleBound224 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim224 : W6SpaceOk 224 cfg224 spaceBound224 gammaNum224 gammaDen224 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg224 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound224 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum224 gammaDen224
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim224 :
    RiscvPrefixCertificate 224 (w6Image cfg224) cycleBound224 spaceBound224 gammaNum224 gammaDen224 :=
  w6_prefix_certificate cfg224
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound224_pos)
    (hW_max := cycleBound224_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim224)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim224_all_k)

#print axioms cert_w6_dim224

end HermiteSVP.W6.TargetDim224
