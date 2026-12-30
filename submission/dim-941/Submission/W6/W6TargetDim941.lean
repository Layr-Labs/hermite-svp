import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim941

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 72`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-941` Global `#1` Target (`gamma = 46771377/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim941

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim941

def cfg941 : W6Config :=
  { maxDim := 941, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 72, tInner := 25 }

def gammaNum941 : Nat := 46771377
def gammaDen941 : Nat := 10000

def cycleBound941 : Nat := w6TotalCycles cfg941 941

def spaceBound941 : Nat :=
  fixedSpaceBits 941 941 (w6Image cfg941) gammaNum941 gammaDen941 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound941_le : cycleBound941 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound941 MAX_CYCLES = true)

private theorem cycleBound941_pos : 0 < cycleBound941 := by
  unfold cycleBound941 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim941 : W6SpaceOk 941 cfg941 spaceBound941 gammaNum941 gammaDen941 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg941 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound941 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum941 gammaDen941
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim941 :
    RiscvPrefixCertificate 941 (w6Image cfg941) cycleBound941 spaceBound941 gammaNum941 gammaDen941 :=
  w6_prefix_certificate cfg941
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound941_pos)
    (hW_max := cycleBound941_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim941)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim941_all_k)

#print axioms cert_w6_dim941

end HermiteSVP.W6.TargetDim941
