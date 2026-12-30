import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim920

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 74`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-920` Global `#1` Target (`gamma = 38752729/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim920

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim920

def cfg920 : W6Config :=
  { maxDim := 920, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 74, tInner := 25 }

def gammaNum920 : Nat := 38752729
def gammaDen920 : Nat := 10000

def cycleBound920 : Nat := w6TotalCycles cfg920 920

def spaceBound920 : Nat :=
  fixedSpaceBits 920 920 (w6Image cfg920) gammaNum920 gammaDen920 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound920_le : cycleBound920 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound920 MAX_CYCLES = true)

private theorem cycleBound920_pos : 0 < cycleBound920 := by
  unfold cycleBound920 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim920 : W6SpaceOk 920 cfg920 spaceBound920 gammaNum920 gammaDen920 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg920 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound920 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum920 gammaDen920
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim920 :
    RiscvPrefixCertificate 920 (w6Image cfg920) cycleBound920 spaceBound920 gammaNum920 gammaDen920 :=
  w6_prefix_certificate cfg920
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound920_pos)
    (hW_max := cycleBound920_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim920)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim920_all_k)

#print axioms cert_w6_dim920

end HermiteSVP.W6.TargetDim920
