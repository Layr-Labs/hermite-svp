import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim820

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 86`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-820` Global `#1` Target (`gamma = 15864788/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim820

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim820

def cfg820 : W6Config :=
  { maxDim := 820, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 86, tInner := 25 }

def gammaNum820 : Nat := 15864788
def gammaDen820 : Nat := 10000

def cycleBound820 : Nat := w6TotalCycles cfg820 820

def spaceBound820 : Nat :=
  fixedSpaceBits 820 820 (w6Image cfg820) gammaNum820 gammaDen820 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound820_le : cycleBound820 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound820 MAX_CYCLES = true)

private theorem cycleBound820_pos : 0 < cycleBound820 := by
  unfold cycleBound820 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim820 : W6SpaceOk 820 cfg820 spaceBound820 gammaNum820 gammaDen820 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg820 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound820 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum820 gammaDen820
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim820 :
    RiscvPrefixCertificate 820 (w6Image cfg820) cycleBound820 spaceBound820 gammaNum820 gammaDen820 :=
  w6_prefix_certificate cfg820
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound820_pos)
    (hW_max := cycleBound820_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim820)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim820_all_k)

#print axioms cert_w6_dim820

end HermiteSVP.W6.TargetDim820
