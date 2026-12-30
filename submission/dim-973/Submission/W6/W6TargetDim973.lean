import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim973

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 70`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-973` Global `#1` Target (`gamma = 62344992/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim973

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim973

def cfg973 : W6Config :=
  { maxDim := 973, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 70, tInner := 25 }

def gammaNum973 : Nat := 62344992
def gammaDen973 : Nat := 10000

def cycleBound973 : Nat := w6TotalCycles cfg973 973

def spaceBound973 : Nat :=
  fixedSpaceBits 973 973 (w6Image cfg973) gammaNum973 gammaDen973 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound973_le : cycleBound973 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound973 MAX_CYCLES = true)

private theorem cycleBound973_pos : 0 < cycleBound973 := by
  unfold cycleBound973 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim973 : W6SpaceOk 973 cfg973 spaceBound973 gammaNum973 gammaDen973 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg973 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound973 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum973 gammaDen973
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim973 :
    RiscvPrefixCertificate 973 (w6Image cfg973) cycleBound973 spaceBound973 gammaNum973 gammaDen973 :=
  w6_prefix_certificate cfg973
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound973_pos)
    (hW_max := cycleBound973_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim973)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim973_all_k)

#print axioms cert_w6_dim973

end HermiteSVP.W6.TargetDim973
