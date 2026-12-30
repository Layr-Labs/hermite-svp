import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim967

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 70`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-967` Global `#1` Target (`gamma = 59073278/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim967

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim967

def cfg967 : W6Config :=
  { maxDim := 967, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 70, tInner := 25 }

def gammaNum967 : Nat := 59073278
def gammaDen967 : Nat := 10000

def cycleBound967 : Nat := w6TotalCycles cfg967 967

def spaceBound967 : Nat :=
  fixedSpaceBits 967 967 (w6Image cfg967) gammaNum967 gammaDen967 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound967_le : cycleBound967 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound967 MAX_CYCLES = true)

private theorem cycleBound967_pos : 0 < cycleBound967 := by
  unfold cycleBound967 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim967 : W6SpaceOk 967 cfg967 spaceBound967 gammaNum967 gammaDen967 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg967 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound967 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum967 gammaDen967
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim967 :
    RiscvPrefixCertificate 967 (w6Image cfg967) cycleBound967 spaceBound967 gammaNum967 gammaDen967 :=
  w6_prefix_certificate cfg967
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound967_pos)
    (hW_max := cycleBound967_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim967)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim967_all_k)

#print axioms cert_w6_dim967

end HermiteSVP.W6.TargetDim967
