import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim730

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 99`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-730` Global `#1` Target (`gamma = 7108486/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim730

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim730

def cfg730 : W6Config :=
  { maxDim := 730, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 99, tInner := 25 }

def gammaNum730 : Nat := 7108486
def gammaDen730 : Nat := 10000

def cycleBound730 : Nat := w6TotalCycles cfg730 730

def spaceBound730 : Nat :=
  fixedSpaceBits 730 730 (w6Image cfg730) gammaNum730 gammaDen730 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound730_le : cycleBound730 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound730 MAX_CYCLES = true)

private theorem cycleBound730_pos : 0 < cycleBound730 := by
  unfold cycleBound730 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim730 : W6SpaceOk 730 cfg730 spaceBound730 gammaNum730 gammaDen730 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg730 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound730 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum730 gammaDen730
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim730 :
    RiscvPrefixCertificate 730 (w6Image cfg730) cycleBound730 spaceBound730 gammaNum730 gammaDen730 :=
  w6_prefix_certificate cfg730
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound730_pos)
    (hW_max := cycleBound730_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim730)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim730_all_k)

#print axioms cert_w6_dim730

end HermiteSVP.W6.TargetDim730
