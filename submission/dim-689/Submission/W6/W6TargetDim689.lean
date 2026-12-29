import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim689

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 107`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-689` Global `#1` Target (`gamma = 4933374/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim689

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim689

def cfg689 : W6Config :=
  { maxDim := 689, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 107, tInner := 25 }

def gammaNum689 : Nat := 4933374
def gammaDen689 : Nat := 10000

def cycleBound689 : Nat := w6TotalCycles cfg689 689

def spaceBound689 : Nat :=
  fixedSpaceBits 689 689 (w6Image cfg689) gammaNum689 gammaDen689 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound689_le : cycleBound689 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound689 MAX_CYCLES = true)

private theorem cycleBound689_pos : 0 < cycleBound689 := by
  unfold cycleBound689 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim689 : W6SpaceOk 689 cfg689 spaceBound689 gammaNum689 gammaDen689 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg689 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound689 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum689 gammaDen689
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim689 :
    RiscvPrefixCertificate 689 (w6Image cfg689) cycleBound689 spaceBound689 gammaNum689 gammaDen689 :=
  w6_prefix_certificate cfg689
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound689_pos)
    (hW_max := cycleBound689_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim689)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim689_all_k)

#print axioms cert_w6_dim689

end HermiteSVP.W6.TargetDim689
