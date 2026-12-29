import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim825

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 85`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-825` Global `#1` Target (`gamma = 16588721/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim825

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim825

def cfg825 : W6Config :=
  { maxDim := 825, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 85, tInner := 25 }

def gammaNum825 : Nat := 16588721
def gammaDen825 : Nat := 10000

def cycleBound825 : Nat := w6TotalCycles cfg825 825

def spaceBound825 : Nat :=
  fixedSpaceBits 825 825 (w6Image cfg825) gammaNum825 gammaDen825 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound825_le : cycleBound825 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound825 MAX_CYCLES = true)

private theorem cycleBound825_pos : 0 < cycleBound825 := by
  unfold cycleBound825 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim825 : W6SpaceOk 825 cfg825 spaceBound825 gammaNum825 gammaDen825 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg825 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound825 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum825 gammaDen825
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim825 :
    RiscvPrefixCertificate 825 (w6Image cfg825) cycleBound825 spaceBound825 gammaNum825 gammaDen825 :=
  w6_prefix_certificate cfg825
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound825_pos)
    (hW_max := cycleBound825_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim825)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim825_all_k)

#print axioms cert_w6_dim825

end HermiteSVP.W6.TargetDim825
