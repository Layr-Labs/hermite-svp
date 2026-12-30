import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim962

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 70`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-962` Global `#1` Target (`gamma = 56479923/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim962

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim962

def cfg962 : W6Config :=
  { maxDim := 962, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 70, tInner := 25 }

def gammaNum962 : Nat := 56479923
def gammaDen962 : Nat := 10000

def cycleBound962 : Nat := w6TotalCycles cfg962 962

def spaceBound962 : Nat :=
  fixedSpaceBits 962 962 (w6Image cfg962) gammaNum962 gammaDen962 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound962_le : cycleBound962 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound962 MAX_CYCLES = true)

private theorem cycleBound962_pos : 0 < cycleBound962 := by
  unfold cycleBound962 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim962 : W6SpaceOk 962 cfg962 spaceBound962 gammaNum962 gammaDen962 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg962 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound962 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum962 gammaDen962
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim962 :
    RiscvPrefixCertificate 962 (w6Image cfg962) cycleBound962 spaceBound962 gammaNum962 gammaDen962 :=
  w6_prefix_certificate cfg962
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound962_pos)
    (hW_max := cycleBound962_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim962)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim962_all_k)

#print axioms cert_w6_dim962

end HermiteSVP.W6.TargetDim962
