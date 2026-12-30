import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim933

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 73`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-933` Global `#1` Target (`gamma = 43534330/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim933

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim933

def cfg933 : W6Config :=
  { maxDim := 933, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 73, tInner := 25 }

def gammaNum933 : Nat := 43534330
def gammaDen933 : Nat := 10000

def cycleBound933 : Nat := w6TotalCycles cfg933 933

def spaceBound933 : Nat :=
  fixedSpaceBits 933 933 (w6Image cfg933) gammaNum933 gammaDen933 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound933_le : cycleBound933 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound933 MAX_CYCLES = true)

private theorem cycleBound933_pos : 0 < cycleBound933 := by
  unfold cycleBound933 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim933 : W6SpaceOk 933 cfg933 spaceBound933 gammaNum933 gammaDen933 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg933 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound933 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum933 gammaDen933
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim933 :
    RiscvPrefixCertificate 933 (w6Image cfg933) cycleBound933 spaceBound933 gammaNum933 gammaDen933 :=
  w6_prefix_certificate cfg933
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound933_pos)
    (hW_max := cycleBound933_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim933)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim933_all_k)

#print axioms cert_w6_dim933

end HermiteSVP.W6.TargetDim933
