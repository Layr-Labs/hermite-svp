import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim869

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 80`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-869` Global `#1` Target (`gamma = 24568380/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim869

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim869

def cfg869 : W6Config :=
  { maxDim := 869, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 80, tInner := 25 }

def gammaNum869 : Nat := 24568380
def gammaDen869 : Nat := 10000

def cycleBound869 : Nat := w6TotalCycles cfg869 869

def spaceBound869 : Nat :=
  fixedSpaceBits 869 869 (w6Image cfg869) gammaNum869 gammaDen869 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound869_le : cycleBound869 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound869 MAX_CYCLES = true)

private theorem cycleBound869_pos : 0 < cycleBound869 := by
  unfold cycleBound869 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim869 : W6SpaceOk 869 cfg869 spaceBound869 gammaNum869 gammaDen869 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg869 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound869 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum869 gammaDen869
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim869 :
    RiscvPrefixCertificate 869 (w6Image cfg869) cycleBound869 spaceBound869 gammaNum869 gammaDen869 :=
  w6_prefix_certificate cfg869
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound869_pos)
    (hW_max := cycleBound869_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim869)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim869_all_k)

#print axioms cert_w6_dim869

end HermiteSVP.W6.TargetDim869
