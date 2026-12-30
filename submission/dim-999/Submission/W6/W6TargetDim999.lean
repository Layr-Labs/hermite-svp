import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim999

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 67`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-999` Global `#1` Target (`gamma = 78961324/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim999

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim999

def cfg999 : W6Config :=
  { maxDim := 999, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 67, tInner := 25 }

def gammaNum999 : Nat := 78961324
def gammaDen999 : Nat := 10000

def cycleBound999 : Nat := w6TotalCycles cfg999 999

def spaceBound999 : Nat :=
  fixedSpaceBits 999 999 (w6Image cfg999) gammaNum999 gammaDen999 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound999_le : cycleBound999 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound999 MAX_CYCLES = true)

private theorem cycleBound999_pos : 0 < cycleBound999 := by
  unfold cycleBound999 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim999 : W6SpaceOk 999 cfg999 spaceBound999 gammaNum999 gammaDen999 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg999 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound999 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum999 gammaDen999
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim999 :
    RiscvPrefixCertificate 999 (w6Image cfg999) cycleBound999 spaceBound999 gammaNum999 gammaDen999 :=
  w6_prefix_certificate cfg999
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound999_pos)
    (hW_max := cycleBound999_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim999)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim999_all_k)

#print axioms cert_w6_dim999

end HermiteSVP.W6.TargetDim999
