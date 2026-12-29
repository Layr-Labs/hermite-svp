import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim739

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 97`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-739` Global `#1` Target (`gamma = 7702386/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim739

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim739

def cfg739 : W6Config :=
  { maxDim := 739, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 97, tInner := 25 }

def gammaNum739 : Nat := 7702386
def gammaDen739 : Nat := 10000

def cycleBound739 : Nat := w6TotalCycles cfg739 739

def spaceBound739 : Nat :=
  fixedSpaceBits 739 739 (w6Image cfg739) gammaNum739 gammaDen739 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound739_le : cycleBound739 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound739 MAX_CYCLES = true)

private theorem cycleBound739_pos : 0 < cycleBound739 := by
  unfold cycleBound739 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim739 : W6SpaceOk 739 cfg739 spaceBound739 gammaNum739 gammaDen739 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg739 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound739 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum739 gammaDen739
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim739 :
    RiscvPrefixCertificate 739 (w6Image cfg739) cycleBound739 spaceBound739 gammaNum739 gammaDen739 :=
  w6_prefix_certificate cfg739
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound739_pos)
    (hW_max := cycleBound739_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim739)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim739_all_k)

#print axioms cert_w6_dim739

end HermiteSVP.W6.TargetDim739
