import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim480

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 175`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-480` Global `#1` Target (`gamma = 769820/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim480

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim480

def cfg480 : W6Config :=
  { maxDim := 480, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 175, tInner := 25 }

def gammaNum480 : Nat := 769820
def gammaDen480 : Nat := 10000

def cycleBound480 : Nat := w6TotalCycles cfg480 480

def spaceBound480 : Nat :=
  fixedSpaceBits 480 480 (w6Image cfg480) gammaNum480 gammaDen480 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound480_le : cycleBound480 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound480 MAX_CYCLES = true)

private theorem cycleBound480_pos : 0 < cycleBound480 := by
  unfold cycleBound480 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim480 : W6SpaceOk 480 cfg480 spaceBound480 gammaNum480 gammaDen480 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg480 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound480 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum480 gammaDen480
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim480 :
    RiscvPrefixCertificate 480 (w6Image cfg480) cycleBound480 spaceBound480 gammaNum480 gammaDen480 :=
  w6_prefix_certificate cfg480
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound480_pos)
    (hW_max := cycleBound480_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim480)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim480_all_k)

#print axioms cert_w6_dim480

end HermiteSVP.W6.TargetDim480
