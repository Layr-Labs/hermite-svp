import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim804

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 88`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-804` Global `#1` Target (`gamma = 13754122/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim804

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim804

def cfg804 : W6Config :=
  { maxDim := 804, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 88, tInner := 25 }

def gammaNum804 : Nat := 13754122
def gammaDen804 : Nat := 10000

def cycleBound804 : Nat := w6TotalCycles cfg804 804

def spaceBound804 : Nat :=
  fixedSpaceBits 804 804 (w6Image cfg804) gammaNum804 gammaDen804 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound804_le : cycleBound804 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound804 MAX_CYCLES = true)

private theorem cycleBound804_pos : 0 < cycleBound804 := by
  unfold cycleBound804 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim804 : W6SpaceOk 804 cfg804 spaceBound804 gammaNum804 gammaDen804 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg804 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound804 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum804 gammaDen804
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim804 :
    RiscvPrefixCertificate 804 (w6Image cfg804) cycleBound804 spaceBound804 gammaNum804 gammaDen804 :=
  w6_prefix_certificate cfg804
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound804_pos)
    (hW_max := cycleBound804_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim804)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim804_all_k)

#print axioms cert_w6_dim804

end HermiteSVP.W6.TargetDim804
