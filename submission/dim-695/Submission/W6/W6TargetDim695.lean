import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim695

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 105`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-695` Global `#1` Target (`gamma = 5204099/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim695

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim695

def cfg695 : W6Config :=
  { maxDim := 695, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 105, tInner := 25 }

def gammaNum695 : Nat := 5204099
def gammaDen695 : Nat := 10000

def cycleBound695 : Nat := w6TotalCycles cfg695 695

def spaceBound695 : Nat :=
  fixedSpaceBits 695 695 (w6Image cfg695) gammaNum695 gammaDen695 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound695_le : cycleBound695 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound695 MAX_CYCLES = true)

private theorem cycleBound695_pos : 0 < cycleBound695 := by
  unfold cycleBound695 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim695 : W6SpaceOk 695 cfg695 spaceBound695 gammaNum695 gammaDen695 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg695 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound695 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum695 gammaDen695
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim695 :
    RiscvPrefixCertificate 695 (w6Image cfg695) cycleBound695 spaceBound695 gammaNum695 gammaDen695 :=
  w6_prefix_certificate cfg695
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound695_pos)
    (hW_max := cycleBound695_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim695)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim695_all_k)

#print axioms cert_w6_dim695

end HermiteSVP.W6.TargetDim695
