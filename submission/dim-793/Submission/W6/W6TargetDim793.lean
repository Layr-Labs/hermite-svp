import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim793

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 89`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-793` Global `#1` Target (`gamma = 12468421/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim793

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim793

def cfg793 : W6Config :=
  { maxDim := 793, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 89, tInner := 25 }

def gammaNum793 : Nat := 12468421
def gammaDen793 : Nat := 10000

def cycleBound793 : Nat := w6TotalCycles cfg793 793

def spaceBound793 : Nat :=
  fixedSpaceBits 793 793 (w6Image cfg793) gammaNum793 gammaDen793 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound793_le : cycleBound793 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound793 MAX_CYCLES = true)

private theorem cycleBound793_pos : 0 < cycleBound793 := by
  unfold cycleBound793 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim793 : W6SpaceOk 793 cfg793 spaceBound793 gammaNum793 gammaDen793 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg793 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound793 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum793 gammaDen793
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim793 :
    RiscvPrefixCertificate 793 (w6Image cfg793) cycleBound793 spaceBound793 gammaNum793 gammaDen793 :=
  w6_prefix_certificate cfg793
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound793_pos)
    (hW_max := cycleBound793_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim793)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim793_all_k)

#print axioms cert_w6_dim793

end HermiteSVP.W6.TargetDim793
