import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim723

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 100`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-723` Global `#1` Target (`gamma = 6678496/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim723

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim723

def cfg723 : W6Config :=
  { maxDim := 723, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 100, tInner := 25 }

def gammaNum723 : Nat := 6678496
def gammaDen723 : Nat := 10000

def cycleBound723 : Nat := w6TotalCycles cfg723 723

def spaceBound723 : Nat :=
  fixedSpaceBits 723 723 (w6Image cfg723) gammaNum723 gammaDen723 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound723_le : cycleBound723 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound723 MAX_CYCLES = true)

private theorem cycleBound723_pos : 0 < cycleBound723 := by
  unfold cycleBound723 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim723 : W6SpaceOk 723 cfg723 spaceBound723 gammaNum723 gammaDen723 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg723 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound723 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum723 gammaDen723
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim723 :
    RiscvPrefixCertificate 723 (w6Image cfg723) cycleBound723 spaceBound723 gammaNum723 gammaDen723 :=
  w6_prefix_certificate cfg723
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound723_pos)
    (hW_max := cycleBound723_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim723)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim723_all_k)

#print axioms cert_w6_dim723

end HermiteSVP.W6.TargetDim723
