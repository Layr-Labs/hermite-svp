import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim783

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 91`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-783` Global `#1` Target (`gamma = 11404244/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim783

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim783

def cfg783 : W6Config :=
  { maxDim := 783, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 91, tInner := 25 }

def gammaNum783 : Nat := 11404244
def gammaDen783 : Nat := 10000

def cycleBound783 : Nat := w6TotalCycles cfg783 783

def spaceBound783 : Nat :=
  fixedSpaceBits 783 783 (w6Image cfg783) gammaNum783 gammaDen783 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound783_le : cycleBound783 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound783 MAX_CYCLES = true)

private theorem cycleBound783_pos : 0 < cycleBound783 := by
  unfold cycleBound783 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim783 : W6SpaceOk 783 cfg783 spaceBound783 gammaNum783 gammaDen783 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg783 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound783 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum783 gammaDen783
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim783 :
    RiscvPrefixCertificate 783 (w6Image cfg783) cycleBound783 spaceBound783 gammaNum783 gammaDen783 :=
  w6_prefix_certificate cfg783
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound783_pos)
    (hW_max := cycleBound783_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim783)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim783_all_k)

#print axioms cert_w6_dim783

end HermiteSVP.W6.TargetDim783
