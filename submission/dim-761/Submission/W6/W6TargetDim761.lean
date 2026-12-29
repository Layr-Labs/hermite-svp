import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim761

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 94`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-761` Global `#1` Target (`gamma = 9372097/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim761

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim761

def cfg761 : W6Config :=
  { maxDim := 761, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 94, tInner := 25 }

def gammaNum761 : Nat := 9372097
def gammaDen761 : Nat := 10000

def cycleBound761 : Nat := w6TotalCycles cfg761 761

def spaceBound761 : Nat :=
  fixedSpaceBits 761 761 (w6Image cfg761) gammaNum761 gammaDen761 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound761_le : cycleBound761 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound761 MAX_CYCLES = true)

private theorem cycleBound761_pos : 0 < cycleBound761 := by
  unfold cycleBound761 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim761 : W6SpaceOk 761 cfg761 spaceBound761 gammaNum761 gammaDen761 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg761 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound761 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum761 gammaDen761
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim761 :
    RiscvPrefixCertificate 761 (w6Image cfg761) cycleBound761 spaceBound761 gammaNum761 gammaDen761 :=
  w6_prefix_certificate cfg761
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound761_pos)
    (hW_max := cycleBound761_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim761)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim761_all_k)

#print axioms cert_w6_dim761

end HermiteSVP.W6.TargetDim761
