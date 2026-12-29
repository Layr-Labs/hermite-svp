import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim737

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 98`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-737` Global `#1` Target (`gamma = 7566248/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim737

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim737

def cfg737 : W6Config :=
  { maxDim := 737, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 98, tInner := 25 }

def gammaNum737 : Nat := 7566248
def gammaDen737 : Nat := 10000

def cycleBound737 : Nat := w6TotalCycles cfg737 737

def spaceBound737 : Nat :=
  fixedSpaceBits 737 737 (w6Image cfg737) gammaNum737 gammaDen737 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound737_le : cycleBound737 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound737 MAX_CYCLES = true)

private theorem cycleBound737_pos : 0 < cycleBound737 := by
  unfold cycleBound737 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim737 : W6SpaceOk 737 cfg737 spaceBound737 gammaNum737 gammaDen737 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg737 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound737 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum737 gammaDen737
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim737 :
    RiscvPrefixCertificate 737 (w6Image cfg737) cycleBound737 spaceBound737 gammaNum737 gammaDen737 :=
  w6_prefix_certificate cfg737
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound737_pos)
    (hW_max := cycleBound737_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim737)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim737_all_k)

#print axioms cert_w6_dim737

end HermiteSVP.W6.TargetDim737
