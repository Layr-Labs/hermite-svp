import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim679

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 44`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-679` Global `#1` Target (`gamma = 4401926/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim679

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim679

def cfg679 : W6Config :=
  { maxDim := 679, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 44, tInner := 25 }

def gammaNum679 : Nat := 4401926
def gammaDen679 : Nat := 10000

def cycleBound679 : Nat := w6TotalCycles cfg679 679

def spaceBound679 : Nat :=
  fixedSpaceBits 679 679 (w6Image cfg679) gammaNum679 gammaDen679 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound679_le : cycleBound679 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound679 MAX_CYCLES = true)

private theorem cycleBound679_pos : 0 < cycleBound679 := by
  unfold cycleBound679 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim679 : W6SpaceOk 679 cfg679 spaceBound679 gammaNum679 gammaDen679 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg679 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound679 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum679 gammaDen679
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim679 :
    RiscvPrefixCertificate 679 (w6Image cfg679) cycleBound679 spaceBound679 gammaNum679 gammaDen679 :=
  w6_prefix_certificate cfg679
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound679_pos)
    (hW_max := cycleBound679_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim679)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim679_all_k)

#print axioms cert_w6_dim679

end HermiteSVP.W6.TargetDim679
