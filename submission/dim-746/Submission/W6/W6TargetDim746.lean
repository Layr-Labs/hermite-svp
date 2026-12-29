import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim746

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 96`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-746` Global `#1` Target (`gamma = 8198497/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim746

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim746

def cfg746 : W6Config :=
  { maxDim := 746, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 96, tInner := 25 }

def gammaNum746 : Nat := 8198497
def gammaDen746 : Nat := 10000

def cycleBound746 : Nat := w6TotalCycles cfg746 746

def spaceBound746 : Nat :=
  fixedSpaceBits 746 746 (w6Image cfg746) gammaNum746 gammaDen746 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound746_le : cycleBound746 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound746 MAX_CYCLES = true)

private theorem cycleBound746_pos : 0 < cycleBound746 := by
  unfold cycleBound746 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim746 : W6SpaceOk 746 cfg746 spaceBound746 gammaNum746 gammaDen746 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg746 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound746 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum746 gammaDen746
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim746 :
    RiscvPrefixCertificate 746 (w6Image cfg746) cycleBound746 spaceBound746 gammaNum746 gammaDen746 :=
  w6_prefix_certificate cfg746
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound746_pos)
    (hW_max := cycleBound746_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim746)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim746_all_k)

#print axioms cert_w6_dim746

end HermiteSVP.W6.TargetDim746
