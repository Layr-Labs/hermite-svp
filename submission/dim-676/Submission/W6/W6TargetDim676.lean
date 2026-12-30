import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim676

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 44`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-676` Global `#1` Target (`gamma = 4286384/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim676

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim676

def cfg676 : W6Config :=
  { maxDim := 676, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 44, tInner := 25 }

def gammaNum676 : Nat := 4286384
def gammaDen676 : Nat := 10000

def cycleBound676 : Nat := w6TotalCycles cfg676 676

def spaceBound676 : Nat :=
  fixedSpaceBits 676 676 (w6Image cfg676) gammaNum676 gammaDen676 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound676_le : cycleBound676 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound676 MAX_CYCLES = true)

private theorem cycleBound676_pos : 0 < cycleBound676 := by
  unfold cycleBound676 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim676 : W6SpaceOk 676 cfg676 spaceBound676 gammaNum676 gammaDen676 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg676 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound676 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum676 gammaDen676
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim676 :
    RiscvPrefixCertificate 676 (w6Image cfg676) cycleBound676 spaceBound676 gammaNum676 gammaDen676 :=
  w6_prefix_certificate cfg676
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound676_pos)
    (hW_max := cycleBound676_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim676)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim676_all_k)

#print axioms cert_w6_dim676

end HermiteSVP.W6.TargetDim676
