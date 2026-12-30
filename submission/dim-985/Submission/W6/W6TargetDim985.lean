import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim985

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 69`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-985` Global `#1` Target (`gamma = 69483889/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim985

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim985

def cfg985 : W6Config :=
  { maxDim := 985, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 69, tInner := 25 }

def gammaNum985 : Nat := 69483889
def gammaDen985 : Nat := 10000

def cycleBound985 : Nat := w6TotalCycles cfg985 985

def spaceBound985 : Nat :=
  fixedSpaceBits 985 985 (w6Image cfg985) gammaNum985 gammaDen985 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound985_le : cycleBound985 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound985 MAX_CYCLES = true)

private theorem cycleBound985_pos : 0 < cycleBound985 := by
  unfold cycleBound985 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim985 : W6SpaceOk 985 cfg985 spaceBound985 gammaNum985 gammaDen985 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg985 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound985 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum985 gammaDen985
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim985 :
    RiscvPrefixCertificate 985 (w6Image cfg985) cycleBound985 spaceBound985 gammaNum985 gammaDen985 :=
  w6_prefix_certificate cfg985
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound985_pos)
    (hW_max := cycleBound985_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim985)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim985_all_k)

#print axioms cert_w6_dim985

end HermiteSVP.W6.TargetDim985
