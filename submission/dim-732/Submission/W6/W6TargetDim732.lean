import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim732

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 99`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-732` Global `#1` Target (`gamma = 7236365/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim732

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim732

def cfg732 : W6Config :=
  { maxDim := 732, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 99, tInner := 25 }

def gammaNum732 : Nat := 7236365
def gammaDen732 : Nat := 10000

def cycleBound732 : Nat := w6TotalCycles cfg732 732

def spaceBound732 : Nat :=
  fixedSpaceBits 732 732 (w6Image cfg732) gammaNum732 gammaDen732 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound732_le : cycleBound732 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound732 MAX_CYCLES = true)

private theorem cycleBound732_pos : 0 < cycleBound732 := by
  unfold cycleBound732 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim732 : W6SpaceOk 732 cfg732 spaceBound732 gammaNum732 gammaDen732 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg732 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound732 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum732 gammaDen732
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim732 :
    RiscvPrefixCertificate 732 (w6Image cfg732) cycleBound732 spaceBound732 gammaNum732 gammaDen732 :=
  w6_prefix_certificate cfg732
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound732_pos)
    (hW_max := cycleBound732_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim732)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim732_all_k)

#print axioms cert_w6_dim732

end HermiteSVP.W6.TargetDim732
