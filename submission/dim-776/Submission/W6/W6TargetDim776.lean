import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim776

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 92`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-776` Global `#1` Target (`gamma = 10714119/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim776

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim776

def cfg776 : W6Config :=
  { maxDim := 776, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 92, tInner := 25 }

def gammaNum776 : Nat := 10714119
def gammaDen776 : Nat := 10000

def cycleBound776 : Nat := w6TotalCycles cfg776 776

def spaceBound776 : Nat :=
  fixedSpaceBits 776 776 (w6Image cfg776) gammaNum776 gammaDen776 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound776_le : cycleBound776 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound776 MAX_CYCLES = true)

private theorem cycleBound776_pos : 0 < cycleBound776 := by
  unfold cycleBound776 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim776 : W6SpaceOk 776 cfg776 spaceBound776 gammaNum776 gammaDen776 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg776 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound776 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum776 gammaDen776
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim776 :
    RiscvPrefixCertificate 776 (w6Image cfg776) cycleBound776 spaceBound776 gammaNum776 gammaDen776 :=
  w6_prefix_certificate cfg776
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound776_pos)
    (hW_max := cycleBound776_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim776)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim776_all_k)

#print axioms cert_w6_dim776

end HermiteSVP.W6.TargetDim776
