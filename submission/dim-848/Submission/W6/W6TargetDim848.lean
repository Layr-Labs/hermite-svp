import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim848

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 82`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-848` Global `#1` Target (`gamma = 20368299/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim848

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim848

def cfg848 : W6Config :=
  { maxDim := 848, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 82, tInner := 25 }

def gammaNum848 : Nat := 20368299
def gammaDen848 : Nat := 10000

def cycleBound848 : Nat := w6TotalCycles cfg848 848

def spaceBound848 : Nat :=
  fixedSpaceBits 848 848 (w6Image cfg848) gammaNum848 gammaDen848 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound848_le : cycleBound848 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound848 MAX_CYCLES = true)

private theorem cycleBound848_pos : 0 < cycleBound848 := by
  unfold cycleBound848 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim848 : W6SpaceOk 848 cfg848 spaceBound848 gammaNum848 gammaDen848 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg848 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound848 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum848 gammaDen848
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim848 :
    RiscvPrefixCertificate 848 (w6Image cfg848) cycleBound848 spaceBound848 gammaNum848 gammaDen848 :=
  w6_prefix_certificate cfg848
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound848_pos)
    (hW_max := cycleBound848_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim848)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim848_all_k)

#print axioms cert_w6_dim848

end HermiteSVP.W6.TargetDim848
