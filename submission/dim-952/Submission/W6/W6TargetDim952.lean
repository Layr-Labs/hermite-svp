import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim952

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 71`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-952` Global `#1` Target (`gamma = 51622312/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim952

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim952

def cfg952 : W6Config :=
  { maxDim := 952, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 71, tInner := 25 }

def gammaNum952 : Nat := 51622312
def gammaDen952 : Nat := 10000

def cycleBound952 : Nat := w6TotalCycles cfg952 952

def spaceBound952 : Nat :=
  fixedSpaceBits 952 952 (w6Image cfg952) gammaNum952 gammaDen952 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound952_le : cycleBound952 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound952 MAX_CYCLES = true)

private theorem cycleBound952_pos : 0 < cycleBound952 := by
  unfold cycleBound952 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim952 : W6SpaceOk 952 cfg952 spaceBound952 gammaNum952 gammaDen952 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg952 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound952 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum952 gammaDen952
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim952 :
    RiscvPrefixCertificate 952 (w6Image cfg952) cycleBound952 spaceBound952 gammaNum952 gammaDen952 :=
  w6_prefix_certificate cfg952
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound952_pos)
    (hW_max := cycleBound952_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim952)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim952_all_k)

#print axioms cert_w6_dim952

end HermiteSVP.W6.TargetDim952
