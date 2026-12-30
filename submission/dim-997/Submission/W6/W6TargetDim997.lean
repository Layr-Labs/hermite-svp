import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim997

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 68`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-997` Global `#1` Target (`gamma = 77481394/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim997

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim997

def cfg997 : W6Config :=
  { maxDim := 997, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 68, tInner := 25 }

def gammaNum997 : Nat := 77481394
def gammaDen997 : Nat := 10000

def cycleBound997 : Nat := w6TotalCycles cfg997 997

def spaceBound997 : Nat :=
  fixedSpaceBits 997 997 (w6Image cfg997) gammaNum997 gammaDen997 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound997_le : cycleBound997 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound997 MAX_CYCLES = true)

private theorem cycleBound997_pos : 0 < cycleBound997 := by
  unfold cycleBound997 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim997 : W6SpaceOk 997 cfg997 spaceBound997 gammaNum997 gammaDen997 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg997 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound997 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum997 gammaDen997
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim997 :
    RiscvPrefixCertificate 997 (w6Image cfg997) cycleBound997 spaceBound997 gammaNum997 gammaDen997 :=
  w6_prefix_certificate cfg997
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound997_pos)
    (hW_max := cycleBound997_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim997)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim997_all_k)

#print axioms cert_w6_dim997

end HermiteSVP.W6.TargetDim997
