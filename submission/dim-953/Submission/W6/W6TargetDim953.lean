import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim953

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 71`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-953` Global `#1` Target (`gamma = 52087122/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim953

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim953

def cfg953 : W6Config :=
  { maxDim := 953, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 71, tInner := 25 }

def gammaNum953 : Nat := 52087122
def gammaDen953 : Nat := 10000

def cycleBound953 : Nat := w6TotalCycles cfg953 953

def spaceBound953 : Nat :=
  fixedSpaceBits 953 953 (w6Image cfg953) gammaNum953 gammaDen953 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound953_le : cycleBound953 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound953 MAX_CYCLES = true)

private theorem cycleBound953_pos : 0 < cycleBound953 := by
  unfold cycleBound953 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim953 : W6SpaceOk 953 cfg953 spaceBound953 gammaNum953 gammaDen953 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg953 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound953 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum953 gammaDen953
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim953 :
    RiscvPrefixCertificate 953 (w6Image cfg953) cycleBound953 spaceBound953 gammaNum953 gammaDen953 :=
  w6_prefix_certificate cfg953
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound953_pos)
    (hW_max := cycleBound953_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim953)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim953_all_k)

#print axioms cert_w6_dim953

end HermiteSVP.W6.TargetDim953
