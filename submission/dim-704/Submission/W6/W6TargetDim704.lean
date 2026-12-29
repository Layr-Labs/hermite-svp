import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim704

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 104`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-704` Global `#1` Target (`gamma = 5638413/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim704

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim704

def cfg704 : W6Config :=
  { maxDim := 704, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 104, tInner := 25 }

def gammaNum704 : Nat := 5638413
def gammaDen704 : Nat := 10000

def cycleBound704 : Nat := w6TotalCycles cfg704 704

def spaceBound704 : Nat :=
  fixedSpaceBits 704 704 (w6Image cfg704) gammaNum704 gammaDen704 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound704_le : cycleBound704 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound704 MAX_CYCLES = true)

private theorem cycleBound704_pos : 0 < cycleBound704 := by
  unfold cycleBound704 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim704 : W6SpaceOk 704 cfg704 spaceBound704 gammaNum704 gammaDen704 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg704 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound704 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum704 gammaDen704
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim704 :
    RiscvPrefixCertificate 704 (w6Image cfg704) cycleBound704 spaceBound704 gammaNum704 gammaDen704 :=
  w6_prefix_certificate cfg704
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound704_pos)
    (hW_max := cycleBound704_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim704)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim704_all_k)

#print axioms cert_w6_dim704

end HermiteSVP.W6.TargetDim704
