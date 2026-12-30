import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim674

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 169`, `T = 44`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-674` Global `#1` Target (`gamma = 4211048/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim674

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim674

def cfg674 : W6Config :=
  { maxDim := 674, b0 := 45, b1 := 90, b2 := 114, beta := 169, tours := 44, tInner := 25 }

def gammaNum674 : Nat := 4211048
def gammaDen674 : Nat := 10000

def cycleBound674 : Nat := w6TotalCycles cfg674 674

def spaceBound674 : Nat :=
  fixedSpaceBits 674 674 (w6Image cfg674) gammaNum674 gammaDen674 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound674_le : cycleBound674 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound674 MAX_CYCLES = true)

private theorem cycleBound674_pos : 0 < cycleBound674 := by
  unfold cycleBound674 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim674 : W6SpaceOk 674 cfg674 spaceBound674 gammaNum674 gammaDen674 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg674 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound674 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum674 gammaDen674
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim674 :
    RiscvPrefixCertificate 674 (w6Image cfg674) cycleBound674 spaceBound674 gammaNum674 gammaDen674 :=
  w6_prefix_certificate cfg674
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound674_pos)
    (hW_max := cycleBound674_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim674)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim674_all_k)

#print axioms cert_w6_dim674

end HermiteSVP.W6.TargetDim674
