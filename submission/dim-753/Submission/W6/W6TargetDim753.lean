import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim753

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 95`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-753` Global `#1` Target (`gamma = 8726636/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim753

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim753

def cfg753 : W6Config :=
  { maxDim := 753, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 95, tInner := 25 }

def gammaNum753 : Nat := 8726636
def gammaDen753 : Nat := 10000

def cycleBound753 : Nat := w6TotalCycles cfg753 753

def spaceBound753 : Nat :=
  fixedSpaceBits 753 753 (w6Image cfg753) gammaNum753 gammaDen753 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound753_le : cycleBound753 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound753 MAX_CYCLES = true)

private theorem cycleBound753_pos : 0 < cycleBound753 := by
  unfold cycleBound753 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim753 : W6SpaceOk 753 cfg753 spaceBound753 gammaNum753 gammaDen753 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg753 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound753 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum753 gammaDen753
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim753 :
    RiscvPrefixCertificate 753 (w6Image cfg753) cycleBound753 spaceBound753 gammaNum753 gammaDen753 :=
  w6_prefix_certificate cfg753
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound753_pos)
    (hW_max := cycleBound753_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim753)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim753_all_k)

#print axioms cert_w6_dim753

end HermiteSVP.W6.TargetDim753
