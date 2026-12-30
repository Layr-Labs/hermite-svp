import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim872

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 79`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-872` Global `#1` Target (`gamma = 25235544/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim872

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim872

def cfg872 : W6Config :=
  { maxDim := 872, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 79, tInner := 25 }

def gammaNum872 : Nat := 25235544
def gammaDen872 : Nat := 10000

def cycleBound872 : Nat := w6TotalCycles cfg872 872

def spaceBound872 : Nat :=
  fixedSpaceBits 872 872 (w6Image cfg872) gammaNum872 gammaDen872 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound872_le : cycleBound872 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound872 MAX_CYCLES = true)

private theorem cycleBound872_pos : 0 < cycleBound872 := by
  unfold cycleBound872 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim872 : W6SpaceOk 872 cfg872 spaceBound872 gammaNum872 gammaDen872 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg872 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound872 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum872 gammaDen872
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim872 :
    RiscvPrefixCertificate 872 (w6Image cfg872) cycleBound872 spaceBound872 gammaNum872 gammaDen872 :=
  w6_prefix_certificate cfg872
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound872_pos)
    (hW_max := cycleBound872_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim872)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim872_all_k)

#print axioms cert_w6_dim872

end HermiteSVP.W6.TargetDim872
