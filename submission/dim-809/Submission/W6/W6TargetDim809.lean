import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim809

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 87`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-809` Global `#1` Target (`gamma = 14381599/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim809

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim809

def cfg809 : W6Config :=
  { maxDim := 809, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 87, tInner := 25 }

def gammaNum809 : Nat := 14381599
def gammaDen809 : Nat := 10000

def cycleBound809 : Nat := w6TotalCycles cfg809 809

def spaceBound809 : Nat :=
  fixedSpaceBits 809 809 (w6Image cfg809) gammaNum809 gammaDen809 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound809_le : cycleBound809 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound809 MAX_CYCLES = true)

private theorem cycleBound809_pos : 0 < cycleBound809 := by
  unfold cycleBound809 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim809 : W6SpaceOk 809 cfg809 spaceBound809 gammaNum809 gammaDen809 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg809 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound809 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum809 gammaDen809
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim809 :
    RiscvPrefixCertificate 809 (w6Image cfg809) cycleBound809 spaceBound809 gammaNum809 gammaDen809 :=
  w6_prefix_certificate cfg809
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound809_pos)
    (hW_max := cycleBound809_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim809)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim809_all_k)

#print axioms cert_w6_dim809

end HermiteSVP.W6.TargetDim809
