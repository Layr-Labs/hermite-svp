import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim721

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 101`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-721` Global `#1` Target (`gamma = 6560680/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim721

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim721

def cfg721 : W6Config :=
  { maxDim := 721, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 101, tInner := 25 }

def gammaNum721 : Nat := 6560680
def gammaDen721 : Nat := 10000

def cycleBound721 : Nat := w6TotalCycles cfg721 721

def spaceBound721 : Nat :=
  fixedSpaceBits 721 721 (w6Image cfg721) gammaNum721 gammaDen721 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound721_le : cycleBound721 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound721 MAX_CYCLES = true)

private theorem cycleBound721_pos : 0 < cycleBound721 := by
  unfold cycleBound721 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim721 : W6SpaceOk 721 cfg721 spaceBound721 gammaNum721 gammaDen721 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg721 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound721 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum721 gammaDen721
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim721 :
    RiscvPrefixCertificate 721 (w6Image cfg721) cycleBound721 spaceBound721 gammaNum721 gammaDen721 :=
  w6_prefix_certificate cfg721
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound721_pos)
    (hW_max := cycleBound721_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim721)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim721_all_k)

#print axioms cert_w6_dim721

end HermiteSVP.W6.TargetDim721
