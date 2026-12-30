import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim868

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 80`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-868` Global `#1` Target (`gamma = 24349987/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim868

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim868

def cfg868 : W6Config :=
  { maxDim := 868, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 80, tInner := 25 }

def gammaNum868 : Nat := 24349987
def gammaDen868 : Nat := 10000

def cycleBound868 : Nat := w6TotalCycles cfg868 868

def spaceBound868 : Nat :=
  fixedSpaceBits 868 868 (w6Image cfg868) gammaNum868 gammaDen868 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound868_le : cycleBound868 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound868 MAX_CYCLES = true)

private theorem cycleBound868_pos : 0 < cycleBound868 := by
  unfold cycleBound868 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim868 : W6SpaceOk 868 cfg868 spaceBound868 gammaNum868 gammaDen868 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg868 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound868 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum868 gammaDen868
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim868 :
    RiscvPrefixCertificate 868 (w6Image cfg868) cycleBound868 spaceBound868 gammaNum868 gammaDen868 :=
  w6_prefix_certificate cfg868
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound868_pos)
    (hW_max := cycleBound868_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim868)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim868_all_k)

#print axioms cert_w6_dim868

end HermiteSVP.W6.TargetDim868
