import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim718

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 101`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-718` Global `#1` Target (`gamma = 6387551/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim718

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim718

def cfg718 : W6Config :=
  { maxDim := 718, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 101, tInner := 25 }

def gammaNum718 : Nat := 6387551
def gammaDen718 : Nat := 10000

def cycleBound718 : Nat := w6TotalCycles cfg718 718

def spaceBound718 : Nat :=
  fixedSpaceBits 718 718 (w6Image cfg718) gammaNum718 gammaDen718 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound718_le : cycleBound718 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound718 MAX_CYCLES = true)

private theorem cycleBound718_pos : 0 < cycleBound718 := by
  unfold cycleBound718 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim718 : W6SpaceOk 718 cfg718 spaceBound718 gammaNum718 gammaDen718 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg718 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound718 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum718 gammaDen718
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim718 :
    RiscvPrefixCertificate 718 (w6Image cfg718) cycleBound718 spaceBound718 gammaNum718 gammaDen718 :=
  w6_prefix_certificate cfg718
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound718_pos)
    (hW_max := cycleBound718_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim718)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim718_all_k)

#print axioms cert_w6_dim718

end HermiteSVP.W6.TargetDim718
