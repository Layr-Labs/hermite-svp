import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim693

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 106`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-693` Global `#1` Target (`gamma = 5112240/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim693

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim693

def cfg693 : W6Config :=
  { maxDim := 693, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 106, tInner := 25 }

def gammaNum693 : Nat := 5112240
def gammaDen693 : Nat := 10000

def cycleBound693 : Nat := w6TotalCycles cfg693 693

def spaceBound693 : Nat :=
  fixedSpaceBits 693 693 (w6Image cfg693) gammaNum693 gammaDen693 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound693_le : cycleBound693 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound693 MAX_CYCLES = true)

private theorem cycleBound693_pos : 0 < cycleBound693 := by
  unfold cycleBound693 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim693 : W6SpaceOk 693 cfg693 spaceBound693 gammaNum693 gammaDen693 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg693 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound693 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum693 gammaDen693
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim693 :
    RiscvPrefixCertificate 693 (w6Image cfg693) cycleBound693 spaceBound693 gammaNum693 gammaDen693 :=
  w6_prefix_certificate cfg693
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound693_pos)
    (hW_max := cycleBound693_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim693)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim693_all_k)

#print axioms cert_w6_dim693

end HermiteSVP.W6.TargetDim693
