import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim879

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 79`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-879` Global `#1` Target (`gamma = 26863451/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim879

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim879

def cfg879 : W6Config :=
  { maxDim := 879, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 79, tInner := 25 }

def gammaNum879 : Nat := 26863451
def gammaDen879 : Nat := 10000

def cycleBound879 : Nat := w6TotalCycles cfg879 879

def spaceBound879 : Nat :=
  fixedSpaceBits 879 879 (w6Image cfg879) gammaNum879 gammaDen879 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound879_le : cycleBound879 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound879 MAX_CYCLES = true)

private theorem cycleBound879_pos : 0 < cycleBound879 := by
  unfold cycleBound879 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim879 : W6SpaceOk 879 cfg879 spaceBound879 gammaNum879 gammaDen879 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg879 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound879 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum879 gammaDen879
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim879 :
    RiscvPrefixCertificate 879 (w6Image cfg879) cycleBound879 spaceBound879 gammaNum879 gammaDen879 :=
  w6_prefix_certificate cfg879
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound879_pos)
    (hW_max := cycleBound879_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim879)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim879_all_k)

#print axioms cert_w6_dim879

end HermiteSVP.W6.TargetDim879
