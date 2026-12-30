import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim873

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 79`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-873` Global `#1` Target (`gamma = 25461902/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim873

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim873

def cfg873 : W6Config :=
  { maxDim := 873, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 79, tInner := 25 }

def gammaNum873 : Nat := 25461902
def gammaDen873 : Nat := 10000

def cycleBound873 : Nat := w6TotalCycles cfg873 873

def spaceBound873 : Nat :=
  fixedSpaceBits 873 873 (w6Image cfg873) gammaNum873 gammaDen873 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound873_le : cycleBound873 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound873 MAX_CYCLES = true)

private theorem cycleBound873_pos : 0 < cycleBound873 := by
  unfold cycleBound873 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim873 : W6SpaceOk 873 cfg873 spaceBound873 gammaNum873 gammaDen873 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg873 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound873 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum873 gammaDen873
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim873 :
    RiscvPrefixCertificate 873 (w6Image cfg873) cycleBound873 spaceBound873 gammaNum873 gammaDen873 :=
  w6_prefix_certificate cfg873
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound873_pos)
    (hW_max := cycleBound873_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim873)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim873_all_k)

#print axioms cert_w6_dim873

end HermiteSVP.W6.TargetDim873
