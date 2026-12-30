import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim904

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 76`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-904` Global `#1` Target (`gamma = 33586213/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim904

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim904

def cfg904 : W6Config :=
  { maxDim := 904, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 76, tInner := 25 }

def gammaNum904 : Nat := 33586213
def gammaDen904 : Nat := 10000

def cycleBound904 : Nat := w6TotalCycles cfg904 904

def spaceBound904 : Nat :=
  fixedSpaceBits 904 904 (w6Image cfg904) gammaNum904 gammaDen904 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound904_le : cycleBound904 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound904 MAX_CYCLES = true)

private theorem cycleBound904_pos : 0 < cycleBound904 := by
  unfold cycleBound904 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim904 : W6SpaceOk 904 cfg904 spaceBound904 gammaNum904 gammaDen904 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg904 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound904 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum904 gammaDen904
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim904 :
    RiscvPrefixCertificate 904 (w6Image cfg904) cycleBound904 spaceBound904 gammaNum904 gammaDen904 :=
  w6_prefix_certificate cfg904
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound904_pos)
    (hW_max := cycleBound904_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim904)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim904_all_k)

#print axioms cert_w6_dim904

end HermiteSVP.W6.TargetDim904
