import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim786

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 90`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-786` Global `#1` Target (`gamma = 11713585/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim786

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim786

def cfg786 : W6Config :=
  { maxDim := 786, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 90, tInner := 25 }

def gammaNum786 : Nat := 11713585
def gammaDen786 : Nat := 10000

def cycleBound786 : Nat := w6TotalCycles cfg786 786

def spaceBound786 : Nat :=
  fixedSpaceBits 786 786 (w6Image cfg786) gammaNum786 gammaDen786 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound786_le : cycleBound786 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound786 MAX_CYCLES = true)

private theorem cycleBound786_pos : 0 < cycleBound786 := by
  unfold cycleBound786 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim786 : W6SpaceOk 786 cfg786 spaceBound786 gammaNum786 gammaDen786 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg786 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound786 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum786 gammaDen786
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim786 :
    RiscvPrefixCertificate 786 (w6Image cfg786) cycleBound786 spaceBound786 gammaNum786 gammaDen786 :=
  w6_prefix_certificate cfg786
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound786_pos)
    (hW_max := cycleBound786_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim786)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim786_all_k)

#print axioms cert_w6_dim786

end HermiteSVP.W6.TargetDim786
