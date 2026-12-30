import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim949

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 72`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-949` Global `#1` Target (`gamma = 50244345/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim949

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim949

def cfg949 : W6Config :=
  { maxDim := 949, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 72, tInner := 25 }

def gammaNum949 : Nat := 50244345
def gammaDen949 : Nat := 10000

def cycleBound949 : Nat := w6TotalCycles cfg949 949

def spaceBound949 : Nat :=
  fixedSpaceBits 949 949 (w6Image cfg949) gammaNum949 gammaDen949 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound949_le : cycleBound949 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound949 MAX_CYCLES = true)

private theorem cycleBound949_pos : 0 < cycleBound949 := by
  unfold cycleBound949 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim949 : W6SpaceOk 949 cfg949 spaceBound949 gammaNum949 gammaDen949 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg949 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound949 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum949 gammaDen949
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim949 :
    RiscvPrefixCertificate 949 (w6Image cfg949) cycleBound949 spaceBound949 gammaNum949 gammaDen949 :=
  w6_prefix_certificate cfg949
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound949_pos)
    (hW_max := cycleBound949_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim949)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim949_all_k)

#print axioms cert_w6_dim949

end HermiteSVP.W6.TargetDim949
