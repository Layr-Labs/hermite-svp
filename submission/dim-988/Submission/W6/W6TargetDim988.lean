import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim988

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 67`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-988` Global `#1` Target (`gamma = 76311437/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim988

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim988

def cfg988 : W6Config :=
  { maxDim := 988, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 67, tInner := 25 }

def gammaNum988 : Nat := 76311437
def gammaDen988 : Nat := 10000

def cycleBound988 : Nat := w6TotalCycles cfg988 988

def spaceBound988 : Nat :=
  fixedSpaceBits 988 988 (w6Image cfg988) gammaNum988 gammaDen988 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound988_le : cycleBound988 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound988 MAX_CYCLES = true)

private theorem cycleBound988_pos : 0 < cycleBound988 := by
  unfold cycleBound988 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim988 : W6SpaceOk 988 cfg988 spaceBound988 gammaNum988 gammaDen988 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg988 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound988 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum988 gammaDen988
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim988 :
    RiscvPrefixCertificate 988 (w6Image cfg988) cycleBound988 spaceBound988 gammaNum988 gammaDen988 :=
  w6_prefix_certificate cfg988
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound988_pos)
    (hW_max := cycleBound988_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim988)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim988_all_k)

#print axioms cert_w6_dim988

end HermiteSVP.W6.TargetDim988
