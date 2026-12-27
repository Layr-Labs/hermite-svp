import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim1013

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 65`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-1013` Global `#1` Target (`gamma = 96184758/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1013

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim1013

def cfg1013 : W6Config :=
  { maxDim := 1013, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 65, tInner := 25 }

def gammaNum1013 : Nat := 96184758
def gammaDen1013 : Nat := 10000

def cycleBound1013 : Nat := w6TotalCycles cfg1013 1013

def spaceBound1013 : Nat :=
  fixedSpaceBits 1013 1013 (w6Image cfg1013) gammaNum1013 gammaDen1013 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1013_le : cycleBound1013 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1013 MAX_CYCLES = true)

private theorem cycleBound1013_pos : 0 < cycleBound1013 := by
  unfold cycleBound1013 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1013 : W6SpaceOk 1013 cfg1013 spaceBound1013 gammaNum1013 gammaDen1013 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg1013 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1013 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum1013 gammaDen1013
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1013 :
    RiscvPrefixCertificate 1013 (w6Image cfg1013) cycleBound1013 spaceBound1013 gammaNum1013 gammaDen1013 :=
  w6_prefix_certificate cfg1013
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1013_pos)
    (hW_max := cycleBound1013_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1013)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim1013_all_k)

#print axioms cert_w6_dim1013

end HermiteSVP.W6.TargetDim1013
