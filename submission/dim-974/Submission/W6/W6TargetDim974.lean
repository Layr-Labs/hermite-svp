import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim974

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 68`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-974` Global `#1` Target (`gamma = 67140727/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim974

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim974

def cfg974 : W6Config :=
  { maxDim := 974, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 68, tInner := 25 }

def gammaNum974 : Nat := 67140727
def gammaDen974 : Nat := 10000

def cycleBound974 : Nat := w6TotalCycles cfg974 974

def spaceBound974 : Nat :=
  fixedSpaceBits 974 974 (w6Image cfg974) gammaNum974 gammaDen974 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound974_le : cycleBound974 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound974 MAX_CYCLES = true)

private theorem cycleBound974_pos : 0 < cycleBound974 := by
  unfold cycleBound974 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim974 : W6SpaceOk 974 cfg974 spaceBound974 gammaNum974 gammaDen974 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg974 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound974 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum974 gammaDen974
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim974 :
    RiscvPrefixCertificate 974 (w6Image cfg974) cycleBound974 spaceBound974 gammaNum974 gammaDen974 :=
  w6_prefix_certificate cfg974
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound974_pos)
    (hW_max := cycleBound974_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim974)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim974_all_k)

#print axioms cert_w6_dim974

end HermiteSVP.W6.TargetDim974
