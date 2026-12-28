import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim895

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 76`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-895` Global `#1` Target (`gamma = 32862227/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim895

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim895

def cfg895 : W6Config :=
  { maxDim := 895, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 76, tInner := 25 }

def gammaNum895 : Nat := 32862227
def gammaDen895 : Nat := 10000

def cycleBound895 : Nat := w6TotalCycles cfg895 895

def spaceBound895 : Nat :=
  fixedSpaceBits 895 895 (w6Image cfg895) gammaNum895 gammaDen895 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound895_le : cycleBound895 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound895 MAX_CYCLES = true)

private theorem cycleBound895_pos : 0 < cycleBound895 := by
  unfold cycleBound895 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim895 : W6SpaceOk 895 cfg895 spaceBound895 gammaNum895 gammaDen895 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg895 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound895 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum895 gammaDen895
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim895 :
    RiscvPrefixCertificate 895 (w6Image cfg895) cycleBound895 spaceBound895 gammaNum895 gammaDen895 :=
  w6_prefix_certificate cfg895
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound895_pos)
    (hW_max := cycleBound895_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim895)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim895_all_k)

#print axioms cert_w6_dim895

end HermiteSVP.W6.TargetDim895
