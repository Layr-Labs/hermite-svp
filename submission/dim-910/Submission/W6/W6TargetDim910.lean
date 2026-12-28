import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim910

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 74`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-910` Global `#1` Target (`gamma = 37616617/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim910

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim910

def cfg910 : W6Config :=
  { maxDim := 910, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 74, tInner := 25 }

def gammaNum910 : Nat := 37616617
def gammaDen910 : Nat := 10000

def cycleBound910 : Nat := w6TotalCycles cfg910 910

def spaceBound910 : Nat :=
  fixedSpaceBits 910 910 (w6Image cfg910) gammaNum910 gammaDen910 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound910_le : cycleBound910 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound910 MAX_CYCLES = true)

private theorem cycleBound910_pos : 0 < cycleBound910 := by
  unfold cycleBound910 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim910 : W6SpaceOk 910 cfg910 spaceBound910 gammaNum910 gammaDen910 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg910 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound910 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum910 gammaDen910
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim910 :
    RiscvPrefixCertificate 910 (w6Image cfg910) cycleBound910 spaceBound910 gammaNum910 gammaDen910 :=
  w6_prefix_certificate cfg910
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound910_pos)
    (hW_max := cycleBound910_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim910)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim910_all_k)

#print axioms cert_w6_dim910

end HermiteSVP.W6.TargetDim910
