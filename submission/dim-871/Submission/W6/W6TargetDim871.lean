import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim871

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 78`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-871` Global `#1` Target (`gamma = 26478502/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim871

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim871

def cfg871 : W6Config :=
  { maxDim := 871, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 78, tInner := 25 }

def gammaNum871 : Nat := 26478502
def gammaDen871 : Nat := 10000

def cycleBound871 : Nat := w6TotalCycles cfg871 871

def spaceBound871 : Nat :=
  fixedSpaceBits 871 871 (w6Image cfg871) gammaNum871 gammaDen871 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound871_le : cycleBound871 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound871 MAX_CYCLES = true)

private theorem cycleBound871_pos : 0 < cycleBound871 := by
  unfold cycleBound871 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim871 : W6SpaceOk 871 cfg871 spaceBound871 gammaNum871 gammaDen871 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg871 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound871 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum871 gammaDen871
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim871 :
    RiscvPrefixCertificate 871 (w6Image cfg871) cycleBound871 spaceBound871 gammaNum871 gammaDen871 :=
  w6_prefix_certificate cfg871
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound871_pos)
    (hW_max := cycleBound871_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim871)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim871_all_k)

#print axioms cert_w6_dim871

end HermiteSVP.W6.TargetDim871
