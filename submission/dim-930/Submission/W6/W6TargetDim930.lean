import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim930

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 72`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-930` Global `#1` Target (`gamma = 45052736/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim930

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim930

def cfg930 : W6Config :=
  { maxDim := 930, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 72, tInner := 25 }

def gammaNum930 : Nat := 45052736
def gammaDen930 : Nat := 10000

def cycleBound930 : Nat := w6TotalCycles cfg930 930

def spaceBound930 : Nat :=
  fixedSpaceBits 930 930 (w6Image cfg930) gammaNum930 gammaDen930 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound930_le : cycleBound930 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound930 MAX_CYCLES = true)

private theorem cycleBound930_pos : 0 < cycleBound930 := by
  unfold cycleBound930 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim930 : W6SpaceOk 930 cfg930 spaceBound930 gammaNum930 gammaDen930 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg930 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound930 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum930 gammaDen930
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim930 :
    RiscvPrefixCertificate 930 (w6Image cfg930) cycleBound930 spaceBound930 gammaNum930 gammaDen930 :=
  w6_prefix_certificate cfg930
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound930_pos)
    (hW_max := cycleBound930_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim930)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim930_all_k)

#print axioms cert_w6_dim930

end HermiteSVP.W6.TargetDim930
