import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim957

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 70`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-957` Global `#1` Target (`gamma = 57510873/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim957

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim957

def cfg957 : W6Config :=
  { maxDim := 957, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 70, tInner := 25 }

def gammaNum957 : Nat := 57510873
def gammaDen957 : Nat := 10000

def cycleBound957 : Nat := w6TotalCycles cfg957 957

def spaceBound957 : Nat :=
  fixedSpaceBits 957 957 (w6Image cfg957) gammaNum957 gammaDen957 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound957_le : cycleBound957 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound957 MAX_CYCLES = true)

private theorem cycleBound957_pos : 0 < cycleBound957 := by
  unfold cycleBound957 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim957 : W6SpaceOk 957 cfg957 spaceBound957 gammaNum957 gammaDen957 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg957 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound957 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum957 gammaDen957
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim957 :
    RiscvPrefixCertificate 957 (w6Image cfg957) cycleBound957 spaceBound957 gammaNum957 gammaDen957 :=
  w6_prefix_certificate cfg957
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound957_pos)
    (hW_max := cycleBound957_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim957)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim957_all_k)

#print axioms cert_w6_dim957

end HermiteSVP.W6.TargetDim957
