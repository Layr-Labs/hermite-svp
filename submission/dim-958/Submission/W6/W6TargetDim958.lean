import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim958

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 70`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-958` Global `#1` Target (`gamma = 58033356/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim958

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim958

def cfg958 : W6Config :=
  { maxDim := 958, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 70, tInner := 25 }

def gammaNum958 : Nat := 58033356
def gammaDen958 : Nat := 10000

def cycleBound958 : Nat := w6TotalCycles cfg958 958

def spaceBound958 : Nat :=
  fixedSpaceBits 958 958 (w6Image cfg958) gammaNum958 gammaDen958 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound958_le : cycleBound958 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound958 MAX_CYCLES = true)

private theorem cycleBound958_pos : 0 < cycleBound958 := by
  unfold cycleBound958 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim958 : W6SpaceOk 958 cfg958 spaceBound958 gammaNum958 gammaDen958 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg958 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound958 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum958 gammaDen958
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim958 :
    RiscvPrefixCertificate 958 (w6Image cfg958) cycleBound958 spaceBound958 gammaNum958 gammaDen958 :=
  w6_prefix_certificate cfg958
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound958_pos)
    (hW_max := cycleBound958_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim958)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim958_all_k)

#print axioms cert_w6_dim958

end HermiteSVP.W6.TargetDim958
