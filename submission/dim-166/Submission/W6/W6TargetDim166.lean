import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim166

/-!
# Wave-12A (`52 / 96 / 125 / 165`, `T = 200`, `2^44` Precision Tier + Single-`h2` DW5 Bellman-Farkas DP) `dim-166` Global `#1` Target (`gamma = 4534414/1000000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim166

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim166

def cfg166 : W6Config :=
  { maxDim := 168, b0 := 52, b1 := 96, b2 := 125, beta := 165, tours := 200, tInner := 25 }

def gammaNum166 : Nat := 4534414
def gammaDen166 : Nat := 1000000

def cycleBound166 : Nat := w6TotalCycles cfg166 166

def spaceBound166 : Nat :=
  fixedSpaceBits 166 166 (w6Image cfg166) gammaNum166 gammaDen166 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound166_le : cycleBound166 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound166 MAX_CYCLES = true)

private theorem cycleBound166_pos : 0 < cycleBound166 := by
  unfold cycleBound166 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim166 : W6SpaceOk 166 cfg166 spaceBound166 gammaNum166 gammaDen166 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg166 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound166 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum166 gammaDen166
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim166 :
    RiscvPrefixCertificate 166 (w6Image cfg166) cycleBound166 spaceBound166 gammaNum166 gammaDen166 :=
  w6_prefix_certificate cfg166
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound166_pos)
    (hW_max := cycleBound166_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim166)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim166_all_k)

#print axioms cert_w6_dim166

end HermiteSVP.W6.TargetDim166
