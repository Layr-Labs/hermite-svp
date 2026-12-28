import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim916

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 74`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-916` Global `#1` Target (`gamma = 39705466/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim916

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim916

def cfg916 : W6Config :=
  { maxDim := 916, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 74, tInner := 25 }

def gammaNum916 : Nat := 39705466
def gammaDen916 : Nat := 10000

def cycleBound916 : Nat := w6TotalCycles cfg916 916

def spaceBound916 : Nat :=
  fixedSpaceBits 916 916 (w6Image cfg916) gammaNum916 gammaDen916 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound916_le : cycleBound916 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound916 MAX_CYCLES = true)

private theorem cycleBound916_pos : 0 < cycleBound916 := by
  unfold cycleBound916 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim916 : W6SpaceOk 916 cfg916 spaceBound916 gammaNum916 gammaDen916 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg916 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound916 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum916 gammaDen916
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim916 :
    RiscvPrefixCertificate 916 (w6Image cfg916) cycleBound916 spaceBound916 gammaNum916 gammaDen916 :=
  w6_prefix_certificate cfg916
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound916_pos)
    (hW_max := cycleBound916_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim916)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim916_all_k)

#print axioms cert_w6_dim916

end HermiteSVP.W6.TargetDim916
