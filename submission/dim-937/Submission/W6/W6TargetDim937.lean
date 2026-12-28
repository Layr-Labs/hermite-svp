import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim937

/-!
# Wave-13 PLZ (`52 / 96 / 125 / 167`, `T = 72`, `2^44` Precision Tier + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + Single-`h2` DW5) `dim-937` Global `#1` Target (`gamma = 47989346/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim937

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim937

def cfg937 : W6Config :=
  { maxDim := 937, b0 := 52, b1 := 96, b2 := 125, beta := 167, tours := 72, tInner := 25 }

def gammaNum937 : Nat := 47989346
def gammaDen937 : Nat := 10000

def cycleBound937 : Nat := w6TotalCycles cfg937 937

def spaceBound937 : Nat :=
  fixedSpaceBits 937 937 (w6Image cfg937) gammaNum937 gammaDen937 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound937_le : cycleBound937 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound937 MAX_CYCLES = true)

private theorem cycleBound937_pos : 0 < cycleBound937 := by
  unfold cycleBound937 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim937 : W6SpaceOk 937 cfg937 spaceBound937 gammaNum937 gammaDen937 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg937 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound937 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum937 gammaDen937
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim937 :
    RiscvPrefixCertificate 937 (w6Image cfg937) cycleBound937 spaceBound937 gammaNum937 gammaDen937 :=
  w6_prefix_certificate cfg937
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound937_pos)
    (hW_max := cycleBound937_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim937)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim937_all_k)

#print axioms cert_w6_dim937

end HermiteSVP.W6.TargetDim937
