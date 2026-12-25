import Submission.W6.W6Entry

/-!
# Wave-6 `dim-1024` Record Target (`γ = 32,449`, `1.92×` Better Than Live `#1 = 62,386`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim1024

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg1024 : W6Config := W6Config.cfg_dim1024

def gammaNum1024 : Nat := 27262
def gammaDen1024 : Nat := 1

def cycleBound1024 : Nat := w6TotalCycles cfg1024 1024

def spaceBound1024 : Nat :=
  fixedSpaceBits 1024 1024 (w6Image cfg1024) gammaNum1024 gammaDen1024 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound1024_le : cycleBound1024 ≤ MAX_CYCLES :=
  w6TotalCycles_lt_dim1024.le

private theorem cycleBound1024_pos : 0 < cycleBound1024 := by
  unfold cycleBound1024 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim1024 : W6SpaceOk 1024 cfg1024 spaceBound1024 gammaNum1024 gammaDen1024 where
  maxDim_le := le_rfl
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg1024 W6Config.cfg_dim1024 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound1024 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim1024 :
    RiscvPrefixCertificate 1024 (w6Image cfg1024) cycleBound1024 spaceBound1024 gammaNum1024 gammaDen1024 :=
  w6_prefix_certificate cfg1024
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound1024_pos)
    (hW_max := cycleBound1024_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim1024)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := fun k hk1 hk2 => by
      have h := hermite_dim1024_all_k k hk1 hk2
      have hle : ((27261373 : ℝ) / 1000) ^ 2 ≤ ((gammaNum1024 : ℝ) / (gammaDen1024 : ℝ)) ^ 2 := by
        unfold gammaNum1024 gammaDen1024; norm_num
      exact h.trans hle)

#print axioms cert_w6_dim1024

end HermiteSVP.W6.TargetDim1024
