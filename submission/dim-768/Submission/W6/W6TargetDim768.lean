import Submission.W6.W6Entry

/-!
# Wave-6 `dim-768` Record Target (`β = 144`, `T = 68`, `γ = 60701/25`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim768

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry


def cfg768 : W6Config := W6Config.cfg_dim768

def gammaNum768 : Nat := 60701
def gammaDen768 : Nat := 25

def cycleBound768 : Nat := w6TotalCycles cfg768 768

def spaceBound768 : Nat :=
  fixedSpaceBits 768 768 (w6Image cfg768) gammaNum768 gammaDen768 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound768_le : cycleBound768 ≤ MAX_CYCLES :=
  w6TotalCycles_lt_dim768.le

private theorem cycleBound768_pos : 0 < cycleBound768 := by
  unfold cycleBound768 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim768 : W6SpaceOk 768 cfg768 spaceBound768 gammaNum768 gammaDen768 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg768 W6Config.cfg_dim768 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound768 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide



theorem cert_w6_dim768 :
    RiscvPrefixCertificate 768 (w6Image cfg768) cycleBound768 spaceBound768 gammaNum768 gammaDen768 :=
  w6_prefix_certificate cfg768
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound768_pos)
    (hW_max := cycleBound768_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim768)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := fun k hk1 hk2 => by
      have h := hermite_dim768_all_k k hk1 hk2
      have heq : ((2428040 : ℝ) / 1000) ^ 2 = ((gammaNum768 : ℝ) / (gammaDen768 : ℝ)) ^ 2 := by
        unfold gammaNum768 gammaDen768; norm_num
      rwa [← heq])

#print axioms cert_w6_dim768

end HermiteSVP.W6.TargetDim768
