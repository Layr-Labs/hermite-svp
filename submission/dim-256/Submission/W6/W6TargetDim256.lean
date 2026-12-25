import Submission.W6.W6Entry

/-!
# Wave-6 `dim-256` Record Target (`β = 146`, `T = 14`, `γ = 1731/125`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim256

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry


def cfg256 : W6Config := W6Config.cfg_dim256

def gammaNum256 : Nat := 1731
def gammaDen256 : Nat := 125

def cycleBound256 : Nat := w6TotalCycles cfg256 256

def spaceBound256 : Nat :=
  fixedSpaceBits 256 256 (w6Image cfg256) gammaNum256 gammaDen256 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound256_le : cycleBound256 ≤ MAX_CYCLES :=
  w6TotalCycles_lt_dim256.le

private theorem cycleBound256_pos : 0 < cycleBound256 := by
  unfold cycleBound256 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim256 : W6SpaceOk 256 cfg256 spaceBound256 gammaNum256 gammaDen256 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg256 W6Config.cfg_dim256 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound256 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide



theorem cert_w6_dim256 :
    RiscvPrefixCertificate 256 (w6Image cfg256) cycleBound256 spaceBound256 gammaNum256 gammaDen256 :=
  w6_prefix_certificate cfg256
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound256_pos)
    (hW_max := cycleBound256_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim256)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := fun k hk1 hk2 => by
      have h := hermite_dim256_all_k k hk1 hk2
      have heq : ((13848 : ℝ) / 1000) ^ 2 = ((gammaNum256 : ℝ) / (gammaDen256 : ℝ)) ^ 2 := by
        unfold gammaNum256 gammaDen256; norm_num
      rwa [← heq])

#print axioms cert_w6_dim256

end HermiteSVP.W6.TargetDim256
