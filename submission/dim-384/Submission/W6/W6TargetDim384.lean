import Submission.W6.W6Entry

/-!
# Wave-6 `dim-384` Record Target (`β = 145`, `T = 28`, `γ = 49959/1000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim384

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry


def cfg384 : W6Config := W6Config.cfg_dim384

def gammaNum384 : Nat := 49959
def gammaDen384 : Nat := 1000

def cycleBound384 : Nat := w6TotalCycles cfg384 384

def spaceBound384 : Nat :=
  fixedSpaceBits 384 384 (w6Image cfg384) gammaNum384 gammaDen384 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound384_le : cycleBound384 ≤ MAX_CYCLES :=
  w6TotalCycles_lt_dim384.le

private theorem cycleBound384_pos : 0 < cycleBound384 := by
  unfold cycleBound384 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim384 : W6SpaceOk 384 cfg384 spaceBound384 gammaNum384 gammaDen384 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg384 W6Config.cfg_dim384 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound384 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide



theorem cert_w6_dim384 :
    RiscvPrefixCertificate 384 (w6Image cfg384) cycleBound384 spaceBound384 gammaNum384 gammaDen384 :=
  w6_prefix_certificate cfg384
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound384_pos)
    (hW_max := cycleBound384_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim384)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := fun k hk1 hk2 => by
      have h := hermite_dim384_all_k k hk1 hk2
      have heq : ((49959 : ℝ) / 1000) ^ 2 = ((gammaNum384 : ℝ) / (gammaDen384 : ℝ)) ^ 2 := by
        unfold gammaNum384 gammaDen384; norm_num
      rwa [← heq])

#print axioms cert_w6_dim384

end HermiteSVP.W6.TargetDim384
