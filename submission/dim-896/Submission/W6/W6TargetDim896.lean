import Submission.W6.W6Entry

/-!
# Wave-6 `dim-896` Record Target (`β = 144`, `T = 82`, `γ = 442867/50`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim896

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry


def cfg896 : W6Config := W6Config.cfg_dim896

def gammaNum896 : Nat := 442867
def gammaDen896 : Nat := 50

def cycleBound896 : Nat := w6TotalCycles cfg896 896

def spaceBound896 : Nat :=
  fixedSpaceBits 896 896 (w6Image cfg896) gammaNum896 gammaDen896 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound896_le : cycleBound896 ≤ MAX_CYCLES :=
  w6TotalCycles_lt_dim896.le

private theorem cycleBound896_pos : 0 < cycleBound896 := by
  unfold cycleBound896 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim896 : W6SpaceOk 896 cfg896 spaceBound896 gammaNum896 gammaDen896 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg896 W6Config.cfg_dim896 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound896 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide



theorem cert_w6_dim896 :
    RiscvPrefixCertificate 896 (w6Image cfg896) cycleBound896 spaceBound896 gammaNum896 gammaDen896 :=
  w6_prefix_certificate cfg896
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound896_pos)
    (hW_max := cycleBound896_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim896)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := fun k hk1 hk2 => by
      have h := hermite_dim896_all_k k hk1 hk2
      have heq : ((8857340 : ℝ) / 1000) ^ 2 = ((gammaNum896 : ℝ) / (gammaDen896 : ℝ)) ^ 2 := by
        unfold gammaNum896 gammaDen896; norm_num
      rwa [← heq])

#print axioms cert_w6_dim896

end HermiteSVP.W6.TargetDim896
