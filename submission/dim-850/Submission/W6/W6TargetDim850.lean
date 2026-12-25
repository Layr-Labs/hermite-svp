import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim850

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg850 : W6Config := { maxDim := 850, b0 := 44, b1 := 76, b2 := 109, beta := 145, tours := 89, tInner := 25 }

def gammaNum850 : Nat := 4812
def gammaDen850 : Nat := 1

def cycleBound850 : Nat := w6TotalCycles cfg850 850

def spaceBound850 : Nat :=
  fixedSpaceBits 850 850 (w6Image cfg850) gammaNum850 gammaDen850 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound850_le : cycleBound850 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound850 cfg850 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound850_pos : 0 < cycleBound850 := by
  unfold cycleBound850 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim850 : W6SpaceOk 850 cfg850 spaceBound850 gammaNum850 gammaDen850 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg850 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound850 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum850 gammaDen850
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim850_all_k :
    ∀ k, 2 ≤ k → k ≤ 850 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 145 89).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum850 : ℝ) / (gammaDen850 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen850; decide)
    (by unfold gammaNum850 gammaDen850; decide)

theorem cert_w6_dim850 :
    RiscvPrefixCertificate 850 (w6Image cfg850) cycleBound850 spaceBound850 gammaNum850 gammaDen850 :=
  w6_prefix_certificate cfg850
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound850_pos)
    (hW_max := cycleBound850_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen850; decide)
    (hnum_ge := by unfold gammaNum850 gammaDen850; decide)
    (hs := spaceOk_dim850)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim850_all_k)

#print axioms cert_w6_dim850

end HermiteSVP.W6.TargetDim850
