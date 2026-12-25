import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim768

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg768 : W6Config := { maxDim := 768, b0 := 44, b1 := 76, b2 := 109, beta := 145, tours := 68, tInner := 25 }

def gammaNum768 : Nat := 2132
def gammaDen768 : Nat := 1

def cycleBound768 : Nat := w6TotalCycles cfg768 768

def spaceBound768 : Nat :=
  fixedSpaceBits 768 768 (w6Image cfg768) gammaNum768 gammaDen768 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound768_le : cycleBound768 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound768 cfg768 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound768_pos : 0 < cycleBound768 := by
  unfold cycleBound768 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim768 : W6SpaceOk 768 cfg768 spaceBound768 gammaNum768 gammaDen768 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg768 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound768 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum768 gammaDen768
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim768_all_k :
    ∀ k, 2 ≤ k → k ≤ 768 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 145 68).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum768 : ℝ) / (gammaDen768 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen768; decide)
    (by unfold gammaNum768 gammaDen768; decide)

theorem cert_w6_dim768 :
    RiscvPrefixCertificate 768 (w6Image cfg768) cycleBound768 spaceBound768 gammaNum768 gammaDen768 :=
  w6_prefix_certificate cfg768
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound768_pos)
    (hW_max := cycleBound768_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen768; decide)
    (hnum_ge := by unfold gammaNum768 gammaDen768; decide)
    (hs := spaceOk_dim768)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim768_all_k)

#print axioms cert_w6_dim768

end HermiteSVP.W6.TargetDim768
