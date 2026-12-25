import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim256

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg256 : W6Config := { maxDim := 256, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 9, tInner := 25 }

def gammaNum256 : Nat := 13417
def gammaDen256 : Nat := 1000

def cycleBound256 : Nat := w6TotalCycles cfg256 256

def spaceBound256 : Nat :=
  fixedSpaceBits 256 256 (w6Image cfg256) gammaNum256 gammaDen256 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound256_le : cycleBound256 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound256 cfg256 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound256_pos : 0 < cycleBound256 := by
  unfold cycleBound256 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim256 : W6SpaceOk 256 cfg256 spaceBound256 gammaNum256 gammaDen256 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg256 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound256 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum256 gammaDen256
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim256_all_k :
    ∀ k, 2 ≤ k → k ≤ 256 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 9).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum256 : ℝ) / (gammaDen256 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen256; decide)
    (by unfold gammaNum256 gammaDen256; decide)

theorem cert_w6_dim256 :
    RiscvPrefixCertificate 256 (w6Image cfg256) cycleBound256 spaceBound256 gammaNum256 gammaDen256 :=
  w6_prefix_certificate cfg256
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound256_pos)
    (hW_max := cycleBound256_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen256; decide)
    (hnum_ge := by unfold gammaNum256 gammaDen256; decide)
    (hs := spaceOk_dim256)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim256_all_k)

#print axioms cert_w6_dim256

end HermiteSVP.W6.TargetDim256
