import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim384

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg384 : W6Config := { maxDim := 384, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 25, tInner := 25 }

def gammaNum384 : Nat := 4687
def gammaDen384 : Nat := 100

def cycleBound384 : Nat := w6TotalCycles cfg384 384

def spaceBound384 : Nat :=
  fixedSpaceBits 384 384 (w6Image cfg384) gammaNum384 gammaDen384 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound384_le : cycleBound384 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound384 cfg384 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound384_pos : 0 < cycleBound384 := by
  unfold cycleBound384 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim384 : W6SpaceOk 384 cfg384 spaceBound384 gammaNum384 gammaDen384 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg384 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound384 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum384 gammaDen384
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim384_all_k :
    ∀ k, 2 ≤ k → k ≤ 384 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 25).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum384 : ℝ) / (gammaDen384 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen384; decide)
    (by unfold gammaNum384 gammaDen384; decide)

theorem cert_w6_dim384 :
    RiscvPrefixCertificate 384 (w6Image cfg384) cycleBound384 spaceBound384 gammaNum384 gammaDen384 :=
  w6_prefix_certificate cfg384
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound384_pos)
    (hW_max := cycleBound384_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen384; decide)
    (hnum_ge := by unfold gammaNum384 gammaDen384; decide)
    (hs := spaceOk_dim384)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim384_all_k)

#print axioms cert_w6_dim384

end HermiteSVP.W6.TargetDim384
