import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim250

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg250 : W6Config := { maxDim := 250, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 8, tInner := 25 }

def gammaNum250 : Nat := 1588
def gammaDen250 : Nat := 125

def cycleBound250 : Nat := w6TotalCycles cfg250 250

def spaceBound250 : Nat :=
  fixedSpaceBits 250 250 (w6Image cfg250) gammaNum250 gammaDen250 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound250_le : cycleBound250 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound250 cfg250 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound250_pos : 0 < cycleBound250 := by
  unfold cycleBound250 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim250 : W6SpaceOk 250 cfg250 spaceBound250 gammaNum250 gammaDen250 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg250 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound250 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum250 gammaDen250
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim250_all_k :
    ∀ k, 2 ≤ k → k ≤ 250 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 8).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum250 : ℝ) / (gammaDen250 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen250; decide)
    (by unfold gammaNum250 gammaDen250; decide)

theorem cert_w6_dim250 :
    RiscvPrefixCertificate 250 (w6Image cfg250) cycleBound250 spaceBound250 gammaNum250 gammaDen250 :=
  w6_prefix_certificate cfg250
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound250_pos)
    (hW_max := cycleBound250_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen250; decide)
    (hnum_ge := by unfold gammaNum250 gammaDen250; decide)
    (hs := spaceOk_dim250)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim250_all_k)

#print axioms cert_w6_dim250

end HermiteSVP.W6.TargetDim250
