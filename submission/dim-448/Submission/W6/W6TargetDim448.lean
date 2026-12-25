import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim448

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg448 : W6Config := { maxDim := 448, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 29, tInner := 25 }

def gammaNum448 : Nat := 44003
def gammaDen448 : Nat := 500

def cycleBound448 : Nat := w6TotalCycles cfg448 448

def spaceBound448 : Nat :=
  fixedSpaceBits 448 448 (w6Image cfg448) gammaNum448 gammaDen448 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound448_le : cycleBound448 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound448 cfg448 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound448_pos : 0 < cycleBound448 := by
  unfold cycleBound448 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim448 : W6SpaceOk 448 cfg448 spaceBound448 gammaNum448 gammaDen448 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg448 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound448 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum448 gammaDen448
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim448_all_k :
    ∀ k, 2 ≤ k → k ≤ 448 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 29).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum448 : ℝ) / (gammaDen448 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen448; decide)
    (by unfold gammaNum448 gammaDen448; decide)

theorem cert_w6_dim448 :
    RiscvPrefixCertificate 448 (w6Image cfg448) cycleBound448 spaceBound448 gammaNum448 gammaDen448 :=
  w6_prefix_certificate cfg448
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound448_pos)
    (hW_max := cycleBound448_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen448; decide)
    (hnum_ge := by unfold gammaNum448 gammaDen448; decide)
    (hs := spaceOk_dim448)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim448_all_k)

#print axioms cert_w6_dim448

end HermiteSVP.W6.TargetDim448
