import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim288

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg288 : W6Config := { maxDim := 288, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 12, tInner := 25 }

def gammaNum288 : Nat := 9163
def gammaDen288 : Nat := 500

def cycleBound288 : Nat := w6TotalCycles cfg288 288

def spaceBound288 : Nat :=
  fixedSpaceBits 288 288 (w6Image cfg288) gammaNum288 gammaDen288 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound288_le : cycleBound288 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound288 cfg288 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound288_pos : 0 < cycleBound288 := by
  unfold cycleBound288 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim288 : W6SpaceOk 288 cfg288 spaceBound288 gammaNum288 gammaDen288 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg288 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound288 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum288 gammaDen288
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim288_all_k :
    ∀ k, 2 ≤ k → k ≤ 288 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 12).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum288 : ℝ) / (gammaDen288 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen288; decide)
    (by unfold gammaNum288 gammaDen288; decide)

theorem cert_w6_dim288 :
    RiscvPrefixCertificate 288 (w6Image cfg288) cycleBound288 spaceBound288 gammaNum288 gammaDen288 :=
  w6_prefix_certificate cfg288
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound288_pos)
    (hW_max := cycleBound288_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen288; decide)
    (hnum_ge := by unfold gammaNum288 gammaDen288; decide)
    (hs := spaceOk_dim288)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim288_all_k)

#print axioms cert_w6_dim288

end HermiteSVP.W6.TargetDim288
