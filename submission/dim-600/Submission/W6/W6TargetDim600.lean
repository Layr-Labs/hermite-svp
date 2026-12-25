import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim600

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg600 : W6Config := { maxDim := 600, b0 := 44, b1 := 76, b2 := 109, beta := 145, tours := 38, tInner := 25 }

def gammaNum600 : Nat := 43387
def gammaDen600 : Nat := 100

def cycleBound600 : Nat := w6TotalCycles cfg600 600

def spaceBound600 : Nat :=
  fixedSpaceBits 600 600 (w6Image cfg600) gammaNum600 gammaDen600 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound600_le : cycleBound600 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound600 cfg600 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound600_pos : 0 < cycleBound600 := by
  unfold cycleBound600 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim600 : W6SpaceOk 600 cfg600 spaceBound600 gammaNum600 gammaDen600 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg600 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound600 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum600 gammaDen600
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim600_all_k :
    ∀ k, 2 ≤ k → k ≤ 600 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 145 38).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum600 : ℝ) / (gammaDen600 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen600; decide)
    (by unfold gammaNum600 gammaDen600; decide)

theorem cert_w6_dim600 :
    RiscvPrefixCertificate 600 (w6Image cfg600) cycleBound600 spaceBound600 gammaNum600 gammaDen600 :=
  w6_prefix_certificate cfg600
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound600_pos)
    (hW_max := cycleBound600_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen600; decide)
    (hnum_ge := by unfold gammaNum600 gammaDen600; decide)
    (hs := spaceOk_dim600)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim600_all_k)

#print axioms cert_w6_dim600

end HermiteSVP.W6.TargetDim600
