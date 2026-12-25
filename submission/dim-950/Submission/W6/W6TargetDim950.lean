import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim950

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg950 : W6Config := { maxDim := 950, b0 := 44, b1 := 76, b2 := 109, beta := 145, tours := 95, tInner := 25 }

def gammaNum950 : Nat := 13008
def gammaDen950 : Nat := 1

def cycleBound950 : Nat := w6TotalCycles cfg950 950

def spaceBound950 : Nat :=
  fixedSpaceBits 950 950 (w6Image cfg950) gammaNum950 gammaDen950 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound950_le : cycleBound950 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound950 cfg950 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound950_pos : 0 < cycleBound950 := by
  unfold cycleBound950 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim950 : W6SpaceOk 950 cfg950 spaceBound950 gammaNum950 gammaDen950 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg950 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound950 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum950 gammaDen950
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim950_all_k :
    ∀ k, 2 ≤ k → k ≤ 950 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 145 95).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum950 : ℝ) / (gammaDen950 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen950; decide)
    (by unfold gammaNum950 gammaDen950; decide)

theorem cert_w6_dim950 :
    RiscvPrefixCertificate 950 (w6Image cfg950) cycleBound950 spaceBound950 gammaNum950 gammaDen950 :=
  w6_prefix_certificate cfg950
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound950_pos)
    (hW_max := cycleBound950_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen950; decide)
    (hnum_ge := by unfold gammaNum950 gammaDen950; decide)
    (hs := spaceOk_dim950)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim950_all_k)

#print axioms cert_w6_dim950

end HermiteSVP.W6.TargetDim950
