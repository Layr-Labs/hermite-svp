import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim512

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg512 : W6Config := { maxDim := 512, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 32, tInner := 25 }

def gammaNum512 : Nat := 16487
def gammaDen512 : Nat := 100

def cycleBound512 : Nat := w6TotalCycles cfg512 512

def spaceBound512 : Nat :=
  fixedSpaceBits 512 512 (w6Image cfg512) gammaNum512 gammaDen512 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound512_le : cycleBound512 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound512 cfg512 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound512_pos : 0 < cycleBound512 := by
  unfold cycleBound512 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim512 : W6SpaceOk 512 cfg512 spaceBound512 gammaNum512 gammaDen512 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg512 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound512 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum512 gammaDen512
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim512_all_k :
    ∀ k, 2 ≤ k → k ≤ 512 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 32).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum512 : ℝ) / (gammaDen512 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen512; decide)
    (by unfold gammaNum512 gammaDen512; decide)

theorem cert_w6_dim512 :
    RiscvPrefixCertificate 512 (w6Image cfg512) cycleBound512 spaceBound512 gammaNum512 gammaDen512 :=
  w6_prefix_certificate cfg512
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound512_pos)
    (hW_max := cycleBound512_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen512; decide)
    (hnum_ge := by unfold gammaNum512 gammaDen512; decide)
    (hs := spaceOk_dim512)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim512_all_k)

#print axioms cert_w6_dim512

end HermiteSVP.W6.TargetDim512
