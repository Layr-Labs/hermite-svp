import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim150

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg150 : W6Config := { maxDim := 150, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 3, tInner := 25 }

def gammaNum150 : Nat := 568
def gammaDen150 : Nat := 125

def cycleBound150 : Nat := w6TotalCycles cfg150 150

def spaceBound150 : Nat :=
  fixedSpaceBits 150 150 (w6Image cfg150) gammaNum150 gammaDen150 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound150_le : cycleBound150 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound150 cfg150 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound150_pos : 0 < cycleBound150 := by
  unfold cycleBound150 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim150 : W6SpaceOk 150 cfg150 spaceBound150 gammaNum150 gammaDen150 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg150 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound150 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum150 gammaDen150
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim150_all_k :
    ∀ k, 2 ≤ k → k ≤ 150 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 3).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum150 : ℝ) / (gammaDen150 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen150; decide)
    (by unfold gammaNum150 gammaDen150; decide)

theorem cert_w6_dim150 :
    RiscvPrefixCertificate 150 (w6Image cfg150) cycleBound150 spaceBound150 gammaNum150 gammaDen150 :=
  w6_prefix_certificate cfg150
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound150_pos)
    (hW_max := cycleBound150_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen150; decide)
    (hnum_ge := by unfold gammaNum150 gammaDen150; decide)
    (hs := spaceOk_dim150)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim150_all_k)

#print axioms cert_w6_dim150

end HermiteSVP.W6.TargetDim150
