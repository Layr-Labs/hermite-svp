import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim128

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg128 : W6Config := { maxDim := 128, b0 := 44, b1 := 76, b2 := 109, beta := 128, tours := 2, tInner := 25 }

def gammaNum128 : Nat := 1981
def gammaDen128 : Nat := 500

def cycleBound128 : Nat := w6TotalCycles cfg128 128

def spaceBound128 : Nat :=
  fixedSpaceBits 128 128 (w6Image cfg128) gammaNum128 gammaDen128 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound128_le : cycleBound128 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound128 cfg128 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound128_pos : 0 < cycleBound128 := by
  unfold cycleBound128 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim128 : W6SpaceOk 128 cfg128 spaceBound128 gammaNum128 gammaDen128 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg128 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound128 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum128 gammaDen128
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim128_all_k :
    ∀ k, 2 ≤ k → k ≤ 128 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 128 2).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum128 : ℝ) / (gammaDen128 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen128; decide)
    (by unfold gammaNum128 gammaDen128; decide)

theorem cert_w6_dim128 :
    RiscvPrefixCertificate 128 (w6Image cfg128) cycleBound128 spaceBound128 gammaNum128 gammaDen128 :=
  w6_prefix_certificate cfg128
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound128_pos)
    (hW_max := cycleBound128_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen128; decide)
    (hnum_ge := by unfold gammaNum128 gammaDen128; decide)
    (hs := spaceOk_dim128)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim128_all_k)

#print axioms cert_w6_dim128

end HermiteSVP.W6.TargetDim128
