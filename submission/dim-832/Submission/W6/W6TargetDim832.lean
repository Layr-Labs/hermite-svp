import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim832

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg832 : W6Config := { maxDim := 832, b0 := 44, b1 := 76, b2 := 109, beta := 144, tours := 84, tInner := 25 }

def gammaNum832 : Nat := 4633
def gammaDen832 : Nat := 1

def cycleBound832 : Nat := w6TotalCycles cfg832 832

def spaceBound832 : Nat :=
  fixedSpaceBits 832 832 (w6Image cfg832) gammaNum832 gammaDen832 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound832_le : cycleBound832 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound832 cfg832 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound832_pos : 0 < cycleBound832 := by
  unfold cycleBound832 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim832 : W6SpaceOk 832 cfg832 spaceBound832 gammaNum832 gammaDen832 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg832 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound832 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum832 gammaDen832
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim832_all_k :
    ∀ k, 2 ≤ k → k ≤ 832 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 144 84).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum832 : ℝ) / (gammaDen832 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen832; decide)
    (by unfold gammaNum832 gammaDen832; decide)

theorem cert_w6_dim832 :
    RiscvPrefixCertificate 832 (w6Image cfg832) cycleBound832 spaceBound832 gammaNum832 gammaDen832 :=
  w6_prefix_certificate cfg832
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound832_pos)
    (hW_max := cycleBound832_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen832; decide)
    (hnum_ge := by unfold gammaNum832 gammaDen832; decide)
    (hs := spaceOk_dim832)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim832_all_k)

#print axioms cert_w6_dim832

end HermiteSVP.W6.TargetDim832
