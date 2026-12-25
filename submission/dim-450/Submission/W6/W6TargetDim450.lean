import Submission.W6.W6Entry

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace HermiteSVP.W6.TargetDim450

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry

def cfg450 : W6Config := { maxDim := 450, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 25, tInner := 25 }

def gammaNum450 : Nat := 2244
def gammaDen450 : Nat := 25

def cycleBound450 : Nat := w6TotalCycles cfg450 450

def spaceBound450 : Nat :=
  fixedSpaceBits 450 450 (w6Image cfg450) gammaNum450 gammaDen450 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound450_le : cycleBound450 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by unfold cycleBound450 cfg450 w6TotalCycles w6OneTourCycles; decide)

private theorem cycleBound450_pos : 0 < cycleBound450 := by
  unfold cycleBound450 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim450 : W6SpaceOk 450 cfg450 spaceBound450 gammaNum450 gammaDen450 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg450 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound450 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES gammaNum450 gammaDen450
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim450_all_k :
    ∀ k, 2 ≤ k → k ≤ 450 →
      Real.exp (((HermiteSVP.W6.PolyConstrs.gsIterUQ24 k 146 25).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum450 : ℝ) / (gammaDen450 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by unfold gammaDen450; decide)
    (by unfold gammaNum450 gammaDen450; decide)

theorem cert_w6_dim450 :
    RiscvPrefixCertificate 450 (w6Image cfg450) cycleBound450 spaceBound450 gammaNum450 gammaDen450 :=
  w6_prefix_certificate cfg450
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound450_pos)
    (hW_max := cycleBound450_le)
    (hW_ge := le_rfl)
    (hden := by unfold gammaDen450; decide)
    (hnum_ge := by unfold gammaNum450 gammaDen450; decide)
    (hs := spaceOk_dim450)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim450_all_k)

#print axioms cert_w6_dim450

end HermiteSVP.W6.TargetDim450
