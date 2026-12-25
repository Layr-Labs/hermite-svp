import Submission.W6.W6Entry

/-!
# Wave-6 `dim-320` Record Target (`β = 146`, `T = 11`, `γ = 26301/1000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.TargetDim320

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.CertsTop146 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs

def cfg320 : W6Config := { maxDim := 320, b0 := 44, b1 := 76, b2 := 109, beta := 146, tours := 11, tInner := 25 }

def gammaNum320 : Nat := 26301
def gammaDen320 : Nat := 1000

def cycleBound320 : Nat := w6TotalCycles cfg320 320

def spaceBound320 : Nat :=
  fixedSpaceBits 320 320 (w6Image cfg320) gammaNum320 gammaDen320 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound320_le : cycleBound320 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble (w6TotalCycles cfg320 320) MAX_CYCLES = true)

private theorem cycleBound320_pos : 0 < cycleBound320 := by
  unfold cycleBound320 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim320 : W6SpaceOk 320 cfg320 spaceBound320 gammaNum320 gammaDen320 where
  maxDim_le := by decide
  dim_le_cfg := le_rfl
  cfg_valid := by unfold cfg320 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound320 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    rw [w6Image_byteSize]
    decide

private theorem hermite_dim320_all_k :
    ∀ k, 2 ≤ k → k ≤ 320 →
      Real.exp (((gsIterUQ24 k 146 11).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((26301 : ℝ) / (1000 : ℝ)) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem cert_w6_dim320 :
    RiscvPrefixCertificate 320 (w6Image cfg320) cycleBound320 spaceBound320 gammaNum320 gammaDen320 :=
  w6_prefix_certificate cfg320
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound320_pos)
    (hW_max := cycleBound320_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim320)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta146 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim320_all_k)

#print axioms cert_w6_dim320

end HermiteSVP.W6.TargetDim320
