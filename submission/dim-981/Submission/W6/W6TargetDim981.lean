import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim981

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 69`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-981` Global `#1` Target (`gamma = 67024786/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim981

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim981

def cfg981 : W6Config :=
  { maxDim := 981, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 69, tInner := 25 }

def gammaNum981 : Nat := 67024786
def gammaDen981 : Nat := 10000

def cycleBound981 : Nat := w6TotalCycles cfg981 981

def spaceBound981 : Nat :=
  fixedSpaceBits 981 981 (w6Image cfg981) gammaNum981 gammaDen981 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound981_le : cycleBound981 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound981 MAX_CYCLES = true)

private theorem cycleBound981_pos : 0 < cycleBound981 := by
  unfold cycleBound981 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim981 : W6SpaceOk 981 cfg981 spaceBound981 gammaNum981 gammaDen981 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg981 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound981 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum981 gammaDen981
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim981 :
    RiscvPrefixCertificate 981 (w6Image cfg981) cycleBound981 spaceBound981 gammaNum981 gammaDen981 :=
  w6_prefix_certificate cfg981
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound981_pos)
    (hW_max := cycleBound981_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim981)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim981_all_k)

#print axioms cert_w6_dim981

end HermiteSVP.W6.TargetDim981
