import Submission.W6.W6Entry
import Submission.W6.W6HermiteDim891

/-!
# Wave-14 5-Level (`45 / 90 / 114 / 130 / 168`, `T = 77`, `22 * 2^40` Precision Tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP) `dim-891` Global `#1` Target (`gamma = 29902913/10000`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim891

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W8.Poly180 HermiteSVP.W12.CertsTop168 HermiteSVP.W6.BlockMath HermiteSVP.W6.Entry
open HermiteSVP.W6.HermiteDim891

def cfg891 : W6Config :=
  { maxDim := 891, b0 := 45, b1 := 90, b2 := 114, beta := 168, tours := 77, tInner := 25 }

def gammaNum891 : Nat := 29902913
def gammaDen891 : Nat := 10000

def cycleBound891 : Nat := w6TotalCycles cfg891 891

def spaceBound891 : Nat :=
  fixedSpaceBits 891 891 (w6Image cfg891) gammaNum891 gammaDen891 +
    8 * w6TotalScratchBytes + 8

private theorem cycleBound891_le : cycleBound891 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound891 MAX_CYCLES = true)

private theorem cycleBound891_pos : 0 < cycleBound891 := by
  unfold cycleBound891 w6TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem spaceOk_dim891 : W6SpaceOk 891 cfg891 spaceBound891 gammaNum891 gammaDen891 where
  maxDim_le := by decide
  dim_le_cfg := by decide
  cfg_valid := by unfold cfg891 W6Config.valid; decide
  outLimbs_le := by decide
  space_ge := le_rfl
  space_lt := by
    unfold spaceBound891 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
      gammaNum891 gammaDen891
    rw [w6Image_byteSize]
    decide

theorem cert_w6_dim891 :
    RiscvPrefixCertificate 891 (w6Image cfg891) cycleBound891 spaceBound891 gammaNum891 gammaDen891 :=
  w6_prefix_certificate cfg891
    (hdim := by unfold SupportedDimension; decide)
    (hW_pos := cycleBound891_pos)
    (hW_max := cycleBound891_le)
    (hW_ge := le_rfl)
    (hden := by decide)
    (hnum_ge := by decide)
    (hs := spaceOk_dim891)
    (hb0 := rfl) (hb1 := rfl) (hb2 := rfl) (htIn := rfl)
    (hbeta155 := by decide)
    (htours := by decide)
    (hnotOne := by decide)
    (hgs := hermite_dim891_all_k)

#print axioms cert_w6_dim891

end HermiteSVP.W6.TargetDim891
