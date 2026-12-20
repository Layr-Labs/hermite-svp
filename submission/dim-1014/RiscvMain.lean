import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

set_option exponentiation.threshold 1024

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 1014

def cycleBound : Nat := 42596

def spaceBound : Nat := 329609600

def gammaNumerator : Nat := 1114390828772220427486305409599164149080622157362628978444730259823178081471392768055590414271553560194

def gammaDenominator : Nat := 18446744073709551616

private theorem n_le_1024 : n ≤ 1024 := by decide
private theorem b_pos : 0 < gammaDenominator := by decide
private theorem hc_eq : ((gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1) = 275 := by decide
private theorem mi_eq : inputLimbs n = 5 := by decide
private theorem mo_eq : outputLimbs n gammaNumerator gammaDenominator = 9 := by decide
private theorem hmimoN : ∀ q, 1 ≤ q → q ≤ n → inputLimbs q + 1 ≤ outputLimbs q gammaNumerator gammaDenominator := by
  intro q hq0 hqn
  exact Starter.inputLimbs_lt_outputLimbs_of_H hq0 hqn hc_eq (by decide) (by decide)
private theorem mo_le_nine : outputLimbs n gammaNumerator gammaDenominator ≤ 9 := by
  have := mo_eq; omega
private theorem gamma_ok :
    gammaDenominator ^ 2 * (n * (2 ^ riscvDimensionEntryBits n - 1) ^ 2) ≤ gammaNumerator ^ 2 := by
  decide
private theorem space_lo :
    fixedSpaceBits n n FirstColumnCopy.image gammaNumerator gammaDenominator ≤ spaceBound := by
  unfold fixedSpaceBits inputBytes outputBytes
  rw [mi_eq, mo_eq]
  decide
private theorem space_hi : spaceBound ≤ 2 ^ 60 := by decide
private theorem cycle_ok :
    8 + n * (5 + 2 * inputLimbs n + 3 * outputLimbs n gammaNumerator gammaDenominator) ≤ cycleBound := by
  rw [mi_eq, mo_eq]
  decide

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  have himg : image = FirstColumnCopy.image := rfl
  rw [himg]
  refine ⟨FirstColumnCopy.layoutValid hkp hpn n_le_1024 mo_le_nine space_lo space_hi, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  have hmi_le : inputLimbs p ≤ inputLimbs n := Starter.inputLimbs_mono hpn
  have hmo_le : outputLimbs p gammaNumerator gammaDenominator ≤
      outputLimbs n gammaNumerator gammaDenominator := Starter.outputLimbs_mono hpn
  have hk_le : k ≤ n := hkp.trans hpn
  have hrow_le : 5 + 2 * inputLimbs p + 3 * outputLimbs p gammaNumerator gammaDenominator ≤
      5 + 2 * inputLimbs n + 3 * outputLimbs n gammaNumerator gammaDenominator := by omega
  have hmul_le : k * (5 + 2 * inputLimbs p + 3 * outputLimbs p gammaNumerator gammaDenominator) ≤
      n * (5 + 2 * inputLimbs n + 3 * outputLimbs n gammaNumerator gammaDenominator) :=
    Nat.mul_le_mul hk_le hrow_le
  have fuel : 8 + k * (5 + 2 * inputLimbs p + 3 * outputLimbs p gammaNumerator gammaDenominator) ≤
      cycleBound :=
    (Nat.add_le_add_left hmul_le 8).trans cycle_ok
  obtain ⟨halted, output, cycles⟩ :=
    FirstColumnCopy.run basis hk hkp hpn n_le_1024 b_pos hmimoN mo_le_nine gamma_ok fuel input
  refine ⟨halted, ?_, cycles.le.trans fuel⟩
  rw [output]
  exact firstColumn_short hk hkp hpn b_pos gamma_ok basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
