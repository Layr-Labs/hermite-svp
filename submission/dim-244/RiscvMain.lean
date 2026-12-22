import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

set_option exponentiation.threshold 1024

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 244

def cycleBound : Nat := 2209

def spaceBound : Nat := 7670272

def gammaNumerator : Nat := 43543596989825169623835193885469880389007320

def gammaDenominator : Nat := 18446744073709551616

private theorem n_le_1024 : n ≤ 1024 := by decide
private theorem b_pos : 0 < gammaDenominator := by decide
private theorem hc_eq : ((gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1) = 81 := by decide
private theorem mi_eq : inputLimbs n = 2 := by decide
private theorem mo_eq : outputLimbs n gammaNumerator gammaDenominator = 3 := by decide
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

private theorem hgamma244 :
    gammaDenominator ^ 2 * (244 * (2 ^ riscvDimensionEntryBits 244 - 1) ^ 2) ≤ gammaNumerator ^ 2 := by
  simpa [n] using gamma_ok

private theorem space_lo244 :
    fixedSpaceBits 244 244 FirstColumnCopy.image gammaNumerator gammaDenominator ≤ spaceBound := by
  simpa [n] using space_lo

private theorem mo_le_nine244 : outputLimbs 244 gammaNumerator gammaDenominator ≤ 9 := by
  simpa [n] using mo_le_nine

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  have hp244 : p ≤ 244 := by simpa [n] using hpn
  have himg : image = FirstColumnCopy.image := rfl
  rw [himg]
  refine ⟨FirstColumnCopy.layoutValid hkp hp244 mo_le_nine244 space_lo244 space_hi, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  have hscratch : outputLimbs p gammaNumerator gammaDenominator = 2 →
      spaceBound - fixedSpaceBits p k FirstColumnCopy.image gammaNumerator gammaDenominator ≥ 64 := by
    intro hmo2
    rcases FirstColumnCopy.layout_cases_244 (p:=p) (a:=gammaNumerator) (b:=gammaDenominator)
        hc_eq (by omega) hp244 with hC | hB
    · rcases hC with ⟨_, hmo3⟩; omega
    · rcases hB with ⟨hmi1, _, hp188⟩
      have hk188 : k ≤ 188 := hkp.trans hp188
      have hksq : k * k ≤ 188 * 188 := Nat.mul_le_mul hk188 hk188
      have hin : k * k * inputLimbs p ≤ 188 * 188 * 1 := by
        have h := Nat.mul_le_mul hksq (le_refl (inputLimbs p))
        simpa [hmi1] using h
      have hout : k * outputLimbs p gammaNumerator gammaDenominator ≤ 188 * 2 := by
        rw [hmo2]
        exact Nat.mul_le_mul_right 2 hk188
      have hsize : FirstColumnCopy.image.byteSize = 80 := by decide
      have hinB : inputBytes p k ≤ 282760 := by
        unfold inputBytes
        have h2 : 1 + k * k * inputLimbs p ≤ 1 + 188 * 188 * 1 := by omega
        have h3 := Nat.mul_le_mul_left 8 h2
        have hc : 8 * (1 + 188 * 188 * 1) = 282760 := by norm_num
        rwa [hc] at h3
      have houtB : outputBytes p k gammaNumerator gammaDenominator ≤ 3008 := by
        unfold outputBytes
        rw [Nat.mul_assoc]
        have h2 := Nat.mul_le_mul_left 8 hout
        have hc : 8 * (188 * 2) = 3008 := by norm_num
        rwa [hc] at h2
      have hfixed : fixedSpaceBits p k FirstColumnCopy.image gammaNumerator gammaDenominator ≤ 2288896 := by
        unfold fixedSpaceBits WORD_BITS
        rw [hsize]
        omega
      unfold spaceBound
      omega
  have fuel : (if inputLimbs p = 2 then 9 * k + 13 else 10 * k + 13) ≤ cycleBound := by
    simpa [cycleBound] using
      FirstColumnCopy.cycles_le_2209 (a:=gammaNumerator) (b:=gammaDenominator) hk hkp hp244 hc_eq
  obtain ⟨halted, output, cycles⟩ :=
    FirstColumnCopy.run (p:=p) (k:=k) (W:=cycleBound) (S:=spaceBound)
      (a:=gammaNumerator) (b:=gammaDenominator)
      basis hk hkp hp244 b_pos hc_eq hgamma244 hscratch fuel input
  refine ⟨halted, ?_, ?_⟩
  · rw [output]
    exact firstColumn_short hk hkp hp244 b_pos hgamma244 basis input
  · rw [cycles]
    exact fuel

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
