import DeterministicCertificate
import PrefixCertificate
import RiscvArtifact
import Submission.Final
import Submission.FirstColumn

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Starter

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 971

def cycleBound : Nat := 16278

def spaceBound : Nat := 302280768

def gammaNumerator : Nat := 532473764369206926344377799057134475859836060832995200367461416032050153154920023964061060741126795

def gammaDenominator : Nat := 18446744073709551616

private theorem n_le_1024 : n ≤ 1024 := by decide
private theorem b_pos : 0 < gammaDenominator := by decide
private theorem hc_eq : ((gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1) = 264 := by decide
private theorem mi_eq : inputLimbs n = 5 := by decide
private theorem mo_eq : outputLimbs n gammaNumerator gammaDenominator = 9 := by decide
private theorem mo_le_nine : outputLimbs n gammaNumerator gammaDenominator ≤ 9 := by
  have := mo_eq; omega
private theorem gamma_ok :
    gammaDenominator ^ 2 * (n * (2 ^ riscvDimensionEntryBits n - 1) ^ 2) ≤ gammaNumerator ^ 2 := by
  decide
private theorem space_lo :
    fixedSpaceBits n n image gammaNumerator gammaDenominator ≤ spaceBound := by
  unfold fixedSpaceBits inputBytes outputBytes
  rw [mi_eq, mo_eq]
  decide
private theorem space_hi : spaceBound ≤ 1152921504606846976 := by decide

private theorem outputBytes_eq (p k a b : Nat) :
    outputBytes p k a b = 8 * (k * outputLimbs p a b) := by
  unfold outputBytes; ring

private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hpN : p ≤ 971) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have hkN : k ≤ 971 := hkp.trans hpN
  have hsq : k * k ≤ 971 * 971 := Nat.mul_le_mul hkN hkN
  have hmi : inputLimbs p ≤ inputLimbs 971 := inputLimbs_mono hpN
  have hmo : outputLimbs p gammaNumerator gammaDenominator ≤
      outputLimbs 971 gammaNumerator gammaDenominator := outputLimbs_mono hpN
  have hin : k * k * inputLimbs p ≤ 971 * 971 * inputLimbs 971 := Nat.mul_le_mul hsq hmi
  have hout : k * outputLimbs p gammaNumerator gammaDenominator ≤
      971 * outputLimbs 971 gammaNumerator gammaDenominator := Nat.mul_le_mul hkN hmo
  have hin_bytes : inputBytes p k ≤ inputBytes 971 971 := by unfold inputBytes; omega
  have hout_bytes : outputBytes p k gammaNumerator gammaDenominator ≤
      outputBytes 971 971 gammaNumerator gammaDenominator := by
    rw [outputBytes_eq p k, outputBytes_eq 971 971]; omega
  have hfixed : fixedSpaceBits p k image gammaNumerator gammaDenominator ≤
      fixedSpaceBits 971 971 image gammaNumerator gammaDenominator := by
    unfold fixedSpaceBits; omega
  have hmi5 : inputLimbs 971 ≤ 5 := inputLimbs_le_five n_le_1024
  have hNN : 971 * 971 ≤ 1024 * 1024 := Nat.mul_le_mul n_le_1024 n_le_1024
  have hin_max : 971 * 971 * inputLimbs 971 ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hNN hmi5
  have hout_max : 971 * outputLimbs 971 gammaNumerator gammaDenominator ≤ 1024 * 9 :=
    Nat.mul_le_mul n_le_1024 mo_le_nine
  have hin_max_b : inputBytes p k ≤ 8 * (1 + 1024 * 1024 * 5) :=
    hin_bytes.trans (by unfold inputBytes; omega)
  have hout_max_b : outputBytes p k gammaNumerator gammaDenominator ≤ 8 * (1024 * 9) :=
    hout_bytes.trans (by rw [outputBytes_eq]; omega)
  refine ⟨by decide, hfixed.trans space_lo, ?_⟩
  dsimp only [dimensionRegions]
  have hdb : Riscv.dataBase image = 18446744073709551616 := by rfl
  have hShi := space_hi
  have hfixS := hfixed.trans space_lo
  rw [hdb]
  unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE
  omega

private theorem hflatN : ∀ i < 8, ∀ kk, kk ≤ Unrolled.flatMax i →
    6 + (2 * i + 2) + (1 + (Unrolled.rowLen (Unrolled.flatInput i) (Unrolled.flatOutput i) + 2) * kk + 2) ≤ 16278 - 1 := by
  intro i hi kk hmax
  interval_cases i <;> simp [Unrolled.flatInput, Unrolled.flatOutput, Unrolled.flatMax, Unrolled.rowLen] at * <;> omega

private theorem hbigN : 957 ≤ 971 → ∀ kk ≤ 971,
    6 + (2 * 8) + (4 + 1 + (1 + (8 * Unrolled.rowLen 5 9 + 2) * (kk / 8)) +
      (1 + (Unrolled.rowLen 5 9 + 2) * (kk - 8 * (kk / 8))) + 2) ≤ 16278 - 1 := by
  intro h957 kk hkk
  unfold Unrolled.rowLen
  have hdiv : kk / 8 ≤ 971 / 8 := Nat.div_le_div_right hkk
  have hmod : kk - 8 * (kk / 8) ≤ 7 := by
    have hlt := Nat.mod_lt kk (by decide : 0 < 8)
    have heq : kk % 8 = kk - 8 * (kk / 8) := Nat.mod_eq_sub_mul_div
    omega
  omega

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by rw [show image = RiscvArtifact.image from rfl]; decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  have hkpos : 0 < k := hk
  have hp1024 : p ≤ 1024 := hpn.trans n_le_1024
  have hpnN : p ≤ 971 := hpn
  have hpair : (inputLimbs p = 5 ∧ outputLimbs p gammaNumerator gammaDenominator = 9 ∧ 957 ≤ p) ∨
      ∃ i < 8, inputLimbs p = Unrolled.flatInput i ∧
        outputLimbs p gammaNumerator gammaDenominator = Unrolled.flatOutput i ∧ p ≤ Unrolled.flatMax i := by
    have hiw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
      change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
      rfl
    have how : outputLimbs p gammaNumerator gammaDenominator =
        (riscvDimensionEntryBits p + 10 + 264 + 1 + 64 - 1) / 64 := by
      unfold outputLimbs
      dsimp only
      rw [hc_eq]
      rfl
    have heb : riscvDimensionEntryBits p = (p + 3) / 4 + 16 := by
      change (p ⌈/⌉ 4) + 16 = _
      rw [Nat.ceilDiv_eq_add_pred_div]
      omega
    rw [hiw, how, heb]
    by_cases h0 : p ≤ 116
    · exact Or.inr ⟨0, by norm_num, by rw [show Unrolled.flatInput 0 = 1 from rfl]; omega, by rw [show Unrolled.flatOutput 0 = 5 from rfl]; omega, by rw [show Unrolled.flatMax 0 = 116 from rfl]; omega⟩
    ·
      by_cases h1 : p ≤ 188
      · exact Or.inr ⟨1, by norm_num, by rw [show Unrolled.flatInput 1 = 1 from rfl]; omega, by rw [show Unrolled.flatOutput 1 = 6 from rfl]; omega, by rw [show Unrolled.flatMax 1 = 188 from rfl]; omega⟩
      ·
        by_cases h2 : p ≤ 372
        · exact Or.inr ⟨2, by norm_num, by rw [show Unrolled.flatInput 2 = 2 from rfl]; omega, by rw [show Unrolled.flatOutput 2 = 6 from rfl]; omega, by rw [show Unrolled.flatMax 2 = 372 from rfl]; omega⟩
        ·
          by_cases h3 : p ≤ 444
          · exact Or.inr ⟨3, by norm_num, by rw [show Unrolled.flatInput 3 = 2 from rfl]; omega, by rw [show Unrolled.flatOutput 3 = 7 from rfl]; omega, by rw [show Unrolled.flatMax 3 = 444 from rfl]; omega⟩
          ·
            by_cases h4 : p ≤ 628
            · exact Or.inr ⟨4, by norm_num, by rw [show Unrolled.flatInput 4 = 3 from rfl]; omega, by rw [show Unrolled.flatOutput 4 = 7 from rfl]; omega, by rw [show Unrolled.flatMax 4 = 628 from rfl]; omega⟩
            ·
              by_cases h5 : p ≤ 700
              · exact Or.inr ⟨5, by norm_num, by rw [show Unrolled.flatInput 5 = 3 from rfl]; omega, by rw [show Unrolled.flatOutput 5 = 8 from rfl]; omega, by rw [show Unrolled.flatMax 5 = 700 from rfl]; omega⟩
              ·
                by_cases h6 : p ≤ 884
                · exact Or.inr ⟨6, by norm_num, by rw [show Unrolled.flatInput 6 = 4 from rfl]; omega, by rw [show Unrolled.flatOutput 6 = 8 from rfl]; omega, by rw [show Unrolled.flatMax 6 = 884 from rfl]; omega⟩
                ·
                  by_cases h7 : p ≤ 956
                  · exact Or.inr ⟨7, by norm_num, by rw [show Unrolled.flatInput 7 = 4 from rfl]; omega, by rw [show Unrolled.flatOutput 7 = 9 from rfl]; omega, by rw [show Unrolled.flatMax 7 = 956 from rfl]; omega⟩
                  ·
                    exact Or.inl ⟨by omega, by omega, by omega⟩
  constructor
  · exact layout_valid hkp hpnN
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    obtain ⟨halted, output, cycles⟩ :=
      Unrolled.runTight (N := n) (p := p) (k := k) (W := cycleBound) (B := cycleBound)
        (S := spaceBound) (a := gammaNumerator) (b := gammaDenominator)
        basis hkpos hkp hp1024 hpnN hpair
        (fun i hi kk hkk hmax => hflatN i hi kk hmax)
        (fun h957 kk hkk => hbigN (h957.trans hpnN) kk (hkk.trans hpnN))
        (by decide) (by decide) input
    refine ⟨halted, ?_, cycles⟩
    rw [show image = Unrolled.image from rfl, output]
    exact firstColumn_short hkpos hkp hpnN b_pos gamma_ok basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
