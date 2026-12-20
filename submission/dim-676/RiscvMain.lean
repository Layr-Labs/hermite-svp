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

def n : Nat := 676

def cycleBound : Nat := 9486

def spaceBound : Nat := 88052960

def gammaNumerator : Nat := 23520268126329852195412856329889731282695465635208239570035206405690906116096

def gammaDenominator : Nat := 18446744073709551616

private theorem n_le_1024 : n ≤ 1024 := by decide
private theorem b_pos : 0 < gammaDenominator := by decide
private theorem hc_eq : ((gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1) = 190 := by decide
private theorem mi_eq : inputLimbs n = 3 := by decide
private theorem mo_eq : outputLimbs n gammaNumerator gammaDenominator = 7 := by decide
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

private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hpN : p ≤ 676) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have hkN : k ≤ 676 := hkp.trans hpN
  have hsq : k * k ≤ 676 * 676 := Nat.mul_le_mul hkN hkN
  have hmi : inputLimbs p ≤ inputLimbs 676 := inputLimbs_mono hpN
  have hmo : outputLimbs p gammaNumerator gammaDenominator ≤
      outputLimbs 676 gammaNumerator gammaDenominator := outputLimbs_mono hpN
  have hin : k * k * inputLimbs p ≤ 676 * 676 * inputLimbs 676 := Nat.mul_le_mul hsq hmi
  have hout : k * outputLimbs p gammaNumerator gammaDenominator ≤
      676 * outputLimbs 676 gammaNumerator gammaDenominator := Nat.mul_le_mul hkN hmo
  have hin_bytes : inputBytes p k ≤ inputBytes 676 676 := by unfold inputBytes; omega
  have hout_bytes : outputBytes p k gammaNumerator gammaDenominator ≤
      outputBytes 676 676 gammaNumerator gammaDenominator := by
    rw [outputBytes_eq p k, outputBytes_eq 676 676]; omega
  have hfixed : fixedSpaceBits p k image gammaNumerator gammaDenominator ≤
      fixedSpaceBits 676 676 image gammaNumerator gammaDenominator := by
    unfold fixedSpaceBits; omega
  have hmi5 : inputLimbs 676 ≤ 5 := inputLimbs_le_five n_le_1024
  have hNN : 676 * 676 ≤ 1024 * 1024 := Nat.mul_le_mul n_le_1024 n_le_1024
  have hin_max : 676 * 676 * inputLimbs 676 ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hNN hmi5
  have hout_max : 676 * outputLimbs 676 gammaNumerator gammaDenominator ≤ 1024 * 9 :=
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

private theorem hflatN : ∀ i < 6, ∀ kk, kk ≤ Unrolled.flatMax i →
    6 + (2 * i + 2) + (1 + (Unrolled.rowLen (Unrolled.flatInput i) (Unrolled.flatOutput i) + 2) * kk + 2) ≤ 9486 - 1 := by
  intro i hi kk hmax
  interval_cases i <;> simp [Unrolled.flatInput, Unrolled.flatOutput, Unrolled.flatMax, Unrolled.rowLen] at * <;> omega

private theorem hbigN : 957 ≤ 676 → ∀ kk ≤ 676,
    6 + (2 * 6) + (4 + 1 + (1 + (8 * Unrolled.rowLen 5 9 + 2) * (kk / 8)) +
      (1 + (Unrolled.rowLen 5 9 + 2) * (kk - 8 * (kk / 8))) + 2) ≤ 9486 - 1 := by
  intro h957 kk hkk
  unfold Unrolled.rowLen
  omega

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by rw [show image = RiscvArtifact.image from rfl]; decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  have hkpos : 0 < k := hk
  have hp1024 : p ≤ 1024 := hpn.trans n_le_1024
  have hpnN : p ≤ 676 := hpn
  have hpair : (inputLimbs p = 5 ∧ outputLimbs p gammaNumerator gammaDenominator = 9 ∧ 957 ≤ p) ∨
      ∃ i < 6, inputLimbs p = Unrolled.flatInput i ∧
        outputLimbs p gammaNumerator gammaDenominator = Unrolled.flatOutput i ∧ p ≤ Unrolled.flatMax i := by
    have hiw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
      change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
      rfl
    have how : outputLimbs p gammaNumerator gammaDenominator =
        (riscvDimensionEntryBits p + 10 + 190 + 1 + 64 - 1) / 64 := by
      unfold outputLimbs
      dsimp only
      rw [hc_eq]
      rfl
    have heb : riscvDimensionEntryBits p = (p + 3) / 4 + 16 := by
      change (p ⌈/⌉ 4) + 16 = _
      rw [Nat.ceilDiv_eq_add_pred_div]
      omega
    rw [hiw, how, heb]
    by_cases h0 : p ≤ 156
    · exact Or.inr ⟨0, by norm_num, by rw [show Unrolled.flatInput 0 = 1 from rfl]; omega, by rw [show Unrolled.flatOutput 0 = 4 from rfl]; omega, by rw [show Unrolled.flatMax 0 = 156 from rfl]; omega⟩
    ·
      by_cases h1 : p ≤ 188
      · exact Or.inr ⟨1, by norm_num, by rw [show Unrolled.flatInput 1 = 1 from rfl]; omega, by rw [show Unrolled.flatOutput 1 = 5 from rfl]; omega, by rw [show Unrolled.flatMax 1 = 188 from rfl]; omega⟩
      ·
        by_cases h2 : p ≤ 412
        · exact Or.inr ⟨2, by norm_num, by rw [show Unrolled.flatInput 2 = 2 from rfl]; omega, by rw [show Unrolled.flatOutput 2 = 5 from rfl]; omega, by rw [show Unrolled.flatMax 2 = 412 from rfl]; omega⟩
        ·
          by_cases h3 : p ≤ 444
          · exact Or.inr ⟨3, by norm_num, by rw [show Unrolled.flatInput 3 = 2 from rfl]; omega, by rw [show Unrolled.flatOutput 3 = 6 from rfl]; omega, by rw [show Unrolled.flatMax 3 = 444 from rfl]; omega⟩
          ·
            by_cases h4 : p ≤ 668
            · exact Or.inr ⟨4, by norm_num, by rw [show Unrolled.flatInput 4 = 3 from rfl]; omega, by rw [show Unrolled.flatOutput 4 = 6 from rfl]; omega, by rw [show Unrolled.flatMax 4 = 668 from rfl]; omega⟩
            ·
              exact Or.inr ⟨5, by norm_num, by rw [show Unrolled.flatInput 5 = 3 from rfl]; omega, by rw [show Unrolled.flatOutput 5 = 7 from rfl]; omega, by rw [show Unrolled.flatMax 5 = 676 from rfl]; omega⟩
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
