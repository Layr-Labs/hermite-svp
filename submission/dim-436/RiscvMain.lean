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

def n : Nat := 436

def cycleBound : Nat := 4814

def spaceBound : Nat := 24481152

def gammaNumerator : Nat := 16383716526262818297176813813022922202597061744908591924363

def gammaDenominator : Nat := 18446744073709551616

private theorem n_le_1024 : n ≤ 1024 := by decide
private theorem b_pos : 0 < gammaDenominator := by decide
private theorem hc_eq : ((gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1) = 130 := by decide
private theorem mi_eq : inputLimbs n = 2 := by decide
private theorem mo_eq : outputLimbs n gammaNumerator gammaDenominator = 5 := by decide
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

private theorem layout_valid {p k : Nat} (hkp : k ≤ p) (hpN : p ≤ 436) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have hkN : k ≤ 436 := hkp.trans hpN
  have hsq : k * k ≤ 436 * 436 := Nat.mul_le_mul hkN hkN
  have hmi : inputLimbs p ≤ inputLimbs 436 := inputLimbs_mono hpN
  have hmo : outputLimbs p gammaNumerator gammaDenominator ≤
      outputLimbs 436 gammaNumerator gammaDenominator := outputLimbs_mono hpN
  have hin : k * k * inputLimbs p ≤ 436 * 436 * inputLimbs 436 := Nat.mul_le_mul hsq hmi
  have hout : k * outputLimbs p gammaNumerator gammaDenominator ≤
      436 * outputLimbs 436 gammaNumerator gammaDenominator := Nat.mul_le_mul hkN hmo
  have hin_bytes : inputBytes p k ≤ inputBytes 436 436 := by unfold inputBytes; omega
  have hout_bytes : outputBytes p k gammaNumerator gammaDenominator ≤
      outputBytes 436 436 gammaNumerator gammaDenominator := by
    rw [outputBytes_eq p k, outputBytes_eq 436 436]; omega
  have hfixed : fixedSpaceBits p k image gammaNumerator gammaDenominator ≤
      fixedSpaceBits 436 436 image gammaNumerator gammaDenominator := by
    unfold fixedSpaceBits; omega
  have hmi5 : inputLimbs 436 ≤ 5 := inputLimbs_le_five n_le_1024
  have hNN : 436 * 436 ≤ 1024 * 1024 := Nat.mul_le_mul n_le_1024 n_le_1024
  have hin_max : 436 * 436 * inputLimbs 436 ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hNN hmi5
  have hout_max : 436 * outputLimbs 436 gammaNumerator gammaDenominator ≤ 1024 * 9 :=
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

private theorem hflatN : ∀ i < 4, ∀ kk, kk ≤ Unrolled.flatMax i →
    6 + (2 * i + 2) + (1 + (Unrolled.rowLen (Unrolled.flatInput i) (Unrolled.flatOutput i) + 2) * kk + 2) ≤ 4814 - 1 := by
  intro i hi kk hmax
  interval_cases i <;> simp [Unrolled.flatInput, Unrolled.flatOutput, Unrolled.flatMax, Unrolled.rowLen] at * <;> omega

private theorem hbigN : 957 ≤ 436 → ∀ kk ≤ 436,
    6 + (2 * 4) + (4 + 1 + (1 + (8 * Unrolled.rowLen 5 9 + 2) * (kk / 8)) +
      (1 + (Unrolled.rowLen 5 9 + 2) * (kk - 8 * (kk / 8))) + 2) ≤ 4814 - 1 := by
  intro h957 kk hkk
  unfold Unrolled.rowLen
  omega

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by rw [show image = RiscvArtifact.image from rfl]; decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  have hkpos : 0 < k := hk
  have hp1024 : p ≤ 1024 := hpn.trans n_le_1024
  have hpnN : p ≤ 436 := hpn
  have hpair : (inputLimbs p = 5 ∧ outputLimbs p gammaNumerator gammaDenominator = 9 ∧ 957 ≤ p) ∨
      ∃ i < 4, inputLimbs p = Unrolled.flatInput i ∧
        outputLimbs p gammaNumerator gammaDenominator = Unrolled.flatOutput i ∧ p ≤ Unrolled.flatMax i := by
    have hiw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
      change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
      rfl
    have how : outputLimbs p gammaNumerator gammaDenominator =
        (riscvDimensionEntryBits p + 10 + 130 + 1 + 64 - 1) / 64 := by
      unfold outputLimbs
      dsimp only
      rw [hc_eq]
      rfl
    have heb : riscvDimensionEntryBits p = (p + 3) / 4 + 16 := by
      change (p ⌈/⌉ 4) + 16 = _
      rw [Nat.ceilDiv_eq_add_pred_div]
      omega
    rw [hiw, how, heb]
    by_cases h0 : p ≤ 140
    · exact Or.inr ⟨0, by norm_num, by rw [show Unrolled.flatInput 0 = 1 from rfl]; omega, by rw [show Unrolled.flatOutput 0 = 3 from rfl]; omega, by rw [show Unrolled.flatMax 0 = 140 from rfl]; omega⟩
    ·
      by_cases h1 : p ≤ 188
      · exact Or.inr ⟨1, by norm_num, by rw [show Unrolled.flatInput 1 = 1 from rfl]; omega, by rw [show Unrolled.flatOutput 1 = 4 from rfl]; omega, by rw [show Unrolled.flatMax 1 = 188 from rfl]; omega⟩
      ·
        by_cases h2 : p ≤ 396
        · exact Or.inr ⟨2, by norm_num, by rw [show Unrolled.flatInput 2 = 2 from rfl]; omega, by rw [show Unrolled.flatOutput 2 = 4 from rfl]; omega, by rw [show Unrolled.flatMax 2 = 396 from rfl]; omega⟩
        ·
          exact Or.inr ⟨3, by norm_num, by rw [show Unrolled.flatInput 3 = 2 from rfl]; omega, by rw [show Unrolled.flatOutput 3 = 5 from rfl]; omega, by rw [show Unrolled.flatMax 3 = 436 from rfl]; omega⟩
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
