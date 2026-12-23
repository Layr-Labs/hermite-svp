import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 256

def cycleBound : Nat := 2310

def spaceBound : Nat := 8440800

def gammaNumerator : Nat := 356811923176489970264571197214468604742860800

def gammaDenominator : Nat := 18446744073709551616

private theorem n_le_1024 : n ≤ 1024 := by decide
private theorem b_pos : 0 < gammaDenominator := by decide
private theorem hc_eq : (gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1 = 84 := by decide
private theorem mi_eq : inputLimbs n = 2 := by decide
private theorem mo_eq : outputLimbs n gammaNumerator gammaDenominator = 3 := by decide
private theorem gamma_ok :
    gammaDenominator ^ 2 * (n * (2 ^ riscvDimensionEntryBits n - 1) ^ 2) ≤
      gammaNumerator ^ 2 := by decide

private theorem width_cases {p : Nat} (hp0 : 0 < p) (hp : p ≤ 256) :
    (inputLimbs p = 1 ∧
        (outputLimbs p gammaNumerator gammaDenominator = 2 ∨
          outputLimbs p gammaNumerator gammaDenominator = 3)) ∨
      (inputLimbs p = 2 ∧ outputLimbs p gammaNumerator gammaDenominator = 3) := by
  have hb_low : 17 ≤ riscvDimensionEntryBits p := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hb_high : riscvDimensionEntryBits p ≤ 80 := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
    rfl
  have ow : outputLimbs p gammaNumerator gammaDenominator =
      (riscvDimensionEntryBits p + 10 + 84 + 1 + 64 - 1) / 64 := by
    unfold outputLimbs
    dsimp only
    rw [hc_eq]
    rfl
  rw [iw, ow]
  by_cases h63 : riscvDimensionEntryBits p ≤ 63
  · left
    constructor <;> omega
  · right
    constructor <;> omega

private theorem layout_bounds {p : Nat} (hp0 : 0 < p) (hp : p ≤ 256) :
    inputLimbs p ≤ 2 ∧ outputLimbs p gammaNumerator gammaDenominator ≤ 3 := by
  rcases width_cases hp0 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem layout_valid {p k : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ n) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  have hpN : p ≤ 256 := by
    have := hp; unfold n at this; exact this
  have hbounds := layout_bounds (by omega) hpN
  have hk : k ≤ 256 := by omega
  have square : k * k ≤ 256 * 256 := Nat.mul_le_mul hk hk
  have inputSize : k * k * inputLimbs p ≤ 256 * 256 * 2 :=
    Nat.mul_le_mul square hbounds.1
  have outputSize : k * outputLimbs p gammaNumerator gammaDenominator ≤ 256 * 3 :=
    Nat.mul_le_mul hk hbounds.2
  have ib : inputBytes p k ≤ 1048584 := by unfold inputBytes; omega
  have ob : outputBytes p k gammaNumerator gammaDenominator ≤ 6144 := by
    unfold outputBytes
    rw [Nat.mul_assoc]
    omega
  have size : image.byteSize = 100 := by decide
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (100 + inputBytes p k +
        outputBytes p k gammaNumerator gammaDenominator) := by
    simp only [fixedSpaceBits, size, WORD_BITS]
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]; decide
  · rw [fixed]; unfold spaceBound; omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, fixed, dataEnd,
      DIMENSION_INPUT_BASE, spaceBound]
    omega

private theorem hS_space :
    fixedSpaceBits n n HermiteSVP.CompactMid.image gammaNumerator gammaDenominator + 64 ≤
      spaceBound := by
  unfold fixedSpaceBits inputBytes outputBytes spaceBound
  rw [show HermiteSVP.CompactMid.image.byteSize = 100 from by decide, mi_eq, mo_eq]
  decide

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  have hp0 : 0 < p := by omega
  have hpN : p ≤ 256 := by
    have := hpn; unfold n at this; exact this
  have hkN : k ≤ 256 := by omega
  constructor
  · exact layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have enough8 : 8 * k + 7 ≤ cycleBound := by unfold cycleBound; omega
    have enough9 : 9 * k + 6 ≤ cycleBound := by unfold cycleBound; omega
    obtain ⟨halted, output, cycles⟩ :=
      HermiteSVP.CompactMid.run (N := n) (p := p) (k := k) (W := cycleBound)
        (S := spaceBound) (a := gammaNumerator) (b := gammaDenominator)
        basis hk hkp (by unfold n; exact hpn) (by unfold n; omega) b_pos
        (width_cases hp0 hpN) hS_space enough8 enough9 input
    rw [show image = HermiteSVP.CompactMid.image by rfl]
    refine ⟨halted, ?_, cycles⟩
    rw [output]
    exact firstColumn_short hk hkp (by unfold n; exact hpn) b_pos gamma_ok basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
