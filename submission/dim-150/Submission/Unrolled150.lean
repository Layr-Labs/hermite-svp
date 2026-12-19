import Submission.Input

namespace HermiteSVP.Unrolled150

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 8192

private def encSd (rs2 : Nat) (off : Nat) : BitVec 32 :=
  let imm := off &&& 0xFFF
  let hi := (imm >>> 5) &&& 0x7F
  let lo := imm &&& 0x1F
  BitVec.ofNat 32 ((hi <<< 25) ||| (rs2 <<< 20) ||| (11 <<< 15) ||| (3 <<< 12) ||| (lo <<< 7) ||| 0x23)

private def preCode : List (BitVec 32) := [0x00361393, 0x00100293]

private def step2Code (i : Nat) : List (BitVec 32) :=
  [0x00853303, 0x43f35413, encSd 6 (16 * i), encSd 8 (16 * i + 8), 0x00750533]

private def tail2Code : List (BitVec 32) :=
  [0x00853303, 0x43f35413, 0x1665b023, 0x1685b423, 0x00000513, 0x00000073]

private def bodyACode : List (BitVec 32) := (List.range 127).flatMap step2Code
private def bumpCode : List (BitVec 32) := [0x7f058593]
private def bodyBCode : List (BitVec 32) := (List.range 22).flatMap step2Code

def image : Image := ⟨preCode ++ bodyACode ++ bumpCode ++ bodyBCode ++ tail2Code, []⟩

private abbrev word := BitVec.ofNat 64

private theorem length_flatMap_const {α : Type} (k : Nat) (f : Nat → List α)
    (hflen : ∀ j, (f j).length = k) :
    ∀ N : Nat, ((List.range N).flatMap f).length = k * N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hflen N]
    ring

private theorem getElem?_flatMap_const {α : Type} (k : Nat) (f : Nat → List α)
    (hflen : ∀ j, (f j).length = k) :
    ∀ (N i r : Nat), i < N → r < k →
      ((List.range N).flatMap f)[k * i + r]? = (f i)[r]? := by
  intro N
  induction N with
  | zero => intro _ _ hi; omega
  | succ N ih =>
    intro i r hi hr
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range N).flatMap f).length = k * N := length_flatMap_const k f hflen N
    by_cases hlt : i < N
    · have hki : k * i + r < k * N := by
        have h1 : k * (i + 1) ≤ k * N := Nat.mul_le_mul_left k (by omega)
        rw [Nat.mul_succ] at h1; omega
      rw [List.getElem?_append_left (by omega)]
      exact ih i r hlt hr
    · have heq : i = N := by omega
      rw [heq, List.getElem?_append_right (by omega), show k * N + r - ((List.range N).flatMap f).length = r by omega]

private theorem bodyA_len : bodyACode.length = 635 := by
  unfold bodyACode; rw [length_flatMap_const 5 step2Code (fun _ => rfl)]
private theorem bump_len : bumpCode.length = 1 := rfl
private theorem bodyB_len : bodyBCode.length = 110 := by
  unfold bodyBCode; rw [length_flatMap_const 5 step2Code (fun _ => rfl)]

private theorem pre_len : preCode.length = 2 := rfl
private theorem tail2_len : tail2Code.length = 6 := rfl

private theorem image_code_len : image.code.length = 754 := by
  change (preCode ++ bodyACode ++ bumpCode ++ bodyBCode ++ tail2Code).length = 754
  simp only [List.length_append, pre_len, bodyA_len, bump_len, bodyB_len, tail2_len]

theorem code_nonempty : 0 < image.code.length := by
  rw [image_code_len]; omega

private theorem image_byteSize : image.byteSize = 3016 := by
  unfold Image.byteSize
  rw [image_code_len]
  rfl

private theorem get_pre (r : Nat) (hr : r < 2) : image.code[r]? = preCode[r]? := by
  change (preCode ++ bodyACode ++ bumpCode ++ bodyBCode ++ tail2Code)[r]? = preCode[r]?
  have h4 : (preCode ++ bodyACode ++ bumpCode ++ bodyBCode).length = 748 := by
    simp only [List.length_append, pre_len, bodyA_len, bump_len, bodyB_len]
  have h3 : (preCode ++ bodyACode ++ bumpCode).length = 638 := by
    simp only [List.length_append, pre_len, bodyA_len, bump_len]
  have h2 : (preCode ++ bodyACode).length = 637 := by
    simp only [List.length_append, pre_len, bodyA_len]
  have h1 : preCode.length = 2 := rfl
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

private theorem get_bodyA (i r : Nat) (hi : i < 127) (hr : r < 5) :
    image.code[2 + 5 * i + r]? = (step2Code i)[r]? := by
  change (preCode ++ bodyACode ++ bumpCode ++ bodyBCode ++ tail2Code)[2 + 5 * i + r]? = (step2Code i)[r]?
  have h4 : (preCode ++ bodyACode ++ bumpCode ++ bodyBCode).length = 748 := by
    simp only [List.length_append, pre_len, bodyA_len, bump_len, bodyB_len]
  have h3 : (preCode ++ bodyACode ++ bumpCode).length = 638 := by
    simp only [List.length_append, pre_len, bodyA_len, bump_len]
  have h2 : (preCode ++ bodyACode).length = 637 := by
    simp only [List.length_append, pre_len, bodyA_len]
  have h1 : preCode.length = 2 := rfl
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
      show 2 + 5 * i + r - preCode.length = 5 * i + r by omega]
  exact getElem?_flatMap_const 5 step2Code (fun _ => rfl) 127 i r hi hr

private theorem get_bump : image.code[637]? = bumpCode[0]? := by
  change (preCode ++ bodyACode ++ bumpCode ++ bodyBCode ++ tail2Code)[637]? = bumpCode[0]?
  have h4 : (preCode ++ bodyACode ++ bumpCode ++ bodyBCode).length = 748 := by
    simp only [List.length_append, pre_len, bodyA_len, bump_len, bodyB_len]
  have h3 : (preCode ++ bodyACode ++ bumpCode).length = 638 := by
    simp only [List.length_append, pre_len, bodyA_len, bump_len]
  have h2 : (preCode ++ bodyACode).length = 637 := by
    simp only [List.length_append, pre_len, bodyA_len]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega), show 637 - (preCode ++ bodyACode).length = 0 by omega]

private theorem get_bodyB (j r : Nat) (hj : j < 22) (hr : r < 5) :
    image.code[638 + 5 * j + r]? = (step2Code j)[r]? := by
  change (preCode ++ bodyACode ++ bumpCode ++ bodyBCode ++ tail2Code)[638 + 5 * j + r]? = (step2Code j)[r]?
  have h4 : (preCode ++ bodyACode ++ bumpCode ++ bodyBCode).length = 748 := by
    simp only [List.length_append, pre_len, bodyA_len, bump_len, bodyB_len]
  have h3 : (preCode ++ bodyACode ++ bumpCode).length = 638 := by
    simp only [List.length_append, pre_len, bodyA_len, bump_len]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
      show 638 + 5 * j + r - (preCode ++ bodyACode ++ bumpCode).length = 5 * j + r by omega]
  exact getElem?_flatMap_const 5 step2Code (fun _ => rfl) 22 j r hj hr

private theorem get_tail2 (r : Nat) (hr : r < 6) :
    image.code[748 + r]? = tail2Code[r]? := by
  change (preCode ++ bodyACode ++ bumpCode ++ bodyBCode ++ tail2Code)[748 + r]? = tail2Code[r]?
  have h4 : (preCode ++ bodyACode ++ bumpCode ++ bodyBCode).length = 748 := by
    simp only [List.length_append, pre_len, bodyA_len, bump_len, bodyB_len]
  rw [List.getElem?_append_right (by omega),
      show 748 + r - (preCode ++ bodyACode ++ bumpCode ++ bodyBCode).length = r by omega]

private theorem decode_sdX6_16 (i : Nat) (hi : i < 127) :
    decodeInstruction (encSd 6 (16 * i)) = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (16 * i)))) := by
  interval_cases i <;> rfl

private theorem decode_sdX8_16 (i : Nat) (hi : i < 127) :
    decodeInstruction (encSd 8 (16 * i + 8)) = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (16 * i + 8)))) := by
  interval_cases i <;> rfl

private theorem decode_copy2_stepA (i : Nat) (hi : i < 127) :
    (image.code[2 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) ∧
    (image.code[2 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x8 .x6 63)) ∧
    (image.code[2 + 5 * i + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (16 * i)))) ∧
    (image.code[2 + 5 * i + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (16 * i + 8)))) ∧
    (image.code[2 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show 2 + 5 * i = 2 + 5 * i + 0 by omega, get_bodyA i 0 hi (by omega)]; rfl
  · rw [get_bodyA i 1 hi (by omega)]; rfl
  · rw [get_bodyA i 2 hi (by omega)]; exact decode_sdX6_16 i hi
  · rw [get_bodyA i 3 hi (by omega)]; exact decode_sdX8_16 i hi
  · rw [get_bodyA i 4 hi (by omega)]; rfl

private theorem decode_copy2_stepB (j : Nat) (hj : j < 22) :
    (image.code[638 + 5 * j]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) ∧
    (image.code[638 + 5 * j + 1]?).bind decodeInstruction = some (.base (.SRAI .x8 .x6 63)) ∧
    (image.code[638 + 5 * j + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (16 * j)))) ∧
    (image.code[638 + 5 * j + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (16 * j + 8)))) ∧
    (image.code[638 + 5 * j + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show 638 + 5 * j = 638 + 5 * j + 0 by omega, get_bodyB j 0 hj (by omega)]; rfl
  · rw [get_bodyB j 1 hj (by omega)]; rfl
  · rw [get_bodyB j 2 hj (by omega)]; exact decode_sdX6_16 j (by omega)
  · rw [get_bodyB j 3 hj (by omega)]; exact decode_sdX8_16 j (by omega)
  · rw [get_bodyB j 4 hj (by omega)]; rfl

private theorem inputLimbs_eq_one {p : Nat} (hp1 : 0 < p) (hp : p ≤ 150) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_eq_two {p : Nat} (hp1 : 0 < p) (hpn : p ≤ 150) :
    outputLimbs p 220630421856923447285713 1000000 = 2 := by
  have h : ∀ q : Nat, q ≤ 150 → 0 < q → outputLimbs q 220630421856923447285713 1000000 = 2 := by decide
  exact h p hpn hp1

private theorem outputLimbs_le_two {p : Nat} (hp1 : 0 < p) (hpn : p ≤ 150) :
    outputLimbs p 220630421856923447285713 1000000 ≤ 2 := by
  rw [outputLimbs_eq_two hp1 hpn]

private theorem entryBits_le {p : Nat} (hp1 : 0 < p) (hp : p ≤ 150) :
    riscvDimensionEntryBits p ≤ 54 := by
  interval_cases p <;> decide

theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 150) :
    DimensionLayoutValid p k image 1485504 220630421856923447285713 1000000 := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 150 := by omega
  have hkk : k * k ≤ 22500 := Nat.mul_le_mul hkn hkn
  have hdb : DIMENSION_INPUT_BASE + 8 * (1 + 22500 + 300) ≤ Riscv.dataBase image := by
    unfold Riscv.dataBase; change _ ≤ Riscv.MEMORY_BYTES - 8 * 0; decide
  have hwb : WORD_BITS = 64 := rfl
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [iw, image_byteSize, hwb]
  rw [outputLimbs_eq_two hp1 hp]; dsimp only; refine ⟨by decide, by omega, by omega⟩

private theorem dvd_det_of_col0_dvd {k : Nat} (hk : 0 < k) (basis : Basis k) (M : Int)
    (hdvd : ∀ i : Fin k, M ∣ basis i ⟨0, hk⟩) : M ∣ basis.det := by
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hmem : (⟨0, hk⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
  exact dvd_trans (hdvd (σ ⟨0, hk⟩)) (Finset.dvd_prod_of_mem (fun j => basis (σ j) j) hmem)

theorem short_col0_tight {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 150)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 220630421856923447285713 1000000 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨hdet, hentries⟩ := input
  have hp_pos : 0 < p := by omega
  have eb : riscvDimensionEntryBits p ≤ 54 := entryBits_le hp_pos hp
  have : NeZero k := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk⟩ (fun i => congrFun hzero i))
  · refine ⟨fun j => if j.val = 0 then 1 else 0, fun i => ?_⟩
    simp [Finset.sum_ite_eq']
  · unfold HermiteLengthBound squaredNorm
    have hdet_pos : (0 : ℝ) < (|basis.det| : ℝ) := by
      exact_mod_cast abs_pos.mpr hdet
    have hdet_ge1 : (1 : ℝ) ≤ (|basis.det| : ℝ) := by
      have : (1 : Int) ≤ |basis.det| := Int.one_le_abs hdet
      exact_mod_cast this
    have hrhs_nn : (0 : ℝ) ≤ ((220630421856923447285713 : Nat) : ℝ) / ((1000000 : Nat) : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_pos.le]
    have hM (i : Fin k) : (basis i ⟨0, hk⟩).natAbs ≤ 18014398509481983 :=
      Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (hentries i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb))
    have hpow_ge1 : (1 : ℝ) ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) :=
      Real.one_le_rpow hdet_ge1 (by positivity)
    have hsum : ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ) ≤ 150 * (18014398509481983 : ℝ) ^ 2 := by
      have hle_k : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ ∑ _i : Fin k, (18014398509481983 : Int) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_k
      have hle_n : (k : Int) * 18014398509481983 ^ 2 ≤ 150 * 18014398509481983 ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 150 by omega)) (by positivity)
      exact_mod_cast le_trans hle_k hle_n
    have hgamma_sq : (150 : ℝ) * (18014398509481983 : ℝ) ^ 2 ≤ ((220630421856923447285713 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have hgamma_nn : (0 : ℝ) ≤ ((220630421856923447285713 : ℝ) / (1000000 : ℝ)) ^ 2 := by positivity
    calc ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ)
        ≤ (150 : ℝ) * (18014398509481983 : ℝ) ^ 2 := hsum
      _ ≤ ((220630421856923447285713 : ℝ) / (1000000 : ℝ)) ^ 2 := hgamma_sq
      _ = ((220630421856923447285713 : ℝ) / (1000000 : ℝ)) ^ 2 * 1 := (mul_one _).symm
      _ ≤ ((220630421856923447285713 : ℝ) / (1000000 : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) :=
          mul_le_mul_of_nonneg_left hpow_ge1 hgamma_nn

private theorem decodeSigned_two_sext (x : BitVec 64) :
    (x.toNat : Int) + (2 : Int) ^ 64 * (BitVec.sshiftRight x 63).toInt = x.toInt := by
  by_cases h : x.toNat < 2 ^ 63
  · have hmsb : x.msb = false := by
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega
    have hbit63 : x[63] = false := by
      have := BitVec.msb_eq_getLsbD_last (x := x); simpa [hmsb] using this
    have hsr : BitVec.sshiftRight x 63 = 0#64 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      simp only [BitVec.getElem_sshiftRight, BitVec.getElem_zero]
      split
      · have hi0 : i = 0 := by omega
        subst hi0; exact hbit63
      · exact hmsb
    have hti : x.toInt = (x.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
    rw [hsr, hti]; simp
  · have hmsb : x.msb = true := by
      rw [BitVec.msb_eq_decide, decide_eq_true_iff]; omega
    have hbit63 : x[63] = true := by
      have := BitVec.msb_eq_getLsbD_last (x := x); simpa [hmsb] using this
    have hsr : BitVec.sshiftRight x 63 = BitVec.allOnes 64 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      simp only [BitVec.getElem_sshiftRight, BitVec.getElem_allOnes]
      split
      · have hi0 : i = 0 := by omega
        subst hi0; exact hbit63
      · exact hmsb
    have hti : x.toInt = (x.toNat : Int) - (2 : Int) ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]; norm_cast
    have hneg1 : (BitVec.allOnes 64).toInt = -1 := by decide
    rw [hsr, hneg1, hti]; ring

private theorem word_shl3 (k : Nat) (_hkle : k ≤ 150) :
    (word k) <<< (3 : Nat) = word (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem signExtend12_ofNat_small (off : Nat) (hoff : off < 2048) :
    signExtend12 (BitVec.ofNat 12 off) = word off := by
  apply BitVec.eq_of_toInt_eq
  have h1 : (signExtend12 (BitVec.ofNat 12 off)).toInt = (BitVec.ofNat 12 off).toInt := by
    unfold signExtend12; exact BitVec.toInt_signExtend_of_le (by decide)
  rw [h1]
  have h2 : (BitVec.ofNat 12 off).toInt = (off : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have h3 : (word off).toInt = (off : Int) := by
    rw [word, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [h2, h3]

private theorem permits_aligned_in_total {p k addr : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 150)
    (halign : addr % 8 = 0)
    (hlo : DIMENSION_INPUT_BASE ≤ addr)
    (hhi : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 22500 + 300)) :
    (dimensionRegions p k image 1485504 220630421856923447285713 1000000).permits image addr 8 false = true ∧
    (dimensionRegions p k image 1485504 220630421856923447285713 1000000).permits image addr 8 true = true := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 150 := by omega
  have hkk : k * k ≤ 22500 := Nat.mul_le_mul hkn hkn
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hwb : WORD_BITS = 64 := rfl
  unfold MemoryRegions.permits regionContains dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [iw, image_byteSize, hwb]
  rw [outputLimbs_eq_two hp1 hp]; dsimp only
  by_cases h1 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1)
  · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; left; exact ⟨hlo, h1⟩)
  · by_cases h2 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * k * 2
    · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; right; exact ⟨by omega, h2⟩)
    · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; right; exact ⟨by omega, by omega⟩)

private theorem accessValid_of_bounds (addr : Nat) (halign : addr % 8 = 0) (hhi : addr + 8 ≤ MEMORY_BYTES) :
    accessValid (word addr) 8 = true := by
  have hmem64 : MEMORY_BYTES ≤ 2 ^ 64 := by decide
  have hlt : addr < 2 ^ 64 := by omega
  unfold accessValid rangeValid word
  have hmod : addr % 2 ^ 64 = addr := Nat.mod_eq_of_lt hlt
  simp only [BitVec.toNat_ofNat, hmod, decide_eq_true_eq, Bool.and_eq_true]; exact ⟨hhi, halign⟩

private theorem word_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    word a ≠ word b := by
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hne this

private theorem h_step2_perm (p k step : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 150) (hstep : step < 127) :
    word (DIMENSION_INPUT_BASE + step * (8 * k)) + signExtend12 8 = word (DIMENSION_INPUT_BASE + step * (8 * k) + 8) ∧
    word (riscvDimensionOutputBase p k) + signExtend12 (BitVec.ofNat 12 (16 * step)) = word (riscvDimensionOutputBase p k + 16 * step) ∧
    word (riscvDimensionOutputBase p k) + signExtend12 (BitVec.ofNat 12 (16 * step + 8)) = word (riscvDimensionOutputBase p k + 16 * step + 8) ∧
    accessValid (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 16 * step)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 16 * step + 8)) 8 = true ∧
    (dimensionRegions p k image 1485504 220630421856923447285713 1000000).permits image (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)).toNat 8 false = true ∧
    (dimensionRegions p k image 1485504 220630421856923447285713 1000000).permits image (word (riscvDimensionOutputBase p k + 16 * step)).toNat 8 true = true ∧
    (dimensionRegions p k image 1485504 220630421856923447285713 1000000).permits image (word (riscvDimensionOutputBase p k + 16 * step + 8)).toNat 8 true = true := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 150 := by omega
  have hkk : k * k ≤ 22500 := Nat.mul_le_mul hkn hkn
  have hsk : step * k ≤ (149) * 150 := Nat.mul_le_mul (by omega) hkn
  have hsk8 : step * (8 * k) = 8 * (step * k) := by ring
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hperm_in := (permits_aligned_in_total (addr := DIMENSION_INPUT_BASE + step * (8 * k) + 8) hk hkp hp (by rw [hsk8]; omega) (by omega) (by rw [hsk8]; omega)).1
  have hperm_lo := (permits_aligned_in_total (addr := riscvDimensionOutputBase p k + 16 * step) hk hkp hp (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)).2
  have hperm_hi := (permits_aligned_in_total (addr := riscvDimensionOutputBase p k + 16 * step + 8) hk hkp hp (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)).2
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 22500 + 300) ≤ MEMORY_BYTES := by decide
  have hmem64 : MEMORY_BYTES ≤ 2 ^ 64 := by decide
  have hlt_in : DIMENSION_INPUT_BASE + step * (8 * k) + 8 < 2 ^ 64 := by rw [hsk8]; omega
  have hlt_lo : riscvDimensionOutputBase p k + 16 * step < 2 ^ 64 := by rw [hdst_eq]; omega
  have hlt_hi : riscvDimensionOutputBase p k + 16 * step + 8 < 2 ^ 64 := by rw [hdst_eq]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h8 : signExtend12 8 = word 8 := by decide
    rw [h8]; exact (BitVec.ofNat_add _ _).symm
  · rw [signExtend12_ofNat_small (16 * step) (by omega)]; exact (BitVec.ofNat_add _ _).symm
  · rw [signExtend12_ofNat_small (16 * step + 8) (by omega)]
    rw [show riscvDimensionOutputBase p k + 16 * step + 8 = riscvDimensionOutputBase p k + (16 * step + 8) by omega]
    exact (BitVec.ofNat_add _ _).symm
  · exact accessValid_of_bounds _ (by rw [hsk8]; omega) (by rw [hsk8]; omega)
  · exact accessValid_of_bounds _ (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)
  · exact accessValid_of_bounds _ (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)
  · rw [show (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)).toNat = DIMENSION_INPUT_BASE + step * (8 * k) + 8 by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_in]
    exact hperm_in
  · rw [show (word (riscvDimensionOutputBase p k + 16 * step)).toNat = riscvDimensionOutputBase p k + 16 * step by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_lo]
    exact hperm_lo
  · rw [show (word (riscvDimensionOutputBase p k + 16 * step + 8)).toNat = riscvDimensionOutputBase p k + 16 * step + 8 by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_hi]
    exact hperm_hi


private theorem h_step2_perm_B (p k j : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 150) (hj : j ≤ 22) :
    word (DIMENSION_INPUT_BASE + (127 + j) * (8 * k)) + signExtend12 8 = word (DIMENSION_INPUT_BASE + (127 + j) * (8 * k) + 8) ∧
    word (riscvDimensionOutputBase p k + 2032) + signExtend12 (BitVec.ofNat 12 (16 * j)) = word (riscvDimensionOutputBase p k + 2032 + 16 * j) ∧
    word (riscvDimensionOutputBase p k + 2032) + signExtend12 (BitVec.ofNat 12 (16 * j + 8)) = word (riscvDimensionOutputBase p k + 2032 + 16 * j + 8) ∧
    accessValid (word (DIMENSION_INPUT_BASE + (127 + j) * (8 * k) + 8)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 2032 + 16 * j)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 2032 + 16 * j + 8)) 8 = true ∧
    (dimensionRegions p k image 1485504 220630421856923447285713 1000000).permits image (word (DIMENSION_INPUT_BASE + (127 + j) * (8 * k) + 8)).toNat 8 false = true ∧
    (dimensionRegions p k image 1485504 220630421856923447285713 1000000).permits image (word (riscvDimensionOutputBase p k + 2032 + 16 * j)).toNat 8 true = true ∧
    (dimensionRegions p k image 1485504 220630421856923447285713 1000000).permits image (word (riscvDimensionOutputBase p k + 2032 + 16 * j + 8)).toNat 8 true = true := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 150 := by omega
  have hkk : k * k ≤ 22500 := Nat.mul_le_mul hkn hkn
  have hsk : (127 + j) * k ≤ (149) * 150 := Nat.mul_le_mul (by omega) hkn
  have hsk8 : (127 + j) * (8 * k) = 8 * ((127 + j) * k) := by ring
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hperm_in := (permits_aligned_in_total (addr := DIMENSION_INPUT_BASE + (127 + j) * (8 * k) + 8) hk hkp hp (by rw [hsk8]; omega) (by omega) (by rw [hsk8]; omega)).1
  have hperm_lo := (permits_aligned_in_total (addr := riscvDimensionOutputBase p k + 2032 + 16 * j) hk hkp hp (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)).2
  have hperm_hi := (permits_aligned_in_total (addr := riscvDimensionOutputBase p k + 2032 + 16 * j + 8) hk hkp hp (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)).2
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 22500 + 300) ≤ MEMORY_BYTES := by decide
  have hmem64 : MEMORY_BYTES ≤ 2 ^ 64 := by decide
  have hlt_in : DIMENSION_INPUT_BASE + (127 + j) * (8 * k) + 8 < 2 ^ 64 := by rw [hsk8]; omega
  have hlt_lo : riscvDimensionOutputBase p k + 2032 + 16 * j < 2 ^ 64 := by rw [hdst_eq]; omega
  have hlt_hi : riscvDimensionOutputBase p k + 2032 + 16 * j + 8 < 2 ^ 64 := by rw [hdst_eq]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h8 : signExtend12 8 = word 8 := by decide
    rw [h8]; exact (BitVec.ofNat_add _ _).symm
  · rw [signExtend12_ofNat_small (16 * j) (by omega)]; exact (BitVec.ofNat_add _ _).symm
  · rw [signExtend12_ofNat_small (16 * j + 8) (by omega)]
    rw [show riscvDimensionOutputBase p k + 2032 + 16 * j + 8 = (riscvDimensionOutputBase p k + 2032) + (16 * j + 8) by omega]
    exact (BitVec.ofNat_add _ _).symm
  · exact accessValid_of_bounds _ (by rw [hsk8]; omega) (by rw [hsk8]; omega)
  · exact accessValid_of_bounds _ (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)
  · exact accessValid_of_bounds _ (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)
  · rw [show (word (DIMENSION_INPUT_BASE + (127 + j) * (8 * k) + 8)).toNat = DIMENSION_INPUT_BASE + (127 + j) * (8 * k) + 8 by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_in]
    exact hperm_in
  · rw [show (word (riscvDimensionOutputBase p k + 2032 + 16 * j)).toNat = riscvDimensionOutputBase p k + 2032 + 16 * j by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_lo]
    exact hperm_lo
  · rw [show (word (riscvDimensionOutputBase p k + 2032 + 16 * j + 8)).toNat = riscvDimensionOutputBase p k + 2032 + 16 * j + 8 by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_hi]
    exact hperm_hi

private theorem setReg_getReg_ne (s : State) (rd : Reg) (v : Word) (r : Reg) (hne : r ≠ rd) :
    (s.setReg rd v).getReg r = s.getReg r := by
  dsimp [MachineState.getReg, MachineState.setReg]; cases rd <;> cases r <;> simp_all

private theorem setReg_getReg_eq (s : State) (rd : Reg) (v : Word) (hne : rd ≠ .x0) :
    (s.setReg rd v).getReg rd = v := by
  dsimp [MachineState.getReg, MachineState.setReg]; cases rd <;> simp_all

private theorem setPC_getReg (s : State) (p : Word) (r : Reg) : (s.setPC p).getReg r = s.getReg r := rfl
private theorem setMem_getReg (s : State) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := rfl

private theorem pc_step (idx : Nat) :
    word (4096 + 4 * idx) + 4#64 = word (4096 + 4 * (idx + 1)) := by
  change BitVec.ofNat 64 (4096 + 4 * idx) + BitVec.ofNat 64 4 = BitVec.ofNat 64 (4096 + 4 * (idx + 1))
  rw [← BitVec.ofNat_add, show 4096 + 4 * idx + 4 = 4096 + 4 * (idx + 1) by omega]

private theorem getReg_exec_SLLI (s : State) (rd rs : Reg) (sh : BitVec 6) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.SLLI rd rs sh)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]

private theorem getMem_exec_SLLI (s : State) (rd rs : Reg) (sh : BitVec 6) (a : Word) :
    (execInstrBr s (.SLLI rd rs sh)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_LD (s : State) (rd rs : Reg) (imm : BitVec 12) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.LD rd rs imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]

private theorem getMem_exec_LD (s : State) (rd rs : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.LD rd rs imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_SRAI (s : State) (rd rs : Reg) (sh : BitVec 6) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.SRAI rd rs sh)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]

private theorem getMem_exec_SRAI (s : State) (rd rs : Reg) (sh : BitVec 6) (a : Word) :
    (execInstrBr s (.SRAI rd rs sh)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_SD (s : State) (rs1 rs2 : Reg) (imm : BitVec 12) (r : Reg) :
    (execInstrBr s (.SD rs1 rs2 imm)).getReg r = s.getReg r := by
  rfl

private theorem getMem_exec_SD (s : State) (rs1 rs2 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.SD rs1 rs2 imm)).getMem a =
      if a = s.getReg rs1 + signExtend12 imm then s.getReg rs2 else s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setMem]
  by_cases h : a = s.getReg rs1 + signExtend12 imm
  · subst h; simp
  · simp [h]

private theorem getReg_exec_ADD (s : State) (rd rs1 rs2 : Reg) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]

private theorem getMem_exec_ADD (s : State) (rd rs1 rs2 : Reg) (a : Word) :
    (execInstrBr s (.ADD rd rs1 rs2)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem getReg_exec_ADDI (s : State) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_ne _ _ _ _ hne]

private theorem getMem_exec_ADDI (s : State) (rd rs1 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.ADDI rd rs1 imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem run_copy2_step {regs : MemoryRegions} {s : State} {idx src dst off stride : Nat}
    (hb0 : idx < 2 ^ 40) (hb1 : idx + 1 < 2 ^ 40) (hb2 : idx + 2 < 2 ^ 40) (hb3 : idx + 3 < 2 ^ 40) (hb4 : idx + 4 < 2 ^ 40)
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SRAI .x8 .x6 63)))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 off))))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (off + 8)))))
    (hdec4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)))
    (hpc   : s.pc = word (4096 + 4 * idx))
    (hx5   : s.getReg .x5  = 1#64)
    (hsrc  : s.getReg .x10 = word src)
    (hdst  : s.getReg .x11 = word dst)
    (hstr  : s.getReg .x7  = word stride)
    (hsrc8 : word src + signExtend12 8 = word (src + 8))
    (hdst0 : word dst + signExtend12 (BitVec.ofNat 12 off) = word (dst + off))
    (hdst1 : word dst + signExtend12 (BitVec.ofNat 12 (off + 8)) = word (dst + off + 8))
    (hne01 : word (dst + off) ≠ word (dst + off + 8))
    (hvalS : accessValid (word (src + 8)) 8 = true)
    (hval0 : accessValid (word (dst + off)) 8 = true)
    (hval1 : accessValid (word (dst + off + 8)) 8 = true)
    (hprmS : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprm0 : regs.permits image (word (dst + off)).toNat 8 true = true)
    (hprm1 : regs.permits image (word (dst + off + 8)).toNat 8 true = true) :
    ∃ s' : State,
      GuardedRuns regs image s s' 5 5 ∧
      s'.pc = word (4096 + 4 * (idx + 5)) ∧
      s'.getReg .x5  = 1#64 ∧
      s'.getReg .x10 = word (src + stride) ∧
      s'.getReg .x11 = word dst ∧
      s'.getReg .x7  = word stride ∧
      s'.getMem (word (dst + off)) = s.getMem (word (src + 8)) ∧
      s'.getMem (word (dst + off + 8)) = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 ∧
      (∀ a : Word, a ≠ word (dst + off) → a ≠ word (dst + off + 8) → s'.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x6 63)
  let s3 := execInstrBr s2 (.SD .x11 .x6 (BitVec.ofNat 12 off))
  let s4 := execInstrBr s3 (.SD .x11 .x8 (BitVec.ofNat 12 (off + 8)))
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x7)
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s idx (.base (.LD .x6 .x10 8)) hb0 hpc hdec0)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * (idx + 1)) := by change s.pc + 4#64 = _; rw [hpc]; exact pc_step idx
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 (idx + 1) (.base (.SRAI .x8 .x6 63)) hb1 pc1 hdec1) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * (idx + 2)) := by change s1.pc + 4#64 = _; rw [pc1]; exact pc_step (idx + 1)
  have hdst2 : s2.getReg .x11 = word dst := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hdst]
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 (idx + 2) (.base (.SD .x11 .x6 (BitVec.ofNat 12 off))) hb2 pc2 hdec2)
      (by simp only [instructionMemoryAllowed, memAccess, hdst2, hdst0]; exact hprm0)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst2, hdst0, hval0, ite_true, s3])
  have pc3 : s3.pc = word (4096 + 4 * (idx + 3)) := by change s2.pc + 4#64 = _; rw [pc2]; exact pc_step (idx + 2)
  have hdst3 : s3.getReg .x11 = word dst := by rw [getReg_exec_SD, hdst2]
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 (idx + 3) (.base (.SD .x11 .x8 (BitVec.ofNat 12 (off + 8)))) hb3 pc3 hdec3)
      (by simp only [instructionMemoryAllowed, memAccess, hdst3, hdst1]; exact hprm1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst3, hdst1, hval1, ite_true, s4])
  have pc4 : s4.pc = word (4096 + 4 * (idx + 4)) := by change s3.pc + 4#64 = _; rw [pc3]; exact pc_step (idx + 3)
  have g4 : GuardedRuns regs image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 (idx + 4) (.base (.ADD .x10 .x10 .x7)) hb4 pc4 hdec4) rfl rfl
  have pc5 : s5.pc = word (4096 + 4 * (idx + 5)) := by change s4.pc + 4#64 = _; rw [pc4]; exact pc_step (idx + 4)
  have hx6_1 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
    dsimp only [s1, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
  have hx6_2 : s2.getReg .x6 = s.getMem (word (src + 8)) := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), hx6_1]
  have hx8_2 : s2.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
    dsimp only [s2, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx6_1]
    rfl
  have hx8_3 : s3.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
    rw [getReg_exec_SD, hx8_2]
  have hm_s3 (a : Word) : s3.getMem a = if a = word (dst + off) then s.getMem (word (src + 8)) else s.getMem a := by
    rw [getMem_exec_SD, hdst2, hdst0, hx6_2, getMem_exec_SRAI, getMem_exec_LD]
  have hm_s4 (a : Word) : s4.getMem a = if a = word (dst + off + 8) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s3.getMem a := by
    rw [getMem_exec_SD, hdst3, hdst1, hx8_3]
  have hm_s5 (a : Word) : s5.getMem a = s4.getMem a := getMem_exec_ADD _ _ _ _ _
  have hreg_step (r : Reg) (hr6 : r ≠ .x6) (hr8 : r ≠ .x8) : s4.getReg r = s.getReg r := by
    rw [getReg_exec_SD, getReg_exec_SD, getReg_exec_SRAI _ _ _ _ _ hr8, getReg_exec_LD _ _ _ _ _ hr6]
  refine ⟨s5, (((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4, pc5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getReg_exec_ADD _ _ _ _ _ (by decide), hreg_step .x5 (by decide) (by decide), hx5]
  · dsimp only [s5, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide),
      hreg_step .x10 (by decide) (by decide), hreg_step .x7 (by decide) (by decide),
      hsrc, hstr, word, BitVec.ofNat_add]
  · rw [getReg_exec_ADD _ _ _ _ _ (by decide), hreg_step .x11 (by decide) (by decide), hdst]
  · rw [getReg_exec_ADD _ _ _ _ _ (by decide), hreg_step .x7 (by decide) (by decide), hstr]
  · rw [hm_s5, hm_s4, if_neg hne01, hm_s3, if_pos rfl]
  · rw [hm_s5, hm_s4, if_pos rfl]
  · intro a hne0 hne1
    rw [hm_s5, hm_s4, if_neg hne1, hm_s3, if_neg hne0]

private theorem run_copy2_stepsA {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 150)
    {s3 : State}
    (hpc3 : s3.pc = word (4096 + 4 * 2))
    (hx5  : s3.getReg .x5  = 1#64)
    (hx10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE)
    (hx11 : s3.getReg .x11 = word (riscvDimensionOutputBase p k))
    (hx7  : s3.getReg .x7  = word (8 * k)) :
    ∀ m : Nat, m ≤ 127 →
    ∃ sm : State,
      GuardedRuns (dimensionRegions p k image 1485504 220630421856923447285713 1000000) image s3 sm (5 * m) (5 * m) ∧
      sm.pc = word (4096 + 4 * (2 + 5 * m)) ∧
      sm.getReg .x5  = 1#64 ∧
      sm.getReg .x10 = word (DIMENSION_INPUT_BASE + m * (8 * k)) ∧
      sm.getReg .x11 = word (riscvDimensionOutputBase p k) ∧
      sm.getReg .x7  = word (8 * k) ∧
      (∀ i < m, i < k →
        sm.getMem (word (riscvDimensionOutputBase p k + 16 * i)) = s3.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8)) ∧
        sm.getMem (word (riscvDimensionOutputBase p k + 16 * i + 8)) = BitVec.sshiftRight (s3.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) 63) ∧
      (∀ i < k, sm.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8)) = s3.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hkn : k ≤ 150 := by omega
  have hkk : k * k ≤ 22500 := Nat.mul_le_mul hkn hkn
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 22500 + 300) < 2 ^ 64 := by decide
  intro m hm
  induction m with
  | zero =>
    refine ⟨s3, GuardedRuns.zero _ _ _, hpc3, hx5, by simpa using hx10, hx11, hx7, ?_, ?_⟩
    · intro i hi; omega
    · intro i _; rfl
  | succ m ih =>
    obtain ⟨sm, gm, pcm, h5m, h10m, h11m, h7m, hcopy, hin⟩ := ih (by omega)
    obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := decode_copy2_stepA m (by omega)
    obtain ⟨ha, hb0, hb1, hc, hd0v, hd1v, he, hf0, hf1⟩ := h_step2_perm p k m hk hkp hp (by omega)
    have hne01 : word (riscvDimensionOutputBase p k + 16 * m) ≠ word (riscvDimensionOutputBase p k + 16 * m + 8) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    obtain ⟨sm1, gstep, pc1, h5_1, h10_1, h11_1, h7_1, hmw0, hmw1, hmo⟩ :=
      run_copy2_step (idx := 2 + 5 * m) (src := DIMENSION_INPUT_BASE + m * (8 * k))
        (dst := riscvDimensionOutputBase p k) (off := 16 * m) (stride := 8 * k)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        hd0 hd1 hd2 hd3 hd4 pcm h5m h10m h11m h7m ha hb0 hb1 hne01 hc hd0v hd1v he hf0 hf1
    refine ⟨sm1, ?_, ?_, h5_1, ?_, h11_1, h7_1, ?_, ?_⟩
    · exact gm.thenDo gstep
    · convert pc1 using 2
    · convert h10_1 using 2; ring
    · intro i him hik
      by_cases heq : i = m
      · subst heq
        rw [hmw0, hmw1, hin i hik]; exact ⟨rfl, rfl⟩
      · have hne_lo0 : word (riscvDimensionOutputBase p k + 16 * i) ≠ word (riscvDimensionOutputBase p k + 16 * m) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        have hne_lo1 : word (riscvDimensionOutputBase p k + 16 * i) ≠ word (riscvDimensionOutputBase p k + 16 * m + 8) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        have hne_hi0 : word (riscvDimensionOutputBase p k + 16 * i + 8) ≠ word (riscvDimensionOutputBase p k + 16 * m) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        have hne_hi1 : word (riscvDimensionOutputBase p k + 16 * i + 8) ≠ word (riscvDimensionOutputBase p k + 16 * m + 8) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        rw [hmo _ hne_lo0 hne_lo1, hmo _ hne_hi0 hne_hi1]
        exact hcopy i (by omega) hik
    · intro i hik
      have hik8 : i * (8 * k) = 8 * (i * k) := by ring
      have hik2 : i * k + 1 ≤ k * k := by
        have : i + 1 ≤ k := hik
        calc i * k + 1 ≤ i * k + k := by omega
          _ = (i + 1) * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k this
      have hne0 : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word (riscvDimensionOutputBase p k + 16 * m) :=
        word_ne_of_lt (by omega) (by omega) (by omega)
      have hne1 : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word (riscvDimensionOutputBase p k + 16 * m + 8) :=
        word_ne_of_lt (by omega) (by omega) (by omega)
      rw [hmo _ hne0 hne1, hin i hik]


private theorem run_bump {regs : MemoryRegions} {s : State} {dst src stride : Nat}
    (hpc  : s.pc = word (4096 + 4 * 637))
    (hx5  : s.getReg .x5  = 1#64)
    (hx10 : s.getReg .x10 = word src)
    (hx11 : s.getReg .x11 = word dst)
    (hx7  : s.getReg .x7  = word stride) :
    ∃ sb : State,
      GuardedRuns regs image s sb 1 1 ∧
      sb.pc = word (4096 + 4 * 638) ∧
      sb.getReg .x5  = 1#64 ∧
      sb.getReg .x10 = word src ∧
      sb.getReg .x11 = word (dst + 2032) ∧
      sb.getReg .x7  = word stride ∧
      (∀ a : Word, sb.getMem a = s.getMem a) := by
  let sb := execInstrBr s (.ADDI .x11 .x11 (BitVec.ofNat 12 2032))
  have hf : (image.code[637]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 2032))) := by
    rw [get_bump]; rfl
  have g : GuardedRuns regs image s sb 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 637 _ (by decide) hpc hf) rfl rfl
  have pcb : sb.pc = word (4096 + 4 * 638) := by change s.pc + 4#64 = _; rw [hpc]; exact pc_step 637
  have hx11b : sb.getReg .x11 = word (dst + 2032) := by
    dsimp only [sb, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx11, signExtend12_ofNat_small 2032 (by omega)]
    exact (BitVec.ofNat_add _ _).symm
  refine ⟨sb, g, pcb,
    by rw [getReg_exec_ADDI _ _ _ _ _ (by decide), hx5],
    by rw [getReg_exec_ADDI _ _ _ _ _ (by decide), hx10],
    hx11b,
    by rw [getReg_exec_ADDI _ _ _ _ _ (by decide), hx7],
    fun a => getMem_exec_ADDI _ _ _ _ a⟩

private theorem run_copy2_stepsB {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 150)
    {sB0 : State}
    (hpcB : sB0.pc = word (4096 + 4 * 638))
    (hx5  : sB0.getReg .x5  = 1#64)
    (hx10 : sB0.getReg .x10 = word (DIMENSION_INPUT_BASE + 127 * (8 * k)))
    (hx11 : sB0.getReg .x11 = word (riscvDimensionOutputBase p k + 2032))
    (hx7  : sB0.getReg .x7  = word (8 * k)) :
    ∀ m : Nat, m ≤ 22 →
    ∃ sm : State,
      GuardedRuns (dimensionRegions p k image 1485504 220630421856923447285713 1000000) image sB0 sm (5 * m) (5 * m) ∧
      sm.pc = word (4096 + 4 * (638 + 5 * m)) ∧
      sm.getReg .x5  = 1#64 ∧
      sm.getReg .x10 = word (DIMENSION_INPUT_BASE + (127 + m) * (8 * k)) ∧
      sm.getReg .x11 = word (riscvDimensionOutputBase p k + 2032) ∧
      sm.getReg .x7  = word (8 * k) ∧
      (∀ j < m, 127 + j < k →
        sm.getMem (word (riscvDimensionOutputBase p k + 2032 + 16 * j)) = sB0.getMem (word (DIMENSION_INPUT_BASE + (127 + j) * (8 * k) + 8)) ∧
        sm.getMem (word (riscvDimensionOutputBase p k + 2032 + 16 * j + 8)) = BitVec.sshiftRight (sB0.getMem (word (DIMENSION_INPUT_BASE + (127 + j) * (8 * k) + 8))) 63) ∧
      (∀ i < 127,
        sm.getMem (word (riscvDimensionOutputBase p k + 16 * i)) = sB0.getMem (word (riscvDimensionOutputBase p k + 16 * i)) ∧
        sm.getMem (word (riscvDimensionOutputBase p k + 16 * i + 8)) = sB0.getMem (word (riscvDimensionOutputBase p k + 16 * i + 8))) ∧
      (∀ i < k, sm.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8)) = sB0.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hkn : k ≤ 150 := by omega
  have hkk : k * k ≤ 22500 := Nat.mul_le_mul hkn hkn
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 22500 + 300) < 2 ^ 64 := by decide
  intro m hm
  induction m with
  | zero =>
    refine ⟨sB0, GuardedRuns.zero _ _ _, hpcB, hx5, by simpa using hx10, hx11, hx7, ?_, ?_, ?_⟩
    · intro j hj; omega
    · intro i _; exact ⟨rfl, rfl⟩
    · intro i _; rfl
  | succ m ih =>
    obtain ⟨sm, gm, pcm, h5m, h10m, h11m, h7m, hcopyB, hpresA, hin⟩ := ih (by omega)
    obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := decode_copy2_stepB m (by omega)
    obtain ⟨ha, hb0, hb1, hc, hd0v, hd1v, he, hf0, hf1⟩ := h_step2_perm_B p k m hk hkp hp (by omega)
    have hne01 : word (riscvDimensionOutputBase p k + 2032 + 16 * m) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m + 8) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    obtain ⟨sm1, gstep, pc1, h5_1, h10_1, h11_1, h7_1, hmw0, hmw1, hmo⟩ :=
      run_copy2_step (idx := 638 + 5 * m) (src := DIMENSION_INPUT_BASE + (127 + m) * (8 * k))
        (dst := riscvDimensionOutputBase p k + 2032) (off := 16 * m) (stride := 8 * k)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        hd0 hd1 hd2 hd3 hd4 pcm h5m h10m h11m h7m ha hb0 hb1 hne01 hc hd0v hd1v he hf0 hf1
    refine ⟨sm1, ?_, ?_, h5_1, ?_, h11_1, h7_1, ?_, ?_, ?_⟩
    · exact gm.thenDo gstep
    · convert pc1 using 2
    · convert h10_1 using 2; ring
    · intro j hjm hjk
      by_cases heq : j = m
      · subst heq
        rw [hmw0, hmw1, hin (127 + j) hjk]; exact ⟨rfl, rfl⟩
      · have hne_lo0 : word (riscvDimensionOutputBase p k + 2032 + 16 * j) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        have hne_lo1 : word (riscvDimensionOutputBase p k + 2032 + 16 * j) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m + 8) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        have hne_hi0 : word (riscvDimensionOutputBase p k + 2032 + 16 * j + 8) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        have hne_hi1 : word (riscvDimensionOutputBase p k + 2032 + 16 * j + 8) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m + 8) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        rw [hmo _ hne_lo0 hne_lo1, hmo _ hne_hi0 hne_hi1]
        exact hcopyB j (by omega) hjk
    · intro i hiA
      have hne_lo0 : word (riscvDimensionOutputBase p k + 16 * i) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m) :=
        word_ne_of_lt (by omega) (by omega) (by omega)
      have hne_lo1 : word (riscvDimensionOutputBase p k + 16 * i) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m + 8) :=
        word_ne_of_lt (by omega) (by omega) (by omega)
      have hne_hi0 : word (riscvDimensionOutputBase p k + 16 * i + 8) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m) :=
        word_ne_of_lt (by omega) (by omega) (by omega)
      have hne_hi1 : word (riscvDimensionOutputBase p k + 16 * i + 8) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m + 8) :=
        word_ne_of_lt (by omega) (by omega) (by omega)
      rw [hmo _ hne_lo0 hne_lo1, hmo _ hne_hi0 hne_hi1]
      exact hpresA i hiA
    · intro i hik
      have hik8 : i * (8 * k) = 8 * (i * k) := by ring
      have hik2 : i * k + 1 ≤ k * k := by
        have : i + 1 ≤ k := hik
        calc i * k + 1 ≤ i * k + k := by omega
          _ = (i + 1) * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k this
      have hne0 : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m) :=
        word_ne_of_lt (by omega) (by omega) (by omega)
      have hne1 : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word (riscvDimensionOutputBase p k + 2032 + 16 * m + 8) :=
        word_ne_of_lt (by omega) (by omega) (by omega)
      rw [hmo _ hne0 hne1, hin i hik]

private theorem run_tail2 {regs : MemoryRegions} {s : State} {src dst : Nat}
    (hpc    : s.pc = word (4096 + 4 * 748))
    (hx5    : s.getReg .x5 = 1#64)
    (hsrc   : s.getReg .x10 = word src)
    (hdst   : s.getReg .x11 = word dst)
    (hsrc8  : word src + signExtend12 8 = word (src + 8))
    (hdst0  : word dst + signExtend12 (BitVec.ofNat 12 352) = word (dst + 352))
    (hdst1  : word dst + signExtend12 (BitVec.ofNat 12 360) = word (dst + 360))
    (hne01  : word (dst + 352) ≠ word (dst + 360))
    (hvalS  : accessValid (word (src + 8)) 8 = true)
    (hval0  : accessValid (word (dst + 352)) 8 = true)
    (hval1  : accessValid (word (dst + 360)) 8 = true)
    (hprmS  : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprm0  : regs.permits image (word (dst + 352)).toNat 8 true = true)
    (hprm1  : regs.permits image (word (dst + 360)).toNat 8 true = true) :
    let r := execute image 6 s (some regs)
    r.exit = .success ∧ r.cycles = 6 ∧
      r.state.getMem (word (dst + 352)) = s.getMem (word (src + 8)) ∧
      r.state.getMem (word (dst + 360)) = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 ∧
      (∀ a : Word, a ≠ word (dst + 352) → a ≠ word (dst + 360) → r.state.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x6 63)
  let s3 := execInstrBr s2 (.SD .x11 .x6 (BitVec.ofNat 12 352))
  let s4 := execInstrBr s3 (.SD .x11 .x8 (BitVec.ofNat 12 360))
  let s5 := execInstrBr s4 (.ADDI .x10 .x0 0)
  have hf0 : (image.code[748]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) := by
    rw [show (748 : Nat) = 748 + 0 by rfl, get_tail2 0 (by omega)]; rfl
  have hf1 : (image.code[749]?).bind decodeInstruction = some (.base (.SRAI .x8 .x6 63)) := by
    rw [show (749 : Nat) = 748 + 1 by rfl, get_tail2 1 (by omega)]; rfl
  have hf2 : (image.code[750]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 352))) := by
    rw [show (750 : Nat) = 748 + 2 by rfl, get_tail2 2 (by omega)]; rfl
  have hf3 : (image.code[751]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 360))) := by
    rw [show (751 : Nat) = 748 + 3 by rfl, get_tail2 3 (by omega)]; rfl
  have hf4 : (image.code[752]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) := by
    rw [show (752 : Nat) = 748 + 4 by rfl, get_tail2 4 (by omega)]; rfl
  have hf5 : (image.code[753]?).bind decodeInstruction = some (.base .ECALL) := by
    rw [show (753 : Nat) = 748 + 5 by rfl, get_tail2 5 (by omega)]; rfl
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 748 (.base (.LD .x6 .x10 8)) (by decide) hpc hf0)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 749) := by change s.pc + 4 = _; rw [hpc]; decide
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 749 (.base (.SRAI .x8 .x6 63)) (by decide) pc1 hf1) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * 750) := by change s1.pc + 4 = _; rw [pc1]; decide
  have hdst2 : s2.getReg .x11 = word dst := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hdst]
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 750 (.base (.SD .x11 .x6 (BitVec.ofNat 12 352))) (by decide) pc2 hf2)
      (by simp only [instructionMemoryAllowed, memAccess, hdst2, hdst0]; exact hprm0)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst2, hdst0, hval0, ite_true, s3])
  have pc3 : s3.pc = word (4096 + 4 * 751) := by change s2.pc + 4 = _; rw [pc2]; decide
  have hdst3 : s3.getReg .x11 = word dst := by rw [getReg_exec_SD, hdst2]
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 751 (.base (.SD .x11 .x8 (BitVec.ofNat 12 360))) (by decide) pc3 hf3)
      (by simp only [instructionMemoryAllowed, memAccess, hdst3, hdst1]; exact hprm1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst3, hdst1, hval1, ite_true, s4])
  have pc4 : s4.pc = word (4096 + 4 * 752) := by change s3.pc + 4 = _; rw [pc3]; decide
  have g4 : GuardedRuns regs image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 752 _ (by decide) pc4 hf4) rfl rfl
  have pc5 : s5.pc = word (4096 + 4 * 753) := by change s4.pc + 4 = _; rw [pc4]; decide
  have hx5_5 : s5.getReg .x5 = 1#64 := by
    rw [getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SD, getReg_exec_SD,
      getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hx5]
  have hx10_5 : s5.getReg .x10 = 0#64 := by
    dsimp only [s5, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]
    rfl
  have hhalt := ((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).halt_success
    (fetch_of_code image s5 753 _ (by decide) pc5 hf5) hx5_5 hx10_5 0
  have hx6_1 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
    dsimp only [s1, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
  have hx6_2 : s2.getReg .x6 = s.getMem (word (src + 8)) := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), hx6_1]
  have hx8_2 : s2.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
    dsimp only [s2, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx6_1]
    rfl
  have hx8_3 : s3.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
    rw [getReg_exec_SD, hx8_2]
  have hm_s3 (a : Word) : s3.getMem a = if a = word (dst + 352) then s.getMem (word (src + 8)) else s.getMem a := by
    rw [getMem_exec_SD, hdst2, hdst0, hx6_2, getMem_exec_SRAI, getMem_exec_LD]
  have hm_s4 (a : Word) : s4.getMem a = if a = word (dst + 360) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s3.getMem a := by
    rw [getMem_exec_SD, hdst3, hdst1, hx8_3]
  have hm_s5 (a : Word) : s5.getMem a = s4.getMem a := getMem_exec_ADDI _ _ _ _ _
  dsimp only
  rw [show (6 : Nat) = ((((1 + 1) + 1) + 1) + 1) + (0 + 1) by omega, hhalt]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [hm_s5, hm_s4, if_neg hne01, hm_s3, if_pos rfl]
  · rw [hm_s5, hm_s4, if_pos rfl]
  · intro a hne0 hne1
    rw [hm_s5, hm_s4, if_neg hne1, hm_s3, if_neg hne0]

private theorem run_preamble {regs : MemoryRegions} {s0 : State} {dst k : Nat}
    (hk_le : k ≤ 150)
    (hpc0 : s0.pc = word 4096)
    (ha0  : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1  : s0.getReg .x11 = word dst)
    (ha2  : s0.getReg .x12 = word k) :
    ∃ s2 : State,
      GuardedRuns regs image s0 s2 2 2 ∧
      s2.pc = word (4096 + 4 * 2) ∧
      s2.getReg .x5  = 1#64 ∧
      s2.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      s2.getReg .x11 = word dst ∧
      s2.getReg .x7  = word (8 * k) ∧
      (∀ a : Word, s2.getMem a = s0.getMem a) := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = execInstrBr s0 (.SLLI .x7 .x12 3) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = execInstrBr s1 (.ADDI .x5 .x0 1) := ⟨_, rfl⟩
  have hp0 : (image.code[0]?).bind decodeInstruction = some (.base (.SLLI .x7 .x12 3)) := by
    rw [get_pre 0 (by omega)]; rfl
  have hp1_i : (image.code[1]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)) := by
    rw [get_pre 1 (by omega)]; rfl
  have g0 : GuardedRuns regs image s0 s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s0 0 _ (by decide) hpc0 hp0) rfl (by rw [hs1]; rfl)
  have pc1 : s1.pc = word (4096 + 4 * 1) := by rw [hs1]; change s0.pc + 4 = _; rw [hpc0]; decide
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.ADDI .x5 .x0 1)) (by decide) pc1 hp1_i) rfl (by rw [hs2]; rfl)
  have pc2 : s2.pc = word (4096 + 4 * 2) := by rw [hs2]; change s1.pc + 4 = _; rw [pc1]; decide
  have hx5 : s2.getReg .x5 = 1#64 := by
    rw [hs2]; dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
  have hx10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [hs2, getReg_exec_ADDI _ _ _ _ _ (by decide), hs1, getReg_exec_SLLI _ _ _ _ _ (by decide), ha0]
  have hx11 : s2.getReg .x11 = word dst := by
    rw [hs2, getReg_exec_ADDI _ _ _ _ _ (by decide), hs1, getReg_exec_SLLI _ _ _ _ _ (by decide), ha1]
  have hx7 : s2.getReg .x7 = word (8 * k) := by
    rw [hs2, getReg_exec_ADDI _ _ _ _ _ (by decide), hs1]
    have h : (execInstrBr s0 (.SLLI .x7 .x12 3)).getReg .x7 = (s0.getReg .x12) <<< (3 : Nat) := by
      dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
    rw [h, ha2]; exact word_shl3 k (by omega)
  have hmem (a : Word) : s2.getMem a = s0.getMem a := by
    rw [hs2, getMem_exec_ADDI, hs1, getMem_exec_SLLI]
  exact ⟨s2, g0.thenDo g1, pc2, hx5, hx10, hx11, hx7, hmem⟩

theorem run {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 150) (basis : Basis k)
    (input : RiscvDimensionInput p basis) :
    let r := execute image 754 (riscvDimensionInitial p image basis 1485504 220630421856923447285713 1000000)
      (some (dimensionRegions p k image 1485504 220630421856923447285713 1000000))
    r.exit = .success ∧
      HermiteShortVector 220630421856923447285713 1000000 basis (riscvDimensionOutput p k 220630421856923447285713 1000000 r.state) ∧
      r.cycles ≤ 754 := by
  have hp_pos : 0 < p := by omega
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp_pos hp
  have ow : outputLimbs p 220630421856923447285713 1000000 = 2 := outputLimbs_eq_two hp_pos hp
  have eb : riscvDimensionEntryBits p ≤ 54 := entryBits_le hp_pos hp
  let s0 := riscvDimensionInitial p image basis 1485504 220630421856923447285713 1000000
  let regs := dimensionRegions p k image 1485504 220630421856923447285713 1000000
  let dst := riscvDimensionOutputBase p k
  have hdst_eq : dst = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    dsimp only [dst]; unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hkn : k ≤ 150 := by omega
  have hkk : k * k ≤ 22500 := Nat.mul_le_mul hkn hkn
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 22500 + 300) < 2 ^ 64 := by decide
  have hlimb (i : Fin k) :
      s0.getMem (word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
    have h := dimensionInitial_limb (p := p) (k := k) (by omega) hkp image basis 1485504 220630421856923447285713 1000000 i ⟨0, hk⟩ 0 (by omega)
    simp only [iw, Nat.mul_one, Nat.add_zero] at h
    have haddr : word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + 1)) := by congr 1; ring
    rw [haddr]; exact h
  obtain ⟨s2, g_pre2, pc2, hx5_2, hs2_10, hs2_11, hs2_7, hs2_mem⟩ :=
    run_preamble (regs := regs) (s0 := s0) (dst := dst) (k := k) hkn rfl rfl rfl rfl
  obtain ⟨sa, ga, pca, h5a, h10a, h11a, h7a, hcopyA, hinA⟩ :=
    run_copy2_stepsA hk hkp hp pc2 hx5_2 hs2_10 hs2_11 hs2_7 127 (le_refl _)
  obtain ⟨sb, gb, pcb, h5b, h10b, h11b, h7b, hmemB⟩ :=
    run_bump (regs := regs) pca h5a h10a h11a h7a
  obtain ⟨sp, gp, pcp, h5p, h10p, h11p, _, hcopyB, hpresA, hinB⟩ :=
    run_copy2_stepsB hk hkp hp pcb h5b h10b h11b h7b 22 (le_refl _)
  obtain ⟨hla, hlb0, hlb1, hlc, hld0, hld1, hle, hlf0, hlf1⟩ := h_step2_perm_B p k 22 hk hkp hp (le_refl _)
  have hne01 : word (dst + 2032 + 352) ≠ word (dst + 2032 + 352 + 8) :=
    word_ne_of_lt (by omega) (by omega) (by omega)
  have htail := run_tail2 (src := DIMENSION_INPUT_BASE + 149 * (8 * k)) (dst := dst + 2032)
    pcp h5p h10p h11p hla hlb0 hlb1 hne01 hlc hld0 hld1 hle hlf0 hlf1
  have g_pre : GuardedRuns regs image s0 sp 748 748 := ((g_pre2.thenDo ga).thenDo gb).thenDo gp
  dsimp only at htail ⊢
  rw [show (754 : Nat) = 748 + 6 by omega, g_pre]
  obtain ⟨hexit, hcyc, hm_last0, hm_last1, hmo_last⟩ := htail
  simp only [Riscv.Execution.charge]
  refine ⟨hexit, ?_, by rw [hcyc]⟩
  have hout : riscvDimensionOutput p k 220630421856923447285713 1000000 (execute image 6 sp (some regs)).state = fun i => basis i ⟨0, hk⟩ := by
    funext i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.add_zero]
    have hmem0 : (execute image 6 sp (some regs)).state.getMem (word (dst + 16 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
      by_cases hi_last : i.val = 149
      · have haddr_eq : word (dst + 16 * i.val) = word (dst + 2032 + 352) := congrArg word (by omega)
        rw [haddr_eq, hm_last0, hinB 149 (by omega), hmemB, hinA 149 (by omega), hs2_mem]
        simpa [hi_last] using hlimb i
      · have hne0 : word (dst + 16 * i.val) ≠ word (dst + 2032 + 352) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        have hne1 : word (dst + 16 * i.val) ≠ word (dst + 2032 + 352 + 8) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        rw [hmo_last _ hne0 hne1]
        by_cases hiA : i.val < 127
        · rw [(hpresA i.val hiA).1, hmemB, (hcopyA i.val hiA i.isLt).1, hs2_mem]
          exact hlimb i
        · have hj_lt : i.val - 127 < 22 := by omega
          have haddr_eq : word (dst + 16 * i.val) = word (dst + 2032 + 16 * (i.val - 127)) := congrArg word (by omega)
          have h127 : 127 + (i.val - 127) = i.val := by omega
          rw [haddr_eq, (hcopyB (i.val - 127) hj_lt (by omega)).1, h127, hmemB, hinA i.val i.isLt, hs2_mem]
          exact hlimb i
    have hmem1 : (execute image 6 sp (some regs)).state.getMem (word (dst + 16 * i.val + 8)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 0) 63 := by
      by_cases hi_last : i.val = 149
      · have haddr_eq : word (dst + 16 * i.val + 8) = word (dst + 2032 + 352 + 8) := congrArg word (by omega)
        rw [haddr_eq, hm_last1, hinB 149 (by omega), hmemB, hinA 149 (by omega), hs2_mem]
        simpa [hi_last] using congrArg (fun v => BitVec.sshiftRight v 63) (hlimb i)
      · have hne0 : word (dst + 16 * i.val + 8) ≠ word (dst + 2032 + 352) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        have hne1 : word (dst + 16 * i.val + 8) ≠ word (dst + 2032 + 352 + 8) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        rw [hmo_last _ hne0 hne1]
        by_cases hiA : i.val < 127
        · rw [(hpresA i.val hiA).2, hmemB, (hcopyA i.val hiA i.isLt).2, hs2_mem]
          exact congrArg (fun v => BitVec.sshiftRight v 63) (hlimb i)
        · have hj_lt : i.val - 127 < 22 := by omega
          have haddr_eq : word (dst + 16 * i.val + 8) = word (dst + 2032 + 16 * (i.val - 127) + 8) := congrArg word (by omega)
          have h127 : 127 + (i.val - 127) = i.val := by omega
          rw [haddr_eq, (hcopyB (i.val - 127) hj_lt (by omega)).2, h127, hmemB, hinA i.val i.isLt, hs2_mem]
          exact congrArg (fun v => BitVec.sshiftRight v 63) (hlimb i)
    have ha0_eq : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 2)) = word (dst + 16 * i.val) :=
      congrArg (BitVec.ofNat 64) (by change riscvDimensionOutputBase p k + 8 * (i.val * 2) = riscvDimensionOutputBase p k + 16 * i.val; ring)
    have ha1_eq : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 2 + 1)) = word (dst + 16 * i.val + 8) :=
      congrArg (BitVec.ofNat 64) (by change riscvDimensionOutputBase p k + 8 * (i.val * 2 + 1) = riscvDimensionOutputBase p k + 16 * i.val + 8; ring)
    rw [ha0_eq, ha1_eq, hmem0, hmem1, decodeSigned_two_sext]
    have hfit := Nat.lt_of_lt_of_le (input.2 i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb)
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hout]
  exact short_col0_tight hk hkp hp basis input

end HermiteSVP.Unrolled150
