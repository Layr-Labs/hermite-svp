import Submission.Input

namespace HermiteSVP.Unrolled57

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private def encSd (rs2 : Nat) (off : Nat) : BitVec 32 :=
  let imm := off &&& 0xFFF
  let hi := (imm >>> 5) &&& 0x7F
  let lo := imm &&& 0x1F
  BitVec.ofNat 32 ((hi <<< 25) ||| (rs2 <<< 20) ||| (11 <<< 15) ||| (3 <<< 12) ||| (lo <<< 7) ||| 0x23)

private def preCode : List (BitVec 32) := [0x00361393, 0xfff70293, 0x46028e63]

private def step2Code (i : Nat) : List (BitVec 32) :=
  [0x00853303, 0x43f35413, encSd 6 (16 * i), encSd 8 (16 * i + 8), 0x00750533]

private def tail2Code : List (BitVec 32) :=
  [0x00853303, 0x43f35413, 0x3865b023, 0x3885b423, 0x00000513, 0x00000073]

private def step1Code (i : Nat) : List (BitVec 32) :=
  [0x00853303, encSd 6 (8 * i), 0x00750533]

private def tail1Code : List (BitVec 32) :=
  [0x00853303, 0x0465bc23, 0x00100293, 0x00000513, 0x00000073]

private def body2Code : List (BitVec 32) := (List.range 56).flatMap step2Code
private def body1Code : List (BitVec 32) := (List.range 11).flatMap step1Code

def image : Image := ⟨preCode ++ body2Code ++ tail2Code ++ body1Code ++ tail1Code, []⟩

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

private theorem body2_len : body2Code.length = 280 := by
  unfold body2Code; rw [length_flatMap_const 5 step2Code (fun _ => rfl)]

private theorem body1_len : body1Code.length = 33 := by
  unfold body1Code; rw [length_flatMap_const 3 step1Code (fun _ => rfl)]

private theorem pre_len : preCode.length = 3 := rfl
private theorem tail2_len : tail2Code.length = 6 := rfl
private theorem tail1_len : tail1Code.length = 5 := rfl

private theorem image_code_len : image.code.length = 327 := by
  change (preCode ++ body2Code ++ tail2Code ++ body1Code ++ tail1Code).length = 327
  simp only [List.length_append, pre_len, body2_len, tail2_len, body1_len, tail1_len]

theorem code_nonempty : 0 < image.code.length := by
  rw [image_code_len]; omega

private theorem image_byteSize : image.byteSize = 1308 := by
  unfold Image.byteSize
  rw [image_code_len]
  rfl

private theorem get_pre (r : Nat) (hr : r < 3) : image.code[r]? = preCode[r]? := by
  change (preCode ++ body2Code ++ tail2Code ++ body1Code ++ tail1Code)[r]? = preCode[r]?
  have h1 : (preCode ++ body2Code ++ tail2Code ++ body1Code).length = 322 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len, body1_len]
  have h2 : (preCode ++ body2Code ++ tail2Code).length = 289 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len]
  have h3 : (preCode ++ body2Code).length = 283 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len]
  have h4 : preCode.length = 3 := rfl
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

private theorem get_body2 (i r : Nat) (hi : i < 56) (hr : r < 5) :
    image.code[3 + 5 * i + r]? = (step2Code i)[r]? := by
  change (preCode ++ body2Code ++ tail2Code ++ body1Code ++ tail1Code)[3 + 5 * i + r]? = (step2Code i)[r]?
  have h1 : (preCode ++ body2Code ++ tail2Code ++ body1Code).length = 322 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len, body1_len]
  have h2 : (preCode ++ body2Code ++ tail2Code).length = 289 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len]
  have h3 : (preCode ++ body2Code).length = 283 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len]
  have h4 : preCode.length = 3 := rfl
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
      show 3 + 5 * i + r - preCode.length = 5 * i + r by omega]
  exact getElem?_flatMap_const 5 step2Code (fun _ => rfl) 56 i r hi hr

private theorem get_tail2 (r : Nat) (hr : r < 6) :
    image.code[283 + r]? = tail2Code[r]? := by
  change (preCode ++ body2Code ++ tail2Code ++ body1Code ++ tail1Code)[283 + r]? = tail2Code[r]?
  have h1 : (preCode ++ body2Code ++ tail2Code ++ body1Code).length = 322 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len, body1_len]
  have h2 : (preCode ++ body2Code ++ tail2Code).length = 289 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len]
  have h3 : (preCode ++ body2Code).length = 283 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega), show 283 + r - (preCode ++ body2Code).length = r by omega]

private theorem get_body1 (i r : Nat) (hi : i < 11) (hr : r < 3) :
    image.code[289 + 3 * i + r]? = (step1Code i)[r]? := by
  change (preCode ++ body2Code ++ tail2Code ++ body1Code ++ tail1Code)[289 + 3 * i + r]? = (step1Code i)[r]?
  have h1 : (preCode ++ body2Code ++ tail2Code ++ body1Code).length = 322 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len, body1_len]
  have h2 : (preCode ++ body2Code ++ tail2Code).length = 289 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
      show 289 + 3 * i + r - (preCode ++ body2Code ++ tail2Code).length = 3 * i + r by omega]
  exact getElem?_flatMap_const 3 step1Code (fun _ => rfl) 11 i r hi hr

private theorem get_tail1 (r : Nat) (hr : r < 5) :
    image.code[322 + r]? = tail1Code[r]? := by
  change (preCode ++ body2Code ++ tail2Code ++ body1Code ++ tail1Code)[322 + r]? = tail1Code[r]?
  have h1 : (preCode ++ body2Code ++ tail2Code ++ body1Code).length = 322 := by
    simp only [List.length_append, pre_len, body2_len, tail2_len, body1_len]
  rw [List.getElem?_append_right (by omega),
      show 322 + r - (preCode ++ body2Code ++ tail2Code ++ body1Code).length = r by omega]

private theorem decode_sdX6_16 (i : Nat) (hi : i < 56) :
    decodeInstruction (encSd 6 (16 * i)) = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (16 * i)))) := by
  interval_cases i <;> rfl

private theorem decode_sdX8_16 (i : Nat) (hi : i < 56) :
    decodeInstruction (encSd 8 (16 * i + 8)) = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (16 * i + 8)))) := by
  interval_cases i <;> rfl

private theorem decode_sdX6_8 (i : Nat) (hi : i < 11) :
    decodeInstruction (encSd 6 (8 * i)) = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (8 * i)))) := by
  interval_cases i <;> rfl

private theorem decode_copy2_step (i : Nat) (hi : i < 56) :
    (image.code[3 + 5 * i]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) ∧
    (image.code[3 + 5 * i + 1]?).bind decodeInstruction = some (.base (.SRAI .x8 .x6 63)) ∧
    (image.code[3 + 5 * i + 2]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (16 * i)))) ∧
    (image.code[3 + 5 * i + 3]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 (16 * i + 8)))) ∧
    (image.code[3 + 5 * i + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show 3 + 5 * i = 3 + 5 * i + 0 by omega, get_body2 i 0 hi (by omega)]; rfl
  · rw [get_body2 i 1 hi (by omega)]; rfl
  · rw [get_body2 i 2 hi (by omega)]; exact decode_sdX6_16 i hi
  · rw [get_body2 i 3 hi (by omega)]; exact decode_sdX8_16 i hi
  · rw [get_body2 i 4 hi (by omega)]; rfl

private theorem decode_copy1_step (i : Nat) (hi : i < 11) :
    (image.code[289 + 3 * i]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) ∧
    (image.code[289 + 3 * i + 1]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (8 * i)))) ∧
    (image.code[289 + 3 * i + 2]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 289 + 3 * i = 289 + 3 * i + 0 by omega, get_body1 i 0 hi (by omega)]; rfl
  · rw [get_body1 i 1 hi (by omega)]; exact decode_sdX6_8 i hi
  · rw [get_body1 i 2 hi (by omega)]; rfl

private theorem setReg_getReg_ne (s : State) (rd r : Reg) (v : Word) (hne : r ≠ rd) :
    (s.setReg rd v).getReg r = s.getReg r := by
  dsimp [MachineState.getReg, MachineState.setReg]; cases rd <;> simp_all

private theorem setReg_getReg_eq (s : State) (rd : Reg) (v : Word) (hne : rd ≠ .x0) :
    (s.setReg rd v).getReg rd = v := by
  dsimp [MachineState.getReg, MachineState.setReg]; cases rd <;> simp_all

private theorem setPC_getReg (s : State) (p : Word) (r : Reg) : (s.setPC p).getReg r = s.getReg r := rfl
private theorem setMem_getReg (s : State) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := rfl

private theorem pc_step (idx : Nat) :
    word (4096 + 4 * idx) + 4#64 = word (4096 + 4 * (idx + 1)) := by
  change BitVec.ofNat 64 (4096 + 4 * idx) + BitVec.ofNat 64 4 = BitVec.ofNat 64 (4096 + 4 * (idx + 1))
  rw [← BitVec.ofNat_add, show 4096 + 4 * idx + 4 = 4096 + 4 * (idx + 1) by omega]

private theorem inputLimbs_eq_one {p : Nat} (hp1 : 0 < p) (hp : p ≤ 57) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_le_p1 {p : Nat} (hp1 : 0 < p) (hp : p ≤ 12) :
    outputLimbs p 16213145987168962 1000000 = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_gt_p1 {p : Nat} (hp1 : 12 < p) (hp : p ≤ 57) :
    outputLimbs p 16213145987168962 1000000 = 2 := by
  interval_cases p <;> decide

private theorem entryBits_le {p : Nat} (hp1 : 0 < p) (hp : p ≤ 57) :
    riscvDimensionEntryBits p ≤ 31 := by
  interval_cases p <;> decide

theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 57) :
    DimensionLayoutValid p k image 227872 16213145987168962 1000000 := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 57 := by omega
  have hkk : k * k ≤ 3249 := Nat.mul_le_mul hkn hkn
  have hdb : DIMENSION_INPUT_BASE + 8 * (1 + 3249 + 114) ≤ Riscv.dataBase image := by
    unfold Riscv.dataBase; change _ ≤ Riscv.MEMORY_BYTES - 8 * 0; decide
  have hwb : WORD_BITS = 64 := rfl
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [iw, image_byteSize, hwb]
  by_cases h : p ≤ 12
  · rw [outputLimbs_le_p1 hp1 h]; dsimp only; refine ⟨by decide, by omega, by omega⟩
  · rw [outputLimbs_gt_p1 (by omega) hp]; dsimp only; refine ⟨by decide, by omega, by omega⟩

private theorem dvd_det_of_col0_dvd {k : Nat} (hk : 0 < k) (basis : Basis k) (M : Int)
    (hdvd : ∀ i : Fin k, M ∣ basis i ⟨0, hk⟩) : M ∣ basis.det := by
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hmem : (⟨0, hk⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
  exact dvd_trans (hdvd (σ ⟨0, hk⟩)) (Finset.dvd_prod_of_mem (fun j => basis (σ j) j) hmem)

theorem short_col0_tight {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 57)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 16213145987168962 1000000 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨hdet, hentries⟩ := input
  have hp_pos : 0 < p := by omega
  have eb : riscvDimensionEntryBits p ≤ 31 := entryBits_le hp_pos hp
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
    have hrhs_nn : (0 : ℝ) ≤ ((16213145987168962 : Nat) : ℝ) / ((1000000 : Nat) : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_pos.le]
    have hM (i : Fin k) : (basis i ⟨0, hk⟩).natAbs ≤ 2147483647 :=
      Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (hentries i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb))
    by_cases hall : ∀ i : Fin k, (basis i ⟨0, hk⟩).natAbs = 2147483647
    · have hdvd : (2147483647 : Int) ∣ basis.det := by
        apply dvd_det_of_col0_dvd hk basis 2147483647
        intro i
        have hi := hall i
        rcases Int.natAbs_eq (basis i ⟨0, hk⟩) with h | h
        · rw [h, hi]; exact dvd_refl _
        · rw [h, hi]; exact dvd_neg.mpr (dvd_refl _)
      have hdet_geM : (2147483647 : Int) ≤ |basis.det| := by
        have h1 : (2147483647 : Int) ∣ |basis.det| := by
          rcases abs_choice basis.det with h | h <;> rw [h]
          · exact hdvd
          · exact dvd_neg.mpr hdvd
        exact Int.le_of_dvd (abs_pos.mpr hdet) h1
      have hdet_geM_r : (2147483647 : ℝ) ≤ (|basis.det| : ℝ) := by exact_mod_cast hdet_geM
      have hpow_ge2 : (2 : ℝ) ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) := by
        have hk_len : (k : ℝ) ≤ 57 := by exact_mod_cast (show k ≤ 57 by omega)
        have hinv_ge : (2 : ℝ) / 57 ≤ (k : ℝ)⁻¹ * (2 : Nat) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          rw [Nat.cast_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 57), mul_assoc, le_inv_mul_iff₀ hk_pos]
          linarith
        have h2_le : (2 : ℝ) ≤ (2147483647 : ℝ) ^ ((2 : ℝ) / 57) := by
          have hpow : (2 : ℝ) ^ (57 : Nat) ≤ ((2147483647 : ℝ) ^ ((2 : ℝ) / 57)) ^ (57 : Nat) := by
            rw [← Real.rpow_natCast ((2147483647 : ℝ) ^ ((2 : ℝ) / 57)) 57, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2147483647)]
            have hexp : (2 : ℝ) / 57 * (57 : Nat) = (2 : Nat) := by norm_num
            rw [hexp, Real.rpow_natCast]
            norm_num
          exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
        calc (2 : ℝ) ≤ (2147483647 : ℝ) ^ ((2 : ℝ) / 57) := h2_le
          _ ≤ (|basis.det| : ℝ) ^ ((2 : ℝ) / 57) := Real.rpow_le_rpow (by norm_num) hdet_geM_r (by norm_num)
          _ ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) := Real.rpow_le_rpow_of_exponent_le hdet_ge1 hinv_ge
      have hsum : ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ) ≤ 57 * (2147483647 : ℝ) ^ 2 := by
        have hle_k : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ ∑ _i : Fin k, (2147483647 : Int) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_k
        have hle_n : (k : Int) * 2147483647 ^ 2 ≤ 57 * 2147483647 ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 57 by omega)) (by positivity)
        have hboth : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ 57 * 2147483647 ^ 2 := le_trans hle_k hle_n
        exact_mod_cast hboth
      norm_num only [Nat.cast_ofNat]
      nlinarith
    · push Not at hall
      obtain ⟨i0, hi0_ne⟩ := hall
      have hi0_le : (basis i0 ⟨0, hk⟩).natAbs ≤ 2147483646 := by have := hM i0; omega
      have hsum_int : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ 56 * (2147483647 : Int) ^ 2 + 2147483646 ^ 2 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin k => basis i ⟨0, hk⟩ ^ 2) (Finset.mem_univ i0)
        rw [← hsplit]
        have h0 : basis i0 ⟨0, hk⟩ ^ 2 ≤ 2147483646 ^ 2 := by
          rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi0_le) 2
        have hrest : ∑ i ∈ Finset.univ.erase i0, basis i ⟨0, hk⟩ ^ 2 ≤ ∑ _i ∈ Finset.univ.erase i0, (2147483647 : Int) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrest
        have hcard : ((k - 1 : Nat) : Int) ≤ 56 := by exact_mod_cast (show k - 1 ≤ 56 by omega)
        have hrest_n : ((k - 1 : Nat) : Int) * 2147483647 ^ 2 ≤ 56 * 2147483647 ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        linarith
      have hsum_r : ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ) ≤ 56 * (2147483647 : ℝ) ^ 2 + 2147483646 ^ 2 := by
        exact_mod_cast hsum_int
      have hpow_ge1 : (1 : ℝ) ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) :=
        Real.one_le_rpow hdet_ge1 (by positivity)
      norm_num only [Nat.cast_ofNat]
      nlinarith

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

private theorem word_shl3 (k : Nat) (_hkle : k ≤ 57) :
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

private theorem permits_aligned_in_total {p k addr : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 57)
    (halign : addr % 8 = 0)
    (hlo : DIMENSION_INPUT_BASE ≤ addr)
    (hhi : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 3249 + 114)) :
    (dimensionRegions p k image 227872 16213145987168962 1000000).permits image addr 8 false = true ∧
    (dimensionRegions p k image 227872 16213145987168962 1000000).permits image addr 8 true = true := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 57 := by omega
  have hkk : k * k ≤ 3249 := Nat.mul_le_mul hkn hkn
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hwb : WORD_BITS = 64 := rfl
  unfold MemoryRegions.permits regionContains dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [iw, image_byteSize, hwb]
  by_cases hp_low : p ≤ 12
  · rw [outputLimbs_le_p1 hp1 hp_low]; dsimp only
    by_cases h1 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1)
    · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; left; exact ⟨hlo, h1⟩)
    · by_cases h2 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * k * 1
      · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; right; exact ⟨by omega, h2⟩)
      · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; right; exact ⟨by omega, by omega⟩)
  · rw [outputLimbs_gt_p1 (by omega) hp]; dsimp only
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

private theorem h_step2_perm (p k step : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 57) (hstep : step < 57) :
    word (DIMENSION_INPUT_BASE + step * (8 * k)) + signExtend12 8 = word (DIMENSION_INPUT_BASE + step * (8 * k) + 8) ∧
    word (riscvDimensionOutputBase p k) + signExtend12 (BitVec.ofNat 12 (16 * step)) = word (riscvDimensionOutputBase p k + 16 * step) ∧
    word (riscvDimensionOutputBase p k) + signExtend12 (BitVec.ofNat 12 (16 * step + 8)) = word (riscvDimensionOutputBase p k + 16 * step + 8) ∧
    accessValid (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 16 * step)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 16 * step + 8)) 8 = true ∧
    (dimensionRegions p k image 227872 16213145987168962 1000000).permits image (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)).toNat 8 false = true ∧
    (dimensionRegions p k image 227872 16213145987168962 1000000).permits image (word (riscvDimensionOutputBase p k + 16 * step)).toNat 8 true = true ∧
    (dimensionRegions p k image 227872 16213145987168962 1000000).permits image (word (riscvDimensionOutputBase p k + 16 * step + 8)).toNat 8 true = true := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 57 := by omega
  have hkk : k * k ≤ 3249 := Nat.mul_le_mul hkn hkn
  have hsk : step * k ≤ (56) * 57 := Nat.mul_le_mul (by omega) hkn
  have hsk8 : step * (8 * k) = 8 * (step * k) := by ring
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hperm_in := (permits_aligned_in_total (addr := DIMENSION_INPUT_BASE + step * (8 * k) + 8) hk hkp hp (by rw [hsk8]; omega) (by omega) (by rw [hsk8]; omega)).1
  have hperm_lo := (permits_aligned_in_total (addr := riscvDimensionOutputBase p k + 16 * step) hk hkp hp (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)).2
  have hperm_hi := (permits_aligned_in_total (addr := riscvDimensionOutputBase p k + 16 * step + 8) hk hkp hp (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)).2
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 3249 + 114) ≤ MEMORY_BYTES := by decide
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

private theorem h_step1_perm (p k step : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 12) (hstep : step < 12) :
    word (DIMENSION_INPUT_BASE + step * (8 * k)) + signExtend12 8 = word (DIMENSION_INPUT_BASE + step * (8 * k) + 8) ∧
    word (riscvDimensionOutputBase p k) + signExtend12 (BitVec.ofNat 12 (8 * step)) = word (riscvDimensionOutputBase p k + 8 * step) ∧
    accessValid (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 8 * step)) 8 = true ∧
    (dimensionRegions p k image 227872 16213145987168962 1000000).permits image (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)).toNat 8 false = true ∧
    (dimensionRegions p k image 227872 16213145987168962 1000000).permits image (word (riscvDimensionOutputBase p k + 8 * step)).toNat 8 true = true := by
  have hp1 : 0 < p := by omega
  have hpn : p ≤ 57 := by omega
  have iw := inputLimbs_eq_one hp1 hpn
  have hkn : k ≤ 57 := by omega
  have hkk : k * k ≤ 3249 := Nat.mul_le_mul hkn hkn
  have hsk : step * k ≤ (56) * 57 := Nat.mul_le_mul (by omega) hkn
  have hsk8 : step * (8 * k) = 8 * (step * k) := by ring
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hperm_in := (permits_aligned_in_total (addr := DIMENSION_INPUT_BASE + step * (8 * k) + 8) hk hkp hpn (by rw [hsk8]; omega) (by omega) (by rw [hsk8]; omega)).1
  have hperm_lo := (permits_aligned_in_total (addr := riscvDimensionOutputBase p k + 8 * step) hk hkp hpn (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)).2
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 3249 + 114) ≤ MEMORY_BYTES := by decide
  have hmem64 : MEMORY_BYTES ≤ 2 ^ 64 := by decide
  have hlt_in : DIMENSION_INPUT_BASE + step * (8 * k) + 8 < 2 ^ 64 := by rw [hsk8]; omega
  have hlt_lo : riscvDimensionOutputBase p k + 8 * step < 2 ^ 64 := by rw [hdst_eq]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h8 : signExtend12 8 = word 8 := by decide
    rw [h8]; exact (BitVec.ofNat_add _ _).symm
  · rw [signExtend12_ofNat_small (8 * step) (by omega)]; exact (BitVec.ofNat_add _ _).symm
  · exact accessValid_of_bounds _ (by rw [hsk8]; omega) (by rw [hsk8]; omega)
  · exact accessValid_of_bounds _ (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)
  · rw [show (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)).toNat = DIMENSION_INPUT_BASE + step * (8 * k) + 8 by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_in]
    exact hperm_in
  · rw [show (word (riscvDimensionOutputBase p k + 8 * step)).toNat = riscvDimensionOutputBase p k + 8 * step by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_lo]
    exact hperm_lo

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

private theorem run_copy2_steps {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 57)
    {s3 : State}
    (hpc3 : s3.pc = word (4096 + 4 * 3))
    (hx5  : s3.getReg .x5  = 1#64)
    (hx10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE)
    (hx11 : s3.getReg .x11 = word (riscvDimensionOutputBase p k))
    (hx7  : s3.getReg .x7  = word (8 * k)) :
    ∀ m : Nat, m ≤ 56 →
    ∃ sm : State,
      GuardedRuns (dimensionRegions p k image 227872 16213145987168962 1000000) image s3 sm (5 * m) (5 * m) ∧
      sm.pc = word (4096 + 4 * (3 + 5 * m)) ∧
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
  have hkn : k ≤ 57 := by omega
  have hkk : k * k ≤ 3249 := Nat.mul_le_mul hkn hkn
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 3249 + 114) < 2 ^ 64 := by decide
  intro m hm
  induction m with
  | zero =>
    refine ⟨s3, GuardedRuns.zero _ _ _, hpc3, hx5, by simpa using hx10, hx11, hx7, ?_, ?_⟩
    · intro i hi; omega
    · intro i _; rfl
  | succ m ih =>
    obtain ⟨sm, gm, pcm, h5m, h10m, h11m, h7m, hcopy, hin⟩ := ih (by omega)
    obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := decode_copy2_step m (by omega)
    obtain ⟨ha, hb0, hb1, hc, hd0v, hd1v, he, hf0, hf1⟩ := h_step2_perm p k m hk hkp hp (by omega)
    have hne01 : word (riscvDimensionOutputBase p k + 16 * m) ≠ word (riscvDimensionOutputBase p k + 16 * m + 8) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    obtain ⟨sm1, gstep, pc1, h5_1, h10_1, h11_1, h7_1, hmw0, hmw1, hmo⟩ :=
      run_copy2_step (idx := 3 + 5 * m) (src := DIMENSION_INPUT_BASE + m * (8 * k))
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

private theorem run_tail2 {regs : MemoryRegions} {s : State} {src dst : Nat}
    (hpc    : s.pc = word (4096 + 4 * 283))
    (hx5    : s.getReg .x5 = 1#64)
    (hsrc   : s.getReg .x10 = word src)
    (hdst   : s.getReg .x11 = word dst)
    (hsrc8  : word src + signExtend12 8 = word (src + 8))
    (hdst0  : word dst + signExtend12 (BitVec.ofNat 12 896) = word (dst + 896))
    (hdst1  : word dst + signExtend12 (BitVec.ofNat 12 904) = word (dst + 904))
    (hne01  : word (dst + 896) ≠ word (dst + 904))
    (hvalS  : accessValid (word (src + 8)) 8 = true)
    (hval0  : accessValid (word (dst + 896)) 8 = true)
    (hval1  : accessValid (word (dst + 904)) 8 = true)
    (hprmS  : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprm0  : regs.permits image (word (dst + 896)).toNat 8 true = true)
    (hprm1  : regs.permits image (word (dst + 904)).toNat 8 true = true) :
    let r := execute image 6 s (some regs)
    r.exit = .success ∧ r.cycles = 6 ∧
      r.state.getMem (word (dst + 896)) = s.getMem (word (src + 8)) ∧
      r.state.getMem (word (dst + 904)) = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 ∧
      (∀ a : Word, a ≠ word (dst + 896) → a ≠ word (dst + 904) → r.state.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x6 63)
  let s3 := execInstrBr s2 (.SD .x11 .x6 (BitVec.ofNat 12 896))
  let s4 := execInstrBr s3 (.SD .x11 .x8 (BitVec.ofNat 12 904))
  let s5 := execInstrBr s4 (.ADDI .x10 .x0 0)
  have hf0 : (image.code[283]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) := by
    rw [show (283 : Nat) = 283 + 0 by rfl, get_tail2 0 (by omega)]; rfl
  have hf1 : (image.code[284]?).bind decodeInstruction = some (.base (.SRAI .x8 .x6 63)) := by
    rw [show (284 : Nat) = 283 + 1 by rfl, get_tail2 1 (by omega)]; rfl
  have hf2 : (image.code[285]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 896))) := by
    rw [show (285 : Nat) = 283 + 2 by rfl, get_tail2 2 (by omega)]; rfl
  have hf3 : (image.code[286]?).bind decodeInstruction = some (.base (.SD .x11 .x8 (BitVec.ofNat 12 904))) := by
    rw [show (286 : Nat) = 283 + 3 by rfl, get_tail2 3 (by omega)]; rfl
  have hf4 : (image.code[287]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) := by
    rw [show (287 : Nat) = 283 + 4 by rfl, get_tail2 4 (by omega)]; rfl
  have hf5 : (image.code[288]?).bind decodeInstruction = some (.base .ECALL) := by
    rw [show (288 : Nat) = 283 + 5 by rfl, get_tail2 5 (by omega)]; rfl
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 283 (.base (.LD .x6 .x10 8)) (by decide) hpc hf0)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 284) := by change s.pc + 4 = _; rw [hpc]; decide
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 284 (.base (.SRAI .x8 .x6 63)) (by decide) pc1 hf1) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * 285) := by change s1.pc + 4 = _; rw [pc1]; decide
  have hdst2 : s2.getReg .x11 = word dst := by
    rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hdst]
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 285 (.base (.SD .x11 .x6 (BitVec.ofNat 12 896))) (by decide) pc2 hf2)
      (by simp only [instructionMemoryAllowed, memAccess, hdst2, hdst0]; exact hprm0)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst2, hdst0, hval0, ite_true, s3])
  have pc3 : s3.pc = word (4096 + 4 * 286) := by change s2.pc + 4 = _; rw [pc2]; decide
  have hdst3 : s3.getReg .x11 = word dst := by rw [getReg_exec_SD, hdst2]
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 286 (.base (.SD .x11 .x8 (BitVec.ofNat 12 904))) (by decide) pc3 hf3)
      (by simp only [instructionMemoryAllowed, memAccess, hdst3, hdst1]; exact hprm1)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst3, hdst1, hval1, ite_true, s4])
  have pc4 : s4.pc = word (4096 + 4 * 287) := by change s3.pc + 4 = _; rw [pc3]; decide
  have g4 : GuardedRuns regs image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 287 _ (by decide) pc4 hf4) rfl rfl
  have pc5 : s5.pc = word (4096 + 4 * 288) := by change s4.pc + 4 = _; rw [pc4]; decide
  have hx5_5 : s5.getReg .x5 = 1#64 := by
    rw [getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SD, getReg_exec_SD,
      getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hx5]
  have hx10_5 : s5.getReg .x10 = 0#64 := by
    dsimp only [s5, execInstrBr]
    rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]
    rfl
  have hhalt := ((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).halt_success
    (fetch_of_code image s5 288 _ (by decide) pc5 hf5) hx5_5 hx10_5 0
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
  have hm_s3 (a : Word) : s3.getMem a = if a = word (dst + 896) then s.getMem (word (src + 8)) else s.getMem a := by
    rw [getMem_exec_SD, hdst2, hdst0, hx6_2, getMem_exec_SRAI, getMem_exec_LD]
  have hm_s4 (a : Word) : s4.getMem a = if a = word (dst + 904) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s3.getMem a := by
    rw [getMem_exec_SD, hdst3, hdst1, hx8_3]
  have hm_s5 (a : Word) : s5.getMem a = s4.getMem a := getMem_exec_ADDI _ _ _ _ _
  dsimp only
  rw [show (6 : Nat) = ((((1 + 1) + 1) + 1) + 1) + (0 + 1) by omega, hhalt]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [hm_s5, hm_s4, if_neg hne01, hm_s3, if_pos rfl]
  · rw [hm_s5, hm_s4, if_pos rfl]
  · intro a hne0 hne1
    rw [hm_s5, hm_s4, if_neg hne1, hm_s3, if_neg hne0]

private theorem run_copy1_step {regs : MemoryRegions} {s : State} {idx src dst off stride : Nat}
    (hb0 : idx < 2 ^ 40) (hb1 : idx + 1 < 2 ^ 40) (hb2 : idx + 2 < 2 ^ 40)
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 off))))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)))
    (hpc   : s.pc = word (4096 + 4 * idx))
    (hsrc  : s.getReg .x10 = word src)
    (hdst  : s.getReg .x11 = word dst)
    (hstr  : s.getReg .x7  = word stride)
    (hsrc8 : word src + signExtend12 8 = word (src + 8))
    (hdstO : word dst + signExtend12 (BitVec.ofNat 12 off) = word (dst + off))
    (hvalS : accessValid (word (src + 8)) 8 = true)
    (hvalD : accessValid (word (dst + off)) 8 = true)
    (hprmS : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprmD : regs.permits image (word (dst + off)).toNat 8 true = true) :
    ∃ s' : State,
      GuardedRuns regs image s s' 3 3 ∧
      s'.pc = word (4096 + 4 * (idx + 3)) ∧
      s'.getReg .x10 = word (src + stride) ∧
      s'.getReg .x11 = word dst ∧
      s'.getReg .x7  = word stride ∧
      s'.getMem (word (dst + off)) = s.getMem (word (src + 8)) ∧
      (∀ a : Word, a ≠ word (dst + off) → s'.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 (BitVec.ofNat 12 off))
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x7)
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s idx (.base (.LD .x6 .x10 8)) hb0 hpc hdec0)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * (idx + 1)) := by change s.pc + 4#64 = _; rw [hpc]; exact pc_step idx
  have hdst1 : s1.getReg .x11 = word dst := by simp [s1, execInstrBr, setReg_getReg_ne, hdst]
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 (idx + 1) (.base (.SD .x11 .x6 (BitVec.ofNat 12 off))) hb1 pc1 hdec1)
      (by simp only [instructionMemoryAllowed, memAccess, hdst1, hdstO]; exact hprmD)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst1, hdstO, hvalD, ite_true, s2])
  have pc2 : s2.pc = word (4096 + 4 * (idx + 2)) := by change s1.pc + 4#64 = _; rw [pc1]; exact pc_step (idx + 1)
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 (idx + 2) (.base (.ADD .x10 .x10 .x7)) hb2 pc2 hdec2) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * (idx + 3)) := by change s2.pc + 4#64 = _; rw [pc2]; exact pc_step (idx + 2)
  refine ⟨s3, (g0.thenDo g1).thenDo g2, pc3, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s3, s2, s1, execInstrBr, setReg_getReg_eq, setReg_getReg_ne, setMem_getReg, hsrc, hstr, word, BitVec.ofNat_add]
  · simp [s3, s2, s1, execInstrBr, setReg_getReg_ne, setMem_getReg, hdst]
  · simp [s3, s2, s1, execInstrBr, setReg_getReg_ne, setMem_getReg, hstr]
  · have hx6 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
      dsimp only [s1, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
    have hm3 : s3.getMem (word (dst + off)) = s2.getMem (word (dst + off)) := by
      simp [s3, execInstrBr]
    rw [hm3]
    change (s1.setMem (s1.getReg .x11 + signExtend12 (BitVec.ofNat 12 off)) (s1.getReg .x6)).getMem (word (dst + off)) = _
    rw [hdst1, hdstO, hx6]
    simp [MachineState.getMem, MachineState.setMem]
  · intro a hne
    have hm3 : s3.getMem a = s2.getMem a := by simp [s3, execInstrBr]
    have hm1 : s1.getMem a = s.getMem a := by simp [s1, execInstrBr]
    rw [hm3, ← hm1]
    change (s1.setMem (s1.getReg .x11 + signExtend12 (BitVec.ofNat 12 off)) (s1.getReg .x6)).getMem a = s1.getMem a
    rw [hdst1, hdstO]
    simp [MachineState.getMem, MachineState.setMem, hne]

private theorem run_copy1_steps {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 12)
    {s3 : State}
    (hpc3 : s3.pc = word (4096 + 4 * 289))
    (hx10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE)
    (hx11 : s3.getReg .x11 = word (riscvDimensionOutputBase p k))
    (hx7  : s3.getReg .x7  = word (8 * k)) :
    ∀ m : Nat, m ≤ 11 →
    ∃ sm : State,
      GuardedRuns (dimensionRegions p k image 227872 16213145987168962 1000000) image s3 sm (3 * m) (3 * m) ∧
      sm.pc = word (4096 + 4 * (289 + 3 * m)) ∧
      sm.getReg .x10 = word (DIMENSION_INPUT_BASE + m * (8 * k)) ∧
      sm.getReg .x11 = word (riscvDimensionOutputBase p k) ∧
      sm.getReg .x7  = word (8 * k) ∧
      (∀ i < m, i < k → sm.getMem (word (riscvDimensionOutputBase p k + 8 * i)) = s3.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) ∧
      (∀ i < k, sm.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8)) = s3.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) := by
  have hpn : p ≤ 57 := by omega
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hpn
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hkn : k ≤ 57 := by omega
  have hkk : k * k ≤ 3249 := Nat.mul_le_mul hkn hkn
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 3249 + 114) < 2 ^ 64 := by decide
  intro m hm
  induction m with
  | zero =>
    refine ⟨s3, GuardedRuns.zero _ _ _, hpc3, by simpa using hx10, hx11, hx7, ?_, ?_⟩
    · intro i hi; omega
    · intro i _; rfl
  | succ m ih =>
    obtain ⟨sm, gm, pcm, h10m, h11m, h7m, hcopy, hin⟩ := ih (by omega)
    obtain ⟨hd0, hd1, hd2⟩ := decode_copy1_step m (by omega)
    obtain ⟨ha, hb, hc, hd, he, hf⟩ := h_step1_perm p k m hk hkp hp (by omega)
    obtain ⟨sm1, gstep, pc1, h10_1, h11_1, h7_1, hmw, hmo⟩ :=
      run_copy1_step (idx := 289 + 3 * m) (src := DIMENSION_INPUT_BASE + m * (8 * k))
        (dst := riscvDimensionOutputBase p k) (off := 8 * m) (stride := 8 * k)
        (by omega) (by omega) (by omega) hd0 hd1 hd2 pcm h10m h11m h7m ha hb hc hd he hf
    refine ⟨sm1, ?_, ?_, ?_, h11_1, h7_1, ?_, ?_⟩
    · exact gm.thenDo gstep
    · convert pc1 using 2
    · convert h10_1 using 2; ring
    · intro i him hik
      by_cases heq : i = m
      · subst heq
        rw [hmw, hin i hik]
      · have hne : word (riscvDimensionOutputBase p k + 8 * i) ≠ word (riscvDimensionOutputBase p k + 8 * m) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        rw [hmo _ hne, hcopy i (by omega) hik]
    · intro i hik
      have hik8 : i * (8 * k) = 8 * (i * k) := by ring
      have hik2 : i * k + 1 ≤ k * k := by
        have : i + 1 ≤ k := hik
        calc i * k + 1 ≤ i * k + k := by omega
          _ = (i + 1) * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k this
      have hne : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word (riscvDimensionOutputBase p k + 8 * m) :=
        word_ne_of_lt (by omega) (by omega) (by omega)
      rw [hmo _ hne, hin i hik]

private theorem run_tail1 {regs : MemoryRegions} {s : State} {src dst : Nat}
    (extra  : Nat)
    (hpc    : s.pc = word (4096 + 4 * 322))
    (hsrc   : s.getReg .x10 = word src)
    (hdst   : s.getReg .x11 = word dst)
    (hsrc8  : word src + signExtend12 8 = word (src + 8))
    (hdstL  : word dst + signExtend12 (BitVec.ofNat 12 88) = word (dst + 88))
    (hvalS  : accessValid (word (src + 8)) 8 = true)
    (hvalD  : accessValid (word (dst + 88)) 8 = true)
    (hprmS  : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprmD  : regs.permits image (word (dst + 88)).toNat 8 true = true) :
    let r := execute image (5 + extra) s (some regs)
    r.exit = .success ∧ r.cycles = 5 ∧
      r.state.getMem (word (dst + 88)) = s.getMem (word (src + 8)) ∧
      (∀ a : Word, a ≠ word (dst + 88) → r.state.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 (BitVec.ofNat 12 88))
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.ADDI .x10 .x0 0)
  have hf0 : (image.code[322]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) := by
    rw [show (322 : Nat) = 322 + 0 by rfl, get_tail1 0 (by omega)]; rfl
  have hf1 : (image.code[323]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 88))) := by
    rw [show (323 : Nat) = 322 + 1 by rfl, get_tail1 1 (by omega)]; rfl
  have hf2 : (image.code[324]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)) := by
    rw [show (324 : Nat) = 322 + 2 by rfl, get_tail1 2 (by omega)]; rfl
  have hf3 : (image.code[325]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) := by
    rw [show (325 : Nat) = 322 + 3 by rfl, get_tail1 3 (by omega)]; rfl
  have hf4 : (image.code[326]?).bind decodeInstruction = some (.base .ECALL) := by
    rw [show (326 : Nat) = 322 + 4 by rfl, get_tail1 4 (by omega)]; rfl
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 322 (.base (.LD .x6 .x10 8)) (by decide) hpc hf0)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 323) := by change s.pc + 4 = _; rw [hpc]; decide
  have hdst1 : s1.getReg .x11 = word dst := by simp [s1, execInstrBr, setReg_getReg_ne, hdst]
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 323 (.base (.SD .x11 .x6 (BitVec.ofNat 12 88))) (by decide) pc1 hf1)
      (by simp only [instructionMemoryAllowed, memAccess, hdst1, hdstL]; exact hprmD)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst1, hdstL, hvalD, ite_true, s2])
  have pc2 : s2.pc = word (4096 + 4 * 324) := by change s1.pc + 4 = _; rw [pc1]; decide
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 324 _ (by decide) pc2 hf2) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * 325) := by change s2.pc + 4 = _; rw [pc2]; decide
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 325 _ (by decide) pc3 hf3) rfl rfl
  have pc4 : s4.pc = word (4096 + 4 * 326) := by change s3.pc + 4 = _; rw [pc3]; decide
  have hx5 : s4.getReg .x5 = 1#64 := by
    have h1 : s4.getReg .x5 = s3.getReg .x5 := by simp [s4, execInstrBr, setReg_getReg_ne]
    rw [h1]
    have h2 : s3.getReg .x5 = s2.getReg .x0 + signExtend12 1 := by simp [s3, execInstrBr, setReg_getReg_eq]
    rw [h2]; change 0#64 + signExtend12 1 = 1#64; decide
  have hx10 : s4.getReg .x10 = 0#64 := by
    have h1 : s4.getReg .x10 = s3.getReg .x0 + signExtend12 0 := by simp [s4, execInstrBr, setReg_getReg_eq]
    rw [h1]; change 0#64 + signExtend12 0 = 0#64; decide
  have hhalt := (((g0.thenDo g1).thenDo g2).thenDo g3).halt_success
    (fetch_of_code image s4 326 _ (by decide) pc4 hf4) hx5 hx10 extra
  dsimp only
  rw [show (5 + extra : Nat) = (((1 + 1) + 1) + 1) + (extra + 1) by omega, hhalt]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hx6 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
      dsimp only [s1, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
    have hm : s4.getMem (word (dst + 88)) = s2.getMem (word (dst + 88)) := by
      simp [s4, s3, execInstrBr]
    rw [hm]
    change (s1.setMem (s1.getReg .x11 + signExtend12 (BitVec.ofNat 12 88)) (s1.getReg .x6)).getMem (word (dst + 88)) = _
    rw [hdst1, hdstL, hx6]
    simp [MachineState.getMem, MachineState.setMem]
  · intro a hne
    have hm : s4.getMem a = s2.getMem a := by simp [s4, s3, execInstrBr]
    have hm1 : s1.getMem a = s.getMem a := by simp [s1, execInstrBr]
    rw [hm, ← hm1]
    change (s1.setMem (s1.getReg .x11 + signExtend12 (BitVec.ofNat 12 88)) (s1.getReg .x6)).getMem a = s1.getMem a
    rw [hdst1, hdstL]
    simp [MachineState.getMem, MachineState.setMem, hne]

private theorem getReg_exec_BEQ (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]
  by_cases h : (s.getReg rs1 == s.getReg rs2) = true
  · simp [h, setPC_getReg]
  · simp [h, setPC_getReg]

private theorem getMem_exec_BEQ (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]
  by_cases h : (s.getReg rs1 == s.getReg rs2) = true
  · simp [h, MachineState.setPC, MachineState.getMem]
  · simp [h, MachineState.setPC, MachineState.getMem]

private theorem pc_exec_BEQ_true (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (h : s.getReg rs1 = s.getReg rs2) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).pc = s.pc + signExtend13 imm := by
  dsimp only [execInstrBr]; simp [h, MachineState.setPC]

private theorem pc_exec_BEQ_false (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (h : (s.getReg rs1 == s.getReg rs2) = false) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).pc = s.pc + 4#64 := by
  dsimp only [execInstrBr]; simp [h, MachineState.setPC]

private theorem run_preamble {regs : MemoryRegions} {s0 : State} {dst k outL : Nat}
    (hk_le : k ≤ 57)
    (hpc0 : s0.pc = word 4096)
    (ha0  : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1  : s0.getReg .x11 = word dst)
    (ha2  : s0.getReg .x12 = word k)
    (ha4  : s0.getReg .x14 = word outL) :
    ∃ s3 : State,
      GuardedRuns regs image s0 s3 3 3 ∧
      s3.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      s3.getReg .x11 = word dst ∧
      s3.getReg .x7  = word (8 * k) ∧
      (∀ a : Word, s3.getMem a = s0.getMem a) ∧
      (outL = 1 → s3.pc = word (4096 + 4 * 289)) ∧
      (outL = 2 → s3.pc = word (4096 + 4 * 3) ∧ s3.getReg .x5 = 1#64) := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = execInstrBr s0 (.SLLI .x7 .x12 3) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = execInstrBr s1 (.ADDI .x5 .x14 (BitVec.ofNat 12 4095)) := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = execInstrBr s2 (.BEQ .x5 .x0 (BitVec.ofNat 13 1148)) := ⟨_, rfl⟩
  have hp0 : (image.code[0]?).bind decodeInstruction = some (.base (.SLLI .x7 .x12 3)) := by
    rw [get_pre 0 (by omega)]; rfl
  have hp1_i : (image.code[1]?).bind decodeInstruction = some (.base (.ADDI .x5 .x14 (BitVec.ofNat 12 4095))) := by
    rw [get_pre 1 (by omega)]; rfl
  have hp2_i : (image.code[2]?).bind decodeInstruction = some (.base (.BEQ .x5 .x0 (BitVec.ofNat 13 1148))) := by
    rw [get_pre 2 (by omega)]; rfl
  have g0 : GuardedRuns regs image s0 s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s0 0 _ (by decide) hpc0 hp0) rfl (by rw [hs1]; rfl)
  have pc1 : s1.pc = word (4096 + 4 * 1) := by rw [hs1]; change s0.pc + 4 = _; rw [hpc0]; decide
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.ADDI .x5 .x14 (BitVec.ofNat 12 4095))) (by decide) pc1 hp1_i) rfl (by rw [hs2]; rfl)
  have pc2 : s2.pc = word (4096 + 4 * 2) := by rw [hs2]; change s1.pc + 4 = _; rw [pc1]; decide
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BEQ .x5 .x0 (BitVec.ofNat 13 1148))) (by decide) pc2 hp2_i) rfl (by rw [hs3]; rfl)
  have hs3_10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [hs3, getReg_exec_BEQ, hs2, getReg_exec_ADDI _ _ _ _ _ (by decide), hs1, getReg_exec_SLLI _ _ _ _ _ (by decide), ha0]
  have hs3_11 : s3.getReg .x11 = word dst := by
    rw [hs3, getReg_exec_BEQ, hs2, getReg_exec_ADDI _ _ _ _ _ (by decide), hs1, getReg_exec_SLLI _ _ _ _ _ (by decide), ha1]
  have hs3_7  : s3.getReg .x7  = word (8 * k) := by
    rw [hs3, getReg_exec_BEQ, hs2, getReg_exec_ADDI _ _ _ _ _ (by decide), hs1]
    have h : (execInstrBr s0 (.SLLI .x7 .x12 3)).getReg .x7 = (s0.getReg .x12) <<< (3 : Nat) := by
      dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
    rw [h, ha2]; exact word_shl3 k (by omega)
  have hs3_mem (a : Word) : s3.getMem a = s0.getMem a := by
    rw [hs3, getMem_exec_BEQ, hs2, getMem_exec_ADDI, hs1, getMem_exec_SLLI]
  have h14_1 : s1.getReg .x14 = word outL := by rw [hs1, getReg_exec_SLLI _ _ _ _ _ (by decide), ha4]
  have h5_2 : s2.getReg .x5 = word outL + signExtend12 (BitVec.ofNat 12 4095) := by
    rw [hs2]
    have h : (execInstrBr s1 (.ADDI .x5 .x14 (BitVec.ofNat 12 4095))).getReg .x5 = s1.getReg .x14 + signExtend12 (BitVec.ofNat 12 4095) := by
      dsimp only [execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]
    rw [h, h14_1]
  refine ⟨s3, (g0.thenDo g1).thenDo g2, hs3_10, hs3_11, hs3_7, hs3_mem, ?_, ?_⟩
  · intro ho1
    have hx5 : s2.getReg .x5 = 0#64 := by rw [h5_2, ho1]; decide
    have hx0 : s2.getReg .x0 = 0#64 := rfl
    rw [hs3, pc_exec_BEQ_true s2 .x5 .x0 (BitVec.ofNat 13 1148) (by rw [hx5, hx0]), pc2]
    decide
  · intro ho2
    have hx5 : s2.getReg .x5 = 1#64 := by rw [h5_2, ho2]; decide
    have hx0 : s2.getReg .x0 = 0#64 := rfl
    constructor
    · rw [hs3, pc_exec_BEQ_false s2 .x5 .x0 (BitVec.ofNat 13 1148) (by rw [hx5, hx0]; decide), pc2]
      decide
    · rw [hs3, getReg_exec_BEQ, hx5]

theorem run {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 57) (basis : Basis k)
    (input : RiscvDimensionInput p basis) :
    let r := execute image 289 (riscvDimensionInitial p image basis 227872 16213145987168962 1000000)
      (some (dimensionRegions p k image 227872 16213145987168962 1000000))
    r.exit = .success ∧
      HermiteShortVector 16213145987168962 1000000 basis (riscvDimensionOutput p k 16213145987168962 1000000 r.state) ∧
      r.cycles ≤ 289 := by
  have hp_pos : 0 < p := by omega
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp_pos hp
  have eb : riscvDimensionEntryBits p ≤ 31 := entryBits_le hp_pos hp
  let s0 := riscvDimensionInitial p image basis 227872 16213145987168962 1000000
  let regs := dimensionRegions p k image 227872 16213145987168962 1000000
  let dst := riscvDimensionOutputBase p k
  have hdst_eq : dst = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    dsimp only [dst]; unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hkn : k ≤ 57 := by omega
  have hkk : k * k ≤ 3249 := Nat.mul_le_mul hkn hkn
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 3249 + 114) < 2 ^ 64 := by decide
  have hlimb (i : Fin k) :
      s0.getMem (word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
    have h := dimensionInitial_limb (p := p) (k := k) (by omega) hkp image basis 227872 16213145987168962 1000000 i ⟨0, hk⟩ 0 (by omega)
    simp only [iw, Nat.mul_one, Nat.add_zero] at h
    have haddr : word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + 1)) := by congr 1; ring
    rw [haddr]; exact h
  obtain ⟨s3, g_pre3, hs3_10, hs3_11, hs3_7, hs3_mem, hpc_low, hpc_high⟩ :=
    run_preamble (regs := regs) (s0 := s0) (dst := dst) (k := k) (outL := outputLimbs p 16213145987168962 1000000)
      hkn rfl rfl rfl rfl rfl
  by_cases hp_low : p ≤ 12
  · have ow : outputLimbs p 16213145987168962 1000000 = 1 := outputLimbs_le_p1 hp_pos hp_low
    have pc3 : s3.pc = word (4096 + 4 * 289) := hpc_low ow
    obtain ⟨sp, gp, pcp, h10p, h11p, _, hcopy, hin⟩ :=
      run_copy1_steps hk hkp hp_low pc3 hs3_10 hs3_11 hs3_7 11 (le_refl _)
    obtain ⟨hla, hlb, hlc, hld, hle, hlf⟩ := h_step1_perm p k 11 hk hkp hp_low (by omega)
    have htail := run_tail1 (extra := 248) (src := DIMENSION_INPUT_BASE + 11 * (8 * k)) (dst := dst)
      pcp h10p h11p hla hlb hlc hld hle hlf
    have g_pre : GuardedRuns regs image s0 sp 36 36 := g_pre3.thenDo gp
    dsimp only at htail ⊢
    rw [show (289 : Nat) = 36 + (5 + 248) by omega, g_pre]
    obtain ⟨hexit, hcyc, hm_last, hmo_last⟩ := htail
    simp only [Riscv.Execution.charge]
    refine ⟨hexit, ?_, by rw [hcyc]; omega⟩
    have hout : riscvDimensionOutput p k 16213145987168962 1000000 (execute image (5 + 248) sp (some regs)).state = fun i => basis i ⟨0, hk⟩ := by
      funext i
      simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
      have hmem_i : (execute image (5 + 248) sp (some regs)).state.getMem (word (dst + 8 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
        by_cases hi_last : i.val = 11
        · rw [hi_last, hm_last, hin 11 (by omega), hs3_mem]
          simpa [hi_last] using hlimb i
        · have hne : word (dst + 8 * i.val) ≠ word (dst + 88) :=
            word_ne_of_lt (by omega) (by omega) (by omega)
          rw [hmo_last _ hne, hcopy i.val (by omega) i.isLt, hs3_mem]
          exact hlimb i
      have haddr : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * i.val) = word (dst + 8 * i.val) := rfl
      rw [haddr, hmem_i]
      have hfit := Nat.lt_of_lt_of_le (input.2 i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb)
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [hout]
    exact short_col0_tight hk hkp hp basis input
  · have ow : outputLimbs p 16213145987168962 1000000 = 2 := outputLimbs_gt_p1 (by omega) hp
    obtain ⟨pc3, hx5_3⟩ := hpc_high ow
    obtain ⟨sp, gp, pcp, h5p, h10p, h11p, _, hcopy, hin⟩ :=
      run_copy2_steps hk hkp hp pc3 hx5_3 hs3_10 hs3_11 hs3_7 56 (le_refl _)
    obtain ⟨hla, hlb0, hlb1, hlc, hld0, hld1, hle, hlf0, hlf1⟩ := h_step2_perm p k 56 hk hkp hp (by omega)
    have hne01 : word (dst + 896) ≠ word (dst + 896 + 8) :=
      word_ne_of_lt (by omega) (by omega) (by omega)
    have htail := run_tail2 (src := DIMENSION_INPUT_BASE + 56 * (8 * k)) (dst := dst)
      pcp h5p h10p h11p hla hlb0 hlb1 hne01 hlc hld0 hld1 hle hlf0 hlf1
    have g_pre : GuardedRuns regs image s0 sp 283 283 := g_pre3.thenDo gp
    dsimp only at htail ⊢
    rw [show (289 : Nat) = 283 + 6 by omega, g_pre]
    obtain ⟨hexit, hcyc, hm_last0, hm_last1, hmo_last⟩ := htail
    simp only [Riscv.Execution.charge]
    refine ⟨hexit, ?_, by rw [hcyc]⟩
    have hout : riscvDimensionOutput p k 16213145987168962 1000000 (execute image 6 sp (some regs)).state = fun i => basis i ⟨0, hk⟩ := by
      funext i
      simp only [riscvDimensionOutput, ow, decodeSigned, Nat.add_zero]
      have hmem0 : (execute image 6 sp (some regs)).state.getMem (word (dst + 16 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
        by_cases hi_last : i.val = 56
        · rw [hi_last, hm_last0, hin 56 (by omega), hs3_mem]
          simpa [hi_last] using hlimb i
        · have hne0 : word (dst + 16 * i.val) ≠ word (dst + 896) :=
            word_ne_of_lt (by omega) (by omega) (by omega)
          have hne1 : word (dst + 16 * i.val) ≠ word (dst + 896 + 8) :=
            word_ne_of_lt (by omega) (by omega) (by omega)
          rw [hmo_last _ hne0 hne1, (hcopy i.val (by omega) i.isLt).1, hs3_mem]
          exact hlimb i
      have hmem1 : (execute image 6 sp (some regs)).state.getMem (word (dst + 16 * i.val + 8)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 0) 63 := by
        by_cases hi_last : i.val = 56
        · rw [hi_last, hm_last1, hin 56 (by omega), hs3_mem]
          simpa [hi_last] using congrArg (fun v => BitVec.sshiftRight v 63) (hlimb i)
        · have hne0 : word (dst + 16 * i.val + 8) ≠ word (dst + 896) :=
            word_ne_of_lt (by omega) (by omega) (by omega)
          have hne1 : word (dst + 16 * i.val + 8) ≠ word (dst + 896 + 8) :=
            word_ne_of_lt (by omega) (by omega) (by omega)
          rw [hmo_last _ hne0 hne1, (hcopy i.val (by omega) i.isLt).2, hs3_mem]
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

end HermiteSVP.Unrolled57
