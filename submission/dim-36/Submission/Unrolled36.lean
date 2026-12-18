import Submission.Input

namespace HermiteSVP.Unrolled36

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def image : Image := ⟨[
  0x00361393, -- 0:  slli x7, x12, 3
  0x00853303, -- 1: ld   x6, 8(x10)
  0x0065b023, -- 2: sd   x6, 0(x11)
  0x00750533, -- 3: add  x10, x10, x7
  0x00853303, -- 4: ld   x6, 8(x10)
  0x0065b423, -- 5: sd   x6, 8(x11)
  0x00750533, -- 6: add  x10, x10, x7
  0x00853303, -- 7: ld   x6, 8(x10)
  0x0065b823, -- 8: sd   x6, 16(x11)
  0x00750533, -- 9: add  x10, x10, x7
  0x00853303, -- 10: ld   x6, 8(x10)
  0x0065bc23, -- 11: sd   x6, 24(x11)
  0x00750533, -- 12: add  x10, x10, x7
  0x00853303, -- 13: ld   x6, 8(x10)
  0x0265b023, -- 14: sd   x6, 32(x11)
  0x00750533, -- 15: add  x10, x10, x7
  0x00853303, -- 16: ld   x6, 8(x10)
  0x0265b423, -- 17: sd   x6, 40(x11)
  0x00750533, -- 18: add  x10, x10, x7
  0x00853303, -- 19: ld   x6, 8(x10)
  0x0265b823, -- 20: sd   x6, 48(x11)
  0x00750533, -- 21: add  x10, x10, x7
  0x00853303, -- 22: ld   x6, 8(x10)
  0x0265bc23, -- 23: sd   x6, 56(x11)
  0x00750533, -- 24: add  x10, x10, x7
  0x00853303, -- 25: ld   x6, 8(x10)
  0x0465b023, -- 26: sd   x6, 64(x11)
  0x00750533, -- 27: add  x10, x10, x7
  0x00853303, -- 28: ld   x6, 8(x10)
  0x0465b423, -- 29: sd   x6, 72(x11)
  0x00750533, -- 30: add  x10, x10, x7
  0x00853303, -- 31: ld   x6, 8(x10)
  0x0465b823, -- 32: sd   x6, 80(x11)
  0x00750533, -- 33: add  x10, x10, x7
  0x00853303, -- 34: ld   x6, 8(x10)
  0x0465bc23, -- 35: sd   x6, 88(x11)
  0x00750533, -- 36: add  x10, x10, x7
  0x00853303, -- 37: ld   x6, 8(x10)
  0x0665b023, -- 38: sd   x6, 96(x11)
  0x00750533, -- 39: add  x10, x10, x7
  0x00853303, -- 40: ld   x6, 8(x10)
  0x0665b423, -- 41: sd   x6, 104(x11)
  0x00750533, -- 42: add  x10, x10, x7
  0x00853303, -- 43: ld   x6, 8(x10)
  0x0665b823, -- 44: sd   x6, 112(x11)
  0x00750533, -- 45: add  x10, x10, x7
  0x00853303, -- 46: ld   x6, 8(x10)
  0x0665bc23, -- 47: sd   x6, 120(x11)
  0x00750533, -- 48: add  x10, x10, x7
  0x00853303, -- 49: ld   x6, 8(x10)
  0x0865b023, -- 50: sd   x6, 128(x11)
  0x00750533, -- 51: add  x10, x10, x7
  0x00853303, -- 52: ld   x6, 8(x10)
  0x0865b423, -- 53: sd   x6, 136(x11)
  0x00750533, -- 54: add  x10, x10, x7
  0x00853303, -- 55: ld   x6, 8(x10)
  0x0865b823, -- 56: sd   x6, 144(x11)
  0x00750533, -- 57: add  x10, x10, x7
  0x00853303, -- 58: ld   x6, 8(x10)
  0x0865bc23, -- 59: sd   x6, 152(x11)
  0x00750533, -- 60: add  x10, x10, x7
  0x00853303, -- 61: ld   x6, 8(x10)
  0x0a65b023, -- 62: sd   x6, 160(x11)
  0x00750533, -- 63: add  x10, x10, x7
  0x00853303, -- 64: ld   x6, 8(x10)
  0x0a65b423, -- 65: sd   x6, 168(x11)
  0x00750533, -- 66: add  x10, x10, x7
  0x00853303, -- 67: ld   x6, 8(x10)
  0x0a65b823, -- 68: sd   x6, 176(x11)
  0x00750533, -- 69: add  x10, x10, x7
  0x00853303, -- 70: ld   x6, 8(x10)
  0x0a65bc23, -- 71: sd   x6, 184(x11)
  0x00750533, -- 72: add  x10, x10, x7
  0x00853303, -- 73: ld   x6, 8(x10)
  0x0c65b023, -- 74: sd   x6, 192(x11)
  0x00750533, -- 75: add  x10, x10, x7
  0x00853303, -- 76: ld   x6, 8(x10)
  0x0c65b423, -- 77: sd   x6, 200(x11)
  0x00750533, -- 78: add  x10, x10, x7
  0x00853303, -- 79: ld   x6, 8(x10)
  0x0c65b823, -- 80: sd   x6, 208(x11)
  0x00750533, -- 81: add  x10, x10, x7
  0x00853303, -- 82: ld   x6, 8(x10)
  0x0c65bc23, -- 83: sd   x6, 216(x11)
  0x00750533, -- 84: add  x10, x10, x7
  0x00853303, -- 85: ld   x6, 8(x10)
  0x0e65b023, -- 86: sd   x6, 224(x11)
  0x00750533, -- 87: add  x10, x10, x7
  0x00853303, -- 88: ld   x6, 8(x10)
  0x0e65b423, -- 89: sd   x6, 232(x11)
  0x00750533, -- 90: add  x10, x10, x7
  0x00853303, -- 91: ld   x6, 8(x10)
  0x0e65b823, -- 92: sd   x6, 240(x11)
  0x00750533, -- 93: add  x10, x10, x7
  0x00853303, -- 94: ld   x6, 8(x10)
  0x0e65bc23, -- 95: sd   x6, 248(x11)
  0x00750533, -- 96: add  x10, x10, x7
  0x00853303, -- 97: ld   x6, 8(x10)
  0x1065b023, -- 98: sd   x6, 256(x11)
  0x00750533, -- 99: add  x10, x10, x7
  0x00853303, -- 100: ld   x6, 8(x10)
  0x1065b423, -- 101: sd   x6, 264(x11)
  0x00750533, -- 102: add  x10, x10, x7
  0x00853303, -- 103: ld   x6, 8(x10)
  0x1065b823, -- 104: sd   x6, 272(x11)
  0x00750533, -- 105: add  x10, x10, x7
  0x00853303, -- 106: ld   x6, 8(x10)
  0x1065bc23, -- 107: sd   x6, 280(x11)
  0x00100293, -- 108: addi x5, x0, 1
  0x00000513, -- 109: addi x10, x0, 0
  0x00000073  -- 110: ecall
], []⟩

private abbrev word := BitVec.ofNat 64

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

private theorem inputLimbs_eq_one {p : Nat} (hp1 : 0 < p) (hp : p ≤ 36) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_eq_one {p : Nat} (hp1 : 0 < p) (hp : p ≤ 36) :
    outputLimbs p 201326585833334 1000000 = 1 := by
  interval_cases p <;> decide

private theorem entryBits_le {p : Nat} (hp1 : 0 < p) (hp : p ≤ 36) :
    riscvDimensionEntryBits p ≤ 25 := by
  interval_cases p <;> decide

private theorem image_byteSize : image.byteSize = 444 := rfl

theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 36) :
    DimensionLayoutValid p k image 90976 201326585833334 1000000 := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have ow := outputLimbs_eq_one hp1 hp
  have hkn : k ≤ 36 := by omega
  have hkk : k * k ≤ 1296 := Nat.mul_le_mul hkn hkn
  have hdb : DIMENSION_INPUT_BASE + 8 * (1 + 1296 + 36) ≤ Riscv.dataBase image := by decide
  have hwb : WORD_BITS = 64 := rfl
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [iw, ow, image_byteSize, hwb]
  dsimp only
  refine ⟨by decide, by omega, by omega⟩

private theorem dvd_det_of_col0_dvd {k : Nat} (hk : 0 < k) (basis : Basis k) (M : Int)
    (hdvd : ∀ i : Fin k, M ∣ basis i ⟨0, hk⟩) : M ∣ basis.det := by
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hmem : (⟨0, hk⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
  exact dvd_trans (hdvd (σ ⟨0, hk⟩)) (Finset.dvd_prod_of_mem (fun j => basis (σ j) j) hmem)

theorem short_col0_tight {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 36)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 201326585833334 1000000 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨hdet, hentries⟩ := input
  have hp_pos : 0 < p := by omega
  have eb : riscvDimensionEntryBits p ≤ 25 := entryBits_le hp_pos hp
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
    have hrhs_nn : (0 : ℝ) ≤ ((201326585833334 : Nat) : ℝ) / ((1000000 : Nat) : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_pos.le]
    have hM (i : Fin k) : (basis i ⟨0, hk⟩).natAbs ≤ 33554431 :=
      Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (hentries i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb))
    by_cases hall : ∀ i : Fin k, (basis i ⟨0, hk⟩).natAbs = 33554431
    · have hdvd : (33554431 : Int) ∣ basis.det := by
        apply dvd_det_of_col0_dvd hk basis 33554431
        intro i
        have hi := hall i
        rcases Int.natAbs_eq (basis i ⟨0, hk⟩) with h | h
        · rw [h, hi]; exact dvd_refl _
        · rw [h, hi]; exact dvd_neg.mpr (dvd_refl _)
      have hdet_geM : (33554431 : Int) ≤ |basis.det| := by
        have h1 : (33554431 : Int) ∣ |basis.det| := by
          rcases abs_choice basis.det with h | h <;> rw [h]
          · exact hdvd
          · exact dvd_neg.mpr hdvd
        exact Int.le_of_dvd (abs_pos.mpr hdet) h1
      have hdet_geM_r : (33554431 : ℝ) ≤ (|basis.det| : ℝ) := by exact_mod_cast hdet_geM
      have hpow_ge2 : (2 : ℝ) ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) := by
        have hk_len : (k : ℝ) ≤ 36 := by exact_mod_cast (show k ≤ 36 by omega)
        have hinv_ge : (2 : ℝ) / 36 ≤ (k : ℝ)⁻¹ * (2 : Nat) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          rw [Nat.cast_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 36), mul_assoc, le_inv_mul_iff₀ hk_pos]
          linarith
        have h2_le : (2 : ℝ) ≤ (33554431 : ℝ) ^ ((2 : ℝ) / 36) := by
          have hpow : (2 : ℝ) ^ (36 : Nat) ≤ ((33554431 : ℝ) ^ ((2 : ℝ) / 36)) ^ (36 : Nat) := by
            rw [← Real.rpow_natCast ((33554431 : ℝ) ^ ((2 : ℝ) / 36)) 36, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 33554431)]
            have hexp : (2 : ℝ) / 36 * (36 : Nat) = (2 : Nat) := by norm_num
            rw [hexp, Real.rpow_natCast]
            norm_num
          exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
        calc (2 : ℝ) ≤ (33554431 : ℝ) ^ ((2 : ℝ) / 36) := h2_le
          _ ≤ (|basis.det| : ℝ) ^ ((2 : ℝ) / 36) := Real.rpow_le_rpow (by norm_num) hdet_geM_r (by norm_num)
          _ ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) := Real.rpow_le_rpow_of_exponent_le hdet_ge1 hinv_ge
      have hsum : ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ) ≤ 36 * (33554431 : ℝ) ^ 2 := by
        have hle_k : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ ∑ _i : Fin k, (33554431 : Int) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_k
        have hle_n : (k : Int) * 33554431 ^ 2 ≤ 36 * 33554431 ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 36 by omega)) (by positivity)
        have hboth : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ 36 * 33554431 ^ 2 := le_trans hle_k hle_n
        exact_mod_cast hboth
      norm_num only [Nat.cast_ofNat]
      nlinarith
    · push Not at hall
      obtain ⟨i0, hi0_ne⟩ := hall
      have hi0_le : (basis i0 ⟨0, hk⟩).natAbs ≤ 33554430 := by have := hM i0; omega
      have hsum_int : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ 35 * (33554431 : Int) ^ 2 + 33554430 ^ 2 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin k => basis i ⟨0, hk⟩ ^ 2) (Finset.mem_univ i0)
        rw [← hsplit]
        have h0 : basis i0 ⟨0, hk⟩ ^ 2 ≤ 33554430 ^ 2 := by
          rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi0_le) 2
        have hrest : ∑ i ∈ Finset.univ.erase i0, basis i ⟨0, hk⟩ ^ 2 ≤ ∑ _i ∈ Finset.univ.erase i0, (33554431 : Int) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrest
        have hcard : ((k - 1 : Nat) : Int) ≤ 35 := by exact_mod_cast (show k - 1 ≤ 35 by omega)
        have hrest_n : ((k - 1 : Nat) : Int) * 33554431 ^ 2 ≤ 35 * 33554431 ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        linarith
      have hsum_r : ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ) ≤ 35 * (33554431 : ℝ) ^ 2 + 33554430 ^ 2 := by
        exact_mod_cast hsum_int
      have hpow_ge1 : (1 : ℝ) ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) :=
        Real.one_le_rpow hdet_ge1 (by positivity)
      norm_num only [Nat.cast_ofNat]
      nlinarith

private theorem word_shl3 (k : Nat) (_hkle : k ≤ 36) :
    (word k) <<< (3 : Nat) = word (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem signExtend12_8step (step : Nat) (hstep : step < 36) :
    signExtend12 (BitVec.ofNat 12 (8 * step)) = word (8 * step) := by
  interval_cases step <;> decide

private theorem permits_aligned_in_total {p k addr : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 36)
    (halign : addr % 8 = 0)
    (hlo : DIMENSION_INPUT_BASE ≤ addr)
    (hhi : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 1296 + 36)) :
    (dimensionRegions p k image 90976 201326585833334 1000000).permits image addr 8 false = true ∧
    (dimensionRegions p k image 90976 201326585833334 1000000).permits image addr 8 true = true := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have ow := outputLimbs_eq_one hp1 hp
  have hkn : k ≤ 36 := by omega
  have hkk : k * k ≤ 1296 := Nat.mul_le_mul hkn hkn
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hwb : WORD_BITS = 64 := rfl
  unfold MemoryRegions.permits regionContains dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [iw, ow, image_byteSize, hwb]
  dsimp only
  by_cases h1 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1)
  · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; left; exact ⟨hlo, h1⟩)
  · by_cases h2 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * k * 1
    · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; right; exact ⟨by omega, h2⟩)
    · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; right; exact ⟨by omega, by omega⟩)

private theorem accessValid_of_bounds (addr : Nat) (halign : addr % 8 = 0) (hhi : addr + 8 ≤ MEMORY_BYTES) :
    accessValid (word addr) 8 = true := by
  have hmem64 : MEMORY_BYTES ≤ 2 ^ 64 := by decide
  have hlt : addr < 2 ^ 64 := by omega
  unfold accessValid rangeValid word
  have hmod : addr % 2 ^ 64 = addr := Nat.mod_eq_of_lt hlt
  simp only [BitVec.toNat_ofNat, hmod, decide_eq_true_eq, Bool.and_eq_true]; exact ⟨hhi, halign⟩

private theorem h_step_perm (p k step : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 36) (hstep : step < 36) :
    word (DIMENSION_INPUT_BASE + step * (8 * k)) + signExtend12 8 = word (DIMENSION_INPUT_BASE + step * (8 * k) + 8) ∧
    word (riscvDimensionOutputBase p k) + signExtend12 (BitVec.ofNat 12 (8 * step)) = word (riscvDimensionOutputBase p k + 8 * step) ∧
    accessValid (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 8 * step)) 8 = true ∧
    (dimensionRegions p k image 90976 201326585833334 1000000).permits image (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)).toNat 8 false = true ∧
    (dimensionRegions p k image 90976 201326585833334 1000000).permits image (word (riscvDimensionOutputBase p k + 8 * step)).toNat 8 true = true := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 36 := by omega
  have hkk : k * k ≤ 1296 := Nat.mul_le_mul hkn hkn
  have hsk : step * k ≤ (35) * 36 := Nat.mul_le_mul (by omega) hkn
  have hsk8 : step * (8 * k) = 8 * (step * k) := by ring
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hperm_in := (permits_aligned_in_total (addr := DIMENSION_INPUT_BASE + step * (8 * k) + 8) hk hkp hp (by rw [hsk8]; omega) (by omega) (by rw [hsk8]; omega)).1
  have hperm_out := (permits_aligned_in_total (addr := riscvDimensionOutputBase p k + 8 * step) hk hkp hp (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)).2
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 1296 + 36) ≤ MEMORY_BYTES := by decide
  have hmem64 : MEMORY_BYTES ≤ 2 ^ 64 := by decide
  have hlt_in : DIMENSION_INPUT_BASE + step * (8 * k) + 8 < 2 ^ 64 := by rw [hsk8]; omega
  have hlt_out : riscvDimensionOutputBase p k + 8 * step < 2 ^ 64 := by rw [hdst_eq]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h8 : signExtend12 8 = word 8 := by decide
    rw [h8]; exact (BitVec.ofNat_add _ _).symm
  · rw [signExtend12_8step step hstep]; exact (BitVec.ofNat_add _ _).symm
  · exact accessValid_of_bounds _ (by rw [hsk8]; omega) (by rw [hsk8]; omega)
  · exact accessValid_of_bounds _ (by rw [hdst_eq]; omega) (by rw [hdst_eq]; omega)
  · rw [show (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)).toNat = DIMENSION_INPUT_BASE + step * (8 * k) + 8 by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_in]
    exact hperm_in
  · rw [show (word (riscvDimensionOutputBase p k + 8 * step)).toNat = riscvDimensionOutputBase p k + 8 * step by
      simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt_out]
    exact hperm_out

private theorem run_copy_step {regs : MemoryRegions} {s : State} {idx src dst off stride : Nat}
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

private theorem decode_copy_step (i : Nat) (hi : i < 35) :
    (image.code[1 + 3 * i]?).bind decodeInstruction = some (.base (.LD .x6 .x10 8)) ∧
    (image.code[1 + 3 * i + 1]?).bind decodeInstruction = some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (8 * i)))) ∧
    (image.code[1 + 3 * i + 2]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by
  interval_cases i <;> exact ⟨rfl, rfl, rfl⟩

private theorem word_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    word a ≠ word b := by
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hne this

private theorem run_copy_steps {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 36)
    {s1 : State}
    (hpc1 : s1.pc = word (4096 + 4 * 1))
    (hx10 : s1.getReg .x10 = word DIMENSION_INPUT_BASE)
    (hx11 : s1.getReg .x11 = word (riscvDimensionOutputBase p k))
    (hx7  : s1.getReg .x7  = word (8 * k)) :
    ∀ m : Nat, m ≤ 35 →
    ∃ sm : State,
      GuardedRuns (dimensionRegions p k image 90976 201326585833334 1000000) image s1 sm (3 * m) (3 * m) ∧
      sm.pc = word (4096 + 4 * (1 + 3 * m)) ∧
      sm.getReg .x10 = word (DIMENSION_INPUT_BASE + m * (8 * k)) ∧
      sm.getReg .x11 = word (riscvDimensionOutputBase p k) ∧
      sm.getReg .x7  = word (8 * k) ∧
      (∀ i < m, i < k → sm.getMem (word (riscvDimensionOutputBase p k + 8 * i)) = s1.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) ∧
      (∀ i < k, sm.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8)) = s1.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hkn : k ≤ 36 := by omega
  have hkk : k * k ≤ 1296 := Nat.mul_le_mul hkn hkn
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 1296 + 36) < 2 ^ 64 := by decide
  intro m hm
  induction m with
  | zero =>
    refine ⟨s1, GuardedRuns.zero _ _ _, hpc1, by simpa using hx10, hx11, hx7, ?_, ?_⟩
    · intro i hi; omega
    · intro i _; rfl
  | succ m ih =>
    obtain ⟨sm, gm, pcm, h10m, h11m, h7m, hcopy, hin⟩ := ih (by omega)
    obtain ⟨hd0, hd1, hd2⟩ := decode_copy_step m (by omega)
    obtain ⟨ha, hb, hc, hd, he, hf⟩ := h_step_perm p k m hk hkp hp (by omega)
    obtain ⟨sm1, gstep, pc1, h10_1, h11_1, h7_1, hmw, hmo⟩ :=
      run_copy_step (idx := 1 + 3 * m) (src := DIMENSION_INPUT_BASE + m * (8 * k))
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

private theorem run_tail {regs : MemoryRegions} {s : State} {src dst : Nat}
    (hpc    : s.pc = word (4096 + 4 * 106))
    (hsrc   : s.getReg .x10 = word src)
    (hdst   : s.getReg .x11 = word dst)
    (hsrc8  : word src + signExtend12 8 = word (src + 8))
    (hdstL  : word dst + signExtend12 280 = word (dst + 280))
    (hvalS  : accessValid (word (src + 8)) 8 = true)
    (hvalD  : accessValid (word (dst + 280)) 8 = true)
    (hprmS  : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprmD  : regs.permits image (word (dst + 280)).toNat 8 true = true) :
    let r := execute image 5 s (some regs)
    r.exit = .success ∧ r.cycles = 5 ∧
      r.state.getMem (word (dst + 280)) = s.getMem (word (src + 8)) ∧
      (∀ a : Word, a ≠ word (dst + 280) → r.state.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 280)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.ADDI .x10 .x0 0)
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 106 (.base (.LD .x6 .x10 8)) (by decide) hpc rfl)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 107) := by change s.pc + 4 = _; rw [hpc]; decide
  have hdst1 : s1.getReg .x11 = word dst := by simp [s1, execInstrBr, setReg_getReg_ne, hdst]
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 107 (.base (.SD .x11 .x6 280)) (by decide) pc1 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, hdst1, hdstL]; exact hprmD)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst1, hdstL, hvalD, ite_true, s2])
  have pc2 : s2.pc = word (4096 + 4 * 108) := by change s1.pc + 4 = _; rw [pc1]; decide
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 108 _ (by decide) pc2 rfl) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * 109) := by change s2.pc + 4 = _; rw [pc2]; decide
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 109 _ (by decide) pc3 rfl) rfl rfl
  have pc4 : s4.pc = word (4096 + 4 * 110) := by change s3.pc + 4 = _; rw [pc3]; decide
  have hx5 : s4.getReg .x5 = 1#64 := by
    have h1 : s4.getReg .x5 = s3.getReg .x5 := by simp [s4, execInstrBr, setReg_getReg_ne]
    rw [h1]
    have h2 : s3.getReg .x5 = s2.getReg .x0 + signExtend12 1 := by simp [s3, execInstrBr, setReg_getReg_eq]
    rw [h2]; change 0#64 + signExtend12 1 = 1#64; decide
  have hx10 : s4.getReg .x10 = 0#64 := by
    have h1 : s4.getReg .x10 = s3.getReg .x0 + signExtend12 0 := by simp [s4, execInstrBr, setReg_getReg_eq]
    rw [h1]; change 0#64 + signExtend12 0 = 0#64; decide
  have hhalt := (((g0.thenDo g1).thenDo g2).thenDo g3).halt_success
    (fetch_of_code image s4 110 _ (by decide) pc4 rfl) hx5 hx10 0
  dsimp only
  rw [show (5 : Nat) = (((1 + 1) + 1) + 1) + (0 + 1) by rfl, hhalt]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hx6 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
      dsimp only [s1, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
    have hm : s4.getMem (word (dst + 280)) = s2.getMem (word (dst + 280)) := by
      simp [s4, s3, execInstrBr]
    rw [hm]
    change (s1.setMem (s1.getReg .x11 + signExtend12 280) (s1.getReg .x6)).getMem (word (dst + 280)) = _
    rw [hdst1, hdstL, hx6]
    simp [MachineState.getMem, MachineState.setMem]
  · intro a hne
    have hm : s4.getMem a = s2.getMem a := by simp [s4, s3, execInstrBr]
    have hm1 : s1.getMem a = s.getMem a := by simp [s1, execInstrBr]
    rw [hm, ← hm1]
    change (s1.setMem (s1.getReg .x11 + signExtend12 280) (s1.getReg .x6)).getMem a = s1.getMem a
    rw [hdst1, hdstL]
    simp [MachineState.getMem, MachineState.setMem, hne]

theorem run {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 36) (basis : Basis k)
    (input : RiscvDimensionInput p basis) :
    let r := execute image 111 (riscvDimensionInitial p image basis 90976 201326585833334 1000000)
      (some (dimensionRegions p k image 90976 201326585833334 1000000))
    r.exit = .success ∧
      HermiteShortVector 201326585833334 1000000 basis (riscvDimensionOutput p k 201326585833334 1000000 r.state) ∧
      r.cycles ≤ 111 := by
  have hp_pos : 0 < p := by omega
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp_pos hp
  have ow : outputLimbs p 201326585833334 1000000 = 1 := outputLimbs_eq_one hp_pos hp
  have eb : riscvDimensionEntryBits p ≤ 25 := entryBits_le hp_pos hp
  let s0 := riscvDimensionInitial p image basis 90976 201326585833334 1000000
  let regs := dimensionRegions p k image 90976 201326585833334 1000000
  let dst := riscvDimensionOutputBase p k
  have hpc0 : s0.pc = word 4096 := rfl
  have ha0  : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have ha1  : s0.getReg .x11 = word dst := rfl
  have ha2  : s0.getReg .x12 = word k := rfl
  let s1 := execInstrBr s0 (.SLLI .x7 .x12 3)
  have g0 : GuardedRuns regs image s0 s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s0 0 _ (by decide) hpc0 rfl) rfl rfl
  have pc1 : s1.pc = word (4096 + 4 * 1) := by change s0.pc + 4 = _; rw [hpc0]; decide
  have hs1_10 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by simp [s1, execInstrBr, setReg_getReg_ne, ha0]
  have hs1_11 : s1.getReg .x11 = word dst := by simp [s1, execInstrBr, setReg_getReg_ne, ha1]
  have hs1_7  : s1.getReg .x7  = word (8 * k) := by
    have h : s1.getReg .x7 = (s0.getReg .x12) <<< (3 : Nat) := by
      simp [s1, execInstrBr, setReg_getReg_eq]
    rw [h, ha2]; exact word_shl3 k (by omega)
  have hs1_mem (a : Word) : s1.getMem a = s0.getMem a := by simp [s1, execInstrBr]
  obtain ⟨sp, gp, pcp, h10p, h11p, _, hcopy, hin⟩ :=
    run_copy_steps hk hkp hp pc1 hs1_10 hs1_11 hs1_7 35 (le_refl _)
  obtain ⟨hla, hlb, hlc, hld, hle, hlf⟩ := h_step_perm p k 35 hk hkp hp (by omega)
  have htail := run_tail (src := DIMENSION_INPUT_BASE + 35 * (8 * k)) (dst := dst)
    pcp h10p h11p hla hlb hlc hld hle hlf
  have g_pre : GuardedRuns regs image s0 sp 106 106 := g0.thenDo gp
  dsimp only at htail ⊢
  rw [show (111 : Nat) = 106 + 5 by rfl, g_pre]
  obtain ⟨hexit, hcyc, hm_last, hmo_last⟩ := htail
  simp only [Riscv.Execution.charge]
  refine ⟨hexit, ?_, by rw [hcyc]⟩
  have hdst_eq : dst = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    dsimp only [dst]; unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hkn : k ≤ 36 := by omega
  have hkk : k * k ≤ 1296 := Nat.mul_le_mul hkn hkn
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 1296 + 36) < 2 ^ 64 := by decide
  have hlimb (i : Fin k) :
      s0.getMem (word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
    have h := dimensionInitial_limb (p := p) (k := k) (by omega) hkp image basis 90976 201326585833334 1000000 i ⟨0, hk⟩ 0 (by omega)
    simp only [iw, Nat.mul_one, Nat.add_zero] at h
    have haddr : word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + 1)) := by congr 1; ring
    rw [haddr]; exact h
  have hout : riscvDimensionOutput p k 201326585833334 1000000 (execute image 5 sp (some regs)).state = fun i => basis i ⟨0, hk⟩ := by
    funext i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
    have hmem_i : (execute image 5 sp (some regs)).state.getMem (word (dst + 8 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
      by_cases hi_last : i.val = 35
      · rw [hi_last, hm_last, hin 35 (by omega), hs1_mem]
        simpa [hi_last] using hlimb i
      · have hne : word (dst + 8 * i.val) ≠ word (dst + 280) :=
          word_ne_of_lt (by omega) (by omega) (by omega)
        rw [hmo_last _ hne, hcopy i.val (by omega) i.isLt, hs1_mem]
        exact hlimb i
    have haddr : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * i.val) = word (dst + 8 * i.val) := rfl
    rw [haddr, hmem_i]
    have hfit := Nat.lt_of_lt_of_le (input.2 i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb)
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hout]
  exact short_col0_tight hk hkp hp basis input

end HermiteSVP.Unrolled36
