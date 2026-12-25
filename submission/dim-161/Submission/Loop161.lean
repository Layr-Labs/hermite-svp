import Submission.Input

namespace HermiteSVP.Loop161

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 8192

def image : Image := ⟨[0x00361393, 0xffe70313, 0x00100293, 0x02031663, 0x00853303, 0x43f35413, 0x0065b023, 0x0085b423, 0x00750533, 0x01058593, 0xfff60613, 0xfe0612e3, 0x00000513, 0x00000073, 0x00853303, 0x43f35413, 0x0065b023, 0x0085b423, 0x0085b823, 0x00750533, 0x01858593, 0xfff60613, 0xfe0610e3, 0x00000513, 0x00000073], []⟩

private abbrev word := BitVec.ofNat 64

private theorem image_code_len : image.code.length = 25 := rfl
theorem code_nonempty : 0 < image.code.length := by decide
private theorem image_byteSize : image.byteSize = 100 := rfl

private theorem inputLimbs_eq_one {p : Nat} (hp1 : 0 < p) (hp : p ≤ 161) : inputLimbs p = 1 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

private theorem ceil_log2_val : ((1828616738656963335183294 ⌈/⌉ 1000000).log2) = 60 := by
  have hceil : (1828616738656963335183294 ⌈/⌉ 1000000) = 1828616738656963336 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
  rw [hceil, Nat.log2_eq_iff (by norm_num)]
  norm_num

private theorem outputLimbs_le_p2 {p : Nat} (hp1 : 0 < p) (hp : p ≤ 160) :
    outputLimbs p 1828616738656963335183294 1000000 = 2 := by
  unfold outputLimbs
  dsimp only
  rw [ceil_log2_val]
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

private theorem outputLimbs_gt_p2 {p : Nat} (hp1 : 160 < p) (hp : p ≤ 161) :
    outputLimbs p 1828616738656963335183294 1000000 = 3 := by
  unfold outputLimbs
  dsimp only
  rw [ceil_log2_val]
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

private theorem entryBits_le {p : Nat} (hp1 : 0 < p) (hp : p ≤ 161) :
    riscvDimensionEntryBits p ≤ 57 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem layout_valid {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 161) :
    DimensionLayoutValid p k image 1692832 1828616738656963335183294 1000000 := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 161 := by omega
  have hkk : k * k ≤ 25921 := Nat.mul_le_mul hkn hkn
  have hdb : DIMENSION_INPUT_BASE + 8 * (1 + 25921 + 483) ≤ Riscv.dataBase image := by
    unfold Riscv.dataBase; change _ ≤ Riscv.MEMORY_BYTES - 8 * 0; decide
  have hwb : WORD_BITS = 64 := rfl
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [iw, image_byteSize, hwb]
  by_cases h : p ≤ 160
  · rw [outputLimbs_le_p2 hp1 h]; dsimp only; refine ⟨by decide, by omega, by omega⟩
  · rw [outputLimbs_gt_p2 (by omega) hp]; dsimp only; refine ⟨by decide, by omega, by omega⟩

theorem short_col0_tight {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 161)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 1828616738656963335183294 1000000 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨hdet, hentries⟩ := input
  have hp_pos : 0 < p := by omega
  have eb : riscvDimensionEntryBits p ≤ 57 := entryBits_le hp_pos hp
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
    have hrhs_nn : (0 : ℝ) ≤ ((1828616738656963335183294 : Nat) : ℝ) / ((1000000 : Nat) : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_pos.le]
    have hM (i : Fin k) : (basis i ⟨0, hk⟩).natAbs ≤ 144115188075855871 :=
      Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (hentries i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb))
    have hpow_ge1 : (1 : ℝ) ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) :=
      Real.one_le_rpow hdet_ge1 (by positivity)
    have hsum : ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ) ≤ 161 * (144115188075855871 : ℝ) ^ 2 := by
      have hle_k : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ ∑ _i : Fin k, (144115188075855871 : Int) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_k
      have hle_n : (k : Int) * 144115188075855871 ^ 2 ≤ 161 * 144115188075855871 ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 161 by omega)) (by positivity)
      exact_mod_cast le_trans hle_k hle_n
    have hgamma_sq : (161 : ℝ) * (144115188075855871 : ℝ) ^ 2 ≤ ((1828616738656963335183294 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have hgamma_nn : (0 : ℝ) ≤ ((1828616738656963335183294 : ℝ) / (1000000 : ℝ)) ^ 2 := by positivity
    calc ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ)
        ≤ (161 : ℝ) * (144115188075855871 : ℝ) ^ 2 := hsum
      _ ≤ ((1828616738656963335183294 : ℝ) / (1000000 : ℝ)) ^ 2 := hgamma_sq
      _ = ((1828616738656963335183294 : ℝ) / (1000000 : ℝ)) ^ 2 * 1 := (mul_one _).symm
      _ ≤ ((1828616738656963335183294 : ℝ) / (1000000 : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) :=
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

private theorem decodeSigned_three_sext (x : BitVec 64) :
    (x.toNat : Int) + (2 : Int) ^ 64 * (((BitVec.sshiftRight x 63).toNat : Int) + (2 : Int) ^ 64 * (BitVec.sshiftRight x 63).toInt) = x.toInt := by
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
    have hnat1 : ((BitVec.allOnes 64).toNat : Int) = (2 : Int) ^ 64 - 1 := by decide
    rw [hsr, hneg1, hnat1, hti]; ring

private theorem word_shl3 (k : Nat) (hk : k ≤ 161) :
    (word k) <<< (3 : Nat) = word (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; ring

private theorem permits_aligned_in_total {p k addr : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 161)
    (halign : addr % 8 = 0)
    (hlo : DIMENSION_INPUT_BASE ≤ addr)
    (hhi : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + 25921 + 483)) :
    (dimensionRegions p k image 1692832 1828616738656963335183294 1000000).permits image addr 8 false = true ∧
    (dimensionRegions p k image 1692832 1828616738656963335183294 1000000).permits image addr 8 true = true := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 161 := by omega
  have hkk : k * k ≤ 25921 := Nat.mul_le_mul hkn hkn
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hwb : WORD_BITS = 64 := rfl
  unfold MemoryRegions.permits regionContains dimensionRegions fixedSpaceBits riscvDimensionOutputBase inputBytes outputBytes
  rw [iw, image_byteSize, hwb]
  by_cases hp_low : p ≤ 160
  · rw [outputLimbs_le_p2 hp1 hp_low]; dsimp only
    by_cases h1 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1)
    · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; left; exact ⟨hlo, h1⟩)
    · by_cases h2 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * k * 2
      · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; right; exact ⟨by omega, h2⟩)
      · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; right; exact ⟨by omega, by omega⟩)
  · rw [outputLimbs_gt_p2 (by omega) hp]; dsimp only
    by_cases h1 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1)
    · constructor <;> (simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; left; exact ⟨hlo, h1⟩)
    · by_cases h2 : addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k * 1) + 8 * k * 3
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

private theorem word_ne_lt {a b : Nat} (hb : b < 2 ^ 64) (hlt : a < b) :
    word a ≠ word b :=
  word_ne_of_lt (Nat.lt_trans hlt hb) hb (Nat.ne_of_lt hlt)

private theorem setReg_getReg_ne (s : State) (rd : Reg) (v : Word) (r : Reg) (hne : r ≠ rd) :
    (s.setReg rd v).getReg r = s.getReg r := by
  dsimp [MachineState.getReg, MachineState.setReg]; cases rd <;> cases r <;> simp_all

private theorem setReg_getReg_eq (s : State) (rd : Reg) (v : Word) (hne : rd ≠ .x0) :
    (s.setReg rd v).getReg rd = v := by
  dsimp [MachineState.getReg, MachineState.setReg]; cases rd <;> simp_all

private theorem setPC_getReg (s : State) (p : Word) (r : Reg) : (s.setPC p).getReg r = s.getReg r := rfl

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
    (execInstrBr s (.SD rs1 rs2 imm)).getReg r = s.getReg r := rfl
private theorem getMem_exec_SD (s : State) (rs1 rs2 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.SD rs1 rs2 imm)).getMem a =
      if a = s.getReg rs1 + signExtend12 imm then s.getReg rs2 else s.getMem a := by
  dsimp only [execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setMem]
  by_cases h : a = s.getReg rs1 + signExtend12 imm
  · subst h; simp
  · simp [h]

private theorem getReg_exec_ADD (s : State) (rd rs1 rs2 r : Reg) (hne : r ≠ rd) :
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

private theorem getReg_exec_BNE (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> rfl
private theorem getMem_exec_BNE (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BNE rs1 rs2 imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split <;> rfl
private theorem pc_exec_BNE_true (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (h : (s.getReg rs1 != s.getReg rs2) = true) :
    (execInstrBr s (.BNE rs1 rs2 imm)).pc = s.pc + signExtend13 imm := by
  dsimp only [execInstrBr]; rw [if_pos h]; rfl
private theorem pc_exec_BNE_false (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (h : (s.getReg rs1 != s.getReg rs2) = false) :
    (execInstrBr s (.BNE rs1 rs2 imm)).pc = s.pc + 4#64 := by
  dsimp only [execInstrBr]; rw [if_neg (by simp [h])]; rfl

private theorem word_sub1 (m : Nat) (hm : 0 < m) (hm64 : m < 2 ^ 64) :
    word m + signExtend12 (BitVec.ofNat 12 4095) = word (m - 1) := by
  have hneg : signExtend12 (BitVec.ofNat 12 4095) = (-1 : Word) := by decide
  rw [hneg]
  apply BitVec.eq_of_toNat_eq
  have h1 : (word m + (-1 : Word)).toNat = (word m).toNat - 1 := by
    have := BitVec.toNat_add (word m) (-1 : Word)
    have hm1 : (word m).toNat = m := by simp only [word, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hm64
    have hmo : ((-1 : Word)).toNat = 2 ^ 64 - 1 := by decide
    rw [this, hm1, hmo]; omega
  rw [h1]
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt (by omega : m - 1 < 2 ^ 64)]

private theorem word_ne_zero (m : Nat) (hm : 0 < m) (hm64 : m < 2 ^ 64) :
    (word m != 0#64) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64] at this
  omega

private theorem run_loop2 {p k : Nat} (regs : MemoryRegions) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 161)
    (hperm : ∀ addr, addr % 8 = 0 → DIMENSION_INPUT_BASE ≤ addr →
      addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k + 3 * k) →
      regs.permits image addr 8 false = true ∧ regs.permits image addr 8 true = true) :
    ∀ rem : Nat, 0 < rem → rem ≤ k →
    ∀ s : State,
      s.pc = word (4096 + 4 * 4) →
      s.getReg .x5  = 1#64 →
      s.getReg .x7  = word (8 * k) →
      s.getReg .x10 = word (DIMENSION_INPUT_BASE + (k - rem) * (8 * k)) →
      s.getReg .x11 = word (riscvDimensionOutputBase p k + 16 * (k - rem)) →
      s.getReg .x12 = word rem →
      ∃ sf : State,
        GuardedRuns regs image s sf (8 * rem) (8 * rem) ∧
        sf.pc = word (4096 + 4 * 12) ∧
        sf.getReg .x5 = 1#64 ∧
        (∀ i, k - rem ≤ i → i < k →
          sf.getMem (word (riscvDimensionOutputBase p k + 16 * i)) = s.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8)) ∧
          sf.getMem (word (riscvDimensionOutputBase p k + 16 * i + 8)) = BitVec.sshiftRight (s.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) 63) ∧
        (∀ i < k - rem,
          sf.getMem (word (riscvDimensionOutputBase p k + 16 * i)) = s.getMem (word (riscvDimensionOutputBase p k + 16 * i)) ∧
          sf.getMem (word (riscvDimensionOutputBase p k + 16 * i + 8)) = s.getMem (word (riscvDimensionOutputBase p k + 16 * i + 8))) := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 161 := by omega
  have hkk : k * k ≤ 25921 := Nat.mul_le_mul hkn hkn
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 25921 + 483) ≤ MEMORY_BYTES := by decide
  have hmem64 : MEMORY_BYTES ≤ 2 ^ 64 := by decide
  intro rem
  induction rem with
  | zero => intro h; omega
  | succ rem' ih =>
    intro _ hrem_le s hpc hx5 hx7 hx10 hx11 hx12
    set idx_i := k - (rem' + 1) with hidx_i
    have hi_lt : idx_i < k := by omega
    have hik_kk : idx_i * k + 1 ≤ k * k := by
      calc idx_i * k + 1 ≤ idx_i * k + k := by omega
        _ = (idx_i + 1) * k := by ring
        _ ≤ k * k := Nat.mul_le_mul_right k hi_lt
    have hik : idx_i * k ≤ (160) * 161 := Nat.mul_le_mul (by omega) hkn
    have hik8 : idx_i * (8 * k) = 8 * (idx_i * k) := by ring
    let src := DIMENSION_INPUT_BASE + idx_i * (8 * k)
    let dst := riscvDimensionOutputBase p k + 16 * idx_i
    have hx10' : s.getReg .x10 = word src := hx10
    have hx11' : s.getReg .x11 = word dst := hx11
    have hlt_in : src + 8 < 2 ^ 64 := by dsimp only [src]; rw [hik8]; omega
    have hlt_d0 : dst < 2 ^ 64 := by dsimp only [dst]; rw [hdst_eq]; omega
    have hlt_d1 : dst + 8 < 2 ^ 64 := by dsimp only [dst]; rw [hdst_eq]; omega
    have hsrc8 : word src + signExtend12 8 = word (src + 8) := by
      have h8 : signExtend12 8 = word 8 := by decide
      rw [h8]; exact (BitVec.ofNat_add _ _).symm
    have hdst0 : word dst + signExtend12 0 = word dst := by
      have h0 : signExtend12 0 = 0#64 := by decide
      rw [h0]; simp
    have hdst1 : word dst + signExtend12 8 = word (dst + 8) := by
      have h8 : signExtend12 8 = word 8 := by decide
      rw [h8]; exact (BitVec.ofNat_add _ _).symm
    have hvalS : accessValid (word (src + 8)) 8 = true := accessValid_of_bounds _ (by dsimp only [src]; rw [hik8]; omega) (by dsimp only [src]; rw [hik8]; omega)
    have hval0 : accessValid (word dst) 8 = true := accessValid_of_bounds _ (by dsimp only [dst]; rw [hdst_eq]; omega) (by dsimp only [dst]; rw [hdst_eq]; omega)
    have hval1 : accessValid (word (dst + 8)) 8 = true := accessValid_of_bounds _ (by dsimp only [dst]; rw [hdst_eq]; omega) (by dsimp only [dst]; rw [hdst_eq]; omega)
    have hprmS : regs.permits image (word (src + 8)).toNat 8 false = true := by
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_in]
      have h1 : (src + 8) % 8 = 0 := by dsimp only [src]; rw [hik8]; omega
      have h2 : DIMENSION_INPUT_BASE ≤ src + 8 := by dsimp only [src]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have h3 : src + 8 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k + 3 * k) := by dsimp only [src]; rw [hik8]; omega
      exact (hperm (src + 8) h1 h2 h3).1
    have hprm0 : regs.permits image (word dst).toNat 8 true = true := by
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d0]
      have h1 : dst % 8 = 0 := by dsimp only [dst]; rw [hdst_eq]; omega
      have h2 : DIMENSION_INPUT_BASE ≤ dst := by dsimp only [dst]; rw [hdst_eq]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have h3 : dst + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k + 3 * k) := by dsimp only [dst]; rw [hdst_eq]; omega
      exact (hperm dst h1 h2 h3).2
    have hprm1 : regs.permits image (word (dst + 8)).toNat 8 true = true := by
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d1]
      have h1 : (dst + 8) % 8 = 0 := by dsimp only [dst]; rw [hdst_eq]; omega
      have h2 : DIMENSION_INPUT_BASE ≤ dst + 8 := by dsimp only [dst]; rw [hdst_eq]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have h3 : dst + 8 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k + 3 * k) := by dsimp only [dst]; rw [hdst_eq]; omega
      exact (hperm (dst + 8) h1 h2 h3).2
    let s1 := execInstrBr s  (.LD .x6 .x10 8)
    let s2 := execInstrBr s1 (.SRAI .x8 .x6 63)
    let s3 := execInstrBr s2 (.SD .x11 .x6 0)
    let s4 := execInstrBr s3 (.SD .x11 .x8 8)
    let s5 := execInstrBr s4 (.ADD .x10 .x10 .x7)
    let s6 := execInstrBr s5 (.ADDI .x11 .x11 16)
    let s7 := execInstrBr s6 (.ADDI .x12 .x12 (BitVec.ofNat 12 4095))
    let s8 := execInstrBr s7 (.BNE .x12 .x0 (BitVec.ofNat 13 (8192 - 28)))
    have g0 : GuardedRuns regs image s s1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s 4 (.base (.LD .x6 .x10 8)) (by decide) hpc rfl)
        (by simp only [instructionMemoryAllowed, memAccess, hx10', hsrc8]; exact hprmS)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx10', hsrc8, hvalS, ite_true, s1])
    have pc1 : s1.pc = word (4096 + 4 * 5) := by change s.pc + 4#64 = _; rw [hpc]; decide
    have g1 : GuardedRuns regs image s1 s2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s1 5 _ (by decide) pc1 rfl) rfl rfl
    have pc2 : s2.pc = word (4096 + 4 * 6) := by change s1.pc + 4#64 = _; rw [pc1]; decide
    have h11_2 : s2.getReg .x11 = word dst := by
      rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hx11]
    have g2 : GuardedRuns regs image s2 s3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s2 6 (.base (.SD .x11 .x6 0)) (by decide) pc2 rfl)
        (by simp only [instructionMemoryAllowed, memAccess, h11_2, hdst0]; exact hprm0)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, h11_2, hdst0, hval0, ite_true, s3])
    have pc3 : s3.pc = word (4096 + 4 * 7) := by change s2.pc + 4#64 = _; rw [pc2]; decide
    have h11_3 : s3.getReg .x11 = word dst := by rw [getReg_exec_SD, h11_2]
    have g3 : GuardedRuns regs image s3 s4 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s3 7 (.base (.SD .x11 .x8 8)) (by decide) pc3 rfl)
        (by simp only [instructionMemoryAllowed, memAccess, h11_3, hdst1]; exact hprm1)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, h11_3, hdst1, hval1, ite_true, s4])
    have pc4 : s4.pc = word (4096 + 4 * 8) := by change s3.pc + 4#64 = _; rw [pc3]; decide
    have g4 : GuardedRuns regs image s4 s5 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s4 8 _ (by decide) pc4 rfl) rfl rfl
    have pc5 : s5.pc = word (4096 + 4 * 9) := by change s4.pc + 4#64 = _; rw [pc4]; decide
    have g5 : GuardedRuns regs image s5 s6 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s5 9 _ (by decide) pc5 rfl) rfl rfl
    have pc6 : s6.pc = word (4096 + 4 * 10) := by change s5.pc + 4#64 = _; rw [pc5]; decide
    have g6 : GuardedRuns regs image s6 s7 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s6 10 _ (by decide) pc6 rfl) rfl rfl
    have pc7 : s7.pc = word (4096 + 4 * 11) := by change s6.pc + 4#64 = _; rw [pc6]; decide
    have g7 : GuardedRuns regs image s7 s8 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s7 11 _ (by decide) pc7 rfl) rfl rfl
    have gstep : GuardedRuns regs image s s8 8 8 :=
      ((((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo g7
    have hx6_1 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
      dsimp only [s1, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx10, hsrc8]
    have hx6_2 : s2.getReg .x6 = s.getMem (word (src + 8)) := by
      rw [getReg_exec_SRAI _ _ _ _ _ (by decide), hx6_1]
    have hx8_2 : s2.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
      dsimp only [s2, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx6_1]; rfl
    have hx8_3 : s3.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
      rw [getReg_exec_SD, hx8_2]
    have hm_s3 (a : Word) : s3.getMem a = if a = word dst then s.getMem (word (src + 8)) else s.getMem a := by
      rw [getMem_exec_SD, h11_2, hdst0, hx6_2, getMem_exec_SRAI, getMem_exec_LD]
    have hm_s4 (a : Word) : s4.getMem a = if a = word (dst + 8) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s3.getMem a := by
      rw [getMem_exec_SD, h11_3, hdst1, hx8_3]
    have hm_s8 (a : Word) : s8.getMem a = s4.getMem a := by
      rw [getMem_exec_BNE, getMem_exec_ADDI, getMem_exec_ADDI, getMem_exec_ADD]
    have hne01 : word dst ≠ word (dst + 8) := word_ne_of_lt hlt_d0 hlt_d1 (by omega)
    have hreg4 (r : Reg) (hr6 : r ≠ .x6) (hr8 : r ≠ .x8) : s4.getReg r = s.getReg r := by
      rw [getReg_exec_SD, getReg_exec_SD, getReg_exec_SRAI _ _ _ _ _ hr8, getReg_exec_LD _ _ _ _ _ hr6]
    have h5_8 : s8.getReg .x5 = 1#64 := by
      rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide),
          getReg_exec_ADD _ _ _ _ _ (by decide), hreg4 .x5 (by decide) (by decide), hx5]
    have h7_8 : s8.getReg .x7 = word (8 * k) := by
      rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide),
          getReg_exec_ADD _ _ _ _ _ (by decide), hreg4 .x7 (by decide) (by decide), hx7]
    have h10_5 : s5.getReg .x10 = word (src + 8 * k) := by
      dsimp only [s5, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hreg4 .x10 (by decide) (by decide), hreg4 .x7 (by decide) (by decide), hx10, hx7]
      exact (BitVec.ofNat_add _ _).symm
    have h10_8 : s8.getReg .x10 = word (DIMENSION_INPUT_BASE + (idx_i + 1) * (8 * k)) := by
      rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide), h10_5]
      exact congrArg word (by dsimp only [src]; ring)
    have h11_6 : s6.getReg .x11 = word (dst + 16) := by
      dsimp only [s6, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), getReg_exec_ADD _ _ _ _ _ (by decide), hreg4 .x11 (by decide) (by decide), hx11]
      have h16 : signExtend12 16 = word 16 := by decide
      rw [h16]; exact (BitVec.ofNat_add _ _).symm
    have h11_8 : s8.getReg .x11 = word (riscvDimensionOutputBase p k + 16 * (idx_i + 1)) := by
      rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), h11_6]
      exact congrArg word (by dsimp only [dst]; ring)
    have h12_7 : s7.getReg .x12 = word rem' := by
      dsimp only [s7, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide),
          getReg_exec_ADD _ _ _ _ _ (by decide), hreg4 .x12 (by decide) (by decide), hx12]
      exact word_sub1 (rem' + 1) (by omega) (by omega)
    have h12_8 : s8.getReg .x12 = word rem' := by rw [getReg_exec_BNE, h12_7]
    have h0_7 : s7.getReg .x0 = 0#64 := rfl
    cases rem' with
    | zero =>
      have hpc8 : s8.pc = word (4096 + 4 * 12) := by
        dsimp only [s8]
        rw [pc_exec_BNE_false _ _ _ _ (by rw [h12_7, h0_7]; decide), pc7]; decide
      refine ⟨s8, gstep, hpc8, h5_8, ?_, ?_⟩
      · intro i hi1 hi2
        have hieq : i = idx_i := by omega
        subst hieq
        rw [hm_s8, hm_s4, if_neg hne01, hm_s3, if_pos rfl, hm_s8, hm_s4, if_pos rfl]
        exact ⟨rfl, rfl⟩
      · intro i hi_lt_idx
        have hne_lo0 : word (riscvDimensionOutputBase p k + 16 * i) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_lo1 : word (riscvDimensionOutputBase p k + 16 * i) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        have hne_hi0 : word (riscvDimensionOutputBase p k + 16 * i + 8) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_hi1 : word (riscvDimensionOutputBase p k + 16 * i + 8) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        rw [hm_s8, hm_s4, if_neg hne_lo1, hm_s3, if_neg hne_lo0, hm_s8, hm_s4, if_neg hne_hi1, hm_s3, if_neg hne_hi0]
        exact ⟨rfl, rfl⟩
    | succ r'' =>
      have hpc8 : s8.pc = word (4096 + 4 * 4) := by
        dsimp only [s8]
        rw [pc_exec_BNE_true _ _ _ _ (by rw [h12_7, h0_7]; exact word_ne_zero (r'' + 1) (by omega) (by omega)), pc7]
        decide
      have hidx_next : k - (r'' + 1) = idx_i + 1 := by omega
      obtain ⟨sf, gtail, hpcf, h5f, hcopy_tail, hpres_tail⟩ :=
        ih (by omega) (by omega) s8 hpc8 h5_8 h7_8 (by rw [hidx_next]; exact h10_8) (by rw [hidx_next]; exact h11_8) h12_8
      have gtot : GuardedRuns regs image s sf (8 * (r'' + 1 + 1)) (8 * (r'' + 1 + 1)) := by
        rw [show 8 * (r'' + 1 + 1) = 8 + 8 * (r'' + 1) by omega]
        exact gstep.thenDo gtail
      refine ⟨sf, gtot, hpcf, h5f, ?_, ?_⟩
      · intro i hi1 hi2
        by_cases heq : i = idx_i
        · subst heq
          have hpr := hpres_tail idx_i (by omega)
          rw [hpr.1, hpr.2, hm_s8, hm_s4, if_neg hne01, hm_s3, if_pos rfl, hm_s8, hm_s4, if_pos rfl]
          exact ⟨rfl, rfl⟩
        · have hcp := hcopy_tail i (by omega) hi2
          have hik_i : i * k + 1 ≤ k * k := by
            have : i + 1 ≤ k := hi2
            calc i * k + 1 ≤ i * k + k := by omega
              _ = (i + 1) * k := by ring
              _ ≤ k * k := Nat.mul_le_mul_right k this
          have hik_i8 : i * (8 * k) = 8 * (i * k) := by ring
          have hne_in0 : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word dst :=
            word_ne_of_lt (by rw [hik_i8]; omega) hlt_d0 (by dsimp only [dst]; rw [hdst_eq, hik_i8]; omega)
          have hne_in1 : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word (dst + 8) :=
            word_ne_of_lt (by rw [hik_i8]; omega) hlt_d1 (by dsimp only [dst]; rw [hdst_eq, hik_i8]; omega)
          rw [hcp.1, hcp.2, hm_s8, hm_s4, if_neg hne_in1, hm_s3, if_neg hne_in0]
          exact ⟨rfl, rfl⟩
      · intro i hi_lt_idx
        have hpr := hpres_tail i (by omega)
        have hne_lo0 : word (riscvDimensionOutputBase p k + 16 * i) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_lo1 : word (riscvDimensionOutputBase p k + 16 * i) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        have hne_hi0 : word (riscvDimensionOutputBase p k + 16 * i + 8) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_hi1 : word (riscvDimensionOutputBase p k + 16 * i + 8) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        rw [hpr.1, hpr.2, hm_s8, hm_s4, if_neg hne_lo1, hm_s3, if_neg hne_lo0, hm_s8, hm_s4, if_neg hne_hi1, hm_s3, if_neg hne_hi0]
        exact ⟨rfl, rfl⟩

private theorem run_loop3 {p k : Nat} (regs : MemoryRegions) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 161)
    (hperm : ∀ addr, addr % 8 = 0 → DIMENSION_INPUT_BASE ≤ addr →
      addr + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k + 3 * k) →
      regs.permits image addr 8 false = true ∧ regs.permits image addr 8 true = true) :
    ∀ rem : Nat, 0 < rem → rem ≤ k →
    ∀ s : State,
      s.pc = word (4096 + 4 * 14) →
      s.getReg .x5  = 1#64 →
      s.getReg .x7  = word (8 * k) →
      s.getReg .x10 = word (DIMENSION_INPUT_BASE + (k - rem) * (8 * k)) →
      s.getReg .x11 = word (riscvDimensionOutputBase p k + 24 * (k - rem)) →
      s.getReg .x12 = word rem →
      ∃ sf : State,
        GuardedRuns regs image s sf (9 * rem) (9 * rem) ∧
        sf.pc = word (4096 + 4 * 23) ∧
        sf.getReg .x5 = 1#64 ∧
        (∀ i, k - rem ≤ i → i < k →
          sf.getMem (word (riscvDimensionOutputBase p k + 24 * i)) = s.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8)) ∧
          sf.getMem (word (riscvDimensionOutputBase p k + 24 * i + 8)) = BitVec.sshiftRight (s.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) 63 ∧
          sf.getMem (word (riscvDimensionOutputBase p k + 24 * i + 16)) = BitVec.sshiftRight (s.getMem (word (DIMENSION_INPUT_BASE + i * (8 * k) + 8))) 63) ∧
        (∀ i < k - rem,
          sf.getMem (word (riscvDimensionOutputBase p k + 24 * i)) = s.getMem (word (riscvDimensionOutputBase p k + 24 * i)) ∧
          sf.getMem (word (riscvDimensionOutputBase p k + 24 * i + 8)) = s.getMem (word (riscvDimensionOutputBase p k + 24 * i + 8)) ∧
          sf.getMem (word (riscvDimensionOutputBase p k + 24 * i + 16)) = s.getMem (word (riscvDimensionOutputBase p k + 24 * i + 16))) := by
  have hp1 : 0 < p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hkn : k ≤ 161 := by omega
  have hkk : k * k ≤ 25921 := Nat.mul_le_mul hkn hkn
  have hdst_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; ring
  have hbase : DIMENSION_INPUT_BASE % 8 = 0 := by decide
  have hmem_hi : DIMENSION_INPUT_BASE + 8 * (1 + 25921 + 483) ≤ MEMORY_BYTES := by decide
  have hmem64 : MEMORY_BYTES ≤ 2 ^ 64 := by decide
  intro rem
  induction rem with
  | zero => intro h; omega
  | succ rem' ih =>
    intro _ hrem_le s hpc hx5 hx7 hx10 hx11 hx12
    set idx_i := k - (rem' + 1) with hidx_i
    have hi_lt : idx_i < k := by omega
    have hik_kk : idx_i * k + 1 ≤ k * k := by
      calc idx_i * k + 1 ≤ idx_i * k + k := by omega
        _ = (idx_i + 1) * k := by ring
        _ ≤ k * k := Nat.mul_le_mul_right k hi_lt
    have hik : idx_i * k ≤ (160) * 161 := Nat.mul_le_mul (by omega) hkn
    have hik8 : idx_i * (8 * k) = 8 * (idx_i * k) := by ring
    let src := DIMENSION_INPUT_BASE + idx_i * (8 * k)
    let dst := riscvDimensionOutputBase p k + 24 * idx_i
    have hx10' : s.getReg .x10 = word src := hx10
    have hx11' : s.getReg .x11 = word dst := hx11
    have hlt_in : src + 8 < 2 ^ 64 := by dsimp only [src]; rw [hik8]; omega
    have hlt_d0 : dst < 2 ^ 64 := by dsimp only [dst]; rw [hdst_eq]; omega
    have hlt_d1 : dst + 8 < 2 ^ 64 := by dsimp only [dst]; rw [hdst_eq]; omega
    have hlt_d2 : dst + 16 < 2 ^ 64 := by dsimp only [dst]; rw [hdst_eq]; omega
    have hsrc8 : word src + signExtend12 8 = word (src + 8) := by
      have h8 : signExtend12 8 = word 8 := by decide
      rw [h8]; exact (BitVec.ofNat_add _ _).symm
    have hdst0 : word dst + signExtend12 0 = word dst := by
      have h0 : signExtend12 0 = 0#64 := by decide
      rw [h0]; simp
    have hdst1 : word dst + signExtend12 8 = word (dst + 8) := by
      have h8 : signExtend12 8 = word 8 := by decide
      rw [h8]; exact (BitVec.ofNat_add _ _).symm
    have hdst2 : word dst + signExtend12 16 = word (dst + 16) := by
      have h16 : signExtend12 16 = word 16 := by decide
      rw [h16]; exact (BitVec.ofNat_add _ _).symm
    have hvalS : accessValid (word (src + 8)) 8 = true := accessValid_of_bounds _ (by dsimp only [src]; rw [hik8]; omega) (by dsimp only [src]; rw [hik8]; omega)
    have hval0 : accessValid (word dst) 8 = true := accessValid_of_bounds _ (by dsimp only [dst]; rw [hdst_eq]; omega) (by dsimp only [dst]; rw [hdst_eq]; omega)
    have hval1 : accessValid (word (dst + 8)) 8 = true := accessValid_of_bounds _ (by dsimp only [dst]; rw [hdst_eq]; omega) (by dsimp only [dst]; rw [hdst_eq]; omega)
    have hval2 : accessValid (word (dst + 16)) 8 = true := accessValid_of_bounds _ (by dsimp only [dst]; rw [hdst_eq]; omega) (by dsimp only [dst]; rw [hdst_eq]; omega)
    have hprmS : regs.permits image (word (src + 8)).toNat 8 false = true := by
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_in]
      have h1 : (src + 8) % 8 = 0 := by dsimp only [src]; rw [hik8]; omega
      have h2 : DIMENSION_INPUT_BASE ≤ src + 8 := by dsimp only [src]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have h3 : src + 8 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k + 3 * k) := by dsimp only [src]; rw [hik8]; omega
      exact (hperm (src + 8) h1 h2 h3).1
    have hprm0 : regs.permits image (word dst).toNat 8 true = true := by
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d0]
      have h1 : dst % 8 = 0 := by dsimp only [dst]; rw [hdst_eq]; omega
      have h2 : DIMENSION_INPUT_BASE ≤ dst := by dsimp only [dst]; rw [hdst_eq]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have h3 : dst + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k + 3 * k) := by dsimp only [dst]; rw [hdst_eq]; omega
      exact (hperm dst h1 h2 h3).2
    have hprm1 : regs.permits image (word (dst + 8)).toNat 8 true = true := by
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d1]
      have h1 : (dst + 8) % 8 = 0 := by dsimp only [dst]; rw [hdst_eq]; omega
      have h2 : DIMENSION_INPUT_BASE ≤ dst + 8 := by dsimp only [dst]; rw [hdst_eq]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have h3 : dst + 8 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k + 3 * k) := by dsimp only [dst]; rw [hdst_eq]; omega
      exact (hperm (dst + 8) h1 h2 h3).2
    have hprm2 : regs.permits image (word (dst + 16)).toNat 8 true = true := by
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d2]
      have h1 : (dst + 16) % 8 = 0 := by dsimp only [dst]; rw [hdst_eq]; omega
      have h2 : DIMENSION_INPUT_BASE ≤ dst + 16 := by dsimp only [dst]; rw [hdst_eq]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have h3 : dst + 16 + 8 ≤ DIMENSION_INPUT_BASE + 8 * (1 + k * k + 3 * k) := by dsimp only [dst]; rw [hdst_eq]; omega
      exact (hperm (dst + 16) h1 h2 h3).2
    let s1 := execInstrBr s  (.LD .x6 .x10 8)
    let s2 := execInstrBr s1 (.SRAI .x8 .x6 63)
    let s3 := execInstrBr s2 (.SD .x11 .x6 0)
    let s4 := execInstrBr s3 (.SD .x11 .x8 8)
    let s5 := execInstrBr s4 (.SD .x11 .x8 16)
    let s6 := execInstrBr s5 (.ADD .x10 .x10 .x7)
    let s7 := execInstrBr s6 (.ADDI .x11 .x11 24)
    let s8 := execInstrBr s7 (.ADDI .x12 .x12 (BitVec.ofNat 12 4095))
    let s9 := execInstrBr s8 (.BNE .x12 .x0 (BitVec.ofNat 13 (8192 - 32)))
    have g0 : GuardedRuns regs image s s1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s 14 (.base (.LD .x6 .x10 8)) (by decide) hpc rfl)
        (by simp only [instructionMemoryAllowed, memAccess, hx10', hsrc8]; exact hprmS)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hx10', hsrc8, hvalS, ite_true, s1])
    have pc1 : s1.pc = word (4096 + 4 * 15) := by change s.pc + 4#64 = _; rw [hpc]; decide
    have g1 : GuardedRuns regs image s1 s2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s1 15 _ (by decide) pc1 rfl) rfl rfl
    have pc2 : s2.pc = word (4096 + 4 * 16) := by change s1.pc + 4#64 = _; rw [pc1]; decide
    have h11_2 : s2.getReg .x11 = word dst := by
      rw [getReg_exec_SRAI _ _ _ _ _ (by decide), getReg_exec_LD _ _ _ _ _ (by decide), hx11]
    have g2 : GuardedRuns regs image s2 s3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s2 16 (.base (.SD .x11 .x6 0)) (by decide) pc2 rfl)
        (by simp only [instructionMemoryAllowed, memAccess, h11_2, hdst0]; exact hprm0)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, h11_2, hdst0, hval0, ite_true, s3])
    have pc3 : s3.pc = word (4096 + 4 * 17) := by change s2.pc + 4#64 = _; rw [pc2]; decide
    have h11_3 : s3.getReg .x11 = word dst := by rw [getReg_exec_SD, h11_2]
    have g3 : GuardedRuns regs image s3 s4 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s3 17 (.base (.SD .x11 .x8 8)) (by decide) pc3 rfl)
        (by simp only [instructionMemoryAllowed, memAccess, h11_3, hdst1]; exact hprm1)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, h11_3, hdst1, hval1, ite_true, s4])
    have pc4 : s4.pc = word (4096 + 4 * 18) := by change s3.pc + 4#64 = _; rw [pc3]; decide
    have h11_4 : s4.getReg .x11 = word dst := by rw [getReg_exec_SD, h11_3]
    have g4 : GuardedRuns regs image s4 s5 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s4 18 (.base (.SD .x11 .x8 16)) (by decide) pc4 rfl)
        (by simp only [instructionMemoryAllowed, memAccess, h11_4, hdst2]; exact hprm2)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, h11_4, hdst2, hval2, ite_true, s5])
    have pc5 : s5.pc = word (4096 + 4 * 19) := by change s4.pc + 4#64 = _; rw [pc4]; decide
    have g5 : GuardedRuns regs image s5 s6 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s5 19 _ (by decide) pc5 rfl) rfl rfl
    have pc6 : s6.pc = word (4096 + 4 * 20) := by change s5.pc + 4#64 = _; rw [pc5]; decide
    have g6 : GuardedRuns regs image s6 s7 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s6 20 _ (by decide) pc6 rfl) rfl rfl
    have pc7 : s7.pc = word (4096 + 4 * 21) := by change s6.pc + 4#64 = _; rw [pc6]; decide
    have g7 : GuardedRuns regs image s7 s8 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s7 21 _ (by decide) pc7 rfl) rfl rfl
    have pc8 : s8.pc = word (4096 + 4 * 22) := by change s7.pc + 4#64 = _; rw [pc7]; decide
    have g8 : GuardedRuns regs image s8 s9 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s8 22 _ (by decide) pc8 rfl) rfl rfl
    have gstep : GuardedRuns regs image s s9 9 9 :=
      (((((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo g7).thenDo g8
    have hx6_1 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
      dsimp only [s1, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx10, hsrc8]
    have hx6_2 : s2.getReg .x6 = s.getMem (word (src + 8)) := by
      rw [getReg_exec_SRAI _ _ _ _ _ (by decide), hx6_1]
    have hx8_2 : s2.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by
      dsimp only [s2, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hx6_1]; rfl
    have hx8_3 : s3.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by rw [getReg_exec_SD, hx8_2]
    have hx8_4 : s4.getReg .x8 = BitVec.sshiftRight (s.getMem (word (src + 8))) 63 := by rw [getReg_exec_SD, hx8_3]
    have hm_s3 (a : Word) : s3.getMem a = if a = word dst then s.getMem (word (src + 8)) else s.getMem a := by
      rw [getMem_exec_SD, h11_2, hdst0, hx6_2, getMem_exec_SRAI, getMem_exec_LD]
    have hm_s4 (a : Word) : s4.getMem a = if a = word (dst + 8) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s3.getMem a := by
      rw [getMem_exec_SD, h11_3, hdst1, hx8_3]
    have hm_s5 (a : Word) : s5.getMem a = if a = word (dst + 16) then BitVec.sshiftRight (s.getMem (word (src + 8))) 63 else s4.getMem a := by
      rw [getMem_exec_SD, h11_4, hdst2, hx8_4]
    have hm_s9 (a : Word) : s9.getMem a = s5.getMem a := by
      rw [getMem_exec_BNE, getMem_exec_ADDI, getMem_exec_ADDI, getMem_exec_ADD]
    have hne01 : word dst ≠ word (dst + 8) := word_ne_of_lt hlt_d0 hlt_d1 (by omega)
    have hne02 : word dst ≠ word (dst + 16) := word_ne_of_lt hlt_d0 hlt_d2 (by omega)
    have hne12 : word (dst + 8) ≠ word (dst + 16) := word_ne_of_lt hlt_d1 hlt_d2 (by omega)
    have hreg5 (r : Reg) (hr6 : r ≠ .x6) (hr8 : r ≠ .x8) : s5.getReg r = s.getReg r := by
      rw [getReg_exec_SD, getReg_exec_SD, getReg_exec_SD, getReg_exec_SRAI _ _ _ _ _ hr8, getReg_exec_LD _ _ _ _ _ hr6]
    have h5_9 : s9.getReg .x5 = 1#64 := by
      rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide),
          getReg_exec_ADD _ _ _ _ _ (by decide), hreg5 .x5 (by decide) (by decide), hx5]
    have h7_9 : s9.getReg .x7 = word (8 * k) := by
      rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide),
          getReg_exec_ADD _ _ _ _ _ (by decide), hreg5 .x7 (by decide) (by decide), hx7]
    have h10_6 : s6.getReg .x10 = word (src + 8 * k) := by
      dsimp only [s6, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hreg5 .x10 (by decide) (by decide), hreg5 .x7 (by decide) (by decide), hx10, hx7]
      exact (BitVec.ofNat_add _ _).symm
    have h10_9 : s9.getReg .x10 = word (DIMENSION_INPUT_BASE + (idx_i + 1) * (8 * k)) := by
      rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide), h10_6]
      exact congrArg word (by dsimp only [src]; ring)
    have h11_7 : s7.getReg .x11 = word (dst + 24) := by
      dsimp only [s7, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), getReg_exec_ADD _ _ _ _ _ (by decide), getReg_exec_SD, h11_4]
      have h24 : signExtend12 24 = word 24 := by decide
      rw [h24]; exact (BitVec.ofNat_add _ _).symm
    have h11_9 : s9.getReg .x11 = word (riscvDimensionOutputBase p k + 24 * (idx_i + 1)) := by
      rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), h11_7]
      exact congrArg word (by dsimp only [dst]; ring)
    have h12_8 : s8.getReg .x12 = word rem' := by
      dsimp only [s8, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide),
          getReg_exec_ADD _ _ _ _ _ (by decide), hreg5 .x12 (by decide) (by decide), hx12]
      exact word_sub1 (rem' + 1) (by omega) (by omega)
    have h12_9 : s9.getReg .x12 = word rem' := by rw [getReg_exec_BNE, h12_8]
    have h0_8 : s8.getReg .x0 = 0#64 := rfl
    cases rem' with
    | zero =>
      have hpc9 : s9.pc = word (4096 + 4 * 23) := by
        dsimp only [s9]
        rw [pc_exec_BNE_false _ _ _ _ (by rw [h12_8, h0_8]; decide), pc8]; decide
      refine ⟨s9, gstep, hpc9, h5_9, ?_, ?_⟩
      · intro i hi1 hi2
        have hieq : i = idx_i := by omega
        subst hieq
        refine ⟨?_, ?_, ?_⟩
        · rw [hm_s9, hm_s5, if_neg hne02, hm_s4, if_neg hne01, hm_s3, if_pos rfl]
        · rw [hm_s9, hm_s5, if_neg hne12, hm_s4, if_pos rfl]
        · rw [hm_s9, hm_s5, if_pos rfl]
      · intro i hi_lt_idx
        have hne_00 : word (riscvDimensionOutputBase p k + 24 * i) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_01 : word (riscvDimensionOutputBase p k + 24 * i) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        have hne_02 : word (riscvDimensionOutputBase p k + 24 * i) ≠ word (dst + 16) := word_ne_lt hlt_d2 (by dsimp only [dst]; omega)
        have hne_10 : word (riscvDimensionOutputBase p k + 24 * i + 8) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_11 : word (riscvDimensionOutputBase p k + 24 * i + 8) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        have hne_12 : word (riscvDimensionOutputBase p k + 24 * i + 8) ≠ word (dst + 16) := word_ne_lt hlt_d2 (by dsimp only [dst]; omega)
        have hne_20 : word (riscvDimensionOutputBase p k + 24 * i + 16) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_21 : word (riscvDimensionOutputBase p k + 24 * i + 16) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        have hne_22 : word (riscvDimensionOutputBase p k + 24 * i + 16) ≠ word (dst + 16) := word_ne_lt hlt_d2 (by dsimp only [dst]; omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hm_s9, hm_s5, if_neg hne_02, hm_s4, if_neg hne_01, hm_s3, if_neg hne_00]
        · rw [hm_s9, hm_s5, if_neg hne_12, hm_s4, if_neg hne_11, hm_s3, if_neg hne_10]
        · rw [hm_s9, hm_s5, if_neg hne_22, hm_s4, if_neg hne_21, hm_s3, if_neg hne_20]
    | succ r'' =>
      have hpc9 : s9.pc = word (4096 + 4 * 14) := by
        dsimp only [s9]
        rw [pc_exec_BNE_true _ _ _ _ (by rw [h12_8, h0_8]; exact word_ne_zero (r'' + 1) (by omega) (by omega)), pc8]
        decide
      have hidx_next : k - (r'' + 1) = idx_i + 1 := by omega
      obtain ⟨sf, gtail, hpcf, h5f, hcopy_tail, hpres_tail⟩ :=
        ih (by omega) (by omega) s9 hpc9 h5_9 h7_9 (by rw [hidx_next]; exact h10_9) (by rw [hidx_next]; exact h11_9) h12_9
      have gtot : GuardedRuns regs image s sf (9 * (r'' + 1 + 1)) (9 * (r'' + 1 + 1)) := by
        rw [show 9 * (r'' + 1 + 1) = 9 + 9 * (r'' + 1) by omega]
        exact gstep.thenDo gtail
      refine ⟨sf, gtot, hpcf, h5f, ?_, ?_⟩
      · intro i hi1 hi2
        by_cases heq : i = idx_i
        · subst heq
          have hpr := hpres_tail idx_i (by omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [hpr.1, hm_s9, hm_s5, if_neg hne02, hm_s4, if_neg hne01, hm_s3, if_pos rfl]
          · rw [hpr.2.1, hm_s9, hm_s5, if_neg hne12, hm_s4, if_pos rfl]
          · rw [hpr.2.2, hm_s9, hm_s5, if_pos rfl]
        · have hcp := hcopy_tail i (by omega) hi2
          have hik_i : i * k + 1 ≤ k * k := by
            have : i + 1 ≤ k := hi2
            calc i * k + 1 ≤ i * k + k := by omega
              _ = (i + 1) * k := by ring
              _ ≤ k * k := Nat.mul_le_mul_right k this
          have hik_i8 : i * (8 * k) = 8 * (i * k) := by ring
          have hne_in0 : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word dst :=
            word_ne_of_lt (by rw [hik_i8]; omega) hlt_d0 (by dsimp only [dst]; rw [hdst_eq, hik_i8]; omega)
          have hne_in1 : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word (dst + 8) :=
            word_ne_of_lt (by rw [hik_i8]; omega) hlt_d1 (by dsimp only [dst]; rw [hdst_eq, hik_i8]; omega)
          have hne_in2 : word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word (dst + 16) :=
            word_ne_of_lt (by rw [hik_i8]; omega) hlt_d2 (by dsimp only [dst]; rw [hdst_eq, hik_i8]; omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [hcp.1, hm_s9, hm_s5, if_neg hne_in2, hm_s4, if_neg hne_in1, hm_s3, if_neg hne_in0]
          · rw [hcp.2.1, hm_s9, hm_s5, if_neg hne_in2, hm_s4, if_neg hne_in1, hm_s3, if_neg hne_in0]
          · rw [hcp.2.2, hm_s9, hm_s5, if_neg hne_in2, hm_s4, if_neg hne_in1, hm_s3, if_neg hne_in0]
      · intro i hi_lt_idx
        have hpr := hpres_tail i (by omega)
        have hne_00 : word (riscvDimensionOutputBase p k + 24 * i) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_01 : word (riscvDimensionOutputBase p k + 24 * i) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        have hne_02 : word (riscvDimensionOutputBase p k + 24 * i) ≠ word (dst + 16) := word_ne_lt hlt_d2 (by dsimp only [dst]; omega)
        have hne_10 : word (riscvDimensionOutputBase p k + 24 * i + 8) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_11 : word (riscvDimensionOutputBase p k + 24 * i + 8) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        have hne_12 : word (riscvDimensionOutputBase p k + 24 * i + 8) ≠ word (dst + 16) := word_ne_lt hlt_d2 (by dsimp only [dst]; omega)
        have hne_20 : word (riscvDimensionOutputBase p k + 24 * i + 16) ≠ word dst := word_ne_lt hlt_d0 (by dsimp only [dst]; omega)
        have hne_21 : word (riscvDimensionOutputBase p k + 24 * i + 16) ≠ word (dst + 8) := word_ne_lt hlt_d1 (by dsimp only [dst]; omega)
        have hne_22 : word (riscvDimensionOutputBase p k + 24 * i + 16) ≠ word (dst + 16) := word_ne_lt hlt_d2 (by dsimp only [dst]; omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hpr.1, hm_s9, hm_s5, if_neg hne_02, hm_s4, if_neg hne_01, hm_s3, if_neg hne_00]
        · rw [hpr.2.1, hm_s9, hm_s5, if_neg hne_12, hm_s4, if_neg hne_11, hm_s3, if_neg hne_10]
        · rw [hpr.2.2, hm_s9, hm_s5, if_neg hne_22, hm_s4, if_neg hne_21, hm_s3, if_neg hne_20]

theorem run {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 161) (basis : Basis k)
    (input : RiscvDimensionInput p basis) :
    let r := execute image 1455 (riscvDimensionInitial p image basis 1692832 1828616738656963335183294 1000000)
      (some (dimensionRegions p k image 1692832 1828616738656963335183294 1000000))
    r.exit = .success ∧
      HermiteShortVector 1828616738656963335183294 1000000 basis (riscvDimensionOutput p k 1828616738656963335183294 1000000 r.state) ∧
      r.cycles ≤ 1455 := by
  have hp_pos : 0 < p := by omega
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp_pos hp
  have eb : riscvDimensionEntryBits p ≤ 57 := entryBits_le hp_pos hp
  let s0 := riscvDimensionInitial p image basis 1692832 1828616738656963335183294 1000000
  let regs := dimensionRegions p k image 1692832 1828616738656963335183294 1000000
  let dst := riscvDimensionOutputBase p k
  have hkn : k ≤ 161 := by omega
  have hlimb (i : Fin k) :
      s0.getMem (word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
    have h := dimensionInitial_limb (p := p) (k := k) (by omega) hkp image basis 1692832 1828616738656963335183294 1000000 i ⟨0, hk⟩ 0 (by omega)
    simp only [iw, Nat.mul_one, Nat.add_zero] at h
    have haddr : word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + 1)) := by congr 1; ring
    rw [haddr]; exact h
  let s1 := execInstrBr s0 (.SLLI .x7 .x12 3)
  let s2 := execInstrBr s1 (.ADDI .x6 .x14 (BitVec.ofNat 12 4094))
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.BNE .x6 .x0 (BitVec.ofNat 13 44))
  have g0 : GuardedRuns regs image s0 s1 1 1 := GuardedRuns.ordinary (fetch_of_code image s0 0 _ (by decide) rfl rfl) rfl rfl
  have pc1 : s1.pc = word (4096 + 4 * 1) := by decide
  have g1 : GuardedRuns regs image s1 s2 1 1 := GuardedRuns.ordinary (fetch_of_code image s1 1 _ (by decide) pc1 rfl) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * 2) := by change s1.pc + 4#64 = _; rw [pc1]; decide
  have g2 : GuardedRuns regs image s2 s3 1 1 := GuardedRuns.ordinary (fetch_of_code image s2 2 _ (by decide) pc2 rfl) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * 3) := by change s2.pc + 4#64 = _; rw [pc2]; decide
  have g3 : GuardedRuns regs image s3 s4 1 1 := GuardedRuns.ordinary (fetch_of_code image s3 3 _ (by decide) pc3 rfl) rfl rfl
  have gpre : GuardedRuns regs image s0 s4 4 4 := ((g0.thenDo g1).thenDo g2).thenDo g3
  have h5_4 : s4.getReg .x5 = 1#64 := by
    rw [getReg_exec_BNE]; dsimp only [s3, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
  have h7_4 : s4.getReg .x7 = word (8 * k) := by
    rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide)]
    dsimp only [s1, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]
    exact word_shl3 k hkn
  have h10_4 : s4.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SLLI _ _ _ _ _ (by decide)]; rfl
  have h11_4 : s4.getReg .x11 = word dst := by
    rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SLLI _ _ _ _ _ (by decide)]; rfl
  have h12_4 : s4.getReg .x12 = word k := by
    rw [getReg_exec_BNE, getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_ADDI _ _ _ _ _ (by decide), getReg_exec_SLLI _ _ _ _ _ (by decide)]; rfl
  have hmem4 (a : Word) : s4.getMem a = s0.getMem a := by
    rw [getMem_exec_BNE, getMem_exec_ADDI, getMem_exec_ADDI, getMem_exec_SLLI]
  have h6_3 : s3.getReg .x6 = word (outputLimbs p 1828616738656963335183294 1000000) + signExtend12 (BitVec.ofNat 12 4094) := by
    rw [getReg_exec_ADDI _ _ _ _ _ (by decide)]
    dsimp only [s2, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), getReg_exec_SLLI _ _ _ _ _ (by decide)]; rfl
  by_cases hp_low : p ≤ 160
  · have ow : outputLimbs p 1828616738656963335183294 1000000 = 2 := outputLimbs_le_p2 hp_pos hp_low
    have hpc4 : s4.pc = word (4096 + 4 * 4) := by
      dsimp only [s4]
      rw [pc_exec_BNE_false _ _ _ _ (by rw [h6_3, ow]; decide), pc3]; decide
    obtain ⟨sf, gloop, hpcf, h5f, hcopy, _⟩ :=
      run_loop2 regs hk hkp hp (fun _ h1 h2 h3 => permits_aligned_in_total hk hkp hp h1 h2 h3) k hk (le_refl k) s4 hpc4 h5_4 h7_4 (by simpa using h10_4) (by simpa using h11_4) h12_4
    let se := execInstrBr sf (.ADDI .x10 .x0 0)
    have ge0 : GuardedRuns regs image sf se 1 1 := GuardedRuns.ordinary (fetch_of_code image sf 12 _ (by decide) hpcf rfl) rfl rfl
    have pce : se.pc = word (4096 + 4 * 13) := by change sf.pc + 4#64 = _; rw [hpcf]; decide
    have h5e : se.getReg .x5 = 1#64 := by rw [getReg_exec_ADDI _ _ _ _ _ (by decide), h5f]
    have h10e : se.getReg .x10 = 0#64 := by dsimp only [se, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
    have gtot : GuardedRuns regs image s0 se (4 + 8 * k + 1) (4 + 8 * k + 1) := (gpre.thenDo gloop).thenDo ge0
    have hrem : 1455 = (4 + 8 * k + 1) + ((1455 - (4 + 8 * k + 1) - 1) + 1) := by omega
    have hhalt := gtot.halt_success (fetch_of_code image se 13 _ (by decide) pce rfl) h5e h10e (1455 - (4 + 8 * k + 1) - 1)
    dsimp only
    rw [hrem, hhalt]
    refine ⟨rfl, ?_, by omega⟩
    have hout : riscvDimensionOutput p k 1828616738656963335183294 1000000 se = fun i => basis i ⟨0, hk⟩ := by
      funext i
      simp only [riscvDimensionOutput, ow, decodeSigned, Nat.add_zero]
      have hcp := hcopy i.val (by omega) i.isLt
      have ha0 : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 2)) = word (dst + 16 * i.val) := congrArg word (by dsimp only [dst]; ring)
      have ha1 : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 2 + 1)) = word (dst + 16 * i.val + 8) := congrArg word (by dsimp only [dst]; ring)
      have hm0 : se.getMem (word (dst + 16 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
        rw [getMem_exec_ADDI, hcp.1, hmem4]; exact hlimb i
      have hm1 : se.getMem (word (dst + 16 * i.val + 8)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 0) 63 := by
        rw [getMem_exec_ADDI, hcp.2, hmem4]; exact congrArg (fun v => BitVec.sshiftRight v 63) (hlimb i)
      rw [ha0, ha1, hm0, hm1, decodeSigned_two_sext]
      have hfit := Nat.lt_of_lt_of_le (input.2 i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb)
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [hout]
    exact short_col0_tight hk hkp hp basis input
  · have ow : outputLimbs p 1828616738656963335183294 1000000 = 3 := outputLimbs_gt_p2 (by omega) hp
    have hpc4 : s4.pc = word (4096 + 4 * 14) := by
      dsimp only [s4]
      rw [pc_exec_BNE_true _ _ _ _ (by rw [h6_3, ow]; decide), pc3]; decide
    obtain ⟨sf, gloop, hpcf, h5f, hcopy, _⟩ :=
      run_loop3 regs hk hkp hp (fun _ h1 h2 h3 => permits_aligned_in_total hk hkp hp h1 h2 h3) k hk (le_refl k) s4 hpc4 h5_4 h7_4 (by simpa using h10_4) (by simpa using h11_4) h12_4
    let se := execInstrBr sf (.ADDI .x10 .x0 0)
    have ge0 : GuardedRuns regs image sf se 1 1 := GuardedRuns.ordinary (fetch_of_code image sf 23 _ (by decide) hpcf rfl) rfl rfl
    have pce : se.pc = word (4096 + 4 * 24) := by change sf.pc + 4#64 = _; rw [hpcf]; decide
    have h5e : se.getReg .x5 = 1#64 := by rw [getReg_exec_ADDI _ _ _ _ _ (by decide), h5f]
    have h10e : se.getReg .x10 = 0#64 := by dsimp only [se, execInstrBr]; rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide)]; rfl
    have gtot : GuardedRuns regs image s0 se (4 + 9 * k + 1) (4 + 9 * k + 1) := (gpre.thenDo gloop).thenDo ge0
    have hrem : 1455 = (4 + 9 * k + 1) + ((1455 - (4 + 9 * k + 1) - 1) + 1) := by omega
    have hhalt := gtot.halt_success (fetch_of_code image se 24 _ (by decide) pce rfl) h5e h10e (1455 - (4 + 9 * k + 1) - 1)
    dsimp only
    rw [hrem, hhalt]
    refine ⟨rfl, ?_, by omega⟩
    have hout : riscvDimensionOutput p k 1828616738656963335183294 1000000 se = fun i => basis i ⟨0, hk⟩ := by
      funext i
      simp only [riscvDimensionOutput, ow, decodeSigned, Nat.add_zero]
      have hcp := hcopy i.val (by omega) i.isLt
      have ha0 : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 3)) = word (dst + 24 * i.val) := congrArg word (by dsimp only [dst]; ring)
      have ha1 : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 3 + 1)) = word (dst + 24 * i.val + 8) := congrArg word (by dsimp only [dst]; ring)
      have ha2 : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * 3 + 2)) = word (dst + 24 * i.val + 16) := congrArg word (by dsimp only [dst]; ring)
      have hm0 : se.getMem (word (dst + 24 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
        rw [getMem_exec_ADDI, hcp.1, hmem4]; exact hlimb i
      have hm1 : se.getMem (word (dst + 24 * i.val + 8)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 0) 63 := by
        rw [getMem_exec_ADDI, hcp.2.1, hmem4]; exact congrArg (fun v => BitVec.sshiftRight v 63) (hlimb i)
      have hm2 : se.getMem (word (dst + 24 * i.val + 16)) = BitVec.sshiftRight (signedLimb (basis i ⟨0, hk⟩) 0) 63 := by
        rw [getMem_exec_ADDI, hcp.2.2, hmem4]; exact congrArg (fun v => BitVec.sshiftRight v 63) (hlimb i)
      rw [ha0, ha1, ha2, hm0, hm1, hm2, decodeSigned_three_sext]
      have hfit := Nat.lt_of_lt_of_le (input.2 i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb)
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [hout]
    exact short_col0_tight hk hkp hp basis input

end HermiteSVP.Loop161
