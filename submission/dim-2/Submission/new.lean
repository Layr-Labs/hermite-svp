import Submission.Input
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
namespace HermiteSVP.DetOrCol

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 21-instruction (84-byte) deterministic RV64IM program for dim-2.
For k = 1, outputs (a).
For k = 2, computes det = a*d - b*c; if |det| <= 185362, outputs (0, det),
otherwise outputs the first column (a, c).
Achieves W = 23, S = 3232, gamma = 430537 / 1000 (≈ 2^8.749993). -/
def image : Image := ⟨[
  0x00853283, -- 0x1000: ld   x5, 8(x10)       (t0 = a)
  0xfff60313, -- 0x1004: addi x6, x12, -1     (t1 = k - 1)
  0x02030e63, -- 0x1008: beq  x6, x0, +60     (-> 0x1044)
  0x01053383, -- 0x100c: ld   x7, 16(x10)     (t2 = b)
  0x01853e03, -- 0x1010: ld   x28, 24(x10)    (t3 = c)
  0x02053e83, -- 0x1014: ld   x29, 32(x10)    (t4 = d)
  0x03d28f33, -- 0x1018: mul  x30, x5, x29    (t5 = a * d)
  0x03c38fb3, -- 0x101c: mul  x31, x7, x28    (t6 = b * c)
  0x41ff0f33, -- 0x1020: sub  x30, x30, x31   (t5 = det)
  0x0002dfb7, -- 0x1024: lui  x31, 45         (t6 = 184320)
  0x412f8f93, -- 0x1028: addi x31, x31, 1042  (t6 = 185362)
  0x01ff0eb3, -- 0x102c: add  x29, x30, x31   (t4 = det + 185362)
  0x001f9f93, -- 0x1030: slli x31, x31, 1     (t6 = 370724)
  0x01dfe663, -- 0x1034: bltu x31, x29, +12   (-> 0x1040)
  0x00000293, -- 0x1038: addi x5, x0, 0       (t0 = 0)
  0x000f0e13, -- 0x103c: addi x28, x30, 0     (t3 = det)
  0x01c5b423, -- 0x1040: sd   x28, 8(x11)     (output[1] = t3)
  0x0055b023, -- 0x1044: sd   x5, 0(x11)      (output[0] = t0)
  0x00100293, -- 0x1048: addi x5, x0, 1       (ECALL halt)
  0x00000513, -- 0x104c: addi x10, x0, 0      (exit code 0)
  0x00000073  -- 0x1050: ecall
], []⟩

private abbrev word := BitVec.ofNat 64

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem entry_bits_le2 {p : Nat} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    riscvDimensionEntryBits p = 17 := by
  interval_cases p <;> rfl

private theorem input_limbs_le2 {p : Nat} (hp2 : p ≤ 2) :
    inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem output_limbs_le2 {p : Nat} (hp2 : p ≤ 2) :
    outputLimbs p 430537 1000 = 1 := by
  interval_cases p <;> decide

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem getReg_setReg_ne (s : State) (r1 r2 : Reg) (v : Word) (h : r1 ≠ r2) :
    (s.setReg r1 v).getReg r2 = s.getReg r2 := by
  cases r1 <;> cases r2 <;> simp_all [MachineState.getReg, MachineState.setReg]

private theorem getReg_setPC (s : State) (pc : Word) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := rfl

private theorem getReg_setReg_eq (s : State) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by
  cases r <;> simp_all [MachineState.getReg, MachineState.setReg]

private theorem getMem_setReg (s : State) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by
  cases r <;> rfl

private theorem getMem_setPC (s : State) (pc a : Word) :
    (s.setPC pc).getMem a = s.getMem a := rfl

private theorem getReg_setMem (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl
  
private theorem permits_input {p k S offset : Nat} (hk : k ≤ p) (hp : p ≤ 2)
    (hoff : offset + 8 ≤ inputBytes p k) :
    (dimensionRegions p k image S 430537 1000).permits image
      (word (DIMENSION_INPUT_BASE + offset)).toNat 8 false = true := by
  have iw := input_limbs_le2 hp
  have hk2 : k ≤ 2 := by omega
  have hbytes : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have hsq : k * k ≤ 4 := by interval_cases k <;> decide
  have hoff' : offset + 8 ≤ 8 * (1 + k * k) := by rw [← hbytes]; exact hoff
  have haddr : DIMENSION_INPUT_BASE + offset < 2 ^ 64 := by
    unfold DIMENSION_INPUT_BASE; omega
  have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
      (DIMENSION_INPUT_BASE + offset) 8 = true := by
    simp [regionContains]; omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
  simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem permits_output {p k S offset : Nat} (hk : k ≤ p) (hp : p ≤ 2)
    (hoff : offset + 8 ≤ outputBytes p k 430537 1000) :
    (dimensionRegions p k image S 430537 1000).permits image
      (word (riscvDimensionOutputBase p k + offset)).toNat 8 true = true := by
  have iw := input_limbs_le2 hp
  have ow := output_limbs_le2 hp
  have hk2 : k ≤ 2 := by omega
  have hin : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have hout : outputBytes p k 430537 1000 = 8 * k := by simp [outputBytes, ow]
  have hsq : k * k ≤ 4 := by interval_cases k <;> decide
  have hoff' : offset + 8 ≤ 8 * k := by rw [← hout]; exact hoff
  have haddr : riscvDimensionOutputBase p k + offset < 2 ^ 64 := by
    unfold riscvDimensionOutputBase; rw [hin]; unfold DIMENSION_INPUT_BASE; omega
  have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k 430537 1000)
      (riscvDimensionOutputBase p k + offset) 8 = true := by
    simp [regionContains]; omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
  simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem initial_entry {p k S : Nat} (basis : Basis k)
    (hk : k ≤ p) (hp : p ≤ 2) (i j : Fin k) :
    (riscvDimensionInitial p image basis S 430537 1000).getMem
      (word (DIMENSION_INPUT_BASE + 8 * (1 + (k * i.val + j.val)))) =
        BitVec.ofInt 64 (basis i j) := by
  have iw := input_limbs_le2 hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hk image basis S 430537 1000 i j 0 (by omega)
  simpa only [iw, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb] using limb

private theorem int_toInt_ofInt_17 {x : Int} (hx : x.natAbs < 131072) :
    (BitVec.ofInt 64 x).toInt = x := by
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

private theorem det_bounds_int {a b c d : Int}
    (ha : a.natAbs < 131072) (hb : b.natAbs < 131072)
    (hc : c.natAbs < 131072) (hd : d.natAbs < 131072) :
    (-2 ^ 62 : Int) ≤ a * d - b * c ∧ a * d - b * c < (2 ^ 62 : Int) := by
  have ha' : -(131071 : Int) ≤ a ∧ a ≤ 131071 := by omega
  have hb' : -(131071 : Int) ≤ b ∧ b ≤ 131071 := by omega
  have hc' : -(131071 : Int) ≤ c ∧ c ≤ 131071 := by omega
  have hd' : -(131071 : Int) ≤ d ∧ d ≤ 131071 := by omega
  constructor <;> nlinarith

private theorem toInt_det_eq (a b c d : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 d - BitVec.ofInt 64 b * BitVec.ofInt 64 c =
      BitVec.ofInt 64 (a * d - b * c) := by
  rw [← BitVec.ofInt_mul, ← BitVec.ofInt_mul]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

private theorem unsigned_check_iff {det : Int} (hlo : (-2 ^ 62 : Int) ≤ det) (hhi : det < (2 ^ 62 : Int)) :
    (BitVec.ofInt 64 det + BitVec.ofNat 64 185362).toNat > 370724 ↔ det.natAbs > 185362 := by
  have heq : BitVec.ofInt 64 det + BitVec.ofNat 64 185362 = BitVec.ofInt 64 (det + 185362) := by
    rw [show BitVec.ofNat 64 185362 = BitVec.ofInt 64 185362 from rfl, ← BitVec.ofInt_add]
  rw [heq, BitVec.toNat_ofInt]
  omega

private theorem short_k1 (basis : Basis 1) (p : Nat) (h1p : 1 ≤ p) (hp2 : p ≤ 2)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector 430537 1000 basis (fun _ => basis 0 0) := by
  obtain ⟨hdet, _⟩ := input
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have h0 : basis 0 0 = 0 := congrFun hz 0
    exact hdet (by simp [Matrix.det_fin_one, h0])
  · refine ⟨fun _ => 1, fun i => ?_⟩
    fin_cases i; simp
  · have hdet_eq : |((basis.det : Int) : ℝ)| = |((basis 0 0 : Int) : ℝ)| := by
      simp [Matrix.det_fin_one]
    have hsq : (squaredNorm (fun _ : Fin 1 => basis 0 0) : ℝ) = ((basis 0 0 : Int) : ℝ) ^ 2 := by
      simp [squaredNorm]
    have hlen : Real.sqrt (squaredNorm (fun _ : Fin 1 => basis 0 0) : ℝ) = |((basis 0 0 : Int) : ℝ)| := by
      rw [hsq, Real.sqrt_sq_eq_abs]
    unfold HermiteLengthBound
    rw [hlen, hdet_eq]
    simp only [Nat.cast_one, inv_one, Real.rpow_one]
    have hnn : 0 ≤ |((basis 0 0 : Int) : ℝ)| := abs_nonneg _
    nlinarith

private theorem short_k2_det (basis : Basis 2) (p : Nat) (h2p : 2 ≤ p) (hp2 : p ≤ 2)
    (input : RiscvDimensionInput p basis)
    (hsmall : basis.det.natAbs ≤ 185362) :
    HermiteShortVector 430537 1000 basis ![0, basis.det] := by
  obtain ⟨hdet, _⟩ := input
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    exact hdet (congrFun hz 1)
  · refine ⟨![-basis 0 1, basis 0 0], fun i => ?_⟩
    fin_cases i <;> simp [Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
  · have hsq : (squaredNorm ![0, basis.det] : ℝ) = ((basis.det : Int) : ℝ) ^ 2 := by
      simp [squaredNorm, Fin.sum_univ_two]
    have hlen : Real.sqrt (squaredNorm ![0, basis.det] : ℝ) = |((basis.det : Int) : ℝ)| := by
      rw [hsq, Real.sqrt_sq_eq_abs]
    have hd_pos : (0 : ℝ) < |((basis.det : Int) : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
    have hd_le : |((basis.det : Int) : ℝ)| ≤ 185362 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hsmall
    unfold HermiteLengthBound
    rw [hlen]
    norm_num only [Nat.cast_ofNat]
    rw [← Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt |((basis.det : Int) : ℝ)| ≤ (430537 : ℝ) / 1000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg |((basis.det : Int) : ℝ)|)
    rwa [Real.mul_self_sqrt hd_pos.le] at hmul

private theorem short_k2_col (basis : Basis 2) (p : Nat) (h2p : 2 ≤ p) (hp2 : p ≤ 2)
    (input : RiscvDimensionInput p basis)
    (hlarge : 185362 < basis.det.natAbs) :
    HermiteShortVector 430537 1000 basis ![basis 0 0, basis 1 0] := by
  obtain ⟨hdet, entries⟩ := input
  rw [entry_bits_le2 (by omega) hp2] at entries
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have h0 : basis 0 0 = 0 := congrFun hz 0
    have h1 : basis 1 0 = 0 := congrFun hz 1
    exact hdet (by simp [Matrix.det_fin_two, h0, h1])
  · refine ⟨![1, 0], fun i => ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_two]
  · have ea : (basis 0 0) ^ 2 ≤ (131071 : Int) ^ 2 := by
      have habs : (basis 0 0).natAbs < 131072 := entries 0 0
      have hi : |basis 0 0| ≤ (131071 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast (show (basis 0 0).natAbs ≤ 131071 by omega)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have ec : (basis 1 0) ^ 2 ≤ (131071 : Int) ^ 2 := by
      have habs : (basis 1 0).natAbs < 131072 := entries 1 0
      have hi : |basis 1 0| ≤ (131071 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast (show (basis 1 0).natAbs ≤ 131071 by omega)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hsq_int : squaredNorm ![basis 0 0, basis 1 0] ≤ 2 * (131071 : Int) ^ 2 := by
      simp [squaredNorm, Fin.sum_univ_two]; omega
    have hd_ge : (185363 : ℝ) ≤ |((basis.det : Int) : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast (show 185363 ≤ basis.det.natAbs by omega)
    have hsq_bound : (squaredNorm ![basis 0 0, basis 1 0] : ℝ) ≤
        ((430537 : ℝ) / 1000) ^ 2 * |((basis.det : Int) : ℝ)| := by
      have h1 : (squaredNorm ![basis 0 0, basis 1 0] : ℝ) ≤ 2 * (131071 : ℝ) ^ 2 := by
        exact_mod_cast hsq_int
      nlinarith
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat]
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact hsq_bound

private theorem execute_k1 {regions : MemoryRegions} {W : Nat} (s0 : State) (dstBase : Nat) (wa : Word)
    (enough : 7 ≤ W)
    (hpc0 : s0.pc = 0x1000)
    (hsrc : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (hdst : s0.getReg .x11 = word dstBase)
    (hkreg : s0.getReg .x12 = 1#64)
    (hload_perm : regions.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true)
    (hstore_perm : regions.permits image (word dstBase).toNat 8 true = true)
    (hstore_acc : accessValid (word dstBase) 8 = true)
    (hval_a : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = wa) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      result.state.getMem (word dstBase) = wa ∧
      result.cycles = 7 := by
  have src0 : s0.getReg .x10 + 8 = word (DIMENSION_INPUT_BASE + 8) := by
    rw [hsrc]; change word DIMENSION_INPUT_BASE + word 8 = _; rw [← BitVec.ofNat_add]
  have loadOK : accessValid (s0.getReg .x10 + 8) 8 = true := by
    rw [src0]; apply access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega)
    unfold DIMENSION_INPUT_BASE; omega
  let s1 := execInstrBr s0 (.LD .x5 .x10 8)
  let s2 := execInstrBr s1 (.ADDI .x6 .x12 (-1))
  let s3 := execInstrBr s2 (.BEQ .x6 .x0 60)
  let s4 := execInstrBr s3 (.SD .x11 .x5 0)
  let s5 := execInstrBr s4 (.ADDI .x5 .x0 1)
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc0]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have h6eq : s2.getReg .x6 = 0#64 := by
    change s0.getReg .x12 + signExtend12 (-1) = 0#64; rw [hkreg]; rfl
  have hpc3 : s3.pc = 0x1044 := by
    simp [s3, execInstrBr, h6eq, MachineState.setPC, hpc2, show s2.getReg .x0 = 0#64 from rfl, signExtend13]
  have hpc4 : s4.pc = 0x1048 := by change s3.pc + 4 = _; rw [hpc3]; rfl
  have hpc5 : s5.pc = 0x104c := by change s4.pc + 4 = _; rw [hpc4]; rfl
  have hpc6 : s6.pc = 0x1050 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have hs3_reg (r : Reg) : s3.getReg r = s2.getReg r := by
    dsimp [s3, execInstrBr]; split <;> simp
  have hs3_mem (m : Word) : s3.getMem m = s2.getMem m := by
    dsimp [s3, execInstrBr]; split <;> simp
  have hs3_x11 : s3.getReg .x11 = word dstBase := (hs3_reg .x11).trans hdst
  have hs3_x5 : s3.getReg .x5 = wa := by
    rw [hs3_reg .x5]; change s0.getMem (s0.getReg .x10 + 8) = wa; rw [src0, hval_a]
  have r1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x5 .x10 8)) (by decide) hpc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8).toNat 8 false = true
      rw [src0]; exact hload_perm
    change (if accessValid (s0.getReg .x10 + 8) 8 then some s1 else none) = _; rw [loadOK]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.ADDI .x6 .x12 (-1))) (by decide) hpc1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BEQ .x6 .x0 60)) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 17 (.base (.SD .x11 .x5 0)) (by decide) hpc3 rfl)
    · change regions.permits image (s3.getReg .x11 + 0#64).toNat 8 true = true
      rw [hs3_x11, BitVec.add_zero]; exact hstore_perm
    change (if accessValid (s3.getReg .x11 + 0#64) 8 then some s4 else none) = _
    rw [hs3_x11, BitVec.add_zero, hstore_acc]; rfl
  have r5 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 18 (.base (.ADDI .x5 .x0 1)) (by decide) hpc4 rfl) rfl rfl
  have r6 : GuardedRuns regions image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 19 (.base (.ADDI .x10 .x0 0)) (by decide) hpc5 rfl) rfl rfl
  have steps := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
  have halted := steps.halt_success (fetch_of_code image s6 20 (.base .ECALL) (by decide) hpc6 rfl)
    rfl rfl (W - 7)
  dsimp only
  rw [show W = (1 + 1 + 1 + 1 + 1 + 1) + (W - 7 + 1) by omega, halted]
  refine ⟨rfl, ?_, rfl⟩
  have h64 : s6.getMem (word dstBase) = s4.getMem (word dstBase) := by simp [s6, s5, execInstrBr]
  rw [h64]
  have h4 : s4.getMem (word dstBase) = (s3.setMem (s3.getReg .x11 + 0#64) (s3.getReg .x5)).getMem (word dstBase) := by
    simp [s4, execInstrBr, signExtend12]
  rw [h4]
  rw [hs3_x11, BitVec.add_zero, readMem_writeMem, if_pos rfl, hs3_x5]

private theorem execute_k2 {regions : MemoryRegions} {W : Nat} (s0 : State) (dstBase : Nat)
    (a b c d : Int) (enough : 23 ≤ W)
    (ha : a.natAbs < 131072) (hb : b.natAbs < 131072)
    (hc : c.natAbs < 131072) (hd : d.natAbs < 131072)
    (hpc0 : s0.pc = 0x1000)
    (hsrc : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (hdst : s0.getReg .x11 = word dstBase)
    (hkreg : s0.getReg .x12 = 2#64)
    (hload_perm : ∀ off, off + 8 ≤ 40 → off % 8 = 0 →
      regions.permits image (word (DIMENSION_INPUT_BASE + off)).toNat 8 false = true)
    (hstore_perm : ∀ off, off + 8 ≤ 16 → off % 8 = 0 →
      regions.permits image (word (dstBase + off)).toNat 8 true = true)
    (hstore_acc : ∀ off, off + 8 ≤ 16 → off % 8 = 0 →
      accessValid (word (dstBase + off)) 8 = true)
    (hdst_ne : word dstBase ≠ word (dstBase + 8))
    (hval_a : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = BitVec.ofInt 64 a)
    (hval_b : s0.getMem (word (DIMENSION_INPUT_BASE + 16)) = BitVec.ofInt 64 b)
    (hval_c : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = BitVec.ofInt 64 c)
    (hval_d : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = BitVec.ofInt 64 d) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      result.cycles ≤ W ∧
      (if (a * d - b * c).natAbs > 185362 then
        result.state.getMem (word dstBase) = BitVec.ofInt 64 a ∧
        result.state.getMem (word (dstBase + 8)) = BitVec.ofInt 64 c
      else
        result.state.getMem (word dstBase) = 0#64 ∧
        result.state.getMem (word (dstBase + 8)) = BitVec.ofInt 64 (a * d - b * c)) := by
  have off_eq (k : Nat) : s0.getReg .x10 + BitVec.ofNat 64 k = word (DIMENSION_INPUT_BASE + k) := by
    rw [hsrc]; change word DIMENSION_INPUT_BASE + word k = _; rw [← BitVec.ofNat_add]
  have dst8_eq : s0.getReg .x11 + 8#64 = word (dstBase + 8) := by
    rw [hdst]; change word dstBase + word 8 = _; rw [← BitVec.ofNat_add]
  have acc_in (off : Nat) (ho : off + 8 ≤ 40) (hal : off % 8 = 0) :
      accessValid (word (DIMENSION_INPUT_BASE + off)) 8 = true :=
    access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)

  let s1 := execInstrBr s0 (.LD .x5 .x10 8)
  let s2 := execInstrBr s1 (.ADDI .x6 .x12 (-1))
  let s3 := execInstrBr s2 (.BEQ .x6 .x0 60)
  let s4 := execInstrBr s3 (.LD .x7 .x10 16)
  let s5 := execInstrBr s4 (.LD .x28 .x10 24)
  let s6 := execInstrBr s5 (.LD .x29 .x10 32)
  let s7 := execInstrBr s6 (.MUL .x30 .x5 .x29)
  let s8 := execInstrBr s7 (.MUL .x31 .x7 .x28)
  let s9 := execInstrBr s8 (.SUB .x30 .x30 .x31)
  let s10 := execInstrBr s9 (.LUI .x31 45)
  let s11 := execInstrBr s10 (.ADDI .x31 .x31 1042)
  let s12 := execInstrBr s11 (.ADD .x29 .x30 .x31)
  let s13 := execInstrBr s12 (.SLLI .x31 .x31 1)
  let s14 := execInstrBr s13 (.BLTU .x31 .x29 12)

  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc0]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have h6ne : s2.getReg .x6 ≠ 0#64 := by
    change s0.getReg .x12 + signExtend12 (-1) ≠ 0#64; rw [hkreg]; decide
  have hpc3 : s3.pc = 0x100c := by
    simp [s3, execInstrBr, h6ne, MachineState.setPC, hpc2, show s2.getReg .x0 = 0#64 from rfl]
  have hpc4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [hpc3]; rfl
  have hpc5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [hpc4]; rfl
  have hpc6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have hpc7 : s7.pc = 0x101c := by change s6.pc + 4 = _; rw [hpc6]; rfl
  have hpc8 : s8.pc = 0x1020 := by change s7.pc + 4 = _; rw [hpc7]; rfl
  have hpc9 : s9.pc = 0x1024 := by change s8.pc + 4 = _; rw [hpc8]; rfl
  have hpc10 : s10.pc = 0x1028 := by change s9.pc + 4 = _; rw [hpc9]; rfl
  have hpc11 : s11.pc = 0x102c := by change s10.pc + 4 = _; rw [hpc10]; rfl
  have hpc12 : s12.pc = 0x1030 := by change s11.pc + 4 = _; rw [hpc11]; rfl
  have hpc13 : s13.pc = 0x1034 := by change s12.pc + 4 = _; rw [hpc12]; rfl
  have hs3_reg (r : Reg) : s3.getReg r = s2.getReg r := by
    dsimp [s3, execInstrBr]; split <;> simp
  have hs3_mem (m : Word) : s3.getMem m = s2.getMem m := by
    dsimp [s3, execInstrBr]; split <;> simp
  have hs3_mem0 (m : Word) : s3.getMem m = s0.getMem m := by
    have h1 : s1.getMem m = s0.getMem m := by change ((s0.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    have h2 : s2.getMem m = s1.getMem m := by change ((s1.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    rw [hs3_mem, h2, h1]
  have hs4_mem (m : Word) : s4.getMem m = s3.getMem m := by
    change ((s3.setReg .x7 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs5_mem (m : Word) : s5.getMem m = s4.getMem m := by
    change ((s4.setReg .x28 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs3_x10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := (hs3_reg .x10).trans hsrc
  have hs3_x11 : s3.getReg .x11 = word dstBase := (hs3_reg .x11).trans hdst
  have hs3_x5 : s3.getReg .x5 = BitVec.ofInt 64 a := by
    rw [hs3_reg .x5]; change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [off_eq 8, hval_a]
  have off_s3 (k : Nat) : s3.getReg .x10 + BitVec.ofNat 64 k = word (DIMENSION_INPUT_BASE + k) := by
    rw [hs3_x10]; change word DIMENSION_INPUT_BASE + word k = _; rw [← BitVec.ofNat_add]

  have r1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x5 .x10 8)) (by decide) hpc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true
      rw [off_eq 8]; exact hload_perm 8 (by omega) (by omega)
    change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _
    rw [off_eq 8, acc_in 8 (by omega) (by omega)]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.ADDI .x6 .x12 (-1))) (by decide) hpc1 rfl) rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BEQ .x6 .x0 60)) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x7 .x10 16)) (by decide) hpc3 rfl)
    · change regions.permits image (s3.getReg .x10 + 16#64).toNat 8 false = true
      rw [off_s3 16]; exact hload_perm 16 (by omega) (by omega)
    change (if accessValid (s3.getReg .x10 + 16#64) 8 then some s4 else none) = _
    rw [off_s3 16, acc_in 16 (by omega) (by omega)]; rfl
  have hs4_x10 : s4.getReg .x10 = s3.getReg .x10 := by
    change ((s3.setReg .x7 _).setPC _).getReg .x10 = s3.getReg .x10
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
  have hs5_x10 : s5.getReg .x10 = s3.getReg .x10 := by
    change ((s4.setReg .x28 _).setPC _).getReg .x10 = s3.getReg .x10
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs4_x10]
  have r5 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.LD .x28 .x10 24)) (by decide) hpc4 rfl)
    · change regions.permits image (s4.getReg .x10 + 24#64).toNat 8 false = true
      rw [hs4_x10, off_s3 24]; exact hload_perm 24 (by omega) (by omega)
    change (if accessValid (s4.getReg .x10 + 24#64) 8 then some s5 else none) = _
    rw [hs4_x10, off_s3 24, acc_in 24 (by omega) (by omega)]; rfl
  have r6 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.LD .x29 .x10 32)) (by decide) hpc5 rfl)
    · change regions.permits image (s5.getReg .x10 + 32#64).toNat 8 false = true
      rw [hs5_x10, off_s3 32]; exact hload_perm 32 (by omega) (by omega)
    change (if accessValid (s5.getReg .x10 + 32#64) 8 then some s6 else none) = _
    rw [hs5_x10, off_s3 32, acc_in 32 (by omega) (by omega)]; rfl
  have r7 : GuardedRuns regions image s6 s7 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.MUL .x30 .x5 .x29)) (by decide) hpc6 rfl) rfl rfl
  have r8 : GuardedRuns regions image s7 s8 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.MUL .x31 .x7 .x28)) (by decide) hpc7 rfl) rfl rfl
  have r9 : GuardedRuns regions image s8 s9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.SUB .x30 .x30 .x31)) (by decide) hpc8 rfl) rfl rfl
  have r10 : GuardedRuns regions image s9 s10 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s9 9 (.base (.LUI .x31 45)) (by decide) hpc9 rfl) rfl rfl
  have r11 : GuardedRuns regions image s10 s11 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s10 10 (.base (.ADDI .x31 .x31 1042)) (by decide) hpc10 rfl) rfl rfl
  have r12 : GuardedRuns regions image s11 s12 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s11 11 (.base (.ADD .x29 .x30 .x31)) (by decide) hpc11 rfl) rfl rfl
  have r13 : GuardedRuns regions image s12 s13 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s12 12 (.base (.SLLI .x31 .x31 1)) (by decide) hpc12 rfl) rfl rfl
  have r14 : GuardedRuns regions image s13 s14 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s13 13 (.base (.BLTU .x31 .x29 12)) (by decide) hpc13 rfl) rfl rfl

  have prefixRun := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
    |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12
    |>.thenDo r13 |>.thenDo r14

  have hs14_reg (r : Reg) : s14.getReg r = s13.getReg r := by
    dsimp [s14, execInstrBr]; split <;> simp
  have hs14_mem (m : Word) : s14.getMem m = s13.getMem m := by
    dsimp [s14, execInstrBr]; split <;> simp
  have hs13_x11 : s13.getReg .x11 = s3.getReg .x11 := by
    have h4 : s4.getReg .x11 = s3.getReg .x11 := by
      change ((s3.setReg .x7 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h5 : s5.getReg .x11 = s4.getReg .x11 := by
      change ((s4.setReg .x28 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h6 : s6.getReg .x11 = s5.getReg .x11 := by
      change ((s5.setReg .x29 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h7 : s7.getReg .x11 = s6.getReg .x11 := by
      change ((s6.setReg .x30 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h8 : s8.getReg .x11 = s7.getReg .x11 := by
      change ((s7.setReg .x31 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h9 : s9.getReg .x11 = s8.getReg .x11 := by
      change ((s8.setReg .x30 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h10 : s10.getReg .x11 = s9.getReg .x11 := by
      change ((s9.setReg .x31 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h11 : s11.getReg .x11 = s10.getReg .x11 := by
      change ((s10.setReg .x31 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h12 : s12.getReg .x11 = s11.getReg .x11 := by
      change ((s11.setReg .x29 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h13 : s13.getReg .x11 = s12.getReg .x11 := by
      change ((s12.setReg .x31 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4]
  have hs14_x11 : s14.getReg .x11 = word dstBase := (hs14_reg .x11).trans (hs13_x11.trans hs3_x11)
  have dst8_s14 : s14.getReg .x11 + 8#64 = word (dstBase + 8) := by
    rw [hs14_x11]; change word dstBase + word 8 = _; rw [← BitVec.ofNat_add]
  have hreg_a : s13.getReg .x5 = BitVec.ofInt 64 a := by
    have hx5 : s13.getReg .x5 = s3.getReg .x5 := by
      have h4 : s4.getReg .x5 = s3.getReg .x5 := by
        change ((s3.setReg .x7 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have h5 : s5.getReg .x5 = s4.getReg .x5 := by
        change ((s4.setReg .x28 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have h6 : s6.getReg .x5 = s5.getReg .x5 := by
        change ((s5.setReg .x29 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have h7 : s7.getReg .x5 = s6.getReg .x5 := by
        change ((s6.setReg .x30 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have h8 : s8.getReg .x5 = s7.getReg .x5 := by
        change ((s7.setReg .x31 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have h9 : s9.getReg .x5 = s8.getReg .x5 := by
        change ((s8.setReg .x30 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have h10 : s10.getReg .x5 = s9.getReg .x5 := by
        change ((s9.setReg .x31 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have h11 : s11.getReg .x5 = s10.getReg .x5 := by
        change ((s10.setReg .x31 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have h12 : s12.getReg .x5 = s11.getReg .x5 := by
        change ((s11.setReg .x29 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      have h13 : s13.getReg .x5 = s12.getReg .x5 := by
        change ((s12.setReg .x31 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
      rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4]
    exact hx5.trans hs3_x5
  have hs4_x7 : s4.getReg .x7 = BitVec.ofInt 64 b := by
    change ((s3.setReg .x7 (s3.getMem (s3.getReg .x10 + signExtend12 16))).setPC _).getReg .x7 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 16 = 16#64 from rfl,
      off_s3 16, hs3_mem0, hval_b]
  have hs5_x28 : s5.getReg .x28 = BitVec.ofInt 64 c := by
    change ((s4.setReg .x28 (s4.getMem (s4.getReg .x10 + signExtend12 24))).setPC _).getReg .x28 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 24 = 24#64 from rfl,
      hs4_x10, off_s3 24,
      hs4_mem, hs3_mem0, hval_c]
  have hreg_d : s6.getReg .x29 = BitVec.ofInt 64 d := by
    change ((s5.setReg .x29 (s5.getMem (s5.getReg .x10 + signExtend12 32))).setPC _).getReg .x29 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 32 = 32#64 from rfl,
      hs5_x10, off_s3 32,
      hs5_mem, hs4_mem, hs3_mem0, hval_d]
  have h6_x5 : s6.getReg .x5 = BitVec.ofInt 64 a := by
    have h4 : s4.getReg .x5 = s3.getReg .x5 := by change ((s3.setReg .x7 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h5 : s5.getReg .x5 = s4.getReg .x5 := by change ((s4.setReg .x28 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h6 : s6.getReg .x5 = s5.getReg .x5 := by change ((s5.setReg .x29 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h6, h5, h4, hs3_x5]
  have h6_x7 : s6.getReg .x7 = BitVec.ofInt 64 b := by
    have h5 : s5.getReg .x7 = s4.getReg .x7 := by change ((s4.setReg .x28 _).setPC _).getReg .x7 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h6 : s6.getReg .x7 = s5.getReg .x7 := by change ((s5.setReg .x29 _).setPC _).getReg .x7 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h6, h5, hs4_x7]
  have h6_x28 : s6.getReg .x28 = BitVec.ofInt 64 c := by
    have h6 : s6.getReg .x28 = s5.getReg .x28 := by change ((s5.setReg .x29 _).setPC _).getReg .x28 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h6, hs5_x28]
  have hreg_c : s13.getReg .x28 = BitVec.ofInt 64 c := by
    have h7 : s7.getReg .x28 = s6.getReg .x28 := by change ((s6.setReg .x30 _).setPC _).getReg .x28 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h8 : s8.getReg .x28 = s7.getReg .x28 := by change ((s7.setReg .x31 _).setPC _).getReg .x28 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h9 : s9.getReg .x28 = s8.getReg .x28 := by change ((s8.setReg .x30 _).setPC _).getReg .x28 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h10 : s10.getReg .x28 = s9.getReg .x28 := by change ((s9.setReg .x31 _).setPC _).getReg .x28 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h11 : s11.getReg .x28 = s10.getReg .x28 := by change ((s10.setReg .x31 _).setPC _).getReg .x28 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h12 : s12.getReg .x28 = s11.getReg .x28 := by change ((s11.setReg .x29 _).setPC _).getReg .x28 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h13 : s13.getReg .x28 = s12.getReg .x28 := by change ((s12.setReg .x31 _).setPC _).getReg .x28 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h13, h12, h11, h10, h9, h8, h7, h6_x28]
  have hs7_x30 : s7.getReg .x30 = BitVec.ofInt 64 (a * d) := by
    change ((s6.setReg .x30 (s6.getReg .x5 * s6.getReg .x29)).setPC _).getReg .x30 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), h6_x5, hreg_d, ← BitVec.ofInt_mul]
  have hs8_x31 : s8.getReg .x31 = BitVec.ofInt 64 (b * c) := by
    change ((s7.setReg .x31 (s7.getReg .x7 * s7.getReg .x28)).setPC _).getReg .x31 = _
    have h7_7 : s7.getReg .x7 = s6.getReg .x7 := by change ((s6.setReg .x30 _).setPC _).getReg .x7 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h7_28 : s7.getReg .x28 = s6.getReg .x28 := by change ((s6.setReg .x30 _).setPC _).getReg .x28 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), h7_7, h6_x7, h7_28, h6_x28, ← BitVec.ofInt_mul]
  have hs8_x30 : s8.getReg .x30 = BitVec.ofInt 64 (a * d) := by
    have h8_30 : s8.getReg .x30 = s7.getReg .x30 := by change ((s7.setReg .x31 _).setPC _).getReg .x30 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h8_30, hs7_x30]
  have hs9_x30 : s9.getReg .x30 = BitVec.ofInt 64 (a * d - b * c) := by
    change ((s8.setReg .x30 (s8.getReg .x30 - s8.getReg .x31)).setPC _).getReg .x30 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs8_x30, hs8_x31]
    rw [BitVec.ofInt_mul, BitVec.ofInt_mul]; exact toInt_det_eq a b c d
  have hdet_reg : s13.getReg .x30 = BitVec.ofInt 64 (a * d - b * c) := by
    have h10 : s10.getReg .x30 = s9.getReg .x30 := by change ((s9.setReg .x31 _).setPC _).getReg .x30 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h11 : s11.getReg .x30 = s10.getReg .x30 := by change ((s10.setReg .x31 _).setPC _).getReg .x30 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h12 : s12.getReg .x30 = s11.getReg .x30 := by change ((s11.setReg .x29 _).setPC _).getReg .x30 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h13 : s13.getReg .x30 = s12.getReg .x30 := by change ((s12.setReg .x31 _).setPC _).getReg .x30 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h13, h12, h11, h10, hs9_x30]
  have hs10_x31 : s10.getReg .x31 = BitVec.ofNat 64 184320 := by
    change ((s9.setReg .x31 _).setPC _).getReg .x31 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide)]; rfl
  have h185362 : s11.getReg .x31 = BitVec.ofNat 64 185362 := by
    change ((s10.setReg .x31 (s10.getReg .x31 + signExtend12 1042)).setPC _).getReg .x31 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs10_x31]; rfl
  have hs11_x30 : s11.getReg .x30 = BitVec.ofInt 64 (a * d - b * c) := by
    have h10 : s10.getReg .x30 = s9.getReg .x30 := by change ((s9.setReg .x31 _).setPC _).getReg .x30 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have h11 : s11.getReg .x30 = s10.getReg .x30 := by change ((s10.setReg .x31 _).setPC _).getReg .x30 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h11, h10, hs9_x30]
  have hs12_x29 : s12.getReg .x29 = BitVec.ofInt 64 (a * d - b * c) + BitVec.ofNat 64 185362 := by
    change ((s11.setReg .x29 (s11.getReg .x30 + s11.getReg .x31)).setPC _).getReg .x29 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs11_x30, h185362]
  have hs12_x31 : s12.getReg .x31 = BitVec.ofNat 64 185362 := by
    have h12 : s12.getReg .x31 = s11.getReg .x31 := by change ((s11.setReg .x29 _).setPC _).getReg .x31 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h12, h185362]
  have h370724 : s13.getReg .x31 = BitVec.ofNat 64 370724 := by
    change ((s12.setReg .x31 (s12.getReg .x31 <<< 1)).setPC _).getReg .x31 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs12_x31]; rfl
  have hsum : s13.getReg .x29 = BitVec.ofInt 64 (a * d - b * c) + BitVec.ofNat 64 185362 := by
    have h13 : s13.getReg .x29 = s12.getReg .x29 := by change ((s12.setReg .x31 _).setPC _).getReg .x29 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    rw [h13, hs12_x29]    
  have hdet_rng := det_bounds_int ha hb hc hd
  have hbranch_iff := unsigned_check_iff hdet_rng.1 hdet_rng.2

  by_cases hlarge : (a * d - b * c).natAbs > 185362
  · have hlt : BitVec.ult (s13.getReg .x31) (s13.getReg .x29) = true := by
      rw [h370724, hsum]
      exact decide_eq_true (hbranch_iff.mpr hlarge)
    have hpc14 : s14.pc = 0x1040 := by
      simp [s14, execInstrBr, hlt, MachineState.setPC, hpc13, signExtend13]
    let t1 := execInstrBr s14 (.SD .x11 .x28 8)
    let t2 := execInstrBr t1 (.SD .x11 .x5 0)
    let t3 := execInstrBr t2 (.ADDI .x5 .x0 1)
    let t4 := execInstrBr t3 (.ADDI .x10 .x0 0)
    have ht1 : t1.pc = 0x1044 := by change s14.pc + 4 = _; rw [hpc14]; rfl
    have ht2 : t2.pc = 0x1048 := by change t1.pc + 4 = _; rw [ht1]; rfl
    have ht3 : t3.pc = 0x104c := by change t2.pc + 4 = _; rw [ht2]; rfl
    have ht4 : t4.pc = 0x1050 := by change t3.pc + 4 = _; rw [ht3]; rfl
    have st1 : GuardedRuns regions image s14 t1 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s14 16 (.base (.SD .x11 .x28 8)) (by decide) hpc14 rfl)
      · change regions.permits image (s14.getReg .x11 + 8#64).toNat 8 true = true
        rw [dst8_s14]; exact hstore_perm 8 (by omega) (by omega)
      change (if accessValid (s14.getReg .x11 + 8#64) 8 then some t1 else none) = _
      rw [dst8_s14, hstore_acc 8 (by omega) (by omega)]; rfl
    have ht1_x11 : t1.getReg .x11 = s14.getReg .x11 := by change ((s14.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem]
    have st2 : GuardedRuns regions image t1 t2 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image t1 17 (.base (.SD .x11 .x5 0)) (by decide) ht1 rfl)
      · change regions.permits image (t1.getReg .x11 + 0#64).toNat 8 true = true
        rw [ht1_x11, hs14_x11, BitVec.add_zero]
        simpa only [Nat.add_zero] using hstore_perm 0 (by omega) (by omega)
      change (if accessValid (t1.getReg .x11 + 0#64) 8 then some t2 else none) = _
      rw [ht1_x11, hs14_x11, BitVec.add_zero]
      have ha0 : accessValid (word dstBase) 8 = true := by
        simpa only [Nat.add_zero] using hstore_acc 0 (by omega) (by omega)
      rw [ha0]; rfl
    have st3 : GuardedRuns regions image t2 t3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image t2 18 (.base (.ADDI .x5 .x0 1)) (by decide) ht2 rfl) rfl rfl
    have st4 : GuardedRuns regions image t3 t4 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image t3 19 (.base (.ADDI .x10 .x0 0)) (by decide) ht3 rfl) rfl rfl
    have all := prefixRun.thenDo st1 |>.thenDo st2 |>.thenDo st3 |>.thenDo st4
    have halted := all.halt_success (fetch_of_code image t4 20 (.base .ECALL) (by decide) ht4 rfl)
      rfl rfl (W - 19)
    dsimp only
    rw [show W = (1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1) + (W - 19 + 1) by omega, halted]
    refine ⟨rfl, by dsimp; omega, ?_⟩
    rw [if_pos hlarge]
    have ht4_m (m : Word) : t4.getMem m = t2.getMem m := by
      have h3 : t3.getMem m = t2.getMem m := by change ((t2.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
      have h4 : t4.getMem m = t3.getMem m := by change ((t3.setReg .x10 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
      rw [h4, h3]
    have ht2_m (m : Word) : t2.getMem m = (t1.setMem (t1.getReg .x11 + 0#64) (t1.getReg .x5)).getMem m := by
      change ((t1.setMem (t1.getReg .x11 + signExtend12 0) (t1.getReg .x5)).setPC _).getMem m = _; rw [getMem_setPC]; rfl
    have ht1_m (m : Word) : t1.getMem m = (s14.setMem (s14.getReg .x11 + 8#64) (s14.getReg .x28)).getMem m := by
      change ((s14.setMem (s14.getReg .x11 + signExtend12 8) (s14.getReg .x28)).setPC _).getMem m = _; rw [getMem_setPC]; rfl
    have ht1_x5 : t1.getReg .x5 = s14.getReg .x5 := by change ((s14.setMem _ _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setMem]
    constructor
    · rw [ht4_m, ht2_m, ht1_x11, hs14_x11, BitVec.add_zero, readMem_writeMem, if_pos rfl, ht1_x5, hs14_reg .x5, hreg_a]
    · rw [ht4_m, ht2_m, ht1_x11, hs14_x11, BitVec.add_zero, readMem_writeMem, if_neg hdst_ne.symm, ht1_m, dst8_s14, readMem_writeMem, if_pos rfl, hs14_reg .x28, hreg_c]
  · have hlt : BitVec.ult (s13.getReg .x31) (s13.getReg .x29) = false := by
      rw [h370724, hsum]
      exact decide_eq_false (mt hbranch_iff.mp hlarge)
    have hpc14 : s14.pc = 0x1038 := by
      simp [s14, execInstrBr, hlt, MachineState.setPC, hpc13]
    let u1 := execInstrBr s14 (.ADDI .x5 .x0 0)
    let u2 := execInstrBr u1 (.ADDI .x28 .x30 0)
    let t1 := execInstrBr u2 (.SD .x11 .x28 8)
    let t2 := execInstrBr t1 (.SD .x11 .x5 0)
    let t3 := execInstrBr t2 (.ADDI .x5 .x0 1)
    let t4 := execInstrBr t3 (.ADDI .x10 .x0 0)
    have hu1 : u1.pc = 0x103c := by change s14.pc + 4 = _; rw [hpc14]; rfl
    have hu2 : u2.pc = 0x1040 := by change u1.pc + 4 = _; rw [hu1]; rfl
    have ht1 : t1.pc = 0x1044 := by change u2.pc + 4 = _; rw [hu2]; rfl
    have ht2 : t2.pc = 0x1048 := by change t1.pc + 4 = _; rw [ht1]; rfl
    have ht3 : t3.pc = 0x104c := by change t2.pc + 4 = _; rw [ht2]; rfl
    have ht4 : t4.pc = 0x1050 := by change t3.pc + 4 = _; rw [ht3]; rfl
    have su1 : GuardedRuns regions image s14 u1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s14 14 (.base (.ADDI .x5 .x0 0)) (by decide) hpc14 rfl) rfl rfl
    have su2 : GuardedRuns regions image u1 u2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image u1 15 (.base (.ADDI .x28 .x30 0)) (by decide) hu1 rfl) rfl rfl
    have hu1_x11 : u1.getReg .x11 = s14.getReg .x11 := by change ((s14.setReg .x5 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have hu2_x11 : u2.getReg .x11 = u1.getReg .x11 := by change ((u1.setReg .x28 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have ht1_x11 : t1.getReg .x11 = u2.getReg .x11 := by change ((u2.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem]
    have hu1_x5 : u1.getReg .x5 = 0#64 := by change ((s14.setReg .x5 (0#64 + signExtend12 0)).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide)]; rfl
    have hu2_x5 : u2.getReg .x5 = 0#64 := by change ((u1.setReg .x28 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hu1_x5]
    have hu1_x30 : u1.getReg .x30 = s14.getReg .x30 := by change ((s14.setReg .x5 _).setPC _).getReg .x30 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]
    have hu2_x28 : u2.getReg .x28 = BitVec.ofInt 64 (a * d - b * c) := by
      change ((u1.setReg .x28 (u1.getReg .x30 + signExtend12 0)).setPC _).getReg .x28 = _
      rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, hu1_x30, hs14_reg .x30, hdet_reg]
    have st1 : GuardedRuns regions image u2 t1 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image u2 16 (.base (.SD .x11 .x28 8)) (by decide) hu2 rfl)
      · change regions.permits image (u2.getReg .x11 + 8#64).toNat 8 true = true
        rw [hu2_x11, hu1_x11, dst8_s14]; exact hstore_perm 8 (by omega) (by omega)
      change (if accessValid (u2.getReg .x11 + 8#64) 8 then some t1 else none) = _
      rw [hu2_x11, hu1_x11, dst8_s14, hstore_acc 8 (by omega) (by omega)]; rfl
    have st2 : GuardedRuns regions image t1 t2 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image t1 17 (.base (.SD .x11 .x5 0)) (by decide) ht1 rfl)
      · change regions.permits image (t1.getReg .x11 + 0#64).toNat 8 true = true
        rw [ht1_x11, hu2_x11, hu1_x11, hs14_x11, BitVec.add_zero]
        simpa only [Nat.add_zero] using hstore_perm 0 (by omega) (by omega)
      change (if accessValid (t1.getReg .x11 + 0#64) 8 then some t2 else none) = _
      rw [ht1_x11, hu2_x11, hu1_x11, hs14_x11, BitVec.add_zero]
      have ha0 : accessValid (word dstBase) 8 = true := by
        simpa only [Nat.add_zero] using hstore_acc 0 (by omega) (by omega)
      rw [ha0]; rfl
    have st3 : GuardedRuns regions image t2 t3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image t2 18 (.base (.ADDI .x5 .x0 1)) (by decide) ht2 rfl) rfl rfl
    have st4 : GuardedRuns regions image t3 t4 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image t3 19 (.base (.ADDI .x10 .x0 0)) (by decide) ht3 rfl) rfl rfl
    have all := prefixRun.thenDo su1 |>.thenDo su2 |>.thenDo st1 |>.thenDo st2 |>.thenDo st3 |>.thenDo st4
    have halted := all.halt_success (fetch_of_code image t4 20 (.base .ECALL) (by decide) ht4 rfl)
      rfl rfl (W - 21)
    dsimp only
    rw [show W = (1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1) + (W - 21 + 1) by omega, halted]
    refine ⟨rfl, by dsimp; omega, ?_⟩
    rw [if_neg hlarge]
    have ht4_m (m : Word) : t4.getMem m = t2.getMem m := by
      have h3 : t3.getMem m = t2.getMem m := by change ((t2.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
      have h4 : t4.getMem m = t3.getMem m := by change ((t3.setReg .x10 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
      rw [h4, h3]
    have ht2_m (m : Word) : t2.getMem m = (t1.setMem (t1.getReg .x11 + 0#64) (t1.getReg .x5)).getMem m := by
      change ((t1.setMem (t1.getReg .x11 + signExtend12 0) (t1.getReg .x5)).setPC _).getMem m = _; rw [getMem_setPC]; rfl
    have ht1_m (m : Word) : t1.getMem m = (u2.setMem (u2.getReg .x11 + 8#64) (u2.getReg .x28)).getMem m := by
      change ((u2.setMem (u2.getReg .x11 + signExtend12 8) (u2.getReg .x28)).setPC _).getMem m = _; rw [getMem_setPC]; rfl
    have ht1_x5 : t1.getReg .x5 = u2.getReg .x5 := by change ((u2.setMem _ _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setMem]
    constructor
    · rw [ht4_m, ht2_m, ht1_x11, hu2_x11, hu1_x11, hs14_x11, BitVec.add_zero, readMem_writeMem, if_pos rfl, ht1_x5, hu2_x5]
    · rw [ht4_m, ht2_m, ht1_x11, hu2_x11, hu1_x11, hs14_x11, BitVec.add_zero, readMem_writeMem, if_neg hdst_ne.symm, ht1_m, hu2_x11, hu1_x11, dst8_s14, readMem_writeMem, if_pos rfl, hu2_x28]

private theorem run_k1 {p S W : Nat} (basis : Basis 1) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (enough : 23 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 430537 1000)
      (some (dimensionRegions p 1 image S 430537 1000))
    result.exit = .success ∧
      HermiteShortVector 430537 1000 basis (riscvDimensionOutput p 1 430537 1000 result.state) ∧
      result.cycles ≤ W := by
  have iw := input_limbs_le2 hp2
  have ow := output_limbs_le2 hp2
  have dst0 : riscvDimensionOutputBase p 1 = DIMENSION_INPUT_BASE + 16 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hload_perm := permits_input (p := p) (k := 1) (S := S) (offset := 8) hp hp2 (by simp [inputBytes, iw])
  have hstore_perm : (dimensionRegions p 1 image S 430537 1000).permits image
      (word (riscvDimensionOutputBase p 1)).toNat 8 true = true := by
    simpa only [Nat.add_zero] using permits_output (p := p) (k := 1) (S := S) (offset := 0) hp hp2 (by simp [outputBytes, ow])
  have hstore_acc : accessValid (word (riscvDimensionOutputBase p 1)) 8 = true := by
    rw [dst0]; exact access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  have hval_a := initial_entry (p := p) (k := 1) (S := S) basis hp hp2 0 0
  obtain ⟨hexit, hmem, hcyc⟩ := execute_k1
    (regions := dimensionRegions p 1 image S 430537 1000)
    (riscvDimensionInitial p image basis S 430537 1000)
    (riscvDimensionOutputBase p 1) (BitVec.ofInt 64 (basis 0 0)) (Nat.le_trans (by decide : 7 ≤ 23) enough)
    rfl rfl rfl rfl hload_perm hstore_perm hstore_acc (by simpa using hval_a)
  refine ⟨hexit, ?_, by omega⟩
  have hout : riscvDimensionOutput p 1 430537 1000
      (execute image W (riscvDimensionInitial p image basis S 430537 1000)
        (some (dimensionRegions p 1 image S 430537 1000))).state = fun _ => basis 0 0 := by
    funext i; fin_cases i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = word (riscvDimensionOutputBase p 1) from rfl, hmem]
    have hb := input.2 0 0; rw [entry_bits_le2 (by omega) hp2] at hb
    exact int_toInt_ofInt_17 hb
  rw [hout]; exact short_k1 basis p hp hp2 input

private theorem run_k2 {p S W : Nat} (basis : Basis 2) (hp : 2 ≤ p) (hp2 : p ≤ 2)
    (enough : 23 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 430537 1000)
      (some (dimensionRegions p 2 image S 430537 1000))
    result.exit = .success ∧
      HermiteShortVector 430537 1000 basis (riscvDimensionOutput p 2 430537 1000 result.state) ∧
      result.cycles ≤ W := by
  have iw := input_limbs_le2 hp2
  have ow := output_limbs_le2 hp2
  have entries := input.2
  rw [entry_bits_le2 (by omega) hp2] at entries
  have ha : (basis 0 0).natAbs < 131072 := entries 0 0
  have hb : (basis 0 1).natAbs < 131072 := entries 0 1
  have hc : (basis 1 0).natAbs < 131072 := entries 1 0
  have hd : (basis 1 1).natAbs < 131072 := entries 1 1
  have dstBase : riscvDimensionOutputBase p 2 = DIMENSION_INPUT_BASE + 40 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hdst_ne : word (riscvDimensionOutputBase p 2) ≠ word (riscvDimensionOutputBase p 2 + 8) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hload_perm (off : Nat) (ho : off + 8 ≤ 40) (_ : off % 8 = 0) :
      (dimensionRegions p 2 image S 430537 1000).permits image
        (word (DIMENSION_INPUT_BASE + off)).toNat 8 false = true :=
    permits_input hp hp2 (by simp [inputBytes, iw]; omega)
  have hstore_perm (off : Nat) (ho : off + 8 ≤ 16) (_ : off % 8 = 0) :
      (dimensionRegions p 2 image S 430537 1000).permits image
        (word (riscvDimensionOutputBase p 2 + off)).toNat 8 true = true :=
    permits_output hp hp2 (by simp [outputBytes, ow]; omega)
  have hstore_acc (off : Nat) (ho : off + 8 ≤ 16) (hal : off % 8 = 0) :
      accessValid (word (riscvDimensionOutputBase p 2 + off)) 8 = true := by
    rw [dstBase]; exact access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  obtain ⟨hexit, hcyc, hbranch⟩ := execute_k2
    (regions := dimensionRegions p 2 image S 430537 1000)
    (riscvDimensionInitial p image basis S 430537 1000)
    (riscvDimensionOutputBase p 2)
    (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)
    enough ha hb hc hd rfl rfl rfl rfl
    hload_perm hstore_perm hstore_acc hdst_ne
    (by simpa using initial_entry (p := p) (k := 2) (S := S) basis hp hp2 0 0)
    (by simpa using initial_entry (p := p) (k := 2) (S := S) basis hp hp2 0 1)
    (by simpa using initial_entry (p := p) (k := 2) (S := S) basis hp hp2 1 0)
    (by simpa using initial_entry (p := p) (k := 2) (S := S) basis hp hp2 1 1)
  refine ⟨hexit, ?_, hcyc⟩
  have hdet_eq : basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 = basis.det := (Matrix.det_fin_two basis).symm
  rw [hdet_eq] at hbranch
  by_cases hlarge : basis.det.natAbs > 185362
  · rw [if_pos hlarge] at hbranch
    have hout : riscvDimensionOutput p 2 430537 1000
        (execute image W (riscvDimensionInitial p image basis S 430537 1000)
          (some (dimensionRegions p 2 image S 430537 1000))).state = ![basis 0 0, basis 1 0] := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Matrix.cons_val_zero]
        rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2) = word (riscvDimensionOutputBase p 2) from rfl, hbranch.1]
        exact int_toInt_ofInt_17 ha
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2 + 8) = word (riscvDimensionOutputBase p 2 + 8) from rfl, hbranch.2]
        exact int_toInt_ofInt_17 hc
    rw [hout]; exact short_k2_col basis p hp hp2 input hlarge
  · rw [if_neg hlarge] at hbranch
    have hout : riscvDimensionOutput p 2 430537 1000
        (execute image W (riscvDimensionInitial p image basis S 430537 1000)
          (some (dimensionRegions p 2 image S 430537 1000))).state = ![0, basis.det] := by
      funext i; fin_cases i
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Matrix.cons_val_zero]
        rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2) = word (riscvDimensionOutputBase p 2) from rfl, hbranch.1]
        rfl
      · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2 + 8) = word (riscvDimensionOutputBase p 2 + 8) from rfl, hbranch.2]
        have hrng := det_bounds_int ha hb hc hd
        rw [hdet_eq] at hrng
        apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
    rw [hout]; exact short_k2_det basis p hp hp2 input (by omega)

theorem run {p k S W : Nat} (basis : Basis k) (hk0 : 0 < k) (hkp : k ≤ p) (hp2 : p ≤ 2)
    (enough : 23 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 430537 1000)
      (some (dimensionRegions p k image S 430537 1000))
    result.exit = .success ∧
      HermiteShortVector 430537 1000 basis (riscvDimensionOutput p k 430537 1000 result.state) ∧
      result.cycles ≤ W := by
  have hk2 : k ≤ 2 := by omega
  interval_cases k
  · exact run_k1 basis hkp hp2 enough input
  · exact run_k2 basis hkp hp2 enough input

end HermiteSVP.DetOrCol
