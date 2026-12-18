import Submission.Input

namespace HermiteSVP.Cramer2D

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def image : Image := ⟨[
  0x00853303, -- 0:  ld   x6, 8(x10)
  0x01053383, -- 1:  ld   x7, 16(x10)
  0x01853e03, -- 2:  ld   x28, 24(x10)
  0x02053e83, -- 3:  ld   x29, 32(x10)
  0x03d30f33, -- 4:  mul  x30, x6, x29
  0x027e0fb3, -- 5:  mul  x31, x28, x7
  0x41ff0f33, -- 6:  sub  x30, x30, x31
  0x000f0a63, -- 7:  beq  x30, x0, +20 (-> 12)
  0x0002dfb7, -- 8:  lui  x31, 45 (184320)
  0x01ff0eb3, -- 9:  add  x29, x30, x31
  0x001f9f93, -- 10: slli x31, x31, 1 (368640)
  0x01dff663, -- 11: bgeu x31, x29, +12 (-> 14)
  0x01c5b423, -- 12: sd   x28, 8(x11)
  0x00030f13, -- 13: addi x30, x6, 0
  0x01e5b023, -- 14: sd   x30, 0(x11)
  0x00100293, -- 15: addi x5, x0, 1
  0x00000513, -- 16: addi x10, x0, 0
  0x00000073  -- 17: ecall
], []⟩

private abbrev word := BitVec.ofNat 64

private theorem dec_0  : (image.code[0]?).bind decodeInstruction  = some (.base (.LD .x6 .x10 8)) := rfl
private theorem dec_1  : (image.code[1]?).bind decodeInstruction  = some (.base (.LD .x7 .x10 16)) := rfl
private theorem dec_2  : (image.code[2]?).bind decodeInstruction  = some (.base (.LD .x28 .x10 24)) := rfl
private theorem dec_3  : (image.code[3]?).bind decodeInstruction  = some (.base (.LD .x29 .x10 32)) := rfl
private theorem dec_4  : (image.code[4]?).bind decodeInstruction  = some (.base (.MUL .x30 .x6 .x29)) := rfl
private theorem dec_5  : (image.code[5]?).bind decodeInstruction  = some (.base (.MUL .x31 .x28 .x7)) := rfl
private theorem dec_6  : (image.code[6]?).bind decodeInstruction  = some (.base (.SUB .x30 .x30 .x31)) := rfl
private theorem dec_7  : (image.code[7]?).bind decodeInstruction  = some (.base (.BEQ .x30 .x0 20)) := rfl
private theorem dec_8  : (image.code[8]?).bind decodeInstruction  = some (.base (.LUI .x31 45)) := rfl
private theorem dec_9  : (image.code[9]?).bind decodeInstruction  = some (.base (.ADD .x29 .x30 .x31)) := rfl
private theorem dec_10 : (image.code[10]?).bind decodeInstruction = some (.base (.SLLI .x31 .x31 1)) := rfl
private theorem dec_11 : (image.code[11]?).bind decodeInstruction = some (.base (.BGEU .x31 .x29 12)) := rfl
private theorem dec_12 : (image.code[12]?).bind decodeInstruction = some (.base (.SD .x11 .x28 8)) := rfl
private theorem dec_13 : (image.code[13]?).bind decodeInstruction = some (.base (.ADDI .x30 .x6 0)) := rfl
private theorem dec_14 : (image.code[14]?).bind decodeInstruction = some (.base (.SD .x11 .x30 0)) := rfl
private theorem dec_15 : (image.code[15]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)) := rfl
private theorem dec_16 : (image.code[16]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) := rfl
private theorem dec_17 : (image.code[17]?).bind decodeInstruction = some (.base .ECALL) := rfl

private theorem se12_0 : signExtend12 0 = 0#64 := rfl
private theorem in_add_8  : word DIMENSION_INPUT_BASE + signExtend12 8  = word (DIMENSION_INPUT_BASE + 8)  := rfl
private theorem in_add_16 : word DIMENSION_INPUT_BASE + signExtend12 16 = word (DIMENSION_INPUT_BASE + 16) := rfl
private theorem in_add_24 : word DIMENSION_INPUT_BASE + signExtend12 24 = word (DIMENSION_INPUT_BASE + 24) := rfl
private theorem in_add_32 : word DIMENSION_INPUT_BASE + signExtend12 32 = word (DIMENSION_INPUT_BASE + 32) := rfl

private theorem beq_regs (s : State) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ r1 r2 imm)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> simp

private theorem beq_mem (s : State) (r1 r2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ r1 r2 imm)).getMem a = s.getMem a := by
  dsimp [execInstrBr]; split <;> simp

private theorem slli_reg_ne (s : State) (rd rs : Reg) (sh : BitVec 6) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.SLLI rd rs sh)).getReg r = s.getReg r := by
  dsimp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  cases r <;> cases rd <;> simp_all

private theorem lui_reg_ne (s : State) (rd : Reg) (imm : BitVec 20) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.LUI rd imm)).getReg r = s.getReg r := by
  dsimp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  cases r <;> cases rd <;> simp_all

private theorem add_reg_ne (s : State) (rd rs1 rs2 : Reg) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := by
  dsimp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  cases r <;> cases rd <;> simp_all

private theorem bgeu_regs (s : State) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BGEU r1 r2 imm)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> simp

private theorem lui_mem (s : State) (rd : Reg) (imm : BitVec 20) (a : Word) :
    (execInstrBr s (.LUI rd imm)).getMem a = s.getMem a := by
  dsimp [execInstrBr, MachineState.getMem, MachineState.setReg, MachineState.setPC]; split <;> rfl

private theorem add_mem (s : State) (rd rs1 rs2 : Reg) (a : Word) :
    (execInstrBr s (.ADD rd rs1 rs2)).getMem a = s.getMem a := by
  dsimp [execInstrBr, MachineState.getMem, MachineState.setReg, MachineState.setPC]; split <;> rfl

private theorem slli_mem (s : State) (rd rs : Reg) (sh : BitVec 6) (a : Word) :
    (execInstrBr s (.SLLI rd rs sh)).getMem a = s.getMem a := by
  dsimp [execInstrBr, MachineState.getMem, MachineState.setReg, MachineState.setPC]; split <;> rfl

private theorem bgeu_mem (s : State) (r1 r2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BGEU r1 r2 imm)).getMem a = s.getMem a := by
  dsimp [execInstrBr]; split <;> simp

-- Tail from instruction 13 (sd x30, 0(x11)) through ecall: 4 steps, 4 cycles.
private theorem run_tail {regions : MemoryRegions} {s : State} {dst : Nat}
    (hpc : s.pc = word (4096 + 4 * 14))
    (hdst : s.getReg .x11 = word dst)
    (hvalid : accessValid (word dst) 8 = true)
    (hperm : regions.permits image (word dst).toNat 8 true = true)
    {fuel : Nat} (hfuel : 4 ≤ fuel) :
    let r := execute image fuel s (some regions)
    r.exit = .success ∧ r.cycles = 4 ∧
      r.state.getMem (word dst) = s.getReg .x30 ∧
      (∀ addr, addr ≠ word dst → r.state.getMem addr = s.getMem addr) := by
  let s1 := execInstrBr s (.SD .x11 .x30 0)
  let s2 := execInstrBr s1 (.ADDI .x5 .x0 1)
  let s3 := execInstrBr s2 (.ADDI .x10 .x0 0)
  have h14 : GuardedRuns regions image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 14 _ (by decide) hpc dec_14)
      (by simp only [instructionMemoryAllowed, memAccess, hdst, se12_0, BitVec.add_zero]; exact hperm)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst, se12_0, BitVec.add_zero, hvalid, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 15) := by change s.pc + 4 = _; rw [hpc]; decide
  have h15 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 15 _ (by decide) pc1 dec_15) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * 16) := by change s1.pc + 4 = _; rw [pc1]; decide
  have h16 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 16 _ (by decide) pc2 dec_16) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * 17) := by change s2.pc + 4 = _; rw [pc2]; decide
  have hsteps := (h14.thenDo h15).thenDo h16
  have hhalt := hsteps.halt_success (fetch_of_code image s3 17 _ (by decide) pc3 dec_17)
    (by rfl) (by rfl) (fuel - 4)
  dsimp only
  rw [show fuel = (1 + 1 + 1) + (fuel - 4 + 1) by omega, hhalt]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change (s.setMem (s.getReg .x11 + signExtend12 0) (s.getReg .x30)).getMem (word dst) = s.getReg .x30
    rw [hdst, se12_0, BitVec.add_zero]
    simp [MachineState.getMem, MachineState.setMem]
  · intro addr hne
    change (s.setMem (s.getReg .x11 + signExtend12 0) (s.getReg .x30)).getMem addr = s.getMem addr
    rw [hdst, se12_0, BitVec.add_zero]
    simp [MachineState.getMem, MachineState.setMem, hne]

-- Branch from instruction 11 (sd x28, 8(x11); addi x30, x6, 0) through ecall: 6 steps, 6 cycles.
private theorem run_from_12 {regions : MemoryRegions} {s : State} {dst : Nat}
    (hpc : s.pc = word (4096 + 4 * 12))
    (hdst : s.getReg .x11 = word dst)
    (hdst8 : word dst + signExtend12 8 = word (dst + 8))
    (hvalid0 : accessValid (word dst) 8 = true)
    (hvalid8 : accessValid (word (dst + 8)) 8 = true)
    (hperm0 : regions.permits image (word dst).toNat 8 true = true)
    (hperm8 : regions.permits image (word (dst + 8)).toNat 8 true = true)
    (hne : word (dst + 8) ≠ word dst)
    {fuel : Nat} (hfuel : 6 ≤ fuel) :
    let r := execute image fuel s (some regions)
    r.exit = .success ∧ r.cycles = 6 ∧
      r.state.getMem (word dst) = s.getReg .x6 ∧
      r.state.getMem (word (dst + 8)) = s.getReg .x28 := by
  let s1 := execInstrBr s (.SD .x11 .x28 8)
  let s2 := execInstrBr s1 (.ADDI .x30 .x6 0)
  have h11 : GuardedRuns regions image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 12 _ (by decide) hpc dec_12)
      (by simp only [instructionMemoryAllowed, memAccess, hdst, hdst8]; exact hperm8)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst, hdst8, hvalid8, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 13) := by change s.pc + 4 = _; rw [hpc]; decide
  have h12 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 13 _ (by decide) pc1 dec_13) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * 14) := by change s1.pc + 4 = _; rw [pc1]; decide
  have h11_12 := h11.thenDo h12
  have hdst2 : s2.getReg .x11 = word dst := hdst
  have htail := run_tail pc2 hdst2 hvalid0 hperm0 (fuel := fuel - 2) (by omega)
  dsimp only at htail ⊢
  rw [show fuel = (1 + 1) + (fuel - 2) by omega, h11_12]
  obtain ⟨hexit, hcyc, hmem0, hmemOther⟩ := htail
  simp only [Riscv.Execution.charge]
  refine ⟨hexit, by omega, ?_, ?_⟩
  · rw [hmem0]
    change s.getReg .x6 + signExtend12 0 = s.getReg .x6
    rw [se12_0, BitVec.add_zero]
  · rw [hmemOther _ hne]
    change (s.setMem (s.getReg .x11 + signExtend12 8) (s.getReg .x28)).getMem (word (dst + 8)) = s.getReg .x28
    rw [hdst, hdst8]
    simp [MachineState.getMem, MachineState.setMem]

-- BitVec sign-extension check: ((D <<< 46).sshiftRight 46) = D iff -2^17 <= D.toInt < 2^17.
private theorem bgeu_184320_iff (D : BitVec 64) (hlo : -(2 ^ 35 : Int) ≤ D.toInt)
    (hhi : D.toInt < 2 ^ 35) :
    (¬((368640#64).ult (D + 184320#64) = true)) ↔ (-(184320 : Int) ≤ D.toInt ∧ D.toInt ≤ 184320) := by
  have hD : D.toInt = if 2 * D.toNat < 2 ^ 64 then (D.toNat : Int) else (D.toNat : Int) - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond D
  have hadd : (D + 184320#64).toNat = (D.toNat + 184320) % 2 ^ 64 := by
    simp [BitVec.toNat_add]
  have hult : ((368640#64).ult (D + 184320#64) = true) ↔ (368640 < (D + 184320#64).toNat) := by
    simp [BitVec.ult]
  have hlt : D.toNat < 2 ^ 64 := D.isLt
  rw [hult, hadd]
  split_ifs at hD <;> omega

-- Hermite bound for k = 1: outputting B_{00} gives ratio 1 <= 131071/256.
theorem short_k1 {p : Nat} (basis : Basis 1) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 431757 1000 basis (fun i => basis i 0) := by
  obtain ⟨hdet, _⟩ := input
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun hzero i))
  · refine ⟨fun _ => 1, fun i => by simp⟩
  · unfold HermiteLengthBound squaredNorm
    have hdet1 : basis.det = basis 0 0 := Matrix.det_fin_one basis
    simp only [Fin.sum_univ_one, hdet1, Int.cast_pow, Nat.cast_one, inv_one, Real.rpow_one]
    rw [Real.sqrt_sq_eq_abs]
    have hnonneg : (0 : ℝ) ≤ |(basis 0 0 : ℝ)| := abs_nonneg _
    have hcast : (|(basis 0 0 : Int)| : ℝ) = |(basis 0 0 : ℝ)| := by exact_mod_cast Int.cast_abs
    rw [hcast]
    nlinarith

-- Hermite bound for k = 2, small determinant: outputting (det B, 0) when |det B| <= 2^17.
theorem short_k2_det (basis : Basis 2) (hdet : basis.det ≠ 0)
    (hsmall : basis.det.natAbs ≤ 184320) :
    HermiteShortVector 431757 1000 basis ![basis.det, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have h0 : (![basis.det, 0] : Vector 2) 0 = 0 := congrFun hzero 0
    exact hdet h0
  · refine ⟨![basis 1 1, -basis 1 0], fun i => ?_⟩
    fin_cases i
    · simp [Fin.sum_univ_two, Matrix.det_fin_two]; ring
    · simp [Fin.sum_univ_two]; ring
  · unfold HermiteLengthBound squaredNorm
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Int.cast_pow]
    rw [Real.sqrt_sq_eq_abs]
    have hpos : (0 : ℝ) < |(basis.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
    have hle : |(basis.det : ℝ)| ≤ 184320 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hsmall
    have hsqrt : Real.sqrt |(basis.det : ℝ)| ≤ (431757 : ℝ) / 1000 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · nlinarith
    have hcast2 : ((2 : Nat) : ℝ)⁻¹ = (1 : ℝ) / 2 := by norm_num
    have habs_cast : (|basis.det| : ℝ) = |(basis.det : ℝ)| := by exact_mod_cast Int.cast_abs
    rw [hcast2, habs_cast, ← Real.sqrt_eq_rpow]
    have hmul : |(basis.det : ℝ)| = Real.sqrt |(basis.det : ℝ)| * Real.sqrt |(basis.det : ℝ)| :=
      (Real.mul_self_sqrt hpos.le).symm
    conv_lhs => rw [hmul]
    norm_num only [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)

-- Hermite bound for k = 2, large determinant: outputting column 0 when |det B| >= 2^17.
theorem short_k2_col0 (basis : Basis 2) (hdet : basis.det ≠ 0)
    (hentries : EntriesFit 17 basis) (hlarge : 184321 ≤ basis.det.natAbs) :
    HermiteShortVector 431757 1000 basis (fun i => basis i 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun hzero i))
  · refine ⟨![1, 0], fun i => by simp [Fin.sum_univ_two]⟩
  · unfold HermiteLengthBound squaredNorm
    have h0 : (basis 0 0).natAbs ≤ 131071 := Nat.lt_succ_iff.mp (hentries 0 0)
    have h1 : (basis 1 0).natAbs ≤ 131071 := Nat.lt_succ_iff.mp (hentries 1 0)
    have hsq0 : (basis 0 0) ^ 2 ≤ 131071 ^ 2 := by
      rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h0) 2
    have hsq1 : (basis 1 0) ^ 2 ≤ 131071 ^ 2 := by
      rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) 2
    have hsum : ((∑ i : Fin 2, basis i 0 ^ 2 : Int) : ℝ) ≤ 2 * (131071 : ℝ) ^ 2 := by
      simp only [Fin.sum_univ_two, Int.cast_add, Int.cast_pow]
      have r0 : (basis 0 0 : ℝ) ^ 2 ≤ 131071 ^ 2 := by exact_mod_cast hsq0
      have r1 : (basis 1 0 : ℝ) ^ 2 ≤ 131071 ^ 2 := by exact_mod_cast hsq1
      linarith
    have hdet_ge : (184321 : ℝ) ≤ |(basis.det : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hlarge
    have hcast2 : ((2 : Nat) : ℝ)⁻¹ = (1 : ℝ) / 2 := by norm_num
    have habs_cast : (|basis.det| : ℝ) = |(basis.det : ℝ)| := by exact_mod_cast Int.cast_abs
    rw [hcast2, habs_cast, ← Real.sqrt_eq_rpow]
    have hrhs_nonneg : 0 ≤ ((431757 : Nat) : ℝ) / ((1000 : Nat) : ℝ) * Real.sqrt |(basis.det : ℝ)| := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nonneg, ?_⟩
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    norm_num only [Nat.cast_ofNat]
    nlinarith

private theorem initial_mem_zero_of_ge {p k : Nat} (img : Riscv.Image) (basis : Basis k)
    (S a b addr : Nat) (haddr : addr < 2 ^ 64) (hge : riscvDimensionOutputBase p k ≤ addr)
    (hdata : addr < Riscv.dataBase img) :
    (riscvDimensionInitial p img basis S a b).getMem (word addr) = 0#64 := by
  have hmod : addr % 18446744073709551616 = addr := Nat.mod_eq_of_lt haddr
  unfold riscvDimensionInitial
  dsimp only
  simp only [MachineState.getMem, MachineState.setReg, word, BitVec.toNat_ofNat, hmod]
  split_ifs <;> first | rfl | omega

private theorem ofInt_mul_sub (a b c d : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b - BitVec.ofInt 64 c * BitVec.ofInt 64 d =
      BitVec.ofInt 64 (a * b - c * d) := by
  rw [BitVec.sub_eq_add_neg, Int.sub_eq_add_neg, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul,
    ← BitVec.ofInt_neg, ← BitVec.ofInt_add]

-- Full execution theorem for all 1 <= k <= p <= 2.
theorem run {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    let r := execute image 20 (riscvDimensionInitial p image basis 3136 431757 1000)
      (some (dimensionRegions p k image 3136 431757 1000))
    r.exit = .success ∧
      HermiteShortVector 431757 1000 basis (riscvDimensionOutput p k 431757 1000 r.state) ∧
      r.cycles ≤ 20 := by
  have hp_pos : 0 < p := by omega
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 431757 1000 = 1 := by interval_cases p <;> decide
  have eb : riscvDimensionEntryBits p = 17 := by interval_cases p <;> decide
  let s0 := riscvDimensionInitial p image basis 3136 431757 1000
  let regs := dimensionRegions p k image 3136 431757 1000
  have hperm_in8 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    dsimp [regs]; interval_cases p <;> interval_cases k <;> decide
  have hperm_in16 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true := by
    dsimp [regs]; interval_cases p <;> interval_cases k <;> decide
  have hperm_in24 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true := by
    dsimp [regs]; interval_cases p <;> interval_cases k <;> decide
  have hperm_in32 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true := by
    dsimp [regs]; interval_cases p <;> interval_cases k <;> decide
  let dst := riscvDimensionOutputBase p k
  have hperm_out0 : regs.permits image (word dst).toNat 8 true = true := by
    dsimp [regs, dst]; interval_cases p <;> interval_cases k <;> decide
  have hperm_out8 : regs.permits image (word (dst + 8)).toNat 8 true = true := by
    dsimp [regs, dst]; interval_cases p <;> interval_cases k <;> decide
  have hval_in8  : accessValid (word (DIMENSION_INPUT_BASE + 8)) 8 = true := by decide
  have hval_in16 : accessValid (word (DIMENSION_INPUT_BASE + 16)) 8 = true := by decide
  have hval_in24 : accessValid (word (DIMENSION_INPUT_BASE + 24)) 8 = true := by decide
  have hval_in32 : accessValid (word (DIMENSION_INPUT_BASE + 32)) 8 = true := by decide
  have hval_out0 : accessValid (word dst) 8 = true := by
    dsimp [dst]; interval_cases p <;> interval_cases k <;> decide
  have hval_out8 : accessValid (word (dst + 8)) 8 = true := by
    dsimp [dst]; interval_cases p <;> interval_cases k <;> decide
  have hdst8 : word dst + signExtend12 8 = word (dst + 8) := by
    dsimp [dst]; interval_cases p <;> interval_cases k <;> decide
  have hdst_ne : word (dst + 8) ≠ word dst := by
    dsimp [dst]; interval_cases p <;> interval_cases k <;> decide
  have hpc0 : s0.pc = word (4096 + 4 * 0) := rfl
  have ha0  : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have ha1  : s0.getReg .x11 = word dst := rfl
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.LD .x7 .x10 16)
  let s3 := execInstrBr s2 (.LD .x28 .x10 24)
  let s4 := execInstrBr s3 (.LD .x29 .x10 32)
  let s5 := execInstrBr s4 (.MUL .x30 .x6 .x29)
  let s6 := execInstrBr s5 (.MUL .x31 .x28 .x7)
  let s7 := execInstrBr s6 (.SUB .x30 .x30 .x31)
  have ha0_1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have ha0_2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have ha0_3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have ha1_7 : s7.getReg .x11 = word dst := ha1
  have g0 : GuardedRuns regs image s0 s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s0 0 _ (by decide) hpc0 dec_0)
      (by simp only [instructionMemoryAllowed, memAccess, ha0, in_add_8]; exact hperm_in8)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0, in_add_8, hval_in8, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 1) := by change s0.pc + 4 = _; rw [hpc0]; decide
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 _ (by decide) pc1 dec_1)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_1, in_add_16]; exact hperm_in16)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_1, in_add_16, hval_in16, ite_true, s2])
  have pc2 : s2.pc = word (4096 + 4 * 2) := by change s1.pc + 4 = _; rw [pc1]; decide
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 _ (by decide) pc2 dec_2)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_2, in_add_24]; exact hperm_in24)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_2, in_add_24, hval_in24, ite_true, s3])
  have pc3 : s3.pc = word (4096 + 4 * 3) := by change s2.pc + 4 = _; rw [pc2]; decide
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 _ (by decide) pc3 dec_3)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_3, in_add_32]; exact hperm_in32)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_3, in_add_32, hval_in32, ite_true, s4])
  have pc4 : s4.pc = word (4096 + 4 * 4) := by change s3.pc + 4 = _; rw [pc3]; decide
  have g4 : GuardedRuns regs image s4 s5 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image s4 4 _ (by decide) pc4 dec_4) rfl rfl
  have pc5 : s5.pc = word (4096 + 4 * 5) := by change s4.pc + 4 = _; rw [pc4]; decide
  have g5 : GuardedRuns regs image s5 s6 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image s5 5 _ (by decide) pc5 dec_5) rfl rfl
  have pc6 : s6.pc = word (4096 + 4 * 6) := by change s5.pc + 4 = _; rw [pc5]; decide
  have g6 : GuardedRuns regs image s6 s7 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 6 _ (by decide) pc6 dec_6) rfl rfl
  have pc7 : s7.pc = word (4096 + 4 * 7) := by change s6.pc + 4 = _; rw [pc6]; decide
  have g0_6 := (((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6
  have hs7_x6  : s7.getReg .x6  = s0.getMem (word (DIMENSION_INPUT_BASE + 8)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 8) = _; rw [ha0, in_add_8]
  have hs7_x28 : s7.getReg .x28 = s0.getMem (word (DIMENSION_INPUT_BASE + 24)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 24) = _; rw [ha0, in_add_24]
  have hs7_x30 : s7.getReg .x30 =
      s0.getMem (word (DIMENSION_INPUT_BASE + 8)) * s0.getMem (word (DIMENSION_INPUT_BASE + 32)) -
      s0.getMem (word (DIMENSION_INPUT_BASE + 24)) * s0.getMem (word (DIMENSION_INPUT_BASE + 16)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 8) * s0.getMem (s0.getReg .x10 + signExtend12 32) -
           s0.getMem (s0.getReg .x10 + signExtend12 24) * s0.getMem (s0.getReg .x10 + signExtend12 16) = _
    rw [ha0, in_add_8, in_add_16, in_add_24, in_add_32]
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · -- Case k = 1
    have hm8 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = signedLimb (basis 0 0) 0 := by
      have h := dimensionInitial_limb (p := p) (k := 1) (by omega) hkp image basis 3136 431757 1000 0 0 0 (by omega)
      simpa [s0, iw] using h
    have hout_eq : riscvDimensionOutputBase p 1 = DIMENSION_INPUT_BASE + 16 := by
      interval_cases p <;> decide
    have hm16 : s0.getMem (word (DIMENSION_INPUT_BASE + 16)) = 0#64 :=
      initial_mem_zero_of_ge image basis 3136 431757 1000 _ (by decide) (by omega) (by decide)
    have hm24 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = 0#64 :=
      initial_mem_zero_of_ge image basis 3136 431757 1000 _ (by decide) (by omega) (by decide)
    have hm32 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = 0#64 :=
      initial_mem_zero_of_ge image basis 3136 431757 1000 _ (by decide) (by omega) (by decide)
    have hx6  : s7.getReg .x6 = signedLimb (basis 0 0) 0 := hs7_x6.trans hm8
    have hx30 : s7.getReg .x30 = 0#64 := by rw [hs7_x30, hm16, hm24, hm32]; simp
    let s8 := execInstrBr s7 (.BEQ .x30 .x0 20)
    have g7 : GuardedRuns regs image s7 s8 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s7 7 _ (by decide) pc7 dec_7) rfl rfl
    have pc8 : s8.pc = word (4096 + 4 * 12) := by
      simp [s8, execInstrBr, hx30, show s7.getReg .x0 = 0#64 from rfl, MachineState.setPC, pc7, signExtend13]
      decide
    have ha1_8 : s8.getReg .x11 = word dst := (beq_regs s7 .x30 .x0 20 .x11).trans ha1_7
    have hx6_8 : s8.getReg .x6 = signedLimb (basis 0 0) 0 := (beq_regs s7 .x30 .x0 20 .x6).trans hx6
    have g0_7 := g0_6.thenDo g7
    have hfrom11 := run_from_12 pc8 ha1_8 hdst8 hval_out0 hval_out8
      hperm_out0 hperm_out8 hdst_ne (fuel := 12) (by omega)
    dsimp only at hfrom11 ⊢
    rw [show (20 : Nat) = (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 12 by rfl, g0_7]
    obtain ⟨hexit, hcyc, hmem0, _⟩ := hfrom11
    simp only [Riscv.Execution.charge]
    refine ⟨hexit, ?_, by omega⟩
    have hout : riscvDimensionOutput p 1 431757 1000 (execute image 12 s8 (some regs)).state =
        fun i => basis i 0 := by
      funext i
      fin_cases i
      simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = word dst from rfl, hmem0, hx6_8]
      have hfit := input.2 0 0
      rw [eb] at hfit
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [hout]
    exact short_k1 basis input
  · -- Case k = 2 (so p = 2)
    have hp2 : p = 2 := by omega
    subst hp2
    have hm8  : s0.getMem (word (DIMENSION_INPUT_BASE + 8))  = signedLimb (basis 0 0) 0 := by
      have h := dimensionInitial_limb (p := 2) (k := 2) (by omega) (by omega) image basis 3136 431757 1000 0 0 0 (by omega)
      simpa [s0, iw] using h
    have hm16 : s0.getMem (word (DIMENSION_INPUT_BASE + 16)) = signedLimb (basis 0 1) 0 := by
      have h := dimensionInitial_limb (p := 2) (k := 2) (by omega) (by omega) image basis 3136 431757 1000 0 1 0 (by omega)
      simpa [s0, iw] using h
    have hm24 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = signedLimb (basis 1 0) 0 := by
      have h := dimensionInitial_limb (p := 2) (k := 2) (by omega) (by omega) image basis 3136 431757 1000 1 0 0 (by omega)
      simpa [s0, iw] using h
    have hm32 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = signedLimb (basis 1 1) 0 := by
      have h := dimensionInitial_limb (p := 2) (k := 2) (by omega) (by omega) image basis 3136 431757 1000 1 1 0 (by omega)
      simpa [s0, iw] using h
    have hx6  : s7.getReg .x6  = signedLimb (basis 0 0) 0 := hs7_x6.trans hm8
    have hx28 : s7.getReg .x28 = signedLimb (basis 1 0) 0 := hs7_x28.trans hm24
    have hx30 : s7.getReg .x30 = BitVec.ofInt 64 basis.det := by
      have hdet_eq : basis.det = basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1 := by
        rw [Matrix.det_fin_two]; ring
      rw [hs7_x30, hm8, hm16, hm24, hm32, hdet_eq]
      simp only [signedLimb]
      exact ofInt_mul_sub (basis 0 0) (basis 1 1) (basis 1 0) (basis 0 1)
    have hfit : EntriesFit 17 basis := by simpa [eb] using input.2
    have hdet_bounds : -(2 ^ 35 : Int) < basis.det ∧ basis.det < 2 ^ 35 := by
      have h00 := hfit 0 0; have h01 := hfit 0 1; have h10 := hfit 1 0; have h11 := hfit 1 1
      have hdet_eq : basis.det = basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 := Matrix.det_fin_two basis
      have b00 : -(2 ^ 17 : Int) < basis 0 0 ∧ basis 0 0 < 2 ^ 17 := by omega
      have b01 : -(2 ^ 17 : Int) < basis 0 1 ∧ basis 0 1 < 2 ^ 17 := by omega
      have b10 : -(2 ^ 17 : Int) < basis 1 0 ∧ basis 1 0 < 2 ^ 17 := by omega
      have b11 : -(2 ^ 17 : Int) < basis 1 1 ∧ basis 1 1 < 2 ^ 17 := by omega
      rw [hdet_eq]; constructor <;> nlinarith
    have hdet_toInt : (BitVec.ofInt 64 basis.det).toInt = basis.det :=
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    have hdet_ne0 : s7.getReg .x30 ≠ 0#64 := by
      rw [hx30]
      intro h
      have := congrArg BitVec.toInt h
      rw [hdet_toInt] at this
      exact input.1 this
    let s8  := execInstrBr s7  (.BEQ .x30 .x0 20)
    let s9  := execInstrBr s8  (.LUI .x31 45)
    let s10 := execInstrBr s9  (.ADD .x29 .x30 .x31)
    let s11 := execInstrBr s10 (.SLLI .x31 .x31 1)
    let s12 := execInstrBr s11 (.BGEU .x31 .x29 12)
    have g7 : GuardedRuns regs image s7 s8 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s7 7 _ (by decide) pc7 dec_7) rfl rfl
    have pc8 : s8.pc = word (4096 + 4 * 8) := by
      simp [s8, execInstrBr, hdet_ne0, show s7.getReg .x0 = 0#64 from rfl, MachineState.setPC, pc7]
      decide
    have g8 : GuardedRuns regs image s8 s9 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s8 8 _ (by decide) pc8 dec_8) rfl rfl
    have pc9 : s9.pc = word (4096 + 4 * 9) := by change s8.pc + 4 = _; rw [pc8]; decide
    have g9 : GuardedRuns regs image s9 s10 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s9 9 _ (by decide) pc9 dec_9) rfl rfl
    have pc10 : s10.pc = word (4096 + 4 * 10) := by change s9.pc + 4 = _; rw [pc9]; decide
    have g10 : GuardedRuns regs image s10 s11 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s10 10 _ (by decide) pc10 dec_10) rfl rfl
    have pc11 : s11.pc = word (4096 + 4 * 11) := by change s10.pc + 4 = _; rw [pc10]; decide
    have g11 : GuardedRuns regs image s11 s12 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s11 11 _ (by decide) pc11 dec_11) rfl rfl
    have g0_11 := ((((g0_6.thenDo g7).thenDo g8).thenDo g9).thenDo g10).thenDo g11
    have ha1_8  : s8.getReg .x11  = word dst := (beq_regs s7 .x30 .x0 20 .x11).trans ha1_7
    have ha1_9  : s9.getReg .x11  = word dst := (lui_reg_ne s8 .x31 45 .x11 (by decide)).trans ha1_8
    have ha1_10 : s10.getReg .x11 = word dst := (add_reg_ne s9 .x29 .x30 .x31 .x11 (by decide)).trans ha1_9
    have ha1_11 : s11.getReg .x11 = word dst := (slli_reg_ne s10 .x31 .x31 1 .x11 (by decide)).trans ha1_10
    have ha1_12 : s12.getReg .x11 = word dst := (bgeu_regs s11 .x31 .x29 12 .x11).trans ha1_11
    have hx6_8  : s8.getReg .x6  = signedLimb (basis 0 0) 0 := (beq_regs s7 .x30 .x0 20 .x6).trans hx6
    have hx6_9  : s9.getReg .x6  = signedLimb (basis 0 0) 0 := (lui_reg_ne s8 .x31 45 .x6 (by decide)).trans hx6_8
    have hx6_10 : s10.getReg .x6 = signedLimb (basis 0 0) 0 := (add_reg_ne s9 .x29 .x30 .x31 .x6 (by decide)).trans hx6_9
    have hx6_11 : s11.getReg .x6 = signedLimb (basis 0 0) 0 := (slli_reg_ne s10 .x31 .x31 1 .x6 (by decide)).trans hx6_10
    have hx6_12 : s12.getReg .x6 = signedLimb (basis 0 0) 0 := (bgeu_regs s11 .x31 .x29 12 .x6).trans hx6_11
    have hx28_8  : s8.getReg .x28  = signedLimb (basis 1 0) 0 := (beq_regs s7 .x30 .x0 20 .x28).trans hx28
    have hx28_9  : s9.getReg .x28  = signedLimb (basis 1 0) 0 := (lui_reg_ne s8 .x31 45 .x28 (by decide)).trans hx28_8
    have hx28_10 : s10.getReg .x28 = signedLimb (basis 1 0) 0 := (add_reg_ne s9 .x29 .x30 .x31 .x28 (by decide)).trans hx28_9
    have hx28_11 : s11.getReg .x28 = signedLimb (basis 1 0) 0 := (slli_reg_ne s10 .x31 .x31 1 .x28 (by decide)).trans hx28_10
    have hx28_12 : s12.getReg .x28 = signedLimb (basis 1 0) 0 := (bgeu_regs s11 .x31 .x29 12 .x28).trans hx28_11
    have hs8_x30  : s8.getReg .x30  = BitVec.ofInt 64 basis.det := (beq_regs s7 .x30 .x0 20 .x30).trans hx30
    have hs9_x30  : s9.getReg .x30  = BitVec.ofInt 64 basis.det := (lui_reg_ne s8 .x31 45 .x30 (by decide)).trans hs8_x30
    have hs10_x30 : s10.getReg .x30 = BitVec.ofInt 64 basis.det := (add_reg_ne s9 .x29 .x30 .x31 .x30 (by decide)).trans hs9_x30
    have hs11_x30 : s11.getReg .x30 = BitVec.ofInt 64 basis.det := (slli_reg_ne s10 .x31 .x31 1 .x30 (by decide)).trans hs10_x30
    have hs12_x30 : s12.getReg .x30 = BitVec.ofInt 64 basis.det := (bgeu_regs s11 .x31 .x29 12 .x30).trans hs11_x30
    have hs9_x31 : s9.getReg .x31 = 184320#64 := rfl
    have hs10_x31 : s10.getReg .x31 = 184320#64 := (add_reg_ne s9 .x29 .x30 .x31 .x31 (by decide)).trans hs9_x31
    have hs10_x29 : s10.getReg .x29 = BitVec.ofInt 64 basis.det + 184320#64 := by
      change s9.getReg .x30 + s9.getReg .x31 = _; rw [hs9_x30, hs9_x31]
    have hs11_x29 : s11.getReg .x29 = BitVec.ofInt 64 basis.det + 184320#64 := (slli_reg_ne s10 .x31 .x31 1 .x29 (by decide)).trans hs10_x29
    have hs11_x31 : s11.getReg .x31 = 368640#64 := by
      change s10.getReg .x31 <<< (1 : BitVec 6).toNat = _; rw [hs10_x31]; rfl
    have hmem12 (a : Word) : s12.getMem a = s0.getMem a := by
      rw [bgeu_mem, slli_mem, add_mem, lui_mem, beq_mem]; rfl
    by_cases hcmp : ¬((s11.getReg .x31).ult (s11.getReg .x29) = true)
    · -- Small det: branch at 11 IS taken -> pc = 14
      have hpc12 : s12.pc = word (4096 + 4 * 14) := by
        simp [s12, execInstrBr, hcmp, MachineState.setPC, pc11, signExtend13]; decide
      have htail := run_tail hpc12 ha1_12 hval_out0 hperm_out0 (fuel := 8) (by omega)
      dsimp only at htail ⊢
      rw [show (20 : Nat) = (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 8 by rfl, g0_11]
      obtain ⟨hexit, hcyc, hmem0, hmemOther⟩ := htail
      simp only [Riscv.Execution.charge]
      refine ⟨hexit, ?_, by omega⟩
      have hout : riscvDimensionOutput 2 2 431757 1000 (execute image 8 s12 (some regs)).state =
          ![basis.det, 0] := by
        funext i
        fin_cases i
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 2 2) = word dst from rfl, hmem0, hs12_x30, hdet_toInt]
          rfl
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 2 2 + 8) = word (dst + 8) from rfl, hmemOther _ hdst_ne, hmem12]
          have hm_out8 : s0.getMem (word (dst + 8)) = 0#64 :=
            initial_mem_zero_of_ge image basis 3136 431757 1000 (dst + 8) (by dsimp [dst]; decide) (by dsimp [dst]; omega) (by dsimp [dst]; decide)
          rw [hm_out8]; rfl
      rw [hout]
      rw [hs11_x31, hs11_x29] at hcmp
      have hsmall_int := (bgeu_184320_iff (BitVec.ofInt 64 basis.det) (by rw [hdet_toInt]; omega)
        (by rw [hdet_toInt]; omega)).mp hcmp
      rw [hdet_toInt] at hsmall_int
      exact short_k2_det basis input.1 (by omega)
    · -- Large det: branch at 11 is NOT taken -> pc = 12
      have hpc12 : s12.pc = word (4096 + 4 * 12) := by
        have hcmp' : (s11.getReg .x31).ult (s11.getReg .x29) = true := Classical.not_not.mp hcmp
        simp [s12, execInstrBr, hcmp', MachineState.setPC, pc11]; decide
      have hfrom12 := run_from_12 hpc12 ha1_12 hdst8 hval_out0 hval_out8
        hperm_out0 hperm_out8 hdst_ne (fuel := 8) (by omega)
      dsimp only at hfrom12 ⊢
      rw [show (20 : Nat) = (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 8 by rfl, g0_11]
      obtain ⟨hexit, hcyc, hmem0, hmem8⟩ := hfrom12
      simp only [Riscv.Execution.charge]
      refine ⟨hexit, ?_, by omega⟩
      have hout : riscvDimensionOutput 2 2 431757 1000 (execute image 8 s12 (some regs)).state =
          fun i => basis i 0 := by
        funext i
        fin_cases i
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 2 2) = word dst from rfl, hmem0, hx6_12]
          have := hfit 0 0
          exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 2 2 + 8) = word (dst + 8) from rfl, hmem8, hx28_12]
          have := hfit 1 0
          exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
      rw [hout]
      rw [hs11_x31, hs11_x29] at hcmp
      have hlarge_int : ¬(-(184320 : Int) ≤ basis.det ∧ basis.det ≤ 184320) := by
        intro h; rw [← hdet_toInt] at h
        exact hcmp ((bgeu_184320_iff (BitVec.ofInt 64 basis.det) (by rw [hdet_toInt]; omega)
          (by rw [hdet_toInt]; omega)).mpr h)
      exact short_k2_col0 basis input.1 hfit (by omega)

end HermiteSVP.Cramer2D
