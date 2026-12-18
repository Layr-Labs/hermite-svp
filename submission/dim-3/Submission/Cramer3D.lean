import Submission.Input

set_option maxRecDepth 40000
set_option maxHeartbeats 800000

namespace HermiteSVP.Cramer3D

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def image : Image := ⟨[
  0x00853303, -- 0:  ld   x6, 8(x10)
  0x01053383, -- 1:  ld   x7, 16(x10)
  0x01853403, -- 2:  ld   x8, 24(x10)
  0x02053483, -- 3:  ld   x9, 32(x10)
  0xffe60293, -- 4:  addi x5, x12, -2
  0x06d29c63, -- 5:  bne  x5, x13, +120 (-> 35)
  0x02853703, -- 6:  ld   x14, 40(x10)
  0x03053783, -- 7:  ld   x15, 48(x10)
  0x03853803, -- 8:  ld   x16, 56(x10)
  0x04053883, -- 9:  ld   x17, 64(x10)
  0x04853903, -- 10: ld   x18, 72(x10)
  0x032709b3, -- 11: mul  x19, x14, x18
  0x03178a33, -- 12: mul  x20, x15, x17
  0x414989b3, -- 13: sub  x19, x19, x20
  0x033309b3, -- 14: mul  x19, x6, x19
  0x03248a33, -- 15: mul  x20, x9, x18
  0x03078ab3, -- 16: mul  x21, x15, x16
  0x415a0a33, -- 17: sub  x20, x20, x21
  0x03438a33, -- 18: mul  x20, x7, x20
  0x41498f33, -- 19: sub  x30, x19, x20
  0x031489b3, -- 20: mul  x19, x9, x17
  0x03070a33, -- 21: mul  x20, x14, x16
  0x414989b3, -- 22: sub  x19, x19, x20
  0x033409b3, -- 23: mul  x19, x8, x19
  0x013f0f33, -- 24: add  x30, x30, x19
  0x00037fb7, -- 25: lui  x31, 55
  0x01ff0eb3, -- 26: add  x29, x30, x31
  0x001f9f93, -- 27: slli x31, x31, 1
  0x01dff863, -- 28: bgeu x31, x29, +16 (-> 32)
  0x0095b423, -- 29: sd   x9, 8(x11)
  0x0105b823, -- 30: sd   x16, 16(x11)
  0x00030f13, -- 31: addi x30, x6, 0
  0x01e5b023, -- 32: sd   x30, 0(x11)
  0x00000513, -- 33: addi x10, x0, 0
  0x00000073, -- 34: ecall
  0x02930f33, -- 35: mul  x30, x6, x9
  0x02740fb3, -- 36: mul  x31, x8, x7
  0x41ff0f33, -- 37: sub  x30, x30, x31
  0x00100293, -- 38: addi x5, x0, 1
  0x000f0863, -- 39: beq  x30, x0, +16 (-> 43)
  0x02ef1f93, -- 40: slli x31, x30, 46
  0x42efdf93, -- 41: srai x31, x31, 46
  0xfdef8ce3, -- 42: beq  x31, x30, -40 (-> 32)
  0x0085b423, -- 43: sd   x8, 8(x11)
  0x00030f13, -- 44: addi x30, x6, 0
  0xfc0006e3  -- 45: beq  x0, x0, -52 (-> 32)
], []⟩

private abbrev word := BitVec.ofNat 64

private theorem se12_0 : signExtend12 0 = 0#64 := rfl
private theorem in_add_8  : word DIMENSION_INPUT_BASE + signExtend12 8  = word (DIMENSION_INPUT_BASE + 8)  := rfl
private theorem in_add_16 : word DIMENSION_INPUT_BASE + signExtend12 16 = word (DIMENSION_INPUT_BASE + 16) := rfl
private theorem in_add_24 : word DIMENSION_INPUT_BASE + signExtend12 24 = word (DIMENSION_INPUT_BASE + 24) := rfl
private theorem in_add_32 : word DIMENSION_INPUT_BASE + signExtend12 32 = word (DIMENSION_INPUT_BASE + 32) := rfl
private theorem in_add_40 : word DIMENSION_INPUT_BASE + signExtend12 40 = word (DIMENSION_INPUT_BASE + 40) := rfl
private theorem in_add_48 : word DIMENSION_INPUT_BASE + signExtend12 48 = word (DIMENSION_INPUT_BASE + 48) := rfl
private theorem in_add_56 : word DIMENSION_INPUT_BASE + signExtend12 56 = word (DIMENSION_INPUT_BASE + 56) := rfl
private theorem in_add_64 : word DIMENSION_INPUT_BASE + signExtend12 64 = word (DIMENSION_INPUT_BASE + 64) := rfl
private theorem in_add_72 : word DIMENSION_INPUT_BASE + signExtend12 72 = word (DIMENSION_INPUT_BASE + 72) := rfl

-- Generic register/memory preservation lemmas
private theorem setReg_getReg_ne (s : State) (rd r : Reg) (v : Word) (hne : r ≠ rd) :
    (s.setReg rd v).getReg r = s.getReg r := by
  dsimp [MachineState.getReg, MachineState.setReg]
  cases r <;> cases rd <;> simp_all

private theorem setReg_getReg_eq (s : State) (rd : Reg) (v : Word) (hne : rd ≠ .x0) :
    (s.setReg rd v).getReg rd = v := by
  dsimp [MachineState.getReg, MachineState.setReg]
  cases rd <;> simp_all

private theorem setReg_getMem (s : State) (rd : Reg) (v a : Word) :
    (s.setReg rd v).getMem a = s.getMem a := by
  dsimp [MachineState.getMem, MachineState.setReg]; cases rd <;> rfl

private theorem setPC_getReg (s : State) (p : Word) (r : Reg) :
    (s.setPC p).getReg r = s.getReg r := rfl

private theorem setMem_getReg (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

private theorem setPC_getMem (s : State) (p a : Word) :
    (s.setPC p).getMem a = s.getMem a := rfl

private theorem beq_regs (s : State) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ r1 r2 imm)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> rfl

private theorem beq_mem (s : State) (r1 r2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ r1 r2 imm)).getMem a = s.getMem a := by
  dsimp [execInstrBr]; split <;> rfl

private theorem bne_regs (s : State) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE r1 r2 imm)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> rfl

private theorem bne_mem (s : State) (r1 r2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BNE r1 r2 imm)).getMem a = s.getMem a := by
  dsimp [execInstrBr]; split <;> rfl

private theorem bgeu_regs (s : State) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BGEU r1 r2 imm)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> rfl

private theorem bgeu_mem (s : State) (r1 r2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BGEU r1 r2 imm)).getMem a = s.getMem a := by
  dsimp [execInstrBr]; split <;> rfl

private theorem initial_mem_zero_of_ge {p k : Nat} (img : Riscv.Image) (basis : Basis k)
    (S a b addr : Nat) (haddr : addr < 2 ^ 64) (hge : riscvDimensionOutputBase p k ≤ addr)
    (hdata : addr < Riscv.dataBase img) :
    (riscvDimensionInitial p img basis S a b).getMem (word addr) = 0#64 := by
  have hmod : addr % 18446744073709551616 = addr := Nat.mod_eq_of_lt haddr
  unfold riscvDimensionInitial
  dsimp only
  simp only [MachineState.getMem, MachineState.setReg, word, BitVec.toNat_ofNat, hmod]
  split_ifs <;> first | rfl | omega

private theorem slli_srai_46_iff (D : BitVec 64) :
    ((D <<< 46).sshiftRight 46 = D) ↔ (-(2 ^ 17 : Int) ≤ D.toInt ∧ D.toInt < 2 ^ 17) := by
  rw [← BitVec.toInt_inj]
  have hshr : ((D <<< 46).sshiftRight 46).toInt = (D <<< 46).toInt / ((2 ^ 46 : Nat) : Int) := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hshl : (D <<< 46).toNat = (D.toNat % 2 ^ 18) * 2 ^ 46 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hlt := D.isLt
    omega
  have hD : D.toInt = if 2 * D.toNat < 2 ^ 64 then (D.toNat : Int) else (D.toNat : Int) - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond D
  have hS : (D <<< 46).toInt =
      if 2 * (D <<< 46).toNat < 2 ^ 64 then ((D <<< 46).toNat : Int) else ((D <<< 46).toNat : Int) - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond (D <<< 46)
  have hlt : D.toNat < 2 ^ 64 := D.isLt
  rw [hshr, hS, hshl, hD]
  split_ifs <;> omega

-- Unsigned range check: ¬(450560#64.ult (D + 225280#64)) ↔ |D.toInt| ≤ 225280 (for |D.toInt| < 2^60).
private theorem bgeu_225280_iff (D : BitVec 64)
    (hlo : -(2 ^ 60 : Int) ≤ D.toInt) (hhi : D.toInt < 2 ^ 60) :
    (¬((450560#64).ult (D + 225280#64) = true)) ↔ (-(225280 : Int) ≤ D.toInt ∧ D.toInt ≤ 225280) := by
  have hD : D.toInt = if 2 * D.toNat < 2 ^ 64 then (D.toNat : Int) else (D.toNat : Int) - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond D
  have hult : ((450560#64).ult (D + 225280#64) = true) ↔ 450560 < (D + 225280#64).toNat := by
    simp [BitVec.ult]
  have hadd : (D + 225280#64).toNat = (D.toNat + 225280) % 2 ^ 64 := by
    rw [BitVec.toNat_add]; rfl
  have hlt := D.isLt
  rw [hult, hadd, hD] at *
  split_ifs at hlo hhi ⊢ <;> omega

private theorem ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, Int.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]

-- Shared epilogue at 32..34: sd x30, 0(x11); addi x10, x0, 0; ecall (requires x5 = 1). 3 steps, 3 cycles.
private theorem run_write_d {regions : MemoryRegions} {s : State} {dst : Nat}
    (hpc : s.pc = word (4096 + 4 * 32))
    (hx5 : s.getReg .x5 = 1#64)
    (hdst : s.getReg .x11 = word dst)
    (hvalid : accessValid (word dst) 8 = true)
    (hperm : regions.permits image (word dst).toNat 8 true = true)
    {fuel : Nat} (hfuel : 3 ≤ fuel) :
    let r := execute image fuel s (some regions)
    r.exit = .success ∧ r.cycles = 3 ∧
      r.state.getMem (word dst) = s.getReg .x30 ∧
      (∀ addr, addr ≠ word dst → r.state.getMem addr = s.getMem addr) := by
  let s1 := execInstrBr s (.SD .x11 .x30 0)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have h32 : GuardedRuns regions image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 32 (.base (.SD .x11 .x30 0)) (by decide) hpc rfl)
      (by simp only [instructionMemoryAllowed, memAccess, hdst, se12_0, BitVec.add_zero]; exact hperm)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst, se12_0, BitVec.add_zero, hvalid, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 33) := by change s.pc + 4 = _; rw [hpc]; decide
  have h33 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 33 _ (by decide) pc1 rfl) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * 34) := by change s1.pc + 4 = _; rw [pc1]; decide
  have hx5_2 : s2.getReg .x5 = 1#64 := by
    simp [s2, s1, execInstrBr, setPC_getReg, setReg_getReg_ne, setMem_getReg, hx5]
  have hx10_2 : s2.getReg .x10 = 0#64 := rfl
  have hsteps := h32.thenDo h33
  have hhalt := hsteps.halt_success (fetch_of_code image s2 34 _ (by decide) pc2 rfl)
    hx5_2 hx10_2 (fuel - 3)
  dsimp only
  rw [show fuel = (1 + 1) + (fuel - 3 + 1) by omega, hhalt]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change (s.setMem (s.getReg .x11 + signExtend12 0) (s.getReg .x30)).getMem (word dst) = s.getReg .x30
    rw [hdst, se12_0, BitVec.add_zero]; simp [MachineState.getMem, MachineState.setMem]
  · intro addr hne
    change (s.setMem (s.getReg .x11 + signExtend12 0) (s.getReg .x30)).getMem addr = s.getMem addr
    rw [hdst, se12_0, BitVec.add_zero]; simp [MachineState.getMem, MachineState.setMem, hne]

-- Tail from 43 (k=1,2 col0): sd x8, 8(x11); addi x30, x6, 0; beq x0, x0, -52 -> write_d. 6 steps, 6 cycles.
private theorem run_k12_col0 {regions : MemoryRegions} {s : State} {dst : Nat}
    (hpc : s.pc = word (4096 + 4 * 43))
    (hx5 : s.getReg .x5 = 1#64)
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
      r.state.getMem (word (dst + 8)) = s.getReg .x8 := by
  let s1 := execInstrBr s (.SD .x11 .x8 8)
  let s2 := execInstrBr s1 (.ADDI .x30 .x6 0)
  let s3 := execInstrBr s2 (.BEQ .x0 .x0 (-52))
  have h43 : GuardedRuns regions image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 43 (.base (.SD .x11 .x8 8)) (by decide) hpc rfl)
      (by simp only [instructionMemoryAllowed, memAccess, hdst, hdst8]; exact hperm8)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst, hdst8, hvalid8, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 44) := by change s.pc + 4 = _; rw [hpc]; decide
  have h44 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 44 _ (by decide) pc1 rfl) rfl rfl
  have pc2 : s2.pc = word (4096 + 4 * 45) := by change s1.pc + 4 = _; rw [pc1]; decide
  have h45 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 45 _ (by decide) pc2 rfl) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * 32) := by
    simp [s3, execInstrBr, MachineState.setPC, pc2, signExtend13]; decide
  have hx5_3 : s3.getReg .x5 = 1#64 := by
    rw [beq_regs]; simp [s2, s1, execInstrBr, setPC_getReg, setReg_getReg_ne, setMem_getReg, hx5]
  have hdst_3 : s3.getReg .x11 = word dst := by
    rw [beq_regs]; simp [s2, s1, execInstrBr, setPC_getReg, setReg_getReg_ne, setMem_getReg, hdst]
  have htail := run_write_d pc3 hx5_3 hdst_3 hvalid0 hperm0 (fuel := fuel - 3) (by omega)
  dsimp only at htail ⊢
  rw [show fuel = (1 + 1 + 1) + (fuel - 3) by omega, (h43.thenDo h44).thenDo h45]
  obtain ⟨hexit, hcyc, hmem0, hmemOther⟩ := htail
  simp only [Riscv.Execution.charge]
  refine ⟨hexit, by omega, ?_, ?_⟩
  · rw [hmem0, beq_regs]
    change s.getReg .x6 + signExtend12 0 = s.getReg .x6
    rw [se12_0, BitVec.add_zero]
  · rw [hmemOther _ hne, beq_mem]
    have hm2 : s2.getMem (word (dst + 8)) = s1.getMem (word (dst + 8)) := by simp [s2, execInstrBr, setPC_getMem, setReg_getMem]
    rw [hm2]
    change (s.setMem (s.getReg .x11 + signExtend12 8) (s.getReg .x8)).getMem (word (dst + 8)) = s.getReg .x8
    rw [hdst, hdst8]; simp [MachineState.getMem, MachineState.setMem]

-- Hermite short vector lemmas for gamma = 373101 / 100
theorem short_k1 {p : Nat} (basis : Basis 1) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 373101 100 basis (fun i => basis i 0) := by
  obtain ⟨hdet, _⟩ := input
  refine ⟨?_, ?_, ?_⟩
  · intro hzero; exact hdet (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun hzero i))
  · refine ⟨fun _ => 1, fun i => by simp⟩
  · unfold HermiteLengthBound squaredNorm
    have hdet1 : basis.det = basis 0 0 := Matrix.det_fin_one basis
    simp only [Fin.sum_univ_one, hdet1, Int.cast_pow, Nat.cast_one, inv_one, Real.rpow_one]
    rw [Real.sqrt_sq_eq_abs]
    have hnonneg : (0 : ℝ) ≤ |(basis 0 0 : ℝ)| := abs_nonneg _
    have hcast : (|(basis 0 0 : Int)| : ℝ) = |(basis 0 0 : ℝ)| := by exact_mod_cast Int.cast_abs
    rw [hcast]; nlinarith

theorem short_k2_det (basis : Basis 2) (hdet : basis.det ≠ 0) (hsmall : basis.det.natAbs ≤ 131072) :
    HermiteShortVector 373101 100 basis ![basis.det, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero; exact hdet (congrFun hzero 0)
  · refine ⟨![basis 1 1, -basis 1 0], fun i => ?_⟩
    fin_cases i
    · simp [Fin.sum_univ_two, Matrix.det_fin_two]; ring
    · simp [Fin.sum_univ_two]; ring
  · unfold HermiteLengthBound squaredNorm
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Int.cast_pow]
    rw [Real.sqrt_sq_eq_abs]
    have hpos : (0 : ℝ) < |(basis.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
    have hle : |(basis.det : ℝ)| ≤ 131072 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hsmall
    have hsqrt : Real.sqrt |(basis.det : ℝ)| ≤ (373101 : ℝ) / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> [norm_num; nlinarith]
    have hcast2 : ((2 : Nat) : ℝ)⁻¹ = (1 : ℝ) / 2 := by norm_num
    have habs_cast : (|basis.det| : ℝ) = |(basis.det : ℝ)| := by exact_mod_cast Int.cast_abs
    rw [hcast2, habs_cast, ← Real.sqrt_eq_rpow]
    have hmul : |(basis.det : ℝ)| = Real.sqrt |(basis.det : ℝ)| * Real.sqrt |(basis.det : ℝ)| :=
      (Real.mul_self_sqrt hpos.le).symm
    conv_lhs => rw [hmul]
    norm_num only [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)

theorem short_k2_col0 (basis : Basis 2) (hdet : basis.det ≠ 0)
    (hentries : EntriesFit 17 basis) (hlarge : 131072 ≤ basis.det.natAbs) :
    HermiteShortVector 373101 100 basis (fun i => basis i 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero; exact hdet (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun hzero i))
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
    have hdet_ge : (131072 : ℝ) ≤ |(basis.det : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hlarge
    have hcast2 : ((2 : Nat) : ℝ)⁻¹ = (1 : ℝ) / 2 := by norm_num
    have habs_cast : (|basis.det| : ℝ) = |(basis.det : ℝ)| := by exact_mod_cast Int.cast_abs
    rw [hcast2, habs_cast, ← Real.sqrt_eq_rpow]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    norm_num only [Nat.cast_ofNat]
    nlinarith

-- 3D small det: |det B| <= 225280 -> (det B, 0, 0) has ratio |det B|^(2/3) <= 373101/100
theorem short_k3_det (basis : Basis 3) (hdet : basis.det ≠ 0) (hsmall : basis.det.natAbs ≤ 225280) :
    HermiteShortVector 373101 100 basis ![basis.det, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero; exact hdet (congrFun hzero 0)
  · refine ⟨![basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1,
              basis 1 2 * basis 2 0 - basis 1 0 * basis 2 2,
              basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0], fun i => ?_⟩
    fin_cases i
    · simp [Fin.sum_univ_three, Matrix.det_fin_three]; ring
    · simp [Fin.sum_univ_three]; ring
    · simp [Fin.sum_univ_three]; ring
  · unfold HermiteLengthBound squaredNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Int.cast_pow]
    rw [Real.sqrt_sq_eq_abs]
    have habs_cast : (|basis.det| : ℝ) = |(basis.det : ℝ)| := by exact_mod_cast Int.cast_abs
    rw [habs_cast]
    set D : ℝ := |(basis.det : ℝ)|
    have hD_pos : 0 < D := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
    have hD_le : D ≤ 225280 := by
      dsimp [D]; rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hsmall
    -- Prove D <= (373101/100) * D^(1/3) by cubing both sides: D^3 <= (373101/100)^3 * D
    have hcube : D ^ 3 ≤ (((373101 : Nat) : ℝ) / ((100 : Nat) : ℝ) * D ^ (((3 : Nat) : ℝ)⁻¹)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast (D ^ (((3 : Nat) : ℝ)⁻¹)) 3, ← Real.rpow_mul hD_pos.le]
      have hexp : (((3 : Nat) : ℝ)⁻¹) * ((3 : Nat) : ℝ) = 1 := by norm_num
      rw [hexp, Real.rpow_one]
      have hD2 : D ^ 2 ≤ (225280 : ℝ) ^ 2 := by nlinarith
      have hnum : (225280 : ℝ) ^ 2 ≤ (((373101 : Nat) : ℝ) / ((100 : Nat) : ℝ)) ^ 3 := by norm_num
      calc D ^ 3 = D ^ 2 * D := by ring
        _ ≤ (((373101 : Nat) : ℝ) / ((100 : Nat) : ℝ)) ^ 3 * D :=
            mul_le_mul_of_nonneg_right (hD2.trans hnum) hD_pos.le
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube

-- 3D large det: |det B| >= 225281 -> col 0 has ratio <= sqrt(3)*131071 / 225281^(1/3) <= 373101/100
theorem short_k3_col0 (basis : Basis 3) (hdet : basis.det ≠ 0)
    (hentries : EntriesFit 17 basis) (hlarge : 225281 ≤ basis.det.natAbs) :
    HermiteShortVector 373101 100 basis (fun i => basis i 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero; exact hdet (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun hzero i))
  · refine ⟨![1, 0, 0], fun i => by simp [Fin.sum_univ_three]⟩
  · unfold HermiteLengthBound squaredNorm
    have hsq (i : Fin 3) : (basis i 0 : ℝ) ^ 2 ≤ (131071 : ℝ) ^ 2 := by
      have hi : (basis i 0).natAbs ≤ 131071 := Nat.lt_succ_iff.mp (hentries i 0)
      have h1 : (basis i 0) ^ 2 ≤ 131071 ^ 2 := by
        rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi) 2
      exact_mod_cast h1
    have hsum : ((∑ i : Fin 3, basis i 0 ^ 2 : Int) : ℝ) ≤ 3 * (131071 : ℝ) ^ 2 := by
      simp only [Fin.sum_univ_three, Int.cast_add, Int.cast_pow]
      linarith [hsq 0, hsq 1, hsq 2]
    have habs_cast : (|basis.det| : ℝ) = |(basis.det : ℝ)| := by exact_mod_cast Int.cast_abs
    rw [habs_cast]
    set D : ℝ := |(basis.det : ℝ)|
    have hD_ge : (225281 : ℝ) ≤ D := by
      dsimp [D]; rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hlarge
    have hD_pos : 0 < D := by linarith
    -- Prove sqrt(S) <= (373101/100) * D^(1/3) by raising both sides to the 6th power: S^3 <= (373101/100)^6 * D^2
    have hsum_nonneg : (0 : ℝ) ≤ ((∑ i : Fin 3, basis i 0 ^ 2 : Int) : ℝ) := by
      simp only [Fin.sum_univ_three, Int.cast_add, Int.cast_pow]; positivity
    have h6 : (Real.sqrt ((∑ i : Fin 3, basis i 0 ^ 2 : Int) : ℝ)) ^ 6 ≤
        (((373101 : Nat) : ℝ) / ((100 : Nat) : ℝ) * D ^ (((3 : Nat) : ℝ)⁻¹)) ^ 6 := by
      have hlhs : (Real.sqrt ((∑ i : Fin 3, basis i 0 ^ 2 : Int) : ℝ)) ^ 6 =
          (((∑ i : Fin 3, basis i 0 ^ 2 : Int) : ℝ)) ^ 3 := by
        rw [show (6 : Nat) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hsum_nonneg]
      have hrhs : (((373101 : Nat) : ℝ) / ((100 : Nat) : ℝ) * D ^ (((3 : Nat) : ℝ)⁻¹)) ^ 6 =
          (((373101 : Nat) : ℝ) / ((100 : Nat) : ℝ)) ^ 6 * D ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (D ^ (((3 : Nat) : ℝ)⁻¹)) 6, ← Real.rpow_mul hD_pos.le]
        have hexp : (((3 : Nat) : ℝ)⁻¹) * ((6 : Nat) : ℝ) = (2 : Nat) := by norm_num
        rw [hexp, Real.rpow_natCast]
      rw [hlhs, hrhs]
      have hS3 : (((∑ i : Fin 3, basis i 0 ^ 2 : Int) : ℝ)) ^ 3 ≤ (3 * (131071 : ℝ) ^ 2) ^ 3 :=
        pow_le_pow_left₀ hsum_nonneg hsum 3
      have hD2 : (225281 : ℝ) ^ 2 ≤ D ^ 2 := by nlinarith
      have hnum : (3 * (131071 : ℝ) ^ 2) ^ 3 ≤ (((373101 : Nat) : ℝ) / ((100 : Nat) : ℝ)) ^ 6 * (225281 : ℝ) ^ 2 := by
        norm_num
      exact hS3.trans (hnum.trans (mul_le_mul_of_nonneg_left hD2 (by positivity)))
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) h6

-- Full execution theorem for all 1 <= k <= p <= 3.

-- Opaque kernel barrier 1: steps 11..19 (9 instructions, 15 cycles)
private theorem run_k3_11_19 {regs : MemoryRegions} {u11 : State} {basis : Basis 3}
    (pu11 : u11.pc = word (4096 + 4 * 11))
    (hu11_x6  : u11.getReg .x6  = BitVec.ofInt 64 (basis 0 0))
    (hu11_x7  : u11.getReg .x7  = BitVec.ofInt 64 (basis 0 1))
    (hu11_x9  : u11.getReg .x9  = BitVec.ofInt 64 (basis 1 0))
    (hu11_x14 : u11.getReg .x14 = BitVec.ofInt 64 (basis 1 1))
    (hu11_x15 : u11.getReg .x15 = BitVec.ofInt 64 (basis 1 2))
    (hu11_x16 : u11.getReg .x16 = BitVec.ofInt 64 (basis 2 0))
    (hu11_x17 : u11.getReg .x17 = BitVec.ofInt 64 (basis 2 1))
    (hu11_x18 : u11.getReg .x18 = BitVec.ofInt 64 (basis 2 2)) :
    ∃ v20 : State,
      GuardedRuns regs image u11 v20 9 15 ∧
      v20.pc = word (4096 + 4 * 20) ∧
      v20.getReg .x30 = BitVec.ofInt 64
        (basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1) -
         basis 0 1 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0)) ∧
      (∀ r : Reg, r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x30 → v20.getReg r = u11.getReg r) ∧
      (∀ a : Word, v20.getMem a = u11.getMem a) := by
  let v12 := execInstrBr u11 (.MUL .x19 .x14 .x18)
  let v13 := execInstrBr v12 (.MUL .x20 .x15 .x17)
  let v14 := execInstrBr v13 (.SUB .x19 .x19 .x20)
  let v15 := execInstrBr v14 (.MUL .x19 .x6 .x19)
  let v16 := execInstrBr v15 (.MUL .x20 .x9 .x18)
  let v17 := execInstrBr v16 (.MUL .x21 .x15 .x16)
  let v18 := execInstrBr v17 (.SUB .x20 .x20 .x21)
  let v19 := execInstrBr v18 (.MUL .x20 .x7 .x20)
  let v20 := execInstrBr v19 (.SUB .x30 .x19 .x20)
  have gv11 : GuardedRuns regs image u11 v12 1 2 := GuardedRuns.ordinary (fetch_of_code image u11 11 _ (by decide) pu11 rfl) rfl rfl
  have pv12 : v12.pc = word (4096 + 4 * 12) := by change u11.pc + 4 = _; rw [pu11]; decide
  have gv12 : GuardedRuns regs image v12 v13 1 2 := GuardedRuns.ordinary (fetch_of_code image v12 12 _ (by decide) pv12 rfl) rfl rfl
  have pv13 : v13.pc = word (4096 + 4 * 13) := by change v12.pc + 4 = _; rw [pv12]; decide
  have gv13 : GuardedRuns regs image v13 v14 1 1 := GuardedRuns.ordinary (fetch_of_code image v13 13 _ (by decide) pv13 rfl) rfl rfl
  have pv14 : v14.pc = word (4096 + 4 * 14) := by change v13.pc + 4 = _; rw [pv13]; decide
  have gv14 : GuardedRuns regs image v14 v15 1 2 := GuardedRuns.ordinary (fetch_of_code image v14 14 _ (by decide) pv14 rfl) rfl rfl
  have pv15 : v15.pc = word (4096 + 4 * 15) := by change v14.pc + 4 = _; rw [pv14]; decide
  have gv15 : GuardedRuns regs image v15 v16 1 2 := GuardedRuns.ordinary (fetch_of_code image v15 15 _ (by decide) pv15 rfl) rfl rfl
  have pv16 : v16.pc = word (4096 + 4 * 16) := by change v15.pc + 4 = _; rw [pv15]; decide
  have gv16 : GuardedRuns regs image v16 v17 1 2 := GuardedRuns.ordinary (fetch_of_code image v16 16 _ (by decide) pv16 rfl) rfl rfl
  have pv17 : v17.pc = word (4096 + 4 * 17) := by change v16.pc + 4 = _; rw [pv16]; decide
  have gv17 : GuardedRuns regs image v17 v18 1 1 := GuardedRuns.ordinary (fetch_of_code image v17 17 _ (by decide) pv17 rfl) rfl rfl
  have pv18 : v18.pc = word (4096 + 4 * 18) := by change v17.pc + 4 = _; rw [pv17]; decide
  have gv18 : GuardedRuns regs image v18 v19 1 2 := GuardedRuns.ordinary (fetch_of_code image v18 18 _ (by decide) pv18 rfl) rfl rfl
  have pv19 : v19.pc = word (4096 + 4 * 19) := by change v18.pc + 4 = _; rw [pv18]; decide
  have gv19 : GuardedRuns regs image v19 v20 1 1 := GuardedRuns.ordinary (fetch_of_code image v19 19 _ (by decide) pv19 rfl) rfl rfl
  have pv20 : v20.pc = word (4096 + 4 * 20) := by change v19.pc + 4 = _; rw [pv19]; decide
  have g_11_19 := (((((((gv11.thenDo gv12).thenDo gv13).thenDo gv14).thenDo gv15).thenDo gv16).thenDo gv17).thenDo gv18).thenDo gv19
  have hv12_19 : v12.getReg .x19 = BitVec.ofInt 64 (basis 1 1 * basis 2 2) := by
    simp [v12, execInstrBr, setPC_getReg, setReg_getReg_eq, hu11_x14, hu11_x18, BitVec.ofInt_mul]
  have hv13_20 : v13.getReg .x20 = BitVec.ofInt 64 (basis 1 2 * basis 2 1) := by
    simp [v13, v12, execInstrBr, setPC_getReg, setReg_getReg_eq, setReg_getReg_ne, hu11_x15, hu11_x17, BitVec.ofInt_mul]
  have hv14_19 : v14.getReg .x19 = BitVec.ofInt 64 (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1) := by
    have h19 : v13.getReg .x19 = BitVec.ofInt 64 (basis 1 1 * basis 2 2) := by simp [v13, execInstrBr, setPC_getReg, setReg_getReg_ne, hv12_19]
    simp [v14, execInstrBr, setPC_getReg, setReg_getReg_eq, h19, hv13_20, ofInt_sub]
  have hv15_19 : v15.getReg .x19 = BitVec.ofInt 64 (basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1)) := by
    have h6 : v14.getReg .x6 = BitVec.ofInt 64 (basis 0 0) := by simp [v14, v13, v12, execInstrBr, setPC_getReg, setReg_getReg_ne, hu11_x6]
    simp [v15, execInstrBr, setPC_getReg, setReg_getReg_eq, h6, hv14_19, BitVec.ofInt_mul]
  have hv16_20 : v16.getReg .x20 = BitVec.ofInt 64 (basis 1 0 * basis 2 2) := by
    have h9 : v15.getReg .x9 = BitVec.ofInt 64 (basis 1 0) := by simp [v15, v14, v13, v12, execInstrBr, setPC_getReg, setReg_getReg_ne, hu11_x9]
    have h18 : v15.getReg .x18 = BitVec.ofInt 64 (basis 2 2) := by simp [v15, v14, v13, v12, execInstrBr, setPC_getReg, setReg_getReg_ne, hu11_x18]
    simp [v16, execInstrBr, setPC_getReg, setReg_getReg_eq, h9, h18, BitVec.ofInt_mul]
  have hv17_21 : v17.getReg .x21 = BitVec.ofInt 64 (basis 1 2 * basis 2 0) := by
    have h15 : v16.getReg .x15 = BitVec.ofInt 64 (basis 1 2) := by simp [v16, v15, v14, v13, v12, execInstrBr, setPC_getReg, setReg_getReg_ne, hu11_x15]
    have h16 : v16.getReg .x16 = BitVec.ofInt 64 (basis 2 0) := by simp [v16, v15, v14, v13, v12, execInstrBr, setPC_getReg, setReg_getReg_ne, hu11_x16]
    simp [v17, execInstrBr, setPC_getReg, setReg_getReg_eq, h15, h16, BitVec.ofInt_mul]
  have hv18_20 : v18.getReg .x20 = BitVec.ofInt 64 (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0) := by
    have h20 : v17.getReg .x20 = BitVec.ofInt 64 (basis 1 0 * basis 2 2) := by simp [v17, execInstrBr, setPC_getReg, setReg_getReg_ne, hv16_20]
    simp [v18, execInstrBr, setPC_getReg, setReg_getReg_eq, h20, hv17_21, ofInt_sub]
  have hv19_20 : v19.getReg .x20 = BitVec.ofInt 64 (basis 0 1 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0)) := by
    have h7 : v18.getReg .x7 = BitVec.ofInt 64 (basis 0 1) := by simp [v18, v17, v16, v15, v14, v13, v12, execInstrBr, setPC_getReg, setReg_getReg_ne, hu11_x7]
    simp [v19, execInstrBr, setPC_getReg, setReg_getReg_eq, h7, hv18_20, BitVec.ofInt_mul]
  have hv20_30 : v20.getReg .x30 = BitVec.ofInt 64
      (basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1) -
       basis 0 1 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0)) := by
    have h19 : v19.getReg .x19 = BitVec.ofInt 64 (basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1)) := by
      simp [v19, v18, v17, v16, execInstrBr, setPC_getReg, setReg_getReg_ne, hv15_19]
    simp [v20, execInstrBr, setPC_getReg, setReg_getReg_eq, h19, hv19_20, ofInt_sub]
  refine ⟨v20, g_11_19, pv20, hv20_30, ?_, ?_⟩
  · intro r h19 h20 h21 h30
    simp only [v20, v19, v18, v17, v16, v15, v14, v13, v12, execInstrBr, setPC_getReg,
      setReg_getReg_ne _ _ _ _ h19, setReg_getReg_ne _ _ _ _ h20,
      setReg_getReg_ne _ _ _ _ h21, setReg_getReg_ne _ _ _ _ h30]
  · intro a
    simp only [v20, v19, v18, v17, v16, v15, v14, v13, v12, execInstrBr, setPC_getMem, setReg_getMem]

-- Opaque kernel barrier 2: steps 20..28 (9 instructions, 12 cycles)
private theorem run_k3_20_28 {regs : MemoryRegions} {v20 : State} {basis : Basis 3}
    (pv20 : v20.pc = word (4096 + 4 * 20))
    (hv20_30 : v20.getReg .x30 = BitVec.ofInt 64
      (basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1) -
       basis 0 1 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0)))
    (hv20_x8  : v20.getReg .x8  = BitVec.ofInt 64 (basis 0 2))
    (hv20_x9  : v20.getReg .x9  = BitVec.ofInt 64 (basis 1 0))
    (hv20_x14 : v20.getReg .x14 = BitVec.ofInt 64 (basis 1 1))
    (hv20_x16 : v20.getReg .x16 = BitVec.ofInt 64 (basis 2 0))
    (hv20_x17 : v20.getReg .x17 = BitVec.ofInt 64 (basis 2 1)) :
    ∃ v29 : State,
      GuardedRuns regs image v20 v29 9 12 ∧
      v29.getReg .x30 = BitVec.ofInt 64 basis.det ∧
      (v29.pc = if ¬((450560#64).ult (BitVec.ofInt 64 basis.det + 225280#64) = true)
                then word (4096 + 4 * 32) else word (4096 + 4 * 29)) ∧
      (∀ r : Reg, r ≠ .x19 → r ≠ .x20 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → v29.getReg r = v20.getReg r) ∧
      (∀ a : Word, v29.getMem a = v20.getMem a) := by
  let v21 := execInstrBr v20 (.MUL .x19 .x9 .x17)
  let v22 := execInstrBr v21 (.MUL .x20 .x14 .x16)
  let v23 := execInstrBr v22 (.SUB .x19 .x19 .x20)
  let v24 := execInstrBr v23 (.MUL .x19 .x8 .x19)
  let v25 := execInstrBr v24 (.ADD .x30 .x30 .x19)
  let v26 := execInstrBr v25 (.LUI .x31 55)
  let v27 := execInstrBr v26 (.ADD .x29 .x30 .x31)
  let v28 := execInstrBr v27 (.SLLI .x31 .x31 1)
  let v29 := execInstrBr v28 (.BGEU .x31 .x29 16)
  have gv20 : GuardedRuns regs image v20 v21 1 2 := GuardedRuns.ordinary (fetch_of_code image v20 20 _ (by decide) pv20 rfl) rfl rfl
  have pv21 : v21.pc = word (4096 + 4 * 21) := by change v20.pc + 4 = _; rw [pv20]; decide
  have gv21 : GuardedRuns regs image v21 v22 1 2 := GuardedRuns.ordinary (fetch_of_code image v21 21 _ (by decide) pv21 rfl) rfl rfl
  have pv22 : v22.pc = word (4096 + 4 * 22) := by change v21.pc + 4 = _; rw [pv21]; decide
  have gv22 : GuardedRuns regs image v22 v23 1 1 := GuardedRuns.ordinary (fetch_of_code image v22 22 _ (by decide) pv22 rfl) rfl rfl
  have pv23 : v23.pc = word (4096 + 4 * 23) := by change v22.pc + 4 = _; rw [pv22]; decide
  have gv23 : GuardedRuns regs image v23 v24 1 2 := GuardedRuns.ordinary (fetch_of_code image v23 23 _ (by decide) pv23 rfl) rfl rfl
  have pv24 : v24.pc = word (4096 + 4 * 24) := by change v23.pc + 4 = _; rw [pv23]; decide
  have gv24 : GuardedRuns regs image v24 v25 1 1 := GuardedRuns.ordinary (fetch_of_code image v24 24 _ (by decide) pv24 rfl) rfl rfl
  have pv25 : v25.pc = word (4096 + 4 * 25) := by change v24.pc + 4 = _; rw [pv24]; decide
  have gv25 : GuardedRuns regs image v25 v26 1 1 := GuardedRuns.ordinary (fetch_of_code image v25 25 _ (by decide) pv25 rfl) rfl rfl
  have pv26 : v26.pc = word (4096 + 4 * 26) := by change v25.pc + 4 = _; rw [pv25]; decide
  have gv26 : GuardedRuns regs image v26 v27 1 1 := GuardedRuns.ordinary (fetch_of_code image v26 26 _ (by decide) pv26 rfl) rfl rfl
  have pv27 : v27.pc = word (4096 + 4 * 27) := by change v26.pc + 4 = _; rw [pv26]; decide
  have gv27 : GuardedRuns regs image v27 v28 1 1 := GuardedRuns.ordinary (fetch_of_code image v27 27 _ (by decide) pv27 rfl) rfl rfl
  have pv28 : v28.pc = word (4096 + 4 * 28) := by change v27.pc + 4 = _; rw [pv27]; decide
  have gv28 : GuardedRuns regs image v28 v29 1 1 := GuardedRuns.ordinary (fetch_of_code image v28 28 _ (by decide) pv28 rfl) rfl rfl
  have g_20_28 := (((((((gv20.thenDo gv21).thenDo gv22).thenDo gv23).thenDo gv24).thenDo gv25).thenDo gv26).thenDo gv27).thenDo gv28
  have hv21_19 : v21.getReg .x19 = BitVec.ofInt 64 (basis 1 0 * basis 2 1) := by
    simp [v21, execInstrBr, setPC_getReg, setReg_getReg_eq, hv20_x9, hv20_x17, BitVec.ofInt_mul]
  have hv22_20 : v22.getReg .x20 = BitVec.ofInt 64 (basis 1 1 * basis 2 0) := by
    simp [v22, v21, execInstrBr, setPC_getReg, setReg_getReg_eq, setReg_getReg_ne, hv20_x14, hv20_x16, BitVec.ofInt_mul]
  have hv23_19 : v23.getReg .x19 = BitVec.ofInt 64 (basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0) := by
    have h19 : v22.getReg .x19 = BitVec.ofInt 64 (basis 1 0 * basis 2 1) := by simp [v22, execInstrBr, setPC_getReg, setReg_getReg_ne, hv21_19]
    simp [v23, execInstrBr, setPC_getReg, setReg_getReg_eq, h19, hv22_20, ofInt_sub]
  have hv24_19 : v24.getReg .x19 = BitVec.ofInt 64 (basis 0 2 * (basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0)) := by
    have h8 : v23.getReg .x8 = BitVec.ofInt 64 (basis 0 2) := by simp [v23, v22, v21, execInstrBr, setPC_getReg, setReg_getReg_ne, hv20_x8]
    simp [v24, execInstrBr, setPC_getReg, setReg_getReg_eq, h8, hv23_19, BitVec.ofInt_mul]
  have hv24_30 : v24.getReg .x30 = BitVec.ofInt 64
      (basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1) -
       basis 0 1 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0)) := by
    simp [v24, v23, v22, v21, execInstrBr, setPC_getReg, setReg_getReg_ne, hv20_30]
  have hv25_30 : v25.getReg .x30 = BitVec.ofInt 64 basis.det := by
    simp [v25, execInstrBr, setPC_getReg, setReg_getReg_eq, hv24_30, hv24_19]
    rw [← BitVec.ofInt_add]
    exact congrArg (BitVec.ofInt 64) (by rw [Matrix.det_fin_three]; ring)
  have hv26_31 : v26.getReg .x31 = 225280#64 := by simp [v26, execInstrBr, setPC_getReg, setReg_getReg_eq]
  have hv27_29 : v27.getReg .x29 = BitVec.ofInt 64 basis.det + 225280#64 := by
    have h30 : v26.getReg .x30 = BitVec.ofInt 64 basis.det := by simp [v26, execInstrBr, setPC_getReg, setReg_getReg_ne, hv25_30]
    simp [v27, execInstrBr, setPC_getReg, setReg_getReg_eq, h30, hv26_31]
  have hv28_29 : v28.getReg .x29 = BitVec.ofInt 64 basis.det + 225280#64 := by simp [v28, execInstrBr, setPC_getReg, setReg_getReg_ne, hv27_29]
  have hv28_31 : v28.getReg .x31 = 450560#64 := by
    have h31 : v27.getReg .x31 = 225280#64 := by simp [v27, execInstrBr, setPC_getReg, setReg_getReg_ne, hv26_31]
    simp [v28, execInstrBr, setPC_getReg, setReg_getReg_eq, h31]
  have hv29_30 : v29.getReg .x30 = BitVec.ofInt 64 basis.det := by
    rw [bgeu_regs]; simp [v28, v27, v26, execInstrBr, setPC_getReg, setReg_getReg_ne, hv25_30]
  refine ⟨v29, g_20_28, hv29_30, ?_, ?_, ?_⟩
  · by_cases hcmp : ¬((450560#64).ult (BitVec.ofInt 64 basis.det + 225280#64) = true)
    · rw [if_pos hcmp]
      have hcmp' : ¬((v28.getReg .x31).ult (v28.getReg .x29) = true) := by rw [hv28_31, hv28_29]; exact hcmp
      simp [v29, execInstrBr, hcmp', MachineState.setPC, pv28, signExtend13]; decide
    · rw [if_neg hcmp]
      have hcmp' : (v28.getReg .x31).ult (v28.getReg .x29) = true := by rw [hv28_31, hv28_29]; exact Classical.not_not.mp hcmp
      simp [v29, execInstrBr, hcmp', MachineState.setPC, pv28]; decide
  · intro r h19 h20 h29 h30 h31
    rw [bgeu_regs]
    simp only [v28, v27, v26, v25, v24, v23, v22, v21, execInstrBr, setPC_getReg,
      setReg_getReg_ne _ _ _ _ h19, setReg_getReg_ne _ _ _ _ h20,
      setReg_getReg_ne _ _ _ _ h29, setReg_getReg_ne _ _ _ _ h30,
      setReg_getReg_ne _ _ _ _ h31]
  · intro a
    rw [bgeu_mem]
    simp only [v28, v27, v26, v25, v24, v23, v22, v21, execInstrBr, setPC_getMem, setReg_getMem]


-- Opaque kernel barrier 0: shared prefix steps 0..5 (6 instructions, 6 cycles)
private theorem run_prefix_0_5 {regs : MemoryRegions} {s0 : State} {k dst : Nat}
    (hpc0 : s0.pc = word 4096)
    (ha0  : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1  : s0.getReg .x11 = word dst)
    (ha2  : s0.getReg .x12 = word k)
    (ha3  : s0.getReg .x13 = 1#64)
    (hperm_in8  : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true)
    (hperm_in16 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true)
    (hperm_in24 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true)
    (hperm_in32 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true)
    (hval_in8  : accessValid (word (DIMENSION_INPUT_BASE + 8)) 8 = true)
    (hval_in16 : accessValid (word (DIMENSION_INPUT_BASE + 16)) 8 = true)
    (hval_in24 : accessValid (word (DIMENSION_INPUT_BASE + 24)) 8 = true)
    (hval_in32 : accessValid (word (DIMENSION_INPUT_BASE + 32)) 8 = true)
    (in_add_8  : word DIMENSION_INPUT_BASE + signExtend12 8 = word (DIMENSION_INPUT_BASE + 8))
    (in_add_16 : word DIMENSION_INPUT_BASE + signExtend12 16 = word (DIMENSION_INPUT_BASE + 16))
    (in_add_24 : word DIMENSION_INPUT_BASE + signExtend12 24 = word (DIMENSION_INPUT_BASE + 24))
    (in_add_32 : word DIMENSION_INPUT_BASE + signExtend12 32 = word (DIMENSION_INPUT_BASE + 32)) :
    ∃ s6 : State,
      GuardedRuns regs image s0 s6 6 6 ∧
      s6.pc = (if word k + signExtend12 (-2) ≠ 1#64 then word (4096 + 4 * 35) else word (4096 + 4 * 6)) ∧
      s6.getReg .x5  = word k + signExtend12 (-2) ∧
      s6.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      s6.getReg .x11 = word dst ∧
      s6.getReg .x6  = s0.getMem (word (DIMENSION_INPUT_BASE + 8)) ∧
      s6.getReg .x7  = s0.getMem (word (DIMENSION_INPUT_BASE + 16)) ∧
      s6.getReg .x8  = s0.getMem (word (DIMENSION_INPUT_BASE + 24)) ∧
      s6.getReg .x9  = s0.getMem (word (DIMENSION_INPUT_BASE + 32)) ∧
      (∀ a : Word, s6.getMem a = s0.getMem a) := by
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.LD .x7 .x10 16)
  let s3 := execInstrBr s2 (.LD .x8 .x10 24)
  let s4 := execInstrBr s3 (.LD .x9 .x10 32)
  let s5 := execInstrBr s4 (.ADDI .x5 .x12 (-2))
  let s6 := execInstrBr s5 (.BNE .x5 .x13 120)
  have ha0_1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by simp [s1, execInstrBr, setPC_getReg, setReg_getReg_ne, ha0]
  have ha0_2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by simp [s2, execInstrBr, setPC_getReg, setReg_getReg_ne, ha0_1]
  have ha0_3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by simp [s3, execInstrBr, setPC_getReg, setReg_getReg_ne, ha0_2]
  have g0 : GuardedRuns regs image s0 s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc0 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, ha0, in_add_8]; exact hperm_in8)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0, in_add_8, hval_in8, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 1) := by change s0.pc + 4 = _; rw [hpc0]; decide
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x7 .x10 16)) (by decide) pc1 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_1, in_add_16]; exact hperm_in16)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_1, in_add_16, hval_in16, ite_true, s2])
  have pc2 : s2.pc = word (4096 + 4 * 2) := by change s1.pc + 4 = _; rw [pc1]; decide
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.LD .x8 .x10 24)) (by decide) pc2 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_2, in_add_24]; exact hperm_in24)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_2, in_add_24, hval_in24, ite_true, s3])
  have pc3 : s3.pc = word (4096 + 4 * 3) := by change s2.pc + 4 = _; rw [pc2]; decide
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x9 .x10 32)) (by decide) pc3 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_3, in_add_32]; exact hperm_in32)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_3, in_add_32, hval_in32, ite_true, s4])
  have pc4 : s4.pc = word (4096 + 4 * 4) := by change s3.pc + 4 = _; rw [pc3]; decide
  have g4 : GuardedRuns regs image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 4 _ (by decide) pc4 rfl) rfl rfl
  have pc5 : s5.pc = word (4096 + 4 * 5) := by change s4.pc + 4 = _; rw [pc4]; decide
  have g5 : GuardedRuns regs image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 5 _ (by decide) pc5 rfl) rfl rfl
  have g0_5 := ((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo g5
  have hs5_x5  : s5.getReg .x5 = word k + signExtend12 (-2) := by
    simp [s5, s4, s3, s2, s1, execInstrBr, setPC_getReg, setReg_getReg_ne, setReg_getReg_eq, ha2]
  have hs5_x13 : s5.getReg .x13 = 1#64 := by
    simp [s5, s4, s3, s2, s1, execInstrBr, setPC_getReg, setReg_getReg_ne, ha3]
  refine ⟨s6, g0_5, ?_, (bne_regs s5 .x5 .x13 120 .x5).trans hs5_x5, ?_, ?_, ?_, ?_, ?_, ?_, bne_mem s5 .x5 .x13 120⟩
  · by_cases hne : word k + signExtend12 (-2) ≠ 1#64
    · rw [if_pos hne]
      have hne' : s5.getReg .x5 ≠ s5.getReg .x13 := by rw [hs5_x5, hs5_x13]; exact hne
      simp [s6, execInstrBr, hne', MachineState.setPC, pc5, signExtend13, word]
    · rw [if_neg hne]
      have heq' : s5.getReg .x5 = s5.getReg .x13 := by rw [hs5_x5, hs5_x13]; exact Classical.not_not.mp hne
      simp [s6, execInstrBr, heq', MachineState.setPC, pc5, word]
  · rw [bne_regs]; simp [s5, s4, s3, s2, s1, execInstrBr, setPC_getReg, setReg_getReg_ne, ha0]
  · rw [bne_regs]; simp [s5, s4, s3, s2, s1, execInstrBr, setPC_getReg, setReg_getReg_ne, ha1]
  · rw [bne_regs]; simp [s5, s4, s3, s2, s1, execInstrBr, setReg_getReg_ne, setReg_getReg_eq, ha0]
    rw [show word DIMENSION_INPUT_BASE + signExtend12 8#12 = word (DIMENSION_INPUT_BASE + 8) from in_add_8]
  · rw [bne_regs]; simp [s5, s4, s3, s2, s1, execInstrBr, setReg_getReg_ne, setReg_getReg_eq, ha0]
    rw [show word DIMENSION_INPUT_BASE + signExtend12 16#12 = word (DIMENSION_INPUT_BASE + 16) from in_add_16]
  · rw [bne_regs]; simp [s5, s4, s3, s2, s1, execInstrBr, setReg_getReg_ne, setReg_getReg_eq, ha0]
    rw [show word DIMENSION_INPUT_BASE + signExtend12 24#12 = word (DIMENSION_INPUT_BASE + 24) from in_add_24]
  · rw [bne_regs]; simp [s5, s4, s3, s2, s1, execInstrBr, setReg_getReg_ne, setReg_getReg_eq, ha0]
    rw [show word DIMENSION_INPUT_BASE + signExtend12 32#12 = word (DIMENSION_INPUT_BASE + 32) from in_add_32]


-- Opaque kernel barrier 3: k=2 steps 35..39 (5 instructions, 7 cycles -> det in x30, x5=1, BEQ not taken)
private theorem run_k2_35_39 {regs : MemoryRegions} {s6 : State} {basis : Basis 2}
    (pc6 : s6.pc = word (4096 + 4 * 35))
    (hs6_x6 : s6.getReg .x6 = signedLimb (basis 0 0) 0)
    (hs6_x7 : s6.getReg .x7 = signedLimb (basis 0 1) 0)
    (hs6_x8 : s6.getReg .x8 = signedLimb (basis 1 0) 0)
    (hs6_x9 : s6.getReg .x9 = signedLimb (basis 1 1) 0)
    (hdet_ne0 : BitVec.ofInt 64 basis.det ≠ 0#64) :
    ∃ t5 : State,
      GuardedRuns regs image s6 t5 5 7 ∧
      t5.pc = word (4096 + 4 * 40) ∧
      t5.getReg .x30 = BitVec.ofInt 64 basis.det ∧
      t5.getReg .x5 = 1#64 ∧
      (∀ r : Reg, r ≠ .x30 → r ≠ .x31 → r ≠ .x5 → t5.getReg r = s6.getReg r) ∧
      (∀ a : Word, t5.getMem a = s6.getMem a) := by
  let t1 := execInstrBr s6 (.MUL .x30 .x6 .x9)
  let t2 := execInstrBr t1 (.MUL .x31 .x8 .x7)
  let t3 := execInstrBr t2 (.SUB .x30 .x30 .x31)
  let t4 := execInstrBr t3 (.ADDI .x5 .x0 1)
  let t5 := execInstrBr t4 (.BEQ .x30 .x0 16)
  have gt1 : GuardedRuns regs image s6 t1 1 2 := GuardedRuns.ordinary (fetch_of_code image s6 35 _ (by decide) pc6 rfl) rfl rfl
  have pt1 : t1.pc = word (4096 + 4 * 36) := by change s6.pc + 4 = _; rw [pc6]; decide
  have gt2 : GuardedRuns regs image t1 t2 1 2 := GuardedRuns.ordinary (fetch_of_code image t1 36 _ (by decide) pt1 rfl) rfl rfl
  have pt2 : t2.pc = word (4096 + 4 * 37) := by change t1.pc + 4 = _; rw [pt1]; decide
  have gt3 : GuardedRuns regs image t2 t3 1 1 := GuardedRuns.ordinary (fetch_of_code image t2 37 _ (by decide) pt2 rfl) rfl rfl
  have pt3 : t3.pc = word (4096 + 4 * 38) := by change t2.pc + 4 = _; rw [pt2]; decide
  have gt4 : GuardedRuns regs image t3 t4 1 1 := GuardedRuns.ordinary (fetch_of_code image t3 38 _ (by decide) pt3 rfl) rfl rfl
  have pt4 : t4.pc = word (4096 + 4 * 39) := by change t3.pc + 4 = _; rw [pt3]; decide
  have gt5 : GuardedRuns regs image t4 t5 1 1 := GuardedRuns.ordinary (fetch_of_code image t4 39 _ (by decide) pt4 rfl) rfl rfl
  have ht1_x30 : t1.getReg .x30 = BitVec.ofInt 64 (basis 0 0 * basis 1 1) := by
    simp [t1, execInstrBr, setReg_getReg_eq, hs6_x6, hs6_x9, signedLimb, BitVec.ofInt_mul]
  have ht2_x30 : t2.getReg .x30 = BitVec.ofInt 64 (basis 0 0 * basis 1 1) := by
    simp [t2, execInstrBr, setReg_getReg_ne, ht1_x30]
  have ht2_x31 : t2.getReg .x31 = BitVec.ofInt 64 (basis 1 0 * basis 0 1) := by
    have h8 : t1.getReg .x8 = signedLimb (basis 1 0) 0 := by simp [t1, execInstrBr, setReg_getReg_ne, hs6_x8]
    have h7 : t1.getReg .x7 = signedLimb (basis 0 1) 0 := by simp [t1, execInstrBr, setReg_getReg_ne, hs6_x7]
    simp [t2, execInstrBr, setReg_getReg_eq, h8, h7, signedLimb, BitVec.ofInt_mul]
  have ht3_x30 : t3.getReg .x30 = BitVec.ofInt 64 basis.det := by
    simp [t3, execInstrBr, setReg_getReg_eq, ht2_x30, ht2_x31, ofInt_sub]
    exact congrArg (BitVec.ofInt 64) (by rw [Matrix.det_fin_two]; ring)
  have ht4_x30 : t4.getReg .x30 = BitVec.ofInt 64 basis.det := by
    simp [t4, execInstrBr, setReg_getReg_ne, ht3_x30]
  have hne : t4.getReg .x30 ≠ t4.getReg .x0 := by
    rw [ht4_x30, show t4.getReg .x0 = 0#64 from rfl]; exact hdet_ne0
  have pt5 : t5.pc = word (4096 + 4 * 40) := by
    simp [t5, execInstrBr, hne, MachineState.setPC, pt4]; decide
  refine ⟨t5, (((gt1.thenDo gt2).thenDo gt3).thenDo gt4).thenDo gt5, pt5,
    (beq_regs t4 .x30 .x0 16 .x30).trans ht4_x30,
    (beq_regs t4 .x30 .x0 16 .x5).trans rfl, ?_, ?_⟩
  · intro r h30 h31 h5
    rw [beq_regs]
    simp only [t4, t3, t2, t1, execInstrBr, setPC_getReg,
      setReg_getReg_ne _ _ _ _ h30, setReg_getReg_ne _ _ _ _ h31, setReg_getReg_ne _ _ _ _ h5]
  · intro a
    rw [beq_mem]
    simp only [t4, t3, t2, t1, execInstrBr, setPC_getMem, setReg_getMem]

theorem run {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    let r := execute image 44 (riscvDimensionInitial p image basis 4416 373101 100)
      (some (dimensionRegions p k image 4416 373101 100))
    r.exit = .success ∧
      HermiteShortVector 373101 100 basis (riscvDimensionOutput p k 373101 100 r.state) ∧
      r.cycles ≤ 44 := by
  have hp_pos : 0 < p := by omega
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 373101 100 = 1 := by interval_cases p <;> decide
  have eb : riscvDimensionEntryBits p = 17 := by interval_cases p <;> decide
  let s0 := riscvDimensionInitial p image basis 4416 373101 100
  let regs := dimensionRegions p k image 4416 373101 100
  let dst := riscvDimensionOutputBase p k
  -- Common permissions for first 4 loads and first 2 output words
  have hperm_in8  : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    dsimp [regs]; interval_cases p <;> interval_cases k <;> decide
  have hperm_in16 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true := by
    dsimp [regs]; interval_cases p <;> interval_cases k <;> decide
  have hperm_in24 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true := by
    dsimp [regs]; interval_cases p <;> interval_cases k <;> decide
  have hperm_in32 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true := by
    dsimp [regs]; interval_cases p <;> interval_cases k <;> decide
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
  -- Initial registers
  have hpc0 : s0.pc = word (4096 + 4 * 0) := rfl
  have ha0  : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have ha1  : s0.getReg .x11 = word dst := rfl
  have ha2  : s0.getReg .x12 = word k := rfl
  have ha3  : s0.getReg .x13 = 1#64 := by change word (inputLimbs p) = 1#64; rw [iw]
  -- Shared prefix via opaque kernel barrier 0 (6 steps, 6 cycles)
  obtain ⟨s6, g0_5, pc6_if, hs6_x5, hs6_x10, hs6_x11, hs6_x6, hs6_x7, hs6_x8, hs6_x9, hs6_mem⟩ :=
    run_prefix_0_5 hpc0 ha0 ha1 ha2 ha3 hperm_in8 hperm_in16 hperm_in24 hperm_in32
      hval_in8 hval_in16 hval_in24 hval_in32 in_add_8 in_add_16 in_add_24 in_add_32
  -- Split on k = 1, k = 2, k = 3
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- === Case k = 1 ===
    have pc6 : s6.pc = word (4096 + 4 * 35) := by rw [pc6_if, if_pos (by decide)]
    have hm8 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = signedLimb (basis 0 0) 0 := by
      have h := dimensionInitial_limb (p := p) (k := 1) (by omega) hkp image basis 4416 373101 100 0 0 0 (by omega)
      simpa [s0, iw] using h
    have hout_eq : riscvDimensionOutputBase p 1 = DIMENSION_INPUT_BASE + 16 := by interval_cases p <;> decide
    have hm16 : s0.getMem (word (DIMENSION_INPUT_BASE + 16)) = 0#64 :=
      initial_mem_zero_of_ge image basis 4416 373101 100 _ (by decide) (by omega) (by decide)
    have hm24 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = 0#64 :=
      initial_mem_zero_of_ge image basis 4416 373101 100 _ (by decide) (by omega) (by decide)
    have hm32 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = 0#64 :=
      initial_mem_zero_of_ge image basis 4416 373101 100 _ (by decide) (by omega) (by decide)
    let t1 := execInstrBr s6 (.MUL .x30 .x6 .x9)
    let t2 := execInstrBr t1 (.MUL .x31 .x8 .x7)
    let t3 := execInstrBr t2 (.SUB .x30 .x30 .x31)
    let t4 := execInstrBr t3 (.ADDI .x5 .x0 1)
    let t5 := execInstrBr t4 (.BEQ .x30 .x0 16)
    have gt1 : GuardedRuns regs image s6 t1 1 2 := GuardedRuns.ordinary (fetch_of_code image s6 35 _ (by decide) pc6 rfl) rfl rfl
    have pt1 : t1.pc = word (4096 + 4 * 36) := by change s6.pc + 4 = _; rw [pc6]; decide
    have gt2 : GuardedRuns regs image t1 t2 1 2 := GuardedRuns.ordinary (fetch_of_code image t1 36 _ (by decide) pt1 rfl) rfl rfl
    have pt2 : t2.pc = word (4096 + 4 * 37) := by change t1.pc + 4 = _; rw [pt1]; decide
    have gt3 : GuardedRuns regs image t2 t3 1 1 := GuardedRuns.ordinary (fetch_of_code image t2 37 _ (by decide) pt2 rfl) rfl rfl
    have pt3 : t3.pc = word (4096 + 4 * 38) := by change t2.pc + 4 = _; rw [pt2]; decide
    have gt4 : GuardedRuns regs image t3 t4 1 1 := GuardedRuns.ordinary (fetch_of_code image t3 38 _ (by decide) pt3 rfl) rfl rfl
    have pt4 : t4.pc = word (4096 + 4 * 39) := by change t3.pc + 4 = _; rw [pt3]; decide
    have gt5 : GuardedRuns regs image t4 t5 1 1 := GuardedRuns.ordinary (fetch_of_code image t4 39 _ (by decide) pt4 rfl) rfl rfl
    have ht1_x30 : t1.getReg .x30 = 0#64 := by
      simp [t1, execInstrBr, setPC_getReg, setReg_getReg_eq, hs6_x9, hm32]
    have ht2_x30 : t2.getReg .x30 = 0#64 := by
      simp [t2, execInstrBr, setPC_getReg, setReg_getReg_ne, ht1_x30]
    have ht2_x31 : t2.getReg .x31 = 0#64 := by
      have h8 : t1.getReg .x8 = 0#64 := by simp [t1, execInstrBr, setPC_getReg, setReg_getReg_ne, hs6_x8, hm24]
      simp [t2, execInstrBr, setPC_getReg, setReg_getReg_eq, h8]
    have ht3_x30 : t3.getReg .x30 = 0#64 := by
      simp [t3, execInstrBr, setPC_getReg, setReg_getReg_eq, ht2_x30, ht2_x31]
    have ht4_x30 : t4.getReg .x30 = 0#64 := by
      simp [t4, execInstrBr, setPC_getReg, setReg_getReg_ne, ht3_x30]
    have ht4_x5  : t4.getReg .x5 = 1#64 := rfl
    have pt5 : t5.pc = word (4096 + 4 * 43) := by
      simp [t5, execInstrBr, ht4_x30, show t4.getReg .x0 = 0#64 from rfl, MachineState.setPC, pt4, signExtend13]; decide
    have ht5_x5 : t5.getReg .x5 = 1#64 := (beq_regs t4 .x30 .x0 16 .x5).trans ht4_x5
    have ht5_x11 : t5.getReg .x11 = word dst := by
      rw [beq_regs]; simp [t4, t3, t2, t1, execInstrBr, setPC_getReg, setReg_getReg_ne, hs6_x11]
    have ht5_x6 : t5.getReg .x6 = signedLimb (basis 0 0) 0 := by
      rw [beq_regs]; simp [t4, t3, t2, t1, execInstrBr, setPC_getReg, setReg_getReg_ne, hs6_x6, hm8]
    have g_all := ((((g0_5.thenDo gt1).thenDo gt2).thenDo gt3).thenDo gt4).thenDo gt5
    have htail := run_k12_col0 pt5 ht5_x5 ht5_x11 hdst8 hval_out0 hval_out8 hperm_out0 hperm_out8 hdst_ne (fuel := 33) (by omega)
    dsimp only at htail ⊢
    rw [show (44 : Nat) = (((((6 + 1) + 1) + 1) + 1) + 1 + 33) by rfl, g_all]
    obtain ⟨hexit, hcyc, hmem0, _⟩ := htail
    simp only [Riscv.Execution.charge]
    refine ⟨hexit, ?_, by omega⟩
    have hout : riscvDimensionOutput p 1 373101 100 (execute image 33 t5 (some regs)).state = fun i => basis i 0 := by
      funext i; fin_cases i
      simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = word dst from rfl, hmem0, ht5_x6]
      have hfit := input.2 0 0; rw [eb] at hfit
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    rw [hout]; exact short_k1 basis input
  · -- === Case k = 2 ===
    have pc6 : s6.pc = word (4096 + 4 * 35) := by rw [pc6_if, if_pos (by decide)]
    have hm8  : s0.getMem (word (DIMENSION_INPUT_BASE + 8))  = signedLimb (basis 0 0) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := p) (k := 2) (by omega) hkp image basis 4416 373101 100 0 0 0 (by omega)
    have hm16 : s0.getMem (word (DIMENSION_INPUT_BASE + 16)) = signedLimb (basis 0 1) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := p) (k := 2) (by omega) hkp image basis 4416 373101 100 0 1 0 (by omega)
    have hm24 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = signedLimb (basis 1 0) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := p) (k := 2) (by omega) hkp image basis 4416 373101 100 1 0 0 (by omega)
    have hm32 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = signedLimb (basis 1 1) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := p) (k := 2) (by omega) hkp image basis 4416 373101 100 1 1 0 (by omega)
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
    have hdet_ne0 : BitVec.ofInt 64 basis.det ≠ 0#64 := by
      intro h; have h1 : (BitVec.ofInt 64 basis.det).toInt = 0 := by rw [h]; rfl
      rw [hdet_toInt] at h1; exact input.1 h1
    obtain ⟨t5, gt1_5, pt5, ht5_x30, ht5_x5, ht5_pres, ht5_mem⟩ :=
      run_k2_35_39 pc6 (hs6_x6.trans hm8) (hs6_x7.trans hm16) (hs6_x8.trans hm24) (hs6_x9.trans hm32) hdet_ne0
    let t6 := execInstrBr t5 (.SLLI .x31 .x30 46)
    let t7 := execInstrBr t6 (.SRAI .x31 .x31 46)
    let t8 := execInstrBr t7 (.BEQ .x31 .x30 (-40))
    have gt6 : GuardedRuns regs image t5 t6 1 1 := GuardedRuns.ordinary (fetch_of_code image t5 40 _ (by decide) pt5 rfl) rfl rfl
    have pt6 : t6.pc = word (4096 + 4 * 41) := by change t5.pc + 4 = _; rw [pt5]; decide
    have gt7 : GuardedRuns regs image t6 t7 1 1 := GuardedRuns.ordinary (fetch_of_code image t6 41 _ (by decide) pt6 rfl) rfl rfl
    have pt7 : t7.pc = word (4096 + 4 * 42) := by change t6.pc + 4 = _; rw [pt6]; decide
    have gt8 : GuardedRuns regs image t7 t8 1 1 := GuardedRuns.ordinary (fetch_of_code image t7 42 _ (by decide) pt7 rfl) rfl rfl
    have g_all := (((g0_5.thenDo gt1_5).thenDo gt6).thenDo gt7).thenDo gt8
    have ht7_x30 : t7.getReg .x30 = BitVec.ofInt 64 basis.det := by simp [t7, t6, execInstrBr, setReg_getReg_ne, ht5_x30]
    have ht8_x30 : t8.getReg .x30 = BitVec.ofInt 64 basis.det := (beq_regs t7 .x31 .x30 (-40) .x30).trans ht7_x30
    have ht6_x31 : t6.getReg .x31 = (BitVec.ofInt 64 basis.det) <<< 46 := by simp [t6, execInstrBr, setReg_getReg_eq, ht5_x30]
    have ht7_x31 : t7.getReg .x31 = ((BitVec.ofInt 64 basis.det) <<< 46).sshiftRight 46 := by simp [t7, execInstrBr, setReg_getReg_eq, ht6_x31]
    have ht8_x5 : t8.getReg .x5 = 1#64 := by rw [beq_regs]; simp [t7, t6, execInstrBr, setReg_getReg_ne, ht5_x5]
    have ht8_x11 : t8.getReg .x11 = word dst := by
      rw [beq_regs]; simp [t7, t6, execInstrBr, setReg_getReg_ne, ht5_pres .x11 (by decide) (by decide) (by decide), hs6_x11]
    have ht8_x6 : t8.getReg .x6 = signedLimb (basis 0 0) 0 := by
      rw [beq_regs]; simp [t7, t6, execInstrBr, setReg_getReg_ne, ht5_pres .x6 (by decide) (by decide) (by decide), hs6_x6, hm8]
    have ht8_x8 : t8.getReg .x8 = signedLimb (basis 1 0) 0 := by
      rw [beq_regs]; simp [t7, t6, execInstrBr, setReg_getReg_ne, ht5_pres .x8 (by decide) (by decide) (by decide), hs6_x8, hm24]
    have ht8_mem (a : Word) : t8.getMem a = s0.getMem a := by
      rw [beq_mem]; simp [t7, t6, execInstrBr, setPC_getMem, setReg_getMem, ht5_mem, hs6_mem]
    by_cases hcmp : t7.getReg .x31 = t7.getReg .x30
    · -- Small det -> write_d (32)
      have pt8 : t8.pc = word (4096 + 4 * 32) := by
        simp [t8, execInstrBr, hcmp, MachineState.setPC, pt7, signExtend13]; decide
      have htail := run_write_d pt8 ht8_x5 ht8_x11 hval_out0 hperm_out0 (fuel := 30) (by omega)
      dsimp only at htail ⊢
      rw [show (44 : Nat) = (((((6 + 5) + 1) + 1) + 1) + 30) by rfl, g_all]
      obtain ⟨hexit, hcyc, hmem0, hmemOther⟩ := htail
      simp only [Riscv.Execution.charge]
      refine ⟨hexit, ?_, by omega⟩
      have hout : riscvDimensionOutput p 2 373101 100 (execute image 30 t8 (some regs)).state = ![basis.det, 0] := by
        funext i; fin_cases i
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2) = word dst from rfl, hmem0, ht8_x30, hdet_toInt]; rfl
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2 + 8) = word (dst + 8) from rfl, hmemOther _ hdst_ne, ht8_mem]
          have hm_out8 : s0.getMem (word (dst + 8)) = 0#64 :=
            initial_mem_zero_of_ge image basis 4416 373101 100 (dst + 8)
              (by dsimp [dst]; interval_cases p <;> decide) (by dsimp [dst]; omega)
              (by dsimp [dst]; interval_cases p <;> decide)
          rw [hm_out8]; rfl
      rw [hout]
      have hsmall_int : -(2 ^ 17 : Int) ≤ basis.det ∧ basis.det < 2 ^ 17 := by
        rw [← hdet_toInt]
        exact (slli_srai_46_iff (BitVec.ofInt 64 basis.det)).mp (by rw [← ht7_x31, ← ht7_x30]; exact hcmp)
      exact short_k2_det basis input.1 (by omega)
    · -- Large det -> k12_col0 (43)
      have pt8 : t8.pc = word (4096 + 4 * 43) := by
        simp [t8, execInstrBr, hcmp, MachineState.setPC, pt7]; decide
      have htail := run_k12_col0 pt8 ht8_x5 ht8_x11 hdst8 hval_out0 hval_out8 hperm_out0 hperm_out8 hdst_ne (fuel := 30) (by omega)
      dsimp only at htail ⊢
      rw [show (44 : Nat) = (((((6 + 5) + 1) + 1) + 1) + 30) by rfl, g_all]
      obtain ⟨hexit, hcyc, hmem0, hmem8⟩ := htail
      simp only [Riscv.Execution.charge]
      refine ⟨hexit, ?_, by omega⟩
      have hout : riscvDimensionOutput p 2 373101 100 (execute image 30 t8 (some regs)).state = fun i => basis i 0 := by
        funext i; fin_cases i
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2) = word dst from rfl, hmem0, ht8_x6]
          have := hfit 0 0; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2 + 8) = word (dst + 8) from rfl, hmem8, ht8_x8]
          have := hfit 1 0; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
      rw [hout]
      have hlarge_int : ¬(-(2 ^ 17 : Int) ≤ basis.det ∧ basis.det < 2 ^ 17) := by
        intro h; rw [← hdet_toInt] at h
        exact hcmp (by rw [ht7_x31, ht7_x30]; exact (slli_srai_46_iff _).mpr h)
      exact short_k2_col0 basis input.1 hfit (by omega)
  · -- === Case k = 3 (so p = 3) ===
    have hp3 : p = 3 := by omega
    subst hp3
    have pc6 : s6.pc = word (4096 + 4 * 6) := by rw [pc6_if, if_neg (by decide)]
    have hx5_6 : s6.getReg .x5 = 1#64 := by rw [hs6_x5]; decide
    -- Remaining 5 load permissions & output+16 permission
    have hperm_in40 : regs.permits image (word (DIMENSION_INPUT_BASE + 40)).toNat 8 false = true := by dsimp [regs]; decide
    have hperm_in48 : regs.permits image (word (DIMENSION_INPUT_BASE + 48)).toNat 8 false = true := by dsimp [regs]; decide
    have hperm_in56 : regs.permits image (word (DIMENSION_INPUT_BASE + 56)).toNat 8 false = true := by dsimp [regs]; decide
    have hperm_in64 : regs.permits image (word (DIMENSION_INPUT_BASE + 64)).toNat 8 false = true := by dsimp [regs]; decide
    have hperm_in72 : regs.permits image (word (DIMENSION_INPUT_BASE + 72)).toNat 8 false = true := by dsimp [regs]; decide
    have hperm_out16 : regs.permits image (word (dst + 16)).toNat 8 true = true := by dsimp [regs, dst]; decide
    have hval_in40 : accessValid (word (DIMENSION_INPUT_BASE + 40)) 8 = true := by decide
    have hval_in48 : accessValid (word (DIMENSION_INPUT_BASE + 48)) 8 = true := by decide
    have hval_in56 : accessValid (word (DIMENSION_INPUT_BASE + 56)) 8 = true := by decide
    have hval_in64 : accessValid (word (DIMENSION_INPUT_BASE + 64)) 8 = true := by decide
    have hval_in72 : accessValid (word (DIMENSION_INPUT_BASE + 72)) 8 = true := by decide
    have hval_out16 : accessValid (word (dst + 16)) 8 = true := by dsimp [dst]; decide
    have hdst16 : word dst + signExtend12 16 = word (dst + 16) := by dsimp [dst]; decide
    have hdst16_ne0 : word (dst + 16) ≠ word dst := by dsimp [dst]; decide
    have hdst8_ne16 : word (dst + 8) ≠ word (dst + 16) := by dsimp [dst]; decide
    -- Memory contents for all 9 basis entries
    have hm8  : s0.getMem (word (DIMENSION_INPUT_BASE + 8))  = signedLimb (basis 0 0) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := 3) (k := 3) (by omega) (by omega) image basis 4416 373101 100 0 0 0 (by omega)
    have hm16 : s0.getMem (word (DIMENSION_INPUT_BASE + 16)) = signedLimb (basis 0 1) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := 3) (k := 3) (by omega) (by omega) image basis 4416 373101 100 0 1 0 (by omega)
    have hm24 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = signedLimb (basis 0 2) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := 3) (k := 3) (by omega) (by omega) image basis 4416 373101 100 0 2 0 (by omega)
    have hm32 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = signedLimb (basis 1 0) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := 3) (k := 3) (by omega) (by omega) image basis 4416 373101 100 1 0 0 (by omega)
    have hm40 : s0.getMem (word (DIMENSION_INPUT_BASE + 40)) = signedLimb (basis 1 1) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := 3) (k := 3) (by omega) (by omega) image basis 4416 373101 100 1 1 0 (by omega)
    have hm48 : s0.getMem (word (DIMENSION_INPUT_BASE + 48)) = signedLimb (basis 1 2) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := 3) (k := 3) (by omega) (by omega) image basis 4416 373101 100 1 2 0 (by omega)
    have hm56 : s0.getMem (word (DIMENSION_INPUT_BASE + 56)) = signedLimb (basis 2 0) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := 3) (k := 3) (by omega) (by omega) image basis 4416 373101 100 2 0 0 (by omega)
    have hm64 : s0.getMem (word (DIMENSION_INPUT_BASE + 64)) = signedLimb (basis 2 1) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := 3) (k := 3) (by omega) (by omega) image basis 4416 373101 100 2 1 0 (by omega)
    have hm72 : s0.getMem (word (DIMENSION_INPUT_BASE + 72)) = signedLimb (basis 2 2) 0 := by
      simpa [s0, iw] using dimensionInitial_limb (p := 3) (k := 3) (by omega) (by omega) image basis 4416 373101 100 2 2 0 (by omega)
    -- Step 6..10: 5 loads
    let u7  := execInstrBr s6 (.LD .x14 .x10 40)
    let u8  := execInstrBr u7  (.LD .x15 .x10 48)
    let u9  := execInstrBr u8  (.LD .x16 .x10 56)
    let u10 := execInstrBr u9  (.LD .x17 .x10 64)
    let u11 := execInstrBr u10 (.LD .x18 .x10 72)
    have ha0_u7  : u7.getReg .x10  = word DIMENSION_INPUT_BASE := by simp [u7, execInstrBr, setPC_getReg, setReg_getReg_ne, hs6_x10]
    have ha0_u8  : u8.getReg .x10  = word DIMENSION_INPUT_BASE := by simp [u8, execInstrBr, setPC_getReg, setReg_getReg_ne, ha0_u7]
    have ha0_u9  : u9.getReg .x10  = word DIMENSION_INPUT_BASE := by simp [u9, execInstrBr, setPC_getReg, setReg_getReg_ne, ha0_u8]
    have ha0_u10 : u10.getReg .x10 = word DIMENSION_INPUT_BASE := by simp [u10, execInstrBr, setPC_getReg, setReg_getReg_ne, ha0_u9]
    have g6  : GuardedRuns regs image s6 u7 1 1 := GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.LD .x14 .x10 40)) (by decide) pc6 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, hs6_x10, in_add_40]; exact hperm_in40)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hs6_x10, in_add_40, hval_in40, ite_true, u7])
    have pu7 : u7.pc = word (4096 + 4 * 7) := by change s6.pc + 4 = _; rw [pc6]; decide
    have g7  : GuardedRuns regs image u7 u8 1 1 := GuardedRuns.ordinary (fetch_of_code image u7 7 (.base (.LD .x15 .x10 48)) (by decide) pu7 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_u7, in_add_48]; exact hperm_in48)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_u7, in_add_48, hval_in48, ite_true, u8])
    have pu8 : u8.pc = word (4096 + 4 * 8) := by change u7.pc + 4 = _; rw [pu7]; decide
    have g8  : GuardedRuns regs image u8 u9 1 1 := GuardedRuns.ordinary (fetch_of_code image u8 8 (.base (.LD .x16 .x10 56)) (by decide) pu8 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_u8, in_add_56]; exact hperm_in56)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_u8, in_add_56, hval_in56, ite_true, u9])
    have pu9 : u9.pc = word (4096 + 4 * 9) := by change u8.pc + 4 = _; rw [pu8]; decide
    have g9  : GuardedRuns regs image u9 u10 1 1 := GuardedRuns.ordinary (fetch_of_code image u9 9 (.base (.LD .x17 .x10 64)) (by decide) pu9 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_u9, in_add_64]; exact hperm_in64)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_u9, in_add_64, hval_in64, ite_true, u10])
    have pu10 : u10.pc = word (4096 + 4 * 10) := by change u9.pc + 4 = _; rw [pu9]; decide
    have g10 : GuardedRuns regs image u10 u11 1 1 := GuardedRuns.ordinary (fetch_of_code image u10 10 (.base (.LD .x18 .x10 72)) (by decide) pu10 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, ha0_u10, in_add_72]; exact hperm_in72)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, ha0_u10, in_add_72, hval_in72, ite_true, u11])
    have pu11 : u11.pc = word (4096 + 4 * 11) := by change u10.pc + 4 = _; rw [pu10]; decide
    -- Register values at u11 (all 9 matrix entries + x5 + x11)
    have hu11_mem (a : Word) : u11.getMem a = s0.getMem a := by
      simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getMem, setReg_getMem, hs6_mem]
    have hu11_x5  : u11.getReg .x5  = 1#64 := by simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, hx5_6]
    have hu11_x11 : u11.getReg .x11 = word dst := by simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, hs6_x11]
    have hu11_x6  : u11.getReg .x6  = BitVec.ofInt 64 (basis 0 0) := by simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, hs6_x6, hm8, signedLimb]
    have hu11_x7  : u11.getReg .x7  = BitVec.ofInt 64 (basis 0 1) := by simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, hs6_x7, hm16, signedLimb]
    have hu11_x8  : u11.getReg .x8  = BitVec.ofInt 64 (basis 0 2) := by simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, hs6_x8, hm24, signedLimb]
    have hu11_x9  : u11.getReg .x9  = BitVec.ofInt 64 (basis 1 0) := by simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, hs6_x9, hm32, signedLimb]
    have hu11_x14 : u11.getReg .x14 = BitVec.ofInt 64 (basis 1 1) := by
      simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, setReg_getReg_eq, hs6_x10, hs6_mem]
      rw [show word DIMENSION_INPUT_BASE + signExtend12 40#12 = word (DIMENSION_INPUT_BASE + 40) from in_add_40, hm40]; rfl
    have hu11_x15 : u11.getReg .x15 = BitVec.ofInt 64 (basis 1 2) := by
      simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, setReg_getReg_eq, hs6_x10, setPC_getMem, setReg_getMem, hs6_mem]
      rw [show word DIMENSION_INPUT_BASE + signExtend12 48#12 = word (DIMENSION_INPUT_BASE + 48) from in_add_48, hm48]; rfl
    have hu11_x16 : u11.getReg .x16 = BitVec.ofInt 64 (basis 2 0) := by
      simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, setReg_getReg_eq, hs6_x10, setPC_getMem, setReg_getMem, hs6_mem]
      rw [show word DIMENSION_INPUT_BASE + signExtend12 56#12 = word (DIMENSION_INPUT_BASE + 56) from in_add_56, hm56]; rfl
    have hu11_x17 : u11.getReg .x17 = BitVec.ofInt 64 (basis 2 1) := by
      simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, setReg_getReg_eq, hs6_x10, setPC_getMem, setReg_getMem, hs6_mem]
      rw [show word DIMENSION_INPUT_BASE + signExtend12 64#12 = word (DIMENSION_INPUT_BASE + 64) from in_add_64, hm64]; rfl
    have hu11_x18 : u11.getReg .x18 = BitVec.ofInt 64 (basis 2 2) := by
      simp [u11, u10, u9, u8, u7, execInstrBr, setPC_getReg, setReg_getReg_ne, setReg_getReg_eq, hs6_x10, setPC_getMem, setReg_getMem, hs6_mem]
      rw [show word DIMENSION_INPUT_BASE + signExtend12 72#12 = word (DIMENSION_INPUT_BASE + 72) from in_add_72, hm72]; rfl
    -- Step 11..28 via opaque kernel barriers (18 instructions, 27 cycles)
    have g_0_10 := ((((g0_5.thenDo g6).thenDo g7).thenDo g8).thenDo g9).thenDo g10
    obtain ⟨v20, g_11_19, pv20, hv20_30, hv20_pres, hv20_mem⟩ :=
      run_k3_11_19 pu11 hu11_x6 hu11_x7 hu11_x9 hu11_x14 hu11_x15 hu11_x16 hu11_x17 hu11_x18
    obtain ⟨v29, g_20_28, hv29_x30, pv29_if, hv29_pres, hv29_mem'⟩ :=
      run_k3_20_28 pv20 hv20_30
        ((hv20_pres .x8  (by decide) (by decide) (by decide) (by decide)).trans hu11_x8)
        ((hv20_pres .x9  (by decide) (by decide) (by decide) (by decide)).trans hu11_x9)
        ((hv20_pres .x14 (by decide) (by decide) (by decide) (by decide)).trans hu11_x14)
        ((hv20_pres .x16 (by decide) (by decide) (by decide) (by decide)).trans hu11_x16)
        ((hv20_pres .x17 (by decide) (by decide) (by decide) (by decide)).trans hu11_x17)
    have g_0_28 := (g_0_10.thenDo g_11_19).thenDo g_20_28
    have hv29_mem (a : Word) : v29.getMem a = s0.getMem a := (hv29_mem' a).trans ((hv20_mem a).trans (hu11_mem a))
    have hv29_x5  : v29.getReg .x5  = 1#64 := (hv29_pres .x5  (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv20_pres .x5  (by decide) (by decide) (by decide) (by decide)).trans hu11_x5)
    have hv29_x11 : v29.getReg .x11 = word dst := (hv29_pres .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv20_pres .x11 (by decide) (by decide) (by decide) (by decide)).trans hu11_x11)
    have hv29_x6  : v29.getReg .x6  = BitVec.ofInt 64 (basis 0 0) := (hv29_pres .x6  (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv20_pres .x6  (by decide) (by decide) (by decide) (by decide)).trans hu11_x6)
    have hv29_x9  : v29.getReg .x9  = BitVec.ofInt 64 (basis 1 0) := (hv29_pres .x9  (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv20_pres .x9  (by decide) (by decide) (by decide) (by decide)).trans hu11_x9)
    have hv29_x16 : v29.getReg .x16 = BitVec.ofInt 64 (basis 2 0) := (hv29_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv20_pres .x16 (by decide) (by decide) (by decide) (by decide)).trans hu11_x16)
    have hfit : EntriesFit 17 basis := by simpa [eb] using input.2
    have hdet_bounds : -(2 ^ 60 : Int) ≤ basis.det ∧ basis.det < 2 ^ 60 := by
      have hb (i j : Fin 3) : -(2 ^ 17 : Int) ≤ basis i j ∧ basis i j ≤ 2 ^ 17 := by
        have := hfit i j; omega
      have hdet_eq := Matrix.det_fin_three basis
      have hprod (a b c : Int) (ha : -(2 ^ 17 : Int) ≤ a ∧ a ≤ 2 ^ 17)
          (hb' : -(2 ^ 17 : Int) ≤ b ∧ b ≤ 2 ^ 17) (hc : -(2 ^ 17 : Int) ≤ c ∧ c ≤ 2 ^ 17) :
          -(2 ^ 51 : Int) ≤ a * b * c ∧ a * b * c ≤ 2 ^ 51 := by
        have h1 : |a * b * c| ≤ (2 ^ 17 : Int) * 2 ^ 17 * 2 ^ 17 := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (abs_le.mpr ha) (abs_le.mpr hb') (abs_nonneg _) (by positivity))
            (abs_le.mpr hc) (abs_nonneg _) (by positivity)
        have h2 : |a * b * c| ≤ 2 ^ 51 := by simpa using h1
        exact abs_le.mp h2
      have p1 := hprod _ _ _ (hb 0 0) (hb 1 1) (hb 2 2)
      have p2 := hprod _ _ _ (hb 0 1) (hb 1 2) (hb 2 0)
      have p3 := hprod _ _ _ (hb 0 2) (hb 1 0) (hb 2 1)
      have p4 := hprod _ _ _ (hb 0 2) (hb 1 1) (hb 2 0)
      have p5 := hprod _ _ _ (hb 0 1) (hb 1 0) (hb 2 2)
      have p6 := hprod _ _ _ (hb 0 0) (hb 1 2) (hb 2 1)
      rw [hdet_eq]; omega
    have hdet_toInt : (BitVec.ofInt 64 basis.det).toInt = basis.det :=
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    by_cases hcmp : ¬((450560#64).ult (BitVec.ofInt 64 basis.det + 225280#64) = true)
    · -- Small det -> branch at 28 taken -> pc = 32 (write_d)
      have pv29 : v29.pc = word (4096 + 4 * 32) := by rw [pv29_if, if_pos hcmp]
      have htail := run_write_d pv29 hv29_x5 hv29_x11 hval_out0 hperm_out0 (fuel := 15) (by omega)
      dsimp only at htail ⊢
      rw [show (44 : Nat) = (((((((6 + 1) + 1) + 1) + 1) + 1) + 9) + 9 + 15) by rfl, g_0_28]
      obtain ⟨hexit, hcyc, hmem0, hmemOther⟩ := htail
      simp only [Riscv.Execution.charge]
      refine ⟨hexit, ?_, by omega⟩
      have hout : riscvDimensionOutput 3 3 373101 100 (execute image 15 v29 (some regs)).state = ![basis.det, 0, 0] := by
        funext i; fin_cases i
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 3 3) = word dst from rfl, hmem0, hv29_x30, hdet_toInt]; rfl
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 8) = word (dst + 8) from rfl, hmemOther _ hdst_ne, hv29_mem]
          rw [initial_mem_zero_of_ge image basis 4416 373101 100 (dst + 8) (by dsimp [dst]; decide) (by dsimp [dst]; omega) (by dsimp [dst]; decide)]; rfl
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 16) = word (dst + 16) from rfl, hmemOther _ hdst16_ne0, hv29_mem]
          rw [initial_mem_zero_of_ge image basis 4416 373101 100 (dst + 16) (by dsimp [dst]; decide) (by dsimp [dst]; omega) (by dsimp [dst]; decide)]; rfl
      rw [hout]
      have hsmall_int := (bgeu_225280_iff (BitVec.ofInt 64 basis.det) (by rw [hdet_toInt]; exact hdet_bounds.1)
        (by rw [hdet_toInt]; exact hdet_bounds.2)).mp hcmp
      rw [hdet_toInt] at hsmall_int
      exact short_k3_det basis input.1 (by omega)
    · -- Large det -> fall through to 29..31 then 32..34
      have pv29 : v29.pc = word (4096 + 4 * 29) := by rw [pv29_if, if_neg hcmp]
      let w30 := execInstrBr v29 (.SD .x11 .x9 8)
      let w31 := execInstrBr w30 (.SD .x11 .x16 16)
      let w32 := execInstrBr w31 (.ADDI .x30 .x6 0)
      have gw29 : GuardedRuns regs image v29 w30 1 1 := GuardedRuns.ordinary (fetch_of_code image v29 29 (.base (.SD .x11 .x9 8)) (by decide) pv29 rfl)
        (by simp only [instructionMemoryAllowed, memAccess, hv29_x11, hdst8]; exact hperm_out8)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hv29_x11, hdst8, hval_out8, ite_true, w30])
      have pw30 : w30.pc = word (4096 + 4 * 30) := by change v29.pc + 4 = _; rw [pv29]; decide
      have hw30_x11 : w30.getReg .x11 = word dst := by simp [w30, execInstrBr, setPC_getReg, setMem_getReg, hv29_x11]
      have gw30 : GuardedRuns regs image w30 w31 1 1 := GuardedRuns.ordinary (fetch_of_code image w30 30 (.base (.SD .x11 .x16 16)) (by decide) pw30 rfl)
        (by simp only [instructionMemoryAllowed, memAccess, hw30_x11, hdst16]; exact hperm_out16)
        (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hw30_x11, hdst16, hval_out16, ite_true, w31])
      have pw31 : w31.pc = word (4096 + 4 * 31) := by change w30.pc + 4 = _; rw [pw30]; decide
      have gw31 : GuardedRuns regs image w31 w32 1 1 := GuardedRuns.ordinary (fetch_of_code image w31 31 _ (by decide) pw31 rfl) rfl rfl
      have pw32 : w32.pc = word (4096 + 4 * 32) := by change w31.pc + 4 = _; rw [pw31]; decide
      have hw32_x5 : w32.getReg .x5 = 1#64 := by simp [w32, w31, w30, execInstrBr, setPC_getReg, setReg_getReg_ne, setMem_getReg, hv29_x5]
      have hw32_x11 : w32.getReg .x11 = word dst := by simp [w32, w31, w30, execInstrBr, setPC_getReg, setReg_getReg_ne, setMem_getReg, hv29_x11]
      have hw32_x30 : w32.getReg .x30 = BitVec.ofInt 64 (basis 0 0) := by
        simp [w32, w31, w30, execInstrBr, setPC_getReg, setReg_getReg_eq, setMem_getReg, hv29_x6]; decide
      have htail := run_write_d pw32 hw32_x5 hw32_x11 hval_out0 hperm_out0 (fuel := 12) (by omega)
      dsimp only at htail ⊢
      rw [show (44 : Nat) = ((((((((((6 + 1) + 1) + 1) + 1) + 1) + 9) + 9) + 1) + 1) + 1 + 12) by rfl, ((g_0_28.thenDo gw29).thenDo gw30).thenDo gw31]
      obtain ⟨hexit, hcyc, hmem0, hmemOther⟩ := htail
      simp only [Riscv.Execution.charge]
      refine ⟨hexit, ?_, by omega⟩
      have hout : riscvDimensionOutput 3 3 373101 100 (execute image 12 w32 (some regs)).state = fun i => basis i 0 := by
        funext i; fin_cases i
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 3 3) = word dst from rfl, hmem0, hw32_x30]
          have := hfit 0 0; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 8) = word (dst + 8) from rfl, hmemOther _ hdst_ne]
          have hm32 : w32.getMem (word (dst + 8)) = BitVec.ofInt 64 (basis 1 0) := by
            simp only [w32, w31, w30, execInstrBr, setPC_getMem, setReg_getMem, setMem_getReg, setPC_getReg, hv29_x11, hv29_x9, hdst8, hdst16]
            simp [MachineState.getMem, MachineState.setMem, MachineState.setPC, hdst8_ne16, hdst8_ne16.symm]
          rw [hm32]
          have := hfit 1 0; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
        · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
          rw [show BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 16) = word (dst + 16) from rfl, hmemOther _ hdst16_ne0]
          have hm32 : w32.getMem (word (dst + 16)) = BitVec.ofInt 64 (basis 2 0) := by
            simp only [w32, w31, w30, execInstrBr, setPC_getMem, setReg_getMem, setMem_getReg, setPC_getReg, hv29_x11, hv29_x16, hdst16]
            simp [MachineState.getMem, MachineState.setMem]
          rw [hm32]
          have := hfit 2 0; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
      rw [hout]
      have hlarge_int : ¬(-(225280 : Int) ≤ basis.det ∧ basis.det ≤ 225280) := by
        intro h; rw [← hdet_toInt] at h
        exact hcmp ((bgeu_225280_iff (BitVec.ofInt 64 basis.det) (by rw [hdet_toInt]; exact hdet_bounds.1)
          (by rw [hdet_toInt]; exact hdet_bounds.2)).mpr h)
      exact short_k3_col0 basis input.1 hfit (by omega)

end HermiteSVP.Cramer3D
