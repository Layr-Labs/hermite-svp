import Submission.Input

namespace HermiteSVP.Unrolled8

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
  0x00100293, -- 24: addi x5, x0, 1
  0x00000513, -- 25: addi x10, x0, 0
  0x00000073  -- 26: ecall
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

private theorem dvd_det_of_col0_dvd {k : Nat} (hk : 0 < k) (basis : Basis k) (M : Int)
    (hdvd : ∀ i : Fin k, M ∣ basis i ⟨0, hk⟩) : M ∣ basis.det := by
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hmem : (⟨0, hk⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
  exact dvd_trans (hdvd (σ ⟨0, hk⟩)) (Finset.dvd_prod_of_mem (fun j => basis (σ j) j) hmem)

theorem short_col0_tight {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 741452018210 1000000 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨hdet, hentries⟩ := input
  have hp_pos : 0 < p := by omega
  have eb : riscvDimensionEntryBits p ≤ 18 := by interval_cases p <;> decide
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
    have hrhs_nn : (0 : ℝ) ≤ ((741452018210 : Nat) : ℝ) / ((1000000 : Nat) : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hdet_pos.le]
    have hM (i : Fin k) : (basis i ⟨0, hk⟩).natAbs ≤ 262143 :=
      Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (hentries i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb))
    by_cases hall : ∀ i : Fin k, (basis i ⟨0, hk⟩).natAbs = 262143
    · have hdvd : (262143 : Int) ∣ basis.det := by
        apply dvd_det_of_col0_dvd hk basis 262143
        intro i
        have hi := hall i
        rcases Int.natAbs_eq (basis i ⟨0, hk⟩) with h | h
        · rw [h, hi]; exact dvd_refl _
        · rw [h, hi]; exact dvd_neg.mpr (dvd_refl _)
      have hdet_geM : (262143 : Int) ≤ |basis.det| := by
        have h1 : (262143 : Int) ∣ |basis.det| := by
          rcases abs_choice basis.det with h | h <;> rw [h]
          · exact hdvd
          · exact dvd_neg.mpr hdvd
        exact Int.le_of_dvd (abs_pos.mpr hdet) h1
      have hdet_geM_r : (262143 : ℝ) ≤ (|basis.det| : ℝ) := by exact_mod_cast hdet_geM
      have hpow_ge2 : (2 : ℝ) ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) := by
        have hk_len : (k : ℝ) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
        have hinv_ge : (2 : ℝ) / 8 ≤ (k : ℝ)⁻¹ * (2 : Nat) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          rw [Nat.cast_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 8), mul_assoc, le_inv_mul_iff₀ hk_pos]
          linarith
        have h2_le : (2 : ℝ) ≤ (262143 : ℝ) ^ ((2 : ℝ) / 8) := by
          have hpow : (2 : ℝ) ^ (8 : Nat) ≤ ((262143 : ℝ) ^ ((2 : ℝ) / 8)) ^ (8 : Nat) := by
            rw [← Real.rpow_natCast ((262143 : ℝ) ^ ((2 : ℝ) / 8)) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 262143)]
            have hexp : (2 : ℝ) / 8 * (8 : Nat) = (2 : Nat) := by norm_num
            rw [hexp, Real.rpow_natCast]
            norm_num
          exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
        calc (2 : ℝ) ≤ (262143 : ℝ) ^ ((2 : ℝ) / 8) := h2_le
          _ ≤ (|basis.det| : ℝ) ^ ((2 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) hdet_geM_r (by norm_num)
          _ ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) := Real.rpow_le_rpow_of_exponent_le hdet_ge1 hinv_ge
      have hsum : ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ) ≤ 8 * (262143 : ℝ) ^ 2 := by
        have hle_k : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ ∑ _i : Fin k, (262143 : Int) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_k
        have hle_n : (k : Int) * 262143 ^ 2 ≤ 8 * 262143 ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 8 by omega)) (by positivity)
        have hboth : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ 8 * 262143 ^ 2 := le_trans hle_k hle_n
        exact_mod_cast hboth
      norm_num only [Nat.cast_ofNat]
      nlinarith
    · push_neg at hall
      obtain ⟨i0, hi0_ne⟩ := hall
      have hi0_le : (basis i0 ⟨0, hk⟩).natAbs ≤ 262142 := by have := hM i0; omega
      have hsum_int : ∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 ≤ 7 * (262143 : Int) ^ 2 + 262142 ^ 2 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin k => basis i ⟨0, hk⟩ ^ 2) (Finset.mem_univ i0)
        rw [← hsplit]
        have h0 : basis i0 ⟨0, hk⟩ ^ 2 ≤ 262142 ^ 2 := by
          rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi0_le) 2
        have hrest : ∑ i ∈ Finset.univ.erase i0, basis i ⟨0, hk⟩ ^ 2 ≤ ∑ _i ∈ Finset.univ.erase i0, (262143 : Int) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [← sq_abs, ← Int.natCast_natAbs]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM i) 2
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrest
        have hcard : ((k - 1 : Nat) : Int) ≤ 7 := by exact_mod_cast (show k - 1 ≤ 7 by omega)
        have hrest_n : ((k - 1 : Nat) : Int) * 262143 ^ 2 ≤ 7 * 262143 ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        linarith
      have hsum_r : ((∑ i : Fin k, basis i ⟨0, hk⟩ ^ 2 : Int) : ℝ) ≤ 7 * (262143 : ℝ) ^ 2 + 262142 ^ 2 := by
        exact_mod_cast hsum_int
      have hpow_ge1 : (1 : ℝ) ≤ (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹ * (2 : Nat)) :=
        Real.one_le_rpow hdet_ge1 (by positivity)
      norm_num only [Nat.cast_ofNat]
      nlinarith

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

private theorem run_tail {regs : MemoryRegions} {s : State} {src dst : Nat}
    (hpc    : s.pc = word (4096 + 4 * 22))
    (hsrc   : s.getReg .x10 = word src)
    (hdst   : s.getReg .x11 = word dst)
    (hsrc8  : word src + signExtend12 8 = word (src + 8))
    (hdstL  : word dst + signExtend12 56 = word (dst + 56))
    (hvalS  : accessValid (word (src + 8)) 8 = true)
    (hvalD  : accessValid (word (dst + 56)) 8 = true)
    (hprmS  : regs.permits image (word (src + 8)).toNat 8 false = true)
    (hprmD  : regs.permits image (word (dst + 56)).toNat 8 true = true) :
    let r := execute image 5 s (some regs)
    r.exit = .success ∧ r.cycles = 5 ∧
      r.state.getMem (word (dst + 56)) = s.getMem (word (src + 8)) ∧
      (∀ a : Word, a ≠ word (dst + 56) → r.state.getMem a = s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 56)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.ADDI .x10 .x0 0)
  have g0 : GuardedRuns regs image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 22 (.base (.LD .x6 .x10 8)) (by decide) hpc rfl)
      (by simp only [instructionMemoryAllowed, memAccess, hsrc, hsrc8]; exact hprmS)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc, hsrc8, hvalS, ite_true, s1])
  have pc1 : s1.pc = word (4096 + 4 * 23) := by change s.pc + 4 = _; rw [hpc]; decide
  have hdst1 : s1.getReg .x11 = word dst := by simp [s1, execInstrBr, setReg_getReg_ne, hdst]
  have g1 : GuardedRuns regs image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 23 (.base (.SD .x11 .x6 56)) (by decide) pc1 rfl)
      (by simp only [instructionMemoryAllowed, memAccess, hdst1, hdstL]; exact hprmD)
      (by simp only [ordinaryStep, memoryArgumentsValid, memAccess, hdst1, hdstL, hvalD, ite_true, s2])
  have pc2 : s2.pc = word (4096 + 4 * 24) := by change s1.pc + 4 = _; rw [pc1]; decide
  have g2 : GuardedRuns regs image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 24 _ (by decide) pc2 rfl) rfl rfl
  have pc3 : s3.pc = word (4096 + 4 * 25) := by change s2.pc + 4 = _; rw [pc2]; decide
  have g3 : GuardedRuns regs image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 25 _ (by decide) pc3 rfl) rfl rfl
  have pc4 : s4.pc = word (4096 + 4 * 26) := by change s3.pc + 4 = _; rw [pc3]; decide
  have hx5 : s4.getReg .x5 = 1#64 := by
    have h1 : s4.getReg .x5 = s3.getReg .x5 := by simp [s4, execInstrBr, setPC_getReg, setReg_getReg_ne]
    rw [h1]
    have h2 : s3.getReg .x5 = s2.getReg .x0 + signExtend12 1 := by simp [s3, execInstrBr, setPC_getReg, setReg_getReg_eq]
    rw [h2]; change 0#64 + signExtend12 1 = 1#64; decide
  have hx10 : s4.getReg .x10 = 0#64 := by
    have h1 : s4.getReg .x10 = s3.getReg .x0 + signExtend12 0 := by simp [s4, execInstrBr, setPC_getReg, setReg_getReg_eq]
    rw [h1]; change 0#64 + signExtend12 0 = 0#64; decide
  have hhalt := (((g0.thenDo g1).thenDo g2).thenDo g3).halt_success
    (fetch_of_code image s4 26 _ (by decide) pc4 rfl) hx5 hx10 0
  dsimp only
  rw [show (5 : Nat) = (((1 + 1) + 1) + 1) + (0 + 1) by rfl, hhalt]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hx6 : s1.getReg .x6 = s.getMem (word (src + 8)) := by
      dsimp only [s1, execInstrBr]
      rw [setPC_getReg, setReg_getReg_eq _ _ _ (by decide), hsrc, hsrc8]
    have hm : s4.getMem (word (dst + 56)) = s2.getMem (word (dst + 56)) := by
      simp [s4, s3, execInstrBr]
    rw [hm]
    change (s1.setMem (s1.getReg .x11 + signExtend12 56) (s1.getReg .x6)).getMem (word (dst + 56)) = _
    rw [hdst1, hdstL, hx6]
    simp [MachineState.getMem, MachineState.setMem]
  · intro a hne
    have hm : s4.getMem a = s2.getMem a := by simp [s4, s3, execInstrBr]
    have hm1 : s1.getMem a = s.getMem a := by simp [s1, execInstrBr]
    rw [hm, ← hm1]
    change (s1.setMem (s1.getReg .x11 + signExtend12 56) (s1.getReg .x6)).getMem a = s1.getMem a
    rw [hdst1, hdstL]
    simp [MachineState.getMem, MachineState.setMem, hne]

private theorem word_shl3 (k : Nat) (hk : 0 < k) (hkle : k ≤ 8) :
    (word k) <<< (3 : Nat) = word (8 * k) := by
  interval_cases k <;> decide

private theorem h_step_perm (p k step : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8) (hstep : step < 8) :
    word (DIMENSION_INPUT_BASE + step * (8 * k)) + signExtend12 8 = word (DIMENSION_INPUT_BASE + step * (8 * k) + 8) ∧
    word (riscvDimensionOutputBase p k) + signExtend12 (BitVec.ofNat 12 (8 * step)) = word (riscvDimensionOutputBase p k + 8 * step) ∧
    accessValid (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 8 * step)) 8 = true ∧
    (dimensionRegions p k image 7648 741452018210 1000000).permits image (word (DIMENSION_INPUT_BASE + step * (8 * k) + 8)).toNat 8 false = true ∧
    (dimensionRegions p k image 7648 741452018210 1000000).permits image (word (riscvDimensionOutputBase p k + 8 * step)).toNat 8 true = true := by
  have hp_pos : 0 < p := by omega
  interval_cases p <;> interval_cases k <;> interval_cases step <;> decide

private theorem h_in_ne_out_thm (p k i j : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8) (hi : i < k) (hj : j < 8) :
    word (DIMENSION_INPUT_BASE + i * (8 * k) + 8) ≠ word (riscvDimensionOutputBase p k + 8 * j) := by
  have hp_pos : 0 < p := by omega
  interval_cases p <;> interval_cases k <;> interval_cases i <;> interval_cases j <;> decide

private theorem h_out_ne_thm (p k i j : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8) (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    word (riscvDimensionOutputBase p k + 8 * i) ≠ word (riscvDimensionOutputBase p k + 8 * j) := by
  have hp_pos : 0 < p := by omega
  revert hne; interval_cases p <;> interval_cases k <;> interval_cases i <;> interval_cases j <;> decide

theorem run {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8) (basis : Basis k)
    (input : RiscvDimensionInput p basis) :
    let r := execute image 27 (riscvDimensionInitial p image basis 7648 741452018210 1000000)
      (some (dimensionRegions p k image 7648 741452018210 1000000))
    r.exit = .success ∧
      HermiteShortVector 741452018210 1000000 basis (riscvDimensionOutput p k 741452018210 1000000 r.state) ∧
      r.cycles ≤ 27 := by
  have hp_pos : 0 < p := by omega
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 741452018210 1000000 = 1 := by interval_cases p <;> decide
  have eb : riscvDimensionEntryBits p ≤ 18 := by interval_cases p <;> decide
  let s0 := riscvDimensionInitial p image basis 7648 741452018210 1000000
  let regs := dimensionRegions p k image 7648 741452018210 1000000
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
    rw [h, ha2]; exact word_shl3 k hk (by omega)
  have hs1_mem (a : Word) : s1.getMem a = s0.getMem a := by simp [s1, execInstrBr]
  obtain ⟨h0a, h0b, h0c, h0d, h0e, h0f⟩ := h_step_perm p k 0 hk hkp hp (by omega)
  obtain ⟨h1a, h1b, h1c, h1d, h1e, h1f⟩ := h_step_perm p k 1 hk hkp hp (by omega)
  obtain ⟨h2a, h2b, h2c, h2d, h2e, h2f⟩ := h_step_perm p k 2 hk hkp hp (by omega)
  obtain ⟨h3a, h3b, h3c, h3d, h3e, h3f⟩ := h_step_perm p k 3 hk hkp hp (by omega)
  obtain ⟨h4a, h4b, h4c, h4d, h4e, h4f⟩ := h_step_perm p k 4 hk hkp hp (by omega)
  obtain ⟨h5a, h5b, h5c, h5d, h5e, h5f⟩ := h_step_perm p k 5 hk hkp hp (by omega)
  obtain ⟨h6a, h6b, h6c, h6d, h6e, h6f⟩ := h_step_perm p k 6 hk hkp hp (by omega)
  obtain ⟨h7a, h7b, h7c, h7d, h7e, h7f⟩ := h_step_perm p k 7 hk hkp hp (by omega)
  obtain ⟨s4, g1_3, pc4, hs4_10, hs4_11, hs4_7, hs4_m0, hs4_mo⟩ :=
    run_copy_step (idx := 1) (src := DIMENSION_INPUT_BASE + 0 * (8 * k)) (dst := dst) (off := 0) (stride := 8 * k)
      (by decide) (by decide) (by decide) rfl rfl rfl pc1 (by simpa using hs1_10) hs1_11 hs1_7 h0a h0b h0c h0d h0e h0f
  obtain ⟨s7, g4_6, pc7, hs7_10, hs7_11, hs7_7, hs7_m1, hs7_mo⟩ :=
    run_copy_step (idx := 4) (src := DIMENSION_INPUT_BASE + 1 * (8 * k)) (dst := dst) (off := 8) (stride := 8 * k)
      (by decide) (by decide) (by decide) rfl rfl rfl pc4 (by convert hs4_10 using 2; omega) hs4_11 hs4_7 h1a h1b h1c h1d h1e h1f
  obtain ⟨s10, g7_9, pc10, hs10_10, hs10_11, hs10_7, hs10_m2, hs10_mo⟩ :=
    run_copy_step (idx := 7) (src := DIMENSION_INPUT_BASE + 2 * (8 * k)) (dst := dst) (off := 16) (stride := 8 * k)
      (by decide) (by decide) (by decide) rfl rfl rfl pc7 (by convert hs7_10 using 2; omega) hs7_11 hs7_7 h2a h2b h2c h2d h2e h2f
  obtain ⟨s13, g10_12, pc13, hs13_10, hs13_11, hs13_7, hs13_m3, hs13_mo⟩ :=
    run_copy_step (idx := 10) (src := DIMENSION_INPUT_BASE + 3 * (8 * k)) (dst := dst) (off := 24) (stride := 8 * k)
      (by decide) (by decide) (by decide) rfl rfl rfl pc10 (by convert hs10_10 using 2; omega) hs10_11 hs10_7 h3a h3b h3c h3d h3e h3f
  obtain ⟨s16, g13_15, pc16, hs16_10, hs16_11, hs16_7, hs16_m4, hs16_mo⟩ :=
    run_copy_step (idx := 13) (src := DIMENSION_INPUT_BASE + 4 * (8 * k)) (dst := dst) (off := 32) (stride := 8 * k)
      (by decide) (by decide) (by decide) rfl rfl rfl pc13 (by convert hs13_10 using 2; omega) hs13_11 hs13_7 h4a h4b h4c h4d h4e h4f
  obtain ⟨s19, g16_18, pc19, hs19_10, hs19_11, hs19_7, hs19_m5, hs19_mo⟩ :=
    run_copy_step (idx := 16) (src := DIMENSION_INPUT_BASE + 5 * (8 * k)) (dst := dst) (off := 40) (stride := 8 * k)
      (by decide) (by decide) (by decide) rfl rfl rfl pc16 (by convert hs16_10 using 2; omega) hs16_11 hs16_7 h5a h5b h5c h5d h5e h5f
  obtain ⟨s22, g19_21, pc22, hs22_10, hs22_11, hs22_7, hs22_m6, hs22_mo⟩ :=
    run_copy_step (idx := 19) (src := DIMENSION_INPUT_BASE + 6 * (8 * k)) (dst := dst) (off := 48) (stride := 8 * k)
      (by decide) (by decide) (by decide) rfl rfl rfl pc19 (by convert hs19_10 using 2; omega) hs19_11 hs19_7 h6a h6b h6c h6d h6e h6f
  have htail := run_tail (src := DIMENSION_INPUT_BASE + 7 * (8 * k)) (dst := dst)
    pc22 (by convert hs22_10 using 2; omega) hs22_11 h7a h7b h7c h7d h7e h7f
  have g_pre : GuardedRuns regs image s0 s22 22 22 := (((((((g0.thenDo g1_3).thenDo g4_6).thenDo g7_9).thenDo g10_12).thenDo g13_15).thenDo g16_18).thenDo g19_21)
  dsimp only at htail ⊢
  rw [show (27 : Nat) = 22 + 5 by rfl, g_pre]
  obtain ⟨hexit, hcyc, hm_last, hmo_last⟩ := htail
  simp only [Riscv.Execution.charge]
  refine ⟨hexit, ?_, by rw [hcyc]⟩
  have h_in_ne_out (i j : Nat) (hi : i < k) (hj : j < 8) := h_in_ne_out_thm p k i j hk hkp hp hi hj
  have h_out_ne (i j : Nat) (hi : i < 8) (hj : j < 8) (hne : i ≠ j) := h_out_ne_thm p k i j hk hkp hp hi hj hne
  have hlimb (i : Fin k) :
      s0.getMem (word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
    have h := dimensionInitial_limb (p := p) (k := k) (by omega) hkp image basis 7648 741452018210 1000000 i ⟨0, hk⟩ 0 (by omega)
    simp only [iw, Nat.mul_one, Nat.add_zero] at h
    have haddr : word (DIMENSION_INPUT_BASE + i.val * (8 * k) + 8) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + 1)) := by congr 1; ring
    rw [haddr]; exact h
  have hout : riscvDimensionOutput p k 741452018210 1000000 (execute image 5 s22 (some regs)).state = fun i => basis i ⟨0, hk⟩ := by
    funext i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
    have hmem_i : (execute image 5 s22 (some regs)).state.getMem (word (dst + 8 * i.val)) = signedLimb (basis i ⟨0, hk⟩) 0 := by
      have hi_n : i.val < 8 := by omega
      match hi : i.val with
      | 0 =>
        rw [hmo_last _ (h_out_ne 0 7 (by omega) (by omega) (by omega))]
        rw [hs22_mo _ (h_out_ne 0 6 (by omega) (by omega) (by omega))]
        rw [hs19_mo _ (h_out_ne 0 5 (by omega) (by omega) (by omega))]
        rw [hs16_mo _ (h_out_ne 0 4 (by omega) (by omega) (by omega))]
        rw [hs13_mo _ (h_out_ne 0 3 (by omega) (by omega) (by omega))]
        rw [hs10_mo _ (h_out_ne 0 2 (by omega) (by omega) (by omega))]
        rw [hs7_mo _ (h_out_ne 0 1 (by omega) (by omega) (by omega))]
        rw [hs4_m0, hs1_mem]
        simpa [hi] using hlimb i
      | 1 =>
        rw [hmo_last _ (h_out_ne 1 7 (by omega) (by omega) (by omega))]
        rw [hs22_mo _ (h_out_ne 1 6 (by omega) (by omega) (by omega))]
        rw [hs19_mo _ (h_out_ne 1 5 (by omega) (by omega) (by omega))]
        rw [hs16_mo _ (h_out_ne 1 4 (by omega) (by omega) (by omega))]
        rw [hs13_mo _ (h_out_ne 1 3 (by omega) (by omega) (by omega))]
        rw [hs10_mo _ (h_out_ne 1 2 (by omega) (by omega) (by omega))]
        rw [hs7_m1, hs4_mo _ (by simpa using h_in_ne_out 1 0 (by omega) (by omega)), hs1_mem]
        simpa [hi] using hlimb i
      | 2 =>
        rw [hmo_last _ (h_out_ne 2 7 (by omega) (by omega) (by omega))]
        rw [hs22_mo _ (h_out_ne 2 6 (by omega) (by omega) (by omega))]
        rw [hs19_mo _ (h_out_ne 2 5 (by omega) (by omega) (by omega))]
        rw [hs16_mo _ (h_out_ne 2 4 (by omega) (by omega) (by omega))]
        rw [hs13_mo _ (h_out_ne 2 3 (by omega) (by omega) (by omega))]
        rw [hs10_m2, hs7_mo _ (h_in_ne_out 2 1 (by omega) (by omega)), hs4_mo _ (by simpa using h_in_ne_out 2 0 (by omega) (by omega)), hs1_mem]
        simpa [hi] using hlimb i
      | 3 =>
        rw [hmo_last _ (h_out_ne 3 7 (by omega) (by omega) (by omega))]
        rw [hs22_mo _ (h_out_ne 3 6 (by omega) (by omega) (by omega))]
        rw [hs19_mo _ (h_out_ne 3 5 (by omega) (by omega) (by omega))]
        rw [hs16_mo _ (h_out_ne 3 4 (by omega) (by omega) (by omega))]
        rw [hs13_m3, hs10_mo _ (h_in_ne_out 3 2 (by omega) (by omega)), hs7_mo _ (h_in_ne_out 3 1 (by omega) (by omega)), hs4_mo _ (by simpa using h_in_ne_out 3 0 (by omega) (by omega)), hs1_mem]
        simpa [hi] using hlimb i
      | 4 =>
        rw [hmo_last _ (h_out_ne 4 7 (by omega) (by omega) (by omega))]
        rw [hs22_mo _ (h_out_ne 4 6 (by omega) (by omega) (by omega))]
        rw [hs19_mo _ (h_out_ne 4 5 (by omega) (by omega) (by omega))]
        rw [hs16_m4, hs13_mo _ (h_in_ne_out 4 3 (by omega) (by omega)), hs10_mo _ (h_in_ne_out 4 2 (by omega) (by omega)), hs7_mo _ (h_in_ne_out 4 1 (by omega) (by omega)), hs4_mo _ (by simpa using h_in_ne_out 4 0 (by omega) (by omega)), hs1_mem]
        simpa [hi] using hlimb i
      | 5 =>
        rw [hmo_last _ (h_out_ne 5 7 (by omega) (by omega) (by omega))]
        rw [hs22_mo _ (h_out_ne 5 6 (by omega) (by omega) (by omega))]
        rw [hs19_m5, hs16_mo _ (h_in_ne_out 5 4 (by omega) (by omega)), hs13_mo _ (h_in_ne_out 5 3 (by omega) (by omega)), hs10_mo _ (h_in_ne_out 5 2 (by omega) (by omega)), hs7_mo _ (h_in_ne_out 5 1 (by omega) (by omega)), hs4_mo _ (by simpa using h_in_ne_out 5 0 (by omega) (by omega)), hs1_mem]
        simpa [hi] using hlimb i
      | 6 =>
        rw [hmo_last _ (h_out_ne 6 7 (by omega) (by omega) (by omega))]
        rw [hs22_m6, hs19_mo _ (h_in_ne_out 6 5 (by omega) (by omega)), hs16_mo _ (h_in_ne_out 6 4 (by omega) (by omega)), hs13_mo _ (h_in_ne_out 6 3 (by omega) (by omega)), hs10_mo _ (h_in_ne_out 6 2 (by omega) (by omega)), hs7_mo _ (h_in_ne_out 6 1 (by omega) (by omega)), hs4_mo _ (by simpa using h_in_ne_out 6 0 (by omega) (by omega)), hs1_mem]
        simpa [hi] using hlimb i
      | 7 =>
        rw [hm_last, hs22_mo _ (h_in_ne_out 7 6 (by omega) (by omega)), hs19_mo _ (h_in_ne_out 7 5 (by omega) (by omega)), hs16_mo _ (h_in_ne_out 7 4 (by omega) (by omega)), hs13_mo _ (h_in_ne_out 7 3 (by omega) (by omega)), hs10_mo _ (h_in_ne_out 7 2 (by omega) (by omega)), hs7_mo _ (h_in_ne_out 7 1 (by omega) (by omega)), hs4_mo _ (by simpa using h_in_ne_out 7 0 (by omega) (by omega)), hs1_mem]
        simpa [hi] using hlimb i
      | _ + 8 => omega
    have haddr : BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * i.val) = word (dst + 8 * i.val) := rfl
    rw [haddr, hmem_i]
    have hfit := Nat.lt_of_lt_of_le (input.2 i ⟨0, hk⟩) (Nat.pow_le_pow_right (by omega) eb)
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hout]
  exact short_col0_tight hk hkp hp basis input

end HermiteSVP.Unrolled8
