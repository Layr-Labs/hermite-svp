import Submission.Dim4MulDiv

/-! Proofs of `run_div_u256`, `run_div_exact_s256`, and `run_round_div_s256`. -/

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64 Starter

/-- **Complete `div_u256` subroutine (`idx = 707..759`, ≤ 12,038 steps/cycles).**
For any `0 < D < HALF256`, returns `a0..a3 = N / D`, `t0..t3 = N % D`,
preserves `mem` and all registers outside `{a0..a3, t0..t6, s0}` (so `a4..a7, s1..s11, ra` preserved!). -/
theorem run_div_u256 {regions : MemoryRegions} (s : State)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 707))
    (hd_pos : 0 < toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17))
    (hd_lt : toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17) < HALF256) :
    let N := toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
    let D := toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)
    ∃ s', GuardedRunsLe regions image s s' 12038 12038 ∧
      s'.pc = (s.getReg .x1) &&& ~~~(1#64) ∧
      s'.mem = s.mem ∧
      toU256 (s'.getReg .x10) (s'.getReg .x11) (s'.getReg .x12) (s'.getReg .x13) = N / D ∧
      toU256 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) (s'.getReg .x28) = N % D ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → r ≠ .x8 →
        s'.getReg r = s.getReg r) := by
  intro N D
  have pc_adv : ∀ (st : State) (k : Nat), st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (k + 1)) := by
    intro st k h; rw [h]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]; congr 1
  have r_step : ∀ (st : State) (k : Nat) (instr : Instr),
      k < 2 ^ 40 → st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base instr) →
      memAccess st instr = none →
      (¬∃ c r, instr = .CSRS c r) →
      (instr ≠ .ECALL ∧ instr ≠ .EBREAK) →
      ((∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP) →
      instructionCycles (.base instr) = 1 →
      GuardedRuns regions image st (execInstrBr st instr) 1 1 :=
    fun _ _ _ hk hp hd hm hb hc hp' hcy => by
      have hg := GuardedRuns.step_pure (regions := regions) hk hp hd hm hb hc hp'
      rwa [hcy] at hg
  -- Setup: 707..711 (t0..t3 = 0, s0 = 256)
  let s1 := execInstrBr s (.ADDI .x5 .x0 0)
  let s2 := execInstrBr s1 (.ADDI .x6 .x0 0)
  let s3 := execInstrBr s2 (.ADDI .x7 .x0 0)
  let s4 := execInstrBr s3 (.ADDI .x28 .x0 0)
  let s5 := execInstrBr s4 (.ADDI .x8 .x0 256)
  have p1 := pc_adv s 707 hpc; have p2 := pc_adv s1 708 p1
  have p3 := pc_adv s2 709 p2; have p4 := pc_adv s3 710 p3
  have p5 := pc_adv s4 711 p4
  have r_init : GuardedRuns regions image s s5 5 5 :=
    r_step s 707 _ (by decide) hpc dec_707 rfl (by simp) (by decide) (by simp) rfl
      |>.thenDo (r_step s1 708 _ (by decide) p1 dec_708 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step s2 709 _ (by decide) p2 dec_709 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step s3 710 _ (by decide) p3 dec_710 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step s4 711 _ (by decide) p4 dec_711 rfl (by simp) (by decide) (by simp) rfl)
  -- Loop induction on remaining iterations `k` (`0 ≤ k ≤ 256`):
  have hloop : ∀ (k : Nat) (hk : k ≤ 256) (st : State) (q : Nat),
      st.pc = BitVec.ofNat 64 (4096 + 4 * (if k = 0 then 759 else 712)) →
      (st.getReg .x8).toNat = k →
      st.mem = s.mem →
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → r ≠ .x8 →
        st.getReg r = s.getReg r) →
      let r := toU256 (st.getReg .x5) (st.getReg .x6) (st.getReg .x7) (st.getReg .x28)
      r < D →
      r * 2 ^ k + N % 2 ^ k + q * D * 2 ^ k = N →
      q < 2 ^ (256 - k) →
      toU256 (st.getReg .x10) (st.getReg .x11) (st.getReg .x12) (st.getReg .x13) =
        (N % 2 ^ k) * 2 ^ (256 - k) + q →
      ∃ sf, GuardedRunsLe regions image st sf (47 * k) (47 * k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 759) ∧
        sf.mem = s.mem ∧
        toU256 (sf.getReg .x10) (sf.getReg .x11) (sf.getReg .x12) (sf.getReg .x13) = N / D ∧
        toU256 (sf.getReg .x5) (sf.getReg .x6) (sf.getReg .x7) (sf.getReg .x28) = N % D ∧
        (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
          r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → r ≠ .x8 →
          sf.getReg r = s.getReg r) := by
    intro k
    induction k with
    | zero =>
      intro _ st q hp _ hm hrest r hr hinv _ ha
      simp only [pow_zero, Nat.mod_one, mul_one, add_zero, zero_mul, zero_add, Nat.sub_zero] at hinv ha
      refine ⟨st, GuardedRunsLe.zero _ _ _, hp, hm, ?_, ?_, hrest⟩
      · rw [ha]
        have := Nat.div_add_mod N D
        have hqeq : q = N / D := by
          have : q * D + r = (N / D) * D + N % D := by linarith
          have hr_lt_D : r < D := hr
          have hm_lt_D : N % D < D := Nat.mod_lt N hd_pos
          exact Nat.eq_of_mul_eq_mul_right hd_pos (by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : q * D + D ≤ (N / D) * D := by
                have := Nat.mul_le_mul_right D (show q + 1 ≤ N / D by
                  by_contra h; push Not at h
                  have : (N / D) * D ≤ q * D := Nat.mul_le_mul_right D (by omega); exact hne (by nlinarith))
                linarith
              omega
            · have : (N / D) * D + D ≤ q * D := by
                have := Nat.mul_le_mul_right D (show N / D + 1 ≤ q by
                  by_contra h; push Not at h
                  have : q * D ≤ (N / D) * D := Nat.mul_le_mul_right D (by omega); exact hne (by nlinarith))
                linarith
              omega)
        exact hqeq
      · change r = N % D
        have h1 : N = q * D + r := by linarith
        rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    | succ k ih =>
      intro hk st q hp hx8 hm hrest r hr hinv hq ha
      have hd_eq : toU256 (st.getReg .x14) (st.getReg .x15) (st.getReg .x16) (st.getReg .x17) = D := by
        rw [hrest .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hrest .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hrest .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hrest .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      obtain ⟨st', rst', pst', mst', gx8', gr', hr', ha'⟩ :=
        run_div_loop_iter (regions := regions) st (by simpa using hp) (by rwa [hd_eq]) (by rwa [hd_eq]) (by rwa [hd_eq]) (by omega)
      rw [hd_eq] at hr' ha'
      have hse : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
      have hx8_val : (st'.getReg .x8).toNat = k := by
        rw [gx8', hse, BitVec.toNat_add]; change ((st.getReg .x8).toNat + (2 ^ 64 - 1)) % 2 ^ 64 = k; omega
      have hbit_eq : (toU256 (st.getReg .x10) (st.getReg .x11) (st.getReg .x12) (st.getReg .x13) * 2) / B256 =
          (N / 2 ^ k) % 2 := by
        rw [ha]
        have hsplit : N % 2 ^ (k + 1) = (N / 2 ^ k) % 2 * 2 ^ k + N % 2 ^ k := by
          have h1 := Nat.div_add_mod (N % 2 ^ (k + 1)) (2 ^ k)
          have h2 : N % 2 ^ (k + 1) % 2 ^ k = N % 2 ^ k := by
            rw [pow_succ]; exact Nat.mod_mul_right_mod N (2 ^ k) 2
          have h3 : N % 2 ^ (k + 1) / 2 ^ k = (N / 2 ^ k) % 2 := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          rw [h2, h3] at h1; linarith
        have hpow_eq : 2 ^ k * 2 ^ (256 - (k + 1)) * 2 = B256 := by
          unfold B256; rw [← pow_add, ← pow_succ, show k + (256 - (k + 1)) + 1 = 256 by omega]
        have hmul : ((N % 2 ^ (k + 1)) * 2 ^ (256 - (k + 1)) + q) * 2 =
            (N / 2 ^ k) % 2 * B256 + ((N % 2 ^ k) * 2 ^ (256 - k) + 2 * q) := by
          have he : 2 ^ (256 - (k + 1)) * 2 = 2 ^ (256 - k) := by
            rw [← pow_succ, show 256 - (k + 1) + 1 = 256 - k by omega]
          rw [hsplit]
          calc ((N / 2 ^ k % 2 * 2 ^ k + N % 2 ^ k) * 2 ^ (256 - (k + 1)) + q) * 2
              = N / 2 ^ k % 2 * (2 ^ k * 2 ^ (256 - (k + 1)) * 2) +
                (N % 2 ^ k * (2 ^ (256 - (k + 1)) * 2) + 2 * q) := by ring
            _ = _ := by rw [hpow_eq, he]
        have hlow_lt : (N % 2 ^ k) * 2 ^ (256 - k) + 2 * q < B256 := by
          have hmk : N % 2 ^ k < 2 ^ k := Nat.mod_lt N (by positivity)
          have h2q : 2 * q < 2 ^ (256 - k) := by
            have : 2 * q < 2 * 2 ^ (256 - (k + 1)) := Nat.mul_lt_mul_of_pos_left hq (by decide)
            have hp : 2 * 2 ^ (256 - (k + 1)) = 2 ^ (256 - k) := by
              rw [mul_comm, ← pow_succ, show 256 - (k + 1) + 1 = 256 - k by omega]
            omega
          calc (N % 2 ^ k) * 2 ^ (256 - k) + 2 * q
              < (N % 2 ^ k) * 2 ^ (256 - k) + 2 ^ (256 - k) := Nat.add_lt_add_left h2q _
            _ = (N % 2 ^ k + 1) * 2 ^ (256 - k) := by ring
            _ ≤ 2 ^ k * 2 ^ (256 - k) := Nat.mul_le_mul_right _ hmk
            _ = B256 := by unfold B256; rw [← pow_add, show k + (256 - k) = 256 by omega]
        rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (by unfold B256; positivity), Nat.div_eq_of_lt hlow_lt, zero_add]
      have hmod_eq : (toU256 (st.getReg .x10) (st.getReg .x11) (st.getReg .x12) (st.getReg .x13) * 2) % B256 =
          (N % 2 ^ k) * 2 ^ (256 - k) + 2 * q := by
        rw [ha]
        have hsplit : N % 2 ^ (k + 1) = (N / 2 ^ k) % 2 * 2 ^ k + N % 2 ^ k := by
          have h1 := Nat.div_add_mod (N % 2 ^ (k + 1)) (2 ^ k)
          have h2 : N % 2 ^ (k + 1) % 2 ^ k = N % 2 ^ k := by
            rw [pow_succ]; exact Nat.mod_mul_right_mod N (2 ^ k) 2
          have h3 : N % 2 ^ (k + 1) / 2 ^ k = (N / 2 ^ k) % 2 := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          rw [h2, h3] at h1; linarith
        have hpow_eq : 2 ^ k * 2 ^ (256 - (k + 1)) * 2 = B256 := by
          unfold B256; rw [← pow_add, ← pow_succ, show k + (256 - (k + 1)) + 1 = 256 by omega]
        have hmul : ((N % 2 ^ (k + 1)) * 2 ^ (256 - (k + 1)) + q) * 2 =
            (N / 2 ^ k) % 2 * B256 + ((N % 2 ^ k) * 2 ^ (256 - k) + 2 * q) := by
          have he : 2 ^ (256 - (k + 1)) * 2 = 2 ^ (256 - k) := by
            rw [← pow_succ, show 256 - (k + 1) + 1 = 256 - k by omega]
          rw [hsplit]
          calc ((N / 2 ^ k % 2 * 2 ^ k + N % 2 ^ k) * 2 ^ (256 - (k + 1)) + q) * 2
              = N / 2 ^ k % 2 * (2 ^ k * 2 ^ (256 - (k + 1)) * 2) +
                (N % 2 ^ k * (2 ^ (256 - (k + 1)) * 2) + 2 * q) := by ring
            _ = _ := by rw [hpow_eq, he]
        have hlow_lt : (N % 2 ^ k) * 2 ^ (256 - k) + 2 * q < B256 := by
          have hmk : N % 2 ^ k < 2 ^ k := Nat.mod_lt N (by positivity)
          have h2q : 2 * q < 2 ^ (256 - k) := by
            have : 2 * q < 2 * 2 ^ (256 - (k + 1)) := Nat.mul_lt_mul_of_pos_left hq (by decide)
            have hp : 2 * 2 ^ (256 - (k + 1)) = 2 ^ (256 - k) := by
              rw [mul_comm, ← pow_succ, show 256 - (k + 1) + 1 = 256 - k by omega]
            omega
          calc (N % 2 ^ k) * 2 ^ (256 - k) + 2 * q
              < (N % 2 ^ k) * 2 ^ (256 - k) + 2 ^ (256 - k) := Nat.add_lt_add_left h2q _
            _ = (N % 2 ^ k + 1) * 2 ^ (256 - k) := by ring
            _ ≤ 2 ^ k * 2 ^ (256 - k) := Nat.mul_le_mul_right _ hmk
            _ = B256 := by unfold B256; rw [← pow_add, show k + (256 - k) = 256 by omega]
        rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow_lt]
      have hstep := restoring_div_step N D q r k hd_pos hd_lt hr hinv
      let q' := if 2 * r + (N / 2 ^ k) % 2 ≥ D then 2 * q + 1 else 2 * q
      have hq'_lt : q' < 2 ^ (256 - k) := by
        have hp : 2 * 2 ^ (256 - (k + 1)) = 2 ^ (256 - k) := by
          rw [mul_comm, ← pow_succ, show 256 - (k + 1) + 1 = 256 - k by omega]
        dsimp [q']; split_ifs <;> omega
      have hpc' : st'.pc = BitVec.ofNat 64 (4096 + 4 * (if k = 0 then 759 else 712)) := by
        rw [pst', hx8]; by_cases h0 : k = 0 <;> simp [h0]
      obtain ⟨sf, rsf, psf, msf, hqa, hrb, grf⟩ := ih (by omega) st' q' hpc' hx8_val (mst'.trans hm)
        (fun r' h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31 h8 =>
          (gr' r' h5 h6 h7 h28 h29 h30 h31 h10 h11 h12 h13 h8).trans
            (hrest r' h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31 h8))
        (by rw [hr', hbit_eq]; exact hstep.1)
        (by rw [hr', hbit_eq]; exact hstep.2)
        hq'_lt
        (by rw [ha', hbit_eq, hmod_eq]; dsimp [q']; split_ifs <;> omega)
      exact ⟨sf, (rst'.thenDo rsf).mono (by omega) (by omega), psf, msf, hqa, hrb, grf⟩
  have hN_lt : N < B256 := toU256_lt _ _ _ _
  have hs5_x8 : (s5.getReg .x8).toNat = 256 := by
    have : signExtend12 (256 : BitVec 12) = 256#64 := rfl
    simp [s5, execInstrBr, this, MachineState.getReg_setReg_eq, MachineState.getReg_setPC,
      show s4.getReg .x0 = 0#64 from rfl]
    rfl
  have hs5_r : toU256 (s5.getReg .x5) (s5.getReg .x6) (s5.getReg .x7) (s5.getReg .x28) = 0 := by
    simp [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      MachineState.getReg_setPC, show signExtend12 0#12 = 0#64 from rfl,
      show s.getReg .x0 = 0#64 from rfl, toU256]
  have hs5_a : toU256 (s5.getReg .x10) (s5.getReg .x11) (s5.getReg .x12) (s5.getReg .x13) = N := by
    simp [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, N]
  have hN_mod : N % 2 ^ 256 = N := Nat.mod_eq_of_lt hN_lt
  obtain ⟨sf, rsf, psf, msf, hqa, hrb, grf⟩ :=
    hloop 256 le_rfl s5 0 (by dsimp only [s5]; simpa [execInstrBr, MachineState.setReg, MachineState.setPC] using p5) hs5_x8
      (by simp [s5, s4, s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC])
      (fun r h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31 h8 => by
        simp [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
          h5, h6, h7, h28, h8, Ne.symm])
      (by rw [hs5_r]; exact hd_pos)
      (by rw [hs5_r]; change 0 * 2 ^ 256 + N % 2 ^ 256 + 0 * D * 2 ^ 256 = N; rw [hN_mod]; ring)
      (by norm_num)
      (by rw [hs5_a, hN_mod]; simp)
  -- Final `ret` (`JALR x0, x1, 0`) at idx 759
  let sfin := execInstrBr sf (.JALR .x0 .x1 0)
  have rret : GuardedRuns regions image sf sfin 1 1 :=
    r_step sf 759 _ (by decide) psf dec_759 rfl (by simp) (by decide) (by simp) rfl
  have hall := ((GuardedRunsLe.of_exact r_init).thenDo rsf).thenDo (GuardedRunsLe.of_exact rret)
  refine ⟨sfin, hall.mono (by decide) (by decide), ?_,
    by simp [sfin, execInstrBr, MachineState.setReg, MachineState.setPC, msf], ?_, ?_, ?_⟩
  · have hra : sf.getReg .x1 = s.getReg .x1 :=
      grf .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change (sf.getReg .x1 + signExtend12 0) &&& ~~~1#64 = _
    rw [hra, show signExtend12 (0 : BitVec 12) = 0#64 from rfl]; simp
  · simpa [sfin, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      MachineState.getReg_setPC] using hqa
  · simpa [sfin, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      MachineState.getReg_setPC] using hrb
  · intro r h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31 h8
    simp [sfin, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      MachineState.getReg_setPC]
    exact grf r h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31 h8

/-- **Complete `div_exact_s256` subroutine (`idx = 760..791`, ≤ 12,069 steps/cycles).**
For `n ∈ (-HALF256, HALF256)` and `0 < d < HALF256` with `d ∣ n`, returns `a0..a3 = n / d`,
preserves `mem` and `s3..s11` (and `a4..a7`)! -/
theorem run_div_exact_s256 {regions : MemoryRegions} (s : State)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 760))
    (hn_gt : -(HALF256 : Int) < toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13))
    (hd_pos : 0 < toI256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17))
    (hdvd : toI256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17) ∣
            toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)) :
    let n := toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
    let d := toI256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)
    ∃ s', GuardedRunsLe regions image s s' 12070 12070 ∧
      s'.pc = (s.getReg .x1) &&& ~~~(1#64) ∧
      s'.mem = s.mem ∧
      toI256 (s'.getReg .x10) (s'.getReg .x11) (s'.getReg .x12) (s'.getReg .x13) = n / d ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → s'.getReg r = s.getReg r) := by
  intro n d
  have pc_adv : ∀ (st : State) (k : Nat), st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (k + 1)) := by
    intro st k h; rw [h]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]; congr 1
  have r_step : ∀ (st : State) (k : Nat) (instr : Instr),
      k < 2 ^ 40 → st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base instr) →
      memAccess st instr = none →
      (¬∃ c r, instr = .CSRS c r) →
      (instr ≠ .ECALL ∧ instr ≠ .EBREAK) →
      ((∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP) →
      instructionCycles (.base instr) = 1 →
      GuardedRuns regions image st (execInstrBr st instr) 1 1 :=
    fun _ _ _ hk hp hd hm hb hc hp' hcy => by
      have hg := GuardedRuns.step_pure (regions := regions) hk hp hd hm hb hc hp'
      rwa [hcy] at hg
  have hd_u : toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17) = d.natAbs ∧
      d.natAbs < HALF256 ∧ 0 < d.natAbs := by
    set u := toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)
    have hlt : u < B256 := toU256_lt _ _ _ _
    have hhalf : B256 = 2 * HALF256 := by unfold B256 HALF256; ring
    have hd_def : d = if u < HALF256 then (u : Int) else (u : Int) - (B256 : Int) := rfl
    have hd_pos' : 0 < d := hd_pos
    rw [hd_def] at hd_pos' ⊢
    by_cases hu : u < HALF256
    · rw [ite_eq_left hu] at hd_pos' ⊢; exact ⟨by omega, by omega, by omega⟩
    · rw [ite_eq_right hu] at hd_pos'; omega
  let s1 := execInstrBr s (.ADDI .x18 .x1 0)
  let s2 := execInstrBr s1 (.SLTIU .x9 .x0 0)
  let s3 := execInstrBr s2 (.SRLI .x9 .x13 63)
  have p1 := pc_adv s 760 hpc; have p2 := pc_adv s1 761 p1; have p3 := pc_adv s2 762 p2
  have r_pre : GuardedRuns regions image s s3 3 3 :=
    r_step s 760 _ (by decide) hpc dec_760 rfl (by simp) (by decide) (by simp) rfl
      |>.thenDo (r_step s1 761 _ (by decide) p1 dec_761 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step s2 762 _ (by decide) p2 dec_762 rfl (by simp) (by decide) (by simp) rfl)
  have hs3_s2 : s3.getReg .x18 = s.getReg .x1 := by
    simp [s3, s2, s1, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      MachineState.getReg_setPC, show signExtend12 0#12 = 0#64 from rfl]
  have hs3_s1 : s3.getReg .x9 = (s.getReg .x13) >>> 63 := by
    simp [s3, s2, s1, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, MachineState.getReg_setPC]
  have hs3_keep : ∀ r : Reg, r ≠ .x18 → r ≠ .x9 → s3.getReg r = s.getReg r := fun r h18 h9 => by
    simp [s3, s2, s1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h18.symm, h9.symm]
  -- Reach `de_pos` (776) with `toU256 a = n.natAbs` in `≤ 13` steps!
  have h_abs : ∃ s4, GuardedRunsLe regions image s3 s4 13 13 ∧
      s4.pc = BitVec.ofNat 64 (4096 + 4 * 776) ∧ s4.mem = s.mem ∧
      toU256 (s4.getReg .x10) (s4.getReg .x11) (s4.getReg .x12) (s4.getReg .x13) = n.natAbs ∧
      s4.getReg .x9 = s3.getReg .x9 ∧ s4.getReg .x18 = s.getReg .x1 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x5 → r ≠ .x6 →
        r ≠ .x18 → r ≠ .x9 → s4.getReg r = s.getReg r) := by
    by_cases hn_neg : n < 0
    · have hs1_eq : s3.getReg .x9 = 1#64 := hs3_s1.trans ((toI256_neg_iff _ _ _ _).mp hn_neg)
      let t4 := execInstrBr s3 (.BEQ .x9 .x0 52)
      have r4 := r_step s3 763 _ (by decide) p3 dec_763 rfl (by simp) (by decide) (by simp) rfl
      have pt4 : t4.pc = BitVec.ofNat 64 (4096 + 4 * 764) := by
        dsimp only [t4, execInstrBr]; rw [hs1_eq, show s3.getReg .x0 = 0#64 from rfl]
        simp only [show (1#64 == 0#64) = false by rfl, Bool.false_eq_true, ↓reduceIte,
          MachineState.setPC, show ¬(1#64 = 0#64) by decide]
        exact pc_adv s3 763 p3
      have ht4_mem : t4.mem = s.mem := by
        dsimp only [t4, execInstrBr]; split_ifs <;> simp [s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC]
      have ht4_reg : ∀ r : Reg, t4.getReg r = s3.getReg r := fun r => by
        dsimp only [t4, execInstrBr]; split_ifs <;> simp [MachineState.getReg, MachineState.setPC]
      obtain ⟨s4, rneg, p4, m4, hu4, gr4⟩ := run_neg256_a (regions := regions) (s := t4) (idx := 764) (by decide) pt4
        dec_764 dec_765 dec_766 dec_767 dec_768 dec_769 dec_770 dec_771 dec_772 dec_773 dec_774 dec_775
      refine ⟨s4, (GuardedRunsLe.of_exact (r4.thenDo rneg)).mono (by decide) (by decide),
        p4, m4.trans ht4_mem, ?_,
        (gr4 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ht4_reg .x9),
        (gr4 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((ht4_reg .x18).trans hs3_s2),
        fun r h10 h11 h12 h13 h5 h6 h18 h9 =>
          (gr4 r h10 h11 h12 h13 h5 h6).trans ((ht4_reg r).trans (hs3_keep r h18 h9))⟩
      rw [hu4, ht4_reg, ht4_reg, ht4_reg, ht4_reg,
          hs3_keep .x10 (by decide) (by decide), hs3_keep .x11 (by decide) (by decide),
          hs3_keep .x12 (by decide) (by decide), hs3_keep .x13 (by decide) (by decide)]
      exact toU256_neg_of_neg hn_neg hn_gt
    · push Not at hn_neg
      have hs1_eq : s3.getReg .x9 = 0#64 := hs3_s1.trans ((toI256_nonneg_iff _ _ _ _).mp hn_neg)
      let s4 := execInstrBr s3 (.BEQ .x9 .x0 52)
      have r4 := r_step s3 763 _ (by decide) p3 dec_763 rfl (by simp) (by decide) (by simp) rfl
      have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 776) := by
        dsimp only [s4, execInstrBr]; rw [hs1_eq, show s3.getReg .x0 = 0#64 from rfl]
        simp only [show (0#64 == 0#64) = true by rfl, ↓reduceIte, MachineState.setPC]
        rw [show s3.pc = BitVec.ofNat 64 (4096 + 4 * 763) from p3]; rfl
      have hs4_mem : s4.mem = s.mem := by
        dsimp only [s4, execInstrBr]; split_ifs <;> simp [s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC]
      have hs4_reg : ∀ r : Reg, s4.getReg r = s3.getReg r := fun r => by
        dsimp only [s4, execInstrBr]; split_ifs <;> simp [MachineState.getReg, MachineState.setPC]
      refine ⟨s4, (GuardedRunsLe.of_exact r4).mono (by decide) (by decide),
        p4, hs4_mem, ?_, hs4_reg .x9, (hs4_reg .x18).trans hs3_s2,
        fun r _ _ _ _ _ _ h18 h9 => (hs4_reg r).trans (hs3_keep r h18 h9)⟩
      have hna : toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) = n.natAbs := by
        set u := toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
        have hlt : u < B256 := toU256_lt _ _ _ _
        have hn_def : n = if u < HALF256 then (u : Int) else (u : Int) - (B256 : Int) := rfl
        rw [hn_def] at hn_neg ⊢
        by_cases hu : u < HALF256
        · rw [ite_eq_left hu]; omega
        · rw [ite_eq_right hu] at hn_neg; omega
      rw [hs4_reg, hs4_reg, hs4_reg, hs4_reg,
          hs3_keep .x10 (by decide) (by decide), hs3_keep .x11 (by decide) (by decide),
          hs3_keep .x12 (by decide) (by decide), hs3_keep .x13 (by decide) (by decide)]
      exact hna
  obtain ⟨s4, r4, p4, m4, hu4, hs4_s1, hs4_s2, gr4⟩ := h_abs
  -- `jal ra, div_u256` at idx 776
  let s5 := execInstrBr s4 (.JAL .x1 2096876)
  have r5 := r_step s4 776 _ (by decide) p4 dec_776 rfl (by simp) (by decide) (by simp) rfl
  have p5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 707) := by
    dsimp only [s5, execInstrBr]; simp only [MachineState.setReg, MachineState.setPC, p4]; rfl
  have hra5 : s5.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 777) := by
    simp only [s5, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC,
      show (Reg.x1 : Reg) ≠ .x0 by decide, ↓reduceIte, p4]; rfl
  have hs5_reg : ∀ r : Reg, r ≠ .x1 → s5.getReg r = s4.getReg r := fun r hr => by
    simp only [s5, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm, MachineState.getReg_setPC]
  have hs5_mem : s5.mem = s.mem := by
    simp [s5, execInstrBr, MachineState.setReg, MachineState.setPC, m4]
  have h5_d : toU256 (s5.getReg .x14) (s5.getReg .x15) (s5.getReg .x16) (s5.getReg .x17) = d.natAbs := by
    rw [hs5_reg .x14 (by decide), hs5_reg .x15 (by decide), hs5_reg .x16 (by decide), hs5_reg .x17 (by decide),
        gr4 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        gr4 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        gr4 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        gr4 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hd_u.1
  obtain ⟨s6, r6, p6, m6, hq6, _, gr6⟩ :=
    run_div_u256 (regions := regions) s5 p5 (by rw [h5_d]; exact hd_u.2.2) (by rw [h5_d]; exact hd_u.2.1)
  have p6' : s6.pc = BitVec.ofNat 64 (4096 + 4 * 777) := by
    rw [p6, hra5]; exact even_pc_mask (by decide) (by decide)
  rw [show toU256 (s5.getReg .x10) (s5.getReg .x11) (s5.getReg .x12) (s5.getReg .x13) = n.natAbs by
    rw [hs5_reg .x10 (by decide), hs5_reg .x11 (by decide), hs5_reg .x12 (by decide), hs5_reg .x13 (by decide)]
    exact hu4, h5_d] at hq6
  have hs6_s1 : s6.getReg .x9 = s3.getReg .x9 := by
    rw [gr6 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs5_reg .x9 (by decide)]; exact hs4_s1
  have hs6_s2 : s6.getReg .x18 = s.getReg .x1 := by
    rw [gr6 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs5_reg .x18 (by decide)]; exact hs4_s2
  -- Sign fixup: 777..789 -> `de_done` (790)
  have hq_lt : n.natAbs / d.natAbs < HALF256 := by
    have hn_lt : n.natAbs < HALF256 := by
      have hr := toI256_range (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
      omega
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hn_lt
  have h_fix : ∃ s7, GuardedRunsLe regions image s6 s7 13 13 ∧
      s7.pc = BitVec.ofNat 64 (4096 + 4 * 790) ∧ s7.mem = s.mem ∧
      toI256 (s7.getReg .x10) (s7.getReg .x11) (s7.getReg .x12) (s7.getReg .x13) = n / d ∧
      s7.getReg .x18 = s.getReg .x1 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x5 → r ≠ .x6 → r ≠ .x18 →
        s7.getReg r = s6.getReg r) := by
    have hdiv_exact : ((n.natAbs / d.natAbs : Nat) : Int) * d = (n.natAbs : Int) := by
      have hdn : (d.natAbs : Int) = d := Int.natAbs_of_nonneg hd_pos.le
      have hdn_dvd : d.natAbs ∣ n.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      have := Nat.div_mul_cancel hdn_dvd
      have hZ : ((n.natAbs / d.natAbs * d.natAbs : Nat) : Int) = (n.natAbs : Int) := by exact_mod_cast this
      rwa [Nat.cast_mul, hdn] at hZ
    by_cases hn_neg : n < 0
    · have hs1_eq : s6.getReg .x9 = 1#64 := hs6_s1.trans (hs3_s1.trans ((toI256_neg_iff _ _ _ _).mp hn_neg))
      let t7 := execInstrBr s6 (.BEQ .x9 .x0 52)
      have r7 := r_step s6 777 _ (by decide) p6' dec_777 rfl (by simp) (by decide) (by simp) rfl
      have pt7 : t7.pc = BitVec.ofNat 64 (4096 + 4 * 778) := by
        dsimp only [t7, execInstrBr]; rw [hs1_eq, show s6.getReg .x0 = 0#64 from rfl]
        simp only [show (1#64 == 0#64) = false by rfl, Bool.false_eq_true, ↓reduceIte,
          MachineState.setPC, show ¬(1#64 = 0#64) by decide]
        exact pc_adv s6 777 p6'
      have ht7_mem : t7.mem = s.mem := by
        dsimp only [t7, execInstrBr]; split_ifs <;> simp [MachineState.setPC, m6, hs5_mem]
      have ht7_reg : ∀ r : Reg, t7.getReg r = s6.getReg r := fun r => by
        dsimp only [t7, execInstrBr]; split_ifs <;> simp [MachineState.getReg, MachineState.setPC]
      obtain ⟨s7, rneg, p7, m7, hu7, gr7⟩ := run_neg256_a (regions := regions) (s := t7) (idx := 778) (by decide) pt7
        dec_778 dec_779 dec_780 dec_781 dec_782 dec_783 dec_784 dec_785 dec_786 dec_787 dec_788 dec_789
      refine ⟨s7, (GuardedRunsLe.of_exact (r7.thenDo rneg)).mono (by decide) (by decide),
        p7, m7.trans ht7_mem, ?_,
        (gr7 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((ht7_reg .x18).trans hs6_s2),
        fun r h10 h11 h12 h13 h5 h6 _ => (gr7 r h10 h11 h12 h13 h5 h6).trans (ht7_reg r)⟩
      have hu7' : toU256 (s7.getReg .x10) (s7.getReg .x11) (s7.getReg .x12) (s7.getReg .x13) =
          (B256 - n.natAbs / d.natAbs) % B256 := by
        rw [hu7, ht7_reg, ht7_reg, ht7_reg, ht7_reg, hq6]
      rw [toI256_of_neg_nat hq_lt hu7']
      have hneg_eq : n = -(n.natAbs : Int) := by omega
      have hnd : n = (-((n.natAbs / d.natAbs : Nat) : Int)) * d := by linarith
      rw [hnd, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, Nat.mul_div_cancel _ hd_u.2.2]
      exact (Int.mul_ediv_cancel _ hd_pos.ne').symm
    · push Not at hn_neg
      have hs1_eq : s6.getReg .x9 = 0#64 := hs6_s1.trans (hs3_s1.trans ((toI256_nonneg_iff _ _ _ _).mp hn_neg))
      let s7 := execInstrBr s6 (.BEQ .x9 .x0 52)
      have r7 := r_step s6 777 _ (by decide) p6' dec_777 rfl (by simp) (by decide) (by simp) rfl
      have p7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 790) := by
        dsimp only [s7, execInstrBr]; rw [hs1_eq, show s6.getReg .x0 = 0#64 from rfl]
        simp only [↓reduceIte, MachineState.setPC, p6']; rfl
      have hs7_mem : s7.mem = s.mem := by
        dsimp only [s7, execInstrBr]; split_ifs <;> simp [MachineState.setPC, m6, hs5_mem]
      have hs7_reg : ∀ r : Reg, s7.getReg r = s6.getReg r := fun r => by
        dsimp only [s7, execInstrBr]; split_ifs <;> simp [MachineState.getReg, MachineState.setPC]
      refine ⟨s7, (GuardedRunsLe.of_exact r7).mono (by decide) (by decide),
        p7, hs7_mem, ?_, (hs7_reg .x18).trans hs6_s2, fun r _ _ _ _ _ _ _ => hs7_reg r⟩
      have hu7' : toU256 (s7.getReg .x10) (s7.getReg .x11) (s7.getReg .x12) (s7.getReg .x13) = n.natAbs / d.natAbs := by
        rw [hs7_reg, hs7_reg, hs7_reg, hs7_reg, hq6]
      unfold toI256; rw [hu7']; dsimp only; rw [ite_eq_left hq_lt]
      have hpos_eq : n = (n.natAbs : Int) := by omega
      have hnd : n = ((n.natAbs / d.natAbs : Nat) : Int) * d := by linarith
      rw [hnd, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel _ hd_u.2.2]
      exact (Int.mul_ediv_cancel _ hd_pos.ne').symm
  obtain ⟨s7, r7, p7, m7, hi7, hs7_s2, gr7⟩ := h_fix
  -- Epilogue: 790..791 (`addi ra, s2, 0; ret`)
  let s8 := execInstrBr s7 (.ADDI .x1 .x18 0)
  let s9 := execInstrBr s8 (.JALR .x0 .x1 0)
  have p8 := pc_adv s7 790 p7
  have r8 := r_step s7 790 _ (by decide) p7 dec_790 rfl (by simp) (by decide) (by simp) rfl
  have r9 := r_step s8 791 _ (by decide) p8 dec_791 rfl (by simp) (by decide) (by simp) rfl
  have hall := ((((GuardedRunsLe.of_exact r_pre).thenDo r4).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo r7
    |>.thenDo (GuardedRunsLe.of_exact (r8.thenDo r9))
  refine ⟨s9, hall.mono (by decide) (by decide), ?_,
    by simp [s9, s8, execInstrBr, MachineState.setReg, MachineState.setPC, m7], ?_, ?_⟩
  · change (s8.getReg .x1 + signExtend12 0) &&& ~~~1#64 = _
    simp [s8, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC, hs7_s2]
    simp [show signExtend12 0#12 = 0#64 from rfl]
  · simpa [s9, s8, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC] using hi7
  · intro r h10 h11 h12 h13 h1 h5 h6 h7 h28 h29 h30 h31 h8 h9 h18
    by_cases h0 : r = .x0
    · subst h0; rfl
    · have hs9r : s9.getReg r = s8.getReg r := by
        simp only [s9, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h0), MachineState.getReg_setPC]
      have hs8r : s8.getReg r = s7.getReg r := by
        simp only [s8, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1), MachineState.getReg_setPC]
      rw [hs9r, hs8r, gr7 r h10 h11 h12 h13 h5 h6 h18,
          gr6 r h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31 h8, hs5_reg r h1]
      exact gr4 r h10 h11 h12 h13 h5 h6 h18 h9

/-- **Complete `round_div_s256` subroutine (`idx = 792..851`, ≤ 12,098 steps/cycles).**
For `0 < d < HALF256` and `-(HALF256 : Int) + 1 < n < HALF256 - 1`, computes
the exact symmetric half-away-from-zero quotient (definitionally equal to `LLLMath.roundSym n d`):
preserves `mem` and all registers outside `{a0..a7, t0..t6, ra, s0, s1, s2}`. -/
theorem run_round_div_s256 {regions : MemoryRegions} (s : State)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 792))
    (hd_pos : 0 < toI256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17))
    (hn_gt : -(HALF256 : Int) + 1 < toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13))
    (hn_lt : toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) < (HALF256 : Int) - 1) :
    let n := toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
    let d := toI256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)
    let q0 := n.natAbs / d.natAbs
    let r0 := n.natAbs % d.natAbs
    let q1 := if r0 ≥ d.natAbs - r0 then q0 + 1 else q0
    let q := if n < 0 then -(q1 : Int) else (q1 : Int)
    ∃ s', GuardedRunsLe regions image s s' 12098 12098 ∧
      s'.pc = (s.getReg .x1) &&& ~~~(1#64) ∧
      s'.mem = s.mem ∧
      toI256 (s'.getReg .x10) (s'.getReg .x11) (s'.getReg .x12) (s'.getReg .x13) = q ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
        r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → s'.getReg r = s.getReg r) := by
  intro n d q0 r0 q1 q
  have pc_adv : ∀ (st : State) (k : Nat), st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (k + 1)) := by
    intro st k h; rw [h]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]; congr 1
  have r_step : ∀ (st : State) (k : Nat) (instr : Instr),
      k < 2 ^ 40 → st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base instr) →
      memAccess st instr = none →
      (¬∃ c r, instr = .CSRS c r) →
      (instr ≠ .ECALL ∧ instr ≠ .EBREAK) →
      ((∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP) →
      instructionCycles (.base instr) = 1 →
      GuardedRuns regions image st (execInstrBr st instr) 1 1 :=
    fun _ _ _ hk hp hd hm hb hc hp' hcy => by
      have hg := GuardedRuns.step_pure (regions := regions) hk hp hd hm hb hc hp'
      rwa [hcy] at hg
  have hd_u : toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17) = d.natAbs ∧
      d.natAbs < HALF256 ∧ 0 < d.natAbs := by
    set u := toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)
    have hlt : u < B256 := toU256_lt _ _ _ _
    have hhalf : B256 = 2 * HALF256 := by unfold B256 HALF256; ring
    have hd_def : d = if u < HALF256 then (u : Int) else (u : Int) - (B256 : Int) := rfl
    have hd_pos' : 0 < d := hd_pos
    rw [hd_def] at hd_pos' ⊢
    by_cases hu : u < HALF256
    · rw [ite_eq_left hu] at hd_pos' ⊢; exact ⟨by omega, by omega, by omega⟩
    · rw [ite_eq_right hu] at hd_pos'; omega
  -- Prologue: 792..793 (`addi s2, ra, 0; srli s1, a3, 63`)
  let s1 := execInstrBr s (.ADDI .x18 .x1 0)
  let s2 := execInstrBr s1 (.SRLI .x9 .x13 63)
  have p1 := pc_adv s 792 hpc; have p2 := pc_adv s1 793 p1
  have r_pre : GuardedRuns regions image s s2 2 2 :=
    (r_step s 792 _ (by decide) hpc dec_792 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step s1 793 _ (by decide) p1 dec_793 rfl (by simp) (by decide) (by simp) rfl)
  have hs2_s2 : s2.getReg .x18 = s.getReg .x1 := by
    simp [s2, s1, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      MachineState.getReg_setPC, show signExtend12 0#12 = 0#64 from rfl]
  have hs2_s1 : s2.getReg .x9 = (s.getReg .x13) >>> 63 := by
    simp [s2, s1, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, MachineState.getReg_setPC]
  have hs2_keep : ∀ r : Reg, r ≠ .x18 → r ≠ .x9 → s2.getReg r = s.getReg r := fun r h18 h9 => by
    simp [s2, s1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h18.symm, h9.symm]
  -- Reach `rd_pos` (807) with `toU256 a = n.natAbs` in `≤ 13` steps!
  have h_abs : ∃ s3, GuardedRunsLe regions image s2 s3 13 13 ∧
      s3.pc = BitVec.ofNat 64 (4096 + 4 * 807) ∧ s3.mem = s.mem ∧
      toU256 (s3.getReg .x10) (s3.getReg .x11) (s3.getReg .x12) (s3.getReg .x13) = n.natAbs ∧
      s3.getReg .x9 = s2.getReg .x9 ∧ s3.getReg .x18 = s.getReg .x1 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x5 → r ≠ .x6 →
        r ≠ .x18 → r ≠ .x9 → s3.getReg r = s.getReg r) := by
    by_cases hn_neg : n < 0
    · have hs1_eq : s2.getReg .x9 = 1#64 := hs2_s1.trans ((toI256_neg_iff _ _ _ _).mp hn_neg)
      let t3 := execInstrBr s2 (.BEQ .x9 .x0 52)
      have r3 := r_step s2 794 _ (by decide) p2 dec_794 rfl (by simp) (by decide) (by simp) rfl
      have pt3 : t3.pc = BitVec.ofNat 64 (4096 + 4 * 795) := by
        dsimp only [t3, execInstrBr]; rw [hs1_eq, show s2.getReg .x0 = 0#64 from rfl]
        simp only [show (1#64 == 0#64) = false by rfl, Bool.false_eq_true, ↓reduceIte,
          MachineState.setPC, show ¬(1#64 = 0#64) by decide]
        exact pc_adv s2 794 p2
      have ht3_mem : t3.mem = s.mem := by
        dsimp only [t3, execInstrBr]; split_ifs <;> simp [s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC]
      have ht3_reg : ∀ r : Reg, t3.getReg r = s2.getReg r := fun r => by
        dsimp only [t3, execInstrBr]; split_ifs <;> simp [MachineState.getReg, MachineState.setPC]
      obtain ⟨s3, rneg, p3, m3, hu3, gr3⟩ := run_neg256_a (regions := regions) (s := t3) (idx := 795) (by decide) pt3
        dec_795 dec_796 dec_797 dec_798 dec_799 dec_800 dec_801 dec_802 dec_803 dec_804 dec_805 dec_806
      refine ⟨s3, (GuardedRunsLe.of_exact (r3.thenDo rneg)).mono (by decide) (by decide),
        p3, m3.trans ht3_mem, ?_,
        (gr3 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ht3_reg .x9),
        (gr3 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((ht3_reg .x18).trans hs2_s2),
        fun r h10 h11 h12 h13 h5 h6 h18 h9 =>
          (gr3 r h10 h11 h12 h13 h5 h6).trans ((ht3_reg r).trans (hs2_keep r h18 h9))⟩
      rw [hu3, ht3_reg, ht3_reg, ht3_reg, ht3_reg,
          hs2_keep .x10 (by decide) (by decide), hs2_keep .x11 (by decide) (by decide),
          hs2_keep .x12 (by decide) (by decide), hs2_keep .x13 (by decide) (by decide)]
      exact toU256_neg_of_neg hn_neg (by omega)
    · push Not at hn_neg
      have hs1_eq : s2.getReg .x9 = 0#64 := hs2_s1.trans ((toI256_nonneg_iff _ _ _ _).mp hn_neg)
      let s3 := execInstrBr s2 (.BEQ .x9 .x0 52)
      have r3 := r_step s2 794 _ (by decide) p2 dec_794 rfl (by simp) (by decide) (by simp) rfl
      have p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 807) := by
        dsimp only [s3, execInstrBr]; rw [hs1_eq, show s2.getReg .x0 = 0#64 from rfl]
        simp only [show (0#64 == 0#64) = true by rfl, ↓reduceIte, MachineState.setPC]
        rw [show s2.pc = BitVec.ofNat 64 (4096 + 4 * 794) from p2]; rfl
      have hs3_mem : s3.mem = s.mem := by
        dsimp only [s3, execInstrBr]; split_ifs <;> simp [s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC]
      have hs3_reg : ∀ r : Reg, s3.getReg r = s2.getReg r := fun r => by
        dsimp only [s3, execInstrBr]; split_ifs <;> simp [MachineState.getReg, MachineState.setPC]
      refine ⟨s3, (GuardedRunsLe.of_exact r3).mono (by decide) (by decide),
        p3, hs3_mem, ?_, hs3_reg .x9, (hs3_reg .x18).trans hs2_s2,
        fun r _ _ _ _ _ _ h18 h9 => (hs3_reg r).trans (hs2_keep r h18 h9)⟩
      have hna : toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) = n.natAbs := by
        set u := toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
        have hlt : u < B256 := toU256_lt _ _ _ _
        have hn_def : n = if u < HALF256 then (u : Int) else (u : Int) - (B256 : Int) := rfl
        rw [hn_def] at hn_neg ⊢
        by_cases hu : u < HALF256
        · rw [ite_eq_left hu]; omega
        · rw [ite_eq_right hu] at hn_neg; omega
      rw [hs3_reg, hs3_reg, hs3_reg, hs3_reg,
          hs2_keep .x10 (by decide) (by decide), hs2_keep .x11 (by decide) (by decide),
          hs2_keep .x12 (by decide) (by decide), hs2_keep .x13 (by decide) (by decide)]
      exact hna
  obtain ⟨s3, r3, p3, m3, hu3, hs3_s1, hs3_s2, gr3⟩ := h_abs
  -- `jal ra, div_u256` at idx 807
  let s4 := execInstrBr s3 (.JAL .x1 2096752)
  have r4 := r_step s3 807 _ (by decide) p3 dec_807 rfl (by simp) (by decide) (by simp) rfl
  have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 707) := by
    dsimp only [s4, execInstrBr]; simp only [MachineState.setReg, MachineState.setPC, p3]; rfl
  have hra4 : s4.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 808) := by
    simp only [s4, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC,
      show (Reg.x1 : Reg) ≠ .x0 by decide, ↓reduceIte, p3]; rfl
  have hs4_reg : ∀ r : Reg, r ≠ .x1 → s4.getReg r = s3.getReg r := fun r hr => by
    simp only [s4, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ hr.symm, MachineState.getReg_setPC]
  have hs4_mem : s4.mem = s.mem := by
    simp [s4, execInstrBr, MachineState.setReg, MachineState.setPC, m3]
  have h4_d : toU256 (s4.getReg .x14) (s4.getReg .x15) (s4.getReg .x16) (s4.getReg .x17) = d.natAbs := by
    rw [hs4_reg .x14 (by decide), hs4_reg .x15 (by decide), hs4_reg .x16 (by decide), hs4_reg .x17 (by decide),
        gr3 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        gr3 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        gr3 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        gr3 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hd_u.1
  obtain ⟨s5, r5, p5, m5, hq5, hr5, gr5⟩ :=
    run_div_u256 (regions := regions) s4 p4 (by rw [h4_d]; exact hd_u.2.2) (by rw [h4_d]; exact hd_u.2.1)
  have p5' : s5.pc = BitVec.ofNat 64 (4096 + 4 * 808) := by
    rw [p5, hra4]; exact even_pc_mask (by decide) (by decide)
  rw [show toU256 (s4.getReg .x10) (s4.getReg .x11) (s4.getReg .x12) (s4.getReg .x13) = n.natAbs by
    rw [hs4_reg .x10 (by decide), hs4_reg .x11 (by decide), hs4_reg .x12 (by decide), hs4_reg .x13 (by decide)]
    exact hu3, h4_d] at hq5 hr5
  -- Subtract `a4..a7 = d - r0` (idx 808..821, 14 steps)
  let v1 := execInstrBr s5 (.SLTU .x29 .x14 .x5)
  let v2 := execInstrBr v1 (.SUB .x14 .x14 .x5)
  let v3 := execInstrBr v2 (.SLTU .x30 .x15 .x6)
  let v4 := execInstrBr v3 (.SUB .x15 .x15 .x6)
  let v5 := execInstrBr v4 (.SLTU .x31 .x15 .x29)
  let v6 := execInstrBr v5 (.SUB .x15 .x15 .x29)
  let v7 := execInstrBr v6 (.OR .x29 .x30 .x31)
  let v8 := execInstrBr v7 (.SLTU .x30 .x16 .x7)
  let v9 := execInstrBr v8 (.SUB .x16 .x16 .x7)
  let v10 := execInstrBr v9 (.SLTU .x31 .x16 .x29)
  let v11 := execInstrBr v10 (.SUB .x16 .x16 .x29)
  let v12 := execInstrBr v11 (.OR .x29 .x30 .x31)
  let v13 := execInstrBr v12 (.SUB .x17 .x17 .x28)
  let v14 := execInstrBr v13 (.SUB .x17 .x17 .x29)
  have qv1 := pc_adv s5 808 p5'; have qv2 := pc_adv v1 809 qv1; have qv3 := pc_adv v2 810 qv2
  have qv4 := pc_adv v3 811 qv3; have qv5 := pc_adv v4 812 qv4; have qv6 := pc_adv v5 813 qv5
  have qv7 := pc_adv v6 814 qv6; have qv8 := pc_adv v7 815 qv7; have qv9 := pc_adv v8 816 qv8
  have qv10 := pc_adv v9 817 qv9; have qv11 := pc_adv v10 818 qv10; have qv12 := pc_adv v11 819 qv11
  have qv13 := pc_adv v12 820 qv12; have qv14 := pc_adv v13 821 qv13
  have rv : GuardedRuns regions image s5 v14 14 14 :=
    (r_step s5 808 _ (by decide) p5' dec_808 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v1 809 _ (by decide) qv1 dec_809 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v2 810 _ (by decide) qv2 dec_810 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v3 811 _ (by decide) qv3 dec_811 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v4 812 _ (by decide) qv4 dec_812 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v5 813 _ (by decide) qv5 dec_813 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v6 814 _ (by decide) qv6 dec_814 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v7 815 _ (by decide) qv7 dec_815 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v8 816 _ (by decide) qv8 dec_816 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v9 817 _ (by decide) qv9 dec_817 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v10 818 _ (by decide) qv10 dec_818 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v11 819 _ (by decide) qv11 dec_819 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v12 820 _ (by decide) qv12 dec_820 rfl (by simp) (by decide) (by simp) rfl)
      |>.thenDo (r_step v13 821 _ (by decide) qv13 dec_821 rfl (by simp) (by decide) (by simp) rfl)
  have hs5_d : toU256 (s5.getReg .x14) (s5.getReg .x15) (s5.getReg .x16) (s5.getReg .x17) = d.natAbs := by
    have h14 := gr5 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h15 := gr5 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h16 := gr5 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h17 := gr5 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [h14, h15, h16, h17, h4_d]
  have hv14_dmr : toU256 (v14.getReg .x14) (v14.getReg .x15) (v14.getReg .x16) (v14.getReg .x17) = d.natAbs - r0 := by
    have hle : r0 ≤ d.natAbs := (Nat.mod_lt _ hd_u.2.2).le
    have hsub := sub256_spec (s5.getReg .x14) (s5.getReg .x15) (s5.getReg .x16) (s5.getReg .x17)
      (s5.getReg .x5) (s5.getReg .x6) (s5.getReg .x7) (s5.getReg .x28) (by rw [hs5_d, hr5]; exact hle)
    rw [hs5_d, hr5] at hsub
    simpa [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, execInstrBr,
      MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, MachineState.getReg_setPC] using hsub
  have hv14_r : toU256 (v14.getReg .x5) (v14.getReg .x6) (v14.getReg .x7) (v14.getReg .x28) = r0 := by
    simpa [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, execInstrBr,
      MachineState.getReg_setReg_ne, MachineState.getReg_setPC] using hr5
  have hv14_keep : ∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      v14.getReg r = s5.getReg r := fun r h14 h15 h16 h17 h29 h30 h31 => by
    simp [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, execInstrBr,
      MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
      h14.symm, h15.symm, h16.symm, h17.symm, h29.symm, h30.symm, h31.symm]
  have hv14_mem : v14.mem = s.mem := by
    simp [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, execInstrBr,
      MachineState.setReg, MachineState.setPC, m5, hs4_mem]
  -- Compare `t0..t3 = r0` vs `a4..a7 = d - r0` (idx 822..829, ≤ 8 steps)
  have hlt_iff := lt_u256_iff (v14.getReg .x5) (v14.getReg .x6) (v14.getReg .x7) (v14.getReg .x28)
    (v14.getReg .x14) (v14.getReg .x15) (v14.getReg .x16) (v14.getReg .x17)
  rw [hv14_r, hv14_dmr] at hlt_iff
  have step_bltu_t : ∀ (u : State) (k : Nat) (ra rb : Reg) (off : BitVec 13) (tgt : Nat),
      k < 2 ^ 40 → u.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base (.BLTU ra rb off)) →
      (u.getReg ra).toNat < (u.getReg rb).toNat →
      BitVec.ofNat 64 (4096 + 4 * k) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * tgt) →
      ∃ u', GuardedRuns regions image u u' 1 1 ∧ u'.pc = BitVec.ofNat 64 (4096 + 4 * tgt) ∧
        u'.mem = u.mem ∧ ∀ r, u'.getReg r = u.getReg r := by
    intro u k ra rb off tgt hk hpu hd hlt hto
    refine ⟨execInstrBr u (.BLTU ra rb off), r_step u k _ hk hpu hd rfl (by simp) (by simp) (by simp) rfl,
      ?_, by dsimp only [execInstrBr]; split_ifs <;> rfl,
      fun r => by dsimp only [execInstrBr]; split_ifs <;> rfl⟩
    have hb : BitVec.ult (u.getReg ra) (u.getReg rb) = true := by simp [BitVec.ult, hlt]
    dsimp only [execInstrBr]; rw [hb]; simp only [↓reduceIte, MachineState.setPC, hpu, hto]
  have step_bltu_nt : ∀ (u : State) (k : Nat) (ra rb : Reg) (off : BitVec 13),
      k < 2 ^ 40 → u.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base (.BLTU ra rb off)) →
      ¬((u.getReg ra).toNat < (u.getReg rb).toNat) →
      ∃ u', GuardedRuns regions image u u' 1 1 ∧ u'.pc = BitVec.ofNat 64 (4096 + 4 * (k + 1)) ∧
        u'.mem = u.mem ∧ ∀ r, u'.getReg r = u.getReg r := by
    intro u k ra rb off hk hpu hd hlt
    refine ⟨execInstrBr u (.BLTU ra rb off), r_step u k _ hk hpu hd rfl (by simp) (by simp) (by simp) rfl,
      ?_, by dsimp only [execInstrBr]; split_ifs <;> rfl,
      fun r => by dsimp only [execInstrBr]; split_ifs <;> rfl⟩
    have hb : BitVec.ult (u.getReg ra) (u.getReg rb) = false := by simp [BitVec.ult, hlt]
    dsimp only [execInstrBr]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, MachineState.setPC, pc_adv u k hpu]
  have step_bne_t : ∀ (u : State) (k : Nat) (ra rb : Reg) (off : BitVec 13) (tgt : Nat),
      k < 2 ^ 40 → u.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base (.BNE ra rb off)) →
      u.getReg ra ≠ u.getReg rb →
      BitVec.ofNat 64 (4096 + 4 * k) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * tgt) →
      ∃ u', GuardedRuns regions image u u' 1 1 ∧ u'.pc = BitVec.ofNat 64 (4096 + 4 * tgt) ∧
        u'.mem = u.mem ∧ ∀ r, u'.getReg r = u.getReg r := by
    intro u k ra rb off tgt hk hpu hd hne hto
    refine ⟨execInstrBr u (.BNE ra rb off), r_step u k _ hk hpu hd rfl (by simp) (by simp) (by simp) rfl,
      ?_, by dsimp only [execInstrBr]; split_ifs <;> rfl,
      fun r => by dsimp only [execInstrBr]; split_ifs <;> rfl⟩
    dsimp only [execInstrBr]
    have hb : (u.getReg ra != u.getReg rb) = true := bne_iff_ne.mpr hne
    simp only [hb, ↓reduceIte, MachineState.setPC, hpu, hto]
  have step_bne_nt : ∀ (u : State) (k : Nat) (ra rb : Reg) (off : BitVec 13),
      k < 2 ^ 40 → u.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base (.BNE ra rb off)) →
      u.getReg ra = u.getReg rb →
      ∃ u', GuardedRuns regions image u u' 1 1 ∧ u'.pc = BitVec.ofNat 64 (4096 + 4 * (k + 1)) ∧
        u'.mem = u.mem ∧ ∀ r, u'.getReg r = u.getReg r := by
    intro u k ra rb off hk hpu hd heq
    refine ⟨execInstrBr u (.BNE ra rb off), r_step u k _ hk hpu hd rfl (by simp) (by simp) (by simp) rfl,
      ?_, by dsimp only [execInstrBr]; split_ifs <;> rfl,
      fun r => by dsimp only [execInstrBr]; split_ifs <;> rfl⟩
    dsimp only [execInstrBr]
    have hb : (u.getReg ra != u.getReg rb) = false := by rw [heq, bne_self_eq_false]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, MachineState.setPC, pc_adv u k hpu]
  have hcmp : ∀ (tgt : Nat),
      ((r0 < d.natAbs - r0 ∧ tgt = 837) ∨ (r0 ≥ d.natAbs - r0 ∧ tgt = 830)) →
      ∃ st, GuardedRunsLe regions image v14 st 8 8 ∧
        st.pc = BitVec.ofNat 64 (4096 + 4 * tgt) ∧ st.mem = s.mem ∧ (∀ r, st.getReg r = v14.getReg r) := by
    intro tgt hchk
    by_cases h3lt : (v14.getReg .x28).toNat < (v14.getReg .x17).toNat
    · have hlt := hlt_iff.mpr (Or.inl h3lt)
      have htgt : tgt = 837 := by rcases hchk with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
      subst htgt
      obtain ⟨u, ru, pu, mu, gru⟩ := step_bltu_t v14 822 .x28 .x17 60 837 (by decide) qv14 dec_822 h3lt rfl
      exact ⟨u, (GuardedRunsLe.of_exact ru).mono (by decide) (by decide), pu, mu.trans hv14_mem, gru⟩
    · obtain ⟨u1, r1, pu1, mu1, g1⟩ := step_bltu_nt v14 822 .x28 .x17 60 (by decide) qv14 dec_822 h3lt
      by_cases h3eq : v14.getReg .x28 = v14.getReg .x17
      · obtain ⟨u2, r2, pu2, mu2, g2⟩ := step_bne_nt u1 823 .x28 .x17 28 (by decide) pu1 dec_823 (by rw [g1, g1]; exact h3eq)
        by_cases h2lt : (v14.getReg .x7).toNat < (v14.getReg .x16).toNat
        · have hlt := hlt_iff.mpr (Or.inr ⟨h3eq, Or.inl h2lt⟩)
          have htgt : tgt = 837 := by rcases hchk with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
          subst htgt
          obtain ⟨u3, r3', pu3, mu3, g3⟩ := step_bltu_t u2 824 .x7 .x16 52 837 (by decide) pu2 dec_824 (by rw [g2, g2, g1, g1]; exact h2lt) rfl
          exact ⟨u3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3')).mono (by decide) (by decide),
            pu3, by simp [mu3, mu2, mu1, hv14_mem], fun r => by simp [g3, g2, g1]⟩
        · obtain ⟨u3, r3', pu3, mu3, g3⟩ := step_bltu_nt u2 824 .x7 .x16 52 (by decide) pu2 dec_824 (by rw [g2, g2, g1, g1]; exact h2lt)
          by_cases h2eq : v14.getReg .x7 = v14.getReg .x16
          · obtain ⟨u4, r4', pu4, mu4, g4⟩ := step_bne_nt u3 825 .x7 .x16 20 (by decide) pu3 dec_825 (by rw [g3, g3, g2, g2, g1, g1]; exact h2eq)
            by_cases h1lt : (v14.getReg .x6).toNat < (v14.getReg .x15).toNat
            · have hlt := hlt_iff.mpr (Or.inr ⟨h3eq, Or.inr ⟨h2eq, Or.inl h1lt⟩⟩)
              have htgt : tgt = 837 := by rcases hchk with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
              subst htgt
              obtain ⟨u5, r5', pu5, mu5, g5⟩ := step_bltu_t u4 826 .x6 .x15 44 837 (by decide) pu4 dec_826 (by rw [g4, g4, g3, g3, g2, g2, g1, g1]; exact h1lt) rfl
              exact ⟨u5, (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3').thenDo r4').thenDo r5')).mono (by decide) (by decide),
                pu5, by simp [mu5, mu4, mu3, mu2, mu1, hv14_mem], fun r => by simp [g5, g4, g3, g2, g1]⟩
            · obtain ⟨u5, r5', pu5, mu5, g5⟩ := step_bltu_nt u4 826 .x6 .x15 44 (by decide) pu4 dec_826 (by rw [g4, g4, g3, g3, g2, g2, g1, g1]; exact h1lt)
              by_cases h1eq : v14.getReg .x6 = v14.getReg .x15
              · obtain ⟨u6, r6', pu6, mu6, g6⟩ := step_bne_nt u5 827 .x6 .x15 12 (by decide) pu5 dec_827 (by rw [g5, g5, g4, g4, g3, g3, g2, g2, g1, g1]; exact h1eq)
                by_cases h0lt : (v14.getReg .x5).toNat < (v14.getReg .x14).toNat
                · have hlt := hlt_iff.mpr (Or.inr ⟨h3eq, Or.inr ⟨h2eq, Or.inr ⟨h1eq, h0lt⟩⟩⟩)
                  have htgt : tgt = 837 := by rcases hchk with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
                  subst htgt
                  obtain ⟨u7, r7', pu7, mu7, g7⟩ := step_bltu_t u6 828 .x5 .x14 36 837 (by decide) pu6 dec_828 (by rw [g6, g6, g5, g5, g4, g4, g3, g3, g2, g2, g1, g1]; exact h0lt) rfl
                  exact ⟨u7, (GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3').thenDo r4').thenDo r5').thenDo r6').thenDo r7')).mono (by decide) (by decide),
                    pu7, by simp [mu7, mu6, mu5, mu4, mu3, mu2, mu1, hv14_mem], fun r => by simp [g7, g6, g5, g4, g3, g2, g1]⟩
                · have hge : r0 ≥ d.natAbs - r0 := by
                    by_contra hlt'; push Not at hlt'
                    rcases hlt_iff.mp hlt' with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;> omega
                  have htgt : tgt = 830 := by rcases hchk with ⟨h, _⟩ | ⟨_, h⟩; omega; exact h
                  subst htgt
                  obtain ⟨u7, r7', pu7, mu7, g7⟩ := step_bltu_nt u6 828 .x5 .x14 36 (by decide) pu6 dec_828 (by rw [g6, g6, g5, g5, g4, g4, g3, g3, g2, g2, g1, g1]; exact h0lt)
                  let u8 := execInstrBr u7 (.JAL .x0 4)
                  have r8' := r_step u7 829 _ (by decide) pu7 dec_829 rfl (by simp) (by decide) (by simp) rfl
                  have pu8 : u8.pc = BitVec.ofNat 64 (4096 + 4 * 830) := by
                    dsimp only [u8, execInstrBr]; simp only [MachineState.setReg, MachineState.setPC, pu7]; rfl
                  have hu8_mem : u8.mem = u7.mem := rfl
                  have hu8_reg : ∀ r : Reg, u8.getReg r = u7.getReg r := fun r => by
                    cases r <;> rfl
                  exact ⟨u8, (GuardedRunsLe.of_exact (((((((r1.thenDo r2).thenDo r3').thenDo r4').thenDo r5').thenDo r6').thenDo r7').thenDo r8')).mono (by decide) (by decide),
                    pu8, by rw [hu8_mem, mu7, mu6, mu5, mu4, mu3, mu2, mu1, hv14_mem],
                    fun r => by rw [hu8_reg, g7, g6, g5, g4, g3, g2, g1]⟩
              · have hge : r0 ≥ d.natAbs - r0 := by
                  by_contra hlt'; push Not at hlt'
                  rcases hlt_iff.mp hlt' with h | ⟨_, h | ⟨_, h | ⟨he, _⟩⟩⟩ <;> [omega; omega; omega; exact h1eq he]
                have htgt : tgt = 830 := by rcases hchk with ⟨h, _⟩ | ⟨_, h⟩; omega; exact h
                subst htgt
                obtain ⟨u6, r6', pu6, mu6, g6⟩ := step_bne_t u5 827 .x6 .x15 12 830 (by decide) pu5 dec_827 (by rw [g5, g5, g4, g4, g3, g3, g2, g2, g1, g1]; exact h1eq) rfl
                exact ⟨u6, (GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3').thenDo r4').thenDo r5').thenDo r6')).mono (by decide) (by decide),
                  pu6, by simp [mu6, mu5, mu4, mu3, mu2, mu1, hv14_mem], fun r => by simp [g6, g5, g4, g3, g2, g1]⟩
          · have hge : r0 ≥ d.natAbs - r0 := by
              by_contra hlt'; push Not at hlt'
              rcases hlt_iff.mp hlt' with h | ⟨_, h | ⟨he, _⟩⟩ <;> [omega; omega; exact h2eq he]
            have htgt : tgt = 830 := by rcases hchk with ⟨h, _⟩ | ⟨_, h⟩; omega; exact h
            subst htgt
            obtain ⟨u4, r4', pu4, mu4, g4⟩ := step_bne_t u3 825 .x7 .x16 20 830 (by decide) pu3 dec_825 (by rw [g3, g3, g2, g2, g1, g1]; exact h2eq) rfl
            exact ⟨u4, (GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3').thenDo r4')).mono (by decide) (by decide),
              pu4, by simp [mu4, mu3, mu2, mu1, hv14_mem], fun r => by simp [g4, g3, g2, g1]⟩
      · have hge : r0 ≥ d.natAbs - r0 := by
          by_contra hlt'; push Not at hlt'
          rcases hlt_iff.mp hlt' with h | ⟨he, _⟩ <;> [omega; exact h3eq he]
        have htgt : tgt = 830 := by rcases hchk with ⟨h, _⟩ | ⟨_, h⟩; omega; exact h
        subst htgt
        obtain ⟨u2, r2, pu2, mu2, g2⟩ := step_bne_t u1 823 .x28 .x17 28 830 (by decide) pu1 dec_823 (by rw [g1, g1]; exact h3eq) rfl
        exact ⟨u2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by decide) (by decide),
          pu2, by simp [mu2, mu1, hv14_mem], fun r => by simp [g2, g1]⟩
  have hq1_lt : q1 < HALF256 := by
    have hn_abs : n.natAbs < HALF256 - 1 := by omega
    have hq0_le : q0 ≤ n.natAbs := Nat.div_le_self _ _
    dsimp [q1]; split_ifs <;> omega
  -- Reach `rd_sign` (837) with `toU256 a = q1` in `≤ 15` steps from `v14`!
  have h_inc : ∃ s6, GuardedRunsLe regions image v14 s6 15 15 ∧
      s6.pc = BitVec.ofNat 64 (4096 + 4 * 837) ∧ s6.mem = s.mem ∧
      toU256 (s6.getReg .x10) (s6.getReg .x11) (s6.getReg .x12) (s6.getReg .x13) = q1 ∧
      s6.getReg .x9 = s3.getReg .x9 ∧ s6.getReg .x18 = s.getReg .x1 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x5 →
        s6.getReg r = v14.getReg r) := by
    have hs5_s1 : v14.getReg .x9 = s3.getReg .x9 := by
      rw [hv14_keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          gr5 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4_reg .x9 (by decide)]
    have hs5_s2 : v14.getReg .x18 = s.getReg .x1 := by
      rw [hv14_keep .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          gr5 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4_reg .x18 (by decide)]
      exact hs3_s2
    have hq_v14 : toU256 (v14.getReg .x10) (v14.getReg .x11) (v14.getReg .x12) (v14.getReg .x13) = q0 := by
      rw [hv14_keep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hv14_keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hv14_keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hv14_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hq5
    by_cases hge : r0 ≥ d.natAbs - r0
    · obtain ⟨st, rst, pst, mst, gst⟩ := hcmp 830 (Or.inr ⟨hge, rfl⟩)
      -- Increment `a0..a3` by 1 (`idx = 830..836`, 7 steps)
      let w1 := execInstrBr st (.ADDI .x10 .x10 1)
      let w2 := execInstrBr w1 (.SLTIU .x5 .x10 1)
      let w3 := execInstrBr w2 (.ADD .x11 .x11 .x5)
      let w4 := execInstrBr w3 (.SLTU .x5 .x11 .x5)
      let w5 := execInstrBr w4 (.ADD .x12 .x12 .x5)
      let w6 := execInstrBr w5 (.SLTU .x5 .x12 .x5)
      let w7 := execInstrBr w6 (.ADD .x13 .x13 .x5)
      have pw1 := pc_adv st 830 pst; have pw2 := pc_adv w1 831 pw1; have pw3 := pc_adv w2 832 pw2
      have pw4 := pc_adv w3 833 pw3; have pw5 := pc_adv w4 834 pw4; have pw6 := pc_adv w5 835 pw5
      have pw7 := pc_adv w6 836 pw6
      have rw_ : GuardedRuns regions image st w7 7 7 :=
        (r_step st 830 _ (by decide) pst dec_830 rfl (by simp) (by decide) (by simp) rfl)
          |>.thenDo (r_step w1 831 _ (by decide) pw1 dec_831 rfl (by simp) (by decide) (by simp) rfl)
          |>.thenDo (r_step w2 832 _ (by decide) pw2 dec_832 rfl (by simp) (by decide) (by simp) rfl)
          |>.thenDo (r_step w3 833 _ (by decide) pw3 dec_833 rfl (by simp) (by decide) (by simp) rfl)
          |>.thenDo (r_step w4 834 _ (by decide) pw4 dec_834 rfl (by simp) (by decide) (by simp) rfl)
          |>.thenDo (r_step w5 835 _ (by decide) pw5 dec_835 rfl (by simp) (by decide) (by simp) rfl)
          |>.thenDo (r_step w6 836 _ (by decide) pw6 dec_836 rfl (by simp) (by decide) (by simp) rfl)
      refine ⟨w7, (rst.thenDo (GuardedRunsLe.of_exact rw_)).mono (by decide) (by decide),
        pw7, by simpa [w7, w6, w5, w4, w3, w2, w1, execInstrBr, MachineState.setReg, MachineState.setPC] using mst,
        ?_,
        by simp [w7, w6, w5, w4, w3, w2, w1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, gst, hs5_s1],
        by simp [w7, w6, w5, w4, w3, w2, w1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, gst, hs5_s2],
        fun r h10 h11 h12 h13 h5 => by
          simp [w7, w6, w5, w4, w3, w2, w1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
            h10.symm, h11.symm, h12.symm, h13.symm, h5.symm, gst]⟩
      -- Prove `toU256 (a + 1) = (q0 + 1) = q1` since `q0 + 1 < HALF256 < B256`
      have hq1_eq : q1 = q0 + 1 := ite_eq_left hge
      rw [hq1_eq]
      have hse1 : signExtend12 (1 : BitVec 12) = 1#64 := by decide
      set a0 := v14.getReg .x10; set a1 := v14.getReg .x11; set a2 := v14.getReg .x12; set a3 := v14.getReg .x13
      let r0' := a0 + 1#64; let c0 : Limb := if BitVec.ult r0' 1#64 then 1#64 else 0#64
      let r1' := a1 + c0; let c1 : Limb := if BitVec.ult r1' c0 then 1#64 else 0#64
      let r2' := a2 + c1; let c2 : Limb := if BitVec.ult r2' c1 then 1#64 else 0#64
      let r3' := a3 + c2
      have h0 := limb_add_carry a0 1#64
      have h1 := limb_add_carry a1 c0
      have h2 := limb_add_carry a2 c1
      have h3 : r3'.toNat = (a3.toNat + c2.toNat) % B64 := BitVec.toNat_add a3 c2
      have hc0 : c0.toNat = if BitVec.ult r0' 1#64 then 1 else 0 := by dsimp [c0]; split_ifs <;> decide
      have hc1 : c1.toNat = if BitVec.ult r1' c0 then 1 else 0 := by dsimp [c1]; split_ifs <;> decide
      have hc2 : c2.toNat = if BitVec.ult r2' c1 then 1 else 0 := by dsimp [c2]; split_ifs <;> decide
      have h01 : r0'.toNat + B64 * c0.toNat = a0.toNat + 1 := by rw [← hc0] at h0; exact h0
      have h12 : r1'.toNat + B64 * c1.toNat = a1.toNat + c0.toNat := by rw [← hc1] at h1; exact h1
      have h23 : r2'.toNat + B64 * c2.toNat = a2.toNat + c1.toNat := by rw [← hc2] at h2; exact h2
      have hsum : r0'.toNat + B64 * r1'.toNat + B64 ^ 2 * r2'.toNat + B64 ^ 3 * (a3.toNat + c2.toNat) =
          toU256 a0 a1 a2 a3 + 1 := by unfold toU256; linear_combination h01 + B64 * h12 + B64 ^ 2 * h23
      have ha3c2_lt : a3.toNat + c2.toNat < B64 := by
        have hlt_b : toU256 a0 a1 a2 a3 + 1 < B256 := by rw [hq_v14]; unfold HALF256 B256 at *; omega
        have hB : B256 = B64 ^ 4 := by unfold B256 B64; norm_num
        by_contra hbig; push Not at hbig
        have : B64 ^ 4 ≤ B64 ^ 3 * (a3.toNat + c2.toNat) := by
          rw [show B64 ^ 4 = B64 ^ 3 * B64 by ring]; exact Nat.mul_le_mul_left _ hbig
        omega
      have hw_eq : toU256 (w7.getReg .x10) (w7.getReg .x11) (w7.getReg .x12) (w7.getReg .x13) =
          toU256 r0' r1' r2' r3' := by
        simp only [w7, w6, w5, w4, w3, w2, w1, execInstrBr, MachineState.getReg_setReg_eq,
          MachineState.getReg_setReg_ne, MachineState.getReg_setPC, ne_eq, reduceCtorEq, not_false_eq_true,
          ↓reduceIte, gst, r0', r1', r2', r3', c0, c1, c2, a0, a1, a2, a3, BitVec.ult,
          show signExtend12 (1 : BitVec 12) = 1#64 from rfl,
          show (1 : Word) = 1#64 from rfl, show (0 : Word) = 0#64 from rfl]
      rw [hw_eq]; unfold toU256; rw [h3, Nat.mod_eq_of_lt ha3c2_lt]
      rw [← hq_v14]; linear_combination hsum
    · push Not at hge
      obtain ⟨st, rst, pst, mst, gst⟩ := hcmp 837 (Or.inl ⟨hge, rfl⟩)
      refine ⟨st, rst.mono (by decide) (by decide), pst, mst, ?_,
        by rw [gst]; exact hs5_s1, by rw [gst]; exact hs5_s2,
        fun r _ _ _ _ _ => gst r⟩
      have hq1_eq : q1 = q0 := ite_eq_right (by omega)
      rw [gst, gst, gst, gst, hq_v14, hq1_eq]
  obtain ⟨s6, r6, p6, m6, hq6, hs6_s1, hs6_s2, gr6⟩ := h_inc
  -- Sign fixup: `rd_sign` (837..849 -> `rd_done` 850, ≤ 13 steps)
  have h_fix : ∃ s7, GuardedRunsLe regions image s6 s7 13 13 ∧
      s7.pc = BitVec.ofNat 64 (4096 + 4 * 850) ∧ s7.mem = s.mem ∧
      toI256 (s7.getReg .x10) (s7.getReg .x11) (s7.getReg .x12) (s7.getReg .x13) = q ∧
      s7.getReg .x18 = s.getReg .x1 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x5 → r ≠ .x6 → r ≠ .x18 →
        s7.getReg r = s6.getReg r) := by
    by_cases hn_neg : n < 0
    · have hs1_eq : s6.getReg .x9 = 1#64 := hs6_s1.trans (hs3_s1.trans (hs2_s1.trans ((toI256_neg_iff _ _ _ _).mp hn_neg)))
      let t7 := execInstrBr s6 (.BEQ .x9 .x0 52)
      have r7 := r_step s6 837 _ (by decide) p6 dec_837 rfl (by simp) (by decide) (by simp) rfl
      have pt7 : t7.pc = BitVec.ofNat 64 (4096 + 4 * 838) := by
        dsimp only [t7, execInstrBr]; rw [hs1_eq, show s6.getReg .x0 = 0#64 from rfl]
        simp only [show (1#64 == 0#64) = false by rfl, Bool.false_eq_true, ↓reduceIte,
          MachineState.setPC, show ¬(1#64 = 0#64) by decide]
        exact pc_adv s6 837 p6
      have ht7_mem : t7.mem = s.mem := by
        dsimp only [t7, execInstrBr]; split_ifs <;> simp [MachineState.setPC, m6]
      have ht7_reg : ∀ r : Reg, t7.getReg r = s6.getReg r := fun r => by
        dsimp only [t7, execInstrBr]; split_ifs <;> simp [MachineState.getReg, MachineState.setPC]
      obtain ⟨s7, rneg, p7, m7, hu7, gr7⟩ := run_neg256_a (regions := regions) (s := t7) (idx := 838) (by decide) pt7
        dec_838 dec_839 dec_840 dec_841 dec_842 dec_843 dec_844 dec_845 dec_846 dec_847 dec_848 dec_849
      refine ⟨s7, (GuardedRunsLe.of_exact (r7.thenDo rneg)).mono (by decide) (by decide),
        p7, m7.trans ht7_mem, ?_,
        (gr7 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((ht7_reg .x18).trans hs6_s2),
        fun r h10 h11 h12 h13 h5 h6 _ => (gr7 r h10 h11 h12 h13 h5 h6).trans (ht7_reg r)⟩
      have hu7' : toU256 (s7.getReg .x10) (s7.getReg .x11) (s7.getReg .x12) (s7.getReg .x13) =
          (B256 - q1) % B256 := by
        rw [hu7, ht7_reg, ht7_reg, ht7_reg, ht7_reg, hq6]
      rw [toI256_of_neg_nat hq1_lt hu7']; exact (ite_eq_left hn_neg).symm
    · push Not at hn_neg
      have hs1_eq : s6.getReg .x9 = 0#64 := hs6_s1.trans (hs3_s1.trans (hs2_s1.trans ((toI256_nonneg_iff _ _ _ _).mp hn_neg)))
      let s7 := execInstrBr s6 (.BEQ .x9 .x0 52)
      have r7 := r_step s6 837 _ (by decide) p6 dec_837 rfl (by simp) (by decide) (by simp) rfl
      have p7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 850) := by
        dsimp only [s7, execInstrBr]; rw [hs1_eq, show s6.getReg .x0 = 0#64 from rfl]
        simp only [↓reduceIte, MachineState.setPC, p6]; rfl
      have hs7_mem : s7.mem = s.mem := by
        dsimp only [s7, execInstrBr]; split_ifs <;> simp [MachineState.setPC, m6]
      have hs7_reg : ∀ r : Reg, s7.getReg r = s6.getReg r := fun r => by
        dsimp only [s7, execInstrBr]; split_ifs <;> simp [MachineState.getReg, MachineState.setPC]
      refine ⟨s7, (GuardedRunsLe.of_exact r7).mono (by decide) (by decide),
        p7, hs7_mem, ?_, (hs7_reg .x18).trans hs6_s2, fun r _ _ _ _ _ _ _ => hs7_reg r⟩
      have hu7' : toU256 (s7.getReg .x10) (s7.getReg .x11) (s7.getReg .x12) (s7.getReg .x13) = q1 := by
        rw [hs7_reg, hs7_reg, hs7_reg, hs7_reg, hq6]
      unfold toI256; rw [hu7']; dsimp only; rw [ite_eq_left hq1_lt]; exact (ite_eq_right (by omega)).symm
  obtain ⟨s7, r7, p7, m7, hi7, hs7_s2, gr7⟩ := h_fix
  -- Epilogue: 850..851 (`addi ra, s2, 0; ret`)
  let s8 := execInstrBr s7 (.ADDI .x1 .x18 0)
  let s9 := execInstrBr s8 (.JALR .x0 .x1 0)
  have p8 := pc_adv s7 850 p7
  have r8 := r_step s7 850 _ (by decide) p7 dec_850 rfl (by simp) (by decide) (by simp) rfl
  have r9 := r_step s8 851 _ (by decide) p8 dec_851 rfl (by simp) (by decide) (by simp) rfl
  have hall := (((((GuardedRunsLe.of_exact r_pre).thenDo r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo r5).thenDo
    (GuardedRunsLe.of_exact rv)).thenDo r6 |>.thenDo r7 |>.thenDo (GuardedRunsLe.of_exact (r8.thenDo r9))
  refine ⟨s9, hall.mono (by decide) (by decide), ?_,
    by simp [s9, s8, execInstrBr, MachineState.setReg, MachineState.setPC, m7], ?_, ?_⟩
  · change (s8.getReg .x1 + signExtend12 0) &&& ~~~1#64 = _
    simp [s8, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC, hs7_s2]
    simp [show signExtend12 0#12 = 0#64 from rfl]
  · simpa [s9, s8, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC] using hi7
  · intro r h10 h11 h12 h13 h14 h15 h16 h17 h1 h5 h6 h7 h28 h29 h30 h31 h8 h9 h18
    by_cases h0 : r = .x0
    · subst h0; rfl
    · have hs9r : s9.getReg r = s8.getReg r := by
        simp only [s9, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h0), MachineState.getReg_setPC]
      have hs8r : s8.getReg r = s7.getReg r := by
        simp only [s8, execInstrBr, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1), MachineState.getReg_setPC]
      rw [hs9r, hs8r, gr7 r h10 h11 h12 h13 h5 h6 h18, gr6 r h10 h11 h12 h13 h5,
          hv14_keep r h14 h15 h16 h17 h29 h30 h31,
          gr5 r h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31 h8,
          hs4_reg r h1]
      exact gr3 r h10 h11 h12 h13 h5 h6 h18 h9

end HermiteSVP.Dim4
