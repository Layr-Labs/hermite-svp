import Submission.Fetch2

section _mod_Submission_BigIntOps2

/-!
# Verified Signed Division, Ceiling/Floor/Round Division & Integer Square Root

Universal in `L` (and independent of `k`):
- `bi_sdiv_pos` (428..474): truncating signed div `pa[2L] / pb[L] -> pq[2L], pr[L+1]` (`pb > 0`).
- `bi_cdiv_pos` (475..510): `ceil(pa[2L] / pb[L]) -> pq[2L]` (`pb > 0`).
- `bi_fdiv_pos` (511..541): `floor(pa[2L] / pb[L]) -> pq[2L]` (`pb > 0`).
- `bi_round_div` (542..697): `floor((2 * num[L] + den[L]) / (2 * den[L])) -> pq[2L]` (`den > 0`).
- `bi_isqrt` (698..756): `Nat.sqrt (px[2L]) -> pr[L]`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Increment `dst[0..N-1]` by `1` mod `2^(64*N)` (shared helper for `cd_inc` and `rd_il`). -/
theorem inc_loop {regions : MemoryRegions} {dst N ret lp idxEnd : Nat}
    (hdst : BufOk regions dst N true) (hN : N < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hlp_lt : lp < 2 ^ 30) (hoff : Nat) (hoff_lt : hoff < 4096)
    (hend_eq : 4096 + 4 * lp + hoff = 4096 + 4 * idxEnd)
    (hb_off : Nat) (hb_lo : 1048576 ≤ hb_off) (hb_hi : hb_off < 2097152)
    (hbe_fix : 4096 + 4 * lp + (2097152 - hb_off) = 4096 + 4 * (lp + 8))
    (hd0 : (image.code[lp]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (BitVec.ofNat 13 hoff))))
    (hd1 : (image.code[lp + 1]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))))
    (hd2 : (image.code[lp + 2]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)))
    (hd3 : (image.code[lp + 3]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))))
    (hd4 : (image.code[lp + 4]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x7)))
    (hd5 : (image.code[lp + 5]?).bind decodeInstruction = some (.base (.SLTU .x7 .x31 .x7)))
    (hd6 : (image.code[lp + 6]?).bind decodeInstruction = some (.base (.SD .x29 .x31 (0 : BitVec 12))))
    (hd7 : (image.code[lp + 7]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))))
    (hd8 : (image.code[lp + 8]?).bind decodeInstruction = some (.base (.JAL .x0 (BitVec.ofNat 21 hb_off)))) :
    ∀ (rem i c : Nat) (s0 s : State),
      i + rem = N → c ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lp) →
      s.getReg .x5 = BitVec.ofNat 64 dst →
      s.getReg .x6 = BitVec.ofNat 64 N →
      s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x28 = BitVec.ofNat 64 i →
      (∀ j, i ≤ j → j < N → rdW s (dst + 8 * j) = rdW s0 (dst + 8 * j)) →
      getU s dst i + c * 2 ^ (64 * i) = getU s0 dst i + 1 →
      ∃ sf : State, GuardedRunsLe regions s sf (1 + 9 * rem) (1 + 9 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * idxEnd) ∧
        (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf (dst + 8 * i) (dst + 8 * N) ∧
        (∃ cf : Nat, cf ≤ 1 ∧ getU sf dst N + cf * 2 ^ (64 * N) = getU s0 dst N + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro i c s0 s hsum hc hpc _ hx6 _ hx28 _ hinv
    have hi : i = N := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := idxEnd)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hx6, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg s.setPC (pc_branch_fwd hoff_lt hend_eq))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ _ _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, c, hc, ?_⟩
    rw [show getU s1 dst i = getU s dst i from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm1]]; exact hinv
  | succ rem ih =>
    intro i c s0 s hsum hc hpc hx5 hx6 hx7 hx28 hd_eq hinv
    have hi : i < N := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := N) hi (by omega)
    have hdst_lt := hdst.lt_pow64
    let wi := rdW s0 (dst + 8 * i)
    let w : BitVec 64 := wi + BitVec.ofNat 64 c
    let c' : Nat := if w.toNat < c then 1 else 0
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := lp + 1)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hx6, hlt]; simp only [Bool.not_true, ite_false, hpc]; exact congrArg s.setPC (pc_add4 lp))
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := lp + 1)
      (rd := .x29) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x28).trans hx28, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := lp + 2)
      (rd := .x29) (val := BitVec.ofNat 64 (dst + 8 * i)) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5), hx29_2, bv64_add]) (by decide)
    have hw := hdst.word hi
    have hwr := hdst.toRead.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := lp + 3)
      (addr := dst + 8 * i) (by omega) hpc3 hd3 (by rw [hx29_3, sext12_zero, BitVec.add_zero]) hwr.1 hwr.2.1 hwr.2.2 (by decide)
    have hx30_wi : s4.getReg .x30 = wi := by
      rw [hx30_4, show rdW s3 (dst + 8 * i) = rdW s (dst + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact hd_eq i le_rfl hi
    have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 c :=
      (hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))
    obtain ⟨s5, r5, hpc5, hm5, hx31_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := lp + 4)
      (rd := .x31) (val := w) (by omega) hpc4 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_wi, hx7_4]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := lp + 5)
      (rd := .x7) (val := BitVec.ofNat 64 c') (by omega) hpc5 hd5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx31_5, (hr5 .x7 (by decide)).trans hx7_4, BitVec.ult, bv64_toNat_eq (by omega)]
          by_cases hcc : w.toNat < c <;> simp [c', hcc]) (by decide)
    have hx29_6 : s6.getReg .x29 = BitVec.ofNat 64 (dst + 8 * i) :=
      (hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans hx29_3))
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6) (idx := lp + 6)
      (addr := dst + 8 * i) (by omega) hpc6 hd6 (by rw [hx29_6, sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
    obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := lp + 7)
      (rd := .x28) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc7 hd7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have hx28_7 : s7.getReg .x28 = BitVec.ofNat 64 i :=
            (hr7 .x28).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))))))
          rw [hx28_7, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8) (idx := lp + 8) (target := lp)
      (by omega) hpc8 hd8 (pc_jal_bwd hb_lo hb_hi (by omega) hbe_fix)
    have hmem_step : MemOnlyIn s s9 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a ha hd => by
      rw [show rdW s9 a = rdW s7 a by simp [rdW, MachineState.getMem, hm9, hm8]]
      rw [hfr7 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_i : rdW s9 (dst + 8 * i) = w := by
      rw [show rdW s9 (dst + 8 * i) = rdW s7 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm9, hm8]]
      exact hwr7.trans ((hr6 .x31 (by decide)).trans hx31_5)
    have hstep : w.toNat + c' * 2 ^ 64 = wi.toNat + c := by
      have hwi := wi.isLt
      have hw_nat : w.toNat = (wi.toNat + c) % 2 ^ 64 := by
        dsimp [w]; rw [bv64_toNat_eq (by omega)]
      dsimp [c']; split_ifs <;> omega
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hinv' : getU s9 dst (i + 1) + c' * 2 ^ (64 * (i + 1)) = getU s0 dst (i + 1) + 1 := by
      rw [getU_succ, getU_succ, hmem_step.getU_eq (by omega) (by omega), hwr_i, hpow]
      have : (w.toNat + c' * 2 ^ 64) * 2 ^ (64 * i) = (wi.toNat + c) * 2 ^ (64 * i) := by rw [hstep]
      dsimp only [wi] at this; linarith
    have hkeep : ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s9.getReg r = s.getReg r :=
      fun r h7 h28 h29 h30 h31 =>
        (hr9 r).trans ((hr8 r h28).trans ((hr7 r).trans ((hr6 r h7).trans ((hr5 r h31).trans
          ((hr4 r h30).trans ((hr3 r h29).trans ((hr2 r h29).trans (hr1 r))))))))
    have r_body := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hex⟩ := ih (i + 1) c' s0 s9 (by omega) (by dsimp [c']; split_ifs <;> omega)
      hpc9 ((hkeep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
      ((hkeep .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx6)
      ((hr9 .x7).trans ((hr8 .x7 (by decide)).trans ((hr7 .x7).trans hx7_6)))
      ((hr9 .x28).trans hx28_8)
      (fun j hj1 hj2 => by rw [hmem_step.rdW_eq (by omega) (by right; omega)]; exact hd_eq j (by omega) hj2)
      hinv'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r h7 h28 h29 h30 h31 => (hregf r h7 h28 h29 h30 h31).trans (hkeep r h7 h28 h29 h30 h31),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hex⟩

/-- Decrement `dst[0..N-1]` by `1` mod `2^(64*N)` (shared helper for `fd_dec`, `rd_dl`, `en_m1`). -/
theorem dec_loop {regions : MemoryRegions} {dst N lp idxEnd : Nat}
    (hdst : BufOk regions dst N true) (hN : N < 2 ^ 60)
    (hlp_lt : lp < 2 ^ 30) (hoff : Nat) (hoff_lt : hoff < 4096)
    (hend_eq : 4096 + 4 * lp + hoff = 4096 + 4 * idxEnd)
    (hb_off : Nat) (hb_lo : 1048576 ≤ hb_off) (hb_hi : hb_off < 2097152)
    (hbe_fix : 4096 + 4 * lp + (2097152 - hb_off) = 4096 + 4 * (lp + 9))
    (hd0 : (image.code[lp]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (BitVec.ofNat 13 hoff))))
    (hd1 : (image.code[lp + 1]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))))
    (hd2 : (image.code[lp + 2]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)))
    (hd3 : (image.code[lp + 3]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))))
    (hd4 : (image.code[lp + 4]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x7)))
    (hd5 : (image.code[lp + 5]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)))
    (hd6 : (image.code[lp + 6]?).bind decodeInstruction = some (.base (.ADDI .x7 .x31 (0 : BitVec 12))))
    (hd7 : (image.code[lp + 7]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))))
    (hd8 : (image.code[lp + 8]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))))
    (hd9 : (image.code[lp + 9]?).bind decodeInstruction = some (.base (.JAL .x0 (BitVec.ofNat 21 hb_off)))) :
    ∀ (rem i bw : Nat) (s0 s : State),
      i + rem = N → bw ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lp) →
      s.getReg .x5 = BitVec.ofNat 64 dst →
      s.getReg .x6 = BitVec.ofNat 64 N →
      s.getReg .x7 = BitVec.ofNat 64 bw →
      s.getReg .x28 = BitVec.ofNat 64 i →
      (∀ j, i ≤ j → j < N → rdW s (dst + 8 * j) = rdW s0 (dst + 8 * j)) →
      getU s dst i + 1 = getU s0 dst i + bw * 2 ^ (64 * i) →
      ∃ sf : State, GuardedRunsLe regions s sf (1 + 10 * rem) (1 + 10 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * idxEnd) ∧
        (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf (dst + 8 * i) (dst + 8 * N) ∧
        (∃ bwf : Nat, bwf ≤ 1 ∧ getU sf dst N + 1 = getU s0 dst N + bwf * 2 ^ (64 * N)) := by
  intro rem
  induction rem with
  | zero =>
    intro i bw s0 s hsum hbw hpc _ hx6 _ hx28 _ hinv
    have hi : i = N := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := idxEnd)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hx6, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg s.setPC (pc_branch_fwd hoff_lt hend_eq))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ _ _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, bw, hbw, ?_⟩
    rw [show getU s1 dst i = getU s dst i from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm1]]; exact hinv
  | succ rem ih =>
    intro i bw s0 s hsum hbw hpc hx5 hx6 hx7 hx28 hd_eq hinv
    have hi : i < N := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := N) hi (by omega)
    have hdst_lt := hdst.lt_pow64
    let wi := rdW s0 (dst + 8 * i)
    let bw' : Nat := if wi.toNat < bw then 1 else 0
    let w : BitVec 64 := wi - BitVec.ofNat 64 bw
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := lp + 1)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hx6, hlt]; simp only [Bool.not_true, ite_false, hpc]; exact congrArg s.setPC (pc_add4 lp))
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := lp + 1)
      (rd := .x29) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x28).trans hx28, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := lp + 2)
      (rd := .x29) (val := BitVec.ofNat 64 (dst + 8 * i)) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5), hx29_2, bv64_add]) (by decide)
    have hw := hdst.word hi
    have hwr := hdst.toRead.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := lp + 3)
      (addr := dst + 8 * i) (by omega) hpc3 hd3 (by rw [hx29_3, sext12_zero, BitVec.add_zero]) hwr.1 hwr.2.1 hwr.2.2 (by decide)
    have hx30_wi : s4.getReg .x30 = wi := by
      rw [hx30_4, show rdW s3 (dst + 8 * i) = rdW s (dst + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact hd_eq i le_rfl hi
    have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 bw :=
      (hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))
    obtain ⟨s5, r5, hpc5, hm5, hx31_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := lp + 4)
      (rd := .x31) (val := BitVec.ofNat 64 bw') (by omega) hpc4 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_wi, hx7_4, BitVec.ult, bv64_toNat_eq (by omega)]
          by_cases hlt' : wi.toNat < bw <;> simp [bw', hlt']) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := lp + 5)
      (rd := .x30) (val := w) (by omega) hpc5 hd5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr5 .x30 (by decide)).trans hx30_wi, (hr5 .x7 (by decide)).trans hx7_4]) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := lp + 6)
      (rd := .x7) (val := BitVec.ofNat 64 bw') (by omega) hpc6 hd6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr6 .x31 (by decide)).trans hx31_5, sext12_zero, BitVec.add_zero]) (by decide)
    have hx29_7 : s7.getReg .x29 = BitVec.ofNat 64 (dst + 8 * i) :=
      (hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans hx29_3)))
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7) (idx := lp + 7)
      (addr := dst + 8 * i) (by omega) hpc7 hd7 (by rw [hx29_7, sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := lp + 8)
      (rd := .x28) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc8 hd8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 i :=
            (hr8 .x28).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))))
          rw [hx28_8, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (regions := regions) (s := s9) (idx := lp + 9) (target := lp)
      (by omega) hpc9 hd9 (pc_jal_bwd hb_lo hb_hi (by omega) hbe_fix)
    have hmem_step : MemOnlyIn s s10 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a ha hd => by
      rw [show rdW s10 a = rdW s8 a by simp [rdW, MachineState.getMem, hm10, hm9]]
      rw [hfr8 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_i : rdW s10 (dst + 8 * i) = w := by
      rw [show rdW s10 (dst + 8 * i) = rdW s8 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm10, hm9]]
      exact hwr8.trans ((hr7 .x30 (by decide)).trans hx30_6)
    have hstep : w.toNat + bw = wi.toNat + bw' * 2 ^ 64 := by
      have hwi := wi.isLt
      have hw_nat : w.toNat = (2 ^ 64 - bw + wi.toNat) % 2 ^ 64 := by
        dsimp [w]; rw [bv64_toNat_eq (by omega)]
      dsimp [bw']; split_ifs <;> omega
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hinv' : getU s10 dst (i + 1) + 1 = getU s0 dst (i + 1) + bw' * 2 ^ (64 * (i + 1)) := by
      rw [getU_succ, getU_succ, hmem_step.getU_eq (by omega) (by omega), hwr_i, hpow]
      have : (w.toNat + bw) * 2 ^ (64 * i) = (wi.toNat + bw' * 2 ^ 64) * 2 ^ (64 * i) := by rw [hstep]
      dsimp only [wi] at this; linarith
    have hkeep : ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s10.getReg r = s.getReg r :=
      fun r h7 h28 h29 h30 h31 =>
        (hr10 r).trans ((hr9 r h28).trans ((hr8 r).trans ((hr7 r h7).trans ((hr6 r h30).trans
          ((hr5 r h31).trans ((hr4 r h30).trans ((hr3 r h29).trans ((hr2 r h29).trans (hr1 r)))))))))
    have r_body := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hex⟩ := ih (i + 1) bw' s0 s10 (by omega) (by dsimp [bw']; split_ifs <;> omega)
      hpc10 ((hkeep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
      ((hkeep .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx6)
      ((hr10 .x7).trans ((hr9 .x7 (by decide)).trans ((hr8 .x7).trans hx7_7)))
      ((hr10 .x28).trans hx28_9)
      (fun j hj1 hj2 => by rw [hmem_step.rdW_eq (by omega) (by right; omega)]; exact hd_eq j (by omega) hj2)
      hinv'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r h7 h28 h29 h30 h31 => (hregf r h7 h28 h29 h30 h31).trans (hkeep r h7 h28 h29 h30 h31),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hex⟩

/-- Public helper: `getS` of `getS + 1` mod `2^(64*N)` when `val + 1 < 2^(64*N-1)`. -/
theorem getS_inc_eq {s s' : State} {dst N : Nat} (hN : 0 < N)
    (hsum : ∃ cf : Nat, cf ≤ 1 ∧ getU s' dst N + cf * 2 ^ (64 * N) = getU s dst N + 1)
    (hhi : getS s dst N + 1 < 2 ^ (64 * N - 1)) :
    getS s' dst N = getS s dst N + 1 := by
  obtain ⟨cf, hcf, heq⟩ := hsum
  have h1 := getU_lt s dst N; have h2 := getU_lt s' dst N
  have hp : 2 ^ (64 * N) = 2 * 2 ^ (64 * N - 1) := by
    conv_lhs => rw [show 64 * N = (64 * N - 1) + 1 by omega, Nat.pow_succ]
    omega
  have h1z : (getU s dst N : Int) < ((2 ^ (64 * N) : Nat) : Int) := by exact_mod_cast h1
  have h2z : (getU s' dst N : Int) < ((2 ^ (64 * N) : Nat) : Int) := by exact_mod_cast h2
  have heqz : (getU s' dst N : Int) + (cf : Int) * ((2 ^ (64 * N) : Nat) : Int) = (getU s dst N : Int) + 1 := by exact_mod_cast heq
  have hpz : ((2 ^ (64 * N) : Nat) : Int) = 2 * ((2 ^ (64 * N - 1) : Nat) : Int) := by exact_mod_cast hp
  have hA_z : ∀ (x : Nat), x < 2 ^ (64 * N - 1) → (x : Int) < (2 : Int) ^ (64 * N - 1) := fun _ h => by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr h)
  have hB_z : ∀ (x : Nat), ¬x < 2 ^ (64 * N - 1) → (2 : Int) ^ (64 * N - 1) ≤ (x : Int) := fun _ h => by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := Int).mpr (Nat.le_of_not_lt h))
  unfold getS at hhi ⊢; dsimp only at hhi ⊢
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h1z h2z heqz hpz
  by_cases hA : getU s dst N < 2 ^ (64 * N - 1) <;> by_cases hB : getU s' dst N < 2 ^ (64 * N - 1)
  · simp only [ite_eq_left hA, ite_eq_left hB] at hhi ⊢
    have := hA_z _ hA; have := hA_z _ hB; interval_cases cf <;> omega
  · simp only [ite_eq_left hA, ite_eq_right hB] at hhi ⊢
    have := hA_z _ hA; have := hB_z _ hB; interval_cases cf <;> omega
  · simp only [ite_eq_right hA, ite_eq_left hB] at hhi ⊢
    have := hB_z _ hA; have := hA_z _ hB; interval_cases cf <;> omega
  · simp only [ite_eq_right hA, ite_eq_right hB] at hhi ⊢
    have := hB_z _ hA; have := hB_z _ hB; interval_cases cf <;> omega

/-- Public helper: `getS` of `getS - 1` mod `2^(64*N)` when `-(2^(64*N-1)) ≤ val - 1`. -/
theorem getS_dec_eq {s s' : State} {dst N : Nat} (hN : 0 < N)
    (hsum : ∃ bwf : Nat, bwf ≤ 1 ∧ getU s' dst N + 1 = getU s dst N + bwf * 2 ^ (64 * N))
    (hlo : -(2 ^ (64 * N - 1) : Int) ≤ getS s dst N - 1) :
    getS s' dst N = getS s dst N - 1 := by
  obtain ⟨bwf, hbwf, heq⟩ := hsum
  have h1 := getU_lt s dst N; have h2 := getU_lt s' dst N
  have hp : 2 ^ (64 * N) = 2 * 2 ^ (64 * N - 1) := by
    conv_lhs => rw [show 64 * N = (64 * N - 1) + 1 by omega, Nat.pow_succ]
    omega
  have h1z : (getU s dst N : Int) < ((2 ^ (64 * N) : Nat) : Int) := by exact_mod_cast h1
  have h2z : (getU s' dst N : Int) < ((2 ^ (64 * N) : Nat) : Int) := by exact_mod_cast h2
  have heqz : (getU s' dst N : Int) + 1 = (getU s dst N : Int) + (bwf : Int) * ((2 ^ (64 * N) : Nat) : Int) := by exact_mod_cast heq
  have hpz : ((2 ^ (64 * N) : Nat) : Int) = 2 * ((2 ^ (64 * N - 1) : Nat) : Int) := by exact_mod_cast hp
  have hA_z : ∀ (x : Nat), x < 2 ^ (64 * N - 1) → (x : Int) < (2 : Int) ^ (64 * N - 1) := fun _ h => by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr h)
  have hB_z : ∀ (x : Nat), ¬x < 2 ^ (64 * N - 1) → (2 : Int) ^ (64 * N - 1) ≤ (x : Int) := fun _ h => by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := Int).mpr (Nat.le_of_not_lt h))
  unfold getS at hlo ⊢; dsimp only at hlo ⊢
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h1z h2z heqz hpz
  by_cases hA : getU s dst N < 2 ^ (64 * N - 1) <;> by_cases hB : getU s' dst N < 2 ^ (64 * N - 1)
  · simp only [ite_eq_left hA, ite_eq_left hB] at hlo ⊢
    interval_cases bwf <;> omega
  · simp only [ite_eq_left hA, ite_eq_right hB] at hlo ⊢
    have := hA_z _ hA; have := hB_z _ hB; interval_cases bwf <;> omega
  · simp only [ite_eq_right hA, ite_eq_left hB] at hlo ⊢
    have := hB_z _ hA; have := hA_z _ hB; interval_cases bwf <;> omega
  · simp only [ite_eq_right hA, ite_eq_right hB] at hlo ⊢
    have := hB_z _ hA; have := hB_z _ hB; interval_cases bwf <;> omega

/-- Header addresses touched by `bi_sdiv_pos` (and `bi_div_u`): `24, 40, 128..215`. -/
def SdivHdr (sb a : Nat) : Prop :=
  a = sb + 24 ∨ a = sb + 40 ∨ InRange a (sb + 128) (sb + 216)

/-- Address helper for `bi_sdiv_pos` writes. -/
def SdivMod (pq pr L sb tb : Nat) (a : Nat) : Prop :=
  InRange a pq (pq + 16 * L) ∨ InRange a pr (pr + 8 * (L + 1)) ∨
  SdivHdr sb a ∨ InRange a (tb + 11 * (8 * L)) (tb + 13 * (8 * L))

/-- Helper: `getU` of `dst` matches `|getS|` after `bi_copy`/`bi_neg` for `N` limbs (`|getS| < 2^(64*N-1)`). -/
private theorem abs_to_getU_of_getS {s s' : State} {dst src N : Nat} (hN : 0 < N)
    (hlo : -(2 ^ (64 * N - 1) : Int) < getS s src N)
    (hcopy : 0 ≤ getS s src N → getU s' dst N = getU s src N)
    (hneg : getS s src N < 0 → getU s' dst N = (2 ^ (64 * N) - getU s src N) % 2 ^ (64 * N)) :
    (getU s' dst N : Int) = |getS s src N| := by
  have hlt := getU_lt s src N
  have hp : 2 ^ (64 * N) = 2 * 2 ^ (64 * N - 1) := by
    conv_lhs => rw [show 64 * N = (64 * N - 1) + 1 by omega, Nat.pow_succ]
    omega
  by_cases hs : 0 ≤ getS s src N
  · rw [hcopy hs, abs_of_nonneg hs]
    unfold getS at hs ⊢; dsimp only at hs ⊢
    split_ifs at hs ⊢ <;> omega
  · push Not at hs
    rw [hneg hs, abs_of_neg hs]
    unfold getS at hs hlo ⊢; dsimp only at hs hlo ⊢
    split_ifs at hs hlo ⊢
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Helper for `bi_sdiv_pos` (440..453): store `|pa|` into `tb + 11*(8*L)` (`T_SC`). -/
private theorem sdiv_abs_step {regions : MemoryRegions} {s s12 : State} {pa L sb tb : Nat}
    {sgnA : BitVec 64}
    (hpa : BufOk regions pa (2 * L) false)
    (hsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49)
    (hsc_a : tb + 11 * (8 * L) + 16 * L ≤ pa ∨ pa + 16 * L ≤ tb + 11 * (8 * L))
    (ha_lo : -(2 ^ (64 * (2 * L) - 1) : Int) < getS s pa (2 * L))
    (hsgn_iff : sgnA = 0#64 ↔ 0 ≤ getS s pa (2 * L))
    (hsgn_one : ¬(0 ≤ getS s pa (2 * L)) → sgnA = 1#64)
    (hpa_u12 : getU s12 pa (2 * L) = getU s pa (2 * L))
    (hs12_144 : rdW s12 (sb + 144) = BitVec.ofNat 64 pa)
    (hpc12 : s12.pc = BitVec.ofNat 64 (4096 + 4 * 440))
    (hx6_12 : s12.getReg .x6 = sgnA)
    (hx9_12 : s12.getReg .x9 = BitVec.ofNat 64 L)
    (hx18_12 : s12.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21_12 : s12.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22_12 : s12.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ sa : State, GuardedRunsLe regions s12 sa (16 + 22 * L) (18 + 22 * L) ∧
      sa.pc = BitVec.ofNat 64 (4096 + 4 * 454) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sa.getReg r = s12.getReg r) ∧
      MemExcept s12 sa (fun a => InRange a (tb + 11 * (8 * L)) (tb + 11 * (8 * L) + 16 * L)) ∧
      (getU sa (tb + 11 * (8 * L)) (2 * L) : Int) = |getS s pa (2 * L)| := by
  let sc := tb + 11 * (8 * L)
  have hsc_lt := hsc.lt_pow64; have hpa_lt := hpa.lt_pow64; have hh_lt := hhdr.lt_pow64
  have hs144r := hhdr.toRead.word (show 18 < 32 by decide)
  by_cases hneg : 0 ≤ getS s pa (2 * L)
  · have hs0 : sgnA = 0#64 := hsgn_iff.mpr hneg
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s12) (idx := 440) (target := 441)
      (by omega) hpc12 dec_440 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_12, hs0, getReg_x0]; simp [hpc12])
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 441) (rd := .x10) (val := 11#64) (by omega) hpca1 dec_441 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 442) (rd := .x10) (val := BitVec.ofNat 64 (11 * (8 * L))) (by omega) hpca2 dec_442 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a2, (hra2 .x18 (by decide)).trans ((hra1 .x18).trans hx18_12)]; exact congrArg (fun v => (a2.setReg .x10 v).setPC (a2.pc + 4)) (BitVec.ofNat_mul 11 (8 * L)).symm) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx10_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 443) (rd := .x10) (val := BitVec.ofNat 64 sc) (by omega) hpca3 dec_443 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22).trans hx22_12)), hx10_a3, bv64_add]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_ld_ex (regions := regions) (s := a4) (idx := 444) (addr := sb + 144) (by omega) hpca4 dec_444 (by rw [(hra4 .x21 (by decide)).trans ((hra3 .x21 (by decide)).trans ((hra2 .x21 (by decide)).trans ((hra1 .x21).trans hx21_12))), show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) hs144r.1 hs144r.2.1 hs144r.2.2 (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 445) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpca5 dec_445 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9).trans hx9_12)))), bv64_slli1 (by omega)]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6) (idx := 446) (target := lbl_bi_copy) (by omega) hpca6 dec_446 (pc_jal_bwd (off := 2095764) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hma7_eq : a7.mem = s12.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
    obtain ⟨a8, ra8, hpca8, hrega8, hmema8, hUa8, _⟩ := run_bi_copy hsc hpa (hsc_a.elim (fun h => Or.inr (Or.inl (by omega))) (fun h => Or.inr (Or.inr (by omega)))) (by omega) (by omega) hpca7 hx1_a7
      ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans hx10_a4)))
      ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans (hx11_a5.trans (by simp [rdW, MachineState.getMem, hma4, hma3, hma2, hma1]; exact hs12_144))))
      ((hra7 .x12 (by decide)).trans hx12_a6)
    obtain ⟨a9, ra9, hpca9, hma9, hra9⟩ := step_j_ex (regions := regions) (s := a8) (idx := 447) (target := 454) (by omega) hpca8 dec_447 (pc_jal_fwd (off := 28) (by decide) (by decide))
    have hU_eq : getU a9 sc (2 * L) = getU s pa (2 * L) := by
      rw [show getU a9 sc (2 * L) = getU a8 sc (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hma9], hUa8,
          show getU a7 pa (2 * L) = getU s12 pa (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hma7_eq], hpa_u12]
    refine ⟨a9, ((GuardedRunsLe.of_exact (ra1.thenDo (ra2.thenDo (ra3.thenDo (ra4.thenDo (ra5.thenDo (ra6.thenDo ra7))))))).thenDo (ra8.thenDo (GuardedRunsLe.of_exact ra9))).mono (by omega) (by simp only [instructionCycles]; omega),
      hpca9, fun r hr h1 => by
        have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hra9 r).trans ((hrega8 r hn.1).trans ((hra7 r h1).trans ((hra6 r hn.2.2.2).trans ((hra5 r hn.2.2.1).trans ((hra4 r hn.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans (hra1 r)))))))),
      (MemExcept.of_mem_eq hma7_eq _).trans ((MemExcept.of_memOnlyIn hmema8 fun a h1 h2 => ⟨h1, by dsimp [sc] at *; omega⟩).trans (MemExcept.of_mem_eq hma9 _)),
      abs_to_getU_of_getS (by omega) ha_lo (fun _ => hU_eq) (fun h => (not_lt_of_ge hneg h).elim)⟩
  · have hs1 : sgnA = 1#64 := hsgn_one hneg
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s12) (idx := 440) (target := 448)
      (by omega) hpc12 dec_440 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_12, hs1, getReg_x0, ite_eq_left (by decide), hpc12]
          rw [show (32 : BitVec 13) = BitVec.ofNat 13 32 from rfl]
          exact congrArg s12.setPC (pc_branch_fwd (idx := 440) (target := 448) (off := 32) (by decide) (by decide)))
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 448) (rd := .x10) (val := 11#64) (by omega) hpca1 dec_448 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 449) (rd := .x10) (val := BitVec.ofNat 64 (11 * (8 * L))) (by omega) hpca2 dec_449 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a2, (hra2 .x18 (by decide)).trans ((hra1 .x18).trans hx18_12)]; exact congrArg (fun v => (a2.setReg .x10 v).setPC (a2.pc + 4)) (BitVec.ofNat_mul 11 (8 * L)).symm) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx10_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 450) (rd := .x10) (val := BitVec.ofNat 64 sc) (by omega) hpca3 dec_450 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22).trans hx22_12)), hx10_a3, bv64_add]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_ld_ex (regions := regions) (s := a4) (idx := 451) (addr := sb + 144) (by omega) hpca4 dec_451 (by rw [(hra4 .x21 (by decide)).trans ((hra3 .x21 (by decide)).trans ((hra2 .x21 (by decide)).trans ((hra1 .x21).trans hx21_12))), show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) hs144r.1 hs144r.2.1 hs144r.2.2 (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 452) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpca5 dec_452 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9).trans hx9_12)))), bv64_slli1 (by omega)]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6) (idx := 453) (target := lbl_bi_neg) (by omega) hpca6 dec_453 (pc_jal_bwd (off := 2095816) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
    have hma7_eq : a7.mem = s12.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
    obtain ⟨a8, ra8, hpca8, hrega8, hmema8, hUa8⟩ := run_bi_neg hsc hpa (hsc_a.elim (fun h => Or.inr (Or.inl (by omega))) (fun h => Or.inr (Or.inr (by omega)))) (by omega) (by omega) hpca7 hx1_a7
      ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans hx10_a4)))
      ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans (hx11_a5.trans (by simp [rdW, MachineState.getMem, hma4, hma3, hma2, hma1]; exact hs12_144))))
      ((hra7 .x12 (by decide)).trans hx12_a6)
    have hU_eq : getU a8 sc (2 * L) = (2 ^ (64 * (2 * L)) - getU s pa (2 * L)) % 2 ^ (64 * (2 * L)) := by
      rw [hUa8, show getU a7 pa (2 * L) = getU s12 pa (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hma7_eq], hpa_u12]
    refine ⟨a8, ((GuardedRunsLe.of_exact (ra1.thenDo (ra2.thenDo (ra3.thenDo (ra4.thenDo (ra5.thenDo (ra6.thenDo ra7))))))).thenDo ra8).mono (by omega) (by simp only [instructionCycles]; omega),
      hpca8, fun r hr h1 => by
        have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hrega8 r hn.1).trans ((hra7 r h1).trans ((hra6 r hn.2.2.2).trans ((hra5 r hn.2.2.1).trans ((hra4 r hn.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans (hra1 r))))))),
      (MemExcept.of_mem_eq hma7_eq _).trans (MemExcept.of_memOnlyIn hmema8 fun a h1 h2 => ⟨h1, by dsimp [sc] at *; omega⟩),
      abs_to_getU_of_getS (by omega) ha_lo (fun h => (hneg h).elim) (fun _ => hU_eq)⟩

/-- Helper for `bi_sdiv_pos` (464..474): conditionally negate `pq, pr`, restore `ra`, `ret`. -/
private theorem sdiv_epilogue {regions : MemoryRegions} {s du e1 : State} {pq pr pa pb L sb ret : Nat}
    {sgnA : BitVec 64} {qU rU : Nat}
    (hpq : BufOk regions pq (2 * L) true) (hpr : BufOk regions pr (L + 1) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hqr : pq + 16 * L ≤ pr ∨ pr + 8 * (L + 1) ≤ pq)
    (hqh : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hrh : pr + 8 * (L + 1) ≤ sb ∨ sb + 256 ≤ pr)
    (hsgn_iff : sgnA = 0#64 ↔ 0 ≤ getS s pa (2 * L))
    (hsgn_one : ¬(0 ≤ getS s pa (2 * L)) → sgnA = 1#64)
    (hb_u_eq : (getU s pb L : Int) = getS s pb L)
    (hqU : getU du pq (2 * L) = qU) (hrU : getU du pr (L + 1) = rU)
    (hdiv_nat : (qU * getU s pb L + rU : Int) = |getS s pa (2 * L)|)
    (hrem_lt_nat : rU < getU s pb L)
    (hq_abs_lt : qU < 2 ^ (64 * (2 * L) - 1)) (hr_abs_lt : rU < 2 ^ (64 * (L + 1) - 1))
    (hme1 : e1.mem = du.mem)
    (hpce1 : e1.pc = BitVec.ofNat 64 (4096 + 4 * 464))
    (hsgn_e1 : e1.getReg .x6 = sgnA)
    (hcs_e1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e1.getReg r = s.getReg r)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hdu_24 : rdW du (sb + 24) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hdu_128 : rdW du (sb + 128) = BitVec.ofNat 64 pq)
    (hdu_136 : rdW du (sb + 136) = BitVec.ofNat 64 pr) :
    ∃ sf : State, GuardedRunsLe regions e1 sf (32 + 33 * L) (32 + 33 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept du sf (fun a => InRange a pq (pq + 16 * L) ∨ InRange a pr (pr + 8 * (L + 1))) ∧
      getS s pa (2 * L) = getS s pb L * getS sf pq (2 * L) + getS sf pr (L + 1) ∧
      |getS sf pr (L + 1)| < getS s pb L ∧
      (0 ≤ getS s pa (2 * L) → 0 ≤ getS sf pr (L + 1)) ∧
      (getS s pa (2 * L) < 0 → getS sf pr (L + 1) ≤ 0) := by
  have hh_lt := hhdr.lt_pow64; have hpq_lt := hpq.lt_pow64; have hpr_lt := hpr.lt_pow64
  have hs24 := hhdr.toRead.word (show 3 < 32 by decide)
  have hs128 := hhdr.toRead.word (show 16 < 32 by decide)
  have hs136 := hhdr.toRead.word (show 17 < 32 by decide)
  by_cases hneg : 0 ≤ getS s pa (2 * L)
  · have hs0 : sgnA = 0#64 := hsgn_iff.mpr hneg
    obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_br_ex (regions := regions) (s := e1) (idx := 464) (target := 473)
      (by omega) hpce1 dec_464 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hsgn_e1, hs0, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpce1]
          rw [show (36 : BitVec 13) = BitVec.ofNat 13 36 from rfl]
          exact congrArg e1.setPC (pc_branch_fwd (idx := 464) (target := 473) (off := 36) (by decide) (by decide)))
    obtain ⟨e3, re3, hpce3, hme3, hx1_e3, hre3⟩ := step_ld_ex (regions := regions) (s := e2) (idx := 473) (addr := sb + 24) (by omega) hpce2 dec_473 (by rw [(hre2 .x21).trans ((hcs_e1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (off := 24) (by decide)]) hs24.1 hs24.2.1 hs24.2.2 (by decide)
    have hra_e3 : e3.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
      hx1_e3.trans (by simp [rdW, MachineState.getMem, hme2, hme1]; exact hdu_24)
    obtain ⟨e4, re4, hpce4, hme4, hre4⟩ := step_ret_ex (regions := regions) (s := e3) (idx := 474) (target := ret) (by omega) hpce3 dec_474 hra_e3 hret
    have hme4_eq : e4.mem = du.mem := hme4.trans (hme3.trans (hme2.trans hme1))
    have hq_S : getS e4 pq (2 * L) = (qU : Int) := by
      unfold getS; dsimp only
      rw [show getU e4 pq (2 * L) = getU du pq (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme4_eq], hqU, ite_eq_left hq_abs_lt]
    have hr_S : getS e4 pr (L + 1) = (rU : Int) := by
      unfold getS; dsimp only
      rw [show getU e4 pr (L + 1) = getU du pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme4_eq], hrU, ite_eq_left hr_abs_lt]
    refine ⟨e4, (GuardedRunsLe.of_exact ((re2.thenDo re3).thenDo re4)).mono (by omega) (by omega), hpce4,
      fun r hr => if h1 : r = .x1 then h1 ▸ (hre4 .x1).trans (hra_e3.trans hra.symm)
        else (hre4 r).trans ((hre3 r h1).trans ((hre2 r).trans (hcs_e1 r hr h1))),
      MemExcept.of_mem_eq hme4_eq _,
      by rw [hq_S, hr_S, ← hb_u_eq]; rw [abs_of_nonneg hneg] at hdiv_nat; linarith,
      by rw [hr_S, abs_of_nonneg (by positivity), ← hb_u_eq]; exact_mod_cast hrem_lt_nat,
      fun _ => by rw [hr_S]; positivity, fun h => (not_lt_of_ge hneg h).elim⟩
  · have hs1 : sgnA = 1#64 := hsgn_one hneg
    obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_br_ex (regions := regions) (s := e1) (idx := 464) (target := 465)
      (by omega) hpce1 dec_464 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hsgn_e1, hs1, getReg_x0]; simp [hpce1])
    obtain ⟨e3, re3, hpce3, hme3, hx10_e3, hre3⟩ := step_ld_ex (regions := regions) (s := e2) (idx := 465) (addr := sb + 128) (by omega) hpce2 dec_465 (by rw [(hre2 .x21).trans ((hcs_e1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128.1 hs128.2.1 hs128.2.2 (by decide)
    have hdu128_e2 : rdW e2 (sb + 128) = BitVec.ofNat 64 pq := by simp [rdW, MachineState.getMem, hme2, hme1]; exact hdu_128
    obtain ⟨e4, re4, hpce4, hme4, hx11_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 466) (rd := .x11) (val := BitVec.ofNat 64 pq) (by omega) hpce3 dec_466 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_e3, sext12_zero, BitVec.add_zero, hdu128_e2]) (by decide)
    obtain ⟨e5, re5, hpce5, hme5, hx12_e5, hre5⟩ := step_alu_ex (regions := regions) (s := e4) (idx := 467) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpce4 dec_467 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9).trans ((hcs_e1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), bv64_slli1 (by omega)]) (by decide)
    obtain ⟨e6, re6, hpce6, hme6, hx1_e6, hre6⟩ := step_jal_ex (regions := regions) (s := e5) (idx := 468) (target := lbl_bi_neg) (by omega) hpce5 dec_468 (pc_jal_bwd (off := 2095756) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
    have hme6_eq : e6.mem = du.mem := hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))
    obtain ⟨e7, re7, hpce7, hrege7, hmeme7, hUq7⟩ := run_bi_neg hpq hpq.toRead (Or.inl rfl) (by omega) (by omega) hpce6 hx1_e6
      ((hre6 .x10 (by decide)).trans ((hre5 .x10 (by decide)).trans ((hre4 .x10 (by decide)).trans (hx10_e3.trans hdu128_e2))))
      ((hre6 .x11 (by decide)).trans ((hre5 .x11 (by decide)).trans hx11_e4))
      ((hre6 .x12 (by decide)).trans hx12_e5)
    have h21_e7 : e7.getReg .x21 = BitVec.ofNat 64 sb := (hrege7 .x21 (by decide)).trans ((hre6 .x21 (by decide)).trans ((hre5 .x21 (by decide)).trans ((hre4 .x21 (by decide)).trans ((hre3 .x21 (by decide)).trans ((hre2 .x21).trans ((hcs_e1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))))))
    have h9_e7 : e7.getReg .x9 = BitVec.ofNat 64 L := (hrege7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9).trans ((hcs_e1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))
    obtain ⟨e8, re8, hpce8, hme8, hx10_e8, hre8⟩ := step_ld_ex (regions := regions) (s := e7) (idx := 469) (addr := sb + 136) (by omega) hpce7 dec_469 (by rw [h21_e7, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) hs136.1 hs136.2.1 hs136.2.2 (by decide)
    have hpr_e7 : rdW e7 (sb + 136) = BitVec.ofNat 64 pr := (hmeme7.rdW_eq (by omega) (by rcases hqh with h|h <;> omega)).trans (by simp [rdW, MachineState.getMem, hme6_eq]; exact hdu_136)
    obtain ⟨e9, re9, hpce9, hme9, hx11_e9, hre9⟩ := step_alu_ex (regions := regions) (s := e8) (idx := 470) (rd := .x11) (val := BitVec.ofNat 64 pr) (by omega) hpce8 dec_470 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_e8, sext12_zero, BitVec.add_zero, hpr_e7]) (by decide)
    obtain ⟨e10, re10, hpce10, hme10, hx12_e10, hre10⟩ := step_alu_ex (regions := regions) (s := e9) (idx := 471) (rd := .x12) (val := BitVec.ofNat 64 (L + 1)) (by omega) hpce9 dec_471 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans h9_e7), bv64_add_one (by omega)]) (by decide)
    obtain ⟨e11, re11, hpce11, hme11, hx1_e11, hre11⟩ := step_jal_ex (regions := regions) (s := e10) (idx := 472) (target := lbl_bi_neg) (by omega) hpce10 dec_472 (pc_jal_bwd (off := 2095740) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
    have hme11_eq : e11.mem = e7.mem := hme11.trans (hme10.trans (hme9.trans hme8))
    obtain ⟨e12, re12, hpce12, hrege12, hmeme12, hUr12⟩ := run_bi_neg hpr hpr.toRead (Or.inl rfl) (by omega) (by omega) hpce11 hx1_e11
      ((hre11 .x10 (by decide)).trans ((hre10 .x10 (by decide)).trans ((hre9 .x10 (by decide)).trans (hx10_e8.trans hpr_e7))))
      ((hre11 .x11 (by decide)).trans ((hre10 .x11 (by decide)).trans hx11_e9))
      ((hre11 .x12 (by decide)).trans hx12_e10)
    have h21_e12 : e12.getReg .x21 = BitVec.ofNat 64 sb := (hrege12 .x21 (by decide)).trans ((hre11 .x21 (by decide)).trans ((hre10 .x21 (by decide)).trans ((hre9 .x21 (by decide)).trans ((hre8 .x21 (by decide)).trans h21_e7))))
    obtain ⟨e13, re13, hpce13, hme13, hx1_e13, hre13⟩ := step_ld_ex (regions := regions) (s := e12) (idx := 473) (addr := sb + 24) (by omega) hpce12 dec_473 (by rw [h21_e12, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (off := 24) (by decide)]) hs24.1 hs24.2.1 hs24.2.2 (by decide)
    have hra_e13 : e13.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
      hx1_e13.trans ((hmeme12.rdW_eq (by omega) (by rcases hrh with h|h <;> omega)).trans (by simp [rdW, MachineState.getMem, hme11_eq]; exact (hmeme7.rdW_eq (by omega) (by rcases hqh with h|h <;> omega)).trans (by simp [rdW, MachineState.getMem, hme6_eq]; exact hdu_24)))
    obtain ⟨e14, re14, hpce14, hme14, hre14⟩ := step_ret_ex (regions := regions) (s := e13) (idx := 474) (target := ret) (by omega) hpce13 dec_474 hra_e13 hret
    have hq_S : getS e14 pq (2 * L) = -(qU : Int) := by
      have hUq : getU e14 pq (2 * L) = (2 ^ (64 * (2 * L)) - qU) % 2 ^ (64 * (2 * L)) := by
        rw [show getU e14 pq (2 * L) = getU e12 pq (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme14, hme13],
            show getU e12 pq (2 * L) = getU e11 pq (2 * L) from getU_congr fun j hj => hmeme12.rdW_eq (by omega) (by rcases hqr with h|h <;> omega),
            show getU e11 pq (2 * L) = getU e7 pq (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme11_eq],
            hUq7,
            show getU e6 pq (2 * L) = getU du pq (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme6_eq], hqU]
      have hp : 2 ^ (64 * (2 * L)) = 2 * 2 ^ (64 * (2 * L) - 1) := by
        have hs : 64 * (2 * L) = (64 * (2 * L) - 1) + 1 := by omega
        calc 2 ^ (64 * (2 * L)) = 2 ^ ((64 * (2 * L) - 1) + 1) := by rw [← hs]
          _ = 2 ^ (64 * (2 * L) - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (64 * (2 * L) - 1) := Nat.mul_comm _ _
      unfold getS; dsimp only; rw [hUq]
      by_cases hz : qU = 0
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]; omega
    have hr_S : getS e14 pr (L + 1) = -(rU : Int) := by
      have hUr : getU e14 pr (L + 1) = (2 ^ (64 * (L + 1)) - rU) % 2 ^ (64 * (L + 1)) := by
        rw [show getU e14 pr (L + 1) = getU e12 pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme14, hme13],
            hUr12,
            show getU e11 pr (L + 1) = getU e7 pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme11_eq],
            show getU e7 pr (L + 1) = getU e6 pr (L + 1) from getU_congr fun j hj => hmeme7.rdW_eq (by omega) (by rcases hqr with h|h <;> omega),
            show getU e6 pr (L + 1) = getU du pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme6_eq], hrU]
      have hp : 2 ^ (64 * (L + 1)) = 2 * 2 ^ (64 * (L + 1) - 1) := by
        have hs : 64 * (L + 1) = (64 * (L + 1) - 1) + 1 := by omega
        calc 2 ^ (64 * (L + 1)) = 2 ^ ((64 * (L + 1) - 1) + 1) := by rw [← hs]
          _ = 2 ^ (64 * (L + 1) - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (64 * (L + 1) - 1) := Nat.mul_comm _ _
      unfold getS; dsimp only; rw [hUr]
      by_cases hz : rU = 0
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]; omega
    have hmem_e14 : MemExcept du e14 (fun a => InRange a pq (pq + 16 * L) ∨ InRange a pr (pr + 8 * (L + 1))) :=
      (MemExcept.of_mem_eq hme6_eq _).trans ((MemExcept.of_memOnlyIn hmeme7 fun a h1 h2 => Or.inl ⟨h1, by omega⟩).trans
        ((MemExcept.of_mem_eq hme11_eq _).trans ((MemExcept.of_memOnlyIn hmeme12 fun a h1 h2 => Or.inr ⟨h1, by omega⟩).trans
          (MemExcept.of_mem_eq (hme14.trans hme13) _))))
    have r_n1 := (((re2.thenDo re3).thenDo re4).thenDo re5).thenDo re6
    have r_n2 := ((re8.thenDo re9).thenDo re10).thenDo re11
    refine ⟨e14, ((GuardedRunsLe.of_exact r_n1).thenDo (re7.thenDo ((GuardedRunsLe.of_exact r_n2).thenDo (re12.thenDo (GuardedRunsLe.of_exact (re13.thenDo re14)))))).mono (by omega) (by simp only [instructionCycles]; omega),
      hpce14, fun r hr => by
        by_cases h1 : r = .x1
        · subst h1; exact (hre14 .x1).trans (hra_e13.trans hra.symm)
        · have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hre14 r).trans ((hre13 r h1).trans ((hrege12 r hn.1).trans ((hre11 r h1).trans ((hre10 r hn.2.2.2).trans ((hre9 r hn.2.2.1).trans ((hre8 r hn.2.1).trans ((hrege7 r hn.1).trans ((hre6 r h1).trans ((hre5 r hn.2.2.2).trans ((hre4 r hn.2.2.1).trans ((hre3 r hn.2.1).trans ((hre2 r).trans (hcs_e1 r hr h1))))))))))))),
      hmem_e14,
      by rw [hq_S, hr_S, ← hb_u_eq]; rw [abs_of_neg (lt_of_not_ge hneg)] at hdiv_nat; linarith,
      by rw [hr_S, abs_neg, abs_of_nonneg (by positivity), ← hb_u_eq]; exact_mod_cast hrem_lt_nat,
      fun h => (hneg h).elim, fun _ => by rw [hr_S]; omega⟩

/-- Pure arithmetic bounds for `bi_sdiv_pos` quotient and remainder magnitudes. -/
private theorem sdiv_qr_bounds {s d9 du : State} {pq pr pa pb sc L : Nat}
    (hLpos : 0 < L) (hbpos : 0 < getS s pb L)
    (ha_lo : -(2 ^ (64 * (2 * L) - 1) : Int) < getS s pa (2 * L))
    (hb_u_eq : (getU s pb L : Int) = getS s pb L)
    (hsc_d9 : (getU d9 sc (2 * L) : Int) = |getS s pa (2 * L)|)
    (hq_u : getU du pq (2 * L) = getU d9 sc (2 * L) / getU d9 pb L)
    (hrem_lt_nat : getU du pr (L + 1) < getU s pb L) :
    getU du pq (2 * L) < 2 ^ (64 * (2 * L) - 1) ∧ getU du pr (L + 1) < 2 ^ (64 * (L + 1) - 1) := by
  constructor
  · have ha_abs_lt : |getS s pa (2 * L)| < (2 : Int) ^ (64 * (2 * L) - 1) := by
      have hlt_u : (getU s pa (2 * L) : Int) < (2 : Int) ^ (64 * (2 * L)) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr (getU_lt s pa (2 * L)))
      have hp : (2 : Int) ^ (64 * (2 * L)) = 2 * (2 : Int) ^ (64 * (2 * L) - 1) := by
        have hs : 64 * (2 * L) = (64 * (2 * L) - 1) + 1 := by omega
        calc (2 : Int) ^ (64 * (2 * L)) = (2 : Int) ^ ((64 * (2 * L) - 1) + 1) := by rw [← hs]
          _ = (2 : Int) ^ (64 * (2 * L) - 1) * 2 := pow_succ _ _
          _ = 2 * (2 : Int) ^ (64 * (2 * L) - 1) := mul_comm _ _
      unfold getS at ha_lo ⊢; dsimp only at ha_lo ⊢
      by_cases h : getU s pa (2 * L) < 2 ^ (64 * (2 * L) - 1)
      · rw [ite_eq_left h]
        have hz : (getU s pa (2 * L) : Int) < (2 : Int) ^ (64 * (2 * L) - 1) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr h)
        rw [abs_of_nonneg (by positivity)]; exact hz
      · rw [ite_eq_right h] at ha_lo ⊢
        simp only [Nat.cast_pow, Nat.cast_ofNat] at ha_lo ⊢
        rw [abs_lt]; constructor <;> omega
    have hq_le : (getU du pq (2 * L) : Int) ≤ (getU d9 sc (2 * L) : Int) :=
      Nat.cast_le.mpr (by rw [hq_u]; exact Nat.div_le_self _ _)
    have hq_lt_z : (getU du pq (2 * L) : Int) < (2 : Int) ^ (64 * (2 * L) - 1) := by linarith
    exact_mod_cast hq_lt_z
  · have hb_lt2 : getS s pb L < (2 : Int) ^ (64 * L - 1) := by
      unfold getS; dsimp only
      by_cases h : getU s pb L < 2 ^ (64 * L - 1)
      · rw [ite_eq_left h]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr h)
      · rw [ite_eq_right h]
        have hlt_u : (getU s pb L : Int) < (2 : Int) ^ (64 * L) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr (getU_lt s pb L))
        have hp_b : (2 : Int) ^ (64 * L) = 2 * (2 : Int) ^ (64 * L - 1) := by
          have hs : 64 * L = (64 * L - 1) + 1 := by omega
          calc (2 : Int) ^ (64 * L) = (2 : Int) ^ ((64 * L - 1) + 1) := by rw [← hs]
            _ = (2 : Int) ^ (64 * L - 1) * 2 := pow_succ _ _
            _ = 2 * (2 : Int) ^ (64 * L - 1) := mul_comm _ _
        simp only [Nat.cast_pow, Nat.cast_ofNat]; omega
    have hp : (2 : Int) ^ (64 * L - 1) < (2 : Int) ^ (64 * (L + 1) - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hr_lt_z : (getU du pr (L + 1) : Int) < (2 : Int) ^ (64 * (L + 1) - 1) := by
      have : (getU du pr (L + 1) : Int) < getS s pb L := by rw [← hb_u_eq]; exact_mod_cast hrem_lt_nat
      linarith
    exact_mod_cast hr_lt_z

/-- Helper for `bi_sdiv_pos` (428..439): save arguments and sign bit of `pa` into header. -/
private theorem sdiv_save_sign {regions : MemoryRegions} {s : State} {pq pr pa pb L sb ret : Nat}
    (hpa : BufOk regions pa (2 * L) false) (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49)
    (hah : pa + 16 * L ≤ sb ∨ sb + 256 ≤ pa)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_sdiv_pos))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pq) (hx11 : s.getReg .x11 = BitVec.ofNat 64 pr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pa) (hx13 : s.getReg .x13 = BitVec.ofNat 64 pb)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L) (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb) :
    ∃ s12 : State, GuardedRuns regions image s s12 12 12 ∧
      s12.pc = BitVec.ofNat 64 (4096 + 4 * 440) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → s12.getReg r = s.getReg r) ∧
      MemExcept s s12 (SdivHdr sb) ∧
      rdW s12 (sb + 24) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW s12 (sb + 128) = BitVec.ofNat 64 pq ∧
      rdW s12 (sb + 136) = BitVec.ofNat 64 pr ∧
      rdW s12 (sb + 144) = BitVec.ofNat 64 pa ∧
      rdW s12 (sb + 152) = BitVec.ofNat 64 pb ∧
      s12.getReg .x6 = (if (rdW s (pa + 8 * (2 * L - 1))).toNat < 2 ^ 63 then 0#64 else 1#64) ∧
      rdW s12 (sb + 208) = (if (rdW s (pa + 8 * (2 * L - 1))).toNat < 2 ^ 63 then 0#64 else 1#64) := by
  have hpa_lt := hpa.lt_pow64; have hh_lt := hhdr.lt_pow64
  have hs24 := hhdr.word (show 3 < 32 by decide)
  have hs128 := hhdr.word (show 16 < 32 by decide)
  have hs136 := hhdr.word (show 17 < 32 by decide)
  have hs144 := hhdr.word (show 18 < 32 by decide)
  have hs152 := hhdr.word (show 19 < 32 by decide)
  have hs208 := hhdr.word (show 26 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 428) (addr := sb + 24) (by omega) hpc dec_428 (by rw [hx21, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (off := 24) (by decide)]) hs24.1 hs24.2.1 hs24.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 429) (addr := sb + 128) (by omega) hpc1 dec_429 (by rw [(hr1 .x21).trans hx21, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128.1 hs128.2.1 hs128.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 430) (addr := sb + 136) (by omega) hpc2 dec_430 (by rw [(hr2 .x21).trans ((hr1 .x21).trans hx21), show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) hs136.1 hs136.2.1 hs136.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 431) (addr := sb + 144) (by omega) hpc3 dec_431 (by rw [(hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21)), show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) hs144.1 hs144.2.1 hs144.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4) (idx := 432) (addr := sb + 152) (by omega) hpc4 dec_432 (by rw [(hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21))), show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) hs152.1 hs152.2.1 hs152.2.2
  have hr5_eq : ∀ r, s5.getReg r = s.getReg r := fun r => (hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))
  have hmem_s5 : MemExcept s s5 (SdivHdr sb) := fun a ha hn => by
    simp only [SdivHdr, InRange] at hn; push Not at hn
    rw [hfr5 a ha (by omega), hfr4 a ha (by omega), hfr3 a ha (by omega), hfr2 a ha (by omega), hfr1 a ha (by omega)]
  have hs5_24 : rdW s5 (sb + 24) = BitVec.ofNat 64 (4096 + 4 * ret) := by rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega), hfr2 _ (by omega) (by omega), hwr1.trans hra]
  have hs5_128 : rdW s5 (sb + 128) = BitVec.ofNat 64 pq := by rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega), hwr2.trans ((hr1 .x10).trans hx10)]
  have hs5_136 : rdW s5 (sb + 136) = BitVec.ofNat 64 pr := by rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hwr3.trans ((hr2 .x11).trans ((hr1 .x11).trans hx11))]
  have hs5_144 : rdW s5 (sb + 144) = BitVec.ofNat 64 pa := by rw [hfr5 _ (by omega) (by omega), hwr4.trans ((hr3 .x12).trans ((hr2 .x12).trans ((hr1 .x12).trans hx12)))]
  have hs5_152 : rdW s5 (sb + 152) = BitVec.ofNat 64 pb := hwr5.trans ((hr4 .x13).trans ((hr3 .x13).trans ((hr2 .x13).trans ((hr1 .x13).trans hx13))))
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 433) (rd := .x5) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpc5 dec_433 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr5_eq .x9).trans hx9, bv64_slli1 (by omega)]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 434) (rd := .x5) (val := BitVec.ofNat 64 (2 * L - 1)) (by omega) hpc6 dec_434 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_6, bv64_sub_one (by omega) (by omega)]) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 435) (rd := .x5) (val := BitVec.ofNat 64 (8 * (2 * L - 1))) (by omega) hpc7 dec_435 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_7, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 436) (rd := .x6) (val := BitVec.ofNat 64 (pa + 8 * (2 * L - 1))) (by omega) hpc8 dec_436 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5_eq .x12).trans hx12))), hx5_8, bv64_add]) (by decide)
  have hpa_top := hpa.word (show 2 * L - 1 < 2 * L by omega)
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9) (idx := 437) (addr := pa + 8 * (2 * L - 1)) (by omega) hpc9 dec_437 (by rw [hx6_9, sext12_zero, BitVec.add_zero]) hpa_top.1 hpa_top.2.1 hpa_top.2.2 (by decide)
  have hpa_top_eq : rdW s9 (pa + 8 * (2 * L - 1)) = rdW s (pa + 8 * (2 * L - 1)) := by
    rw [show rdW s9 (pa + 8 * (2 * L - 1)) = rdW s5 (pa + 8 * (2 * L - 1)) by simp [rdW, MachineState.getMem, hm9, hm8, hm7, hm6]]
    exact hmem_s5 _ (by omega) (by simp [SdivHdr, InRange]; rcases hah with h|h <;> omega)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 438) (rd := .x6) (val := if (rdW s (pa + 8 * (2 * L - 1))).toNat < 2 ^ 63 then 0#64 else 1#64) (by omega) hpc10 dec_438 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_10, hpa_top_eq, bv64_srli63_msb]) (by decide)
  have h21_11 : s11.getReg .x21 = BitVec.ofNat 64 sb := (hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5_eq .x21).trans hx21))))))
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11) (idx := 439) (addr := sb + 208) (by omega) hpc11 dec_439 (by rw [h21_11, show (208 : BitVec 12) = BitVec.ofNat 12 208 from rfl, bv64_add_sext12_nat (off := 208) (by decide)]) hs208.1 hs208.2.1 hs208.2.2
  have h12_hdr : ∀ off ∈ [24, 128, 136, 144, 152], rdW s12 (sb + off) = rdW s5 (sb + off) := fun off hoff => by
    rw [hfr12 (sb + off) (by simp at hoff; rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega) (by simp at hoff; rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega)]
    simp [rdW, MachineState.getMem, hm11, hm10, hm9, hm8, hm7, hm6]
  refine ⟨s12, ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo (r8.thenDo (r9.thenDo (r10.thenDo (r11.thenDo r12)))),
    hpc12, fun r hr h1 => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 r).trans ((hr11 r hne.2).trans ((hr10 r hne.2).trans ((hr9 r hne.2).trans ((hr8 r hne.1).trans ((hr7 r hne.1).trans ((hr6 r hne.1).trans (hr5_eq r))))))),
    hmem_s5.trans ((MemExcept.of_mem_eq (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6))))) _).trans
      (fun a ha hn => hfr12 a ha (by simp [SdivHdr, InRange] at hn; omega))),
    (h12_hdr 24 (by decide)).trans hs5_24, (h12_hdr 128 (by decide)).trans hs5_128,
    (h12_hdr 136 (by decide)).trans hs5_136, (h12_hdr 144 (by decide)).trans hs5_144,
    (h12_hdr 152 (by decide)).trans hs5_152, (hr12 .x6).trans hx6_11, hwr12.trans hx6_11⟩

/-- `bi_sdiv_pos` (428..474): exact truncating signed division `pa[2L] / pb[L]` for `pb > 0`.
Assumes `-(2^(128*L-1)) < pa` so `|pa|` fits in `2*L - 1` signed bits cleanly. -/
theorem run_bi_sdiv_pos {regions : MemoryRegions} {s : State} {pq pr pa pb L sb tb ret : Nat}
    (hpq : BufOk regions pq (2 * L) true) (hpr : BufOk regions pr (L + 1) true)
    (hpa : BufOk regions pa (2 * L) false) (hpb : BufOk regions pb L false)
    (hsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hqr : pq + 16 * L ≤ pr ∨ pr + 8 * (L + 1) ≤ pq)
    (hqa : pq + 16 * L ≤ pa ∨ pa + 16 * L ≤ pq)
    (hqb : pq + 16 * L ≤ pb ∨ pb + 8 * L ≤ pq)
    (hra_d : pr + 8 * (L + 1) ≤ pa ∨ pa + 16 * L ≤ pr)
    (hrb_d : pr + 8 * (L + 1) ≤ pb ∨ pb + 8 * L ≤ pr)
    (hsc_q : tb + 11 * (8 * L) + 16 * L ≤ pq ∨ pq + 16 * L ≤ tb + 11 * (8 * L))
    (hsc_r : tb + 11 * (8 * L) + 16 * L ≤ pr ∨ pr + 8 * (L + 1) ≤ tb + 11 * (8 * L))
    (hsc_a : tb + 11 * (8 * L) + 16 * L ≤ pa ∨ pa + 16 * L ≤ tb + 11 * (8 * L))
    (hsc_b : tb + 11 * (8 * L) + 16 * L ≤ pb ∨ pb + 8 * L ≤ tb + 11 * (8 * L))
    (hqh : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hrh : pr + 8 * (L + 1) ≤ sb ∨ sb + 256 ≤ pr)
    (hah : pa + 16 * L ≤ sb ∨ sb + 256 ≤ pa)
    (hbh : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hsch : tb + 11 * (8 * L) + 16 * L ≤ sb ∨ sb + 256 ≤ tb + 11 * (8 * L))
    (hbpos : 0 < getS s pb L)
    (ha_lo : -(2 ^ (64 * (2 * L) - 1) : Int) < getS s pa (2 * L))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_sdiv_pos))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pq)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pa)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 pb)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ s' : State, GuardedRunsLe regions s s' (130 + 130 * L + 128 * L * (76 + 40 * L)) (130 + 130 * L + 128 * L * (76 + 40 * L)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (SdivMod pq pr L sb tb) ∧
      getS s pa (2 * L) = getS s pb L * getS s' pq (2 * L) + getS s' pr (L + 1) ∧
      |getS s' pr (L + 1)| < getS s pb L ∧
      (0 ≤ getS s pa (2 * L) → 0 ≤ getS s' pr (L + 1)) ∧
      (getS s pa (2 * L) < 0 → getS s' pr (L + 1) ≤ 0) := by
  let sc := tb + 11 * (8 * L)
  have hsc_lt := hsc.lt_pow64; have hpq_lt := hpq.lt_pow64; have hpr_lt := hpr.lt_pow64
  have hpa_lt := hpa.lt_pow64; have hpb_lt := hpb.lt_pow64; have hh_lt := hhdr.lt_pow64
  have hs208 := hhdr.toRead.word (show 26 < 32 by decide)
  have hs128r := hhdr.toRead.word (show 16 < 32 by decide)
  have hs136r := hhdr.toRead.word (show 17 < 32 by decide)
  have hs152r := hhdr.toRead.word (show 19 < 32 by decide)
  let sgnA : BitVec 64 := if (rdW s (pa + 8 * (2 * L - 1))).toNat < 2 ^ 63 then 0#64 else 1#64
  obtain ⟨s12, r_pre, hpc12, hcs_12, hmem_12, hs12_24, hs12_128, hs12_136, hs12_144, hs12_152, hx6_12, hs12_208⟩ :=
    sdiv_save_sign hpa hhdr hLpos hL hah hpc hra hx10 hx11 hx12 hx13 hx9 hx21
  have hsgn_iff : sgnA = 0#64 ↔ 0 ≤ getS s pa (2 * L) := by
    dsimp [sgnA]; rw [← getS_msb_is_neg (s := s) (ptr := pa) (L := 2 * L) (by omega)]
    split_ifs with h <;> simp [h]
  have hsgn_one : ¬(0 ≤ getS s pa (2 * L)) → sgnA = 1#64 := fun hn => by
    dsimp [sgnA]; rw [ite_eq_right (by have := getS_msb_is_neg (s := s) (ptr := pa) (L := 2 * L) (by omega); omega)]
  have hpa_u12 : getU s12 pa (2 * L) = getU s pa (2 * L) :=
    hmem_12.getU_eq hpa_lt fun j hj => by simp [SdivHdr, InRange]; rcases hah with h|h <;> omega
  -- 440..453 copy or negate pa into T_SC (2*L limbs), reaching 454
  obtain ⟨sa, rsa, hpcsa, hcssa12, hmem_sa12, hAbsA⟩ :=
    sdiv_abs_step hpa hsc hhdr hLpos hL hsc_a ha_lo hsgn_iff hsgn_one hpa_u12
      hs12_144 hpc12 hx6_12
      ((hcs_12 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_12 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_12 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_12 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
  have hcssa : ∀ r, IsCalleeSaved r → r ≠ .x1 → sa.getReg r = s.getReg r := fun r hr h1 =>
    (hcssa12 r hr h1).trans (hcs_12 r hr h1)
  have hmemsa : MemExcept s sa (SdivMod pq pr L sb tb) :=
    (hmem_12.mono fun a ha => Or.inr (Or.inr (Or.inl ha))).trans (hmem_sa12.mono fun a ha => Or.inr (Or.inr (Or.inr (by simp only [InRange] at ha ⊢; omega))))
  have hsa_hdr : ∀ off ∈ [24, 128, 136, 144, 152, 208], rdW sa (sb + off) = rdW s12 (sb + off) := fun off hoff =>
    hmem_sa12 (sb + off) (by simp at hoff; rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
      (by simp [InRange]; rcases hsch with h|h <;> simp at hoff <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
  -- 454..462 call bi_div_u(pq, pr, T_SC, pb, 2*L, L)
  have h21_sa : sa.getReg .x21 = BitVec.ofNat 64 sb := (hcssa .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_sa : sa.getReg .x22 = BitVec.ofNat 64 tb := (hcssa .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_sa : sa.getReg .x18 = BitVec.ofNat 64 (8 * L) := (hcssa .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_sa : sa.getReg .x9 = BitVec.ofNat 64 L := (hcssa .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := sa) (idx := 454) (addr := sb + 128) (by omega) hpcsa dec_454 (by rw [h21_sa, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128r.1 hs128r.2.1 hs128r.2.2 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ := step_ld_ex (regions := regions) (s := d1) (idx := 455) (addr := sb + 136) (by omega) hpcd1 dec_455 (by rw [(hrd1 .x21 (by decide)).trans h21_sa, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) hs136r.1 hs136r.2.1 hs136r.2.2 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 456) (rd := .x12) (val := 11#64) (by omega) hpcd2 dec_456 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx12_d4, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 457) (rd := .x12) (val := BitVec.ofNat 64 (11 * (8 * L))) (by omega) hpcd3 dec_457 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_d3, (hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans h18_sa))]; exact congrArg (fun v => (d3.setReg .x12 v).setPC (d3.pc + 4)) (BitVec.ofNat_mul 11 (8 * L)).symm) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx12_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 458) (rd := .x12) (val := BitVec.ofNat 64 sc) (by omega) hpcd4 dec_458 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans h22_sa))), hx12_d4, bv64_add]) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx13_d6, hrd6⟩ := step_ld_ex (regions := regions) (s := d5) (idx := 459) (addr := sb + 152) (by omega) hpcd5 dec_459 (by rw [(hrd5 .x21 (by decide)).trans ((hrd4 .x21 (by decide)).trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans h21_sa)))), show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) hs152r.1 hs152r.2.1 hs152r.2.2 (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx14_d7, hrd7⟩ := step_alu_ex (regions := regions) (s := d6) (idx := 460) (rd := .x14) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcd6 dec_460 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd6 .x9 (by decide)).trans ((hrd5 .x9 (by decide)).trans ((hrd4 .x9 (by decide)).trans ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans h9_sa))))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx15_d8, hrd8⟩ := step_alu_ex (regions := regions) (s := d7) (idx := 461) (rd := .x15) (val := BitVec.ofNat 64 L) (by omega) hpcd7 dec_461 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd7 .x9 (by decide)).trans ((hrd6 .x9 (by decide)).trans ((hrd5 .x9 (by decide)).trans ((hrd4 .x9 (by decide)).trans ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans h9_sa)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx1_d9, hrd9⟩ := step_jal_ex (regions := regions) (s := d8) (idx := 462) (target := lbl_bi_div_u) (by omega) hpcd8 dec_462 (pc_jal_bwd (off := 2096652) (by decide) (by decide) (by omega) (by simp [lbl_bi_div_u])) (by decide)
  have hmd9_eq : d9.mem = sa.mem := hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))))))
  have hpb_d9 : getU d9 pb L = getU s pb L := by
    rw [show getU d9 pb L = getU sa pb L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmd9_eq],
        hmemsa.getU_eq hpb_lt fun j hj => by simp only [SdivMod, SdivHdr, InRange]; push Not; refine ⟨by rcases hqb with h|h <;> omega, by rcases hrb_d with h|h <;> omega, ⟨by rcases hbh with h|h <;> omega, by rcases hbh with h|h <;> omega, by rcases hbh with h|h <;> omega⟩, by rcases hsc_b with h|h <;> omega⟩]
  have hb_u_eq : (getU s pb L : Int) = getS s pb L := by
    have hlt_z : (getU s pb L : Int) < (2 : Int) ^ (64 * L) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr (getU_lt s pb L))
    unfold getS at hbpos ⊢; dsimp only at hbpos ⊢
    by_cases h : getU s pb L < 2 ^ (64 * L - 1)
    · rw [if_pos h]
    · rw [if_neg h] at hbpos; simp only [Nat.cast_pow, Nat.cast_ofNat] at hbpos; omega
  have hbpos_u : 0 < getU d9 pb L := by
    rw [hpb_d9]
    have hgt : (0 : Int) < (getU s pb L : Int) := by linarith
    exact_mod_cast hgt
  obtain ⟨du, rdu, hpcdu, hcsdu, _, hmemdu, hq_u, hr_u⟩ :=
    run_bi_div_u hpq hpr hsc.toRead hpb hhdr
      (hqr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hsc_q.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (hqb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hsc_r.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      hrb_d
      (hqh.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hrh
      (hsch.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hbh
      hLpos (by omega) (by omega) (by omega) hbpos_u (by omega) hpcd9
      hx1_d9
      ((hrd9 .x10 (by decide)).trans ((hrd8 .x10 (by decide)).trans ((hrd7 .x10 (by decide)).trans ((hrd6 .x10 (by decide)).trans ((hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans (hx10_d1.trans ((hsa_hdr 128 (by decide)).trans hs12_128))))))))))
      ((hrd9 .x11 (by decide)).trans ((hrd8 .x11 (by decide)).trans ((hrd7 .x11 (by decide)).trans ((hrd6 .x11 (by decide)).trans ((hrd5 .x11 (by decide)).trans ((hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans (hx11_d2.trans (by simp [rdW, MachineState.getMem, hmd1]; exact (hsa_hdr 136 (by decide)).trans hs12_136)))))))))
      ((hrd9 .x12 (by decide)).trans ((hrd8 .x12 (by decide)).trans ((hrd7 .x12 (by decide)).trans ((hrd6 .x12 (by decide)).trans hx12_d5))))
      ((hrd9 .x13 (by decide)).trans ((hrd8 .x13 (by decide)).trans ((hrd7 .x13 (by decide)).trans (hx13_d6.trans (by simp [rdW, MachineState.getMem, hmd5, hmd4, hmd3, hmd2, hmd1]; exact (hsa_hdr 152 (by decide)).trans hs12_152)))))
      ((hrd9 .x14 (by decide)).trans ((hrd8 .x14 (by decide)).trans hx14_d7))
      ((hrd9 .x15 (by decide)).trans hx15_d8)
      ((hrd9 .x21 (by decide)).trans ((hrd8 .x21 (by decide)).trans ((hrd7 .x21 (by decide)).trans ((hrd6 .x21 (by decide)).trans ((hrd5 .x21 (by decide)).trans ((hrd4 .x21 (by decide)).trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans h21_sa)))))))))
  have hdu_hdr : ∀ off ∈ [24, 128, 136, 208], rdW du (sb + off) = rdW s12 (sb + off) := fun off hoff => by
    have hoff_lt : off < 256 := by rcases (by simpa using hoff : off = 24 ∨ off = 128 ∨ off = 136 ∨ off = 208) with rfl|rfl|rfl|rfl <;> decide
    have hoff_lo : off ≠ 40 ∧ ¬InRange (sb + off) (sb + 160) (sb + 208) := by
      rcases (by simpa using hoff : off = 24 ∨ off = 128 ∨ off = 136 ∨ off = 208) with rfl|rfl|rfl|rfl <;> simp [InRange] <;> omega
    rw [hmemdu (sb + off) (by omega) (by simp only [DivMod, InRange] at hoff_lo ⊢; push Not; exact ⟨hqh.elim (fun h => by omega) (fun h => by omega), hrh.elim (fun h => by omega) (fun h => by omega), by omega, by omega⟩)]
    show rdW d9 (sb + off) = rdW s12 (sb + off)
    rw [show rdW d9 (sb + off) = rdW sa (sb + off) by simp [rdW, MachineState.getMem, hmd9_eq]]
    exact hsa_hdr off (by rcases (by simpa using hoff : off = 24 ∨ off = 128 ∨ off = 136 ∨ off = 208) with rfl|rfl|rfl|rfl <;> decide)
  have hsc_d9 : (getU d9 sc (2 * L) : Int) = |getS s pa (2 * L)| := by
    rw [show getU d9 sc (2 * L) = getU sa sc (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmd9_eq]]; exact hAbsA
  have hdiv_nat : getU d9 sc (2 * L) = getU s pb L * getU du pq (2 * L) + getU du pr (L + 1) := by
    rw [hq_u, hr_u, hpb_d9, Nat.div_add_mod]
  have hrem_lt_nat : getU du pr (L + 1) < getU s pb L := by
    rw [hr_u, hpb_d9]; exact Nat.mod_lt _ (by omega)
  obtain ⟨hq_abs_lt, hr_abs_lt⟩ := sdiv_qr_bounds hLpos hbpos ha_lo hb_u_eq hsc_d9 hq_u hrem_lt_nat
  have h21_du : du.getReg .x21 = BitVec.ofNat 64 sb :=
    (hcsdu .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hrd9 .x21 (by decide)).trans ((hrd8 .x21 (by decide)).trans ((hrd7 .x21 (by decide)).trans ((hrd6 .x21 (by decide)).trans ((hrd5 .x21 (by decide)).trans ((hrd4 .x21 (by decide)).trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans h21_sa)))))))))
  have h9_du : du.getReg .x9 = BitVec.ofNat 64 L :=
    (hcsdu .x9 (by simp [IsCalleeSaved]) (by decide)).trans ((hrd9 .x9 (by decide)).trans ((hrd8 .x9 (by decide)).trans ((hrd7 .x9 (by decide)).trans ((hrd6 .x9 (by decide)).trans ((hrd5 .x9 (by decide)).trans ((hrd4 .x9 (by decide)).trans ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans h9_sa)))))))))
  have hcs_du : ∀ r, IsCalleeSaved r → r ≠ .x1 → du.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hcsdu r hr h1).trans ((hrd9 r h1).trans ((hrd8 r hn.2.2.2.2.2).trans ((hrd7 r hn.2.2.2.2.1).trans ((hrd6 r hn.2.2.2.1).trans ((hrd5 r hn.2.2.1).trans ((hrd4 r hn.2.2.1).trans ((hrd3 r hn.2.2.1).trans ((hrd2 r hn.2.1).trans ((hrd1 r hn.1).trans (hcssa r hr h1))))))))))
  have hmem_du_s : MemExcept s du (SdivMod pq pr L sb tb) :=
    hmemsa.trans ((MemExcept.of_mem_eq hmd9_eq _).trans (hmemdu.mono fun a ha => by
      simp only [DivMod, SdivMod, SdivHdr, InRange] at ha ⊢; rcases ha with h | h | h | h <;> [exact Or.inl ⟨h.1, by omega⟩; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨by omega, by omega⟩))))]))
  -- 463..474 conditionally negate pq and pr, restore ra, ret
  obtain ⟨e1, re1, hpce1, hme1, hx6_e1, hre1⟩ := step_ld_ex (regions := regions) (s := du) (idx := 463) (addr := sb + 208) (by omega) hpcdu dec_463 (by rw [h21_du, show (208 : BitVec 12) = BitVec.ofNat 12 208 from rfl, bv64_add_sext12_nat (off := 208) (by decide)]) hs208.1 hs208.2.1 hs208.2.2 (by decide)
  have hsgn_e1 : e1.getReg .x6 = sgnA := hx6_e1.trans ((hdu_hdr 208 (by decide)).trans hs12_208)
  have hcs_e1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e1.getReg r = s.getReg r := fun r hr h1 =>
    (hre1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hcs_du r hr h1)
  obtain ⟨sf, rsf, hpc_sf, hcs_sf, hmem_sf, hdiv_sf, hrem_sf, hpos_sf, hneg_sf⟩ :=
    sdiv_epilogue hpq hpr hhdr hLpos hL hret hqr hqh hrh hsgn_iff hsgn_one hb_u_eq
      rfl rfl (by
        have hdn : (getU d9 sc (2 * L) : Int) = (getU s pb L : Int) * (getU du pq (2 * L) : Int) + (getU du pr (L + 1) : Int) := by exact_mod_cast hdiv_nat
        linarith)
      hrem_lt_nat hq_abs_lt hr_abs_lt hme1 hpce1 hsgn_e1 hcs_e1 hra hx9 hx21
      ((hdu_hdr 24 (by decide)).trans hs12_24)
      ((hdu_hdr 128 (by decide)).trans hs12_128)
      ((hdu_hdr 136 (by decide)).trans hs12_136)
  have r_call := (((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9
  have hdiv_mul : 64 * (2 * L) * (76 + 40 * L) = 128 * L * (76 + 40 * L) := by
    rw [show 64 * (2 * L) = 128 * L by omega]
  refine ⟨sf, ((GuardedRunsLe.of_exact r_pre).thenDo (rsa.thenDo ((GuardedRunsLe.of_exact r_call).thenDo (rdu.thenDo ((GuardedRunsLe.of_exact re1).thenDo rsf))))).mono
    (by rw [hdiv_mul]; omega) (by simp only [instructionCycles, hdiv_mul]; omega),
    hpc_sf, hcs_sf,
    hmem_du_s.trans (hmem_sf.mono fun a ha => by rcases ha with h|h; exact Or.inl h; exact Or.inr (Or.inl h)),
    hdiv_sf, hrem_sf, hpos_sf, hneg_sf⟩

/-- Exact memory footprint of `bi_cdiv_pos` and `bi_fdiv_pos`. -/
def CdivMod (pq L sb tb : Nat) (a : Nat) : Prop :=
  InRange a pq (pq + 16 * L) ∨ InRange a (tb + 6 * (8 * L)) (tb + 7 * (8 * L) + 8) ∨
  SdivHdr sb a ∨ a = sb + 56 ∨ a = sb + 248 ∨ InRange a (tb + 11 * (8 * L)) (tb + 13 * (8 * L))

/-- Helper: top word of `pr[L+1]` is negative iff `getS s pr (L + 1) < 0`. -/
theorem top_word_slt_zero_iff {s : State} {pr L : Nat} :
    (rdW s (pr + 8 * L)).slt 0#64 = true ↔ getS s pr (L + 1) < 0 := by
  have h0 : ¬(0 ≤ getS s pr (L + 1)) ↔ getS s pr (L + 1) < 0 := by omega
  rw [← h0, ← getS_msb_is_neg (s := s) (ptr := pr) (L := L + 1) (Nat.succ_pos L),
      show L + 1 - 1 = L by omega, bv64_slt_iff, bv64_toInt_eq,
      show (0#64).toInt = 0 by decide]
  have hw := (rdW s (pr + 8 * L)).isLt
  split_ifs <;> omega

private theorem cdiv_fin {regions : MemoryRegions} {z6 sd : State}
    {pq L sb tb ret : Nat} {va vb : Int}
    (hpq : BufOk regions pq (2 * L) true)
    (hrr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hqh : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hvb_pos : 0 < vb)
    (hsd_56 : rdW sd (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hsd_248 : rdW sd (sb + 248) = BitVec.ofNat 64 pq)
    (heq_sd : va = vb * getS sd pq (2 * L) + getS sd (tb + 6 * (8 * L)) (L + 1))
    (hrem_sd : |getS sd (tb + 6 * (8 * L)) (L + 1)| < vb)
    (hq_hi_ok : getS sd pq (2 * L) < 2 ^ (64 * (2 * L) - 1) - 1)
    (hpcz6 : z6.pc = BitVec.ofNat 64 (4096 + 4 * 488))
    (hmz6_eq : z6.mem = sd.mem)
    (hra_s : BitVec.ofNat 64 (4096 + 4 * ret) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx9 : z6.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : z6.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : z6.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : z6.getReg .x22 = BitVec.ofNat 64 tb)
    (hx10_z6 : z6.getReg .x10 = if getS sd (tb + 6 * (8 * L)) (L + 1) = 0 then 1#64 else 0#64) :
    ∃ sf : State, GuardedRunsLe regions z6 sf (16 + 18 * L) (18 + 18 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = z6.getReg r) ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      MemExcept sd sf (fun a => InRange a pq (pq + 16 * L)) ∧
      vb * (getS sf pq (2 * L) - 1) < va ∧
      va ≤ vb * getS sf pq (2 * L) := by
  let pr := tb + 6 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hq_lt := hpq.lt_pow64; have hrr_lt := hrr.lt_pow64
  have hs56r := hhdr.toRead.word (show 7 < 32 by decide)
  have hs248r := hhdr.toRead.word (show 31 < 32 by decide)
  have hcs_z6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z6.getReg r = z6.getReg r := fun _ _ _ => rfl
  have _ := hra_s
  by_cases hzr : getS sd pr (L + 1) = 0
  · rw [ite_eq_left hzr] at hx10_z6
    obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ := step_br_ex (regions := regions) (s := z6) (idx := 488) (target := 509)
      (by omega) hpcz6 dec_488 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx10_z6, getReg_x0, ite_eq_left (by decide), hpcz6]
          rw [show (84 : BitVec 13) = BitVec.ofNat 13 84 from rfl]
          exact congrArg z6.setPC (pc_branch_fwd (idx := 488) (target := 509) (off := 84) (by decide) (by decide)))
    obtain ⟨f2, rf2, hpcf2, hmf2, hx1_f2, hrf2⟩ := step_ld_ex (regions := regions) (s := f1) (idx := 509) (addr := sb + 56) (by omega) hpcf1 dec_509 (by rw [(hrf1 .x21).trans hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)]) hs56r.1 hs56r.2.1 hs56r.2.2 (by decide)
    have hra_f2 : f2.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_f2.trans (by simp [rdW, MachineState.getMem, hmf1, hmz6_eq]; exact hsd_56)
    obtain ⟨f3, rf3, hpcf3, hmf3, hrf3⟩ := step_ret_ex (regions := regions) (s := f2) (idx := 510) (target := ret) (by omega) hpcf2 dec_510 hra_f2 hret
    have hmf3_eq : f3.mem = sd.mem := hmf3.trans (hmf2.trans (hmf1.trans hmz6_eq))
    have hq_eq : getS f3 pq (2 * L) = getS sd pq (2 * L) := getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmf3_eq]
    refine ⟨f3, (GuardedRunsLe.of_exact ((rf1.thenDo rf2).thenDo rf3)).mono (by omega) (by omega), hpcf3,
      fun r _ h1 => (hrf3 r).trans ((hrf2 r h1).trans (hrf1 r)),
      (hrf3 .x1).trans hra_f2,
      MemExcept.of_mem_eq hmf3_eq _, by rw [hq_eq]; linarith, by rw [hq_eq]; linarith⟩
  · rw [ite_eq_right hzr] at hx10_z6
    obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ := step_br_ex (regions := regions) (s := z6) (idx := 488) (target := 489) (by omega) hpcz6 dec_488 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [hx10_z6, getReg_x0]; simp [hpcz6])
    obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 489) (rd := .x5) (val := 6#64) (by omega) hpcf1 dec_489 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 6 : BitVec 64) = 6#64 by decide]) (by decide)
    obtain ⟨f3, rf3, hpcf3, hmf3, hx5_f3, hrf3⟩ := step_alu_ex (regions := regions) (s := f2) (idx := 490) (rd := .x5) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpcf2 dec_490 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_f2, (hrf2 .x18 (by decide)).trans ((hrf1 .x18).trans hx18)]; exact congrArg (fun v => (f2.setReg .x5 v).setPC (f2.pc + 4)) (BitVec.ofNat_mul 6 (8 * L)).symm) (by decide)
    obtain ⟨f4, rf4, hpcf4, hmf4, hx5_f4, hrf4⟩ := step_alu_ex (regions := regions) (s := f3) (idx := 491) (rd := .x5) (val := BitVec.ofNat 64 pr) (by omega) hpcf3 dec_491 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf3 .x22 (by decide)).trans ((hrf2 .x22 (by decide)).trans ((hrf1 .x22).trans hx22)), hx5_f3, bv64_add]) (by decide)
    obtain ⟨f5, rf5, hpcf5, hmf5, hx6_f5, hrf5⟩ := step_alu_ex (regions := regions) (s := f4) (idx := 492) (rd := .x6) (val := BitVec.ofNat 64 (8 * L)) (by omega) hpcf4 dec_492 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf4 .x9 (by decide)).trans ((hrf3 .x9 (by decide)).trans ((hrf2 .x9 (by decide)).trans ((hrf1 .x9).trans hx9))), slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨f6, rf6, hpcf6, hmf6, hx5_f6, hrf6⟩ := step_alu_ex (regions := regions) (s := f5) (idx := 493) (rd := .x5) (val := BitVec.ofNat 64 (pr + 8 * L)) (by omega) hpcf5 dec_493 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf5 .x5 (by decide)).trans hx5_f4, hx6_f5, bv64_add]) (by decide)
    have hrtop_p := hrr.toRead.word (show L < L + 1 by omega)
    obtain ⟨f7, rf7, hpcf7, hmf7, hx5_f7, hrf7⟩ := step_ld_ex (regions := regions) (s := f6) (idx := 494) (addr := pr + 8 * L) (by omega) hpcf6 dec_494 (by rw [hx5_f6, sext12_zero, BitVec.add_zero]) hrtop_p.1 hrtop_p.2.1 hrtop_p.2.2 (by decide)
    have hmf7_eq : f7.mem = sd.mem := hmf7.trans (hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans (hmf1.trans hmz6_eq))))))
    have htop_val : f7.getReg .x5 = rdW sd (pr + 8 * L) := hx5_f7.trans (by simp [rdW, MachineState.getMem, hmf6, hmf5, hmf4, hmf3, hmf2, hmf1, hmz6_eq])
    have hcs_f7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → f7.getReg r = z6.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf7 r hn.1).trans ((hrf6 r hn.1).trans ((hrf5 r hn.2).trans ((hrf4 r hn.1).trans ((hrf3 r hn.1).trans ((hrf2 r hn.1).trans ((hrf1 r).trans (hcs_z6 r hr h1)))))))
    have r_fpre := (((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rf6).thenDo rf7
    by_cases hneg_r : getS sd pr (L + 1) < 0
    · have hslt_t : (rdW sd (pr + 8 * L)).slt 0#64 = true := top_word_slt_zero_iff.mpr hneg_r
      obtain ⟨f8, rf8, hpcf8, hmf8, hrf8⟩ := step_br_ex (regions := regions) (s := f7) (idx := 495) (target := 509) (by omega) hpcf7 dec_495 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [htop_val, getReg_x0, hslt_t, ite_eq_left rfl, hpcf7]
            rw [show (56 : BitVec 13) = BitVec.ofNat 13 56 from rfl]
            exact congrArg f7.setPC (pc_branch_fwd (idx := 495) (target := 509) (off := 56) (by decide) (by decide)))
      obtain ⟨f9, rf9, hpcf9, hmf9, hx1_f9, hrf9⟩ := step_ld_ex (regions := regions) (s := f8) (idx := 509) (addr := sb + 56) (by omega) hpcf8 dec_509 (by rw [(hrf8 .x21).trans ((hcs_f7 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)]) hs56r.1 hs56r.2.1 hs56r.2.2 (by decide)
      have hra_f9 : f9.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_f9.trans (by simp [rdW, MachineState.getMem, hmf8, hmf7_eq]; exact hsd_56)
      obtain ⟨f10, rf10, hpcf10, hmf10, hrf10⟩ := step_ret_ex (regions := regions) (s := f9) (idx := 510) (target := ret) (by omega) hpcf9 dec_510 hra_f9 hret
      have hmf10_eq : f10.mem = sd.mem := hmf10.trans (hmf9.trans (hmf8.trans hmf7_eq))
      have hq_eq : getS f10 pq (2 * L) = getS sd pq (2 * L) := getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmf10_eq]
      refine ⟨f10, (GuardedRunsLe.of_exact (r_fpre.thenDo ((rf8.thenDo rf9).thenDo rf10))).mono (by omega) (by simp only [instructionCycles]; omega), hpcf10,
        fun r hr h1 => (hrf10 r).trans ((hrf9 r h1).trans ((hrf8 r).trans (hcs_f7 r hr h1))),
        (hrf10 .x1).trans hra_f9,
        MemExcept.of_mem_eq hmf10_eq _, by rw [hq_eq]; linarith [(abs_lt.mp hrem_sd).1], by rw [hq_eq]; linarith⟩
    · have hpos_r : 0 < getS sd pr (L + 1) := by omega
      have hslt_f : (rdW sd (pr + 8 * L)).slt 0#64 = false := by
        cases hb : (rdW sd (pr + 8 * L)).slt 0#64
        · rfl
        · exact (hneg_r (top_word_slt_zero_iff.mp hb)).elim
      obtain ⟨f8, rf8, hpcf8, hmf8, hrf8⟩ := step_br_ex (regions := regions) (s := f7) (idx := 495) (target := 496) (by omega) hpcf7 dec_495 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [htop_val, getReg_x0, hslt_f]; simp [hpcf7])
      obtain ⟨f9, rf9, hpcf9, hmf9, hx5_f9, hrf9⟩ := step_ld_ex (regions := regions) (s := f8) (idx := 496) (addr := sb + 248) (by omega) hpcf8 dec_496 (by rw [(hrf8 .x21).trans ((hcs_f7 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (off := 248) (by decide)]) hs248r.1 hs248r.2.1 hs248r.2.2 (by decide)
      obtain ⟨f10, rf10, hpcf10, hmf10, hx6_f10, hrf10⟩ := step_alu_ex (regions := regions) (s := f9) (idx := 497) (rd := .x6) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcf9 dec_497 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf9 .x9 (by decide)).trans ((hrf8 .x9).trans ((hcs_f7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)), bv64_slli1 (by omega)]) (by decide)
      obtain ⟨f11, rf11, hpcf11, hmf11, hx7_f11, hrf11⟩ := step_alu_ex (regions := regions) (s := f10) (idx := 498) (rd := .x7) (val := BitVec.ofNat 64 1) (by omega) hpcf10 dec_498 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
      obtain ⟨f12, rf12, hpcf12, hmf12, hx28_f12, hrf12⟩ := step_alu_ex (regions := regions) (s := f11) (idx := 499) (rd := .x28) (val := BitVec.ofNat 64 0) (by omega) hpcf11 dec_499 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
      have hm12_sd : f12.mem = sd.mem := hmf12.trans (hmf11.trans (hmf10.trans (hmf9.trans (hmf8.trans hmf7_eq))))
      obtain ⟨fi, rfi, hpcfi, hregfi, hmemfi, hsumfi⟩ :=
        inc_loop hpq (by omega) (by omega) (lp := 500) (idxEnd := 509) (by omega) 36 (by decide) (by decide) 2097120 (by decide) (by decide) (by decide)
          dec_500 dec_501 dec_502 dec_503 dec_504 dec_505 dec_506 dec_507 dec_508
          (2 * L) 0 1 f12 f12 (by omega) (by omega) hpcf12
          ((hrf12 .x5 (by decide)).trans ((hrf11 .x5 (by decide)).trans ((hrf10 .x5 (by decide)).trans (hx5_f9.trans (by simp [rdW, MachineState.getMem, hmf8, hmf7_eq]; exact hsd_248)))))
          ((hrf12 .x6 (by decide)).trans ((hrf11 .x6 (by decide)).trans hx6_f10))
          ((hrf12 .x7 (by decide)).trans hx7_f11) hx28_f12 (fun _ _ _ => rfl) (by simp [getU])
      have hq_inc : getS fi pq (2 * L) = getS sd pq (2 * L) + 1 := by
        have hsum_sd : ∃ cf ≤ 1, getU fi pq (2 * L) + cf * 2 ^ (64 * (2 * L)) = getU sd pq (2 * L) + 1 := by
          rw [show getU f12 pq (2 * L) = getU sd pq (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm12_sd]] at hsumfi
          exact hsumfi
        exact getS_inc_eq (by omega) hsum_sd (by omega)
      have hcs_fi : ∀ r, IsCalleeSaved r → r ≠ .x1 → fi.getReg r = z6.getReg r := fun r hr h1 => by
        have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hregfi r hn.2.2.1 hn.2.2.2 (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hrf12 r hn.2.2.2).trans ((hrf11 r hn.2.2.1).trans ((hrf10 r hn.2.1).trans ((hrf9 r hn.1).trans ((hrf8 r).trans (hcs_f7 r hr h1))))))
      obtain ⟨fe1, rfe1, hpcfe1, hmfe1, hx1_fe1, hrfe1⟩ := step_ld_ex (regions := regions) (s := fi) (idx := 509) (addr := sb + 56) (by omega) hpcfi dec_509 (by rw [(hcs_fi .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)]) hs56r.1 hs56r.2.1 hs56r.2.2 (by decide)
      have hra_fe1 : fe1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
        hx1_fe1.trans ((hmemfi.rdW_eq (by omega) (by rcases hqh with h|h <;> omega)).trans (by simp [rdW, MachineState.getMem, hm12_sd]; exact hsd_56))
      obtain ⟨fe2, rfe2, hpcfe2, hmfe2, hrfe2⟩ := step_ret_ex (regions := regions) (s := fe1) (idx := 510) (target := ret) (by omega) hpcfe1 dec_510 hra_fe1 hret
      have hq_fe2 : getS fe2 pq (2 * L) = getS sd pq (2 * L) + 1 := by
        rw [show getS fe2 pq (2 * L) = getS fi pq (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmfe2, hmfe1]]; exact hq_inc
      have hmem_fe2 : MemExcept sd fe2 (fun a => InRange a pq (pq + 16 * L)) :=
        (MemExcept.of_mem_eq hm12_sd _).trans ((MemExcept.of_memOnlyIn hmemfi fun a h1 h2 => ⟨h1, by omega⟩).trans (MemExcept.of_mem_eq (hmfe2.trans hmfe1) _))
      refine ⟨fe2, ((GuardedRunsLe.of_exact (r_fpre.thenDo ((((rf8.thenDo rf9).thenDo rf10).thenDo rf11).thenDo rf12))).thenDo (rfi.thenDo (GuardedRunsLe.of_exact (rfe1.thenDo rfe2)))).mono (by omega) (by simp only [instructionCycles]; omega),
        hpcfe2, fun r hr h1 => (hrfe2 r).trans ((hrfe1 r h1).trans (hcs_fi r hr h1)),
        (hrfe2 .x1).trans hra_fe1,
        hmem_fe2, by rw [hq_fe2]; linarith, by rw [hq_fe2]; linarith [(abs_lt.mp hrem_sd).2]⟩

/-- `bi_cdiv_pos` (475..510): exact `ceil(pa[2L] / pb[L])` for `pb > 0`. -/
theorem run_bi_cdiv_pos {regions : MemoryRegions} {s : State} {pq pa pb L sb tb ret : Nat}
    (hpq : BufOk regions pq (2 * L) true) (hpa : BufOk regions pa (2 * L) false) (hpb : BufOk regions pb L false)
    (hrr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true)
    (hsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hqr : pq + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 6 * (8 * L) + 8 * (L + 1) ≤ pq)
    (hqa : pq + 16 * L ≤ pa ∨ pa + 16 * L ≤ pq)
    (hqb : pq + 16 * L ≤ pb ∨ pb + 8 * L ≤ pq)
    (hra_d : tb + 6 * (8 * L) + 8 * (L + 1) ≤ pa ∨ pa + 16 * L ≤ tb + 6 * (8 * L))
    (hrb_d : tb + 6 * (8 * L) + 8 * (L + 1) ≤ pb ∨ pb + 8 * L ≤ tb + 6 * (8 * L))
    (hsc_q : tb + 11 * (8 * L) + 16 * L ≤ pq ∨ pq + 16 * L ≤ tb + 11 * (8 * L))
    (hsc_r : tb + 11 * (8 * L) + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 6 * (8 * L) + 8 * (L + 1) ≤ tb + 11 * (8 * L))
    (hsc_a : tb + 11 * (8 * L) + 16 * L ≤ pa ∨ pa + 16 * L ≤ tb + 11 * (8 * L))
    (hsc_b : tb + 11 * (8 * L) + 16 * L ≤ pb ∨ pb + 8 * L ≤ tb + 11 * (8 * L))
    (hqh : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hrh : tb + 6 * (8 * L) + 8 * (L + 1) ≤ sb ∨ sb + 256 ≤ tb + 6 * (8 * L))
    (hah : pa + 16 * L ≤ sb ∨ sb + 256 ≤ pa)
    (hbh : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hsch : tb + 11 * (8 * L) + 16 * L ≤ sb ∨ sb + 256 ≤ tb + 11 * (8 * L))
    (hbpos : 0 < getS s pb L)
    (ha_lo : -(2 ^ (64 * (2 * L) - 1) : Int) < getS s pa (2 * L))
    (ha_hi : getS s pa (2 * L) < 2 ^ (64 * (2 * L) - 1) - 1)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_cdiv_pos))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pq)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ s' : State, GuardedRunsLe regions s s'
        (175 + 180 * L + 128 * L * (76 + 40 * L)) (175 + 180 * L + 128 * L * (76 + 40 * L)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (CdivMod pq L sb tb) ∧
      getS s pb L * (getS s' pq (2 * L) - 1) < getS s pa (2 * L) ∧
      getS s pa (2 * L) ≤ getS s pb L * getS s' pq (2 * L) := by
  let pr := tb + 6 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hrr_lt := hrr.lt_pow64; have hpq_lt := hpq.lt_pow64
  have hs56r := hhdr.toRead.word (show 7 < 32 by decide)
  have hs248r := hhdr.toRead.word (show 31 < 32 by decide)
  have hs56 := hhdr.word (show 7 < 32 by decide)
  have hs248 := hhdr.word (show 31 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 475) (addr := sb + 56) (by omega) hpc dec_475 (by rw [hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)]) hs56.1 hs56.2.1 hs56.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 476) (addr := sb + 248) (by omega) hpc1 dec_476 (by rw [(hr1 .x21).trans hx21, show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (off := 248) (by decide)]) hs248.1 hs248.2.1 hs248.2.2
  obtain ⟨s3, r3, hpc3, hm3, hx13_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 477) (rd := .x13) (val := BitVec.ofNat 64 pb) (by omega) hpc2 dec_477 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr2 .x12).trans ((hr1 .x12).trans hx12), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 478) (rd := .x12) (val := BitVec.ofNat 64 pa) (by omega) hpc3 dec_478 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((hr1 .x11).trans hx11)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 479) (rd := .x11) (val := 6#64) (by omega) hpc4 dec_479 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 6 : BitVec 64) = 6#64 by decide]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 480) (rd := .x11) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpc5 dec_480 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_5, (hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18).trans hx18))))]; exact congrArg (fun v => (s5.setReg .x11 v).setPC (s5.pc + 4)) (BitVec.ofNat_mul 6 (8 * L)).symm) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 481) (rd := .x11) (val := BitVec.ofNat 64 pr) (by omega) hpc6 dec_481 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22).trans hx22))))), hx11_6, bv64_add]) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7) (idx := 482) (target := lbl_bi_sdiv_pos) (by omega) hpc7 dec_482 (pc_jal_bwd (off := 2096936) (by decide) (by decide) (by omega) (by simp [lbl_bi_sdiv_pos])) (by decide)
  have hm8_2 : s8.mem = s2.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3))))
  have hmem_s8 : MemExcept s s8 (fun a => a = sb + 56 ∨ a = sb + 248) := fun a ha hn => by
    simp only [rdW, MachineState.getMem, hm8_2]
    exact (hfr2 a ha (by omega)).trans (hfr1 a ha (by omega))
  have hs8_56 : rdW s8 (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [show rdW s8 (sb + 56) = rdW s2 (sb + 56) by simp [rdW, MachineState.getMem, hm8_2], hfr2 (sb + 56) (by omega) (by omega), hwr1]; exact hra
  have hs8_248 : rdW s8 (sb + 248) = BitVec.ofNat 64 pq := by simp [rdW, MachineState.getMem, hm8_2]; exact hwr2.trans ((hr1 .x10).trans hx10)
  have hpa_s8 : getS s8 pa (2 * L) = getS s pa (2 * L) := hmem_s8.getS_eq hpa.lt_pow64 fun j hj => by rcases hah with h|h <;> omega
  have hpb_s8 : getS s8 pb L = getS s pb L := hmem_s8.getS_eq hpb.lt_pow64 fun j hj => by rcases hbh with h|h <;> omega
  have hcs_s8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s8.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 r h1).trans ((hr7 r hn.1).trans ((hr6 r hn.1).trans ((hr5 r hn.1).trans ((hr4 r hn.2.1).trans ((hr3 r hn.2.2).trans ((hr2 r).trans (hr1 r)))))))
  obtain ⟨sd, rsd, hpcsd, hcssd, hmemsd, hdiv_sd, hrem_sd, hpos_sd, hneg_sd⟩ :=
    run_bi_sdiv_pos hpq hrr hpa hpb hsc hhdr hLpos hL (by omega) hqr hqa hqb hra_d hrb_d hsc_q hsc_r hsc_a hsc_b hqh hrh hah hbh hsch
      (by rw [hpb_s8]; exact hbpos) (by rw [hpa_s8]; exact ha_lo) hpc8 hx1_8
      ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((hr1 .x10).trans hx10))))))))
      ((hr8 .x11 (by decide)).trans hx11_7)
      ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4))))
      ((hr8 .x13 (by decide)).trans ((hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans ((hr4 .x13 (by decide)).trans hx13_3)))))
      ((hcs_s8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_s8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_s8 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_s8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
  simp only [hpa_s8, hpb_s8] at hdiv_sd hrem_sd hpos_sd hneg_sd
  have hsd_56 : rdW sd (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hmemsd (sb + 56) (by omega) (by simp only [SdivMod, SdivHdr, InRange]; push Not; refine ⟨by rcases hqh with h|h <;> omega, by rcases hrh with h|h <;> omega, ⟨by omega, by omega, by omega⟩, by rcases hsch with h|h <;> omega⟩)).trans hs8_56
  have hsd_248 : rdW sd (sb + 248) = BitVec.ofNat 64 pq :=
    (hmemsd (sb + 248) (by omega) (by simp only [SdivMod, SdivHdr, InRange]; push Not; refine ⟨by rcases hqh with h|h <;> omega, by rcases hrh with h|h <;> omega, ⟨by omega, by omega, by omega⟩, by rcases hsch with h|h <;> omega⟩)).trans hs8_248
  have hmem_sd_s : MemExcept s sd (CdivMod pq L sb tb) :=
    (hmem_s8.mono fun a ha => by simp only [CdivMod]; rcases ha with h|h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))).trans
      (hmemsd.mono fun a ha => by
        simp only [SdivMod, CdivMod, InRange] at ha ⊢
        rcases ha with h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hcs_sd : ∀ r, IsCalleeSaved r → r ≠ .x1 → sd.getReg r = s.getReg r := fun r hr h1 => (hcssd r hr).trans (hcs_s8 r hr h1)
  have h21_sd : sd.getReg .x21 = BitVec.ofNat 64 sb := (hcs_sd .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_sd : sd.getReg .x22 = BitVec.ofNat 64 tb := (hcs_sd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_sd : sd.getReg .x18 = BitVec.ofNat 64 (8 * L) := (hcs_sd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_sd : sd.getReg .x9 = BitVec.ofNat 64 L := (hcs_sd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  -- 483..487 bi_is_zero(T_R, L)
  obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := sd) (idx := 483) (rd := .x10) (val := 6#64) (by omega) hpcsd dec_483 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 6 : BitVec 64) = 6#64 by decide]) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 484) (rd := .x10) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpcz1 dec_484 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans h18_sd]; exact congrArg (fun v => (z1.setReg .x10 v).setPC (z1.pc + 4)) (BitVec.ofNat_mul 6 (8 * L)).symm) (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 485) (rd := .x10) (val := BitVec.ofNat 64 pr) (by omega) hpcz2 dec_485 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans h22_sd), hx10_z2, bv64_add]) (by decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 486) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz3 dec_486 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans h9_sd)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 487) (target := lbl_bi_is_zero) (by omega) hpcz4 dec_487 (pc_jal_bwd (off := 2095880) (by decide) (by decide) (by omega) (by simp [lbl_bi_is_zero])) (by decide)
  have hmz5_eq : z5.mem = sd.mem := hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))
  obtain ⟨z6, rz6, hpcz6, hmz6, hregz6, hx10_z6⟩ :=
    run_bi_is_zero (hrr.toRead.sub (off := 0) (by omega)) (by omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans hx11_z4)
  have hmz6_eq : z6.mem = sd.mem := hmz6.trans hmz5_eq
  have hr_L_iff : getU sd pr L = 0 ↔ getS sd pr (L + 1) = 0 := by
    have hlt_r : |getS sd pr (L + 1)| < (2 : Int) ^ (64 * L - 1) := by
      have hb_lt : getS s pb L < (2 : Int) ^ (64 * L - 1) := by
        unfold getS; dsimp only
        by_cases h : getU s pb L < 2 ^ (64 * L - 1)
        · rw [ite_eq_left h]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr h)
        · rw [ite_eq_right h]
          have hlt_u : (getU s pb L : Int) < (2 : Int) ^ (64 * L) := by
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr (getU_lt s pb L))
          have hp_b : (2 : Int) ^ (64 * L) = 2 * (2 : Int) ^ (64 * L - 1) := by
            have hs : 64 * L = (64 * L - 1) + 1 := by omega
            calc (2 : Int) ^ (64 * L) = (2 : Int) ^ ((64 * L - 1) + 1) := by rw [← hs]
              _ = (2 : Int) ^ (64 * L - 1) * 2 := pow_succ _ _
              _ = 2 * (2 : Int) ^ (64 * L - 1) := mul_comm _ _
          simp only [Nat.cast_pow, Nat.cast_ofNat]; omega
      linarith
    have hpw : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hsp := getU_split_top sd pr (L + 1) (Nat.succ_pos L); rw [show L + 1 - 1 = L by omega] at hsp
    have hu_lt := getU_lt sd pr L
    have hw_lt := (rdW sd (pr + 8 * L)).isLt
    have hpos_pow : 0 < 2 ^ (64 * L) := by positivity
    have hlo_pow : 2 ^ (64 * L - 1) ≤ 2 ^ (64 * L) := Nat.pow_le_pow_right (by omega) (by omega)
    constructor
    · intro hz
      rw [hz, Nat.add_zero] at hsp
      by_cases ht : (rdW sd (pr + 8 * L)).toNat = 0
      · unfold getS; dsimp only; rw [hsp, ht, Nat.zero_mul, ite_eq_left (by positivity)]; simp
      · have hge1 : 2 ^ (64 * L) ≤ getU sd pr (L + 1) := by
          rw [hsp, Nat.zero_add]; exact Nat.le_mul_of_pos_left _ (by omega)
        have hph : 2 ^ (64 * (L + 1) - 1) = 2 ^ 63 * 2 ^ (64 * L) := by rw [show 64 * (L + 1) - 1 = 63 + 64 * L by omega, Nat.pow_add]
        unfold getS at hlt_r ⊢; dsimp only at hlt_r ⊢
        by_cases hm : getU sd pr (L + 1) < 2 ^ (64 * (L + 1) - 1)
        · rw [ite_eq_left hm] at hlt_r
          have : (2 : Int) ^ (64 * L) ≤ (getU sd pr (L + 1) : Int) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := Int).mpr hge1)
          have : (2 : Int) ^ (64 * L - 1) ≤ (2 : Int) ^ (64 * L) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := Int).mpr hlo_pow)
          linarith [(abs_lt.mp hlt_r).2]
        · rw [ite_eq_right hm] at hlt_r ⊢
          have htop_max : (rdW sd (pr + 8 * L)).toNat = 2 ^ 64 - 1 := by
            by_contra hne
            have hle : (rdW sd (pr + 8 * L)).toNat + 2 ≤ 2 ^ 64 := by omega
            have hgap : getU sd pr (L + 1) + 2 ^ (64 * L) ≤ 2 ^ (64 * (L + 1)) := by
              rw [hsp, hpw]; nlinarith
            have hgap_z : (getU sd pr (L + 1) : Int) + (2 : Int) ^ (64 * L) ≤ (2 : Int) ^ (64 * (L + 1)) := by
              simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := Int).mpr hgap)
            have : (2 : Int) ^ (64 * L - 1) ≤ (2 : Int) ^ (64 * L) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := Int).mpr hlo_pow)
            simp only [Nat.cast_pow, Nat.cast_ofNat] at hlt_r
            linarith [(abs_lt.mp hlt_r).1]
          rw [hsp, htop_max, hpw] at hlt_r ⊢
          simp only [Nat.zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt_r ⊢
          have hdiff : ((2 ^ 64 - 1 : Nat) : Int) * (2 : Int) ^ (64 * L) - (2 : Int) ^ 64 * (2 : Int) ^ (64 * L) = -(2 : Int) ^ (64 * L) := by
            have h64 : ((2 ^ 64 - 1 : Nat) : Int) = (2 : Int) ^ 64 - 1 := by norm_num
            rw [h64]; ring
          have hle_z : (2 : Int) ^ (64 * L - 1) ≤ (2 : Int) ^ (64 * L) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := Int).mpr hlo_pow)
          linarith [(abs_lt.mp hlt_r).1]
    · intro h0
      have hU0 : getU sd pr (L + 1) = 0 := by
        unfold getS at h0; dsimp only at h0
        have hlt_u := getU_lt sd pr (L + 1)
        by_cases hm : getU sd pr (L + 1) < 2 ^ (64 * (L + 1) - 1)
        · rw [ite_eq_left hm] at h0; exact_mod_cast h0
        · rw [ite_eq_right hm] at h0; simp only [Nat.cast_pow, Nat.cast_ofNat] at h0
          have : (getU sd pr (L + 1) : Int) < (2 : Int) ^ (64 * (L + 1)) := by
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := Int).mpr hlt_u)
          omega
      rw [hU0] at hsp; nlinarith
  have hcs_z6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hregz6 r hn.1 hn.2.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans ((hrz1 r hn.2.1).trans (hcs_sd r hr h1))))))
  have hq_hi_ok : getS sd pq (2 * L) + 1 < 2 ^ (64 * (2 * L) - 1) := by
    by_cases hb1 : getS s pb L = 1
    · rw [hb1] at hrem_sd; have hr0 : getS sd (tb + 6 * (8 * L)) (L + 1) = 0 := by rw [abs_lt] at hrem_sd; omega
      rw [hb1, hr0] at hdiv_sd; omega
    · have hb2 : 2 ≤ getS s pb L := by omega
      have hM2 : (2 : Int) ≤ 2 ^ (64 * (2 * L) - 1) := by
        have h1e : 1 ≤ 64 * (2 * L) - 1 := by omega
        calc (2 : Int) = (2 : Int) ^ 1 := by simp
          _ ≤ (2 : Int) ^ (64 * (2 * L) - 1) := pow_le_pow_right₀ (by norm_num) h1e
      have h1 : getS s pb L * getS sd pq (2 * L) < 2 ^ (64 * (2 * L) - 1) + getS s pb L - 2 := by linarith [(abs_lt.mp hrem_sd).1]
      nlinarith
  have r_pre_z := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo (r6.thenDo (r7.thenDo r8))
  have r_z_pre := (((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5
  rw [Nat.mul_zero, Nat.add_zero, show getU z5 pr L = getU sd pr L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmz5_eq]] at hx10_z6
  have hx10_iff : z6.getReg .x10 = if getS sd pr (L + 1) = 0 then 1#64 else 0#64 := by
    rw [hx10_z6]
    by_cases hzr : getS sd pr (L + 1) = 0
    · rw [ite_eq_left (hr_L_iff.mpr hzr), ite_eq_left hzr]
    · rw [ite_eq_right (fun h => hzr (hr_L_iff.mp h)), ite_eq_right hzr]
  obtain ⟨sf, rsf, hpc_sf, hcs_sf0, hra_sf, hmem_sf, hlo_sf, hhi_sf⟩ :=
    cdiv_fin hpq hrr hhdr hLpos hL hret hqh hbpos hsd_56 hsd_248 hdiv_sd hrem_sd (by omega)
      hpcz6 hmz6_eq rfl
      ((hcs_z6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_z6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_z6 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_z6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      hx10_iff
  have hcs_sf : ∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r := fun r hr =>
    if h1 : r = .x1 then h1 ▸ hra_sf.trans hra.symm
    else (hcs_sf0 r hr h1).trans (hcs_z6 r hr h1)
  refine ⟨sf, ((GuardedRunsLe.of_exact r_pre_z).thenDo (rsd.thenDo ((GuardedRunsLe.of_exact r_z_pre).thenDo (rz6.thenDo rsf)))).mono
    (by omega) (by simp only [instructionCycles]; omega), hpc_sf, hcs_sf,
    hmem_sd_s.trans (hmem_sf.mono fun a ha => Or.inl ha), hlo_sf, hhi_sf⟩

/-- `bi_fdiv_pos` (511..541): exact `floor(pa[2L] / pb[L])` for `pb > 0`. -/
theorem run_bi_fdiv_pos {regions : MemoryRegions} {s : State} {pq pa pb L sb tb ret : Nat}
    (hpq : BufOk regions pq (2 * L) true) (hpa : BufOk regions pa (2 * L) false) (hpb : BufOk regions pb L false)
    (hrr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true)
    (hsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hqr : pq + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 6 * (8 * L) + 8 * (L + 1) ≤ pq)
    (hqa : pq + 16 * L ≤ pa ∨ pa + 16 * L ≤ pq)
    (hqb : pq + 16 * L ≤ pb ∨ pb + 8 * L ≤ pq)
    (hra_d : tb + 6 * (8 * L) + 8 * (L + 1) ≤ pa ∨ pa + 16 * L ≤ tb + 6 * (8 * L))
    (hrb_d : tb + 6 * (8 * L) + 8 * (L + 1) ≤ pb ∨ pb + 8 * L ≤ tb + 6 * (8 * L))
    (hsc_q : tb + 11 * (8 * L) + 16 * L ≤ pq ∨ pq + 16 * L ≤ tb + 11 * (8 * L))
    (hsc_r : tb + 11 * (8 * L) + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 6 * (8 * L) + 8 * (L + 1) ≤ tb + 11 * (8 * L))
    (hsc_a : tb + 11 * (8 * L) + 16 * L ≤ pa ∨ pa + 16 * L ≤ tb + 11 * (8 * L))
    (hsc_b : tb + 11 * (8 * L) + 16 * L ≤ pb ∨ pb + 8 * L ≤ tb + 11 * (8 * L))
    (hqh : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hrh : tb + 6 * (8 * L) + 8 * (L + 1) ≤ sb ∨ sb + 256 ≤ tb + 6 * (8 * L))
    (hah : pa + 16 * L ≤ sb ∨ sb + 256 ≤ pa)
    (hbh : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hsch : tb + 11 * (8 * L) + 16 * L ≤ sb ∨ sb + 256 ≤ tb + 11 * (8 * L))
    (hbpos : 0 < getS s pb L)
    (ha_lo : -(2 ^ (64 * (2 * L) - 1) : Int) + 1 < getS s pa (2 * L))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_fdiv_pos))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pq)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ s' : State, GuardedRunsLe regions s s'
        (175 + 170 * L + 128 * L * (76 + 40 * L)) (175 + 170 * L + 128 * L * (76 + 40 * L)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (CdivMod pq L sb tb) ∧
      getS s pb L * getS s' pq (2 * L) ≤ getS s pa (2 * L) ∧
      getS s pa (2 * L) < getS s pb L * (getS s' pq (2 * L) + 1) := by
  let pr := tb + 6 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hrr_lt := hrr.lt_pow64; have hpq_lt := hpq.lt_pow64
  have hs56r := hhdr.toRead.word (show 7 < 32 by decide)
  have hs248r := hhdr.toRead.word (show 31 < 32 by decide)
  have hs56 := hhdr.word (show 7 < 32 by decide)
  have hs248 := hhdr.word (show 31 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 511) (addr := sb + 56) (by omega) hpc dec_511 (by rw [hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)]) hs56.1 hs56.2.1 hs56.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 512) (addr := sb + 248) (by omega) hpc1 dec_512 (by rw [(hr1 .x21).trans hx21, show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (off := 248) (by decide)]) hs248.1 hs248.2.1 hs248.2.2
  obtain ⟨s3, r3, hpc3, hm3, hx13_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 513) (rd := .x13) (val := BitVec.ofNat 64 pb) (by omega) hpc2 dec_513 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr2 .x12).trans ((hr1 .x12).trans hx12), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 514) (rd := .x12) (val := BitVec.ofNat 64 pa) (by omega) hpc3 dec_514 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((hr1 .x11).trans hx11)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 515) (rd := .x11) (val := 6#64) (by omega) hpc4 dec_515 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 6 : BitVec 64) = 6#64 by decide]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 516) (rd := .x11) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpc5 dec_516 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_5, (hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18).trans hx18))))]; exact congrArg (fun v => (s5.setReg .x11 v).setPC (s5.pc + 4)) (BitVec.ofNat_mul 6 (8 * L)).symm) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 517) (rd := .x11) (val := BitVec.ofNat 64 pr) (by omega) hpc6 dec_517 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22).trans hx22))))), hx11_6, bv64_add]) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7) (idx := 518) (target := lbl_bi_sdiv_pos) (by omega) hpc7 dec_518 (pc_jal_bwd (off := 2096792) (by decide) (by decide) (by omega) (by simp [lbl_bi_sdiv_pos])) (by decide)
  have hm8_2 : s8.mem = s2.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3))))
  have hmem_s8 : MemExcept s s8 (fun a => a = sb + 56 ∨ a = sb + 248) := fun a ha hn => by
    simp only [rdW, MachineState.getMem, hm8_2]
    exact (hfr2 a ha (by omega)).trans (hfr1 a ha (by omega))
  have hs8_56 : rdW s8 (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [show rdW s8 (sb + 56) = rdW s2 (sb + 56) by simp [rdW, MachineState.getMem, hm8_2], hfr2 (sb + 56) (by omega) (by omega), hwr1]; exact hra
  have hs8_248 : rdW s8 (sb + 248) = BitVec.ofNat 64 pq := by simp [rdW, MachineState.getMem, hm8_2]; exact hwr2.trans ((hr1 .x10).trans hx10)
  have hpa_s8 : getS s8 pa (2 * L) = getS s pa (2 * L) := hmem_s8.getS_eq hpa.lt_pow64 fun j hj => by rcases hah with h|h <;> omega
  have hpb_s8 : getS s8 pb L = getS s pb L := hmem_s8.getS_eq hpb.lt_pow64 fun j hj => by rcases hbh with h|h <;> omega
  have hcs_s8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s8.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 r h1).trans ((hr7 r hn.1).trans ((hr6 r hn.1).trans ((hr5 r hn.1).trans ((hr4 r hn.2.1).trans ((hr3 r hn.2.2).trans ((hr2 r).trans (hr1 r)))))))
  obtain ⟨sd, rsd, hpcsd, hcssd, hmemsd, hdiv_sd, hrem_sd, hpos_sd, hneg_sd⟩ :=
    run_bi_sdiv_pos hpq hrr hpa hpb hsc hhdr hLpos hL (by omega) hqr hqa hqb hra_d hrb_d hsc_q hsc_r hsc_a hsc_b hqh hrh hah hbh hsch
      (by rw [hpb_s8]; exact hbpos) (by rw [hpa_s8]; omega) hpc8 hx1_8
      ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((hr1 .x10).trans hx10))))))))
      ((hr8 .x11 (by decide)).trans hx11_7)
      ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4))))
      ((hr8 .x13 (by decide)).trans ((hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans ((hr4 .x13 (by decide)).trans hx13_3)))))
      ((hcs_s8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_s8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_s8 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_s8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
  simp only [hpa_s8, hpb_s8] at hdiv_sd hrem_sd hpos_sd hneg_sd
  have hsd_56 : rdW sd (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hmemsd (sb + 56) (by omega) (by simp only [SdivMod, SdivHdr, InRange]; push Not; refine ⟨by rcases hqh with h|h <;> omega, by rcases hrh with h|h <;> omega, ⟨by omega, by omega, by omega⟩, by rcases hsch with h|h <;> omega⟩)).trans hs8_56
  have hsd_248 : rdW sd (sb + 248) = BitVec.ofNat 64 pq :=
    (hmemsd (sb + 248) (by omega) (by simp only [SdivMod, SdivHdr, InRange]; push Not; refine ⟨by rcases hqh with h|h <;> omega, by rcases hrh with h|h <;> omega, ⟨by omega, by omega, by omega⟩, by rcases hsch with h|h <;> omega⟩)).trans hs8_248
  have hmem_sd_s : MemExcept s sd (CdivMod pq L sb tb) :=
    (hmem_s8.mono fun a ha => by simp only [CdivMod]; rcases ha with h|h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))).trans
      (hmemsd.mono fun a ha => by
        simp only [SdivMod, CdivMod, InRange] at ha ⊢
        rcases ha with h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hcs_sd : ∀ r, IsCalleeSaved r → r ≠ .x1 → sd.getReg r = s.getReg r := fun r hr h1 => (hcssd r hr).trans (hcs_s8 r hr h1)
  have h21_sd : sd.getReg .x21 = BitVec.ofNat 64 sb := (hcs_sd .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_sd : sd.getReg .x22 = BitVec.ofNat 64 tb := (hcs_sd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_sd : sd.getReg .x18 = BitVec.ofNat 64 (8 * L) := (hcs_sd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_sd : sd.getReg .x9 = BitVec.ofNat 64 L := (hcs_sd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have hq_lo_ok : -(2 ^ (64 * (2 * L) - 1) : Int) ≤ getS sd pq (2 * L) - 1 := by
    by_cases hb1 : getS s pb L = 1
    · rw [hb1] at hrem_sd; have hr0 : getS sd (tb + 6 * (8 * L)) (L + 1) = 0 := by rw [abs_lt] at hrem_sd; omega
      rw [hb1, hr0] at hdiv_sd; omega
    · have hb2 : 2 ≤ getS s pb L := by omega
      have hM2 : (2 : Int) ≤ 2 ^ (64 * (2 * L) - 1) := by
        have h1e : 1 ≤ 64 * (2 * L) - 1 := by omega
        calc (2 : Int) = (2 : Int) ^ 1 := by simp
          _ ≤ (2 : Int) ^ (64 * (2 * L) - 1) := pow_le_pow_right₀ (by norm_num) h1e
      have h1 : -(2 ^ (64 * (2 * L) - 1) : Int) + 1 - getS s pb L < getS s pb L * getS sd pq (2 * L) := by linarith [(abs_lt.mp hrem_sd).2]
      nlinarith
  -- 519..524 load T_R[L]
  obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := step_alu_ex (regions := regions) (s := sd) (idx := 519) (rd := .x5) (val := 6#64) (by omega) hpcsd dec_519 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 6 : BitVec 64) = 6#64 by decide]) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 520) (rd := .x5) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpcf1 dec_520 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_f1, (hrf1 .x18 (by decide)).trans h18_sd]; exact congrArg (fun v => (f1.setReg .x5 v).setPC (f1.pc + 4)) (BitVec.ofNat_mul 6 (8 * L)).symm) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx5_f3, hrf3⟩ := step_alu_ex (regions := regions) (s := f2) (idx := 521) (rd := .x5) (val := BitVec.ofNat 64 pr) (by omega) hpcf2 dec_521 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf2 .x22 (by decide)).trans ((hrf1 .x22 (by decide)).trans h22_sd), hx5_f2, bv64_add]) (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx6_f4, hrf4⟩ := step_alu_ex (regions := regions) (s := f3) (idx := 522) (rd := .x6) (val := BitVec.ofNat 64 (8 * L)) (by omega) hpcf3 dec_522 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf3 .x9 (by decide)).trans ((hrf2 .x9 (by decide)).trans ((hrf1 .x9 (by decide)).trans h9_sd)), slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx5_f5, hrf5⟩ := step_alu_ex (regions := regions) (s := f4) (idx := 523) (rd := .x5) (val := BitVec.ofNat 64 (pr + 8 * L)) (by omega) hpcf4 dec_523 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf4 .x5 (by decide)).trans hx5_f3, hx6_f4, bv64_add]) (by decide)
  have hrtop_p := hrr.toRead.word (show L < L + 1 by omega)
  obtain ⟨f6, rf6, hpcf6, hmf6, hx5_f6, hrf6⟩ := step_ld_ex (regions := regions) (s := f5) (idx := 524) (addr := pr + 8 * L) (by omega) hpcf5 dec_524 (by rw [hx5_f5, sext12_zero, BitVec.add_zero]) hrtop_p.1 hrtop_p.2.1 hrtop_p.2.2 (by decide)
  have hmf6_eq : f6.mem = sd.mem := hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1))))
  have htop_val : f6.getReg .x5 = rdW sd (pr + 8 * L) := hx5_f6.trans (by simp [rdW, MachineState.getMem, hmf5, hmf4, hmf3, hmf2, hmf1])
  have hcs_f6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → f6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrf6 r hn.1).trans ((hrf5 r hn.1).trans ((hrf4 r hn.2).trans ((hrf3 r hn.1).trans ((hrf2 r hn.1).trans ((hrf1 r hn.1).trans (hcs_sd r hr h1))))))
  have r_pre_f := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo (r6.thenDo (r7.thenDo r8))
  have r_fpre := ((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rf6
  have h_fin : ∃ sf : State, GuardedRunsLe regions f6 sf (10 + 20 * L) (12 + 20 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept sd sf (fun a => InRange a pq (pq + 16 * L)) ∧
      getS s pb L * getS sf pq (2 * L) ≤ getS s pa (2 * L) ∧
      getS s pa (2 * L) < getS s pb L * (getS sf pq (2 * L) + 1) := by
    by_cases hneg_r : getS sd pr (L + 1) < 0
    · have hslt_t : (rdW sd (pr + 8 * L)).slt 0#64 = true := top_word_slt_zero_iff.mpr hneg_r
      obtain ⟨f7, rf7, hpcf7, hmf7, hrf7⟩ := step_br_ex (regions := regions) (s := f6) (idx := 525) (target := 526) (by omega) hpcf6 dec_525 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [htop_val, getReg_x0, hslt_t]; simp [hpcf6])
      obtain ⟨f8, rf8, hpcf8, hmf8, hx5_f8, hrf8⟩ := step_ld_ex (regions := regions) (s := f7) (idx := 526) (addr := sb + 248) (by omega) hpcf7 dec_526 (by rw [(hrf7 .x21).trans ((hcs_f6 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (off := 248) (by decide)]) hs248r.1 hs248r.2.1 hs248r.2.2 (by decide)
      obtain ⟨f9, rf9, hpcf9, hmf9, hx6_f9, hrf9⟩ := step_alu_ex (regions := regions) (s := f8) (idx := 527) (rd := .x6) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcf8 dec_527 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf8 .x9 (by decide)).trans ((hrf7 .x9).trans ((hcs_f6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)), bv64_slli1 (by omega)]) (by decide)
      obtain ⟨f10, rf10, hpcf10, hmf10, hx7_f10, hrf10⟩ := step_alu_ex (regions := regions) (s := f9) (idx := 528) (rd := .x7) (val := BitVec.ofNat 64 1) (by omega) hpcf9 dec_528 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
      obtain ⟨f11, rf11, hpcf11, hmf11, hx28_f11, hrf11⟩ := step_alu_ex (regions := regions) (s := f10) (idx := 529) (rd := .x28) (val := BitVec.ofNat 64 0) (by omega) hpcf10 dec_529 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
      have hm11_sd : f11.mem = sd.mem := hmf11.trans (hmf10.trans (hmf9.trans (hmf8.trans (hmf7.trans hmf6_eq))))
      obtain ⟨fd, rfd, hpcfd, hregfd, hmemfd, hsumfd⟩ :=
        dec_loop hpq (by omega) (lp := 530) (idxEnd := 540) (by omega) 40 (by decide) (by decide) 2097116 (by decide) (by decide) (by decide)
          dec_530 dec_531 dec_532 dec_533 dec_534 dec_535 dec_536 dec_537 dec_538 dec_539
          (2 * L) 0 1 f11 f11 (by omega) (by omega) hpcf11
          ((hrf11 .x5 (by decide)).trans ((hrf10 .x5 (by decide)).trans ((hrf9 .x5 (by decide)).trans (hx5_f8.trans (by simp [rdW, MachineState.getMem, hmf7, hmf6_eq]; exact hsd_248)))))
          ((hrf11 .x6 (by decide)).trans ((hrf10 .x6 (by decide)).trans hx6_f9))
          ((hrf11 .x7 (by decide)).trans hx7_f10) hx28_f11 (fun _ _ _ => rfl) (by simp [getU])
      have hq_dec : getS fd pq (2 * L) = getS sd pq (2 * L) - 1 := by
        have hsum_sd : ∃ bwf ≤ 1, getU fd pq (2 * L) + 1 = getU sd pq (2 * L) + bwf * 2 ^ (64 * (2 * L)) := by
          rw [show getU f11 pq (2 * L) = getU sd pq (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm11_sd]] at hsumfd
          exact hsumfd
        exact getS_dec_eq (by omega) hsum_sd hq_lo_ok
      have hcs_fd : ∀ r, IsCalleeSaved r → r ≠ .x1 → fd.getReg r = s.getReg r := fun r hr h1 => by
        have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hregfd r hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2).trans
          ((hrf11 r hn.2.2.2.1).trans ((hrf10 r hn.2.2.1).trans ((hrf9 r hn.2.1).trans ((hrf8 r hn.1).trans ((hrf7 r).trans (hcs_f6 r hr h1))))))
      obtain ⟨fe1, rfe1, hpcfe1, hmfe1, hx1_fe1, hrfe1⟩ := step_ld_ex (regions := regions) (s := fd) (idx := 540) (addr := sb + 56) (by omega) hpcfd dec_540 (by rw [(hcs_fd .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)]) hs56r.1 hs56r.2.1 hs56r.2.2 (by decide)
      have hra_fe1 : fe1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
        hx1_fe1.trans ((hmemfd.rdW_eq (by omega) (by rcases hqh with h|h <;> omega)).trans (by simp [rdW, MachineState.getMem, hm11_sd]; exact hsd_56))
      obtain ⟨fe2, rfe2, hpcfe2, hmfe2, hrfe2⟩ := step_ret_ex (regions := regions) (s := fe1) (idx := 541) (target := ret) (by omega) hpcfe1 dec_541 hra_fe1 hret
      have hq_fe2 : getS fe2 pq (2 * L) = getS sd pq (2 * L) - 1 := by
        rw [show getS fe2 pq (2 * L) = getS fd pq (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmfe2, hmfe1]]; exact hq_dec
      have hmem_fe2 : MemExcept sd fe2 (fun a => InRange a pq (pq + 16 * L)) :=
        (MemExcept.of_mem_eq hm11_sd _).trans ((MemExcept.of_memOnlyIn hmemfd fun a h1 h2 => ⟨h1, by omega⟩).trans (MemExcept.of_mem_eq (hmfe2.trans hmfe1) _))
      refine ⟨fe2, ((GuardedRunsLe.of_exact ((((rf7.thenDo rf8).thenDo rf9).thenDo rf10).thenDo rf11)).thenDo (rfd.thenDo (GuardedRunsLe.of_exact (rfe1.thenDo rfe2)))).mono (by omega) (by simp only [instructionCycles]; omega),
        hpcfe2, fun r hr => if h1 : r = .x1 then h1 ▸ (hrfe2 .x1).trans (hra_fe1.trans hra.symm) else (hrfe2 r).trans ((hrfe1 r h1).trans (hcs_fd r hr h1)),
        hmem_fe2, by rw [hq_fe2]; linarith [(abs_lt.mp hrem_sd).1], by rw [hq_fe2]; linarith⟩
    · have hnn_r : 0 ≤ getS sd pr (L + 1) := by omega
      have hslt_f : (rdW sd (pr + 8 * L)).slt 0#64 = false := by
        cases hb : (rdW sd (pr + 8 * L)).slt 0#64
        · rfl
        · exact (hneg_r (top_word_slt_zero_iff.mp hb)).elim
      obtain ⟨f7, rf7, hpcf7, hmf7, hrf7⟩ := step_br_ex (regions := regions) (s := f6) (idx := 525) (target := 540) (by omega) hpcf6 dec_525 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [htop_val, getReg_x0, hslt_f]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpcf6]
            rw [show (60 : BitVec 13) = BitVec.ofNat 13 60 from rfl]
            exact congrArg f6.setPC (pc_branch_fwd (idx := 525) (target := 540) (off := 60) (by decide) (by decide)))
      obtain ⟨f8, rf8, hpcf8, hmf8, hx1_f8, hrf8⟩ := step_ld_ex (regions := regions) (s := f7) (idx := 540) (addr := sb + 56) (by omega) hpcf7 dec_540 (by rw [(hrf7 .x21).trans ((hcs_f6 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)]) hs56r.1 hs56r.2.1 hs56r.2.2 (by decide)
      have hra_f8 : f8.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_f8.trans (by simp [rdW, MachineState.getMem, hmf7, hmf6_eq]; exact hsd_56)
      obtain ⟨f9, rf9, hpcf9, hmf9, hrf9⟩ := step_ret_ex (regions := regions) (s := f8) (idx := 541) (target := ret) (by omega) hpcf8 dec_541 hra_f8 hret
      have hmf9_eq : f9.mem = sd.mem := hmf9.trans (hmf8.trans (hmf7.trans hmf6_eq))
      have hq_eq : getS f9 pq (2 * L) = getS sd pq (2 * L) := getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmf9_eq]
      refine ⟨f9, (GuardedRunsLe.of_exact ((rf7.thenDo rf8).thenDo rf9)).mono (by omega) (by omega), hpcf9,
        fun r hr => if h1 : r = .x1 then h1 ▸ (hrf9 .x1).trans (hra_f8.trans hra.symm) else (hrf9 r).trans ((hrf8 r h1).trans ((hrf7 r).trans (hcs_f6 r hr h1))),
        MemExcept.of_mem_eq hmf9_eq _, by rw [hq_eq]; linarith, by rw [hq_eq]; linarith [(abs_lt.mp hrem_sd).2]⟩
  obtain ⟨sf, rsf, hpc_sf, hcs_sf, hmem_sf, hlo_sf, hhi_sf⟩ := h_fin
  refine ⟨sf, ((GuardedRunsLe.of_exact r_pre_f).thenDo (rsd.thenDo ((GuardedRunsLe.of_exact r_fpre).thenDo rsf))).mono
    (by omega) (by simp only [instructionCycles]; omega), hpc_sf, hcs_sf,
    hmem_sd_s.trans (hmem_sf.mono fun a ha => Or.inl ha), hlo_sf, hhi_sf⟩

end HermiteSVP.Gen

end _mod_Submission_BigIntOps2

section _mod_Submission_BigIntOps3

/-!
# Verified Rounding Division & Integer Square Root (`bi_round_div`, `bi_isqrt`)

Universal in `L`:
- `sx_loop` (shared by `rd_sx`, `en_sx1`, `en_sx2`): sign-extend `ptr[L..2L-1]`.
- `shl1_loop` (shared by `rd_p2`, `rd_n2`): shift-left `src[0..L-1]` by 1 into `dst[0..L-1]` + carry.
- `run_bi_isqrt` (698..756): exact `Nat.sqrt (getU s px (2 * L))` into `pr[0..L-1]`.
- `run_bi_round_div` (542..697): exact `floor((2 * num + den) / (2 * den))` into `pq[0..2L-1]`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Sign-extension loop (`ptr[i..2L-1] := fill`). Shared by `rd_sx` (562), `en_sx1`, `en_sx2`. -/
theorem sx_loop {regions : MemoryRegions} {ptr N lp idxEnd : Nat} {fill : BitVec 64}
    (hbuf : BufOk regions ptr N true) (hN : N < 2 ^ 60)
    (hlp_lt : lp + 16 < 2 ^ 40) (hoff : Nat) (hoff_lt : hoff < 4096)
    (hend_eq : 4096 + 4 * lp + hoff = 4096 + 4 * idxEnd)
    (hb_off : Nat) (hb_lo : 1048576 ≤ hb_off) (hb_hi : hb_off < 2097152)
    (hbe_fix : 4096 + 4 * lp + (2097152 - hb_off) = 4096 + 4 * (lp + 5))
    (hd0 : (image.code[lp]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (BitVec.ofNat 13 hoff))))
    (hd1 : (image.code[lp + 1]?).bind decodeInstruction = some (.base (.SLLI .x29 .x7 (3 : BitVec 6))))
    (hd2 : (image.code[lp + 2]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)))
    (hd3 : (image.code[lp + 3]?).bind decodeInstruction = some (.base (.SD .x29 .x6 (0 : BitVec 12))))
    (hd4 : (image.code[lp + 4]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))))
    (hd5 : (image.code[lp + 5]?).bind decodeInstruction = some (.base (.JAL .x0 (BitVec.ofNat 21 hb_off)))) :
    ∀ (rem i : Nat) (s : State),
      i + rem = N →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lp) →
      s.getReg .x5 = BitVec.ofNat 64 ptr →
      s.getReg .x6 = fill →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = BitVec.ofNat 64 N →
      ∃ sf : State, GuardedRunsLe regions s sf (1 + 6 * rem) (1 + 6 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * idxEnd) ∧
        (∀ r, r ≠ .x7 → r ≠ .x29 → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf (ptr + 8 * i) (ptr + 8 * N) ∧
        (∀ j, i ≤ j → j < N → rdW sf (ptr + 8 * j) = fill) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hsum hpc _ _ hx7 hx28
    have hi : i = N := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := idxEnd)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx28, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg s.setPC (pc_branch_fwd hoff_lt hend_eq))
    exact ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, fun _ h1 h2 => by omega⟩
  | succ rem ih =>
    intro i s hsum hpc hx5 hx6 hx7 hx28
    have hi : i < N := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := N) hi (by omega)
    have hp_lt := hbuf.lt_pow64
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := lp + 1)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx28, hlt]; simp only [ite_true, hpc]; exact congrArg s.setPC (pc_add4 lp))
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := lp + 1)
      (rd := .x29) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x7).trans hx7, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := lp + 2)
      (rd := .x29) (val := BitVec.ofNat 64 (ptr + 8 * i)) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5), hx29_2, bv64_add]) (by decide)
    have hw := hbuf.word hi
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := lp + 3)
      (addr := ptr + 8 * i) (by omega) hpc3 hd3 (by rw [hx29_3, sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := lp + 4)
      (rd := .x7) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc4 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr4 .x7).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7))), bv64_add_one (by omega)]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (regions := regions) (s := s5) (idx := lp + 5) (target := lp)
      (by omega) hpc5 hd5 (pc_jal_bwd hb_lo hb_hi (by omega) hbe_fix)
    have hmem_step : MemOnlyIn s s6 (ptr + 8 * i) (ptr + 8 * N) := fun a ha hd => by
      rw [show rdW s6 a = rdW s4 a by simp [rdW, MachineState.getMem, hm6, hm5]]
      rw [hfr4 a ha (by omega)]; simp [rdW, MachineState.getMem, hm3, hm2, hm1]
    have hkeep : ∀ r, r ≠ .x7 → r ≠ .x29 → s6.getReg r = s.getReg r := fun r h7 h29 =>
      (hr6 r).trans ((hr5 r h7).trans ((hr4 r).trans ((hr3 r h29).trans ((hr2 r h29).trans (hr1 r)))))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hf⟩ := ih (i + 1) s6 (by omega) hpc6
      ((hkeep .x5 (by decide) (by decide)).trans hx5)
      ((hkeep .x6 (by decide) (by decide)).trans hx6)
      ((hr6 .x7).trans hx7_5)
      ((hkeep .x28 (by decide) (by decide)).trans hx28)
    have hval_i : rdW sf (ptr + 8 * i) = fill := by
      rw [hmemf.rdW_eq (by omega) (by omega)]
      rw [show rdW s6 (ptr + 8 * i) = rdW s4 (ptr + 8 * i) by simp [rdW, MachineState.getMem, hm6, hm5]]
      exact hwr4.trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))
    refine ⟨sf, ((GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).thenDo rf).mono
      (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r h7 h29 => (hregf r h7 h29).trans (hkeep r h7 h29),
      hmem_step.trans (hmemf.mono (by omega) le_rfl),
      fun j h1 h2 => if he : j = i then he ▸ hval_i else hf j (by omega) h2⟩

private theorem rdW_eq_of_getU_eq {s s' : State} {p1 p2 : Nat} :
    ∀ {N : Nat}, getU s' p1 N = getU s p2 N → ∀ j, j < N → rdW s' (p1 + 8 * j) = rdW s (p2 + 8 * j)
  | 0, _, _, hj => (Nat.not_lt_zero _ hj).elim
  | N + 1, h, j, hj => by
    rw [getU_succ, getU_succ] at h
    have h1 := getU_lt s' p1 N
    have h2 := getU_lt s p2 N
    have hP : 0 < 2 ^ (64 * N) := by positivity
    have hlo : getU s' p1 N = getU s p2 N := by
      have hm := congrArg (· % 2 ^ (64 * N)) h
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
      exact hm
    have hhi : (rdW s' (p1 + 8 * N)).toNat = (rdW s (p2 + 8 * N)).toNat := by
      rw [hlo] at h; exact Nat.eq_of_mul_eq_mul_right hP (Nat.add_left_cancel h)
    by_cases he : j = N
    · subst he; exact BitVec.eq_of_toNat_eq hhi
    · exact rdW_eq_of_getU_eq hlo j (by omega)

private theorem getU_eq_of_rdW_eq {s s' : State} {p1 p2 : Nat} :
    ∀ {N : Nat}, (∀ j, j < N → rdW s' (p1 + 8 * j) = rdW s (p2 + 8 * j)) → getU s' p1 N = getU s p2 N
  | 0, _ => rfl
  | N + 1, h => by
    rw [getU_succ, getU_succ, getU_eq_of_rdW_eq fun j hj => h j (by omega), h N (by omega)]

/-- Helper: `getS` of a sign-extended `L -> 2L` buffer equals original `getS` in `L` limbs. -/
theorem getS_sign_extend_2L {s s' : State} {dst src L : Nat} (hLpos : 0 < L)
    (hlo : ∀ j, j < L → rdW s' (dst + 8 * j) = rdW s (src + 8 * j))
    (hhi : ∀ j, L ≤ j → j < 2 * L → rdW s' (dst + 8 * j) = (rdW s (src + 8 * (L - 1))).sshiftRight 63) :
    getS s' dst (2 * L) = getS s src L := by
  have hU_lo : getU s' dst L = getU s src L := getU_eq_of_rdW_eq hlo
  have hfill : (rdW s (src + 8 * (L - 1))).sshiftRight 63 =
      if (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63 then 0#64 else BitVec.ofInt 64 (-1) := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hmsb : (rdW s (src + 8 * (L - 1))).msb = (rdW s (src + 8 * (L - 1))).getLsbD 63 := by
      simp [BitVec.msb_eq_getLsbD_last]
    have hbit : ((rdW s (src + 8 * (L - 1))).sshiftRight 63).getLsbD b = (rdW s (src + 8 * (L - 1))).msb := by
      rw [BitVec.getLsbD_sshiftRight]
      by_cases h1 : b = 0
      · subst h1; rw [if_pos (by omega)]; exact hmsb.symm
      · rw [if_neg (by omega)]; simp [show ¬(64 ≤ b) by omega]
    have hmsbe : (rdW s (src + 8 * (L - 1))).msb = decide (2 ^ 63 ≤ (rdW s (src + 8 * (L - 1))).toNat) := by
      rw [hmsb, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      have hw := (rdW s (src + 8 * (L - 1))).isLt
      by_cases hs : (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63
      · rw [Nat.div_eq_of_lt hs, decide_eq_false (by omega), decide_eq_false (by omega)]
      · rw [show (rdW s (src + 8 * (L - 1))).toNat / 2 ^ 63 = 1 by omega, decide_eq_true (by omega), decide_eq_true (by omega)]
    rw [hbit, hmsbe]
    by_cases hs : (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63
    · rw [if_pos hs, decide_eq_false (by omega)]; simp [BitVec.getLsbD_zero]
    · rw [if_neg hs, decide_eq_true (by omega)]
      rw [BitVec.getLsbD_eq_getElem hb, BitVec.getElem_eq_testBit_toNat,
          show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hb]
  have hU_all : ∀ n, L ≤ n → n ≤ 2 * L →
      getU s' dst n = getU s src L +
        (if (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 2 ^ (64 * n) - 2 ^ (64 * L)) := by
    intro n hn1 hn2
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases he : n + 1 = L
      · subst he; simp [hU_lo]
      · rw [getU_succ, ih (by omega) (by omega), hhi n (by omega) (by omega), hfill]
        have hp : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
        split_ifs
        · simp
        · rw [show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 by decide, hp]
          have hle1 : 2 ^ (64 * L) ≤ 2 ^ (64 * n) := Nat.pow_le_pow_right (by omega) (by omega)
          have hle2 : 2 ^ (64 * n) ≤ 2 ^ 64 * 2 ^ (64 * n) := Nat.le_mul_of_pos_left _ (by positivity)
          zify [hle1, Nat.le_trans hle1 hle2]; ring
  have h2L := hU_all (2 * L) (by omega) le_rfl
  have hmsb_s := getS_msb_is_neg (s := s) (ptr := src) (L := L) hLpos
  have hlt_s := getU_lt s src L
  have hle_p : 2 ^ (64 * L) ≤ 2 ^ (64 * (2 * L)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt_h : 2 ^ (64 * L) < 2 ^ (64 * (2 * L) - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hhalf : 2 ^ (64 * (2 * L)) = 2 * 2 ^ (64 * (2 * L) - 1) := by
    have h1 : 64 * (2 * L) = (64 * (2 * L) - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.pow_succ]
    rw [Nat.mul_comm]
  unfold getS; dsimp only; rw [h2L]
  by_cases hs : (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63
  · rw [ite_eq_left hs, Nat.add_zero, ite_eq_left (by omega)]
    have hnn : 0 ≤ getS s src L := hmsb_s.mp hs
    unfold getS at hnn; dsimp only at hnn; split_ifs at hnn ⊢ <;> omega
  · rw [ite_eq_right hs, ite_eq_right (by omega)]
    have hneg : getS s src L < 0 := by have := hmsb_s.not.mp hs; omega
    unfold getS at hneg; dsimp only at hneg
    split_ifs at hneg ⊢
    · omega
    · zify [hle_p]; ring

/-- Shift-left by 1 loop (`dst[0..L-1] := 2 * src[0..L-1] mod 2^(64*L)`, carry in `x7`). -/
theorem shl1_loop {regions : MemoryRegions} {dst src L lp idxEnd : Nat}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L false)
    (hdisj : dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst) (hL : L < 2 ^ 60)
    (hlp_lt : lp + 32 < 2 ^ 40) (hoff : Nat) (hoff_lt : hoff < 4096)
    (hend_eq : 4096 + 4 * lp + hoff = 4096 + 4 * idxEnd)
    (hb_off : Nat) (hb_lo : 1048576 ≤ hb_off) (hb_hi : hb_off < 2097152)
    (hbe_fix : 4096 + 4 * lp + (2097152 - hb_off) = 4096 + 4 * (lp + 11))
    (hd0 : (image.code[lp]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (BitVec.ofNat 13 hoff))))
    (hd1 : (image.code[lp + 1]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))))
    (hd2 : (image.code[lp + 2]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)))
    (hd3 : (image.code[lp + 3]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))))
    (hd4 : (image.code[lp + 4]?).bind decodeInstruction = some (.base (.SRLI .x30 .x28 (63 : BitVec 6))))
    (hd5 : (image.code[lp + 5]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (1 : BitVec 6))))
    (hd6 : (image.code[lp + 6]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x7)))
    (hd7 : (image.code[lp + 7]?).bind decodeInstruction = some (.base (.ADDI .x7 .x30 (0 : BitVec 12))))
    (hd8 : (image.code[lp + 8]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)))
    (hd9 : (image.code[lp + 9]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))))
    (hd10 : (image.code[lp + 10]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))))
    (hd11 : (image.code[lp + 11]?).bind decodeInstruction = some (.base (.JAL .x0 (BitVec.ofNat 21 hb_off)))) :
    ∀ (rem i c : Nat) (s0 s : State),
      i + rem = L → c ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lp) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 src →
      s.getReg .x13 = BitVec.ofNat 64 L →
      (∀ j, i ≤ j → j < L → rdW s (src + 8 * j) = rdW s0 (src + 8 * j)) →
      getU s dst i + c * 2 ^ (64 * i) = 2 * getU s0 src i →
      ∃ sf : State, GuardedRunsLe regions s sf (1 + 12 * rem) (1 + 12 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * idxEnd) ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf (dst + 8 * i) (dst + 8 * L) ∧
        (∃ cf : Nat, cf ≤ 1 ∧ sf.getReg .x7 = BitVec.ofNat 64 cf ∧
          getU sf dst L + cf * 2 ^ (64 * L) = 2 * getU s0 src L) := by
  intro rem
  induction rem with
  | zero =>
    intro i c s0 s hsum hc hpc hx5 hx7 _ _ hx13 _ hinv
    have hi : i = L := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := idxEnd)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg s.setPC (pc_branch_fwd hoff_lt hend_eq))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ _ _ _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, c, hc, (hr1 .x7).trans hx7, ?_⟩
    rw [show getU s1 dst i = getU s dst i from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm1]]; exact hinv
  | succ rem ih =>
    intro i c s0 s hsum hc hpc hx5 hx7 hx10 hx11 hx13 hsrc_eq hinv
    have hi : i < L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    have hdst_lt := hdst.lt_pow64; have hsrc_lt := hsrc.lt_pow64
    let wi := rdW s0 (src + 8 * i)
    let c' := wi.toNat / 2 ^ 63
    let wnew : BitVec 64 := (wi <<< (1 : BitVec 6).toNat) ||| BitVec.ofNat 64 c
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := lp + 1)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hlt]; simp only [ite_true, hpc]; exact congrArg s.setPC (pc_add4 lp))
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := lp + 1) (rd := .x6) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := lp + 2) (rd := .x28) (val := BitVec.ofNat 64 (src + 8 * i)) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx6_2, bv64_add]) (by decide)
    have hsw := hsrc.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := lp + 3) (addr := src + 8 * i) (by omega) hpc3 hd3 (by rw [hx28_3, sext12_zero, BitVec.add_zero]) hsw.1 hsw.2.1 hsw.2.2 (by decide)
    have hx28_wi : s4.getReg .x28 = wi := by rw [hx28_4, show rdW s3 (src + 8 * i) = rdW s (src + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]; exact hsrc_eq i le_rfl hi
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := lp + 4) (rd := .x30) (val := BitVec.ofNat 64 c') (by omega) hpc4 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_wi]; congr 2; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 by decide, Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by have := wi.isLt; omega)]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := lp + 5) (rd := .x29) (val := wi <<< (1 : BitVec 6).toNat) (by omega) hpc5 hd5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr5 .x28 (by decide)).trans hx28_wi]) (by decide)
    have hx7_6 : s6.getReg .x7 = BitVec.ofNat 64 c := (hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))
    obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := lp + 6) (rd := .x29) (val := wnew) (by omega) hpc6 hd6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_6, hx7_6]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := lp + 7) (rd := .x7) (val := BitVec.ofNat 64 c') (by omega) hpc7 hd7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans hx30_5), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := lp + 8) (rd := .x28) (val := BitVec.ofNat 64 (dst + 8 * i)) (by omega) hpc8 hd8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have h10 : s8.getReg .x10 = BitVec.ofNat 64 dst := (hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)))))))
          have h6 : s8.getReg .x6 = BitVec.ofNat 64 (8 * i) := (hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2)))))
          rw [h10, h6, bv64_add]) (by decide)
    have hdw := hdst.word hi
    obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (regions := regions) (s := s9) (idx := lp + 9) (addr := dst + 8 * i) (by omega) hpc9 hd9 (by rw [hx28_9, sext12_zero, BitVec.add_zero]) hdw.1 hdw.2.1 hdw.2.2
    obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := lp + 10) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc10 hd10 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have h5 : s10.getReg .x5 = BitVec.ofNat 64 i := (hr10 .x5).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)))))))))
          rw [h5, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_j_ex (regions := regions) (s := s11) (idx := lp + 11) (target := lp) (by omega) hpc11 hd11 (pc_jal_bwd hb_lo hb_hi (by omega) hbe_fix)
    have hmem_step : MemOnlyIn s s12 (dst + 8 * i) (dst + 8 * L) := fun a ha hd => by
      rw [show rdW s12 a = rdW s10 a by simp [rdW, MachineState.getMem, hm12, hm11]]
      rw [hfr10 a ha (by omega)]; simp [rdW, MachineState.getMem, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_i : rdW s12 (dst + 8 * i) = wnew := by
      rw [show rdW s12 (dst + 8 * i) = rdW s10 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm12, hm11]]
      exact hwr10.trans ((hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans hx29_7))
    have hwnew_val : wnew.toNat + c' * 2 ^ 64 = 2 * wi.toNat + c := by
      have hwi := wi.isLt
      have hs1 : (wi <<< (1 : BitVec 6).toNat).toNat = (2 * wi.toNat) % 2 ^ 64 := by
        rw [BitVec.toNat_shiftLeft, show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftLeft_eq]; omega
      have hc'e : (2 * wi.toNat) % 2 ^ 64 + c' * 2 ^ 64 = 2 * wi.toNat := by dsimp [c']; omega
      have hor : wnew.toNat = (2 * wi.toNat) % 2 ^ 64 + c := by
        show ((wi <<< (1 : BitVec 6).toNat) ||| BitVec.ofNat 64 c).toNat = _
        rw [BitVec.toNat_or, hs1, bv64_toNat_eq (by omega)]
        by_cases hc0 : c = 0
        · simp [hc0]
        · have hc1 : c = 1 := by omega
          subst hc1
          have hb0 : ((2 * wi.toNat) % 2 ^ 64) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
          exact nat_or_pow2_eq_add (k := 0) (by simpa using hb0)
      omega
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hinv' : getU s12 dst (i + 1) + c' * 2 ^ (64 * (i + 1)) = 2 * getU s0 src (i + 1) := by
      rw [getU_succ, getU_succ, hmem_step.getU_eq (by omega) (by omega), hwr_i, hpow]
      have h0 : (wnew.toNat + c' * 2 ^ 64) * 2 ^ (64 * i) = (2 * wi.toNat + c) * 2 ^ (64 * i) := by rw [hwnew_val]
      dsimp only [wi] at h0; linarith
    have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → s12.getReg r = s.getReg r :=
      fun r h5 h6 h7 h28 h29 h30 =>
        (hr12 r).trans ((hr11 r h5).trans ((hr10 r).trans ((hr9 r h28).trans ((hr8 r h7).trans ((hr7 r h29).trans
          ((hr6 r h29).trans ((hr5 r h30).trans ((hr4 r h28).trans ((hr3 r h28).trans ((hr2 r h6).trans (hr1 r)))))))))))
    have r_body := ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hex⟩ := ih (i + 1) c' s0 s12 (by omega) (by have := wi.isLt; dsimp [c']; omega) hpc12
      ((hr12 .x5).trans hx5_11)
      ((hr12 .x7).trans ((hr11 .x7 (by decide)).trans ((hr10 .x7).trans ((hr9 .x7 (by decide)).trans hx7_8))))
      ((hkeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hkeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hkeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (fun j hj1 hj2 => by rw [hmem_step.rdW_eq (by have := hsrc.lt_pow64; omega) (hdisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]; exact hsrc_eq j (by omega) hj2)
      hinv'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r h5 h6 h7 h28 h29 h30 => (hregf r h5 h6 h7 h28 h29 h30).trans (hkeep r h5 h6 h7 h28 h29 h30),
      hmem_step.trans (hmemf.mono (by omega) le_rfl), hex⟩

/-- Exact memory footprint of `bi_isqrt` (uses `T_CAND=25`, `T_C2=26`, header `32,48,128..159,216,224,232`). -/
def IsqrtMod (pr L sb tb : Nat) (a : Nat) : Prop :=
  InRange a pr (pr + 8 * L) ∨ InRange a (tb + 25 * (8 * L)) (tb + 28 * (8 * L)) ∨
  a = sb + 32 ∨ a = sb + 48 ∨ InRange a (sb + 128) (sb + 160) ∨
  a = sb + 216 ∨ a = sb + 224 ∨ a = sb + 232

private theorem isq_loop {regions : MemoryRegions} {pr px L sb tb ret : Nat}
    (hpr : BufOk regions pr L true) (hpx : BufOk regions px (2 * L) false)
    (hcand : BufOk regions (tb + 25 * (8 * L)) L true)
    (hc2 : BufOk regions (tb + 26 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 50) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj_rx : pr + 8 * L ≤ px ∨ px + 16 * L ≤ pr)
    (hdisj_rc : pr + 8 * L ≤ tb + 25 * (8 * L) ∨ tb + 28 * (8 * L) ≤ pr)
    (hdisj_xc : px + 16 * L ≤ tb + 25 * (8 * L) ∨ tb + 28 * (8 * L) ≤ px)
    (hdisj_rh : pr + 8 * L ≤ sb ∨ sb + 256 ≤ pr)
    (hdisj_xh : px + 16 * L ≤ sb ∨ sb + 256 ≤ px)
    (hdisj_ch : tb + 25 * (8 * L) + 24 * L ≤ sb ∨ sb + 256 ≤ tb + 25 * (8 * L)) :
    ∀ (rem : Nat) (s0 s : State),
      rem ≤ 64 * L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 706) →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      rdW s (sb + 48) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (sb + 216) = BitVec.ofNat 64 px →
      rdW s (sb + 224) = BitVec.ofNat 64 pr →
      rdW s (sb + 232) = (if rem = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (rem - 1)) →
      MemExcept s0 s (IsqrtMod pr L sb tb) →
      getU s pr L % 2 ^ rem = 0 →
      getU s pr L * getU s pr L ≤ getU s0 px (2 * L) →
      getU s0 px (2 * L) < (getU s pr L + 2 ^ rem) * (getU s pr L + 2 ^ rem) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (4 + rem * (85 + 62 * L + L * (13 + 19 * L)))
          (4 + rem * (100 + 66 * L + L * (13 + 21 * L))) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        MemExcept s0 sf (IsqrtMod pr L sb tb) ∧
        getU sf pr L = Nat.sqrt (getU s0 px (2 * L)) := by
  let cand := tb + 25 * (8 * L)
  let c2 := tb + 26 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hpr_lt := hpr.lt_pow64; have hpx_lt := hpx.lt_pow64
  have hc_lt := hcand.lt_pow64; have hc2_lt := hc2.lt_pow64
  have hs48 := hhdr.word (show 6 < 32 by decide)
  have hs216 := hhdr.word (show 27 < 32 by decide)
  have hs224 := hhdr.word (show 28 < 32 by decide)
  have hs232 := hhdr.word (show 29 < 32 by decide)
  have hs48r := hhdr.toRead.word (show 6 < 32 by decide)
  have hs224r := hhdr.toRead.word (show 28 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  intro rem
  induction rem with
  | zero =>
    intro s0 s _ hpc _ _ hx21 _ hra _ _ h232 hmem _ hle hlt
    simp only [ite_true] at h232
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 706) (addr := sb + 232) (by omega) hpc dec_706 (by rw [hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (off := 232) (by decide)]) hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 707) (target := 755) (by omega) hpc1 dec_707 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, getReg_x0, if_pos (by simp), hpc1]
          rw [show (192 : BitVec 13) = BitVec.ofNat 13 192 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 707) (target := 755) (off := 192) (by decide) (by decide)))
    obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2) (idx := 755) (addr := sb + 48) (by omega) hpc2 dec_755 (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hx21), show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (off := 48) (by decide)]) hs48r.1 hs48r.2.1 hs48r.2.2 (by decide)
    have hra3 : s3.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_3.trans (by simp [rdW, MachineState.getMem, hm2, hm1]; exact hra)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_ret_ex (regions := regions) (s := s3) (idx := 756) (target := ret) (by omega) hpc3 dec_756 hra3 hret
    have hm4_eq : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    refine ⟨s4, (GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4)).mono (by omega) (by omega), hpc4,
      fun r hr h1 => (hr4 r).trans ((hr3 r h1).trans ((hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))),
      (hr4 .x1).trans hra3, hmem.trans (MemExcept.of_mem_eq hm4_eq _), ?_⟩
    rw [show getU s4 pr L = getU s pr L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm4_eq]]
    exact Nat.eq_sqrt.mpr ⟨hle, by simpa only [pow_zero] using hlt⟩
  | succ b ih =>
    intro s0 s hb_le hpc hx9 hx18 hx21 hx22 hra h216 h224 h232 hmem hrmod hle hlt
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at h232
    have hb_lt : b < 64 * L := by omega
    -- 706..713 bi_copy(T_CAND, pr, L)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 706) (addr := sb + 232) (by omega) hpc dec_706 (by rw [hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (off := 232) (by decide)]) hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 707) (target := 708) (by omega) hpc1 dec_707 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [hx5_1, h232, getReg_x0, bv64_blt_zero_false (by omega)]; simp only [Bool.false_eq_true, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 707))
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 708) (rd := .x10) (val := 25#64) (by omega) hpc2 dec_708 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 709) (rd := .x10) (val := BitVec.ofNat 64 (25 * (8 * L))) (by omega) hpc3 dec_709 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_3, (hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hx18))]; congr 2; exact (BitVec.ofNat_mul 25 (8 * L)).symm) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 710) (rd := .x10) (val := BitVec.ofNat 64 cand) (by omega) hpc4 dec_710 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hx22))), hx10_4, bv64_add]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 711) (addr := sb + 224) (by omega) hpc5 dec_711 (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hx21)))), show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (off := 224) (by decide)]) hs224r.1 hs224r.2.1 hs224r.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx12_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 712) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpc6 dec_712 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9).trans ((hr1 .x9 (by decide)).trans hx9))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7) (idx := 713) (target := lbl_bi_copy) (by omega) hpc7 dec_713 (pc_jal_bwd (off := 2094696) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hm8_eq : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    obtain ⟨sc1, rsc1, hpc_sc1, hreg_sc1, hmem_sc1, hUc1, _⟩ :=
      run_bi_copy hcand hpr.toRead (Or.inr (hdisj_rc.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))) (by omega) (by omega) hpc8 hx1_8
        ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)))
        ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans (hx11_6.trans (by simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]; exact h224))))
        ((hr8 .x12 (by decide)).trans hx12_7)
    have hU_cand0 : getU sc1 cand L = getU s pr L := by rw [hUc1, show getU s8 pr L = getU s pr L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm8_eq]]
    have hcs_sc1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sc1.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hreg_sc1 r hn.1).trans ((hr8 r h1).trans ((hr7 r hn.2.2.2).trans ((hr6 r hn.2.2.1).trans ((hr5 r hn.2.1).trans ((hr4 r hn.2.1).trans ((hr3 r hn.2.1).trans ((hr2 r).trans (hr1 r hn.1.1))))))))
    have hsc1_hdr : ∀ off ∈ [48, 216, 224, 232], rdW sc1 (sb + off) = rdW s (sb + off) := fun off hoff => by
      rw [hmem_sc1.rdW_eq (by simp at hoff; rcases hoff with rfl|rfl|rfl|rfl <;> omega) (by rcases hdisj_ch with h|h <;> simp at hoff <;> rcases hoff with rfl|rfl|rfl|rfl <;> omega)]
      simp [rdW, MachineState.getMem, hm8_eq]
    -- 714..726 set bit b in T_CAND
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_ld_ex (regions := regions) (s := sc1) (idx := 714) (addr := sb + 232) (by omega) hpc_sc1 dec_714 (by rw [hcs_sc1 .x21 (by simp [IsCalleeSaved]) (by decide) |>.trans hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (off := 232) (by decide)]) hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have hb1_v : b1.getReg .x5 = BitVec.ofNat 64 b := hx5_b1.trans ((hsc1_hdr 232 (by decide)).trans h232)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx6_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 715) (rd := .x6) (val := BitVec.ofNat 64 (b / 64)) (by omega) hpcb1 dec_715 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hb1_v, bv64_srli6 (by omega)]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx6_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 716) (rd := .x6) (val := BitVec.ofNat 64 (8 * (b / 64))) (by omega) hpcb2 dec_716 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_b2, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx7_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 717) (rd := .x7) (val := 25#64) (by omega) hpcb3 dec_717 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx7_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 718) (rd := .x7) (val := BitVec.ofNat 64 (25 * (8 * L))) (by omega) hpcb4 dec_718 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx7_b4, (hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans (hcs_sc1 .x18 (by simp [IsCalleeSaved]) (by decide) |>.trans hx18))))]; congr 2; exact (BitVec.ofNat_mul 25 (8 * L)).symm) (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx7_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 719) (rd := .x7) (val := BitVec.ofNat 64 cand) (by omega) hpcb5 dec_719 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans (hcs_sc1 .x22 (by simp [IsCalleeSaved]) (by decide) |>.trans hx22))))), hx7_b5, bv64_add]) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx6_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := b6) (idx := 720) (rd := .x6) (val := BitVec.ofNat 64 (cand + 8 * (b / 64))) (by omega) hpcb6 dec_720 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx7_b6, (hrb6 .x6 (by decide)).trans ((hrb5 .x6 (by decide)).trans ((hrb4 .x6 (by decide)).trans hx6_b3)), bv64_add]) (by decide)
    have hcw := hcand.word (show b / 64 < L by omega)
    have hcwr := hcand.toRead.word (show b / 64 < L by omega)
    let cw_old := rdW sc1 (cand + 8 * (b / 64))
    let cw_new : BitVec 64 := cw_old ||| BitVec.ofNat 64 (2 ^ (b % 64))
    obtain ⟨b8, rb8, hpcb8, hmb8, hx28_b8, hrb8⟩ := step_ld_ex (regions := regions) (s := b7) (idx := 721) (addr := cand + 8 * (b / 64)) (by omega) hpcb7 dec_721 (by rw [hx6_b7, sext12_zero, BitVec.add_zero]) hcwr.1 hcwr.2.1 hcwr.2.2 (by decide)
    obtain ⟨b9, rb9, hpcb9, hmb9, hx29_b9, hrb9⟩ := step_alu_ex (regions := regions) (s := b8) (idx := 722) (rd := .x29) (val := BitVec.ofNat 64 (b % 64)) (by omega) hpcb8 dec_722 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb8 .x5 (by decide)).trans ((hrb7 .x5 (by decide)).trans ((hrb6 .x5 (by decide)).trans ((hrb5 .x5 (by decide)).trans ((hrb4 .x5 (by decide)).trans ((hrb3 .x5 (by decide)).trans ((hrb2 .x5 (by decide)).trans hb1_v)))))), bv64_andi63 (by omega)]) (by decide)
    obtain ⟨b10, rb10, hpcb10, hmb10, hx30_b10, hrb10⟩ := step_alu_ex (regions := regions) (s := b9) (idx := 723) (rd := .x30) (val := 1#64) (by omega) hpcb9 dec_723 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    obtain ⟨b11, rb11, hpcb11, hmb11, hx30_b11, hrb11⟩ := step_alu_ex (regions := regions) (s := b10) (idx := 724) (rd := .x30) (val := BitVec.ofNat 64 (2 ^ (b % 64))) (by omega) hpcb10 dec_724 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx30_b10, (hrb10 .x29 (by decide)).trans hx29_b9]; congr 2; apply BitVec.eq_of_toNat_eq; have hlt64 : 2 ^ (b % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.mod_lt b (by decide : 0 < 64)); rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, bv64_toNat_eq (a := b % 64) (by omega), Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega : b % 64 < 64), Nat.mod_eq_of_lt hlt64, bv64_toNat_eq hlt64]) (by decide)
    obtain ⟨b12, rb12, hpcb12, hmb12, hx28_b12, hrb12⟩ := step_alu_ex (regions := regions) (s := b11) (idx := 725) (rd := .x28) (val := cw_new) (by omega) hpcb11 dec_725 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb11 .x28 (by decide)).trans ((hrb10 .x28 (by decide)).trans ((hrb9 .x28 (by decide)).trans (hx28_b8.trans (show rdW b7 (cand + 8 * (b / 64)) = cw_old by simp [cw_old, rdW, MachineState.getMem, hmb7, hmb6, hmb5, hmb4, hmb3, hmb2, hmb1])))), hx30_b11]) (by decide)
    have hx6_b12 : b12.getReg .x6 = BitVec.ofNat 64 (cand + 8 * (b / 64)) := (hrb12 .x6 (by decide)).trans ((hrb11 .x6 (by decide)).trans ((hrb10 .x6 (by decide)).trans ((hrb9 .x6 (by decide)).trans ((hrb8 .x6 (by decide)).trans hx6_b7))))
    obtain ⟨b13, rb13, hpcb13, hwrb13, hfrb13, hrb13⟩ := step_sd_ex (regions := regions) (s := b12) (idx := 726) (addr := cand + 8 * (b / 64)) (by omega) hpcb12 dec_726 (by rw [hx6_b12, sext12_zero, BitVec.add_zero]) hcw.1 hcw.2.1 hcw.2.2
    have hmb12_eq : b12.mem = sc1.mem := hmb12.trans (hmb11.trans (hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))))))))
    have hcand_val : getU b13 cand L = getU s pr L + 2 ^ b := by
      have hbit0 : (cw_old.toNat / 2 ^ (b % 64)) % 2 = 0 :=
        getU_bit0_of_mod_zero hb_lt (by rw [hU_cand0]; exact hrmod)
      have hupd := getU_update_limb (s := b12) (s' := b13) (dst := cand) (M := L) (k := b / 64) (by omega)
        (fun j _ hne => hfrb13 (cand + 8 * j) (by omega) (by omega))
      rw [hwrb13, hx28_b12, show rdW b12 (cand + 8 * (b / 64)) = cw_old by simp [cw_old, rdW, MachineState.getMem, hmb12_eq],
          show getU b12 cand L = getU sc1 cand L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmb12_eq], hU_cand0] at hupd
      have hwn := bv64_or_pow2_of_bit0 (w := cw_old) (k := b % 64) (by omega) hbit0
      have hpb : 2 ^ (b % 64) * 2 ^ (64 * (b / 64)) = 2 ^ b := by rw [← Nat.pow_add, show b % 64 + 64 * (b / 64) = b by omega]
      rw [hwn, Nat.add_mul, hpb] at hupd; omega
    -- 727..737 bi_mul_u(T_C2, T_CAND, T_CAND, L)
    have hcs_b13 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b13.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrb13 r).trans ((hrb12 r hn.2.2.2.1).trans ((hrb11 r hn.2.2.2.2.2).trans ((hrb10 r hn.2.2.2.2.2).trans ((hrb9 r hn.2.2.2.2.1).trans ((hrb8 r hn.2.2.2.1).trans ((hrb7 r hn.2.1).trans ((hrb6 r hn.2.2.1).trans ((hrb5 r hn.2.2.1).trans ((hrb4 r hn.2.2.1).trans ((hrb3 r hn.2.1).trans ((hrb2 r hn.2.1).trans ((hrb1 r hn.1).trans (hcs_sc1 r hr h1)))))))))))))
    have h22_b13 := (hcs_b13 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
    have h18_b13 := (hcs_b13 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
    have h21_b13 := (hcs_b13 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h9_b13 := (hcs_b13 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_alu_ex (regions := regions) (s := b13) (idx := 727) (rd := .x10) (val := 26#64) (by omega) hpcb13 dec_727 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨m2, rm2, hpcm2, hmm2, hx10_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 728) (rd := .x10) (val := BitVec.ofNat 64 (26 * (8 * L))) (by omega) hpcm1 dec_728 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_m1, (hrm1 .x18 (by decide)).trans h18_b13]; congr 2; exact (BitVec.ofNat_mul 26 (8 * L)).symm) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 729) (rd := .x10) (val := BitVec.ofNat 64 c2) (by omega) hpcm2 dec_729 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_b13), hx10_m2, bv64_add]) (by decide)
    obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 730) (rd := .x11) (val := 25#64) (by omega) hpcm3 dec_730 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨m5, rm5, hpcm5, hmm5, hx11_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 731) (rd := .x11) (val := BitVec.ofNat 64 (25 * (8 * L))) (by omega) hpcm4 dec_731 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_m4, (hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_b13)))]; congr 2; exact (BitVec.ofNat_mul 25 (8 * L)).symm) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx11_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 732) (rd := .x11) (val := BitVec.ofNat 64 cand) (by omega) hpcm5 dec_732 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_b13)))), hx11_m5, bv64_add]) (by decide)
    obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 733) (rd := .x12) (val := 25#64) (by omega) hpcm6 dec_733 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨m8, rm8, hpcm8, hmm8, hx12_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 734) (rd := .x12) (val := BitVec.ofNat 64 (25 * (8 * L))) (by omega) hpcm7 dec_734 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_m7, (hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_b13))))))]; congr 2; exact (BitVec.ofNat_mul 25 (8 * L)).symm) (by decide)
    obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 735) (rd := .x12) (val := BitVec.ofNat 64 cand) (by omega) hpcm8 dec_735 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_b13))))))), hx12_m8, bv64_add]) (by decide)
    obtain ⟨m10, rm10, hpcm10, hmm10, hx13_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 736) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm9 dec_736 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans h9_b13)))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨m11, rm11, hpcm11, hmm11, hx1_m11, hrm11⟩ := step_jal_ex (regions := regions) (s := m10) (idx := 737) (target := lbl_bi_mul_u) (by omega) hpcm10 dec_737 (pc_jal_bwd (off := 2095100) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_u])) (by decide)
    have hmm11_eq : m11.mem = b13.mem := hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))
    obtain ⟨mu, rmu, hpcmu, hregmu, hmemmu, hUmu, _, _⟩ :=
      run_bi_mul_u hc2 hcand.toRead hcand.toRead hhdr (Or.inr (by omega)) (Or.inr (by omega))
        (by rcases hdisj_ch with h|h <;> omega) (by rcases hdisj_ch with h|h <;> omega) (by rcases hdisj_ch with h|h <;> omega)
        (by omega) (by omega) hpcm11 hx1_m11
        ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans ((hrm8 .x10 (by decide)).trans ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans hx10_m3))))))))
        ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans hx11_m6)))))
        ((hrm11 .x12 (by decide)).trans ((hrm10 .x12 (by decide)).trans hx12_m9))
        ((hrm11 .x13 (by decide)).trans hx13_m10)
        ((hrm11 .x21 (by decide)).trans ((hrm10 .x21 (by decide)).trans ((hrm9 .x21 (by decide)).trans ((hrm8 .x21 (by decide)).trans ((hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans h21_b13)))))))))))
    have hmem_b13_sc1 : MemExcept sc1 b13 (fun a => InRange a cand (cand + 8 * L)) :=
      (MemExcept.of_mem_eq hmb12_eq _).trans fun a ha hn => hfrb13 a ha (by simp [InRange] at hn; omega)
    have hmem_mu_s : MemExcept s mu (IsqrtMod pr L sb tb) :=
      (MemExcept.of_mem_eq hm8_eq _).trans ((MemExcept.of_memOnlyIn hmem_sc1 fun a h1 h2 => Or.inr (Or.inl ⟨by omega, by omega⟩)).trans
        ((hmem_b13_sc1.mono fun a ha => Or.inr (Or.inl ⟨by dsimp [InRange, cand] at ha; omega, by dsimp [InRange, cand] at ha; omega⟩)).trans
          ((MemExcept.of_mem_eq hmm11_eq _).trans (hmemmu.mono fun a ha => by
            rcases ha with h | h
            · dsimp [InRange, c2] at h; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · rcases h with rfl | h
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    have hcand_sq : getU mu c2 (2 * L) = (getU s pr L + 2 ^ b) * (getU s pr L + 2 ^ b) := by
      rw [hUmu, show getU m11 cand L = getU b13 cand L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmm11_eq], hcand_val]
    have hpx_mu : getU mu px (2 * L) = getU s0 px (2 * L) :=
      (hmem.trans hmem_mu_s).getU_eq hpx_lt fun j hj => by
        simp only [IsqrtMod, InRange]; push Not
        refine ⟨by rcases hdisj_rx with h|h <;> omega, by rcases hdisj_xc with h|h <;> omega,
                by rcases hdisj_xh with h|h <;> omega, by rcases hdisj_xh with h|h <;> omega,
                by rcases hdisj_xh with h|h <;> omega,
                by rcases hdisj_xh with h|h <;> omega, by rcases hdisj_xh with h|h <;> omega,
                by rcases hdisj_xh with h|h <;> omega⟩
    have hpr_mu : getU mu pr L = getU s pr L := by
      rw [show getU mu pr L = getU s pr L from getU_congr fun j hj => by
        rw [hmemmu (pr + 8 * j) (by omega) (by rcases hdisj_rc with h|h <;> rcases hdisj_rh with h2|h2 <;> simp [MulHdr, InRange] <;> omega)]
        rw [show rdW m11 (pr + 8 * j) = rdW b13 (pr + 8 * j) by simp [rdW, MachineState.getMem, hmm11_eq]]
        rw [hmem_b13_sc1 (pr + 8 * j) (by omega) (by rcases hdisj_rc with h|h <;> simp [InRange] <;> omega)]
        rw [hmem_sc1.rdW_eq (by omega) (by rcases hdisj_rc with h|h <;> omega)]
        simp [rdW, MachineState.getMem, hm8_eq]]
    have hcand_mu : getU mu cand L = getU s pr L + 2 ^ b := by
      rw [show getU mu cand L = getU b13 cand L from getU_congr fun j hj => by
        rw [hmemmu (cand + 8 * j) (by omega) (by rcases hdisj_ch with h|h <;> simp [MulHdr, InRange] <;> omega)]
        simp [rdW, MachineState.getMem, hmm11_eq]]
      exact hcand_val
    have hmu_hdr : ∀ off, off = 48 ∨ off = 216 ∨ off = 224 ∨ off = 232 → rdW mu (sb + off) = rdW s (sb + off) := fun off hoff => by
      rw [hmemmu (sb + off) (by omega) (by rcases hdisj_ch with h|h <;> rcases hoff with rfl|rfl|rfl|rfl <;> simp [MulHdr, InRange] <;> omega)]
      rw [show rdW m11 (sb + off) = rdW b13 (sb + off) by simp [rdW, MachineState.getMem, hmm11_eq]]
      rw [hmem_b13_sc1 (sb + off) (by omega) (by rcases hdisj_ch with h|h <;> rcases hoff with rfl|rfl|rfl|rfl <;> simp [InRange] <;> omega)]
      exact hsc1_hdr off (by rcases hoff with rfl|rfl|rfl|rfl <;> decide)
    have hcs_mu : ∀ r, IsCalleeSaved r → r ≠ .x1 → mu.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregmu r hr).trans ((hrm11 r h1).trans ((hrm10 r hn.2.2.2).trans ((hrm9 r hn.2.2.1).trans
        ((hrm8 r hn.2.2.1).trans ((hrm7 r hn.2.2.1).trans ((hrm6 r hn.2.1).trans ((hrm5 r hn.2.1).trans
          ((hrm4 r hn.2.1).trans ((hrm3 r hn.1).trans ((hrm2 r hn.1).trans ((hrm1 r hn.1).trans (hcs_b13 r hr h1))))))))))))
    have h21_mu := (hcs_mu .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h22_mu := (hcs_mu .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
    have h18_mu := (hcs_mu .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
    have h9_mu := (hcs_mu .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    -- 738..743 bi_cmp_u(T_C2, px, 2 * L)
    obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := mu) (idx := 738) (rd := .x10) (val := 26#64) (by omega) hpcmu dec_738 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨c2s, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 739) (rd := .x10) (val := BitVec.ofNat 64 (26 * (8 * L))) (by omega) hpcc1 dec_739 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c1, (hrc1 .x18 (by decide)).trans h18_mu]; congr 2; exact (BitVec.ofNat_mul 26 (8 * L)).symm) (by decide)
    obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2s) (idx := 740) (rd := .x10) (val := BitVec.ofNat 64 c2) (by omega) hpcc2 dec_740 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans h22_mu), hx10_c2, bv64_add]) (by decide)
    obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_ld_ex (regions := regions) (s := c3) (idx := 741) (addr := sb + 216) (by omega) hpcc3 dec_741 (by rw [(hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans h21_mu)), show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (off := 216) (by decide)]) (hhdr.toRead.word (show 27 < 32 by decide)).1 (hhdr.toRead.word (show 27 < 32 by decide)).2.1 (hhdr.toRead.word (show 27 < 32 by decide)).2.2 (by decide)
    obtain ⟨c5, rc5, hpcc5, hmc5, hx12_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 742) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcc4 dec_742 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans h9_mu))), bv64_slli1 (by omega)]) (by decide)
    obtain ⟨c6, rc6, hpcc6, hmc6, hx1_c6, hrc6⟩ := step_jal_ex (regions := regions) (s := c5) (idx := 743) (target := lbl_bi_cmp_u) (by omega) hpcc5 dec_743 (pc_jal_bwd (off := 2095008) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_u])) (by decide)
    have hmc6_eq : c6.mem = mu.mem := hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))
    obtain ⟨cmp, rcmp, hpc_cmp, hmcmp, hreg_cmp, hx10_cmp⟩ :=
      run_bi_cmp_u hc2.toRead hpx (by omega) (by omega) hpcc6 hx1_c6
        ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))
        ((hrc6 .x11 (by decide)).trans ((hrc5 .x11 (by decide)).trans (hx11_c4.trans (by simp [rdW, MachineState.getMem, hmc3, hmc2, hmc1]; exact (hmu_hdr 216 (Or.inr (Or.inl rfl))).trans h216))))
        ((hrc6 .x12 (by decide)).trans hx12_c5)
    have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_cmp r hn.1 hn.2.1).trans ((hrc6 r h1).trans ((hrc5 r hn.2.2.2).trans ((hrc4 r hn.2.2.1).trans
        ((hrc3 r hn.2.1).trans ((hrc2 r hn.2.1).trans ((hrc1 r hn.2.1).trans (hcs_mu r hr h1)))))))
    have hcmp_mem : cmp.mem = mu.mem := hmcmp.trans hmc6_eq
    have hc2_cmp : getU cmp c2 (2 * L) = (getU s pr L + 2 ^ b) * (getU s pr L + 2 ^ b) := by
      rw [show getU cmp c2 (2 * L) = getU mu c2 (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hcmp_mem], hcand_sq]
    have hpx_cmp : getU cmp px (2 * L) = getU s0 px (2 * L) := by
      rw [show getU cmp px (2 * L) = getU mu px (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hcmp_mem], hpx_mu]
    -- 744..750 branch on 0 < cmp (skip copy if px < c2), else copy T_CAND -> pr
    let candVal := getU s pr L + 2 ^ b
    have hpost : ∃ p : State, GuardedRunsLe regions cmp p (1 + (7 + (3 + 8 * L))) (1 + (7 + (3 + 8 * L))) ∧
        p.pc = BitVec.ofNat 64 (4096 + 4 * 751) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → p.getReg r = s.getReg r) ∧
        MemExcept s0 p (IsqrtMod pr L sb tb) ∧
        (∀ off, off = 48 ∨ off = 216 ∨ off = 224 ∨ off = 232 → rdW p (sb + off) = rdW s (sb + off)) ∧
        getU p pr L = (if candVal * candVal ≤ getU s0 px (2 * L) then candVal else getU s pr L) := by
      have hcmp_x10 : cmp.getReg .x10 =
          (if candVal * candVal < getU s0 px (2 * L) then BitVec.ofInt 64 (-1)
           else if getU s0 px (2 * L) < candVal * candVal then 1#64 else 0#64) := by
        rw [hx10_cmp, show getU c6 c2 (2 * L) = getU mu c2 (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmc6_eq],
            show getU c6 px (2 * L) = getU mu px (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmc6_eq], hcand_sq, hpx_mu]
      by_cases hfit : candVal * candVal ≤ getU s0 px (2 * L)
      · have hnotlt : ¬(getU s0 px (2 * L) < candVal * candVal) := by omega
        have hbltf : ((0#64).slt (cmp.getReg .x10)) = false := by
          rw [hcmp_x10]; by_cases hlt1 : candVal * candVal < getU s0 px (2 * L)
          · rw [ite_eq_left hlt1]; decide
          · rw [ite_eq_right hlt1, ite_eq_right hnotlt]; decide
        obtain ⟨p1, rp1, hpcp1, hmp1, hrp1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 744) (target := 745) (by omega) hpc_cmp dec_744 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, hbltf]; simp only [Bool.false_eq_true, ite_false, hpc_cmp]; exact congrArg cmp.setPC (pc_add4 744))
        have h21_p1 := (hrp1 .x21).trans (hcs_cmp .x21 (by simp [IsCalleeSaved]) (by decide) |>.trans hx21)
        have h22_p1 := (hrp1 .x22).trans (hcs_cmp .x22 (by simp [IsCalleeSaved]) (by decide) |>.trans hx22)
        have h18_p1 := (hrp1 .x18).trans (hcs_cmp .x18 (by simp [IsCalleeSaved]) (by decide) |>.trans hx18)
        have h9_p1 := (hrp1 .x9).trans (hcs_cmp .x9 (by simp [IsCalleeSaved]) (by decide) |>.trans hx9)
        obtain ⟨p2, rp2, hpcp2, hmp2, hx10_p2, hrp2⟩ := step_ld_ex (regions := regions) (s := p1) (idx := 745) (addr := sb + 224) (by omega) hpcp1 dec_745 (by rw [h21_p1, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (off := 224) (by decide)]) (hhdr.toRead.word (show 28 < 32 by decide)).1 (hhdr.toRead.word (show 28 < 32 by decide)).2.1 (hhdr.toRead.word (show 28 < 32 by decide)).2.2 (by decide)
        obtain ⟨p3, rp3, hpcp3, hmp3, hx11_p3, hrp3⟩ := step_alu_ex (regions := regions) (s := p2) (idx := 746) (rd := .x11) (val := 25#64) (by omega) hpcp2 dec_746 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
        obtain ⟨p4, rp4, hpcp4, hmp4, hx11_p4, hrp4⟩ := step_alu_ex (regions := regions) (s := p3) (idx := 747) (rd := .x11) (val := BitVec.ofNat 64 (25 * (8 * L))) (by omega) hpcp3 dec_747 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_p3, (hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans h18_p1)]; congr 2; exact (BitVec.ofNat_mul 25 (8 * L)).symm) (by decide)
        obtain ⟨p5, rp5, hpcp5, hmp5, hx11_p5, hrp5⟩ := step_alu_ex (regions := regions) (s := p4) (idx := 748) (rd := .x11) (val := BitVec.ofNat 64 cand) (by omega) hpcp4 dec_748 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans h22_p1)), hx11_p4, bv64_add]) (by decide)
        obtain ⟨p6, rp6, hpcp6, hmp6, hx12_p6, hrp6⟩ := step_alu_ex (regions := regions) (s := p5) (idx := 749) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcp5 dec_749 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp5 .x9 (by decide)).trans ((hrp4 .x9 (by decide)).trans ((hrp3 .x9 (by decide)).trans ((hrp2 .x9 (by decide)).trans h9_p1))), sext12_zero, BitVec.add_zero]) (by decide)
        obtain ⟨p7, rp7, hpcp7, hmp7, hx1_p7, hrp7⟩ := step_jal_ex (regions := regions) (s := p6) (idx := 750) (target := lbl_bi_copy) (by omega) hpcp6 dec_750 (pc_jal_bwd (off := 2094548) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
        have hmp7_eq : p7.mem = mu.mem := hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans (hmp1.trans hcmp_mem))))))
        obtain ⟨pf, rpf, hpcpf, hregpf, hmempf, hUpf, _⟩ :=
          run_bi_copy hpr hcand.toRead (Or.inr (hdisj_rc.elim Or.inl (fun h => Or.inr (by omega)))) (by omega) (by omega) hpcp7 hx1_p7
            ((hrp7 .x10 (by decide)).trans ((hrp6 .x10 (by decide)).trans ((hrp5 .x10 (by decide)).trans ((hrp4 .x10 (by decide)).trans ((hrp3 .x10 (by decide)).trans (hx10_p2.trans (by simp [rdW, MachineState.getMem, hmp1, hcmp_mem]; exact (hmu_hdr 224 (Or.inr (Or.inr (Or.inl rfl)))).trans h224)))))))
            ((hrp7 .x11 (by decide)).trans ((hrp6 .x11 (by decide)).trans hx11_p5))
            ((hrp7 .x12 (by decide)).trans hx12_p6)
        refine ⟨pf, ((GuardedRunsLe.of_exact ((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7)).thenDo rpf).mono (by omega) (by simp only [instructionCycles]; omega),
          hpcpf,
          fun r hr h1 => by
            have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
            exact (hregpf r hn.1).trans ((hrp7 r h1).trans ((hrp6 r hn.2.2.2).trans ((hrp5 r hn.2.2.1).trans
              ((hrp4 r hn.2.2.1).trans ((hrp3 r hn.2.2.1).trans ((hrp2 r hn.2.1).trans ((hrp1 r).trans (hcs_cmp r hr h1)))))))),
          (hmem.trans hmem_mu_s).trans ((MemExcept.of_mem_eq hmp7_eq _).trans (MemExcept.of_memOnlyIn hmempf (fun a h1 h2 => Or.inl ⟨h1, h2⟩))),
          fun off hoff => by
            rw [hmempf.rdW_eq (by rcases hoff with rfl|rfl|rfl|rfl <;> omega) (by rcases hdisj_rh with h|h <;> rcases hoff with rfl|rfl|rfl|rfl <;> omega)]
            rw [show rdW p7 (sb + off) = rdW mu (sb + off) by simp [rdW, MachineState.getMem, hmp7_eq]]
            exact hmu_hdr off hoff,
          by rw [if_pos hfit, hUpf, show getU p7 cand L = getU mu cand L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmp7_eq], hcand_mu]⟩
      · have hgt : getU s0 px (2 * L) < candVal * candVal := by omega
        have hbltt : ((0#64).slt (cmp.getReg .x10)) = true := by
          rw [hcmp_x10, if_neg (by omega), if_pos hgt]; decide
        obtain ⟨p1, rp1, hpcp1, hmp1, hrp1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 744) (target := 751) (by omega) hpc_cmp dec_744 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [getReg_x0, hbltt]; simp only [ite_true, hpc_cmp]
              rw [show (28 : BitVec 13) = BitVec.ofNat 13 28 from rfl]
              exact congrArg cmp.setPC (pc_branch_fwd (idx := 744) (target := 751) (off := 28) (by decide) (by decide)))
        have hp1_mu : p1.mem = mu.mem := hmp1.trans hcmp_mem
        refine ⟨p1, (GuardedRunsLe.of_exact rp1).mono (by omega) (by omega),
          hpcp1, fun r hr h1 => (hrp1 r).trans (hcs_cmp r hr h1),
          (hmem.trans hmem_mu_s).trans (MemExcept.of_mem_eq (hmp1.trans hcmp_mem) _),
          fun off hoff => (show rdW p1 (sb + off) = rdW mu (sb + off) by simp [rdW, MachineState.getMem, hp1_mu]).trans (hmu_hdr off hoff),
          by rw [if_neg hfit]; rw [show getU p1 pr L = getU mu pr L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hp1_mu], hpr_mu]⟩
    obtain ⟨p, rp, hpcp, hregp, hmemp, hphdr, hpr_p⟩ := hpost
    -- 751..754 decrement sb+232 and jump back to 706
    have h21_p := (hregp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := p) (idx := 751) (addr := sb + 232) (by omega) hpcp dec_751 (by rw [h21_p, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (off := 232) (by decide)]) (hhdr.toRead.word (show 29 < 32 by decide)).1 (hhdr.toRead.word (show 29 < 32 by decide)).2.1 (hhdr.toRead.word (show 29 < 32 by decide)).2.2 (by decide)
    have hx5_b : d1.getReg .x5 = BitVec.ofNat 64 b := hx5_d1.trans ((hphdr 232 (Or.inr (Or.inr (Or.inr rfl)))).trans h232)
    obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 752) (rd := .x5) (val := if b = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (b - 1)) (by omega) hpcd1 dec_752 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_b]; by_cases hb0 : b = 0
          · subst hb0; rw [if_pos rfl]; exact congrArg (fun v => (d1.setReg .x5 v).setPC (d1.pc + 4)) bv64_zero_sub_one
          · rw [if_neg hb0]; exact congrArg (fun v => (d1.setReg .x5 v).setPC (d1.pc + 4)) (bv64_sub_one (by omega) (by omega))) (by decide)
    have h21_d2 := (hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans h21_p)
    obtain ⟨d3, rd3, hpcd3, hwrd3, hfrd3, hrd3⟩ := step_sd_ex (regions := regions) (s := d2) (idx := 753) (addr := sb + 232) (by omega) hpcd2 dec_753 (by rw [h21_d2, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (off := 232) (by decide)]) (hhdr.word (show 29 < 32 by decide)).1 (hhdr.word (show 29 < 32 by decide)).2.1 (hhdr.word (show 29 < 32 by decide)).2.2
    obtain ⟨d4, rd4, hpcd4, hmd4, hrd4⟩ := step_j_ex (regions := regions) (s := d3) (idx := 754) (target := 706) (by omega) hpcd3 dec_754 (pc_jal_bwd (off := 2096960) (by decide) (by decide) (by omega) (by decide))
    have hmem_d4_p : MemExcept p d4 (IsqrtMod pr L sb tb) := fun a ha hnot => by
      have h232a : a ≠ sb + 232 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      rw [show rdW d4 a = rdW d3 a by simp [rdW, MachineState.getMem, hmd4], hfrd3 a ha (by omega)]
      simp [rdW, MachineState.getMem, hmd2, hmd1]
    have hpr_d4 : getU d4 pr L = (if candVal * candVal ≤ getU s0 px (2 * L) then candVal else getU s pr L) := by
      rw [show getU d4 pr L = getU p pr L from getU_congr fun j hj => by
        rw [show rdW d4 (pr + 8 * j) = rdW d3 (pr + 8 * j) by simp [rdW, MachineState.getMem, hmd4]]
        rw [hfrd3 (pr + 8 * j) (by omega) (by rcases hdisj_rh with h|h <;> omega)]
        simp [rdW, MachineState.getMem, hmd2, hmd1]]
      exact hpr_p
    have hdiv_mod : getU d4 pr L % 2 ^ b = 0 := by
      rw [hpr_d4]; split_ifs
      · dsimp [candVal]
        have h2s : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
        rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨2, h2s⟩ (Nat.dvd_of_mod_eq_zero hrmod))
      · have h2s : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨2, h2s⟩ (Nat.dvd_of_mod_eq_zero hrmod))
    have hle_d4 : getU d4 pr L * getU d4 pr L ≤ getU s0 px (2 * L) := by
      rw [hpr_d4]; split_ifs with hfit <;> [exact hfit; exact hle]
    have hlt_d4 : getU s0 px (2 * L) < (getU d4 pr L + 2 ^ b) * (getU d4 pr L + 2 ^ b) := by
      rw [hpr_d4]; split_ifs with hfit
      · have : candVal + 2 ^ b = getU s pr L + 2 ^ (b + 1) := by dsimp [candVal]; rw [Nat.pow_succ]; omega
        rw [this]; exact hlt
      · exact Nat.lt_of_not_ge hfit
    have hcs_d4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrd4 r).trans ((hrd3 r).trans ((hrd2 r h5).trans ((hrd1 r h5).trans (hregp r hr h1))))
    have hd4_hdr : ∀ off, off = 48 ∨ off = 216 ∨ off = 224 → rdW d4 (sb + off) = rdW s (sb + off) := fun off hoff => by
      rw [show rdW d4 (sb + off) = rdW d3 (sb + off) by simp [rdW, MachineState.getMem, hmd4]]
      rw [hfrd3 (sb + off) (by rcases hoff with rfl|rfl|rfl <;> omega) (by rcases hoff with rfl|rfl|rfl <;> omega)]
      simp [rdW, MachineState.getMem, hmd2, hmd1]
      exact hphdr off (by rcases hoff with rfl|rfl|rfl <;> simp)
    obtain ⟨sf, rf, hpcf, hregf, hraf, hmemf, hsqf⟩ := ih s0 d4 (by omega) hpcd4
      ((hcs_d4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_d4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_d4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_d4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hd4_hdr 48 (Or.inl rfl)).trans hra)
      ((hd4_hdr 216 (Or.inr (Or.inl rfl))).trans h216)
      ((hd4_hdr 224 (Or.inr (Or.inr rfl))).trans h224)
      (by rw [show rdW d4 (sb + 232) = rdW d3 (sb + 232) by simp [rdW, MachineState.getMem, hmd4], hwrd3, hx5_d2])
      ((hmemp.trans hmem_d4_p)) hdiv_mod hle_d4 hlt_d4
    have r_pre := (((GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8)).thenDo rsc1).thenDo
      (GuardedRunsLe.of_exact ((((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10).thenDo rb11 |>.thenDo rb12 |>.thenDo rb13))).thenDo
      (GuardedRunsLe.of_exact ((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11))
    have r_mid := (rmu.thenDo (GuardedRunsLe.of_exact (((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6))).thenDo rcmp
    have r_tail := (rp.thenDo (GuardedRunsLe.of_exact (((rd1.thenDo rd2).thenDo rd3).thenDo rd4))).thenDo rf
    refine ⟨sf, ((r_pre.thenDo r_mid).thenDo r_tail).mono (by simp only [Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_d4 r hr h1), hraf, hmemf, hsqf⟩

/-- Full verified `bi_isqrt` (698..756): exact `Nat.sqrt (getU s px (2 * L))` into `pr[0..L-1]`. -/
theorem run_bi_isqrt {regions : MemoryRegions} {s : State} {pr px L sb tb ret : Nat}
    (hpr : BufOk regions pr L true) (hpx : BufOk regions px (2 * L) false)
    (hcand : BufOk regions (tb + 25 * (8 * L)) L true)
    (hc2 : BufOk regions (tb + 26 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 50) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj_rx : pr + 8 * L ≤ px ∨ px + 16 * L ≤ pr)
    (hdisj_rc : pr + 8 * L ≤ tb + 25 * (8 * L) ∨ tb + 28 * (8 * L) ≤ pr)
    (hdisj_xc : px + 16 * L ≤ tb + 25 * (8 * L) ∨ tb + 28 * (8 * L) ≤ px)
    (hdisj_rh : pr + 8 * L ≤ sb ∨ sb + 256 ≤ pr)
    (hdisj_xh : px + 16 * L ≤ sb ∨ sb + 256 ≤ px)
    (hdisj_ch : tb + 25 * (8 * L) + 24 * L ≤ sb ∨ sb + 256 ≤ tb + 25 * (8 * L))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_isqrt))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 px)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (15 + 6 * L + 64 * L * (85 + 62 * L + L * (13 + 19 * L)))
        (15 + 6 * L + 64 * L * (100 + 66 * L + L * (13 + 21 * L))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (IsqrtMod pr L sb tb) ∧
      getU sf pr L = Nat.sqrt (getU s px (2 * L)) := by
  have hs48 := hhdr.word (show 6 < 32 by decide)
  have hs216 := hhdr.word (show 27 < 32 by decide)
  have hs224 := hhdr.word (show 28 < 32 by decide)
  have hs232 := hhdr.word (show 29 < 32 by decide)
  have hh_lt := hhdr.lt_pow64
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 698) (addr := sb + 48) (by omega) hpc dec_698 (by rw [hx21, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (off := 48) (by decide)]) hs48.1 hs48.2.1 hs48.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 699) (addr := sb + 224) (by omega) hpc1 dec_699 (by rw [(hr1 .x21).trans hx21, show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (off := 224) (by decide)]) hs224.1 hs224.2.1 hs224.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 700) (addr := sb + 216) (by omega) hpc2 dec_700 (by rw [(hr2 .x21).trans ((hr1 .x21).trans hx21), show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (off := 216) (by decide)]) hs216.1 hs216.2.1 hs216.2.2
  have hk3 : ∀ r, s3.getReg r = s.getReg r := fun r => (hr3 r).trans ((hr2 r).trans (hr1 r))
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 701) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpc3 dec_701 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hk3 .x9).trans hx9, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (s := s4) (idx := 702) (target := lbl_bi_zero) (by omega) hpc4 dec_702 (pc_jal_bwd (off := 2094708) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  obtain ⟨s6, r6, hpc6, hreg6, hmem6, hz6⟩ := run_bi_zero hpr (by omega) (by omega) hpc5 hx1_5
    ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hk3 .x10).trans hx10)))
    ((hr5 .x11 (by decide)).trans hx11_4)
  have h9_6 := (hreg6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hk3 .x9).trans hx9)))
  have h18_6 := (hreg6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hk3 .x18).trans hx18)))
  have h21_6 := (hreg6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hk3 .x21).trans hx21)))
  have h22_6 := (hreg6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hk3 .x22).trans hx22)))
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 703) (rd := .x5) (val := BitVec.ofNat 64 (64 * L)) (by omega) hpc6 dec_703 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h9_6]; congr 2; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, show (6 : BitVec 6).toNat = 6 by decide, Nat.shiftLeft_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]; omega) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 704) (rd := .x5) (val := BitVec.ofNat 64 (64 * L - 1)) (by omega) hpc7 dec_704 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_7, bv64_sub_one (by omega) (by omega)]) (by decide)
  have h21_8 := (hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans h21_6)
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8) (idx := 705) (addr := sb + 232) (by omega) hpc8 dec_705 (by rw [h21_8, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (off := 232) (by decide)]) hs232.1 hs232.2.1 hs232.2.2
  have hmem_s9 : MemExcept s s9 (IsqrtMod pr L sb tb) := fun a ha hnot => by
    simp only [IsqrtMod, InRange] at hnot; push Not at hnot
    rw [hfr9 a ha (by omega), show rdW s8 a = rdW s6 a by simp [rdW, MachineState.getMem, hm8, hm7]]
    rw [hmem6.rdW_eq ha (by omega), show rdW s5 a = rdW s3 a by simp [rdW, MachineState.getMem, hm5, hm4]]
    rw [hfr3 a ha (by omega), hfr2 a ha (by omega), hfr1 a ha (by omega)]
  have hs9_hdr : ∀ off, (off = 48 ∨ off = 216 ∨ off = 224) → rdW s9 (sb + off) = rdW s3 (sb + off) := fun off hoff => by
    rw [hfr9 (sb + off) (by rcases hoff with rfl|rfl|rfl <;> omega) (by rcases hoff with rfl|rfl|rfl <;> omega)]
    rw [show rdW s8 (sb + off) = rdW s6 (sb + off) by simp [rdW, MachineState.getMem, hm8, hm7]]
    rw [hmem6.rdW_eq (by rcases hoff with rfl|rfl|rfl <;> omega) (by rcases hdisj_rh with h|h <;> rcases hoff with rfl|rfl|rfl <;> omega)]
    simp [rdW, MachineState.getMem, hm5, hm4]
  have hpr9 : getU s9 pr L = 0 := by
    rw [show getU s9 pr L = getU s6 pr L from getU_congr fun j hj => by
      rw [hfr9 (pr + 8 * j) (by have := hpr.lt_pow64; omega) (by rcases hdisj_rh with h|h <;> omega)]
      simp [rdW, MachineState.getMem, hm8, hm7]]
    exact hz6
  have hpx_lt_pow : getU s px (2 * L) < (0 + 2 ^ (64 * L)) * (0 + 2 ^ (64 * L)) := by
    have := getU_lt s px (2 * L)
    rw [Nat.zero_add, ← Nat.pow_add, show 64 * L + 64 * L = 64 * (2 * L) by omega]; exact this
  obtain ⟨sf, rf, hpcf, hregf, hraf, hmemf, hsqf⟩ := isq_loop hpr hpx hcand hc2 hhdr hLpos hL hret
    hdisj_rx hdisj_rc hdisj_xc hdisj_rh hdisj_xh hdisj_ch (64 * L) s s9 le_rfl hpc9
    ((hr9 .x9).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans h9_6)))
    ((hr9 .x18).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans h18_6)))
    ((hr9 .x21).trans h21_8)
    ((hr9 .x22).trans ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans h22_6)))
    ((hs9_hdr 48 (Or.inl rfl)).trans (by rw [hfr3 _ (by omega) (by omega), hfr2 _ (by omega) (by omega), hwr1, hra]))
    ((hs9_hdr 216 (Or.inr (Or.inl rfl))).trans (by rw [hwr3, (hr2 .x11).trans ((hr1 .x11).trans hx11)]))
    ((hs9_hdr 224 (Or.inr (Or.inr rfl))).trans (by rw [hfr3 _ (by omega) (by omega), hwr2, (hr1 .x10).trans hx10]))
    (by rw [if_neg (by omega), hwr9, hx5_8])
    hmem_s9 (by rw [hpr9, Nat.zero_mod]) (by rw [hpr9]; exact Nat.zero_le _) (by simpa [hpr9] using hpx_lt_pow)
  have r_pre := ((((GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4 |>.thenDo r5)).thenDo r6).thenDo
    (GuardedRunsLe.of_exact ((r7.thenDo r8).thenDo r9))))
  refine ⟨sf, (r_pre.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => by
      by_cases h1 : r = .x1
      · subst h1; exact hraf.trans hra.symm
      · have hn : IsNotLeafTemp r ∧ r ≠ .x5 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hregf r hr h1).trans ((hr9 r).trans ((hr8 r hn.2).trans ((hr7 r hn.2).trans ((hreg6 r hn.1).trans ((hr5 r h1).trans ((hr4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hk3 r))))))),
    hmemf, hsqf⟩

end HermiteSVP.Gen

end _mod_Submission_BigIntOps3
