import Submission.BigIntDiv
import Submission.BigIntMulS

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
def cySdiv (L mode : Nat) : Nat := 75 + 56 * L + cyDivU (2 * L) L mode
def cyCdiv (L mode : Nat) : Nat := 115 + 100 * L + cyDivU (2 * L) L mode
def cyFdiv (L mode : Nat) : Nat := 105 + 85 * L + cyDivU (2 * L) L mode

/-- Helper: when `skipW + L ≤ M` and `getU s ptr M / 2^(64*skipW) < 2^(64*L)`, dividing reads words `skipW..skipW+L-1`. -/
private theorem getU_div_pow64_eq_hi {s : State} {ptr M L skipW : Nat} (hskipL : skipW + L ≤ M)
    (hhi : getU s ptr M / 2 ^ (64 * skipW) < 2 ^ (64 * L)) :
    getU s ptr M / 2 ^ (64 * skipW) = getU s (ptr + 8 * skipW) L := by
  have hsplit : ∀ p a b, a ≤ b →
      getU s p b = getU s p a + getU s (p + 8 * a) (b - a) * 2 ^ (64 * a) := by
    intro p a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp [getU]
    | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega, getU_succ, ih, getU_succ]
      rw [show p + 8 * a + 8 * d = p + 8 * (a + d) by omega,
          show 64 * (a + d) = 64 * d + 64 * a by omega, Nat.pow_add]
      ring
  have h1 := hsplit ptr skipW M (by omega)
  have h2 := hsplit (ptr + 8 * skipW) L (M - skipW) (by omega)
  have hdiv : getU s ptr M / 2 ^ (64 * skipW) = getU s (ptr + 8 * skipW) (M - skipW) := by
    rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (getU_lt s ptr skipW), Nat.zero_add]
  rw [hdiv] at hhi ⊢
  rw [h2] at hhi ⊢
  have htop0 : getU s (ptr + 8 * skipW + 8 * L) (M - skipW - L) = 0 := by
    by_contra hne
    have hge : 1 ≤ getU s (ptr + 8 * skipW + 8 * L) (M - skipW - L) := Nat.pos_of_ne_zero hne
    have hmul : 2 ^ (64 * L) ≤ getU s (ptr + 8 * skipW + 8 * L) (M - skipW - L) * 2 ^ (64 * L) :=
      Nat.le_mul_of_pos_left _ hge
    omega
  rw [htop0, Nat.zero_mul, Nat.add_zero]

/-- `bi_sdiv_pos` (428..474): exact truncating signed division `pa[2L] / pb[L]` for `pb > 0`.
Assumes `-(2^(128*L-1)) < pa` so `|pa|` fits in `2*L - 1` signed bits cleanly. -/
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


end HermiteSVP.Gen
