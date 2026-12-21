import Submission.BigIntOps2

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

/-- Exact memory footprint of `bi_round_div`. -/
def RdivMod (pq L sb tb : Nat) (a : Nat) : Prop :=
  InRange a pq (pq + 16 * L) ∨
  InRange a (tb + 6 * (8 * L)) (tb + 9 * (8 * L)) ∨
  InRange a (tb + 11 * (8 * L)) (tb + 13 * (8 * L)) ∨
  InRange a (tb + 14 * (8 * L)) (tb + 16 * (8 * L)) ∨
  InRange a (tb + 42 * (8 * L)) (tb + 45 * (8 * L)) ∨
  SdivHdr sb a ∨ a = sb + 56 ∨ a = sb + 232 ∨ a = sb + 248

/-- Exact mathematical specification of `bi_round_div`: `floor((2 * num + den) / (2 * den))`
matches truncating quotient `q` adjusted by `+1` if `r > 0 ∧ 2*r ≥ den` or `-1` if `r < 0 ∧ 2*(-r) > den`. -/
private theorem round_div_math {num den q r : Int} (hden : 0 < den)
    (heq : num = den * q + r) (hr : |r| < den) :
    (2 * num + den) / (2 * den) =
      if r = 0 then q
      else if 0 < r then (if den ≤ 2 * r then q + 1 else q)
      else (if den < 2 * (-r) then q - 1 else q) := by
  have hr_lo := (abs_lt.mp hr).1
  have hr_hi := (abs_lt.mp hr).2
  have h2d : 0 < 2 * den := by omega
  have hnum2 : 2 * num + den = (2 * den) * q + (2 * r + den) := by linarith
  by_cases hz : r = 0
  · rw [if_pos hz]; subst hz
    have : 2 * num + den = den + (2 * den) * q := by linarith
    rw [this, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  · rw [if_neg hz]
    by_cases hp : 0 < r
    · rw [if_pos hp]
      by_cases hge : den ≤ 2 * r
      · rw [if_pos hge]
        have : 2 * num + den = (2 * r - den) + (2 * den) * (q + 1) := by linarith
        rw [this, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      · rw [if_neg hge]
        have : 2 * num + den = (2 * r + den) + (2 * den) * q := by linarith
        rw [this, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    · rw [if_neg hp]
      by_cases hgt : den < 2 * (-r)
      · rw [if_pos hgt]
        have : 2 * num + den = (3 * den + 2 * r) + (2 * den) * (q - 1) := by linarith
        rw [this, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      · rw [if_neg hgt]
        have : 2 * num + den = (2 * r + den) + (2 * den) * q := by linarith
        rw [this, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

private theorem rdiv_epilogue {regions : MemoryRegions} {s : State} {pq L sb ret : Nat}
    {val : Int} (hhdr : HdrOk regions sb) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 696))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hra56 : rdW s (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hres : getS s pq (2 * L) = val) :
    ∃ sf : State, GuardedRunsLe regions s sf 2 2 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.mem = s.mem ∧ getS sf pq (2 * L) = val := by
  have hs56r := hhdr.toRead.word (show 7 < 32 by decide)
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 696)
    (addr := sb + 56) (by have := hhdr.lt_pow64; omega) hpc dec_696
    (by rw [hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)])
    hs56r.1 hs56r.2.1 hs56r.2.2 (by decide)
  have hra1 : e1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_e1.trans hra56
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_ret_ex (regions := regions) (s := e1) (idx := 697) (target := ret)
    (by omega) hpce1 dec_697 hra1 hret
  refine ⟨e2, (GuardedRunsLe.of_exact (re1.thenDo re2)).mono (by omega) (by omega), hpce2,
    fun r _ h1 => (hre2 r).trans (hre1 r h1), (hre2 .x1).trans hra1, hme2.trans hme1,
    by exact (show getS e2 pq (2 * L) = getS s pq (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hme2.trans hme1]).trans hres⟩

private theorem rdiv_pos_tail {regions : MemoryRegions} {sd t6 : State} {pq L sb tb ret : Nat}
    {q r denV : Int}
    (hpq : BufOk regions pq (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hpq_tb : pq + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 45 * (8 * L) ≤ pq)
    (hpq_hdr : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hpos : 0 < r) (hden_pos : 0 < denV) (hrbnd : |r| < denV)
    (hdenV_lt : denV < 2 ^ (64 * L - 1))
    (hq_abs_lt : |q| + 1 < 2 ^ (64 * (2 * L) - 1))
    (ht6_mem : t6.mem = sd.mem)
    (hpct6 : t6.pc = BitVec.ofNat 64 (4096 + 4 * 597))
    (hx5_t6 : t6.getReg .x5 = rdW sd (tb + 6 * (8 * L) + 8 * L))
    (htop_r_slt : (rdW sd (tb + 6 * (8 * L) + 8 * L)).slt 0#64 = decide (r < 0))
    (htr_abs : getU sd (tb + 6 * (8 * L)) L = r.toNat)
    (htdent_sd : getU sd (tb + 42 * (8 * L)) L = denV.toNat)
    (hq_sd : getS sd pq (2 * L) = q)
    (hra56 : rdW sd (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hpq248 : rdW sd (sb + 248) = BitVec.ofNat 64 pq)
    (hx9 : t6.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : t6.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : t6.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : t6.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ sf : State, GuardedRunsLe regions t6 sf (88 + 70 * L) (88 + 70 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r', IsCalleeSaved r' → r' ≠ .x1 → sf.getReg r' = t6.getReg r') ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      MemExcept sd sf (RdivMod pq L sb tb) ∧
      getS sf pq (2 * L) = (if denV ≤ 2 * r then q + 1 else q) := by
  let tr := tb + 6 * (8 * L)
  let tse := tb + 14 * (8 * L)
  let tdent := tb + 42 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hq_lt := hpq.lt_pow64
  have htr_lt := h_tr.lt_pow64; have hse_lt := h_tse.lt_pow64; have hdent_lt := h_tdent.lt_pow64
  have htb_lt : tb + 43 * (8 * L) ≤ 2 ^ 64 := by omega
  obtain ⟨p0, rp0, hpcp0, hmp0, hrp0⟩ := step_br_ex (regions := regions) (s := t6) (idx := 597) (target := 598) (by omega) hpct6 dec_597 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx5_t6, getReg_x0, htop_r_slt, decide_eq_false (by omega)]; simp only [Bool.false_eq_true, ite_false, hpct6]; exact congrArg t6.setPC (pc_add4 597))
  have h22_p0 := (hrp0 .x22).trans hx22
  have h18_p0 := (hrp0 .x18).trans hx18
  have h9_p0 := (hrp0 .x9).trans hx9
  have h21_p0 := (hrp0 .x21).trans hx21
  obtain ⟨p1, rp1, hpcp1, hmp1, hx10_p1, hrp1⟩ := step_alu_ex (regions := regions) (s := p0) (idx := 598) (rd := .x10) (val := 14#64) (by omega) hpcp0 dec_598 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx10_p2, hrp2⟩ := step_alu_ex (regions := regions) (s := p1) (idx := 599) (rd := .x10) (val := BitVec.ofNat 64 (14 * (8 * L))) (by omega) hpcp1 dec_599 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_p1, (hrp1 .x18 (by decide)).trans h18_p0]; congr 2; exact (BitVec.ofNat_mul 14 (8 * L)).symm) (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx10_p3, hrp3⟩ := step_alu_ex (regions := regions) (s := p2) (idx := 600) (rd := .x10) (val := BitVec.ofNat 64 tse) (by omega) hpcp2 dec_600 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans h22_p0), hx10_p2, bv64_add]) (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx11_p4, hrp4⟩ := step_alu_ex (regions := regions) (s := p3) (idx := 601) (rd := .x11) (val := 6#64) (by omega) hpcp3 dec_601 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx11_p5, hrp5⟩ := step_alu_ex (regions := regions) (s := p4) (idx := 602) (rd := .x11) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpcp4 dec_602 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_p4, (hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans h18_p0)))]; congr 2; exact (BitVec.ofNat_mul 6 (8 * L)).symm) (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx11_p6, hrp6⟩ := step_alu_ex (regions := regions) (s := p5) (idx := 603) (rd := .x11) (val := BitVec.ofNat 64 tr) (by omega) hpcp5 dec_603 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans h22_p0)))), hx11_p5, bv64_add]) (by decide)
  obtain ⟨p7, rp7, hpcp7, hmp7, hx12_p7, hrp7⟩ := step_alu_ex (regions := regions) (s := p6) (idx := 604) (rd := .x12) (val := BitVec.ofNat 64 tr) (by omega) hpcp6 dec_604 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_p6, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨p8, rp8, hpcp8, hmp8, hx13_p8, hrp8⟩ := step_alu_ex (regions := regions) (s := p7) (idx := 605) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcp7 dec_605 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp7 .x9 (by decide)).trans ((hrp6 .x9 (by decide)).trans ((hrp5 .x9 (by decide)).trans ((hrp4 .x9 (by decide)).trans ((hrp3 .x9 (by decide)).trans ((hrp2 .x9 (by decide)).trans ((hrp1 .x9 (by decide)).trans h9_p0)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨p9, rp9, hpcp9, hmp9, hx5_p9, hrp9⟩ := step_alu_ex (regions := regions) (s := p8) (idx := 606) (rd := .x5) (val := 0#64) (by omega) hpcp8 dec_606 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨p10, rp10, hpcp10, hmp10, hx7_p10, hrp10⟩ := step_alu_ex (regions := regions) (s := p9) (idx := 607) (rd := .x7) (val := 0#64) (by omega) hpcp9 dec_607 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hmp10_sd : p10.mem = sd.mem := hmp10.trans (hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans (hmp1.trans (hmp0.trans ht6_mem))))))))))
  obtain ⟨sh, rsh, hpc_sh, hreg_sh, hmem_sh, cf, hcf_le, hx7_sh, hsh_eq⟩ :=
    shl1_loop h_tse ((h_tr.sub (off := 0) (n := L) (by omega)).toRead |> fun h => by simpa using h) (Or.inr (by omega)) (by omega) (lp := 608) (idxEnd := 620) (by decide) 48 (by decide) (by decide) 2097108 (by decide) (by decide) (by decide)
      dec_608 dec_609 dec_610 dec_611 dec_612 dec_613 dec_614 dec_615 dec_616 dec_617 dec_618 dec_619 L 0 0 p10 p10 (by omega) (by omega) hpcp10
      ((hrp10 .x5 (by decide)).trans hx5_p9) hx7_p10
      ((hrp10 .x10 (by decide)).trans ((hrp9 .x10 (by decide)).trans ((hrp8 .x10 (by decide)).trans ((hrp7 .x10 (by decide)).trans ((hrp6 .x10 (by decide)).trans ((hrp5 .x10 (by decide)).trans ((hrp4 .x10 (by decide)).trans hx10_p3)))))))
      ((hrp10 .x11 (by decide)).trans ((hrp9 .x11 (by decide)).trans ((hrp8 .x11 (by decide)).trans ((hrp7 .x11 (by decide)).trans hx11_p6))))
      ((hrp10 .x13 (by decide)).trans ((hrp9 .x13 (by decide)).trans hx13_p8))
      (fun _ _ _ => rfl) (by simp [getU_zero])
  have h2r_eq : getU sh tse L + cf * 2 ^ (64 * L) = 2 * r.toNat := by
    rw [hsh_eq, show getU p10 tr L = getU sd tr L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmp10_sd], htr_abs]
  have hcs_sh : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → sh.getReg r' = t6.getReg r' := fun r' hr h1 => by
    have hn : r' ≠ .x5 ∧ r' ≠ .x6 ∧ r' ≠ .x7 ∧ r' ≠ .x10 ∧ r' ≠ .x11 ∧ r' ≠ .x12 ∧ r' ≠ .x13 ∧ r' ≠ .x28 ∧ r' ≠ .x29 ∧ r' ≠ .x30 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_sh r' hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2.2).trans
      ((hrp10 r' hn.2.2.1).trans ((hrp9 r' hn.1).trans ((hrp8 r' hn.2.2.2.2.2.2.1).trans ((hrp7 r' hn.2.2.2.2.2.1).trans
        ((hrp6 r' hn.2.2.2.2.1).trans ((hrp5 r' hn.2.2.2.2.1).trans ((hrp4 r' hn.2.2.2.2.1).trans ((hrp3 r' hn.2.2.2.1).trans
          ((hrp2 r' hn.2.2.2.1).trans ((hrp1 r' hn.2.2.2.1).trans ((hrp0 r').trans (by rfl))))))))))))
  have hmem_sh_sd : MemExcept sd sh (RdivMod pq L sb tb) :=
    (MemExcept.of_mem_eq hmp10_sd _).trans (MemExcept.of_memOnlyIn hmem_sh fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  have hsh_hdr : ∀ off, (off = 56 ∨ off = 248) → rdW sh (sb + off) = rdW sd (sb + off) := fun off hoff => by
    rw [hmem_sh.rdW_eq (by rcases hoff with rfl|rfl <;> omega) (by rcases htb_hdr with h|h <;> rcases hoff with rfl|rfl <;> omega)]
    simp [rdW, MachineState.getMem, hmp10_sd]
  have r_pre_p := ((((((((((rp0.thenDo rp1).thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9).thenDo rp10)
  have hdo_inc : ∀ {u : State}, u.pc = BitVec.ofNat 64 (4096 + 4 * 630) →
      (∀ r', IsCalleeSaved r' → r' ≠ .x1 → u.getReg r' = t6.getReg r') →
      MemExcept sd u (RdivMod pq L sb tb) →
      rdW u (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW u (sb + 248) = BitVec.ofNat 64 pq →
      getS u pq (2 * L) = q →
      ∃ sf : State, GuardedRunsLe regions u sf (8 + 20 * L) (8 + 20 * L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r', IsCalleeSaved r' → r' ≠ .x1 → sf.getReg r' = t6.getReg r') ∧
        sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        MemExcept sd sf (RdivMod pq L sb tb) ∧
        getS sf pq (2 * L) = q + 1 := fun {u} hpcu hregu hmemu hra56 hpq248 hqu => by
    have h21_u := (hregu .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h9_u := (hregu .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    obtain ⟨i1, ri1, hpci1, hmi1, hx5_i1, hri1⟩ := step_ld_ex (regions := regions) (s := u) (idx := 630) (addr := sb + 248) (by omega) hpcu dec_630 (by rw [h21_u, show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (off := 248) (by decide)]) (hhdr.toRead.word (show 31 < 32 by decide)).1 (hhdr.toRead.word (show 31 < 32 by decide)).2.1 (hhdr.toRead.word (show 31 < 32 by decide)).2.2 (by decide)
    obtain ⟨i2, ri2, hpci2, hmi2, hx6_i2, hri2⟩ := step_alu_ex (regions := regions) (s := i1) (idx := 631) (rd := .x6) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpci1 dec_631 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hri1 .x9 (by decide)).trans h9_u, bv64_slli1 (by omega)]) (by decide)
    obtain ⟨i3, ri3, hpci3, hmi3, hx7_i3, hri3⟩ := step_alu_ex (regions := regions) (s := i2) (idx := 632) (rd := .x7) (val := 1#64) (by omega) hpci2 dec_632 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    obtain ⟨i4, ri4, hpci4, hmi4, hx28_i4, hri4⟩ := step_alu_ex (regions := regions) (s := i3) (idx := 633) (rd := .x28) (val := 0#64) (by omega) hpci3 dec_633 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    have hmi4_u : i4.mem = u.mem := hmi4.trans (hmi3.trans (hmi2.trans hmi1))
    obtain ⟨incf, rinc, hpc_inc, hreg_inc, hmem_inc, hinc_eq⟩ :=
      inc_loop hpq (by omega) (by omega) (lp := 634) (idxEnd := 696) (by omega) 248 (by decide) (by decide) 2097120 (by decide) (by decide) (by decide)
        dec_634 dec_635 dec_636 dec_637 dec_638 dec_639 dec_640 dec_641 dec_642 (2 * L) 0 1 i4 i4 (by omega) (by omega) hpci4
        ((hri4 .x5 (by decide)).trans ((hri3 .x5 (by decide)).trans ((hri2 .x5 (by decide)).trans (hx5_i1.trans hpq248))))
        ((hri4 .x6 (by decide)).trans ((hri3 .x6 (by decide)).trans hx6_i2))
        ((hri4 .x7 (by decide)).trans hx7_i3) hx28_i4 (fun _ _ _ => rfl) (by simp [getU_zero])
    have hq_inc : getS incf pq (2 * L) = q + 1 := by
      have hq4 : getS i4 pq (2 * L) = q := by rw [show getS i4 pq (2 * L) = getS u pq (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmi4_u], hqu]
      have hinc_s := getS_inc_eq (s := i4) (s' := incf) (by omega) hinc_eq (by rw [hq4]; linarith [le_abs_self q, hq_abs_lt])
      rw [hq4] at hinc_s; exact hinc_s
    have hcs_inc : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → incf.getReg r' = t6.getReg r' := fun r' hr h1 => by
      have hn : r' ≠ .x5 ∧ r' ≠ .x6 ∧ r' ≠ .x7 ∧ r' ≠ .x28 ∧ r' ≠ .x29 ∧ r' ≠ .x30 ∧ r' ≠ .x31 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_inc r' hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2).trans
        ((hri4 r' hn.2.2.2.1).trans ((hri3 r' hn.2.2.1).trans ((hri2 r' hn.2.1).trans ((hri1 r' hn.1).trans (hregu r' hr h1)))))
    obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ := rdiv_epilogue hhdr hret hpc_inc ((hcs_inc .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      (by rw [hmem_inc.rdW_eq (by omega) (by rcases hpq_hdr with h|h <;> omega), show rdW i4 (sb + 56) = rdW u (sb + 56) by simp [rdW, MachineState.getMem, hmi4_u]]; exact hra56) hq_inc
    refine ⟨sf, (((GuardedRunsLe.of_exact (((ri1.thenDo ri2).thenDo ri3).thenDo ri4)).thenDo rinc).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r' hr h1 => (hregf r' hr h1).trans (hcs_inc r' hr h1), hraf,
      hmemu.trans ((MemExcept.of_mem_eq hmi4_u _).trans ((MemExcept.of_memOnlyIn hmem_inc fun a h1 h2 => Or.inl ⟨by omega, by omega⟩).trans (MemExcept.of_mem_eq hmf _))), hSf⟩
  by_cases hcf : cf = 0
  · obtain ⟨j1, rj1, hpcj1, hmj1, hrj1⟩ := step_br_ex (regions := regions) (s := sh) (idx := 620) (target := 621) (by omega) hpc_sh dec_620 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7_sh, hcf, getReg_x0]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hpc_sh]; exact congrArg sh.setPC (pc_add4 620))
    have h22_j1 := (hrj1 .x22).trans ((hcs_sh .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
    have h18_j1 := (hrj1 .x18).trans ((hcs_sh .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
    have h9_j1 := (hrj1 .x9).trans ((hcs_sh .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
    obtain ⟨k1, rk1, hpck1, hmk1, hx10_k1, hrk1⟩ := step_alu_ex (regions := regions) (s := j1) (idx := 621) (rd := .x10) (val := 14#64) (by omega) hpcj1 dec_621 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨k2, rk2, hpck2, hmk2, hx10_k2, hrk2⟩ := step_alu_ex (regions := regions) (s := k1) (idx := 622) (rd := .x10) (val := BitVec.ofNat 64 (14 * (8 * L))) (by omega) hpck1 dec_622 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_k1, (hrk1 .x18 (by decide)).trans h18_j1]; congr 2; exact (BitVec.ofNat_mul 14 (8 * L)).symm) (by decide)
    obtain ⟨k3, rk3, hpck3, hmk3, hx10_k3, hrk3⟩ := step_alu_ex (regions := regions) (s := k2) (idx := 623) (rd := .x10) (val := BitVec.ofNat 64 tse) (by omega) hpck2 dec_623 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk2 .x22 (by decide)).trans ((hrk1 .x22 (by decide)).trans h22_j1), hx10_k2, bv64_add]) (by decide)
    obtain ⟨k4, rk4, hpck4, hmk4, hx11_k4, hrk4⟩ := step_alu_ex (regions := regions) (s := k3) (idx := 624) (rd := .x11) (val := 42#64) (by omega) hpck3 dec_624 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨k5, rk5, hpck5, hmk5, hx11_k5, hrk5⟩ := step_alu_ex (regions := regions) (s := k4) (idx := 625) (rd := .x11) (val := BitVec.ofNat 64 (42 * (8 * L))) (by omega) hpck4 dec_625 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_k4, (hrk4 .x18 (by decide)).trans ((hrk3 .x18 (by decide)).trans ((hrk2 .x18 (by decide)).trans ((hrk1 .x18 (by decide)).trans h18_j1)))]; congr 2; exact (BitVec.ofNat_mul 42 (8 * L)).symm) (by decide)
    obtain ⟨k6, rk6, hpck6, hmk6, hx11_k6, hrk6⟩ := step_alu_ex (regions := regions) (s := k5) (idx := 626) (rd := .x11) (val := BitVec.ofNat 64 tdent) (by omega) hpck5 dec_626 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk5 .x22 (by decide)).trans ((hrk4 .x22 (by decide)).trans ((hrk3 .x22 (by decide)).trans ((hrk2 .x22 (by decide)).trans ((hrk1 .x22 (by decide)).trans h22_j1)))), hx11_k5, bv64_add]) (by decide)
    obtain ⟨k7, rk7, hpck7, hmk7, hx12_k7, hrk7⟩ := step_alu_ex (regions := regions) (s := k6) (idx := 627) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpck6 dec_627 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk6 .x9 (by decide)).trans ((hrk5 .x9 (by decide)).trans ((hrk4 .x9 (by decide)).trans ((hrk3 .x9 (by decide)).trans ((hrk2 .x9 (by decide)).trans ((hrk1 .x9 (by decide)).trans h9_j1))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨k8, rk8, hpck8, hmk8, hx1_k8, hrk8⟩ := step_jal_ex (regions := regions) (s := k7) (idx := 628) (target := lbl_bi_cmp_u) (by omega) hpck7 dec_628 (pc_jal_bwd (off := 2095468) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_u])) (by decide)
    have hmk8_sh : k8.mem = sh.mem := hmk8.trans (hmk7.trans (hmk6.trans (hmk5.trans (hmk4.trans (hmk3.trans (hmk2.trans (hmk1.trans hmj1)))))))
    obtain ⟨cmp, rcmp, hpc_cmp, hmcmp, hreg_cmp, hx10_cmp⟩ :=
      run_bi_cmp_u h_tse.toRead h_tdent.toRead (by omega) (by omega) hpck8 hx1_k8
        ((hrk8 .x10 (by decide)).trans ((hrk7 .x10 (by decide)).trans ((hrk6 .x10 (by decide)).trans ((hrk5 .x10 (by decide)).trans ((hrk4 .x10 (by decide)).trans hx10_k3)))))
        ((hrk8 .x11 (by decide)).trans ((hrk7 .x11 (by decide)).trans hx11_k6))
        ((hrk8 .x12 (by decide)).trans hx12_k7)
    have hcs_cmp : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → cmp.getReg r' = t6.getReg r' := fun r' hr h1 => by
      have hn : IsNotLeafTemp r' ∧ r' ≠ .x10 ∧ r' ≠ .x11 ∧ r' ≠ .x12 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_cmp r' hn.1 hn.2.1).trans ((hrk8 r' h1).trans ((hrk7 r' hn.2.2.2).trans ((hrk6 r' hn.2.2.1).trans
        ((hrk5 r' hn.2.2.1).trans ((hrk4 r' hn.2.2.1).trans ((hrk3 r' hn.2.1).trans ((hrk2 r' hn.2.1).trans
          ((hrk1 r' hn.2.1).trans ((hrj1 r').trans (hcs_sh r' hr h1))))))))))
    have hcmp_mem : cmp.mem = sh.mem := hmcmp.trans hmk8_sh
    have htse_eq : getU k8 tse L = (2 * r).toNat := by
      rw [show getU k8 tse L = getU sh tse L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmk8_sh]]
      rw [hcf, Nat.zero_mul, Nat.add_zero] at h2r_eq; omega
    have hden_k8 : getU k8 tdent L = denV.toNat := by
      rw [show getU k8 tdent L = getU sd tdent L from getU_congr fun j hj => by
        rw [show rdW k8 (tdent + 8 * j) = rdW sh (tdent + 8 * j) by simp [rdW, MachineState.getMem, hmk8_sh]]
        rw [hmem_sh.rdW_eq (by omega) (Or.inr (by omega)), show rdW p10 (tdent + 8 * j) = rdW sd (tdent + 8 * j) by simp [rdW, MachineState.getMem, hmp10_sd]]]
      exact htdent_sd
    have hcmp_v : cmp.getReg .x10 = (if (2 * r).toNat < denV.toNat then BitVec.ofInt 64 (-1) else if denV.toNat < (2 * r).toNat then 1#64 else 0#64) := by
      rw [hx10_cmp, htse_eq, hden_k8]
    have hmem_cmp_sd : MemExcept sd cmp (RdivMod pq L sb tb) := hmem_sh_sd.trans (MemExcept.of_mem_eq hcmp_mem _)
    have r_mid := ((((GuardedRunsLe.of_exact r_pre_p).thenDo rsh).thenDo (GuardedRunsLe.of_exact ((((((((rj1.thenDo rk1).thenDo rk2).thenDo rk3).thenDo rk4).thenDo rk5).thenDo rk6).thenDo rk7).thenDo rk8))).thenDo rcmp)
    by_cases hge : denV ≤ 2 * r
    · rw [if_pos hge]
      have hbltf : (cmp.getReg .x10).slt 0#64 = false := by
        rw [hcmp_v, if_neg (by omega)]; split_ifs <;> decide
      obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 629) (target := 630) (by omega) hpc_cmp dec_629 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [getReg_x0, hbltf]; simp only [Bool.false_eq_true, ite_false, hpc_cmp]; exact congrArg cmp.setPC (pc_add4 629))
      obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ := hdo_inc hpcb2
        (fun r' hr h1 => (hrb2 r').trans (hcs_cmp r' hr h1))
        (hmem_cmp_sd.trans (MemExcept.of_mem_eq hmb2 _))
        (by rw [show rdW b2 (sb + 56) = rdW sh (sb + 56) by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]]; exact (hsh_hdr 56 (Or.inl rfl)).trans hra56)
        (by rw [show rdW b2 (sb + 248) = rdW sh (sb + 248) by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]]; exact (hsh_hdr 248 (Or.inr rfl)).trans hpq248)
        (by rw [show getS b2 pq (2 * L) = getS sd pq (2 * L) from getS_congr fun j hj => by
          rw [show rdW b2 (pq + 8 * j) = rdW sh (pq + 8 * j) by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]]
          rw [hmem_sh.rdW_eq (by omega) (by rcases hpq_tb with h|h <;> omega)]
          simp [rdW, MachineState.getMem, hmp10_sd]]; exact hq_sd)
      refine ⟨sf, ((r_mid.thenDo (GuardedRunsLe.of_exact rb2)).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf, hregf, hraf, hmf, hSf⟩
    · rw [if_neg hge]
      have hbltt : (cmp.getReg .x10).slt 0#64 = true := by rw [hcmp_v, if_pos (by omega)]; decide
      obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 629) (target := 696) (by omega) hpc_cmp dec_629 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [getReg_x0, hbltt]; simp only [ite_true, hpc_cmp]
            rw [show (268 : BitVec 13) = BitVec.ofNat 13 268 from rfl]
            exact congrArg cmp.setPC (pc_branch_fwd (idx := 629) (target := 696) (off := 268) (by decide) (by decide)))
      obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ := rdiv_epilogue (val := q) hhdr hret hpcb2 ((hrb2 .x21).trans ((hcs_cmp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))
        (by rw [show rdW b2 (sb + 56) = rdW sh (sb + 56) by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]]; exact (hsh_hdr 56 (Or.inl rfl)).trans hra56)
        ((show getS b2 pq (2 * L) = getS sd pq (2 * L) from getS_congr fun j hj => by
          rw [show rdW b2 (pq + 8 * j) = rdW sh (pq + 8 * j) by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]]
          rw [hmem_sh.rdW_eq (by omega) (by rcases hpq_tb with h|h <;> omega)]
          simp [rdW, MachineState.getMem, hmp10_sd]).trans hq_sd)
      refine ⟨sf, ((r_mid.thenDo (GuardedRunsLe.of_exact rb2)).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
        fun r' hr h1 => (hregf r' hr h1).trans ((hrb2 r').trans (hcs_cmp r' hr h1)), hraf,
        hmem_cmp_sd.trans (MemExcept.of_mem_eq (hmf.trans hmb2) _), hSf⟩
  · have hcf1 : cf = 1 := by omega
    have hge : denV ≤ 2 * r := by
      have hpow_le : 2 ^ (64 * L - 1) ≤ 2 ^ (64 * L) := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 64 * L - 1 ≤ 64 * L)
      have hdv_nat : denV.toNat < 2 ^ (64 * L - 1) := by
        have h1 : (denV.toNat : Int) = denV := Int.toNat_of_nonneg hden_pos.le
        exact_mod_cast (h1.trans_lt hdenV_lt)
      rw [hcf1, Nat.one_mul] at h2r_eq; omega
    rw [if_pos hge]
    obtain ⟨j1, rj1, hpcj1, hmj1, hrj1⟩ := step_br_ex (regions := regions) (s := sh) (idx := 620) (target := 630) (by omega) hpc_sh dec_620 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7_sh, hcf1, getReg_x0, if_pos (by decide), hpc_sh]
          rw [show (40 : BitVec 13) = BitVec.ofNat 13 40 from rfl]
          exact congrArg sh.setPC (pc_branch_fwd (idx := 620) (target := 630) (off := 40) (by decide) (by decide)))
    obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ := hdo_inc hpcj1
      (fun r' hr h1 => (hrj1 r').trans (hcs_sh r' hr h1))
      (hmem_sh_sd.trans (MemExcept.of_mem_eq hmj1 _))
      (by rw [show rdW j1 (sb + 56) = rdW sh (sb + 56) by simp [rdW, MachineState.getMem, hmj1]]; exact (hsh_hdr 56 (Or.inl rfl)).trans hra56)
      (by rw [show rdW j1 (sb + 248) = rdW sh (sb + 248) by simp [rdW, MachineState.getMem, hmj1]]; exact (hsh_hdr 248 (Or.inr rfl)).trans hpq248)
      (by rw [show getS j1 pq (2 * L) = getS sd pq (2 * L) from getS_congr fun j hj => by
        rw [show rdW j1 (pq + 8 * j) = rdW sh (pq + 8 * j) by simp [rdW, MachineState.getMem, hmj1]]
        rw [hmem_sh.rdW_eq (by omega) (by rcases hpq_tb with h|h <;> omega)]
        simp [rdW, MachineState.getMem, hmp10_sd]]; exact hq_sd)
    refine ⟨sf, (((GuardedRunsLe.of_exact r_pre_p).thenDo rsh).thenDo ((GuardedRunsLe.of_exact rj1).thenDo rf)).mono (by omega) (by simp only [instructionCycles]; omega), hpcf, hregf, hraf, hmf, hSf⟩

private theorem rdiv_neg_tail {regions : MemoryRegions} {sd t6 : State} {pq L sb tb ret : Nat}
    {q r denV : Int}
    (hpq : BufOk regions pq (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hpq_tb : pq + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 45 * (8 * L) ≤ pq)
    (hpq_hdr : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hneg : r < 0) (hden_pos : 0 < denV) (hrbnd : |r| < denV)
    (hdenV_lt : denV < 2 ^ (64 * L - 1))
    (hq_abs_lt : |q| + 1 < 2 ^ (64 * (2 * L) - 1))
    (ht6_mem : t6.mem = sd.mem)
    (hpct6 : t6.pc = BitVec.ofNat 64 (4096 + 4 * 597))
    (hx5_t6 : t6.getReg .x5 = rdW sd (tb + 6 * (8 * L) + 8 * L))
    (htop_r_slt : (rdW sd (tb + 6 * (8 * L) + 8 * L)).slt 0#64 = decide (r < 0))
    (htr_s : getS sd (tb + 6 * (8 * L)) (L + 1) = r)
    (htdent_sd : getU sd (tb + 42 * (8 * L)) L = denV.toNat)
    (hq_sd : getS sd pq (2 * L) = q)
    (hra56 : rdW sd (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hpq248 : rdW sd (sb + 248) = BitVec.ofNat 64 pq)
    (hx9 : t6.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : t6.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : t6.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : t6.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ sf : State, GuardedRunsLe regions t6 sf (88 + 70 * L) (88 + 70 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r', IsCalleeSaved r' → r' ≠ .x1 → sf.getReg r' = t6.getReg r') ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      MemExcept sd sf (RdivMod pq L sb tb) ∧
      getS sf pq (2 * L) = (if denV < 2 * (-r) then q - 1 else q) := by
  let tr := tb + 6 * (8 * L)
  let tse := tb + 14 * (8 * L)
  let tsf := tb + 15 * (8 * L)
  let tdent := tb + 42 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hq_lt := hpq.lt_pow64
  have htr_lt := h_tr.lt_pow64; have hse_lt := h_tse.lt_pow64; have hsf_lt := h_tsf.lt_pow64
  have hdent_lt := h_tdent.lt_pow64
  have htb_lt : tb + 43 * (8 * L) ≤ 2 ^ 64 := by omega
  obtain ⟨n0, rn0, hpcn0, hmn0, hrn0⟩ := step_br_ex (regions := regions) (s := t6) (idx := 597) (target := 643) (by omega) hpct6 dec_597 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx5_t6, getReg_x0, htop_r_slt, decide_eq_true hneg]; simp only [ite_true, hpct6]
        rw [show (184 : BitVec 13) = BitVec.ofNat 13 184 from rfl]
        exact congrArg t6.setPC (pc_branch_fwd (idx := 597) (target := 643) (off := 184) (by decide) (by decide)))
  have h22_n0 := (hrn0 .x22).trans hx22
  have h18_n0 := (hrn0 .x18).trans hx18
  have h9_n0 := (hrn0 .x9).trans hx9
  have h21_n0 := (hrn0 .x21).trans hx21
  obtain ⟨n1, rn1, hpcn1, hmn1, hx10_n1, hrn1⟩ := step_alu_ex (regions := regions) (s := n0) (idx := 643) (rd := .x10) (val := 15#64) (by omega) hpcn0 dec_643 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n2, rn2, hpcn2, hmn2, hx10_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 644) (rd := .x10) (val := BitVec.ofNat 64 (15 * (8 * L))) (by omega) hpcn1 dec_644 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_n1, (hrn1 .x18 (by decide)).trans h18_n0, show (15#64 : BitVec 64) = BitVec.ofNat 64 15 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx10_n3, hrn3⟩ := step_alu_ex (regions := regions) (s := n2) (idx := 645) (rd := .x10) (val := BitVec.ofNat 64 tsf) (by omega) hpcn2 dec_645 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans h22_n0), hx10_n2, bv64_add]) (by decide)
  obtain ⟨n4, rn4, hpcn4, hmn4, hx11_n4, hrn4⟩ := step_alu_ex (regions := regions) (s := n3) (idx := 646) (rd := .x11) (val := 6#64) (by omega) hpcn3 dec_646 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n5, rn5, hpcn5, hmn5, hx11_n5, hrn5⟩ := step_alu_ex (regions := regions) (s := n4) (idx := 647) (rd := .x11) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpcn4 dec_647 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_n4, (hrn4 .x18 (by decide)).trans ((hrn3 .x18 (by decide)).trans ((hrn2 .x18 (by decide)).trans ((hrn1 .x18 (by decide)).trans h18_n0))), show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨n6, rn6, hpcn6, hmn6, hx11_n6, hrn6⟩ := step_alu_ex (regions := regions) (s := n5) (idx := 648) (rd := .x11) (val := BitVec.ofNat 64 tr) (by omega) hpcn5 dec_648 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn5 .x22 (by decide)).trans ((hrn4 .x22 (by decide)).trans ((hrn3 .x22 (by decide)).trans ((hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans h22_n0)))), hx11_n5, bv64_add]) (by decide)
  obtain ⟨n7, rn7, hpcn7, hmn7, hx12_n7, hrn7⟩ := step_alu_ex (regions := regions) (s := n6) (idx := 649) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcn6 dec_649 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn6 .x9 (by decide)).trans ((hrn5 .x9 (by decide)).trans ((hrn4 .x9 (by decide)).trans ((hrn3 .x9 (by decide)).trans ((hrn2 .x9 (by decide)).trans ((hrn1 .x9 (by decide)).trans h9_n0))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨n8, rn8, hpcn8, hmn8, hx1_n8, hrn8⟩ := step_jal_ex (regions := regions) (s := n7) (idx := 650) (target := lbl_bi_neg) (by omega) hpcn7 dec_650 (pc_jal_bwd (off := 2095028) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
  have hmn8_sd : n8.mem = sd.mem := hmn8.trans (hmn7.trans (hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans (hmn1.trans (hmn0.trans ht6_mem))))))))
  obtain ⟨ng, rng, hpc_ng, hreg_ng, hmem_ng, hUng⟩ :=
    run_bi_neg h_tsf ((h_tr.sub (off := 0) (n := L) (by omega)).toRead |> fun h => by simpa using h) (Or.inr (by omega)) (by omega) (by omega) hpcn8 hx1_n8
      ((hrn8 .x10 (by decide)).trans ((hrn7 .x10 (by decide)).trans ((hrn6 .x10 (by decide)).trans ((hrn5 .x10 (by decide)).trans ((hrn4 .x10 (by decide)).trans hx10_n3)))))
      ((hrn8 .x11 (by decide)).trans ((hrn7 .x11 (by decide)).trans hx11_n6))
      ((hrn8 .x12 (by decide)).trans hx12_n7)
  have htsf_val : getU ng tsf L = (-r).toNat := by
    rw [hUng, show getU n8 tr L = getU sd tr L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmn8_sd]]
    have hrb := abs_lt.mp hrbnd
    have h_u := getU_split_top sd tr (L + 1) (by omega)
    have h_u' : getU sd tr (L + 1) = getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) := by simpa using h_u
    have hp : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hlo_lt := getU_lt sd tr L
    have htop1 : (rdW sd (tr + 8 * L)).toNat = 2 ^ 64 - 1 := by
      have hslt : (rdW sd (tr + 8 * L)).slt 0#64 = true :=
        (top_word_slt_zero_iff (s := sd) (pr := tr) (L := L)).mpr (by rw [htr_s]; exact hneg)
      simp only [BitVec.slt, decide_eq_true_iff] at hslt
      have hw := (rdW sd (tr + 8 * L)).isLt
      have hneg_w : 2 ^ 63 ≤ (rdW sd (tr + 8 * L)).toNat := by
        simp only [BitVec.toInt, BitVec.toNat_ofNat] at hslt
        split_ifs at hslt <;> omega
      have hge_h : ¬(getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) < 2 ^ (64 * (L + 1) - 1)) := by
        rw [show 64 * (L + 1) - 1 = 63 + 64 * L by omega, Nat.pow_add]
        exact not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ hneg_w) (Nat.le_add_left _ _))
      have hP_half : 2 ^ (64 * L - 1) ≤ 2 ^ (64 * L) := Nat.pow_le_pow_right (by omega) (by omega)
      have hrb' : -(2 ^ (64 * L - 1) : Int) < r := by linarith
      rw [← htr_s] at hrb'; unfold getS at hrb'; dsimp only at hrb'; rw [h_u', ite_eq_right hge_h, hp] at hrb'
      by_contra hne
      have hle2 : (rdW sd (tr + 8 * L)).toNat + 2 ≤ 2 ^ 64 := by omega
      have hmul_le := Nat.mul_le_mul_right (2 ^ (64 * L)) hle2
      have hlt_tot : getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) + 2 ^ (64 * L) < 2 ^ (64 * (L + 1)) :=
        calc getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) + 2 ^ (64 * L)
            < 2 ^ (64 * L) + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) + 2 ^ (64 * L) := Nat.add_lt_add_right (Nat.add_lt_add_right hlo_lt _) _
          _ = ((rdW sd (tr + 8 * L)).toNat + 2) * 2 ^ (64 * L) := by ring
          _ ≤ 2 ^ 64 * 2 ^ (64 * L) := hmul_le
          _ = 2 ^ (64 * (L + 1)) := hp.symm
      have hltZ : ((getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) + 2 ^ (64 * L) : Nat) : Int) < ((2 ^ (64 * (L + 1)) : Nat) : Int) := by exact_mod_cast hlt_tot
      have hP_hZ : ((2 ^ (64 * L - 1) : Nat) : Int) ≤ ((2 ^ (64 * L) : Nat) : Int) := by exact_mod_cast hP_half
      push_cast at hltZ hP_hZ hrb'; linarith
    have hpos_r : (getU sd tr L : Int) + (-r) = ((2 ^ (64 * L) : Nat) : Int) := by
      have hge_h : ¬(getU sd tr L + (2 ^ 64 - 1) * 2 ^ (64 * L) < 2 ^ (64 * (L + 1) - 1)) := by
        rw [show 64 * (L + 1) - 1 = 63 + 64 * L by omega, Nat.pow_add]
        exact not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 63 ≤ 2 ^ 64 - 1)) (Nat.le_add_left _ _))
      rw [← htr_s]; unfold getS; dsimp only; rw [h_u', htop1, ite_eq_right hge_h, hp]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by decide : 1 ≤ 2 ^ 64)]; push_cast; ring
    have hlo_pos : 0 < getU sd tr L := by
      have hP_half : ((2 ^ (64 * L - 1) : Nat) : Int) ≤ ((2 ^ (64 * L) : Nat) : Int) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 64 * L - 1 ≤ 64 * L)
      push_cast at hpos_r hP_half
      have hlt_u : (0 : Int) < (getU sd tr L : Int) := by linarith [hrb.1, hdenV_lt]
      exact_mod_cast hlt_u
    have hsub_lt : 2 ^ (64 * L) - getU sd tr L < 2 ^ (64 * L) := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    have hsubZ : ((2 ^ (64 * L) - getU sd tr L : Nat) : Int) = -r := by
      rw [Nat.cast_sub hlo_lt.le]; linarith
    omega
  have hcs_ng : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → ng.getReg r' = t6.getReg r' := fun r' hr h1 => by
    have hn : IsNotLeafTemp r' ∧ r' ≠ .x10 ∧ r' ≠ .x11 ∧ r' ≠ .x12 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_ng r' hn.1).trans ((hrn8 r' h1).trans ((hrn7 r' hn.2.2.2).trans ((hrn6 r' hn.2.2.1).trans
      ((hrn5 r' hn.2.2.1).trans ((hrn4 r' hn.2.2.1).trans ((hrn3 r' hn.2.1).trans ((hrn2 r' hn.2.1).trans
        ((hrn1 r' hn.2.1).trans ((hrn0 r').trans (by rfl))))))))))
  have h22_ng := (hcs_ng .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_ng := (hcs_ng .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_ng := (hcs_ng .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  -- 651..671 shl1_loop(T_SE, T_SF, L)
  obtain ⟨s1', rs1, hpcs1, hms1, hx10_s1, hrs1⟩ := step_alu_ex (regions := regions) (s := ng) (idx := 651) (rd := .x10) (val := 14#64) (by omega) hpc_ng dec_651 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨s2', rs2, hpcs2, hms2, hx10_s2, hrs2⟩ := step_alu_ex (regions := regions) (s := s1') (idx := 652) (rd := .x10) (val := BitVec.ofNat 64 (14 * (8 * L))) (by omega) hpcs1 dec_652 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_s1, (hrs1 .x18 (by decide)).trans h18_ng, show (14#64 : BitVec 64) = BitVec.ofNat 64 14 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s3', rs3, hpcs3, hms3, hx10_s3, hrs3⟩ := step_alu_ex (regions := regions) (s := s2') (idx := 653) (rd := .x10) (val := BitVec.ofNat 64 tse) (by omega) hpcs2 dec_653 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs2 .x22 (by decide)).trans ((hrs1 .x22 (by decide)).trans h22_ng), hx10_s2, bv64_add]) (by decide)
  obtain ⟨s4', rs4, hpcs4, hms4, hx11_s4, hrs4⟩ := step_alu_ex (regions := regions) (s := s3') (idx := 654) (rd := .x11) (val := 15#64) (by omega) hpcs3 dec_654 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨s5', rs5, hpcs5, hms5, hx11_s5, hrs5⟩ := step_alu_ex (regions := regions) (s := s4') (idx := 655) (rd := .x11) (val := BitVec.ofNat 64 (15 * (8 * L))) (by omega) hpcs4 dec_655 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_s4, (hrs4 .x18 (by decide)).trans ((hrs3 .x18 (by decide)).trans ((hrs2 .x18 (by decide)).trans ((hrs1 .x18 (by decide)).trans h18_ng))), show (15#64 : BitVec 64) = BitVec.ofNat 64 15 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨s6', rs6, hpcs6, hms6, hx11_s6, hrs6⟩ := step_alu_ex (regions := regions) (s := s5') (idx := 656) (rd := .x11) (val := BitVec.ofNat 64 tsf) (by omega) hpcs5 dec_656 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs5 .x22 (by decide)).trans ((hrs4 .x22 (by decide)).trans ((hrs3 .x22 (by decide)).trans ((hrs2 .x22 (by decide)).trans ((hrs1 .x22 (by decide)).trans h22_ng)))), hx11_s5, bv64_add]) (by decide)
  obtain ⟨s7', rs7, hpcs7, hms7, hx13_s7, hrs7⟩ := step_alu_ex (regions := regions) (s := s6') (idx := 657) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcs6 dec_657 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs6 .x9 (by decide)).trans ((hrs5 .x9 (by decide)).trans ((hrs4 .x9 (by decide)).trans ((hrs3 .x9 (by decide)).trans ((hrs2 .x9 (by decide)).trans ((hrs1 .x9 (by decide)).trans h9_ng))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s8', rs8, hpcs8, hms8, hx5_s8, hrs8⟩ := step_alu_ex (regions := regions) (s := s7') (idx := 658) (rd := .x5) (val := 0#64) (by omega) hpcs7 dec_658 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s9', rs9, hpcs9, hms9, hx7_s9, hrs9⟩ := step_alu_ex (regions := regions) (s := s8') (idx := 659) (rd := .x7) (val := 0#64) (by omega) hpcs8 dec_659 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hms9_ng : s9'.mem = ng.mem := hms9.trans (hms8.trans (hms7.trans (hms6.trans (hms5.trans (hms4.trans (hms3.trans (hms2.trans hms1)))))))
  obtain ⟨sh, rsh, hpc_sh, hreg_sh, hmem_sh, cf, hcf_le, hx7_sh, hsh_eq⟩ :=
    shl1_loop h_tse h_tsf.toRead (Or.inl (by omega)) (by omega) (lp := 660) (idxEnd := 672) (by decide) 48 (by decide) (by decide) 2097108 (by decide) (by decide) (by decide)
      dec_660 dec_661 dec_662 dec_663 dec_664 dec_665 dec_666 dec_667 dec_668 dec_669 dec_670 dec_671 L 0 0 s9' s9' (by omega) (by omega) hpcs9
      ((hrs9 .x5 (by decide)).trans hx5_s8) hx7_s9
      ((hrs9 .x10 (by decide)).trans ((hrs8 .x10 (by decide)).trans ((hrs7 .x10 (by decide)).trans ((hrs6 .x10 (by decide)).trans ((hrs5 .x10 (by decide)).trans ((hrs4 .x10 (by decide)).trans hx10_s3))))))
      ((hrs9 .x11 (by decide)).trans ((hrs8 .x11 (by decide)).trans ((hrs7 .x11 (by decide)).trans hx11_s6)))
      ((hrs9 .x13 (by decide)).trans ((hrs8 .x13 (by decide)).trans hx13_s7))
      (fun _ _ _ => rfl) (by simp [getU_zero])
  have h2a_eq : getU sh tse L + cf * 2 ^ (64 * L) = 2 * (-r).toNat := by
    rw [hsh_eq, show getU s9' tsf L = getU ng tsf L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hms9_ng], htsf_val]
  have hcs_sh : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → sh.getReg r' = t6.getReg r' := fun r' hr h1 => by
    have hn : r' ≠ .x5 ∧ r' ≠ .x6 ∧ r' ≠ .x7 ∧ r' ≠ .x10 ∧ r' ≠ .x11 ∧ r' ≠ .x13 ∧ r' ≠ .x28 ∧ r' ≠ .x29 ∧ r' ≠ .x30 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_sh r' hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2).trans
      ((hrs9 r' hn.2.2.1).trans ((hrs8 r' hn.1).trans ((hrs7 r' hn.2.2.2.2.2.1).trans ((hrs6 r' hn.2.2.2.2.1).trans
        ((hrs5 r' hn.2.2.2.2.1).trans ((hrs4 r' hn.2.2.2.2.1).trans ((hrs3 r' hn.2.2.2.1).trans ((hrs2 r' hn.2.2.2.1).trans
          ((hrs1 r' hn.2.2.2.1).trans (hcs_ng r' hr h1))))))))))
  have hmem_sh_sd : MemExcept sd sh (RdivMod pq L sb tb) :=
    (MemExcept.of_mem_eq hmn8_sd _).trans ((MemExcept.of_memOnlyIn hmem_ng fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))).trans
      ((MemExcept.of_mem_eq hms9_ng _).trans (MemExcept.of_memOnlyIn hmem_sh fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  have hsh_hdr : ∀ off, (off = 56 ∨ off = 248) → rdW sh (sb + off) = rdW sd (sb + off) := fun off hoff => by
    rw [hmem_sh.rdW_eq (by rcases hoff with rfl|rfl <;> omega) (by rcases htb_hdr with h|h <;> rcases hoff with rfl|rfl <;> omega)]
    rw [show rdW s9' (sb + off) = rdW ng (sb + off) by simp [rdW, MachineState.getMem, hms9_ng]]
    rw [hmem_ng.rdW_eq (by rcases hoff with rfl|rfl <;> omega) (by rcases htb_hdr with h|h <;> rcases hoff with rfl|rfl <;> omega)]
    simp [rdW, MachineState.getMem, hmn8_sd]
  have hsh_q : getS sh pq (2 * L) = q := by
    rw [show getS sh pq (2 * L) = getS sd pq (2 * L) from getS_congr fun j hj => by
      rw [hmem_sh.rdW_eq (by omega) (by rcases hpq_tb with h|h <;> omega)]
      rw [show rdW s9' (pq + 8 * j) = rdW ng (pq + 8 * j) by simp [rdW, MachineState.getMem, hms9_ng]]
      rw [hmem_ng.rdW_eq (by omega) (by rcases hpq_tb with h|h <;> omega)]
      simp [rdW, MachineState.getMem, hmn8_sd]]
    exact hq_sd
  have r_pre_n' := ((GuardedRunsLe.of_exact ((((((((rn0.thenDo rn1).thenDo rn2).thenDo rn3).thenDo rn4).thenDo rn5).thenDo rn6).thenDo rn7).thenDo rn8)).thenDo rng).thenDo
    ((GuardedRunsLe.of_exact ((((((((rs1.thenDo rs2).thenDo rs3).thenDo rs4).thenDo rs5).thenDo rs6).thenDo rs7).thenDo rs8).thenDo rs9)).thenDo rsh)
  have hdo_dec : ∀ {u : State}, u.pc = BitVec.ofNat 64 (4096 + 4 * 682) →
      (∀ r', IsCalleeSaved r' → r' ≠ .x1 → u.getReg r' = t6.getReg r') →
      MemExcept sd u (RdivMod pq L sb tb) →
      rdW u (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW u (sb + 248) = BitVec.ofNat 64 pq →
      getS u pq (2 * L) = q →
      ∃ sf : State, GuardedRunsLe regions u sf (8 + 22 * L) (8 + 22 * L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r', IsCalleeSaved r' → r' ≠ .x1 → sf.getReg r' = t6.getReg r') ∧
        sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        MemExcept sd sf (RdivMod pq L sb tb) ∧
        getS sf pq (2 * L) = q - 1 := fun {u} hpcu hregu hmemu hra56 hpq248 hqu => by
    have h21_u := (hregu .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h9_u := (hregu .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    obtain ⟨i1, ri1, hpci1, hmi1, hx5_i1, hri1⟩ := step_ld_ex (regions := regions) (s := u) (idx := 682) (addr := sb + 248) (by omega) hpcu dec_682 (by rw [h21_u, show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (off := 248) (by decide)]) (hhdr.toRead.word (show 31 < 32 by decide)).1 (hhdr.toRead.word (show 31 < 32 by decide)).2.1 (hhdr.toRead.word (show 31 < 32 by decide)).2.2 (by decide)
    obtain ⟨i2, ri2, hpci2, hmi2, hx6_i2, hri2⟩ := step_alu_ex (regions := regions) (s := i1) (idx := 683) (rd := .x6) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpci1 dec_683 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hri1 .x9 (by decide)).trans h9_u, bv64_slli1 (by omega)]) (by decide)
    obtain ⟨i3, ri3, hpci3, hmi3, hx7_i3, hri3⟩ := step_alu_ex (regions := regions) (s := i2) (idx := 684) (rd := .x7) (val := 1#64) (by omega) hpci2 dec_684 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    obtain ⟨i4, ri4, hpci4, hmi4, hx28_i4, hri4⟩ := step_alu_ex (regions := regions) (s := i3) (idx := 685) (rd := .x28) (val := 0#64) (by omega) hpci3 dec_685 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    have hmi4_u : i4.mem = u.mem := hmi4.trans (hmi3.trans (hmi2.trans hmi1))
    obtain ⟨decf, rdec, hpc_dec, hreg_dec, hmem_dec, hdec_eq⟩ :=
      dec_loop hpq (by omega) (lp := 686) (idxEnd := 696) (by omega) 40 (by decide) (by decide) 2097116 (by decide) (by decide) (by decide)
        dec_686 dec_687 dec_688 dec_689 dec_690 dec_691 dec_692 dec_693 dec_694 dec_695 (2 * L) 0 1 i4 i4 (by omega) (by omega) hpci4
        ((hri4 .x5 (by decide)).trans ((hri3 .x5 (by decide)).trans ((hri2 .x5 (by decide)).trans (hx5_i1.trans hpq248))))
        ((hri4 .x6 (by decide)).trans ((hri3 .x6 (by decide)).trans hx6_i2))
        ((hri4 .x7 (by decide)).trans hx7_i3) hx28_i4 (fun _ _ _ => rfl) (by simp [getU_zero])
    have hq_dec : getS decf pq (2 * L) = q - 1 := by
      have hq4 : getS i4 pq (2 * L) = q := by rw [show getS i4 pq (2 * L) = getS u pq (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmi4_u], hqu]
      have hdec_s := getS_dec_eq (s := i4) (s' := decf) (by omega) hdec_eq (by rw [hq4]; linarith [neg_abs_le q, hq_abs_lt])
      rw [hq4] at hdec_s; exact hdec_s
    have hcs_dec : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → decf.getReg r' = t6.getReg r' := fun r' hr h1 => by
      have hn : r' ≠ .x5 ∧ r' ≠ .x6 ∧ r' ≠ .x7 ∧ r' ≠ .x28 ∧ r' ≠ .x29 ∧ r' ≠ .x30 ∧ r' ≠ .x31 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_dec r' hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2).trans
        ((hri4 r' hn.2.2.2.1).trans ((hri3 r' hn.2.2.1).trans ((hri2 r' hn.2.1).trans ((hri1 r' hn.1).trans (hregu r' hr h1)))))
    obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ := rdiv_epilogue hhdr hret hpc_dec ((hcs_dec .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      (by rw [hmem_dec.rdW_eq (by omega) (by rcases hpq_hdr with h|h <;> omega), show rdW i4 (sb + 56) = rdW u (sb + 56) by simp [rdW, MachineState.getMem, hmi4_u]]; exact hra56) hq_dec
    refine ⟨sf, (((GuardedRunsLe.of_exact (((ri1.thenDo ri2).thenDo ri3).thenDo ri4)).thenDo rdec).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r' hr h1 => (hregf r' hr h1).trans (hcs_dec r' hr h1), hraf,
      hmemu.trans ((MemExcept.of_mem_eq hmi4_u _).trans ((MemExcept.of_memOnlyIn hmem_dec fun a h1 h2 => Or.inl ⟨by omega, by omega⟩).trans (MemExcept.of_mem_eq hmf _))), hSf⟩
  by_cases hcf : cf = 0
  · obtain ⟨j1, rj1, hpcj1, hmj1, hrj1⟩ := step_br_ex (regions := regions) (s := sh) (idx := 672) (target := 673) (by omega) hpc_sh dec_672 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7_sh, hcf, getReg_x0]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hpc_sh]; exact congrArg sh.setPC (pc_add4 672))
    have h22_j1 := (hrj1 .x22).trans ((hcs_sh .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
    have h18_j1 := (hrj1 .x18).trans ((hcs_sh .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
    have h9_j1 := (hrj1 .x9).trans ((hcs_sh .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
    obtain ⟨k1, rk1, hpck1, hmk1, hx10_k1, hrk1⟩ := step_alu_ex (regions := regions) (s := j1) (idx := 673) (rd := .x10) (val := 14#64) (by omega) hpcj1 dec_673 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨k2, rk2, hpck2, hmk2, hx10_k2, hrk2⟩ := step_alu_ex (regions := regions) (s := k1) (idx := 674) (rd := .x10) (val := BitVec.ofNat 64 (14 * (8 * L))) (by omega) hpck1 dec_674 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_k1, (hrk1 .x18 (by decide)).trans h18_j1, show (14#64 : BitVec 64) = BitVec.ofNat 64 14 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨k3, rk3, hpck3, hmk3, hx10_k3, hrk3⟩ := step_alu_ex (regions := regions) (s := k2) (idx := 675) (rd := .x10) (val := BitVec.ofNat 64 tse) (by omega) hpck2 dec_675 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk2 .x22 (by decide)).trans ((hrk1 .x22 (by decide)).trans h22_j1), hx10_k2, bv64_add]) (by decide)
    obtain ⟨k4, rk4, hpck4, hmk4, hx11_k4, hrk4⟩ := step_alu_ex (regions := regions) (s := k3) (idx := 676) (rd := .x11) (val := 42#64) (by omega) hpck3 dec_676 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨k5, rk5, hpck5, hmk5, hx11_k5, hrk5⟩ := step_alu_ex (regions := regions) (s := k4) (idx := 677) (rd := .x11) (val := BitVec.ofNat 64 (42 * (8 * L))) (by omega) hpck4 dec_677 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_k4, (hrk4 .x18 (by decide)).trans ((hrk3 .x18 (by decide)).trans ((hrk2 .x18 (by decide)).trans ((hrk1 .x18 (by decide)).trans h18_j1))), show (42#64 : BitVec 64) = BitVec.ofNat 64 42 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨k6, rk6, hpck6, hmk6, hx11_k6, hrk6⟩ := step_alu_ex (regions := regions) (s := k5) (idx := 678) (rd := .x11) (val := BitVec.ofNat 64 tdent) (by omega) hpck5 dec_678 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk5 .x22 (by decide)).trans ((hrk4 .x22 (by decide)).trans ((hrk3 .x22 (by decide)).trans ((hrk2 .x22 (by decide)).trans ((hrk1 .x22 (by decide)).trans h22_j1)))), hx11_k5, bv64_add]) (by decide)
    obtain ⟨k7, rk7, hpck7, hmk7, hx12_k7, hrk7⟩ := step_alu_ex (regions := regions) (s := k6) (idx := 679) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpck6 dec_679 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk6 .x9 (by decide)).trans ((hrk5 .x9 (by decide)).trans ((hrk4 .x9 (by decide)).trans ((hrk3 .x9 (by decide)).trans ((hrk2 .x9 (by decide)).trans ((hrk1 .x9 (by decide)).trans h9_j1))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨k8, rk8, hpck8, hmk8, hx1_k8, hrk8⟩ := step_jal_ex (regions := regions) (s := k7) (idx := 680) (target := lbl_bi_cmp_u) (by omega) hpck7 dec_680 (pc_jal_bwd (off := 2095260) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_u])) (by decide)
    have hmk8_sh : k8.mem = sh.mem := hmk8.trans (hmk7.trans (hmk6.trans (hmk5.trans (hmk4.trans (hmk3.trans (hmk2.trans (hmk1.trans hmj1)))))))
    obtain ⟨cmp, rcmp, hpc_cmp, hmcmp, hreg_cmp, hx10_cmp⟩ :=
      run_bi_cmp_u h_tse.toRead h_tdent.toRead (by omega) (by omega) hpck8 hx1_k8
        ((hrk8 .x10 (by decide)).trans ((hrk7 .x10 (by decide)).trans ((hrk6 .x10 (by decide)).trans ((hrk5 .x10 (by decide)).trans ((hrk4 .x10 (by decide)).trans hx10_k3)))))
        ((hrk8 .x11 (by decide)).trans ((hrk7 .x11 (by decide)).trans hx11_k6))
        ((hrk8 .x12 (by decide)).trans hx12_k7)
    have hcs_cmp : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → cmp.getReg r' = t6.getReg r' := fun r' hr h1 => by
      have hn : IsNotLeafTemp r' ∧ r' ≠ .x10 ∧ r' ≠ .x11 ∧ r' ≠ .x12 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hreg_cmp r' hn.1 hn.2.1).trans ((hrk8 r' h1).trans ((hrk7 r' hn.2.2.2).trans ((hrk6 r' hn.2.2.1).trans
        ((hrk5 r' hn.2.2.1).trans ((hrk4 r' hn.2.2.1).trans ((hrk3 r' hn.2.1).trans ((hrk2 r' hn.2.1).trans
          ((hrk1 r' hn.2.1).trans ((hrj1 r').trans (hcs_sh r' hr h1))))))))))
    have hcmp_mem : cmp.mem = sh.mem := hmcmp.trans hmk8_sh
    have htse_eq : getU k8 tse L = (2 * (-r)).toNat := by
      rw [show getU k8 tse L = getU sh tse L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmk8_sh]]
      rw [hcf, Nat.zero_mul, Nat.add_zero] at h2a_eq; omega
    have hden_k8 : getU k8 tdent L = denV.toNat := by
      rw [show getU k8 tdent L = getU sd tdent L from getU_congr fun j hj => by
        rw [show rdW k8 (tdent + 8 * j) = rdW sh (tdent + 8 * j) by simp [rdW, MachineState.getMem, hmk8_sh]]
        rw [hmem_sh.rdW_eq (by omega) (Or.inr (by omega))]
        rw [show rdW s9' (tdent + 8 * j) = rdW ng (tdent + 8 * j) by simp [rdW, MachineState.getMem, hms9_ng]]
        rw [hmem_ng.rdW_eq (by omega) (Or.inr (by omega))]
        rw [show rdW n8 (tdent + 8 * j) = rdW sd (tdent + 8 * j) by simp [rdW, MachineState.getMem, hmn8_sd]]]
      exact htdent_sd
    have hcmp_v : cmp.getReg .x10 = (if (2 * (-r)).toNat < denV.toNat then BitVec.ofInt 64 (-1) else if denV.toNat < (2 * (-r)).toNat then 1#64 else 0#64) := by
      rw [hx10_cmp, htse_eq, hden_k8]
    have hmem_cmp_sd : MemExcept sd cmp (RdivMod pq L sb tb) := hmem_sh_sd.trans (MemExcept.of_mem_eq hcmp_mem _)
    have r_mid := (r_pre_n'.thenDo (GuardedRunsLe.of_exact ((((((((rj1.thenDo rk1).thenDo rk2).thenDo rk3).thenDo rk4).thenDo rk5).thenDo rk6).thenDo rk7).thenDo rk8))).thenDo rcmp
    by_cases hgt : denV < 2 * (-r)
    · rw [if_pos hgt]
      have hbltf : (0#64).slt (cmp.getReg .x10) = true := by
        rw [hcmp_v, if_neg (by omega), if_pos (by omega)]; decide
      obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 681) (target := 682) (by omega) hpc_cmp dec_681 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [getReg_x0]; have : ¬((0#64).slt (cmp.getReg .x10) = false) := by rw [hbltf]; decide
            rw [if_neg (by rw [hbltf]; decide), hpc_cmp]; exact congrArg cmp.setPC (pc_add4 681))
      obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ := hdo_dec hpcb2
        (fun r' hr h1 => (hrb2 r').trans (hcs_cmp r' hr h1))
        (hmem_cmp_sd.trans (MemExcept.of_mem_eq hmb2 _))
        (by rw [show rdW b2 (sb + 56) = rdW sh (sb + 56) by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]]; exact (hsh_hdr 56 (Or.inl rfl)).trans hra56)
        (by rw [show rdW b2 (sb + 248) = rdW sh (sb + 248) by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]]; exact (hsh_hdr 248 (Or.inr rfl)).trans hpq248)
        (by rw [show getS b2 pq (2 * L) = getS sh pq (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]]; exact hsh_q)
      refine ⟨sf, ((r_mid.thenDo (GuardedRunsLe.of_exact rb2)).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf, hregf, hraf, hmf, hSf⟩
    · rw [ite_eq_right hgt]
      obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 681) (target := 696) (by omega) hpc_cmp dec_681 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [getReg_x0, hcmp_v]
            have hf : (0#64).slt (if (2 * (-r)).toNat < denV.toNat then BitVec.ofInt 64 (-1) else if denV.toNat < (2 * (-r)).toNat then 1#64 else 0#64) = false := by
              by_cases hlt1 : (2 * (-r)).toNat < denV.toNat
              · rw [ite_eq_left hlt1]; decide
              · rw [ite_eq_right hlt1, ite_eq_right (by omega)]; decide
            rw [hf]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc_cmp]
            rw [show (60 : BitVec 13) = BitVec.ofNat 13 60 from rfl]
            exact congrArg cmp.setPC (pc_branch_fwd (idx := 681) (target := 696) (off := 60) (by decide) (by decide)))
      obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ := rdiv_epilogue (val := q) hhdr hret hpcb2 ((hrb2 .x21).trans ((hcs_cmp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))
        (by rw [show rdW b2 (sb + 56) = rdW sh (sb + 56) by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]]; exact (hsh_hdr 56 (Or.inl rfl)).trans hra56)
        ((show getS b2 pq (2 * L) = getS sh pq (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmb2.trans hcmp_mem]).trans hsh_q)
      refine ⟨sf, ((r_mid.thenDo (GuardedRunsLe.of_exact rb2)).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
        fun r' hr h1 => (hregf r' hr h1).trans ((hrb2 r').trans (hcs_cmp r' hr h1)), hraf,
        hmem_cmp_sd.trans (MemExcept.of_mem_eq (hmf.trans hmb2) _), hSf⟩
  · have hcf1 : cf = 1 := by omega
    have hgt : denV < 2 * (-r) := by
      have hpow_le : 2 ^ (64 * L - 1) ≤ 2 ^ (64 * L) := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 64 * L - 1 ≤ 64 * L)
      have hdv_nat : denV.toNat < 2 ^ (64 * L - 1) := by
        have h1 : (denV.toNat : Int) = denV := Int.toNat_of_nonneg hden_pos.le
        exact_mod_cast (h1.trans_lt hdenV_lt)
      rw [hcf1, Nat.one_mul] at h2a_eq; omega
    rw [if_pos hgt]
    obtain ⟨j1, rj1, hpcj1, hmj1, hrj1⟩ := step_br_ex (regions := regions) (s := sh) (idx := 672) (target := 682) (by omega) hpc_sh dec_672 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7_sh, hcf1, getReg_x0, if_pos (by decide), hpc_sh]
          rw [show (40 : BitVec 13) = BitVec.ofNat 13 40 from rfl]
          exact congrArg sh.setPC (pc_branch_fwd (idx := 672) (target := 682) (off := 40) (by decide) (by decide)))
    obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ := hdo_dec hpcj1
      (fun r' hr h1 => (hrj1 r').trans (hcs_sh r' hr h1))
      (hmem_sh_sd.trans (MemExcept.of_mem_eq hmj1 _))
      (by rw [show rdW j1 (sb + 56) = rdW sh (sb + 56) by simp [rdW, MachineState.getMem, hmj1]]; exact (hsh_hdr 56 (Or.inl rfl)).trans hra56)
      (by rw [show rdW j1 (sb + 248) = rdW sh (sb + 248) by simp [rdW, MachineState.getMem, hmj1]]; exact (hsh_hdr 248 (Or.inr rfl)).trans hpq248)
      (by rw [show getS j1 pq (2 * L) = getS sh pq (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmj1]]; exact hsh_q)
    refine ⟨sf, (r_pre_n'.thenDo ((GuardedRunsLe.of_exact rj1).thenDo rf)).mono (by omega) (by simp only [instructionCycles]; omega), hpcf, hregf, hraf, hmf, hSf⟩

private theorem num_gt_neg_2L {s : State} {num L : Nat} (hLpos : 0 < L) :
    -(2 ^ (64 * (2 * L) - 1) : Int) < getS s num L := by
  have hp : ((2 ^ (64 * L) : Nat) : Int) < (2 : Int) ^ (64 * (2 * L) - 1) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have h0 : (0 : Int) ≤ getU s num L := Int.natCast_nonneg _
  unfold getS; dsimp only
  split_ifs
  · linarith [show (0 : Int) < 2 ^ (64 * (2 * L) - 1) by positivity]
  · linarith

private theorem denV_lt_half {s : State} {den L : Nat} :
    getS s den L < 2 ^ (64 * L - 1) := by
  have hlt_u : getU s den L < 2 ^ (64 * L) := getU_lt s den L
  unfold getS; dsimp only
  split_ifs with hlt
  · exact_mod_cast hlt
  · have hsub : (getU s den L : Int) - (2 ^ (64 * L) : Int) < 0 :=
      sub_neg.mpr (by exact_mod_cast hlt_u)
    exact lt_trans hsub (by positivity)

private theorem q_abs_lt_of_sdiv {s : State} {num den L : Nat} {q r : Int} (hLpos : 0 < L)
    (hden_pos : 0 < getS s den L) (heq_qr : getS s num L = getS s den L * q + r)
    (hrbnd : |r| < getS s den L) :
    |q| + 1 < 2 ^ (64 * (2 * L) - 1) := by
  have hnum_abs : |getS s num L| ≤ 2 ^ (64 * L - 1) := by
    have hlt_u : getU s num L < 2 ^ (64 * L) := getU_lt s num L
    have h2L_eq : 64 * L = (64 * L - 1) + 1 := by omega
    have hp : 2 ^ (64 * L) = 2 * 2 ^ (64 * L - 1) := by
      conv_lhs => rw [h2L_eq, Nat.pow_succ]
      rw [Nat.mul_comm]
    unfold getS; dsimp only
    split_ifs with hlt
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hlt.le
    · have hle_nat : 2 ^ (64 * L) - getU s num L ≤ 2 ^ (64 * L - 1) := by omega
      have hnonpos : (getU s num L : Int) - ((2 ^ (64 * L) : Nat) : Int) ≤ 0 :=
        sub_nonpos.mpr (by exact_mod_cast hlt_u.le)
      rw [abs_of_nonpos hnonpos]
      have hneg : -((getU s num L : Int) - ((2 ^ (64 * L) : Nat) : Int)) = ((2 ^ (64 * L) - getU s num L : Nat) : Int) := by
        have : (getU s num L : Int) ≤ ((2 ^ (64 * L) : Nat) : Int) := by exact_mod_cast hlt_u.le
        rw [Nat.cast_sub hlt_u.le]; ring
      rw [hneg]; exact_mod_cast hle_nat
  have hmul_abs : |q| * getS s den L = |getS s den L * q| := by
    rw [abs_mul, abs_of_pos hden_pos, mul_comm]
  have htri : |getS s den L * q| ≤ |getS s num L| + |r| := by
    have : getS s den L * q = getS s num L - r := by linarith
    rw [this]; exact abs_sub _ _
  have hq_le : |q| ≤ 2 ^ (64 * L - 1) := by
    have h1 : |q| * getS s den L ≤ 2 ^ (64 * L - 1) + getS s den L - 1 := by linarith
    by_contra hgt
    have hge1 : 2 ^ (64 * L - 1) + 1 ≤ |q| := by omega
    have h3 : (2 ^ (64 * L - 1) + 1) * getS s den L ≤ |q| * getS s den L :=
      mul_le_mul_of_nonneg_right hge1 hden_pos.le
    have h4 : (2 ^ (64 * L - 1) : Int) * 1 ≤ 2 ^ (64 * L - 1) * getS s den L :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  have hp2 : (2 ^ (64 * L - 1) : Int) + 1 < 2 ^ (64 * (2 * L) - 1) := by
    have hle : (2 ^ (64 * L) : Int) ≤ 2 ^ (64 * (2 * L) - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have h2L_eq : 64 * L = (64 * L - 1) + 1 := by omega
    have hp : (2 : Int) ^ (64 * L) = 2 * (2 : Int) ^ (64 * L - 1) := by
      conv_lhs => rw [h2L_eq, pow_succ]
      ring
    have h1lt : (1 : Int) < 2 ^ (64 * L - 1) := by
      exact_mod_cast Nat.one_lt_pow (by omega) (by decide : 1 < 2)
    linarith
  linarith

private theorem r_zero_iff_lo {sd : State} {tr L : Nat} {denV : Int} (hLpos : 0 < L)
    (hdenV_lt : denV < 2 ^ (64 * L - 1)) (hrbnd : |getS sd tr (L + 1)| < denV) :
    getU sd tr L = 0 ↔ getS sd tr (L + 1) = 0 := by
  have hlo_lt := getU_lt sd tr L
  have htop := getU_split_top sd tr (L + 1) (by omega)
  have h_u : getU sd tr (L + 1) = getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) := by simpa using htop
  have hp : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
  have hph : 2 ^ (64 * (L + 1) - 1) = 2 ^ 63 * 2 ^ (64 * L) := by
    rw [show 64 * (L + 1) - 1 = 63 + 64 * L by omega, Nat.pow_add]
  have hP : 0 < 2 ^ (64 * L) := by positivity
  have hP_half : 2 ^ (64 * L - 1) ≤ 2 ^ (64 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have hrb := abs_lt.mp hrbnd
  have hrb' : -(2 ^ (64 * L - 1) : Int) < getS sd tr (L + 1) ∧ getS sd tr (L + 1) < (2 ^ (64 * L - 1) : Int) := by
    constructor <;> linarith
  have hw := (rdW sd (tr + 8 * L)).isLt
  have htop_b : (rdW sd (tr + 8 * L)).toNat = 0 ∨ (rdW sd (tr + 8 * L)).toNat = 2 ^ 64 - 1 := by
    have hZ := hrb'
    unfold getS at hZ; dsimp only at hZ; rw [h_u] at hZ
    split_ifs at hZ with hlt
    · left
      by_contra hne
      have hge1 : 1 ≤ (rdW sd (tr + 8 * L)).toNat := Nat.pos_of_ne_zero hne
      have : (2 ^ (64 * L) : Int) ≤ (getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) : Nat) := by
        exact_mod_cast (by nlinarith : 2 ^ (64 * L) ≤ getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L))
      have : (2 ^ (64 * L - 1) : Int) ≤ (2 ^ (64 * L) : Int) := by exact_mod_cast hP_half
      linarith
    · right
      by_contra hne
      have hle2 : (rdW sd (tr + 8 * L)).toNat ≤ 2 ^ 64 - 2 := by omega
      have hmul_le : ((rdW sd (tr + 8 * L)).toNat + 2) * 2 ^ (64 * L) ≤ 2 ^ 64 * 2 ^ (64 * L) :=
        Nat.mul_le_mul_right _ (by omega)
      have hlt_tot : getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) + 2 ^ (64 * L) < 2 ^ (64 * (L + 1)) := by
        rw [hp]; have : ((rdW sd (tr + 8 * L)).toNat + 2) * 2 ^ (64 * L) = (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) + 2 ^ (64 * L) + 2 ^ (64 * L) := by ring
        omega
      have hltZ : ((getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) + 2 ^ (64 * L) : Nat) : Int) < ((2 ^ (64 * (L + 1)) : Nat) : Int) := by exact_mod_cast hlt_tot
      have hP_hZ : ((2 ^ (64 * L - 1) : Nat) : Int) ≤ ((2 ^ (64 * L) : Nat) : Int) := by exact_mod_cast hP_half
      push_cast at hltZ hP_hZ hZ ⊢; linarith
  unfold getS; dsimp only; rw [h_u]
  rcases htop_b with ht0 | ht1
  · rw [ht0, Nat.zero_mul, Nat.add_zero]
    have hlt_h : getU sd tr L < 2 ^ (64 * (L + 1) - 1) := by
      have : 2 ^ (64 * L) < 2 ^ (64 * (L + 1) - 1) := Nat.pow_lt_pow_right (by omega) (by omega); omega
    rw [ite_eq_left hlt_h]; exact ⟨fun h => by simp [h], fun h => by exact_mod_cast h⟩
  · rw [ht1]
    have hge_h : ¬(getU sd tr L + (2 ^ 64 - 1) * 2 ^ (64 * L) < 2 ^ (64 * (L + 1) - 1)) := by
      rw [hph]
      exact not_lt_of_ge (le_trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 63 ≤ 2 ^ 64 - 1)) (Nat.le_add_left _ _))
    rw [ite_eq_right hge_h]
    have hlt_tot : getU sd tr L + (2 ^ 64 - 1) * 2 ^ (64 * L) < 2 ^ (64 * (L + 1)) := by
      rw [hp]; have : (2 ^ 64 - 1) * 2 ^ (64 * L) + 2 ^ (64 * L) = 2 ^ 64 * 2 ^ (64 * L) := by
        rw [show 2 ^ 64 * 2 ^ (64 * L) = ((2 ^ 64 - 1) + 1) * 2 ^ (64 * L) by congr 1]; ring
      omega
    have hne_z : (getU sd tr L + (2 ^ 64 - 1) * 2 ^ (64 * L) : Int) - (2 ^ (64 * (L + 1)) : Int) ≠ 0 := by
      have : ((getU sd tr L + (2 ^ 64 - 1) * 2 ^ (64 * L) : Nat) : Int) < ((2 ^ (64 * (L + 1)) : Nat) : Int) := by exact_mod_cast hlt_tot
      push_cast at this; linarith
    have hne_u : getU sd tr L ≠ 0 := by
      intro h0
      have hval : (((2 ^ 64 - 1) * 2 ^ (64 * L) : Nat) : Int) - ((2 ^ (64 * (L + 1)) : Nat) : Int) = -((2 ^ (64 * L) : Nat) : Int) := by
        rw [hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by decide : 1 ≤ 2 ^ 64)]; push_cast; ring
      have hz := hrb'.1; unfold getS at hz; dsimp only at hz; rw [h_u, ht1, ite_eq_right hge_h, h0, Nat.zero_add] at hz
      have hP_hZ : ((2 ^ (64 * L - 1) : Nat) : Int) ≤ ((2 ^ (64 * L) : Nat) : Int) := by exact_mod_cast hP_half
      rw [hval] at hz; push_cast at hz hP_hZ; linarith
    exact ⟨fun h => (hne_u h).elim, fun h => (hne_z h).elim⟩

private theorem tr_U_abs_pos {sd : State} {tr L : Nat} {denV : Int} (hLpos : 0 < L)
    (hdenV_lt : denV < 2 ^ (64 * L - 1)) (hrbnd : |getS sd tr (L + 1)| < denV)
    (hpos : 0 < getS sd tr (L + 1)) :
    getU sd tr L = (getS sd tr (L + 1)).toNat := by
  have hlo_lt := getU_lt sd tr L
  have htop := getU_split_top sd tr (L + 1) (by omega)
  have h_u : getU sd tr (L + 1) = getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) := by simpa using htop
  have hp : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
  have hph : 2 ^ (64 * (L + 1) - 1) = 2 ^ 63 * 2 ^ (64 * L) := by
    rw [show 64 * (L + 1) - 1 = 63 + 64 * L by omega, Nat.pow_add]
  have hP_half : 2 ^ (64 * L - 1) ≤ 2 ^ (64 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have htop0 : (rdW sd (tr + 8 * L)).toNat < 2 ^ 63 := by
    have hnot : ¬((rdW sd (tr + 8 * L)).slt 0#64 = true) := fun h =>
      not_lt_of_ge hpos.le ((top_word_slt_zero_iff (s := sd) (pr := tr) (L := L)).mp h)
    simp only [BitVec.slt, decide_eq_true_iff, not_lt, BitVec.toInt, BitVec.toNat_ofNat] at hnot
    split_ifs at hnot <;> omega
  have hlt_h : getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) < 2 ^ (64 * (L + 1) - 1) := by
    rw [hph]
    have hle : ((rdW sd (tr + 8 * L)).toNat + 1) * 2 ^ (64 * L) ≤ 2 ^ 63 * 2 ^ (64 * L) :=
      Nat.mul_le_mul_right _ (by omega)
    have : ((rdW sd (tr + 8 * L)).toNat + 1) * 2 ^ (64 * L) = (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) + 2 ^ (64 * L) := by ring
    omega
  have htop_z : (rdW sd (tr + 8 * L)).toNat = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (rdW sd (tr + 8 * L)).toNat := Nat.pos_of_ne_zero hne
    have hgeZ : ((2 ^ (64 * L) : Nat) : Int) ≤ ((getU sd tr L + (rdW sd (tr + 8 * L)).toNat * 2 ^ (64 * L) : Nat) : Int) := by
      exact_mod_cast (le_trans (by simpa using Nat.mul_le_mul_right (2 ^ (64 * L)) hge1) (Nat.le_add_left _ _))
    have hlt_r : getS sd tr (L + 1) < (2 ^ (64 * L - 1) : Int) := by linarith [(abs_lt.mp hrbnd).2]
    unfold getS at hlt_r; dsimp only at hlt_r; rw [h_u, ite_eq_left hlt_h] at hlt_r
    have hP_hZ : ((2 ^ (64 * L - 1) : Nat) : Int) ≤ ((2 ^ (64 * L) : Nat) : Int) := by exact_mod_cast hP_half
    push_cast at hlt_r hgeZ hP_hZ; linarith
  have hval : (getU sd tr L : Int) = getS sd tr (L + 1) := by
    rw [htop_z, Nat.zero_mul, Nat.add_zero] at hlt_h
    unfold getS; dsimp only; rw [h_u, htop_z, Nat.zero_mul, Nat.add_zero, ite_eq_left hlt_h]
  omega

private theorem rdiv_dispatch {regions : MemoryRegions} {s sd iz : State} {pq L sb tb ret : Nat}
    {q r denV : Int}
    (hpq : BufOk regions pq (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hpq_tb : pq + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 45 * (8 * L) ≤ pq)
    (hpq_hdr : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hden_pos : 0 < denV) (hrbnd : |r| < denV)
    (hdenV_lt : denV < 2 ^ (64 * L - 1))
    (hq_abs_lt : |q| + 1 < 2 ^ (64 * (2 * L) - 1))
    (hiz_mem : iz.mem = sd.mem)
    (hpc_iz : iz.pc = BitVec.ofNat 64 (4096 + 4 * 590))
    (hx10_iz' : iz.getReg .x10 = (if r = 0 then 1#64 else 0#64))
    (hcs_iz : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → iz.getReg r' = s.getReg r')
    (htr_s : getS sd (tb + 6 * (8 * L)) (L + 1) = r)
    (htdent_sd : getU sd (tb + 42 * (8 * L)) L = denV.toNat)
    (hq_sd : getS sd pq (2 * L) = q)
    (hra56 : rdW sd (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hpq248 : rdW sd (sb + 248) = BitVec.ofNat 64 pq)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ sf : State, GuardedRunsLe regions iz sf (96 + 70 * L) (96 + 70 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r', IsCalleeSaved r' → r' ≠ .x1 → sf.getReg r' = s.getReg r') ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      MemExcept sd sf (RdivMod pq L sb tb) ∧
      getS sf pq (2 * L) =
        (if r = 0 then q
         else if 0 < r then (if denV ≤ 2 * r then q + 1 else q)
         else (if denV < 2 * (-r) then q - 1 else q)) := by
  let tr := tb + 6 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hq_lt := hpq.lt_pow64
  have htr_lt := h_tr.lt_pow64; have hdent_lt := h_tdent.lt_pow64; have htb_lt : tb + 43 * (8 * L) ≤ 2 ^ 64 := by omega
  have h21_iz := (hcs_iz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_iz := (hcs_iz .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_iz := (hcs_iz .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_iz := (hcs_iz .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  by_cases hrz : r = 0
  · obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 590) (target := 696) (by omega) hpc_iz dec_590 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx10_iz', ite_eq_left hrz, getReg_x0, ite_eq_left (by decide), hpc_iz]
          rw [show (424 : BitVec 13) = BitVec.ofNat 13 424 from rfl]
          exact congrArg iz.setPC (pc_branch_fwd (idx := 590) (target := 696) (off := 424) (by decide) (by decide)))
    obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ := rdiv_epilogue (val := q) hhdr hret hpcb1 ((hrb1 .x21).trans h21_iz)
      (by simp [rdW, MachineState.getMem, hmb1.trans hiz_mem]; exact hra56)
      ((show getS b1 pq (2 * L) = getS sd pq (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmb1.trans hiz_mem]).trans hq_sd)
    refine ⟨sf, ((GuardedRunsLe.of_exact rb1).thenDo rf).mono (by omega) (by omega), hpcf,
      fun r' hr h1 => (hregf r' hr h1).trans ((hrb1 r').trans (hcs_iz r' hr h1)), hraf,
      MemExcept.of_mem_eq (hmf.trans (hmb1.trans hiz_mem)) _, by rw [ite_eq_left hrz]; exact hSf⟩
  · rw [ite_eq_right hrz]
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 590) (target := 591) (by omega) hpc_iz dec_590 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx10_iz', ite_eq_right hrz, getReg_x0]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hpc_iz]; exact congrArg iz.setPC (pc_add4 590))
    obtain ⟨t1, rt1, hpct1, hmt1, hx5_t1, hrt1⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 591) (rd := .x5) (val := 6#64) (by omega) hpcb1 dec_591 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hx5_t2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 592) (rd := .x5) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpct1 dec_592 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_t1, (hrt1 .x18 (by decide)).trans ((hrb1 .x18).trans h18_iz), show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx5_t3, hrt3⟩ := step_alu_ex (regions := regions) (s := t2) (idx := 593) (rd := .x5) (val := BitVec.ofNat 64 tr) (by omega) hpct2 dec_593 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt2 .x22 (by decide)).trans ((hrt1 .x22 (by decide)).trans ((hrb1 .x22).trans h22_iz)), hx5_t2, bv64_add]) (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx6_t4, hrt4⟩ := step_alu_ex (regions := regions) (s := t3) (idx := 594) (rd := .x6) (val := BitVec.ofNat 64 (8 * L)) (by omega) hpct3 dec_594 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt3 .x9 (by decide)).trans ((hrt2 .x9 (by decide)).trans ((hrt1 .x9 (by decide)).trans ((hrb1 .x9).trans h9_iz))), slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx5_t5, hrt5⟩ := step_alu_ex (regions := regions) (s := t4) (idx := 595) (rd := .x5) (val := BitVec.ofNat 64 (tr + 8 * L)) (by omega) hpct4 dec_595 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt4 .x5 (by decide)).trans hx5_t3, hx6_t4, bv64_add]) (by decide)
    have htrt := h_tr.toRead.word (show L < 3 * L by omega)
    obtain ⟨t6, rt6, hpct6, hmt6, hx5_t6, hrt6⟩ := step_ld_ex (regions := regions) (s := t5) (idx := 596) (addr := tr + 8 * L) (by omega) hpct5 dec_596 (by rw [hx5_t5, sext12_zero, BitVec.add_zero]) htrt.1 htrt.2.1 htrt.2.2 (by decide)
    have ht6_mem : t6.mem = sd.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans (hmb1.trans hiz_mem))))))
    have htop_r_slt' : (rdW sd (tr + 8 * L)).slt 0#64 = decide (r < 0) :=
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; rw [← htr_s]; exact top_word_slt_zero_iff (s := sd) (pr := tr) (L := L))
    have hcs_t6 : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → t6.getReg r' = s.getReg r' := fun r' hr h1 => by
      have hn : r' ≠ .x5 ∧ r' ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrt6 r' hn.1).trans ((hrt5 r' hn.1).trans ((hrt4 r' hn.2).trans ((hrt3 r' hn.1).trans ((hrt2 r' hn.1).trans ((hrt1 r' hn.1).trans ((hrb1 r').trans (hcs_iz r' hr h1)))))))
    have h21_t6 := (hcs_t6 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h22_t6 := (hcs_t6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
    have h18_t6 := (hcs_t6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
    have h9_t6 := (hcs_t6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
    have r_ldtop_le : GuardedRunsLe regions iz t6 7 8 :=
      (GuardedRunsLe.of_exact ((((((rb1.thenDo rt1).thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6)).mono (by omega) (by simp only [instructionCycles]; omega)
    have htr_U_abs : 0 < r → getU sd tr L = r.toNat := fun hpos => by
      rw [← htr_s]; exact tr_U_abs_pos hLpos hdenV_lt (by rwa [htr_s]) (by rwa [htr_s])
    by_cases hpos : 0 < r
    · rw [ite_eq_left hpos]
      obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ :=
        rdiv_pos_tail hpq h_tr h_tse h_tdent hhdr hLpos hL hret htb_hdr hpq_tb hpq_hdr
          hpos hden_pos hrbnd hdenV_lt hq_abs_lt ht6_mem hpct6
          (hx5_t6.trans (by simp [rdW, MachineState.getMem, hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans (hmb1.trans hiz_mem)))))]; rfl))
          htop_r_slt' (htr_U_abs hpos) htdent_sd hq_sd hra56 hpq248 h9_t6 h18_t6 h21_t6 h22_t6
      refine ⟨sf, (r_ldtop_le.thenDo rf).mono (by omega) (by omega), hpcf,
        fun r' hr h1 => (hregf r' hr h1).trans (hcs_t6 r' hr h1), hraf, hmf, hSf⟩
    · have hneg : r < 0 := by omega
      rw [ite_eq_right hpos]
      obtain ⟨sf, rf, hpcf, hregf, hraf, hmf, hSf⟩ :=
        rdiv_neg_tail hpq h_tr h_tse h_tsf h_tdent hhdr hLpos hL hret htb_hdr hpq_tb hpq_hdr
          hneg hden_pos hrbnd hdenV_lt hq_abs_lt ht6_mem hpct6
          (hx5_t6.trans (by simp [rdW, MachineState.getMem, hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans (hmb1.trans hiz_mem)))))]; rfl))
          htop_r_slt' htr_s htdent_sd hq_sd hra56 hpq248 h9_t6 h18_t6 h21_t6 h22_t6
      refine ⟨sf, (r_ldtop_le.thenDo rf).mono (by omega) (by omega), hpcf,
        fun r' hr h1 => (hregf r' hr h1).trans (hcs_t6 r' hr h1), hraf, hmf, hSf⟩

/-- Full verified `bi_round_div` (542..697): exact `floor((2 * num + den) / (2 * den))` for `den > 0`. -/
theorem run_bi_round_div {regions : MemoryRegions} {s : State} {pq num den L sb tb ret : Nat}
    (hpq : BufOk regions pq (2 * L) true) (hnum : BufOk regions num L false) (hden : BufOk regions den L false)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (h_t2num : BufOk regions (tb + 43 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hpq_tb : pq + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 45 * (8 * L) ≤ pq)
    (hpq_hdr : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hnum_tb : num + 8 * L ≤ tb + 6 * (8 * L) ∨ tb + 45 * (8 * L) ≤ num)
    (hnum_hdr : num + 8 * L ≤ sb ∨ sb + 256 ≤ num)
    (hden_tb : den + 8 * L ≤ tb + 6 * (8 * L) ∨ tb + 45 * (8 * L) ≤ den)
    (hden_pq : den + 8 * L ≤ pq ∨ pq + 16 * L ≤ den)
    (hden_hdr : den + 8 * L ≤ sb ∨ sb + 256 ≤ den)
    (hden_pos : 0 < getS s den L)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_round_div))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pq)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 num)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 den)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (290 + 240 * L + 128 * L * (76 + 40 * L))
        (290 + 240 * L + 128 * L * (76 + 40 * L)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (RdivMod pq L sb tb) ∧
      getS sf pq (2 * L) = (2 * getS s num L + getS s den L) / (2 * getS s den L) := by
  let tr := tb + 6 * (8 * L)
  let tse := tb + 14 * (8 * L)
  let tsf := tb + 15 * (8 * L)
  let tdent := tb + 42 * (8 * L)
  let t2num := tb + 43 * (8 * L)
  have hh_lt := hhdr.lt_pow64; have hq_lt := hpq.lt_pow64
  have hnum_lt := hnum.lt_pow64; have hden_lt := hden.lt_pow64
  have htr_lt := h_tr.lt_pow64; have hse_lt := h_tse.lt_pow64; have hsf_lt := h_tsf.lt_pow64
  have hdent_lt := h_tdent.lt_pow64; have h2num_lt := h_t2num.lt_pow64
  have htr_ok : BufOk regions tr (L + 1) true := h_tr.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h
  have htb_lt : tb + 45 * (8 * L) ≤ 2 ^ 64 := by omega
  have hs56 := hhdr.word (show 7 < 32 by decide)
  have hs232 := hhdr.word (show 29 < 32 by decide)
  have hs248 := hhdr.word (show 31 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs248r := hhdr.toRead.word (show 31 < 32 by decide)
  -- 542..551: save ra, pq, den; bi_copy(T_2NUM, num, L)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 542) (addr := sb + 56) (by omega) hpc dec_542 (by rw [hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (off := 56) (by decide)]) hs56.1 hs56.2.1 hs56.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 543) (addr := sb + 248) (by omega) hpc1 dec_543 (by rw [(hr1 .x21).trans hx21, show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (off := 248) (by decide)]) hs248.1 hs248.2.1 hs248.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 544) (addr := sb + 232) (by omega) hpc2 dec_544 (by rw [(hr2 .x21).trans ((hr1 .x21).trans hx21), show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (off := 232) (by decide)]) hs232.1 hs232.2.1 hs232.2.2
  have hk3 : ∀ r, s3.getReg r = s.getReg r := fun r => (hr3 r).trans ((hr2 r).trans (hr1 r))
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 545) (rd := .x5) (val := BitVec.ofNat 64 num) (by omega) hpc3 dec_545 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hk3 .x11).trans hx11, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 546) (rd := .x10) (val := 43#64) (by omega) hpc4 dec_546 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 547) (rd := .x10) (val := BitVec.ofNat 64 (43 * (8 * L))) (by omega) hpc5 dec_547 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_5, (hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hk3 .x18).trans hx18))]; congr 2; exact (BitVec.ofNat_mul 43 (8 * L)).symm) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 548) (rd := .x10) (val := BitVec.ofNat 64 t2num) (by omega) hpc6 dec_548 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hk3 .x22).trans hx22))), hx10_6, bv64_add]) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 549) (rd := .x11) (val := BitVec.ofNat 64 num) (by omega) hpc7 dec_549 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 550) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpc8 dec_550 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hk3 .x9).trans hx9))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (s := s9) (idx := 551) (target := lbl_bi_copy) (by omega) hpc9 dec_551 (pc_jal_bwd (off := 2095344) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have h_t2num_L : BufOk regions t2num L true := h_t2num.sub (off := 0) (n := L) (by omega) |> fun h => by simpa using h
  obtain ⟨c1, rc1, hpc_c1, hreg_c1, hmem_c1, hUc1, _⟩ :=
    run_bi_copy h_t2num_L hnum (Or.inr (by rcases hnum_tb with h|h <;> omega)) (by omega) (by omega) hpc10 hx1_10
      ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7)))
      ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_8))
      ((hr10 .x12 (by decide)).trans hx12_9)
  have hmem_s3 : MemExcept s s3 (fun a => a = sb + 56 ∨ a = sb + 232 ∨ a = sb + 248) := fun a ha hn => by
    push Not at hn; rw [hfr3 a ha (by omega), hfr2 a ha (by omega), hfr1 a ha (by omega)]
  have hmem_c1_s : MemExcept s c1 (RdivMod pq L sb tb) :=
    (hmem_s3.mono fun a ha => by rcases ha with rfl|rfl|rfl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      |>.trans ((MemExcept.of_mem_eq (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4)))))) _).trans
        (MemExcept.of_memOnlyIn hmem_c1 fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [t2num] at h1; omega, by dsimp [t2num] at h2; omega⟩))))))
  have hcs_c1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_c1 r hn.1).trans ((hr10 r h1).trans ((hr9 r hn.2.2.2.2).trans ((hr8 r hn.2.2.2.1).trans
      ((hr7 r hn.2.2.1).trans ((hr6 r hn.2.2.1).trans ((hr5 r hn.2.2.1).trans ((hr4 r hn.2.1).trans (hk3 r))))))))
  -- 552..567: sign-extend T_2NUM[L..2L-1] using sx_loop
  obtain ⟨x1, rx1, hpcx1, hmx1, hx5_x1, hrx1⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 552) (rd := .x5) (val := 43#64) (by omega) hpc_c1 dec_552 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨x2, rx2, hpcx2, hmx2, hx5_x2, hrx2⟩ := step_alu_ex (regions := regions) (s := x1) (idx := 553) (rd := .x5) (val := BitVec.ofNat 64 (43 * (8 * L))) (by omega) hpcx1 dec_553 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_x1, (hrx1 .x18 (by decide)).trans ((hcs_c1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)]; congr 2; exact (BitVec.ofNat_mul 43 (8 * L)).symm) (by decide)
  obtain ⟨x3, rx3, hpcx3, hmx3, hx5_x3, hrx3⟩ := step_alu_ex (regions := regions) (s := x2) (idx := 554) (rd := .x5) (val := BitVec.ofNat 64 t2num) (by omega) hpcx2 dec_554 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx2 .x22 (by decide)).trans ((hrx1 .x22 (by decide)).trans ((hcs_c1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx5_x2, bv64_add]) (by decide)
  have h9_x3 := (hrx3 .x9 (by decide)).trans ((hrx2 .x9 (by decide)).trans ((hrx1 .x9 (by decide)).trans ((hcs_c1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))
  obtain ⟨x4, rx4, hpcx4, hmx4, hx6_x4, hrx4⟩ := step_alu_ex (regions := regions) (s := x3) (idx := 555) (rd := .x6) (val := BitVec.ofNat 64 (L - 1)) (by omega) hpcx3 dec_555 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h9_x3, bv64_sub_one hLpos (by omega)]) (by decide)
  obtain ⟨x5, rx5, hpcx5, hmx5, hx6_x5, hrx5⟩ := step_alu_ex (regions := regions) (s := x4) (idx := 556) (rd := .x6) (val := BitVec.ofNat 64 (8 * (L - 1))) (by omega) hpcx4 dec_556 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_x4, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨x6, rx6, hpcx6, hmx6, hx6_x6, hrx6⟩ := step_alu_ex (regions := regions) (s := x5) (idx := 557) (rd := .x6) (val := BitVec.ofNat 64 (t2num + 8 * (L - 1))) (by omega) hpcx5 dec_557 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx5 .x5 (by decide)).trans ((hrx4 .x5 (by decide)).trans hx5_x3), hx6_x5, bv64_add]) (by decide)
  have ht2top := h_t2num.toRead.word (show L - 1 < 2 * L by omega)
  let fill := (rdW s (num + 8 * (L - 1))).sshiftRight 63
  obtain ⟨x7, rx7, hpcx7, hmx7, hx6_x7, hrx7⟩ := step_ld_ex (regions := regions) (s := x6) (idx := 558) (addr := t2num + 8 * (L - 1)) (by omega) hpcx6 dec_558 (by rw [hx6_x6, sext12_zero, BitVec.add_zero]) ht2top.1 ht2top.2.1 ht2top.2.2 (by decide)
  have hmx6_c1 : x6.mem = c1.mem := hmx6.trans (hmx5.trans (hmx4.trans (hmx3.trans (hmx2.trans hmx1))))
  have htop_eq : rdW x6 (t2num + 8 * (L - 1)) = rdW s (num + 8 * (L - 1)) := by
    rw [show rdW x6 (t2num + 8 * (L - 1)) = rdW c1 (t2num + 8 * (L - 1)) by simp [rdW, MachineState.getMem, hmx6_c1]]
    rw [rdW_eq_of_getU_eq hUc1 (L - 1) (by omega)]; simp [rdW, MachineState.getMem, hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4)))))]
    exact hmem_s3 (num + 8 * (L - 1)) (by omega) (by rcases hnum_hdr with h|h <;> omega)
  obtain ⟨x8, rx8, hpcx8, hmx8, hx6_x8, hrx8⟩ := step_alu_ex (regions := regions) (s := x7) (idx := 559) (rd := .x6) (val := fill) (by omega) hpcx7 dec_559 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_x7, htop_eq]; rfl) (by decide)
  have h9_x8 := (hrx8 .x9 (by decide)).trans ((hrx7 .x9 (by decide)).trans ((hrx6 .x9 (by decide)).trans ((hrx5 .x9 (by decide)).trans ((hrx4 .x9 (by decide)).trans h9_x3))))
  obtain ⟨x9, rx9, hpcx9, hmx9, hx7_x9, hrx9⟩ := step_alu_ex (regions := regions) (s := x8) (idx := 560) (rd := .x7) (val := BitVec.ofNat 64 L) (by omega) hpcx8 dec_560 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h9_x8, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨x10, rx10, hpcx10, hmx10, hx28_x10, hrx10⟩ := step_alu_ex (regions := regions) (s := x9) (idx := 561) (rd := .x28) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcx9 dec_561 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx9 .x9 (by decide)).trans h9_x8, bv64_slli1 (by omega)]) (by decide)
  have hx5_x10 := (hrx10 .x5 (by decide)).trans ((hrx9 .x5 (by decide)).trans ((hrx8 .x5 (by decide)).trans ((hrx7 .x5 (by decide)).trans ((hrx6 .x5 (by decide)).trans ((hrx5 .x5 (by decide)).trans ((hrx4 .x5 (by decide)).trans hx5_x3))))))
  have hx6_x10 := (hrx10 .x6 (by decide)).trans ((hrx9 .x6 (by decide)).trans hx6_x8)
  have hmx10_c1 : x10.mem = c1.mem := hmx10.trans (hmx9.trans (hmx8.trans (hmx7.trans hmx6_c1)))
  obtain ⟨sx, rsx, hpc_sx, hreg_sx, hmem_sx, hfill_sx⟩ :=
    sx_loop h_t2num (by omega) (lp := 562) (idxEnd := 568) (by decide) 24 (by decide) (by decide) 2097132 (by decide) (by decide) (by decide)
      dec_562 dec_563 dec_564 dec_565 dec_566 dec_567 L L x10 (by omega) hpcx10 hx5_x10 hx6_x10 ((hrx10 .x7 (by decide)).trans hx7_x9) hx28_x10
  have hcs_sx : ∀ r, IsCalleeSaved r → r ≠ .x1 → sx.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_sx r hn.2.2.1 hn.2.2.2.2).trans ((hrx10 r hn.2.2.2.1).trans ((hrx9 r hn.2.2.1).trans ((hrx8 r hn.2.1).trans
      ((hrx7 r hn.2.1).trans ((hrx6 r hn.2.1).trans ((hrx5 r hn.2.1).trans ((hrx4 r hn.2.1).trans ((hrx3 r hn.1).trans ((hrx2 r hn.1).trans ((hrx1 r hn.1).trans (hcs_c1 r hr h1)))))))))))
  have hmem_sx_s : MemExcept s sx (RdivMod pq L sb tb) :=
    hmem_c1_s.trans ((MemExcept.of_mem_eq hmx10_c1 _).trans (MemExcept.of_memOnlyIn hmem_sx fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  have ht2num_S : getS sx t2num (2 * L) = getS s num L :=
    getS_sign_extend_2L hLpos
      (fun j hj => by
        rw [hmem_sx.rdW_eq (by omega) (Or.inl (by dsimp [t2num] at hj ⊢; omega)), show rdW x10 (t2num + 8 * j) = rdW c1 (t2num + 8 * j) by simp [rdW, MachineState.getMem, hmx10_c1]]
        rw [rdW_eq_of_getU_eq hUc1 j hj]; simp [rdW, MachineState.getMem, hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4)))))]
        exact hmem_s3 (num + 8 * j) (by omega) (by rcases hnum_hdr with h|h <;> omega))
      hfill_sx
  -- 568..573: bi_copy(T_DENT, den, L)
  have h21_sx := (hcs_sx .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_sx := (hcs_sx .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_sx := (hcs_sx .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_sx := (hcs_sx .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_alu_ex (regions := regions) (s := sx) (idx := 568) (rd := .x10) (val := 42#64) (by omega) hpc_sx dec_568 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx10_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 569) (rd := .x10) (val := BitVec.ofNat 64 (42 * (8 * L))) (by omega) hpcd1 dec_569 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_d1, (hrd1 .x18 (by decide)).trans h18_sx]; congr 2; exact (BitVec.ofNat_mul 42 (8 * L)).symm) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx10_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 570) (rd := .x10) (val := BitVec.ofNat 64 tdent) (by omega) hpcd2 dec_570 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans h22_sx), hx10_d2, bv64_add]) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx11_d4, hrd4⟩ := step_ld_ex (regions := regions) (s := d3) (idx := 571) (addr := sb + 232) (by omega) hpcd3 dec_571 (by rw [(hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans h21_sx)), show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (off := 232) (by decide)]) hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx12_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 572) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcd4 dec_572 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd4 .x9 (by decide)).trans ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans h9_sx))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx1_d6, hrd6⟩ := step_jal_ex (regions := regions) (s := d5) (idx := 573) (target := lbl_bi_copy) (by omega) hpcd5 dec_573 (pc_jal_bwd (off := 2095256) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmd6_sx : d6.mem = sx.mem := hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))
  have hsx_hdr : ∀ off, (off = 56 ∨ off = 232 ∨ off = 248) → rdW sx (sb + off) = rdW s3 (sb + off) := fun off hoff => by
    rw [hmem_sx.rdW_eq (by rcases hoff with rfl|rfl|rfl <;> omega) (by rcases htb_hdr with h|h <;> rcases hoff with rfl|rfl|rfl <;> omega)]
    rw [show rdW x10 (sb + off) = rdW c1 (sb + off) by simp [rdW, MachineState.getMem, hmx10_c1]]
    rw [hmem_c1.rdW_eq (by rcases hoff with rfl|rfl|rfl <;> omega) (by rcases htb_hdr with h|h <;> rcases hoff with rfl|rfl|rfl <;> omega)]
    simp [rdW, MachineState.getMem, hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4)))))]
  have hden_s3 : rdW s3 (sb + 232) = BitVec.ofNat 64 den := by rw [hwr3, (hr2 .x12).trans ((hr1 .x12).trans hx12)]
  have hpq_s3 : rdW s3 (sb + 248) = BitVec.ofNat 64 pq := by rw [hfr3 _ (by omega) (by omega), hwr2, (hr1 .x10).trans hx10]
  have hra_s3 : rdW s3 (sb + 56) = BitVec.ofNat 64 (4096 + 4 * ret) := by rw [hfr3 _ (by omega) (by omega), hfr2 _ (by omega) (by omega), hwr1, hra]
  obtain ⟨c2, rc2, hpc_c2, hreg_c2, hmem_c2, hUc2, _⟩ :=
    run_bi_copy h_tdent hden (Or.inr (by rcases hden_tb with h|h <;> omega)) (by omega) (by omega) hpcd6 hx1_d6
      ((hrd6 .x10 (by decide)).trans ((hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans hx10_d3)))
      ((hrd6 .x11 (by decide)).trans ((hrd5 .x11 (by decide)).trans (hx11_d4.trans (by simp [rdW, MachineState.getMem, hmd3.trans (hmd2.trans hmd1)]; exact (hsx_hdr 232 (Or.inr (Or.inl rfl))).trans hden_s3))))
      ((hrd6 .x12 (by decide)).trans hx12_d5)
  have hcs_c2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_c2 r hn.1).trans ((hrd6 r h1).trans ((hrd5 r hn.2.2.2).trans ((hrd4 r hn.2.2.1).trans ((hrd3 r hn.2.1).trans ((hrd2 r hn.2.1).trans ((hrd1 r hn.2.1).trans (hcs_sx r hr h1)))))))
  have hmem_c2_s : MemExcept s c2 (RdivMod pq L sb tb) :=
    hmem_sx_s.trans ((MemExcept.of_mem_eq hmd6_sx _).trans (MemExcept.of_memOnlyIn hmem_c2 fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))))))
  have hc2_hdr : ∀ off, (off = 56 ∨ off = 232 ∨ off = 248) → rdW c2 (sb + off) = rdW s3 (sb + off) := fun off hoff => by
    rw [hmem_c2.rdW_eq (by rcases hoff with rfl|rfl|rfl <;> omega) (by rcases htb_hdr with h|h <;> rcases hoff with rfl|rfl|rfl <;> omega)]
    rw [show rdW d6 (sb + off) = rdW sx (sb + off) by simp [rdW, MachineState.getMem, hmd6_sx]]
    exact hsx_hdr off hoff
  have htdent_S : getS c2 tdent L = getS s den L := by
    unfold getS; rw [hUc2, show getU d6 den L = getU s den L from getU_congr fun j hj => by
      rw [show rdW d6 (den + 8 * j) = rdW sx (den + 8 * j) by simp [rdW, MachineState.getMem, hmd6_sx]]
      exact hmem_sx_s (den + 8 * j) (by omega) (by
        simp only [RdivMod, SdivHdr, InRange]; push Not
        exact ⟨fun _ => by rcases hden_pq with h|h <;> omega,
               fun _ => by rcases hden_tb with h|h <;> omega,
               fun _ => by rcases hden_tb with h|h <;> omega,
               fun _ => by rcases hden_tb with h|h <;> omega,
               fun _ => by rcases hden_tb with h|h <;> omega,
               by rcases hden_hdr with h|h <;> omega,
               by rcases hden_hdr with h|h <;> omega,
               by rcases hden_hdr with h|h <;> omega,
               by rcases hden_hdr with h|h <;> omega⟩)]
  have ht2num_c2 : getS c2 t2num (2 * L) = getS s num L := by
    rw [show getS c2 t2num (2 * L) = getS sx t2num (2 * L) from getS_congr fun j hj => by
      rw [hmem_c2.rdW_eq (by omega) (Or.inr (by omega)), show rdW d6 (t2num + 8 * j) = rdW sx (t2num + 8 * j) by simp [rdW, MachineState.getMem, hmd6_sx]]]
    exact ht2num_S
  have hnum_gt : -(2 ^ (64 * (2 * L) - 1) : Int) < getS s num L := num_gt_neg_2L hLpos
  -- 574..584: bi_sdiv_pos(pq, T_R, T_2NUM, T_DENT)
  have h21_c2 := (hcs_c2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_c2 := (hcs_c2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_c2 := (hcs_c2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_c2 := (hcs_c2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  obtain ⟨v1, rv1, hpcv1, hmv1, hx10_v1, hrv1⟩ := step_ld_ex (regions := regions) (s := c2) (idx := 574) (addr := sb + 248) (by omega) hpc_c2 dec_574 (by rw [h21_c2, show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (off := 248) (by decide)]) hs248r.1 hs248r.2.1 hs248r.2.2 (by decide)
  obtain ⟨v2, rv2, hpcv2, hmv2, hx11_v2, hrv2⟩ := step_alu_ex (regions := regions) (s := v1) (idx := 575) (rd := .x11) (val := 6#64) (by omega) hpcv1 dec_575 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨v3, rv3, hpcv3, hmv3, hx11_v3, hrv3⟩ := step_alu_ex (regions := regions) (s := v2) (idx := 576) (rd := .x11) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpcv2 dec_576 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_v2, (hrv2 .x18 (by decide)).trans ((hrv1 .x18 (by decide)).trans h18_c2)]; congr 2; exact (BitVec.ofNat_mul 6 (8 * L)).symm) (by decide)
  obtain ⟨v4, rv4, hpcv4, hmv4, hx11_v4, hrv4⟩ := step_alu_ex (regions := regions) (s := v3) (idx := 577) (rd := .x11) (val := BitVec.ofNat 64 tr) (by omega) hpcv3 dec_577 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv3 .x22 (by decide)).trans ((hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans h22_c2)), hx11_v3, bv64_add]) (by decide)
  obtain ⟨v5, rv5, hpcv5, hmv5, hx12_v5, hrv5⟩ := step_alu_ex (regions := regions) (s := v4) (idx := 578) (rd := .x12) (val := 43#64) (by omega) hpcv4 dec_578 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨v6, rv6, hpcv6, hmv6, hx12_v6, hrv6⟩ := step_alu_ex (regions := regions) (s := v5) (idx := 579) (rd := .x12) (val := BitVec.ofNat 64 (43 * (8 * L))) (by omega) hpcv5 dec_579 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_v5, (hrv5 .x18 (by decide)).trans ((hrv4 .x18 (by decide)).trans ((hrv3 .x18 (by decide)).trans ((hrv2 .x18 (by decide)).trans ((hrv1 .x18 (by decide)).trans h18_c2))))]; congr 2; exact (BitVec.ofNat_mul 43 (8 * L)).symm) (by decide)
  obtain ⟨v7, rv7, hpcv7, hmv7, hx12_v7, hrv7⟩ := step_alu_ex (regions := regions) (s := v6) (idx := 580) (rd := .x12) (val := BitVec.ofNat 64 t2num) (by omega) hpcv6 dec_580 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv6 .x22 (by decide)).trans ((hrv5 .x22 (by decide)).trans ((hrv4 .x22 (by decide)).trans ((hrv3 .x22 (by decide)).trans ((hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans h22_c2))))), hx12_v6, bv64_add]) (by decide)
  obtain ⟨v8, rv8, hpcv8, hmv8, hx13_v8, hrv8⟩ := step_alu_ex (regions := regions) (s := v7) (idx := 581) (rd := .x13) (val := 42#64) (by omega) hpcv7 dec_581 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨v9, rv9, hpcv9, hmv9, hx13_v9, hrv9⟩ := step_alu_ex (regions := regions) (s := v8) (idx := 582) (rd := .x13) (val := BitVec.ofNat 64 (42 * (8 * L))) (by omega) hpcv8 dec_582 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx13_v8, (hrv8 .x18 (by decide)).trans ((hrv7 .x18 (by decide)).trans ((hrv6 .x18 (by decide)).trans ((hrv5 .x18 (by decide)).trans ((hrv4 .x18 (by decide)).trans ((hrv3 .x18 (by decide)).trans ((hrv2 .x18 (by decide)).trans ((hrv1 .x18 (by decide)).trans h18_c2)))))))]; congr 2; exact (BitVec.ofNat_mul 42 (8 * L)).symm) (by decide)
  obtain ⟨v10, rv10, hpcv10, hmv10, hx13_v10, hrv10⟩ := step_alu_ex (regions := regions) (s := v9) (idx := 583) (rd := .x13) (val := BitVec.ofNat 64 tdent) (by omega) hpcv9 dec_583 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv9 .x22 (by decide)).trans ((hrv8 .x22 (by decide)).trans ((hrv7 .x22 (by decide)).trans ((hrv6 .x22 (by decide)).trans ((hrv5 .x22 (by decide)).trans ((hrv4 .x22 (by decide)).trans ((hrv3 .x22 (by decide)).trans ((hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans h22_c2)))))))), hx13_v9, bv64_add]) (by decide)
  obtain ⟨v11, rv11, hpcv11, hmv11, hx1_v11, hrv11⟩ := step_jal_ex (regions := regions) (s := v10) (idx := 584) (target := lbl_bi_sdiv_pos) (by omega) hpcv10 dec_584 (pc_jal_bwd (off := 2096528) (by decide) (by decide) (by omega) (by simp [lbl_bi_sdiv_pos])) (by decide)
  have hmv11_eq : v11.mem = c2.mem := hmv11.trans (hmv10.trans (hmv9.trans (hmv8.trans (hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1)))))))))
  obtain ⟨sd, rsd, hpc_sd, hreg_sd, hmem_sd, heq_sd, hrbnd_sd, _, _⟩ :=
    run_bi_sdiv_pos hpq htr_ok h_t2num.toRead h_tdent.toRead h_tsc hhdr hLpos hL (by omega)
      (by rcases hpq_tb with h|h <;> [left; right] <;> omega)
      (by rcases hpq_tb with h|h <;> [left; right] <;> omega)
      (by rcases hpq_tb with h|h <;> [left; right] <;> omega)
      (Or.inl (by omega)) (Or.inl (by omega))
      (by rcases hpq_tb with h|h <;> [right; left] <;> omega)
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      hpq_hdr (by rcases htb_hdr with h|h <;> omega) (by rcases htb_hdr with h|h <;> omega)
      (by rcases htb_hdr with h|h <;> omega) (by rcases htb_hdr with h|h <;> omega)
      (by rw [show getS v11 tdent L = getS c2 tdent L from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmv11_eq], htdent_S]; exact hden_pos)
      (by rw [show getS v11 t2num (2 * L) = getS c2 t2num (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmv11_eq], ht2num_c2]; exact hnum_gt)
      hpcv11 hx1_v11
      ((hrv11 .x10 (by decide)).trans ((hrv10 .x10 (by decide)).trans ((hrv9 .x10 (by decide)).trans ((hrv8 .x10 (by decide)).trans ((hrv7 .x10 (by decide)).trans ((hrv6 .x10 (by decide)).trans ((hrv5 .x10 (by decide)).trans ((hrv4 .x10 (by decide)).trans ((hrv3 .x10 (by decide)).trans ((hrv2 .x10 (by decide)).trans (hx10_v1.trans ((hc2_hdr 248 (Or.inr (Or.inr rfl))).trans hpq_s3))))))))))))
      ((hrv11 .x11 (by decide)).trans ((hrv10 .x11 (by decide)).trans ((hrv9 .x11 (by decide)).trans ((hrv8 .x11 (by decide)).trans ((hrv7 .x11 (by decide)).trans ((hrv6 .x11 (by decide)).trans ((hrv5 .x11 (by decide)).trans hx11_v4)))))))
      ((hrv11 .x12 (by decide)).trans ((hrv10 .x12 (by decide)).trans ((hrv9 .x12 (by decide)).trans ((hrv8 .x12 (by decide)).trans hx12_v7))))
      ((hrv11 .x13 (by decide)).trans hx13_v10)
      ((hrv11 .x18 (by decide)).trans ((hrv10 .x18 (by decide)).trans ((hrv9 .x18 (by decide)).trans ((hrv8 .x18 (by decide)).trans ((hrv7 .x18 (by decide)).trans ((hrv6 .x18 (by decide)).trans ((hrv5 .x18 (by decide)).trans ((hrv4 .x18 (by decide)).trans ((hrv3 .x18 (by decide)).trans ((hrv2 .x18 (by decide)).trans ((hrv1 .x18 (by decide)).trans h18_c2)))))))))))
      ((hrv11 .x9 (by decide)).trans ((hrv10 .x9 (by decide)).trans ((hrv9 .x9 (by decide)).trans ((hrv8 .x9 (by decide)).trans ((hrv7 .x9 (by decide)).trans ((hrv6 .x9 (by decide)).trans ((hrv5 .x9 (by decide)).trans ((hrv4 .x9 (by decide)).trans ((hrv3 .x9 (by decide)).trans ((hrv2 .x9 (by decide)).trans ((hrv1 .x9 (by decide)).trans h9_c2)))))))))))
      ((hrv11 .x21 (by decide)).trans ((hrv10 .x21 (by decide)).trans ((hrv9 .x21 (by decide)).trans ((hrv8 .x21 (by decide)).trans ((hrv7 .x21 (by decide)).trans ((hrv6 .x21 (by decide)).trans ((hrv5 .x21 (by decide)).trans ((hrv4 .x21 (by decide)).trans ((hrv3 .x21 (by decide)).trans ((hrv2 .x21 (by decide)).trans ((hrv1 .x21 (by decide)).trans h21_c2)))))))))))
      ((hrv11 .x22 (by decide)).trans ((hrv10 .x22 (by decide)).trans ((hrv9 .x22 (by decide)).trans ((hrv8 .x22 (by decide)).trans ((hrv7 .x22 (by decide)).trans ((hrv6 .x22 (by decide)).trans ((hrv5 .x22 (by decide)).trans ((hrv4 .x22 (by decide)).trans ((hrv3 .x22 (by decide)).trans ((hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans h22_c2)))))))))))
  let q := getS sd pq (2 * L)
  let r := getS sd tr (L + 1)
  let denV := getS s den L
  have heq_qr : getS s num L = denV * q + r := by
    rw [← ht2num_c2, ← (show getS v11 t2num (2 * L) = getS c2 t2num (2 * L) from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmv11_eq]),
        heq_sd, show getS v11 tdent L = getS c2 tdent L from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmv11_eq], htdent_S]
  have hrbnd : |r| < denV := by
    have := hrbnd_sd
    rwa [show getS v11 tdent L = getS c2 tdent L from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmv11_eq], htdent_S] at this
  have hcs_sd : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → sd.getReg r' = s.getReg r' := fun r' hr h1 => by
    have hn : r' ≠ .x10 ∧ r' ≠ .x11 ∧ r' ≠ .x12 ∧ r' ≠ .x13 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_sd r' hr).trans ((hrv11 r' h1).trans ((hrv10 r' hn.2.2.2).trans ((hrv9 r' hn.2.2.2).trans ((hrv8 r' hn.2.2.2).trans
      ((hrv7 r' hn.2.2.1).trans ((hrv6 r' hn.2.2.1).trans ((hrv5 r' hn.2.2.1).trans ((hrv4 r' hn.2.1).trans ((hrv3 r' hn.2.1).trans
        ((hrv2 r' hn.2.1).trans ((hrv1 r' hn.1).trans (hcs_c2 r' hr h1))))))))))))
  have hmem_sd_s : MemExcept s sd (RdivMod pq L sb tb) :=
    hmem_c2_s.trans ((MemExcept.of_mem_eq hmv11_eq _).trans (hmem_sd.mono fun a ha => by
      rcases ha with h|h|h|h
      · exact Or.inl h
      · dsimp only [InRange, tr] at h; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rcases h with h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h)))))))
      · exact Or.inr (Or.inr (Or.inl h))))
  have hsd_hdr : ∀ off, (off = 56 ∨ off = 232 ∨ off = 248) → rdW sd (sb + off) = rdW s3 (sb + off) := fun off hoff => by
    rw [hmem_sd (sb + off) (by rcases hoff with rfl|rfl|rfl <;> omega) (by
      rcases hpq_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> rcases hoff with rfl|rfl|rfl <;> simp [SdivMod, SdivHdr, InRange] <;> omega)]
    rw [show rdW v11 (sb + off) = rdW c2 (sb + off) by simp [rdW, MachineState.getMem, hmv11_eq]]
    exact hc2_hdr off hoff
  have htdent_sd : getU sd tdent L = denV.toNat := by
    have hds : getS sd tdent L = denV := by
      rw [hmem_sd.getS_eq (by omega) fun j hj => by
        rcases hpq_tb with h|h <;> rcases htb_hdr with h2|h2 <;> simp [SdivMod, SdivHdr, InRange] <;> omega]
      rw [show getS v11 tdent L = getS c2 tdent L from getS_congr fun j _ => by simp [rdW, MachineState.getMem, hmv11_eq], htdent_S]
    have hlt := getU_lt sd tdent L
    unfold getS at hds; dsimp only at hds; split_ifs at hds <;> omega
  have hdenV_lt : denV < 2 ^ (64 * L - 1) := denV_lt_half
  have hq_abs_lt : |q| + 1 < 2 ^ (64 * (2 * L) - 1) := q_abs_lt_of_sdiv hLpos hden_pos heq_qr hrbnd
  -- 585..590: bi_is_zero(T_R, L)
  have h22_sd := (hcs_sd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_sd := (hcs_sd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_sd := (hcs_sd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have h21_sd := (hcs_sd .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := sd) (idx := 585) (rd := .x10) (val := 6#64) (by omega) hpc_sd dec_585 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 586) (rd := .x10) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpcz1 dec_586 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans h18_sd]; congr 2; exact (BitVec.ofNat_mul 6 (8 * L)).symm) (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 587) (rd := .x10) (val := BitVec.ofNat 64 tr) (by omega) hpcz2 dec_587 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans h22_sd), hx10_z2, bv64_add]) (by decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 588) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz3 dec_588 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans h9_sd)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 589) (target := lbl_bi_is_zero) (by omega) hpcz4 dec_589 (pc_jal_bwd (off := 2095472) (by decide) (by decide) (by omega) (by simp [lbl_bi_is_zero])) (by decide)
  have hmz5_eq : z5.mem = sd.mem := hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))
  have h_tr_L : BufOk regions tr L false := (h_tr.sub (off := 0) (n := L) (by omega)).toRead |> fun h => by simpa using h
  obtain ⟨iz, riz, hpc_iz, hmiz, hreg_iz, hx10_iz⟩ :=
    run_bi_is_zero h_tr_L (by omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans hx11_z4)
  have hiz_mem : iz.mem = sd.mem := hmiz.trans hmz5_eq
  have hr_zero_iff : getU sd tr L = 0 ↔ r = 0 := r_zero_iff_lo hLpos hdenV_lt hrbnd
  have hcs_iz : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → iz.getReg r' = s.getReg r' := fun r' hr h1 => by
    have hn : IsNotLeafTemp r' ∧ r' ≠ .x10 ∧ r' ≠ .x11 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreg_iz r' hn.1 hn.2.1).trans ((hrz5 r' h1).trans ((hrz4 r' hn.2.2).trans ((hrz3 r' hn.2.1).trans ((hrz2 r' hn.2.1).trans ((hrz1 r' hn.2.1).trans (hcs_sd r' hr h1))))))
  have h21_iz := (hcs_iz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_iz := (hcs_iz .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h18_iz := (hcs_iz .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_iz := (hcs_iz .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have htarget_eq : (2 * getS s num L + denV) / (2 * denV) =
      if r = 0 then q
      else if 0 < r then (if denV ≤ 2 * r then q + 1 else q)
      else (if denV < 2 * (-r) then q - 1 else q) := round_div_math hden_pos heq_qr hrbnd
  have hx10_iz' : iz.getReg .x10 = (if r = 0 then 1#64 else 0#64) := by
    rw [hx10_iz, show getU z5 tr L = getU sd tr L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmz5_eq]]
    exact if_congr hr_zero_iff rfl rfl
  -- Branch 590: r = 0 -> epilogue; r > 0 -> 598..642; r < 0 -> 643..695
  obtain ⟨sf, rtail, hpcf, hregf, hraf, hmemf, hSf⟩ :=
    rdiv_dispatch hpq h_tr h_tse h_tsf h_tdent hhdr hLpos hL hret htb_hdr hpq_tb hpq_hdr
      hden_pos hrbnd hdenV_lt hq_abs_lt hiz_mem hpc_iz hx10_iz' hcs_iz rfl htdent_sd rfl
      ((hsd_hdr 56 (Or.inl rfl)).trans hra_s3)
      ((hsd_hdr 248 (Or.inr (Or.inr rfl))).trans hpq_s3)
      hx9 hx18 hx21 hx22
  rw [← htarget_eq] at hSf
  have r_c1 := ((GuardedRunsLe.of_exact (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10)).thenDo rc1)
  have r_sx := ((GuardedRunsLe.of_exact (((((((((rx1.thenDo rx2).thenDo rx3).thenDo rx4).thenDo rx5).thenDo rx6).thenDo rx7).thenDo rx8).thenDo rx9).thenDo rx10)).thenDo rsx)
  have r_c2 := ((GuardedRunsLe.of_exact (((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6)).thenDo rc2)
  have r_sd := ((GuardedRunsLe.of_exact ((((((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7).thenDo rv8).thenDo rv9).thenDo rv10).thenDo rv11)).thenDo rsd)
  have r_iz := ((GuardedRunsLe.of_exact ((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5)).thenDo riz)
  refine ⟨sf, (((((r_c1.thenDo r_sx).thenDo r_c2).thenDo r_sd).thenDo r_iz).thenDo rtail).mono (by omega) (by simp only [instructionCycles]; omega),
    hpcf, fun r' hr => if h1 : r' = .x1 then h1 ▸ hraf.trans hra.symm else hregf r' hr h1,
    hmem_sd_s.trans hmemf, hSf⟩

end HermiteSVP.Gen
