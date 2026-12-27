import Submission.BigIntMulS
import Submission.Fetch1
import Submission.Labels

-- Adapted from grittygrease (1f0aa4d7-a1d2-4269-ad69-ddafdcb06ecd) multi-limb RV64IM library.

/-!
# Verified Integer Square Root & Shared Loops (`sx_loop`, `shl1_loop`, `bi_isqrt`)

Extracted from `BigIntOps3.lean` so `PrimalEnumCore` can compile in parallel with
`BigIntDiv` / `BigIntOps2` / `BigIntOps3`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- `andi a 63` equals `BitVec.ofNat 64 (a % 64)`. -/
private theorem isqrt_bv64_andi63 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a &&& signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 (a % 64) := by
  have hse : signExtend12 (63 : BitVec 12) = 63#64 := by decide
  rw [hse]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv64_toNat_eq ha, show (63#64).toNat = 63 by decide,
      bv64_toNat_eq (by omega)]
  have h63 : 63 = 2 ^ 6 - 1 := by decide
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]

/-- `srli a 6` equals `BitVec.ofNat 64 (a / 64)`. -/
private theorem isqrt_bv64_srli6 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> (6 : BitVec 6).toNat = BitVec.ofNat 64 (a / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq ha, show (6 : BitVec 6).toNat = 6 by decide,
      Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]


/-- Adding `2^k` when bit `k` is 0 equals bitwise OR with `2^k`. -/
private theorem isqrt_nat_or_pow2_eq_add {a k : Nat} (hz : (a / 2 ^ k) % 2 = 0) :
    (a ||| 2 ^ k) = a + 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  have hP : 0 < 2 ^ k := by positivity
  by_cases hik : i < k
  · have hlt_d : 2 ^ k / 2 ^ i = 2 ^ (k - i) := Nat.pow_div hik.le (by omega)
    have hmod_eq : ((a + 2 ^ k) / 2 ^ i) % 2 = (a / 2 ^ i) % 2 := by
      have hdvd : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, show 2 ^ (i + 1) * c = (2 * c) * 2 ^ i by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]
    simp [Nat.testBit_eq_decide_div_mod_eq, hmod_eq, show ¬(k = i) by omega]
  · by_cases he : k = i
    · subst he; simp [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ hP, hz]; omega
    · have hgt : k < i := by omega
      have hdiv_eq : (a + 2 ^ k) / 2 ^ i = a / 2 ^ i := by
        have h1 : a = a % 2 ^ (k + 1) + a / 2 ^ (k + 1) * 2 ^ (k + 1) := by
          have := Nat.div_add_mod a (2 ^ (k + 1)); linarith
        have hlo : a % 2 ^ (k + 1) < 2 ^ k := by
          have hd : a = a % 2 ^ k + 2 ^ k * (a / 2 ^ k) := by
            have := Nat.div_add_mod a (2 ^ k); linarith
          have h2 : a / 2 ^ k = 2 * (a / 2 ^ (k + 1)) := by
            rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
            have := Nat.div_add_mod (a / 2 ^ k) 2; omega
          have h3 : a = a % 2 ^ k + (a / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
            calc a = a % 2 ^ k + 2 ^ k * (a / 2 ^ k) := hd
              _ = a % 2 ^ k + 2 ^ k * (2 * (a / 2 ^ (k + 1))) := by rw [h2]
              _ = a % 2 ^ k + (a / 2 ^ (k + 1)) * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
          have hm : a % 2 ^ (k + 1) = a % 2 ^ k := by
            conv_lhs => rw [h3]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hP) (Nat.pow_lt_pow_right (by omega) (by omega)))]
          rw [hm]; exact Nat.mod_lt _ hP
        have hsum_div : (a + 2 ^ k) / 2 ^ (k + 1) = a / 2 ^ (k + 1) := by
          conv_lhs => rw [h1]
          rw [show a % 2 ^ (k + 1) + a / 2 ^ (k + 1) * 2 ^ (k + 1) + 2 ^ k =
              (a % 2 ^ (k + 1) + 2 ^ k) + a / 2 ^ (k + 1) * 2 ^ (k + 1) by omega,
              Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt (by rw [Nat.pow_succ] at hlo ⊢; linarith), Nat.zero_add]
        have hi_split : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by
          rw [← Nat.pow_add, show k + 1 + (i - (k + 1)) = i by omega]
        rw [hi_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsum_div]
      simp [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq, show ¬(k = i) by omega]

/-- Setting bit `k` (`k < 64`) in word `w` adds `2^k` if bit `k` was 0. -/
private theorem isqrt_bv64_or_pow2_of_bit0 {w : BitVec 64} {k : Nat} (hk : k < 64)
    (hz : (w.toNat / 2 ^ k) % 2 = 0) :
    (w ||| BitVec.ofNat 64 (2 ^ k)).toNat = w.toNat + 2 ^ k := by
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  rw [BitVec.toNat_or, bv64_toNat_eq hp]
  exact isqrt_nat_or_pow2_eq_add hz

/-- Splitting `getU s ptr M` at limb `q` (`q < M`): bit `64*q + r` is 0 if `getU s ptr M % 2^(64*q + r + 1) = 0`. -/
private theorem isqrt_getU_bit0_of_mod_zero {s : State} {ptr M b : Nat} (hb : b < 64 * M)
    (hm : getU s ptr M % 2 ^ (b + 1) = 0) :
    ((rdW s (ptr + 8 * (b / 64))).toNat / 2 ^ (b % 64)) % 2 = 0 := by
  have hq : b / 64 < M := by omega
  have hr : b % 64 < 64 := by omega
  have hsplit : ∀ n, n ≤ M →
      getU s ptr M = getU s ptr n + (getU s (ptr + 8 * n) (M - n)) * 2 ^ (64 * n) := by
    intro n hn
    induction n with
    | zero => simp [getU]
    | succ n ih =>
      rw [ih (by omega), getU_succ]
      have htail : getU s (ptr + 8 * n) (M - n) =
          (rdW s (ptr + 8 * n)).toNat + getU s (ptr + 8 * (n + 1)) (M - (n + 1)) * 2 ^ 64 := by
        have hpos : M - n = (M - (n + 1)) + 1 := by omega
        rw [hpos]
        unfold getU
        rw [Finset.sum_range_succ']
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        have hcong : ∑ k ∈ Finset.range (M - (n + 1)),
              (rdW s (ptr + 8 * n + 8 * (k + 1))).toNat * 2 ^ (64 * (k + 1)) =
            (∑ k ∈ Finset.range (M - (n + 1)),
              (rdW s (ptr + 8 * (n + 1) + 8 * k)).toNat * 2 ^ (64 * k)) * 2 ^ 64 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show ptr + 8 * n + 8 * (k + 1) = ptr + 8 * (n + 1) + 8 * k by omega,
              show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
          ring
        rw [hcong]; omega
      rw [htail, show 64 * (n + 1) = 64 * n + 64 by omega, Nat.pow_add]; ring
  set q := b / 64; set r := b % 64
  have hbq : b = 64 * q + r := by omega
  have hlow := getU_lt s ptr q
  have hdiv : getU s ptr M / 2 ^ (64 * q) = getU s (ptr + 8 * q) (M - q) := by
    rw [hsplit q (by omega), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hdvd : 2 ^ (64 * q) * 2 ^ (r + 1) ∣ getU s ptr M := by
    rw [← Nat.pow_add, show 64 * q + (r + 1) = b + 1 by omega]
    exact Nat.dvd_of_mod_eq_zero hm
  obtain ⟨c, hc⟩ := hdvd
  have h1 : getU s (ptr + 8 * q) (M - q) = c * 2 ^ (r + 1) := by
    rw [← hdiv, hc, show 2 ^ (64 * q) * 2 ^ (r + 1) * c = (c * 2 ^ (r + 1)) * 2 ^ (64 * q) by ring,
        Nat.mul_div_cancel _ (by positivity)]
  have htail0 : getU s (ptr + 8 * q) (M - q) =
      (rdW s (ptr + 8 * q)).toNat + getU s (ptr + 8 * (q + 1)) (M - (q + 1)) * 2 ^ 64 := by
    have hpos : M - q = (M - (q + 1)) + 1 := by omega
    rw [hpos]; unfold getU; rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    rw [Finset.sum_mul]
    have : ∑ k ∈ Finset.range (M - (q + 1)),
          (rdW s (ptr + 8 * q + 8 * (k + 1))).toNat * 2 ^ (64 * (k + 1)) =
        ∑ k ∈ Finset.range (M - (q + 1)),
          (rdW s (ptr + 8 * (q + 1) + 8 * k)).toNat * 2 ^ (64 * k) * 2 ^ 64 :=
      Finset.sum_congr rfl fun k _ => by
        rw [show ptr + 8 * q + 8 * (k + 1) = ptr + 8 * (q + 1) + 8 * k by omega,
            show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]; ring
    rw [this]; omega
  have hwmod : (rdW s (ptr + 8 * q)).toNat % 2 ^ (r + 1) = 0 := by
    have hpow64 : 2 ^ 64 = 2 ^ (64 - (r + 1)) * 2 ^ (r + 1) := by
      rw [← Nat.pow_add, show 64 - (r + 1) + (r + 1) = 64 by omega]
    have hd : (rdW s (ptr + 8 * q)).toNat +
        getU s (ptr + 8 * (q + 1)) (M - (q + 1)) * 2 ^ (64 - (r + 1)) * 2 ^ (r + 1) =
        c * 2 ^ (r + 1) := by
      rw [show getU s (ptr + 8 * (q + 1)) (M - (q + 1)) * 2 ^ (64 - (r + 1)) * 2 ^ (r + 1) =
        getU s (ptr + 8 * (q + 1)) (M - (q + 1)) * 2 ^ 64 by rw [hpow64]; ring]; exact htail0.symm.trans h1
    have hmod := congrArg (· % 2 ^ (r + 1)) hd
    simp [Nat.add_mul_mod_self_right, Nat.mul_mod_left] at hmod
    exact hmod
  rw [Nat.pow_succ] at hwmod
  have := Nat.mod_mul_right_div_self (rdW s (ptr + 8 * q)).toNat (2 ^ r) 2
  rw [← this, hwmod, Nat.zero_div]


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
          exact isqrt_nat_or_pow2_eq_add (k := 0) (by simpa using hb0)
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
    obtain ⟨b2, rb2, hpcb2, hmb2, hx6_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 715) (rd := .x6) (val := BitVec.ofNat 64 (b / 64)) (by omega) hpcb1 dec_715 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hb1_v, isqrt_bv64_srli6 (by omega)]) (by decide)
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
    obtain ⟨b9, rb9, hpcb9, hmb9, hx29_b9, hrb9⟩ := step_alu_ex (regions := regions) (s := b8) (idx := 722) (rd := .x29) (val := BitVec.ofNat 64 (b % 64)) (by omega) hpcb8 dec_722 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb8 .x5 (by decide)).trans ((hrb7 .x5 (by decide)).trans ((hrb6 .x5 (by decide)).trans ((hrb5 .x5 (by decide)).trans ((hrb4 .x5 (by decide)).trans ((hrb3 .x5 (by decide)).trans ((hrb2 .x5 (by decide)).trans hb1_v)))))), isqrt_bv64_andi63 (by omega)]) (by decide)
    obtain ⟨b10, rb10, hpcb10, hmb10, hx30_b10, hrb10⟩ := step_alu_ex (regions := regions) (s := b9) (idx := 723) (rd := .x30) (val := 1#64) (by omega) hpcb9 dec_723 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    obtain ⟨b11, rb11, hpcb11, hmb11, hx30_b11, hrb11⟩ := step_alu_ex (regions := regions) (s := b10) (idx := 724) (rd := .x30) (val := BitVec.ofNat 64 (2 ^ (b % 64))) (by omega) hpcb10 dec_724 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx30_b10, (hrb10 .x29 (by decide)).trans hx29_b9]; congr 2; apply BitVec.eq_of_toNat_eq; have hlt64 : 2 ^ (b % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.mod_lt b (by decide : 0 < 64)); rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, bv64_toNat_eq (a := b % 64) (by omega), Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega : b % 64 < 64), Nat.mod_eq_of_lt hlt64, bv64_toNat_eq hlt64]) (by decide)
    obtain ⟨b12, rb12, hpcb12, hmb12, hx28_b12, hrb12⟩ := step_alu_ex (regions := regions) (s := b11) (idx := 725) (rd := .x28) (val := cw_new) (by omega) hpcb11 dec_725 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb11 .x28 (by decide)).trans ((hrb10 .x28 (by decide)).trans ((hrb9 .x28 (by decide)).trans (hx28_b8.trans (show rdW b7 (cand + 8 * (b / 64)) = cw_old by simp [cw_old, rdW, MachineState.getMem, hmb7, hmb6, hmb5, hmb4, hmb3, hmb2, hmb1])))), hx30_b11]) (by decide)
    have hx6_b12 : b12.getReg .x6 = BitVec.ofNat 64 (cand + 8 * (b / 64)) := (hrb12 .x6 (by decide)).trans ((hrb11 .x6 (by decide)).trans ((hrb10 .x6 (by decide)).trans ((hrb9 .x6 (by decide)).trans ((hrb8 .x6 (by decide)).trans hx6_b7))))
    obtain ⟨b13, rb13, hpcb13, hwrb13, hfrb13, hrb13⟩ := step_sd_ex (regions := regions) (s := b12) (idx := 726) (addr := cand + 8 * (b / 64)) (by omega) hpcb12 dec_726 (by rw [hx6_b12, sext12_zero, BitVec.add_zero]) hcw.1 hcw.2.1 hcw.2.2
    have hmb12_eq : b12.mem = sc1.mem := hmb12.trans (hmb11.trans (hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))))))))
    have hcand_val : getU b13 cand L = getU s pr L + 2 ^ b := by
      have hbit0 : (cw_old.toNat / 2 ^ (b % 64)) % 2 = 0 :=
        isqrt_getU_bit0_of_mod_zero hb_lt (by rw [hU_cand0]; exact hrmod)
      have hupd := getU_update_limb (s := b12) (s' := b13) (dst := cand) (M := L) (k := b / 64) (by omega)
        (fun j _ hne => hfrb13 (cand + 8 * j) (by omega) (by omega))
      rw [hwrb13, hx28_b12, show rdW b12 (cand + 8 * (b / 64)) = cw_old by simp [cw_old, rdW, MachineState.getMem, hmb12_eq],
          show getU b12 cand L = getU sc1 cand L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmb12_eq], hU_cand0] at hupd
      have hwn := isqrt_bv64_or_pow2_of_bit0 (w := cw_old) (k := b % 64) (by omega) hbit0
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
