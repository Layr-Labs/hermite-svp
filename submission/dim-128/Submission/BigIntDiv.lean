import Submission.BigIntMul

/-!
# Verified Multi-Limb Unsigned Division (`bi_div_u`, Universal in `M, L`)

- `bi_div_u` (337..427): restoring binary long division `pa[M] / pb[L] -> pq[M], pr[L+1]`.
  Preserves `getU s pa M = getU s pb L * getU s' pq M + getU s' pr (L + 1)` and
  `getU s' pr (L + 1) < getU s pb L`, for any `0 < getU s pb L`, `0 < L`, `0 < M`.
  Only touches `pq[0..M-1]`, `pr[0..L]`, and header slots `sb + 40`, `sb + 160..207`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Exact set of memory addresses that `bi_div_u` may write. -/
def DivMod (pq pr M L sb : Nat) (a : Nat) : Prop :=
  InRange a pq (pq + 8 * M) ∨ InRange a pr (pr + 8 * (L + 1)) ∨
  a = sb + 40 ∨ InRange a (sb + 160) (sb + 208)

/-- Bit extraction helper: `(w >>> k) &&& 1` equals `BitVec.ofNat 64 ((w.toNat / 2 ^ k) % 2)`. -/
theorem bv64_bit_extract {w : BitVec 64} {k : Nat} (hk : k < 64) :
    (w >>> (BitVec.ofNat 64 k).toNat) &&& 1#64 = BitVec.ofNat 64 ((w.toNat / 2 ^ k) % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega),
      show (1#64).toNat = 1 by decide, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod,
      bv64_toNat_eq (by omega)]

/-- `andi a 63` equals `BitVec.ofNat 64 (a % 64)`. -/
theorem bv64_andi63 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a &&& signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 (a % 64) := by
  have hse : signExtend12 (63 : BitVec 12) = 63#64 := by decide
  rw [hse]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv64_toNat_eq ha, show (63#64).toNat = 63 by decide,
      bv64_toNat_eq (by omega)]
  have h63 : 63 = 2 ^ 6 - 1 := by decide
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]

/-- `srli a 6` equals `BitVec.ofNat 64 (a / 64)`. -/
theorem bv64_srli6 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> (6 : BitVec 6).toNat = BitVec.ofNat 64 (a / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq ha, show (6 : BitVec 6).toNat = 6 by decide,
      Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]

/-- `andi a 1` equals `BitVec.ofNat 64 (a % 2)`. -/
theorem bv64_andi1 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a &&& signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (a % 2) := by
  rw [sext12_one]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv64_toNat_eq ha, show (1#64).toNat = 1 by decide,
      Nat.and_one_is_mod, bv64_toNat_eq (by omega)]

/-- `1 <<< (a % 64)` equals `BitVec.ofNat 64 (2 ^ (a % 64))`. -/
theorem bv64_shl_one {k : Nat} (hk : k < 64) :
    (1#64) <<< (BitVec.ofNat 64 k).toNat = BitVec.ofNat 64 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 by decide, bv64_toNat_eq (by omega),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hp, bv64_toNat_eq hp]

/-- Adding `2^k` when bit `k` is 0 equals bitwise OR with `2^k`. -/
theorem nat_or_pow2_eq_add {a k : Nat} (hz : (a / 2 ^ k) % 2 = 0) :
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
theorem bv64_or_pow2_of_bit0 {w : BitVec 64} {k : Nat} (hk : k < 64)
    (hz : (w.toNat / 2 ^ k) % 2 = 0) :
    (w ||| BitVec.ofNat 64 (2 ^ k)).toNat = w.toNat + 2 ^ k := by
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  rw [BitVec.toNat_or, bv64_toNat_eq hp]
  exact nat_or_pow2_eq_add hz

/-- Splitting `getU s ptr M` at limb `q` (`q < M`): bit `64*q + r` is 0 if `getU s ptr M % 2^(64*q + r + 1) = 0`. -/
theorem getU_bit0_of_mod_zero {s : State} {ptr M b : Nat} (hb : b < 64 * M)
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

/-- Extracting bit `b` of `getU s ptr M` matches `(rdW s (ptr + 8*(b/64))).toNat / 2^(b%64) % 2`. -/
theorem getU_bit_eq {s : State} {ptr M b : Nat} (hb : b < 64 * M) :
    (getU s ptr M / 2 ^ b) % 2 = ((rdW s (ptr + 8 * (b / 64))).toNat / 2 ^ (b % 64)) % 2 := by
  have hq : b / 64 < M := by omega
  have hr : b % 64 < 64 := by omega
  set q := b / 64; set r := b % 64
  have hbq : b = 64 * q + r := by omega
  have hsplit : ∀ n, n ≤ M →
      getU s ptr M = getU s ptr n + (getU s (ptr + 8 * n) (M - n)) * 2 ^ (64 * n) := by
    intro n hn
    induction n with
    | zero => simp [getU]
    | succ n ih =>
      rw [ih (by omega), getU_succ]
      have hpos : M - n = (M - (n + 1)) + 1 := by omega
      have htail : getU s (ptr + 8 * n) (M - n) =
          (rdW s (ptr + 8 * n)).toNat + getU s (ptr + 8 * (n + 1)) (M - (n + 1)) * 2 ^ 64 := by
        rw [hpos]; unfold getU; rw [Finset.sum_range_succ']
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        rw [Finset.sum_mul]
        have : ∑ k ∈ Finset.range (M - (n + 1)),
              (rdW s (ptr + 8 * n + 8 * (k + 1))).toNat * 2 ^ (64 * (k + 1)) =
            ∑ k ∈ Finset.range (M - (n + 1)),
              (rdW s (ptr + 8 * (n + 1) + 8 * k)).toNat * 2 ^ (64 * k) * 2 ^ 64 :=
          Finset.sum_congr rfl fun k _ => by
            rw [show ptr + 8 * n + 8 * (k + 1) = ptr + 8 * (n + 1) + 8 * k by omega,
                show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]; ring
        rw [this]; omega
      rw [htail, show 64 * (n + 1) = 64 * n + 64 by omega, Nat.pow_add]; ring
  have hdivq : getU s ptr M / 2 ^ (64 * q) =
      (rdW s (ptr + 8 * q)).toNat + getU s (ptr + 8 * (q + 1)) (M - (q + 1)) * 2 ^ 64 := by
    rw [hsplit q (by omega), Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (getU_lt s ptr q), Nat.zero_add]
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
  rw [hbq, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivq]
  have hpow64 : 2 ^ 64 = 2 ^ (64 - r) * 2 ^ r := by
    rw [← Nat.pow_add, show 64 - r + r = 64 by omega]
  have hpos64 : 2 ∣ 2 ^ (64 - r) := by
    rw [show 64 - r = (64 - r - 1) + 1 by omega, Nat.pow_succ]; exact ⟨2 ^ (64 - r - 1), Nat.mul_comm _ _⟩
  rw [show getU s (ptr + 8 * (q + 1)) (M - (q + 1)) * 2 ^ 64 =
      (getU s (ptr + 8 * (q + 1)) (M - (q + 1)) * 2 ^ (64 - r)) * 2 ^ r by rw [hpow64]; ring,
      Nat.add_mul_div_right _ _ (by positivity)]
  obtain ⟨t, ht⟩ := hpos64
  rw [ht, show getU s (ptr + 8 * (q + 1)) (M - (q + 1)) * (2 * t) =
      (getU s (ptr + 8 * (q + 1)) (M - (q + 1)) * t) * 2 by ring,
      Nat.add_mul_mod_self_right]

-- =====================================================================
-- Shift-left loop du_sh (366..376): r[0..L] := (r[0..L] * 2 + bit) % 2^(64*(L+1))
-- =====================================================================
private theorem du_sh_loop {regions : MemoryRegions} {pr L1 : Nat}
    (hpr : BufOk regions pr L1 true) (hL1 : L1 < 2 ^ 60) :
    ∀ (rem i c : Nat) (s0 s : State),
      i + rem = L1 → c ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 135) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x7 = BitVec.ofNat 64 pr →
      s.getReg .x28 = BitVec.ofNat 64 L1 →
      s.getReg .x17 = BitVec.ofNat 64 c →
      (∀ j, i ≤ j → j < L1 → rdW s (pr + 8 * j) = rdW s0 (pr + 8 * j)) →
      getU s pr i = 2 * getU s0 pr i + (s0.getReg .x17).toNat - c * 2 ^ (64 * i) →
      c * 2 ^ (64 * i) ≤ 2 * getU s0 pr i + (s0.getReg .x17).toNat →
      ∃ s' : State, GuardedRunsLe regions s s' (1 + 11 * rem) (1 + 11 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * 146) ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x17 → r ≠ .x29 → r ≠ .x30 → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s s' (pr + 8 * i) (pr + 8 * L1) ∧
        (∃ cf : Nat, cf ≤ 1 ∧ cf * 2 ^ (64 * L1) ≤ 2 * getU s0 pr L1 + (s0.getReg .x17).toNat ∧
          getU s' pr L1 = 2 * getU s0 pr L1 + (s0.getReg .x17).toNat - cf * 2 ^ (64 * L1)) := by
  intro rem
  induction rem with
  | zero =>
    intro i c s0 s hsum hc hpc hx5 _ hx28 _ _ hinv hle
    have hi : i = L1 := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 135) (target := 146)
      (by omega) hpc dec_135 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx28, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (44 : BitVec 13) = BitVec.ofNat 13 44 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 135) (target := 146) (off := 44) (by decide) (by decide)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ _ _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, c, hc, hle, ?_⟩
    rw [show getU s1 pr i = getU s pr i from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm1]]; exact hinv
  | succ rem ih =>
    intro i c s0 s hsum hc hpc hx5 hx7 hx28 hx17 hpr_eq hinv hle
    have hi : i < L1 := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L1) hi (by omega)
    have hpr_lt := hpr.lt_pow64
    let wi := rdW s0 (pr + 8 * i)
    let c' := wi.toNat / 2 ^ 63
    let wnew : BitVec 64 := (wi <<< (1 : BitVec 6).toNat) ||| BitVec.ofNat 64 c
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 135) (target := 136)
      (by omega) hpc dec_135 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx28, hlt]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 136)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_136 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 137)
      (rd := .x6) (val := BitVec.ofNat 64 (pr + 8 * i)) (by omega) hpc2 dec_137 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx6_2, (hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7), bv64_add]) (by decide)
    have hpw := hpr.toRead.word hi
    have hpww := hpr.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 138)
      (addr := pr + 8 * i) (by omega) hpc3 dec_138 (by rw [hx6_3, sext12_zero, BitVec.add_zero])
      hpw.1 hpw.2.1 hpw.2.2 (by decide)
    have hx29_wi : s4.getReg .x29 = wi := by
      rw [hx29_4, show rdW s3 (pr + 8 * i) = rdW s (pr + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact hpr_eq i le_rfl hi
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 139)
      (rd := .x30) (val := BitVec.ofNat 64 c') (by omega) hpc4 dec_139 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx29_wi]
          exact congrArg (fun v => (s4.setReg .x30 v).setPC (s4.pc + 4#64)) (by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 by decide,
                Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by have := wi.isLt; omega)])) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 140)
      (rd := .x29) (val := wi <<< (1 : BitVec 6).toNat) (by omega) hpc5 dec_140 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr5 .x29 (by decide)).trans hx29_wi]) (by decide)
    have hx17_6 : s6.getReg .x17 = BitVec.ofNat 64 c :=
      (hr6 .x17 (by decide)).trans ((hr5 .x17 (by decide)).trans ((hr4 .x17 (by decide)).trans
        ((hr3 .x17 (by decide)).trans ((hr2 .x17 (by decide)).trans ((hr1 .x17).trans hx17)))))
    obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 141)
      (rd := .x29) (val := wnew) (by omega) hpc6 dec_141 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx29_6, hx17_6]) (by decide)
    have hx6_7 : s7.getReg .x6 = BitVec.ofNat 64 (pr + 8 * i) :=
      (hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3)))
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7) (idx := 142)
      (addr := pr + 8 * i) (by omega) hpc7 dec_142 (by rw [hx6_7, sext12_zero, BitVec.add_zero])
      hpww.1 hpww.2.1 hpww.2.2
    obtain ⟨s9, r9, hpc9, hm9, hx17_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 143)
      (rd := .x17) (val := BitVec.ofNat 64 c') (by omega) hpc8 dec_143 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have hx30_8 : s8.getReg .x30 = BitVec.ofNat 64 c' :=
            (hr8 .x30).trans ((hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans hx30_5))
          rw [hx30_8, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 144)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc9 dec_144 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 i :=
            (hr9 .x5 (by decide)).trans ((hr8 .x5).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
              ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans
                ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))
          rw [hx5_9, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (regions := regions) (s := s10) (idx := 145) (target := 135)
      (by omega) hpc10 dec_145 (pc_jal_bwd (off := 2097112) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s11 (pr + 8 * i) (pr + 8 * (i + 1)) := fun a ha hd => by
      rw [show rdW s11 a = rdW s8 a by simp [rdW, MachineState.getMem, hm11, hm10, hm9]]
      rw [hfr8 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_i : rdW s11 (pr + 8 * i) = wnew := by
      rw [show rdW s11 (pr + 8 * i) = rdW s8 (pr + 8 * i) by simp [rdW, MachineState.getMem, hm11, hm10, hm9]]
      exact hwr8.trans hx29_7
    have hwnew_val : wnew.toNat + c' * 2 ^ 64 = 2 * wi.toNat + c := by
      have hwi := wi.isLt
      have hs1 : (wi <<< 1).toNat = (2 * wi.toNat) % 2 ^ 64 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
      have hc'e : (2 * wi.toNat) % 2 ^ 64 + c' * 2 ^ 64 = 2 * wi.toNat := by
        dsimp [c']; omega
      have hor : wnew.toNat = (2 * wi.toNat) % 2 ^ 64 + c := by
        dsimp [wnew]; rw [hs1, bv64_toNat_eq (by omega)]
        by_cases hc0 : c = 0
        · simp [hc0]
        · have hc1 : c = 1 := by omega
          subst hc1
          exact nat_or_pow2_eq_add (k := 0) (by simp only [pow_zero, Nat.div_one]; omega)
      omega
    have hc'_le : c' ≤ 1 := by have := wi.isLt; dsimp [c']; omega
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hle' : c' * 2 ^ (64 * (i + 1)) ≤ 2 * getU s0 pr (i + 1) + (s0.getReg .x17).toNat := by
      rw [getU_succ, hpow]
      have h0 : (2 * wi.toNat + c) * 2 ^ (64 * i) = wnew.toNat * 2 ^ (64 * i) + c' * (2 ^ 64 * 2 ^ (64 * i)) := by
        rw [← hwnew_val]; ring
      dsimp only [wi] at h0; have : 0 < 2 ^ (64 * i) := by positivity
      nlinarith
    have hinv' : getU s11 pr (i + 1) =
        2 * getU s0 pr (i + 1) + (s0.getReg .x17).toNat - c' * 2 ^ (64 * (i + 1)) := by
      rw [getU_succ, getU_succ, hmem_step.getU_eq (by omega) (by omega), hwr_i, hinv, hpow]
      have h0 : (2 * wi.toNat + c) * 2 ^ (64 * i) = wnew.toNat * 2 ^ (64 * i) + c' * (2 ^ 64 * 2 ^ (64 * i)) := by
        rw [← hwnew_val]; ring
      dsimp only [wi] at h0
      have hp1 : c * 2 ^ (64 * i) ≤ 2 * getU s0 pr i + (s0.getReg .x17).toNat := hle
      have hp2 : c' * (2 ^ 64 * 2 ^ (64 * i)) ≤ 2 * (getU s0 pr i + (rdW s0 (pr + 8 * i)).toNat * 2 ^ (64 * i)) + (s0.getReg .x17).toNat := by
        rw [← hpow, ← getU_succ]; exact hle'
      zify [hp1, hp2] at hinv ⊢
      have h0z : (2 * (wi.toNat : Int) + c) * (2 : Int) ^ (64 * i) =
          (wnew.toNat : Int) * (2 : Int) ^ (64 * i) + (c' : Int) * ((2 : Int) ^ 64 * (2 : Int) ^ (64 * i)) := by
        exact_mod_cast h0
      dsimp only [wi] at h0z; linarith
    have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x17 → r ≠ .x29 → r ≠ .x30 → s11.getReg r = s.getReg r :=
      fun r h5 h6 h17 h29 h30 =>
        (hr11 r).trans ((hr10 r h5).trans ((hr9 r h17).trans ((hr8 r).trans ((hr7 r h29).trans
          ((hr6 r h29).trans ((hr5 r h30).trans ((hr4 r h29).trans ((hr3 r h6).trans ((hr2 r h6).trans (hr1 r))))))))))
    have r_body := ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hex⟩ := ih (i + 1) c' s0 s11 (by omega) hc'_le hpc11
      ((hr11 .x5).trans hx5_10)
      ((hkeep .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx7)
      ((hkeep .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28)
      ((hr11 .x17).trans ((hr10 .x17 (by decide)).trans hx17_9))
      (fun j hj1 hj2 => by rw [hmem_step.rdW_eq (by omega) (by right; omega)]; exact hpr_eq j (by omega) hj2)
      hinv' hle'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r h5 h6 h17 h29 h30 => (hregf r h5 h6 h17 h29 h30).trans (hkeep r h5 h6 h17 h29 h30),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hex⟩

-- =====================================================================
-- Subtract loop du_sb (394..408): r[0..L-1] -= b[0..L-1], returns final borrow
-- =====================================================================
private theorem du_sb_loop {regions : MemoryRegions} {pr pb L : Nat}
    (hpr : BufOk regions pr L true) (hpb : BufOk regions pb L false)
    (hdisj : pr + 8 * L ≤ pb ∨ pb + 8 * L ≤ pr) (hL : L < 2 ^ 60) :
    ∀ (rem i bw : Nat) (s0 s : State),
      i + rem = L → bw ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 163) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x7 = BitVec.ofNat 64 bw →
      s.getReg .x10 = BitVec.ofNat 64 pr →
      s.getReg .x11 = BitVec.ofNat 64 pr →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x13 = BitVec.ofNat 64 L →
      (∀ j, i ≤ j → j < L → rdW s (pr + 8 * j) = rdW s0 (pr + 8 * j)) →
      (∀ j, i ≤ j → j < L → rdW s (pb + 8 * j) = rdW s0 (pb + 8 * j)) →
      getU s pr i + getU s0 pb i = getU s0 pr i + bw * 2 ^ (64 * i) →
      ∃ s' : State, GuardedRunsLe regions s s' (1 + 15 * rem) (1 + 15 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * 178) ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s s' (pr + 8 * i) (pr + 8 * L) ∧
        (∃ bwf : Nat, bwf ≤ 1 ∧ s'.getReg .x7 = BitVec.ofNat 64 bwf ∧
          getU s' pr L + getU s0 pb L = getU s0 pr L + bwf * 2 ^ (64 * L)) := by
  intro rem
  induction rem with
  | zero =>
    intro i bw s0 s hsum hbw hpc hx5 hx7 _ _ _ hx13 _ _ hinv
    have hi : i = L := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 163) (target := 178)
      (by omega) hpc dec_163 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (60 : BitVec 13) = BitVec.ofNat 13 60 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 163) (target := 178) (off := 60) (by decide) (by decide)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ _ _ _ _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, bw, hbw, (hr1 .x7).trans hx7, ?_⟩
    rw [show getU s1 pr i = getU s pr i from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm1]]; exact hinv
  | succ rem ih =>
    intro i bw s0 s hsum hbw hpc hx5 hx7 hx10 hx11 hx12 hx13 ha_eq hb_eq hinv
    have hi : i < L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    have hpr_lt := hpr.lt_pow64; have hpb_lt := hpb.lt_pow64
    let wa := rdW s0 (pr + 8 * i)
    let wb := rdW s0 (pb + 8 * i)
    let b1 : Nat := if wa.toNat < wb.toNat then 1 else 0
    let w1 : BitVec 64 := wa - wb
    let b2 : Nat := if w1.toNat < bw then 1 else 0
    let w2 : BitVec 64 := w1 - BitVec.ofNat 64 bw
    let bw' : Nat := if b1 = 1 ∨ b2 = 1 then 1 else 0
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 163) (target := 164)
      (by omega) hpc dec_163 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hlt]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 164)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_164 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 165)
      (rd := .x28) (val := BitVec.ofNat 64 (pr + 8 * i)) (by omega) hpc2 dec_165 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx6_2, bv64_add]) (by decide)
    have hwa_p := hpr.toRead.word hi
    have hwa_pw := hpr.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 166)
      (addr := pr + 8 * i) (by omega) hpc3 dec_166 (by rw [hx28_3, sext12_zero, BitVec.add_zero])
      hwa_p.1 hwa_p.2.1 hwa_p.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 167)
      (rd := .x29) (val := BitVec.ofNat 64 (pb + 8 * i)) (by omega) hpc4 dec_167 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12))),
              (hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2), bv64_add]) (by decide)
    have hwb_p := hpb.word hi
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 168)
      (addr := pb + 8 * i) (by omega) hpc5 dec_168 (by rw [hx29_5, sext12_zero, BitVec.add_zero])
      hwb_p.1 hwb_p.2.1 hwb_p.2.2 (by decide)
    have hx28_wa : s6.getReg .x28 = wa := by
      rw [(hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_4)]
      simp [wa, rdW, MachineState.getMem, hm3, hm2, hm1]; exact ha_eq i le_rfl hi
    have hx29_wb : s6.getReg .x29 = wb := by
      rw [hx29_6]; simp [wb, rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]; exact hb_eq i le_rfl hi
    obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 169)
      (rd := .x31) (val := BitVec.ofNat 64 b1) (by omega) hpc6 dec_169 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_wa, hx29_wb]
          by_cases hlt' : wa.toNat < wb.toNat <;> simp [BitVec.ult, b1, hlt']) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 170)
      (rd := .x30) (val := w1) (by omega) hpc7 dec_170 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr7 .x28 (by decide)).trans hx28_wa, (hr7 .x29 (by decide)).trans hx29_wb]) (by decide)
    have hx7_8 : s8.getReg .x7 = BitVec.ofNat 64 bw :=
      (hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans
        ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans
          ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))))
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 171)
      (rd := .x28) (val := BitVec.ofNat 64 b2) (by omega) hpc8 dec_171 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_8, hx7_8, BitVec.ult, bv64_toNat_eq (by omega)]
          by_cases hlt' : w1.toNat < bw <;> simp [b2, hlt']) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx30_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 172)
      (rd := .x30) (val := w2) (by omega) hpc9 dec_172 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr9 .x30 (by decide)).trans hx30_8, (hr9 .x7 (by decide)).trans hx7_8]) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 173)
      (rd := .x7) (val := BitVec.ofNat 64 bw') (by omega) hpc10 dec_173 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr10 .x31 (by decide)).trans ((hr9 .x31 (by decide)).trans ((hr8 .x31 (by decide)).trans hx31_7)),
              (hr10 .x28 (by decide)).trans hx28_9]
          by_cases h1 : wa.toNat < wb.toNat <;> by_cases h2 : w1.toNat < bw <;> simp [b1, b2, bw', h1, h2]) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 174)
      (rd := .x29) (val := BitVec.ofNat 64 (pr + 8 * i)) (by omega) hpc11 dec_174 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have hx10_11 : s11.getReg .x10 = BitVec.ofNat 64 pr :=
            (hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans
              ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans
                ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
                  ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10))))))))))
          have hx6_11 : s11.getReg .x6 = BitVec.ofNat 64 (8 * i) :=
            (hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans
              ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans
                ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2))))))))
          rw [hx10_11, hx6_11, bv64_add]) (by decide)
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12) (idx := 175)
      (addr := pr + 8 * i) (by omega) hpc12 dec_175 (by rw [hx29_12, sext12_zero, BitVec.add_zero])
      hwa_pw.1 hwa_pw.2.1 hwa_pw.2.2
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 176)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc13 dec_176 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 i :=
            (hr13 .x5).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans
              ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
                ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
                  ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))))))
          rw [hx5_13, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_j_ex (regions := regions) (s := s14) (idx := 177) (target := 163)
      (by omega) hpc14 dec_177 (pc_jal_bwd (off := 2097096) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s15 (pr + 8 * i) (pr + 8 * (i + 1)) := fun a ha hd => by
      rw [show rdW s15 a = rdW s13 a by simp [rdW, MachineState.getMem, hm15, hm14]]
      rw [hfr13 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_i : rdW s15 (pr + 8 * i) = w2 := by
      rw [show rdW s15 (pr + 8 * i) = rdW s13 (pr + 8 * i) by simp [rdW, MachineState.getMem, hm15, hm14]]
      exact hwr13.trans ((hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans hx30_10))
    have hstep_math : w2.toNat + wb.toNat + bw = wa.toNat + bw' * 2 ^ 64 := by
      have hwa_lt := wa.isLt; have hwb_lt := wb.isLt
      have hw1 : w1.toNat = (2 ^ 64 - wb.toNat + wa.toNat) % 2 ^ 64 := BitVec.toNat_sub wa wb
      have hw2 : w2.toNat = (2 ^ 64 - bw + w1.toNat) % 2 ^ 64 := by
        rw [show w2 = w1 - BitVec.ofNat 64 bw from rfl, BitVec.toNat_sub, bv64_toNat_eq (by omega)]
      by_cases h1 : wa.toNat < wb.toNat <;> by_cases h2 : w1.toNat < bw <;> simp [b1, b2, bw', h1, h2] <;> omega
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hinv' : getU s15 pr (i + 1) + getU s0 pb (i + 1) = getU s0 pr (i + 1) + bw' * 2 ^ (64 * (i + 1)) := by
      rw [getU_succ, getU_succ, getU_succ, hmem_step.getU_eq (by omega) (by omega), hwr_i, hpow]
      have : (w2.toNat + wb.toNat + bw) * 2 ^ (64 * i) = (wa.toNat + bw' * 2 ^ 64) * 2 ^ (64 * i) := by
        rw [hstep_math]
      dsimp only [wa, wb] at this; linarith
    have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s15.getReg r = s.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hr15 r).trans ((hr14 r h5).trans ((hr13 r).trans ((hr12 r h29).trans ((hr11 r h7).trans
        ((hr10 r h30).trans ((hr9 r h28).trans ((hr8 r h30).trans ((hr7 r h31).trans
          ((hr6 r h29).trans ((hr5 r h29).trans ((hr4 r h28).trans ((hr3 r h28).trans
            ((hr2 r h6).trans (hr1 r))))))))))))))
    have r_body := ((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hex⟩ := ih (i + 1) bw' s0 s15 (by omega) (by dsimp [bw']; split_ifs <;> omega)
      hpc15 ((hr15 .x5).trans hx5_14)
      ((hr15 .x7).trans ((hr14 .x7 (by decide)).trans ((hr13 .x7).trans ((hr12 .x7 (by decide)).trans hx7_11))))
      ((hkeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hkeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hkeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (fun j hj1 hj2 => by rw [hmem_step.rdW_eq (by omega) (by right; omega)]; exact ha_eq j (by omega) hj2)
      (fun j hj1 hj2 => by
        rw [hmem_step.rdW_eq (by omega) (match hdisj with
          | Or.inl h => Or.inr (by omega)
          | Or.inr h => Or.inl (by omega))]
        exact hb_eq j (by omega) hj2)
      hinv'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r h5 h6 h7 h28 h29 h30 h31 => (hregf r h5 h6 h7 h28 h29 h30 h31).trans (hkeep r h5 h6 h7 h28 h29 h30 h31),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hex⟩

-- =====================================================================
-- Subtract-and-set-bit branch (388..423) of du_bit_loop
-- =====================================================================
private theorem du_ge_branch {regions : MemoryRegions} {pq pr pa pb sb M L b : Nat}
    {s0 s s_sh c_ent : State}
    (hpq : BufOk regions pq M true) (hpr : BufOk regions pr (L + 1) true)
    (hpa : BufOk regions pa M false) (hpb : BufOk regions pb L false)
    (hhdr : HdrOk regions sb)
    (hdisj_qr : pq + 8 * M ≤ pr ∨ pr + 8 * (L + 1) ≤ pq)
    (hdisj_rb : pr + 8 * (L + 1) ≤ pb ∨ pb + 8 * L ≤ pr)
    (hdisj_qh : pq + 8 * M ≤ sb ∨ sb + 256 ≤ pq)
    (hdisj_rh : pr + 8 * (L + 1) ≤ sb ∨ sb + 256 ≤ pr)
    (hLpos : 0 < L) (hL : L < 2 ^ 50) (hM : M < 2 ^ 50) (hb_lt : b < 64 * M)
    (hpb_sh : getU s_sh pb L = getU s0 pb L)
    (h160_sh : rdW s_sh (sb + 160) = BitVec.ofNat 64 pq)
    (h168_sh : rdW s_sh (sb + 168) = BitVec.ofNat 64 pr)
    (h184_sh : rdW s_sh (sb + 184) = BitVec.ofNat 64 pb)
    (h200_sh : rdW s_sh (sb + 200) = BitVec.ofNat 64 L)
    (hmem_s_sh : MemExcept s s_sh (fun a => InRange a pr (pr + 8 * (L + 1))))
    (hmem_s0_sh : MemExcept s0 s_sh (DivMod pq pr M L sb))
    (hqmod : getU s pq M % 2 ^ (b + 1) = 0)
    (hq_even : (getU s pq M / 2 ^ (b + 1)) * 2 ^ (b + 1) = getU s pq M)
    (hq_div_b : getU s pq M / 2 ^ b = 2 * (getU s pq M / 2 ^ (b + 1)))
    (hdiv_step_base : getU s0 pa M / 2 ^ b = getU s0 pb L * (2 * (getU s pq M / 2 ^ (b + 1))) + getU s_sh pr (L + 1))
    (hrem_sh_lt : getU s_sh pr (L + 1) < 2 * getU s0 pb L)
    (hge_rb : getU s0 pb L ≤ getU s_sh pr (L + 1))
    (hpce : c_ent.pc = BitVec.ofNat 64 (4096 + 4 * 157))
    (hme : c_ent.mem = s_sh.mem)
    (hx16e : c_ent.getReg .x16 = BitVec.ofNat 64 b)
    (hx21e : c_ent.getReg .x21 = BitVec.ofNat 64 sb)
    (hcse : ∀ r, IsCalleeSaved r → r ≠ .x1 → c_ent.getReg r = s0.getReg r) :
    ∃ sf : State, GuardedRunsLe regions c_ent sf (24 + 15 * L) (24 + 15 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 193) ∧
      sf.getReg .x16 = BitVec.ofNat 64 b ∧
      sf.getReg .x21 = BitVec.ofNat 64 sb ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (DivMod pq pr M L sb) ∧
      getU s0 pa M / 2 ^ b = getU s0 pb L * (getU sf pq M / 2 ^ b) + getU sf pr (L + 1) ∧
      getU sf pr (L + 1) < getU s0 pb L ∧
      getU sf pq M % 2 ^ b = 0 ∧
      (∀ off, off ∈ [40, 160, 168, 176, 184, 192, 200] → rdW sf (sb + off) = rdW s_sh (sb + off)) := by
  have hpq_lt := hpq.lt_pow64; have hpr_lt := hpr.lt_pow64
  have hpb_lt := hpb.lt_pow64; have hh_lt := hhdr.lt_pow64
  have hs160 := hhdr.toRead.word (show 20 < 32 by decide)
  have hs168 := hhdr.toRead.word (show 21 < 32 by decide)
  have hs184 := hhdr.toRead.word (show 23 < 32 by decide)
  have hs200 := hhdr.toRead.word (show 25 < 32 by decide)
  have hpr_top := hpr.toRead.word (show L < L + 1 by omega)
  have hpr_topw := hpr.word (show L < L + 1 by omega)
  have h168e : rdW c_ent (sb + 168) = BitVec.ofNat 64 pr := by simp [rdW, MachineState.getMem, hme]; exact h168_sh
  have h184e : rdW c_ent (sb + 184) = BitVec.ofNat 64 pb := by simp [rdW, MachineState.getMem, hme]; exact h184_sh
  have h200e : rdW c_ent (sb + 200) = BitVec.ofNat 64 L := by simp [rdW, MachineState.getMem, hme]; exact h200_sh
  have h160e : rdW c_ent (sb + 160) = BitVec.ofNat 64 pq := by simp [rdW, MachineState.getMem, hme]; exact h160_sh
  -- 388..393 setup du_sb
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := c_ent) (idx := 157)
    (addr := sb + 168) (by omega) hpce dec_157 (by rw [hx21e, show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (off := 168) (by decide)])
    hs168.1 hs168.2.1 hs168.2.2 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 158)
    (rd := .x11) (val := BitVec.ofNat 64 pr) (by omega) hpcd1 dec_158 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx10_d1, h168e, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ := step_ld_ex (regions := regions) (s := d2) (idx := 159)
    (addr := sb + 184) (by omega) hpcd2 dec_159 (by rw [(hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans hx21e), show (184 : BitVec 12) = BitVec.ofNat 12 184 from rfl, bv64_add_sext12_nat (off := 184) (by decide)])
    hs184.1 hs184.2.1 hs184.2.2 (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx13_d4, hrd4⟩ := step_ld_ex (regions := regions) (s := d3) (idx := 160)
    (addr := sb + 200) (by omega) hpcd3 dec_160 (by rw [(hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans hx21e)), show (200 : BitVec 12) = BitVec.ofNat 12 200 from rfl, bv64_add_sext12_nat (off := 200) (by decide)])
    hs200.1 hs200.2.1 hs200.2.2 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx5_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 161)
    (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpcd4 dec_161 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx7_d6, hrd6⟩ := step_alu_ex (regions := regions) (s := d5) (idx := 162)
    (rd := .x7) (val := BitVec.ofNat 64 0) (by omega) hpcd5 dec_162 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hmd6_eq : d6.mem = s_sh.mem := hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hme)))))
  obtain ⟨ds, rds, hpcds, hregds, hmemds, bwf, hbwf, hx7_ds, hsub_eq⟩ :=
    du_sb_loop (hpr.sub (off := 0) (by omega)) hpb (by rcases hdisj_rb with h|h <;> omega) (by omega)
      L 0 0 d6 d6 (by omega) (by omega) hpcd6
      ((hrd6 .x5 (by decide)).trans hx5_d5) hx7_d6
      ((hrd6 .x10 (by decide)).trans ((hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans (hx10_d1.trans h168e))))))
      ((hrd6 .x11 (by decide)).trans ((hrd5 .x11 (by decide)).trans ((hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans hx11_d2))))
      ((hrd6 .x12 (by decide)).trans ((hrd5 .x12 (by decide)).trans ((hrd4 .x12 (by decide)).trans (hx12_d3.trans (by simp [rdW, MachineState.getMem, hmd2, hmd1]; exact h184e)))))
      ((hrd6 .x13 (by decide)).trans ((hrd5 .x13 (by decide)).trans (hx13_d4.trans (by simp [rdW, MachineState.getMem, hmd3, hmd2, hmd1]; exact h200e))))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by simp [getU])
  simp only [Nat.mul_zero, Nat.add_zero] at hsub_eq
  -- 409..413 subtract final borrow bwf from pr[L]
  have hreg_d6_eq : ∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      d6.getReg r = c_ent.getReg r := fun r h5 h7 h10 h11 h12 h13 =>
    (hrd6 r h7).trans ((hrd5 r h5).trans ((hrd4 r h13).trans ((hrd3 r h12).trans ((hrd2 r h11).trans (hrd1 r h10)))))
  have hx13_ds : ds.getReg .x13 = BitVec.ofNat 64 L :=
    (hregds .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hrd6 .x13 (by decide)).trans ((hrd5 .x13 (by decide)).trans (hx13_d4.trans (by simp [rdW, MachineState.getMem, hmd3, hmd2, hmd1]; exact h200e))))
  have hx10_ds : ds.getReg .x10 = BitVec.ofNat 64 pr :=
    (hregds .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hrd6 .x10 (by decide)).trans ((hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans (hx10_d1.trans h168e))))))
  obtain ⟨g1, rg1, hpcg1, hmg1, hx6_g1, hrg1⟩ := step_alu_ex (regions := regions) (s := ds) (idx := 178)
    (rd := .x6) (val := BitVec.ofNat 64 (8 * L)) (by omega) hpcds dec_178 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx13_ds, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx6_g2, hrg2⟩ := step_alu_ex (regions := regions) (s := g1) (idx := 179)
    (rd := .x6) (val := BitVec.ofNat 64 (pr + 8 * L)) (by omega) hpcg1 dec_179 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hrg1 .x10 (by decide)).trans hx10_ds, hx6_g1, bv64_add]) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx28_g3, hrg3⟩ := step_ld_ex (regions := regions) (s := g2) (idx := 180)
    (addr := pr + 8 * L) (by omega) hpcg2 dec_180 (by rw [hx6_g2, sext12_zero, BitVec.add_zero])
    hpr_top.1 hpr_top.2.1 hpr_top.2.2 (by decide)
  let top_new : BitVec 64 := rdW s_sh (pr + 8 * L) - BitVec.ofNat 64 bwf
  obtain ⟨g4, rg4, hpcg4, hmg4, hx28_g4, hrg4⟩ := step_alu_ex (regions := regions) (s := g3) (idx := 181)
    (rd := .x28) (val := top_new) (by omega) hpcg3 dec_181 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [hx28_g3, show rdW g2 (pr + 8 * L) = rdW ds (pr + 8 * L) by simp [rdW, MachineState.getMem, hmg2, hmg1],
            hmemds.rdW_eq (by omega) (by right; omega),
            show rdW d6 (pr + 8 * L) = rdW s_sh (pr + 8 * L) by simp [rdW, MachineState.getMem, hmd6_eq],
            (hrg3 .x7 (by decide)).trans ((hrg2 .x7 (by decide)).trans ((hrg1 .x7 (by decide)).trans hx7_ds))]) (by decide)
  obtain ⟨g5, rg5, hpcg5, hwrg5, hfrg5, hrg5⟩ := step_sd_ex (regions := regions) (s := g4) (idx := 182)
    (addr := pr + 8 * L) (by omega) hpcg4 dec_182 (by rw [(hrg4 .x6 (by decide)).trans ((hrg3 .x6 (by decide)).trans hx6_g2), sext12_zero, BitVec.add_zero])
    hpr_topw.1 hpr_topw.2.1 hpr_topw.2.2
  have hsub_sh : getU ds pr L + getU s0 pb L = getU s_sh pr L + bwf * 2 ^ (64 * L) := by
    rw [show getU d6 pr L = getU s_sh pr L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmd6_eq],
        show getU d6 pb L = getU s_sh pb L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmd6_eq],
        hpb_sh] at hsub_eq
    exact hsub_eq
  have htop_le : bwf ≤ (rdW s_sh (pr + 8 * L)).toNat := by
    have hge' : getU s0 pb L ≤ getU s_sh pr L + (rdW s_sh (pr + 8 * L)).toNat * 2 ^ (64 * L) := by
      rw [← getU_succ]; exact hge_rb
    by_contra hlt'
    have hbw1 : bwf = 1 := by omega
    have htop0 : (rdW s_sh (pr + 8 * L)).toNat = 0 := by omega
    rw [hbw1] at hsub_sh; rw [htop0] at hge'
    have := getU_lt ds pr L
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hsub_sh hge'
    omega
  have hr_sub_val : getU g5 pr (L + 1) + getU s0 pb L = getU s_sh pr (L + 1) := by
    rw [getU_succ, getU_succ, show getU g5 pr L = getU ds pr L from getU_congr fun j hj => by
          rw [hfrg5 (pr + 8 * j) (by omega) (by omega)]
          simp [rdW, MachineState.getMem, hmg4, hmg3, hmg2, hmg1],
        hwrg5, hx28_g4]
    have htop_nat : top_new.toNat = (rdW s_sh (pr + 8 * L)).toNat - bwf := by
      dsimp [top_new]; rw [bv64_toNat_eq (by omega)]
      have := (rdW s_sh (pr + 8 * L)).isLt; omega
    rw [htop_nat]
    have hsub_mul := Nat.sub_mul (rdW s_sh (pr + 8 * L)).toNat bwf (2 ^ (64 * L))
    have hmul_le : bwf * 2 ^ (64 * L) ≤ (rdW s_sh (pr + 8 * L)).toNat * 2 ^ (64 * L) :=
      Nat.mul_le_mul_right _ htop_le
    omega
  have hreg_g5_eq : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      g5.getReg r = ds.getReg r := fun r _ h6 _ h28 _ _ _ =>
    (hrg5 r).trans ((hrg4 r h28).trans ((hrg3 r h28).trans ((hrg2 r h6).trans (hrg1 r h6))))
  have h21_g5 : g5.getReg .x21 = BitVec.ofNat 64 sb :=
    (hreg_g5_eq .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hregds .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg_d6_eq .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21e))
  have hx16_g5 : g5.getReg .x16 = BitVec.ofNat 64 b :=
    (hreg_g5_eq .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hregds .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hreg_d6_eq .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16e))
  have hmem_g5_sh : MemExcept s_sh g5 (fun a => InRange a pr (pr + 8 * (L + 1))) := fun a ha hnot => by
    simp only [InRange] at hnot; push Not at hnot
    rw [hfrg5 a ha (by omega),
        show rdW g4 a = rdW ds a by simp [rdW, MachineState.getMem, hmg4, hmg3, hmg2, hmg1],
        hmemds.rdW_eq ha (by omega),
        show rdW d6 a = rdW s_sh a by simp [rdW, MachineState.getMem, hmd6_eq]]
  -- 414..423 set bit b in pq
  obtain ⟨q1, rq1, hpcq1, hmq1, hx5_q1, hrq1⟩ := step_alu_ex (regions := regions) (s := g5) (idx := 183)
    (rd := .x5) (val := BitVec.ofNat 64 (b / 64)) (by omega) hpcg5 dec_183 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx16_g5, bv64_srli6 (by omega)]) (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx5_q2, hrq2⟩ := step_alu_ex (regions := regions) (s := q1) (idx := 184)
    (rd := .x5) (val := BitVec.ofNat 64 (8 * (b / 64))) (by omega) hpcq1 dec_184 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_q1, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx6_q3, hrq3⟩ := step_ld_ex (regions := regions) (s := q2) (idx := 185)
    (addr := sb + 160) (by omega) hpcq2 dec_185 (by rw [(hrq2 .x21 (by decide)).trans ((hrq1 .x21 (by decide)).trans h21_g5), show (160 : BitVec 12) = BitVec.ofNat 12 160 from rfl, bv64_add_sext12_nat (off := 160) (by decide)])
    hs160.1 hs160.2.1 hs160.2.2 (by decide)
  have h160_g5 : rdW g5 (sb + 160) = BitVec.ofNat 64 pq :=
    (hmem_g5_sh (sb + 160) (by omega) (by simp [InRange]; rcases hdisj_rh with h|h <;> omega)).trans h160_sh
  obtain ⟨q4, rq4, hpcq4, hmq4, hx5_q4, hrq4⟩ := step_alu_ex (regions := regions) (s := q3) (idx := 186)
    (rd := .x5) (val := BitVec.ofNat 64 (pq + 8 * (b / 64))) (by omega) hpcq3 dec_186 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [hx6_q3, show rdW q2 (sb + 160) = rdW g5 (sb + 160) by simp [rdW, MachineState.getMem, hmq2, hmq1],
            h160_g5, (hrq3 .x5 (by decide)).trans hx5_q2, bv64_add]) (by decide)
  have hpqw := hpq.word (show b / 64 < M by omega)
  have hpqrw := hpq.toRead.word (show b / 64 < M by omega)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx7_q5, hrq5⟩ := step_ld_ex (regions := regions) (s := q4) (idx := 187)
    (addr := pq + 8 * (b / 64)) (by omega) hpcq4 dec_187 (by rw [hx5_q4, sext12_zero, BitVec.add_zero])
    hpqrw.1 hpqrw.2.1 hpqrw.2.2 (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx28_q6, hrq6⟩ := step_alu_ex (regions := regions) (s := q5) (idx := 188)
    (rd := .x28) (val := BitVec.ofNat 64 (b % 64)) (by omega) hpcq5 dec_188 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hrq5 .x16 (by decide)).trans ((hrq4 .x16 (by decide)).trans ((hrq3 .x16 (by decide)).trans ((hrq2 .x16 (by decide)).trans ((hrq1 .x16 (by decide)).trans hx16_g5)))),
            bv64_andi63 (by omega)]) (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx29_q7, hrq7⟩ := step_alu_ex (regions := regions) (s := q6) (idx := 189)
    (rd := .x29) (val := 1#64) (by omega) hpcq6 dec_189 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one]; rfl) (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx29_q8, hrq8⟩ := step_alu_ex (regions := regions) (s := q7) (idx := 190)
    (rd := .x29) (val := BitVec.ofNat 64 (2 ^ (b % 64))) (by omega) hpcq7 dec_190 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx29_q7, (hrq7 .x28 (by decide)).trans hx28_q6, Nat.mod_eq_of_lt (by rw [bv64_toNat_eq (by omega)]; omega), bv64_shl_one (by omega)]) (by decide)
  let qw_old := rdW s (pq + 8 * (b / 64))
  let qw_new : BitVec 64 := qw_old ||| BitVec.ofNat 64 (2 ^ (b % 64))
  have hqw_eq : rdW q4 (pq + 8 * (b / 64)) = qw_old := by
    rw [show rdW q4 (pq + 8 * (b / 64)) = rdW g5 (pq + 8 * (b / 64)) by simp [rdW, MachineState.getMem, hmq4, hmq3, hmq2, hmq1]]
    rw [hmem_g5_sh (pq + 8 * (b / 64)) (by omega) (by simp [InRange]; rcases hdisj_qr with h|h <;> omega)]
    exact (hmem_s_sh (pq + 8 * (b / 64)) (by omega) (by simp [InRange]; rcases hdisj_qr with h|h <;> omega))
  obtain ⟨q9, rq9, hpcq9, hmq9, hx7_q9, hrq9⟩ := step_alu_ex (regions := regions) (s := q8) (idx := 191)
    (rd := .x7) (val := qw_new) (by omega) hpcq8 dec_191 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hrq8 .x7 (by decide)).trans ((hrq7 .x7 (by decide)).trans ((hrq6 .x7 (by decide)).trans (hx7_q5.trans hqw_eq))),
            hx29_q8]) (by decide)
  have hx5_q9 : q9.getReg .x5 = BitVec.ofNat 64 (pq + 8 * (b / 64)) :=
    (hrq9 .x5 (by decide)).trans ((hrq8 .x5 (by decide)).trans ((hrq7 .x5 (by decide)).trans ((hrq6 .x5 (by decide)).trans ((hrq5 .x5 (by decide)).trans hx5_q4))))
  obtain ⟨q10, rq10, hpcq10, hwrq10, hfrq10, hrq10⟩ := step_sd_ex (regions := regions) (s := q9) (idx := 192)
    (addr := pq + 8 * (b / 64)) (by omega) hpcq9 dec_192 (by rw [hx5_q9, sext12_zero, BitVec.add_zero])
    hpqw.1 hpqw.2.1 hpqw.2.2
  have hbit0 : (qw_old.toNat / 2 ^ (b % 64)) % 2 = 0 :=
    getU_bit0_of_mod_zero hb_lt (by
      have : 2 ^ (b + 1) ∣ getU s pq M := Nat.dvd_of_mod_eq_zero hqmod
      exact Nat.mod_eq_zero_of_dvd this)
  have hq_upd : getU q10 pq M = getU s pq M + 2 ^ b := by
    have hq_s_g5 : getU q9 pq M = getU s pq M :=
      getU_congr fun j hj => by
        rw [show rdW q9 (pq + 8 * j) = rdW g5 (pq + 8 * j) by
          simp [rdW, MachineState.getMem, hmq9, hmq8, hmq7, hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]]
        rw [hmem_g5_sh (pq + 8 * j) (by omega) (by simp [InRange]; rcases hdisj_qr with h|h <;> omega)]
        exact hmem_s_sh (pq + 8 * j) (by omega) (by simp [InRange]; rcases hdisj_qr with h|h <;> omega)
    have hlimb := getU_update_limb (s := q9) (s' := q10) (dst := pq) (M := M) (k := b / 64) (by omega)
      (fun j hj hne => hfrq10 (pq + 8 * j) (by omega) (by omega))
    rw [hwrq10, hx7_q9, show rdW q9 (pq + 8 * (b / 64)) = qw_old by
          rw [show rdW q9 (pq + 8 * (b / 64)) = rdW q4 (pq + 8 * (b / 64)) by
            simp [rdW, MachineState.getMem, hmq9, hmq8, hmq7, hmq6, hmq5]]
          exact hqw_eq,
        hq_s_g5] at hlimb
    have hwn := bv64_or_pow2_of_bit0 (w := qw_old) (k := b % 64) (by omega) hbit0
    have hpow_b : 2 ^ (b % 64) * 2 ^ (64 * (b / 64)) = 2 ^ b := by
      rw [← Nat.pow_add, show b % 64 + 64 * (b / 64) = b by omega]
    rw [hwn, Nat.add_mul, hpow_b] at hlimb; omega
  have hq_div' : getU q10 pq M / 2 ^ b = 2 * (getU s pq M / 2 ^ (b + 1)) + 1 := by
    rw [hq_upd, Nat.add_div_right _ (by positivity), hq_div_b]
  have hq_mod' : getU q10 pq M % 2 ^ b = 0 := by
    have hsplit : getU s pq M = (2 * (getU s pq M / 2 ^ (b + 1))) * 2 ^ b := by
      calc getU s pq M = (getU s pq M / 2 ^ (b + 1)) * 2 ^ (b + 1) := hq_even.symm
        _ = (2 * (getU s pq M / 2 ^ (b + 1))) * 2 ^ b := by rw [Nat.pow_succ]; ring
    rw [hq_upd, Nat.add_mod_right]; conv_lhs => rw [hsplit]
    exact Nat.mul_mod_left _ _
  have hr_q10 : getU q10 pr (L + 1) = getU g5 pr (L + 1) :=
    getU_congr fun j hj => by
      rw [hfrq10 (pr + 8 * j) (by omega) (by rcases hdisj_qr with h|h <;> omega)]
      simp [rdW, MachineState.getMem, hmq9, hmq8, hmq7, hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]
  have hmem_q10 : MemExcept s0 q10 (DivMod pq pr M L sb) :=
    hmem_s0_sh.trans ((hmem_g5_sh.mono fun a ha => Or.inr (Or.inl ha)).trans
      ((MemExcept.of_mem_eq (hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1)))))))) _).trans
        (fun a ha hnot => hfrq10 a ha (by simp only [InRange] at hnot; push Not at hnot; omega))))
  have hcs_q10 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q10.getReg r = s0.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hg5r : g5.getReg r = s0.getReg r :=
      (hreg_g5_eq r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2).trans
        ((hregds r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2).trans
          ((hreg_d6_eq r hne.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1).trans (hcse r hr h1)))
    exact (hrq10 r).trans ((hrq9 r hne.2.2.1).trans ((hrq8 r hne.2.2.2.2.2.2.2.2.1).trans
      ((hrq7 r hne.2.2.2.2.2.2.2.2.1).trans ((hrq6 r hne.2.2.2.2.2.2.2.1).trans
        ((hrq5 r hne.2.2.1).trans ((hrq4 r hne.1).trans ((hrq3 r hne.2.1).trans
          ((hrq2 r hne.1).trans ((hrq1 r hne.1).trans hg5r)))))))))
  have r_sub_all := ((GuardedRunsLe.of_exact (((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6)).thenDo rds).thenDo
    (GuardedRunsLe.of_exact ((((rg1.thenDo rg2).thenDo rg3).thenDo rg4).thenDo rg5))
  have r_set_all := (((((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9).thenDo rq10)
  refine ⟨q10, (r_sub_all.thenDo (GuardedRunsLe.of_exact r_set_all)).mono (by omega) (by simp only [instructionCycles]; omega),
    hpcq10,
    (hrq10 .x16).trans ((hrq9 .x16 (by decide)).trans ((hrq8 .x16 (by decide)).trans ((hrq7 .x16 (by decide)).trans ((hrq6 .x16 (by decide)).trans ((hrq5 .x16 (by decide)).trans ((hrq4 .x16 (by decide)).trans ((hrq3 .x16 (by decide)).trans ((hrq2 .x16 (by decide)).trans ((hrq1 .x16 (by decide)).trans hx16_g5))))))))),
    (hrq10 .x21).trans ((hrq9 .x21 (by decide)).trans ((hrq8 .x21 (by decide)).trans ((hrq7 .x21 (by decide)).trans ((hrq6 .x21 (by decide)).trans ((hrq5 .x21 (by decide)).trans ((hrq4 .x21 (by decide)).trans ((hrq3 .x21 (by decide)).trans ((hrq2 .x21 (by decide)).trans ((hrq1 .x21 (by decide)).trans h21_g5))))))))),
    hcs_q10, hmem_q10, ?_, ?_, hq_mod', ?_⟩
  · rw [hq_div', hr_q10, hdiv_step_base]; linarith
  · rw [hr_q10]; omega
  · intro off hoff
    have hoff_lt : off < 256 := by rcases (by simpa using hoff : off = 40 ∨ off = 160 ∨ off = 168 ∨ off = 176 ∨ off = 184 ∨ off = 192 ∨ off = 200) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hfrq10 (sb + off) (by omega) (by rcases hdisj_qh with h|h <;> omega)]
    rw [show rdW q9 (sb + off) = rdW g5 (sb + off) by simp [rdW, MachineState.getMem, hmq9, hmq8, hmq7, hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]]
    exact hmem_g5_sh (sb + off) (by omega) (by simp [InRange]; rcases hdisj_rh with h|h <;> omega)

-- =====================================================================
-- Compare-and-update branch (377..423) of du_bit_loop
-- =====================================================================
private theorem du_cmp_branch {regions : MemoryRegions} {pq pr pa pb sb M L b : Nat}
    {s0 s s_sh : State}
    (hpq : BufOk regions pq M true) (hpr : BufOk regions pr (L + 1) true)
    (hpa : BufOk regions pa M false) (hpb : BufOk regions pb L false)
    (hhdr : HdrOk regions sb)
    (hdisj_qr : pq + 8 * M ≤ pr ∨ pr + 8 * (L + 1) ≤ pq)
    (hdisj_rb : pr + 8 * (L + 1) ≤ pb ∨ pb + 8 * L ≤ pr)
    (hdisj_qh : pq + 8 * M ≤ sb ∨ sb + 256 ≤ pq)
    (hdisj_rh : pr + 8 * (L + 1) ≤ sb ∨ sb + 256 ≤ pr)
    (hLpos : 0 < L) (hL : L < 2 ^ 50) (hM : M < 2 ^ 50) (hb_lt : b < 64 * M)
    (hpb_sh : getU s_sh pb L = getU s0 pb L)
    (h160_sh : rdW s_sh (sb + 160) = BitVec.ofNat 64 pq)
    (h168_sh : rdW s_sh (sb + 168) = BitVec.ofNat 64 pr)
    (h184_sh : rdW s_sh (sb + 184) = BitVec.ofNat 64 pb)
    (h200_sh : rdW s_sh (sb + 200) = BitVec.ofNat 64 L)
    (hmem_s_sh : MemExcept s s_sh (fun a => InRange a pr (pr + 8 * (L + 1))))
    (hmem_s0_sh : MemExcept s0 s_sh (DivMod pq pr M L sb))
    (hqmod : getU s pq M % 2 ^ (b + 1) = 0)
    (hdiv : getU s0 pa M / 2 ^ (b + 1) = getU s0 pb L * (getU s pq M / 2 ^ (b + 1)) + getU s pr (L + 1))
    (hU_r_sh : getU s_sh pr (L + 1) = 2 * getU s pr (L + 1) + (getU s0 pa M / 2 ^ b) % 2)
    (hrem : getU s pr (L + 1) < getU s0 pb L)
    (hpc_sh : s_sh.pc = BitVec.ofNat 64 (4096 + 4 * 146))
    (hx16_sh : s_sh.getReg .x16 = BitVec.ofNat 64 b)
    (h21_sh : s_sh.getReg .x21 = BitVec.ofNat 64 sb)
    (hcs_sh : ∀ r, IsCalleeSaved r → r ≠ .x1 → s_sh.getReg r = s0.getReg r) :
    ∃ s_ge : State, GuardedRunsLe regions s_sh s_ge (45 + 28 * L) (45 + 28 * L) ∧
      s_ge.pc = BitVec.ofNat 64 (4096 + 4 * 193) ∧
      s_ge.getReg .x16 = BitVec.ofNat 64 b ∧
      s_ge.getReg .x21 = BitVec.ofNat 64 sb ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → s_ge.getReg r = s0.getReg r) ∧
      MemExcept s0 s_ge (DivMod pq pr M L sb) ∧
      getU s0 pa M / 2 ^ b = getU s0 pb L * (getU s_ge pq M / 2 ^ b) + getU s_ge pr (L + 1) ∧
      getU s_ge pr (L + 1) < getU s0 pb L ∧
      getU s_ge pq M % 2 ^ b = 0 ∧
      (∀ off, off ∈ [40, 160, 168, 176, 184, 192, 200] → rdW s_ge (sb + off) = rdW s_sh (sb + off)) := by
  have hpq_lt := hpq.lt_pow64; have hpr_lt := hpr.lt_pow64
  have hpb_lt := hpb.lt_pow64; have hh_lt := hhdr.lt_pow64
  have hs168 := hhdr.toRead.word (show 21 < 32 by decide)
  have hs184 := hhdr.toRead.word (show 23 < 32 by decide)
  have hs200 := hhdr.toRead.word (show 25 < 32 by decide)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx7_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := s_sh) (idx := 146)
    (addr := sb + 168) (by omega) hpc_sh dec_146 (by rw [h21_sh, show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (off := 168) (by decide)])
    hs168.1 hs168.2.1 hs168.2.2 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_ld_ex (regions := regions) (s := c1) (idx := 147)
    (addr := sb + 200) (by omega) hpcc1 dec_147 (by rw [(hrc1 .x21 (by decide)).trans h21_sh, show (200 : BitVec 12) = BitVec.ofNat 12 200 from rfl, bv64_add_sext12_nat (off := 200) (by decide)])
    hs200.1 hs200.2.1 hs200.2.2 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx5_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 148)
    (rd := .x5) (val := BitVec.ofNat 64 (8 * L)) (by omega) hpcc2 dec_148 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx28_c2, show rdW c1 (sb + 200) = rdW s_sh (sb + 200) by simp [rdW, MachineState.getMem, hmc1],
        h200_sh, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx5_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 149)
    (rd := .x5) (val := BitVec.ofNat 64 (pr + 8 * L)) (by omega) hpcc3 dec_149 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hrc3 .x7 (by decide)).trans ((hrc2 .x7 (by decide)).trans (hx7_c1.trans h168_sh)),
        hx5_c3, bv64_add]) (by decide)
  have hpr_top := hpr.toRead.word (show L < L + 1 by omega)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx5_c5, hrc5⟩ := step_ld_ex (regions := regions) (s := c4) (idx := 150)
    (addr := pr + 8 * L) (by omega) hpcc4 dec_150 (by rw [hx5_c4, sext12_zero, BitVec.add_zero])
    hpr_top.1 hpr_top.2.1 hpr_top.2.2 (by decide)
  have hmc5_eq : c5.mem = s_sh.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
  have hrtop_eq : c5.getReg .x5 = rdW s_sh (pr + 8 * L) :=
    hx5_c5.trans (by simp [rdW, MachineState.getMem, hmc4, hmc3, hmc2, hmc1])
  have hr_tail_eq : getU s_sh pr (L + 1) = getU s_sh pr L + (rdW s_sh (pr + 8 * L)).toNat * 2 ^ (64 * L) := getU_succ _ _ _
  have hdiv_step_base : getU s0 pa M / 2 ^ b = getU s0 pb L * (2 * (getU s pq M / 2 ^ (b + 1))) + getU s_sh pr (L + 1) := by
    have hhalf : getU s0 pa M / 2 ^ b = 2 * (getU s0 pa M / 2 ^ (b + 1)) + (getU s0 pa M / 2 ^ b) % 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.div_add_mod (getU s0 pa M / 2 ^ b) 2; omega
    rw [hhalf, hdiv, hU_r_sh]; ring
  have hq_even : (getU s pq M / 2 ^ (b + 1)) * 2 ^ (b + 1) = getU s pq M := by
    have := Nat.div_add_mod (getU s pq M) (2 ^ (b + 1))
    rw [hqmod, Nat.add_zero, mul_comm] at this; exact this
  have hq_div_b : getU s pq M / 2 ^ b = 2 * (getU s pq M / 2 ^ (b + 1)) := by
    have hsplit : getU s pq M = (2 * (getU s pq M / 2 ^ (b + 1))) * 2 ^ b := by
      calc getU s pq M = (getU s pq M / 2 ^ (b + 1)) * 2 ^ (b + 1) := hq_even.symm
        _ = (2 * (getU s pq M / 2 ^ (b + 1))) * 2 ^ b := by rw [Nat.pow_succ]; ring
    conv_lhs => rw [hsplit]
    exact Nat.mul_div_cancel _ (by positivity)
  have hge_branch : getU s0 pb L ≤ getU s_sh pr (L + 1) →
      ∀ c_ent : State, c_ent.pc = BitVec.ofNat 64 (4096 + 4 * 157) →
        c_ent.mem = s_sh.mem →
        c_ent.getReg .x16 = BitVec.ofNat 64 b →
        c_ent.getReg .x21 = BitVec.ofNat 64 sb →
        (∀ r, IsCalleeSaved r → r ≠ .x1 → c_ent.getReg r = s0.getReg r) →
        ∃ sf : State, GuardedRunsLe regions c_ent sf (24 + 15 * L) (24 + 15 * L) ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 193) ∧
          sf.getReg .x16 = BitVec.ofNat 64 b ∧
          sf.getReg .x21 = BitVec.ofNat 64 sb ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
          MemExcept s0 sf (DivMod pq pr M L sb) ∧
          getU s0 pa M / 2 ^ b = getU s0 pb L * (getU sf pq M / 2 ^ b) + getU sf pr (L + 1) ∧
          getU sf pr (L + 1) < getU s0 pb L ∧
          getU sf pq M % 2 ^ b = 0 ∧
          (∀ off, off ∈ [40, 160, 168, 176, 184, 192, 200] → rdW sf (sb + off) = rdW s_sh (sb + off)) :=
    fun hge_rb c_ent hpce hme hx16e hx21e hcse =>
      du_ge_branch hpq hpr hpa hpb hhdr hdisj_qr hdisj_rb hdisj_qh hdisj_rh hLpos hL hM hb_lt
        hpb_sh h160_sh h168_sh h184_sh h200_sh hmem_s_sh hmem_s0_sh
        hqmod hq_even hq_div_b hdiv_step_base (by rw [hU_r_sh]; omega) hge_rb
        hpce hme hx16e hx21e hcse
  by_cases htop_ne : rdW s_sh (pr + 8 * L) ≠ 0#64
  · obtain ⟨c6, rc6, hpcc6, hmc6, hrc6⟩ := step_br_ex (regions := regions) (s := c5) (idx := 151) (target := 157)
      (by omega) hpcc5 dec_151 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hrtop_eq, getReg_x0, ite_eq_left (by simp [htop_ne]), hpcc5]
          rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
          exact congrArg c5.setPC (pc_branch_fwd (idx := 151) (target := 157) (off := 24) (by decide) (by decide)))
    have htop_pos : 1 ≤ (rdW s_sh (pr + 8 * L)).toNat := by
      by_contra h0; exact htop_ne (BitVec.eq_of_toNat_eq (by simp; omega))
    have hge_rb : getU s0 pb L ≤ getU s_sh pr (L + 1) := by
      rw [hr_tail_eq]
      have h1 : 1 * 2 ^ (64 * L) ≤ (rdW s_sh (pr + 8 * L)).toNat * 2 ^ (64 * L) :=
        Nat.mul_le_mul_right _ htop_pos
      have := getU_lt s0 pb L; omega
    have hc6_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → c6.getReg r = s0.getReg r := fun r hr h1 => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc6 r).trans ((hrc5 r hne.1).trans ((hrc4 r hne.1).trans ((hrc3 r hne.1).trans
        ((hrc2 r hne.2.2.2).trans ((hrc1 r hne.2.2.1).trans (hcs_sh r hr h1))))))
    have hc6_16 : c6.getReg .x16 = BitVec.ofNat 64 b :=
      (hrc6 .x16).trans ((hrc5 .x16 (by decide)).trans ((hrc4 .x16 (by decide)).trans ((hrc3 .x16 (by decide)).trans ((hrc2 .x16 (by decide)).trans ((hrc1 .x16 (by decide)).trans hx16_sh)))))
    have hc6_21 : c6.getReg .x21 = BitVec.ofNat 64 sb :=
      (hrc6 .x21).trans ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans h21_sh)))))
    obtain ⟨sf, rsf, hpc_sf, hx16_sf, hx21_sf, hcs_sf, hmem_sf, hdiv_sf, hrem_sf, hqm_sf, hoff_sf⟩ :=
      hge_branch hge_rb c6 hpcc6 (hmc6.trans hmc5_eq) hc6_16 hc6_21 hc6_cs
    exact ⟨sf, ((GuardedRunsLe.of_exact (rc1.thenDo (rc2.thenDo (rc3.thenDo (rc4.thenDo (rc5.thenDo rc6)))))).thenDo rsf).mono
      (by omega) (by simp only [instructionCycles]; omega),
      hpc_sf, hx16_sf, hx21_sf, hcs_sf, hmem_sf, hdiv_sf, hrem_sf, hqm_sf, hoff_sf⟩
  · push Not at htop_ne
    obtain ⟨c6, rc6, hpcc6, hmc6, hrc6⟩ := step_br_ex (regions := regions) (s := c5) (idx := 151) (target := 152)
      (by omega) hpcc5 dec_151 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hrtop_eq, htop_ne, getReg_x0]; simp [hpcc5])
    obtain ⟨c7, rc7, hpcc7, hmc7, hx10_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 152)
      (rd := .x10) (val := BitVec.ofNat 64 pr) (by omega) hpcc6 dec_152 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hrc6 .x7).trans ((hrc5 .x7 (by decide)).trans ((hrc4 .x7 (by decide)).trans ((hrc3 .x7 (by decide)).trans ((hrc2 .x7 (by decide)).trans (hx7_c1.trans h168_sh))))),
              sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨c8, rc8, hpcc8, hmc8, hx11_c8, hrc8⟩ := step_ld_ex (regions := regions) (s := c7) (idx := 153)
      (addr := sb + 184) (by omega) hpcc7 dec_153
      (by rw [(hrc7 .x21 (by decide)).trans ((hrc6 .x21).trans ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans h21_sh)))))),
              show (184 : BitVec 12) = BitVec.ofNat 12 184 from rfl, bv64_add_sext12_nat (off := 184) (by decide)])
      hs184.1 hs184.2.1 hs184.2.2 (by decide)
    obtain ⟨c9, rc9, hpcc9, hmc9, hx12_c9, hrc9⟩ := step_alu_ex (regions := regions) (s := c8) (idx := 154)
      (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcc8 dec_154 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hrc8 .x28 (by decide)).trans ((hrc7 .x28 (by decide)).trans ((hrc6 .x28).trans ((hrc5 .x28 (by decide)).trans ((hrc4 .x28 (by decide)).trans ((hrc3 .x28 (by decide)).trans (hx28_c2.trans (by simp [rdW, MachineState.getMem, hmc1]; exact h200_sh))))))),
              sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨c10, rc10, hpcc10, hmc10, hx1_c10, hrc10⟩ := step_jal_ex (regions := regions) (s := c9) (idx := 155) (target := lbl_bi_cmp_u)
      (by omega) hpcc9 dec_155 (pc_jal_bwd (idx := 155) (off := 2096892) (target := lbl_bi_cmp_u) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_u])) (by decide)
    have hmc10_eq : c10.mem = s_sh.mem := hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans hmc5_eq))))
    obtain ⟨c11, rc11, hpcc11, hmc11, hregc11, hx10_c11⟩ :=
      run_bi_cmp_u (hpr.toRead.sub (off := 0) (by omega)) hpb (by omega) (by omega) hpcc10 hx1_c10
        ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans hx10_c7)))
        ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans (hx11_c8.trans (by simp [rdW, MachineState.getMem, hmc7, hmc6, hmc5_eq]; exact h184_sh))))
        ((hrc10 .x12 (by decide)).trans hx12_c9)
    have hc11_mem : c11.mem = s_sh.mem := hmc11.trans hmc10_eq
    have hr_c10 : getU c10 pr L = getU s_sh pr (L + 1) := by
      calc getU c10 pr L = getU s_sh pr L := getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmc10_eq]
        _ = getU s_sh pr (L + 1) := by rw [hr_tail_eq, htop_ne]; simp
    have hb_c10 : getU c10 pb L = getU s0 pb L := by
      rw [show getU c10 pb L = getU s_sh pb L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmc10_eq], hpb_sh]
    simp only [Nat.mul_zero, Nat.add_zero, hr_c10, hb_c10] at hx10_c11
    have hc11_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → c11.getReg r = s0.getReg r := fun r hr h1 => by
      have hne : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hregc11 r hne.1 hne.2.1).trans ((hrc10 r h1).trans ((hrc9 r hne.2.2.2.1).trans ((hrc8 r hne.2.2.1).trans
        ((hrc7 r hne.2.1).trans ((hrc6 r).trans ((hrc5 r hne.2.2.2.2.1).trans ((hrc4 r hne.2.2.2.2.1).trans
          ((hrc3 r hne.2.2.2.2.1).trans ((hrc2 r hne.2.2.2.2.2.2.2).trans ((hrc1 r hne.2.2.2.2.2.2.1).trans (hcs_sh r hr h1)))))))))))
    have hc11_16 : c11.getReg .x16 = BitVec.ofNat 64 b :=
      (hregc11 .x16 (by decide) (by decide)).trans ((hrc10 .x16 (by decide)).trans ((hrc9 .x16 (by decide)).trans ((hrc8 .x16 (by decide)).trans ((hrc7 .x16 (by decide)).trans ((hrc6 .x16).trans ((hrc5 .x16 (by decide)).trans ((hrc4 .x16 (by decide)).trans ((hrc3 .x16 (by decide)).trans ((hrc2 .x16 (by decide)).trans ((hrc1 .x16 (by decide)).trans hx16_sh))))))))))
    have hc11_21 : c11.getReg .x21 = BitVec.ofNat 64 sb :=
      (hregc11 .x21 (by decide) (by decide)).trans ((hrc10 .x21 (by decide)).trans ((hrc9 .x21 (by decide)).trans ((hrc8 .x21 (by decide)).trans ((hrc7 .x21 (by decide)).trans ((hrc6 .x21).trans ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans h21_sh))))))))))
    have r_cmp_pre := ((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10
    by_cases hlt_rb : getU s_sh pr (L + 1) < getU s0 pb L
    · rw [ite_eq_left hlt_rb] at hx10_c11
      obtain ⟨c12, rc12, hpcc12, hmc12, hrc12⟩ := step_br_ex (regions := regions) (s := c11) (idx := 156) (target := 193)
        (by omega) hpcc11 dec_156 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_c11, getReg_x0, ite_eq_left (by simp), hpcc11]
            rw [show (148 : BitVec 13) = BitVec.ofNat 13 148 from rfl]
            exact congrArg c11.setPC (pc_branch_fwd (idx := 156) (target := 193) (off := 148) (by decide) (by decide)))
      have hmc12_eq : c12.mem = s_sh.mem := hmc12.trans hc11_mem
      refine ⟨c12, ((GuardedRunsLe.of_exact r_cmp_pre).thenDo (rc11.thenDo (GuardedRunsLe.of_exact rc12))).mono (by omega) (by simp only [instructionCycles]; omega),
        hpcc12, (hrc12 .x16).trans hc11_16, (hrc12 .x21).trans hc11_21,
        fun r hr h1 => (hrc12 r).trans (hc11_cs r hr h1),
        hmem_s0_sh.trans (MemExcept.of_mem_eq hmc12_eq _), ?_, ?_, ?_, ?_⟩
      · rw [show getU c12 pq M = getU s pq M from getU_congr fun j hj => by
              rw [show rdW c12 (pq + 8 * j) = rdW s_sh (pq + 8 * j) by simp [rdW, MachineState.getMem, hmc12_eq]]
              exact hmem_s_sh (pq + 8 * j) (by omega) (by simp [InRange]; rcases hdisj_qr with h|h <;> omega),
            show getU c12 pr (L + 1) = getU s_sh pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmc12_eq],
            hq_div_b, hdiv_step_base]
      · rw [show getU c12 pr (L + 1) = getU s_sh pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmc12_eq]]; exact hlt_rb
      · rw [show getU c12 pq M = getU s pq M from getU_congr fun j hj => by
              rw [show rdW c12 (pq + 8 * j) = rdW s_sh (pq + 8 * j) by simp [rdW, MachineState.getMem, hmc12_eq]]
              exact hmem_s_sh (pq + 8 * j) (by omega) (by simp [InRange]; rcases hdisj_qr with h|h <;> omega)]
        have hsplit : getU s pq M = (2 * (getU s pq M / 2 ^ (b + 1))) * 2 ^ b := by
          calc getU s pq M = (getU s pq M / 2 ^ (b + 1)) * 2 ^ (b + 1) := hq_even.symm
            _ = (2 * (getU s pq M / 2 ^ (b + 1))) * 2 ^ b := by rw [Nat.pow_succ]; ring
        conv_lhs => rw [hsplit]
        exact Nat.mul_mod_left _ _
      · intro off _; simp [rdW, MachineState.getMem, hmc12_eq]
    · rw [ite_eq_right hlt_rb] at hx10_c11
      have hge_rb : getU s0 pb L ≤ getU s_sh pr (L + 1) := by omega
      have hslt_f : (c11.getReg .x10).slt 0#64 = false := by
        rw [hx10_c11]; split_ifs <;> decide
      obtain ⟨c12, rc12, hpcc12, hmc12, hrc12⟩ := step_br_ex (regions := regions) (s := c11) (idx := 156) (target := 157)
        (by omega) hpcc11 dec_156 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f]; simp [hpcc11])
      obtain ⟨sf, rsf, hpc_sf, hx16_sf, hx21_sf, hcs_sf, hmem_sf, hdiv_sf, hrem_sf, hqm_sf, hoff_sf⟩ :=
        hge_branch hge_rb c12 hpcc12 (hmc12.trans hc11_mem) ((hrc12 .x16).trans hc11_16)
          ((hrc12 .x21).trans hc11_21) (fun r hr h1 => (hrc12 r).trans (hc11_cs r hr h1))
      exact ⟨sf, ((GuardedRunsLe.of_exact r_cmp_pre).thenDo (rc11.thenDo ((GuardedRunsLe.of_exact rc12).thenDo rsf))).mono
        (by omega) (by simp only [instructionCycles]; omega),
        hpc_sf, hx16_sf, hx21_sf, hcs_sf, hmem_sf, hdiv_sf, hrem_sf, hqm_sf, hoff_sf⟩

-- =====================================================================
-- Main bit loop du_l (353..425)
-- =====================================================================
private theorem du_bit_loop {regions : MemoryRegions} {pq pr pa pb sb M L ret : Nat}
    (hpq : BufOk regions pq M true) (hpr : BufOk regions pr (L + 1) true)
    (hpa : BufOk regions pa M false) (hpb : BufOk regions pb L false)
    (hhdr : HdrOk regions sb)
    (hdisj_qr : pq + 8 * M ≤ pr ∨ pr + 8 * (L + 1) ≤ pq)
    (hdisj_qa : pq + 8 * M ≤ pa ∨ pa + 8 * M ≤ pq)
    (hdisj_qb : pq + 8 * M ≤ pb ∨ pb + 8 * L ≤ pq)
    (hdisj_ra : pr + 8 * (L + 1) ≤ pa ∨ pa + 8 * M ≤ pr)
    (hdisj_rb : pr + 8 * (L + 1) ≤ pb ∨ pb + 8 * L ≤ pr)
    (hdisj_qh : pq + 8 * M ≤ sb ∨ sb + 256 ≤ pq)
    (hdisj_rh : pr + 8 * (L + 1) ≤ sb ∨ sb + 256 ≤ pr)
    (hdisj_ah : pa + 8 * M ≤ sb ∨ sb + 256 ≤ pa)
    (hdisj_bh : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hLpos : 0 < L) (hMpos : 0 < M) (hL : L < 2 ^ 50) (hM : M < 2 ^ 50)
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem : Nat) (s0 s : State),
      rem ≤ 64 * M →
      0 < getU s0 pb L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 122) →
      s.getReg .x16 = (if rem = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (rem - 1)) →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      (∀ r, IsCalleeSaved r → r ≠ .x1 → s.getReg r = s0.getReg r) →
      rdW s (sb + 40) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (sb + 160) = BitVec.ofNat 64 pq →
      rdW s (sb + 168) = BitVec.ofNat 64 pr →
      rdW s (sb + 176) = BitVec.ofNat 64 pa →
      rdW s (sb + 184) = BitVec.ofNat 64 pb →
      rdW s (sb + 192) = BitVec.ofNat 64 M →
      rdW s (sb + 200) = BitVec.ofNat 64 L →
      MemExcept s0 s (DivMod pq pr M L sb) →
      getU s0 pa M / 2 ^ rem = getU s0 pb L * (getU s pq M / 2 ^ rem) + getU s pr (L + 1) →
      getU s pr (L + 1) < getU s0 pb L →
      getU s pq M % 2 ^ rem = 0 →
      ∃ sf : State, GuardedRunsLe regions s sf (3 + rem * (76 + 40 * L)) (3 + rem * (76 + 40 * L)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
        sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        MemExcept s0 sf (DivMod pq pr M L sb) ∧
        getU s0 pa M = getU s0 pb L * getU sf pq M + getU sf pr (L + 1) ∧
        getU sf pr (L + 1) < getU s0 pb L := by
  intro rem
  induction rem with
  | zero =>
    intro s0 s _ _ hpc hx16 hx21 hcs hra _ _ _ _ _ _ hmem hdiv hrem _
    simp only [ite_true] at hx16
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 122) (target := 195)
      (by omega) hpc dec_122 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx16, getReg_x0, ite_eq_left (by simp), hpc]
          rw [show (292 : BitVec 13) = BitVec.ofNat 13 292 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 122) (target := 195) (off := 292) (by decide) (by decide)))
    have hs40 := hhdr.toRead.word (show 5 < 32 by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx1_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 195)
      (addr := sb + 40) (by omega) hpc1 dec_195
      (by rw [(hr1 .x21).trans hx21, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (off := 40) (by decide)])
      hs40.1 hs40.2.1 hs40.2.2 (by decide)
    have hra2 : s2.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
      hx1_2.trans ((by simp [rdW, MachineState.getMem, hm1] : rdW s1 (sb + 40) = rdW s (sb + 40)).trans hra)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_ret_ex (regions := regions) (s := s2) (idx := 196) (target := ret)
      (by omega) hpc2 dec_196 hra2 hret
    have hmeq : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega), hpc3,
      fun r hr h1 => (hr3 r).trans ((hr2 r h1).trans ((hr1 r).trans (hcs r hr h1))),
      (hr3 .x1).trans hra2, hmem.trans (MemExcept.of_mem_eq hmeq _), ?_, ?_⟩
    · rw [show getU s3 pq M = getU s pq M from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmeq],
          show getU s3 pr (L + 1) = getU s pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmeq]]
      simpa using hdiv
    · rw [show getU s3 pr (L + 1) = getU s pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmeq]]; exact hrem
  | succ b ih =>
    intro s0 s hb_le hbpos hpc hx16 hx21 hcs hra h160 h168 h176 h184 h192 h200 hmem hdiv hrem hqmod
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at hx16
    have hb_lt : b < 64 * M := by omega
    have hpa_lt := hpa.lt_pow64; have hpb_lt := hpb.lt_pow64
    have hpq_lt := hpq.lt_pow64; have hpr_lt := hpr.lt_pow64; have hh_lt := hhdr.lt_pow64
    have hpa_eq : getU s pa M = getU s0 pa M := hmem.getU_eq hpa_lt fun j hj => by
      simp only [DivMod, InRange]
      push Not
      refine ⟨by rcases hdisj_qa with h|h <;> omega, by rcases hdisj_ra with h|h <;> omega,
              by rcases hdisj_ah with h|h <;> omega, by rcases hdisj_ah with h|h <;> omega⟩
    have hpb_eq : getU s pb L = getU s0 pb L := hmem.getU_eq hpb_lt fun j hj => by
      simp only [DivMod, InRange]; push Not
      refine ⟨by rcases hdisj_qb with h|h <;> omega, by rcases hdisj_rb with h|h <;> omega,
              by rcases hdisj_bh with h|h <;> omega, by rcases hdisj_bh with h|h <;> omega⟩
    have hs160 := hhdr.toRead.word (show 20 < 32 by decide)
    have hs168 := hhdr.toRead.word (show 21 < 32 by decide)
    have hs176 := hhdr.toRead.word (show 22 < 32 by decide)
    have hs184 := hhdr.toRead.word (show 23 < 32 by decide)
    have hs200 := hhdr.toRead.word (show 25 < 32 by decide)
    -- Step 1: 353..361 extract bit b of pa into x17
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 122) (target := 123)
      (by omega) hpc dec_122 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx16, getReg_x0, bv64_blt_zero_false (by omega)]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 123)
      (rd := .x5) (val := BitVec.ofNat 64 (b / 64)) (by omega) hpc1 dec_123 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x16).trans hx16, bv64_srli6 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 124)
      (rd := .x5) (val := BitVec.ofNat 64 (8 * (b / 64))) (by omega) hpc2 dec_124 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_2, slli3_eq_mul8 (by omega)]) (by decide)
    have h21_3 : s3.getReg .x21 = BitVec.ofNat 64 sb :=
      (hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hx21))
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 125)
      (addr := sb + 176) (by omega) hpc3 dec_125 (by rw [h21_3, show (176 : BitVec 12) = BitVec.ofNat 12 176 from rfl, bv64_add_sext12_nat (off := 176) (by decide)])
      hs176.1 hs176.2.1 hs176.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 126)
      (rd := .x5) (val := BitVec.ofNat 64 (pa + 8 * (b / 64))) (by omega) hpc4 dec_126 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [hx6_4, show rdW s3 (sb + 176) = rdW s (sb + 176) by simp [rdW, MachineState.getMem, hm3, hm2, hm1],
              h176, (hr4 .x5 (by decide)).trans hx5_3, bv64_add]) (by decide)
    have hpa_w := hpa.word (show b / 64 < M by omega)
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 127)
      (addr := pa + 8 * (b / 64)) (by omega) hpc5 dec_127 (by rw [hx5_5, sext12_zero, BitVec.add_zero])
      hpa_w.1 hpa_w.2.1 hpa_w.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 128)
      (rd := .x6) (val := BitVec.ofNat 64 (b % 64)) (by omega) hpc6 dec_128 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr6 .x16 (by decide)).trans ((hr5 .x16 (by decide)).trans ((hr4 .x16 (by decide)).trans
                ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16).trans hx16))))),
              bv64_andi63 (by omega)]) (by decide)
    let bit_b : Nat := (getU s0 pa M / 2 ^ b) % 2
    have hbit_eq : ((rdW s0 (pa + 8 * (b / 64))).toNat / 2 ^ (b % 64)) % 2 = bit_b :=
      (getU_bit_eq hb_lt).symm
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 129)
      (rd := .x5) (val := (rdW s0 (pa + 8 * (b / 64))) >>> (BitVec.ofNat 64 (b % 64)).toNat)
      (by omega) hpc7 dec_129 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr7 .x5 (by decide)).trans hx5_6, hx6_7,
              show rdW s5 (pa + 8 * (b / 64)) = rdW s (pa + 8 * (b / 64)) by simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1],
              hmem (pa + 8 * (b / 64)) (by omega) (by
                simp only [DivMod, InRange]; push Not
                refine ⟨by rcases hdisj_qa with h|h <;> omega, by rcases hdisj_ra with h|h <;> omega,
                        by rcases hdisj_ah with h|h <;> omega, by rcases hdisj_ah with h|h <;> omega⟩)]
          rw [Nat.mod_eq_of_lt (by rw [bv64_toNat_eq (by omega)]; omega)]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx17_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 130)
      (rd := .x17) (val := BitVec.ofNat 64 bit_b) (by omega) hpc8 dec_130 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [hx5_8, sext12_one, bv64_bit_extract (by omega), hbit_eq]) (by decide)
    have hm9_eq : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
    have h21_9 : s9.getReg .x21 = BitVec.ofNat 64 sb :=
      (hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans h21_3)))))
    -- Step 2: 362..365 setup du_sh
    obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9) (idx := 131)
      (addr := sb + 168) (by omega) hpc9 dec_131 (by rw [h21_9, show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (off := 168) (by decide)])
      hs168.1 hs168.2.1 hs168.2.2 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10) (idx := 132)
      (addr := sb + 200) (by omega) hpc10 dec_132 (by rw [(hr10 .x21 (by decide)).trans h21_9, show (200 : BitVec 12) = BitVec.ofNat 12 200 from rfl, bv64_add_sext12_nat (off := 200) (by decide)])
      hs200.1 hs200.2.1 hs200.2.2 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 133)
      (rd := .x28) (val := BitVec.ofNat 64 (L + 1)) (by omega) hpc11 dec_133 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [hx28_11, show rdW s10 (sb + 200) = rdW s (sb + 200) by simp [rdW, MachineState.getMem, hm10, hm9_eq],
              h200, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx5_13, hr13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 134)
      (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpc12 dec_134 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    have hm13_eq : s13.mem = s.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9_eq)))
    have hx17_13 : s13.getReg .x17 = BitVec.ofNat 64 bit_b :=
      (hr13 .x17 (by decide)).trans ((hr12 .x17 (by decide)).trans ((hr11 .x17 (by decide)).trans ((hr10 .x17 (by decide)).trans hx17_9)))
    have hx7_13 : s13.getReg .x7 = BitVec.ofNat 64 pr :=
      (hr13 .x7 (by decide)).trans ((hr12 .x7 (by decide)).trans ((hr11 .x7 (by decide)).trans
        (hx7_10.trans (by simp [rdW, MachineState.getMem, hm9_eq]; exact h168))))
    -- Execute du_sh
    obtain ⟨s_sh, r_sh, hpc_sh, hreg_sh, hmem_sh, cf, _, hcf_le, hU_sh⟩ :=
      du_sh_loop hpr (by omega) (L + 1) 0 bit_b s13 s13 (by omega) (by dsimp [bit_b]; omega)
        hpc13 hx5_13 hx7_13 ((hr13 .x28 (by decide)).trans hx28_12) hx17_13
        (fun _ _ _ => rfl) (by rw [getU_zero, hx17_13, bv64_toNat_eq (by dsimp [bit_b]; omega)]; simp)
        (by rw [getU_zero, hx17_13, bv64_toNat_eq (by dsimp [bit_b]; omega)]; simp)
    -- Mathematical value of shifted r: no overflow because 2 * r_old + bit_b < 2 * b < 2^(64*L + 1) < 2^(64*(L+1))!
    have hr_new_no_ovf : 2 * getU s pr (L + 1) + bit_b < 2 ^ (64 * (L + 1)) := by
      have hb_lt2 : getU s0 pb L < 2 ^ (64 * L) := getU_lt s0 pb L
      have hpow : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by
        rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
      have : bit_b ≤ 1 := by dsimp [bit_b]; omega
      nlinarith [show (4 : Nat) ≤ 2 ^ 64 by decide]
    have hU_r_sh : getU s_sh pr (L + 1) = 2 * getU s pr (L + 1) + bit_b := by
      rw [hx17_13, bv64_toNat_eq (by dsimp [bit_b]; omega),
          show getU s13 pr (L + 1) = getU s pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm13_eq]] at hU_sh hcf_le
      have hcf0 : cf = 0 := by
        by_contra hne
        have : 1 * 2 ^ (64 * (L + 1)) ≤ cf * 2 ^ (64 * (L + 1)) := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [hcf0] at hU_sh; simpa using hU_sh
    have h21_sh : s_sh.getReg .x21 = BitVec.ofNat 64 sb :=
      (hreg_sh .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans h21_9))))
    have hx16_sh : s_sh.getReg .x16 = BitVec.ofNat 64 b :=
      (hreg_sh .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr13 .x16 (by decide)).trans ((hr12 .x16 (by decide)).trans ((hr11 .x16 (by decide)).trans
          ((hr10 .x16 (by decide)).trans ((hr9 .x16 (by decide)).trans ((hr8 .x16 (by decide)).trans
            ((hr7 .x16 (by decide)).trans ((hr6 .x16 (by decide)).trans ((hr5 .x16 (by decide)).trans
              ((hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans
                ((hr1 .x16).trans hx16)))))))))))))
    have hmem_sh_ex : MemExcept s s_sh (DivMod pq pr M L sb) :=
      (MemExcept.of_mem_eq hm13_eq _).trans (MemExcept.of_memOnlyIn hmem_sh fun a h1 h2 => Or.inr (Or.inl ⟨h1, by omega⟩))
    have hpb_sh : getU s_sh pb L = getU s0 pb L := by
      rw [hmem_sh_ex.getU_eq hpb_lt fun j hj => by
        simp only [DivMod, InRange]; push Not
        refine ⟨by rcases hdisj_qb with h|h <;> omega, by rcases hdisj_rb with h|h <;> omega,
                by rcases hdisj_bh with h|h <;> omega, by rcases hdisj_bh with h|h <;> omega⟩, hpb_eq]
    have h168_sh : rdW s_sh (sb + 168) = BitVec.ofNat 64 pr :=
      (hmem_sh.rdW_eq (by omega) (by rcases hdisj_rh with h|h <;> omega)).trans
        ((by simp [rdW, MachineState.getMem, hm13_eq] : rdW s13 (sb + 168) = rdW s (sb + 168)).trans h168)
    have h184_sh : rdW s_sh (sb + 184) = BitVec.ofNat 64 pb :=
      (hmem_sh.rdW_eq (by omega) (by rcases hdisj_rh with h|h <;> omega)).trans
        ((by simp [rdW, MachineState.getMem, hm13_eq] : rdW s13 (sb + 184) = rdW s (sb + 184)).trans h184)
    have h200_sh : rdW s_sh (sb + 200) = BitVec.ofNat 64 L :=
      (hmem_sh.rdW_eq (by omega) (by rcases hdisj_rh with h|h <;> omega)).trans
        ((by simp [rdW, MachineState.getMem, hm13_eq] : rdW s13 (sb + 200) = rdW s (sb + 200)).trans h200)
    have h160_sh : rdW s_sh (sb + 160) = BitVec.ofNat 64 pq :=
      (hmem_sh.rdW_eq (by omega) (by rcases hdisj_rh with h|h <;> omega)).trans
        ((by simp [rdW, MachineState.getMem, hm13_eq] : rdW s13 (sb + 160) = rdW s (sb + 160)).trans h160)
    have h40_sh : rdW s_sh (sb + 40) = BitVec.ofNat 64 (4096 + 4 * ret) :=
      (hmem_sh.rdW_eq (by omega) (by rcases hdisj_rh with h|h <;> omega)).trans
        ((by simp [rdW, MachineState.getMem, hm13_eq] : rdW s13 (sb + 40) = rdW s (sb + 40)).trans hra)
    have h176_sh : rdW s_sh (sb + 176) = BitVec.ofNat 64 pa :=
      (hmem_sh.rdW_eq (by omega) (by rcases hdisj_rh with h|h <;> omega)).trans
        ((by simp [rdW, MachineState.getMem, hm13_eq] : rdW s13 (sb + 176) = rdW s (sb + 176)).trans h176)
    have h192_sh : rdW s_sh (sb + 192) = BitVec.ofNat 64 M :=
      (hmem_sh.rdW_eq (by omega) (by rcases hdisj_rh with h|h <;> omega)).trans
        ((by simp [rdW, MachineState.getMem, hm13_eq] : rdW s13 (sb + 192) = rdW s (sb + 192)).trans h192)
    have r_pre_sh := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13)
    have hcs_sh : ∀ r, IsCalleeSaved r → r ≠ .x1 → s_sh.getReg r = s0.getReg r := fun r hr h1 => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h13r : s13.getReg r = s.getReg r :=
        (hr13 r hne.1).trans ((hr12 r hne.2.2.2.2.2.1).trans ((hr11 r hne.2.2.2.2.2.1).trans
          ((hr10 r hne.2.2.1).trans ((hr9 r hne.2.2.2.2.1).trans ((hr8 r hne.1).trans ((hr7 r hne.2.1).trans
            ((hr6 r hne.1).trans ((hr5 r hne.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.1).trans
              ((hr2 r hne.1).trans (hr1 r))))))))))))
      exact (hreg_sh r hne.1 hne.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2).trans (h13r.trans (hcs r hr h1))
    -- Step 3: 377..423 compare r[0..L] vs b[0..L-1] and conditionally subtract + set bit b
    obtain ⟨s_ge, r_ge, hpc_ge, hx16_ge, hx21_ge, hcs_ge, hmem_ge, hdiv_ge, hrem_ge, hqm_ge, hoff_ge⟩ :=
      du_cmp_branch hpq hpr hpa hpb hhdr hdisj_qr hdisj_rb hdisj_qh hdisj_rh hLpos hL hM hb_lt
        hpb_sh h160_sh h168_sh h184_sh h200_sh
        (fun a ha hnot => by
          rw [hmem_sh.rdW_eq ha (by simp only [InRange] at hnot; push Not at hnot; omega)]
          simp [rdW, MachineState.getMem, hm13_eq])
        (hmem.trans hmem_sh_ex) hqmod hdiv hU_r_sh hrem hpc_sh hx16_sh h21_sh hcs_sh
    -- Step 4: 424..425 decrement b and jump to 353
    obtain ⟨n1, rn1, hpcn1, hmn1, hx16_n1, hrn1⟩ := step_alu_ex (regions := regions) (s := s_ge) (idx := 193)
      (rd := .x16) (val := if b = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (b - 1))
      (by omega) hpc_ge dec_193 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx16_ge]
          by_cases hb0 : b = 0
          · subst hb0; rw [ite_eq_left rfl, bv64_zero_sub_one]
          · rw [ite_eq_right hb0, bv64_sub_one (Nat.pos_of_ne_zero hb0) (by omega)]) (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hrn2⟩ := step_j_ex (regions := regions) (s := n1) (idx := 194) (target := 122)
      (by omega) hpcn1 dec_194 (pc_jal_bwd (off := 2096864) (by decide) (by decide) (by omega) (by omega))
    have hmn2_eq : n2.mem = s_ge.mem := hmn2.trans hmn1
    obtain ⟨sf, rsf, hpcf, hcsf, hra_f, hmemf, hdivf, hremf⟩ := ih s0 n2 (by omega) hbpos hpcn2
      ((hrn2 .x16).trans hx16_n1)
      ((hrn2 .x21).trans ((hrn1 .x21 (by decide)).trans hx21_ge))
      (fun r hr h1 => (hrn2 r).trans ((hrn1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hcs_ge r hr h1)))
      (by simp [rdW, MachineState.getMem, hmn2_eq]; exact (hoff_ge 40 (by decide)).trans h40_sh)
      (by simp [rdW, MachineState.getMem, hmn2_eq]; exact (hoff_ge 160 (by decide)).trans h160_sh)
      (by simp [rdW, MachineState.getMem, hmn2_eq]; exact (hoff_ge 168 (by decide)).trans h168_sh)
      (by simp [rdW, MachineState.getMem, hmn2_eq]; exact (hoff_ge 176 (by decide)).trans h176_sh)
      (by simp [rdW, MachineState.getMem, hmn2_eq]; exact (hoff_ge 184 (by decide)).trans h184_sh)
      (by simp [rdW, MachineState.getMem, hmn2_eq]; exact (hoff_ge 192 (by decide)).trans h192_sh)
      (by simp [rdW, MachineState.getMem, hmn2_eq]; exact (hoff_ge 200 (by decide)).trans h200_sh)
      (hmem_ge.trans (MemExcept.of_mem_eq hmn2_eq _))
      (by rw [show getU n2 pq M = getU s_ge pq M from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmn2_eq],
              show getU n2 pr (L + 1) = getU s_ge pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmn2_eq]]; exact hdiv_ge)
      (by rw [show getU n2 pr (L + 1) = getU s_ge pr (L + 1) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmn2_eq]]; exact hrem_ge)
      (by rw [show getU n2 pq M = getU s_ge pq M from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmn2_eq]]; exact hqm_ge)
    refine ⟨sf, ((GuardedRunsLe.of_exact r_pre_sh).thenDo (r_sh.thenDo (r_ge.thenDo ((GuardedRunsLe.of_exact (rn1.thenDo rn2)).thenDo rsf)))).mono
      (by simp only [Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega), hpcf, hcsf, hra_f, hmemf, hdivf, hremf⟩

/-- Exact cycle bound for `bi_div_u` under `mode = 0` (`divskip512`) or `mode = 1` (`divskip192`). -/
def cyDivU (M L mode : Nat) : Nat :=
  let rem := if mode = 0 then 512 else 192
  (if mode = 0 then 42 else 41) + 6 * M + 14 * L + rem * (76 + 40 * L)

/-- Helper trampoline `350 -> 1406..1417 -> 353`: unified `divskip512` (`mode=0`) / `divskip192` (`mode=1`). -/
private theorem du_div_init {regions : MemoryRegions} {s15 : State} {pr pa sb M L mode : Nat}
    (hpr : BufOk regions pr (L + 1) true) (hpa : BufOk regions pa M false) (hhdr : HdrOk regions sb)
    (hdisj_ra : pr + 8 * (L + 1) ≤ pa ∨ pa + 8 * M ≤ pr)
    (hL : L < 2 ^ 50) (hM : M < 2 ^ 50) (hmode : mode = 0 ∨ mode = 1)
    (hskipLM : (if mode = 0 then 8 else 3) + L ≤ M)
    (hpc15 : s15.pc = BitVec.ofNat 64 (4096 + 4 * 121))
    (h21_15 : s15.getReg .x21 = BitVec.ofNat 64 sb)
    (h15_88 : rdW s15 (sb + 88) = BitVec.ofNat 64 mode)
    (h15_168 : rdW s15 (sb + 168) = BitVec.ofNat 64 pr)
    (h15_176 : rdW s15 (sb + 176) = BitVec.ofNat 64 pa)
    (h15_200 : rdW s15 (sb + 200) = BitVec.ofNat 64 L) :
    let skipW := if mode = 0 then 8 else 3
    let rem := 64 * skipW
    ∃ c3 : State,
      GuardedRunsLe regions s15 c3 ((if mode = 0 then 14 else 13) + 8 * L) ((if mode = 0 then 14 else 13) + 8 * L) ∧
      c3.pc = BitVec.ofNat 64 (4096 + 4 * 122) ∧
      c3.getReg .x16 = BitVec.ofNat 64 (rem - 1) ∧
      c3.getReg .x21 = BitVec.ofNat 64 sb ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → c3.getReg r = s15.getReg r) ∧
      MemExcept s15 c3 (fun a => InRange a pr (pr + 8 * L)) ∧
      getU c3 pr L = getU s15 (pa + 8 * skipW) L := by
  intro skipW rem
  have hh_lt := hhdr.lt_pow64
  have hs88r := hhdr.toRead.word (show 11 < 32 by decide)
  have hs168r := hhdr.toRead.word (show 21 < 32 by decide)
  have hs176r := hhdr.toRead.word (show 22 < 32 by decide)
  have hs200r := hhdr.toRead.word (show 25 < 32 by decide)
  obtain ⟨j1, rj1, hpcj1, hmj1, hrj1⟩ := step_j_ex (regions := regions) (s := s15) (idx := 121) (target := 914)
    (by omega) hpc15 dec_121 (pc_jal_fwd (idx := 121) (off := 3172) (target := 914) (by decide) (by decide))
  obtain ⟨j2, rj2, hpcj2, hmj2, hx5_j2, hrj2⟩ := step_ld_ex (regions := regions) (s := j1) (idx := 914) (addr := sb + 88)
    (by omega) hpcj1 dec_914 (by rw [(hrj1 .x21).trans h21_15, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (off := 88) (by decide)])
    hs88r.1 hs88r.2.1 hs88r.2.2 (by decide)
  obtain ⟨j3, rj3, hpcj3, hmj3, hx10_j3, hrj3⟩ := step_ld_ex (regions := regions) (s := j2) (idx := 915) (addr := sb + 168)
    (by omega) hpcj2 dec_915 (by rw [(hrj2 .x21 (by decide)).trans ((hrj1 .x21).trans h21_15), show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (off := 168) (by decide)])
    hs168r.1 hs168r.2.1 hs168r.2.2 (by decide)
  obtain ⟨j4, rj4, hpcj4, hmj4, hx11_j4, hrj4⟩ := step_ld_ex (regions := regions) (s := j3) (idx := 916) (addr := sb + 176)
    (by omega) hpcj3 dec_916 (by rw [(hrj3 .x21 (by decide)).trans ((hrj2 .x21 (by decide)).trans ((hrj1 .x21).trans h21_15)), show (176 : BitVec 12) = BitVec.ofNat 12 176 from rfl, bv64_add_sext12_nat (off := 176) (by decide)])
    hs176r.1 hs176r.2.1 hs176r.2.2 (by decide)
  obtain ⟨j5, rj5, hpcj5, hmj5, hx12_j5, hrj5⟩ := step_ld_ex (regions := regions) (s := j4) (idx := 917) (addr := sb + 200)
    (by omega) hpcj4 dec_917 (by rw [(hrj4 .x21 (by decide)).trans ((hrj3 .x21 (by decide)).trans ((hrj2 .x21 (by decide)).trans ((hrj1 .x21).trans h21_15))), show (200 : BitVec 12) = BitVec.ofNat 12 200 from rfl, bv64_add_sext12_nat (off := 200) (by decide)])
    hs200r.1 hs200r.2.1 hs200r.2.2 (by decide)
  have hm_j5_15 : j5.mem = s15.mem := hmj5.trans (hmj4.trans (hmj3.trans (hmj2.trans hmj1)))
  have hx5_j5 : j5.getReg .x5 = BitVec.ofNat 64 mode := by
    rw [(hrj5 .x5 (by decide)).trans ((hrj4 .x5 (by decide)).trans ((hrj3 .x5 (by decide)).trans hx5_j2)),
        show rdW j1 (sb + 88) = rdW s15 (sb + 88) by simp [rdW, MachineState.getMem, hmj1], h15_88]
  have hx10_j5 : j5.getReg .x10 = BitVec.ofNat 64 pr := by
    rw [(hrj5 .x10 (by decide)).trans ((hrj4 .x10 (by decide)).trans hx10_j3),
        show rdW j2 (sb + 168) = rdW s15 (sb + 168) by simp [rdW, MachineState.getMem, hmj2, hmj1], h15_168]
  have hx11_j5 : j5.getReg .x11 = BitVec.ofNat 64 pa := by
    rw [(hrj5 .x11 (by decide)).trans hx11_j4,
        show rdW j3 (sb + 176) = rdW s15 (sb + 176) by simp [rdW, MachineState.getMem, hmj3, hmj2, hmj1], h15_176]
  have hx12_j5v : j5.getReg .x12 = BitVec.ofNat 64 L := by
    rw [hx12_j5, show rdW j4 (sb + 200) = rdW s15 (sb + 200) by simp [rdW, MachineState.getMem, hmj4, hmj3, hmj2, hmj1], h15_200]
  have h21_j5 : j5.getReg .x21 = BitVec.ofNat 64 sb :=
    (hrj5 .x21 (by decide)).trans ((hrj4 .x21 (by decide)).trans ((hrj3 .x21 (by decide)).trans ((hrj2 .x21 (by decide)).trans ((hrj1 .x21).trans h21_15))))
  have hcs_j5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → j5.getReg r = s15.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrj5 r hne.2.2.2).trans ((hrj4 r hne.2.2.1).trans ((hrj3 r hne.2.1).trans ((hrj2 r hne.1).trans (hrj1 r))))
  have r_j_le : GuardedRunsLe regions s15 j5 5 5 :=
    (GuardedRunsLe.of_exact ((((rj1.thenDo rj2).thenDo rj3).thenDo rj4).thenDo rj5)).mono
      (by omega) (by omega)
  have hbranch : ∃ bm : State,
      GuardedRunsLe regions j5 bm (if mode = 0 then 4 else 3) (if mode = 0 then 4 else 3) ∧
      bm.pc = BitVec.ofNat 64 (4096 + 4 * 924) ∧
      bm.mem = s15.mem ∧
      bm.getReg .x10 = BitVec.ofNat 64 pr ∧
      bm.getReg .x11 = BitVec.ofNat 64 (pa + 8 * skipW) ∧
      bm.getReg .x12 = BitVec.ofNat 64 L ∧
      bm.getReg .x16 = BitVec.ofNat 64 (rem - 1) ∧
      bm.getReg .x21 = BitVec.ofNat 64 sb ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → bm.getReg r = s15.getReg r) := by
    rcases hmode with rfl | rfl
    · obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := j5) (idx := 918) (target := 919)
        (by omega) hpcj5 dec_918 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_j5, getReg_x0]; simp [hpcj5])
      obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 919)
        (rd := .x11) (val := BitVec.ofNat 64 (pa + 64)) (by omega) hpcb1 dec_919 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hrb1 .x11).trans hx11_j5, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) (by decide)
      obtain ⟨b3, rb3, hpcb3, hmb3, hx16_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 920)
        (rd := .x16) (val := BitVec.ofNat 64 511) (by omega) hpcb2 dec_920 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 (511 : BitVec 12)) = BitVec.ofNat 64 511 by decide]) (by decide)
      obtain ⟨b4, rb4, hpcb4, hmb4, hrb4⟩ := step_j_ex (regions := regions) (s := b3) (idx := 921) (target := 924)
        (by omega) hpcb3 dec_921 (pc_jal_fwd (idx := 921) (off := 12) (target := 924) (by decide) (by decide))
      refine ⟨b4, (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rb4)).mono
        (by decide) (by decide),
        hpcb4, (hmb4.trans (hmb3.trans (hmb2.trans hmb1))).trans hm_j5_15,
        (hrb4 .x10).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10).trans hx10_j5))),
        (hrb4 .x11).trans ((hrb3 .x11 (by decide)).trans hx11_b2),
        (hrb4 .x12).trans ((hrb3 .x12 (by decide)).trans ((hrb2 .x12 (by decide)).trans ((hrb1 .x12).trans hx12_j5v))),
        (hrb4 .x16).trans hx16_b3,
        (hrb4 .x21).trans ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21).trans h21_j5))),
        fun r hr h1 => by
          have hne : r ≠ .x11 ∧ r ≠ .x16 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrb4 r).trans ((hrb3 r hne.2).trans ((hrb2 r hne.1).trans ((hrb1 r).trans (hcs_j5 r hr h1))))⟩
    · obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := j5) (idx := 918) (target := 922)
        (by omega) hpcj5 dec_918 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_j5, getReg_x0, hpcj5]
            simp only [show (BitVec.ofNat 64 1 != 0#64) = true by decide, ite_true]
            exact congrArg j5.setPC (pc_branch_fwd (idx := 918) (off := 16) (target := 922) (by decide) (by decide)))
      obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 922)
        (rd := .x11) (val := BitVec.ofNat 64 (pa + 24)) (by omega) hpcb1 dec_922 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hrb1 .x11).trans hx11_j5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (off := 24) (by decide)]) (by decide)
      obtain ⟨b3, rb3, hpcb3, hmb3, hx16_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 923)
        (rd := .x16) (val := BitVec.ofNat 64 191) (by omega) hpcb2 dec_923 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 (191 : BitVec 12)) = BitVec.ofNat 64 191 by decide]) (by decide)
      refine ⟨b3, (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3)).mono
        (by decide) (by decide),
        hpcb3, (hmb3.trans (hmb2.trans hmb1)).trans hm_j5_15,
        (hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10).trans hx10_j5)),
        (hrb3 .x11 (by decide)).trans hx11_b2,
        (hrb3 .x12 (by decide)).trans ((hrb2 .x12 (by decide)).trans ((hrb1 .x12).trans hx12_j5v)),
        hx16_b3,
        (hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21).trans h21_j5)),
        fun r hr h1 => by
          have hne : r ≠ .x11 ∧ r ≠ .x16 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrb3 r hne.2).trans ((hrb2 r hne.1).trans ((hrb1 r).trans (hcs_j5 r hr h1)))⟩
  obtain ⟨bm, rbm, hpcbm, hm_bm_15, hx10_bm, hx11_bm, hx12_bm, hx16_bm, h21_bm, hcs_bm⟩ := hbranch
  obtain ⟨c1, rc1, hpcc1, hmc1, hx1_c1, hrc1⟩ := step_jal_ex (regions := regions) (s := bm) (idx := 924) (target := lbl_bi_copy)
    (by omega) hpcbm dec_924 (pc_jal_bwd (idx := 924) (off := 2093508) (target := lbl_bi_copy) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm_c1_15 : c1.mem = s15.mem := hmc1.trans hm_bm_15
  have hpr_sub : BufOk regions pr L true := hpr.sub (off := 0) (n := L) (by omega)
  have hpa_sub : BufOk regions (pa + 8 * skipW) L false := hpa.sub (off := skipW) (n := L) (by omega)
  obtain ⟨c2, rc2, hpcc2, hreg_c2, hmem_c2, hcp_c2⟩ := run_bi_copy hpr_sub hpa_sub
    (by
      have hskip_le : skipW + L ≤ M := hskipLM
      rcases hdisj_ra with h | h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega)))
    (by omega) (by omega) hpcc1 hx1_c1
    ((hrc1 .x10 (by decide)).trans hx10_bm)
    ((hrc1 .x11 (by decide)).trans hx11_bm)
    ((hrc1 .x12 (by decide)).trans hx12_bm)
  obtain ⟨c3, rc3, hpcc3, hmc3, hrc3⟩ := step_j_ex (regions := regions) (s := c2) (idx := 925) (target := 122)
    (by omega) hpcc2 dec_925 (pc_jal_bwd (idx := 925) (off := 2093940) (target := 122) (by decide) (by decide) (by omega) (by omega))
  have r_tail : GuardedRunsLe regions bm c3 (5 + 8 * L) (5 + 8 * L) :=
    (((GuardedRunsLe.of_exact rc1).thenDo rc2).thenDo (GuardedRunsLe.of_exact rc3)).mono
      (by omega) (by omega)
  refine ⟨c3, (r_j_le.thenDo (rbm.thenDo r_tail)).mono
    (by rcases hmode with rfl | rfl <;> (simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]; omega))
    (by rcases hmode with rfl | rfl <;> (simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]; omega)),
    hpcc3,
    (hrc3 .x16).trans ((hreg_c2 .x16 (by decide)).trans ((hrc1 .x16 (by decide)).trans hx16_bm)),
    (hrc3 .x21).trans ((hreg_c2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans h21_bm)),
    fun r hr h1 => by
      have hne : IsNotLeafTemp r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc3 r).trans ((hreg_c2 r hne).trans ((hrc1 r h1).trans (hcs_bm r hr h1))),
    ((MemExcept.of_mem_eq hm_c1_15 _).trans (MemExcept.of_memOnlyIn hmem_c2 fun _ h1 h2 => ⟨h1, h2⟩)).trans (MemExcept.of_mem_eq hmc3 _),
    by rw [show getU c3 pr L = getU c2 pr L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmc3],
           hcp_c2.1]
       exact getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm_c1_15]⟩

-- =====================================================================
-- Public entry: run_bi_div_u (337..427 + unified trampoline 1406..1417)
-- =====================================================================
theorem run_bi_div_u {regions : MemoryRegions} {s : State} {pq pr pa pb sb M L mode ret : Nat}
    (hpq : BufOk regions pq M true) (hpr : BufOk regions pr (L + 1) true)
    (hpa : BufOk regions pa M false) (hpb : BufOk regions pb L false)
    (hhdr : HdrOk regions sb)
    (hdisj_qr : pq + 8 * M ≤ pr ∨ pr + 8 * (L + 1) ≤ pq)
    (hdisj_qa : pq + 8 * M ≤ pa ∨ pa + 8 * M ≤ pq)
    (hdisj_qb : pq + 8 * M ≤ pb ∨ pb + 8 * L ≤ pq)
    (hdisj_ra : pr + 8 * (L + 1) ≤ pa ∨ pa + 8 * M ≤ pr)
    (hdisj_rb : pr + 8 * (L + 1) ≤ pb ∨ pb + 8 * L ≤ pr)
    (hdisj_qh : pq + 8 * M ≤ sb ∨ sb + 256 ≤ pq)
    (hdisj_rh : pr + 8 * (L + 1) ≤ sb ∨ sb + 256 ≤ pr)
    (hdisj_ah : pa + 8 * M ≤ sb ∨ sb + 256 ≤ pa)
    (hdisj_bh : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hLpos : 0 < L) (hMpos : 0 < M) (hL : L < 2 ^ 50) (hM : M < 2 ^ 50)
    (hmode : mode = 0 ∨ mode = 1)
    (hdiv_pre : let skipW := if mode = 0 then 8 else 3
                skipW + L ≤ M ∧
                getU s pa M / 2 ^ (64 * skipW) < getU s pb L ∧
                getU s pa M / 2 ^ (64 * skipW) = getU s (pa + 8 * skipW) L)
    (hbpos : 0 < getU s pb L) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_div_u))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pq)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pa)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 pb)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 M)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 L)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (h88 : rdW s (sb + 88) = BitVec.ofNat 64 mode) :
    ∃ s' : State, GuardedRunsLe regions s s' (cyDivU M L mode) (cyDivU M L mode) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      MemExcept s s' (DivMod pq pr M L sb) ∧
      getU s' pq M = getU s pa M / getU s pb L ∧
      getU s' pr (L + 1) = getU s pa M % getU s pb L := by
  have hs40 := hhdr.word (show 5 < 32 by decide)
  have hs160 := hhdr.word (show 20 < 32 by decide)
  have hs168 := hhdr.word (show 21 < 32 by decide)
  have hs176 := hhdr.word (show 22 < 32 by decide)
  have hs184 := hhdr.word (show 23 < 32 by decide)
  have hs192 := hhdr.word (show 24 < 32 by decide)
  have hs200 := hhdr.word (show 25 < 32 by decide)
  have hs168r := hhdr.toRead.word (show 21 < 32 by decide)
  have hs200r := hhdr.toRead.word (show 25 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 108) (addr := sb + 40) (by omega) hpc dec_108 (by rw [hx21, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (off := 40) (by decide)]) hs40.1 hs40.2.1 hs40.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 109) (addr := sb + 160) (by omega) hpc1 dec_109 (by rw [(hr1 .x21).trans hx21, show (160 : BitVec 12) = BitVec.ofNat 12 160 from rfl, bv64_add_sext12_nat (off := 160) (by decide)]) hs160.1 hs160.2.1 hs160.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 110) (addr := sb + 168) (by omega) hpc2 dec_110 (by rw [(hr2 .x21).trans ((hr1 .x21).trans hx21), show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (off := 168) (by decide)]) hs168.1 hs168.2.1 hs168.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 111) (addr := sb + 176) (by omega) hpc3 dec_111 (by rw [(hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21)), show (176 : BitVec 12) = BitVec.ofNat 12 176 from rfl, bv64_add_sext12_nat (off := 176) (by decide)]) hs176.1 hs176.2.1 hs176.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4) (idx := 112) (addr := sb + 184) (by omega) hpc4 dec_112 (by rw [(hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21))), show (184 : BitVec 12) = BitVec.ofNat 12 184 from rfl, bv64_add_sext12_nat (off := 184) (by decide)]) hs184.1 hs184.2.1 hs184.2.2
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5) (idx := 113) (addr := sb + 192) (by omega) hpc5 dec_113 (by rw [(hr5 .x21).trans ((hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21)))), show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (off := 192) (by decide)]) hs192.1 hs192.2.1 hs192.2.2
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6) (idx := 114) (addr := sb + 200) (by omega) hpc6 dec_114 (by rw [(hr6 .x21).trans ((hr5 .x21).trans ((hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21))))), show (200 : BitVec 12) = BitVec.ofNat 12 200 from rfl, bv64_add_sext12_nat (off := 200) (by decide)]) hs200.1 hs200.2.1 hs200.2.2
  have hr7_eq : ∀ r, s7.getReg r = s.getReg r := fun r => (hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))))
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 115) (rd := .x11) (val := BitVec.ofNat 64 M) (by omega) hpc7 dec_115 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr7_eq .x14).trans hx14, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8) (idx := 116) (target := lbl_bi_zero) (by omega) hpc8 dec_116 (pc_jal_bwd (idx := 116) (off := 2096708) (target := lbl_bi_zero) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  obtain ⟨s10, r10, hpc10, hreg10, hmem10, hq0⟩ := run_bi_zero hpq (by omega) (by omega) hpc9 hx1_9
    ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7_eq .x10).trans hx10)))
    ((hr9 .x11 (by decide)).trans hx11_8)
  have h21_10 : s10.getReg .x21 = BitVec.ofNat 64 sb :=
    (hreg10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans ((hr7_eq .x21).trans hx21)))
  have hmem_s7 : MemExcept s s7 (fun a => a = sb + 40 ∨ InRange a (sb + 160) (sb + 208)) := fun a ha hnot => by
    simp only [InRange] at hnot; push Not at hnot
    rw [hfr7 a ha (by omega), hfr6 a ha (by omega), hfr5 a ha (by omega),
        hfr4 a ha (by omega), hfr3 a ha (by omega), hfr2 a ha (by omega), hfr1 a ha (by omega)]
  have hmem_s10 : MemExcept s s10 (DivMod pq pr M L sb) :=
    (hmem_s7.mono fun a ha => Or.inr (Or.inr ha)).trans
      ((MemExcept.of_mem_eq (hm9.trans hm8) _).trans
        (MemExcept.of_memOnlyIn hmem10 fun a h1 h2 => Or.inl ⟨h1, h2⟩))
  have hh_lt := hhdr.lt_pow64
  have h10_hdr : ∀ off, off ∈ [40, 160, 168, 176, 184, 192, 200] → rdW s10 (sb + off) = rdW s7 (sb + off) := fun off hoff => by
    have hoff_lt : off < 256 := by rcases (by simpa using hoff : off = 40 ∨ off = 160 ∨ off = 168 ∨ off = 176 ∨ off = 184 ∨ off = 192 ∨ off = 200) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hmem10.rdW_eq (by omega) (by rcases hdisj_qh with h|h <;> omega)]
    simp [rdW, MachineState.getMem, hm9, hm8]
  have hsb_b : ∀ a : Nat, a < 256 → sb + a < 2 ^ 64 := fun a ha => by omega
  have hne_sb : ∀ a b : Nat, a ≠ b → sb + a ≠ sb + b := fun _ _ h heq => h (Nat.add_left_cancel heq)
  have h40_7 : rdW s7 (sb + 40) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr7 (sb + 40) (hsb_b 40 (by decide)) (hne_sb 40 200 (by decide)),
        hfr6 (sb + 40) (hsb_b 40 (by decide)) (hne_sb 40 192 (by decide)),
        hfr5 (sb + 40) (hsb_b 40 (by decide)) (hne_sb 40 184 (by decide)),
        hfr4 (sb + 40) (hsb_b 40 (by decide)) (hne_sb 40 176 (by decide)),
        hfr3 (sb + 40) (hsb_b 40 (by decide)) (hne_sb 40 168 (by decide)),
        hfr2 (sb + 40) (hsb_b 40 (by decide)) (hne_sb 40 160 (by decide)), hwr1]; exact hra
  have h160_7 : rdW s7 (sb + 160) = BitVec.ofNat 64 pq := by
    rw [hfr7 (sb + 160) (hsb_b 160 (by decide)) (hne_sb 160 200 (by decide)),
        hfr6 (sb + 160) (hsb_b 160 (by decide)) (hne_sb 160 192 (by decide)),
        hfr5 (sb + 160) (hsb_b 160 (by decide)) (hne_sb 160 184 (by decide)),
        hfr4 (sb + 160) (hsb_b 160 (by decide)) (hne_sb 160 176 (by decide)),
        hfr3 (sb + 160) (hsb_b 160 (by decide)) (hne_sb 160 168 (by decide)),
        hwr2, hr1 .x10]; exact hx10
  have h168_7 : rdW s7 (sb + 168) = BitVec.ofNat 64 pr := by
    rw [hfr7 (sb + 168) (hsb_b 168 (by decide)) (hne_sb 168 200 (by decide)),
        hfr6 (sb + 168) (hsb_b 168 (by decide)) (hne_sb 168 192 (by decide)),
        hfr5 (sb + 168) (hsb_b 168 (by decide)) (hne_sb 168 184 (by decide)),
        hfr4 (sb + 168) (hsb_b 168 (by decide)) (hne_sb 168 176 (by decide)),
        hwr3, hr2 .x11, hr1 .x11]; exact hx11
  have h176_7 : rdW s7 (sb + 176) = BitVec.ofNat 64 pa := by
    rw [hfr7 (sb + 176) (hsb_b 176 (by decide)) (hne_sb 176 200 (by decide)),
        hfr6 (sb + 176) (hsb_b 176 (by decide)) (hne_sb 176 192 (by decide)),
        hfr5 (sb + 176) (hsb_b 176 (by decide)) (hne_sb 176 184 (by decide)),
        hwr4, hr3 .x12, hr2 .x12, hr1 .x12]; exact hx12
  have h184_7 : rdW s7 (sb + 184) = BitVec.ofNat 64 pb := by
    rw [hfr7 (sb + 184) (hsb_b 184 (by decide)) (hne_sb 184 200 (by decide)),
        hfr6 (sb + 184) (hsb_b 184 (by decide)) (hne_sb 184 192 (by decide)),
        hwr5, hr4 .x13, hr3 .x13, hr2 .x13, hr1 .x13]; exact hx13
  have h192_7 : rdW s7 (sb + 192) = BitVec.ofNat 64 M := by
    rw [hfr7 (sb + 192) (hsb_b 192 (by decide)) (hne_sb 192 200 (by decide)),
        hwr6, hr5 .x14, hr4 .x14, hr3 .x14, hr2 .x14, hr1 .x14]; exact hx14
  have h200_7 : rdW s7 (sb + 200) = BitVec.ofNat 64 L := by
    rw [hwr7, hr6 .x15, hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15]; exact hx15
  obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10) (idx := 117) (addr := sb + 168) (by omega) hpc10 dec_117 (by rw [h21_10, show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (off := 168) (by decide)]) hs168r.1 hs168r.2.1 hs168r.2.2 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11) (idx := 118) (addr := sb + 200) (by omega) hpc11 dec_118 (by rw [(hr11 .x21 (by decide)).trans h21_10, show (200 : BitVec 12) = BitVec.ofNat 12 200 from rfl, bv64_add_sext12_nat (off := 200) (by decide)]) hs200r.1 hs200r.2.1 hs200r.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx11_13, hr13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 119) (rd := .x11) (val := BitVec.ofNat 64 (L + 1)) (by omega) hpc12 dec_119 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_12, show rdW s11 (sb + 200) = rdW s10 (sb + 200) by simp [rdW, MachineState.getMem, hm11], (h10_hdr 200 (by decide)).trans h200_7, bv64_add_one (by omega)]) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13) (idx := 120) (target := lbl_bi_zero) (by omega) hpc13 dec_120 (pc_jal_bwd (idx := 120) (off := 2096692) (target := lbl_bi_zero) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  obtain ⟨s15, r15, hpc15, hreg15, hmem15, hr0⟩ := run_bi_zero hpr (by omega) (by omega) hpc14 hx1_14
    ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans (hx10_11.trans ((h10_hdr 168 (by decide)).trans h168_7)))))
    ((hr14 .x11 (by decide)).trans hx11_13)
  have h15_hdr : ∀ off, off ∈ [40, 160, 168, 176, 184, 192, 200] → rdW s15 (sb + off) = rdW s7 (sb + off) := fun off hoff => by
    have hoff_lt : off < 256 := by rcases (by simpa using hoff : off = 40 ∨ off = 160 ∨ off = 168 ∨ off = 176 ∨ off = 184 ∨ off = 192 ∨ off = 200) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hmem15.rdW_eq (by omega) (by rcases hdisj_rh with h|h <;> omega)]
    rw [show rdW s14 (sb + off) = rdW s10 (sb + off) by simp [rdW, MachineState.getMem, hm14, hm13, hm12, hm11]]
    exact h10_hdr off hoff
  have h21_15 : s15.getReg .x21 = BitVec.ofNat 64 sb :=
    (hreg15 .x21 (by decide)).trans ((hr14 .x21 (by decide)).trans ((hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans h21_10))))
  have hmem_s15 : MemExcept s s15 (DivMod pq pr M L sb) :=
    hmem_s10.trans ((MemExcept.of_mem_eq (hm14.trans (hm13.trans (hm12.trans hm11))) _).trans
      (MemExcept.of_memOnlyIn hmem15 fun a h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)))
  have hq0_15 : getU s15 pq M = 0 := by
    calc getU s15 pq M = getU s10 pq M := getU_congr fun j hj => by
          rw [hmem15.rdW_eq (by have := hpq.lt_pow64; omega) (by rcases hdisj_qr with h|h <;> omega)]
          simp [rdW, MachineState.getMem, hm14, hm13, hm12, hm11]
      _ = 0 := hq0
  have hcs_15 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s15.getReg r = s.getReg r := fun r hr h1 => by
    have hne : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hreg15 r hne.1).trans ((hr14 r h1).trans ((hr13 r hne.2.2).trans ((hr12 r hne.2.2).trans
      ((hr11 r hne.2.1).trans ((hreg10 r hne.1).trans ((hr9 r h1).trans ((hr8 r hne.2.2).trans (hr7_eq r))))))))
  have h15_88 : rdW s15 (sb + 88) = BitVec.ofNat 64 mode := by
    rw [hmem_s15 (sb + 88) (by omega) (by simp only [DivMod, InRange]; push Not; exact ⟨by rcases hdisj_qh with h|h <;> omega, by rcases hdisj_rh with h|h <;> omega, by omega, by omega⟩), h88]
  let skipW : Nat := if mode = 0 then 8 else 3
  let rem : Nat := 64 * skipW
  obtain ⟨hskipLM, hdiv_lt_b, hdiv_eq_hi⟩ := hdiv_pre
  have hrem_pos : rem ≠ 0 := by rcases hmode with rfl | rfl <;> decide
  have hrem_le : rem ≤ 64 * M := by rcases hmode with rfl | rfl <;> omega
  obtain ⟨c3, rc3, hpcc3, hx16_c3, h21_c3, hcs_c3_15, hmem_c3_15, hcp_c3⟩ :=
    du_div_init hpr hpa hhdr hdisj_ra hL hM hmode hskipLM hpc15 h21_15 h15_88
      ((h15_hdr 168 (by decide)).trans h168_7)
      ((h15_hdr 176 (by decide)).trans h176_7)
      ((h15_hdr 200 (by decide)).trans h200_7)
  have hmem_c3 : MemExcept s c3 (DivMod pq pr M L sb) :=
    hmem_s15.trans (hmem_c3_15.mono fun a ha => by simp only [InRange] at ha; exact Or.inr (Or.inl ⟨ha.1, by omega⟩))
  have hpa_sub : BufOk regions (pa + 8 * skipW) L false := hpa.sub (off := skipW) (n := L) (by omega)
  have hpa_15 : getU s15 (pa + 8 * skipW) L = getU s (pa + 8 * skipW) L :=
    hmem_s15.getU_eq hpa_sub.lt_pow64 fun j hj => by
      simp only [DivMod, InRange]; push Not
      refine ⟨by rcases hdisj_qa with h|h <;> omega, by rcases hdisj_ra with h|h <;> omega,
              by rcases hdisj_ah with h|h <;> omega, by rcases hdisj_ah with h|h <;> omega⟩
  have hpr_top0 : (rdW c3 (pr + 8 * L)).toNat = 0 := by
    have htop_s15 : (rdW s15 (pr + 8 * L)).toNat = 0 := by
      have hsp := getU_split_top s15 pr (L + 1) (by omega)
      rw [Nat.add_sub_cancel, hr0] at hsp
      have hmul0 : (rdW s15 (pr + 8 * L)).toNat * 2 ^ (64 * L) = 0 := by omega
      exact (Nat.mul_eq_zero.mp hmul0).resolve_right (by positivity)
    rw [hmem_c3_15 (pr + 8 * L) (by have := hpr.lt_pow64; omega) (by simp only [InRange]; omega), htop_s15]
  have hpr_c3 : getU c3 pr (L + 1) = getU s pa M / 2 ^ rem := by
    rw [getU_split_top c3 pr (L + 1) (by omega), Nat.add_sub_cancel, hpr_top0, Nat.zero_mul, Nat.add_zero,
        hcp_c3, hpa_15, ← hdiv_eq_hi]
  have hpq_c3 : getU c3 pq M = 0 := by
    rw [hmem_c3_15.getU_eq hpq.lt_pow64 fun j hj => by simp only [InRange]; rcases hdisj_qr with h|h <;> omega, hq0_15]
  have hc3_hdr : ∀ off, off ∈ [40, 160, 168, 176, 184, 192, 200] → rdW c3 (sb + off) = rdW s7 (sb + off) := fun off hoff => by
    have hoff_lt : off < 256 := by rcases (by simpa using hoff : off = 40 ∨ off = 160 ∨ off = 168 ∨ off = 176 ∨ off = 184 ∨ off = 192 ∨ off = 200) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hmem_c3_15 (sb + off) (by omega) (by simp only [InRange]; rcases hdisj_rh with h|h <;> omega)]
    exact h15_hdr off hoff
  have hcs_c3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c3.getReg r = s.getReg r := fun r hr h1 =>
    (hcs_c3_15 r hr h1).trans (hcs_15 r hr h1)
  obtain ⟨sf, rf, hpcf, hcsf, hra_f, hmemf, hdivf, hremf⟩ :=
    du_bit_loop hpq hpr hpa hpb hhdr hdisj_qr hdisj_qa hdisj_qb hdisj_ra hdisj_rb
      hdisj_qh hdisj_rh hdisj_ah hdisj_bh hLpos hMpos hL hM hret rem s c3 hrem_le hbpos hpcc3
      (by simp only [hrem_pos, ite_false]; exact hx16_c3)
      h21_c3 hcs_c3
      ((hc3_hdr 40 (by decide)).trans h40_7)
      ((hc3_hdr 160 (by decide)).trans h160_7)
      ((hc3_hdr 168 (by decide)).trans h168_7)
      ((hc3_hdr 176 (by decide)).trans h176_7)
      ((hc3_hdr 184 (by decide)).trans h184_7)
      ((hc3_hdr 192 (by decide)).trans h192_7)
      ((hc3_hdr 200 (by decide)).trans h200_7)
      hmem_c3
      (by rw [hpq_c3, hpr_c3]; simp)
      (by rw [hpr_c3]; exact hdiv_lt_b)
      (by rw [hpq_c3]; simp)
  have hdiv_eq : getU sf pq M = getU s pa M / getU s pb L := by
    symm; exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [Nat.add_mul, Nat.one_mul, mul_comm (getU sf pq M)]; omega)
  have hrem_eq : getU sf pr (L + 1) = getU s pa M % getU s pb L := by
    have := Nat.div_add_mod (getU s pa M) (getU s pb L); rw [← hdiv_eq] at this; omega
  have r_init := ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo (r8.thenDo r9)
  have r_mid := (((r11.thenDo r12).thenDo r13).thenDo r14)
  have r_pre_le : GuardedRunsLe regions s s15 (25 + 6 * M + 6 * L) (25 + 6 * M + 6 * L) :=
    ((GuardedRunsLe.of_exact r_init).thenDo (r10.thenDo ((GuardedRunsLe.of_exact r_mid).thenDo r15))).mono
      (by simp [instructionCycles]; omega) (by simp [instructionCycles]; omega)
  refine ⟨sf, ((r_pre_le.thenDo rc3).thenDo rf).mono
    (by unfold cyDivU; dsimp only [rem, skipW]; rcases hmode with rfl | rfl <;> (simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]; omega))
    (by unfold cyDivU; dsimp only [rem, skipW]; rcases hmode with rfl | rfl <;> (simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]; omega)),
    hpcf, hcsf, hra_f, hmemf, hdiv_eq, hrem_eq⟩

end HermiteSVP.Gen
