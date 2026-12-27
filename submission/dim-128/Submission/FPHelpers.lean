import Submission.BigIntOps2
import Submission.FPCholeskyMath

/-!
# Word-Aligned Fixed-Point Primitives, `FPLayout`, `bi_sext`, and `fp_gram_dot`

Reusable across all Layer 1 Fixed-Point Cholesky LLL tracks (`dim-512`, `dim-256`, ...),
parameterized strictly through `FP_N, FP_P_WORDS, FP_L_B, FP_L_BTMP, FP_L_MU, FP_L_W` from `Labels.lean`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- =====================================================================
-- 1. Pure multi-limb signed integer arithmetic lemmas (`getS` / `getU`)
-- =====================================================================

/-- Exact `getU` split at word boundary `m ≤ L`. -/
theorem getU_split (s : State) (ptr : Nat) :
    ∀ (m n : Nat), getU s ptr (m + n) = getU s ptr m + 2 ^ (64 * m) * getU s (ptr + 8 * m) n := by
  intro m n
  induction n with
  | zero => simp [getU]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, getU_succ, getU_succ, ih]
    have haddr : ptr + 8 * (m + n) = ptr + 8 * m + 8 * n := by ring
    have hpow : 2 ^ (64 * (m + n)) = 2 ^ (64 * m) * 2 ^ (64 * n) := by
      rw [← pow_add]; congr 1; ring
    rw [haddr, hpow]; ring

/-- `getU` is bounded by `2 ^ (64 * L)`. -/
theorem getU_lt_pow64 (s : State) (ptr L : Nat) : getU s ptr L < 2 ^ (64 * L) :=
  getU_lt s ptr L

/-- `getU` equality across two states and pointers when limbs match. -/
theorem getU_eq_of_rdW_eq {s s' : State} {dst src L : Nat}
    (h : ∀ t < L, rdW s' (dst + 8 * t) = rdW s (src + 8 * t)) :
    getU s' dst L = getU s src L := by
  simp only [getU]
  exact Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_range.mp ht)]

/-- Range of `getS`: `-(2^(64*L - 1)) ≤ getS s ptr L < 2^(64*L - 1)` for `0 < L`. -/
theorem getS_bounds (s : State) (ptr L : Nat) (hL : 0 < L) :
    -(2 ^ (64 * L - 1) : Int) ≤ getS s ptr L ∧ getS s ptr L < 2 ^ (64 * L - 1) := by
  unfold getS
  have hlt := getU_lt s ptr L
  have hpow : (2 : Nat) ^ (64 * L) = 2 * 2 ^ (64 * L - 1) := by
    conv_lhs => rw [show 64 * L = (64 * L - 1) + 1 by omega]
    rw [pow_succ]; ring
  dsimp only
  split_ifs with h
  · have hnn : (0 : Int) ≤ (getU s ptr L : Int) := Nat.cast_nonneg _
    have hp : (0 : Int) ≤ 2 ^ (64 * L - 1) := by positivity
    exact ⟨by linarith, by exact_mod_cast h⟩
  · have hltI : (getU s ptr L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast hlt
    have hgeI : (2 ^ (64 * L - 1) : Int) ≤ (getU s ptr L : Int) := by
      exact_mod_cast (show 2 ^ (64 * L - 1) ≤ getU s ptr L by omega)
    have hpowI : (2 ^ (64 * L) : Int) = 2 * 2 ^ (64 * L - 1) := by exact_mod_cast hpow
    push_cast
    constructor <;> linarith

/-- Helper: `getS s ptr L ≡ getU s ptr L (mod 2^(64*L))`. -/
theorem getS_sub_getU_mod (s : State) (ptr L : Nat) :
    (getS s ptr L - (getU s ptr L : Int)) % (2 ^ (64 * L) : Int) = 0 := by
  unfold getS; dsimp only; split_ifs
  · simp
  · push_cast
    rw [show (getU s ptr L : Int) - (2 ^ (64 * L) : Int) - (getU s ptr L : Int) = -(2 ^ (64 * L) : Int) by ring]
    simp

/-- Signed equality from `mod 2^(64*M)` congruence when both sides fit in `[-2^(64*M-1), 2^(64*M-1))`. -/
theorem eq_of_mod_pow64 {a b : Int} {M : Nat} (hM : 0 < M)
    (hmod : (a - b) % (2 ^ (64 * M) : Int) = 0)
    (ha_lo : -(2 ^ (64 * M - 1) : Int) ≤ a) (ha_hi : a < 2 ^ (64 * M - 1))
    (hb_lo : -(2 ^ (64 * M - 1) : Int) ≤ b) (hb_hi : b < 2 ^ (64 * M - 1)) :
    a = b := by
  have hpow : (2 ^ (64 * M) : Int) = 2 * 2 ^ (64 * M - 1) := by
    conv_lhs => rw [show 64 * M = (64 * M - 1) + 1 by omega]
    rw [pow_succ]; ring
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hq0 : q = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hlt | hgt
    · have : q ≤ -1 := by omega
      have hpos : (0 : Int) < 2 ^ (64 * M - 1) := by positivity
      nlinarith
    · have : 1 ≤ q := by omega
      have hpos : (0 : Int) < 2 ^ (64 * M - 1) := by positivity
      nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- Exact signed addition from `run_bi_add` modulo condition. -/
theorem getS_add_of_mod {s s' : State} {dst pa pb M : Nat} (hM : 0 < M)
    (hmod : ((getU s' dst M : Int) - ((getU s pa M : Int) + (getU s pb M : Int))) % (2 ^ (64 * M) : Int) = 0)
    (hlo : -(2 ^ (64 * M - 1) : Int) ≤ getS s pa M + getS s pb M)
    (hhi : getS s pa M + getS s pb M < 2 ^ (64 * M - 1)) :
    getS s' dst M = getS s pa M + getS s pb M := by
  have h1 := getS_sub_getU_mod s' dst M
  have h2 := getS_sub_getU_mod s pa M
  have h3 := getS_sub_getU_mod s pb M
  have hd : (getS s' dst M - (getS s pa M + getS s pb M)) % (2 ^ (64 * M) : Int) = 0 := by
    have heq : getS s' dst M - (getS s pa M + getS s pb M) =
        (getS s' dst M - (getU s' dst M : Int)) - (getS s pa M - (getU s pa M : Int)) -
        (getS s pb M - (getU s pb M : Int)) +
        ((getU s' dst M : Int) - ((getU s pa M : Int) + (getU s pb M : Int))) := by ring
    rw [heq]
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero h1
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero h2
    obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero h3
    obtain ⟨q4, hq4⟩ := Int.dvd_of_emod_eq_zero hmod
    rw [hq1, hq2, hq3, hq4]
    have : (2 ^ (64 * M) : Int) * q1 - (2 ^ (64 * M) : Int) * q2 - (2 ^ (64 * M) : Int) * q3 +
        (2 ^ (64 * M) : Int) * q4 = (2 ^ (64 * M) : Int) * (q1 - q2 - q3 + q4) := by ring
    rw [this]; exact Int.mul_emod_right _ _
  have hb := getS_bounds s' dst M hM
  exact eq_of_mod_pow64 hM hd hb.1 hb.2 hlo hhi

/-- Exact signed addition directly from `run_bi_add`'s `Nat` modulo postcondition. -/
theorem getS_add_of_bi_add {s s' : State} {dst pa pb M : Nat} (hM : 0 < M)
    (hadd : getU s' dst M = (getU s pa M + getU s pb M) % 2 ^ (64 * M))
    (hlo : -(2 ^ (64 * M - 1) : Int) ≤ getS s pa M + getS s pb M)
    (hhi : getS s pa M + getS s pb M < 2 ^ (64 * M - 1)) :
    getS s' dst M = getS s pa M + getS s pb M := by
  refine getS_add_of_mod hM ?_ hlo hhi
  rw [hadd]
  have hcast : (((getU s pa M + getU s pb M) % 2 ^ (64 * M) : Nat) : Int) =
      ((getU s pa M : Int) + (getU s pb M : Int)) % (2 ^ (64 * M) : Int) := by
    rw [Int.natCast_emod]; push_cast; rfl
  rw [hcast]
  have hdiv := Int.mul_ediv_add_emod ((getU s pa M : Int) + (getU s pb M : Int)) (2 ^ (64 * M) : Int)
  have heq : ((getU s pa M : Int) + (getU s pb M : Int)) % (2 ^ (64 * M) : Int) -
      ((getU s pa M : Int) + (getU s pb M : Int)) =
      (2 ^ (64 * M) : Int) * -(((getU s pa M : Int) + (getU s pb M : Int)) / (2 ^ (64 * M) : Int)) := by
    linarith
  rw [heq]; exact Int.mul_emod_right _ _

/-- Exact signed subtraction from `run_bi_sub` modulo condition. -/
theorem getS_sub_of_mod {s s' : State} {dst pa pb M : Nat} (hM : 0 < M)
    (hmod : ((getU s' dst M : Int) - ((getU s pa M : Int) - (getU s pb M : Int))) % (2 ^ (64 * M) : Int) = 0)
    (hlo : -(2 ^ (64 * M - 1) : Int) ≤ getS s pa M - getS s pb M)
    (hhi : getS s pa M - getS s pb M < 2 ^ (64 * M - 1)) :
    getS s' dst M = getS s pa M - getS s pb M := by
  have h1 := getS_sub_getU_mod s' dst M
  have h2 := getS_sub_getU_mod s pa M
  have h3 := getS_sub_getU_mod s pb M
  have hd : (getS s' dst M - (getS s pa M - getS s pb M)) % (2 ^ (64 * M) : Int) = 0 := by
    have heq : getS s' dst M - (getS s pa M - getS s pb M) =
        (getS s' dst M - (getU s' dst M : Int)) - (getS s pa M - (getU s pa M : Int)) +
        (getS s pb M - (getU s pb M : Int)) +
        ((getU s' dst M : Int) - ((getU s pa M : Int) - (getU s pb M : Int))) := by ring
    rw [heq]
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero h1
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero h2
    obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero h3
    obtain ⟨q4, hq4⟩ := Int.dvd_of_emod_eq_zero hmod
    rw [hq1, hq2, hq3, hq4]
    have : (2 ^ (64 * M) : Int) * q1 - (2 ^ (64 * M) : Int) * q2 + (2 ^ (64 * M) : Int) * q3 +
        (2 ^ (64 * M) : Int) * q4 = (2 ^ (64 * M) : Int) * (q1 - q2 + q3 + q4) := by ring
    rw [this]; exact Int.mul_emod_right _ _
  have hb := getS_bounds s' dst M hM
  exact eq_of_mod_pow64 hM hd hb.1 hb.2 hlo hhi

/-- Exact truncation: if `dst[0..Ld-1] = src[0..Ld-1]` (`0 < Ld ≤ Ls`) and `getS src Ls` fits in signed `Ld` limbs,
then `getS dst Ld = getS src Ls`. -/
theorem getS_trunc_eq {s s' : State} {dst src Ls Ld : Nat} (hLd : 0 < Ld) (hle : Ld ≤ Ls)
    (hcp : ∀ t < Ld, rdW s' (dst + 8 * t) = rdW s (src + 8 * t))
    (hlo : -(2 ^ (64 * Ld - 1) : Int) ≤ getS s src Ls)
    (hhi : getS s src Ls < 2 ^ (64 * Ld - 1)) :
    getS s' dst Ld = getS s src Ls := by
  have hu_eq : getU s' dst Ld = getU s src Ld := getU_eq_of_rdW_eq hcp
  have hsp : getU s src Ls = getU s src Ld + 2 ^ (64 * Ld) * getU s (src + 8 * Ld) (Ls - Ld) := by
    have := getU_split s src Ld (Ls - Ld)
    rwa [Nat.add_sub_cancel' hle] at this
  have hpow_dvd : (2 ^ (64 * Ld) : Int) ∣ (2 ^ (64 * Ls) : Int) := by
    refine ⟨(2 ^ (64 * (Ls - Ld)) : Int), ?_⟩
    rw [← pow_add]; congr 1; omega
  have hmod1 := getS_sub_getU_mod s' dst Ld
  have hmod2 : (getS s src Ls - (getU s src Ls : Int)) % (2 ^ (64 * Ld) : Int) = 0 := by
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (getS_sub_getU_mod s src Ls)
    obtain ⟨c, hc⟩ := hpow_dvd
    rw [hq, hc, mul_assoc]; exact Int.mul_emod_right _ _
  have hmod3 : ((getU s' dst Ld : Int) - (getU s src Ls : Int)) % (2 ^ (64 * Ld) : Int) = 0 := by
    rw [hu_eq, hsp]; push_cast
    rw [show (getU s src Ld : Int) - ((getU s src Ld : Int) + (2 ^ (64 * Ld) : Int) * (getU s (src + 8 * Ld) (Ls - Ld) : Int)) =
      (2 ^ (64 * Ld) : Int) * -(getU s (src + 8 * Ld) (Ls - Ld) : Int) by ring]
    exact Int.mul_emod_right _ _
  have hd : (getS s' dst Ld - getS s src Ls) % (2 ^ (64 * Ld) : Int) = 0 := by
    have heq : getS s' dst Ld - getS s src Ls =
        (getS s' dst Ld - (getU s' dst Ld : Int)) - (getS s src Ls - (getU s src Ls : Int)) +
        ((getU s' dst Ld : Int) - (getU s src Ls : Int)) := by ring
    rw [heq]
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hmod1
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hmod2
    obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero hmod3
    rw [hq1, hq2, hq3]
    have : (2 ^ (64 * Ld) : Int) * q1 - (2 ^ (64 * Ld) : Int) * q2 + (2 ^ (64 * Ld) : Int) * q3 =
        (2 ^ (64 * Ld) : Int) * (q1 - q2 + q3) := by ring
    rw [this]; exact Int.mul_emod_right _ _
  have hb := getS_bounds s' dst Ld hLd
  exact eq_of_mod_pow64 hLd hd hb.1 hb.2 hlo hhi

/-- Arithmetic shift right by 63 of a 64-bit word yields `0` iff nonneg (`toNat < 2^63`) and `2^64 - 1` iff neg. -/
theorem bv64_srai63_val (w : BitVec 64) :
    (w.sshiftRight 63).toNat = if w.toNat < 2 ^ 63 then 0 else 2 ^ 64 - 1 := by
  have hfill_eq : w.sshiftRight 63 = if w.toNat < 2 ^ 63 then 0#64 else BitVec.ofInt 64 (-1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have hmsb : w.msb = w.getLsbD 63 := by simp [BitVec.msb_eq_getLsbD_last]
    have hbit : (w.sshiftRight 63).getLsbD b = w.msb := by
      rw [BitVec.getLsbD_sshiftRight]
      by_cases h1 : b = 0
      · subst h1; split_ifs
        · exact hmsb.symm
        · omega
      · split_ifs
        · omega
        · simp [show ¬(64 ≤ b) by omega]
    have hmsbe : w.msb = decide (2 ^ 63 ≤ w.toNat) := BitVec.msb_eq_toNat
    rw [hbit, hmsbe]
    by_cases hs : w.toNat < 2 ^ 63
    · simp only [hs, ite_true, decide_eq_false (show ¬(2 ^ 63 ≤ w.toNat) by omega), BitVec.getLsbD_zero]
    · simp only [hs, ite_false, decide_eq_true (show 2 ^ 63 ≤ w.toNat by omega)]
      have hneg1 : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.getLsbD_eq_getElem hb, BitVec.getElem_eq_testBit_toNat, hneg1, Nat.testBit_two_pow_sub_one]
      simp [hb]
  rw [hfill_eq]
  by_cases hs : w.toNat < 2 ^ 63
  · simp only [hs, ite_true]; decide
  · simp only [hs, ite_false]; decide

/-- Helper: `getU` of `n` consecutive all-`0` words is `0`, and all-`(-1)` words is `2^(64*n) - 1`. -/
theorem getU_const_zero (s : State) (ptr : Nat) :
    ∀ n, (∀ t < n, rdW s (ptr + 8 * t) = 0#64) → getU s ptr n = 0 := by
  intro n; induction n with
  | zero => intro _; exact getU_zero s ptr
  | succ n ih =>
    intro h; rw [getU_succ, ih (fun t ht => h t (by omega)), h n (by omega)]; simp

theorem getU_const_ones (s : State) (ptr : Nat) :
    ∀ n, (∀ t < n, (rdW s (ptr + 8 * t)).toNat = 2 ^ 64 - 1) → getU s ptr n = 2 ^ (64 * n) - 1 := by
  intro n; induction n with
  | zero => intro _; simp [getU]
  | succ n ih =>
    intro h; rw [getU_succ, ih (fun t ht => h t (by omega)), h n (by omega)]
    have hpow : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by rw [← pow_add]; congr 1; ring
    have hpos : 1 ≤ 2 ^ (64 * n) := Nat.one_le_pow _ _ (by decide)
    rw [hpow, Nat.sub_mul, one_mul]
    have : 2 ^ (64 * n) ≤ 2 ^ 64 * 2 ^ (64 * n) := Nat.le_mul_of_pos_left _ (by decide)
    omega

/-- Exact sign-extension (`0 < Ls ≤ Ld`): copying `Ls` words and filling `[Ls..Ld-1]` with `srai 63` preserves `getS`. -/
theorem getS_sext_eq {s s' : State} {dst src Ls Ld : Nat} (hLs : 0 < Ls) (hle : Ls ≤ Ld)
    (hcp : ∀ t < Ls, rdW s' (dst + 8 * t) = rdW s (src + 8 * t))
    (hpad : ∀ t, Ls ≤ t → t < Ld → rdW s' (dst + 8 * t) = (rdW s (src + 8 * (Ls - 1))).sshiftRight 63) :
    getS s' dst Ld = getS s src Ls := by
  have hsp : getU s' dst Ld = getU s' dst Ls + 2 ^ (64 * Ls) * getU s' (dst + 8 * Ls) (Ld - Ls) := by
    have := getU_split s' dst Ls (Ld - Ls)
    rwa [Nat.add_sub_cancel' hle] at this
  have hu_lo : getU s' dst Ls = getU s src Ls := getU_eq_of_rdW_eq hcp
  have htop := getU_split_top s src Ls hLs
  have hlo_lt : getU s src (Ls - 1) < 2 ^ (64 * (Ls - 1)) := getU_lt_pow64 s src (Ls - 1)
  have hpow_s : 2 ^ (64 * Ls - 1) = 2 ^ 63 * 2 ^ (64 * (Ls - 1)) := by
    rw [← pow_add]; congr 1; omega
  have hpow_full : 2 ^ (64 * Ls) = 2 ^ 64 * 2 ^ (64 * (Ls - 1)) := by
    rw [← pow_add]; congr 1; omega
  have htop_iff : getU s src Ls < 2 ^ (64 * Ls - 1) ↔ (rdW s (src + 8 * (Ls - 1))).toNat < 2 ^ 63 := by
    rw [htop, hpow_s]
    constructor
    · intro h; by_contra hge
      have h1 : 2 ^ 63 * 2 ^ (64 * (Ls - 1)) ≤ (rdW s (src + 8 * (Ls - 1))).toNat * 2 ^ (64 * (Ls - 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · intro h
      have h1 : (rdW s (src + 8 * (Ls - 1))).toNat * 2 ^ (64 * (Ls - 1)) ≤ (2 ^ 63 - 1) * 2 ^ (64 * (Ls - 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 ^ 63 - 1) * 2 ^ (64 * (Ls - 1)) + 2 ^ (64 * (Ls - 1)) = 2 ^ 63 * 2 ^ (64 * (Ls - 1)) := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))]
      omega
  have hsrai := bv64_srai63_val (rdW s (src + 8 * (Ls - 1)))
  unfold getS; dsimp only
  rw [hsp, hu_lo]
  by_cases hneg : getU s src Ls < 2 ^ (64 * Ls - 1)
  · have hw_lt : (rdW s (src + 8 * (Ls - 1))).toNat < 2 ^ 63 := htop_iff.mp hneg
    have hzero : getU s' (dst + 8 * Ls) (Ld - Ls) = 0 := by
      refine getU_const_zero s' (dst + 8 * Ls) (Ld - Ls) fun t ht => ?_
      have ha : dst + 8 * Ls + 8 * t = dst + 8 * (Ls + t) := by ring
      rw [ha, hpad (Ls + t) (by omega) (by omega)]
      apply BitVec.eq_of_toNat_eq; simp only [hsrai, hw_lt, ite_true]; rfl
    have hlt_d : getU s src Ls < 2 ^ (64 * Ld - 1) :=
      lt_of_lt_of_le hneg (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [hzero, mul_zero, add_zero, hlt_d, hneg, ite_true]
  · have hw_ge : ¬((rdW s (src + 8 * (Ls - 1))).toNat < 2 ^ 63) := fun h => hneg (htop_iff.mpr h)
    have hones : getU s' (dst + 8 * Ls) (Ld - Ls) = 2 ^ (64 * (Ld - Ls)) - 1 := by
      refine getU_const_ones s' (dst + 8 * Ls) (Ld - Ls) fun t ht => ?_
      have ha : dst + 8 * Ls + 8 * t = dst + 8 * (Ls + t) := by ring
      rw [ha, hpad (Ls + t) (by omega) (by omega), hsrai]; simp only [hw_ge, ite_false]
    have hpow_d : 2 ^ (64 * Ld) = 2 ^ (64 * Ls) * 2 ^ (64 * (Ld - Ls)) := by
      rw [← pow_add]; congr 1; omega
    have hge_d : ¬(getU s src Ls + 2 ^ (64 * Ls) * (2 ^ (64 * (Ld - Ls)) - 1) < 2 ^ (64 * Ld - 1)) := by
      have hhalf : 2 * 2 ^ (64 * Ld - 1) = 2 ^ (64 * Ld) := by
        conv_rhs => rw [show 64 * Ld = (64 * Ld - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hge_s : 2 ^ (64 * Ls - 1) ≤ getU s src Ls := by omega
      have h1 : 2 ^ (64 * Ls) * (2 ^ (64 * (Ld - Ls)) - 1) = 2 ^ (64 * Ld) - 2 ^ (64 * Ls) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← hpow_d]
      have h2 : 2 ^ (64 * Ls) ≤ 2 ^ (64 * Ld) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (64 * Ls) = 2 * 2 ^ (64 * Ls - 1) := by
        conv_lhs => rw [show 64 * Ls = (64 * Ls - 1) + 1 by omega]
        rw [pow_succ]; ring
      omega
    simp only [hones, hge_d, hneg, ite_false]
    have h1 : 2 ^ (64 * Ls) * (2 ^ (64 * (Ld - Ls)) - 1) = 2 ^ (64 * Ld) - 2 ^ (64 * Ls) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← hpow_d]
    have h2 : 2 ^ (64 * Ls) ≤ 2 ^ (64 * Ld) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [h1]
    have hcast : ((getU s src Ls + (2 ^ (64 * Ld) - 2 ^ (64 * Ls)) : Nat) : Int) =
        (getU s src Ls : Int) + ((2 ^ (64 * Ld) : Int) - (2 ^ (64 * Ls) : Int)) := by
      rw [Nat.cast_add, Nat.cast_sub h2]; push_cast; rfl
    rw [hcast]; push_cast; ring

/-- Word-aligned left shift by `64 * P_words`: zero low `P_words` words + upper `L - P_words` words = `v * 2^(64*P_words)`. -/
theorem getS_mul_pow2_eq {s : State} {ptr P_words L : Nat} (hP : P_words < L)
    (hlo : getU s ptr P_words = 0) :
    getS s ptr L = getS s (ptr + 8 * P_words) (L - P_words) * (2 : Int) ^ (64 * P_words) := by
  have hsp : getU s ptr L = 2 ^ (64 * P_words) * getU s (ptr + 8 * P_words) (L - P_words) := by
    have := getU_split s ptr P_words (L - P_words)
    rw [Nat.add_sub_cancel' (by omega), hlo, zero_add] at this
    exact this
  have hpow_half : 2 ^ (64 * L - 1) = 2 ^ (64 * P_words) * 2 ^ (64 * (L - P_words) - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow_full : (2 ^ (64 * L) : Int) = (2 ^ (64 * (L - P_words)) : Int) * (2 ^ (64 * P_words) : Int) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (64 * P_words) := by positivity
  have hiff : getU s ptr L < 2 ^ (64 * L - 1) ↔
      getU s (ptr + 8 * P_words) (L - P_words) < 2 ^ (64 * (L - P_words) - 1) := by
    rw [hsp, hpow_half, Nat.mul_lt_mul_left hpos]
  unfold getS; dsimp only
  by_cases h : getU s ptr L < 2 ^ (64 * L - 1)
  · simp only [h, hiff.mp h, ite_true]; rw [hsp]; push_cast; ring
  · simp only [h, show ¬(getU s (ptr + 8 * P_words) (L - P_words) < 2 ^ (64 * (L - P_words) - 1)) from fun h' => h (hiff.mpr h'), ite_false]; rw [hsp]; push_cast; rw [hpow_full]; ring

/-- Word-aligned floor division by `2^(64 * P_words)` is EXACT for ALL signed integers (positive and negative!). -/
theorem getS_floor_div_pow2_eq {s : State} {ptr P_words M : Nat} (hP : P_words < M) :
    getS s (ptr + 8 * P_words) (M - P_words) = getS s ptr M / ((2 : Int) ^ (64 * P_words)) := by
  have hsp : getU s ptr M = getU s ptr P_words + 2 ^ (64 * P_words) * getU s (ptr + 8 * P_words) (M - P_words) := by
    have := getU_split s ptr P_words (M - P_words)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  have hr_lt : getU s ptr P_words < 2 ^ (64 * P_words) := getU_lt_pow64 s ptr P_words
  have hpow_half : 2 ^ (64 * M - 1) = 2 ^ (64 * P_words) * 2 ^ (64 * (M - P_words) - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow_full : (2 ^ (64 * M) : Int) = (2 ^ (64 * (M - P_words)) : Int) * (2 ^ (64 * P_words) : Int) := by
    rw [← pow_add]; congr 1; omega
  have hiff : getU s ptr M < 2 ^ (64 * M - 1) ↔
      getU s (ptr + 8 * P_words) (M - P_words) < 2 ^ (64 * (M - P_words) - 1) := by
    rw [hsp, hpow_half]
    constructor
    · intro h; by_contra hge
      have := Nat.mul_le_mul_left (2 ^ (64 * P_words)) (show 2 ^ (64 * (M - P_words) - 1) ≤ getU s (ptr + 8 * P_words) (M - P_words) by omega)
      omega
    · intro h
      have h1 := Nat.mul_le_mul_left (2 ^ (64 * P_words)) (show getU s (ptr + 8 * P_words) (M - P_words) ≤ 2 ^ (64 * (M - P_words) - 1) - 1 by omega)
      have hpos : 1 ≤ 2 ^ (64 * (M - P_words) - 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (64 * P_words) * (2 ^ (64 * (M - P_words) - 1) - 1) + 2 ^ (64 * P_words) =
          2 ^ (64 * P_words) * 2 ^ (64 * (M - P_words) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hpos)]
      omega
  have hdecomp : getS s ptr M =
      getS s (ptr + 8 * P_words) (M - P_words) * (2 : Int) ^ (64 * P_words) + (getU s ptr P_words : Int) := by
    unfold getS; dsimp only
    by_cases h : getU s ptr M < 2 ^ (64 * M - 1)
    · simp only [h, hiff.mp h, ite_true]; rw [hsp]; push_cast; ring
    · simp only [h, show ¬(getU s (ptr + 8 * P_words) (M - P_words) < 2 ^ (64 * (M - P_words) - 1)) from fun h' => h (hiff.mpr h'), ite_false]; rw [hsp]; push_cast; rw [hpow_full]; ring
  rw [hdecomp]
  have hposI : (0 : Int) < (2 : Int) ^ (64 * P_words) := by positivity
  have hr_nn : (0 : Int) ≤ (getU s ptr P_words : Int) := Nat.cast_nonneg _
  have hr_ltI : (getU s ptr P_words : Int) < (2 : Int) ^ (64 * P_words) := by exact_mod_cast hr_lt
  have heq : getS s (ptr + 8 * P_words) (M - P_words) * (2 : Int) ^ (64 * P_words) + (getU s ptr P_words : Int) =
      (getU s ptr P_words : Int) + (2 : Int) ^ (64 * P_words) * getS s (ptr + 8 * P_words) (M - P_words) := by ring
  rw [heq, Int.add_mul_ediv_left _ _ hposI.ne', Int.ediv_eq_zero_of_lt hr_nn hr_ltI, zero_add]

/-- Word-aligned 448-bit (`7 * 64`) floor division of a 16-limb signed product into 8 limbs via `bi_copy`. -/
theorem getS_shr448_eq {s s' : State} {dst src : Nat}
    (hcp : getU s' dst 8 = getU s (src + 56) 8)
    (hlo : -(2 ^ (64 * 8 - 1) : Int) ≤ getS s src 16 / (2 : Int) ^ 448)
    (hhi : getS s src 16 / (2 : Int) ^ 448 < 2 ^ (64 * 8 - 1)) :
    getS s' dst 8 = getS s src 16 / (2 : Int) ^ 448 := by
  have hfl : getS s (src + 56) 9 = getS s src 16 / (2 : Int) ^ 448 := by
    simpa only [show 8 * 7 = 56 by decide, show 16 - 7 = 9 by decide, show 64 * 7 = 448 by decide] using
      getS_floor_div_pow2_eq (s := s) (ptr := src) (P_words := 7) (M := 16) (by decide)
  have hsp : getU s (src + 56) 9 = getU s (src + 56) 8 + 2 ^ (64 * 8) * getU s (src + 56 + 8 * 8) 1 :=
    getU_split s (src + 56) 8 1
  have hm1 := getS_sub_getU_mod s' dst 8
  have hm2 := getS_sub_getU_mod s (src + 56) 9
  obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hm1
  obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hm2
  have hpow : (2 ^ (64 * 9) : Int) = (2 ^ (64 * 8) : Int) * (2 ^ 64 : Int) := by rw [← pow_add]
  have hmod : (getS s' dst 8 - getS s (src + 56) 9) % (2 ^ (64 * 8) : Int) = 0 := by
    have hspI : (getU s (src + 56) 9 : Int) = (getU s' dst 8 : Int) + (2 ^ (64 * 8) : Int) * (getU s (src + 56 + 8 * 8) 1 : Int) := by
      rw [hcp]; exact_mod_cast hsp
    have heq : getS s' dst 8 - getS s (src + 56) 9 =
        (2 ^ (64 * 8) : Int) * (q1 - q2 * (2 ^ 64 : Int) - (getU s (src + 56 + 8 * 8) 1 : Int)) := by
      rw [hpow] at hq2; linarith
    rw [heq]; exact Int.mul_emod_right _ _
  have hb := getS_bounds s' dst 8 (by decide)
  rw [← hfl] at hlo hhi ⊢
  exact eq_of_mod_pow64 (by decide) hmod hb.1 hb.2 hlo hhi

/-- Word-aligned 512-bit (`8 * 64`) floor division of a 20-limb signed product into 10 limbs via `bi_copy`. -/
theorem getS_shr512_eq {s s' : State} {dst src : Nat}
    (hcp : getU s' dst 10 = getU s (src + 64) 10)
    (hlo : -(2 ^ (64 * 10 - 1) : Int) ≤ getS s src 20 / (2 : Int) ^ 512)
    (hhi : getS s src 20 / (2 : Int) ^ 512 < 2 ^ (64 * 10 - 1)) :
    getS s' dst 10 = getS s src 20 / (2 : Int) ^ 512 := by
  have hfl : getS s (src + 64) 12 = getS s src 20 / (2 : Int) ^ 512 := by
    simpa only [show 8 * 8 = 64 by decide, show 20 - 8 = 12 by decide, show 64 * 8 = 512 by decide] using
      getS_floor_div_pow2_eq (s := s) (ptr := src) (P_words := 8) (M := 20) (by decide)
  have hsp : getU s (src + 64) 12 = getU s (src + 64) 10 + 2 ^ (64 * 10) * getU s (src + 64 + 8 * 10) 2 :=
    getU_split s (src + 64) 10 2
  have hm1 := getS_sub_getU_mod s' dst 10
  have hm2 := getS_sub_getU_mod s (src + 64) 12
  obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hm1
  obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hm2
  have hpow : (2 ^ (64 * 12) : Int) = (2 ^ (64 * 10) : Int) * (2 ^ 128 : Int) := by rw [← pow_add]
  have hmod : (getS s' dst 10 - getS s (src + 64) 12) % (2 ^ (64 * 10) : Int) = 0 := by
    have hspI : (getU s (src + 64) 12 : Int) = (getU s' dst 10 : Int) + (2 ^ (64 * 10) : Int) * (getU s (src + 64 + 8 * 10) 2 : Int) := by
      rw [hcp]; exact_mod_cast hsp
    have heq : getS s' dst 10 - getS s (src + 64) 12 =
        (2 ^ (64 * 10) : Int) * (q1 - q2 * (2 ^ 128 : Int) - (getU s (src + 64 + 8 * 10) 2 : Int)) := by
      rw [hpow] at hq2; linarith
    rw [heq]; exact Int.mul_emod_right _ _
  have hb := getS_bounds s' dst 10 (by decide)
  rw [← hfl] at hlo hhi ⊢
  exact eq_of_mod_pow64 (by decide) hmod hb.1 hb.2 hlo hhi

/-- Single-word 16-bit right-shift splice: `(lo >>> 16) + (hi <<< 48)` has exact `toNat = lo / 2^16 + (hi % 2^16) * 2^48`. -/
theorem bv64_shr16_splice_toNat (lo hi : BitVec 64) :
    ((lo >>> (16 : BitVec 6).toNat) + (hi <<< (48 : BitVec 6).toNat)).toNat =
      lo.toNat / 2 ^ 16 + (hi.toNat % 2 ^ 16) * 2 ^ 48 := by
  have h1 : (lo >>> (16 : BitVec 6).toNat).toNat = lo.toNat / 2 ^ 16 := by
    rw [BitVec.toNat_ushiftRight, show (16 : BitVec 6).toNat = 16 by decide, Nat.shiftRight_eq_div_pow]
  have h2 : (hi <<< (48 : BitVec 6).toNat).toNat = (hi.toNat % 2 ^ 16) * 2 ^ 48 := by
    rw [BitVec.toNat_shiftLeft, show (48 : BitVec 6).toNat = 48 by decide, Nat.shiftLeft_eq]
    have h64 : (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 := by decide
    rw [h64, Nat.mul_mod_mul_right]
  have hlo_lt : lo.toNat / 2 ^ 16 < 2 ^ 48 := by have := lo.isLt; omega
  have hhi_lt : hi.toNat % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega)]

/-- Exact 16-bit arithmetic right shift across 5 words (`dst[t] = (src[t] >>> 16) + (src[t+1] <<< 48)`):
if `getS s src 6 / 2^16` fits in signed 5 limbs, then `getS s' dst 5 = getS s src 6 / 2^16`. -/
theorem getS_shr16_5_eq {s s' : State} {dst src : Nat}
    (hcp : ∀ t < 5, rdW s' (dst + 8 * t) =
      (rdW s (src + 8 * t) >>> (16 : BitVec 6).toNat) + (rdW s (src + 8 * (t + 1)) <<< (48 : BitVec 6).toNat))
    (hlo : -(2 ^ (64 * 5 - 1) : Int) ≤ getS s src 6 / (2 : Int) ^ 16)
    (hhi : getS s src 6 / (2 : Int) ^ 16 < 2 ^ (64 * 5 - 1)) :
    getS s' dst 5 = getS s src 6 / (2 : Int) ^ 16 := by
  have hcp' : ∀ t < 5, (rdW s' (dst + 8 * t)).toNat =
      (rdW s (src + 8 * t)).toNat / 2 ^ 16 + ((rdW s (src + 8 * (t + 1))).toNat % 2 ^ 16) * 2 ^ 48 := fun t ht => by
    rw [hcp t ht, bv64_shr16_splice_toNat]
  let w0 := (rdW s (src + 8 * 0)).toNat
  let w1 := (rdW s (src + 8 * 1)).toNat
  let w2 := (rdW s (src + 8 * 2)).toNat
  let w3 := (rdW s (src + 8 * 3)).toNat
  let w4 := (rdW s (src + 8 * 4)).toNat
  let w5 := (rdW s (src + 8 * 5)).toNat
  have h5 : getU s' dst 5 =
      (w0 / 2 ^ 16 + (w1 % 2 ^ 16) * 2 ^ 48) +
      (w1 / 2 ^ 16 + (w2 % 2 ^ 16) * 2 ^ 48) * 2 ^ 64 +
      (w2 / 2 ^ 16 + (w3 % 2 ^ 16) * 2 ^ 48) * 2 ^ 128 +
      (w3 / 2 ^ 16 + (w4 % 2 ^ 16) * 2 ^ 48) * 2 ^ 192 +
      (w4 / 2 ^ 16 + (w5 % 2 ^ 16) * 2 ^ 48) * 2 ^ 256 := by
    have h := (show getU s' dst 5 =
        (rdW s' (dst + 8 * 0)).toNat +
        (rdW s' (dst + 8 * 1)).toNat * 2 ^ 64 +
        (rdW s' (dst + 8 * 2)).toNat * 2 ^ 128 +
        (rdW s' (dst + 8 * 3)).toNat * 2 ^ 192 +
        (rdW s' (dst + 8 * 4)).toNat * 2 ^ 256 by simp [getU, Finset.sum_range_succ])
    rw [h, hcp' 0 (by decide), hcp' 1 (by decide), hcp' 2 (by decide), hcp' 3 (by decide), hcp' 4 (by decide)]
  have h6 : getU s src 6 =
      w0 + w1 * 2 ^ 64 + w2 * 2 ^ 128 + w3 * 2 ^ 192 + w4 * 2 ^ 256 + w5 * 2 ^ 320 := by
    simp [getU, Finset.sum_range_succ, w0, w1, w2, w3, w4, w5]
  have hm0 := Nat.mod_add_div w0 (2 ^ 16)
  have hm1 := Nat.mod_add_div w1 (2 ^ 16)
  have hm2 := Nat.mod_add_div w2 (2 ^ 16)
  have hm3 := Nat.mod_add_div w3 (2 ^ 16)
  have hm4 := Nat.mod_add_div w4 (2 ^ 16)
  have hm5 := Nat.mod_add_div w5 (2 ^ 16)
  have hu_rel : getU s src 6 = w0 % 2 ^ 16 + 2 ^ 16 * (getU s' dst 5 + (w5 / 2 ^ 16) * 2 ^ 320) := by
    have hp1 : (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 := by decide
    rw [h6, h5]
    have hmul_sub : 2 ^ 16 * (
        ((w0 / 2 ^ 16 + (w1 % 2 ^ 16) * 2 ^ 48) +
         (w1 / 2 ^ 16 + (w2 % 2 ^ 16) * 2 ^ 48) * 2 ^ 64 +
         (w2 / 2 ^ 16 + (w3 % 2 ^ 16) * 2 ^ 48) * 2 ^ 128 +
         (w3 / 2 ^ 16 + (w4 % 2 ^ 16) * 2 ^ 48) * 2 ^ 192 +
         (w4 / 2 ^ 16 + (w5 % 2 ^ 16) * 2 ^ 48) * 2 ^ 256) +
        (w5 / 2 ^ 16) * 2 ^ 320) =
        2 ^ 16 * (w0 / 2 ^ 16) +
        (w1 % 2 ^ 16 + 2 ^ 16 * (w1 / 2 ^ 16)) * 2 ^ 64 +
        (w2 % 2 ^ 16 + 2 ^ 16 * (w2 / 2 ^ 16)) * 2 ^ 128 +
        (w3 % 2 ^ 16 + 2 ^ 16 * (w3 / 2 ^ 16)) * 2 ^ 192 +
        (w4 % 2 ^ 16 + 2 ^ 16 * (w4 / 2 ^ 16)) * 2 ^ 256 +
        (w5 % 2 ^ 16 + 2 ^ 16 * (w5 / 2 ^ 16)) * 2 ^ 320 := by
      have ha : (2 : Nat) ^ 16 * 2 ^ 48 = 2 ^ 64 := hp1.symm
      have hb : (2 : Nat) ^ 16 * 2 ^ 48 * 2 ^ 64 = 2 ^ 128 := by rw [ha, ← pow_add]
      have hc : (2 : Nat) ^ 16 * 2 ^ 48 * 2 ^ 128 = 2 ^ 192 := by rw [ha, ← pow_add]
      have hd : (2 : Nat) ^ 16 * 2 ^ 48 * 2 ^ 192 = 2 ^ 256 := by rw [ha, ← pow_add]
      have he : (2 : Nat) ^ 16 * 2 ^ 48 * 2 ^ 256 = 2 ^ 320 := by rw [ha, ← pow_add]
      have hgoal : ∀ a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Nat,
          2 ^ 16 * ((b0 + a1 * 2 ^ 48 + (b1 + a2 * 2 ^ 48) * 2 ^ 64 +
            (b2 + a3 * 2 ^ 48) * 2 ^ 128 + (b3 + a4 * 2 ^ 48) * 2 ^ 192 +
            (b4 + a5 * 2 ^ 48) * 2 ^ 256) + b5 * 2 ^ 320) =
          2 ^ 16 * b0 + (a1 + 2 ^ 16 * b1) * 2 ^ 64 + (a2 + 2 ^ 16 * b2) * 2 ^ 128 +
            (a3 + 2 ^ 16 * b3) * 2 ^ 192 + (a4 + 2 ^ 16 * b4) * 2 ^ 256 + (a5 + 2 ^ 16 * b5) * 2 ^ 320 := by
        intro _ b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5
        zify at ha hb hc hd he ⊢
        linear_combination (a1 : Int) * ha + (a2 : Int) * hb + (a3 : Int) * hc + (a4 : Int) * hd + (a5 : Int) * he
      exact hgoal (w0 % 2 ^ 16) (w0 / 2 ^ 16) (w1 % 2 ^ 16) (w1 / 2 ^ 16)
        (w2 % 2 ^ 16) (w2 / 2 ^ 16) (w3 % 2 ^ 16) (w3 / 2 ^ 16)
        (w4 % 2 ^ 16) (w4 / 2 ^ 16) (w5 % 2 ^ 16) (w5 / 2 ^ 16)
    rw [hmul_sub, hm1, hm2, hm3, hm4, hm5]
    omega
  have hdiv_u : getU s src 6 / 2 ^ 16 = getU s' dst 5 + (w5 / 2 ^ 16) * 2 ^ 320 := by
    have hrem_lt : w0 % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    rw [hu_rel, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hmod_s6 := getS_sub_getU_mod s src 6
  obtain ⟨q6, hq6⟩ := Int.dvd_of_emod_eq_zero hmod_s6
  have hs6_eq : getS s src 6 = (getU s src 6 : Int) + (2 ^ (64 * 6) : Int) * q6 := by linarith
  have hdiv_s6 : getS s src 6 / (2 : Int) ^ 16 = (getU s src 6 / 2 ^ 16 : Nat) + (2 ^ 368 : Int) * q6 := by
    have hp1 : (2 ^ (64 * 6) : Int) = (2 : Int) ^ 16 * (2 ^ 368 : Int) := by rw [← pow_add]
    rw [hs6_eq, hp1, mul_assoc, Int.add_mul_ediv_left _ _ (by decide)]
    push_cast; rfl
  have hmod_d := getS_sub_getU_mod s' dst 5
  obtain ⟨qd, hqd⟩ := Int.dvd_of_emod_eq_zero hmod_d
  have hmod_diff : (getS s' dst 5 - getS s src 6 / (2 : Int) ^ 16) % (2 ^ (64 * 5) : Int) = 0 := by
    have hp2 : (2 ^ 368 : Int) = (2 ^ (64 * 5) : Int) * (2 ^ 48 : Int) := by rw [← pow_add]
    have hsd : getS s' dst 5 = (getU s' dst 5 : Int) + (2 ^ (64 * 5) : Int) * qd := by linarith
    rw [hdiv_s6, hdiv_u, hsd, hp2]
    have h320 : (2 ^ 320 : Int) = (2 ^ (64 * 5) : Int) := rfl
    have heq : ((getU s' dst 5 : Int) + (2 ^ (64 * 5) : Int) * qd) -
        (((getU s' dst 5 + w5 / 2 ^ 16 * 2 ^ 320 : Nat) : Int) + (2 ^ (64 * 5) : Int) * (2 ^ 48 : Int) * q6) =
        (2 ^ (64 * 5) : Int) * (qd - ((w5 / 2 ^ 16 : Nat) : Int) - (2 ^ 48 : Int) * q6) := by
      push_cast; rw [h320]; ring
    rw [heq]; exact Int.mul_emod_right _ _
  have hb := getS_bounds s' dst 5 (by decide)
  exact eq_of_mod_pow64 (by decide) hmod_diff hb.1 hb.2 hlo hhi

/-- Combined exact 272-bit (`4 * 64 + 16`) floor division of a 10-limb signed product into 5 limbs. -/
theorem getS_shr272_eq {s s' : State} {dst src : Nat}
    (hcp : ∀ t < 5, rdW s' (dst + 8 * t) =
      (rdW s (src + 32 + 8 * t) >>> (16 : BitVec 6).toNat) + (rdW s (src + 32 + 8 * (t + 1)) <<< (48 : BitVec 6).toNat))
    (hlo : -(2 ^ (64 * 5 - 1) : Int) ≤ getS s src 10 / (2 : Int) ^ 272)
    (hhi : getS s src 10 / (2 : Int) ^ 272 < 2 ^ (64 * 5 - 1)) :
    getS s' dst 5 = getS s src 10 / (2 : Int) ^ 272 := by
  have hfl := getS_floor_div_pow2_eq (s := s) (ptr := src) (P_words := 4) (M := 10) (by decide)
  have hediv : getS s (src + 32) 6 / (2 : Int) ^ 16 = getS s src 10 / (2 : Int) ^ 272 := by
    rw [show src + 32 = src + 8 * 4 by omega, hfl,
        Int.ediv_ediv_of_nonneg (show (0 : Int) ≤ (2 : Int) ^ (64 * 4) by positivity),
        ← pow_add]
  rw [← hediv] at hlo hhi ⊢
  exact getS_shr16_5_eq hcp hlo hhi

/-- Word-aligned rounding `(x + 2^(64*P_words - 1)) / 2^(64*P_words)` via bit 63 of word `P_words - 1`. -/
theorem getS_round_div_pow2_eq {s : State} {ptr P_words L : Nat} (hP0 : 0 < P_words) (hP : P_words < L) :
    (getS s ptr L + (2 : Int) ^ (64 * P_words - 1)) / ((2 : Int) ^ (64 * P_words)) =
      if (rdW s (ptr + 8 * (P_words - 1))).slt 0#64 = true then
        getS s (ptr + 8 * P_words) (L - P_words) + 1
      else getS s (ptr + 8 * P_words) (L - P_words) := by
  have hfl := getS_floor_div_pow2_eq (s := s) (ptr := ptr) hP
  have hposI : (0 : Int) < (2 : Int) ^ (64 * P_words) := by positivity
  have hdiv := Int.mul_ediv_add_emod (getS s ptr L) ((2 : Int) ^ (64 * P_words))
  -- Exact remainder is getU s ptr P_words
  have hsp : getU s ptr L = getU s ptr P_words + 2 ^ (64 * P_words) * getU s (ptr + 8 * P_words) (L - P_words) := by
    have := getU_split s ptr P_words (L - P_words)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  have hpow_full : (2 ^ (64 * L) : Int) = (2 ^ (64 * (L - P_words)) : Int) * (2 ^ (64 * P_words) : Int) := by
    rw [← pow_add]; congr 1; omega
  have hr_lt : getU s ptr P_words < 2 ^ (64 * P_words) := getU_lt_pow64 s ptr P_words
  have hx : getS s ptr L =
      getS s (ptr + 8 * P_words) (L - P_words) * (2 : Int) ^ (64 * P_words) + (getU s ptr P_words : Int) := by
    have hrem_eq : getS s ptr L % ((2 : Int) ^ (64 * P_words)) = (getU s ptr P_words : Int) := by
      have hmod_u := getS_sub_getU_mod s ptr L
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod_u
      have h1 : getS s ptr L = (getU s ptr P_words : Int) +
          (2 ^ (64 * P_words) : Int) * ((getU s (ptr + 8 * P_words) (L - P_words) : Int) +
            (2 ^ (64 * (L - P_words)) : Int) * q) := by
        have h2 : getS s ptr L = (getU s ptr L : Int) + (2 ^ (64 * L) : Int) * q := by linarith
        rw [h2, hsp, hpow_full]; push_cast; ring
      rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hr_lt)]
    rw [hfl, ← hrem_eq]; linarith
  -- Bit 63 of word (P_words - 1) <-> 2^(64*P_words - 1) ≤ getU s ptr P_words
  have htop := getU_split_top s ptr P_words hP0
  have hlo_lt := getU_lt_pow64 s ptr (P_words - 1)
  have hpow_half : 2 ^ (64 * P_words - 1) = 2 ^ 63 * 2 ^ (64 * (P_words - 1)) := by
    rw [← pow_add]; congr 1; omega
  have hslt_iff : ((rdW s (ptr + 8 * (P_words - 1))).slt 0#64 = true) ↔
      2 ^ (64 * P_words - 1) ≤ getU s ptr P_words := by
    rw [bv64_slt_iff, bv64_toInt_eq, htop, hpow_half]
    have h0 : (0#64 : BitVec 64).toInt = 0 := by decide
    rw [h0]
    by_cases hlt : (rdW s (ptr + 8 * (P_words - 1))).toNat < 2 ^ 63
    · simp only [hlt, ite_true]
      have h1 : (rdW s (ptr + 8 * (P_words - 1))).toNat * 2 ^ (64 * (P_words - 1)) ≤
          (2 ^ 63 - 1) * 2 ^ (64 * (P_words - 1)) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 ^ 63 - 1) * 2 ^ (64 * (P_words - 1)) + 2 ^ (64 * (P_words - 1)) =
          2 ^ 63 * 2 ^ (64 * (P_words - 1)) := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))]
      constructor <;> omega
    · simp only [hlt, ite_false]
      have hge : 2 ^ 63 ≤ (rdW s (ptr + 8 * (P_words - 1))).toNat := by omega
      have hwlt := (rdW s (ptr + 8 * (P_words - 1))).isLt
      have h1 : 2 ^ 63 * 2 ^ (64 * (P_words - 1)) ≤
          (rdW s (ptr + 8 * (P_words - 1))).toNat * 2 ^ (64 * (P_words - 1)) :=
        Nat.mul_le_mul_right _ hge
      constructor <;> omega
  have h2half : (2 : Int) ^ (64 * P_words) = 2 * (2 : Int) ^ (64 * P_words - 1) := by
    conv_lhs => rw [show 64 * P_words = (64 * P_words - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [hx]
  split_ifs with hneg
  · have hge : (2 : Int) ^ (64 * P_words - 1) ≤ (getU s ptr P_words : Int) := by
      exact_mod_cast hslt_iff.mp hneg
    have hlt : (getU s ptr P_words : Int) < (2 : Int) ^ (64 * P_words) := by exact_mod_cast hr_lt
    have heq : getS s (ptr + 8 * P_words) (L - P_words) * (2 : Int) ^ (64 * P_words) +
          (getU s ptr P_words : Int) + (2 : Int) ^ (64 * P_words - 1) =
        ((getU s ptr P_words : Int) - (2 : Int) ^ (64 * P_words - 1)) +
          (2 : Int) ^ (64 * P_words) * (getS s (ptr + 8 * P_words) (L - P_words) + 1) := by
      rw [h2half]; ring
    rw [heq, Int.add_mul_ediv_left _ _ hposI.ne',
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
  · have hlt : (getU s ptr P_words : Int) < (2 : Int) ^ (64 * P_words - 1) := by
      have : getU s ptr P_words < 2 ^ (64 * P_words - 1) := by
        by_contra hge; exact hneg (hslt_iff.mpr (by omega))
      exact_mod_cast this
    have heq : getS s (ptr + 8 * P_words) (L - P_words) * (2 : Int) ^ (64 * P_words) +
          (getU s ptr P_words : Int) + (2 : Int) ^ (64 * P_words - 1) =
        ((getU s ptr P_words : Int) + (2 : Int) ^ (64 * P_words - 1)) +
          (2 : Int) ^ (64 * P_words) * getS s (ptr + 8 * P_words) (L - P_words) := by ring
    rw [heq, Int.add_mul_ediv_left _ _ hposI.ne',
      Int.ediv_eq_zero_of_lt (by positivity) (by linarith), zero_add]

-- =====================================================================
-- 2. Unified Scratch Memory Layout (`FPLayout`)
-- =====================================================================

/-- Complete non-overlapping scratch/IO layout for Fixed-Point Cholesky LLL (`reuse-io`: `B` lives in-place in `regions.input`). -/
structure FPLayout (regions : MemoryRegions) (k inL outL : Nat) where
  inBase : Nat
  outBase : Nat
  sb : Nat
  hk1 : 1 ≤ k
  hkN : k ≤ FP_N
  hinL1 : 1 ≤ inL
  hinLB : inL ≤ FP_L_B
  hinLB_eq : inL = FP_L_B
  houtL1 : 1 ≤ outL
  houtL_lt : outL < 2 ^ 30
  hin_ok : BufOk regions (inBase + 8) (k * k * inL) true
  hout_ok : BufOk regions outBase (k * outL) true
  hsb_ok : BufOk regions sb (32 + 21 * FP_L_W + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU + k * FP_L_W) true
  hsb_lt : sb + 8 * (32 + 21 * FP_L_W + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU + k * FP_L_W) < 2 ^ 64
  hin_sb : inBase + 8 + 8 * (k * k * inL) ≤ sb
  hout_sb : outBase + 8 * (k * outL) ≤ sb
  hin_out : inBase + 8 + 8 * (k * k * inL) ≤ outBase

namespace FPLayout

variable {regions : MemoryRegions} {k inL outL : Nat} (lay : FPLayout regions k inL outL)

def tb : Nat := lay.sb + 256
def slot (idx : Nat) : Nat := lay.tb + idx * (8 * FP_L_W)
def bBase : Nat := lay.inBase + 8
def bStride (_ : FPLayout regions k inL outL) : Nat := 8 * FP_L_B * k
def btmpBase : Nat := lay.tb + 21 * (8 * FP_L_W)
def dBase : Nat := lay.btmpBase + k * (8 * FP_L_BTMP)
def rBase : Nat := lay.dBase + k * (8 * FP_L_W)
def muRowBase : Nat := lay.rBase + k * (8 * FP_L_W)
def muBase : Nat := lay.muRowBase + k * (8 * FP_L_W)
def invDBase : Nat := lay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU)
def sbEnd : Nat := lay.invDBase + k * (8 * FP_L_W)

def bAddr (r c : Nat) : Nat := lay.bBase + r * lay.bStride + c * (8 * FP_L_B)
def btmpAddr (c : Nat) : Nat := lay.btmpBase + c * (8 * FP_L_BTMP)
def dAddr (j : Nat) : Nat := lay.dBase + j * (8 * FP_L_W)
def rAddr (j : Nat) : Nat := lay.rBase + j * (8 * FP_L_W)
def muRowAddr (j : Nat) : Nat := lay.muRowBase + j * (8 * FP_L_W)
def muTriIdx (_ : FPLayout regions k inL outL) (a b : Nat) : Nat := a * (a - 1) / 2 + b
def muAddr (a b : Nat) : Nat := lay.muBase + lay.muTriIdx a b * (8 * FP_L_MU)
def invDAddr (j : Nat) : Nat := lay.invDBase + j * (8 * FP_L_W)

theorem sbEnd_eq : lay.sbEnd = lay.sb + 8 * (32 + 21 * FP_L_W + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU + k * FP_L_W) := by
  simp only [sbEnd, invDBase, muBase, muRowBase, rBase, dBase, btmpBase, tb]
  ring

theorem bBase_end_le_out : lay.bBase + k * lay.bStride ≤ lay.outBase := by
  have h := lay.hin_out
  have hlen : k * k * inL = k * k * FP_L_B := congrArg (k * k * ·) lay.hinLB_eq
  rw [hlen] at h
  have heq : lay.bBase + k * lay.bStride = lay.inBase + 8 + 8 * (k * k * FP_L_B) := by
    simp only [bBase, bStride]; ring
  omega

theorem bBase_end_le_sb : lay.bBase + k * lay.bStride ≤ lay.sb := by
  have h := lay.hin_sb
  have hlen : k * k * inL = k * k * FP_L_B := congrArg (k * k * ·) lay.hinLB_eq
  rw [hlen] at h
  have heq : lay.bBase + k * lay.bStride = lay.inBase + 8 + 8 * (k * k * FP_L_B) := by
    simp only [bBase, bStride]; ring
  omega

theorem bAddr_lt_end {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    lay.bAddr r c + 8 * t < lay.bBase + k * lay.bStride := by
  have hrc : r * k + c + 1 ≤ k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h1 : (r * k + c) * FP_L_B + t < k * k * FP_L_B := by
    have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
  have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
    simp only [bAddr, bStride]; ring
  have heq2 : lay.bBase + k * lay.bStride = lay.bBase + 8 * (k * k * FP_L_B) := by
    simp only [bStride]; ring
  omega

theorem bAddr_lt_out {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    lay.bAddr r c + 8 * t < lay.outBase :=
  lt_of_lt_of_le (lay.bAddr_lt_end hr hc ht) lay.bBase_end_le_out

theorem bAddr_lt_sb {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    lay.bAddr r c + 8 * t < lay.sb :=
  lt_of_lt_of_le (lay.bAddr_lt_end hr hc ht) lay.bBase_end_le_sb

theorem sbEnd_lt_pow64 : lay.sbEnd < 2 ^ 64 := by
  rw [lay.sbEnd_eq]; exact lay.hsb_lt

theorem sb_lt_pow64 : lay.sb + 256 < 2 ^ 64 := by
  have h := lay.hsb_lt; omega

theorem hdr_ok : HdrOk regions lay.sb :=
  lay.hsb_ok.sub (off := 0) (n := 32) (by omega)

theorem slot_ok {idx w : Nat} (hw : idx + w ≤ 21) :
    BufOk regions (lay.slot idx) (w * FP_L_W) true := by
  have h := lay.hsb_ok.sub (off := 32 + idx * FP_L_W) (n := w * FP_L_W) (by
    have h1 : (idx + w) * FP_L_W ≤ 21 * FP_L_W := Nat.mul_le_mul_right _ hw
    rw [Nat.add_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + idx * FP_L_W) = lay.slot idx := by
    simp only [slot, tb]; ring
  rwa [haddr] at h

theorem bAddr_ok {r c : Nat} (hr : r < k) (hc : c < k) :
    BufOk regions (lay.bAddr r c) FP_L_B true := by
  have hrc : r * k + c + 1 ≤ k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have hin : BufOk regions (lay.inBase + 8) (k * k * FP_L_B) true := by
    have h := lay.hin_ok
    have hlen : k * k * inL = k * k * FP_L_B := congrArg (k * k * ·) lay.hinLB_eq
    rwa [hlen] at h
  have h := hin.sub (off := (r * k + c) * FP_L_B) (n := FP_L_B) (by
    have h1 : (r * k + c + 1) * FP_L_B ≤ (k * k) * FP_L_B := Nat.mul_le_mul_right _ hrc
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.inBase + 8 + 8 * ((r * k + c) * FP_L_B) = lay.bAddr r c := by
    simp only [bAddr, bBase, bStride]; ring
  rwa [haddr] at h

theorem btmpAddr_ok {c : Nat} (hc : c < k) :
    BufOk regions (lay.btmpAddr c) FP_L_BTMP true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + c * FP_L_BTMP) (n := FP_L_BTMP) (by
    have h1 : (c + 1) * FP_L_BTMP ≤ k * FP_L_BTMP := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + c * FP_L_BTMP) = lay.btmpAddr c := by
    simp only [btmpAddr, btmpBase, tb]; ring
  rwa [haddr] at h

theorem dAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.dAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * FP_L_BTMP + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    have h3 : 3 * k * FP_L_W = k * FP_L_W + k * FP_L_W + k * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * FP_L_BTMP + j * FP_L_W) = lay.dAddr j := by
    simp only [dAddr, dBase, btmpBase, tb]; ring
  rwa [haddr] at h

theorem rAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.rAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * FP_L_BTMP + k * FP_L_W + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    have h3 : 3 * k * FP_L_W = k * FP_L_W + k * FP_L_W + k * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * FP_L_BTMP + k * FP_L_W + j * FP_L_W) = lay.rAddr j := by
    simp only [rAddr, rBase, dBase, btmpBase, tb]; ring
  rwa [haddr] at h

theorem muRowAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.muRowAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * FP_L_BTMP + 2 * k * FP_L_W + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    have h2 : 2 * k * FP_L_W = k * FP_L_W + k * FP_L_W := by ring
    have h3 : 3 * k * FP_L_W = k * FP_L_W + k * FP_L_W + k * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * FP_L_BTMP + 2 * k * FP_L_W + j * FP_L_W) = lay.muRowAddr j := by
    simp only [muRowAddr, muRowBase, rBase, dBase, btmpBase, tb]; ring
  rwa [haddr] at h

theorem muTriIdx_lt {a b : Nat} (ha : a < k) (hb : b < a) :
    lay.muTriIdx a b < k * (k - 1) / 2 := by
  unfold muTriIdx
  have h1 : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
    have hprod : (a + 1) * a = a * (a - 1) + 2 * a := by
      cases a with
      | zero => omega
      | succ n => simp; ring
    rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
  have h2 : (a + 1) * a / 2 ≤ k * (k - 1) / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem muAddr_ok {a b : Nat} (ha : a < k) (hb : b < a) :
    BufOk regions (lay.muAddr a b) FP_L_MU true := by
  have hidx := lay.muTriIdx_lt ha hb
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * FP_L_BTMP + 3 * k * FP_L_W +
    lay.muTriIdx a b * FP_L_MU) (n := FP_L_MU) (by
    have h1 : (lay.muTriIdx a b + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU := Nat.mul_le_mul_right _ hidx
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * FP_L_BTMP + 3 * k * FP_L_W +
      lay.muTriIdx a b * FP_L_MU) = lay.muAddr a b := by
    simp only [muAddr, muBase, muRowBase, rBase, dBase, btmpBase, tb]; ring
  rwa [haddr] at h

theorem invDAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.invDAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * FP_L_BTMP + 3 * k * FP_L_W +
    k * (k - 1) / 2 * FP_L_MU + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * FP_L_BTMP + 3 * k * FP_L_W +
      k * (k - 1) / 2 * FP_L_MU + j * FP_L_W) = lay.invDAddr j := by
    simp only [invDAddr, invDBase, muBase, muRowBase, rBase, dBase, btmpBase, tb]; ring
  rwa [haddr] at h

theorem muTriIdx_injective {a1 b1 a2 b2 : Nat} (hb1 : b1 < a1) (hb2 : b2 < a2)
    (heq : lay.muTriIdx a1 b1 = lay.muTriIdx a2 b2) : a1 = a2 ∧ b1 = b2 := by
  unfold muTriIdx at heq
  have hstep : ∀ x y : Nat, x < y → x * (x - 1) / 2 + x ≤ y * (y - 1) / 2 := by
    intro x y hxy
    have h1 : x * (x - 1) / 2 + x = (x + 1) * x / 2 := by
      have : (x + 1) * x = x * (x - 1) + 2 * x := by
        cases x with | zero => simp | succ n => simp; ring
      omega
    rw [h1]
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  by_cases ha : a1 < a2
  · have := hstep a1 a2 ha; omega
  · by_cases ha' : a2 < a1
    · have := hstep a2 a1 ha'; omega
    · have haeq : a1 = a2 := by omega
      subst haeq; exact ⟨rfl, by omega⟩

end FPLayout

-- =====================================================================
-- 3. Verified `bi_sext` (773..791): Universal Copy / Sign-Extend / Truncate
-- =====================================================================

private theorem bisx_cp_loop {regions : MemoryRegions} {dst src Ls Ld ret : Nat}
    (hdst : BufOk regions dst Ld true) (hsrc : BufOk regions src Ls false)
    (hal : dst = src ∨ dst + 8 * Ld ≤ src ∨ src + 8 * Ls ≤ dst)
    (hLs : Ls < 2 ^ 60) (hLd : Ld < 2 ^ 60) (_hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (s0 s : State) (lastW : BitVec 64),
      i + rem = min Ls Ld →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bisx_cp) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x6 = lastW →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 src →
      s.getReg .x12 = BitVec.ofNat 64 Ls →
      s.getReg .x13 = BitVec.ofNat 64 Ld →
      (∀ t < i, rdW s (dst + 8 * t) = rdW s0 (src + 8 * t)) →
      (∀ t, i ≤ t → t < Ls → rdW s (src + 8 * t) = rdW s0 (src + 8 * t)) →
      (i = 0 ∨ lastW = rdW s0 (src + 8 * (i - 1))) →
      ∃ sf : State, GuardedRunsLe regions s sf (9 * rem + 2) (9 * rem + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * (if Ls ≤ Ld then lbl_bisx_sign else lbl_bisx_d)) ∧
        (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
        sf.getReg .x5 = BitVec.ofNat 64 (min Ls Ld) ∧
        (min Ls Ld = 0 ∨ sf.getReg .x6 = rdW s0 (src + 8 * (min Ls Ld - 1))) ∧
        MemOnlyIn s sf (dst + 8 * i) (dst + 8 * min Ls Ld) ∧
        (∀ t < min Ls Ld, rdW sf (dst + 8 * t) = rdW s0 (src + 8 * t)) := by
  intro rem
  induction rem with
  | zero =>
    intro i s0 s lastW hi hpc hra hx5 hx6 hx10 hx11 hx12 hx13 hdone _ hlast
    have hieq : i = min Ls Ld := by omega
    by_cases hle : Ls ≤ Ld
    · have his : i = Ls := by omega
      obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
        (idx := 775) (target := 784) (by omega) hpc dec_775
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]; rw [hx5, hx12, bv64_bge_true_of_ge (by omega) (by omega), hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg (s.setPC) (pc_branch_fwd (idx := 775) (off := 36) (target := 784) (by decide) (by omega)))
      refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega),
        by simp only [hle, ite_true]; exact hpc1, fun r _ => hr1 r,
        by rw [hr1 .x5, hx5, hieq], by rw [hr1 .x6, hx6, ← hieq]; exact hlast,
        MemOnlyIn.of_mem_eq hm1 _ _, fun t ht => by
          rw [show rdW s1 (dst + 8 * t) = rdW s (dst + 8 * t) from by simp [rdW, MachineState.getMem, hm1]]
          exact hdone t (hieq.symm ▸ ht)⟩
    · have hid : i = Ld := by omega
      have hilt : i < Ls := by omega
      obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
        (idx := 775) (target := 776) (by omega) hpc dec_775
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5, hx12, bv64_bge_false_of_lt hilt (by omega), hpc, pc_add4]; rfl)
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
        (idx := 776) (target := 791) (by omega) hpc1 dec_776
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, (hr1 .x13).trans hx13, bv64_bge_true_of_ge (by omega) (by omega), hpc1]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg (s1.setPC) (pc_branch_fwd (idx := 776) (off := 60) (target := 791) (by decide) (by omega)))
      refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
        by simp only [hle, ite_false]; exact hpc2, fun r _ => (hr2 r).trans (hr1 r),
        by rw [hr2 .x5, hr1 .x5, hx5, hieq], by rw [hr2 .x6, hr1 .x6, hx6, ← hieq]; exact hlast,
        MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _,
        fun t ht => by
          rw [show rdW s2 (dst + 8 * t) = rdW s (dst + 8 * t) from by simp [rdW, MachineState.getMem, hm2, hm1]]
          exact hdone t (hieq.symm ▸ ht)⟩
  | succ rem ih =>
    intro i s0 s lastW hi hpc hra hx5 hx6 hx10 hx11 hx12 hx13 hdone hsrc_eq _
    have hiLs : i < Ls := by omega
    have hiLd : i < Ld := by omega
    have hsrc_w := hsrc.word hiLs
    have hdst_w := hdst.word hiLd
    have hsrc_lt := hsrc.lt_pow64
    have hdst_lt := hdst.lt_pow64
    -- 775: BGE x5, x12, bisx_sign (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 775) (target := 776) (by omega) hpc dec_775
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx12, bv64_bge_false_of_lt hiLs (by omega), hpc, pc_add4]; rfl)
    -- 776: BGE x5, x13, bisx_d (not taken)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 776) (target := 777) (by omega) hpc1 dec_776
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, (hr1 .x13).trans hx13, bv64_bge_false_of_lt hiLd (by omega), hpc1, pc_add4]; rfl)
    -- 777: SLLI x7, x5, 3
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2)
      (idx := 777) (rd := .x7) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc2 dec_777 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x5).trans ((hr1 .x5).trans hx5), slli3_eq_mul8 (by omega)]) (by decide)
    -- 778: ADD x28, x11, x7
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3)
      (idx := 778) (rd := .x28) (val := BitVec.ofNat 64 (src + 8 * i)) (by omega) hpc3 dec_778 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((hr1 .x11).trans hx11)), hx7_3, bv64_add]) (by decide)
    -- 779: LD x6, 0(x28)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 779) (addr := src + 8 * i) (by omega) hpc4 dec_779
      (by rw [hx28_4, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (off := 0) (by decide), add_zero])
      hsrc_w.1 hsrc_w.2.1 hsrc_w.2.2 (by decide)
    -- 780: ADD x28, x10, x7
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5)
      (idx := 780) (rd := .x28) (val := BitVec.ofNat 64 (dst + 8 * i)) (by omega) hpc5 dec_780 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((hr1 .x10).trans hx10)))),
          (hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans hx7_3), bv64_add]) (by decide)
    -- 781: SD x6, 0(x28)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 781) (addr := dst + 8 * i) (by omega) hpc6 dec_781
      (by rw [hx28_6, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (off := 0) (by decide), add_zero])
      hdst_w.1 hdst_w.2.1 hdst_w.2.2
    -- 782: ADDI x5, x5, 1
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7)
      (idx := 782) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc7 dec_782 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr7 .x5).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5)))))),
          bv64_add_one (by omega)]) (by decide)
    -- 783: J bisx_cp (775)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
      (idx := 783) (target := 775) (by omega) hpc8 dec_783
      (pc_jal_bwd (idx := 783) (off := 2097120) (target := 775) (by decide) (by decide) (by omega) (by omega))
    have hm_s6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hw_val : s6.getReg .x6 = rdW s0 (src + 8 * i) := by
      rw [hr6 .x6 (by decide), hx6_5]
      have : rdW s4 (src + 8 * i) = rdW s (src + 8 * i) := by
        simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]
      rw [this, hsrc_eq i le_rfl hiLs]
    have hmem_step : MemOnlyIn s s9 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a halt hlo => by
      have h7 := hfr7 a halt (by omega)
      simp only [rdW, MachineState.getMem, hm9, hm8, hm_s6_s] at h7 ⊢
      exact h7
    have hkeep : ∀ r, IsNotLeafTemp r → s9.getReg r = s.getReg r := fun r hr =>
      (hr9 r).trans ((hr8 r hr.1).trans ((hr7 r).trans ((hr6 r hr.2.2.2.1).trans ((hr5 r hr.2.1).trans ((hr4 r hr.2.2.2.1).trans ((hr3 r hr.2.2.1).trans ((hr2 r).trans (hr1 r))))))))
    have hr_body := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
    obtain ⟨sf, rf, hpcf, hregf, hx5f, hx6f, hmemf, hdonef⟩ := ih (i + 1) s0 s9 (rdW s0 (src + 8 * i))
      (by omega) hpc9
      ((hkeep .x1 (by decide)).trans hra)
      ((hr9 .x5).trans hx5_8)
      ((hr9 .x6).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6).trans hw_val)))
      ((hkeep .x10 (by decide)).trans hx10) ((hkeep .x11 (by decide)).trans hx11)
      ((hkeep .x12 (by decide)).trans hx12) ((hkeep .x13 (by decide)).trans hx13)
      (fun t ht => by
        by_cases hti : t = i
        · subst hti
          have : rdW s9 (dst + 8 * t) = s6.getReg .x6 := by
            have := hwr7
            simp only [rdW, MachineState.getMem, hm9, hm8] at this ⊢
            exact this
          rw [this, hw_val]
        · rw [hmem_step.rdW_eq (by omega) (by omega)]; exact hdone t (by omega))
      (fun t ht1 ht2 => by
        rw [hmem_step.rdW_eq (by omega) (by rcases hal with rfl | h | h <;> omega)]
        exact hsrc_eq t (by omega) ht2)
      (Or.inr (by simp))
    refine ⟨sf, (hr_body.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r hr => (hregf r hr).trans (hkeep r hr), hx5f, hx6f,
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hdonef⟩

private theorem bisx_pad_loop {regions : MemoryRegions} {dst Ld ret : Nat} {padW : BitVec 64}
    (hdst : BufOk regions dst Ld true) (hLd : Ld < 2 ^ 60) (_hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (s : State),
      i + rem = Ld →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bisx_pad) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x6 = padW →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x13 = BitVec.ofNat 64 Ld →
      ∃ sf : State, GuardedRunsLe regions s sf (6 * rem + 1) (6 * rem + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bisx_d) ∧
        (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf (dst + 8 * i) (dst + 8 * Ld) ∧
        (∀ t, i ≤ t → t < Ld → rdW sf (dst + 8 * t) = padW) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hi hpc hra hx5 hx6 hx10 hx13
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 785) (target := 791) (by omega) hpc dec_785
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx5, hx13, bv64_bge_true_of_ge (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s.setPC) (pc_branch_fwd (idx := 785) (off := 24) (target := 791) (by decide) (by omega)))
    exact ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega),
      hpc1, fun r _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, fun t ht1 ht2 => by omega⟩
  | succ rem ih =>
    intro i s hi hpc hra hx5 hx6 hx10 hx13
    have hiLd : i < Ld := by omega
    have hdst_w := hdst.word hiLd
    have hdst_lt := hdst.lt_pow64
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 785) (target := 786) (by omega) hpc dec_785
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, bv64_bge_false_of_lt hiLd (by omega), hpc, pc_add4]; rfl)
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1)
      (idx := 786) (rd := .x7) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_786 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2)
      (idx := 787) (rd := .x28) (val := BitVec.ofNat 64 (dst + 8 * i)) (by omega) hpc2 dec_787 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10), hx7_2, bv64_add]) (by decide)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
      (idx := 788) (addr := dst + 8 * i) (by omega) hpc3 dec_788
      (by rw [hx28_3, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (off := 0) (by decide), add_zero])
      hdst_w.1 hdst_w.2.1 hdst_w.2.2
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4)
      (idx := 789) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc4 dec_789 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))),
          bv64_add_one (by omega)]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (regions := regions) (s := s5)
      (idx := 790) (target := 785) (by omega) hpc5 dec_790
      (pc_jal_bwd (idx := 790) (off := 2097132) (target := 785) (by decide) (by decide) (by omega) (by omega))
    have hx6_3 : s3.getReg .x6 = padW := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6))
    have hmem_step : MemOnlyIn s s6 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a halt hlo => by
      have h4 := hfr4 a halt (by omega)
      simp only [rdW, MachineState.getMem, hm6, hm5, hm3, hm2, hm1] at h4 ⊢
      exact h4
    have hkeep : ∀ r, IsNotLeafTemp r → s6.getReg r = s.getReg r := fun r hr =>
      (hr6 r).trans ((hr5 r hr.1).trans ((hr4 r).trans ((hr3 r hr.2.2.2.1).trans ((hr2 r hr.2.2.1).trans (hr1 r)))))
    have hr_body := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hpadf⟩ := ih (i + 1) s6 (by omega) hpc6
      ((hkeep .x1 (by decide)).trans hra) ((hr6 .x5).trans hx5_5)
      ((hr6 .x6).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3)))
      ((hkeep .x10 (by decide)).trans hx10) ((hkeep .x13 (by decide)).trans hx13)
    refine ⟨sf, (hr_body.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r hr => (hregf r hr).trans (hkeep r hr),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl),
      fun t ht1 ht2 => by
        by_cases hti : t = i
        · subst hti
          rw [hmemf.rdW_eq (by omega) (by omega)]
          have : rdW s6 (dst + 8 * t) = s3.getReg .x6 := by
            have := hwr4
            simp only [rdW, MachineState.getMem, hm6, hm5] at this ⊢
            exact this
          rw [this, hx6_3]
        · exact hpadf t (by omega) ht2⟩

/-- Full verified `bi_sext` (773..791): exact copy, sign-extension (`Ls ≤ Ld`), or truncation (`Ld < Ls`). -/
theorem run_bi_sext {regions : MemoryRegions} {s : State} {dst src Ls Ld ret : Nat}
    (hdst : BufOk regions dst Ld true) (hsrc : BufOk regions src Ls false)
    (hal : dst = src ∨ dst + 8 * Ld ≤ src ∨ src + 8 * Ls ≤ dst)
    (hLs0 : 0 < Ls) (hLd0 : 0 < Ld) (hLs : Ls < 2 ^ 60) (hLd : Ld < 2 ^ 60)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_sext))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 Ls)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 Ld) :
    ∃ sf : State, GuardedRunsLe regions s sf (7 + 9 * max Ls Ld) (7 + 9 * max Ls Ld) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 8 * Ld) ∧
      (∀ t < min Ls Ld, rdW sf (dst + 8 * t) = rdW s (src + 8 * t)) ∧
      (Ls ≤ Ld → getS sf dst Ld = getS s src Ls) ∧
      (Ld < Ls → -(2 ^ (64 * Ld - 1) : Int) ≤ getS s src Ls → getS s src Ls < 2 ^ (64 * Ld - 1) →
        getS sf dst Ld = getS s src Ls) := by
  -- 773: ADDI x5, x0, 0
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s)
    (idx := 773) (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpc dec_773 rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  -- 774: ADDI x6, x0, 0
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1)
    (idx := 774) (rd := .x6) (val := 0#64) (by omega) hpc1 dec_774 rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hkeep2 : ∀ r, IsNotLeafTemp r → s2.getReg r = s.getReg r := fun r hr =>
    (hr2 r hr.2.1).trans (hr1 r hr.1)
  obtain ⟨s3, r3, hpc3, hreg3, hx5_3, hx6_3, hmem3, hcp3⟩ :=
    bisx_cp_loop hdst hsrc hal hLs hLd hret (min Ls Ld) 0 s s2 0#64 (by omega) hpc2
      ((hkeep2 .x1 (by decide)).trans hra) ((hr2 .x5 (by decide)).trans hx5_1) hx6_2
      ((hkeep2 .x10 (by decide)).trans hx10) ((hkeep2 .x11 (by decide)).trans hx11)
      ((hkeep2 .x12 (by decide)).trans hx12) ((hkeep2 .x13 (by decide)).trans hx13)
      (fun t ht => by omega) (fun t _ _ => by simp [rdW, MachineState.getMem, hm2, hm1]) (Or.inl rfl)
  have hmem3_full : MemOnlyIn s s3 dst (dst + 8 * min Ls Ld) :=
    (MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _).trans (by simpa using hmem3)
  by_cases hle : Ls ≤ Ld
  · simp only [hle, ite_true] at hpc3
    have hmin : min Ls Ld = Ls := Nat.min_eq_left hle
    have hx6_val : s3.getReg .x6 = rdW s (src + 8 * (Ls - 1)) := by
      rcases hx6_3 with h0 | hval
      · omega
      · rwa [hmin] at hval
    -- 784: SRAI x6, x6, 63
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3)
      (idx := 784) (rd := .x6) (val := (rdW s (src + 8 * (Ls - 1))).sshiftRight 63) (by omega) hpc3 dec_784 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx6_val]; rfl) (by decide)
    obtain ⟨s5, r5, hpc5, hreg5, hmem5, hpad5⟩ :=
      bisx_pad_loop hdst hLd hret (Ld - Ls) Ls s4 (by omega) hpc4
        ((hr4 .x1 (by decide)).trans ((hreg3 .x1 (by decide)).trans ((hkeep2 .x1 (by decide)).trans hra)))
        ((hr4 .x5 (by decide)).trans (by rwa [hmin] at hx5_3))
        hx6_4
        ((hr4 .x10 (by decide)).trans ((hreg3 .x10 (by decide)).trans ((hkeep2 .x10 (by decide)).trans hx10)))
        ((hr4 .x13 (by decide)).trans ((hreg3 .x13 (by decide)).trans ((hkeep2 .x13 (by decide)).trans hx13)))
    -- 791: RET
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s5)
      (idx := 791) (target := ret) (by omega) hpc5 dec_791
      ((hreg5 .x1 (by decide)).trans ((hr4 .x1 (by decide)).trans ((hreg3 .x1 (by decide)).trans ((hkeep2 .x1 (by decide)).trans hra)))) hret
    have hmem_all : MemOnlyIn s sf dst (dst + 8 * Ld) :=
      ((hmem3_full.mono le_rfl (by omega)).trans (MemOnlyIn.of_mem_eq hm4 _ _)).trans
        ((hmem5.mono (by omega) le_rfl).trans (MemOnlyIn.of_mem_eq hmf _ _))
    have hcp_f : ∀ t < Ls, rdW sf (dst + 8 * t) = rdW s (src + 8 * t) := fun t ht => by
      have hdst_lt := hdst.lt_pow64
      have h1 : rdW sf (dst + 8 * t) = rdW s5 (dst + 8 * t) := by simp [rdW, MachineState.getMem, hmf]
      rw [h1, hmem5.rdW_eq (by omega) (by omega)]
      have h2 : rdW s4 (dst + 8 * t) = rdW s3 (dst + 8 * t) := by simp [rdW, MachineState.getMem, hm4]
      rw [h2]; exact hcp3 t (by omega)
    have hpad_f : ∀ t, Ls ≤ t → t < Ld → rdW sf (dst + 8 * t) = (rdW s (src + 8 * (Ls - 1))).sshiftRight 63 := fun t ht1 ht2 => by
      have h1 : rdW sf (dst + 8 * t) = rdW s5 (dst + 8 * t) := by simp [rdW, MachineState.getMem, hmf]
      rw [h1]; exact hpad5 t ht1 ht2
    have hrun := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo r5).thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, hrun.mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hrf r).trans ((hreg5 r hr).trans ((hr4 r hr.2.1).trans ((hreg3 r hr).trans (hkeep2 r hr)))),
      hmem_all, fun t ht => hcp_f t (by omega),
      fun _ => getS_sext_eq hLs0 hle hcp_f hpad_f, fun hlt _ _ => by omega⟩
  · simp only [hle, ite_false] at hpc3
    have hmin : min Ls Ld = Ld := Nat.min_eq_right (by omega)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s3)
      (idx := 791) (target := ret) (by omega) hpc3 dec_791
      ((hreg3 .x1 (by decide)).trans ((hkeep2 .x1 (by decide)).trans hra)) hret
    have hmem_all : MemOnlyIn s sf dst (dst + 8 * Ld) :=
      (hmem3_full.mono le_rfl (by omega)).trans (MemOnlyIn.of_mem_eq hmf _ _)
    have hcp_f : ∀ t < Ld, rdW sf (dst + 8 * t) = rdW s (src + 8 * t) := fun t ht => by
      have h1 : rdW sf (dst + 8 * t) = rdW s3 (dst + 8 * t) := by simp [rdW, MachineState.getMem, hmf]
      rw [h1]; exact hcp3 t (by omega)
    have hrun := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, hrun.mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hrf r).trans ((hreg3 r hr).trans (hkeep2 r hr)),
      hmem_all, fun t ht => hcp_f t (by omega),
      fun h => by omega,
      fun hlt hlo hhi => getS_trunc_eq hLd0 (by omega) hcp_f hlo hhi⟩

-- =====================================================================
-- 4. Global `s`-register invariant (`FPRegs`) & 1-line ALU/Branch step helpers
-- =====================================================================

/-- Global callee-saved register assignment invariant across `fp_gram_dot`, `fp_chol_row`, `fplll_run`. -/
structure FPRegs {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (s : State) : Prop where
  hx8  : s.getReg .x8  = BitVec.ofNat 64 k
  hx9  : s.getReg .x9  = BitVec.ofNat 64 FP_L_W
  hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W)
  hx19 : s.getReg .x19 = BitVec.ofNat 64 lay.bBase
  hx20 : s.getReg .x20 = BitVec.ofNat 64 lay.btmpBase
  hx21 : s.getReg .x21 = BitVec.ofNat 64 lay.sb
  hx22 : s.getReg .x22 = BitVec.ofNat 64 lay.tb
  hx23 : s.getReg .x23 = BitVec.ofNat 64 lay.dBase
  hx24 : s.getReg .x24 = BitVec.ofNat 64 lay.rBase
  hx25 : s.getReg .x25 = BitVec.ofNat 64 lay.muRowBase
  hx26 : s.getReg .x26 = BitVec.ofNat 64 lay.muBase
  hx27 : s.getReg .x27 = BitVec.ofNat 64 lay.bStride

/-- The 12 callee-saved `s`-registers used by `FPRegs` (excludes `.x1` so `JAL` callers can use it). -/
def IsSReg (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨
  r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27

theorem FPRegs.of_sregs {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (hreg : ∀ r, IsSReg r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  { hx8  := (hreg .x8  (by simp [IsSReg])).trans hr.hx8
    hx9  := (hreg .x9  (by simp [IsSReg])).trans hr.hx9
    hx18 := (hreg .x18 (by simp [IsSReg])).trans hr.hx18
    hx19 := (hreg .x19 (by simp [IsSReg])).trans hr.hx19
    hx20 := (hreg .x20 (by simp [IsSReg])).trans hr.hx20
    hx21 := (hreg .x21 (by simp [IsSReg])).trans hr.hx21
    hx22 := (hreg .x22 (by simp [IsSReg])).trans hr.hx22
    hx23 := (hreg .x23 (by simp [IsSReg])).trans hr.hx23
    hx24 := (hreg .x24 (by simp [IsSReg])).trans hr.hx24
    hx25 := (hreg .x25 (by simp [IsSReg])).trans hr.hx25
    hx26 := (hreg .x26 (by simp [IsSReg])).trans hr.hx26
    hx27 := (hreg .x27 (by simp [IsSReg])).trans hr.hx27 }

theorem rdW_of_mem_eq {s s' : State} (h : s'.mem = s.mem) (a : Nat) :
    rdW s' a = rdW s a := by
  simp [rdW, MachineState.getMem, h]

theorem getS_of_mem_eq {s s' : State} (h : s'.mem = s.mem) (ptr L : Nat) :
    getS s' ptr L = getS s ptr L :=
  getS_congr fun _ _ => rdW_of_mem_eq h _

theorem MemExcept.of_memOnlyIn_range {s s' : State} {lo hi : Nat}
    (h : MemOnlyIn s s' lo hi) : MemExcept s s' (fun a => InRange a lo hi) :=
  MemExcept.of_memOnlyIn h fun _ h1 h2 => ⟨h1, h2⟩

theorem FPRegs.of_calleeSaved {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (hreg : ∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  { hx8  := (hreg .x8  (by simp [IsCalleeSaved])).trans hr.hx8
    hx9  := (hreg .x9  (by simp [IsCalleeSaved])).trans hr.hx9
    hx18 := (hreg .x18 (by simp [IsCalleeSaved])).trans hr.hx18
    hx19 := (hreg .x19 (by simp [IsCalleeSaved])).trans hr.hx19
    hx20 := (hreg .x20 (by simp [IsCalleeSaved])).trans hr.hx20
    hx21 := (hreg .x21 (by simp [IsCalleeSaved])).trans hr.hx21
    hx22 := (hreg .x22 (by simp [IsCalleeSaved])).trans hr.hx22
    hx23 := (hreg .x23 (by simp [IsCalleeSaved])).trans hr.hx23
    hx24 := (hreg .x24 (by simp [IsCalleeSaved])).trans hr.hx24
    hx25 := (hreg .x25 (by simp [IsCalleeSaved])).trans hr.hx25
    hx26 := (hreg .x26 (by simp [IsCalleeSaved])).trans hr.hx26
    hx27 := (hreg .x27 (by simp [IsCalleeSaved])).trans hr.hx27 }

theorem FPRegs.of_leaf {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (hreg : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  { hx8  := (hreg .x8  (by decide)).trans hr.hx8
    hx9  := (hreg .x9  (by decide)).trans hr.hx9
    hx18 := (hreg .x18 (by decide)).trans hr.hx18
    hx19 := (hreg .x19 (by decide)).trans hr.hx19
    hx20 := (hreg .x20 (by decide)).trans hr.hx20
    hx21 := (hreg .x21 (by decide)).trans hr.hx21
    hx22 := (hreg .x22 (by decide)).trans hr.hx22
    hx23 := (hreg .x23 (by decide)).trans hr.hx23
    hx24 := (hreg .x24 (by decide)).trans hr.hx24
    hx25 := (hreg .x25 (by decide)).trans hr.hx25
    hx26 := (hreg .x26 (by decide)).trans hr.hx26
    hx27 := (hreg .x27 (by decide)).trans hr.hx27 }

/-- Fast 1-line ALU wrappers (eliminates repeated `simp` overhead across 600 straight-line instructions). -/
theorem step_li_nat_ex {regions : MemoryRegions} {s : State} {idx rd_nat : Nat} {rd : Reg} {imm : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd .x0 imm)))
    (hrd : rd ≠ .x0) (himm : imm = BitVec.ofNat 12 rd_nat) (hlt : rd_nat < 2048) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 rd_nat ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 rd_nat)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, himm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, bv64_add_sext12_nat hlt, zero_add]) hrd
  simpa only [instructionCycles] using h

theorem step_addi_nat_ex {regions : MemoryRegions} {s : State} {idx a off : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrd : rd ≠ .x0)
    (himm : imm = BitVec.ofNat 12 off) (hlt : off < 2048) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a + off) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (a + off))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, himm, bv64_add_sext12_nat hlt]) hrd
  simpa only [instructionCycles] using h

theorem step_addi_neg1_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 (4095 : BitVec 12))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha1 : 0 < a) (halt : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a - 1) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (a - 1))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, bv64_sub_one ha1 halt]) hrd
  simpa only [instructionCycles] using h

theorem step_add_nat_ex {regions : MemoryRegions} {s : State} {idx a b : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrs2 : s.getReg rs2 = BitVec.ofNat 64 b) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a + b) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (a + b))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2, bv64_add]) hrd
  simpa only [instructionCycles] using h

theorem step_sub_nat_ex {regions : MemoryRegions} {s : State} {idx a b : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrs2 : s.getReg rs2 = BitVec.ofNat 64 b)
    (hba : b ≤ a) (halt : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a - b) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsub : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv64_toNat_eq halt, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    omega
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (a - b))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2, hsub]) hrd
  simpa only [instructionCycles] using h

theorem step_mul_nat_ex {regions : MemoryRegions} {s : State} {idx a b : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrs2 : s.getReg rs2 = BitVec.ofNat 64 b) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 2 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a * b) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hmul : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (a * b))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2, hmul]) hrd
  simpa only [instructionCycles] using h

theorem step_slli3_nat_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (3 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 61) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (8 * a) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (8 * a))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, slli3_eq_mul8 ha]) hrd
  simpa only [instructionCycles] using h

theorem step_slli1_nat_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (1 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 63) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (2 * a) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsh : BitVec.ofNat 64 a <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * a) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (2 * a))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hsh]) hrd
  simpa only [instructionCycles] using h

theorem step_srli1_nat_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 (1 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a / 2) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsh : BitVec.ofNat 64 a >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (a / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show a / 2 < 2 ^ 64 by omega)]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (a / 2))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hsh]) hrd
  simpa only [instructionCycles] using h

theorem step_slli5_nat_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (5 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 59) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (32 * a) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsh : BitVec.ofNat 64 a <<< (5 : BitVec 6).toNat = BitVec.ofNat 64 (32 * a) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (5 : BitVec 6).toNat = 5 by decide, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (32 * a))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hsh]) hrd
  simpa only [instructionCycles] using h

theorem step_slli16_nat_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (16 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 48) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a * 2 ^ 16) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsh : BitVec.ofNat 64 a <<< (16 : BitVec 6).toNat = BitVec.ofNat 64 (a * 2 ^ 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (16 : BitVec 6).toNat = 16 by decide, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (a * 2 ^ 16))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hsh]) hrd
  simpa only [instructionCycles] using h

end HermiteSVP.Gen
