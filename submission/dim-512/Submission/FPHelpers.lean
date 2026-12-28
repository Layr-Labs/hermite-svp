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

/-- Complete non-overlapping scratch/IO layout for Fixed-Point Cholesky LLL. -/
structure FPLayout (regions : MemoryRegions) (k inL outL : Nat) where
  inBase : Nat
  outBase : Nat
  sb : Nat
  hk1 : 1 ≤ k
  hkN : k ≤ FP_N
  hinL1 : 1 ≤ inL
  hinLB : inL ≤ FP_L_B
  houtL1 : 1 ≤ outL
  houtL_lt : outL < 2 ^ 30
  hin_ok : BufOk regions (inBase + 8) (k * k * inL) false
  hout_ok : BufOk regions outBase (k * outL) true
  hsb_ok : BufOk regions sb (32 + 21 * FP_L_W + k * k * FP_L_B +
    3 * k * FP_L_W) true
  hsb_lt : sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B +
    3 * k * FP_L_W) < 2 ^ 64
  hmu_ok : BufOk regions inBase ((k - 1) * (k - 2) / 2 * FP_L_MU) true
  hsb_eq : sb = inBase + 8 * (((FP_N - 1) * (FP_N - 2) / 2) * FP_L_MU)
  hin_sb : inBase + 8 + 8 * (k * k * inL) ≤ sb
  hout_sb : outBase + 8 * (k * outL) ≤ sb
  hin_out : inBase + 8 + 8 * (k * k * inL) ≤ outBase

namespace FPLayout

variable {regions : MemoryRegions} {k inL outL : Nat} (lay : FPLayout regions k inL outL)

def tb : Nat := lay.sb + 256
def slot (idx : Nat) : Nat := lay.tb + idx * (8 * FP_L_W)
def bBase : Nat := lay.tb + 21 * (8 * FP_L_W)
def bStride (_ : FPLayout regions k inL outL) : Nat := 8 * FP_L_B * k
def btmpBase : Nat := lay.bBase + k * lay.bStride
def rBase : Nat := lay.btmpBase
def dBase : Nat := lay.btmpBase + k * (8 * FP_L_W)
def muRowBase : Nat := lay.dBase + k * (8 * FP_L_W)
def muBase : Nat := lay.muRowBase + k * (8 * FP_L_W)
def muLo : Nat := lay.inBase
def sbEnd : Nat := lay.muBase

def bAddr (r c : Nat) : Nat := lay.bBase + r * lay.bStride + c * (8 * FP_L_B)
def btmpAddr (c : Nat) : Nat := lay.btmpBase + c * (8 * FP_L_BTMP)
def dAddr (j : Nat) : Nat := lay.dBase + j * (8 * FP_L_W)
def rAddr (j : Nat) : Nat := lay.rBase + j * (8 * FP_L_W)
def muRowAddr (j : Nat) : Nat := lay.muRowBase + j * (8 * FP_L_W)
def muTriIdx (_ : FPLayout regions k inL outL) (a b : Nat) : Nat := a * (a - 1) / 2 + b
def muAddr (a b : Nat) : Nat := lay.muLo + lay.muTriIdx a b * (8 * FP_L_MU)

theorem sbEnd_eq : lay.sbEnd = lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B +
    3 * k * FP_L_W) := by
  simp only [sbEnd, muBase, muRowBase, rBase, dBase, btmpBase, bBase, bStride, tb]
  ring

theorem sbEnd_lt_pow64 : lay.sbEnd < 2 ^ 64 := by
  rw [lay.sbEnd_eq]; exact lay.hsb_lt

theorem sb_lt_pow64 : lay.sb + 256 < 2 ^ 64 := by
  have h := lay.hsb_lt
  have hge : 32 ≤ 32 + 21 * FP_L_W + k * k * FP_L_B + 3 * k * FP_L_W := by omega
  omega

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
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (r * k + c) * FP_L_B) (n := FP_L_B) (by
    have h1 : (r * k + c + 1) * FP_L_B ≤ (k * k) * FP_L_B := Nat.mul_le_mul_right _ hrc
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (r * k + c) * FP_L_B) = lay.bAddr r c := by
    simp only [bAddr, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem btmpAddr_ok {c : Nat} (hc : c < k) :
    BufOk regions (lay.btmpAddr c) FP_L_BTMP true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * k * FP_L_B + c * FP_L_BTMP) (n := FP_L_BTMP) (by
    have hc1 : c + 1 ≤ k := by omega
    have h1 : (c + 1) * FP_L_BTMP ≤ k * FP_L_BTMP := Nat.mul_le_mul_right _ hc1
    have h2 : k * FP_L_BTMP ≤ k * FP_L_W := Nat.mul_le_mul_left _ (by unfold FP_L_BTMP FP_L_W; decide)
    have h3 : k * FP_L_W ≤ 3 * k * FP_L_W := by
      have := Nat.le_mul_of_pos_left (k * FP_L_W) (by decide : 0 < 3)
      simpa [mul_assoc] using this
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + c * FP_L_BTMP) = lay.btmpAddr c := by
    simp only [btmpAddr, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem dAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.dAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_W + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    have h3 : 3 * k * FP_L_W = k * FP_L_W + k * FP_L_W + k * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_W + j * FP_L_W) = lay.dAddr j := by
    simp only [dAddr, dBase, rBase, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem rAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.rAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * k * FP_L_B + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    have h3 : 3 * k * FP_L_W = k * FP_L_W + k * FP_L_W + k * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + j * FP_L_W) = lay.rAddr j := by
    simp only [rAddr, rBase, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem muRowAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.muRowAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * k * FP_L_B + 2 * k * FP_L_W + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    have h2 : 2 * k * FP_L_W = k * FP_L_W + k * FP_L_W := by ring
    have h3 : 3 * k * FP_L_W = k * FP_L_W + k * FP_L_W + k * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + 2 * k * FP_L_W + j * FP_L_W) = lay.muRowAddr j := by
    simp only [muRowAddr, muRowBase, dBase, rBase, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem muTriIdx_lt {a b : Nat} (ha : a + 1 < k) (hb : b < a) :
    lay.muTriIdx a b < (k - 1) * (k - 2) / 2 := by
  unfold muTriIdx
  have h1 : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
    have hprod : (a + 1) * a = a * (a - 1) + 2 * a := by
      cases a with
      | zero => omega
      | succ n => simp; ring
    rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
  have h2 : (a + 1) * a / 2 ≤ (k - 1) * (k - 2) / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem muAddr_ok {a b : Nat} (ha : a + 1 < k) (hb : b < a) :
    BufOk regions (lay.muAddr a b) FP_L_MU true := by
  have hidx := lay.muTriIdx_lt ha hb
  have h := lay.hmu_ok.sub (off := lay.muTriIdx a b * FP_L_MU) (n := FP_L_MU) (by
    have h1 : (lay.muTriIdx a b + 1) * FP_L_MU ≤ ((k - 1) * (k - 2) / 2) * FP_L_MU := Nat.mul_le_mul_right _ hidx
    rw [Nat.add_mul, one_mul] at h1; exact h1)
  have haddr : lay.inBase + 8 * (lay.muTriIdx a b * FP_L_MU) = lay.muAddr a b := by
    simp only [muAddr, muLo]; ring
  rwa [haddr] at h

theorem muAddr_le_sb {a b : Nat} (ha : a + 1 < k) (hb : b ≤ a) :
    lay.muAddr a b ≤ lay.sb := by
  have htri_le : (k - 1) * (k - 2) / 2 ≤ (FP_N - 1) * (FP_N - 2) / 2 := by
    have h1 : k - 1 ≤ FP_N - 1 := by have := lay.hkN; omega
    have h2 : k - 2 ≤ FP_N - 2 := by have := lay.hkN; omega
    exact Nat.div_le_div_right (Nat.mul_le_mul h1 h2)
  have hidx : lay.muTriIdx a b ≤ (k - 1) * (k - 2) / 2 := by
    unfold muTriIdx
    have hstep : a * (a - 1) / 2 + b ≤ a * (a - 1) / 2 + a := by omega
    have haeq : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
      have hprod : (a + 1) * a = a * (a - 1) + 2 * a := by
        cases a with | zero => omega | succ n => simp; ring
      rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
    have hle : (a + 1) * a ≤ (k - 1) * (k - 2) := by
      have h1 : a + 1 ≤ k - 1 := by omega
      have h2 : a ≤ k - 2 := by omega
      exact Nat.mul_le_mul h1 h2
    have h2 : (a + 1) * a / 2 ≤ (k - 1) * (k - 2) / 2 := Nat.div_le_div_right hle
    omega
  have hx : lay.muTriIdx a b * FP_L_MU ≤ ((FP_N - 1) * (FP_N - 2) / 2) * FP_L_MU :=
    le_trans (Nat.mul_le_mul_right FP_L_MU hidx) (Nat.mul_le_mul_right FP_L_MU htri_le)
  have hsb := lay.hsb_eq
  rw [hsb]
  have heq : lay.muAddr a b = lay.inBase + 8 * (lay.muTriIdx a b * FP_L_MU) := by
    simp only [muAddr, muLo]; ring
  rw [heq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 hx) _

theorem muAddr_hi {a b : Nat} (ha : a + 1 < k) (hb : b < a) :
    lay.muAddr a b + 8 * FP_L_MU ≤ lay.sb := by
  have hidx := lay.muTriIdx_lt ha hb
  have hkN := lay.hkN
  have htri_le : (k - 1) * (k - 2) / 2 ≤ (FP_N - 1) * (FP_N - 2) / 2 := by
    have h1 : k - 1 ≤ FP_N - 1 := by omega
    have h2 : k - 2 ≤ FP_N - 2 := by omega
    exact Nat.div_le_div_right (Nat.mul_le_mul h1 h2)
  have hx : (lay.muTriIdx a b + 1) * FP_L_MU ≤ ((FP_N - 1) * (FP_N - 2) / 2) * FP_L_MU := by
    have h1 : lay.muTriIdx a b + 1 ≤ (k - 1) * (k - 2) / 2 := by omega
    exact le_trans (Nat.mul_le_mul_right FP_L_MU h1) (Nat.mul_le_mul_right FP_L_MU htri_le)
  have hsb := lay.hsb_eq
  rw [hsb]
  have heq : lay.muAddr a b + 8 * FP_L_MU =
      lay.inBase + 8 * ((lay.muTriIdx a b + 1) * FP_L_MU) := by
    simp only [muAddr, muLo]; ring
  rw [heq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 hx) _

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
  hx26 : s.getReg .x26 = BitVec.ofNat 64 lay.muLo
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

-- =====================================================================
-- 4a. 1-bit shifted MU storage helpers (`mu_load_shl1` 57..76, `mu_store_shr1` 77..89)
-- =====================================================================

/-- Cycle bound for `mu_load_shl1` (57..76): sign-extend `Ls` limbs to `Ld` limbs and double. -/
def cyMuLoadShl1 (Ls Ld : Nat) : Nat := 5 + 5 * Ls + 5 * Ld

/-- Cycle bound for `mu_store_shr1` (77..89): floor a 27-limb signed value to `Ld` limbs. -/
def cyMuStoreShr1 (Ld : Nat) : Nat := 11 * Ld + 2

private theorem bv64_shl1_toNat' (w : BitVec 64) :
    (w <<< (1 : BitVec 6).toNat).toNat = (w.toNat % 2 ^ 63) * 2 := by
  rw [BitVec.toNat_shiftLeft, show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := by decide
  rw [h64, Nat.mul_mod_mul_right]

private theorem bv64_shr63_toNat' (w : BitVec 64) :
    (w >>> (63 : BitVec 6).toNat).toNat = w.toNat / 2 ^ 63 := by
  rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 by decide,
    Nat.shiftRight_eq_div_pow]

private theorem bv64_shl63_toNat' (w : BitVec 64) :
    (w <<< (63 : BitVec 6).toNat).toNat = (w.toNat % 2) * 2 ^ 63 := by
  rw [BitVec.toNat_shiftLeft, show (63 : BitVec 6).toNat = 63 by decide, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  rw [h64, Nat.mul_mod_mul_right]

private theorem bv64_eq_ofNat_toNat (w : BitVec 64) : w = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]

private theorem two_mul_div_add_mod (x : Nat) : 2 * (x / 2) + x % 2 = x := by
  have h := Nat.div_add_mod x 2
  omega

private theorem mul2_shl1_id (x : Nat) :
    2 * x = (x % 2 ^ 63) * 2 + (x / 2 ^ 63) * 2 ^ 64 := by
  have hd : x / 2 ^ 63 * 2 ^ 63 + x % 2 ^ 63 = x := by
    have h := Nat.div_add_mod x (2 ^ 63)
    calc x / 2 ^ 63 * 2 ^ 63 + x % 2 ^ 63 = 2 ^ 63 * (x / 2 ^ 63) + x % 2 ^ 63 := by rw [Nat.mul_comm]
      _ = x := h
  have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := by norm_num
  rw [h64]
  calc 2 * x = 2 * (x / 2 ^ 63 * 2 ^ 63 + x % 2 ^ 63) := by rw [hd]
    _ = (x % 2 ^ 63) * 2 + (x / 2 ^ 63) * (2 ^ 63 * 2) := by ring

theorem step_slli1_mod_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (1 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 ((a % 2 ^ 63) * 2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hlt : (a % 2 ^ 63) * 2 < 2 ^ 64 := by
    have := Nat.mod_lt a (show 0 < 2 ^ 63 by decide); omega
  have hsh : BitVec.ofNat 64 a <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 ((a % 2 ^ 63) * 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_shl1_toNat', bv64_toNat_eq ha, bv64_toNat_eq hlt]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 ((a % 2 ^ 63) * 2))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hsh]) hrd
  simpa only [instructionCycles] using h

theorem step_srli63_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 (63 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a / 2 ^ 63) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hlt : a / 2 ^ 63 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self a (2 ^ 63)) ha
  have hsh : BitVec.ofNat 64 a >>> (63 : BitVec 6).toNat = BitVec.ofNat 64 (a / 2 ^ 63) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_shr63_toNat', bv64_toNat_eq ha, bv64_toNat_eq hlt]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a / 2 ^ 63))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hsh]) hrd
  simpa only [instructionCycles] using h

theorem step_slli63_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (63 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 ((a % 2) * 2 ^ 63) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hlt : (a % 2) * 2 ^ 63 < 2 ^ 64 := by
    have := Nat.mod_lt a (show 0 < 2 by decide); omega
  have hsh : BitVec.ofNat 64 a <<< (63 : BitVec 6).toNat = BitVec.ofNat 64 ((a % 2) * 2 ^ 63) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_shl63_toNat', bv64_toNat_eq ha, bv64_toNat_eq hlt]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 ((a % 2) * 2 ^ 63))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hsh]) hrd
  simpa only [instructionCycles] using h

theorem step_srai63_ex {regions : MemoryRegions} {s : State} {idx a : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRAI rd rs1 (63 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (if a < 2 ^ 63 then 0 else 2 ^ 64 - 1) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsh : (BitVec.ofNat 64 a).sshiftRight (63 : BitVec 6).toNat =
      BitVec.ofNat 64 (if a < 2 ^ 63 then 0 else 2 ^ 64 - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (BitVec.toNat (63 : BitVec 6)) = 63 by decide, bv64_srai63_val, bv64_toNat_eq ha,
      BitVec.toNat_ofNat]
    by_cases h : a < 2 ^ 63
    · simp only [h, if_true, Nat.zero_mod]
    · simp only [h, if_false]; exact (Nat.mod_eq_of_lt (by decide : 2 ^ 64 - 1 < 2 ^ 64)).symm
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (if a < 2 ^ 63 then 0 else 2 ^ 64 - 1))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hsh]) hrd
  simpa only [instructionCycles] using h

private theorem mu_shl1_blt_step {regions : MemoryRegions} {s : State} {i Ls : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 68))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (i + 1))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 Ls)
    (hi1 : i + 1 ≤ Ls) (hLs63 : Ls < 2 ^ 63) :
    ∃ sf : State, GuardedRunsLe regions s sf 1 1 ∧
      (∀ r, sf.getReg r = s.getReg r) ∧ sf.mem = s.mem ∧
      (i + 1 < Ls → sf.pc = BitVec.ofNat 64 (4096 + 4 * 59)) ∧
      (i + 1 = Ls → sf.pc = BitVec.ofNat 64 (4096 + 4 * 69)) := by
  by_cases hlt : i + 1 < Ls
  · obtain ⟨s', r', hpc', hm', hr'⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 68) (target := 59) (by omega) hpc dec_68
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5, hx12, bv64_bge_false_of_lt hlt (by omega)]
        simp only [ite_true, hpc]
        exact congrArg s.setPC (pc_branch_bwd (idx := 68) (off := 8156) (target := 59)
          (by decide) (by decide) (by omega) (by omega)))
    exact ⟨s', GuardedRunsLe.of_exact r', hr', hm', fun _ => hpc', fun heq => by omega⟩
  · have heq : i + 1 = Ls := by omega
    obtain ⟨s', r', hpc', hm', hr'⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 68) (target := 69) (by omega) hpc dec_68
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5, hx12, heq, bv64_bge_true_of_ge (le_refl Ls) hLs63]
        simp only [Bool.false_eq_true, ite_false, hpc]
        exact congrArg s.setPC (pc_add4 68))
    exact ⟨s', GuardedRunsLe.of_exact r', hr', hm', fun h => by omega, fun _ => hpc'⟩

private theorem mu_shl1_body {regions : MemoryRegions} {dst src Ls Ld : Nat}
    (hdst : BufOk regions dst Ld true) (hsrc : BufOk regions src Ls false)
    (hal : dst + 8 * Ld ≤ src ∨ src + 8 * Ls ≤ dst)
    (hLs0 : 0 < Ls) (hLsLd : Ls < Ld) (hLs60 : Ls < 2 ^ 60) (hLd60 : Ld < 2 ^ 60) :
    ∀ (i c : Nat) (s : State),
      i < Ls → c ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 59) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x6 = BitVec.ofNat 64 c →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 src →
      s.getReg .x12 = BitVec.ofNat 64 Ls →
      s.getReg .x13 = BitVec.ofNat 64 Ld →
      (getU s dst i : Int) + (c : Int) * (2 : Int) ^ (64 * i) = 2 * (getU s src i : Int) →
      ∃ sf : State, GuardedRunsLe regions s sf 10 10 ∧
        (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
        sf.getReg .x5 = BitVec.ofNat 64 (i + 1) ∧
        sf.getReg .x6 = BitVec.ofNat 64 ((rdW s (src + 8 * i)).toNat / 2 ^ 63) ∧
        sf.getReg .x10 = BitVec.ofNat 64 dst ∧
        sf.getReg .x11 = BitVec.ofNat 64 src ∧
        sf.getReg .x12 = BitVec.ofNat 64 Ls ∧
        sf.getReg .x13 = BitVec.ofNat 64 Ld ∧
        MemOnlyIn s sf (dst + 8 * i) (dst + 8 * (i + 1)) ∧
        (∀ t < Ls, rdW sf (src + 8 * t) = rdW s (src + 8 * t)) ∧
        (i + 1 < Ls → sf.pc = BitVec.ofNat 64 (4096 + 4 * 59)) ∧
        (i + 1 = Ls → sf.pc = BitVec.ofNat 64 (4096 + 4 * 69)) ∧
        (getU sf dst (i + 1) : Int) +
            (((rdW s (src + 8 * i)).toNat / 2 ^ 63 : Nat) : Int) * (2 : Int) ^ (64 * (i + 1))
          = 2 * (getU sf src (i + 1) : Int) := by
  intro i c s hi hc hpc hx5 hx6 hx10 hx11 hx12 hx13 hrel
  have hiLd : i < Ld := lt_trans hi hLsLd
  have hsrc_lt : src + 8 * Ls ≤ 2 ^ 64 := hsrc.lt_pow64
  have hdst_lt : dst + 8 * Ld ≤ 2 ^ 64 := hdst.lt_pow64
  obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_slli3_nat_ex (regions := regions) (s := s)
    (idx := 59) (rd := .x7) (rs1 := .x5) (by omega) hpc dec_59 hx5
    (by omega) (by decide)
  have hx7v : s1.getReg .x7 = BitVec.ofNat 64 (8 * i) := hx7_1
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_add_nat_ex (regions := regions) (s := s1)
    (idx := 60) (rd := .x28) (rs1 := .x11) (rs2 := .x7) (by omega) hpc1 dec_60
    ((hr1 .x11 (by decide)).trans hx11) hx7v (by decide)
  have hsrc_w := hsrc.word hi
  obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 61) (rd := .x29) (rs1 := .x28) (off := 0) (addr := src + 8 * i)
    (by omega) hpc2 dec_61
    (by rw [hx28_2, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
        bv64_add_sext12_nat (off := 0) (by decide), add_zero])
    hsrc_w.1 hsrc_w.2.1 hsrc_w.2.2 (by decide)
  have hm3_1 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx29v : s3.getReg .x29 = rdW s (src + 8 * i) := by
    rw [hx29_3]
    simp [rdW, MachineState.getMem, hm3, hm2, hm1]
  set a := (rdW s (src + 8 * i)).toNat
  obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_slli1_mod_ex (regions := regions) (s := s3)
    (idx := 62) (rd := .x30) (rs1 := .x29) (a := a) (by omega) hpc3 dec_62
    (hx29v.trans (bv64_eq_ofNat_toNat (rdW s (src + 8 * i)))) (rdW s (src + 8 * i)).isLt (by decide)
  have hx6_s4 : s4.getReg .x6 = BitVec.ofNat 64 c :=
    (hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans
      ((hr1 .x6 (by decide)).trans hx6)))
  obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (regions := regions) (s := s4)
    (idx := 63) (rd := .x30) (rs1 := .x30) (rs2 := .x6) (by omega) hpc4 dec_63
    hx30_4 hx6_s4 (by decide)
  have hx10_s5 : s5.getReg .x10 = BitVec.ofNat 64 dst :=
    (hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
      ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))))
  have hx7_s5 : s5.getReg .x7 = BitVec.ofNat 64 (8 * i) :=
    (hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans
      ((hr2 .x7 (by decide)).trans hx7v)))
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
    (idx := 64) (rd := .x28) (rs1 := .x10) (rs2 := .x7) (by omega) hpc5 dec_64
    hx10_s5 hx7_s5 (by decide)
  have hdst_w := hdst.word hiLd
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
    (idx := 65) (rs1 := .x28) (rs2 := .x30) (off := 0) (addr := dst + 8 * i)
    (by omega) hpc6 dec_65
    (by rw [hx28_6, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
        bv64_add_sext12_nat (off := 0) (by decide), add_zero])
    hdst_w.1 hdst_w.2.1 hdst_w.2.2
  have hx29_s7 : s7.getReg .x29 = rdW s (src + 8 * i) :=
    (hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans
      ((hr4 .x29 (by decide)).trans hx29v)))
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_srli63_ex (regions := regions) (s := s7)
    (idx := 66) (rd := .x6) (rs1 := .x29) (a := a) (by omega) hpc7 dec_66
    (hx29_s7.trans (bv64_eq_ofNat_toNat (rdW s (src + 8 * i)))) (rdW s (src + 8 * i)).isLt (by decide)
  have hx5_s8 : s8.getReg .x5 = BitVec.ofNat 64 i :=
    (hr8 .x5 (by decide)).trans ((hr7 .x5).trans ((hr6 .x5 (by decide)).trans
      ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans
        ((hr2 .x5 (by decide)).trans ((hr1 .x5 (by decide)).trans hx5)))))))
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_addi_nat_ex (regions := regions) (s := s8)
    (idx := 67) (rd := .x5) (rs1 := .x5) (off := 1) (by omega) hpc8 dec_67
    hx5_s8 (by decide) (by decide) (by decide)
  have hx12_s9 : s9.getReg .x12 = BitVec.ofNat 64 Ls :=
    (hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans ((hr7 .x12).trans
      ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans
        ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))))))))
  have hmem_s6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hx30_s6 : s6.getReg .x30 = BitVec.ofNat 64 ((a % 2 ^ 63) * 2 + c) :=
    (hr6 .x30 (by decide)).trans hx30_5
  have hword_s7 : s7.getReg .x30 = BitVec.ofNat 64 ((a % 2 ^ 63) * 2 + c) :=
    (hr7 .x30).trans hx30_s6
  have hy_lt : (a % 2 ^ 63) * 2 + c < 2 ^ 64 := by
    have ha := (rdW s (src + 8 * i)).isLt
    have h1 := Nat.mod_lt a (show 0 < 2 ^ 63 by decide)
    omega
  have hw7_val : rdW s7 (dst + 8 * i) = BitVec.ofNat 64 ((a % 2 ^ 63) * 2 + c) := by
    rw [hwr7]; exact hx30_s6
  -- disjointness of dst slot i from src limbs
  have hdisj_src : ∀ t < Ls, src + 8 * t ≠ dst + 8 * i := by
    intro t ht
    rcases hal with h | h <;> omega
  have hsrc_le64 : ∀ t < Ls, src + 8 * t < 2 ^ 64 := fun t ht => by omega
  have hsrc_pres : ∀ t < Ls, rdW s9 (src + 8 * t) = rdW s (src + 8 * t) := by
    intro t ht
    have h1 : rdW s9 (src + 8 * t) = rdW s7 (src + 8 * t) := by
      simp [rdW, MachineState.getMem, hm9, hm8]
    rw [h1, hfr7 (src + 8 * t) (hsrc_le64 t ht) (hdisj_src t ht)]
    simp [rdW, MachineState.getMem, hmem_s6_s]
  have hkeep9 : ∀ r, IsNotLeafTemp r → s9.getReg r = s.getReg r := by
    intro r hr
    have h9 : s9.getReg r = s8.getReg r := hr9 r hr.1
    have h8 : s8.getReg r = s7.getReg r := hr8 r hr.2.1
    have h7 : s7.getReg r = s6.getReg r := hr7 r
    have h6 : s6.getReg r = s5.getReg r := hr6 r hr.2.2.2.1
    have h5 : s5.getReg r = s4.getReg r := hr5 r hr.2.2.2.2.2.1
    have h4 : s4.getReg r = s3.getReg r := hr4 r hr.2.2.2.2.2.1
    have h3 : s3.getReg r = s2.getReg r := hr3 r hr.2.2.2.2.1
    have h2 : s2.getReg r = s1.getReg r := hr2 r hr.2.2.2.1
    have h1 : s1.getReg r = s.getReg r := hr1 r hr.2.2.1
    exact h9.trans (h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1)))))))
  have hx10_s9 : s9.getReg .x10 = BitVec.ofNat 64 dst := (hkeep9 .x10 (by decide)).trans hx10
  have hx11_s9 : s9.getReg .x11 = BitVec.ofNat 64 src := (hkeep9 .x11 (by decide)).trans hx11
  have hx13_s9 : s9.getReg .x13 = BitVec.ofNat 64 Ld := (hkeep9 .x13 (by decide)).trans hx13
  obtain ⟨s10, r10, hr10, hm10, hpc10_lt, hpc10_eq⟩ := mu_shl1_blt_step (regions := regions)
    (s := s9) (i := i) (Ls := Ls) hpc9 hx5_9 hx12_s9 (by omega) (by omega)
  have hrun : GuardedRunsLe regions s s10 10 10 := by
    have q2 := (GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)
    have q3 := q2.thenDo (GuardedRunsLe.of_exact r3)
    have q4 := q3.thenDo (GuardedRunsLe.of_exact r4)
    have q5 := q4.thenDo (GuardedRunsLe.of_exact r5)
    have q6 := q5.thenDo (GuardedRunsLe.of_exact r6)
    have q7 := q6.thenDo (GuardedRunsLe.of_exact r7)
    have q8 := q7.thenDo (GuardedRunsLe.of_exact r8)
    have q9 := q8.thenDo (GuardedRunsLe.of_exact r9)
    have q10 := q9.thenDo r10
    exact q10.mono (by omega) (by omega)
  have hkeep10 : ∀ r, IsNotLeafTemp r → s10.getReg r = s.getReg r := fun r hr =>
    (hr10 r).trans (hkeep9 r hr)
  have hx5_f : s10.getReg .x5 = BitVec.ofNat 64 (i + 1) :=
    (hr10 .x5).trans hx5_9
  have hx6_f : s10.getReg .x6 = BitVec.ofNat 64 (a / 2 ^ 63) :=
    (hr10 .x6).trans ((hr9 .x6 (by decide)).trans hx6_8)
  have hx10_f : s10.getReg .x10 = BitVec.ofNat 64 dst := (hr10 .x10).trans hx10_s9
  have hx11_f : s10.getReg .x11 = BitVec.ofNat 64 src := (hr10 .x11).trans hx11_s9
  have hx12_f : s10.getReg .x12 = BitVec.ofNat 64 Ls := (hr10 .x12).trans hx12_s9
  have hx13_f : s10.getReg .x13 = BitVec.ofNat 64 Ld := (hr10 .x13).trans hx13_s9
  have hmem10_s7 : s10.mem = s7.mem := hm10.trans (hm9.trans hm8)
  have hlocal : MemOnlyIn s s10 (dst + 8 * i) (dst + 8 * (i + 1)) := by
    intro aa ha hnot
    have hne : aa ≠ dst + 8 * i := by rcases hnot with h | h <;> omega
    have h1 : rdW s10 aa = rdW s7 aa := by simp [rdW, MachineState.getMem, hmem10_s7]
    rw [h1, hfr7 aa ha hne]
    simp [rdW, MachineState.getMem, hmem_s6_s]
  have hsrc_f : ∀ t < Ls, rdW s10 (src + 8 * t) = rdW s (src + 8 * t) := by
    intro t ht
    rw [show rdW s10 (src + 8 * t) = rdW s9 (src + 8 * t) from by
      simp [rdW, MachineState.getMem, hm10]]
    exact hsrc_pres t ht
  have hdst_i : getU s10 dst i = getU s dst i := by
    apply getU_congr
    intro t ht
    have hlt64 : dst + 8 * t < 2 ^ 64 := by omega
    have hne : dst + 8 * t ≠ dst + 8 * i := by omega
    have h1 : rdW s10 (dst + 8 * t) = rdW s7 (dst + 8 * t) := by
      simp [rdW, MachineState.getMem, hmem10_s7]
    rw [h1, hfr7 (dst + 8 * t) hlt64 hne]
    simp [rdW, MachineState.getMem, hmem_s6_s]
  have hdst_word : rdW s10 (dst + 8 * i) = BitVec.ofNat 64 ((a % 2 ^ 63) * 2 + c) := by
    rw [show rdW s10 (dst + 8 * i) = rdW s7 (dst + 8 * i) from by
      simp [rdW, MachineState.getMem, hmem10_s7]]
    exact hw7_val
  have hdst_succ : getU s10 dst (i + 1) = getU s10 dst i + ((a % 2 ^ 63) * 2 + c) * 2 ^ (64 * i) := by
    rw [getU_succ, hdst_word, bv64_toNat_eq hy_lt]
  have hsrc_i : getU s10 src i = getU s src i := by
    apply getU_congr; intro t ht; exact hsrc_f t (by omega)
  have hsrc_succ : getU s10 src (i + 1) = getU s src i + a * 2 ^ (64 * i) := by
    rw [getU_succ, hsrc_i]
    congr 1
    rw [show rdW s10 (src + 8 * i) = rdW s (src + 8 * i) from hsrc_f i hi]
  have hP : (2 : Int) ^ (64 * (i + 1)) = (2 : Int) ^ (64 * i) * (2 : Int) ^ 64 := by
    rw [show 64 * (i + 1) = 64 * i + 64 by ring, pow_add]
  have hxid : (2 : Int) * (a : Int) = ((a % 2 ^ 63 : Nat) : Int) * 2 +
      ((a / 2 ^ 63 : Nat) : Int) * (2 : Int) ^ 64 := by
    have h := congrArg (fun n : Nat => (n : Int)) (mul2_shl1_id a)
    push_cast at h
    simpa using h
  have hcast_dst : (getU s10 dst (i + 1) : Int) =
      (getU s dst i : Int) + (((a % 2 ^ 63) * 2 + c : Nat) : Int) * (2 : Int) ^ (64 * i) := by
    rw [hdst_succ, hdst_i]; push_cast; ring
  have hcast_src : (getU s10 src (i + 1) : Int) =
      (getU s src i : Int) + (a : Int) * (2 : Int) ^ (64 * i) := by
    rw [hsrc_succ]; push_cast; ring
  have hrel_f : (getU s10 dst (i + 1) : Int) +
      ((a / 2 ^ 63 : Nat) : Int) * (2 : Int) ^ (64 * (i + 1))
      = 2 * (getU s10 src (i + 1) : Int) := by
    rw [hcast_dst, hcast_src, hP]
    set P : Int := (2 : Int) ^ (64 * i)
    have hUd : (getU s dst i : Int) = 2 * (getU s src i : Int) - (c : Int) * P := by
      have hr := hrel; dsimp only [P]; linarith
    rw [hUd]
    have hcy : ((((a % 2 ^ 63) * 2 + c : Nat)) : Int) = ((a % 2 ^ 63 : Nat) : Int) * 2 + (c : Int) := by
      push_cast; rfl
    rw [hcy]
    have hcalc : (2 * (getU s src i : Int) - (c : Int) * P) +
        (((a % 2 ^ 63 : Nat) : Int) * 2 + (c : Int)) * P +
        ((a / 2 ^ 63 : Nat) : Int) * (P * (2 : Int) ^ 64)
        = 2 * (getU s src i : Int) + (2 * (a : Int)) * P := by
      have h1 : (((a % 2 ^ 63 : Nat) : Int) * 2 + (c : Int)) * P =
          ((a % 2 ^ 63 : Nat) : Int) * 2 * P + (c : Int) * P := by ring
      have h2 : ((a / 2 ^ 63 : Nat) : Int) * (P * (2 : Int) ^ 64) =
          ((a / 2 ^ 63 : Nat) : Int) * (2 : Int) ^ 64 * P := by ring
      have h3 : (2 * (a : Int)) * P =
          ((a % 2 ^ 63 : Nat) : Int) * 2 * P + ((a / 2 ^ 63 : Nat) : Int) * (2 : Int) ^ 64 * P := by
        rw [hxid]; ring
      rw [h1, h2, h3]; ring
    rw [hcalc]
    ring
  exact ⟨s10, hrun, hkeep10, hx5_f, hx6_f, hx10_f, hx11_f, hx12_f, hx13_f,
    hlocal, hsrc_f, hpc10_lt, hpc10_eq, hrel_f⟩
private theorem mu_shl1_l1_loop {regions : MemoryRegions} {dst src Ls Ld : Nat}
    (hdst : BufOk regions dst Ld true) (hsrc : BufOk regions src Ls false)
    (hal : dst + 8 * Ld ≤ src ∨ src + 8 * Ls ≤ dst)
    (hLs0 : 0 < Ls) (hLsLd : Ls < Ld) (hLs60 : Ls < 2 ^ 60) (hLd60 : Ld < 2 ^ 60) :
    ∀ (rem i c : Nat) (s : State),
      i + rem = Ls → 0 < rem → c ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 59) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x6 = BitVec.ofNat 64 c →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 src →
      s.getReg .x12 = BitVec.ofNat 64 Ls →
      s.getReg .x13 = BitVec.ofNat 64 Ld →
      (getU s dst i : Int) + (c : Int) * (2 : Int) ^ (64 * i) = 2 * (getU s src i : Int) →
      ∃ sf : State, GuardedRunsLe regions s sf (10 * rem) (10 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 69) ∧
        (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
        sf.getReg .x5 = BitVec.ofNat 64 Ls ∧
        sf.getReg .x6 = BitVec.ofNat 64 ((rdW sf (src + 8 * (Ls - 1))).toNat / 2 ^ 63) ∧
        sf.getReg .x10 = BitVec.ofNat 64 dst ∧
        sf.getReg .x11 = BitVec.ofNat 64 src ∧
        sf.getReg .x12 = BitVec.ofNat 64 Ls ∧
        sf.getReg .x13 = BitVec.ofNat 64 Ld ∧
        MemOnlyIn s sf dst (dst + 8 * Ls) ∧
        (∀ t < Ls, rdW sf (src + 8 * t) = rdW s (src + 8 * t)) ∧
        (getU sf dst Ls : Int) +
            (((rdW sf (src + 8 * (Ls - 1))).toNat / 2 ^ 63 : Nat) : Int) * (2 : Int) ^ (64 * Ls)
          = 2 * (getU sf src Ls : Int) := by
  have hLs63 : Ls < 2 ^ 63 := by omega
  intro rem
  induction rem with
  | zero => intro i c s _ hpos; omega
  | succ rem' ih =>
    intro i c s hsum hpos hc hpc hx5 hx6 hx10 hx11 hx12 hx13 hrel
    have hi : i < Ls := by omega
    obtain ⟨sb, rb, hkeepb, hx5b, hx6b, hx10b, hx11b, hx12b, hx13b, hlocb, hsrcb, hpclt, hpceq, hrelb⟩ :=
      mu_shl1_body hdst hsrc hal hLs0 hLsLd hLs60 hLd60 i c s hi hc hpc hx5 hx6 hx10 hx11 hx12 hx13 hrel
    by_cases hlast : i + 1 = Ls
    · have hrem0 : rem' = 0 := by omega
      subst hrem0
      have hpc69 : sb.pc = BitVec.ofNat 64 (4096 + 4 * 69) := hpceq hlast
      have hloc_f : MemOnlyIn s sb dst (dst + 8 * Ls) := by
        intro aa ha hnot
        have hnotb : aa < dst + 8 * i ∨ dst + 8 * (i + 1) ≤ aa := by
          rcases hnot with h | h <;> omega
        exact hlocb.rdW_eq ha hnotb
      have hL : Ls - 1 = i := by omega
      have hx6f : sb.getReg .x6 = BitVec.ofNat 64 ((rdW sb (src + 8 * (Ls - 1))).toNat / 2 ^ 63) := by
        rw [hL, hx6b]
        exact congrArg (fun w => BitVec.ofNat 64 (w.toNat / 2 ^ 63)) (hsrcb i hi).symm
      have hx5f : sb.getReg .x5 = BitVec.ofNat 64 Ls := by rw [hx5b, hlast]
      have hrelf : (getU sb dst Ls : Int) +
          (((rdW sb (src + 8 * (Ls - 1))).toNat / 2 ^ 63 : Nat) : Int) * (2 : Int) ^ (64 * Ls)
          = 2 * (getU sb src Ls : Int) := by
        rw [hL, hsrcb i hi]
        simpa [hlast] using hrelb
      exact ⟨sb, rb.mono (by omega) (by omega), hpc69, hkeepb, hx5f, hx6f,
        hx10b, hx11b, hx12b, hx13b, hloc_f, hsrcb, hrelf⟩
    · have hlt : i + 1 < Ls := by omega
      have hpcb : sb.pc = BitVec.ofNat 64 (4096 + 4 * 59) := hpclt hlt
      have hc' : (rdW s (src + 8 * i)).toNat / 2 ^ 63 ≤ 1 := by
        have h1 : (rdW s (src + 8 * i)).toNat < 2 ^ 64 := (rdW s (src + 8 * i)).isLt
        have h2 : (rdW s (src + 8 * i)).toNat / 2 ^ 63 < 2 := by
          apply Nat.div_lt_of_lt_mul
          rw [show 2 ^ 63 * 2 = 2 ^ 64 by norm_num]; exact h1
        omega
      obtain ⟨sf, rsf, hpcf, hkeepf, hx5f, hx6f, hx10f, hx11f, hx12f, hx13f, hlocf, hsrcf, hrelf⟩ :=
        ih (i + 1) ((rdW s (src + 8 * i)).toNat / 2 ^ 63) sb (by omega) (by omega) hc' hpcb
          hx5b hx6b hx10b hx11b hx12b hx13b hrelb
      have hrun : GuardedRunsLe regions s sf (10 * (rem' + 1)) (10 * (rem' + 1)) := by
        have h := rb.thenDo rsf
        exact h.mono (by ring_nf; omega) (by ring_nf; omega)
      have hkeep : ∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r := fun r hr =>
        (hkeepf r hr).trans (hkeepb r hr)
      have hmem : MemOnlyIn s sf dst (dst + 8 * Ls) := by
        intro aa ha hnot
        have hnotb : aa < dst + 8 * i ∨ dst + 8 * (i + 1) ≤ aa := by
          rcases hnot with h | h <;> omega
        exact (hlocf.rdW_eq ha hnot).trans (hlocb.rdW_eq ha hnotb)
      have hsrcf' : ∀ t < Ls, rdW sf (src + 8 * t) = rdW s (src + 8 * t) := fun t ht =>
        (hsrcf t ht).trans (hsrcb t ht)
      exact ⟨sf, hrun, hpcf, hkeep, hx5f, hx6f, hx10f, hx11f, hx12f, hx13f, hmem, hsrcf', hrelf⟩

private theorem mu_shl1_l2_loop {regions : MemoryRegions} {dst Ls Ld : Nat} {W : BitVec 64}
    (hdst : BufOk regions dst Ld true) (hLsLd : Ls < Ld) (hLd60 : Ld < 2 ^ 60) :
    ∀ (rem i : Nat) (s : State),
      i + rem = Ld → Ls ≤ i → 0 < rem →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 71) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x6 = W →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x13 = BitVec.ofNat 64 Ld →
      ∃ sf : State, GuardedRunsLe regions s sf (5 * rem) (5 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 76) ∧
        (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf (dst + 8 * i) (dst + 8 * Ld) ∧
        (∀ t, i ≤ t → t < Ld → rdW sf (dst + 8 * t) = W) ∧
        (∀ t < i, rdW sf (dst + 8 * t) = rdW s (dst + 8 * t)) := by
  have hLd63 : Ld < 2 ^ 63 := by omega
  intro rem
  induction rem with
  | zero => intro i s _ _ hpos; omega
  | succ rem' ih =>
    intro i s hsum hle hpos hpc hx5 hx6 hx10 hx13
    have hiLd : i < Ld := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_slli3_nat_ex (regions := regions) (s := s)
      (idx := 71) (rd := .x7) (rs1 := .x5) (by omega) hpc dec_71 hx5 (by omega) (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_add_nat_ex (regions := regions) (s := s1)
      (idx := 72) (rd := .x28) (rs1 := .x10) (rs2 := .x7) (by omega) hpc1 dec_72
      ((hr1 .x10 (by decide)).trans hx10) hx7_1 (by decide)
    obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
      (idx := 73) (rs1 := .x28) (rs2 := .x6) (off := 0) (addr := dst + 8 * i)
      (by omega) hpc2 dec_73
      (by rw [hx28_2, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
          bv64_add_sext12_nat (off := 0) (by decide), add_zero])
      (hdst.word hiLd).1 (hdst.word hiLd).2.1 (hdst.word hiLd).2.2
    have hx6_s2 : s2.getReg .x6 = W := (hr2 .x6 (by decide)).trans
      ((hr1 .x6 (by decide)).trans hx6)
    have hx6_s3 : s3.getReg .x6 = W := (hr3 .x6).trans hx6_s2
    have hmem_s2_s : s2.mem = s.mem := hm2.trans hm1
    have hx5_s3 : s3.getReg .x5 = BitVec.ofNat 64 i :=
      (hr3 .x5).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5 (by decide)).trans hx5))
    have hx10_s3 : s3.getReg .x10 = BitVec.ofNat 64 dst :=
      (hr3 .x10).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))
    have hx13_s3 : s3.getReg .x13 = BitVec.ofNat 64 Ld :=
      (hr3 .x13).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))
    obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
      (idx := 74) (rd := .x5) (rs1 := .x5) (off := 1) (by omega) hpc3 dec_74
      hx5_s3 (by decide) (by decide) (by decide)
    have hw3 : rdW s3 (dst + 8 * i) = W := by
      rw [hwr3, hx6_s2]
    by_cases hlt : i + 1 < Ld
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
        (idx := 75) (target := 71) (by omega) hpc4 dec_75
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx5_4, (hr4 .x13 (by decide)).trans ((hr3 .x13).trans
            ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))),
            bv64_bge_false_of_lt hlt (by omega)]
          simp only [ite_true, hpc4]
          exact congrArg s4.setPC (pc_branch_bwd (idx := 75) (off := 8176) (target := 71)
            (by decide) (by decide) (by omega) (by omega)))
      have hx6_s5 : s5.getReg .x6 = W :=
        (hr5 .x6).trans ((hr4 .x6 (by decide)).trans hx6_s3)
      have hx10_s5 : s5.getReg .x10 = BitVec.ofNat 64 dst :=
        (hr5 .x10).trans ((hr4 .x10 (by decide)).trans hx10_s3)
      have hx13_s5 : s5.getReg .x13 = BitVec.ofNat 64 Ld :=
        (hr5 .x13).trans ((hr4 .x13 (by decide)).trans ((hr3 .x13).trans
          ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))))
      have hkeep3 : ∀ r, IsNotLeafTemp r → s3.getReg r = s.getReg r := by
        intro r hr
        exact (hr3 r).trans ((hr2 r hr.2.2.2.1).trans ((hr1 r hr.2.2.1).trans rfl))
      have hx6_s3' : s3.getReg .x6 = W := hx6_s3
      obtain ⟨sf, rsf, hpcf, hkeepf, hlocf, hfillf, hprevf⟩ :=
        ih (i + 1) s5 (by omega) (by omega) (by omega) hpc5 ((hr5 .x5).trans hx5_4)
          hx6_s5 hx10_s5 hx13_s5
      have hrun : GuardedRunsLe regions s sf (5 * (rem' + 1)) (5 * (rem' + 1)) := by
        have q := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
          ((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4))
        have q2 := q.thenDo (GuardedRunsLe.of_exact r5)
        have q3 := q2.thenDo rsf
        exact q3.mono (by ring_nf; omega) (by ring_nf; omega)
      have hkeep_all : ∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r := by
        intro r hr
        have h5 : s5.getReg r = s4.getReg r := hr5 r
        have h4 : s4.getReg r = s3.getReg r := hr4 r hr.1
        have h3 : s3.getReg r = s2.getReg r := hr3 r
        have h2 : s2.getReg r = s1.getReg r := hr2 r hr.2.2.2.1
        have h1 : s1.getReg r = s.getReg r := hr1 r hr.2.2.1
        exact (hkeepf r hr).trans (h5.trans (h4.trans (h3.trans (h2.trans h1))))
      have hw5 : rdW s5 (dst + 8 * i) = W := by
        have hm5' : rdW s5 (dst + 8 * i) = rdW s3 (dst + 8 * i) := by
          simp [rdW, MachineState.getMem, hm5, hm4]
        rw [hm5']; exact hw3
      have hloc_all : MemOnlyIn s sf (dst + 8 * i) (dst + 8 * Ld) := by
        intro aa ha hnot
        by_cases hleft : aa < dst + 8 * (i + 1)
        · have hnot3 : aa < dst + 8 * i ∨ dst + 8 * (i + 1) ≤ aa := by omega
          have h3a : rdW s5 aa = rdW s3 aa := by
            simp [rdW, MachineState.getMem, hm5, hm4]
          rw [hlocf.rdW_eq ha (by rcases hnot with h | h <;> omega)]
          rw [h3a, hfr3 aa ha (by omega)]
          simp [rdW, MachineState.getMem, hmem_s2_s]
        · have hnotf : aa < dst + 8 * (i + 1) ∨ dst + 8 * Ld ≤ aa := by
            rcases hnot with h | h <;> omega
          exact (hlocf.rdW_eq ha hnotf).trans (by
            have h3a : rdW s5 aa = rdW s3 aa := by
              simp [rdW, MachineState.getMem, hm5, hm4]
            rw [h3a, hfr3 aa ha (by omega)]
            simp [rdW, MachineState.getMem, hmem_s2_s])
      have hfill_all : ∀ t, i ≤ t → t < Ld → rdW sf (dst + 8 * t) = W := by
        intro t ht1 ht2
        by_cases hti : t = i
        · subst hti
          exact (hlocf.rdW_eq (by have := hdst.lt_pow64; omega)
            (by left; omega)).trans hw5
        · exact hfillf t (by omega) ht2
      have hprev_all : ∀ t < i, rdW sf (dst + 8 * t) = rdW s (dst + 8 * t) := by
        intro t ht
        have h1 := hprevf t (by omega)
        have h2 : rdW s5 (dst + 8 * t) = rdW s3 (dst + 8 * t) := by
          simp [rdW, MachineState.getMem, hm5, hm4]
        rw [h1, h2, hfr3 (dst + 8 * t) (by have := hdst.lt_pow64; omega) (by omega)]
        simp [rdW, MachineState.getMem, hmem_s2_s]
      exact ⟨sf, hrun, hpcf, hkeep_all, hloc_all, hfill_all, hprev_all⟩
    · have heq : i + 1 = Ld := by omega
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
        (idx := 75) (target := 76) (by omega) hpc4 dec_75
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx5_4, (hr4 .x13 (by decide)).trans ((hr3 .x13).trans
            ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))),
            heq, bv64_bge_true_of_ge (le_refl Ld) hLd63]
          simp only [Bool.false_eq_true, ite_false, hpc4]
          exact congrArg s4.setPC (pc_add4 75))
      have hw5 : rdW s5 (dst + 8 * i) = W := by
        have h1 : rdW s5 (dst + 8 * i) = rdW s3 (dst + 8 * i) := by
          simp [rdW, MachineState.getMem, hm5, hm4]
        rw [h1]; exact hw3
      have hkeep_all : ∀ r, IsNotLeafTemp r → s5.getReg r = s.getReg r := by
        intro r hr
        exact (hr5 r).trans ((hr4 r hr.1).trans ((hr3 r).trans
          ((hr2 r hr.2.2.2.1).trans ((hr1 r hr.2.2.1).trans rfl))))
      refine ⟨s5, ?_, hpc5.trans (by rw [show 4096 + 4 * (75 + 1) = 4096 + 4 * 76 from rfl]),
        hkeep_all, ?_, ?_, ?_⟩
      · have q := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
          ((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4))
        have q2 := q.thenDo (GuardedRunsLe.of_exact r5)
        exact q2.mono (by omega) (by ring_nf; omega)
      · -- MemOnlyIn s s5 (dst+8i) (dst+8Ld)
        intro aa ha hnot
        have hne : aa ≠ dst + 8 * i := by rcases hnot with h | h <;> omega
        have h1 : rdW s5 aa = rdW s3 aa := by
          simp [rdW, MachineState.getMem, hm5, hm4]
        rw [h1, hfr3 aa ha hne]
        simp [rdW, MachineState.getMem, hmem_s2_s]
      · intro t ht1 ht2
        have ht : t = i := by omega
        subst ht
        exact hw5
      · intro t ht
        have h1 : rdW s5 (dst + 8 * t) = rdW s3 (dst + 8 * t) := by
          simp [rdW, MachineState.getMem, hm5, hm4]
        rw [h1, hfr3 (dst + 8 * t) (by have := hdst.lt_pow64; omega) (by omega)]
        simp [rdW, MachineState.getMem, hmem_s2_s]

-- =====================================================================
-- 4b. Pure arithmetic: 1-bit shifted fill (`2 * getS src -> getS dst`)
-- =====================================================================

private theorem getS_shl1_fill {s : State} {dst src Ls Ld c : Nat}
    (hLs : 0 < Ls) (hlt : Ls < Ld) (hc1 : c ≤ 1)
    (hc : c = (rdW s (src + 8 * (Ls - 1))).toNat / 2 ^ 63)
    (hrel : (getU s dst Ls : Int) + (c : Int) * (2 : Int) ^ (64 * Ls) = 2 * (getU s src Ls : Int))
    (hfill : ∀ t, Ls ≤ t → t < Ld → (rdW s (dst + 8 * t)).toNat = (if c = 0 then 0 else 2 ^ 64 - 1)) :
    getS s dst Ld = 2 * getS s src Ls := by
  have hLd : 0 < Ld := by omega
  have hLdLs : Ls ≤ Ld := by omega
  have hU_lt := getU_lt_pow64 s src Ls
  have htop := getU_split_top s src Ls hLs
  have hlo_lt : getU s src (Ls - 1) < 2 ^ (64 * (Ls - 1)) := getU_lt_pow64 s src (Ls - 1)
  have hpow_s : 2 ^ (64 * Ls - 1) = 2 ^ 63 * 2 ^ (64 * (Ls - 1)) := by
    rw [← pow_add]; congr 1; omega
  have htop_iff : getU s src Ls < 2 ^ (64 * Ls - 1) ↔ (rdW s (src + 8 * (Ls - 1))).toNat < 2 ^ 63 := by
    rw [htop, hpow_s]
    constructor
    · intro h; by_contra hge
      have h1 : 2 ^ 63 * 2 ^ (64 * (Ls - 1)) ≤ (rdW s (src + 8 * (Ls - 1))).toNat * 2 ^ (64 * (Ls - 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · intro h
      have h1 : (rdW s (src + 8 * (Ls - 1))).toNat * 2 ^ (64 * (Ls - 1)) ≤
          (2 ^ 63 - 1) * 2 ^ (64 * (Ls - 1)) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 ^ 63 - 1) * 2 ^ (64 * (Ls - 1)) + 2 ^ (64 * (Ls - 1)) =
          2 ^ 63 * 2 ^ (64 * (Ls - 1)) := by
        calc (2 ^ 63 - 1) * 2 ^ (64 * (Ls - 1)) + 2 ^ (64 * (Ls - 1))
            = (2 ^ 63 - 1) * 2 ^ (64 * (Ls - 1)) + 1 * 2 ^ (64 * (Ls - 1)) := by rw [one_mul]
          _ = ((2 ^ 63 - 1) + 1) * 2 ^ (64 * (Ls - 1)) := by rw [Nat.add_mul]
          _ = 2 ^ 63 * 2 ^ (64 * (Ls - 1)) := by rw [Nat.sub_add_cancel (by decide : 1 ≤ 2 ^ 63)]
      omega
  have hsp : getU s dst Ld = getU s dst Ls + 2 ^ (64 * Ls) * getU s (dst + 8 * Ls) (Ld - Ls) := by
    have h := getU_split s dst Ls (Ld - Ls)
    rwa [Nat.add_sub_cancel' hLdLs] at h
  by_cases hc0 : c = 0
  · subst hc0
    have hw_lt : (rdW s (src + 8 * (Ls - 1))).toNat < 2 ^ 63 := by
      have hq : (rdW s (src + 8 * (Ls - 1))).toNat / 2 ^ 63 = 0 := by rw [← hc]
      have hmd := Nat.mod_add_div (rdW s (src + 8 * (Ls - 1))).toNat (2 ^ 63)
      rw [hq, Nat.mul_zero, add_zero] at hmd
      have hlt := Nat.mod_lt (rdW s (src + 8 * (Ls - 1))).toNat (show 0 < 2 ^ 63 by decide)
      omega
    have hUlow : getU s src Ls < 2 ^ (64 * Ls - 1) := htop_iff.mpr hw_lt
    have hgsrc : getS s src Ls = (getU s src Ls : Int) := by
      unfold getS; dsimp only; rw [if_pos hUlow]
    have hDint : (getU s dst Ls : Int) = 2 * (getU s src Ls : Int) := by
      simpa using hrel
    have hDnat : getU s dst Ls = 2 * getU s src Ls := by exact_mod_cast hDint
    have hhi0 : getU s (dst + 8 * Ls) (Ld - Ls) = 0 := by
      refine getU_const_zero s (dst + 8 * Ls) (Ld - Ls) fun t ht => ?_
      have ha : dst + 8 * Ls + 8 * t = dst + 8 * (Ls + t) := by ring
      rw [ha]
      apply BitVec.eq_of_toNat_eq
      rw [hfill (Ls + t) (by omega) (by omega)]
      simp
    have hUdst : getU s dst Ld = 2 * getU s src Ls := by
      rw [hsp, hDnat, hhi0]; ring
    have hval_lo : -(2 ^ (64 * Ld - 1) : Int) ≤ ((2 * getU s src Ls : Nat) : Int) := by
      have hnn : (0 : Int) ≤ ((2 * getU s src Ls : Nat) : Int) := Nat.cast_nonneg _
      have hpos : (0 : Int) ≤ 2 ^ (64 * Ld - 1) := by positivity
      linarith
    have hval_hi : ((2 * getU s src Ls : Nat) : Int) < 2 ^ (64 * Ld - 1) := by
      have h1 : 2 * getU s src Ls < 2 ^ (64 * Ls) := by
        have hpow : 2 ^ (64 * Ls) = 2 * 2 ^ (64 * Ls - 1) := by
          conv_lhs => rw [show 64 * Ls = (64 * Ls - 1) + 1 by omega]
          rw [pow_succ]; ring
        omega
      have hle : 2 ^ (64 * Ls) ≤ 2 ^ (64 * Ld - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast lt_of_lt_of_le h1 hle
    have hmod : ((getU s dst Ld : Int) - ((2 * getU s src Ls : Nat) : Int)) %
        (2 ^ (64 * Ld) : Int) = 0 := by
      rw [hUdst]
      push_cast
      simp
    have hres := getS_eq_val_of_getU (s := s) (ptr := dst) (L := Ld) hLd hval_lo hval_hi hmod
    rw [hres, hgsrc]; push_cast; ring
  · have hc1eq : c = 1 := by omega
    subst hc1eq
    have hq1 : (rdW s (src + 8 * (Ls - 1))).toNat / 2 ^ 63 = 1 := by rw [← hc]
    have hw_ge : ¬ (rdW s (src + 8 * (Ls - 1))).toNat < 2 ^ 63 := by
      intro hlt
      have hmd := Nat.mod_add_div (rdW s (src + 8 * (Ls - 1))).toNat (2 ^ 63)
      have hmlt := Nat.mod_lt (rdW s (src + 8 * (Ls - 1))).toNat (show 0 < 2 ^ 63 by decide)
      rw [hq1, mul_one] at hmd
      omega
    have hUge : ¬ getU s src Ls < 2 ^ (64 * Ls - 1) := fun h => hw_ge (htop_iff.mp h)
    have hUge' : 2 ^ (64 * Ls - 1) ≤ getU s src Ls := Nat.le_of_not_lt hUge
    have hgsrc : getS s src Ls = (getU s src Ls : Int) - (2 ^ (64 * Ls) : Int) := by
      unfold getS
      dsimp only
      rw [if_neg hUge]
      push_cast; ring
    have hDint : (getU s dst Ls : Int) + (2 : Int) ^ (64 * Ls) = 2 * (getU s src Ls : Int) := by
      simpa using hrel
    have h2Uge : 2 ^ (64 * Ls) ≤ 2 * getU s src Ls := by
      have hpow : 2 ^ (64 * Ls) = 2 * 2 ^ (64 * Ls - 1) := by
        conv_lhs => rw [show 64 * Ls = (64 * Ls - 1) + 1 by omega]
        rw [pow_succ]; ring
      omega
    have hDnat : getU s dst Ls = 2 * getU s src Ls - 2 ^ (64 * Ls) := by
      have hDi : (getU s dst Ls : Int) = 2 * (getU s src Ls : Int) - (2 ^ (64 * Ls) : Int) := by
        linarith
      have hcast : ((2 * getU s src Ls - 2 ^ (64 * Ls) : Nat) : Int) =
          2 * (getU s src Ls : Int) - (2 ^ (64 * Ls) : Int) := by
        rw [Nat.cast_sub h2Uge]; push_cast; ring
      have hEi : ((2 * getU s src Ls - 2 ^ (64 * Ls) : Nat) : Int) = (getU s dst Ls : Int) :=
        hcast.trans hDi.symm
      exact_mod_cast hEi.symm
    have hhi1 : getU s (dst + 8 * Ls) (Ld - Ls) = 2 ^ (64 * (Ld - Ls)) - 1 := by
      refine getU_const_ones s (dst + 8 * Ls) (Ld - Ls) fun t ht => ?_
      have ha : dst + 8 * Ls + 8 * t = dst + 8 * (Ls + t) := by ring
      rw [ha, rdW, hfill (Ls + t) (by omega) (by omega)]
      simp
    have hprod : 2 ^ (64 * Ls) * 2 ^ (64 * (Ld - Ls)) = 2 ^ (64 * Ld) := by
      rw [← pow_add]; congr 1; omega
    have hUint : (getU s dst Ld : Int) =
        2 * (getU s src Ls : Int) - 2 * (2 ^ (64 * Ls) : Int) + (2 ^ (64 * Ld) : Int) := by
      have hHsub : 1 ≤ 2 ^ (64 * (Ld - Ls)) := Nat.one_le_pow _ _ (by decide)
      have hDcast : (getU s dst Ls : Int) =
          2 * (getU s src Ls : Int) - (2 ^ (64 * Ls) : Int) := by
        rw [hDnat, Nat.cast_sub h2Uge]; push_cast; ring
      have hHcast : (getU s (dst + 8 * Ls) (Ld - Ls) : Int) =
          (2 : Int) ^ (64 * (Ld - Ls)) - 1 := by
        rw [hhi1, Nat.cast_sub hHsub]; push_cast; ring
      have hspI : (getU s dst Ld : Int) =
          (getU s dst Ls : Int) + (2 : Int) ^ (64 * Ls) *
            (getU s (dst + 8 * Ls) (Ld - Ls) : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) hsp
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
      rw [hspI, hDcast, hHcast]
      have hprodI : (2 : Int) ^ (64 * Ls) * ((2 : Int) ^ (64 * (Ld - Ls)) - 1) =
          (2 : Int) ^ (64 * Ld) - (2 : Int) ^ (64 * Ls) := by
        rw [mul_sub, mul_one, ← pow_add]
        congr 2; omega
      rw [hprodI]; ring
    have hval_lo : -(2 ^ (64 * Ld - 1) : Int) ≤
        2 * ((getU s src Ls : Int) - (2 ^ (64 * Ls) : Int)) := by
      have hA : (2 : Int) ^ (64 * Ls) ≤ 2 ^ (64 * Ld - 1) := by
        have : (2 : Nat) ^ (64 * Ls) ≤ 2 ^ (64 * Ld - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      have hUgeI : (2 : Int) ^ (64 * Ls - 1) ≤ (getU s src Ls : Int) := by exact_mod_cast hUge'
      have hpow : (2 : Int) ^ (64 * Ls) = 2 * (2 : Int) ^ (64 * Ls - 1) := by
        conv_lhs => rw [show 64 * Ls = (64 * Ls - 1) + 1 by omega]
        rw [pow_succ]; ring
      linarith
    have hval_hi : 2 * ((getU s src Ls : Int) - (2 ^ (64 * Ls) : Int)) < 2 ^ (64 * Ld - 1) := by
      have hU_ltI : (getU s src Ls : Int) < (2 : Int) ^ (64 * Ls) := by exact_mod_cast hU_lt
      have hpos : (0 : Int) < 2 ^ (64 * Ld - 1) := by positivity
      linarith
    have hmod : ((getU s dst Ld : Int) -
        (2 * ((getU s src Ls : Int) - (2 ^ (64 * Ls) : Int)))) % (2 ^ (64 * Ld) : Int) = 0 := by
      rw [hUint]
      have : 2 * (getU s src Ls : Int) - 2 * (2 : Int) ^ (64 * Ls) + 2 ^ (64 * Ld) -
          2 * ((getU s src Ls : Int) - (2 : Int) ^ (64 * Ls)) = 2 ^ (64 * Ld) := by ring
      rw [this]
      simp
    have hres := getS_eq_val_of_getU (s := s) (ptr := dst) (L := Ld) hLd hval_lo hval_hi hmod
    rw [hres, hgsrc]

-- =====================================================================
-- 4c. Verified `mu_load_shl1` (57..76): dst[Ld] := 2 * src[Ls]
-- =====================================================================

private theorem mu_shl1_shift_step {regions : MemoryRegions} {s : State} {c : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 69))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 c) (hc : c ≤ 1) :
    ∃ sf : State, GuardedRunsLe regions s sf 2 2 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 71) ∧
      (∀ r, r ≠ .x6 → sf.getReg r = s.getReg r) ∧
      sf.mem = s.mem ∧
      sf.getReg .x6 = BitVec.ofNat 64 (if c = 0 then 0 else 2 ^ 64 - 1) := by
  have hc64 : c < 2 ^ 64 := by omega
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_slli63_ex (regions := regions) (s := s)
    (idx := 69) (rd := .x6) (rs1 := .x6) (a := c) (by omega) hpc dec_69 hx6 hc64 (by decide)
  have hmod : c % 2 < 2 := Nat.mod_lt c (by decide)
  have ha1 : (c % 2) * 2 ^ 63 < 2 ^ 64 := by omega
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_srai63_ex (regions := regions) (s := s1)
    (idx := 70) (rd := .x6) (rs1 := .x6) (a := (c % 2) * 2 ^ 63) (by omega) hpc1 dec_70
    hx6_1 ha1 (by decide)
  have hrun : GuardedRunsLe regions s s2 2 2 :=
    ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega)
  have hkeep : ∀ r, r ≠ .x6 → s2.getReg r = s.getReg r := fun r hr =>
    (hr2 r hr).trans ((hr1 r hr).trans rfl)
  have hx6f : s2.getReg .x6 = BitVec.ofNat 64 (if c = 0 then 0 else 2 ^ 64 - 1) := by
    rw [hx6_2]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have hc1 : c = 1 := by omega
      subst hc1; simp
  refine ⟨s2, hrun, by rwa [show 69 + 1 + 1 = 71 by omega] at hpc2, hkeep,
    hm2.trans hm1, hx6f⟩

theorem run_mu_load_shl1 {regions : MemoryRegions} {s : State} {dst src Ls Ld ret : Nat}
    (hdst : BufOk regions dst Ld true) (hsrc : BufOk regions src Ls false)
    (hdisj : dst + 8 * Ld ≤ src ∨ src + 8 * Ls ≤ dst)
    (hLs0 : 0 < Ls) (hLsLd : Ls < Ld) (hLs60 : Ls < 2 ^ 60) (hLd60 : Ld < 2 ^ 60)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_mu_load_shl1))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 Ls)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 Ld) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyMuLoadShl1 Ls Ld) (cyMuLoadShl1 Ls Ld) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 8 * Ld) ∧
      getS sf dst Ld = 2 * getS s src Ls := by
  -- 57: LI x5, 0
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (regions := regions) (s := s)
    (idx := 57) (rd := .x5) (rd_nat := 0) (by omega) hpc dec_57 (by decide) (by decide) (by decide)
  -- 58: LI x6, 0
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_li_nat_ex (regions := regions) (s := s1)
    (idx := 58) (rd := .x6) (rd_nat := 0) (by omega) hpc1 dec_58 (by decide) (by decide) (by decide)
  have hm12 : s2.mem = s.mem := hm2.trans hm1
  have hkeep12 : ∀ r, IsNotLeafTemp r → s2.getReg r = s.getReg r := fun r hr =>
    (hr2 r hr.2.1).trans ((hr1 r hr.1).trans rfl)
  have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 dst := (hkeep12 .x10 (by decide)).trans hx10
  have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 src := (hkeep12 .x11 (by decide)).trans hx11
  have hx12_2 : s2.getReg .x12 = BitVec.ofNat 64 Ls := (hkeep12 .x12 (by decide)).trans hx12
  have hx13_2 : s2.getReg .x13 = BitVec.ofNat 64 Ld := (hkeep12 .x13 (by decide)).trans hx13
  -- 59..68: l1 loop
  obtain ⟨sf1, rf1, hpc_f1, hkeep_f1, hx5_f1, hx6_f1, hx10_f1, hx11_f1, hx12_f1, hx13_f1,
      hloc_f1, hsrc_f1, hrel_f1⟩ := mu_shl1_l1_loop hdst hsrc hdisj hLs0 hLsLd hLs60 hLd60
    (rem := Ls) (i := 0) (c := 0) s2 (by omega) hLs0 (by decide)
    (by simpa using hpc2)
    (by simpa using (hr2 .x5 (by decide)).trans hx5_1) hx6_2 hx10_2 hx11_2 hx12_2 hx13_2
    (by simp [getU_zero])
  -- 69..70: sign fill word W
  have hc_lt : (rdW sf1 (src + 8 * (Ls - 1))).toNat / 2 ^ 63 ≤ 1 := by
    have hmd := Nat.mod_add_div (rdW sf1 (src + 8 * (Ls - 1))).toNat (2 ^ 63)
    have hmlt := Nat.mod_lt (rdW sf1 (src + 8 * (Ls - 1))).toNat (show 0 < 2 ^ 63 by decide)
    have hlt := (rdW sf1 (src + 8 * (Ls - 1))).isLt
    have hpow : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  obtain ⟨s4, r4, hpc4, hkeep4, hm4, hx6_4⟩ := mu_shl1_shift_step (regions := regions) (s := sf1)
    (c := (rdW sf1 (src + 8 * (Ls - 1))).toNat / 2 ^ 63) hpc_f1 hx6_f1 hc_lt
  -- 71..75: l2 fill loop
  obtain ⟨sf2, rf2, hpc_f2, hkeep_f2, hloc_f2, hfill_f2, hprev_f2⟩ :=
    mu_shl1_l2_loop (regions := regions) (dst := dst) (Ls := Ls) (Ld := Ld)
      (W := BitVec.ofNat 64 (if (rdW sf1 (src + 8 * (Ls - 1))).toNat / 2 ^ 63 = 0 then 0 else 2 ^ 64 - 1))
      hdst hLsLd hLd60 (rem := Ld - Ls) (i := Ls) s4 (by omega) (le_refl Ls) (by omega)
      hpc4
      (by rw [(hkeep4 .x5 (by decide)).trans hx5_f1]) hx6_4
      ((hkeep4 .x10 (by decide)).trans hx10_f1)
      ((hkeep4 .x13 (by decide)).trans hx13_f1)
  -- 76: RET
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := sf2)
    (idx := 76) (target := ret) (by omega) hpc_f2 dec_76
    ((hkeep_f2 .x1 (by decide)).trans ((hkeep4 .x1 (by decide)).trans ((hkeep_f1 .x1 (by decide)).trans
      ((hkeep12 .x1 (by decide)).trans hra)))) hret
  have hkeep_all : ∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r := fun r hr =>
    (hrf r).trans ((hkeep_f2 r hr).trans ((hkeep4 r hr.2.1).trans
      ((hkeep_f1 r hr).trans (hkeep12 r hr))))
  have hmem_final : MemOnlyIn s sf dst (dst + 8 * Ld) := by
    have h1 : MemOnlyIn s s2 dst (dst + 8 * Ld) := MemOnlyIn.of_mem_eq hm12 dst (dst + 8 * Ld)
    have h2 : MemOnlyIn s2 sf1 dst (dst + 8 * Ld) := hloc_f1.mono (le_refl dst) (by omega)
    have h3 : MemOnlyIn sf1 s4 dst (dst + 8 * Ld) := MemOnlyIn.of_mem_eq hm4 dst (dst + 8 * Ld)
    have h4 : MemOnlyIn s4 sf2 dst (dst + 8 * Ld) :=
      hloc_f2.mono (by omega : dst ≤ dst + 8 * Ls) (le_refl (dst + 8 * Ld))
    have h5 : MemOnlyIn sf2 sf dst (dst + 8 * Ld) := MemOnlyIn.of_mem_eq hmf dst (dst + 8 * Ld)
    exact (((h1.trans h2).trans h3).trans h4).trans h5
  -- source preservation to final state
  have hsrc_fin : ∀ t < Ls, rdW sf (src + 8 * t) = rdW s (src + 8 * t) := by
    intro t ht
    have h1 : rdW sf (src + 8 * t) = rdW sf2 (src + 8 * t) := by
      simp [rdW, MachineState.getMem, hmf]
    have h2 : rdW sf2 (src + 8 * t) = rdW s4 (src + 8 * t) := by
      apply hloc_f2.rdW_eq
      · have := hsrc.lt_pow64; omega
      · rcases hdisj with h | h
        · right; have := hsrc.lt_pow64; omega
        · left; omega
    have h3 : rdW s4 (src + 8 * t) = rdW sf1 (src + 8 * t) := by
      simp [rdW, MachineState.getMem, hm4]
    have h4 : rdW sf1 (src + 8 * t) = rdW s2 (src + 8 * t) := hsrc_f1 t ht
    have h5 : rdW s2 (src + 8 * t) = rdW s (src + 8 * t) := by
      simp [rdW, MachineState.getMem, hm12]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  -- getU equalities for final state
  have hgetU_dst : getU sf dst Ls = getU sf1 dst Ls := by
    apply getU_eq_of_rdW_eq
    intro t ht
    have h1 : rdW sf (dst + 8 * t) = rdW sf2 (dst + 8 * t) := by
      simp [rdW, MachineState.getMem, hmf]
    have h2 : rdW sf2 (dst + 8 * t) = rdW s4 (dst + 8 * t) := hprev_f2 t ht
    have h3 : rdW s4 (dst + 8 * t) = rdW sf1 (dst + 8 * t) := by
      simp [rdW, MachineState.getMem, hm4]
    exact h1.trans (h2.trans h3)
  have hgetU_src : getU sf src Ls = getU s src Ls := by
    apply getU_eq_of_rdW_eq
    intro t ht
    exact hsrc_fin t ht
  have hgetU_src_f1 : getU sf1 src Ls = getU s src Ls := by
    apply getU_eq_of_rdW_eq
    intro t ht
    exact (hsrc_f1 t ht).trans (by simp [rdW, MachineState.getMem, hm12])
  have hrel2 : (getU sf dst Ls : Int) +
      ((rdW sf1 (src + 8 * (Ls - 1))).toNat / 2 ^ 63 : Int) * (2 : Int) ^ (64 * Ls) =
      2 * (getU sf src Ls : Int) := by
    rw [hgetU_dst, hgetU_src]
    have h := hrel_f1
    rw [hgetU_src_f1] at h
    exact h
  have hc_sign : (rdW sf1 (src + 8 * (Ls - 1))).toNat / 2 ^ 63 =
      (rdW sf (src + 8 * (Ls - 1))).toNat / 2 ^ 63 := by
    have h2s : rdW s2 (src + 8 * (Ls - 1)) = rdW s (src + 8 * (Ls - 1)) := by
      simp [rdW, MachineState.getMem, hm12]
    have hsf : rdW sf (src + 8 * (Ls - 1)) = rdW s (src + 8 * (Ls - 1)) :=
      hsrc_fin (Ls - 1) (by omega)
    rw [hsrc_f1 (Ls - 1) (by omega), h2s, ← hsf]
  have hc_le1 : (rdW sf (src + 8 * (Ls - 1))).toNat / 2 ^ 63 ≤ 1 := by
    have hmd := Nat.mod_add_div (rdW sf (src + 8 * (Ls - 1))).toNat (2 ^ 63)
    have hmlt := Nat.mod_lt (rdW sf (src + 8 * (Ls - 1))).toNat (show 0 < 2 ^ 63 by decide)
    have hlt := (rdW sf (src + 8 * (Ls - 1))).isLt
    have hpow : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  have hfill_fin : ∀ t, Ls ≤ t → t < Ld →
      (rdW sf (dst + 8 * t)).toNat =
        (if (rdW sf (src + 8 * (Ls - 1))).toNat / 2 ^ 63 = 0 then 0 else 2 ^ 64 - 1) := by
    intro t ht1 ht2
    have h1 : rdW sf (dst + 8 * t) = rdW sf2 (dst + 8 * t) := by
      simp [rdW, MachineState.getMem, hmf]
    rw [h1, hfill_f2 t ht1 ht2]
    have hv : (if (rdW sf1 (src + 8 * (Ls - 1))).toNat / 2 ^ 63 = 0 then (0 : Nat) else 2 ^ 64 - 1) < 2 ^ 64 := by
      split_ifs <;> omega
    rw [bv64_toNat_eq hv]
    rw [hc_sign]
  have hfinal := getS_shl1_fill (s := sf) (dst := dst) (src := src) (Ls := Ls) (Ld := Ld)
    (c := (rdW sf (src + 8 * (Ls - 1))).toNat / 2 ^ 63) hLs0 hLsLd hc_le1 rfl
    (by rw [← hc_sign]; exact hrel2) hfill_fin
  have hsrc_getS : getS sf src Ls = getS s src Ls := by
    apply getS_congr; intro t ht; exact hsrc_fin t ht
  have hrun : GuardedRunsLe regions s sf (cyMuLoadShl1 Ls Ld) (cyMuLoadShl1 Ls Ld) := by
    have q1 := GuardedRunsLe.of_exact r1
    have q2 := (q1.thenDo (GuardedRunsLe.of_exact r2)).thenDo rf1
    have q3 := (q2.thenDo r4).thenDo rf2
    have q4 := q3.thenDo (GuardedRunsLe.of_exact rf)
    exact q4.mono (by unfold cyMuLoadShl1; omega) (by unfold cyMuLoadShl1; omega)
  exact ⟨sf, hrun, hpcf, hkeep_all, hmem_final, by rw [hfinal, hsrc_getS]⟩

-- =====================================================================
-- 4d. Pure arithmetic: 1-bit right-shift fill (`getS src / 2 -> getS dst`)
-- =====================================================================

private theorem int_ediv2_bounds {H x : Int} (h1 : -(2 * H) ≤ x) (h2 : x < 2 * H) :
    -H ≤ x / 2 ∧ x / 2 < H := by omega

private theorem shr1_step_eq (c U A A1 B : Nat) :
    c + 2 * (U + (A / 2) * B) + A1 * (B * 2 ^ 64)
      = c + 2 * ((U + (A / 2 + (A1 % 2) * 2 ^ 63) * B) + (A1 / 2) * (B * 2 ^ 64)) := by
  set P := 2 ^ 63 with hP
  have hQ : (2 : Nat) ^ 64 = 2 * P := by rw [hP]; norm_num
  have hA1' : A1 = A1 % 2 + 2 * (A1 / 2) := (Nat.mod_add_div A1 2).symm
  conv_lhs => rw [hA1']
  rw [hQ]
  ring

set_option maxHeartbeats 1200000 in
private theorem getS_shr1_fill {s s' : State} {dst src Ld Ls : Nat}
    (hLd : 0 < Ld) (hLdLs : Ld < Ls)
    (hword : ∀ t < Ld, (rdW s' (dst + 8 * t)).toNat =
        (rdW s (src + 8 * t)).toNat / 2 +
        ((rdW s (src + 8 * (t + 1))).toNat % 2) * 2 ^ 63)
    (hlo : -(2 ^ (64 * Ld) : Int) ≤ getS s src Ls)
    (hhi : getS s src Ls < (2 ^ (64 * Ld) : Int)) :
    getS s' dst Ld = getS s src Ls / 2 := by
  let a : Nat → Nat := fun t => (rdW s (src + 8 * t)).toNat
  have hbase : getU s src (0 + 1) = a 0 % 2 + 2 * (getU s' dst 0 + (a 0 / 2) * 2 ^ (64 * 0)) := by
    rw [getU_succ, getU_zero, zero_add]
    simp only [getU_zero, zero_add, Nat.mul_zero, pow_zero, mul_one]
    exact (Nat.mod_add_div (a 0) 2).symm
  have hstep : ∀ n, n + 1 ≤ Ld →
      getU s src (n + 1) = a 0 % 2 + 2 * (getU s' dst n + (a n / 2) * 2 ^ (64 * n)) →
      getU s src (n + 2) =
        a 0 % 2 + 2 * (getU s' dst (n + 1) + (a (n + 1) / 2) * 2 ^ (64 * (n + 1))) := by
    intro n hn ih
    have hB : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by
      rw [← pow_add, show 64 * (n + 1) = 64 * n + 64 by omega]
    rw [show n + 2 = (n + 1) + 1 by omega, getU_succ, ih, hB]
    rw [getU_succ, hword n (by omega)]
    exact shr1_step_eq (a 0 % 2) (getU s' dst n) (a n) (a (n + 1)) (2 ^ (64 * n))
  have hUrel : ∀ n, n ≤ Ld →
      getU s src (n + 1) = a 0 % 2 + 2 * (getU s' dst n + (a n / 2) * 2 ^ (64 * n)) := by
    intro n
    induction n with
    | zero => intro _; exact hbase
    | succ n ih =>
      intro hn
      exact hstep n (by omega) (ih (by omega))
  have hUL := hUrel Ld le_rfl
  have hsplit : getU s src Ls = getU s src (Ld + 1) +
      2 ^ (64 * (Ld + 1)) * getU s (src + 8 * (Ld + 1)) (Ls - (Ld + 1)) := by
    have h := getU_split s src (Ld + 1) (Ls - (Ld + 1))
    rwa [Nat.add_sub_cancel' (by omega : Ld + 1 ≤ Ls)] at h
  set T := getU s (src + 8 * (Ld + 1)) (Ls - (Ld + 1)) with hT
  have hpowdiv : 2 ^ (64 * (Ld + 1)) = 2 * 2 ^ (64 * (Ld + 1) - 1) := by
    conv_lhs => rw [show 64 * (Ld + 1) = (64 * (Ld + 1) - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hrem_lt : a 0 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hUdiv : getU s src Ls / 2 = getU s' dst Ld + (a Ld / 2) * 2 ^ (64 * Ld) +
      2 ^ (64 * (Ld + 1) - 1) * T := by
    rw [hsplit, hUL, hpowdiv]
    set X := getU s' dst Ld + (a Ld / 2) * 2 ^ (64 * Ld) + 2 ^ (64 * (Ld + 1) - 1) * T with hX
    have hrw : a 0 % 2 + 2 * (getU s' dst Ld + (a Ld / 2) * 2 ^ (64 * Ld)) +
        2 * 2 ^ (64 * (Ld + 1) - 1) * T = a 0 % 2 + 2 * X := by
      rw [hX]; ring
    rw [hrw]
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2),
      Nat.div_eq_of_lt hrem_lt, zero_add]
  -- Int conversion
  obtain ⟨q0, hq0⟩ := Int.dvd_of_emod_eq_zero (getS_sub_getU_mod s src Ls)
  have hs_eq : getS s src Ls = (getU s src Ls : Int) + (2 ^ (64 * Ls) : Int) * q0 := by
    have h1 : getS s src Ls = (2 ^ (64 * Ls) : Int) * q0 + (getU s src Ls : Int) :=
      sub_eq_iff_eq_add.mp hq0
    rw [h1, add_comm]
  have hdiv_s : getS s src Ls / 2 =
      ((getU s src Ls / 2 : Nat) : Int) + (2 ^ (64 * Ls - 1) : Int) * q0 := by
    have hp : (2 ^ (64 * Ls) : Int) = 2 * (2 ^ (64 * Ls - 1) : Int) := by
      have h1 : (2 : Int) ^ (64 * Ls) = (2 : Int) ^ (64 * Ls - 1) * 2 := by
        conv_lhs => rw [show 64 * Ls = (64 * Ls - 1) + 1 by omega]
        rw [pow_succ]
      rw [h1, mul_comm]
    rw [hs_eq, hp, mul_assoc, Int.add_mul_ediv_left _ _ (by decide)]
    rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv]
  obtain ⟨qd, hqd⟩ := Int.dvd_of_emod_eq_zero (getS_sub_getU_mod s' dst Ld)
  have hd_eq : getS s' dst Ld = (getU s' dst Ld : Int) + (2 ^ (64 * Ld) : Int) * qd := by
    have h1 : getS s' dst Ld = (2 ^ (64 * Ld) : Int) * qd + (getU s' dst Ld : Int) :=
      sub_eq_iff_eq_add.mp hqd
    rw [h1, add_comm]
  have hUdivI : ((getU s src Ls / 2 : Nat) : Int) = (getU s' dst Ld : Int) +
      ((a Ld / 2 : Nat) : Int) * (2 : Int) ^ (64 * Ld) +
      (2 : Int) ^ (64 * (Ld + 1) - 1) * (T : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hUdiv
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have hpowA : (2 : Int) ^ (64 * (Ld + 1) - 1) =
      (2 : Int) ^ (64 * Ld) * (2 : Int) ^ 63 := by
    rw [show 64 * (Ld + 1) - 1 = 64 * Ld + 63 by omega, pow_add]
  have hpowB : (2 : Int) ^ (64 * Ls - 1) =
      (2 : Int) ^ (64 * Ld) * (2 : Int) ^ (64 * (Ls - Ld) - 1) := by
    rw [show 64 * Ls - 1 = 64 * Ld + (64 * (Ls - Ld) - 1) by omega, pow_add]
  have hdiff : getS s' dst Ld - getS s src Ls / 2 =
      (2 : Int) ^ (64 * Ld) *
        (qd - ((a Ld / 2 : Nat) : Int) - (2 : Int) ^ 63 * (T : Int) -
          (2 : Int) ^ (64 * (Ls - Ld) - 1) * q0) := by
    rw [hd_eq, hdiv_s, hUdivI, hpowA, hpowB]
    ring
  have hmod : (getS s' dst Ld - getS s src Ls / 2) % (2 ^ (64 * Ld) : Int) = 0 := by
    rw [hdiff]
    exact Int.mul_emod_right _ _
  have hpow : (2 ^ (64 * Ld) : Int) = 2 * (2 ^ (64 * Ld - 1) : Int) := by
    have h1 : (2 : Int) ^ (64 * Ld) = (2 : Int) ^ (64 * Ld - 1) * 2 := by
      conv_lhs => rw [show 64 * Ld = (64 * Ld - 1) + 1 by omega]
      rw [pow_succ]
    rw [h1, mul_comm]
  have hbounds := int_ediv2_bounds (hpow ▸ hlo) (hpow ▸ hhi)
  have hb := getS_bounds s' dst Ld hLd
  exact eq_of_mod_pow64 hLd hmod hb.1 hb.2 hbounds.1 hbounds.2

-- =====================================================================
-- 4e. Verified `mu_store_shr1` (77..89): dst[Ld] := floor(src[Ls] / 2)
-- =====================================================================

private theorem mu_shr1_loop {regions : MemoryRegions} {dst src Ld Ls : Nat}
    (hdst : BufOk regions dst Ld true) (hsrc : BufOk regions src Ls false)
    (hal : dst + 8 * Ld ≤ src ∨ src + 8 * Ls ≤ dst)
    (hLd0 : 0 < Ld) (hLdLs : Ld < Ls) (hLd60 : Ld < 2 ^ 60) :
    ∀ (rem i : Nat) (s : State),
      i + rem = Ld → 0 < rem →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 78) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 src →
      s.getReg .x13 = BitVec.ofNat 64 Ld →
      (∀ t < i, (rdW s (dst + 8 * t)).toNat =
        (rdW s (src + 8 * t)).toNat / 2 +
        ((rdW s (src + 8 * (t + 1))).toNat % 2) * 2 ^ 63) →
      ∃ sf : State, GuardedRunsLe regions s sf (11 * rem) (11 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 89) ∧
        (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
        sf.getReg .x5 = BitVec.ofNat 64 Ld ∧
        sf.getReg .x10 = BitVec.ofNat 64 dst ∧
        sf.getReg .x11 = BitVec.ofNat 64 src ∧
        sf.getReg .x13 = BitVec.ofNat 64 Ld ∧
        MemOnlyIn s sf dst (dst + 8 * Ld) ∧
        (∀ t < Ld, (rdW sf (dst + 8 * t)).toNat =
          (rdW sf (src + 8 * t)).toNat / 2 +
          ((rdW sf (src + 8 * (t + 1))).toNat % 2) * 2 ^ 63) ∧
        (∀ t < Ls, rdW sf (src + 8 * t) = rdW s (src + 8 * t)) := by
  have hLd63 : Ld < 2 ^ 63 := by omega
  intro rem
  induction rem with
  | zero => intro i s hsum hpos; omega
  | succ rem' ih =>
    intro i s hsum hpos hpc hx5 hx10 hx11 hx13 hdone
    have hiLd : i < Ld := by omega
    have hi60 : i < 2 ^ 60 := by omega
    -- 78: SLLI x7, x5, 3
    obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_slli3_nat_ex (regions := regions) (s := s)
      (idx := 78) (rd := .x7) (rs1 := .x5) (a := i) (by omega) hpc dec_78 hx5 (by omega) (by decide)
    -- 79: ADD x28, x11, x7
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_add_nat_ex (regions := regions) (s := s1)
      (idx := 79) (rd := .x28) (rs1 := .x11) (rs2 := .x7) (by omega) hpc1 dec_79
      ((hr1 .x11 (by decide)).trans hx11) hx7_1 (by decide)
    -- 80: LD x29, 0(x28)
    have hld0 := hsrc.word (show i < Ls by omega)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 80) (rd := .x29) (rs1 := .x28) (off := 0) (addr := src + 8 * i)
      (by omega) hpc2 dec_80
      (by rw [hx28_2, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
          bv64_add_sext12_nat (off := 0) (by decide), add_zero])
      hld0.1 hld0.2.1 hld0.2.2 (by decide)
    -- 81: LD x30, 8(x28)
    have hld1 := hsrc.word (show i + 1 < Ls by omega)
    obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 81) (rd := .x30) (rs1 := .x28) (off := 8) (addr := src + 8 * (i + 1))
      (by omega) hpc3 dec_81
      (by
        rw [(hr3 .x28 (by decide)).trans hx28_2,
          show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (off := 8) (by decide)]
        exact congrArg (BitVec.ofNat 64) (by omega))
      hld1.1 hld1.2.1 hld1.2.2 (by decide)
    have hx29_3' : s3.getReg .x29 = rdW s (src + 8 * i) := by
      rw [hx29_3]; simp [rdW, MachineState.getMem, hm3, hm2, hm1]
    have hx30_4' : s4.getReg .x30 = rdW s (src + 8 * (i + 1)) := by
      rw [hx30_4]; simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]
    have hx29_4 : s4.getReg .x29 = rdW s (src + 8 * i) := (hr4 .x29 (by decide)).trans hx29_3'
    -- 82: SRLI x29, x29, 1
    obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_srli1_nat_ex (regions := regions) (s := s4)
      (idx := 82) (rd := .x29) (rs1 := .x29) (a := (rdW s (src + 8 * i)).toNat)
      (by omega) hpc4 dec_82
      (hx29_4.trans (bv64_eq_ofNat_toNat (rdW s (src + 8 * i))))
      (rdW s (src + 8 * i)).isLt (by decide)
    -- 83: SLLI x30, x30, 63
    have hx30_5 : s5.getReg .x30 = rdW s (src + 8 * (i + 1)) :=
      (hr5 .x30 (by decide)).trans hx30_4'
    obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_slli63_ex (regions := regions) (s := s5)
      (idx := 83) (rd := .x30) (rs1 := .x30) (a := (rdW s (src + 8 * (i + 1))).toNat)
      (by omega) hpc5 dec_83
      (hx30_5.trans (bv64_eq_ofNat_toNat (rdW s (src + 8 * (i + 1)))))
      (rdW s (src + 8 * (i + 1))).isLt (by decide)
    -- 84: ADD x29, x29, x30
    have hx29_6 : s6.getReg .x29 = BitVec.ofNat 64 ((rdW s (src + 8 * i)).toNat / 2) :=
      (hr6 .x29 (by decide)).trans hx29_5
    obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6)
      (idx := 84) (rd := .x29) (rs1 := .x29) (rs2 := .x30) (by omega) hpc6 dec_84
      hx29_6 hx30_6 (by decide)
    -- 85: ADD x28, x10, x7
    have hx10_s7 : s7.getReg .x10 = BitVec.ofNat 64 dst :=
      (hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans
        ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans
          ((hr1 .x10 (by decide)).trans hx10))))))
    have hx7_s7 : s7.getReg .x7 = BitVec.ofNat 64 (8 * i) :=
      (hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans
        ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans
          hx7_1)))))
    obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_add_nat_ex (regions := regions) (s := s7)
      (idx := 85) (rd := .x28) (rs1 := .x10) (rs2 := .x7) (by omega) hpc7 dec_85
      hx10_s7 hx7_s7 (by decide)
    -- 86: SD x28, x29, 0
    have hdst_ok := hdst.word hiLd
    obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8)
      (idx := 86) (rs1 := .x28) (rs2 := .x29) (off := 0) (addr := dst + 8 * i)
      (by omega) hpc8 dec_86
      (by rw [hx28_8, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
          bv64_add_sext12_nat (off := 0) (by decide), add_zero])
      hdst_ok.1 hdst_ok.2.1 hdst_ok.2.2
    -- 87: ADDI x5, x5, 1
    have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 i :=
      (hr9 .x5).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
        ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
          ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5 (by decide)).trans hx5))))))))
    obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_addi_nat_ex (regions := regions) (s := s9)
      (idx := 87) (rd := .x5) (rs1 := .x5) (off := 1) (by omega) hpc9 dec_87 hx5_9
      (by decide) (by decide) (by decide)
    -- register keep through s10
    have hkeep_body : ∀ r, IsNotLeafTemp r → s10.getReg r = s.getReg r := by
      intro r hr
      have h5 : r ≠ .x5 := hr.1
      have h7 : r ≠ .x7 := hr.2.2.1
      have h28 : r ≠ .x28 := hr.2.2.2.1
      have h29 : r ≠ .x29 := hr.2.2.2.2.1
      have h30 : r ≠ .x30 := hr.2.2.2.2.2.1
      exact (hr10 r h5).trans ((hr9 r).trans ((hr8 r h28).trans ((hr7 r h29).trans
        ((hr6 r h30).trans ((hr5 r h29).trans ((hr4 r h30).trans ((hr3 r h29).trans
          ((hr2 r h28).trans (hr1 r h7)))))))))
    have hx10_s10 : s10.getReg .x10 = BitVec.ofNat 64 dst :=
      (hkeep_body .x10 (by decide)).trans hx10
    have hx11_s10 : s10.getReg .x11 = BitVec.ofNat 64 src :=
      (hkeep_body .x11 (by decide)).trans hx11
    have hx13_s10 : s10.getReg .x13 = BitVec.ofNat 64 Ld :=
      (hkeep_body .x13 (by decide)).trans hx13
    -- memory and word bookkeeping for this iteration
    have hmem_s8 : s8.mem = s.mem :=
      hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    have hmem_sd : MemOnlyIn s s9 (dst + 8 * i) (dst + 8 * (i + 1)) := by
      intro a ha hnot
      have hne : a ≠ dst + 8 * i := by rcases hnot with h | h <;> omega
      have h1 : rdW s9 a = rdW s8 a := hfr9 a ha hne
      rw [h1]
      simp [rdW, MachineState.getMem, hmem_s8]
    have hx29_s8 : s8.getReg .x29 = BitVec.ofNat 64
        ((rdW s (src + 8 * i)).toNat / 2 + ((rdW s (src + 8 * (i + 1))).toNat % 2) * 2 ^ 63) :=
      (hr8 .x29 (by decide)).trans hx29_7
    have hsum_lt : (rdW s (src + 8 * i)).toNat / 2 +
        ((rdW s (src + 8 * (i + 1))).toNat % 2) * 2 ^ 63 < 2 ^ 64 := by
      have hw1 := (rdW s (src + 8 * i)).isLt
      have hmd := Nat.mod_add_div (rdW s (src + 8 * i)).toNat 2
      have hpow : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by norm_num
      have hmod2 := Nat.mod_lt (rdW s (src + 8 * (i + 1))).toNat (show 0 < 2 by decide)
      have hdiv_lt : (rdW s (src + 8 * i)).toNat / 2 < 2 ^ 63 := by omega
      omega
    have hword_i : (rdW s10 (dst + 8 * i)).toNat =
        (rdW s (src + 8 * i)).toNat / 2 +
        ((rdW s (src + 8 * (i + 1))).toNat % 2) * 2 ^ 63 := by
      have h1 : rdW s10 (dst + 8 * i) = rdW s9 (dst + 8 * i) := by
        simp [rdW, MachineState.getMem, hm10]
      rw [h1, hwr9, hx29_s8, bv64_toNat_eq hsum_lt]
    have hmem_s10 : MemOnlyIn s s10 (dst + 8 * i) (dst + 8 * (i + 1)) :=
      hmem_sd.trans (MemOnlyIn.of_mem_eq hm10 (dst + 8 * i) (dst + 8 * (i + 1)))
    -- 88: BLT x5, x13, 78 or fallthrough 89
    by_cases hlt : i + 1 < Ld
    · have heq88 : execInstrBr s10 (.BLT .x5 .x13 (8152 : BitVec 13)) =
          s10.setPC (BitVec.ofNat 64 (4096 + 4 * 78)) := by
        dsimp only [execInstrBr]
        rw [hx5_10, hx13_s10, bv64_bge_false_of_lt hlt (by omega)]
        simp only [ite_true, hpc10]
        exact congrArg s10.setPC (pc_branch_bwd (idx := 88) (off := 8152) (target := 78)
          (by decide) (by decide) (by omega) (by omega))
      obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_br_ex (regions := regions) (s := s10)
        (idx := 88) (target := 78) (instr := .BLT .x5 .x13 (8152 : BitVec 13))
        (by omega) hpc10 dec_88 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl heq88
      have hmem_body : MemOnlyIn s s11 (dst + 8 * i) (dst + 8 * (i + 1)) :=
        hmem_s10.trans (MemOnlyIn.of_mem_eq hm11 (dst + 8 * i) (dst + 8 * (i + 1)))
      have hsrc_body : ∀ t < Ls, rdW s11 (src + 8 * t) = rdW s (src + 8 * t) := by
        intro t ht
        apply hmem_body.rdW_eq
        · have := hsrc.lt_pow64; omega
        · rcases hal with h | h
          · right; have := hdst.lt_pow64; omega
          · left; omega
      have hdst_old : ∀ t < i, rdW s11 (dst + 8 * t) = rdW s (dst + 8 * t) := by
        intro t ht
        apply hmem_body.rdW_eq
        · have := hdst.lt_pow64; omega
        · left; omega
      have hdone' : ∀ t < i + 1, (rdW s11 (dst + 8 * t)).toNat =
          (rdW s11 (src + 8 * t)).toNat / 2 +
          ((rdW s11 (src + 8 * (t + 1))).toNat % 2) * 2 ^ 63 := by
        intro t ht
        by_cases hti : t = i
        · subst hti
          have hw : rdW s11 (dst + 8 * t) = rdW s10 (dst + 8 * t) := by
            simp [rdW, MachineState.getMem, hm11]
          rw [hw, hword_i]
          have hs0 : rdW s11 (src + 8 * t) = rdW s (src + 8 * t) := hsrc_body t (by omega)
          have hs1 : rdW s11 (src + 8 * (t + 1)) = rdW s (src + 8 * (t + 1)) :=
            hsrc_body (t + 1) (by omega)
          rw [hs0, hs1]
        · have hti' : t < i := by omega
          have hw : rdW s11 (dst + 8 * t) = rdW s (dst + 8 * t) := hdst_old t hti'
          rw [hw, hdone t hti']
          have hs0 : rdW s11 (src + 8 * t) = rdW s (src + 8 * t) := hsrc_body t (by omega)
          have hs1 : rdW s11 (src + 8 * (t + 1)) = rdW s (src + 8 * (t + 1)) :=
            hsrc_body (t + 1) (by omega)
          rw [hs0, hs1]
      obtain ⟨sf, rf, hpcf, hkeepf, hx5f, hx10f, hx11f, hx13f, hmemf, hwordf, hsrcf⟩ :=
        ih (i + 1) s11 (by omega) (by omega) hpc11
          ((hr11 .x5).trans hx5_10)
          ((hr11 .x10).trans hx10_s10) ((hr11 .x11).trans hx11_s10)
          ((hr11 .x13).trans hx13_s10) hdone'
      have hrun : GuardedRunsLe regions s sf (11 * (rem' + 1)) (11 * (rem' + 1)) := by
        have q1 := GuardedRunsLe.of_exact r1
        have q2 := (q1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
        have q3 := (q2.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
        have q4 := (q3.thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)
        have q5 := (q4.thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
        have q6 := (q5.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)
        exact (q6.thenDo rf).mono (by omega) (by omega)
      have hkeep_all : ∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r := fun r hr =>
        (hkeepf r hr).trans ((hr11 r).trans (hkeep_body r hr))
      have hmem_all : MemOnlyIn s sf dst (dst + 8 * Ld) := by
        have h1 := hmem_body.mono (by omega : dst ≤ dst + 8 * i)
          (by omega : dst + 8 * (i + 1) ≤ dst + 8 * Ld)
        exact h1.trans hmemf
      have hword_all := hwordf
      have hsrc_all : ∀ t < Ls, rdW sf (src + 8 * t) = rdW s (src + 8 * t) := by
        intro t ht
        have h1 : rdW sf (src + 8 * t) = rdW s11 (src + 8 * t) := by
          apply hmemf.rdW_eq
          · have := hsrc.lt_pow64; omega
          · rcases hal with h | h
            · right; omega
            · left; omega
        exact h1.trans (hsrc_body t ht)
      exact ⟨sf, hrun, hpcf, hkeep_all, hx5f, hx10f, hx11f, hx13f, hmem_all, hword_all, hsrc_all⟩
    · have heq : i + 1 = Ld := by omega
      have heq88 : execInstrBr s10 (.BLT .x5 .x13 (8152 : BitVec 13)) =
          s10.setPC (BitVec.ofNat 64 (4096 + 4 * 89)) := by
        dsimp only [execInstrBr]
        rw [hx5_10, hx13_s10, heq, bv64_bge_true_of_ge (le_refl Ld) hLd63]
        simp only [Bool.false_eq_true, ite_false, hpc10]
        exact congrArg s10.setPC (pc_add4 88)
      obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_br_ex (regions := regions) (s := s10)
        (idx := 88) (target := 89) (instr := .BLT .x5 .x13 (8152 : BitVec 13))
        (by omega) hpc10 dec_88 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl heq88
      have hmem_body : MemOnlyIn s s11 (dst + 8 * i) (dst + 8 * (i + 1)) :=
        hmem_s10.trans (MemOnlyIn.of_mem_eq hm11 (dst + 8 * i) (dst + 8 * (i + 1)))
      have hsrc_body : ∀ t < Ls, rdW s11 (src + 8 * t) = rdW s (src + 8 * t) := by
        intro t ht
        apply hmem_body.rdW_eq
        · have := hsrc.lt_pow64; omega
        · rcases hal with h | h
          · right; have := hdst.lt_pow64; omega
          · left; omega
      have hdst_old : ∀ t < i, rdW s11 (dst + 8 * t) = rdW s (dst + 8 * t) := by
        intro t ht
        apply hmem_body.rdW_eq
        · have := hdst.lt_pow64; omega
        · left; omega
      have hdone' : ∀ t < Ld, (rdW s11 (dst + 8 * t)).toNat =
          (rdW s11 (src + 8 * t)).toNat / 2 +
          ((rdW s11 (src + 8 * (t + 1))).toNat % 2) * 2 ^ 63 := by
        intro t ht
        by_cases hti : t = i
        · subst hti
          have hw : rdW s11 (dst + 8 * t) = rdW s10 (dst + 8 * t) := by
            simp [rdW, MachineState.getMem, hm11]
          rw [hw, hword_i]
          have hs0 : rdW s11 (src + 8 * t) = rdW s (src + 8 * t) := hsrc_body t (by omega)
          have hs1 : rdW s11 (src + 8 * (t + 1)) = rdW s (src + 8 * (t + 1)) :=
            hsrc_body (t + 1) (by omega)
          rw [hs0, hs1]
        · have hti' : t < i := by omega
          have hw : rdW s11 (dst + 8 * t) = rdW s (dst + 8 * t) := hdst_old t hti'
          rw [hw, hdone t hti']
          have hs0 : rdW s11 (src + 8 * t) = rdW s (src + 8 * t) := hsrc_body t (by omega)
          have hs1 : rdW s11 (src + 8 * (t + 1)) = rdW s (src + 8 * (t + 1)) :=
            hsrc_body (t + 1) (by omega)
          rw [hs0, hs1]
      have hrun : GuardedRunsLe regions s s11 (11 * (rem' + 1)) (11 * (rem' + 1)) := by
        have q1 := GuardedRunsLe.of_exact r1
        have q2 := (q1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
        have q3 := (q2.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
        have q4 := (q3.thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)
        have q5 := (q4.thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
        have q6 := (q5.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)
        exact q6.mono (by omega) (by omega)
      have hkeep_all : ∀ r, IsNotLeafTemp r → s11.getReg r = s.getReg r := fun r hr =>
        (hr11 r).trans (hkeep_body r hr)
      have hmem_all : MemOnlyIn s s11 dst (dst + 8 * Ld) :=
        hmem_body.mono (by omega : dst ≤ dst + 8 * i)
          (by omega : dst + 8 * (i + 1) ≤ dst + 8 * Ld)
      have hx5_f : s11.getReg .x5 = BitVec.ofNat 64 Ld := by
        rw [(hr11 .x5).trans hx5_10, heq]
      refine ⟨s11, hrun, hpc11, hkeep_all, hx5_f,
        (hr11 .x10).trans hx10_s10, (hr11 .x11).trans hx11_s10,
        (hr11 .x13).trans hx13_s10, hmem_all, hdone', hsrc_body⟩

-- =====================================================================
-- 4f. Verified `mu_store_shr1` (77..89) wrapper
-- =====================================================================

theorem run_mu_store_shr1 {regions : MemoryRegions} {s : State} {dst src Ld Ls ret : Nat}
    (hdst : BufOk regions dst Ld true) (hsrc : BufOk regions src Ls false)
    (hdisj : dst + 8 * Ld ≤ src ∨ src + 8 * Ls ≤ dst)
    (hLd0 : 0 < Ld) (hLdLs : Ld < Ls) (hLd60 : Ld < 2 ^ 60)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hlo : -(2 ^ (64 * Ld) : Int) ≤ getS s src Ls)
    (hhi : getS s src Ls < (2 ^ (64 * Ld) : Int))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_mu_store_shr1))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 Ld) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyMuStoreShr1 Ld) (cyMuStoreShr1 Ld) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 8 * Ld) ∧
      getS sf dst Ld = getS s src Ls / 2 := by
  -- 77: LI x5, 0
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (regions := regions) (s := s)
    (idx := 77) (rd := .x5) (rd_nat := 0) (by omega) hpc dec_77 (by decide) (by decide) (by decide)
  have hx5_1' : s1.getReg .x5 = BitVec.ofNat 64 0 := by simpa using hx5_1
  obtain ⟨s2, r2, hpc2, hkeep2, hx5_2, hx10_2, hx11_2, hx13_2, hmem2, hword2, hsrc2⟩ :=
    mu_shr1_loop hdst hsrc hdisj hLd0 hLdLs hLd60 (rem := Ld) (i := 0) s1 (by omega) hLd0
      (by simpa using hpc1) hx5_1'
      ((hr1 .x10 (by decide)).trans hx10)
      ((hr1 .x11 (by decide)).trans hx11)
      ((hr1 .x13 (by decide)).trans hx13)
      (fun t ht => by omega)
  -- 89: RET
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s2)
    (idx := 89) (target := ret) (by omega) hpc2 dec_89
    ((hkeep2 .x1 (by decide)).trans ((hr1 .x1 (by decide)).trans hra)) hret
  have hkeep_all : ∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r := fun r hr =>
    (hrf r).trans ((hkeep2 r hr).trans (hr1 r hr.1))
  have hmem_final : MemOnlyIn s sf dst (dst + 8 * Ld) :=
    ((MemOnlyIn.of_mem_eq hm1 dst (dst + 8 * Ld)).trans hmem2).trans
      (MemOnlyIn.of_mem_eq hmf dst (dst + 8 * Ld))
  have hword_fin : ∀ t < Ld, (rdW sf (dst + 8 * t)).toNat =
      (rdW s (src + 8 * t)).toNat / 2 +
      ((rdW s (src + 8 * (t + 1))).toNat % 2) * 2 ^ 63 := by
    intro t ht
    have h1 : rdW sf (dst + 8 * t) = rdW s2 (dst + 8 * t) := by
      simp [rdW, MachineState.getMem, hmf]
    have h4 : rdW s2 (src + 8 * t) = rdW s (src + 8 * t) := by
      have := hsrc2 t (by omega)
      rw [this]; simp [rdW, MachineState.getMem, hm1]
    have h5 : rdW s2 (src + 8 * (t + 1)) = rdW s (src + 8 * (t + 1)) := by
      have := hsrc2 (t + 1) (by omega)
      rw [this]; simp [rdW, MachineState.getMem, hm1]
    have hw := hword2 t ht
    rw [← h1, h4, h5] at hw
    exact hw
  have hres := getS_shr1_fill (s := s) (s' := sf) (dst := dst) (src := src) (Ld := Ld) (Ls := Ls)
    hLd0 hLdLs hword_fin hlo hhi
  have hrun : GuardedRunsLe regions s sf (cyMuStoreShr1 Ld) (cyMuStoreShr1 Ld) := by
    have q := ((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact rf)
    exact q.mono (by unfold cyMuStoreShr1; omega) (by unfold cyMuStoreShr1; omega)
  exact ⟨sf, hrun, hpcf, hkeep_all, hmem_final, hres⟩

end HermiteSVP.Gen
