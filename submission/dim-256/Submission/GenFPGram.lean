import Submission.GenFPChol
import Submission.BigIntLeaf

section _mod_Submission_FPHelpers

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
  hsb_ok : BufOk regions sb (32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W) true
  hsb_lt : sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU) < 2 ^ 64
  muStore : Nat
  hmuStore_ok : BufOk regions muStore ((k * (k - 1) / 2) * FP_L_MU) true
  hsb_formula : sb = muStore + (k * (k - 1) / 2) * (8 * FP_L_MU)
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
def dBase : Nat := lay.btmpBase + k * (8 * FP_L_BTMP)
def rBase : Nat := lay.dBase + k * (8 * FP_L_W)
def muRowBase : Nat := lay.rBase + k * (8 * FP_L_W)
def muBase : Nat := lay.muRowBase + k * (8 * FP_L_W)
def sbEnd : Nat := lay.muBase
def muEnd : Nat := lay.muStore + (k * (k - 1) / 2) * (8 * FP_L_MU)

def bAddr (r c : Nat) : Nat := lay.bBase + r * lay.bStride + c * (8 * FP_L_B)
def btmpAddr (c : Nat) : Nat := lay.btmpBase + c * (8 * FP_L_BTMP)
def dAddr (j : Nat) : Nat := lay.dBase + j * (8 * FP_L_W)
def rAddr (j : Nat) : Nat := lay.rBase + j * (8 * FP_L_W)
def muRowAddr (j : Nat) : Nat := lay.muRowBase + j * (8 * FP_L_W)
def muTriIdx (_ : FPLayout regions k inL outL) (a b : Nat) : Nat := a * (a - 1) / 2 + b
def muAddr (a b : Nat) : Nat := lay.muStore + lay.muTriIdx a b * (8 * FP_L_MU)

theorem sbEnd_eq : lay.sbEnd = lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W) := by
  simp only [sbEnd, muBase, muRowBase, rBase, dBase, btmpBase, bBase, bStride, tb]
  ring

theorem sbEnd_lt_pow64 : lay.sbEnd < 2 ^ 64 := by
  have h := lay.hsb_lt
  rw [lay.sbEnd_eq]
  omega

theorem muEnd_eq_sb : lay.muEnd = lay.sb := by
  unfold muEnd
  exact lay.hsb_formula.symm

theorem muEnd_le_sb : lay.muEnd ≤ lay.sb := by rw [lay.muEnd_eq_sb]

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
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (r * k + c) * FP_L_B) (n := FP_L_B) (by
    have h1 : (r * k + c + 1) * FP_L_B ≤ (k * k) * FP_L_B := Nat.mul_le_mul_right _ hrc
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (r * k + c) * FP_L_B) = lay.bAddr r c := by
    simp only [bAddr, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem btmpAddr_ok {c : Nat} (hc : c < k) :
    BufOk regions (lay.btmpAddr c) FP_L_BTMP true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * k * FP_L_B + c * FP_L_BTMP) (n := FP_L_BTMP) (by
    have h1 : (c + 1) * FP_L_BTMP ≤ k * FP_L_BTMP := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + c * FP_L_BTMP) = lay.btmpAddr c := by
    simp only [btmpAddr, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem dAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.dAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    have h3 : 3 * k * FP_L_W = k * FP_L_W + k * FP_L_W + k * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + j * FP_L_W) = lay.dAddr j := by
    simp only [dAddr, dBase, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem rAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.rAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + k * FP_L_W + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    have h3 : 3 * k * FP_L_W = k * FP_L_W + k * FP_L_W + k * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + k * FP_L_W + j * FP_L_W) = lay.rAddr j := by
    simp only [rAddr, rBase, dBase, btmpBase, bBase, bStride, tb]; ring
  rwa [haddr] at h

theorem muRowAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.muRowAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 2 * k * FP_L_W + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    have h2 : 2 * k * FP_L_W = k * FP_L_W + k * FP_L_W := by ring
    have h3 : 3 * k * FP_L_W = k * FP_L_W + k * FP_L_W + k * FP_L_W := by ring
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 2 * k * FP_L_W + j * FP_L_W) = lay.muRowAddr j := by
    simp only [muRowAddr, muRowBase, rBase, dBase, btmpBase, bBase, bStride, tb]; ring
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
  have h := lay.hmuStore_ok.sub (off := lay.muTriIdx a b * FP_L_MU) (n := FP_L_MU) (by
    have h1 : (lay.muTriIdx a b + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU := Nat.mul_le_mul_right _ hidx
    rw [Nat.add_mul, one_mul] at h1; omega)
  have haddr : lay.muStore + 8 * (lay.muTriIdx a b * FP_L_MU) = lay.muAddr a b := by
    simp only [muAddr]; ring
  rwa [haddr] at h

theorem muAddr_add_lt_muEnd {a b t : Nat} (ha : a < k) (hb : b < a) (ht : t < FP_L_MU) :
    lay.muAddr a b + 8 * t < lay.muEnd := by
  have hidx := lay.muTriIdx_lt ha hb
  have h1 : (lay.muTriIdx a b + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU := Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, one_mul] at h1
  unfold muAddr muEnd
  have h2 : lay.muTriIdx a b * (8 * FP_L_MU) + 8 * t + 8 ≤
      (k * (k - 1) / 2) * (8 * FP_L_MU) := by
    have hle : lay.muTriIdx a b * FP_L_MU + t + 1 ≤ (k * (k - 1) / 2) * FP_L_MU := by omega
    calc lay.muTriIdx a b * (8 * FP_L_MU) + 8 * t + 8
        = 8 * (lay.muTriIdx a b * FP_L_MU + t + 1) := by ring
      _ ≤ 8 * ((k * (k - 1) / 2) * FP_L_MU) := Nat.mul_le_mul_left 8 hle
      _ = (k * (k - 1) / 2) * (8 * FP_L_MU) := by ring
  omega

theorem muAddr_add_lt_sb {a b t : Nat} (ha : a < k) (hb : b < a) (ht : t < FP_L_MU) :
    lay.muAddr a b + 8 * t < lay.sb := by
  have h1 := lay.muAddr_add_lt_muEnd ha hb ht
  have h2 := lay.muEnd_le_sb
  omega

theorem muAddr_add_le_sb {a b t : Nat} (ha : a < k) (hb : b < a) (ht : t ≤ FP_L_MU) :
    lay.muAddr a b + 8 * t ≤ lay.sb := by
  have hidx := lay.muTriIdx_lt ha hb
  have h1 : (lay.muTriIdx a b + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU :=
    Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, one_mul] at h1
  have h2 : lay.muTriIdx a b * FP_L_MU + t ≤ (k * (k - 1) / 2) * FP_L_MU := by omega
  have h3 : lay.muTriIdx a b * (8 * FP_L_MU) + 8 * t ≤
      (k * (k - 1) / 2) * (8 * FP_L_MU) := by
    calc lay.muTriIdx a b * (8 * FP_L_MU) + 8 * t
        = 8 * (lay.muTriIdx a b * FP_L_MU + t) := by ring
      _ ≤ 8 * ((k * (k - 1) / 2) * FP_L_MU) := Nat.mul_le_mul_left 8 h2
      _ = (k * (k - 1) / 2) * (8 * FP_L_MU) := by ring
  have h4 : lay.muStore + (k * (k - 1) / 2) * (8 * FP_L_MU) ≤ lay.sb := by
    simpa only [FPLayout.muEnd] using lay.muEnd_le_sb
  simp only [FPLayout.muAddr]
  omega

theorem muAddr_le_sb_of_le {a b : Nat} (ha : a < k) (hb : b ≤ a) :
    lay.muAddr a b ≤ lay.sb := by
  have hstep : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
    have hprod : (a + 1) * a = a * (a - 1) + 2 * a := by
      cases a with | zero => omega | succ n => simp; ring
    rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
  have htri : lay.muTriIdx a b ≤ k * (k - 1) / 2 := by
    unfold FPLayout.muTriIdx
    have hb1 : a * (a - 1) / 2 + b ≤ a * (a - 1) / 2 + a := Nat.add_le_add_left hb _
    rw [hstep] at hb1
    refine hb1.trans (Nat.div_le_div_right ?_)
    have h1 : (a + 1) * a ≤ k * a := Nat.mul_le_mul_right a (by omega)
    have h2 : k * a ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    exact h1.trans h2
  have htri' : lay.muTriIdx a b * (8 * FP_L_MU) ≤
      (k * (k - 1) / 2) * (8 * FP_L_MU) := by
    calc lay.muTriIdx a b * (8 * FP_L_MU)
        = 8 * (lay.muTriIdx a b * FP_L_MU) := by ring
      _ ≤ 8 * ((k * (k - 1) / 2) * FP_L_MU) := by
          exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right FP_L_MU htri)
      _ = (k * (k - 1) / 2) * (8 * FP_L_MU) := by ring
  have hsb : lay.muStore + (k * (k - 1) / 2) * (8 * FP_L_MU) ≤ lay.sb := by
    simpa only [FPLayout.muEnd] using lay.muEnd_le_sb
  simp only [FPLayout.muAddr]
  omega

theorem sb_le_tb : lay.sb ≤ lay.tb := by
  simp only [FPLayout.tb]; omega

theorem sb_le_slot (i : Nat) : lay.sb ≤ lay.slot i := by
  have h := lay.sb_le_tb
  simp only [FPLayout.slot]; omega

theorem sb_le_bBase : lay.sb ≤ lay.bBase := by
  have h := lay.sb_le_tb
  simp only [FPLayout.bBase]; omega

theorem sb_le_btmpBase : lay.sb ≤ lay.btmpBase := by
  have h := lay.sb_le_bBase
  simp only [FPLayout.btmpBase]
  exact le_trans h (Nat.le_add_right _ _)

theorem sb_le_dBase : lay.sb ≤ lay.dBase := by
  have h := lay.sb_le_btmpBase
  simp only [FPLayout.dBase]
  exact le_trans h (Nat.le_add_right _ _)

theorem sb_le_rBase : lay.sb ≤ lay.rBase := by
  have h := lay.sb_le_dBase
  simp only [FPLayout.rBase]
  exact le_trans h (Nat.le_add_right _ _)

theorem sb_le_muRowBase : lay.sb ≤ lay.muRowBase := by
  have h := lay.sb_le_rBase
  simp only [FPLayout.muRowBase]
  exact le_trans h (Nat.le_add_right _ _)

theorem sb_le_muBase : lay.sb ≤ lay.muBase := by
  have h := lay.sb_le_muRowBase
  simp only [FPLayout.muBase]
  exact le_trans h (Nat.le_add_right _ _)

theorem sb_le_sbEnd : lay.sb ≤ lay.sbEnd := lay.sb_le_muBase

theorem sb_le_bAddr (r c : Nat) : lay.sb ≤ lay.bAddr r c := by
  have h := lay.sb_le_bBase
  simp only [FPLayout.bAddr]
  exact le_trans h (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem sb_le_dAddr (j : Nat) : lay.sb ≤ lay.dAddr j := by
  have h := lay.sb_le_dBase
  simp only [FPLayout.dAddr]
  exact le_trans h (Nat.le_add_right _ _)

theorem sb_le_rAddr (j : Nat) : lay.sb ≤ lay.rAddr j := by
  have h := lay.sb_le_rBase
  simp only [FPLayout.rAddr]
  exact le_trans h (Nat.le_add_right _ _)

theorem sb_le_muRowAddr (j : Nat) : lay.sb ≤ lay.muRowAddr j := by
  have h := lay.sb_le_muRowBase
  simp only [FPLayout.muRowAddr]
  exact le_trans h (Nat.le_add_right _ _)

theorem muAddr_add_le_sb_succ {a b : Nat} (ha : a < k) (hb : b < a) :
    lay.muAddr a b + 8 * FP_L_MU ≤ lay.sb := lay.muAddr_add_le_sb ha hb (le_refl FP_L_MU)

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
  hx26 : s.getReg .x26 = BitVec.ofNat 64 lay.muStore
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

end HermiteSVP.Gen

end _mod_Submission_FPHelpers

section _mod_Submission_GenFPGram

/-!
# Verified Exact Multi-Limb Gram Inner Product (`fp_gram_dot`, 792..849)

Computes `getS s' (lay.slot 15) FP_L_W = gramMat B ⟨a, ha⟩ ⟨b, hb⟩` using narrow `FP_L_B × FP_L_B`
signed multiplications accumulated in `2 * FP_L_B + 1` limbs and sign-extended to `FP_L_W` limbs.
Parameterized strictly by `FP_*` constants so it compiles unchanged across all Layer 1 tracks.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Memory footprint modified inside `fg_lp_loop` (excludes `sb + 16` saved `ra`). -/
def FPGramLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 216 ∨ a = lay.sb + 224 ∨ a = lay.sb + 232 ∨
  MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.slot 11) ∨
  InRange a (lay.slot 15) (lay.slot 18)

/-- Memory footprint modified by `fp_gram_dot` (disjoint from `B`, `Btmp`, `D`, `R_row`, `MU_row`, `MU`, `T_ONE`,
and header slots `0, 8, 64..120`). -/
def FPGramMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 16 ∨ FPGramLoopMod lay a

private theorem not_fpGramLoopMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (_hr : r < k) (_hc : c < k) (_ht : t < FP_L_B) :
    ¬FPGramLoopMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hge : lay.bBase ≤ lay.bAddr r c + 8 * t := by
    simp only [FPLayout.bAddr]; omega
  simp only [FPGramLoopMod, MulsHdr, InRange, FPLayout.slot, FPLayout.bBase, FPLayout.tb] at h hge
  rcases h with h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpGramLoopMod_sb16 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) : ¬FPGramLoopMod lay (lay.sb + 16) := by
  intro h
  simp only [FPGramLoopMod, MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpGramMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    ¬FPGramMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  rcases h with h | h
  · have hge : lay.bBase ≤ lay.bAddr r c + 8 * t := by simp only [FPLayout.bAddr]; omega
    simp only [FPLayout.bBase, FPLayout.tb] at hge; omega
  · exact not_fpGramLoopMod_bAddr lay hr hc ht h

/-- Exact cycle upper bound for one iteration of `fg_lp`. -/
def cyFPGramStep : Nat :=
  40 + (120 + 64 * FP_L_B + FP_L_B * (13 + 21 * FP_L_B)) +
  (7 + 9 * (2 * FP_L_B + 1)) + (4 + 15 * (2 * FP_L_B + 1))

/-- Exact cycle upper bound for `fp_gram_dot`. -/
def cyFPGram (k : Nat) : Nat :=
  30 + (4 + 6 * (2 * FP_L_B + 1)) + k * cyFPGramStep + (7 + 9 * FP_L_W)

private theorem fg_lp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Fin k → Fin k → Int)
    {ra rb : Nat} (hra_lt : ra < k) (hrb_lt : rb < k)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1)) :
    ∀ (rem c : Nat) (s : State),
      c + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fg_lp) →
      FPRegs lay s →
      rdW s (lay.sb + 216) = BitVec.ofNat 64 (lay.bBase + ra * lay.bStride) →
      rdW s (lay.sb + 224) = BitVec.ofNat 64 (lay.bBase + rb * lay.bStride) →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ r j (hr : r < k) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) →
      getS s (lay.slot 15) (2 * FP_L_B + 1) =
        ∑ t ∈ Finset.range c, (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * cyFPGramStep + 2) (rem * cyFPGramStep + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fg_done) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPGramLoopMod lay) ∧
        getS sf (lay.slot 15) (2 * FP_L_B + 1) = gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs216 := hhdr.toRead.word (show 27 < 32 by decide)
  have hs224 := hhdr.toRead.word (show 28 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hLB_le_W : FP_L_B ≤ FP_L_W := by decide
  have h2LB1_le_W : 2 * FP_L_B + 1 ≤ FP_L_W := by decide
  have hLB_pos : 0 < FP_L_B := by decide
  have hk_lt63 : k < 2 ^ 63 := lt_of_le_of_lt lay.hkN (by decide)
  have hsf_ok : BufOk regions (lay.slot 15) (2 * FP_L_B + 1) true :=
    (lay.slot_ok (idx := 15) (w := 1) (by decide)).sub (off := 0) (n := 2 * FP_L_B + 1) (by omega)
  have htg_2LB_ok : BufOk regions (lay.slot 16) (2 * FP_L_B) true :=
    (lay.slot_ok (idx := 16) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_B) (by omega)
  have htg_2LB1_ok : BufOk regions (lay.slot 16) (2 * FP_L_B + 1) true :=
    (lay.slot_ok (idx := 16) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_B + 1) (by omega)
  have hsa_ok : BufOk regions (lay.tb + 9 * (8 * FP_L_B)) FP_L_B true := by
    have h := lay.hsb_ok.sub (off := 32 + 9 * FP_L_B) (n := FP_L_B) (by omega)
    have ha : lay.sb + 8 * (32 + 9 * FP_L_B) = lay.tb + 9 * (8 * FP_L_B) := by simp only [FPLayout.tb]; ring
    rwa [ha] at h
  have hsb_ok : BufOk regions (lay.tb + 10 * (8 * FP_L_B)) FP_L_B true := by
    have h := lay.hsb_ok.sub (off := 32 + 10 * FP_L_B) (n := FP_L_B) (by omega)
    have ha : lay.sb + 8 * (32 + 10 * FP_L_B) = lay.tb + 10 * (8 * FP_L_B) := by simp only [FPLayout.tb]; ring
    rwa [ha] at h
  intro rem
  induction rem with
  | zero =>
    intro c s hck hpc hregs _ _ h232 _ hacc
    -- 806: LD x5, 232(x21)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 806) (addr := lay.sb + 232) (by omega) hpc dec_806
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    -- 807: BGE x5, x8, fg_done (841) (taken since c = k)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 807) (target := 841) (by omega) hpc1 dec_807
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 807) (off := 136) (target := 841) (by decide) (by omega)))
    have hregs2 : FPRegs lay s2 :=
      { hx8 := (hr2 .x8).trans ((hr1 .x8 (by decide)).trans hregs.hx8)
        hx9 := (hr2 .x9).trans ((hr1 .x9 (by decide)).trans hregs.hx9)
        hx18 := (hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18)
        hx19 := (hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)
        hx20 := (hr2 .x20).trans ((hr1 .x20 (by decide)).trans hregs.hx20)
        hx21 := (hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)
        hx22 := (hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22)
        hx23 := (hr2 .x23).trans ((hr1 .x23 (by decide)).trans hregs.hx23)
        hx24 := (hr2 .x24).trans ((hr1 .x24 (by decide)).trans hregs.hx24)
        hx25 := (hr2 .x25).trans ((hr1 .x25 (by decide)).trans hregs.hx25)
        hx26 := (hr2 .x26).trans ((hr1 .x26 (by decide)).trans hregs.hx26)
        hx27 := (hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27) }
    have hgram : ∑ t ∈ Finset.range c, (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) =
        gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
      have hce : c = k := by omega
      rw [hce]
      unfold gramMat
      simp only [Matrix.of_apply]
      have hconv : ∑ t : Fin k, B ⟨ra, hra_lt⟩ t * B ⟨rb, hrb_lt⟩ t =
          ∑ t : Fin k, (if ht : t.val < k then B ⟨ra, hra_lt⟩ ⟨t.val, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t.val, ht⟩ else 0) :=
        Finset.sum_congr rfl fun t _ => by simp [t.isLt]
      rw [hconv, Fin.sum_univ_eq_sum_range (fun t => if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) k]
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, hregs2, MemExcept.of_mem_eq (hm2.trans hm1) _, ?_⟩
    have hm_eq : getS s2 (lay.slot 15) (2 * FP_L_B + 1) = getS s (lay.slot 15) (2 * FP_L_B + 1) :=
      getS_of_mem_eq (hm2.trans hm1) _ _
    rw [hm_eq, hacc, hgram]
  | succ rem ih =>
    intro c s hck hpc hregs h216 h224 h232 hB_mem hacc
    have hck_lt : c < k := by omega
    have hpa_ok := (lay.bAddr_ok hra_lt hck_lt).toRead
    have hpb_ok := (lay.bAddr_ok hrb_lt hck_lt).toRead
    -- 806: LD x5, 232(x21) -> c
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 806) (addr := lay.sb + 232) (by omega) hpc dec_806
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    -- 807: BGE x5, x8, fg_done (not taken since c < k)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 807) (target := 808) (by omega) hpc1 dec_807
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck_lt hk_lt63, hpc1, pc_add4]; rfl)
    -- 808: ADDI x6, x0, 8*FP_L_B
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (idx := 808) (rd := .x6) (rd_nat := 8 * FP_L_B)
      (by omega) hpc2 dec_808 (by decide) (by decide) (by decide)
    -- 809: MUL x6, x5, x6 -> c * (8 * FP_L_B)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 809) (rd := .x6)
      (by omega) hpc3 dec_809 ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))) hx6_3 (by decide)
    -- 810: LD x7, 216(x21)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 810) (addr := lay.sb + 216) (by omega) hpc4 dec_810
      (by rw [(hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21))),
        show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
      hs216.1 hs216.2.1 hs216.2.2 (by decide)
    -- 811: ADD x11, x7, x6 -> lay.bAddr ra c
    obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_add_nat_ex (idx := 811) (rd := .x11)
      (by omega) hpc5 dec_811 (by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), h216])
      ((hr5 .x6 (by decide)).trans hx6_4) (by decide)
    -- 812: LD x7, 224(x21)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
      (idx := 812) (addr := lay.sb + 224) (by omega) hpc6 dec_812
      (by rw [(hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21))))),
        show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
      hs224.1 hs224.2.1 hs224.2.2 (by decide)
    -- 813: ADD x12, x7, x6 -> lay.bAddr rb c
    obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_add_nat_ex (idx := 813) (rd := .x12)
      (by omega) hpc7 dec_813 (by rw [hx7_7, rdW_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))), h224])
      ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans hx6_4))) (by decide)
    -- 814..816: taddr(x10, 16) -> lay.slot 16
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_li_nat_ex (idx := 814) (rd := .x10) (rd_nat := 16)
      (by omega) hpc8 dec_814 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_mul_nat_ex (idx := 815) (rd := .x10)
      (by omega) hpc9 dec_815 hx10_9
      ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))))))))
      (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_add_nat_ex (idx := 816) (rd := .x10)
      (by omega) hpc10 dec_816
      ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22))))))))))
      hx10_10 (by decide)
    -- 817: ADDI x13, x0, FP_L_B
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (idx := 817) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc11 dec_817 (by decide) (by decide) (by decide)
    -- 818: ADDI x18, x0, 8*FP_L_B
    obtain ⟨s13, r13, hpc13, hm13, hx18_13, hr13⟩ := step_li_nat_ex (idx := 818) (rd := .x18) (rd_nat := 8 * FP_L_B)
      (by omega) hpc12 dec_818 (by decide) (by decide) (by decide)
    -- 819: JAL x1, bi_mul_s (269)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 819) (target := 269) (rd := .x1) (by omega) hpc13 dec_819
      (pc_jal_bwd (idx := 819) (off := 2094952) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    have hregs14_keep : ∀ r, IsCalleeSaved r → r ≠ .x18 → r ≠ .x1 → s14.getReg r = s.getReg r := fun r hr h18 h1 => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr14 r h1).trans ((hr13 r h18).trans ((hr12 r hne.2.2.2.2.2.2).trans ((hr11 r hne.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans ((hr9 r hne.2.2.2.1).trans ((hr8 r hne.2.2.2.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.2.2.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1)))))))))))))
    -- Call bi_mul_s(lay.slot 16, lay.bAddr ra c, lay.bAddr rb c, FP_L_B)
    have hbA_ge : lay.bBase ≤ lay.bAddr ra c := by simp only [FPLayout.bAddr]; omega
    have hbB_ge : lay.bBase ≤ lay.bAddr rb c := by simp only [FPLayout.bAddr]; omega
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, hmul15⟩ := run_bi_mul_s (regions := regions) (s := s14)
      (dst := lay.slot 16) (pa := lay.bAddr ra c) (pb := lay.bAddr rb c) (L := FP_L_B)
      (sb := lay.sb) (tb := lay.tb) (ret := 820)
      htg_2LB_ok hpa_ok hpb_ok hsa_ok hsb_ok hhdr hLB_pos (by decide) (by omega)
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.bBase] at hbA_ge; omega))
      (Or.inl (by simp only [FPLayout.bBase] at hbB_ge; omega))
      (Or.inl (by simp only [FPLayout.bBase] at hbB_ge; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.bBase, FPLayout.tb] at hbA_ge; omega))
      (Or.inr (by simp only [FPLayout.bBase, FPLayout.tb] at hbB_ge; omega))
      hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11)))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans hx11_6))))))))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans hx12_8))))))
      ((hr14 .x13 (by decide)).trans ((hr13 .x13 (by decide)).trans hx13_12))
      ((hr14 .x18 (by decide)).trans hx18_13)
      ((hregs14_keep .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx21)
      ((hregs14_keep .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx22)
    -- 820: SLLI x18, x9, 3 -> restores s2 = 8 * FP_L_W!
    obtain ⟨s16, r16, hpc16, hm16, hx18_16, hr16⟩ := step_slli3_nat_ex (idx := 820) (rd := .x18)
      (by omega) hpc15 dec_820 ((hreg15 .x9 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx9))
      (by decide) (by decide)
    have hregs16 : FPRegs lay s16 :=
      { hx8 := (hr16 .x8 (by decide)).trans ((hreg15 .x8 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx8))
        hx9 := (hr16 .x9 (by decide)).trans ((hreg15 .x9 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx9))
        hx18 := hx18_16
        hx19 := (hr16 .x19 (by decide)).trans ((hreg15 .x19 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx19))
        hx20 := (hr16 .x20 (by decide)).trans ((hreg15 .x20 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x20 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx20))
        hx21 := (hr16 .x21 (by decide)).trans ((hreg15 .x21 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx21))
        hx22 := (hr16 .x22 (by decide)).trans ((hreg15 .x22 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx22))
        hx23 := (hr16 .x23 (by decide)).trans ((hreg15 .x23 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x23 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx23))
        hx24 := (hr16 .x24 (by decide)).trans ((hreg15 .x24 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x24 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx24))
        hx25 := (hr16 .x25 (by decide)).trans ((hreg15 .x25 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x25 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx25))
        hx26 := (hr16 .x26 (by decide)).trans ((hreg15 .x26 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x26 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx26))
        hx27 := (hr16 .x27 (by decide)).trans ((hreg15 .x27 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx27)) }
    -- 821..827: bi_sext(slot 16, slot 16, 2*FP_L_B, 2*FP_L_B + 1)
    obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_li_nat_ex (idx := 821) (rd := .x10) (rd_nat := 16)
      (by omega) hpc16 dec_821 (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_mul_nat_ex (idx := 822) (rd := .x10)
      (by omega) hpc17 dec_822 hx10_17 ((hr17 .x18 (by decide)).trans hregs16.hx18) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_add_nat_ex (idx := 823) (rd := .x10)
      (by omega) hpc18 dec_823 ((hr18 .x22 (by decide)).trans ((hr17 .x22 (by decide)).trans hregs16.hx22)) hx10_18 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 824) (rd := .x11) (off := 0)
      (by omega) hpc19 dec_824 hx10_19 (by decide) (by decide) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_li_nat_ex (idx := 825) (rd := .x12) (rd_nat := 2 * FP_L_B)
      (by omega) hpc20 dec_825 (by decide) (by decide) (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_li_nat_ex (idx := 826) (rd := .x13) (rd_nat := 2 * FP_L_B + 1)
      (by omega) hpc21 dec_826 (by decide) (by decide) (by decide)
    obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (regions := regions) (s := s22)
      (idx := 827) (target := 773) (rd := .x1) (by omega) hpc22 dec_827
      (pc_jal_bwd (idx := 827) (off := 2096936) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    obtain ⟨s24, r24, hpc24, hreg24, hmem24, _, hsext24, _⟩ := run_bi_sext (regions := regions) (s := s23)
      (dst := lay.slot 16) (src := lay.slot 16) (Ls := 2 * FP_L_B) (Ld := 2 * FP_L_B + 1) (ret := 828)
      htg_2LB1_ok htg_2LB_ok.toRead (Or.inl rfl) (by omega) (by omega) (by decide) (by decide) (by omega)
      hpc23 hx1_23
      ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19))))
      ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans (by simpa only [FPLayout.slot, add_zero] using hx11_20))))
      ((hr23 .x12 (by decide)).trans ((hr22 .x12 (by decide)).trans hx12_21))
      ((hr23 .x13 (by decide)).trans hx13_22)
    have hregs24 : FPRegs lay s24 :=
      FPRegs.of_leaf hreg24
        (FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr23 r hne.2.2.2.2).trans ((hr22 r hne.2.2.2.1).trans ((hr21 r hne.2.2.1).trans ((hr20 r hne.2.1).trans ((hr19 r hne.1).trans ((hr18 r hne.1).trans (hr17 r hne.1))))))) hregs16)
    -- 828..836: bi_add(slot 15, slot 15, slot 16, 2*FP_L_B + 1)
    obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_li_nat_ex (idx := 828) (rd := .x10) (rd_nat := 15)
      (by omega) hpc24 dec_828 (by decide) (by decide) (by decide)
    obtain ⟨s26, r26, hpc26, hm26, hx10_26, hr26⟩ := step_mul_nat_ex (idx := 829) (rd := .x10)
      (by omega) hpc25 dec_829 hx10_25 ((hr25 .x18 (by decide)).trans hregs24.hx18) (by decide)
    obtain ⟨s27, r27, hpc27, hm27, hx10_27, hr27⟩ := step_add_nat_ex (idx := 830) (rd := .x10)
      (by omega) hpc26 dec_830 ((hr26 .x22 (by decide)).trans ((hr25 .x22 (by decide)).trans hregs24.hx22)) hx10_26 (by decide)
    obtain ⟨s28, r28, hpc28, hm28, hx11_28, hr28⟩ := step_addi_nat_ex (idx := 831) (rd := .x11) (off := 0)
      (by omega) hpc27 dec_831 hx10_27 (by decide) (by decide) (by decide)
    obtain ⟨s29, r29, hpc29, hm29, hx12_29, hr29⟩ := step_li_nat_ex (idx := 832) (rd := .x12) (rd_nat := 16)
      (by omega) hpc28 dec_832 (by decide) (by decide) (by decide)
    obtain ⟨s30, r30, hpc30, hm30, hx12_30, hr30⟩ := step_mul_nat_ex (idx := 833) (rd := .x12)
      (by omega) hpc29 dec_833 hx12_29
      ((hr29 .x18 (by decide)).trans ((hr28 .x18 (by decide)).trans ((hr27 .x18 (by decide)).trans ((hr26 .x18 (by decide)).trans ((hr25 .x18 (by decide)).trans hregs24.hx18))))) (by decide)
    obtain ⟨s31, r31, hpc31, hm31, hx12_31, hr31⟩ := step_add_nat_ex (idx := 834) (rd := .x12)
      (by omega) hpc30 dec_834
      ((hr30 .x22 (by decide)).trans ((hr29 .x22 (by decide)).trans ((hr28 .x22 (by decide)).trans ((hr27 .x22 (by decide)).trans ((hr26 .x22 (by decide)).trans ((hr25 .x22 (by decide)).trans hregs24.hx22))))))
      hx12_30 (by decide)
    obtain ⟨s32, r32, hpc32, hm32, hx13_32, hr32⟩ := step_li_nat_ex (idx := 835) (rd := .x13) (rd_nat := 2 * FP_L_B + 1)
      (by omega) hpc31 dec_835 (by decide) (by decide) (by decide)
    obtain ⟨s33, r33, hpc33, hm33, hx1_33, hr33⟩ := step_jal_ex (regions := regions) (s := s32)
      (idx := 836) (target := 133) (rd := .x1) (by omega) hpc32 dec_836
      (pc_jal_bwd (idx := 836) (off := 2094340) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
    obtain ⟨s34, r34, hpc34, hreg34, hmem34, hadd34⟩ := run_bi_add (regions := regions) (s := s33)
      (dst := lay.slot 15) (pa := lay.slot 15) (pb := lay.slot 16) (L := 2 * FP_L_B + 1) (ret := 837)
      hsf_ok hsf_ok.toRead htg_2LB1_ok.toRead (Or.inl rfl)
      (Or.inr (Or.inl (by simp only [FPLayout.slot, FPLayout.tb]; omega))) (by decide) (by omega)
      hpc33 hx1_33
      ((hr33 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans ((hr29 .x10 (by decide)).trans ((hr28 .x10 (by decide)).trans hx10_27))))))
      ((hr33 .x11 (by decide)).trans ((hr32 .x11 (by decide)).trans ((hr31 .x11 (by decide)).trans ((hr30 .x11 (by decide)).trans ((hr29 .x11 (by decide)).trans (by simpa only [FPLayout.slot, add_zero] using hx11_28))))))
      ((hr33 .x12 (by decide)).trans ((hr32 .x12 (by decide)).trans hx12_31))
      ((hr33 .x13 (by decide)).trans hx13_32)
    have hregs34 : FPRegs lay s34 :=
      FPRegs.of_leaf hreg34
        (FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr33 r hne.2.2.2.2).trans ((hr32 r hne.2.2.2.1).trans ((hr31 r hne.2.2.1).trans ((hr30 r hne.2.2.1).trans ((hr29 r hne.2.2.1).trans ((hr28 r hne.2.1).trans ((hr27 r hne.1).trans ((hr26 r hne.1).trans (hr25 r hne.1))))))))) hregs24)
    -- 837..840: c := c + 1; j fg_lp
    obtain ⟨s35, r35, hpc35, hm35, hx5_35, hr35⟩ := step_ld_ex (regions := regions) (s := s34)
      (idx := 837) (addr := lay.sb + 232) (by omega) hpc34 dec_837
      (by rw [hregs34.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s36, r36, hpc36, hm36, hx5_36, hr36⟩ := step_addi_nat_ex (idx := 838) (rd := .x5) (off := 1)
      (by omega) hpc35 dec_838 (by
        rw [hx5_35]
        have h232_15 : rdW s15 (lay.sb + 232) = rdW s14 (lay.sb + 232) :=
          hmem15 (lay.sb + 232) (by omega) (by
            simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb]; intro h; rcases h with h|h|h
            · omega
            · rcases h with h|h|h|h <;> omega
            · omega)
        have h232_24 : rdW s24 (lay.sb + 232) = rdW s23 (lay.sb + 232) :=
          hmem24.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)
        have h232_34 : rdW s34 (lay.sb + 232) = rdW s33 (lay.sb + 232) :=
          hmem34.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)
        have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
        have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
        rw [h232_34, rdW_of_mem_eq hm33_24, h232_24, rdW_of_mem_eq hm23_15, h232_15, rdW_of_mem_eq hm14_s, h232])
      (by decide) (by decide) (by decide)
    obtain ⟨s37, r37, hpc37, hwr37, hfr37, hr37⟩ := step_sd_ex (regions := regions) (s := s36)
      (idx := 839) (addr := lay.sb + 232) (by omega) hpc36 dec_839
      (by rw [(hr36 .x21 (by decide)).trans ((hr35 .x21 (by decide)).trans hregs34.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s38, r38, hpc38, hm38, hr38⟩ := step_j_ex (regions := regions) (s := s37)
      (idx := 840) (target := 806) (by omega) hpc37 dec_840
      (pc_jal_bwd (idx := 840) (off := 2097016) (target := 806) (by decide) (by decide) (by omega) (by omega))
    -- Frame MemExcept s s38 (FPGramLoopMod lay)
    have hmem_step : MemExcept s s38 (FPGramLoopMod lay) := by
      have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
      have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
      have h15 : MemExcept s14 s15 (FPGramLoopMod lay) := hmem15.mono fun a ha => by
        simp only [FPGramLoopMod, InRange, FPLayout.slot, FPLayout.tb] at ha ⊢
        rcases ha with ha|ha|ha
        · right; right; right; right; right; omega
        · right; right; right; left; exact ha
        · right; right; right; right; left; omega
      have h24 : MemExcept s23 s24 (FPGramLoopMod lay) := (MemExcept.of_memOnlyIn_range hmem24).mono fun a ha => by
        simp only [FPGramLoopMod, InRange, FPLayout.slot, FPLayout.tb] at ha ⊢
        right; right; right; right; right; omega
      have h34 : MemExcept s33 s34 (FPGramLoopMod lay) := (MemExcept.of_memOnlyIn_range hmem34).mono fun a ha => by
        simp only [FPGramLoopMod, InRange, FPLayout.slot, FPLayout.tb] at ha ⊢
        right; right; right; right; right; omega
      have h37 : MemExcept s36 s37 (FPGramLoopMod lay) := fun a halt hnot =>
        hfr37 a halt (fun heq => hnot (by subst heq; right; right; left; rfl))
      exact (((MemExcept.of_mem_eq hm14_s _).trans h15).trans ((MemExcept.of_mem_eq hm23_15 _).trans h24)).trans
        (((MemExcept.of_mem_eq hm33_24 _).trans h34).trans
          (((MemExcept.of_mem_eq (hm36.trans hm35) _).trans h37).trans (MemExcept.of_mem_eq hm38 _)))
    -- Arithmetic value of updated accumulator at slot 15
    have hacc_next : getS s38 (lay.slot 15) (2 * FP_L_B + 1) =
        ∑ t ∈ Finset.range (c + 1), (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) := by
      have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
      have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
      have hpa_val : getS s14 (lay.bAddr ra c) FP_L_B = B ⟨ra, hra_lt⟩ ⟨c, hck_lt⟩ := by
        rw [getS_of_mem_eq hm14_s]; exact hB_mem ra c hra_lt hck_lt
      have hpb_val : getS s14 (lay.bAddr rb c) FP_L_B = B ⟨rb, hrb_lt⟩ ⟨c, hck_lt⟩ := by
        rw [getS_of_mem_eq hm14_s]; exact hB_mem rb c hrb_lt hck_lt
      have htg_24 : getS s24 (lay.slot 16) (2 * FP_L_B + 1) = B ⟨ra, hra_lt⟩ ⟨c, hck_lt⟩ * B ⟨rb, hrb_lt⟩ ⟨c, hck_lt⟩ := by
        rw [hsext24 (by omega), getS_of_mem_eq hm23_15, hmul15, hpa_val, hpb_val]
      have htg_33 : getS s33 (lay.slot 16) (2 * FP_L_B + 1) = B ⟨ra, hra_lt⟩ ⟨c, hck_lt⟩ * B ⟨rb, hrb_lt⟩ ⟨c, hck_lt⟩ := by
        rw [getS_of_mem_eq hm33_24, htg_24]
      have hsf_33 : getS s33 (lay.slot 15) (2 * FP_L_B + 1) = getS s (lay.slot 15) (2 * FP_L_B + 1) := by
        rw [getS_of_mem_eq hm33_24]
        rw [hmem24.getS_eq hsf_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot]; omega))]
        rw [getS_of_mem_eq hm23_15]
        rw [hmem15.getS_eq hsf_ok.lt_pow64 (fun t ht => by
          simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb]; intro h; rcases h with h|h|h
          · omega
          · rcases h with h|h|h|h <;> omega
          · omega)]
        exact getS_of_mem_eq hm14_s _ _
      have hsum_abs : |getS s33 (lay.slot 15) (2 * FP_L_B + 1) + getS s33 (lay.slot 16) (2 * FP_L_B + 1)| ≤
          ((c + 1 : Nat) : Int) * Bmax ^ 2 := by
        rw [hsf_33, hacc, htg_33]
        have hstep_sum : (∑ t ∈ Finset.range c, (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0)) +
            B ⟨ra, hra_lt⟩ ⟨c, hck_lt⟩ * B ⟨rb, hrb_lt⟩ ⟨c, hck_lt⟩ =
            ∑ t ∈ Finset.range (c + 1), (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) := by
          rw [Finset.sum_range_succ]; simp [hck_lt]
        rw [hstep_sum]
        calc |∑ t ∈ Finset.range (c + 1), if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0|
            ≤ ∑ t ∈ Finset.range (c + 1), |if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Finset.range (c + 1), Bmax ^ 2 := Finset.sum_le_sum fun t ht => by
              have htk : t < k := by have := Finset.mem_range.mp ht; omega
              simp only [htk, dite_true, abs_mul, sq]
              exact mul_le_mul (hB_bnd _ _) (hB_bnd _ _) (abs_nonneg _) hBmax_nn
          _ = ((c + 1 : Nat) : Int) * Bmax ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hck1 : ((c + 1 : Nat) : Int) * Bmax ^ 2 ≤ (k : Int) * Bmax ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show c + 1 ≤ k by omega)) (sq_nonneg _)
      have hfit := abs_le.mp (hsum_abs.trans (hck1.trans hsum_fit.le))
      have hlt_hi : getS s33 (lay.slot 15) (2 * FP_L_B + 1) + getS s33 (lay.slot 16) (2 * FP_L_B + 1) <
          2 ^ (64 * (2 * FP_L_B + 1) - 1) :=
        lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (hsum_abs.trans hck1) hsum_fit)
      have h34_eq := getS_add_of_bi_add (by omega) hadd34 (by linarith [hfit.1]) hlt_hi
      have h38_34 : getS s38 (lay.slot 15) (2 * FP_L_B + 1) = getS s34 (lay.slot 15) (2 * FP_L_B + 1) := by
        apply getS_congr; intro t ht
        have hne : lay.slot 15 + 8 * t ≠ lay.sb + 232 := by simp only [FPLayout.slot, FPLayout.tb]; omega
        simp only [rdW, MachineState.getMem, hm38]
        have := hfr37 (lay.slot 15 + 8 * t) (by have := hsf_ok.lt_pow64; omega) hne
        simp only [rdW, MachineState.getMem, hm36, hm35] at this ⊢
        exact this
      rw [h38_34, h34_eq, hsf_33, hacc, htg_33, Finset.sum_range_succ]
      simp [hck_lt]
    have hregs38 : FPRegs lay s38 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr38 r).trans ((hr37 r).trans ((hr36 r hne5).trans (hr35 r hne5)))) hregs34
    have h216_38 : rdW s38 (lay.sb + 216) = BitVec.ofNat 64 (lay.bBase + ra * lay.bStride) := by
      have h15_eq : rdW s15 (lay.sb + 216) = rdW s14 (lay.sb + 216) :=
        hmem15 (lay.sb + 216) (by omega) (by simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb]; rintro (h|h|h) <;> omega)
      have h24_eq : rdW s24 (lay.sb + 216) = rdW s23 (lay.sb + 216) :=
        hmem24.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)
      have h34_eq : rdW s34 (lay.sb + 216) = rdW s33 (lay.sb + 216) :=
        hmem34.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)
      have h37_eq : rdW s37 (lay.sb + 216) = rdW s36 (lay.sb + 216) := hfr37 (lay.sb + 216) (by omega) (by omega)
      have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
      have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
      rw [rdW_of_mem_eq hm38, h37_eq, rdW_of_mem_eq (hm36.trans hm35),
          h34_eq, rdW_of_mem_eq hm33_24, h24_eq, rdW_of_mem_eq hm23_15, h15_eq, rdW_of_mem_eq hm14_s, h216]
    have h224_38 : rdW s38 (lay.sb + 224) = BitVec.ofNat 64 (lay.bBase + rb * lay.bStride) := by
      have h15_eq : rdW s15 (lay.sb + 224) = rdW s14 (lay.sb + 224) :=
        hmem15 (lay.sb + 224) (by omega) (by simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb]; rintro (h|h|h) <;> omega)
      have h24_eq : rdW s24 (lay.sb + 224) = rdW s23 (lay.sb + 224) :=
        hmem24.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)
      have h34_eq : rdW s34 (lay.sb + 224) = rdW s33 (lay.sb + 224) :=
        hmem34.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)
      have h37_eq : rdW s37 (lay.sb + 224) = rdW s36 (lay.sb + 224) := hfr37 (lay.sb + 224) (by omega) (by omega)
      have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
      have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
      rw [rdW_of_mem_eq hm38, h37_eq, rdW_of_mem_eq (hm36.trans hm35),
          h34_eq, rdW_of_mem_eq hm33_24, h24_eq, rdW_of_mem_eq hm23_15, h15_eq, rdW_of_mem_eq hm14_s, h224]
    have h232_38 : rdW s38 (lay.sb + 232) = BitVec.ofNat 64 (c + 1) := by
      rw [rdW_of_mem_eq hm38]; exact hwr37.trans hx5_36
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, haccf⟩ := ih (c + 1) s38 (by omega) hpc38 hregs38 h216_38 h224_38 h232_38
      (fun r j hr hj => by
        rw [hmem_step.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => not_fpGramLoopMod_bAddr lay hr hj ht)]
        exact hB_mem r j hr hj)
      hacc_next
    have hrun_pre := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hrun_mid := (((((((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)
    have hrun_add := ((((((((GuardedRunsLe.of_exact r25).thenDo (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)
    have hrun_tail := (((GuardedRunsLe.of_exact r35).thenDo (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)).thenDo (GuardedRunsLe.of_exact r38)
    have hmax : max (2 * FP_L_B) (2 * FP_L_B + 1) = 2 * FP_L_B + 1 := by omega
    have hrun_body := (((((hrun_pre.thenDo r15).thenDo hrun_mid).thenDo r24).thenDo hrun_add).thenDo r34).thenDo hrun_tail
    refine ⟨sf, (hrun_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul]; unfold cyFPGramStep; omega) (by rw [hmax, add_mul, one_mul]; unfold cyFPGramStep; omega),
      hpcf, hregsf, hmem_step.trans hmemf, haccf⟩

/-- Full verified `fp_gram_dot` (792..849): writes exact `FP_L_W`-limb signed `gramMat B ⟨ra, _⟩ ⟨rb, _⟩`
into `lay.slot 15`, preserving `FPRegs lay` and framing all writes inside `FPGramMod lay`. -/
theorem run_fp_gram_dot {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Fin k → Fin k → Int)
    {s : State} {ra rb ret : Nat} (hra_lt : ra < k) (hrb_lt : rb < k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_gram_dot))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ra)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rb)
    (hregs : FPRegs lay s)
    (hB_mem : ∀ r j (hr : r < k) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPGram k) (cyFPGram k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPGramMod lay) ∧
      getS sf (lay.slot 15) FP_L_W = gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs16w := hhdr.word (show 2 < 32 by decide)
  have hs16r := hhdr.toRead.word (show 2 < 32 by decide)
  have hs216w := hhdr.word (show 27 < 32 by decide)
  have hs224w := hhdr.word (show 28 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have h2LB1_le_W : 2 * FP_L_B + 1 ≤ FP_L_W := by decide
  have hsf_2LB1_ok : BufOk regions (lay.slot 15) (2 * FP_L_B + 1) true :=
    (lay.slot_ok (idx := 15) (w := 1) (by decide)).sub (off := 0) (n := 2 * FP_L_B + 1) (by omega)
  have hsf_W_ok : BufOk regions (lay.slot 15) FP_L_W true :=
    lay.slot_ok (idx := 15) (w := 1) (by decide)
  -- 792: SD x1, 16(x21)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s)
    (idx := 792) (addr := lay.sb + 16) (by omega) hpc dec_792
    (by rw [hregs.hx21, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    hs16w.1 hs16w.2.1 hs16w.2.2
  -- 793..795: sb+216 := bBase + ra * bStride
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_mul_nat_ex (idx := 793) (rd := .x5)
    (by omega) hpc1 dec_793 ((hr1 .x10).trans hx10) ((hr1 .x27).trans hregs.hx27) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_add_nat_ex (idx := 794) (rd := .x5)
    (by omega) hpc2 dec_794 ((hr2 .x19 (by decide)).trans ((hr1 .x19).trans hregs.hx19)) hx5_2 (by decide)
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
    (idx := 795) (addr := lay.sb + 216) (by omega) hpc3 dec_795
    (by rw [(hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hregs.hx21)),
      show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
    hs216w.1 hs216w.2.1 hs216w.2.2
  -- 796..798: sb+224 := bBase + rb * bStride
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (idx := 796) (rd := .x5)
    (by omega) hpc4 dec_796
    ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11))))
    ((hr4 .x27).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27).trans hregs.hx27)))) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (idx := 797) (rd := .x5)
    (by omega) hpc5 dec_797
    ((hr5 .x19 (by decide)).trans ((hr4 .x19).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19).trans hregs.hx19)))))
    hx5_5 (by decide)
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
    (idx := 798) (addr := lay.sb + 224) (by omega) hpc6 dec_798
    (by rw [(hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hregs.hx21))))),
      show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
    hs224w.1 hs224w.2.1 hs224w.2.2
  have hregs7 : FPRegs lay s7 :=
    FPRegs.of_calleeSaved (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 r).trans ((hr6 r hne5).trans ((hr5 r hne5).trans ((hr4 r).trans ((hr3 r hne5).trans ((hr2 r hne5).trans (hr1 r))))))) hregs
  -- 799..803: bi_zero(slot 15, 2*FP_L_B + 1)
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (idx := 799) (rd := .x10) (rd_nat := 15)
    (by omega) hpc7 dec_799 (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_mul_nat_ex (idx := 800) (rd := .x10)
    (by omega) hpc8 dec_800 hx10_8 ((hr8 .x18 (by decide)).trans hregs7.hx18) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_add_nat_ex (idx := 801) (rd := .x10)
    (by omega) hpc9 dec_801 ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans hregs7.hx22)) hx10_9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_li_nat_ex (idx := 802) (rd := .x11) (rd_nat := 2 * FP_L_B + 1)
    (by omega) hpc10 dec_802 (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
    (idx := 803) (target := 91) (rd := .x1) (by omega) hpc11 dec_803
    (pc_jal_bwd (idx := 803) (off := 2094304) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
  obtain ⟨s13, r13, hpc13, hreg13, hmem13, hzero13⟩ := run_bi_zero (regions := regions) (s := s12)
    (dst := lay.slot 15) (L := 2 * FP_L_B + 1) (ret := 804)
    hsf_2LB1_ok (by decide) (by omega) hpc12 hx1_12
    ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans hx10_10))
    ((hr12 .x11 (by decide)).trans hx11_11)
  have hregs13 : FPRegs lay s13 :=
    FPRegs.of_leaf hreg13
      (FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 r hne.2.2).trans ((hr11 r hne.2.1).trans ((hr10 r hne.1).trans ((hr9 r hne.1).trans (hr8 r hne.1))))) hregs7)
  -- 804..805: sb+232 := 0
  obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_li_nat_ex (idx := 804) (rd := .x5) (rd_nat := 0)
    (by omega) hpc13 dec_804 (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hwr15, hfr15, hr15⟩ := step_sd_ex (regions := regions) (s := s14)
    (idx := 805) (addr := lay.sb + 232) (by omega) hpc14 dec_805
    (by rw [(hr14 .x21 (by decide)).trans hregs13.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs15 : FPRegs lay s15 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr15 r).trans (hr14 r hne5)) hregs13
  have hm12_7 : s12.mem = s7.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))
  have hmem_pre : MemExcept s s15 (FPGramMod lay) := by
    have h1 : MemExcept s s1 (FPGramMod lay) := fun a halt hnot => hfr1 a halt (fun heq => hnot (by subst heq; left; rfl))
    have h4 : MemExcept s3 s4 (FPGramMod lay) := fun a halt hnot => hfr4 a halt (fun heq => hnot (by subst heq; right; left; rfl))
    have h7 : MemExcept s6 s7 (FPGramMod lay) := fun a halt hnot => hfr7 a halt (fun heq => hnot (by subst heq; right; right; left; rfl))
    have h13 : MemExcept s12 s13 (FPGramMod lay) := (MemExcept.of_memOnlyIn_range hmem13).mono fun a ha => by
      simp only [FPGramMod, FPGramLoopMod, InRange, FPLayout.slot, FPLayout.tb] at ha ⊢; right; right; right; right; right; right; omega
    have h15 : MemExcept s14 s15 (FPGramMod lay) := fun a halt hnot => hfr15 a halt (fun heq => hnot (by subst heq; right; right; right; left; rfl))
    exact (((h1.trans ((MemExcept.of_mem_eq (hm3.trans hm2) _).trans h4)).trans
      ((MemExcept.of_mem_eq (hm6.trans hm5) _).trans h7)).trans
      ((MemExcept.of_mem_eq hm12_7 _).trans h13)).trans ((MemExcept.of_mem_eq hm14 _).trans h15)
  have h16_15 : rdW s15 (lay.sb + 16) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr15 (lay.sb + 16) (by omega) (by omega), rdW_of_mem_eq hm14,
        hmem13.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq hm12_7, hfr7 (lay.sb + 16) (by omega) (by omega), rdW_of_mem_eq (hm6.trans hm5),
        hfr4 (lay.sb + 16) (by omega) (by omega), rdW_of_mem_eq (hm3.trans hm2), hwr1, hra]
  have h216_15 : rdW s15 (lay.sb + 216) = BitVec.ofNat 64 (lay.bBase + ra * lay.bStride) := by
    rw [hfr15 (lay.sb + 216) (by omega) (by omega), rdW_of_mem_eq hm14,
        hmem13.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq hm12_7, hfr7 (lay.sb + 216) (by omega) (by omega), rdW_of_mem_eq (hm6.trans hm5), hwr4, hx5_3]
  have h224_15 : rdW s15 (lay.sb + 224) = BitVec.ofNat 64 (lay.bBase + rb * lay.bStride) := by
    rw [hfr15 (lay.sb + 224) (by omega) (by omega), rdW_of_mem_eq hm14,
        hmem13.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq hm12_7, hwr7, hx5_6]
  have hacc0 : getS s15 (lay.slot 15) (2 * FP_L_B + 1) = 0 := by
    have h15_13 : getS s15 (lay.slot 15) (2 * FP_L_B + 1) = getS s13 (lay.slot 15) (2 * FP_L_B + 1) := by
      apply getS_congr; intro t ht
      have := hfr15 (lay.slot 15 + 8 * t) (by have := hsf_2LB1_ok.lt_pow64; omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)
      simp only [rdW, MachineState.getMem, hm14] at this ⊢; exact this
    rw [h15_13]; unfold getS; rw [hzero13]; simp
  -- Run fg_lp_loop!
  obtain ⟨s16, r16, hpc16, hregs16, hmem16, hgram16⟩ :=
    fg_lp_loop lay B hra_lt hrb_lt hBmax_nn hB_bnd hsum_fit k 0 s15 (by omega) hpc15 hregs15
      h216_15 h224_15 (hwr15.trans hx5_14)
      (fun r j hr hj => by rw [hmem_pre.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => not_fpGramMod_bAddr lay hr hj ht)]; exact hB_mem r j hr hj)
      (by simpa using hacc0)
  -- 841..847: bi_sext(slot 15, slot 15, 2*FP_L_B + 1, FP_L_W)
  obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_li_nat_ex (idx := 841) (rd := .x10) (rd_nat := 15)
    (by omega) hpc16 dec_841 (by decide) (by decide) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_mul_nat_ex (idx := 842) (rd := .x10)
    (by omega) hpc17 dec_842 hx10_17 ((hr17 .x18 (by decide)).trans hregs16.hx18) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_add_nat_ex (idx := 843) (rd := .x10)
    (by omega) hpc18 dec_843 ((hr18 .x22 (by decide)).trans ((hr17 .x22 (by decide)).trans hregs16.hx22)) hx10_18 (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 844) (rd := .x11) (off := 0)
    (by omega) hpc19 dec_844 hx10_19 (by decide) (by decide) (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_li_nat_ex (idx := 845) (rd := .x12) (rd_nat := 2 * FP_L_B + 1)
    (by omega) hpc20 dec_845 (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_addi_nat_ex (idx := 846) (rd := .x13) (off := 0)
    (by omega) hpc21 dec_846
    ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans hregs16.hx9)))))
    (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (regions := regions) (s := s22)
    (idx := 847) (target := 773) (rd := .x1) (by omega) hpc22 dec_847
    (pc_jal_bwd (idx := 847) (off := 2096856) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
  obtain ⟨s24, r24, hpc24, hreg24, hmem24, _, hsext24, _⟩ := run_bi_sext (regions := regions) (s := s23)
    (dst := lay.slot 15) (src := lay.slot 15) (Ls := 2 * FP_L_B + 1) (Ld := FP_L_W) (ret := 848)
    hsf_W_ok hsf_2LB1_ok.toRead (Or.inl rfl) (by omega) (by decide) (by decide) (by decide) (by omega)
    hpc23 hx1_23
    ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19))))
    (((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans hx11_20))).trans (by simp [FPLayout.slot]))
    ((hr23 .x12 (by decide)).trans ((hr22 .x12 (by decide)).trans hx12_21))
    ((hr23 .x13 (by decide)).trans (by simpa using hx13_22))
  have hregs24 : FPRegs lay s24 :=
    FPRegs.of_leaf hreg24
      (FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr23 r hne.2.2.2.2).trans ((hr22 r hne.2.2.2.1).trans ((hr21 r hne.2.2.1).trans ((hr20 r hne.2.1).trans ((hr19 r hne.1).trans ((hr18 r hne.1).trans (hr17 r hne.1))))))) hregs16)
  -- 848..849: LD x1, 16(x21); RET
  obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_ld_ex (regions := regions) (s := s24)
    (idx := 848) (addr := lay.sb + 16) (by omega) hpc24 dec_848
    (by rw [hregs24.hx21, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    hs16r.1 hs16r.2.1 hs16r.2.2 (by decide)
  have hm23_16 : s23.mem = s16.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))))
  have h16_24 : rdW s24 (lay.sb + 16) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem24.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq hm23_16,
        hmem16 (lay.sb + 16) (by omega) (not_fpGramLoopMod_sb16 lay), h16_15]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s25)
    (idx := 849) (target := ret) (by omega) hpc25 dec_849 (hx1_25.trans h16_24) hret
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans (hr25 r hne1)) hregs24
  have hmem_all : MemExcept s sf (FPGramMod lay) := by
    have h16m : MemExcept s15 s16 (FPGramMod lay) := hmem16.mono fun _ ha => Or.inr ha
    have h24 : MemExcept s23 s24 (FPGramMod lay) := (MemExcept.of_memOnlyIn_range hmem24).mono fun a ha => by
      simp only [FPGramMod, FPGramLoopMod, InRange, FPLayout.slot, FPLayout.tb] at ha ⊢; right; right; right; right; right; right; omega
    exact ((hmem_pre.trans h16m).trans ((MemExcept.of_mem_eq hm23_16 _).trans h24)).trans (MemExcept.of_mem_eq (hmf.trans hm25) _)
  have hgram_f : getS sf (lay.slot 15) FP_L_W = gramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
    rw [getS_of_mem_eq (hmf.trans hm25), hsext24 h2LB1_le_W, getS_of_mem_eq hm23_16, hgram16]
  have hrun_1 := (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
  have hrun_17_23 := ((((((GuardedRunsLe.of_exact r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)
  have hrun_2 := (((((hrun_1.thenDo r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo r16).thenDo hrun_17_23).thenDo r24
  have hrun_all := (hrun_2.thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact rf)
  have hmax : max (2 * FP_L_B + 1) FP_L_W = FP_L_W := Nat.max_eq_right h2LB1_le_W
  exact ⟨sf, hrun_all.mono (by rw [hmax]; unfold cyFPGram cyFPGramStep; omega) (by rw [hmax]; unfold cyFPGram cyFPGramStep; omega),
    hpcf, hregs_f, hmem_all, hgram_f⟩

end HermiteSVP.Gen

end _mod_Submission_GenFPGram
