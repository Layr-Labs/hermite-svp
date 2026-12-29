import Submission.Common.StepLib

/-!
# Verified Relocatable Multi-Limb Sign-Extension & Shifts (`Step0Shift`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`,
preserving `IsCalleeSaved`, zero hardcoded PCs, zero bare `by simp`:
1. `biSextCode` (17 instrs): sign-extends `L_src`-limb signed int to `L_dst` limbs (`1 ≤ L_src ≤ L_dst`,
   disjoint or in-place!), proving `getS sf dst L_dst = getS s0 src L_src`.
2. `biShlWordsCode` (19 instrs): word-aligned left-shift by `W` words (`disjoint`), proving
   `getU sf dst (L + W) = getU s0 src L * 2^(64*W)` and `getS sf dst (L + W) = getS s0 src L * 2^(64*W)`.
3. `biSarBitsCode` (53 instrs): arbitrary signed arithmetic right-shift by `shiftBits` (`0 ≤ shiftBits < 64*L`,
   disjoint or in-place!), proving exact Euclidean floor division
   `getS sf dst L = getS s0 src L / (2 : Int) ^ shiftBits`!
   Covers `2 * s_p` in `GenFPGramShift`, `>> 384` in Cholesky/LLL/Enum/Dual, `>> 258` for `P = 126`
   `M_Klein`, and `>> 321` for `P = 63` `MU_BABAI`!
-/

set_option autoImplicit false

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem isCalleeSaved_isNotTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem notTemp_ne_x5 {r : Reg} (h : IsNotTemp r) : r ≠ .x5 := h.1
private theorem notTemp_ne_x6 {r : Reg} (h : IsNotTemp r) : r ≠ .x6 := h.2.1
private theorem notTemp_ne_x7 {r : Reg} (h : IsNotTemp r) : r ≠ .x7 := h.2.2.1
private theorem notTemp_ne_x28 {r : Reg} (h : IsNotTemp r) : r ≠ .x28 := h.2.2.2.1

/-- Registers preserved by `biSarBitsCode` (everything except temps `t0..t6` and `a4..a7`). -/
private def IsSarPreserved (r : Reg) : Prop :=
  IsNotTemp r ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17

private instance instDecIsSarPreserved (r : Reg) : Decidable (IsSarPreserved r) := by
  unfold IsSarPreserved; infer_instance

private theorem isCalleeSaved_isSarPreserved {r : Reg} (h : IsCalleeSaved r) : IsSarPreserved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

-- =====================================================================
-- Section 1: Pure Multi-Limb Sign-Extension & Shift Algebra
-- =====================================================================

/-- Geometric sum of `n` consecutive all-ones 64-bit limbs starting at limb `k`. -/
theorem sum_allOnes_limbs (k : Nat) : ∀ n : Nat,
    ∑ i ∈ Finset.range n, (2 ^ 64 - 1) * 2 ^ (64 * (k + i)) =
      2 ^ (64 * (k + n)) - 2 ^ (64 * k) := by
  intro n
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, Nat.add_zero, Nat.sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : 2 ^ (64 * (k + (n + 1))) = 2 ^ 64 * 2 ^ (64 * (k + n)) := by
      rw [show 64 * (k + (n + 1)) = 64 + 64 * (k + n) by omega, Nat.pow_add]
    have hle : 2 ^ (64 * k) ≤ 2 ^ (64 * (k + n)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : (2 ^ 64 - 1) * 2 ^ (64 * (k + n)) + 2 ^ (64 * (k + n)) = 2 ^ 64 * 2 ^ (64 * (k + n)) := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : 2 ^ (64 * (k + n)) ≤ 2 ^ 64 * 2 ^ (64 * (k + n)) :=
        Nat.le_mul_of_pos_left _ (by decide)
      omega
    omega

/-- Sign-extending an `L1`-limb signed value (`1 ≤ L1 ≤ L2`) with `sgn = src[L1-1] >>a 63` preserves `getS`. -/
theorem getS_signExtend_eq {s s' : State} {dst src L1 L2 : Nat}
    (h1 : 1 ≤ L1) (h12 : L1 ≤ L2)
    (hlo : ∀ i < L1, rdW s' (dst + 8 * i) = rdW s (src + 8 * i))
    (hhi : ∀ i, L1 ≤ i → i < L2 →
      rdW s' (dst + 8 * i) = BitVec.sshiftRight (rdW s (src + 8 * (L1 - 1))) 63) :
    getS s' dst L2 = getS s src L1 := by
  have hsplit := getU_split_at s' dst L2 L1 h12
  have hlow : getU s' dst L1 = getU s src L1 := by
    unfold getU
    exact Finset.sum_congr rfl fun i hi => by rw [hlo i (Finset.mem_range.mp hi)]
  have htop_src := bv64_srai63_toNat (rdW s (src + 8 * (L1 - 1)))
  rw [getS_eq_getU_sub_sign s' dst L2 (by omega), getS_eq_getU_sub_sign s src L1 (by omega)]
  by_cases hneg : (rdW s (src + 8 * (L1 - 1))).toNat < 2 ^ 63
  · have hsgn : BitVec.sshiftRight (rdW s (src + 8 * (L1 - 1))) 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [htop_src, if_pos hneg]; rfl
    have htail0 : getU s' (dst + 8 * L1) (L2 - L1) = 0 := by
      rw [getU_eq_zero_iff]
      intro j hj
      rw [show dst + 8 * L1 + 8 * j = dst + 8 * (L1 + j) by omega,
          hhi (L1 + j) (by omega) (by omega), hsgn]
    have hU_eq : getU s' dst L2 = getU s src L1 := by
      rw [hsplit, hlow, htail0, Nat.zero_mul, Nat.add_zero]
    have htop_dst : (rdW s' (dst + 8 * (L2 - 1))).toNat < 2 ^ 63 := by
      by_cases heq : L1 = L2
      · subst heq; rw [hlo (L1 - 1) (by omega)]; exact hneg
      · rw [hhi (L2 - 1) (by omega) (by omega), hsgn]
        rw [show (0#64).toNat = 0 from rfl]; exact Nat.pow_pos (by decide)
    simp only [hneg, htop_dst, ↓reduceIte, hU_eq]
  · have hsgn : (BitVec.sshiftRight (rdW s (src + 8 * (L1 - 1))) 63).toNat = 2 ^ 64 - 1 := by
      rw [htop_src, if_neg hneg]
    have htail : getU s' (dst + 8 * L1) (L2 - L1) * 2 ^ (64 * L1) = 2 ^ (64 * L2) - 2 ^ (64 * L1) := by
      unfold getU
      rw [Finset.sum_mul]
      have hcongr : ∑ i ∈ Finset.range (L2 - L1),
            (rdW s' (dst + 8 * L1 + 8 * i)).toNat * 2 ^ (64 * i) * 2 ^ (64 * L1) =
          ∑ i ∈ Finset.range (L2 - L1), (2 ^ 64 - 1) * 2 ^ (64 * (L1 + i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [show dst + 8 * L1 + 8 * i = dst + 8 * (L1 + i) by omega,
            hhi (L1 + i) (by omega) (by omega), hsgn, mul_assoc, ← Nat.pow_add,
            show 64 * i + 64 * L1 = 64 * (L1 + i) by omega]
      rw [hcongr, sum_allOnes_limbs L1 (L2 - L1), show L1 + (L2 - L1) = L2 by omega]
    have hU_eq : getU s' dst L2 = getU s src L1 + (2 ^ (64 * L2) - 2 ^ (64 * L1)) := by
      rw [hsplit, hlow, htail]
    have htop_dst : ¬((rdW s' (dst + 8 * (L2 - 1))).toNat < 2 ^ 63) := by
      by_cases heq : L1 = L2
      · subst heq; rw [hlo (L1 - 1) (by omega)]; exact hneg
      · rw [hhi (L2 - 1) (by omega) (by omega), hsgn]
        have h2 : 2 ^ 63 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
        omega
    simp only [hneg, htop_dst, ↓reduceIte, hU_eq]
    have hle : 2 ^ (64 * L1) ≤ 2 ^ (64 * L2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsubZ : ((2 ^ (64 * L2) - 2 ^ (64 * L1) : Nat) : Int) =
        (2 ^ (64 * L2) : Int) - (2 ^ (64 * L1) : Int) := by
      rw [Int.ofNat_sub hle]; push_cast; rfl
    rw [Nat.cast_add, hsubZ]
    omega

/-- Word-aligned left-shift preserves signed value scaled by `2^(64*W)`. -/
theorem getS_shlWords_eq {s s' : State} {dst src L W : Nat} (hL : 1 ≤ L)
    (hlo : ∀ i < W, rdW s' (dst + 8 * i) = 0#64)
    (hhi : ∀ i < L, rdW s' (dst + 8 * (W + i)) = rdW s (src + 8 * i)) :
    getU s' dst (L + W) = getU s src L * 2 ^ (64 * W) ∧
    getS s' dst (L + W) = getS s src L * (2 : Int) ^ (64 * W) := by
  have hU : getU s' dst (L + W) = getU s src L * 2 ^ (64 * W) := by
    rw [getU_split_at s' dst (L + W) W (by omega)]
    have h0 : getU s' dst W = 0 := (getU_eq_zero_iff s' dst W).mpr hlo
    have h1 : getU s' (dst + 8 * W) (L + W - W) = getU s src L := by
      rw [Nat.add_sub_cancel]; unfold getU
      exact Finset.sum_congr rfl fun i hi => by
        rw [show dst + 8 * W + 8 * i = dst + 8 * (W + i) by omega, hhi i (Finset.mem_range.mp hi)]
    rw [h0, Nat.zero_add, h1]
  refine ⟨hU, ?_⟩
  rw [getS_eq_getU_sub_sign s' dst (L + W) (by omega),
      getS_eq_getU_sub_sign s src L (by omega), hU]
  have htop : rdW s' (dst + 8 * (L + W - 1)) = rdW s (src + 8 * (L - 1)) := by
    rw [show L + W - 1 = W + (L - 1) by omega]
    exact hhi (L - 1) (by omega)
  rw [htop]
  by_cases hneg : (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63
  · simp only [hneg, ↓reduceIte, Int.sub_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hneg, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : Int) ^ (64 * (L + W)) = (2 : Int) ^ (64 * L) * (2 : Int) ^ (64 * W) := by
      rw [← pow_add, show 64 * L + 64 * W = 64 * (L + W) by omega]
    rw [hpow]; ring

/-- Split `getS` into unsigned low `k - 1` limbs plus signed top limb. -/
theorem getS_eq_getU_top (s : State) (ptr k : Nat) (hk : 1 ≤ k) :
    getS s ptr k = (getU s ptr (k - 1) : Int) +
      (rdW s (ptr + 8 * (k - 1))).toInt * (2 : Int) ^ (64 * (k - 1)) := by
  rw [getS_eq_getU_sub_sign s ptr k (by omega)]
  have hsplit : getU s ptr k = getU s ptr (k - 1) + (rdW s (ptr + 8 * (k - 1))).toNat * 2 ^ (64 * (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact getU_succ s ptr (k - 1)
  rw [hsplit, bv64_toInt_eq]
  by_cases hneg : (rdW s (ptr + 8 * (k - 1))).toNat < 2 ^ 63
  · simp only [hneg, ↓reduceIte, Int.sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hneg, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : Int) ^ (64 * k) = (2 : Int) ^ 64 * (2 : Int) ^ (64 * (k - 1)) := by
      rw [← pow_add, show 64 + 64 * (k - 1) = 64 * k by omega]
    rw [hpow]; ring

/-- Word-level signed arithmetic right shift: dropping low `w` limbs equals Euclidean `Int.ediv` by `2^(64*w)`. -/
theorem getS_word_shift (s : State) (src L w : Nat) (hw : w < L) :
    getS s (src + 8 * w) (L - w) = getS s src L / (2 : Int) ^ (64 * w) := by
  have hsplit := getU_split_at s src L w (by omega)
  have htop : rdW s (src + 8 * w + 8 * (L - w - 1)) = rdW s (src + 8 * (L - 1)) := by
    rw [show src + 8 * w + 8 * (L - w - 1) = src + 8 * (L - 1) by omega]
  have hr_lt : getU s src w < 2 ^ (64 * w) := getU_lt s src w
  have hpos : (0 : Int) < (2 : Int) ^ (64 * w) := pow_pos (by decide) _
  have hrem0 : (getU s src w : Int) / (2 : Int) ^ (64 * w) = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr_lt)
  rw [getS_eq_getU_sub_sign s (src + 8 * w) (L - w) (by omega),
      getS_eq_getU_sub_sign s src L (by omega), htop, hsplit]
  by_cases hneg : (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63
  · simp only [hneg, ↓reduceIte, Int.sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Int.add_mul_ediv_right _ _ hpos.ne', hrem0, Int.zero_add]
  · simp only [hneg, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : Int) ^ (64 * L) = (2 : Int) ^ (64 * (L - w)) * (2 : Int) ^ (64 * w) := by
      rw [← pow_add, show 64 * (L - w) + 64 * w = 64 * L by omega]
    have hrew : (getU s src w : Int) + (getU s (src + 8 * w) (L - w) : Int) * (2 : Int) ^ (64 * w) -
        (2 : Int) ^ (64 * L) =
        (getU s src w : Int) + ((getU s (src + 8 * w) (L - w) : Int) - (2 : Int) ^ (64 * (L - w))) *
          (2 : Int) ^ (64 * w) := by
      rw [hpow]; ring
    rw [hrew, Int.add_mul_ediv_right _ _ hpos.ne', hrem0, Int.zero_add]

private theorem nat_or_two_pow_mul_eq_add {x y s : Nat} (hx : x < 2 ^ s) :
    (x ||| (y * 2 ^ s)) = x + y * 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, show x + y * 2 ^ s = 2 ^ s * y + x by rw [Nat.mul_comm, Nat.add_comm],
      Nat.testBit_two_pow_mul_add y hx j]
  have hy0 : (2 ^ s * y + 0).testBit j = if j < s then (0 : Nat).testBit j else y.testBit (j - s) :=
    Nat.testBit_two_pow_mul_add y (Nat.pow_pos (by decide)) j
  rw [Nat.add_zero, Nat.mul_comm] at hy0
  rw [hy0]
  split_ifs with hlt
  · rw [Nat.zero_testBit, Bool.or_false]
  · have hx0 : x.testBit j = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hle : 2 ^ s ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hle)]; decide
    rw [hx0, Bool.false_or]

/-- Exact value of combining adjacent limbs `(lo >>> b) | (hi <<< (64 - b))` for `1 ≤ b < 64`. -/
theorem bv64_combine_shift_toNat (lo hi : BitVec 64) {b : Nat} (hb1 : 1 ≤ b) (hb64 : b < 64) :
    ((lo >>> b) ||| (hi <<< (64 - b))).toNat =
      lo.toNat / 2 ^ b + (hi.toNat % 2 ^ b) * 2 ^ (64 - b) := by
  have hlo_lt : lo.toNat / 2 ^ b < 2 ^ (64 - b) := by
    have h64 : 2 ^ 64 = 2 ^ (64 - b) * 2 ^ b := by rw [← Nat.pow_add, show 64 - b + b = 64 by omega]
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (h64 ▸ lo.isLt)
  have h1 : (lo >>> b).toNat = lo.toNat / 2 ^ b := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (hi <<< (64 - b)).toNat = (hi.toNat % 2 ^ b) * 2 ^ (64 - b) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h64 : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← Nat.pow_add, show b + (64 - b) = 64 by omega]
    rw [h64, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or, h1, h2]
  exact nat_or_two_pow_mul_eq_add hlo_lt

/-- `sshiftRight` by `b < 64` preserves the sign-extension word `>>a 63`. -/
theorem bv64_sshiftRight_srai63 (w : BitVec 64) {b : Nat} (_hb : b < 64) :
    BitVec.sshiftRight (BitVec.sshiftRight w b) 63 = BitVec.sshiftRight w 63 := by
  apply BitVec.eq_of_toInt_eq
  rw [bv64_srai63_toInt, bv64_srai63_toInt, bv64_sshiftRight_toInt]
  have hpos : (0 : Int) < (2 : Int) ^ b := pow_pos (by decide) b
  by_cases h : w.toInt < 0
  · have hdiv_neg : w.toInt / (2 : Int) ^ b < 0 := Int.ediv_neg_of_neg_of_pos h hpos
    simp only [h, hdiv_neg, ↓reduceIte]
  · have hdiv_nn : ¬(w.toInt / (2 : Int) ^ b < 0) :=
      Int.not_lt.mpr (Int.ediv_nonneg (Int.not_lt.mp h) hpos.le)
    simp only [h, hdiv_nn, ↓reduceIte]

/-- Sub-word signed arithmetic right shift on `k ≥ 1` limbs (`1 ≤ b < 64`). -/
theorem getS_bit_shift {s0 sf : State} {dst p k b : Nat}
    (hk : 1 ≤ k) (hb1 : 1 ≤ b) (hb64 : b < 64)
    (hlo : ∀ j < k - 1, rdW sf (dst + 8 * j) =
      (rdW s0 (p + 8 * j) >>> b) ||| (rdW s0 (p + 8 * (j + 1)) <<< (64 - b)))
    (htop : rdW sf (dst + 8 * (k - 1)) = BitVec.sshiftRight (rdW s0 (p + 8 * (k - 1))) b) :
    getS sf dst k = getS s0 p k / (2 : Int) ^ b := by
  have htele : ∀ n ≤ k - 1,
      getU sf dst n * 2 ^ b + (rdW s0 p).toNat % 2 ^ b =
        getU s0 p n + ((rdW s0 (p + 8 * n)).toNat % 2 ^ b) * 2 ^ (64 * n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [getU_zero, getU_zero, Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero,
          Nat.pow_zero, Nat.mul_one, Nat.zero_add]
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      rw [getU_succ sf dst n, getU_succ s0 p n, Nat.add_mul,
          hlo n (by omega), bv64_combine_shift_toNat _ _ hb1 hb64]
      have hterm : (rdW s0 (p + 8 * n)).toNat / 2 ^ b * 2 ^ b + (rdW s0 (p + 8 * n)).toNat % 2 ^ b =
          (rdW s0 (p + 8 * n)).toNat := by
        have hdm := Nat.div_add_mod (rdW s0 (p + 8 * n)).toNat (2 ^ b)
        rw [Nat.mul_comm] at hdm; exact hdm
      have hpow_step : 2 ^ (64 - b) * 2 ^ (64 * n) * 2 ^ b = 2 ^ (64 * (n + 1)) := by
        rw [mul_right_comm, ← Nat.pow_add, ← Nat.pow_add,
            show 64 - b + b + 64 * n = 64 * (n + 1) by omega]
      calc (getU sf dst n * 2 ^ b +
              ((rdW s0 (p + 8 * n)).toNat / 2 ^ b +
                (rdW s0 (p + 8 * (n + 1))).toNat % 2 ^ b * 2 ^ (64 - b)) * 2 ^ (64 * n) * 2 ^ b) +
            (rdW s0 p).toNat % 2 ^ b
          = (getU sf dst n * 2 ^ b + (rdW s0 p).toNat % 2 ^ b) +
              (rdW s0 (p + 8 * n)).toNat / 2 ^ b * 2 ^ b * 2 ^ (64 * n) +
              (rdW s0 (p + 8 * (n + 1))).toNat % 2 ^ b * (2 ^ (64 - b) * 2 ^ (64 * n) * 2 ^ b) := by
              ring
        _ = (getU s0 p n + (rdW s0 (p + 8 * n)).toNat % 2 ^ b * 2 ^ (64 * n)) +
              (rdW s0 (p + 8 * n)).toNat / 2 ^ b * 2 ^ b * 2 ^ (64 * n) +
              (rdW s0 (p + 8 * (n + 1))).toNat % 2 ^ b * 2 ^ (64 * (n + 1)) := by
              rw [ihn, hpow_step]
        _ = getU s0 p n +
              ((rdW s0 (p + 8 * n)).toNat / 2 ^ b * 2 ^ b + (rdW s0 (p + 8 * n)).toNat % 2 ^ b) *
                2 ^ (64 * n) +
              (rdW s0 (p + 8 * (n + 1))).toNat % 2 ^ b * 2 ^ (64 * (n + 1)) := by
              ring
        _ = getU s0 p n + (rdW s0 (p + 8 * n)).toNat * 2 ^ (64 * n) +
              (rdW s0 (p + 8 * (n + 1))).toNat % 2 ^ b * 2 ^ (64 * (n + 1)) := by
              rw [hterm]
  have hkm1 := htele (k - 1) le_rfl
  set wtop := rdW s0 (p + 8 * (k - 1))
  have htop_mod : wtop.toInt % (2 : Int) ^ b = ((wtop.toNat % 2 ^ b : Nat) : Int) := by
    rw [bv64_toInt_eq]
    have h64 : (2 : Int) ^ 64 = (2 : Int) ^ (64 - b) * (2 : Int) ^ b := by
      rw [← pow_add, show 64 - b + b = 64 by omega]
    have h2b : ((2 ^ b : Nat) : Int) = (2 : Int) ^ b := by push_cast; rfl
    by_cases hneg : wtop.toNat < 2 ^ 63
    · simp only [hneg, ↓reduceIte]
      rw [← h2b, ← Int.natCast_emod]
    · simp only [hneg, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
      have hsub : ((wtop.toNat : Int) - (2 : Int) ^ 64) % (2 : Int) ^ b = (wtop.toNat : Int) % (2 : Int) ^ b := by
        rw [h64, show (wtop.toNat : Int) - (2 : Int) ^ (64 - b) * (2 : Int) ^ b =
            (wtop.toNat : Int) + (-(2 : Int) ^ (64 - b)) * (2 : Int) ^ b by ring,
            Int.add_mul_emod_self_right]
      rw [hsub, ← h2b, ← Int.natCast_emod]
  have htop_comb : (BitVec.sshiftRight wtop b).toInt * (2 : Int) ^ b + ((wtop.toNat % 2 ^ b : Nat) : Int) =
      wtop.toInt := by
    rw [bv64_sshiftRight_toInt, ← htop_mod]
    have hdm := Int.mul_ediv_add_emod wtop.toInt ((2 : Int) ^ b)
    linarith
  have hkm1Z : (getU sf dst (k - 1) : Int) * (2 : Int) ^ b + (((rdW s0 p).toNat % 2 ^ b : Nat) : Int) =
      (getU s0 p (k - 1) : Int) + ((wtop.toNat % 2 ^ b : Nat) : Int) * (2 : Int) ^ (64 * (k - 1)) := by
    have hZ := congrArg (Nat.cast (R := Int)) hkm1
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hZ
  have hfull : getS sf dst k * (2 : Int) ^ b + (((rdW s0 p).toNat % 2 ^ b : Nat) : Int) = getS s0 p k := by
    rw [getS_eq_getU_top sf dst k hk, getS_eq_getU_top s0 p k hk, htop]
    calc ((getU sf dst (k - 1) : Int) +
            (BitVec.sshiftRight wtop b).toInt * (2 : Int) ^ (64 * (k - 1))) * (2 : Int) ^ b +
            (((rdW s0 p).toNat % 2 ^ b : Nat) : Int)
        = ((getU sf dst (k - 1) : Int) * (2 : Int) ^ b + (((rdW s0 p).toNat % 2 ^ b : Nat) : Int)) +
            ((BitVec.sshiftRight wtop b).toInt * (2 : Int) ^ b) * (2 : Int) ^ (64 * (k - 1)) := by ring
      _ = (getU s0 p (k - 1) : Int) +
            ((BitVec.sshiftRight wtop b).toInt * (2 : Int) ^ b + ((wtop.toNat % 2 ^ b : Nat) : Int)) *
              (2 : Int) ^ (64 * (k - 1)) := by rw [hkm1Z]; ring
      _ = (getU s0 p (k - 1) : Int) + wtop.toInt * (2 : Int) ^ (64 * (k - 1)) := by rw [htop_comb]
  have hpos : (0 : Int) < (2 : Int) ^ b := pow_pos (by decide) b
  have hrem_lt : (((rdW s0 p).toNat % 2 ^ b : Nat) : Int) < (2 : Int) ^ b := by
    have hlt := Nat.mod_lt (rdW s0 p).toNat (Nat.pow_pos (a := 2) (n := b) (by decide))
    exact_mod_cast hlt
  have hrem0 : (((rdW s0 p).toNat % 2 ^ b : Nat) : Int) / (2 : Int) ^ b = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hrem_lt
  rw [← hfull, Int.add_comm, Int.add_mul_ediv_right _ _ hpos.ne', hrem0, Int.zero_add]

-- =====================================================================
-- Section 2: Relocatable `biSextCode` (17 instrs)
-- =====================================================================

/-- Relocatable `biSextCode` (17 instrs): sign-extends `L_src` signed limbs at `src` into `L_dst`
signed limbs at `dst` (`1 ≤ L_src ≤ L_dst`, disjoint or in-place!).
Args: `x10 = dst`, `x11 = src`, `x12 = L_src`, `x13 = L_dst`, `ra = pcAt ret`. -/
def biSextCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  i = 0
  , .base (.BGEU .x5  .x12 (relBranchOff 1 9))       -- 1:  if i >= L_src goto 9
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 2:  off = 8*i
  , .base (.ADD  .x7  .x11 .x6)                      -- 3:  src + off
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 4:  w = src[i]
  , .base (.ADD  .x7  .x10 .x6)                      -- 5:  dst + off
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 6:  dst[i] = w
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 7:  i++
  , .base (.JAL  .x0  (relJalOff 8 1))               -- 8:  goto 1
  , .base (.SRAI .x28 .x28 (63 : BitVec 6))          -- 9:  sgn = w >>a 63
  , .base (.BGEU .x5  .x13 (relBranchOff 10 16))     -- 10: if i >= L_dst goto 16
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 11: off = 8*i
  , .base (.ADD  .x7  .x10 .x6)                      -- 12: dst + off
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 13: dst[i] = sgn
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 14: i++
  , .base (.JAL  .x0  (relJalOff 15 10))             -- 15: goto 10
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 16: ret
  ]

theorem biSextCode_encodable : biSextCode.all isEncodable = true := by decide

private theorem biSext_copy_step {regions : MemoryRegions} {image : Image}
    {base dst src L1 L2 i : Nat} {s0 s : State}
    (hslice : SliceAt image base biSextCode)
    (hdst : BufOk regions image dst L2 true)
    (hsrc : BufOk regions image src L1 false)
    (hi : i < L1) (h12 : L1 ≤ L2) (hL2 : L2 < 2 ^ 60)
    (hdisj : dst = src ∨ dst + 8 * L2 ≤ src ∨ src + 8 * L1 ≤ dst)
    (hpc : s.pc = pcAt (base + 1))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L1)
    (hreg : ∀ r, IsNotTemp r → s.getReg r = s0.getReg r)
    (hmem : MemOnlyIn s0 s dst (dst + 8 * i))
    (hlo : ∀ j < i, rdW s (dst + 8 * j) = rdW s0 (src + 8 * j)) :
    ∃ s' : State, GuardedRuns regions image s s' 8 8 ∧
      s'.pc = pcAt (base + 1) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (i + 1) ∧
      s'.getReg .x28 = rdW s0 (src + 8 * i) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 s' dst (dst + 8 * (i + 1)) ∧
      (∀ j < i + 1, rdW s' (dst + 8 * j) = rdW s0 (src + 8 * j)) := by
  have hdst_lt := hdst.lt_pow64
  have hsrc_lt := hsrc.lt_pow64
  have hnt : (s.getReg .x5).toNat < (s.getReg .x12).toNat := by
    rw [hx5, hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc) hpc hnt
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc2) hpc2 (by decide)
  have h6_val : s2.getReg .x6 = BitVec.ofNat 64 (8 * i) := by
    rw [hx6_2, hr1 .x5, hx5]; exact slli3_eq_mul8 (by omega)
  have h3_x7 : s3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * i) := by
    rw [sext12_zero, BitVec.add_zero, hx7_3, hr2 .x11 (by decide), hr1 .x11, hx11, h6_val, bv64_add]
  obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc3) hpc3
      hsrc hi h3_x7 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc4) hpc4 (by decide)
  have h5_x7 : s5.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * i) := by
    rw [sext12_zero, BitVec.add_zero, hx7_5, hr4 .x10 (by decide), hr3 .x10 (by decide),
        hr2 .x10 (by decide), hr1 .x10, hx10, hr4 .x6 (by decide), hr3 .x6 (by decide), h6_val, bv64_add]
  obtain ⟨s6, r6, hpc6, hm6_eq, hm6_oth, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc5) hpc5
      hdst (by omega) h5_x7
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc6) hpc6
      (by decide)
      ((hr6 .x5).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
        ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))
      (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hr8⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc7) hpc7
      (pcAt_jl base (by omega) (by decide) (by decide))
  have h28_val : s5.getReg .x28 = rdW s0 (src + 8 * i) := by
    rw [hr5 .x28 (by decide), hx28_4]
    have hm30 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hr30 : rdW s3 (src + 8 * i) = rdW s (src + 8 * i) := by unfold rdW MachineState.getMem; rw [hm30]
    rw [hr30]
    exact hmem (src + 8 * i) (by omega) (by rcases hdisj with rfl | h | h <;> omega)
  have hmem_s8 : ∀ a, a < 2 ^ 64 →
      rdW s8 a = if a = dst + 8 * i then rdW s0 (src + 8 * i) else rdW s a := by
    intro a ha
    have h86 : rdW s8 a = rdW s6 a := by unfold rdW MachineState.getMem; rw [hm8, hm7]
    rw [h86]
    by_cases heq : a = dst + 8 * i
    · subst heq; simp only [↓reduceIte]; exact hm6_eq.trans h28_val
    · simp only [heq, ↓reduceIte]
      rw [hm6_oth a ha heq]; unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]
  refine ⟨s8, ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8,
    hpc8, (hr8 .x5).trans hx5_7,
    (hr8 .x28).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28).trans h28_val)),
    fun r hnt_r =>
      (hr8 r).trans ((hr7 r (notTemp_ne_x5 hnt_r)).trans ((hr6 r).trans ((hr5 r (notTemp_ne_x7 hnt_r)).trans
        ((hr4 r (notTemp_ne_x28 hnt_r)).trans ((hr3 r (notTemp_ne_x7 hnt_r)).trans
          ((hr2 r (notTemp_ne_x6 hnt_r)).trans ((hr1 r).trans (hreg r hnt_r)))))))),
    fun a ha hdisj_a => by rw [hmem_s8 a ha, if_neg (by omega)]; exact hmem a ha (by omega),
    fun j hj => by
      rw [hmem_s8 (dst + 8 * j) (by omega)]
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl]
      · rw [if_neg (by omega)]; exact hlo j (by omega)⟩

private theorem biSext_fill_step {regions : MemoryRegions} {image : Image}
    {base dst L2 i : Nat} {sgn : BitVec 64} {s0 s : State}
    (hslice : SliceAt image base biSextCode)
    (hdst : BufOk regions image dst L2 true)
    (hi : i < L2) (hL2 : L2 < 2 ^ 60)
    (hpc : s.pc = pcAt (base + 10))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L2)
    (hx28 : s.getReg .x28 = sgn)
    (hreg : ∀ r, IsNotTemp r → s.getReg r = s0.getReg r)
    (hmem : MemOnlyIn s0 s dst (dst + 8 * i)) :
    ∃ s' : State, GuardedRuns regions image s s' 6 6 ∧
      s'.pc = pcAt (base + 10) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (i + 1) ∧
      s'.getReg .x28 = sgn ∧
      (∀ r, IsNotTemp r → s'.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 s' dst (dst + 8 * (i + 1)) ∧
      rdW s' (dst + 8 * i) = sgn ∧
      (∀ a, a < 2 ^ 64 → a ≠ dst + 8 * i → rdW s' a = rdW s a) := by
  have hdst_lt := hdst.lt_pow64
  have hnt : (s.getReg .x5).toNat < (s.getReg .x13).toNat := by
    rw [hx5, hx13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc) hpc hnt
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc2) hpc2 (by decide)
  have h6_val : s2.getReg .x6 = BitVec.ofNat 64 (8 * i) := by
    rw [hx6_2, hr1 .x5, hx5]; exact slli3_eq_mul8 (by omega)
  have h3_x7 : s3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * i) := by
    rw [sext12_zero, BitVec.add_zero, hx7_3, hr2 .x10 (by decide), hr1 .x10, hx10, h6_val, bv64_add]
  obtain ⟨s4, r4, hpc4, hm4_eq, hm4_oth, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc3) hpc3
      hdst hi h3_x7
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc4) hpc4
      (by decide)
      ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))
      (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc5) hpc5
      (pcAt_jl base (by omega) (by decide) (by decide))
  have h3_28 : s3.getReg .x28 = sgn := by
    rw [hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28, hx28]
  have hmem_oth : ∀ a, a < 2 ^ 64 → a ≠ dst + 8 * i → rdW s6 a = rdW s a := by
    intro a ha hne
    have h64 : rdW s6 a = rdW s4 a := by unfold rdW MachineState.getMem; rw [hm6, hm5]
    rw [h64, hm4_oth a ha hne]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
  refine ⟨s6, ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6,
    hpc6, (hr6 .x5).trans hx5_5,
    (hr6 .x28).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28).trans h3_28)),
    fun r hnt_r =>
      (hr6 r).trans ((hr5 r (notTemp_ne_x5 hnt_r)).trans ((hr4 r).trans
        ((hr3 r (notTemp_ne_x7 hnt_r)).trans ((hr2 r (notTemp_ne_x6 hnt_r)).trans
          ((hr1 r).trans (hreg r hnt_r)))))),
    fun a ha hdisj => by rw [hmem_oth a ha (by omega)]; exact hmem a ha (by omega),
    by
      have h64 : rdW s6 (dst + 8 * i) = rdW s4 (dst + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hm6, hm5]
      rw [h64]; exact hm4_eq.trans h3_28,
    hmem_oth⟩

/-- Complete relocatable specification of `biSextCode` (17 instrs, `8*L1 + 6*(L2 - L1) + 5` cycles). -/
theorem biSext_spec {regions : MemoryRegions} {image : Image}
    {base dst src L1 L2 ret : Nat} {s0 : State}
    (hslice : SliceAt image base biSextCode)
    (hdst : BufOk regions image dst L2 true)
    (hsrc : BufOk regions image src L1 false)
    (h1 : 1 ≤ L1) (h12 : L1 ≤ L2) (hL2 : L2 < 2 ^ 60)
    (hdisj : dst = src ∨ dst + 8 * L2 ≤ src ∨ src + 8 * L1 ≤ dst)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base)
    (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 L1)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L2) :
    ∃ sf : State, GuardedRuns regions image s0 sf (8 * L1 + 6 * (L2 - L1) + 5) (8 * L1 + 6 * (L2 - L1) + 5) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s0 sf dst (dst + 8 * L2) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      getS sf dst L2 = getS s0 src L1 := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  have hx5_0 : s1.getReg .x5 = BitVec.ofNat 64 0 := by rw [hx5_1, sext12_zero]
  have hcopy : ∀ k ≤ L1, ∃ sk : State, GuardedRuns regions image s1 sk (8 * k) (8 * k) ∧
      sk.pc = pcAt (base + 1) ∧
      sk.getReg .x5 = BitVec.ofNat 64 k ∧
      (0 < k → sk.getReg .x28 = rdW s0 (src + 8 * (k - 1))) ∧
      (∀ r, IsNotTemp r → sk.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sk dst (dst + 8 * k) ∧
      (∀ j < k, rdW sk (dst + 8 * j) = rdW s0 (src + 8 * j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨s1, GuardedRuns.zero _ _ _, hpc1, hx5_0, fun h => absurd h (Nat.lt_irrefl 0),
        fun r hnt => hr1 r (notTemp_ne_x5 hnt),
        MemOnlyIn.of_mem_eq hm1 _ _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨sk, rk, hpck, hx5k, _, hregk, hmemk, hlok⟩ := ih (by omega)
      obtain ⟨sk1, rstep, hpck1, hx5k1, hx28k1, hregk1, hmemk1, hlok1⟩ :=
        biSext_copy_step hslice hdst hsrc (by omega) h12 hL2 hdisj hpck hx5k
          ((hregk .x10 (by decide)).trans hx10) ((hregk .x11 (by decide)).trans hx11)
          ((hregk .x12 (by decide)).trans hx12) hregk hmemk hlok
      exact ⟨sk1, by simpa only [Nat.mul_succ] using rk.thenDo rstep, hpck1, hx5k1,
        fun _ => by simpa only [Nat.add_sub_cancel] using hx28k1, hregk1, hmemk1, hlok1⟩
  obtain ⟨sc, rcopy, hpcc, hx5c, hx28c, hregc, hmemc, hloc⟩ := hcopy L1 le_rfl
  have hge1 : (sc.getReg .x12).toNat ≤ (sc.getReg .x5).toNat := by
    rw [hx5c, (hregc .x12 (by decide)).trans hx12]
  obtain ⟨sd, rd, hpcd, hmd, hrd⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcc) hpcc hge1
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨se, re, hpce, hme, hx28e, hre⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcd) hpcd (by decide)
  set sgn := BitVec.sshiftRight (rdW s0 (src + 8 * (L1 - 1))) 63
  have hsgn_e : se.getReg .x28 = sgn := by
    rw [hx28e, hrd .x28, hx28c (by omega)]; rfl
  have hfill : ∀ d ≤ L2 - L1, ∃ sk : State, GuardedRuns regions image se sk (6 * d) (6 * d) ∧
      sk.pc = pcAt (base + 10) ∧
      sk.getReg .x5 = BitVec.ofNat 64 (L1 + d) ∧
      sk.getReg .x28 = sgn ∧
      (∀ r, IsNotTemp r → sk.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sk dst (dst + 8 * (L1 + d)) ∧
      (∀ j < L1, rdW sk (dst + 8 * j) = rdW s0 (src + 8 * j)) ∧
      (∀ j, L1 ≤ j → j < L1 + d → rdW sk (dst + 8 * j) = sgn) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨se, GuardedRuns.zero _ _ _, hpce,
        (hre .x5 (by decide)).trans ((hrd .x5).trans hx5c), hsgn_e,
        fun r hnt => (hre r (notTemp_ne_x28 hnt)).trans ((hrd r).trans (hregc r hnt)),
        hmemc.trans (MemOnlyIn.of_mem_eq (hme.trans hmd) _ _),
        fun j hj => by
          have : rdW se (dst + 8 * j) = rdW sc (dst + 8 * j) := by
            unfold rdW MachineState.getMem; rw [hme, hmd]
          rw [this]; exact hloc j hj,
        fun _ hlo_j hhi_j => by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨sk, rk, hpck, hx5k, hx28k, hregk, hmemk, hlok, hhik⟩ := ih (by omega)
      obtain ⟨sk1, rstep, hpck1, hx5k1, hx28k1, hregk1, hmemk1, hwr, hoth⟩ :=
        biSext_fill_step hslice hdst (by omega) hL2 hpck hx5k
          ((hregk .x10 (by decide)).trans hx10) ((hregk .x13 (by decide)).trans hx13) hx28k hregk hmemk
      have hdst_lt := hdst.lt_pow64
      refine ⟨sk1, by simpa only [Nat.mul_succ] using rk.thenDo rstep, hpck1,
        by rwa [show L1 + (d + 1) = L1 + d + 1 by omega], hx28k1, hregk1,
        by rwa [show L1 + (d + 1) = L1 + d + 1 by omega],
        fun j hj => by rw [hoth (dst + 8 * j) (by omega) (by omega)]; exact hlok j hj,
        fun j hlo_j hhi_j => by
          by_cases hje : j = L1 + d
          · subst hje; exact hwr
          · rw [hoth (dst + 8 * j) (by omega) (by omega)]; exact hhik j hlo_j (by omega)⟩
  obtain ⟨sf0, rfill, hpcf0, hx5f0, _, hregf0, hmemf0, hlof0, hhif0⟩ := hfill (L2 - L1) le_rfl
  rw [show L1 + (L2 - L1) = L2 by omega] at hx5f0 hmemf0 hhif0
  have hge2 : (sf0.getReg .x13).toNat ≤ (sf0.getReg .x5).toNat := by
    rw [hx5f0, (hregf0 .x13 (by decide)).trans hx13]
  obtain ⟨sf1, rf1, hpcf1, hmf1, hrf1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpcf0) hpcf0 hge2
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rf2, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpcf1) hpcf1
      ((hrf1 .x1).trans ((hregf0 .x1 (by decide)).trans hra)) hret
  have htot := (((((r1.thenDo rcopy).thenDo rd).thenDo re).thenDo rfill).thenDo rf1).thenDo rf2
  have hsteps : 1 + 8 * L1 + 1 + 1 + 6 * (L2 - L1) + 1 + 1 = 8 * L1 + 6 * (L2 - L1) + 5 := by omega
  rw [hsteps] at htot
  have hmem_sf : sf.mem = sf0.mem := hmf.trans hmf1
  refine ⟨sf, htot, hpcf,
    hmemf0.trans (MemOnlyIn.of_mem_eq hmem_sf _ _),
    fun r hcs => (hrf r).trans ((hrf1 r).trans (hregf0 r (isCalleeSaved_isNotTemp hcs))),
    getS_signExtend_eq h1 h12
      (fun j hj => by
        have : rdW sf (dst + 8 * j) = rdW sf0 (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hmem_sf]
        rw [this]; exact hlof0 j hj)
      (fun j hlo_j hhi_j => by
        have : rdW sf (dst + 8 * j) = rdW sf0 (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hmem_sf]
        rw [this]; exact hhif0 j hlo_j hhi_j)⟩

-- =====================================================================
-- Section 3: Relocatable `biShlWordsCode` (19 instrs)
-- =====================================================================

/-- Relocatable `biShlWordsCode` (19 instrs): shifts `L_src` limbs at `src` left by `W` words into
disjoint `dst[0..L_src+W-1]`.
Args: `x10 = dst`, `x11 = src`, `x12 = L_src`, `x13 = W`, `ra = pcAt ret`. -/
def biShlWordsCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  i = 0
  , .base (.BGEU .x5  .x13 (relBranchOff 1 7))       -- 1:  if i >= W goto 7
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 2:  off = 8*i
  , .base (.ADD  .x7  .x10 .x6)                      -- 3:  dst + off
  , .base (.SD   .x7  .x0  (0 : BitVec 12))          -- 4:  dst[i] = 0
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 5:  i++
  , .base (.JAL  .x0  (relJalOff 6 1))               -- 6:  goto 1
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 7:  i = 0
  , .base (.BGEU .x5  .x12 (relBranchOff 8 18))      -- 8:  if i >= L_src goto 18
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 9:  off = 8*i
  , .base (.ADD  .x7  .x11 .x6)                      -- 10: src + off
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 11: w = src[i]
  , .base (.ADD  .x6  .x5  .x13)                     -- 12: i + W
  , .base (.SLLI .x6  .x6  (3 : BitVec 6))           -- 13: 8*(i + W)
  , .base (.ADD  .x7  .x10 .x6)                      -- 14: dst + 8*(i + W)
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 15: dst[W + i] = w
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 16: i++
  , .base (.JAL  .x0  (relJalOff 17 8))              -- 17: goto 8
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 18: ret
  ]

theorem biShlWordsCode_encodable : biShlWordsCode.all isEncodable = true := by decide

private theorem biShlWords_zero_step {regions : MemoryRegions} {image : Image}
    {base dst L W i : Nat} {s0 s : State}
    (hslice : SliceAt image base biShlWordsCode)
    (hdst : BufOk regions image dst (L + W) true)
    (hi : i < W) (hLW : L + W < 2 ^ 60)
    (hpc : s.pc = pcAt (base + 1))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 W)
    (hreg : ∀ r, IsNotTemp r → s.getReg r = s0.getReg r)
    (hmem : MemOnlyIn s0 s dst (dst + 8 * i))
    (hlo : ∀ j < i, rdW s (dst + 8 * j) = 0#64) :
    ∃ s' : State, GuardedRuns regions image s s' 6 6 ∧
      s'.pc = pcAt (base + 1) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (i + 1) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 s' dst (dst + 8 * (i + 1)) ∧
      (∀ j < i + 1, rdW s' (dst + 8 * j) = 0#64) := by
  have hdst_lt := hdst.lt_pow64
  have hnt : (s.getReg .x5).toNat < (s.getReg .x13).toNat := by
    rw [hx5, hx13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc) hpc hnt
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc2) hpc2 (by decide)
  have h6_val : s2.getReg .x6 = BitVec.ofNat 64 (8 * i) := by
    rw [hx6_2, hr1 .x5, hx5]; exact slli3_eq_mul8 (by omega)
  have h3_x7 : s3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * i) := by
    rw [sext12_zero, BitVec.add_zero, hx7_3, hr2 .x10 (by decide), hr1 .x10, hx10, h6_val, bv64_add]
  obtain ⟨s4, r4, hpc4, hm4_eq, hm4_oth, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc3) hpc3
      hdst (by omega) h3_x7
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc4) hpc4
      (by decide)
      ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))
      (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc5) hpc5
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_s6 : ∀ a, a < 2 ^ 64 →
      rdW s6 a = if a = dst + 8 * i then 0#64 else rdW s a := by
    intro a ha
    have h64 : rdW s6 a = rdW s4 a := by unfold rdW MachineState.getMem; rw [hm6, hm5]
    rw [h64]
    by_cases heq : a = dst + 8 * i
    · subst heq; simp only [↓reduceIte]; rw [hm4_eq, getReg_x0]
    · simp only [heq, ↓reduceIte]; rw [hm4_oth a ha heq]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
  refine ⟨s6, ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6,
    hpc6, (hr6 .x5).trans hx5_5,
    fun r hnt_r =>
      (hr6 r).trans ((hr5 r (notTemp_ne_x5 hnt_r)).trans ((hr4 r).trans
        ((hr3 r (notTemp_ne_x7 hnt_r)).trans ((hr2 r (notTemp_ne_x6 hnt_r)).trans
          ((hr1 r).trans (hreg r hnt_r)))))),
    fun a ha hdisj => by rw [hmem_s6 a ha, if_neg (by omega)]; exact hmem a ha (by omega),
    fun j hj => by
      rw [hmem_s6 (dst + 8 * j) (by omega)]
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl]
      · rw [if_neg (by omega)]; exact hlo j (by omega)⟩

private theorem biShlWords_copy_step {regions : MemoryRegions} {image : Image}
    {base dst src L W i : Nat} {s0 s : State}
    (hslice : SliceAt image base biShlWordsCode)
    (hdst : BufOk regions image dst (L + W) true)
    (hsrc : BufOk regions image src L false)
    (hi : i < L) (hLW : L + W < 2 ^ 60)
    (hdisj : dst + 8 * (L + W) ≤ src ∨ src + 8 * L ≤ dst)
    (hpc : s.pc = pcAt (base + 8))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 W)
    (hreg : ∀ r, IsNotTemp r → s.getReg r = s0.getReg r)
    (hmem : MemOnlyIn s0 s dst (dst + 8 * (W + i))) :
    ∃ s' : State, GuardedRuns regions image s s' 10 10 ∧
      s'.pc = pcAt (base + 8) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (i + 1) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 s' dst (dst + 8 * (W + i + 1)) ∧
      rdW s' (dst + 8 * (W + i)) = rdW s0 (src + 8 * i) ∧
      (∀ a, a < 2 ^ 64 → a ≠ dst + 8 * (W + i) → rdW s' a = rdW s a) := by
  have hdst_lt := hdst.lt_pow64
  have hsrc_lt := hsrc.lt_pow64
  have hnt : (s.getReg .x5).toNat < (s.getReg .x12).toNat := by
    rw [hx5, hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc) hpc hnt
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc2) hpc2 (by decide)
  have h6_val : s2.getReg .x6 = BitVec.ofNat 64 (8 * i) := by
    rw [hx6_2, hr1 .x5, hx5]; exact slli3_eq_mul8 (by omega)
  have h3_x7 : s3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * i) := by
    rw [sext12_zero, BitVec.add_zero, hx7_3, hr2 .x11 (by decide), hr1 .x11, hx11, h6_val, bv64_add]
  obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc3) hpc3
      hsrc hi h3_x7 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc6) hpc6 (by decide)
  have h5_x6 : s5.getReg .x6 = BitVec.ofNat 64 (W + i) := by
    rw [hx6_5, hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5, hx5,
        hr4 .x13 (by decide), hr3 .x13 (by decide), hr2 .x13 (by decide), hr1 .x13, hx13,
        bv64_add, Nat.add_comm]
  have h6_x6 : s6.getReg .x6 = BitVec.ofNat 64 (8 * (W + i)) := by
    rw [hx6_6, h5_x6]; exact slli3_eq_mul8 (by omega)
  have h7_x7 : s7.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * (W + i)) := by
    rw [sext12_zero, BitVec.add_zero, hx7_7, hr6 .x10 (by decide), hr5 .x10 (by decide),
        hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10, hx10, h6_x6, bv64_add]
  obtain ⟨s8, r8, hpc8, hm8_eq, hm8_oth, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc7) hpc7
      hdst (by omega) h7_x7
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc8) hpc8
      (by decide)
      ((hr8 .x5).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
        ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans
          ((hr1 .x5).trans hx5))))))))
      (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc9) hpc9
      (pcAt_jl base (by omega) (by decide) (by decide))
  have h28_val : s7.getReg .x28 = rdW s0 (src + 8 * i) := by
    rw [hr7 .x28 (by decide), hr6 .x28 (by decide), hr5 .x28 (by decide), hx28_4]
    have hm30 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hr30 : rdW s3 (src + 8 * i) = rdW s (src + 8 * i) := by unfold rdW MachineState.getMem; rw [hm30]
    rw [hr30]
    exact hmem (src + 8 * i) (by omega) (by rcases hdisj with h | h <;> omega)
  have hmem_oth : ∀ a, a < 2 ^ 64 → a ≠ dst + 8 * (W + i) → rdW s10 a = rdW s a := by
    intro a ha hne
    have h108 : rdW s10 a = rdW s8 a := by unfold rdW MachineState.getMem; rw [hm10, hm9]
    rw [h108, hm8_oth a ha hne]; unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  refine ⟨s10, ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10,
    hpc10, (hr10 .x5).trans hx5_9,
    fun r hnt_r =>
      (hr10 r).trans ((hr9 r (notTemp_ne_x5 hnt_r)).trans ((hr8 r).trans ((hr7 r (notTemp_ne_x7 hnt_r)).trans
        ((hr6 r (notTemp_ne_x6 hnt_r)).trans ((hr5 r (notTemp_ne_x6 hnt_r)).trans
          ((hr4 r (notTemp_ne_x28 hnt_r)).trans ((hr3 r (notTemp_ne_x7 hnt_r)).trans
            ((hr2 r (notTemp_ne_x6 hnt_r)).trans ((hr1 r).trans (hreg r hnt_r)))))))))),
    fun a ha hdisj_a => by rw [hmem_oth a ha (by omega)]; exact hmem a ha (by omega),
    by
      have h108 : rdW s10 (dst + 8 * (W + i)) = rdW s8 (dst + 8 * (W + i)) := by
        unfold rdW MachineState.getMem; rw [hm10, hm9]
      rw [h108]; exact hm8_eq.trans h28_val,
    hmem_oth⟩

/-- Complete relocatable specification of `biShlWordsCode` (19 instrs, `6*W + 10*L + 5` cycles). -/
theorem biShlWords_spec {regions : MemoryRegions} {image : Image}
    {base dst src L W ret : Nat} {s0 : State}
    (hslice : SliceAt image base biShlWordsCode)
    (hdst : BufOk regions image dst (L + W) true)
    (hsrc : BufOk regions image src L false)
    (hL : 1 ≤ L) (hLW : L + W < 2 ^ 60)
    (hdisj : dst + 8 * (L + W) ≤ src ∨ src + 8 * L ≤ dst)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base)
    (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 L)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 W) :
    ∃ sf : State, GuardedRuns regions image s0 sf (6 * W + 10 * L + 5) (6 * W + 10 * L + 5) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s0 sf dst (dst + 8 * (L + W)) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      getU sf dst (L + W) = getU s0 src L * 2 ^ (64 * W) ∧
      getS sf dst (L + W) = getS s0 src L * (2 : Int) ^ (64 * W) := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  have hx5_0 : s1.getReg .x5 = BitVec.ofNat 64 0 := by rw [hx5_1, sext12_zero]
  have hzero : ∀ k ≤ W, ∃ sk : State, GuardedRuns regions image s1 sk (6 * k) (6 * k) ∧
      sk.pc = pcAt (base + 1) ∧
      sk.getReg .x5 = BitVec.ofNat 64 k ∧
      (∀ r, IsNotTemp r → sk.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sk dst (dst + 8 * k) ∧
      (∀ j < k, rdW sk (dst + 8 * j) = 0#64) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨s1, GuardedRuns.zero _ _ _, hpc1, hx5_0,
        fun r hnt => hr1 r (notTemp_ne_x5 hnt),
        MemOnlyIn.of_mem_eq hm1 _ _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨sk, rk, hpck, hx5k, hregk, hmemk, hlok⟩ := ih (by omega)
      obtain ⟨sk1, rstep, hpck1, hx5k1, hregk1, hmemk1, hlok1⟩ :=
        biShlWords_zero_step hslice hdst (by omega) hLW hpck hx5k
          ((hregk .x10 (by decide)).trans hx10) ((hregk .x13 (by decide)).trans hx13) hregk hmemk hlok
      exact ⟨sk1, by simpa only [Nat.mul_succ] using rk.thenDo rstep, hpck1, hx5k1, hregk1, hmemk1, hlok1⟩
  obtain ⟨sz, rz, hpcz, hx5z, hregz, hmemz, hloz⟩ := hzero W le_rfl
  have hge1 : (sz.getReg .x13).toNat ≤ (sz.getReg .x5).toNat := by
    rw [hx5z, (hregz .x13 (by decide)).trans hx13]
  obtain ⟨sa, ra1, hpca, hma, hra1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcz) hpcz hge1
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sb, rb, hpcb, hmb, hx5b, hrb⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpca) hpca (by decide)
  have hx5_b0 : sb.getReg .x5 = BitVec.ofNat 64 0 := by rw [hx5b, sext12_zero]
  have hcopy : ∀ k ≤ L, ∃ sk : State, GuardedRuns regions image sb sk (10 * k) (10 * k) ∧
      sk.pc = pcAt (base + 8) ∧
      sk.getReg .x5 = BitVec.ofNat 64 k ∧
      (∀ r, IsNotTemp r → sk.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sk dst (dst + 8 * (W + k)) ∧
      (∀ j < W, rdW sk (dst + 8 * j) = 0#64) ∧
      (∀ j < k, rdW sk (dst + 8 * (W + j)) = rdW s0 (src + 8 * j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨sb, GuardedRuns.zero _ _ _, hpcb, hx5_b0,
        fun r hnt => (hrb r (notTemp_ne_x5 hnt)).trans ((hra1 r).trans (hregz r hnt)),
        by simpa only [Nat.add_zero] using hmemz.trans (MemOnlyIn.of_mem_eq (hmb.trans hma) _ _),
        fun j hj => by
          have : rdW sb (dst + 8 * j) = rdW sz (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hmb, hma]
          rw [this]; exact hloz j hj,
        fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨sk, rk, hpck, hx5k, hregk, hmemk, hlok, hhik⟩ := ih (by omega)
      obtain ⟨sk1, rstep, hpck1, hx5k1, hregk1, hmemk1, hwr, hoth⟩ :=
        biShlWords_copy_step hslice hdst hsrc (by omega) hLW hdisj hpck hx5k
          ((hregk .x10 (by decide)).trans hx10) ((hregk .x11 (by decide)).trans hx11)
          ((hregk .x12 (by decide)).trans hx12) ((hregk .x13 (by decide)).trans hx13) hregk hmemk
      have hdst_lt := hdst.lt_pow64
      refine ⟨sk1, by simpa only [Nat.mul_succ] using rk.thenDo rstep, hpck1, hx5k1, hregk1,
        by rwa [show W + (k + 1) = W + k + 1 by omega],
        fun j hj => by rw [hoth (dst + 8 * j) (by omega) (by omega)]; exact hlok j hj,
        fun j hj => by
          by_cases hjk : j = k
          · subst hjk; exact hwr
          · rw [hoth (dst + 8 * (W + j)) (by omega) (by omega)]; exact hhik j (by omega)⟩
  obtain ⟨sf0, rcopy, hpcf0, hx5f0, hregf0, hmemf0, hlof0, hhif0⟩ := hcopy L le_rfl
  rw [show W + L = L + W by omega] at hmemf0
  have hge2 : (sf0.getReg .x12).toNat ≤ (sf0.getReg .x5).toNat := by
    rw [hx5f0, (hregf0 .x12 (by decide)).trans hx12]
  obtain ⟨sf1, rf1, hpcf1, hmf1, hrf1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpcf0) hpcf0 hge2
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rf2, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpcf1) hpcf1
      ((hrf1 .x1).trans ((hregf0 .x1 (by decide)).trans hra)) hret
  have htot := (((((r1.thenDo rz).thenDo ra1).thenDo rb).thenDo rcopy).thenDo rf1).thenDo rf2
  have hsteps : 1 + 6 * W + 1 + 1 + 10 * L + 1 + 1 = 6 * W + 10 * L + 5 := by omega
  rw [hsteps] at htot
  have hmem_sf : sf.mem = sf0.mem := hmf.trans hmf1
  have hres := getS_shlWords_eq hL
    (fun j hj => by
      have : rdW sf (dst + 8 * j) = rdW sf0 (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hmem_sf]
      rw [this]; exact hlof0 j hj)
    (fun j hj => by
      have : rdW sf (dst + 8 * (W + j)) = rdW sf0 (dst + 8 * (W + j)) := by unfold rdW MachineState.getMem; rw [hmem_sf]
      rw [this]; exact hhif0 j hj)
  exact ⟨sf, htot, hpcf,
    hmemf0.trans (MemOnlyIn.of_mem_eq hmem_sf _ _),
    fun r hcs => (hrf r).trans ((hrf1 r).trans (hregf0 r (isCalleeSaved_isNotTemp hcs))),
    hres.1, hres.2⟩


end Submission.Step0
