import Submission.FPHelpers

/-!
# Verified 1-Bit Shifted `MU` Storage Leaf Routines (`FP_L_MU = 5`, `FP_L_W = 8`)

Stores `MU_stored = floor(MU_row / 2)` in 5 signed 64-bit limbs (`[-2^319, 2^319 - 1]`, saving
128 bits per triangular entry = `-1.04 Mb` on `dim-128`), and reconstructs `MU_eff = 2 * MU_stored`
into 8 signed limbs in 28 cycles:
1. `run_mu_load_shl1` (`1718..1745`, 28 cycles): `getS sf dst 8 = 2 * getS s src 5`
2. `run_mu_store_shr1` (`1746..1772`, 27 cycles): `getS sf dst 5 = getS s src 8 / 2`
   (for all `-(2^320) ≤ getS s src 8 < 2^320`)
-/

set_option maxHeartbeats 800000

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem rdW_mem_eq' {s s' : State} (h : s'.mem = s.mem) (a : Nat) : rdW s' a = rdW s a := by
  simp [rdW, MachineState.getMem, h]

private theorem bv64_shl1_toNat (w : BitVec 64) :
    (w <<< (1 : BitVec 6).toNat).toNat = (w.toNat % 2 ^ 63) * 2 := by
  rw [BitVec.toNat_shiftLeft, show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := by decide
  rw [h64, Nat.mul_mod_mul_right]

private theorem bv64_shr63_toNat (w : BitVec 64) :
    (w >>> (63 : BitVec 6).toNat).toNat = w.toNat / 2 ^ 63 := by
  rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 by decide, Nat.shiftRight_eq_div_pow]

private theorem bv64_shr1_toNat (w : BitVec 64) :
    (w >>> (1 : BitVec 6).toNat).toNat = w.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftRight_eq_div_pow, pow_one]

private theorem bv64_shl63_toNat (w : BitVec 64) :
    (w <<< (63 : BitVec 6).toNat).toNat = (w.toNat % 2) * 2 ^ 63 := by
  rw [BitVec.toNat_shiftLeft, show (63 : BitVec 6).toNat = 63 by decide, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  rw [h64, Nat.mul_mod_mul_right]

private theorem bv64_or_shl1_shr63_toNat (hi lo : BitVec 64) :
    ((hi <<< (1 : BitVec 6).toNat) ||| (lo >>> (63 : BitVec 6).toNat)).toNat =
      (hi.toNat % 2 ^ 63) * 2 + lo.toNat / 2 ^ 63 := by
  have h1 := bv64_shl1_toNat hi
  have h2 := bv64_shr63_toNat lo
  have hlo : lo.toNat / 2 ^ 63 ≤ 1 := by have := lo.isLt; omega
  have hdisj : ((hi <<< (1 : BitVec 6).toNat) &&& (lo >>> (63 : BitVec 6).toNat)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h1, h2]
    have : ((hi.toNat % 2 ^ 63) * 2) &&& (lo.toNat / 2 ^ 63) = 0 := by
      rcases (show lo.toNat / 2 ^ 63 = 0 ∨ lo.toNat / 2 ^ 63 = 1 by omega) with h0 | h1'
      · rw [h0]; simp
      · rw [h1', Nat.and_one_is_mod]; omega
    simpa using this
  have hor_add : ((hi <<< (1 : BitVec 6).toNat) ||| (lo >>> (63 : BitVec 6).toNat)) =
      (hi <<< (1 : BitVec 6).toNat) + (lo >>> (63 : BitVec 6).toNat) := by
    exact (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  rw [hor_add, BitVec.toNat_add, h1, h2]
  have hhi_lt : hi.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_or_shr1_shl63_toNat (lo hi : BitVec 64) :
    ((lo >>> (1 : BitVec 6).toNat) ||| (hi <<< (63 : BitVec 6).toNat)).toNat =
      lo.toNat / 2 + (hi.toNat % 2) * 2 ^ 63 := by
  have h1 := bv64_shr1_toNat lo
  have h2 := bv64_shl63_toNat hi
  have hlo : lo.toNat / 2 < 2 ^ 63 := by have := lo.isLt; omega
  have hhi : hi.toNat % 2 ≤ 1 := by omega
  have hdisj : ((lo >>> (1 : BitVec 6).toNat) &&& (hi <<< (63 : BitVec 6).toNat)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_eq_getElem hb, BitVec.getElem_eq_testBit_toNat, h1]
    rw [BitVec.getLsbD_eq_getElem hb, BitVec.getElem_eq_testBit_toNat, h2]
    by_cases hb63 : b < 63
    · have h0 : ((hi.toNat % 2) * 2 ^ 63).testBit b = false := by
        rw [Nat.testBit_mul_two_pow]; simp [show ¬(63 ≤ b) by omega]
      rw [h0, Bool.and_false]
    · have hb_eq : b = 63 := by omega
      subst hb_eq
      have h0 : (lo.toNat / 2).testBit 63 = false := Nat.testBit_lt_two_pow hlo
      rw [h0, Bool.false_and]
  have hor_add : ((lo >>> (1 : BitVec 6).toNat) ||| (hi <<< (63 : BitVec 6).toNat)) =
      (lo >>> (1 : BitVec 6).toNat) + (hi <<< (63 : BitVec 6).toNat) := by
    exact (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  rw [hor_add, BitVec.toNat_add, h1, h2]
  exact Nat.mod_eq_of_lt (by omega)

-- =====================================================================
-- 1. Pure arithmetic correctness of `mu_load_shl1` & `mu_store_shr1`
-- =====================================================================

private theorem getS_shl1_5_to_8 {s s' : State} {dst src : Nat}
    (hw0 : rdW s' dst = rdW s src <<< (1 : BitVec 6).toNat)
    (hw1 : rdW s' (dst + 8) = (rdW s (src + 8) <<< (1 : BitVec 6).toNat) ||| (rdW s src >>> (63 : BitVec 6).toNat))
    (hw2 : rdW s' (dst + 16) = (rdW s (src + 16) <<< (1 : BitVec 6).toNat) ||| (rdW s (src + 8) >>> (63 : BitVec 6).toNat))
    (hw3 : rdW s' (dst + 24) = (rdW s (src + 24) <<< (1 : BitVec 6).toNat) ||| (rdW s (src + 16) >>> (63 : BitVec 6).toNat))
    (hw4 : rdW s' (dst + 32) = (rdW s (src + 32) <<< (1 : BitVec 6).toNat) ||| (rdW s (src + 24) >>> (63 : BitVec 6).toNat))
    (hw5 : rdW s' (dst + 40) = (rdW s (src + 32)).sshiftRight 63)
    (hw6 : rdW s' (dst + 48) = (rdW s (src + 32)).sshiftRight 63)
    (hw7 : rdW s' (dst + 56) = (rdW s (src + 32)).sshiftRight 63) :
    getS s' dst 8 = 2 * getS s src 5 := by
  let a0 := rdW s src
  let a1 := rdW s (src + 8)
  let a2 := rdW s (src + 16)
  let a3 := rdW s (src + 24)
  let a4 := rdW s (src + 32)
  have hu5 : getU s src 5 =
      a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192 + a4.toNat * 2 ^ 256 := by
    simp [getU, Finset.sum_range_succ, a0, a1, a2, a3, a4]
  have hd5 : getU s' dst 5 =
      (a0.toNat % 2 ^ 63) * 2 +
      ((a1.toNat % 2 ^ 63) * 2 + a0.toNat / 2 ^ 63) * 2 ^ 64 +
      ((a2.toNat % 2 ^ 63) * 2 + a1.toNat / 2 ^ 63) * 2 ^ 128 +
      ((a3.toNat % 2 ^ 63) * 2 + a2.toNat / 2 ^ 63) * 2 ^ 192 +
      ((a4.toNat % 2 ^ 63) * 2 + a3.toNat / 2 ^ 63) * 2 ^ 256 := by
    have h := (show getU s' dst 5 =
        (rdW s' dst).toNat + (rdW s' (dst + 8)).toNat * 2 ^ 64 + (rdW s' (dst + 16)).toNat * 2 ^ 128 +
        (rdW s' (dst + 24)).toNat * 2 ^ 192 + (rdW s' (dst + 32)).toNat * 2 ^ 256 by
      simp [getU, Finset.sum_range_succ])
    rw [h, hw0, hw1, hw2, hw3, hw4, bv64_shl1_toNat, bv64_or_shl1_shr63_toNat,
      bv64_or_shl1_shr63_toNat, bv64_or_shl1_shr63_toNat, bv64_or_shl1_shr63_toNat]
  have h2u : getU s' dst 5 + (a4.toNat / 2 ^ 63) * 2 ^ 320 = 2 * getU s src 5 := by
    have hm0 : a0.toNat = a0.toNat % 2 ^ 63 + (a0.toNat / 2 ^ 63) * 2 ^ 63 := by
      have := Nat.mod_add_div a0.toNat (2 ^ 63); omega
    have hm1 : a1.toNat = a1.toNat % 2 ^ 63 + (a1.toNat / 2 ^ 63) * 2 ^ 63 := by
      have := Nat.mod_add_div a1.toNat (2 ^ 63); omega
    have hm2 : a2.toNat = a2.toNat % 2 ^ 63 + (a2.toNat / 2 ^ 63) * 2 ^ 63 := by
      have := Nat.mod_add_div a2.toNat (2 ^ 63); omega
    have hm3 : a3.toNat = a3.toNat % 2 ^ 63 + (a3.toNat / 2 ^ 63) * 2 ^ 63 := by
      have := Nat.mod_add_div a3.toNat (2 ^ 63); omega
    have hm4 : a4.toNat = a4.toNat % 2 ^ 63 + (a4.toNat / 2 ^ 63) * 2 ^ 63 := by
      have := Nat.mod_add_div a4.toNat (2 ^ 63); omega
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by rw [← pow_succ']
    have h128 : (2 : Nat) ^ 128 = 4 * (2 ^ 63) ^ 2 := by
      rw [show (128 : Nat) = 64 * 2 by decide, pow_mul, h64, mul_pow]; norm_num
    have h192 : (2 : Nat) ^ 192 = 8 * (2 ^ 63) ^ 3 := by
      rw [show (192 : Nat) = 64 * 3 by decide, pow_mul, h64, mul_pow]; norm_num
    have h256 : (2 : Nat) ^ 256 = 16 * (2 ^ 63) ^ 4 := by
      rw [show (256 : Nat) = 64 * 4 by decide, pow_mul, h64, mul_pow]; norm_num
    have h320 : (2 : Nat) ^ 320 = 32 * (2 ^ 63) ^ 5 := by
      rw [show (320 : Nat) = 64 * 5 by decide, pow_mul, h64, mul_pow]; norm_num
    rw [hd5, hu5]
    conv_rhs => rw [hm0, hm1, hm2, hm3, hm4]
    rw [h320, h256, h192, h128, h64]
    generalize (2 : Nat) ^ 63 = B
    ring
  have hsp8 : getU s' dst 8 = getU s' dst 5 + 2 ^ 320 * getU s' (dst + 40) 3 := by
    simpa only [show 5 + 3 = 8 by decide, show 64 * 5 = 320 by decide, show 8 * 5 = 40 by decide] using
      getU_split s' dst 5 3
  have ha4_lt := a4.isLt
  have hlo4_lt : a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192 < 2 ^ 256 := by
    have := getU_lt_pow64 s src 4
    simpa [getU, Finset.sum_range_succ, a0, a1, a2, a3] using this
  have hsrai := bv64_srai63_val a4
  have hhi3_eq : getU s' (dst + 40) 3 = if a4.toNat < 2 ^ 63 then 0 else 2 ^ 192 - 1 := by
    by_cases hs : a4.toNat < 2 ^ 63
    · rw [ite_eq_left hs]
      refine getU_const_zero s' (dst + 40) 3 fun t ht => ?_
      have hw : rdW s' (dst + 40 + 8 * t) = a4.sshiftRight 63 := by
        interval_cases t
        · simpa using hw5
        · simpa [show dst + 40 + 8 = dst + 48 by omega] using hw6
        · simpa [show dst + 40 + 16 = dst + 56 by omega] using hw7
      rw [hw]; apply BitVec.eq_of_toNat_eq; rw [hsrai, ite_eq_left hs]; rfl
    · rw [ite_eq_right hs]
      refine getU_const_ones s' (dst + 40) 3 fun t ht => ?_
      have hw : rdW s' (dst + 40 + 8 * t) = a4.sshiftRight 63 := by
        interval_cases t
        · simpa using hw5
        · simpa [show dst + 40 + 8 = dst + 48 by omega] using hw6
        · simpa [show dst + 40 + 16 = dst + 56 by omega] using hw7
      rw [hw, hsrai, ite_eq_right hs]
  have h5_lt : getU s src 5 < 2 ^ 319 ↔ a4.toNat < 2 ^ 63 := by
    rw [hu5]
    have hpow : (2 : Nat) ^ 319 = 2 ^ 63 * 2 ^ 256 := by rw [← pow_add]
    rw [hpow]
    set lo := a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192
    set B := (2 : Nat) ^ 256
    constructor
    · intro h
      by_contra hge
      have h1 : 2 ^ 63 * B ≤ a4.toNat * B := Nat.mul_le_mul_right B (by omega)
      omega
    · intro h
      have h1 : (a4.toNat + 1) * B ≤ 2 ^ 63 * B := Nat.mul_le_mul_right B (by omega)
      have h2 : a4.toNat * B + B = (a4.toNat + 1) * B := by ring
      omega
  unfold getS; dsimp only
  rw [show 64 * 8 - 1 = 511 by decide, show 64 * 8 = 512 by decide,
      show 64 * 5 - 1 = 319 by decide, show 64 * 5 = 320 by decide]
  by_cases hs : a4.toNat < 2 ^ 63
  · have hdiv0 : a4.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hs
    have h5lt : getU s src 5 < 2 ^ 319 := h5_lt.mpr hs
    have hu8_eq : getU s' dst 8 = 2 * getU s src 5 := by
      rw [hsp8, hhi3_eq, ite_eq_left hs, mul_zero, add_zero]
      rw [hdiv0, zero_mul, add_zero] at h2u; exact h2u
    have h8lt : getU s' dst 8 < 2 ^ 511 := by
      rw [hu8_eq]
      have hpow_le : 2 * 2 ^ 319 ≤ 2 ^ 511 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by decide)
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h5lt (by decide)) hpow_le
    rw [ite_eq_left h8lt, ite_eq_left h5lt, hu8_eq]; push_cast; ring
  · have hdiv1 : a4.toNat / 2 ^ 63 = 1 := by omega
    have h5ge : ¬(getU s src 5 < 2 ^ 319) := fun h => hs (h5_lt.mp h)
    have h5ge' : 2 ^ 319 ≤ getU s src 5 := Nat.le_of_not_lt h5ge
    have h5lt320 : getU s src 5 < 2 ^ 320 := getU_lt_pow64 s src 5
    have h2_320_eq : 2 * 2 ^ 319 = 2 ^ 320 := by rw [← pow_succ']
    have h320_le_2u : 2 ^ 320 ≤ 2 * getU s src 5 := by
      rw [← h2_320_eq]; exact Nat.mul_le_mul_left 2 h5ge'
    have h2_320_le_512 : 2 * 2 ^ 320 ≤ 2 ^ 512 := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by decide)
    have hu5_eq : getU s' dst 5 = 2 * getU s src 5 - 2 ^ 320 := by
      rw [hdiv1, one_mul] at h2u
      exact Nat.eq_sub_of_add_eq h2u
    have hu8_eq : getU s' dst 8 = 2 * getU s src 5 + (2 ^ 512 - 2 * 2 ^ 320) := by
      rw [hsp8, hhi3_eq, ite_eq_right hs, hu5_eq]
      have hpow : 2 ^ 320 * (2 ^ 192 - 1) = 2 ^ 512 - 2 ^ 320 := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
      rw [hpow]
      generalize (2 : Nat) ^ 320 = A at h320_le_2u h2_320_le_512 ⊢
      generalize (2 : Nat) ^ 512 = B at h2_320_le_512 ⊢
      omega
    have h8ge : ¬(getU s' dst 8 < 2 ^ 511) := by
      rw [hu8_eq]
      have h320_le_511 : 2 ^ 320 ≤ 2 ^ 511 := Nat.pow_le_pow_right (by decide) (by decide)
      have h512_eq : 2 ^ 512 = 2 * 2 ^ 511 := by rw [← pow_succ']
      rw [h512_eq]
      generalize (2 : Nat) ^ 320 = A at h320_le_2u h320_le_511 ⊢
      generalize (2 : Nat) ^ 511 = H at h320_le_511 ⊢
      omega
    rw [ite_eq_right h8ge, ite_eq_right h5ge, hu8_eq]
    have hcast : ((2 * getU s src 5 + (2 ^ 512 - 2 * 2 ^ 320) : Nat) : Int) =
        2 * (getU s src 5 : Int) + ((2 ^ 512 : Int) - 2 * (2 ^ 320 : Int)) := by
      rw [Nat.cast_add, Nat.cast_sub h2_320_le_512, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; ring

private theorem int_ediv2_bounds {H x : Int} (h1 : -(2 * H) ≤ x) (h2 : x < 2 * H) :
    -H ≤ x / 2 ∧ x / 2 < H := by omega

private theorem getS_shr1_8_to_5 {s s' : State} {dst src : Nat}
    (hw0 : rdW s' dst = (rdW s src >>> (1 : BitVec 6).toNat) ||| (rdW s (src + 8) <<< (63 : BitVec 6).toNat))
    (hw1 : rdW s' (dst + 8) = (rdW s (src + 8) >>> (1 : BitVec 6).toNat) ||| (rdW s (src + 16) <<< (63 : BitVec 6).toNat))
    (hw2 : rdW s' (dst + 16) = (rdW s (src + 16) >>> (1 : BitVec 6).toNat) ||| (rdW s (src + 24) <<< (63 : BitVec 6).toNat))
    (hw3 : rdW s' (dst + 24) = (rdW s (src + 24) >>> (1 : BitVec 6).toNat) ||| (rdW s (src + 32) <<< (63 : BitVec 6).toNat))
    (hw4 : rdW s' (dst + 32) = (rdW s (src + 32) >>> (1 : BitVec 6).toNat) ||| (rdW s (src + 40) <<< (63 : BitVec 6).toNat))
    (hlo : -(2 ^ 320 : Int) ≤ getS s src 8)
    (hhi : getS s src 8 < 2 ^ 320) :
    getS s' dst 5 = getS s src 8 / 2 := by
  let a0 := (rdW s src).toNat
  let a1 := (rdW s (src + 8)).toNat
  let a2 := (rdW s (src + 16)).toNat
  let a3 := (rdW s (src + 24)).toNat
  let a4 := (rdW s (src + 32)).toNat
  let a5 := (rdW s (src + 40)).toNat
  have hu6 : getU s src 6 =
      a0 + a1 * 2 ^ 64 + a2 * 2 ^ 128 + a3 * 2 ^ 192 + a4 * 2 ^ 256 + a5 * 2 ^ 320 := by
    simp [getU, Finset.sum_range_succ, a0, a1, a2, a3, a4, a5]
  have hd5 : getU s' dst 5 =
      (a0 / 2 + (a1 % 2) * 2 ^ 63) +
      (a1 / 2 + (a2 % 2) * 2 ^ 63) * 2 ^ 64 +
      (a2 / 2 + (a3 % 2) * 2 ^ 63) * 2 ^ 128 +
      (a3 / 2 + (a4 % 2) * 2 ^ 63) * 2 ^ 192 +
      (a4 / 2 + (a5 % 2) * 2 ^ 63) * 2 ^ 256 := by
    have h := (show getU s' dst 5 =
        (rdW s' dst).toNat + (rdW s' (dst + 8)).toNat * 2 ^ 64 + (rdW s' (dst + 16)).toNat * 2 ^ 128 +
        (rdW s' (dst + 24)).toNat * 2 ^ 192 + (rdW s' (dst + 32)).toNat * 2 ^ 256 by
      simp [getU, Finset.sum_range_succ])
    rw [h, hw0, hw1, hw2, hw3, hw4, bv64_or_shr1_shl63_toNat, bv64_or_shr1_shl63_toNat,
      bv64_or_shr1_shl63_toNat, bv64_or_shr1_shl63_toNat, bv64_or_shr1_shl63_toNat]
  have hu_rel : getU s src 6 = a0 % 2 + 2 * (getU s' dst 5 + (a5 / 2) * 2 ^ 320) := by
    have hm0 : a0 = a0 % 2 + 2 * (a0 / 2) := (Nat.mod_add_div a0 2).symm
    have hm1 : a1 = a1 % 2 + 2 * (a1 / 2) := (Nat.mod_add_div a1 2).symm
    have hm2 : a2 = a2 % 2 + 2 * (a2 / 2) := (Nat.mod_add_div a2 2).symm
    have hm3 : a3 = a3 % 2 + 2 * (a3 / 2) := (Nat.mod_add_div a3 2).symm
    have hm4 : a4 = a4 % 2 + 2 * (a4 / 2) := (Nat.mod_add_div a4 2).symm
    have hm5 : a5 = a5 % 2 + 2 * (a5 / 2) := (Nat.mod_add_div a5 2).symm
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by rw [← pow_succ']
    have h128 : (2 : Nat) ^ 128 = 4 * (2 ^ 63) ^ 2 := by
      rw [show (128 : Nat) = 64 * 2 by decide, pow_mul, h64, mul_pow]; norm_num
    have h192 : (2 : Nat) ^ 192 = 8 * (2 ^ 63) ^ 3 := by
      rw [show (192 : Nat) = 64 * 3 by decide, pow_mul, h64, mul_pow]; norm_num
    have h256 : (2 : Nat) ^ 256 = 16 * (2 ^ 63) ^ 4 := by
      rw [show (256 : Nat) = 64 * 4 by decide, pow_mul, h64, mul_pow]; norm_num
    have h320 : (2 : Nat) ^ 320 = 32 * (2 ^ 63) ^ 5 := by
      rw [show (320 : Nat) = 64 * 5 by decide, pow_mul, h64, mul_pow]; norm_num
    rw [hu6, hd5]
    conv_lhs => rw [hm0, hm1, hm2, hm3, hm4, hm5]
    rw [h320, h256, h192, h128, h64]
    generalize (2 : Nat) ^ 63 = B
    ring
  have hsp8 : getU s src 8 = getU s src 6 + 2 ^ 384 * getU s (src + 48) 2 := by
    simpa only [show 6 + 2 = 8 by decide, show 64 * 6 = 384 by decide, show 8 * 6 = 48 by decide] using
      getU_split s src 6 2
  have hdiv_u8 : getU s src 8 / 2 = getU s' dst 5 + (a5 / 2) * 2 ^ 320 + 2 ^ 383 * getU s (src + 48) 2 := by
    have hrem : a0 % 2 < 2 := Nat.mod_lt _ (by decide)
    have h384 : (2 : Nat) ^ 384 = 2 * 2 ^ 383 := by rw [← pow_succ']
    have hrew : getU s src 8 = a0 % 2 + 2 * (getU s' dst 5 + (a5 / 2) * 2 ^ 320 + 2 ^ 383 * getU s (src + 48) 2) := by
      rw [hsp8, hu_rel, h384]; ring
    rw [hrew, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hrem, zero_add]
  obtain ⟨q8, hq8⟩ := Int.dvd_of_emod_eq_zero (getS_sub_getU_mod s src 8)
  obtain ⟨qd, hqd⟩ := Int.dvd_of_emod_eq_zero (getS_sub_getU_mod s' dst 5)
  have hs8_eq : getS s src 8 = (getU s src 8 : Int) + (2 ^ 512 : Int) * q8 := by
    have h1 : getS s src 8 = (2 ^ (64 * 8) : Int) * q8 + (getU s src 8 : Int) := sub_eq_iff_eq_add.mp hq8
    rw [show 64 * 8 = 512 by decide] at h1
    rw [h1, add_comm]
  have hdiv_s8 : getS s src 8 / 2 = (getU s src 8 / 2 : Nat) + (2 ^ 511 : Int) * q8 := by
    have hp : (2 ^ 512 : Int) = 2 * (2 ^ 511 : Int) := by
      rw [show (512 : Nat) = 511 + 1 by decide, pow_succ']
    rw [hs8_eq, hp, mul_assoc, Int.add_mul_ediv_left _ _ (by decide)]
    rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv]
  have hmod_diff : (getS s' dst 5 - getS s src 8 / 2) % (2 ^ (64 * 5) : Int) = 0 := by
    have hsd : getS s' dst 5 = (getU s' dst 5 : Int) + (2 ^ (64 * 5) : Int) * qd := by
      rw [add_comm]; exact sub_eq_iff_eq_add.mp hqd
    rw [hdiv_s8, hdiv_u8, hsd]
    have h320 : (2 ^ (64 * 5) : Int) = (2 ^ 320 : Int) := by rw [show 64 * 5 = 320 by decide]
    have h383 : (2 ^ 383 : Int) = (2 ^ 320 : Int) * (2 ^ 63 : Int) := by
      rw [show (383 : Nat) = 320 + 63 by decide, pow_add]
    have h511 : (2 ^ 511 : Int) = (2 ^ 320 : Int) * (2 ^ 191 : Int) := by
      rw [show (511 : Nat) = 320 + 191 by decide, pow_add]
    have heq : ((getU s' dst 5 : Int) + (2 ^ 320 : Int) * qd) -
        (((getU s' dst 5 + a5 / 2 * 2 ^ 320 + 2 ^ 383 * getU s (src + 48) 2 : Nat) : Int) + (2 ^ 511 : Int) * q8) =
        (2 ^ 320 : Int) * (qd - ((a5 / 2 : Nat) : Int) - (2 ^ 63 : Int) * (getU s (src + 48) 2 : Int) - (2 ^ 191 : Int) * q8) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_ofNat, h383, h511]
      generalize (2 : Int) ^ 320 = A
      generalize (2 : Int) ^ 63 = B
      generalize (2 : Int) ^ 191 = C
      ring
    rw [h320, heq]; exact Int.mul_emod_right _ _
  have hb := getS_bounds s' dst 5 (by decide)
  have hpow320 : (2 ^ 320 : Int) = 2 * (2 ^ (64 * 5 - 1) : Int) := by
    rw [show 64 * 5 - 1 = 319 by decide, show (320 : Nat) = 319 + 1 by decide, pow_succ']
  have hbounds := int_ediv2_bounds (hpow320 ▸ hlo) (hpow320 ▸ hhi)
  exact eq_of_mod_pow64 (by decide) hmod_diff hb.1 hb.2 hbounds.1 hbounds.2

-- =====================================================================
-- 2. Verified `mu_load_shl1` (`1718..1745`, 28 cycles)
-- =====================================================================

private theorem step_shl1_mid {regions : MemoryRegions} {s : State} {idx dst src off : Nat} {prev_c : BitVec 64}
    (hidx : idx + 10 < 2 ^ 40) (hoff : off < 2048)
    (hsrc_w : src + off + 8 ≤ MEMORY_BYTES ∧ (src + off) % 8 = 0 ∧ regions.permits image (src + off) 8 false = true)
    (hdst_w : dst + off + 8 ≤ MEMORY_BYTES ∧ (dst + off) % 8 = 0 ∧ regions.permits image (dst + off) 8 true = true)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (BitVec.ofNat 12 off))))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (1 : BitVec 6))))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (BitVec.ofNat 12 off))))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx7 : s.getReg .x7 = prev_c) :
    let w := rdW s (src + off)
    ∃ s' : State, GuardedRuns regions image s s' 4 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧
      s'.getReg .x5 = w ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      rdW s' (dst + off) = (w <<< (1 : BitVec 6).toNat) ||| prev_c ∧
      (∀ a, a < 2 ^ 64 → a ≠ dst + off → rdW s' a = rdW s a) := by
  intro w
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := idx)
    (addr := src + off) (by omega) hpc hdec0 (by rw [hx11, bv64_add_sext12_nat hoff])
    hsrc_w.1 hsrc_w.2.1 hsrc_w.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := idx + 1)
    (rd := .x6) (val := w <<< (1 : BitVec 6).toNat) (by omega) hpc1 hdec1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_1]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := idx + 2)
    (rd := .x6) (val := (w <<< (1 : BitVec 6).toNat) ||| prev_c) (by omega) hpc2 hdec2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx6_2, (hr2 .x7 (by decide)).trans ((hr1 .x7 (by decide)).trans hx7)]) (by decide)
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := idx + 3)
    (addr := dst + off) (by omega) hpc3 hdec3
    (by rw [(hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)), bv64_add_sext12_nat hoff])
    hdst_w.1 hdst_w.2.1 hdst_w.2.2
  have hrun := ((r1.thenDo r2).thenDo r3).thenDo r4
  simp only [instructionCycles] at hrun
  exact ⟨s4, hrun, by rwa [show idx + 3 + 1 = idx + 4 by omega] at hpc4,
    (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1)),
    fun r h5 h6 => (hr4 r).trans ((hr3 r h6).trans ((hr2 r h6).trans (hr1 r h5))),
    hwr4.trans hx6_3,
    fun a ha hne => (hfr4 a ha hne).trans (rdW_mem_eq' (hm3.trans (hm2.trans hm1)) a)⟩

theorem run_mu_load_shl1 {regions : MemoryRegions} {s : State} {dst src ret : Nat}
    (hdst : BufOk regions dst 8 true) (hsrc : BufOk regions src 5 false)
    (hdisj : dst + 64 ≤ src ∨ src + 40 ≤ dst)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_mu_load_shl1))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src) :
    ∃ sf : State, GuardedRunsLe regions s sf 28 28 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 64) ∧
      getS sf dst 8 = 2 * getS s src 5 := by
  have hdst_lt := hdst.lt_pow64
  have hsrc_lt := hsrc.lt_pow64
  have hs0 := hsrc.word (show 0 < 5 by decide); have hs1 := hsrc.word (show 1 < 5 by decide)
  have hs2 := hsrc.word (show 2 < 5 by decide); have hs3 := hsrc.word (show 3 < 5 by decide)
  have hs4 := hsrc.word (show 4 < 5 by decide)
  have hd0 := hdst.word (show 0 < 8 by decide); have hd1 := hdst.word (show 1 < 8 by decide)
  have hd2 := hdst.word (show 2 < 8 by decide); have hd3 := hdst.word (show 3 < 8 by decide)
  have hd4 := hdst.word (show 4 < 8 by decide); have hd5 := hdst.word (show 5 < 8 by decide)
  have hd6 := hdst.word (show 6 < 8 by decide); have hd7 := hdst.word (show 7 < 8 by decide)
  let a0 := rdW s src; let a1 := rdW s (src + 8); let a2 := rdW s (src + 16)
  let a3 := rdW s (src + 24); let a4 := rdW s (src + 32)
  -- 1718..1721: w0
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1718)
    (addr := src) (by decide) hpc dec_1718 (by rw [hx11, sext12_zero, BitVec.add_zero])
    (by simpa using hs0.1) (by simpa using hs0.2.1) (by simpa using hs0.2.2) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1719)
    (rd := .x6) (val := a0 <<< (1 : BitVec 6).toNat) (by decide) hpc1 dec_1719 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_1]) (by decide)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 1720)
    (addr := dst) (by decide) hpc2 dec_1720
    (by rw [(hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10), sext12_zero, BitVec.add_zero])
    (by simpa using hd0.1) (by simpa using hd0.2.1) (by simpa using hd0.2.2)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1721)
    (rd := .x7) (val := a0 >>> (63 : BitVec 6).toNat) (by decide) hpc3 dec_1721 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx5_1)]) (by decide)
  have hkp4 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s4.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr4 r h7).trans ((hr3 r).trans ((hr2 r h6).trans (hr1 r h5)))
  have hfr4 : ∀ a, a < 2 ^ 64 → a ≠ dst → rdW s4 a = rdW s a := fun a ha hne =>
    (rdW_mem_eq' hm4 a).trans ((hfr3 a ha hne).trans (rdW_mem_eq' (hm2.trans hm1) a))
  have hw0_4 : rdW s4 dst = a0 <<< (1 : BitVec 6).toNat := (rdW_mem_eq' hm4 dst).trans (hwr3.trans hx6_2)
  -- 1722..1726: w1
  obtain ⟨s5, r5, hpc5, hx5_5, hkp5_4, hw1_5, hfr5_4⟩ := step_shl1_mid (regions := regions) (s := s4)
    (idx := 1722) (dst := dst) (src := src) (off := 8) (prev_c := a0 >>> (63 : BitVec 6).toNat)
    (by decide) (by decide) (by simpa using hs1) (by simpa using hd1) hpc4
    dec_1722 dec_1723 dec_1724 dec_1725 (hkp4 .x10 (by decide) (by decide) (by decide) |>.trans hx10)
    (hkp4 .x11 (by decide) (by decide) (by decide) |>.trans hx11) hx7_4
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 1726)
    (rd := .x7) (val := a1 >>> (63 : BitVec 6).toNat) (by decide) hpc5 dec_1726 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_5, hfr4 (src + 8) (by omega) (by omega)]) (by decide)
  have hkp6 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s6.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr6 r h7).trans ((hkp5_4 r h5 h6).trans (hkp4 r h5 h6 h7))
  have hfr6 : ∀ a, a < 2 ^ 64 → a ≠ dst → a ≠ dst + 8 → rdW s6 a = rdW s a := fun a ha h0 h1 =>
    (rdW_mem_eq' hm6 a).trans ((hfr5_4 a ha h1).trans (hfr4 a ha h0))
  -- 1727..1731: w2
  obtain ⟨s7, r7, hpc7, hx5_7, hkp7_6, hw2_7, hfr7_6⟩ := step_shl1_mid (regions := regions) (s := s6)
    (idx := 1727) (dst := dst) (src := src) (off := 16) (prev_c := a1 >>> (63 : BitVec 6).toNat)
    (by decide) (by decide) (by simpa using hs2) (by simpa using hd2) hpc6
    dec_1727 dec_1728 dec_1729 dec_1730 (hkp6 .x10 (by decide) (by decide) (by decide) |>.trans hx10)
    (hkp6 .x11 (by decide) (by decide) (by decide) |>.trans hx11) hx7_6
  obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 1731)
    (rd := .x7) (val := a2 >>> (63 : BitVec 6).toNat) (by decide) hpc7 dec_1731 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_7, hfr6 (src + 16) (by omega) (by omega) (by omega)]) (by decide)
  have hkp8 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s8.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr8 r h7).trans ((hkp7_6 r h5 h6).trans (hkp6 r h5 h6 h7))
  have hfr8 : ∀ a, a < 2 ^ 64 → a ≠ dst → a ≠ dst + 8 → a ≠ dst + 16 → rdW s8 a = rdW s a := fun a ha h0 h1 h2 =>
    (rdW_mem_eq' hm8 a).trans ((hfr7_6 a ha h2).trans (hfr6 a ha h0 h1))
  -- 1732..1736: w3
  obtain ⟨s9, r9, hpc9, hx5_9, hkp9_8, hw3_9, hfr9_8⟩ := step_shl1_mid (regions := regions) (s := s8)
    (idx := 1732) (dst := dst) (src := src) (off := 24) (prev_c := a2 >>> (63 : BitVec 6).toNat)
    (by decide) (by decide) (by simpa using hs3) (by simpa using hd3) hpc8
    dec_1732 dec_1733 dec_1734 dec_1735 (hkp8 .x10 (by decide) (by decide) (by decide) |>.trans hx10)
    (hkp8 .x11 (by decide) (by decide) (by decide) |>.trans hx11) hx7_8
  obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 1736)
    (rd := .x7) (val := a3 >>> (63 : BitVec 6).toNat) (by decide) hpc9 dec_1736 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_9, hfr8 (src + 24) (by omega) (by omega) (by omega) (by omega)]) (by decide)
  have hkp10 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s10.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr10 r h7).trans ((hkp9_8 r h5 h6).trans (hkp8 r h5 h6 h7))
  have hfr10 : ∀ a, a < 2 ^ 64 → a ≠ dst → a ≠ dst + 8 → a ≠ dst + 16 → a ≠ dst + 24 → rdW s10 a = rdW s a :=
    fun a ha h0 h1 h2 h3 => (rdW_mem_eq' hm10 a).trans ((hfr9_8 a ha h3).trans (hfr8 a ha h0 h1 h2))
  -- 1737..1740: w4
  obtain ⟨s11, r11, hpc11, hx5_11, hkp11_10, hw4_11, hfr11_10⟩ := step_shl1_mid (regions := regions) (s := s10)
    (idx := 1737) (dst := dst) (src := src) (off := 32) (prev_c := a3 >>> (63 : BitVec 6).toNat)
    (by decide) (by decide) (by simpa using hs4) (by simpa using hd4) hpc10
    dec_1737 dec_1738 dec_1739 dec_1740 (hkp10 .x10 (by decide) (by decide) (by decide) |>.trans hx10)
    (hkp10 .x11 (by decide) (by decide) (by decide) |>.trans hx11) hx7_10
  -- 1741..1745: SRAI sign, SD dst[5..7], RET
  let sg : BitVec 64 := a4.sshiftRight 63
  obtain ⟨s12, r12, hpc12, hm12, hx6_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 1741)
    (rd := .x6) (val := sg) (by decide) hpc11 dec_1741 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_11, hfr10 (src + 32) (by omega) (by omega) (by omega) (by omega) (by omega)]; rfl) (by decide)
  have hx10_12 : s12.getReg .x10 = BitVec.ofNat 64 dst :=
    (hr12 .x10 (by decide)).trans ((hkp11_10 .x10 (by decide) (by decide)).trans ((hkp10 .x10 (by decide) (by decide) (by decide)).trans hx10))
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12) (idx := 1742)
    (addr := dst + 40) (by decide) hpc12 dec_1742
    (by rw [hx10_12, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hd5.1) (by simpa using hd5.2.1) (by simpa using hd5.2.2)
  obtain ⟨s14, r14, hpc14, hwr14, hfr14, hr14⟩ := step_sd_ex (regions := regions) (s := s13) (idx := 1743)
    (addr := dst + 48) (by decide) hpc13 dec_1743
    (by rw [(hr13 .x10).trans hx10_12, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hd6.1) (by simpa using hd6.2.1) (by simpa using hd6.2.2)
  obtain ⟨s15, r15, hpc15, hwr15, hfr15, hr15⟩ := step_sd_ex (regions := regions) (s := s14) (idx := 1744)
    (addr := dst + 56) (by decide) hpc14 dec_1744
    (by rw [(hr14 .x10).trans ((hr13 .x10).trans hx10_12), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
    (by simpa using hd7.1) (by simpa using hd7.2.1) (by simpa using hd7.2.2)
  have hkp15 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s15.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr15 r).trans ((hr14 r).trans ((hr13 r).trans ((hr12 r h6).trans ((hkp11_10 r h5 h6).trans (hkp10 r h5 h6 h7)))))
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s15) (idx := 1745) (target := ret)
    (by decide) hpc15 dec_1745 ((hkp15 .x1 (by decide) (by decide) (by decide)).trans hra) hret
  have hfr_hi : ∀ a, a < 2 ^ 64 → a ≠ dst + 40 → a ≠ dst + 48 → a ≠ dst + 56 → rdW sf a = rdW s11 a := fun a ha h5 h6 h7 =>
    (rdW_mem_eq' hmf a).trans ((hfr15 a ha h7).trans ((hfr14 a ha h6).trans ((hfr13 a ha h5).trans (rdW_mem_eq' hm12 a))))
  have hmem : MemOnlyIn s sf dst (dst + 64) := fun a ha hd => by
    rw [hfr_hi a ha (by omega) (by omega) (by omega), hfr11_10 a ha (by omega), hfr10 a ha (by omega) (by omega) (by omega) (by omega)]
  have hfw0 : rdW sf dst = a0 <<< (1 : BitVec 6).toNat := by
    rw [hfr_hi dst (by omega) (by omega) (by omega) (by omega), hfr11_10 dst (by omega) (by omega),
        rdW_mem_eq' hm10, hfr9_8 dst (by omega) (by omega), rdW_mem_eq' hm8, hfr7_6 dst (by omega) (by omega),
        rdW_mem_eq' hm6, hfr5_4 dst (by omega) (by omega), hw0_4]
  have hfw1 : rdW sf (dst + 8) = (a1 <<< (1 : BitVec 6).toNat) ||| (a0 >>> (63 : BitVec 6).toNat) := by
    rw [hfr_hi (dst + 8) (by omega) (by omega) (by omega) (by omega), hfr11_10 (dst + 8) (by omega) (by omega),
        rdW_mem_eq' hm10, hfr9_8 (dst + 8) (by omega) (by omega), rdW_mem_eq' hm8, hfr7_6 (dst + 8) (by omega) (by omega),
        rdW_mem_eq' hm6, hw1_5, hfr4 (src + 8) (by omega) (by omega)]
  have hfw2 : rdW sf (dst + 16) = (a2 <<< (1 : BitVec 6).toNat) ||| (a1 >>> (63 : BitVec 6).toNat) := by
    rw [hfr_hi (dst + 16) (by omega) (by omega) (by omega) (by omega), hfr11_10 (dst + 16) (by omega) (by omega),
        rdW_mem_eq' hm10, hfr9_8 (dst + 16) (by omega) (by omega), rdW_mem_eq' hm8, hw2_7,
        hfr6 (src + 16) (by omega) (by omega) (by omega)]
  have hfw3 : rdW sf (dst + 24) = (a3 <<< (1 : BitVec 6).toNat) ||| (a2 >>> (63 : BitVec 6).toNat) := by
    rw [hfr_hi (dst + 24) (by omega) (by omega) (by omega) (by omega), hfr11_10 (dst + 24) (by omega) (by omega),
        rdW_mem_eq' hm10, hw3_9, hfr8 (src + 24) (by omega) (by omega) (by omega) (by omega)]
  have hfw4 : rdW sf (dst + 32) = (a4 <<< (1 : BitVec 6).toNat) ||| (a3 >>> (63 : BitVec 6).toNat) := by
    rw [hfr_hi (dst + 32) (by omega) (by omega) (by omega) (by omega), hw4_11,
        hfr10 (src + 32) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hfw5 : rdW sf (dst + 40) = sg := by
    rw [rdW_mem_eq' hmf, hfr15 _ (by omega) (by omega), hfr14 _ (by omega) (by omega), hwr13, hx6_12]
  have hfw6 : rdW sf (dst + 48) = sg := by
    rw [rdW_mem_eq' hmf, hfr15 _ (by omega) (by omega), hwr14, hr13 .x6, hx6_12]
  have hfw7 : rdW sf (dst + 56) = sg := by
    rw [rdW_mem_eq' hmf, hwr15, hr14 .x6, hr13 .x6, hx6_12]
  have r_all := (((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15 |>.thenDo rf
  simp only [instructionCycles] at r_all
  refine ⟨sf, (GuardedRunsLe.of_exact r_all).mono (by decide) (by decide), hpcf,
    fun r hr => (hrf r).trans (hkp15 r hr.1 hr.2.1 hr.2.2.1),
    hmem, getS_shl1_5_to_8 hfw0 hfw1 hfw2 hfw3 hfw4 hfw5 hfw6 hfw7⟩

-- =====================================================================
-- 3. Verified `mu_store_shr1` (`1746..1772`, 27 cycles)
-- =====================================================================

private theorem step_shr1_word {regions : MemoryRegions} {s : State} {idx dst src off : Nat} {w_lo : BitVec 64}
    (hidx : idx + 10 < 2 ^ 40) (hoff : off + 8 < 2048)
    (hsrc_w : src + (off + 8) + 8 ≤ MEMORY_BYTES ∧ (src + (off + 8)) % 8 = 0 ∧ regions.permits image (src + (off + 8)) 8 false = true)
    (hdst_w : dst + off + 8 ≤ MEMORY_BYTES ∧ (dst + off) % 8 = 0 ∧ regions.permits image (dst + off) 8 true = true)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 (1 : BitVec 6))))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (BitVec.ofNat 12 (off + 8)))))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (63 : BitVec 6))))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)))
    (hdec4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.SD .x10 .x6 (BitVec.ofNat 12 off))))
    (hx5 : s.getReg .x5 = w_lo)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src) :
    let w_hi := rdW s (src + (off + 8))
    ∃ s' : State, GuardedRuns regions image s s' 5 5 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 5)) ∧
      s'.getReg .x5 = w_hi ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) ∧
      rdW s' (dst + off) = (w_lo >>> (1 : BitVec 6).toNat) ||| (w_hi <<< (63 : BitVec 6).toNat) ∧
      (∀ a, a < 2 ^ 64 → a ≠ dst + off → rdW s' a = rdW s a) := by
  intro w_hi
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := idx)
    (rd := .x6) (val := w_lo >>> (1 : BitVec 6).toNat) (by omega) hpc hdec0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := idx + 1)
    (addr := src + (off + 8)) (by omega) hpc1 hdec1 (by rw [(hr1 .x11 (by decide)).trans hx11, bv64_add_sext12_nat hoff])
    hsrc_w.1 hsrc_w.2.1 hsrc_w.2.2 (by decide)
  have hx5_hi : s2.getReg .x5 = w_hi := hx5_2.trans (rdW_mem_eq' hm1 _)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := idx + 2)
    (rd := .x7) (val := w_hi <<< (63 : BitVec 6).toNat) (by omega) hpc2 hdec2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_hi]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := idx + 3)
    (rd := .x6) (val := (w_lo >>> (1 : BitVec 6).toNat) ||| (w_hi <<< (63 : BitVec 6).toNat)) (by omega) hpc3 hdec3
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1), hx7_3]) (by decide)
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4) (idx := idx + 4)
    (addr := dst + off) (by omega) hpc4 hdec4
    (by rw [(hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))), bv64_add_sext12_nat (by omega)])
    hdst_w.1 hdst_w.2.1 hdst_w.2.2
  have hrun := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
  simp only [instructionCycles] at hrun
  exact ⟨s5, hrun, by rwa [show idx + 4 + 1 = idx + 5 by omega] at hpc5,
    (hr5 .x5).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_hi)),
    fun r h5 h6 h7 => (hr5 r).trans ((hr4 r h6).trans ((hr3 r h7).trans ((hr2 r h5).trans (hr1 r h6)))),
    hwr5.trans hx6_4,
    fun a ha hne => (hfr5 a ha hne).trans (rdW_mem_eq' (hm4.trans (hm3.trans (hm2.trans hm1))) a)⟩

theorem run_mu_store_shr1 {regions : MemoryRegions} {s : State} {dst src ret : Nat}
    (hdst : BufOk regions dst 5 true) (hsrc : BufOk regions src 8 false)
    (hdisj : dst + 40 ≤ src ∨ src + 64 ≤ dst)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hlo : -(2 ^ 320 : Int) ≤ getS s src 8)
    (hhi : getS s src 8 < 2 ^ 320)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_mu_store_shr1))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src) :
    ∃ sf : State, GuardedRunsLe regions s sf 27 27 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 40) ∧
      getS sf dst 5 = getS s src 8 / 2 := by
  have hdst_lt := hdst.lt_pow64
  have hsrc_lt := hsrc.lt_pow64
  have hs0 := hsrc.word (show 0 < 8 by decide); have hs1 := hsrc.word (show 1 < 8 by decide)
  have hs2 := hsrc.word (show 2 < 8 by decide); have hs3 := hsrc.word (show 3 < 8 by decide)
  have hs4 := hsrc.word (show 4 < 8 by decide); have hs5 := hsrc.word (show 5 < 8 by decide)
  have hd0 := hdst.word (show 0 < 5 by decide); have hd1 := hdst.word (show 1 < 5 by decide)
  have hd2 := hdst.word (show 2 < 5 by decide); have hd3 := hdst.word (show 3 < 5 by decide)
  have hd4 := hdst.word (show 4 < 5 by decide)
  let a0 := rdW s src; let a1 := rdW s (src + 8); let a2 := rdW s (src + 16)
  let a3 := rdW s (src + 24); let a4 := rdW s (src + 32); let a5 := rdW s (src + 40)
  -- 1746: LD x5 = a0
  obtain ⟨s0, r0, hpc0, hm0, hx5_0, hr0⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1746)
    (addr := src) (by decide) hpc dec_1746 (by rw [hx11, sext12_zero, BitVec.add_zero])
    (by simpa using hs0.1) (by simpa using hs0.2.1) (by simpa using hs0.2.2) (by decide)
  -- 1747..1751: dst[0]
  obtain ⟨s1, r1, hpc1, hx5_1, hkp1, hw0_1, hfr1⟩ := step_shr1_word (regions := regions) (s := s0)
    (idx := 1747) (dst := dst) (src := src) (off := 0) (w_lo := a0)
    (by decide) (by decide) (by simpa using hs1) (by simpa using hd0) hpc0
    dec_1747 dec_1748 dec_1749 dec_1750 dec_1751 hx5_0
    ((hr0 .x10 (by decide)).trans hx10) ((hr0 .x11 (by decide)).trans hx11)
  have hkp1s : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s1.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hkp1 r h5 h6 h7).trans (hr0 r h5)
  have hfr1s : ∀ a, a < 2 ^ 64 → a ≠ dst → rdW s1 a = rdW s a := fun a ha hne =>
    (hfr1 a ha hne).trans (rdW_mem_eq' hm0 a)
  have hx5_1a : s1.getReg .x5 = a1 := hx5_1.trans (rdW_mem_eq' hm0 _)
  -- 1752..1756: dst[1]
  obtain ⟨s2, r2, hpc2, hx5_2, hkp2, hw1_2, hfr2⟩ := step_shr1_word (regions := regions) (s := s1)
    (idx := 1752) (dst := dst) (src := src) (off := 8) (w_lo := a1)
    (by decide) (by decide) (by simpa using hs2) (by simpa using hd1) hpc1
    dec_1752 dec_1753 dec_1754 dec_1755 dec_1756 hx5_1a
    ((hkp1s .x10 (by decide) (by decide) (by decide)).trans hx10)
    ((hkp1s .x11 (by decide) (by decide) (by decide)).trans hx11)
  have hkp2s : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s2.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hkp2 r h5 h6 h7).trans (hkp1s r h5 h6 h7)
  have hfr2s : ∀ a, a < 2 ^ 64 → a ≠ dst → a ≠ dst + 8 → rdW s2 a = rdW s a := fun a ha h0 h1 =>
    (hfr2 a ha h1).trans (hfr1s a ha h0)
  have hx5_2a : s2.getReg .x5 = a2 := hx5_2.trans (hfr1s (src + 16) (by omega) (by omega))
  -- 1757..1761: dst[2]
  obtain ⟨s3, r3, hpc3, hx5_3, hkp3, hw2_3, hfr3⟩ := step_shr1_word (regions := regions) (s := s2)
    (idx := 1757) (dst := dst) (src := src) (off := 16) (w_lo := a2)
    (by decide) (by decide) (by simpa using hs3) (by simpa using hd2) hpc2
    dec_1757 dec_1758 dec_1759 dec_1760 dec_1761 hx5_2a
    ((hkp2s .x10 (by decide) (by decide) (by decide)).trans hx10)
    ((hkp2s .x11 (by decide) (by decide) (by decide)).trans hx11)
  have hkp3s : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s3.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hkp3 r h5 h6 h7).trans (hkp2s r h5 h6 h7)
  have hfr3s : ∀ a, a < 2 ^ 64 → a ≠ dst → a ≠ dst + 8 → a ≠ dst + 16 → rdW s3 a = rdW s a := fun a ha h0 h1 h2 =>
    (hfr3 a ha h2).trans (hfr2s a ha h0 h1)
  have hx5_3a : s3.getReg .x5 = a3 := hx5_3.trans (hfr2s (src + 24) (by omega) (by omega) (by omega))
  -- 1762..1766: dst[3]
  obtain ⟨s4, r4, hpc4, hx5_4, hkp4, hw3_4, hfr4⟩ := step_shr1_word (regions := regions) (s := s3)
    (idx := 1762) (dst := dst) (src := src) (off := 24) (w_lo := a3)
    (by decide) (by decide) (by simpa using hs4) (by simpa using hd3) hpc3
    dec_1762 dec_1763 dec_1764 dec_1765 dec_1766 hx5_3a
    ((hkp3s .x10 (by decide) (by decide) (by decide)).trans hx10)
    ((hkp3s .x11 (by decide) (by decide) (by decide)).trans hx11)
  have hkp4s : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s4.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hkp4 r h5 h6 h7).trans (hkp3s r h5 h6 h7)
  have hfr4s : ∀ a, a < 2 ^ 64 → a ≠ dst → a ≠ dst + 8 → a ≠ dst + 16 → a ≠ dst + 24 → rdW s4 a = rdW s a :=
    fun a ha h0 h1 h2 h3 => (hfr4 a ha h3).trans (hfr3s a ha h0 h1 h2)
  have hx5_4a : s4.getReg .x5 = a4 := hx5_4.trans (hfr3s (src + 32) (by omega) (by omega) (by omega) (by omega))
  -- 1767..1771: dst[4]
  obtain ⟨s5, r5, hpc5, _, hkp5, hw4_5, hfr5⟩ := step_shr1_word (regions := regions) (s := s4)
    (idx := 1767) (dst := dst) (src := src) (off := 32) (w_lo := a4)
    (by decide) (by decide) (by simpa using hs5) (by simpa using hd4) hpc4
    dec_1767 dec_1768 dec_1769 dec_1770 dec_1771 hx5_4a
    ((hkp4s .x10 (by decide) (by decide) (by decide)).trans hx10)
    ((hkp4s .x11 (by decide) (by decide) (by decide)).trans hx11)
  have hkp5s : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s5.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hkp5 r h5 h6 h7).trans (hkp4s r h5 h6 h7)
  -- 1772: RET
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s5) (idx := 1772) (target := ret)
    (by decide) hpc5 dec_1772 ((hkp5s .x1 (by decide) (by decide) (by decide)).trans hra) hret
  have hmem : MemOnlyIn s sf dst (dst + 40) := fun a ha hd => by
    rw [rdW_mem_eq' hmf a, hfr5 a ha (by omega), hfr4s a ha (by omega) (by omega) (by omega) (by omega)]
  have hfw0 : rdW sf dst = (a0 >>> (1 : BitVec 6).toNat) ||| (a1 <<< (63 : BitVec 6).toNat) := by
    rw [rdW_mem_eq' hmf, hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
        hfr3 _ (by omega) (by omega), hfr2 _ (by omega) (by omega),
        show rdW s1 dst = (a0 >>> (1 : BitVec 6).toNat) ||| (rdW s0 (src + 8) <<< (63 : BitVec 6).toNat) by
          simpa only [Nat.add_zero] using hw0_1,
        rdW_mem_eq' hm0]
  have hfw1 : rdW sf (dst + 8) = (a1 >>> (1 : BitVec 6).toNat) ||| (a2 <<< (63 : BitVec 6).toNat) := by
    rw [rdW_mem_eq' hmf, hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
        hfr3 _ (by omega) (by omega), hw1_2, hfr1s (src + 16) (by omega) (by omega)]
  have hfw2 : rdW sf (dst + 16) = (a2 >>> (1 : BitVec 6).toNat) ||| (a3 <<< (63 : BitVec 6).toNat) := by
    rw [rdW_mem_eq' hmf, hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
        hw2_3, hfr2s (src + 24) (by omega) (by omega) (by omega)]
  have hfw3 : rdW sf (dst + 24) = (a3 >>> (1 : BitVec 6).toNat) ||| (a4 <<< (63 : BitVec 6).toNat) := by
    rw [rdW_mem_eq' hmf, hfr5 _ (by omega) (by omega), hw3_4, hfr3s (src + 32) (by omega) (by omega) (by omega) (by omega)]
  have hfw4 : rdW sf (dst + 32) = (a4 >>> (1 : BitVec 6).toNat) ||| (a5 <<< (63 : BitVec 6).toNat) := by
    rw [rdW_mem_eq' hmf, hw4_5, hfr4s (src + 40) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have r_all := (((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo rf
  refine ⟨sf, (GuardedRunsLe.of_exact r_all).mono (by decide) (by decide), hpcf,
    fun r hr => (hrf r).trans (hkp5s r hr.1 hr.2.1 hr.2.2.1),
    hmem, getS_shr1_8_to_5 hfw0 hfw1 hfw2 hfw3 hfw4 hlo hhi⟩

end HermiteSVP.Gen
