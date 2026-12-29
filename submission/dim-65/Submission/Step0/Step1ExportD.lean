import Submission.Step0.Step0Log2
import Submission.Step0.Step1ExportMath

/-!
# Step 1 `D_BABAI` & `d_babai_scale_shift` Exporter (`Step1ExportD`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, preserving ALL `IsCalleeSaved`, calling ONLY `bLog2`:
- **`fpExportDBabaiCode`** (`69` instrs):
  1. Computes `maxB = max(Nat.log2 s_top_sq + 353, max_{j < m} Nat.log2 (D[j]))` via `bLog2`.
  2. Stores `d_shift = maxB - 40` at `sb + OFF_D_BABAI_SHIFT` (`0x464870`).
  3. Extracts exact `D[j] / 2^d_shift < 2^41` directly from the 2 active limbs `(w, w+1)` of `D[j]`
     (ZERO calls to `biCopy`/`biSarBits`!) and stores into `sb + OFF_D_BABAI + 8 * j` (`0x45B000`).
  4. Proves BOTH `D_BABAI[j] < 2^41` AND `(2 * s_top_sq * 2^352) / 2^d_shift < 2^41`,
     discharging ALL `< 2^42` scale preconditions of `Babai.Init.babaiInit_spec` (`#159`)!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Pure `maxBitLen` Specification & 2-Limb Extraction Lemma
-- =====================================================================

/-- Pure functional definition of `max(Nat.log2 s_top_sq + 353, max_{j < m} Nat.log2 (D j))`. -/
def dBabaiMaxBit (sTopSq : Nat) (D : Nat → Nat) : Nat → Nat
  | 0 => Nat.log2 sTopSq + 353
  | j + 1 => max (dBabaiMaxBit sTopSq D j) (Nat.log2 (D j))

/-- Exact `d_babai_scale_shift` stored at `sb + OFF_D_BABAI_SHIFT`. -/
def dBabaiShift (sTopSq : Nat) (D : Nat → Nat) (m : Nat) : Nat :=
  dBabaiMaxBit sTopSq D m - 40

theorem dBabaiMaxBit_ge_top (sTopSq : Nat) (D : Nat → Nat) (m : Nat) :
    Nat.log2 sTopSq + 353 ≤ dBabaiMaxBit sTopSq D m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (le_max_left _ _)

theorem dBabaiMaxBit_ge_D (sTopSq : Nat) (D : Nat → Nat) :
    ∀ m j, j < m → Nat.log2 (D j) ≤ dBabaiMaxBit sTopSq D m := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    by_cases hjm : j = m
    · subst hjm; exact le_max_right _ _
    · exact (ih j (by omega)).trans (le_max_left _ _)

theorem dBabaiMaxBit_le (sTopSq : Nat) (D : Nat → Nat) (hs : sTopSq < 2 ^ 124) :
    ∀ m, (∀ j < m, D j < 2 ^ 895) → dBabaiMaxBit sTopSq D m ≤ 894 := by
  intro m
  induction m with
  | zero =>
    intro _
    unfold dBabaiMaxBit
    by_cases h0 : sTopSq = 0
    · rw [h0]; decide
    · have := (Nat.log2_lt h0).mpr hs; omega
  | succ m ih =>
    intro hD
    unfold dBabaiMaxBit
    have h1 := ih (fun j hj => hD j (by omega))
    have h2 : Nat.log2 (D m) ≤ 894 := by
      by_cases h0 : D m = 0
      · rw [h0]; decide
      · have := (Nat.log2_lt h0).mpr (hD m (Nat.lt_succ_self m)); omega
    exact max_le h1 h2

/-- Every `D[j] / 2 ^ d_shift < 2 ^ 41`! -/
theorem dBabai_scaled_lt_pow41 {sTopSq m j : Nat} {D : Nat → Nat} (hj : j < m) :
    D j / 2 ^ dBabaiShift sTopSq D m < 2 ^ 41 := by
  have hge_top := dBabaiMaxBit_ge_top sTopSq D m
  have hge_D := dBabaiMaxBit_ge_D sTopSq D m j hj
  have hlt : D j < 2 ^ (dBabaiShift sTopSq D m + 41) := by
    have h1 : D j < 2 ^ (Nat.log2 (D j) + 1) := Nat.lt_log2_self
    have h2 : Nat.log2 (D j) + 1 ≤ dBabaiShift sTopSq D m + 41 := by unfold dBabaiShift; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
  rw [Nat.pow_add] at hlt
  exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by rw [Nat.mul_comm]; exact hlt)

/-- Tower top-level `2 * s_top_sq * 2^352 / 2 ^ d_shift < 2 ^ 41`, so ALL `csSq_l < 2^41 < 2^42`! -/
theorem dBabai_csSq_lt_pow41 {sTopSq m : Nat} {D : Nat → Nat} :
    (2 * sTopSq * 2 ^ 352) / 2 ^ dBabaiShift sTopSq D m < 2 ^ 41 := by
  have hge_top := dBabaiMaxBit_ge_top sTopSq D m
  have hlt : 2 * sTopSq * 2 ^ 352 < 2 ^ (dBabaiShift sTopSq D m + 41) := by
    have h1 : sTopSq < 2 ^ (Nat.log2 sTopSq + 1) := Nat.lt_log2_self
    have h2 : 2 * sTopSq * 2 ^ 352 = sTopSq * 2 ^ 353 := by
      rw [show 2 ^ 353 = 2 ^ 352 * 2 by rw [Nat.pow_succ]]; ring
    rw [h2]
    have h3 : sTopSq * 2 ^ 353 < 2 ^ (Nat.log2 sTopSq + 1) * 2 ^ 353 :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
    rw [← Nat.pow_add] at h3
    have h4 : Nat.log2 sTopSq + 1 + 353 ≤ dBabaiShift sTopSq D m + 41 := by unfold dBabaiShift; omega
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) h4)
  rw [Nat.pow_add] at hlt
  exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by rw [Nat.mul_comm (2 ^ 41)]; exact hlt)

private theorem expD_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem expD_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem expD_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, by decide⟩

private theorem lui_val_0B0_expD :
    ((BitVec.ofNat 20 0xB0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide

private theorem lui_val_465_expD :
    ((BitVec.ofNat 20 0x465).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 0x465000 := by decide

private theorem lui_val_053_expD :
    ((BitVec.ofNat 20 0x53).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide

private theorem lui_val_45B_expD :
    ((BitVec.ofNat 20 0x45B).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D_BABAI := by decide

private theorem add_465_m1912 :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1912)) = BitVec.ofNat 64 OFF_S_TOP_SQ := by decide

private theorem add_465_m1936 :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1936)) = BitVec.ofNat 64 OFF_D_BABAI_SHIFT := by decide

private theorem log2Fp32_shr32 {x : Nat} (hx : x < 2 ^ 896) :
    (BitVec.ofNat 64 (log2Fp32 x) >>> (32 : BitVec 6).toNat) = BitVec.ofNat 64 (Nat.log2 x) := by
  have he : Nat.log2 x < 896 := by
    by_cases h0 : x = 0
    · rw [h0]; decide
    · exact (Nat.log2_lt h0).mpr hx
  have hf : ∀ k m acc, acc < 2 ^ (32 - k) → k ≤ 32 → log2FracIter k m acc < 2 ^ 32 := by
    intro k; induction k with
    | zero => intro m acc h _; simpa only [log2FracIter, Nat.sub_zero] using h
    | succ k ih =>
      intro m acc h hk; unfold log2FracIter; dsimp only
      have hp : 2 ^ (32 - k) = 2 * 2 ^ (32 - (k + 1)) := by
        rw [show 32 - k = (32 - (k + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      split_ifs <;> exact ih _ _ (by omega) (by omega)
  have hf32 := hf 32 (if 63 ≤ Nat.log2 x then x / 2 ^ (Nat.log2 x - 63) else x * 2 ^ (63 - Nat.log2 x)) 0 (by decide) le_rfl
  have hlt : log2Fp32 x < 2 ^ 64 := by unfold log2Fp32; dsimp only; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hlt, show (32 : BitVec 6).toNat = 32 from rfl,
      Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
  unfold log2Fp32; dsimp only; omega

/-- Exact 2-limb unsigned right-shift extraction for `getU s ptr 14 / 2^sh` when `< 2^41` and `sh ≤ 854`. -/
private theorem extract_d_shift_exact {s : State} {ptr sh : Nat}
    (hsh : sh ≤ 854) (hlt : getU s ptr 14 / 2 ^ sh < 2 ^ 41) :
    let w := sh / 64
    let b := sh % 64
    let lo := rdW s (ptr + 8 * w)
    let hi := if w < 13 then rdW s (ptr + 8 * (w + 1)) else 0#64
    let res := if b = 0 then lo else (lo >>> b) ||| (hi <<< (64 - b))
    res = BitVec.ofNat 64 (getU s ptr 14 / 2 ^ sh) := by
  intro w b lo hi res
  have hw13 : w ≤ 13 := by omega
  have hb64 : b < 64 := Nat.mod_lt sh (by decide)
  have hsh_eq : sh = 64 * w + b := by omega
  have hX_lt : getU s ptr 14 < 2 ^ (sh + 41) := by
    have h1 : getU s ptr 14 < (getU s ptr 14 / 2 ^ sh + 1) * 2 ^ sh := by
      have := Nat.div_add_mod (getU s ptr 14) (2 ^ sh)
      have := Nat.mod_lt (getU s ptr 14) (Nat.pow_pos (by decide : 0 < 2) (n := sh))
      nlinarith
    have h2 : (getU s ptr 14 / 2 ^ sh + 1) * 2 ^ sh ≤ 2 ^ 41 * 2 ^ sh := Nat.mul_le_mul_right _ hlt
    rw [← Nat.pow_add, Nat.add_comm 41 sh] at h2; exact lt_of_lt_of_le h1 h2
  have hsp_w := getU_split_at s ptr 14 w (by omega)
  have hdiv_w : getU s ptr 14 / 2 ^ (64 * w) = getU s (ptr + 8 * w) (14 - w) := by
    rw [hsp_w, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (getU_lt s ptr w), Nat.zero_add]
  have hdiv_sh : getU s ptr 14 / 2 ^ sh = getU s (ptr + 8 * w) (14 - w) / 2 ^ b := by
    rw [hsh_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv_w]
  have hrem_lt : getU s (ptr + 8 * w) (14 - w) < 2 ^ (b + 41) := by
    rw [← hdiv_w]
    have hpow : 2 ^ (sh + 41) = 2 ^ (b + 41) * 2 ^ (64 * w) := by
      rw [← Nat.pow_add]; congr 1; omega
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (hpow ▸ hX_lt)
  by_cases hb0 : b = 0
  · dsimp only [res]; rw [if_pos hb0]
    rw [hdiv_sh, hb0, Nat.pow_zero, Nat.div_one]
    have hsp1 := getU_split_at s (ptr + 8 * w) (14 - w) 1 (by omega)
    have hhi0 : getU s (ptr + 8 * w + 8 * 1) (14 - w - 1) = 0 := by
      rw [hsp1, show 64 * 1 = 64 by decide] at hrem_lt
      by_contra hnz
      have hge : 2 ^ 64 ≤ getU s (ptr + 8 * w + 8 * 1) (14 - w - 1) * 2 ^ 64 :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h41 : 2 ^ (0 + 41) < 2 ^ 64 := by decide
      rw [hb0] at hrem_lt; omega
    rw [hsp1, hhi0, Nat.zero_mul, Nat.add_zero, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero,
        Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    apply BitVec.eq_of_toNat_eq; rw [bv64_toNat_eq lo.isLt]
  · dsimp only [res]; rw [if_neg hb0, hdiv_sh]
    have hb1 : 1 ≤ b := by omega
    have h2_eq : getU s (ptr + 8 * w) (14 - w) = lo.toNat + hi.toNat * 2 ^ 64 := by
      by_cases hwlt : w < 13
      · dsimp only [hi]; rw [if_pos hwlt]
        have hsp2 := getU_split_at s (ptr + 8 * w) (14 - w) 2 (by omega)
        have hhi0 : getU s (ptr + 8 * w + 8 * 2) (14 - w - 2) = 0 := by
          rw [hsp2, show 64 * 2 = 128 by decide] at hrem_lt
          by_contra hnz
          have hge : 2 ^ 128 ≤ getU s (ptr + 8 * w + 8 * 2) (14 - w - 2) * 2 ^ 128 :=
            Nat.le_mul_of_pos_left _ (by omega)
          have hb41 : 2 ^ (b + 41) < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        rw [hsp2, hhi0, Nat.zero_mul, Nat.add_zero, getU_succ, getU_succ, getU_zero, Nat.zero_add,
            Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one,
            show ptr + 8 * w + 8 * 1 = ptr + 8 * (w + 1) by omega]
      · have hw_eq : w = 13 := by omega
        dsimp only [hi]; rw [if_neg hwlt, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero,
          show 14 - w = 1 by omega, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero,
          Nat.pow_zero, Nat.mul_one]
    rw [h2_eq]
    have hhi_lt : hi.toNat < 2 ^ b := by
      rw [h2_eq] at hrem_lt
      by_contra hge
      have h1 : 2 ^ b * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      rw [← Nat.pow_add] at h1
      have h2 : 2 ^ (b + 41) < 2 ^ (b + 64) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hlo_sh : (lo >>> b).toNat = lo.toNat / 2 ^ b := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hhi_sh : (hi <<< (64 - b)).toNat = hi.toNat * 2 ^ (64 - b) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hlt64 : hi.toNat * 2 ^ (64 - b) < 2 ^ 64 := by
        have h1 : hi.toNat * 2 ^ (64 - b) < 2 ^ b * 2 ^ (64 - b) :=
          Nat.mul_lt_mul_of_pos_right hhi_lt (Nat.pow_pos (by decide))
        rwa [← Nat.pow_add, show b + (64 - b) = 64 by omega] at h1
      exact Nat.mod_eq_of_lt hlt64
    have hor : ((lo >>> b) ||| (hi <<< (64 - b))).toNat = lo.toNat / 2 ^ b + hi.toNat * 2 ^ (64 - b) := by
      rw [BitVec.toNat_or, hlo_sh, hhi_sh]
      have hlo_lt : lo.toNat / 2 ^ b < 2 ^ (64 - b) := by
        have hp : 2 ^ (64 - b) * 2 ^ b = 2 ^ 64 := by rw [← Nat.pow_add, show 64 - b + b = 64 by omega]
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (hp ▸ lo.isLt)
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_or, Nat.add_comm (lo.toNat / 2 ^ b), Nat.mul_comm hi.toNat, Nat.testBit_two_pow_mul_add _ hlo_lt]
      by_cases ht : t < 64 - b
      · rw [if_pos ht, show (2 ^ (64 - b) * hi.toNat).testBit t = false from by
          rw [Nat.testBit_two_pow_mul]; simp only [show ¬(64 - b ≤ t) by omega, decide_false, Bool.false_and], Bool.or_false]
      · rw [if_neg ht, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_two_pow_mul]; simp only [show 64 - b ≤ t by omega, decide_true, Bool.true_and, Bool.false_or]
    have hdiv_eq : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ b = lo.toNat / 2 ^ b + hi.toNat * 2 ^ (64 - b) := by
      have hp : 2 ^ 64 = 2 ^ (64 - b) * 2 ^ b := by rw [← Nat.pow_add, show 64 - b + b = 64 by omega]
      rw [hp, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    have h41_64 : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ b < 2 ^ 64 :=
      lt_trans (by rw [← h2_eq, ← hdiv_sh]; exact hlt) (by decide)
    apply BitVec.eq_of_toNat_eq
    rw [hor, ← hdiv_eq, bv64_toNat_eq h41_64]

-- =====================================================================
-- Section 2: `fpExportDBabaiCode` (`69` instrs, relocatable)
-- =====================================================================

/-- Relocatable RV64IM exporter for `D_BABAI[0..m-1]` and `d_babai_scale_shift` (`69` instrs).
Args: `x10 = sb`, `x11 = m` (`1 ≤ m ≤ 65`), `x1 = pcAt ret`.
Calls ONLY `bLog2`. Saves/restores `ra, x18..x23` in `[sb + OFF_DIVTMP, sb + OFF_DIVTMP + 56)`.
Preserves ALL `IsCalleeSaved`. -/
def fpExportDBabaiCode (myBase bLog2 : Nat) : List Instruction :=
  -- Prologue [0..12] (13): save ra, x18..x23 at sb + OFF_DIVTMP; x18=sb+OFF_DIVTMP, x19=sb, x20=m
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0xB0))             -- 0:  0xB0000
  , .base (.ADD  .x5  .x10 .x5)                            -- 1:  w = sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (0  : BitVec 12))               -- 2:  save ra
  , .base (.SD   .x5  .x18 (8  : BitVec 12))               -- 3:  save x18
  , .base (.SD   .x5  .x19 (16 : BitVec 12))               -- 4:  save x19
  , .base (.SD   .x5  .x20 (24 : BitVec 12))               -- 5:  save x20
  , .base (.SD   .x5  .x21 (32 : BitVec 12))               -- 6:  save x21
  , .base (.SD   .x5  .x22 (40 : BitVec 12))               -- 7:  save x22
  , .base (.SD   .x5  .x23 (48 : BitVec 12))               -- 8:  save x23
  , .base (.ADDI .x18 .x5  (0  : BitVec 12))               -- 9:  x18 = w
  , .base (.ADDI .x19 .x10 (0  : BitVec 12))               -- 10: x19 = sb
  , .base (.ADDI .x20 .x11 (0  : BitVec 12))               -- 11: x20 = m
  -- Init maxB = log2(s_top_sq) + 353 [12..21] (10)
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x465))             -- 12: 0x465000
  , .base (.ADDI .x10 .x10 (BitVec.ofInt 12 (-1912)))      -- 13: OFF_S_TOP_SQ
  , .base (.ADD  .x10 .x19 .x10)                           -- 14: sb + OFF_S_TOP_SQ
  , .base (.ADDI .x11 .x0  (2  : BitVec 12))               -- 15: L = 2
  , .base (.JAL  .x1  (relJalOff (myBase + 16) bLog2))     -- 16: call bLog2(s_top_sq, 2)
  , .base (.SRLI .x21 .x10 (32 : BitVec 6))                -- 17: log2(s_top_sq)
  , .base (.ADDI .x21 .x21 (353 : BitVec 12))              -- 18: x21 = maxB
  , .base (.LUI  .x22 (BitVec.ofNat 20 0x53))              -- 19: 0x53000
  , .base (.ADD  .x22 .x19 .x22)                           -- 20: x22 = dPtr = sb + OFF_D
  , .base (.ADDI .x23 .x0  (0  : BitVec 12))               -- 21: x23 = j = 0
  -- Loop 1 [22..32] (11): maxB = max(maxB, log2(D[j]))
  , .base (.BGEU .x23 .x20 (relBranchOff 22 33))           -- 22: if j >= m goto 33
  , .base (.ADDI .x10 .x22 (0  : BitVec 12))               -- 23: ptr = dPtr
  , .base (.ADDI .x11 .x0  (14 : BitVec 12))               -- 24: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 25) bLog2))     -- 25: call bLog2(D[j], 14)
  , .base (.SRLI .x5  .x10 (32 : BitVec 6))                -- 26: b = log2(D[j])
  , .base (.BGEU .x21 .x5  (relBranchOff 27 29))           -- 27: if maxB >= b goto 29
  , .base (.ADDI .x21 .x5  (0  : BitVec 12))               -- 28: maxB = b
  , .base (.ADDI .x22 .x22 (112 : BitVec 12))              -- 29: dPtr += 112
  , .base (.ADDI .x23 .x23 (1  : BitVec 12))               -- 30: j += 1
  , .base (.JAL  .x0  (relJalOff 31 22))                   -- 31: goto 22
  , .base (.ADDI .x0  .x0  (0  : BitVec 12))               -- 32: nop (pad)
  -- Store d_shift = maxB - 40 and prep extraction [33..45] (13)
  , .base (.ADDI .x21 .x21 (BitVec.ofInt 12 (-40)))        -- 33: x21 = d_shift
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))             -- 34: 0x465000
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1936)))      -- 35: OFF_D_BABAI_SHIFT
  , .base (.ADD  .x5  .x19 .x5)                            -- 36: sb + OFF_D_BABAI_SHIFT
  , .base (.SD   .x5  .x21 (0  : BitVec 12))               -- 37: *OFF_D_BABAI_SHIFT = d_shift
  , .base (.SRLI .x10 .x21 (6  : BitVec 6))                -- 38: x10 = w = d_shift / 64
  , .base (.ANDI .x11 .x21 (63 : BitVec 12))               -- 39: x11 = b = d_shift % 64
  , .base (.ADDI .x12 .x0  (64 : BitVec 12))               -- 40: 64
  , .base (.SUB  .x12 .x12 .x11)                           -- 41: x12 = rb = 64 - b
  , .base (.SLLI .x13 .x10 (3  : BitVec 6))                -- 42: x13 = 8 * w
  , .base (.LUI  .x14 (BitVec.ofNat 20 0x53))              -- 43: 0x53000
  , .base (.ADD  .x14 .x19 .x14)                           -- 44: sb + OFF_D
  , .base (.ADD  .x14 .x14 .x13)                           -- 45: x14 = srcPtr = sb + OFF_D + 8 * w
  , .base (.LUI  .x15 (BitVec.ofNat 20 0x45B))             -- 46: 0x45B000
  , .base (.ADD  .x15 .x19 .x15)                           -- 47: x15 = dstPtr = sb + OFF_D_BABAI
  , .base (.ADDI .x16 .x0  (0  : BitVec 12))               -- 48: x16 = j = 0
  -- Loop 2 [49..63] (15): extract D[j] >> d_shift -> D_BABAI[j]
  , .base (.BGEU .x16 .x20 (relBranchOff 49 64))           -- 49: if j >= m goto 64
  , .base (.LD   .x5  .x14 (0  : BitVec 12))               -- 50: lo = *srcPtr
  , .base (.BEQ  .x11 .x0  (relBranchOff 51 59))           -- 51: if b == 0 goto 59 (store x5)
  , .base (.ADDI .x6  .x0  (0  : BitVec 12))               -- 52: hi = 0
  , .base (.ADDI .x7  .x0  (13 : BitVec 12))               -- 53: 13
  , .base (.BGEU .x10 .x7  (relBranchOff 54 56))           -- 54: if w >= 13 goto 56
  , .base (.LD   .x6  .x14 (8  : BitVec 12))               -- 55: hi = *(srcPtr + 8)
  , .base (.SRL  .x5  .x5  .x11)                           -- 56: lo >>> b
  , .base (.SLL  .x6  .x6  .x12)                           -- 57: hi <<< rb
  , .base (.OR   .x5  .x5  .x6)                            -- 58: res
  , .base (.SD   .x15 .x5  (0  : BitVec 12))               -- 59: *dstPtr = res
  , .base (.ADDI .x14 .x14 (112 : BitVec 12))              -- 60: srcPtr += 112
  , .base (.ADDI .x15 .x15 (8  : BitVec 12))               -- 61: dstPtr += 8
  , .base (.ADDI .x16 .x16 (1  : BitVec 12))               -- 62: j += 1
  , .base (.JAL  .x0  (relJalOff 63 49))                   -- 63: goto 49
  -- Epilogue [64..71] (8): restore ra, x18..x23 (x18 last) and ret
  , .base (.LD   .x1  .x18 (0  : BitVec 12))               -- 64: restore ra
  , .base (.LD   .x19 .x18 (16 : BitVec 12))               -- 65: restore x19
  , .base (.LD   .x20 .x18 (24 : BitVec 12))               -- 66: restore x20
  , .base (.LD   .x21 .x18 (32 : BitVec 12))               -- 67: restore x21
  , .base (.LD   .x22 .x18 (40 : BitVec 12))               -- 68: restore x22
  , .base (.LD   .x23 .x18 (48 : BitVec 12))               -- 69: restore x23
  , .base (.LD   .x18 .x18 (8  : BitVec 12))               -- 70: restore x18 (last!)
  , .base (.JALR .x0  .x1  (0  : BitVec 12))               -- 71: ret
  ]

theorem fpExportDBabaiCode_length (myBase bLog2 : Nat) : (fpExportDBabaiCode myBase bLog2).length = 72 := rfl

theorem fpExportDBabaiCode_encodable {myBase bLog2 : Nat} (hmy : myBase + 72 < 2 ^ 17) (hb : bLog2 < 2 ^ 17) :
    (fpExportDBabaiCode myBase bLog2).all isEncodable = true := by
  clear hmy hb
  simp only [fpExportDBabaiCode, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

/-- Writable region for `fpExportDBabaiCode`. -/
def ExportDMod (sb m a : Nat) : Prop :=
  InRange a (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 56) ∨
  InRange a (sb + OFF_D_BABAI) (sb + OFF_D_BABAI + 8 * m) ∨
  InRange a (sb + OFF_D_BABAI_SHIFT) (sb + OFF_D_BABAI_SHIFT + 8)

/-- Loop 2 single step (`[49..63]`, ≤ 15 instrs): extract `D[j] / 2^sh` into `D_BABAI[j]`. -/
private theorem expD_loop2_step {regions : MemoryRegions} {image : Image}
    {myBase bLog2 sb m j sh : Nat} {s : State}
    (hslice : SliceAt image myBase (fpExportDBabaiCode myBase bLog2))
    (mem : Step0Mem regions image sb)
    (hm65 : m ≤ 65) (hjm : j < m) (hsh : sh ≤ 854)
    (hlt : getU s (dEntryAddr sb j) 14 / 2 ^ sh < 2 ^ 41)
    (hpc : s.pc = pcAt (myBase + 49))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (sh / 64))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (sh % 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (64 - sh % 64))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (dEntryAddr sb j + 8 * (sh / 64)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (dBabaiAddr sb j))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 j)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 m) :
    ∃ s1 : State, GuardedRunsLe regions image s s1 15 15 ∧
      s1.pc = pcAt (myBase + 49) ∧
      rdW s1 (dBabaiAddr sb j) = BitVec.ofNat 64 (getU s (dEntryAddr sb j) 14 / 2 ^ sh) ∧
      (∀ a, a < 2 ^ 64 → a ≠ dBabaiAddr sb j → rdW s1 a = rdW s a) ∧
      s1.getReg .x10 = s.getReg .x10 ∧ s1.getReg .x11 = s.getReg .x11 ∧ s1.getReg .x12 = s.getReg .x12 ∧
      s1.getReg .x14 = BitVec.ofNat 64 (dEntryAddr sb (j + 1) + 8 * (sh / 64)) ∧
      s1.getReg .x15 = BitVec.ofNat 64 (dBabaiAddr sb (j + 1)) ∧
      s1.getReg .x16 = BitVec.ofNat 64 (j + 1) ∧
      (∀ r, IsCalleeSaved r → s1.getReg r = s.getReg r) := by
  set w := sh / 64
  set b := sh % 64
  have hw13 : w ≤ 13 := by omega
  have hb64 : b < 64 := Nat.mod_lt sh (by decide)
  have hd_buf := (mem.dEntry_ok (j := j) (by omega)).toRead
  have hdst_buf := mem.dBabai_ok (j := j) (by omega)
  obtain ⟨t0, r0, hpc0, hm0, hr0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by rw [fpExportDBabaiCode_length]; decide) hpc) hpc
    (by rw [hx16, hx20, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
  have ha_lo : t0.getReg .x14 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dEntryAddr sb j + 8 * w) := by
    rw [hr0 .x14, hx14, sext12_zero, BitVec.add_zero]
  obtain ⟨t1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_buf_ex (regions := regions) (i := w)
    (fetch_of_slice hslice (k := 50) (by rw [fpExportDBabaiCode_length]; decide) hpc0) hpc0 hd_buf (by omega) ha_lo (by decide)
  have hres_exact := extract_d_shift_exact (s := s) (ptr := dEntryAddr sb j) hsh hlt
  have hlo_eq : t1.getReg .x5 = rdW s (dEntryAddr sb j + 8 * w) := by
    rw [hx5_1]; unfold rdW MachineState.getMem; rw [hm0]
  have hto59 : ∃ u : State, GuardedRunsLe regions image t1 u 8 8 ∧ u.pc = pcAt (myBase + 59) ∧ u.mem = t1.mem ∧
      u.getReg .x5 = BitVec.ofNat 64 (getU s (dEntryAddr sb j) 14 / 2 ^ sh) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → u.getReg r = t1.getReg r) := by
    by_cases hb0 : b = 0
    · obtain ⟨u, ru, hpcu, hmu, hru⟩ := step_beq_taken_ex (regions := regions)
        (fetch_of_slice hslice (k := 51) (by rw [fpExportDBabaiCode_length]; decide) hpc1) hpc1
        (by rw [hr1 .x11 (by decide), hr0 .x11, hx11, hb0, getReg_x0]) (expD_pcAt_br myBase (by omega) (by decide) (by decide))
      refine ⟨u, (GuardedRunsLe.of_exact ru).mono (by omega) (by omega), hpcu, hmu, ?_, fun r _ _ _ => hru r⟩
      rw [hru .x5, hlo_eq]; dsimp only at hres_exact; rw [if_pos hb0] at hres_exact; exact hres_exact
    · have hnz : t1.getReg .x11 ≠ t1.getReg .x0 := by
        rw [hr1 .x11 (by decide), hr0 .x11, hx11, getReg_x0]; intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
      obtain ⟨v0, rv0, hpcv0, hmv0, hrv0⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by rw [fpExportDBabaiCode_length]; decide) hpc1) hpc1 hnz
      obtain ⟨v1, rv1, hpcv1, hmv1, hx6_v1, hrv1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by rw [fpExportDBabaiCode_length]; decide) hpcv0) hpcv0 (by decide)
      obtain ⟨v2, rv2, hpcv2, hmv2, hx7_v2, hrv2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by rw [fpExportDBabaiCode_length]; decide) hpcv1) hpcv1 (by decide)
      have hhi_load : ∃ v4 : State, GuardedRunsLe regions image v2 v4 2 2 ∧ v4.pc = pcAt (myBase + 56) ∧ v4.mem = v2.mem ∧
          v4.getReg .x6 = (if w < 13 then rdW s (dEntryAddr sb j + 8 * (w + 1)) else 0#64) ∧
          (∀ r, r ≠ .x6 → v4.getReg r = v2.getReg r) := by
        by_cases hwlt : w < 13
        · obtain ⟨w1, rw1, hpcw1, hmw1, hrw1⟩ := step_bgeu_nt_ex (regions := regions)
            (fetch_of_slice hslice (k := 54) (by rw [fpExportDBabaiCode_length]; decide) hpcv2) hpcv2
            (by rw [hrv2 .x10 (by decide), hrv1 .x10 (by decide), hrv0 .x10, hr1 .x10 (by decide), hr0 .x10, hx10,
                    hx7_v2, show signExtend12 (13 : BitVec 12) = BitVec.ofNat 64 13 by decide,
                    bv64_toNat_eq (by omega), show (BitVec.ofNat 64 13).toNat = 13 from rfl]; omega)
          have ha_hi : w1.getReg .x14 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (dEntryAddr sb j + 8 * (w + 1)) := by
            rw [hrw1 .x14, hrv2 .x14 (by decide), hrv1 .x14 (by decide), hrv0 .x14, hr1 .x14 (by decide), hr0 .x14, hx14,
                show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]; congr 1
          obtain ⟨w2, rw2, hpcw2, hmw2, hx6_w2, hrw2⟩ := step_ld_buf_ex (regions := regions) (i := w + 1)
            (fetch_of_slice hslice (k := 55) (by rw [fpExportDBabaiCode_length]; decide) hpcw1) hpcw1 hd_buf (by omega) ha_hi (by decide)
          refine ⟨w2, (GuardedRunsLe.of_exact (rw1.thenDo rw2)).mono (by omega) (by omega), hpcw2, hmw2.trans hmw1, ?_,
            fun r hr => (hrw2 r hr).trans (hrw1 r)⟩
          rw [if_pos hwlt, hx6_w2]; unfold rdW MachineState.getMem; rw [hmw1, hmv2, hmv1, hmv0, hm1, hm0]
        · obtain ⟨w1, rw1, hpcw1, hmw1, hrw1⟩ := step_bgeu_taken_ex (regions := regions)
            (fetch_of_slice hslice (k := 54) (by rw [fpExportDBabaiCode_length]; decide) hpcv2) hpcv2
            (by rw [hrv2 .x10 (by decide), hrv1 .x10 (by decide), hrv0 .x10, hr1 .x10 (by decide), hr0 .x10, hx10,
                    hx7_v2, show signExtend12 (13 : BitVec 12) = BitVec.ofNat 64 13 by decide,
                    bv64_toNat_eq (by decide : 13 < 2 ^ 64), bv64_toNat_eq (by omega)]; omega)
            (expD_pcAt_br myBase (by omega) (by decide) (by decide))
          refine ⟨w1, (GuardedRunsLe.of_exact rw1).mono (by omega) (by omega), hpcw1, hmw1, ?_, fun r _ => hrw1 r⟩
          rw [if_neg hwlt, hrw1 .x6, hrv2 .x6 (by decide), hx6_v1, sext12_zero]
      obtain ⟨v4, rv4, hpcv4, hmv4, hx6_v4, hrv4⟩ := hhi_load
      obtain ⟨v5, rv5, hpcv5, hmv5, hx5_v5, hrv5⟩ := step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 56) (by rw [fpExportDBabaiCode_length]; decide) hpcv4) hpcv4 (by decide)
      obtain ⟨v6, rv6, hpcv6, hmv6, hx6_v6, hrv6⟩ := step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 57) (by rw [fpExportDBabaiCode_length]; decide) hpcv5) hpcv5 (by decide)
      obtain ⟨v7, rv7, hpcv7, hmv7, hx5_v7, hrv7⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 58) (by rw [fpExportDBabaiCode_length]; decide) hpcv6) hpcv6 (by decide)
      have rtot := ((GuardedRunsLe.of_exact ((rv0.thenDo rv1).thenDo rv2)).thenDo rv4).thenDo (GuardedRunsLe.of_exact ((rv5.thenDo rv6).thenDo rv7))
      refine ⟨v7, rtot.mono (by omega) (by omega), hpcv7,
        hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv2.trans (hmv1.trans hmv0))))), ?_,
        fun r h5 h6 h7 => (hrv7 r h5).trans ((hrv6 r h6).trans ((hrv5 r h5).trans ((hrv4 r h6).trans
          ((hrv2 r h7).trans ((hrv1 r h6).trans (hrv0 r))))))⟩
      rw [hx5_v7, hrv6 .x5 (by decide), hx5_v5, hrv4 .x5 (by decide), hrv2 .x5 (by decide), hrv1 .x5 (by decide), hrv0 .x5, hlo_eq,
          hrv4 .x11 (by decide), hrv2 .x11 (by decide), hrv1 .x11 (by decide), hrv0 .x11, hr1 .x11 (by decide), hr0 .x11, hx11,
          hx6_v6, hrv5 .x6 (by decide), hx6_v4, hrv5 .x12 (by decide), hrv4 .x12 (by decide), hrv2 .x12 (by decide),
          hrv1 .x12 (by decide), hrv0 .x12, hr1 .x12 (by decide), hr0 .x12, hx12,
          bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt (by omega : 64 - b < 64)]
      dsimp only at hres_exact; rw [if_neg hb0] at hres_exact; exact hres_exact
  obtain ⟨u, ru, hpcu, hmu, hx5_u, hru⟩ := hto59
  have ha_dst : u.getReg .x15 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dBabaiAddr sb j + 8 * 0) := by
    rw [hru .x15 (by decide) (by decide) (by decide), hr1 .x15 (by decide), hr0 .x15, hx15, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
  obtain ⟨d1, rd1, hpcd1, hwd1, hfd1, hrd1⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hslice (k := 59) (by rw [fpExportDBabaiCode_length]; decide) hpcu) hpcu hdst_buf (by decide) ha_dst
  obtain ⟨d2, rd2, hpcd2, hmd2, hx14_d2, hrd2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 60) (by rw [fpExportDBabaiCode_length]; decide) hpcd1) hpcd1 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx15_d3, hrd3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 61) (by rw [fpExportDBabaiCode_length]; decide) hpcd2) hpcd2 (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx16_d4, hrd4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 62) (by rw [fpExportDBabaiCode_length]; decide) hpcd3) hpcd3 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hrd5⟩ := step_j_ex (regions := regions)
    (fetch_of_slice hslice (k := 63) (by rw [fpExportDBabaiCode_length]; decide) hpcd4) hpcd4 (expD_pcAt_jl myBase (by omega) (by decide) (by decide))
  have hmd5_d1 : d5.mem = d1.mem := hmd5.trans (hmd4.trans (hmd3.trans hmd2))
  have rtot := ((GuardedRunsLe.of_exact (r0.thenDo r1)).thenDo ru).thenDo (GuardedRunsLe.of_exact ((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5))
  refine ⟨d5, rtot.mono (by omega) (by omega), hpcd5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : rdW d5 (dBabaiAddr sb j) = rdW d1 (dBabaiAddr sb j + 8 * 0) := by
      unfold rdW MachineState.getMem; rw [hmd5_d1, Nat.mul_zero, Nat.add_zero]
    rw [this, hwd1, hx5_u]
  · intro a ha hdisj
    have h1 : rdW d5 a = rdW d1 a := by unfold rdW MachineState.getMem; rw [hmd5_d1]
    have h2 : rdW u a = rdW s a := by unfold rdW MachineState.getMem; rw [hmu, hm1, hm0]
    rw [h1, hfd1 a ha (by omega), h2]
  · exact (hrd5 .x10).trans ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans
      ((hrd1 .x10).trans ((hru .x10 (by decide) (by decide) (by decide)).trans ((hr1 .x10 (by decide)).trans (hr0 .x10)))))))
  · exact (hrd5 .x11).trans ((hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans ((hrd2 .x11 (by decide)).trans
      ((hrd1 .x11).trans ((hru .x11 (by decide) (by decide) (by decide)).trans ((hr1 .x11 (by decide)).trans (hr0 .x11)))))))
  · exact (hrd5 .x12).trans ((hrd4 .x12 (by decide)).trans ((hrd3 .x12 (by decide)).trans ((hrd2 .x12 (by decide)).trans
      ((hrd1 .x12).trans ((hru .x12 (by decide) (by decide) (by decide)).trans ((hr1 .x12 (by decide)).trans (hr0 .x12)))))))
  · rw [hrd5 .x14, hrd4 .x14 (by decide), hrd3 .x14 (by decide), hx14_d2, hrd1 .x14,
        hru .x14 (by decide) (by decide) (by decide), hr1 .x14 (by decide), hr0 .x14, hx14,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, bv64_add]
    unfold dEntryAddr; congr 1; omega
  · rw [hrd5 .x15, hrd4 .x15 (by decide), hx15_d3, hrd2 .x15 (by decide), hrd1 .x15,
        hru .x15 (by decide) (by decide) (by decide), hr1 .x15 (by decide), hr0 .x15, hx15,
        show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
    unfold dBabaiAddr; congr 1
  · rw [hrd5 .x16, hx16_d4, hrd3 .x16 (by decide), hrd2 .x16 (by decide), hrd1 .x16,
        hru .x16 (by decide) (by decide) (by decide), hr1 .x16 (by decide), hr0 .x16, hx16,
        show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add]
  · intro r hr
    exact (hrd5 r).trans ((hrd4 r (expD_cs_ne hr).2.2.2.2.2.2.2.2.2.1).trans ((hrd3 r (expD_cs_ne hr).2.2.2.2.2.2.2.2.1).trans
      ((hrd2 r (expD_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hrd1 r).trans ((hru r (expD_cs_ne hr).1 (expD_cs_ne hr).2.1 (expD_cs_ne hr).2.2.1).trans
        ((hr1 r (expD_cs_ne hr).1).trans (hr0 r)))))))

/-- **Headline Verified `D_BABAI` & `d_babai_scale_shift` Exporter Specification (`fpExportDBabai_spec`):**
Computes `d_shift = dBabaiShift sTopSq D m` at `sb + OFF_D_BABAI_SHIFT` and `D[j] / 2^d_shift < 2^41`
at `dBabaiAddr sb j` for all `j < m`, preserving ALL `IsCalleeSaved` and touching ONLY `ExportDMod sb m`. -/
theorem fpExportDBabai_spec {regions : MemoryRegions} {image : Image}
    {myBase bLog2 sb m ret : Nat} {s0 : State}
    (hslice : SliceAt image myBase (fpExportDBabaiCode myBase bLog2))
    (hLog2 : SliceAt image bLog2 biLog2FpCode)
    (hmy : myBase + 72 < 2 ^ 17) (hbLog2 : bLog2 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hsTop_pos : 0 < getU s0 (sb + OFF_S_TOP_SQ) 2)
    (hsTop_lt : getU s0 (sb + OFF_S_TOP_SQ) 2 < 2 ^ 124)
    (hD_pos : ∀ j < m, 0 < getU s0 (dEntryAddr sb j) 14)
    (hD_lt : ∀ j < m, getU s0 (dEntryAddr sb j) 14 < 2 ^ 895)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m) :
    let sTop := getU s0 (sb + OFF_S_TOP_SQ) 2
    let Dfn : Nat → Nat := fun j => getU s0 (dEntryAddr sb j) 14
    let dsh := dBabaiShift sTop Dfn m
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (850 * m + 900) (850 * m + 900) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (ExportDMod sb m) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      rdW sf (sb + OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dsh ∧
      (∀ j < m, rdW sf (dBabaiAddr sb j) = BitVec.ofNat 64 (Dfn j / 2 ^ dsh) ∧
        Dfn j / 2 ^ dsh < 2 ^ 41) ∧
      (2 * sTop * 2 ^ 352) / 2 ^ dsh < 2 ^ 41 := by
  intro sTop Dfn dsh
  have hsb_lt := mem.hsb_lt
  have hw_buf : BufOk regions image (sb + OFF_DIVTMP) 7 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  have htop_buf : BufOk regions image (sb + OFF_S_TOP_SQ) 2 false :=
    (mem.sub_bufOk (by unfold OFF_S_TOP_SQ; omega) (by unfold OFF_S_TOP_SQ REGION_AB_BYTES; omega)).toRead
  have hsh_buf : BufOk regions image (sb + OFF_D_BABAI_SHIFT) 1 true :=
    mem.sub_bufOk (by unfold OFF_D_BABAI_SHIFT; omega) (by unfold OFF_D_BABAI_SHIFT REGION_AB_BYTES; omega)
  -- Prologue [0..11]: save ra, x18..x23
  obtain ⟨p0, rp0, hpc0, hmp0, hx5_0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [fpExportDBabaiCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨p1, rp1, hpc1, hmp1, hx5_1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [fpExportDBabaiCode_length]; decide) hpc0) hpc0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_1, hrp0 .x10 (by decide), hx10, hx5_0, lui_val_0B0_expD, bv64_add]
  have hs_a : ∀ i < 7, BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 (8 * i)) =
      BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * i) := fun i hi => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * i)) = BitVec.ofNat 64 (8 * i) := by interval_cases i <;> decide
    rw [hse, bv64_add]
  obtain ⟨s1, r1, hpcs1, hws1, hfs1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 2) (by rw [fpExportDBabaiCode_length]; decide) hpc1) hpc1 hw_buf (by decide) (by rw [h5_p1]; exact hs_a 0 (by decide))
  obtain ⟨s2, r2, hpcs2, hws2, hfs2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 3) (by rw [fpExportDBabaiCode_length]; decide) hpcs1) hpcs1 hw_buf (by decide) (by rw [hrs1 .x5, h5_p1]; exact hs_a 1 (by decide))
  obtain ⟨s3, r3, hpcs3, hws3, hfs3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 4) (by rw [fpExportDBabaiCode_length]; decide) hpcs2) hpcs2 hw_buf (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 2 (by decide))
  obtain ⟨s4, r4, hpcs4, hws4, hfs4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 5) (by rw [fpExportDBabaiCode_length]; decide) hpcs3) hpcs3 hw_buf (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 3 (by decide))
  obtain ⟨s5, r5, hpcs5, hws5, hfs5, hrs5⟩ := step_sd_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 6) (by rw [fpExportDBabaiCode_length]; decide) hpcs4) hpcs4 hw_buf (by decide) (by rw [hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 4 (by decide))
  obtain ⟨s6, r6, hpcs6, hws6, hfs6, hrs6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 7) (by rw [fpExportDBabaiCode_length]; decide) hpcs5) hpcs5 hw_buf (by decide) (by rw [hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 5 (by decide))
  obtain ⟨s7, r7, hpcs7, hws7, hfs7, hrs7⟩ := step_sd_buf_ex (regions := regions) (i := 6) (fetch_of_slice hslice (k := 8) (by rw [fpExportDBabaiCode_length]; decide) hpcs6) hpcs6 hw_buf (by decide) (by rw [hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 6 (by decide))
  obtain ⟨q1, rq1, hpcq1, hmq1, hx18_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [fpExportDBabaiCode_length]; decide) hpcs7) hpcs7 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx19_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by rw [fpExportDBabaiCode_length]; decide) hpcq1) hpcq1 (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx20_3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [fpExportDBabaiCode_length]; decide) hpcq2) hpcq2 (by decide)
  have hr_s7 : ∀ r, s7.getReg r = p1.getReg r := fun r =>
    (hrs7 r).trans ((hrs6 r).trans ((hrs5 r).trans ((hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans (hrs1 r))))))
  have hr_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
  have h18_q3 : q3.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans (hx18_1.trans ((hr_s7 .x5).trans h5_p1)))
  have h19_q3 : q3.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq3 .x19 (by decide)).trans (hx19_2.trans ((hrq1 .x10 (by decide)).trans ((hr_s7 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10))))
  have h20_q3 : q3.getReg .x20 = BitVec.ofNat 64 m :=
    hx20_3.trans ((hrq2 .x11 (by decide)).trans ((hrq1 .x11 (by decide)).trans ((hr_s7 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11))))
  have hmem_q3 : MemExcept s0 q3 (ExportDMod sb m) := by
    intro a ha hn
    have h1 : rdW q3 a = rdW s7 a := by unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1]
    have h2 : rdW p1 a = rdW s0 a := by unfold rdW MachineState.getMem; rw [hmp1, hmp0]
    have hnd : ∀ i < 7, a ≠ sb + OFF_DIVTMP + 8 * i := fun i hi heq => by
      apply hn; left; unfold InRange; omega
    rw [h1, hfs7 a ha (hnd 6 (by decide)), hfs6 a ha (hnd 5 (by decide)), hfs5 a ha (hnd 4 (by decide)),
        hfs4 a ha (hnd 3 (by decide)), hfs3 a ha (hnd 2 (by decide)), hfs2 a ha (hnd 1 (by decide)),
        hfs1 a ha (hnd 0 (by decide)), h2]
  have hsave_q3 : ∀ i < 7, rdW q3 (sb + OFF_DIVTMP + 8 * i) = (match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19 | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23) := fun i hi => by
    have h1 : rdW q3 (sb + OFF_DIVTMP + 8 * i) = rdW s7 (sb + OFF_DIVTMP + 8 * i) := by
      unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1]
    have hlt := hw_buf.lt_pow64
    rw [h1]
    interval_cases i
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hfs2 _ (by omega) (by omega),
          hws1, hr_p1 .x1 (by decide), hra]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hws2, hrs1 .x18, hr_p1 .x18 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hfs4 _ (by omega) (by omega), hws3, hrs2 .x19, hrs1 .x19, hr_p1 .x19 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hws4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr_p1 .x20 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hws5, hrs4 .x21, hrs3 .x21, hrs2 .x21, hrs1 .x21, hr_p1 .x21 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hws6, hrs5 .x22, hrs4 .x22, hrs3 .x22, hrs2 .x22, hrs1 .x22, hr_p1 .x22 (by decide)]; rfl
    · rw [hws7, hrs6 .x23, hrs5 .x23, hrs4 .x23, hrs3 .x23, hrs2 .x23, hrs1 .x23, hr_p1 .x23 (by decide)]; rfl
  have hcs_q3 : ∀ r, IsCalleeSaved r → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → q3.getReg r = s0.getReg r := fun r hr h18 h19 h20 =>
    (hrq3 r h20).trans ((hrq2 r h19).trans ((hrq1 r h18).trans ((hr_s7 r).trans (hr_p1 r (expD_cs_ne hr).1))))
  -- Init [12..21]: call bLog2(sb + OFF_S_TOP_SQ, 2)
  obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by rw [fpExportDBabaiCode_length]; decide) hpcq3) hpcq3 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx10_m2, hrm2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [fpExportDBabaiCode_length]; decide) hpcm1) hpcm1 (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [fpExportDBabaiCode_length]; decide) hpcm2) hpcm2 (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by rw [fpExportDBabaiCode_length]; decide) hpcm3) hpcm3 (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx1_m5, hrm5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [fpExportDBabaiCode_length]; decide) hpcm4) hpcm4
    (pcAt_jl_small (by omega) hbLog2) (by decide)
  have hmm5_q3 : m5.mem = q3.mem := hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))
  have htop_m5 : getU m5 (sb + OFF_S_TOP_SQ) 2 = sTop := getU_congr fun i hi => by
    have : rdW m5 (sb + OFF_S_TOP_SQ + 8 * i) = rdW q3 (sb + OFF_S_TOP_SQ + 8 * i) := by unfold rdW MachineState.getMem; rw [hmm5_q3]
    rw [this]; exact hmem_q3.rdW_eq (by have := htop_buf.lt_pow64; omega)
      (by unfold ExportDMod InRange OFF_S_TOP_SQ OFF_DIVTMP OFF_D_BABAI OFF_D_BABAI_SHIFT; omega)
  obtain ⟨sL0, rL0, hpL0, hmL0, hx10_L0, hcsL0⟩ := biLog2Fp_spec (ret := myBase + 17) hLog2 htop_buf
    (by decide) (by decide) (by rw [htop_m5]; exact hsTop_pos) (ret_lt_pow64_of_small (by omega)) hpcm5
    (by rw [hx1_m5, show myBase + 16 + 1 = myBase + 17 by omega])
    (by rw [hrm5 .x10 (by decide), hrm4 .x10 (by decide), hx10_m3, hrm2 .x19 (by decide), hrm1 .x19 (by decide),
            h19_q3, hx10_m2, hx10_m1, lui_val_465_expD, add_465_m1912, bv64_add])
    (by rw [hrm5 .x11 (by decide), hx11_m4]; decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx21_m6, hrm6⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by rw [fpExportDBabaiCode_length]; decide) hpL0) hpL0 (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx21_m7, hrm7⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [fpExportDBabaiCode_length]; decide) hpcm6) hpcm6 (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx22_m8, hrm8⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by rw [fpExportDBabaiCode_length]; decide) hpcm7) hpcm7 (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx22_m9, hrm9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by rw [fpExportDBabaiCode_length]; decide) hpcm8) hpcm8 (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx23_m10, hrm10⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by rw [fpExportDBabaiCode_length]; decide) hpcm9) hpcm9 (by decide)
  have hmm10_q3 : m10.mem = q3.mem :=
    hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmL0.trans hmm5_q3)))))
  have hcs_L0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sL0.getReg r = q3.getReg r := fun r hr h1 =>
    (hcsL0 r hr).trans ((hrm5 r h1).trans ((hrm4 r (expD_cs_ne hr).2.2.2.2.1).trans
      ((hrm3 r (expD_cs_ne hr).2.2.2.1).trans ((hrm2 r (expD_cs_ne hr).2.2.2.1).trans (hrm1 r (expD_cs_ne hr).2.2.2.1)))))
  -- Loop 1: j = 0 .. m, tracking maxB = dBabaiMaxBit sTop Dfn j
  let L1Inv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (myBase + 22) ∧ st.mem = q3.mem ∧
    st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) ∧
    st.getReg .x19 = BitVec.ofNat 64 sb ∧
    st.getReg .x20 = BitVec.ofNat 64 m ∧
    st.getReg .x21 = BitVec.ofNat 64 (dBabaiMaxBit sTop Dfn j) ∧
    st.getReg .x22 = BitVec.ofNat 64 (dEntryAddr sb j) ∧
    st.getReg .x23 = BitVec.ofNat 64 j ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      st.getReg r = s0.getReg r)
  have hl1 : ∀ rem, rem ≤ m → ∀ st, L1Inv (m - rem) st →
      ∃ stf, GuardedRunsLe regions image st stf (835 * rem) (835 * rem) ∧ L1Inv m stf := by
    intro rem
    induction rem with
    | zero => intro _ st h; rw [Nat.sub_zero] at h; exact ⟨st, GuardedRunsLe.zero _ _ _ |>.mono (by omega) (by omega), h⟩
    | succ c ih =>
      intro hcle st ⟨hps, hms, h18s, h19s, h20s, h21s, h22s, h23s, hcss⟩
      set j := m - (c + 1)
      have hjm : j < m := by omega
      have hD_buf := (mem.dEntry_ok (j := j) (by omega)).toRead
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by rw [fpExportDBabaiCode_length]; decide) hps) hps
        (by rw [h23s, h20s, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by rw [fpExportDBabaiCode_length]; decide) hpca1) hpca1 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by rw [fpExportDBabaiCode_length]; decide) hpca2) hpca2 (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx1_a4, hra4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by rw [fpExportDBabaiCode_length]; decide) hpca3) hpca3
        (pcAt_jl_small (by omega) hbLog2) (by decide)
      have hma4_q3 : a4.mem = q3.mem := hma4.trans (hma3.trans (hma2.trans (hma1.trans hms)))
      have hDj_a4 : getU a4 (dEntryAddr sb j) 14 = Dfn j := getU_congr fun i hi => by
        have : rdW a4 (dEntryAddr sb j + 8 * i) = rdW q3 (dEntryAddr sb j + 8 * i) := by unfold rdW MachineState.getMem; rw [hma4_q3]
        rw [this]; exact hmem_q3.rdW_eq (by have := hD_buf.lt_pow64; omega)
          (by unfold ExportDMod InRange dEntryAddr OFF_D OFF_DIVTMP OFF_D_BABAI OFF_D_BABAI_SHIFT; omega)
      obtain ⟨sL, rL, hpL, hmL, hx10_L, hcsL⟩ := biLog2Fp_spec (ret := myBase + 26) hLog2 hD_buf
        (by decide) (by decide) (by rw [hDj_a4]; exact hD_pos j hjm) (ret_lt_pow64_of_small (by omega)) hpca4
        (by rw [hx1_a4, show myBase + 25 + 1 = myBase + 26 by omega])
        (by rw [hra4 .x10 (by decide), hra3 .x10 (by decide), hx10_a2, hra1 .x22, h22s])
        (by rw [hra4 .x11 (by decide), hx11_a3]; decide)
      obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by rw [fpExportDBabaiCode_length]; decide) hpL) hpL (by decide)
      have h5_b1 : b1.getReg .x5 = BitVec.ofNat 64 (Nat.log2 (Dfn j)) := by
        rw [hx5_b1, hx10_L, hDj_a4]; exact log2Fp32_shr32 (lt_trans (hD_lt j hjm) (Nat.pow_lt_pow_right (by decide) (by decide)))
      have h21_b1 : b1.getReg .x21 = BitVec.ofNat 64 (dBabaiMaxBit sTop Dfn j) :=
        (hrb1 .x21 (by decide)).trans ((hcsL .x21 (by decide)).trans ((hra4 .x21 (by decide)).trans
          ((hra3 .x21 (by decide)).trans ((hra2 .x21 (by decide)).trans ((hra1 .x21).trans h21s)))))
      have hmax_le : dBabaiMaxBit sTop Dfn j ≤ 894 := dBabaiMaxBit_le sTop Dfn hsTop_lt j (fun t ht => hD_lt t (by omega))
      have hlog_le : Nat.log2 (Dfn j) ≤ 894 := by
        dsimp only [Dfn]
        have := (Nat.log2_lt (by have := hD_pos j hjm; omega)).mpr (hD_lt j hjm); omega
      have hupd : ∃ b3 : State, GuardedRunsLe regions image b1 b3 2 2 ∧ b3.pc = pcAt (myBase + 29) ∧ b3.mem = b1.mem ∧
          b3.getReg .x21 = BitVec.ofNat 64 (dBabaiMaxBit sTop Dfn (j + 1)) ∧
          (∀ r, r ≠ .x21 → b3.getReg r = b1.getReg r) := by
        by_cases hge : Nat.log2 (Dfn j) ≤ dBabaiMaxBit sTop Dfn j
        · obtain ⟨u, ru, hpcu, hmu, hru⟩ := step_bgeu_taken_ex (regions := regions)
            (fetch_of_slice hslice (k := 27) (by rw [fpExportDBabaiCode_length]; decide) hpcb1) hpcb1
            (by rw [h21_b1, h5_b1, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hge)
            (expD_pcAt_br myBase (by omega) (by decide) (by decide))
          refine ⟨u, (GuardedRunsLe.of_exact ru).mono (by omega) (by omega), hpcu, hmu, ?_, fun r _ => hru r⟩
          rw [hru .x21, h21_b1]
          change BitVec.ofNat 64 (dBabaiMaxBit sTop Dfn j) = BitVec.ofNat 64 (max (dBabaiMaxBit sTop Dfn j) (Nat.log2 (Dfn j)))
          rw [max_eq_left hge]
        · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_bgeu_nt_ex (regions := regions)
            (fetch_of_slice hslice (k := 27) (by rw [fpExportDBabaiCode_length]; decide) hpcb1) hpcb1
            (by rw [h21_b1, h5_b1, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          obtain ⟨u2, ru2, hpcu2, hmu2, hx21_u2, hru2⟩ := step_mv_ex (regions := regions)
            (fetch_of_slice hslice (k := 28) (by rw [fpExportDBabaiCode_length]; decide) hpcu1) hpcu1 (by decide)
          refine ⟨u2, (GuardedRunsLe.of_exact (ru1.thenDo ru2)).mono (by omega) (by omega), hpcu2, hmu2.trans hmu1, ?_,
            fun r hr => (hru2 r hr).trans (hru1 r)⟩
          rw [hx21_u2, hru1 .x5, h5_b1]
          change BitVec.ofNat 64 (Nat.log2 (Dfn j)) = BitVec.ofNat 64 (max (dBabaiMaxBit sTop Dfn j) (Nat.log2 (Dfn j)))
          rw [max_eq_right (by omega)]
      obtain ⟨b3, rb3, hpcb3, hmb3, h21_b3, hrb3⟩ := hupd
      obtain ⟨b4, rb4, hpcb4, hmb4, hx22_b4, hrb4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by rw [fpExportDBabaiCode_length]; decide) hpcb3) hpcb3 (by decide)
      obtain ⟨b5, rb5, hpcb5, hmb5, hx23_b5, hrb5⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by rw [fpExportDBabaiCode_length]; decide) hpcb4) hpcb4 (by decide)
      obtain ⟨b6, rb6, hpcb6, hmb6, hrb6⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by rw [fpExportDBabaiCode_length]; decide) hpcb5) hpcb5
        (expD_pcAt_jl myBase (by omega) (by decide) (by decide))
      have hkeep_b6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → b6.getReg r = st.getReg r := fun r hr h1 h21 h22 h23 =>
        (hrb6 r).trans ((hrb5 r h23).trans ((hrb4 r h22).trans ((hrb3 r h21).trans ((hrb1 r (expD_cs_ne hr).1).trans
          ((hcsL r hr).trans ((hra4 r h1).trans ((hra3 r (expD_cs_ne hr).2.2.2.2.1).trans
            ((hra2 r (expD_cs_ne hr).2.2.2.1).trans (hra1 r)))))))))
      have hj1_eq : j + 1 = m - c := by omega
      obtain ⟨stf, rrest, hinvf⟩ := ih (by omega) b6
        ⟨hpcb6, hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb1.trans (hmL.trans hma4_q3))))),
         (hkeep_b6 .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h18s,
         (hkeep_b6 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19s,
         (hkeep_b6 .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20s,
         by rw [hrb6 .x21, hrb5 .x21 (by decide), hrb4 .x21 (by decide), h21_b3, hj1_eq],
         by rw [hrb6 .x22, hrb5 .x22 (by decide), hx22_b4, hrb3 .x22 (by decide), hrb1 .x22 (by decide),
                hcsL .x22 (by decide), hra4 .x22 (by decide), hra3 .x22 (by decide), hra2 .x22 (by decide),
                hra1 .x22, h22s, show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, bv64_add, ← hj1_eq]
            unfold dEntryAddr; congr 1,
         by rw [hrb6 .x23, hx23_b5, hrb4 .x23 (by decide), hrb3 .x23 (by decide), hrb1 .x23 (by decide),
                hcsL .x23 (by decide), hra4 .x23 (by decide), hra3 .x23 (by decide), hra2 .x23 (by decide),
                hra1 .x23, h23s, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add, hj1_eq],
         fun r hr h1 h18 h19 h20 h21 h22 h23 => (hkeep_b6 r hr h1 h21 h22 h23).trans (hcss r hr h1 h18 h19 h20 h21 h22 h23)⟩
      have rstep := ((((GuardedRunsLe.of_exact (((ra1.thenDo ra2).thenDo ra3).thenDo ra4)).thenDo rL).thenDo
        (GuardedRunsLe.of_exact rb1)).thenDo rb3).thenDo (GuardedRunsLe.of_exact ((rb4.thenDo rb5).thenDo rb6))
      exact ⟨stf, (rstep.thenDo rrest).mono (by omega) (by omega), hinvf⟩
  have hm10_inv : L1Inv (m - m) m10 := by
    rw [Nat.sub_self]
    refine ⟨hpcm10, hmm10_q3,
      (hrm10 .x18 (by decide)).trans ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans
        ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hcs_L0 .x18 (by decide) (by decide)).trans h18_q3))))),
      (hrm10 .x19 (by decide)).trans ((hrm9 .x19 (by decide)).trans ((hrm8 .x19 (by decide)).trans
        ((hrm7 .x19 (by decide)).trans ((hrm6 .x19 (by decide)).trans ((hcs_L0 .x19 (by decide) (by decide)).trans h19_q3))))),
      (hrm10 .x20 (by decide)).trans ((hrm9 .x20 (by decide)).trans ((hrm8 .x20 (by decide)).trans
        ((hrm7 .x20 (by decide)).trans ((hrm6 .x20 (by decide)).trans ((hcs_L0 .x20 (by decide) (by decide)).trans h20_q3))))),
      by rw [hrm10 .x21 (by decide), hrm9 .x21 (by decide), hrm8 .x21 (by decide), hx21_m7, hx21_m6, hx10_L0, htop_m5,
             log2Fp32_shr32 (lt_trans hsTop_lt (Nat.pow_lt_pow_right (by decide) (by decide))),
             show signExtend12 (353 : BitVec 12) = BitVec.ofNat 64 353 by decide, bv64_add]; rfl,
      by rw [hrm10 .x22 (by decide), hx22_m9, hrm8 .x19 (by decide), hrm7 .x19 (by decide), hrm6 .x19 (by decide),
             hcs_L0 .x19 (by decide) (by decide), h19_q3, hx22_m8, lui_val_053_expD, bv64_add]
         unfold dEntryAddr; rfl,
      by rw [hx23_m10, sext12_zero],
      fun r hr h1 h18 h19 h20 h21 h22 h23 =>
        (hrm10 r h23).trans ((hrm9 r h22).trans ((hrm8 r h22).trans ((hrm7 r h21).trans
          ((hrm6 r h21).trans ((hcs_L0 r hr h1).trans (hcs_q3 r hr h18 h19 h20))))))⟩
  obtain ⟨sL1, rl1, hpL1, hmL1, h18L1, h19L1, h20L1, h21L1, _, h23L1, hcsL1⟩ := hl1 m le_rfl m10 hm10_inv
  -- Exit loop 1 [22 -> 33] & store d_shift & setup loop 2 [33..48] (17 instrs)
  obtain ⟨c0, rc0, hpcc0, hmc0, hrc0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by rw [fpExportDBabaiCode_length]; decide) hpL1) hpL1
    (by rw [h23L1, h20L1])
    (expD_pcAt_br myBase (by omega) (by decide) (by decide))
  obtain ⟨c1, rc1, hpcc1, hmc1, hx21_c1, hrc1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by rw [fpExportDBabaiCode_length]; decide) hpcc0) hpcc0 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx5_c2, hrc2⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by rw [fpExportDBabaiCode_length]; decide) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx5_c3, hrc3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by rw [fpExportDBabaiCode_length]; decide) hpcc2) hpcc2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx5_c4, hrc4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by rw [fpExportDBabaiCode_length]; decide) hpcc3) hpcc3 (by decide)
  have hmaxB_ge : 353 ≤ dBabaiMaxBit sTop Dfn m := by have := dBabaiMaxBit_ge_top sTop Dfn m; omega
  have hmaxB_le : dBabaiMaxBit sTop Dfn m ≤ 894 := dBabaiMaxBit_le sTop Dfn hsTop_lt m hD_lt
  have hdsh_le : dsh ≤ 854 := by dsimp only [dsh, dBabaiShift]; omega
  have h21_c1 : c1.getReg .x21 = BitVec.ofNat 64 dsh := by
    rw [hx21_c1, hrc0 .x21, h21L1,
        show signExtend12 (BitVec.ofInt 12 (-40)) = BitVec.ofNat 64 (2 ^ 64 - 40) by decide, bv64_add]
    dsimp only [dsh, dBabaiShift]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dBabaiMaxBit sTop Dfn m - 40 < 2 ^ 64)]
    have : dBabaiMaxBit sTop Dfn m + (2 ^ 64 - 40) = (dBabaiMaxBit sTop Dfn m - 40) + 1 * 2 ^ 64 := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have ha_sh : c4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_D_BABAI_SHIFT + 8 * 0) := by
    rw [hx5_c4, hrc3 .x19 (by decide), hrc2 .x19 (by decide), hrc1 .x19 (by decide), hrc0 .x19, h19L1,
        hx5_c3, hx5_c2, lui_val_465_expD, add_465_m1936, bv64_add, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
  obtain ⟨c5, rc5, hpcc5, hwc5, hfc5, hrc5⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hslice (k := 37) (by rw [fpExportDBabaiCode_length]; decide) hpcc4) hpcc4 hsh_buf (by decide) ha_sh
  obtain ⟨c6, rc6, hpcc6, hmc6, hx10_c6, hrc6⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by rw [fpExportDBabaiCode_length]; decide) hpcc5) hpcc5 (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx11_c7, hrc7⟩ := step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by rw [fpExportDBabaiCode_length]; decide) hpcc6) hpcc6 (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx12_c8, hrc8⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by rw [fpExportDBabaiCode_length]; decide) hpcc7) hpcc7 (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx12_c9, hrc9⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by rw [fpExportDBabaiCode_length]; decide) hpcc8) hpcc8 (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx13_c10, hrc10⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by rw [fpExportDBabaiCode_length]; decide) hpcc9) hpcc9 (by decide)
  obtain ⟨c11, rc11, hpcc11, hmc11, hx14_c11, hrc11⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by rw [fpExportDBabaiCode_length]; decide) hpcc10) hpcc10 (by decide)
  obtain ⟨c12, rc12, hpcc12, hmc12, hx14_c12, hrc12⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by rw [fpExportDBabaiCode_length]; decide) hpcc11) hpcc11 (by decide)
  obtain ⟨c13, rc13, hpcc13, hmc13, hx14_c13, hrc13⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by rw [fpExportDBabaiCode_length]; decide) hpcc12) hpcc12 (by decide)
  obtain ⟨c14, rc14, hpcc14, hmc14, hx15_c14, hrc14⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by rw [fpExportDBabaiCode_length]; decide) hpcc13) hpcc13 (by decide)
  obtain ⟨c15, rc15, hpcc15, hmc15, hx15_c15, hrc15⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by rw [fpExportDBabaiCode_length]; decide) hpcc14) hpcc14 (by decide)
  obtain ⟨c16, rc16, hpcc16, hmc16, hx16_c16, hrc16⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by rw [fpExportDBabaiCode_length]; decide) hpcc15) hpcc15 (by decide)
  have hmc16_c5 : c16.mem = c5.mem :=
    hmc16.trans (hmc15.trans (hmc14.trans (hmc13.trans (hmc12.trans (hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans hmc6)))))))))
  have hmc4_q3 : c4.mem = q3.mem := hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans (hmc0.trans hmL1))))
  have hcs_c16 : ∀ r, IsCalleeSaved r → r ≠ .x21 → c16.getReg r = sL1.getReg r := fun r hr h21 =>
    (hrc16 r (expD_cs_ne hr).2.2.2.2.2.2.2.2.2.1).trans ((hrc15 r (expD_cs_ne hr).2.2.2.2.2.2.2.2.1).trans
      ((hrc14 r (expD_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hrc13 r (expD_cs_ne hr).2.2.2.2.2.2.2.1).trans
        ((hrc12 r (expD_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hrc11 r (expD_cs_ne hr).2.2.2.2.2.2.2.1).trans
          ((hrc10 r (expD_cs_ne hr).2.2.2.2.2.2.1).trans ((hrc9 r (expD_cs_ne hr).2.2.2.2.2.1).trans
            ((hrc8 r (expD_cs_ne hr).2.2.2.2.2.1).trans ((hrc7 r (expD_cs_ne hr).2.2.2.2.1).trans
              ((hrc6 r (expD_cs_ne hr).2.2.2.1).trans ((hrc5 r).trans ((hrc4 r (expD_cs_ne hr).1).trans
                ((hrc3 r (expD_cs_ne hr).1).trans ((hrc2 r (expD_cs_ne hr).1).trans ((hrc1 r h21).trans (hrc0 r))))))))))))))))
  have h21_c5 : c5.getReg .x21 = BitVec.ofNat 64 dsh :=
    (hrc5 .x21).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans h21_c1)))
  have h10_c6 : c6.getReg .x10 = BitVec.ofNat 64 (dsh / 64) := by
    rw [hx10_c6, h21_c5]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), show (6 : BitVec 6).toNat = 6 from rfl,
        Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
  have h11_c7 : c7.getReg .x11 = BitVec.ofNat 64 (dsh % 64) := by
    rw [hx11_c7, hrc6 .x21 (by decide), h21_c5, show signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide : 63 < 2 ^ 64),
        show 63 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, bv64_toNat_eq (by omega)]
  have h12_c9 : c9.getReg .x12 = BitVec.ofNat 64 (64 - dsh % 64) := by
    rw [hx12_c9, hx12_c8, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide,
        hrc8 .x11 (by decide), h11_c7]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv64_toNat_eq (by omega : dsh % 64 < 2 ^ 64), bv64_toNat_eq (by decide : 64 < 2 ^ 64),
        bv64_toNat_eq (by omega : 64 - dsh % 64 < 2 ^ 64)]; omega
  have h13_c10 : c10.getReg .x13 = BitVec.ofNat 64 (8 * (dsh / 64)) := by
    rw [hx13_c10, hrc9 .x10 (by decide), hrc8 .x10 (by decide), hrc7 .x10 (by decide), h10_c6]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), show (3 : BitVec 6).toNat = 3 from rfl,
        Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega), Nat.mul_comm]
  have hmem_c16 : MemExcept s0 c16 (ExportDMod sb m) := by
    intro a ha hn
    have h1 : rdW c16 a = rdW c5 a := by unfold rdW MachineState.getMem; rw [hmc16_c5]
    have h2 : rdW c4 a = rdW q3 a := by unfold rdW MachineState.getMem; rw [hmc4_q3]
    rw [h1, hfc5 a ha (by unfold ExportDMod InRange at hn; omega), h2]; exact hmem_q3.rdW_eq ha hn
  -- Loop 2: j = 0 .. m, extracting D[j] / 2^dsh -> D_BABAI[j]
  let L2Inv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (myBase + 49) ∧
    st.getReg .x10 = BitVec.ofNat 64 (dsh / 64) ∧
    st.getReg .x11 = BitVec.ofNat 64 (dsh % 64) ∧
    st.getReg .x12 = BitVec.ofNat 64 (64 - dsh % 64) ∧
    st.getReg .x14 = BitVec.ofNat 64 (dEntryAddr sb j + 8 * (dsh / 64)) ∧
    st.getReg .x15 = BitVec.ofNat 64 (dBabaiAddr sb j) ∧
    st.getReg .x16 = BitVec.ofNat 64 j ∧
    st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) ∧
    st.getReg .x20 = BitVec.ofNat 64 m ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      st.getReg r = s0.getReg r) ∧
    MemExcept s0 st (ExportDMod sb m) ∧
    rdW st (sb + OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dsh ∧
    (∀ i < 7, rdW st (sb + OFF_DIVTMP + 8 * i) = rdW q3 (sb + OFF_DIVTMP + 8 * i)) ∧
    (∀ j' < j, rdW st (dBabaiAddr sb j') = BitVec.ofNat 64 (Dfn j' / 2 ^ dsh))
  have hl2 : ∀ rem, rem ≤ m → ∀ st, L2Inv (m - rem) st →
      ∃ stf, GuardedRunsLe regions image st stf (15 * rem) (15 * rem) ∧ L2Inv m stf := by
    intro rem
    induction rem with
    | zero => intro _ st h; rw [Nat.sub_zero] at h; exact ⟨st, GuardedRunsLe.zero _ _ _ |>.mono (by omega) (by omega), h⟩
    | succ c ih =>
      intro hcle st ⟨hps, h10s, h11s, h12s, h14s, h15s, h16s, h18s, h20s, hcss, hmems, hshs, hsaves, hvals⟩
      set j := m - (c + 1)
      have hjm : j < m := by omega
      have hDj_eq : getU st (dEntryAddr sb j) 14 = Dfn j := getU_congr fun i hi =>
        hmems.rdW_eq (by have := (mem.dEntry_ok (j := j) (by omega)).lt_pow64; omega)
          (by unfold ExportDMod InRange dEntryAddr OFF_D OFF_DIVTMP OFF_D_BABAI OFF_D_BABAI_SHIFT; omega)
      have hlt41 : getU st (dEntryAddr sb j) 14 / 2 ^ dsh < 2 ^ 41 := by
        rw [hDj_eq]; exact dBabai_scaled_lt_pow41 hjm
      obtain ⟨st1, rstep, hp1, hw1, hfrm1, h10_1, h11_1, h12_1, h14_1, h15_1, h16_1, hcs1⟩ :=
        expD_loop2_step hslice mem hm65 hjm hdsh_le hlt41 hps h10s h11s h12s h14s h15s h16s h20s
      have hj1_eq : j + 1 = m - c := by omega
      have hmem1 : MemExcept s0 st1 (ExportDMod sb m) := by
        intro a ha hn
        rw [hfrm1 a ha (by unfold ExportDMod InRange at hn; unfold dBabaiAddr; omega)]
        exact hmems.rdW_eq ha hn
      obtain ⟨stf, rrest, hinvf⟩ := ih (by omega) st1
        ⟨hp1, h10_1.trans h10s, h11_1.trans h11s, h12_1.trans h12s,
         by rw [h14_1, hj1_eq], by rw [h15_1, hj1_eq], by rw [h16_1, hj1_eq],
         (hcs1 .x18 (by decide)).trans h18s, (hcs1 .x20 (by decide)).trans h20s,
         fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs1 r hr).trans (hcss r hr h1 h18 h19 h20 h21 h22 h23),
         hmem1,
         by rw [hfrm1 _ (by have := hsh_buf.lt_pow64; omega) (by unfold dBabaiAddr OFF_D_BABAI OFF_D_BABAI_SHIFT; omega), hshs],
         fun i hi => by
           rw [hfrm1 _ (by have := hw_buf.lt_pow64; omega) (by unfold dBabaiAddr OFF_D_BABAI OFF_DIVTMP; omega)]
           exact hsaves i hi,
         fun j' hj' => by
           by_cases hje : j' = j
           · subst hje; rw [hw1, hDj_eq]
           · rw [hfrm1 _ (by have := (mem.dBabai_ok (j := j') (by omega)).lt_pow64; omega) (by unfold dBabaiAddr; omega)]
             exact hvals j' (by omega)⟩
      exact ⟨stf, (rstep.thenDo rrest).mono (by omega) (by omega), hinvf⟩
  have hc16_inv : L2Inv (m - m) c16 := by
    rw [Nat.sub_self]
    refine ⟨hpcc16,
      (hrc16 .x10 (by decide)).trans ((hrc15 .x10 (by decide)).trans ((hrc14 .x10 (by decide)).trans
        ((hrc13 .x10 (by decide)).trans ((hrc12 .x10 (by decide)).trans ((hrc11 .x10 (by decide)).trans
          ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans
            ((hrc7 .x10 (by decide)).trans h10_c6))))))))),
      (hrc16 .x11 (by decide)).trans ((hrc15 .x11 (by decide)).trans ((hrc14 .x11 (by decide)).trans
        ((hrc13 .x11 (by decide)).trans ((hrc12 .x11 (by decide)).trans ((hrc11 .x11 (by decide)).trans
          ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans ((hrc8 .x11 (by decide)).trans h11_c7)))))))),
      (hrc16 .x12 (by decide)).trans ((hrc15 .x12 (by decide)).trans ((hrc14 .x12 (by decide)).trans
        ((hrc13 .x12 (by decide)).trans ((hrc12 .x12 (by decide)).trans ((hrc11 .x12 (by decide)).trans
          ((hrc10 .x12 (by decide)).trans h12_c9)))))),
      by rw [hrc16 .x14 (by decide), hrc15 .x14 (by decide), hrc14 .x14 (by decide), hx14_c13, hx14_c12,
             hrc11 .x19 (by decide), hrc10 .x19 (by decide), hrc9 .x19 (by decide), hrc8 .x19 (by decide),
             hrc7 .x19 (by decide), hrc6 .x19 (by decide), hrc5 .x19, hrc4 .x19 (by decide), hrc3 .x19 (by decide),
             hrc2 .x19 (by decide), hrc1 .x19 (by decide), hrc0 .x19, h19L1, hx14_c11, lui_val_053_expD,
             hrc12 .x13 (by decide), hrc11 .x13 (by decide), h13_c10, bv64_add, bv64_add]
         unfold dEntryAddr; rfl,
      by rw [hrc16 .x15 (by decide), hx15_c15, hrc14 .x19 (by decide), hrc13 .x19 (by decide),
             hrc12 .x19 (by decide), hrc11 .x19 (by decide), hrc10 .x19 (by decide), hrc9 .x19 (by decide),
             hrc8 .x19 (by decide), hrc7 .x19 (by decide), hrc6 .x19 (by decide), hrc5 .x19,
             hrc4 .x19 (by decide), hrc3 .x19 (by decide), hrc2 .x19 (by decide), hrc1 .x19 (by decide),
             hrc0 .x19, h19L1, hx15_c14, lui_val_45B_expD, bv64_add]
         unfold dBabaiAddr; rfl,
      by rw [hx16_c16, sext12_zero],
      (hcs_c16 .x18 (by decide) (by decide)).trans h18L1,
      (hcs_c16 .x20 (by decide) (by decide)).trans h20L1,
      fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs_c16 r hr h21).trans (hcsL1 r hr h1 h18 h19 h20 h21 h22 h23),
      hmem_c16,
      by have : rdW c16 (sb + OFF_D_BABAI_SHIFT) = rdW c5 (sb + OFF_D_BABAI_SHIFT + 8 * 0) := by
           unfold rdW MachineState.getMem; rw [hmc16_c5, Nat.mul_zero, Nat.add_zero]
         rw [this, hwc5, hrc4 .x21 (by decide), hrc3 .x21 (by decide), hrc2 .x21 (by decide), h21_c1],
      fun i hi => by
        have h1 : rdW c16 (sb + OFF_DIVTMP + 8 * i) = rdW c5 (sb + OFF_DIVTMP + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hmc16_c5]
        have h2 : rdW c4 (sb + OFF_DIVTMP + 8 * i) = rdW q3 (sb + OFF_DIVTMP + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hmc4_q3]
        rw [h1, hfc5 _ (by have := hw_buf.lt_pow64; omega) (by unfold OFF_DIVTMP OFF_D_BABAI_SHIFT; omega), h2],
      fun j' hj' => by omega⟩
  obtain ⟨sL2, rl2, hpL2, _, _, _, _, _, h16L2, h18L2, h20L2, hcsL2, hmemL2, hshL2, hsaveL2, hvalL2⟩ := hl2 m le_rfl c16 hc16_inv
  -- Epilogue [49 -> 64..71] (9 instrs)
  obtain ⟨e0, re0, hpce0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by rw [fpExportDBabaiCode_length]; decide) hpL2) hpL2
    (by rw [h16L2, h20L2])
    (expD_pcAt_br myBase (by omega) (by decide) (by decide))
  have h18_e0 : e0.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hre0 .x18).trans h18L2
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 64) (by rw [fpExportDBabaiCode_length]; decide) hpce0) hpce0 hw_buf.toRead (by decide) (by rw [h18_e0]; exact hs_a 0 (by decide)) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx19_e2, hre2⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 65) (by rw [fpExportDBabaiCode_length]; decide) hpce1) hpce1 hw_buf.toRead (by decide) (by rw [hre1 .x18 (by decide), h18_e0]; exact hs_a 2 (by decide)) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx20_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 66) (by rw [fpExportDBabaiCode_length]; decide) hpce2) hpce2 hw_buf.toRead (by decide) (by rw [hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 3 (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx21_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 67) (by rw [fpExportDBabaiCode_length]; decide) hpce3) hpce3 hw_buf.toRead (by decide) (by rw [hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 4 (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx22_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 68) (by rw [fpExportDBabaiCode_length]; decide) hpce4) hpce4 hw_buf.toRead (by decide) (by rw [hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 5 (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx23_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 6) (fetch_of_slice hslice (k := 69) (by rw [fpExportDBabaiCode_length]; decide) hpce5) hpce5 hw_buf.toRead (by decide) (by rw [hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 6 (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx18_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 70) (by rw [fpExportDBabaiCode_length]; decide) hpce6) hpce6 hw_buf.toRead (by decide) (by rw [hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 1 (by decide)) (by decide)
  have hx1_e7 : e7.getReg .x1 = pcAt ret := by
    rw [hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide),
        hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1]
    have : rdW e0 (sb + OFF_DIVTMP + 8 * 0) = rdW sL2 (sb + OFF_DIVTMP + 8 * 0) := by unfold rdW MachineState.getMem; rw [hme0]
    rw [this, hsaveL2 0 (by decide), hsave_q3 0 (by decide)]; rfl
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 71) (by rw [fpExportDBabaiCode_length]; decide) hpce7) hpce7 hx1_e7 hret
  have hmf_L2 : sf.mem = sL2.mem := hmf.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0)))))))
  have hprol := GuardedRunsLe.of_exact (((((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo rq1).thenDo rq2).thenDo rq3)
  have hinit1 := GuardedRunsLe.of_exact ((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5)
  have hinit2 := GuardedRunsLe.of_exact ((((rm6.thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10)
  have hmid := GuardedRunsLe.of_exact ((((((((((((((((rc0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10).thenDo rc11).thenDo rc12).thenDo rc13).thenDo rc14).thenDo rc15).thenDo rc16)
  have hepil := GuardedRunsLe.of_exact ((((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo rret)
  have rtot := ((((((hprol.thenDo hinit1).thenDo rL0).thenDo hinit2).thenDo rl1).thenDo hmid).thenDo rl2).thenDo hepil
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf, hmemL2.trans (MemExcept.of_mem_eq hmf_L2 _), ?_, ?_, ?_, dBabai_csSq_lt_pow41⟩
  · intro r hr
    have hld : ∀ i < 7, rdW e0 (sb + OFF_DIVTMP + 8 * i) = rdW q3 (sb + OFF_DIVTMP + 8 * i) := fun i hi => by
      have : rdW e0 (sb + OFF_DIVTMP + 8 * i) = rdW sL2 (sb + OFF_DIVTMP + 8 * i) := by unfold rdW MachineState.getMem; rw [hme0]
      rw [this]; exact hsaveL2 i hi
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hrf .x1, hx1_e7, hra]
    · exact (hrf .x8).trans ((hre7 .x8 (by decide)).trans ((hre6 .x8 (by decide)).trans ((hre5 .x8 (by decide)).trans
        ((hre4 .x8 (by decide)).trans ((hre3 .x8 (by decide)).trans ((hre2 .x8 (by decide)).trans
          ((hre1 .x8 (by decide)).trans ((hre0 .x8).trans (hcsL2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x9).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans
        ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans
          ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans (hcsL2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · rw [hrf .x18, hx18_e7]; have : rdW e6 (sb + OFF_DIVTMP + 8 * 1) = rdW e0 (sb + OFF_DIVTMP + 8 * 1) := by unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1]
      rw [this, hld 1 (by decide), hsave_q3 1 (by decide)]; rfl
    · rw [hrf .x19, hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hre4 .x19 (by decide), hre3 .x19 (by decide), hx19_e2]
      have : rdW e1 (sb + OFF_DIVTMP + 8 * 2) = rdW e0 (sb + OFF_DIVTMP + 8 * 2) := by unfold rdW MachineState.getMem; rw [hme1]
      rw [this, hld 2 (by decide), hsave_q3 2 (by decide)]; rfl
    · rw [hrf .x20, hre7 .x20 (by decide), hre6 .x20 (by decide), hre5 .x20 (by decide), hre4 .x20 (by decide), hx20_e3]
      have : rdW e2 (sb + OFF_DIVTMP + 8 * 3) = rdW e0 (sb + OFF_DIVTMP + 8 * 3) := by unfold rdW MachineState.getMem; rw [hme2, hme1]
      rw [this, hld 3 (by decide), hsave_q3 3 (by decide)]; rfl
    · rw [hrf .x21, hre7 .x21 (by decide), hre6 .x21 (by decide), hre5 .x21 (by decide), hx21_e4]
      have : rdW e3 (sb + OFF_DIVTMP + 8 * 4) = rdW e0 (sb + OFF_DIVTMP + 8 * 4) := by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]
      rw [this, hld 4 (by decide), hsave_q3 4 (by decide)]; rfl
    · rw [hrf .x22, hre7 .x22 (by decide), hre6 .x22 (by decide), hx22_e5]
      have : rdW e4 (sb + OFF_DIVTMP + 8 * 5) = rdW e0 (sb + OFF_DIVTMP + 8 * 5) := by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1]
      rw [this, hld 5 (by decide), hsave_q3 5 (by decide)]; rfl
    · rw [hrf .x23, hre7 .x23 (by decide), hx23_e6]
      have : rdW e5 (sb + OFF_DIVTMP + 8 * 6) = rdW e0 (sb + OFF_DIVTMP + 8 * 6) := by unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1]
      rw [this, hld 6 (by decide), hsave_q3 6 (by decide)]; rfl
    · exact (hrf .x24).trans ((hre7 .x24 (by decide)).trans ((hre6 .x24 (by decide)).trans ((hre5 .x24 (by decide)).trans
        ((hre4 .x24 (by decide)).trans ((hre3 .x24 (by decide)).trans ((hre2 .x24 (by decide)).trans
          ((hre1 .x24 (by decide)).trans ((hre0 .x24).trans (hcsL2 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x25).trans ((hre7 .x25 (by decide)).trans ((hre6 .x25 (by decide)).trans ((hre5 .x25 (by decide)).trans
        ((hre4 .x25 (by decide)).trans ((hre3 .x25 (by decide)).trans ((hre2 .x25 (by decide)).trans
          ((hre1 .x25 (by decide)).trans ((hre0 .x25).trans (hcsL2 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x26).trans ((hre7 .x26 (by decide)).trans ((hre6 .x26 (by decide)).trans ((hre5 .x26 (by decide)).trans
        ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans ((hre2 .x26 (by decide)).trans
          ((hre1 .x26 (by decide)).trans ((hre0 .x26).trans (hcsL2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x27).trans ((hre7 .x27 (by decide)).trans ((hre6 .x27 (by decide)).trans ((hre5 .x27 (by decide)).trans
        ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans ((hre2 .x27 (by decide)).trans
          ((hre1 .x27 (by decide)).trans ((hre0 .x27).trans (hcsL2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
  · unfold rdW MachineState.getMem; rw [hmf_L2]; exact hshL2
  · intro j hjm
    refine ⟨?_, dBabai_scaled_lt_pow41 hjm⟩
    unfold rdW MachineState.getMem; rw [hmf_L2]; exact hvalL2 j hjm

end Submission.Step0
