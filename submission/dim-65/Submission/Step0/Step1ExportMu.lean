import Submission.Step0.Step1ExportMath
import Submission.Step0.Step0Layout

/-!
# Step 1 Pure-Leaf `M_Klein` & `MU_BABAI` Exporters (`Step1ExportMu`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`,
zero hardcoded PCs, zero function calls, zero scratch memory writes, preserving ALL `IsCalleeSaved`:
1. **`fpExportMKleinCode`** (`50` instrs): writes reverse-`j` packed signed `int128`
   `M_Klein[j, i] = (-MU[i, j] + 2^257) / 2^258` (`P = 384 → 126`, NEGATED for `kleinNDCode`)
   into `[sb + OFF_M_KLEIN, sb + OFF_M_KLEIN + 16 * kleinTriWords m)`.
2. **`fpExportMuBabaiCode`** (`29` instrs): writes row-major signed `int64`
   `MU_BABAI[j * m + r] = (MU[j, r] + 2^320) / 2^321` (`P = 384 → 63`, POSITIVE for `babaiInitCode`)
   for `r < j`, and `0` for `r ≥ j`, into `[sb + OFF_MU_BABAI, sb + OFF_MU_BABAI + 8 * m * m)`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Klein

-- =====================================================================
-- Section 1: Pure Bit-Vector Extraction & Rounding Identities
-- =====================================================================

theorem expMu_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem expMu_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem expMu_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem lui_val_440 :
    ((BitVec.ofNat 20 0x440).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_M_KLEIN := by decide

theorem lui_val_452 :
    ((BitVec.ofNat 20 0x452).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU_BABAI := by decide

theorem expMu_lui_059 :
    ((BitVec.ofNat 20 0x59).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU := by decide

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      rw [BitVec.getLsbD_or] at hi
      simp only [BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]; exact hi.1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      rw [BitVec.getLsbD_or] at hi
      simp only [BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]; exact hi.2
  · rintro ⟨rfl, rfl⟩; decide

private theorem bv64_not_toNat (w : BitVec 64) :
    (w ^^^ signExtend12 (BitVec.ofInt 12 (-1))).toNat = 2 ^ 64 - 1 - w.toNat := by
  have hff : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
  have hnot : w ^^^ BitVec.allOnes 64 = ~~~w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not, hi, decide_true, Bool.xor_true, Bool.true_and]
  rw [hff, hnot, BitVec.toNat_not]

private theorem bv64_not_toInt (w : BitVec 64) :
    (w ^^^ signExtend12 (BitVec.ofInt 12 (-1))).toInt = -1 - w.toInt := by
  have hn := bv64_not_toNat w
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hn]
  have hw := w.isLt
  split_ifs <;> omega

private theorem getS_split7_4 (s : State) (ptr : Nat) :
    let w4 := rdW s (ptr + 32)
    let w5 := rdW s (ptr + 40)
    let w6 := rdW s (ptr + 48)
    getS s ptr 7 = (getU s ptr 4 : Int) +
      ((w4.toNat : Int) + (w5.toNat : Int) * (2 : Int) ^ 64 + w6.toInt * (2 : Int) ^ 128) * (2 : Int) ^ 256 := by
  dsimp only
  have hsp := getU_split_at s ptr 7 4 (by decide)
  have hhi : getU s (ptr + 8 * 4) 3 =
      (rdW s (ptr + 32)).toNat + (rdW s (ptr + 40)).toNat * 2 ^ 64 + (rdW s (ptr + 48)).toNat * 2 ^ 128 := by
    rw [getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add,
        show ptr + 8 * 4 + 8 * 0 = ptr + 32 by omega,
        show ptr + 8 * 4 + 8 * 1 = ptr + 40 by omega,
        show ptr + 8 * 4 + 8 * 2 = ptr + 48 by omega]
    have hp0 : 2 ^ (64 * 0) = 1 := rfl
    have hp1 : 2 ^ (64 * 1) = 2 ^ 64 := rfl
    have hp2 : 2 ^ (64 * 2) = 2 ^ 128 := rfl
    rw [hp0, hp1, hp2, Nat.mul_one]
  have hlo_lt := getU_lt s ptr 4
  have h4_lt := (rdW s (ptr + 32)).isLt
  have h5_lt := (rdW s (ptr + 40)).isLt
  have h6_lt := (rdW s (ptr + 48)).isLt
  have h256 : (2 : Int) ^ 256 * (2 : Int) ^ 128 = (2 : Int) ^ 384 := by rw [← pow_add]
  have h448 : (2 : Int) ^ 448 = (2 : Int) ^ 64 * (2 : Int) ^ 384 := by rw [← pow_add]
  have h447 : 2 ^ 447 = 2 ^ 63 * 2 ^ 384 := by rw [← Nat.pow_add]
  unfold getS
  rw [show 64 * 7 - 1 = 447 by decide, show 64 * 7 = 448 by decide, hsp,
      show 7 - 4 = 3 by decide, show 64 * 4 = 256 by decide, hhi, BitVec.toInt_eq_toNat_cond]
  have hrem_lt : getU s ptr 4 + ((rdW s (ptr + 32)).toNat + (rdW s (ptr + 40)).toNat * 2 ^ 64) * 2 ^ 256 < 2 ^ 384 := by
    have h1 : (rdW s (ptr + 32)).toNat + (rdW s (ptr + 40)).toNat * 2 ^ 64 < 2 ^ 128 := by
      have : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
      nlinarith
    have hmul : ((rdW s (ptr + 32)).toNat + (rdW s (ptr + 40)).toNat * 2 ^ 64 + 1) * 2 ^ 256 ≤ 2 ^ 128 * 2 ^ 256 :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at hmul
    rw [show 64 * 4 = 256 by decide] at hlo_lt
    omega
  have htop_eq : getU s ptr 4 +
      ((rdW s (ptr + 32)).toNat + (rdW s (ptr + 40)).toNat * 2 ^ 64 + (rdW s (ptr + 48)).toNat * 2 ^ 128) * 2 ^ 256 =
      (getU s ptr 4 + ((rdW s (ptr + 32)).toNat + (rdW s (ptr + 40)).toNat * 2 ^ 64) * 2 ^ 256) +
      (rdW s (ptr + 48)).toNat * 2 ^ 384 := by
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_assoc]
  by_cases hsgn : (rdW s (ptr + 48)).toNat < 2 ^ 63
  · have hlt447 : getU s ptr 4 +
        ((rdW s (ptr + 32)).toNat + (rdW s (ptr + 40)).toNat * 2 ^ 64 + (rdW s (ptr + 48)).toNat * 2 ^ 128) * 2 ^ 256 < 2 ^ 447 := by
      rw [htop_eq, h447]
      have hmul : ((rdW s (ptr + 48)).toNat + 1) * 2 ^ 384 ≤ 2 ^ 63 * 2 ^ 384 := Nat.mul_le_mul_right _ hsgn
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hmsgn : 2 * (rdW s (ptr + 48)).toNat < 2 ^ 64 := by omega
    rw [if_pos hlt447, if_pos hmsgn]; push_cast; ring
  · have hge447 : ¬(getU s ptr 4 +
        ((rdW s (ptr + 32)).toNat + (rdW s (ptr + 40)).toNat * 2 ^ 64 + (rdW s (ptr + 48)).toNat * 2 ^ 128) * 2 ^ 256 < 2 ^ 447) := by
      rw [htop_eq, h447]
      have hmul : 2 ^ 63 * 2 ^ 384 ≤ (rdW s (ptr + 48)).toNat * 2 ^ 384 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hmsgn : ¬(2 * (rdW s (ptr + 48)).toNat < 2 ^ 64) := by omega
    rw [if_neg hge447, if_neg hmsgn]; push_cast
    have h2448 : (2 : Int) ^ 448 = (2 : Int) ^ 64 * (2 : Int) ^ 128 * (2 : Int) ^ 256 := by
      rw [← pow_add, ← pow_add]
    rw [h2448]; ring

private theorem getS_split7_5 (s : State) (ptr : Nat) :
    let w5 := rdW s (ptr + 40)
    let w6 := rdW s (ptr + 48)
    getS s ptr 7 = (getU s ptr 5 : Int) +
      ((w5.toNat : Int) + w6.toInt * (2 : Int) ^ 64) * (2 : Int) ^ 320 := by
  dsimp only
  have h74 := getS_split7_4 s ptr
  have h54 : getU s ptr 5 = getU s ptr 4 + (rdW s (ptr + 32)).toNat * 2 ^ 256 := by
    rw [getU_succ, show ptr + 8 * 4 = ptr + 32 by omega, show 64 * 4 = 256 by decide]
  rw [h74, h54, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h320 : (2 : Int) ^ 320 = (2 : Int) ^ 64 * (2 : Int) ^ 256 := by rw [← pow_add]
  have h128 : (2 : Int) ^ 128 = (2 : Int) ^ 64 * (2 : Int) ^ 64 := by rw [← pow_add]
  rw [h320, h128]; ring

private theorem bv64_shift_or_62 (a b : BitVec 64) :
    ((a >>> (2 : BitVec 6).toNat) ||| (b <<< (62 : BitVec 6).toNat)).toNat =
      a.toNat / 4 + (b.toNat % 4) * 2 ^ 62 := by
  have ha : (a >>> (2 : BitVec 6).toNat).toNat = a.toNat / 4 := by
    rw [BitVec.toNat_ushiftRight, show (2 : BitVec 6).toNat = 2 from rfl, Nat.shiftRight_eq_div_pow]
  have hb : (b <<< (62 : BitVec 6).toNat).toNat = (b.toNat % 4) * 2 ^ 62 := by
    rw [BitVec.toNat_shiftLeft, show (62 : BitVec 6).toNat = 62 from rfl, Nat.shiftLeft_eq]
    have hdm := Nat.div_add_mod b.toNat 4
    have h64 : 2 ^ 64 = 4 * 2 ^ 62 := by decide
    have hrew : b.toNat * 2 ^ 62 = 2 ^ 64 * (b.toNat / 4) + (b.toNat % 4) * 2 ^ 62 := by
      have := congrArg (· * 2 ^ 62) hdm.symm
      rw [Nat.add_mul, Nat.mul_assoc] at this; rw [h64]; linarith
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt b.toNat (by decide : 0 < 4); omega)]
  rw [BitVec.toNat_or, ha, hb]
  have hlo : a.toNat / 4 < 2 ^ 62 := by have := a.isLt; omega
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, Nat.add_comm (a.toNat / 4), Nat.mul_comm (b.toNat % 4), Nat.testBit_two_pow_mul_add _ hlo]
  by_cases ht : t < 62
  · have h0 : (2 ^ 62 * (b.toNat % 4)).testBit t = false := by
      rw [Nat.testBit_two_pow_mul]; simp only [show ¬(62 ≤ t) by omega, decide_false, Bool.false_and]
    rw [if_pos ht, h0, Bool.or_false]
  · rw [if_neg ht, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_two_pow_mul]; simp only [show 62 ≤ t by omega, decide_true, Bool.true_and, Bool.false_or]

private theorem bv64_shift_or_63 (a b : BitVec 64) :
    ((a >>> (1 : BitVec 6).toNat) ||| (b <<< (63 : BitVec 6).toNat)).toNat =
      a.toNat / 2 + (b.toNat % 2) * 2 ^ 63 := by
  have ha : (a >>> (1 : BitVec 6).toNat).toNat = a.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have hb : (b <<< (63 : BitVec 6).toNat).toNat = (b.toNat % 2) * 2 ^ 63 := by
    rw [BitVec.toNat_shiftLeft, show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftLeft_eq]
    have hdm := Nat.div_add_mod b.toNat 2
    have h64 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    have hrew : b.toNat * 2 ^ 63 = 2 ^ 64 * (b.toNat / 2) + (b.toNat % 2) * 2 ^ 63 := by
      have := congrArg (· * 2 ^ 63) hdm.symm
      rw [Nat.add_mul, Nat.mul_assoc] at this; rw [h64]; linarith
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt b.toNat (by decide : 0 < 2); omega)]
  rw [BitVec.toNat_or, ha, hb]
  have hlo : a.toNat / 2 < 2 ^ 63 := by have := a.isLt; omega
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, Nat.add_comm (a.toNat / 2), Nat.mul_comm (b.toNat % 2), Nat.testBit_two_pow_mul_add _ hlo]
  by_cases ht : t < 63
  · have h0 : (2 ^ 63 * (b.toNat % 2)).testBit t = false := by
      rw [Nat.testBit_two_pow_mul]; simp only [show ¬(63 ≤ t) by omega, decide_false, Bool.false_and]
    rw [if_pos ht, h0, Bool.or_false]
  · rw [if_neg ht, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_two_pow_mul]; simp only [show 63 ≤ t by omega, decide_true, Bool.true_and, Bool.false_or]

private theorem add_carry_eq (a b : BitVec 64) :
    (a + b).toNat + (if (a + b).toNat < a.toNat then 1 else 0) * 2 ^ 64 = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]; omega
  · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
    rw [hmod, if_pos (by omega)]; omega

private theorem bv64_add_small_toInt {w c : BitVec 64}
    (hw : -2 ≤ w.toInt ∧ w.toInt ≤ 1) (hc : c.toNat ≤ 1) :
    (w + c).toInt = w.toInt + (c.toNat : Int) := by
  have hadd : (w + c).toNat = (w.toNat + c.toNat) % 2 ^ 64 := BitVec.toNat_add w c
  rw [BitVec.toInt_eq_toNat_cond w] at hw
  rw [BitVec.toInt_eq_toNat_cond (w + c), BitVec.toInt_eq_toNat_cond w, hadd]
  have hlt := w.isLt
  split_ifs at hw ⊢ <;> omega

private theorem toInt128_shr2_eq {t4 t5 t6 : BitVec 64}
    (ht6 : -2 ≤ t6.toInt ∧ t6.toInt ≤ 1) :
    let r0 := (t4 >>> (2 : BitVec 6).toNat) ||| (t5 <<< (62 : BitVec 6).toNat)
    let r1 := (t5 >>> (2 : BitVec 6).toNat) ||| (t6 <<< (62 : BitVec 6).toNat)
    toInt128 r0 r1 = ((t4.toNat : Int) + (t5.toNat : Int) * (2 : Int) ^ 64 + t6.toInt * (2 : Int) ^ 128) / 4 := by
  intro r0 r1
  have hr0 := bv64_shift_or_62 t4 t5
  have hr1 := bv64_shift_or_62 t5 t6
  have ht4_lt := t4.isLt; have ht5_lt := t5.isLt
  unfold toInt128; rw [BitVec.toInt_eq_toNat_cond r1]; dsimp only [r0, r1]; rw [hr0, hr1]
  have ht6_cases : t6.toInt = -2 ∨ t6.toInt = -1 ∨ t6.toInt = 0 ∨ t6.toInt = 1 := by omega
  rcases ht6_cases with ht6e | ht6e | ht6e | ht6e
  · have ht6n : t6.toNat = 2 ^ 64 - 2 := by rw [BitVec.toInt_eq_toNat_cond] at ht6e; have := t6.isLt; split_ifs at ht6e <;> omega
    have hmod : t6.toNat % 4 = 2 := by rw [ht6n]; decide
    rw [hmod, if_neg (by omega), ht6e]; omega
  · have ht6n : t6.toNat = 2 ^ 64 - 1 := by rw [BitVec.toInt_eq_toNat_cond] at ht6e; have := t6.isLt; split_ifs at ht6e <;> omega
    have hmod : t6.toNat % 4 = 3 := by rw [ht6n]; decide
    rw [hmod, if_neg (by omega), ht6e]; omega
  · have ht6n : t6.toNat = 0 := by rw [BitVec.toInt_eq_toNat_cond] at ht6e; have := t6.isLt; split_ifs at ht6e <;> omega
    have hmod : t6.toNat % 4 = 0 := by rw [ht6n]
    rw [hmod, if_pos (by omega), ht6e]; omega
  · have ht6n : t6.toNat = 1 := by rw [BitVec.toInt_eq_toNat_cond] at ht6e; have := t6.isLt; split_ifs at ht6e <;> omega
    have hmod : t6.toNat % 4 = 1 := by rw [ht6n]
    rw [hmod, if_pos (by omega), ht6e]; omega

private theorem toInt64_shr1_eq {t5 t6 : BitVec 64}
    (ht6 : t6.toInt = -1 ∨ t6.toInt = 0) :
    ((t5 >>> (1 : BitVec 6).toNat) ||| (t6 <<< (63 : BitVec 6).toNat)).toInt =
      ((t5.toNat : Int) + t6.toInt * (2 : Int) ^ 64) / 2 := by
  have hres := bv64_shift_or_63 t5 t6
  have ht5_lt := t5.isLt
  rw [BitVec.toInt_eq_toNat_cond, hres]
  rcases ht6 with ht6e | ht6e
  · have ht6n : t6.toNat = 2 ^ 64 - 1 := by rw [BitVec.toInt_eq_toNat_cond] at ht6e; have := t6.isLt; split_ifs at ht6e <;> omega
    have hmod : t6.toNat % 2 = 1 := by rw [ht6n]; decide
    rw [hmod, if_neg (by omega), ht6e]; omega
  · have ht6n : t6.toNat = 0 := by rw [BitVec.toInt_eq_toNat_cond] at ht6e; have := t6.isLt; split_ifs at ht6e <;> omega
    have hmod : t6.toNat % 2 = 0 := by rw [ht6n]
    rw [hmod, if_pos (by omega), ht6e]; omega

/-- Exact 192-bit leaf formula for `M_Klein`: bitwise invert `(w4, w5, w6)`, add `3 - nz`, shift right 2! -/
private theorem mKlein_leaf_exact {s : State} {src : Nat}
    (hMU_lo : -(2 ^ 384 : Int) ≤ getS s src 7) (hMU_hi : getS s src 7 ≤ (2 ^ 384 : Int)) :
    let w0 := rdW s (src + 0)
    let w1 := rdW s (src + 8)
    let w2 := rdW s (src + 16)
    let w3 := rdW s (src + 24)
    let w4 := rdW s (src + 32)
    let w5 := rdW s (src + 40)
    let w6 := rdW s (src + 48)
    let nz : BitVec 64 := if (0#64).toNat < ((w0 ||| w1 ||| w2) ||| w3).toNat then 1#64 else 0#64
    let c0 : BitVec 64 := BitVec.ofNat 64 3 - nz
    let nw4 := w4 ^^^ signExtend12 (BitVec.ofInt 12 (-1))
    let nw5 := w5 ^^^ signExtend12 (BitVec.ofInt 12 (-1))
    let nw6 := w6 ^^^ signExtend12 (BitVec.ofInt 12 (-1))
    let t4 := nw4 + c0
    let c1 : BitVec 64 := if t4.toNat < nw4.toNat then 1#64 else 0#64
    let t5 := nw5 + c1
    let c2 : BitVec 64 := if t5.toNat < nw5.toNat then 1#64 else 0#64
    let t6 := nw6 + c2
    let r0 := (t4 >>> (2 : BitVec 6).toNat) ||| (t5 <<< (62 : BitVec 6).toNat)
    let r1 := (t5 >>> (2 : BitVec 6).toNat) ||| (t6 <<< (62 : BitVec 6).toNat)
    toInt128 r0 r1 = (-(getS s src 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258 := by
  intro w0 w1 w2 w3 w4 w5 w6 nz c0 nw4 nw5 nw6 t4 c1 t5 c2 t6 r0 r1
  set x_lo : Nat := getU s src 4
  set x_hi : Int := (w4.toNat : Int) + (w5.toNat : Int) * (2 : Int) ^ 64 + w6.toInt * (2 : Int) ^ 128
  have hMU_eq : getS s src 7 = (x_lo : Int) + x_hi * (2 : Int) ^ 256 := getS_split7_4 s src
  have hxlo_lt : x_lo < 2 ^ 256 := getU_lt s src 4
  -- `x_lo = 0 ↔ ((w0 ||| w1 ||| w2) ||| w3) = 0#64`
  have hxlo_zero_iff : x_lo = 0 ↔ ((w0 ||| w1 ||| w2) ||| w3) = 0#64 := by
    rw [bv64_or_eq_zero_iff, bv64_or_eq_zero_iff, bv64_or_eq_zero_iff]
    constructor
    · intro h0
      have hw := (getU_eq_zero_iff s src 4).mp h0
      dsimp only [w0, w1, w2, w3]
      exact ⟨⟨⟨by simpa only [Nat.mul_zero] using hw 0 (by decide),
               by simpa only [Nat.mul_one] using hw 1 (by decide)⟩,
               by simpa only [show 8 * 2 = 16 by decide] using hw 2 (by decide)⟩,
               by simpa only [show 8 * 3 = 24 by decide] using hw 3 (by decide)⟩
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      dsimp only [w0, w1, w2, w3] at h0 h1 h2 h3
      refine (getU_eq_zero_iff s src 4).mpr fun j hj => ?_
      interval_cases j
      · simpa only [Nat.mul_zero] using h0
      · simpa only [Nat.mul_one] using h1
      · simpa only [show 8 * 2 = 16 by decide] using h2
      · simpa only [show 8 * 3 = 24 by decide] using h3
  set nzN : Nat := if x_lo = 0 then 0 else 1
  have hnz_eq : nz = BitVec.ofNat 64 nzN := by
    dsimp only [nz, nzN]
    by_cases h0 : x_lo = 0
    · rw [if_pos h0, hxlo_zero_iff.mp h0, if_neg (by decide)]
    · have hne : ((w0 ||| w1 ||| w2) ||| w3) ≠ 0#64 := fun h => h0 (hxlo_zero_iff.mpr h)
      have hpos : (0#64).toNat < ((w0 ||| w1 ||| w2) ||| w3).toNat := by
        rw [show (0#64).toNat = 0 from rfl]; by_contra hle
        apply hne; apply BitVec.eq_of_toNat_eq; rw [show (0#64).toNat = 0 from rfl]; omega
      rw [if_neg h0, if_pos hpos]
  have hc0_toNat : c0.toNat = 3 - nzN := by
    dsimp only [c0]; rw [hnz_eq]; dsimp only [nzN]; split_ifs <;> decide
  -- Bounds on `x_hi` and `w6.toInt`:
  have h256_pos : (0 : Int) < (2 : Int) ^ 256 := pow_pos (by decide) 256
  have h384_eq : (2 : Int) ^ 384 = (2 : Int) ^ 128 * (2 : Int) ^ 256 := by rw [← pow_add]
  have hxhi_lo : -(2 ^ 128 : Int) - 1 ≤ x_hi := by
    have h2 : (x_lo : Int) < (2 : Int) ^ 256 := by exact_mod_cast hxlo_lt
    by_contra hlt; push_neg at hlt
    have hle : x_hi ≤ -(2 ^ 128 : Int) - 2 := by omega
    have hmul : x_hi * (2 : Int) ^ 256 ≤ (-(2 ^ 128 : Int) - 2) * (2 : Int) ^ 256 :=
      mul_le_mul_of_nonneg_right hle h256_pos.le
    rw [sub_mul, neg_mul, ← h384_eq] at hmul
    have hsum : (x_lo : Int) + x_hi * (2 : Int) ^ 256 < -(2 ^ 384 : Int) := by
      calc (x_lo : Int) + x_hi * (2 : Int) ^ 256
          < (2 : Int) ^ 256 + (-(2 ^ 384 : Int) - 2 * (2 : Int) ^ 256) := add_lt_add_of_lt_of_le h2 hmul
        _ = -(2 ^ 384 : Int) - (2 : Int) ^ 256 := by ring
        _ < -(2 ^ 384 : Int) := sub_lt_self _ h256_pos
    rw [hMU_eq] at hMU_lo; exact not_lt_of_ge hMU_lo hsum
  have hxhi_hi : x_hi ≤ (2 ^ 128 : Int) := by
    have h0 : (0 : Int) ≤ (x_lo : Int) := Int.natCast_nonneg _
    by_contra hgt; push_neg at hgt
    have hge : (2 ^ 128 : Int) + 1 ≤ x_hi := by omega
    have hmul : ((2 ^ 128 : Int) + 1) * (2 : Int) ^ 256 ≤ x_hi * (2 : Int) ^ 256 :=
      mul_le_mul_of_nonneg_right hge h256_pos.le
    rw [add_mul, one_mul, ← h384_eq] at hmul
    have hsum : (2 ^ 384 : Int) < (x_lo : Int) + x_hi * (2 : Int) ^ 256 := by
      calc (2 ^ 384 : Int) < (2 ^ 384 : Int) + (2 : Int) ^ 256 := lt_add_of_pos_right _ h256_pos
        _ = 0 + ((2 ^ 384 : Int) + (2 : Int) ^ 256) := (zero_add _).symm
        _ ≤ (x_lo : Int) + x_hi * (2 : Int) ^ 256 := add_le_add h0 hmul
    rw [hMU_eq] at hMU_hi; exact not_lt_of_ge hMU_hi hsum
  have hw4_lt := w4.isLt; have hw5_lt := w5.isLt
  have hw6_b : -2 ≤ w6.toInt ∧ w6.toInt ≤ 1 := by
    have h128_pos : (0 : Int) < (2 : Int) ^ 128 := pow_pos (by decide) 128
    have h128_gt4 : (4 : Int) < (2 : Int) ^ 128 := by norm_num
    have h128 : (2 : Int) ^ 128 = (2 : Int) ^ 64 * (2 : Int) ^ 64 := by rw [← pow_add]
    have hlo45 : (0 : Int) ≤ (w4.toNat : Int) + (w5.toNat : Int) * (2 : Int) ^ 64 := by positivity
    have hhi45 : (w4.toNat : Int) + (w5.toNat : Int) * (2 : Int) ^ 64 < (2 : Int) ^ 128 := by
      have h4 : (w4.toNat : Int) < (2 : Int) ^ 64 := by exact_mod_cast hw4_lt
      have h5lt : (w5.toNat : Int) < (2 : Int) ^ 64 := by exact_mod_cast hw5_lt
      have h5 : (w5.toNat : Int) ≤ (2 : Int) ^ 64 - 1 := by omega
      calc (w4.toNat : Int) + (w5.toNat : Int) * (2 : Int) ^ 64
          < (2 : Int) ^ 64 + ((2 : Int) ^ 64 - 1) * (2 : Int) ^ 64 :=
            add_lt_add_of_lt_of_le h4 (mul_le_mul_of_nonneg_right h5 (by positivity))
        _ = (2 : Int) ^ 128 := by rw [h128]; ring
    dsimp only [x_hi] at hxhi_lo hxhi_hi
    constructor
    · by_contra hlt; push_neg at hlt
      have hle : w6.toInt ≤ -3 := by omega
      have hmul : w6.toInt * (2 : Int) ^ 128 ≤ -3 * (2 : Int) ^ 128 := mul_le_mul_of_nonneg_right hle h128_pos.le
      have hsum : (w4.toNat : Int) + (w5.toNat : Int) * (2 : Int) ^ 64 + w6.toInt * (2 : Int) ^ 128 < -(2 ^ 128 : Int) - 1 := by
        calc _ < (2 : Int) ^ 128 + -3 * (2 : Int) ^ 128 := add_lt_add_of_lt_of_le hhi45 hmul
          _ = -(2 ^ 128 : Int) - (2 : Int) ^ 128 := by ring
          _ < -(2 ^ 128 : Int) - 1 := by linarith only [h128_gt4]
      exact not_lt_of_ge hxhi_lo hsum
    · by_contra hgt; push_neg at hgt
      have hge : 2 ≤ w6.toInt := by omega
      have hmul : 2 * (2 : Int) ^ 128 ≤ w6.toInt * (2 : Int) ^ 128 := mul_le_mul_of_nonneg_right hge h128_pos.le
      have hsum : (2 ^ 128 : Int) < (w4.toNat : Int) + (w5.toNat : Int) * (2 : Int) ^ 64 + w6.toInt * (2 : Int) ^ 128 := by
        calc (2 ^ 128 : Int) < 2 * (2 : Int) ^ 128 := by linarith only [h128_pos]
          _ = 0 + 2 * (2 : Int) ^ 128 := (zero_add _).symm
          _ ≤ _ := add_le_add hlo45 hmul
      exact not_lt_of_ge hxhi_hi hsum
  -- Compute exact 192-bit sum `V = t4 + t5 * 2^64 + t6.toInt * 2^128 = -x_hi - nzN + 2`:
  have hnw4 := bv64_not_toNat w4
  have hnw5 := bv64_not_toNat w5
  have hnw6 := bv64_not_toInt w6
  have ha4 := add_carry_eq nw4 c0
  have hc1_nat : c1.toNat = if t4.toNat < nw4.toNat then 1 else 0 := by
    dsimp only [c1]; split_ifs <;> decide
  have ha5 := add_carry_eq nw5 c1
  have hc2_nat : c2.toNat = if t5.toNat < nw5.toNat then 1 else 0 := by
    dsimp only [c2]; split_ifs <;> decide
  have ht6_int : t6.toInt = nw6.toInt + (c2.toNat : Int) :=
    bv64_add_small_toInt (by rw [hnw6]; omega) (by rw [hc2_nat]; split_ifs <;> omega)
  set V : Int := (t4.toNat : Int) + (t5.toNat : Int) * (2 : Int) ^ 64 + t6.toInt * (2 : Int) ^ 128
  have hV_eq : V = -x_hi - (nzN : Int) + 2 := by
    have h1 : (t4.toNat : Int) + (c1.toNat : Int) * (2 : Int) ^ 64 = (nw4.toNat : Int) + (c0.toNat : Int) := by
      rw [hc1_nat]; exact_mod_cast ha4
    have h2 : (t5.toNat : Int) + (c2.toNat : Int) * (2 : Int) ^ 64 = (nw5.toNat : Int) + (c1.toNat : Int) := by
      rw [hc2_nat]; exact_mod_cast ha5
    have h3 : (nw4.toNat : Int) = (2 : Int) ^ 64 - 1 - (w4.toNat : Int) := by rw [hnw4]; omega
    have h4 : (nw5.toNat : Int) = (2 : Int) ^ 64 - 1 - (w5.toNat : Int) := by rw [hnw5]; omega
    have h5 : (c0.toNat : Int) = 3 - (nzN : Int) := by
      have : nzN ≤ 1 := by dsimp only [nzN]; split_ifs <;> omega
      omega
    have h128 : (2 : Int) ^ 128 = (2 : Int) ^ 64 * (2 : Int) ^ 64 := by rw [← pow_add]
    dsimp only [V, x_hi]
    rw [ht6_int, hnw6, h128]; linarith only [h1, h2, h3, h4, h5]
  -- Connect `(-(getS s src 7) + 2^257) / 2^258` to `V / 4`:
  have hdiv_eq : (-(getS s src 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258 = V / 4 := by
    rw [hMU_eq, hV_eq]
    by_cases h0 : x_lo = 0
    · have hnz0 : (nzN : Int) = 0 := by dsimp only [nzN]; rw [if_pos h0]; rfl
      rw [h0, Int.natCast_zero, zero_add, hnz0, sub_zero]
      have h := mKlein_top3_eq 0 (-x_hi) le_rfl (by positivity)
      rw [zero_add, neg_mul] at h; exact h
    · have hnz1 : (nzN : Int) = 1 := by dsimp only [nzN]; rw [if_neg h0]; rfl
      rw [hnz1]
      have hrew : -((x_lo : Int) + x_hi * (2 : Int) ^ 256) =
          ((2 : Int) ^ 256 - (x_lo : Int)) + (-x_hi - 1) * (2 : Int) ^ 256 := by ring
      rw [hrew]
      have hlo0 : 0 ≤ (2 : Int) ^ 256 - (x_lo : Int) := by
        have : (x_lo : Int) < (2 : Int) ^ 256 := by exact_mod_cast hxlo_lt
        omega
      have hlo1 : (2 : Int) ^ 256 - (x_lo : Int) < (2 : Int) ^ 256 := by
        have : (0 : Int) < (x_lo : Int) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
        omega
      rw [mKlein_top3_eq _ _ hlo0 hlo1]
  -- Now prove `toInt128 r0 r1 = V / 4`!
  rw [hdiv_eq]
  have ht6_b : -2 ≤ t6.toInt ∧ t6.toInt ≤ 1 := by
    have hV_b : -(2 ^ 128 : Int) - 1 ≤ V ∧ V ≤ (2 ^ 128 : Int) + 3 := by
      have : (0 : Int) ≤ (nzN : Int) ∧ (nzN : Int) ≤ 1 := by dsimp only [nzN]; split_ifs <;> omega
      rw [hV_eq]; omega
    have h45_nn : (0 : Int) ≤ (t4.toNat : Int) + (t5.toNat : Int) * (2 : Int) ^ 64 := by positivity
    have h45_lt : (t4.toNat : Int) + (t5.toNat : Int) * (2 : Int) ^ 64 < (2 : Int) ^ 128 := by
      have h4 : (t4.toNat : Int) < (2 : Int) ^ 64 := by exact_mod_cast t4.isLt
      have h5lt : (t5.toNat : Int) < (2 : Int) ^ 64 := by exact_mod_cast t5.isLt
      have h5 : (t5.toNat : Int) ≤ (2 : Int) ^ 64 - 1 := by omega
      have h128 : (2 : Int) ^ 128 = (2 : Int) ^ 64 * (2 : Int) ^ 64 := by rw [← pow_add]
      calc (t4.toNat : Int) + (t5.toNat : Int) * (2 : Int) ^ 64
          < (2 : Int) ^ 64 + ((2 : Int) ^ 64 - 1) * (2 : Int) ^ 64 :=
            add_lt_add_of_lt_of_le h4 (mul_le_mul_of_nonneg_right h5 (by positivity))
        _ = (2 : Int) ^ 128 := by rw [h128]; ring
    have h128_pos : (0 : Int) < (2 : Int) ^ 128 := pow_pos (by decide) 128
    have h128_gt4 : (4 : Int) < (2 : Int) ^ 128 := by norm_num
    dsimp only [V] at hV_b
    constructor
    · by_contra hlt; push_neg at hlt
      have hle : t6.toInt ≤ -3 := by omega
      have hmul : t6.toInt * (2 : Int) ^ 128 ≤ -3 * (2 : Int) ^ 128 := mul_le_mul_of_nonneg_right hle h128_pos.le
      have hsum : (t4.toNat : Int) + (t5.toNat : Int) * (2 : Int) ^ 64 + t6.toInt * (2 : Int) ^ 128 < -(2 ^ 128 : Int) - 1 := by
        calc _ < (2 : Int) ^ 128 + -3 * (2 : Int) ^ 128 := add_lt_add_of_lt_of_le h45_lt hmul
          _ = -(2 ^ 128 : Int) - (2 : Int) ^ 128 := by ring
          _ < -(2 ^ 128 : Int) - 1 := by linarith only [h128_gt4]
      exact not_lt_of_ge hV_b.1 hsum
    · by_contra hgt; push_neg at hgt
      have hge : 2 ≤ t6.toInt := by omega
      have hmul : 2 * (2 : Int) ^ 128 ≤ t6.toInt * (2 : Int) ^ 128 := mul_le_mul_of_nonneg_right hge h128_pos.le
      have hsum : (2 ^ 128 : Int) + 3 < (t4.toNat : Int) + (t5.toNat : Int) * (2 : Int) ^ 64 + t6.toInt * (2 : Int) ^ 128 := by
        calc (2 ^ 128 : Int) + 3 < 2 * (2 : Int) ^ 128 := by linarith only [h128_gt4]
          _ = 0 + 2 * (2 : Int) ^ 128 := (zero_add _).symm
          _ ≤ _ := add_le_add h45_nn hmul
      exact not_lt_of_ge hV_b.2 hsum
  exact toInt128_shr2_eq (t4 := t4) (t5 := t5) (t6 := t6) ht6_b

/-- Exact 128-bit leaf formula for `MU_BABAI`: add `1` to `(w5, w6)` and shift right `1`! -/
theorem muBabai_leaf_exact {s : State} {src : Nat}
    (hMU_lo : -(2 ^ 384 : Int) ≤ getS s src 7) (hMU_hi : getS s src 7 < (2 ^ 384 : Int) - (2 ^ 320 : Int)) :
    let w5 := rdW s (src + 40)
    let w6 := rdW s (src + 48)
    let t5 := w5 + signExtend12 (1 : BitVec 12)
    let c : BitVec 64 := if t5.toNat < w5.toNat then 1#64 else 0#64
    let t6 := w6 + c
    let res := (t5 >>> (1 : BitVec 6).toNat) ||| (t6 <<< (63 : BitVec 6).toNat)
    res.toInt = (getS s src 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 := by
  intro w5 w6 t5 c t6 res
  set x_lo : Nat := getU s src 5
  set x_hi : Int := (w5.toNat : Int) + w6.toInt * (2 : Int) ^ 64
  have hMU_eq : getS s src 7 = (x_lo : Int) + x_hi * (2 : Int) ^ 320 := getS_split7_5 s src
  have hxlo_lt : x_lo < 2 ^ 320 := getU_lt s src 5
  have h320_pos : (0 : Int) < (2 : Int) ^ 320 := pow_pos (by decide) 320
  have h384_eq : (2 : Int) ^ 384 = (2 : Int) ^ 64 * (2 : Int) ^ 320 := by rw [← pow_add]
  have hxhi_lo : -(2 ^ 64 : Int) - 1 ≤ x_hi := by
    have h2 : (x_lo : Int) < (2 : Int) ^ 320 := by exact_mod_cast hxlo_lt
    by_contra hlt; push_neg at hlt
    have hle : x_hi ≤ -(2 ^ 64 : Int) - 2 := by omega
    have hmul : x_hi * (2 : Int) ^ 320 ≤ (-(2 ^ 64 : Int) - 2) * (2 : Int) ^ 320 :=
      mul_le_mul_of_nonneg_right hle h320_pos.le
    rw [sub_mul, neg_mul, ← h384_eq] at hmul
    have hsum : (x_lo : Int) + x_hi * (2 : Int) ^ 320 < -(2 ^ 384 : Int) := by
      calc (x_lo : Int) + x_hi * (2 : Int) ^ 320
          < (2 : Int) ^ 320 + (-(2 ^ 384 : Int) - 2 * (2 : Int) ^ 320) := add_lt_add_of_lt_of_le h2 hmul
        _ = -(2 ^ 384 : Int) - (2 : Int) ^ 320 := by ring
        _ < -(2 ^ 384 : Int) := sub_lt_self _ h320_pos
    rw [hMU_eq] at hMU_lo; exact not_lt_of_ge hMU_lo hsum
  have hxhi_hi : x_hi ≤ (2 ^ 64 : Int) - 2 := by
    have h0 : (0 : Int) ≤ (x_lo : Int) := Int.natCast_nonneg _
    by_contra hgt; push_neg at hgt
    have hge : (2 ^ 64 : Int) - 1 ≤ x_hi := by omega
    have hmul : ((2 ^ 64 : Int) - 1) * (2 : Int) ^ 320 ≤ x_hi * (2 : Int) ^ 320 :=
      mul_le_mul_of_nonneg_right hge h320_pos.le
    rw [sub_mul, one_mul, ← h384_eq] at hmul
    have hsum : (2 ^ 384 : Int) - (2 ^ 320 : Int) ≤ (x_lo : Int) + x_hi * (2 : Int) ^ 320 := by
      calc (2 ^ 384 : Int) - (2 ^ 320 : Int)
          = 0 + ((2 ^ 384 : Int) - (2 ^ 320 : Int)) := (zero_add _).symm
        _ ≤ (x_lo : Int) + x_hi * (2 : Int) ^ 320 := add_le_add h0 hmul
    rw [hMU_eq] at hMU_hi; exact not_lt_of_ge hsum hMU_hi
  have hw5_lt := w5.isLt
  have hw6_b : -2 ≤ w6.toInt ∧ w6.toInt ≤ 0 := by
    have hw5i : (w5.toNat : Int) < (2 : Int) ^ 64 := by exact_mod_cast hw5_lt
    dsimp only [x_hi] at hxhi_lo hxhi_hi
    clear hMU_lo hMU_hi hMU_eq hxlo_lt h320_pos h384_eq
    constructor <;> omega
  have ht5_eq : t5 = w5 + 1#64 := by dsimp only [t5]; rw [show signExtend12 (1 : BitVec 12) = 1#64 by decide]
  have ha5 := add_carry_eq w5 1#64
  have hc_nat : c.toNat = if t5.toNat < w5.toNat then 1 else 0 := by
    dsimp only [c]; split_ifs <;> decide
  have ht6_int : t6.toInt = w6.toInt + (c.toNat : Int) :=
    bv64_add_small_toInt ⟨hw6_b.1, le_trans hw6_b.2 (by decide)⟩ (by rw [hc_nat]; split_ifs <;> decide)
  set V : Int := (t5.toNat : Int) + t6.toInt * (2 : Int) ^ 64
  have hV_eq : V = x_hi + 1 := by
    have h1 : (t5.toNat : Int) + (c.toNat : Int) * (2 : Int) ^ 64 = (w5.toNat : Int) + 1 := by
      rw [hc_nat, ht5_eq]; exact_mod_cast ha5
    dsimp only [V, x_hi]; rw [ht6_int]; linarith only [h1]
  have hdiv : (getS s src 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 = V / 2 := by
    rw [hMU_eq, hV_eq]
    exact muBabai_top2_eq (x_lo : Int) x_hi (Int.natCast_nonneg _) (by exact_mod_cast hxlo_lt)
  rw [hdiv]
  have ht6_b : t6.toInt = -1 ∨ t6.toInt = 0 := by
    have ht5_lt : (t5.toNat : Int) < (2 : Int) ^ 64 := by exact_mod_cast t5.isLt
    have hV_b : -(2 ^ 64 : Int) ≤ V ∧ V ≤ (2 ^ 64 : Int) - 1 := by
      rw [hV_eq]; exact ⟨by linarith only [hxhi_lo], by linarith only [hxhi_hi]⟩
    dsimp only [V] at hV_b
    clear hMU_lo hMU_hi hMU_eq hxlo_lt h320_pos h384_eq hdiv hV_eq ha5
    omega
  exact toInt64_shr1_eq (t5 := t5) (t6 := t6) ht6_b

-- =====================================================================
-- Section 2: `fpExportMKleinCode` (`50` instrs, pure leaf)
-- =====================================================================

/-- Pure-leaf relocatable RV64IM exporter for negated `P = 126` `M_Klein` (`50` instrs).
Args: `x10 = sb`, `x11 = m` (`1 ≤ m ≤ 65`), `x1 = pcAt ret`.
Writes ONLY `[sb + OFF_M_KLEIN, sb + OFF_M_KLEIN + 16 * kleinTriWords m)`, preserves ALL `IsCalleeSaved`. -/
def fpExportMKleinCode : List Instruction :=
  [ .base (.LUI  .x12 (BitVec.ofNat 20 0x440))          -- 0:  0x440000
  , .base (.ADD  .x12 .x10 .x12)                         -- 1:  dstPtr = sb + OFF_M_KLEIN
  , .base (.LUI  .x13 (BitVec.ofNat 20 0x59))            -- 2:  0x59000
  , .base (.ADD  .x13 .x10 .x13)                         -- 3:  muBase = sb + OFF_MU
  , .base (.ADDI .x14 .x11 (BitVec.ofInt 12 (-1)))       -- 4:  j = m - 1
  -- outer loop [5..7]
  , .base (.BEQ  .x14 .x0  (relBranchOff 5 49))          -- 5:  if j == 0 goto 49 (ret)
  , .base (.ADDI .x14 .x14 (BitVec.ofInt 12 (-1)))       -- 6:  j -= 1  (j = m-2 .. 0)
  , .base (.ADDI .x15 .x14 (1 : BitVec 12))              -- 7:  i = j + 1
  -- inner loop [8..47]: srcPtr = muTriAddr sb i j
  , .base (.ADDI .x5  .x15 (BitVec.ofInt 12 (-1)))       -- 8:  i - 1
  , .base (.MUL  .x5  .x15 .x5)                          -- 9:  i * (i - 1)
  , .base (.SRLI .x5  .x5  (1 : BitVec 6))               -- 10: i * (i - 1) / 2
  , .base (.ADD  .x5  .x5  .x14)                         -- 11: idx = i*(i-1)/2 + j
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))               -- 12: 8 * idx
  , .base (.SUB  .x5  .x6  .x5)                          -- 13: 7 * idx
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))               -- 14: 56 * idx
  , .base (.ADD  .x5  .x13 .x5)                          -- 15: srcPtr = muTriAddr sb i j
  -- low 4 limbs nonzero check [16..25]
  , .base (.LD   .x6  .x5  (0  : BitVec 12))             -- 16: w0
  , .base (.LD   .x7  .x5  (8  : BitVec 12))             -- 17: w1
  , .base (.OR   .x6  .x6  .x7)                          -- 18: w0 | w1
  , .base (.LD   .x7  .x5  (16 : BitVec 12))             -- 19: w2
  , .base (.OR   .x6  .x6  .x7)                          -- 20: w0 | w1 | w2
  , .base (.LD   .x7  .x5  (24 : BitVec 12))             -- 21: w3
  , .base (.OR   .x6  .x6  .x7)                          -- 22: low_or
  , .base (.SLTU .x6  .x0  .x6)                          -- 23: nz = (0 <u low_or)
  , .base (.ADDI .x7  .x0  (3  : BitVec 12))             -- 24: 3
  , .base (.SUB  .x6  .x7  .x6)                          -- 25: c0 = 3 - nz
  -- top 3 limbs invert + add c0 + shift right 2 [26..42]
  , .base (.LD   .x7  .x5  (32 : BitVec 12))             -- 26: w4
  , .base (.XORI .x7  .x7  (BitVec.ofInt 12 (-1)))       -- 27: nw4
  , .base (.LD   .x16 .x5  (40 : BitVec 12))             -- 28: w5
  , .base (.XORI .x16 .x16 (BitVec.ofInt 12 (-1)))       -- 29: nw5
  , .base (.LD   .x17 .x5  (48 : BitVec 12))             -- 30: w6
  , .base (.XORI .x17 .x17 (BitVec.ofInt 12 (-1)))       -- 31: nw6
  , .base (.ADD  .x28 .x7  .x6)                          -- 32: t4 = nw4 + c0
  , .base (.SLTU .x29 .x28 .x7)                          -- 33: c1
  , .base (.ADD  .x30 .x16 .x29)                         -- 34: t5 = nw5 + c1
  , .base (.SLTU .x29 .x30 .x16)                         -- 35: c2
  , .base (.ADD  .x31 .x17 .x29)                         -- 36: t6 = nw6 + c2
  , .base (.SRLI .x6  .x28 (2  : BitVec 6))              -- 37: t4 >>> 2
  , .base (.SLLI .x7  .x30 (62 : BitVec 6))              -- 38: t5 <<< 62
  , .base (.OR   .x6  .x6  .x7)                          -- 39: r0
  , .base (.SRLI .x7  .x30 (2  : BitVec 6))              -- 40: t5 >>> 2
  , .base (.SLLI .x16 .x31 (62 : BitVec 6))              -- 41: t6 <<< 62
  , .base (.OR   .x7  .x7  .x16)                         -- 42: r1
  -- store & advance [43..49]
  , .base (.SD   .x12 .x6  (0  : BitVec 12))             -- 43: dstPtr[0] = r0
  , .base (.SD   .x12 .x7  (8  : BitVec 12))             -- 44: dstPtr[1] = r1
  , .base (.ADDI .x12 .x12 (16 : BitVec 12))             -- 45: dstPtr += 16
  , .base (.ADDI .x15 .x15 (1  : BitVec 12))             -- 46: i += 1
  , .base (.BLTU .x15 .x11 (relBranchOff 47 8))          -- 47: if i < m goto 8
  , .base (.JAL  .x0  (relJalOff 48 5))                  -- 48: goto 5
  , .base (.JALR .x0  .x1  (0  : BitVec 12))             -- 49: ret
  ]

theorem fpExportMKleinCode_length : fpExportMKleinCode.length = 50 := rfl
theorem fpExportMKleinCode_encodable : fpExportMKleinCode.all isEncodable = true := by decide

/-- Chunk 1 of `fpExportMKleinCode` inner loop (`[8..25]`, 18 instrs): compute `srcPtr = muTriAddr sb i j` and `c0`. -/
private theorem mKlein_inner_chunk1 {regions : MemoryRegions} {image : Image}
    {base sb m j i : Nat} {s : State}
    (hslice : SliceAt image base fpExportMKleinCode)
    (mem : Step0Mem regions image sb)
    (hm : m ≤ 65) (hji : j < i) (hi : i < m)
    (hpc : s.pc = pcAt (base + 8))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (sb + OFF_MU))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 j)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 i) :
    let src := muTriAddr sb i j
    let nz : BitVec 64 := if (0#64).toNat <
        (((rdW s (src + 0) ||| rdW s (src + 8)) ||| rdW s (src + 16)) ||| rdW s (src + 24)).toNat
      then 1#64 else 0#64
    ∃ s1 : State, GuardedRunsLe regions image s s1 19 19 ∧
      s1.pc = pcAt (base + 26) ∧ s1.mem = s.mem ∧
      s1.getReg .x5 = BitVec.ofNat 64 src ∧
      s1.getReg .x6 = BitVec.ofNat 64 3 - nz ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s1.getReg r = s.getReg r) := by
  have hmu_buf := (mem.muTri_ok (i := i) (j := j) (by omega) hji).toRead
  have hsrc_lt := hmu_buf.lt_pow64
  have hsb_lt := mem.hsb_lt
  obtain ⟨t1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨t3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨t4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨t5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨t6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨t7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨t8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc7) hpc7 (by decide)
  have h5_t8 : t8.getReg .x5 = BitVec.ofNat 64 (muTriAddr sb i j) := by
    have h1 : t1.getReg .x5 = BitVec.ofNat 64 (i - 1) := by
      rw [hx5_1, hx15, show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) by decide, bv64_add]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i - 1 < 2 ^ 64)]
      have : i + (2 ^ 64 - 1) = (i - 1) + 1 * 2 ^ 64 := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmul_lt : i * (i - 1) < 2 ^ 64 := by
      have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
    have h2 : t2.getReg .x5 = BitVec.ofNat 64 (i * (i - 1)) := by
      rw [hx5_2, hr1 .x15 (by decide), hx15, h1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          Nat.mod_eq_of_lt hmul_lt, bv64_toNat_eq hmul_lt]
    have h3 : t3.getReg .x5 = BitVec.ofNat 64 (i * (i - 1) / 2) := by
      rw [hx5_3, h2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hmul_lt, show (1 : BitVec 6).toNat = 1 from rfl,
          Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
    set idx := i * (i - 1) / 2 + j
    have hidx_lt : idx < 2080 := by
      have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
    have h4 : t4.getReg .x5 = BitVec.ofNat 64 idx := by
      rw [hx5_4, h3, hr3 .x14 (by decide), hr2 .x14 (by decide), hr1 .x14 (by decide), hx14, bv64_add]
    have h5 : t5.getReg .x6 = BitVec.ofNat 64 (8 * idx) := by
      rw [hx6_5, h4]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), show (3 : BitVec 6).toNat = 3 from rfl,
          Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega), Nat.mul_comm]
    have h6 : t6.getReg .x5 = BitVec.ofNat 64 (7 * idx) := by
      rw [hx5_6, h5, hr5 .x5 (by decide), h4]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega : idx < 2 ^ 64), bv64_toNat_eq (by omega : 8 * idx < 2 ^ 64),
          bv64_toNat_eq (by omega : 7 * idx < 2 ^ 64)]; omega
    have h7 : t7.getReg .x5 = BitVec.ofNat 64 (56 * idx) := by
      rw [hx5_7, h6]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), show (3 : BitVec 6).toNat = 3 from rfl,
          Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]; omega
    rw [hx5_8, hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hr4 .x13 (by decide),
        hr3 .x13 (by decide), hr2 .x13 (by decide), hr1 .x13 (by decide), hx13, h7, bv64_add]
  have hmt8 : t8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have haddr : ∀ k < 4, BitVec.ofNat 64 (muTriAddr sb i j) + signExtend12 (BitVec.ofNat 12 (8 * k)) =
      BitVec.ofNat 64 (muTriAddr sb i j + 8 * k) := fun k hk => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * k)) = BitVec.ofNat 64 (8 * k) := by
      interval_cases k <;> decide
    rw [hse, bv64_add]
  obtain ⟨u1, ru1, hpcu1, hmu1, hx6_u1, hru1⟩ := step_ld_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hslice (k := 16) (by decide) hpc8) hpc8 hmu_buf (by decide) (by rw [h5_t8]; exact haddr 0 (by decide)) (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx7_u2, hru2⟩ := step_ld_buf_ex (regions := regions) (i := 1)
    (fetch_of_slice hslice (k := 17) (by decide) hpcu1) hpcu1 hmu_buf (by decide) (by rw [hru1 .x5 (by decide), h5_t8]; exact haddr 1 (by decide)) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx6_u3, hru3⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpcu2) hpcu2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx7_u4, hru4⟩ := step_ld_buf_ex (regions := regions) (i := 2)
    (fetch_of_slice hslice (k := 19) (by decide) hpcu3) hpcu3 hmu_buf (by decide)
    (by rw [hru3 .x5 (by decide), hru2 .x5 (by decide), hru1 .x5 (by decide), h5_t8]; exact haddr 2 (by decide)) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx6_u5, hru5⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpcu4) hpcu4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx7_u6, hru6⟩ := step_ld_buf_ex (regions := regions) (i := 3)
    (fetch_of_slice hslice (k := 21) (by decide) hpcu5) hpcu5 hmu_buf (by decide)
    (by rw [hru5 .x5 (by decide), hru4 .x5 (by decide), hru3 .x5 (by decide), hru2 .x5 (by decide), hru1 .x5 (by decide), h5_t8]; exact haddr 3 (by decide)) (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx6_u7, hru7⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpcu6) hpcu6 (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx6_u8, hru8⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpcu7) hpcu7 (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx7_u9, hru9⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpcu8) hpcu8 (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx6_u10, hru10⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpcu9) hpcu9 (by decide)
  have hmu10_s : u10.mem = s.mem :=
    hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans (hmu1.trans hmt8)))))))))
  have h5_u10 : u10.getReg .x5 = BitVec.ofNat 64 (muTriAddr sb i j) :=
    (hru10 .x5 (by decide)).trans ((hru9 .x5 (by decide)).trans ((hru8 .x5 (by decide)).trans
      ((hru7 .x5 (by decide)).trans ((hru6 .x5 (by decide)).trans ((hru5 .x5 (by decide)).trans
        ((hru4 .x5 (by decide)).trans ((hru3 .x5 (by decide)).trans ((hru2 .x5 (by decide)).trans
          ((hru1 .x5 (by decide)).trans h5_t8)))))))))
  have h6_u10 : u10.getReg .x6 = BitVec.ofNat 64 3 -
      (if (0#64).toNat < (((rdW s (muTriAddr sb i j + 0) ||| rdW s (muTriAddr sb i j + 8)) |||
        rdW s (muTriAddr sb i j + 16)) ||| rdW s (muTriAddr sb i j + 24)).toNat then 1#64 else 0#64) := by
    have hrw : ∀ a, rdW t8 a = rdW s a := fun a => by unfold rdW MachineState.getMem; rw [hmt8]
    have hrw1 : ∀ a, rdW u1 a = rdW s a := fun a => by unfold rdW MachineState.getMem; rw [hmu1, hmt8]
    have hrw3 : ∀ a, rdW u3 a = rdW s a := fun a => by unfold rdW MachineState.getMem; rw [hmu3, hmu2, hmu1, hmt8]
    have hrw5 : ∀ a, rdW u5 a = rdW s a := fun a => by unfold rdW MachineState.getMem; rw [hmu5, hmu4, hmu3, hmu2, hmu1, hmt8]
    rw [hx6_u10, hx7_u9, show signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 by decide,
        hru9 .x6 (by decide), hx6_u8, getReg_x0, hx6_u7, hru6 .x6 (by decide), hx6_u5,
        hru4 .x6 (by decide), hx6_u3, hru2 .x6 (by decide), hx6_u1, hx7_u2, hx7_u4, hx7_u6,
        hrw, hrw1, hrw3, hrw5]
    simp only [BitVec.ult_iff_toNat_lt]
  have rA := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)
  have rB := (((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10)
  exact ⟨u10, (GuardedRunsLe.of_exact (rA.thenDo rB)).mono (by omega) (by omega), hpcu10, hmu10_s, h5_u10, h6_u10,
    fun r h5 h6 h7 => (hru10 r h6).trans ((hru9 r h7).trans ((hru8 r h6).trans ((hru7 r h6).trans
      ((hru6 r h7).trans ((hru5 r h6).trans ((hru4 r h7).trans ((hru3 r h6).trans ((hru2 r h7).trans
        ((hru1 r h6).trans ((hr8 r h5).trans ((hr7 r h5).trans ((hr6 r h5).trans ((hr5 r h6).trans
          ((hr4 r h5).trans ((hr3 r h5).trans ((hr2 r h5).trans (hr1 r h5)))))))))))))))))⟩

/-- Chunk 2 of `fpExportMKleinCode` inner loop (`[26..42]`, 17 instrs): invert top 3 limbs, add `c0`, shift right `2`. -/
private theorem mKlein_inner_chunk2 {regions : MemoryRegions} {image : Image}
    {base sb m j i : Nat} {s : State}
    (hslice : SliceAt image base fpExportMKleinCode)
    (mem : Step0Mem regions image sb)
    (hm : m ≤ 65) (hji : j < i) (hi : i < m)
    (hMU_lo : -(2 ^ 384 : Int) ≤ getS s (muTriAddr sb i j) 7)
    (hMU_hi : getS s (muTriAddr sb i j) 7 ≤ (2 ^ 384 : Int))
    (hpc : s.pc = pcAt (base + 26))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (muTriAddr sb i j))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 3 -
      (if (0#64).toNat < (((rdW s (muTriAddr sb i j + 0) ||| rdW s (muTriAddr sb i j + 8)) |||
        rdW s (muTriAddr sb i j + 16)) ||| rdW s (muTriAddr sb i j + 24)).toNat then 1#64 else 0#64)) :
    ∃ s1 : State, GuardedRunsLe regions image s s1 17 17 ∧
      s1.pc = pcAt (base + 43) ∧ s1.mem = s.mem ∧
      toInt128 (s1.getReg .x6) (s1.getReg .x7) = (-(getS s (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258 ∧
      (∀ r, IsCalleeSaved r → s1.getReg r = s.getReg r) ∧
      s1.getReg .x10 = s.getReg .x10 ∧ s1.getReg .x11 = s.getReg .x11 ∧
      s1.getReg .x12 = s.getReg .x12 ∧ s1.getReg .x13 = s.getReg .x13 ∧
      s1.getReg .x14 = s.getReg .x14 ∧ s1.getReg .x15 = s.getReg .x15 := by
  have hmu_buf := (mem.muTri_ok (i := i) (j := j) (by omega) hji).toRead
  have ha4 : s.getReg .x5 + signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 (muTriAddr sb i j + 8 * 4) := by
    rw [hx5, show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add]
  obtain ⟨v1, rv1, hpc1, hm1, hx7_1, hr1⟩ := step_ld_buf_ex (regions := regions) (i := 4)
    (fetch_of_slice hslice (k := 26) (by decide) hpc) hpc hmu_buf (by decide) ha4 (by decide)
  obtain ⟨v2, rv2, hpc2, hm2, hx7_2, hr2⟩ := step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc1) hpc1 (by decide)
  have ha5 : v2.getReg .x5 + signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 (muTriAddr sb i j + 8 * 5) := by
    rw [hr2 .x5 (by decide), hr1 .x5 (by decide), hx5, show signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 40 by decide, bv64_add]
  obtain ⟨v3, rv3, hpc3, hm3, hx16_3, hr3⟩ := step_ld_buf_ex (regions := regions) (i := 5)
    (fetch_of_slice hslice (k := 28) (by decide) hpc2) hpc2 hmu_buf (by decide) ha5 (by decide)
  obtain ⟨v4, rv4, hpc4, hm4, hx16_4, hr4⟩ := step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc3) hpc3 (by decide)
  have ha6 : v4.getReg .x5 + signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 (muTriAddr sb i j + 8 * 6) := by
    rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5,
        show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add]
  obtain ⟨v5, rv5, hpc5, hm5, hx17_5, hr5⟩ := step_ld_buf_ex (regions := regions) (i := 6)
    (fetch_of_slice hslice (k := 30) (by decide) hpc4) hpc4 hmu_buf (by decide) ha6 (by decide)
  obtain ⟨v6, rv6, hpc6, hm6, hx17_6, hr6⟩ := step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨v7, rv7, hpc7, hm7, hx28_7, hr7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨v8, rv8, hpc8, hm8, hx29_8, hr8⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨v9, rv9, hpc9, hm9, hx30_9, hr9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨v10, rv10, hpc10, hm10, hx29_10, hr10⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨v11, rv11, hpc11, hm11, hx31_11, hr11⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨v12, rv12, hpc12, hm12, hx6_12, hr12⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨v13, rv13, hpc13, hm13, hx7_13, hr13⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨v14, rv14, hpc14, hm14, hx6_14, hr14⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨v15, rv15, hpc15, hm15, hx7_15, hr15⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨v16, rv16, hpc16, hm16, hx16_16, hr16⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpc15) hpc15 (by decide)
  obtain ⟨v17, rv17, hpc17, hm17, hx7_17, hr17⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpc16) hpc16 (by decide)
  have hmv17 : v17.mem = s.mem :=
    hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans
      (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))))))
  have hkeep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x16 → r ≠ .x17 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      v17.getReg r = s.getReg r := fun r h6 h7 h16 h17 h28 h29 h30 h31 =>
    (hr17 r h7).trans ((hr16 r h16).trans ((hr15 r h7).trans ((hr14 r h6).trans ((hr13 r h7).trans
      ((hr12 r h6).trans ((hr11 r h31).trans ((hr10 r h29).trans ((hr9 r h30).trans ((hr8 r h29).trans
        ((hr7 r h28).trans ((hr6 r h17).trans ((hr5 r h17).trans ((hr4 r h16).trans ((hr3 r h16).trans
          ((hr2 r h7).trans (hr1 r h7))))))))))))))))
  have hval : toInt128 (v17.getReg .x6) (v17.getReg .x7) =
      (-(getS s (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258 := by
    have hnw4 : v6.getReg .x7 = rdW s (muTriAddr sb i j + 32) ^^^ signExtend12 (BitVec.ofInt 12 (-1)) := by
      rw [hr6 .x7 (by decide), hr5 .x7 (by decide), hr4 .x7 (by decide), hr3 .x7 (by decide), hx7_2, hx7_1]
    have hnw5 : v6.getReg .x16 = rdW s (muTriAddr sb i j + 40) ^^^ signExtend12 (BitVec.ofInt 12 (-1)) := by
      have : rdW v2 (muTriAddr sb i j + 8 * 5) = rdW s (muTriAddr sb i j + 40) := by
        unfold rdW MachineState.getMem; rw [hm2, hm1]
      rw [hr6 .x16 (by decide), hr5 .x16 (by decide), hx16_4, hx16_3, this]
    have hnw6 : v6.getReg .x17 = rdW s (muTriAddr sb i j + 48) ^^^ signExtend12 (BitVec.ofInt 12 (-1)) := by
      have : rdW v4 (muTriAddr sb i j + 8 * 6) = rdW s (muTriAddr sb i j + 48) := by
        unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]
      rw [hx17_6, hx17_5, this]
    have hc0_v6 : v6.getReg .x6 = s.getReg .x6 :=
      (hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans
        ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans (hr1 .x6 (by decide))))))
    have ht4_v7 : v7.getReg .x28 = v6.getReg .x7 + s.getReg .x6 := by rw [hx28_7, hc0_v6]
    have hc1_v8 : v8.getReg .x29 = if (v6.getReg .x7 + s.getReg .x6).toNat < (v6.getReg .x7).toNat then 1#64 else 0#64 := by
      rw [hx29_8, ht4_v7, hr7 .x7 (by decide)]; simp only [BitVec.ult_iff_toNat_lt]
    have ht5_v9 : v9.getReg .x30 = v6.getReg .x16 + v8.getReg .x29 := by
      rw [hx30_9, hr8 .x16 (by decide), hr7 .x16 (by decide)]
    have hc2_v10 : v10.getReg .x29 = if (v9.getReg .x30).toNat < (v6.getReg .x16).toNat then 1#64 else 0#64 := by
      rw [hx29_10, hr9 .x16 (by decide), hr8 .x16 (by decide), hr7 .x16 (by decide)]; simp only [BitVec.ult_iff_toNat_lt]
    have ht6_v11 : v11.getReg .x31 = v6.getReg .x17 + v10.getReg .x29 := by
      rw [hx31_11, hr10 .x17 (by decide), hr9 .x17 (by decide), hr8 .x17 (by decide), hr7 .x17 (by decide)]
    have hr0_17 : v17.getReg .x6 = ((v7.getReg .x28 >>> (2 : BitVec 6).toNat) ||| (v9.getReg .x30 <<< (62 : BitVec 6).toNat)) := by
      rw [hr17 .x6 (by decide), hr16 .x6 (by decide), hr15 .x6 (by decide), hx6_14,
          hr13 .x6 (by decide), hx6_12, hr11 .x28 (by decide), hr10 .x28 (by decide), hr9 .x28 (by decide), hr8 .x28 (by decide),
          hx7_13, hr12 .x30 (by decide), hr11 .x30 (by decide), hr10 .x30 (by decide)]
    have hr1_17 : v17.getReg .x7 = ((v9.getReg .x30 >>> (2 : BitVec 6).toNat) ||| (v11.getReg .x31 <<< (62 : BitVec 6).toNat)) := by
      rw [hx7_17, hr16 .x7 (by decide), hx7_15, hr14 .x30 (by decide), hr13 .x30 (by decide), hr12 .x30 (by decide),
          hr11 .x30 (by decide), hr10 .x30 (by decide), hx16_16, hr15 .x31 (by decide), hr14 .x31 (by decide),
          hr13 .x31 (by decide), hr12 .x31 (by decide)]
    rw [hr0_17, hr1_17, ht6_v11, hc2_v10, ht5_v9, hc1_v8, ht4_v7, hnw4, hnw5, hnw6, hx6]
    exact mKlein_leaf_exact hMU_lo hMU_hi
  have rtot := ((((((((((((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7).thenDo rv8).thenDo rv9).thenDo rv10).thenDo rv11).thenDo rv12).thenDo rv13).thenDo rv14).thenDo rv15).thenDo rv16).thenDo rv17)
  exact ⟨v17, (GuardedRunsLe.of_exact rtot).mono (by omega) (by omega), hpc17, hmv17, hval,
    fun r hr => hkeep r (expMu_cs_ne hr).2.1 (expMu_cs_ne hr).2.2.1 (expMu_cs_ne hr).2.2.2.2.2.2.2.2.2.1
      (expMu_cs_ne hr).2.2.2.2.2.2.2.2.2.2.1 (expMu_cs_ne hr).2.2.2.2.2.2.2.2.2.2.2.1
      (expMu_cs_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.1 (expMu_cs_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (expMu_cs_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hkeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- **Headline Verified `M_Klein` Pure-Leaf Exporter Specification (`fpExportMKlein_spec`):**
Writes exact negated `P = 126` signed `int128` `(-MU[i, j] + 2^257) / 2^258` in reverse-`j` order
matching `KleinNDMemValid`, preserving ALL `IsCalleeSaved` and touching ONLY `[sb + OFF_M_KLEIN, sb + OFF_M_KLEIN + 16 * kleinTriWords m)`. -/
theorem fpExportMKlein_spec {regions : MemoryRegions} {image : Image}
    {base sb m ret : Nat} {s0 : State}
    (hslice : SliceAt image base fpExportMKleinCode)
    (mem : Step0Mem regions image sb)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hMU_fit : ∀ i j, j < i → i < m →
      -(2 ^ 384 : Int) ≤ getS s0 (muTriAddr sb i j) 7 ∧ getS s0 (muTriAddr sb i j) 7 ≤ (2 ^ 384 : Int))
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (45 * kleinTriWords m + 6 * m + 10) (45 * kleinTriWords m + 6 * m + 10) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (fun a => InRange a (sb + OFF_M_KLEIN) (sb + OFF_M_KLEIN + 16 * kleinTriWords m)) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ j i, j < i → i < m →
        toInt128 (rdW sf (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i))
                 (rdW sf (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8)) =
          (-(getS s0 (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258) := by
  have hsb_lt := mem.hsb_lt
  have htri_le : kleinTriWords m ≤ 2080 := by
    unfold kleinTriWords; have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul hm65 (by omega); omega
  have hmk_buf : BufOk regions image (sb + OFF_M_KLEIN) (2 * kleinTriWords m) true :=
    mem.sub_bufOk (by unfold OFF_M_KLEIN; omega) (by unfold OFF_M_KLEIN REGION_AB_BYTES; omega)
  -- Prologue 0..4
  obtain ⟨p1, rp1, hpc1, hmp1, hx12_1, hrp1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨p2, rp2, hpc2, hmp2, hx12_2, hrp2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨p3, rp3, hpc3, hmp3, hx13_3, hrp3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨p4, rp4, hpc4, hmp4, hx13_4, hrp4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨p5, rp5, hpc5, hmp5, hx14_5, hrp5⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  have hmp5_s0 : p5.mem = s0.mem := hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))
  have h10_p5 : p5.getReg .x10 = BitVec.ofNat 64 sb :=
    (hrp5 .x10 (by decide)).trans ((hrp4 .x10 (by decide)).trans ((hrp3 .x10 (by decide)).trans
      ((hrp2 .x10 (by decide)).trans ((hrp1 .x10 (by decide)).trans hx10))))
  have h11_p5 : p5.getReg .x11 = BitVec.ofNat 64 m :=
    (hrp5 .x11 (by decide)).trans ((hrp4 .x11 (by decide)).trans ((hrp3 .x11 (by decide)).trans
      ((hrp2 .x11 (by decide)).trans ((hrp1 .x11 (by decide)).trans hx11))))
  have h12_p5 : p5.getReg .x12 = BitVec.ofNat 64 (sb + OFF_M_KLEIN) := by
    rw [hrp5 .x12 (by decide), hrp4 .x12 (by decide), hrp3 .x12 (by decide), hx12_2,
        hrp1 .x10 (by decide), hx10, hx12_1, lui_val_440, bv64_add]
  have h13_p5 : p5.getReg .x13 = BitVec.ofNat 64 (sb + OFF_MU) := by
    rw [hrp5 .x13 (by decide), hx13_4, hrp3 .x10 (by decide), hrp2 .x10 (by decide), hrp1 .x10 (by decide),
        hx10, hx13_3, expMu_lui_059, bv64_add]
  have h14_p5 : p5.getReg .x14 = BitVec.ofNat 64 (m - 1) := by
    rw [hx14_5, hrp4 .x11 (by decide), hrp3 .x11 (by decide), hrp2 .x11 (by decide), hrp1 .x11 (by decide),
        hx11, show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) by decide, bv64_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m - 1 < 2 ^ 64)]
    have : m + (2 ^ 64 - 1) = (m - 1) + 1 * 2 ^ 64 := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hcs_p5 : ∀ r, IsCalleeSaved r → p5.getReg r = s0.getReg r := fun r hr =>
    (hrp5 r (expMu_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hrp4 r (expMu_cs_ne hr).2.2.2.2.2.2.1).trans
      ((hrp3 r (expMu_cs_ne hr).2.2.2.2.2.2.1).trans ((hrp2 r (expMu_cs_ne hr).2.2.2.2.2.1).trans
        (hrp1 r (expMu_cs_ne hr).2.2.2.2.2.1))))
  -- Outer loop invariant parameterized by `rem = j_cur ∈ [0, m - 1]`:
  -- Entries already written are all `(j', i')` with `rem ≤ j' < i' < m`!
  let OuterInv : Nat → State → Prop := fun rem st =>
    st.pc = pcAt (base + 5) ∧
    st.getReg .x10 = BitVec.ofNat 64 sb ∧
    st.getReg .x11 = BitVec.ofNat 64 m ∧
    st.getReg .x12 = BitVec.ofNat 64 (sb + OFF_M_KLEIN + 16 * ((m - 1 - rem) * (m - rem) / 2)) ∧
    st.getReg .x13 = BitVec.ofNat 64 (sb + OFF_MU) ∧
    st.getReg .x14 = BitVec.ofNat 64 rem ∧
    (∀ r, IsCalleeSaved r → st.getReg r = s0.getReg r) ∧
    MemExcept s0 st (fun a => InRange a (sb + OFF_M_KLEIN) (sb + OFF_M_KLEIN + 16 * kleinTriWords m)) ∧
    (∀ j' i', rem ≤ j' → j' < i' → i' < m →
      toInt128 (rdW st (sb + KLEIN_OFF_M + 16 * kleinMIndex m j' i'))
               (rdW st (sb + KLEIN_OFF_M + 16 * kleinMIndex m j' i' + 8)) =
        (-(getS s0 (muTriAddr sb i' j') 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258)
  have houter : ∀ rem, rem ≤ m - 1 → ∀ st, OuterInv rem st →
      ∃ sf, GuardedRunsLe regions image st sf
          (45 * (kleinTriWords m - (m - 1 - rem) * (m - rem) / 2) + 5 * rem)
          (45 * (kleinTriWords m - (m - 1 - rem) * (m - rem) / 2) + 5 * rem) ∧
        OuterInv 0 sf := by
    intro rem
    induction rem with
    | zero => intro _ st hst; exact ⟨st, GuardedRunsLe.zero _ _ _ |>.mono (by omega) (by omega), hst⟩
    | succ j ih =>
      intro hj_le st ⟨hpcs, hx10s, hx11s, hx12s, hx13s, hx14s, hcss, hmems, hvals⟩
      have hnz : st.getReg .x14 ≠ st.getReg .x0 := by
        rw [hx14s, getReg_x0]; intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpcs) hpcs hnz
      obtain ⟨a2, ra2, hpca2, hma2, hx14_a2, hra2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpca1) hpca1 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx15_a3, hra3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpca2) hpca2 (by decide)
      have h14_a2 : a2.getReg .x14 = BitVec.ofNat 64 j := by
        rw [hx14_a2, hra1 .x14, hx14s,
            show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) by decide, bv64_add]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
        have : j + 1 + (2 ^ 64 - 1) = j + 1 * 2 ^ 64 := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have h15_a3 : a3.getReg .x15 = BitVec.ofNat 64 (j + 1) := by
        rw [hx15_a3, h14_a2, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add]
      have hma3_st : a3.mem = st.mem := hma3.trans (hma2.trans hma1)
      set baseIdx := (m - 1 - (j + 1)) * (m - (j + 1)) / 2
      have hbase_eq : baseIdx = (m - 1 - j) * (m - 2 - j) / 2 := by
        dsimp only [baseIdx]; rw [show m - 1 - (j + 1) = m - 2 - j by omega, show m - (j + 1) = m - 1 - j by omega, Nat.mul_comm]
      have hnext_tri : baseIdx + (m - 1 - j) = (m - 1 - j) * (m - j) / 2 := by
        rw [hbase_eq]
        have h1 : m - j = (m - 2 - j) + 2 := by omega
        have h2 : (m - 1 - j) * (m - j) = (m - 1 - j) * (m - 2 - j) + 2 * (m - 1 - j) := by rw [h1, Nat.mul_add]; omega
        rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      -- Inner loop induction on `cnt = m - i` (`1 ≤ cnt ≤ m - 1 - j`)
      let InnerInv : Nat → State → Prop := fun i stI =>
        stI.pc = pcAt (base + 8) ∧
        stI.getReg .x10 = BitVec.ofNat 64 sb ∧
        stI.getReg .x11 = BitVec.ofNat 64 m ∧
        stI.getReg .x12 = BitVec.ofNat 64 (sb + OFF_M_KLEIN + 16 * (baseIdx + (i - (j + 1)))) ∧
        stI.getReg .x13 = BitVec.ofNat 64 (sb + OFF_MU) ∧
        stI.getReg .x14 = BitVec.ofNat 64 j ∧
        stI.getReg .x15 = BitVec.ofNat 64 i ∧
        (∀ r, IsCalleeSaved r → stI.getReg r = s0.getReg r) ∧
        MemExcept s0 stI (fun a => InRange a (sb + OFF_M_KLEIN) (sb + OFF_M_KLEIN + 16 * kleinTriWords m)) ∧
        (∀ j' i', j + 1 ≤ j' → j' < i' → i' < m →
          toInt128 (rdW stI (sb + KLEIN_OFF_M + 16 * kleinMIndex m j' i'))
                   (rdW stI (sb + KLEIN_OFF_M + 16 * kleinMIndex m j' i' + 8)) =
            (-(getS s0 (muTriAddr sb i' j') 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258) ∧
        (∀ i', j < i' → i' < i →
          toInt128 (rdW stI (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i'))
                   (rdW stI (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i' + 8)) =
            (-(getS s0 (muTriAddr sb i' j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258)
      have hinner : ∀ cnt, 1 ≤ cnt → cnt ≤ m - 1 - j → ∀ stI, InnerInv (m - cnt) stI →
          ∃ stO, GuardedRunsLe regions image stI stO (45 * cnt) (45 * cnt) ∧
            stO.pc = pcAt (base + 48) ∧
            stO.getReg .x10 = BitVec.ofNat 64 sb ∧
            stO.getReg .x11 = BitVec.ofNat 64 m ∧
            stO.getReg .x12 = BitVec.ofNat 64 (sb + OFF_M_KLEIN + 16 * ((m - 1 - j) * (m - j) / 2)) ∧
            stO.getReg .x13 = BitVec.ofNat 64 (sb + OFF_MU) ∧
            stO.getReg .x14 = BitVec.ofNat 64 j ∧
            (∀ r, IsCalleeSaved r → stO.getReg r = s0.getReg r) ∧
            MemExcept s0 stO (fun a => InRange a (sb + OFF_M_KLEIN) (sb + OFF_M_KLEIN + 16 * kleinTriWords m)) ∧
            (∀ j' i', j ≤ j' → j' < i' → i' < m →
              toInt128 (rdW stO (sb + KLEIN_OFF_M + 16 * kleinMIndex m j' i'))
                       (rdW stO (sb + KLEIN_OFF_M + 16 * kleinMIndex m j' i' + 8)) =
                (-(getS s0 (muTriAddr sb i' j') 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258) := by
        intro cnt
        induction cnt with
        | zero => intro h; omega
        | succ c ihc =>
          intro _ hcle stI ⟨hpI, hx10I, hx11I, hx12I, hx13I, hx14I, hx15I, hcsI, hmemI, hvalO, hvalI⟩
          set i := m - (c + 1)
          have hji : j < i := by omega
          have him : i < m := by omega
          have hidx_eq : baseIdx + (i - (j + 1)) = kleinMIndex m j i := by
            rw [hbase_eq]; unfold kleinMIndex; omega
          have hidx_lt : kleinMIndex m j i < kleinTriWords m := kleinMIndex_lt_tri hji him
          have hmu_eq_s0 : ∀ off, off < 56 → rdW stI (muTriAddr sb i j + off) = rdW s0 (muTriAddr sb i j + off) := fun off hoff =>
            hmemI.rdW_eq (by have := (mem.muTri_ok (i := i) (j := j) (by omega) hji).lt_pow64; omega)
              (by unfold InRange muTriAddr OFF_MU OFF_M_KLEIN; have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
          have hgetS_eq : getS stI (muTriAddr sb i j) 7 = getS s0 (muTriAddr sb i j) 7 :=
            getS_congr fun l hl => hmu_eq_s0 (8 * l) (by omega)
          obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hx6_c1, hrc1⟩ :=
            mKlein_inner_chunk1 hslice mem hm65 hji him hpI hx13I hx14I hx15I
          have hfitI := hMU_fit i j hji him
          rw [← hgetS_eq] at hfitI
          have hgetS_c1 : getS c1 (muTriAddr sb i j) 7 = getS stI (muTriAddr sb i j) 7 :=
            getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc1]
          have hfit_c1 : -(2 ^ 384 : Int) ≤ getS c1 (muTriAddr sb i j) 7 ∧ getS c1 (muTriAddr sb i j) 7 ≤ (2 ^ 384 : Int) := by
            rw [hgetS_c1]; exact hfitI
          have hx6_c1' : c1.getReg .x6 = BitVec.ofNat 64 3 -
              (if (0#64).toNat < (((rdW c1 (muTriAddr sb i j + 0) ||| rdW c1 (muTriAddr sb i j + 8)) |||
                rdW c1 (muTriAddr sb i j + 16)) ||| rdW c1 (muTriAddr sb i j + 24)).toNat then 1#64 else 0#64) := by
            rw [hx6_c1]; unfold rdW MachineState.getMem; rw [hmc1]
          obtain ⟨c2, rc2, hpcc2, hmc2, hval_c2, hcs_c2, h10_c2, h11_c2, h12_c2, h13_c2, h14_c2, h15_c2⟩ :=
            mKlein_inner_chunk2 hslice mem hm65 hji him hfit_c1.1 hfit_c1.2 hpcc1 hx5_c1 hx6_c1'
          -- Store r0, r1 and bump dstPtr, i (43..47)
          have h12_c2' : c2.getReg .x12 = BitVec.ofNat 64 (sb + OFF_M_KLEIN + 16 * kleinMIndex m j i) := by
            rw [h12_c2, hrc1 .x12 (by decide) (by decide) (by decide), hx12I, hidx_eq]
          have ha0 : c2.getReg .x12 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_M_KLEIN + 8 * (2 * kleinMIndex m j i)) := by
            rw [h12_c2', sext12_zero, BitVec.add_zero]; congr 1; omega
          obtain ⟨d1, rd1, hpcd1, hwd1, hfd1, hrd1⟩ := step_sd_buf_ex (regions := regions) (i := 2 * kleinMIndex m j i)
            (fetch_of_slice hslice (k := 43) (by decide) hpcc2) hpcc2 hmk_buf (by omega) ha0
          have ha1 : d1.getReg .x12 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_M_KLEIN + 8 * (2 * kleinMIndex m j i + 1)) := by
            rw [hrd1 .x12, h12_c2', show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]; congr 1; omega
          obtain ⟨d2, rd2, hpcd2, hwd2, hfd2, hrd2⟩ := step_sd_buf_ex (regions := regions) (i := 2 * kleinMIndex m j i + 1)
            (fetch_of_slice hslice (k := 44) (by decide) hpcd1) hpcd1 hmk_buf (by omega) ha1
          obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpcd2) hpcd2 (by decide)
          obtain ⟨d4, rd4, hpcd4, hmd4, hx15_d4, hrd4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by decide) hpcd3) hpcd3 (by decide)
          have h12_d4 : d4.getReg .x12 = BitVec.ofNat 64 (sb + OFF_M_KLEIN + 16 * (baseIdx + (i + 1 - (j + 1)))) := by
            rw [hrd4 .x12 (by decide), hx12_d3, hrd2 .x12, hrd1 .x12, h12_c2',
                show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]
            congr 1; omega
          have h15_d4 : d4.getReg .x15 = BitVec.ofNat 64 (i + 1) := by
            rw [hx15_d4, hrd3 .x15 (by decide), hrd2 .x15, hrd1 .x15, h15_c2,
                hrc1 .x15 (by decide) (by decide) (by decide), hx15I,
                show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add]
          have h11_d4 : d4.getReg .x11 = BitVec.ofNat 64 m :=
            (hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans ((hrd2 .x11).trans ((hrd1 .x11).trans
              (h11_c2.trans ((hrc1 .x11 (by decide) (by decide) (by decide)).trans hx11I)))))
          have h10_d4 : d4.getReg .x10 = BitVec.ofNat 64 sb :=
            (hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10).trans ((hrd1 .x10).trans
              (h10_c2.trans ((hrc1 .x10 (by decide) (by decide) (by decide)).trans hx10I)))))
          have h13_d4 : d4.getReg .x13 = BitVec.ofNat 64 (sb + OFF_MU) :=
            (hrd4 .x13 (by decide)).trans ((hrd3 .x13 (by decide)).trans ((hrd2 .x13).trans ((hrd1 .x13).trans
              (h13_c2.trans ((hrc1 .x13 (by decide) (by decide) (by decide)).trans hx13I)))))
          have h14_d4 : d4.getReg .x14 = BitVec.ofNat 64 j :=
            (hrd4 .x14 (by decide)).trans ((hrd3 .x14 (by decide)).trans ((hrd2 .x14).trans ((hrd1 .x14).trans
              (h14_c2.trans ((hrc1 .x14 (by decide) (by decide) (by decide)).trans hx14I)))))
          have hcs_d4 : ∀ r, IsCalleeSaved r → d4.getReg r = s0.getReg r := fun r hr =>
            (hrd4 r (expMu_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hrd3 r (expMu_cs_ne hr).2.2.2.2.2.1).trans
              ((hrd2 r).trans ((hrd1 r).trans ((hcs_c2 r hr).trans ((hrc1 r (expMu_cs_ne hr).1 (expMu_cs_ne hr).2.1 (expMu_cs_ne hr).2.2.1).trans (hcsI r hr))))))
          have hmem_d4 : MemExcept s0 d4 (fun a => InRange a (sb + OFF_M_KLEIN) (sb + OFF_M_KLEIN + 16 * kleinTriWords m)) := by
            intro a ha hn
            have h1 : rdW d4 a = rdW d2 a := by unfold rdW MachineState.getMem; rw [hmd4, hmd3]
            have h2 : rdW c2 a = rdW stI a := by unfold rdW MachineState.getMem; rw [hmc2, hmc1]
            rw [h1, hfd2 a ha (by unfold InRange at hn; omega), hfd1 a ha (by unfold InRange at hn; omega), h2]
            exact hmemI.rdW_eq ha hn
          have hwr_cur : toInt128 (rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i))
              (rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8)) =
              (-(getS s0 (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258 := by
            have hmk_off : KLEIN_OFF_M = OFF_M_KLEIN := rfl
            have hr0 : rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i) = c2.getReg .x6 := by
              have : rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i) = rdW d2 (sb + OFF_M_KLEIN + 8 * (2 * kleinMIndex m j i)) := by
                unfold rdW MachineState.getMem; rw [hmd4, hmd3, hmk_off]; congr 2; omega
              rw [this, hfd2 _ (by have := hmk_buf.lt_pow64; omega) (by omega), hwd1]
            have hr1 : rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8) = c2.getReg .x7 := by
              have : rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8) = rdW d2 (sb + OFF_M_KLEIN + 8 * (2 * kleinMIndex m j i + 1)) := by
                unfold rdW MachineState.getMem; rw [hmd4, hmd3, hmk_off]; congr 2; omega
              rw [this, hwd2, hrd1 .x7]
            rw [hr0, hr1, hval_c2, hgetS_c1, hgetS_eq]
          have hpres_other : ∀ idx', idx' < kleinTriWords m → idx' ≠ kleinMIndex m j i →
              rdW d4 (sb + KLEIN_OFF_M + 16 * idx') = rdW stI (sb + KLEIN_OFF_M + 16 * idx') ∧
              rdW d4 (sb + KLEIN_OFF_M + 16 * idx' + 8) = rdW stI (sb + KLEIN_OFF_M + 16 * idx' + 8) := fun idx' hlt hne => by
            have h1 : ∀ a, rdW d4 a = rdW d2 a := fun a => by unfold rdW MachineState.getMem; rw [hmd4, hmd3]
            have h2 : ∀ a, rdW c2 a = rdW stI a := fun a => by unfold rdW MachineState.getMem; rw [hmc2, hmc1]
            constructor
            · rw [h1, hfd2 _ (by unfold KLEIN_OFF_M; omega) (by unfold KLEIN_OFF_M OFF_M_KLEIN; omega),
                  hfd1 _ (by unfold KLEIN_OFF_M; omega) (by unfold KLEIN_OFF_M OFF_M_KLEIN; omega), h2]
            · rw [h1, hfd2 _ (by unfold KLEIN_OFF_M; omega) (by unfold KLEIN_OFF_M OFF_M_KLEIN; omega),
                  hfd1 _ (by unfold KLEIN_OFF_M; omega) (by unfold KLEIN_OFF_M OFF_M_KLEIN; omega), h2]
          have hvalO_d4 : ∀ j' i', j + 1 ≤ j' → j' < i' → i' < m →
              toInt128 (rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j' i'))
                       (rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j' i' + 8)) =
                (-(getS s0 (muTriAddr sb i' j') 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258 := fun j' i' hj' hji' hi' => by
            have hne : kleinMIndex m j' i' ≠ kleinMIndex m j i := by
              have hlt1 : kleinMIndex m j' i' < baseIdx := by
                have hle : kleinMIndex m j' i' < (m - 1 - (j + 1)) * (m - (j + 1)) / 2 := by
                  unfold kleinMIndex
                  have h1 : m - 1 - j' ≤ m - 1 - (j + 1) := by omega
                  have h2 : m - 2 - j' ≤ m - 2 - (j + 1) := by omega
                  have h3 : (m - 1 - j') * (m - 2 - j') ≤ (m - 1 - (j + 1)) * (m - 2 - (j + 1)) := Nat.mul_le_mul h1 h2
                  have h4 : i' - j' - 1 < m - 1 - (j + 1) := by omega
                  have h5 : (m - 1 - (j + 1)) * (m - (j + 1)) = (m - 1 - (j + 1)) * (m - 2 - (j + 1)) + 2 * (m - 1 - (j + 1)) := by
                    have : m - (j + 1) = (m - 2 - (j + 1)) + 2 := by omega
                    rw [this, Nat.mul_add]; omega
                  omega
                exact hle
              omega
            have hp := hpres_other (kleinMIndex m j' i') (kleinMIndex_lt_tri hji' hi') hne
            rw [hp.1, hp.2]; exact hvalO j' i' hj' hji' hi'
          have hvalI_d4 : ∀ i', j < i' → i' < i + 1 →
              toInt128 (rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i'))
                       (rdW d4 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i' + 8)) =
                (-(getS s0 (muTriAddr sb i' j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258 := fun i' hj' hi' => by
            by_cases heq : i' = i
            · subst heq; exact hwr_cur
            · have hne : kleinMIndex m j i' ≠ kleinMIndex m j i := by unfold kleinMIndex; omega
              have hp := hpres_other (kleinMIndex m j i') (kleinMIndex_lt_tri hj' (by omega)) hne
              rw [hp.1, hp.2]; exact hvalI i' hj' (by omega)
          have rstep := (rc1.thenDo rc2).thenDo (GuardedRunsLe.of_exact (((rd1.thenDo rd2).thenDo rd3).thenDo rd4))
          cases c with
          | zero =>
            have hi1_eq : i + 1 = m := by omega
            obtain ⟨d5, rd5, hpcd5, hmd5, hrd5⟩ := step_bltu_nt_ex (regions := regions)
              (fetch_of_slice hslice (k := 47) (by decide) hpcd4) hpcd4
              (by rw [h15_d4, h11_d4, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
            refine ⟨d5, (rstep.thenDo (GuardedRunsLe.of_exact rd5)).mono (by omega) (by omega), hpcd5,
              (hrd5 .x10).trans h10_d4, (hrd5 .x11).trans h11_d4,
              by rw [hrd5 .x12, h12_d4, hi1_eq, show m - (j + 1) = m - 1 - j by omega, hnext_tri],
              (hrd5 .x13).trans h13_d4, (hrd5 .x14).trans h14_d4,
              fun r hr => (hrd5 r).trans (hcs_d4 r hr),
              hmem_d4.trans (MemExcept.of_mem_eq hmd5 _), fun j' i' hj' hji' hi' => ?_⟩
            by_cases hje : j' = j
            · subst hje; have h := hvalI_d4 i' hji' (by omega); unfold rdW MachineState.getMem; rw [hmd5]; exact h
            · have h := hvalO_d4 j' i' (by omega) hji' hi'; unfold rdW MachineState.getMem; rw [hmd5]; exact h
          | succ c' =>
            obtain ⟨d5, rd5, hpcd5, hmd5, hrd5⟩ := step_bltu_taken_ex (regions := regions)
              (fetch_of_slice hslice (k := 47) (by decide) hpcd4) hpcd4
              (by rw [h15_d4, h11_d4, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
              (expMu_pcAt_br base (by omega) (by decide) (by decide))
            have hi_next : i + 1 = m - (c' + 1) := by omega
            obtain ⟨stO, rrest, hpcO, h10O, h11O, h12O, h13O, h14O, hcsO, hmemO, hvalO'⟩ :=
              ihc (by omega) (by omega) d5
                ⟨hpcd5, (hrd5 .x10).trans h10_d4, (hrd5 .x11).trans h11_d4,
                 by rw [hrd5 .x12, h12_d4, hi_next],
                 (hrd5 .x13).trans h13_d4, (hrd5 .x14).trans h14_d4,
                 by rw [hrd5 .x15, h15_d4, hi_next],
                 fun r hr => (hrd5 r).trans (hcs_d4 r hr),
                 hmem_d4.trans (MemExcept.of_mem_eq hmd5 _),
                 fun j' i' hj' hji' hi' => by unfold rdW MachineState.getMem; rw [hmd5]; exact hvalO_d4 j' i' hj' hji' hi',
                 fun i' hj' hi' => by unfold rdW MachineState.getMem; rw [hmd5]; exact hvalI_d4 i' hj' (by omega)⟩
            exact ⟨stO, ((rstep.thenDo (GuardedRunsLe.of_exact rd5)).thenDo rrest).mono (by omega) (by omega),
              hpcO, h10O, h11O, h12O, h13O, h14O, hcsO, hmemO, hvalO'⟩
      have ha3_inv : InnerInv (m - (m - 1 - j)) a3 := by
        have hm1j : m - (m - 1 - j) = j + 1 := by omega
        rw [hm1j]
        refine ⟨hpca3,
          (hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans ((hra1 .x10).trans hx10s)),
          (hra3 .x11 (by decide)).trans ((hra2 .x11 (by decide)).trans ((hra1 .x11).trans hx11s)),
          by rw [hra3 .x12 (by decide), hra2 .x12 (by decide), hra1 .x12, hx12s, Nat.sub_self, Nat.add_zero],
          (hra3 .x13 (by decide)).trans ((hra2 .x13 (by decide)).trans ((hra1 .x13).trans hx13s)),
          (hra3 .x14 (by decide)).trans h14_a2, h15_a3,
          fun r hr => (hra3 r (expMu_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hra2 r (expMu_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hra1 r).trans (hcss r hr))),
          hmems.trans (MemExcept.of_mem_eq hma3_st _),
          fun j' i' hj' hji' hi' => by unfold rdW MachineState.getMem; rw [hma3_st]; exact hvals j' i' hj' hji' hi',
          fun i' hj' hi' => by omega⟩
      obtain ⟨stO, rin, hpcO, h10O, h11O, h12O, h13O, h14O, hcsO, hmemO, hvalO⟩ :=
        hinner (m - 1 - j) (by omega) le_rfl a3 ha3_inv
      obtain ⟨stN, rj, hpcN, hmN, hrN⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 48) (by decide) hpcO) hpcO (expMu_pcAt_jl base (by omega) (by decide) (by decide))
      obtain ⟨sf, rf, hinv0⟩ := ih (by omega) stN
        ⟨hpcN, (hrN .x10).trans h10O, (hrN .x11).trans h11O, (hrN .x12).trans h12O,
         (hrN .x13).trans h13O, (hrN .x14).trans h14O, fun r hr => (hrN r).trans (hcsO r hr),
         hmemO.trans (MemExcept.of_mem_eq hmN _),
         fun j' i' hj' hji' hi' => by unfold rdW MachineState.getMem; rw [hmN]; exact hvalO j' i' hj' hji' hi'⟩
      have htri_diff : (m - 1 - j) + (kleinTriWords m - (m - 1 - j) * (m - j) / 2) =
          kleinTriWords m - baseIdx := by
        have hle : (m - 1 - j) * (m - j) / 2 ≤ kleinTriWords m := by
          unfold kleinTriWords
          refine Nat.div_le_div_right ?_
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul (by omega) (by omega)
        omega
      have r1 := (GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3)).thenDo rin
      have r2 := (r1.thenDo (GuardedRunsLe.of_exact rj)).thenDo rf
      exact ⟨sf, r2.mono (by omega) (by omega), hinv0⟩
  have hp5_inv : OuterInv (m - 1) p5 := by
    refine ⟨hpc5, h10_p5, h11_p5, by rw [h12_p5, Nat.sub_self, Nat.zero_mul, Nat.zero_div, Nat.mul_zero, Nat.add_zero],
      h13_p5, h14_p5, hcs_p5, MemExcept.of_mem_eq hmp5_s0 _, fun j' i' hj' hji' hi' => by omega⟩
  obtain ⟨s0f, rloop, hpc0f, _, _, _, _, hx14_0f, hcs0f, hmem0f, hval0f⟩ := houter (m - 1) le_rfl p5 hp5_inv
  obtain ⟨sret, rbeq, hpcret, hmbeq, hrbeq⟩ := step_beq_taken_ex (regions := regions)
    (fetch_of_slice hslice (k := 5) (by decide) hpc0f) hpc0f
    (by rw [hx14_0f, getReg_x0]) (expMu_pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions)
    (fetch_of_slice hslice (k := 49) (by decide) hpcret) hpcret
    ((hrbeq .x1).trans ((hcs0f .x1 (by decide)).trans hra)) hret
  have hprol := GuardedRunsLe.of_exact ((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5)
  have rtot := (hprol.thenDo rloop).thenDo (GuardedRunsLe.of_exact (rbeq.thenDo rret))
  have hsub0 : (m - 1 - (m - 1)) * (m - (m - 1)) / 2 = 0 := by rw [Nat.sub_self, Nat.zero_mul]
  rw [hsub0, Nat.sub_zero] at rtot
  exact ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    (hmem0f.trans (MemExcept.of_mem_eq hmbeq _)).trans (MemExcept.of_mem_eq hmf _),
    fun r hr => (hrf r).trans ((hrbeq r).trans (hcs0f r hr)),
    fun j i hji him => by
      have : rdW sf (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i) = rdW s0f (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i) := by
        unfold rdW MachineState.getMem; rw [hmf, hmbeq]
      have h2 : rdW sf (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8) = rdW s0f (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8) := by
        unfold rdW MachineState.getMem; rw [hmf, hmbeq]
      rw [this, h2]; exact hval0f j i (Nat.zero_le j) hji him⟩


end Submission.Step0
