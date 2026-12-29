import Submission.Common.StepLib
import Submission.Babai.Layout
import Submission.Tower.Step3AbsCode

/-!
# Step 3 Exact 384-by-256 Division Code & Phases A–C (`Step3DivPhases`, `B8`)

Defines the 82-instruction relocatable binary long-division routine `udivrem6x4Code` and proves
its helper lemmas (`udiv_init`, `udiv_phaseA`, `udiv_phaseB`, `udiv_phaseC`), composed into
`udivrem6x4_spec` in `Submission.Tower.Step3DivCode`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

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

theorem isBabaiSaved_ne_divTemps {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

theorem sub_borrow_limb (a b br : BitVec 64) (hbr : br.toNat ≤ 1) :
    let b1 := if BitVec.ult a b then 1#64 else 0#64
    let d1 := a - b
    let b2 := if BitVec.ult d1 br then 1#64 else 0#64
    let d2 := d1 - br
    let bout := b1 ||| b2
    bout.toNat ≤ 1 ∧ d2.toNat + b.toNat + br.toNat = a.toNat + bout.toNat * 2 ^ 64 := by
  dsimp only
  have ha := a.isLt; have hb := b.isLt
  have h1 : (a - b).toNat + b.toNat =
      a.toNat + (if BitVec.ult a b then 1#64 else 0#64).toNat * 2 ^ 64 := by
    by_cases h : BitVec.ult a b = true
    · simp only [h, ↓reduceIte]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
    · have hf : BitVec.ult a b = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hge : b.toNat ≤ a.toNat := Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl]; omega
  set d1 := a - b; have hd1 := d1.isLt
  have h2 : (d1 - br).toNat + br.toNat =
      d1.toNat + (if BitVec.ult d1 br then 1#64 else 0#64).toNat * 2 ^ 64 := by
    by_cases h : BitVec.ult d1 br = true
    · simp only [h, ↓reduceIte]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
    · have hf : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hge : br.toNat ≤ d1.toNat := Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl]; omega
  by_cases hb1 : BitVec.ult a b = true <;> by_cases hb2 : BitVec.ult d1 br = true
  · simp only [hb1, hb2, ↓reduceIte, show (1#64).toNat = 1 from rfl] at h1 h2
    have hd2 := (d1 - br).isLt; omega
  · have hb2f : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr hb2
    simp only [hb1, hb2f, Bool.false_eq_true, ↓reduceIte,
      show (1#64 ||| 0#64) = 1#64 by decide, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl] at h1 h2 ⊢; omega
  · have hb1f : BitVec.ult a b = false := Bool.eq_false_iff.mpr hb1
    simp only [hb1f, hb2, Bool.false_eq_true, ↓reduceIte,
      show (0#64 ||| 1#64) = 1#64 by decide, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl] at h1 h2 ⊢; omega
  · have hb1f : BitVec.ult a b = false := Bool.eq_false_iff.mpr hb1
    have hb2f : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr hb2
    simp only [hb1f, hb2f, Bool.false_eq_true, ↓reduceIte,
      show (0#64 ||| 0#64) = 0#64 by decide, show (0#64).toNat = 0 from rfl] at h1 h2 ⊢; omega

private theorem shift1_limb (r c : BitVec 64) (hc : c.toNat ≤ 1) :
    let nextC := r >>> 63
    let out := (r <<< 1) ||| c
    nextC.toNat ≤ 1 ∧ out.toNat + nextC.toNat * 2 ^ 64 = 2 * r.toNat + c.toNat := by
  dsimp only
  have hr := r.isLt
  have hnc : (r >>> 63).toNat = r.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsh : (r <<< 1).toNat = (2 * r.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl, Nat.mul_comm]
  have hev : (r <<< 1).toNat % 2 = 0 := by rw [hsh]; omega
  have hor : ((r <<< 1) ||| c).toNat = (r <<< 1).toNat + c.toNat := by
    rw [BitVec.toNat_or]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
    · rw [h0, Nat.or_zero, Nat.add_zero]
    · rw [h1]
      apply Nat.eq_of_testBit_eq; intro b
      cases b with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hev]
        have : ((r <<< 1).toNat + 1) % 2 = 1 := by omega
        rw [this]; decide
      | succ j =>
        rw [Nat.testBit_or, show (1 : Nat).testBit (j + 1) = false from
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))),
            Bool.or_false,
            Nat.testBit_succ, Nat.testBit_succ, show ((r <<< 1).toNat + 1) / 2 = (r <<< 1).toNat / 2 by omega]
  refine ⟨by rw [hnc]; omega, ?_⟩
  rw [hor, hsh, hnc]; omega

private theorem bit_of_getU (s : State) (numPtr b : Nat) (hb : b < 384) :
    (((rdW s (numPtr + 8 * (b / 64))) >>> (b % 64)) &&& 1#64).toNat =
      (getU s numPtr 6 / 2 ^ b) % 2 := by
  have hwlt : b / 64 < 6 := by omega
  have hblt : b % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (1#64).toNat = 1 from rfl,
      Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  -- Split `getU s numPtr 6` at word index `w = b / 64`
  have hdecomp : ∀ (L w : Nat), w < L →
      ∃ lo hi : Nat, lo < 2 ^ (64 * w) ∧
        getU s numPtr L = lo + (rdW s (numPtr + 8 * w)).toNat * 2 ^ (64 * w) + hi * 2 ^ (64 * (w + 1)) := by
    intro L
    induction L with
    | zero => intro _ hw; omega
    | succ m ih =>
      intro w hw
      by_cases hwm : w = m
      · subst hwm
        refine ⟨getU s numPtr w, 0, getU_lt s numPtr w, ?_⟩
        rw [getU_succ]; simp only [Nat.zero_mul, Nat.add_zero]
      · obtain ⟨lo, hi, hlo, heq⟩ := ih w (by omega)
        have hpow : 2 ^ (64 * m) = 2 ^ (64 * (m - (w + 1))) * 2 ^ (64 * (w + 1)) := by
          rw [← Nat.pow_add, show 64 * (m - (w + 1)) + 64 * (w + 1) = 64 * m by omega]
        refine ⟨lo, hi + (rdW s (numPtr + 8 * m)).toNat * 2 ^ (64 * (m - (w + 1))), hlo, ?_⟩
        rw [getU_succ, heq, hpow]; ring
  obtain ⟨lo, hi, hlo, h6⟩ := hdecomp 6 (b / 64) hwlt
  have hbEq : 64 * (b / 64) + b % 64 = b := by omega
  have hpowB : 2 ^ b = 2 ^ (64 * (b / 64)) * 2 ^ (b % 64) := by rw [← Nat.pow_add, hbEq]
  have hpowHi : 2 ^ (64 * (b / 64 + 1)) = 2 ^ b * (2 * 2 ^ (63 - b % 64)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show b + (63 - b % 64 + 1) = 64 * (b / 64 + 1) by omega]
  rw [h6, hpowHi, show lo + (rdW s (numPtr + 8 * (b / 64))).toNat * 2 ^ (64 * (b / 64)) +
        hi * (2 ^ b * (2 * 2 ^ (63 - b % 64))) =
        (lo + (rdW s (numPtr + 8 * (b / 64))).toNat * 2 ^ (64 * (b / 64))) +
        (hi * (2 * 2 ^ (63 - b % 64))) * 2 ^ b by ring,
      Nat.add_mul_div_right _ _ (by positivity),
      show (lo + (rdW s (numPtr + 8 * (b / 64))).toNat * 2 ^ (64 * (b / 64))) / 2 ^ b +
        hi * (2 * 2 ^ (63 - b % 64)) =
        (lo + (rdW s (numPtr + 8 * (b / 64))).toNat * 2 ^ (64 * (b / 64))) / 2 ^ b +
        2 * (hi * 2 ^ (63 - b % 64)) by ring,
      Nat.add_mul_mod_self_left, hpowB, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]

theorem setBit_getU_add {s s' : State} {qPtr b : Nat} (hb : b < 384)
    (h0 : (rdW s (qPtr + 8 * (b / 64))).getLsbD (b % 64) = false)
    (hset : rdW s' (qPtr + 8 * (b / 64)) = rdW s (qPtr + 8 * (b / 64)) ||| (1#64 <<< (b % 64)))
    (hoth : ∀ j, j < 6 → j ≠ b / 64 → rdW s' (qPtr + 8 * j) = rdW s (qPtr + 8 * j)) :
    getU s' qPtr 6 = getU s qPtr 6 + 2 ^ b := by
  have hword_add : (rdW s' (qPtr + 8 * (b / 64))).toNat =
      (rdW s (qPtr + 8 * (b / 64))).toNat + 2 ^ (b % 64) := by
    rw [hset, BitVec.toNat_or, BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    have htb0 : (rdW s (qPtr + 8 * (b / 64))).toNat.testBit (b % 64) = false := h0
    set x := (rdW s (qPtr + 8 * (b / 64))).toNat
    set k := b % 64
    have hdiv : (x / 2 ^ k) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at htb0
      have : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h : (x / 2 ^ k) % 2 = 1
      · simp only [h, decide_true] at htb0; cases htb0
      · omega
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hi : i < k
    · have hne : k ≠ i := by omega
      simp only [hne, decide_false, Bool.or_false]
      have hd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hd
      have hq2 : 2 ∣ q := by
        have : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.pow_succ, hq] at this
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ i)).mp this
      obtain ⟨q', rfl⟩ := hq2
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hq,
          show x + 2 ^ i * (2 * q') = x + (2 * q') * 2 ^ i by ring,
          Nat.add_mul_div_right _ _ (by positivity),
          show x / 2 ^ i + 2 * q' = x / 2 ^ i + 2 * q' by rfl, Nat.add_mul_mod_self_left]
    · by_cases hik : k = i
      · subst hik; simp only [decide_true, Bool.or_true]
        rw [Nat.testBit_eq_decide_div_mod_eq, show x + 2 ^ k = x + 1 * 2 ^ k by ring,
            Nat.add_mul_div_right _ _ (by positivity)]
        have : (x / 2 ^ k + 1) % 2 = 1 := by omega
        rw [this]; decide
      · have hgt : k < i := by omega
        simp only [hik, decide_false, Bool.or_false]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, show k + (i - k) = i by omega]
        have hpow2 : 2 ^ (i - k) = 2 * 2 ^ (i - k - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            show x + 2 ^ k = x + 1 * 2 ^ k by ring, Nat.add_mul_div_right _ _ (by positivity),
            hpow2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            show (x / 2 ^ k + 1) / 2 = (x / 2 ^ k) / 2 by omega]
  have hgen : ∀ L, L ≤ 6 →
      getU s' qPtr L = getU s qPtr L + if b / 64 < L then 2 ^ b else 0 := by
    intro L
    induction L with
    | zero => intro _; rw [getU_zero, getU_zero]; simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
    | succ m ih =>
      intro hm
      rw [getU_succ, getU_succ, ih (by omega)]
      by_cases hbm : b / 64 = m
      · rw [← hbm, hword_add, hbm]
        simp only [show ¬(m < m) by omega, show m < m + 1 by omega, ↓reduceIte, Nat.add_zero]
        have hpow : 2 ^ (b % 64) * 2 ^ (64 * m) = 2 ^ b := by
          rw [← Nat.pow_add, show b % 64 + 64 * m = b by omega]
        linarith
      · rw [hoth m (by omega) (Ne.symm hbm)]
        by_cases hlt : b / 64 < m
        · simp only [hlt, show b / 64 < m + 1 by omega, ↓reduceIte]; ring
        · simp only [hlt, show ¬(b / 64 < m + 1) by omega, ↓reduceIte, Nat.add_zero]
  have h6 := hgen 6 (le_refl _)
  simp only [show b / 64 < 6 by omega, ↓reduceIte] at h6
  exact h6

-- =====================================================================
-- Section 2: Relocatable `udivrem6x4Code` (82 Instrs, `B8`)
-- =====================================================================

/-- Relocatable 82-instruction exact 384-by-256 binary long-division routine (`B8`).
Inputs: `x10 = numPtr` (6w), `x11 = pPtr` (4w, `0 < p < 2^256`), `x12 = qPtr` (6w, writable),
`x13 = remPtr` (5w, writable), `x1 = pcAt ret`.
Outputs: `getU sf qPtr 6 * p + getU sf remPtr 5 = getU s numPtr 6`, `getU sf remPtr 5 < p`,
`x10 = 1#64` iff `getU sf remPtr 5 = 0` (`p ∣ N`). Preserves `IsBabaiSaved`! -/
def udivrem6x4Code : List Instruction :=
  -- Zero q[0..5] and rem[0..4] + init b_rem = 384 [0..11]:
  [ .base (.SD   .x12 .x0  (0 : BitVec 12))          -- 0:  q[0] = 0
  , .base (.SD   .x12 .x0  (BitVec.ofNat 12 8))      -- 1:  q[1] = 0
  , .base (.SD   .x12 .x0  (BitVec.ofNat 12 16))     -- 2:  q[2] = 0
  , .base (.SD   .x12 .x0  (BitVec.ofNat 12 24))     -- 3:  q[3] = 0
  , .base (.SD   .x12 .x0  (BitVec.ofNat 12 32))     -- 4:  q[4] = 0
  , .base (.SD   .x12 .x0  (BitVec.ofNat 12 40))     -- 5:  q[5] = 0
  , .base (.SD   .x13 .x0  (0 : BitVec 12))          -- 6:  rem[0] = 0
  , .base (.SD   .x13 .x0  (BitVec.ofNat 12 8))      -- 7:  rem[1] = 0
  , .base (.SD   .x13 .x0  (BitVec.ofNat 12 16))     -- 8:  rem[2] = 0
  , .base (.SD   .x13 .x0  (BitVec.ofNat 12 24))     -- 9:  rem[3] = 0
  , .base (.SD   .x13 .x0  (BitVec.ofNat 12 32))     -- 10: rem[4] = 0
  , .base (.ADDI .x14 .x0  (BitVec.ofNat 12 384))    -- 11: b_rem = 384
  -- Phase A: b = b_rem - 1, extract bit into x15 [12..18]:
  , .base (.ADDI .x14 .x14 (BitVec.ofInt 12 (-1)))   -- 12: b--
  , .base (.SRLI .x5  .x14 (6 : BitVec 6))           -- 13: b / 64
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 14: 8 * (b / 64)
  , .base (.ADD  .x5  .x10 .x5)                      -- 15: numPtr + 8 * (b / 64)
  , .base (.LD   .x15 .x5  (0 : BitVec 12))          -- 16: num[b / 64]
  , .base (.SRL  .x15 .x15 .x14)                     -- 17: >> (b % 64)
  , .base (.ANDI .x15 .x15 (BitVec.ofNat 12 1))      -- 18: bit ∈ {0, 1}
  -- Phase B: 5-limb rem = 2 * rem + bit [19..30]:
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))          -- 19: t = 0
  , .base (.ADDI .x17 .x0  (BitVec.ofNat 12 5))      -- 20: 5
  , .base (.SLLI .x5  .x16 (3 : BitVec 6))           -- 21: 8 * t
  , .base (.ADD  .x5  .x13 .x5)                      -- 22: remPtr + 8 * t
  , .base (.LD   .x6  .x5  (0 : BitVec 12))          -- 23: r = rem[t]
  , .base (.SRLI .x7  .x6  (63 : BitVec 6))          -- 24: nextCarry
  , .base (.SLLI .x6  .x6  (1 : BitVec 6))           -- 25: r << 1
  , .base (.OR   .x6  .x6  .x15)                     -- 26: (r << 1) | carry
  , .base (.SD   .x5  .x6  (0 : BitVec 12))          -- 27: rem[t] = ...
  , .base (.ADDI .x15 .x7  (0 : BitVec 12))          -- 28: carry = nextCarry
  , .base (.ADDI .x16 .x16 (BitVec.ofNat 12 1))      -- 29: t += 1
  , .base (.BLTU .x16 .x17 (relBranchOff 30 21))     -- 30: if t < 5 goto 21
  -- Phase C: compare 5-limb rem vs 4-limb p [31..43]:
  , .base (.LD   .x5  .x13 (BitVec.ofNat 12 32))     -- 31: rem[4]
  , .base (.BNE  .x5  .x0  (relBranchOff 32 44))     -- 32: if rem[4] ≠ 0 goto sub (44)
  , .base (.ADDI .x16 .x0  (BitVec.ofNat 12 4))      -- 33: t = 4
  , .base (.BEQ  .x16 .x0  (relBranchOff 34 44))     -- 34: if t == 0 (equal) goto sub (44)
  , .base (.ADDI .x16 .x16 (BitVec.ofInt 12 (-1)))   -- 35: t--
  , .base (.SLLI .x5  .x16 (3 : BitVec 6))           -- 36: 8 * t
  , .base (.ADD  .x6  .x13 .x5)                      -- 37: remPtr + 8 * t
  , .base (.LD   .x28 .x6  (0 : BitVec 12))          -- 38: rem[t]
  , .base (.ADD  .x7  .x11 .x5)                      -- 39: pPtr + 8 * t
  , .base (.LD   .x29 .x7  (0 : BitVec 12))          -- 40: p[t]
  , .base (.BLTU .x28 .x29 (relBranchOff 41 71))     -- 41: if rem[t] < p[t] goto nextBit (71)
  , .base (.BLTU .x29 .x28 (relBranchOff 42 44))     -- 42: if p[t] < rem[t] goto sub (44)
  , .base (.JAL  .x0  (relJalOff 43 34))             -- 43: continue cmp (34)
  -- Phase D: rem -= p (5-limb) and set bit b of q [44..70]:
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))          -- 44: borrow = 0
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))          -- 45: t = 0
  , .base (.ADDI .x17 .x0  (BitVec.ofNat 12 4))      -- 46: 4
  , .base (.SLLI .x5  .x16 (3 : BitVec 6))           -- 47: 8 * t
  , .base (.ADD  .x6  .x13 .x5)                      -- 48: remPtr + 8 * t
  , .base (.LD   .x28 .x6  (0 : BitVec 12))          -- 49: a = rem[t]
  , .base (.ADD  .x7  .x11 .x5)                      -- 50: pPtr + 8 * t
  , .base (.LD   .x29 .x7  (0 : BitVec 12))          -- 51: pv = p[t]
  , .base (.SLTU .x30 .x28 .x29)                     -- 52: b1
  , .base (.SUB  .x28 .x28 .x29)                     -- 53: d1
  , .base (.SLTU .x31 .x28 .x15)                     -- 54: b2
  , .base (.SUB  .x28 .x28 .x15)                     -- 55: d2
  , .base (.OR   .x15 .x30 .x31)                     -- 56: borrow'
  , .base (.SD   .x6  .x28 (0 : BitVec 12))          -- 57: rem[t] = d2
  , .base (.ADDI .x16 .x16 (BitVec.ofNat 12 1))      -- 58: t += 1
  , .base (.BLTU .x16 .x17 (relBranchOff 59 47))     -- 59: if t < 4 goto 47
  , .base (.LD   .x28 .x13 (BitVec.ofNat 12 32))     -- 60: rem[4]
  , .base (.SUB  .x28 .x28 .x15)                     -- 61: rem[4] -= borrow
  , .base (.SD   .x13 .x28 (BitVec.ofNat 12 32))     -- 62: store rem[4]
  , .base (.SRLI .x5  .x14 (6 : BitVec 6))           -- 63: b / 64
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 64: 8 * (b / 64)
  , .base (.ADD  .x5  .x12 .x5)                      -- 65: qPtr + 8 * (b / 64)
  , .base (.LD   .x6  .x5  (0 : BitVec 12))          -- 66: q[b / 64]
  , .base (.ADDI .x7  .x0  (BitVec.ofNat 12 1))      -- 67: 1
  , .base (.SLL  .x7  .x7  .x14)                     -- 68: 1 << (b % 64)
  , .base (.OR   .x6  .x6  .x7)                      -- 69: q[b / 64] |= ...
  , .base (.SD   .x5  .x6  (0 : BitVec 12))          -- 70: store q[b / 64]
  -- Loop tail [71] & zero-remainder check epilogue [72..81]:
  , .base (.BNE  .x14 .x0  (relBranchOff 71 12))     -- 71: if b ≠ 0 goto 12
  , .base (.LD   .x5  .x13 (0 : BitVec 12))          -- 72: rem[0]
  , .base (.LD   .x6  .x13 (BitVec.ofNat 12 8))      -- 73: rem[1]
  , .base (.OR   .x5  .x5  .x6)                      -- 74
  , .base (.LD   .x6  .x13 (BitVec.ofNat 12 16))     -- 75: rem[2]
  , .base (.OR   .x5  .x5  .x6)                      -- 76
  , .base (.LD   .x6  .x13 (BitVec.ofNat 12 24))     -- 77: rem[3]
  , .base (.OR   .x5  .x5  .x6)                      -- 78
  , .base (.ADDI .x6  .x0  (BitVec.ofNat 12 1))      -- 79: 1
  , .base (.SLTU .x10 .x5  .x6)                      -- 80: a0 = (rem == 0) ? 1 : 0
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 81: ret
  ]

theorem udivrem6x4Code_length : udivrem6x4Code.length = 82 := rfl

theorem udivrem6x4Code_encodable : udivrem6x4Code.all isEncodable = true := by
  simp only [udivrem6x4Code, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

/-- Helper 1: Zero `q[0..5]` and `rem[0..4]` + init `x14 = 384` (`[0..11]`, 12 steps). -/
theorem udiv_init {regions : MemoryRegions} {image : Image}
    {base qPtr remPtr : Nat} {s : State}
    (hslice : SliceAt image base udivrem6x4Code)
    (hqBuf : BufOk regions image qPtr 6 true)
    (hremBuf : BufOk regions image remPtr 5 true)
    (hdisjQR : qPtr + 48 ≤ remPtr ∨ remPtr + 40 ≤ qPtr)
    (hpc : s.pc = pcAt base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 qPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remPtr) :
    ∃ s' : State, GuardedRuns regions image s s' 12 12 ∧
      s'.pc = pcAt (base + 12) ∧
      (∀ addr, addr < 2 ^ 64 →
        (addr < qPtr ∨ qPtr + 48 ≤ addr) → (addr < remPtr ∨ remPtr + 40 ≤ addr) →
        rdW s' addr = rdW s addr) ∧
      (∀ j, j < 6 → rdW s' (qPtr + 8 * j) = 0#64) ∧
      (∀ j, j < 5 → rdW s' (remPtr + 8 * j) = 0#64) ∧
      s'.getReg .x14 = BitVec.ofNat 64 384 ∧
      (∀ r, r ≠ .x14 → s'.getReg r = s.getReg r) := by
  have hqLt := hqBuf.lt_pow64; have hremLt := hremBuf.lt_pow64
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  have hqA : ∀ j : Nat, j < 6 →
      BitVec.ofNat 64 qPtr + signExtend12 (BitVec.ofNat 12 (8 * j)) = BitVec.ofNat 64 (qPtr + 8 * j) :=
    fun j hj => bv64_add_sext12_nat (by omega)
  have hrA : ∀ j : Nat, j < 5 →
      BitVec.ofNat 64 remPtr + signExtend12 (BitVec.ofNat 12 (8 * j)) = BitVec.ofNat 64 (remPtr + 8 * j) :=
    fun j hj => bv64_add_sext12_nat (by omega)
  obtain ⟨s1, r1, hpc1, hrd1, hoth1, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hqBuf (i := 0) (by decide)
      (by rw [hx12, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨s2, r2, hpc2, hrd2, hoth2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 hqBuf (i := 1) (by decide)
      (by rw [hr1 .x12, hx12]; exact hqA 1 (by decide))
  obtain ⟨s3, r3, hpc3, hrd3, hoth3, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 hqBuf (i := 2) (by decide)
      (by rw [hr2 .x12, hr1 .x12, hx12]; exact hqA 2 (by decide))
  obtain ⟨s4, r4, hpc4, hrd4, hoth4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 hqBuf (i := 3) (by decide)
      (by rw [hr3 .x12, hr2 .x12, hr1 .x12, hx12]; exact hqA 3 (by decide))
  obtain ⟨s5, r5, hpc5, hrd5, hoth5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 hqBuf (i := 4) (by decide)
      (by rw [hr4 .x12, hr3 .x12, hr2 .x12, hr1 .x12, hx12]; exact hqA 4 (by decide))
  obtain ⟨s6, r6, hpc6, hrd6, hoth6, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 hqBuf (i := 5) (by decide)
      (by rw [hr5 .x12, hr4 .x12, hr3 .x12, hr2 .x12, hr1 .x12, hx12]; exact hqA 5 (by decide))
  have hr16 : ∀ r, s6.getReg r = s.getReg r := fun r =>
    (hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r)))))
  obtain ⟨s7, r7, hpc7, hrd7, hoth7, hr7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 hremBuf (i := 0) (by decide)
      (by rw [hr16 .x13, hx13, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨s8, r8, hpc8, hrd8, hoth8, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 hremBuf (i := 1) (by decide)
      (by rw [hr7 .x13, hr16 .x13, hx13]; exact hrA 1 (by decide))
  obtain ⟨s9, r9, hpc9, hrd9, hoth9, hr9⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 hremBuf (i := 2) (by decide)
      (by rw [hr8 .x13, hr7 .x13, hr16 .x13, hx13]; exact hrA 2 (by decide))
  obtain ⟨s10, r10, hpc10, hrd10, hoth10, hr10⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 hremBuf (i := 3) (by decide)
      (by rw [hr9 .x13, hr8 .x13, hr7 .x13, hr16 .x13, hx13]; exact hrA 3 (by decide))
  obtain ⟨s11, r11, hpc11, hrd11, hoth11, hr11⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 hremBuf (i := 4) (by decide)
      (by rw [hr10 .x13, hr9 .x13, hr8 .x13, hr7 .x13, hr16 .x13, hx13]; exact hrA 4 (by decide))
  obtain ⟨s12, r12, hpc12, hm12, hx14_12, hr12⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 (by decide)
  have r16_run := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  have r712_run := ((((r7.thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12
  have hrd12 : ∀ a, rdW s12 a = rdW s11 a := fun a => by unfold rdW MachineState.getMem; rw [hm12]
  have hoth_rem : ∀ addr, addr < 2 ^ 64 → (addr < remPtr ∨ remPtr + 40 ≤ addr) →
      rdW s12 addr = rdW s6 addr := fun addr ha hr => by
    rw [hrd12, hoth11 addr ha (by omega), hoth10 addr ha (by omega), hoth9 addr ha (by omega),
        hoth8 addr ha (by omega), hoth7 addr ha (by omega)]
  have hoth_q : ∀ addr, addr < 2 ^ 64 → (addr < qPtr ∨ qPtr + 48 ≤ addr) →
      rdW s6 addr = rdW s addr := fun addr ha hq => by
    rw [hoth6 addr ha (by omega), hoth5 addr ha (by omega), hoth4 addr ha (by omega),
        hoth3 addr ha (by omega), hoth2 addr ha (by omega), hoth1 addr ha (by omega)]
  refine ⟨s12, r16_run.thenDo r712_run, hpc12,
    fun addr ha hq hr => (hoth_rem addr ha hr).trans (hoth_q addr ha hq),
    fun j hj => ?_, fun j hj => ?_,
    by rw [hx14_12, sext12_ofNat (by decide)],
    fun r hr => (hr12 r hr).trans ((hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans (hr16 r))))))⟩
  · rw [hoth_rem (qPtr + 8 * j) (by omega) (by omega)]
    interval_cases j
    · rw [hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
          hoth3 _ (by omega) (by omega), hoth2 _ (by omega) (by omega), hrd1, getReg_x0]
    · rw [hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
          hoth3 _ (by omega) (by omega), hrd2, getReg_x0]
    · rw [hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega), hrd3, getReg_x0]
    · rw [hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hrd4, getReg_x0]
    · rw [hoth6 _ (by omega) (by omega), hrd5, getReg_x0]
    · rw [hrd6, getReg_x0]
  · rw [hrd12]
    interval_cases j
    · rw [hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega), hoth9 _ (by omega) (by omega),
          hoth8 _ (by omega) (by omega), hrd7, getReg_x0]
    · rw [hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega), hoth9 _ (by omega) (by omega), hrd8, getReg_x0]
    · rw [hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega), hrd9, getReg_x0]
    · rw [hoth11 _ (by omega) (by omega), hrd10, getReg_x0]
    · rw [hrd11, getReg_x0]

/-- Helper 2: Phase A (`[12..18] → 19`, 7 steps): `b := b_rem - 1`, `x15 := bit_b(N)`. -/
theorem udiv_phaseA {regions : MemoryRegions} {image : Image}
    {base numPtr b : Nat} {s st : State}
    (hslice : SliceAt image base udivrem6x4Code)
    (hnumBuf : BufOk regions image numPtr 6 false)
    (hb : b < 384)
    (hNumEq : ∀ j, j < 6 → rdW st (numPtr + 8 * j) = rdW s (numPtr + 8 * j))
    (hpc : st.pc = pcAt (base + 12))
    (hx10 : st.getReg .x10 = BitVec.ofNat 64 numPtr)
    (hx14 : st.getReg .x14 = BitVec.ofNat 64 (b + 1)) :
    ∃ u : State, GuardedRuns regions image st u 7 7 ∧
      u.pc = pcAt (base + 19) ∧ u.mem = st.mem ∧
      u.getReg .x14 = BitVec.ofNat 64 b ∧
      (u.getReg .x15).toNat = (getU s numPtr 6 / 2 ^ b) % 2 ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x14 ∧ r ≠ .x15 → u.getReg r = st.getReg r) := by
  obtain ⟨u1, ru1, hpc1, hm1, hx14_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc) hpc (by decide)
  obtain ⟨u2, ru2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨u3, ru3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨u4, ru4, hpc4, hm4, hx5_4, hr4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc3) hpc3 (by decide)
  have hx14_1eq : u1.getReg .x14 = BitVec.ofNat 64 b := by
    rw [hx14_1, hx14]; exact bv64_sub_one (by omega) (by omega)
  have hx5_2eq : u2.getReg .x5 = BitVec.ofNat 64 (b / 64) := by
    rw [hx5_2, hx14_1eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (6 : BitVec 6).toNat = 6 from rfl, Nat.shiftRight_eq_div_pow]
  have haddr : u4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (numPtr + 8 * (b / 64)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_4, hr3 .x10 (by decide), hr2 .x10 (by decide),
        hr1 .x10 (by decide), hx10, hx5_3, hx5_2eq, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨u5, ru5, hpc5, hm5, hx15_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc4)
      hpc4 hnumBuf (by omega) haddr (by decide)
  obtain ⟨u6, ru6, hpc6, hm6, hx15_6, hr6⟩ :=
    step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨u7, ru7, hpc7, hm7, hx15_7, hr7⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc6) hpc6 (by decide)
  have r17 := (((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7
  have hm7st : u7.mem = st.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hx14_7 : u7.getReg .x14 = BitVec.ofNat 64 b :=
    (hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans
      ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans hx14_1eq)))))
  have hx15_5eq : u5.getReg .x15 = rdW s (numPtr + 8 * (b / 64)) := by
    rw [hx15_5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact hNumEq (b / 64) (by omega)
  have hx15_7toNat : (u7.getReg .x15).toNat = (getU s numPtr 6 / 2 ^ b) % 2 := by
    rw [hx15_7, hx15_6, hx15_5eq, sext12_ofNat (by decide),
        hr5 .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide), hr2 .x14 (by decide),
        hx14_1eq, bv64_toNat_eq (by omega)]
    exact bit_of_getU s numPtr b hb
  refine ⟨u7, r17, hpc7, hm7st, hx14_7, hx15_7toNat, fun r hr =>
    (hr7 r hr.2.2).trans ((hr6 r hr.2.2).trans ((hr5 r hr.2.2).trans ((hr4 r hr.1).trans
      ((hr3 r hr.1).trans ((hr2 r hr.1).trans (hr1 r hr.2.1))))))⟩

/-- Helper 3: Phase B (`[19..30] → 31`, 52 steps): `rem := 2 * rem + bit` (`rem < 2^256`). -/
theorem udiv_phaseB {regions : MemoryRegions} {image : Image}
    {base remPtr : Nat} {u : State}
    (hslice : SliceAt image base udivrem6x4Code)
    (hremBuf : BufOk regions image remPtr 5 true)
    (hremLt : getU u remPtr 5 < 2 ^ 256)
    (hbit : (u.getReg .x15).toNat ≤ 1)
    (hpc : u.pc = pcAt (base + 19))
    (hx13 : u.getReg .x13 = BitVec.ofNat 64 remPtr) :
    ∃ v : State, GuardedRunsLe regions image u v 52 52 ∧
      v.pc = pcAt (base + 31) ∧
      MemOnlyIn u v remPtr (remPtr + 40) ∧
      getU v remPtr 5 = 2 * getU u remPtr 5 + (u.getReg .x15).toNat ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 → v.getReg r = u.getReg r) := by
  have hrLt64 := hremBuf.lt_pow64
  obtain ⟨u1, ru1, hpc1, hm1, hx16_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc) hpc (by decide)
  obtain ⟨u2, ru2, hpc2, hm2, hx17_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc1) hpc1 (by decide)
  let Inv : Nat → State → Prop := fun t st =>
    st.pc = (if t < 5 then pcAt (base + 21) else pcAt (base + 31)) ∧
    MemOnlyIn u st remPtr (remPtr + 40) ∧
    (∀ j, t ≤ j → j < 5 → rdW st (remPtr + 8 * j) = rdW u (remPtr + 8 * j)) ∧
    st.getReg .x13 = BitVec.ofNat 64 remPtr ∧
    st.getReg .x16 = BitVec.ofNat 64 t ∧ st.getReg .x17 = 5#64 ∧
    (st.getReg .x15).toNat ≤ 1 ∧
    getU st remPtr t + (st.getReg .x15).toNat * 2 ^ (64 * t) =
      2 * getU u remPtr t + (u.getReg .x15).toNat ∧
    (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 → st.getReg r = u.getReg r)
  obtain ⟨v, rv, hInv⟩ :=
    loop_iter_le (regions := regions) (image := image) (Inv := Inv) (cSt := 10) (cCy := 10) 5
      (fun t ht st ⟨hpct, hmot, hremt, hx13t, hx16t, hx17t, hcle, heqt, hotht⟩ => by
        have hpc21 : st.pc = pcAt (base + 21) := by simpa only [ht, ↓reduceIte] using hpct
        obtain ⟨w1, rw1, hpcw1, hmw1, hx5_1, hrw1⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc21) hpc21 (by decide)
        obtain ⟨w2, rw2, hpcw2, hmw2, hx5_2, hrw2⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpcw1) hpcw1 (by decide)
        have hx5_2eq : w2.getReg .x5 = BitVec.ofNat 64 (remPtr + 8 * t) := by
          rw [hx5_2, hrw1 .x13 (by decide), hx13t, hx5_1, hx16t, slli3_eq_mul8 (by omega), bv64_add]
        have haddr : w2.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (remPtr + 8 * t) := by
          rw [sext12_zero, BitVec.add_zero, hx5_2eq]
        obtain ⟨w3, rw3, hpcw3, hmw3, hx6_3, hrw3⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpcw2)
            hpcw2 hremBuf.toRead ht haddr (by decide)
        obtain ⟨w4, rw4, hpcw4, hmw4, hx7_4, hrw4⟩ :=
          step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpcw3) hpcw3 (by decide)
        obtain ⟨w5, rw5, hpcw5, hmw5, hx6_5, hrw5⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpcw4) hpcw4 (by decide)
        obtain ⟨w6, rw6, hpcw6, hmw6, hx6_6, hrw6⟩ :=
          step_or_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpcw5) hpcw5 (by decide)
        have haddr6 : w6.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (remPtr + 8 * t) := by
          rw [sext12_zero, BitVec.add_zero, hrw6 .x5 (by decide), hrw5 .x5 (by decide),
              hrw4 .x5 (by decide), hrw3 .x5 (by decide), hx5_2eq]
        obtain ⟨w7, rw7, hpcw7, hrd7, hoth7, hrw7⟩ :=
          step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpcw6)
            hpcw6 hremBuf ht haddr6
        obtain ⟨w8, rw8, hpcw8, hmw8, hx15_8, hrw8⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpcw7) hpcw7 (by decide)
        obtain ⟨w9, rw9, hpcw9, hmw9, hx16_9, hrw9⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpcw8) hpcw8 (by decide)
        have r19 := (((((((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5).thenDo rw6).thenDo rw7).thenDo rw8).thenDo rw9
        have hmw6st : w6.mem = st.mem := hmw6.trans (hmw5.trans (hmw4.trans (hmw3.trans (hmw2.trans hmw1))))
        have hothw9 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x15 ∧ r ≠ .x16 → w9.getReg r = st.getReg r := fun r hr =>
          (hrw9 r hr.2.2.2.2).trans ((hrw8 r hr.2.2.2.1).trans ((hrw7 r).trans ((hrw6 r hr.2.1).trans
            ((hrw5 r hr.2.1).trans ((hrw4 r hr.2.2.1).trans ((hrw3 r hr.2.1).trans ((hrw2 r hr.1).trans (hrw1 r hr.1))))))))
        set rval := rdW u (remPtr + 8 * t)
        set c := st.getReg .x15
        have hr_eq : w3.getReg .x6 = rval := by
          rw [hx6_3]; unfold rdW MachineState.getMem; rw [hmw2, hmw1]; exact hremt t (le_refl _) ht
        have hnc_eq : w9.getReg .x15 = rval >>> 63 := by
          rw [hrw9 .x15 (by decide), hx15_8, hrw7 .x7, hrw6 .x7 (by decide), hrw5 .x7 (by decide),
              hx7_4, hr_eq]; rfl
        have hout_eq : rdW w9 (remPtr + 8 * t) = (rval <<< 1) ||| c := by
          have : rdW w9 (remPtr + 8 * t) = rdW w7 (remPtr + 8 * t) := by
            unfold rdW MachineState.getMem; rw [hmw9, hmw8]
          rw [this, hrd7, hx6_6, hx6_5, hrw4 .x6 (by decide), hr_eq,
              hrw5 .x15 (by decide), hrw4 .x15 (by decide), hrw3 .x15 (by decide),
              hrw2 .x15 (by decide), hrw1 .x15 (by decide)]; rfl
        have hothw : ∀ addr, addr < 2 ^ 64 → addr ≠ remPtr + 8 * t → rdW w9 addr = rdW st addr := fun addr ha hne => by
          have : rdW w9 addr = rdW w7 addr := by unfold rdW MachineState.getMem; rw [hmw9, hmw8]
          rw [this, hoth7 addr ha hne]; unfold rdW MachineState.getMem; rw [hmw6st]
        have hsh := shift1_limb rval c hcle
        have hgu9 : getU w9 remPtr t = getU st remPtr t :=
          getU_congr fun j hj => hothw (remPtr + 8 * j) (by omega) (by omega)
        have hpow : 2 ^ (64 * (t + 1)) = 2 ^ 64 * 2 ^ (64 * t) := by
          rw [show 64 * (t + 1) = 64 + 64 * t by omega, Nat.pow_add]
        have heq9 : getU w9 remPtr (t + 1) + (w9.getReg .x15).toNat * 2 ^ (64 * (t + 1)) =
            2 * getU u remPtr (t + 1) + (u.getReg .x15).toNat := by
          rw [getU_succ, getU_succ, hgu9, hout_eq, hnc_eq, hpow]
          have hshP := congrArg (· * 2 ^ (64 * t)) hsh.2
          linarith only [hshP, heqt]
        have hx16_9eq : w9.getReg .x16 = BitVec.ofNat 64 (t + 1) := by
          rw [hx16_9, hrw8 .x16 (by decide), hrw7 .x16, hrw6 .x16 (by decide), hrw5 .x16 (by decide),
              hrw4 .x16 (by decide), hrw3 .x16 (by decide), hrw2 .x16 (by decide), hrw1 .x16 (by decide),
              hx16t, bv64_add_sext12_nat (by decide)]
        have hx17_9 : w9.getReg .x17 = 5#64 := (hothw9 .x17 (by decide)).trans hx17t
        have hmow9 : MemOnlyIn u w9 remPtr (remPtr + 40) :=
          hmot.trans fun addr ha hd => hothw addr ha (by omega)
        have hremw9 : ∀ j, t + 1 ≤ j → j < 5 → rdW w9 (remPtr + 8 * j) = rdW u (remPtr + 8 * j) := fun j hj1 hj2 => by
          rw [hothw (remPtr + 8 * j) (by omega) (by omega)]; exact hremt j (by omega) hj2
        by_cases hnext : t + 1 < 5
        · obtain ⟨w10, rw10, hpc10, hm10, hr10⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpcw9) hpcw9
              (by rw [hx16_9eq, hx17_9, bv64_toNat_eq (by omega), show (5#64).toNat = 5 from rfl]; exact hnext)
              (pcAt_br base (by omega) (by decide) (by decide))
          refine ⟨w10, GuardedRunsLe.of_exact (r19.thenDo rw10),
            by simp only [hnext, ↓reduceIte]; exact hpc10,
            hmow9.trans (MemOnlyIn.of_mem_eq hm10 _ _),
            fun j hj1 hj2 => by
              have : rdW w10 (remPtr + 8 * j) = rdW w9 (remPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hm10]
              rw [this]; exact hremw9 j hj1 hj2,
            (hr10 .x13).trans ((hothw9 .x13 (by decide)).trans hx13t),
            (hr10 .x16).trans hx16_9eq, (hr10 .x17).trans hx17_9,
            by rw [hr10 .x15, hnc_eq]; exact hsh.1,
            by have hgu10 : getU w10 remPtr (t + 1) = getU w9 remPtr (t + 1) :=
                 getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm10]
               rw [hgu10, hr10 .x15]; exact heq9,
            fun r hr => (hr10 r).trans ((hothw9 r ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩).trans (hotht r hr))⟩
        · obtain ⟨w10, rw10, hpc10, hm10, hr10⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpcw9) hpcw9
              (by rw [hx16_9eq, hx17_9, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          refine ⟨w10, GuardedRunsLe.of_exact (r19.thenDo rw10),
            by simp only [hnext, ↓reduceIte]; exact hpc10,
            hmow9.trans (MemOnlyIn.of_mem_eq hm10 _ _),
            fun j hj1 hj2 => by
              have : rdW w10 (remPtr + 8 * j) = rdW w9 (remPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hm10]
              rw [this]; exact hremw9 j hj1 hj2,
            (hr10 .x13).trans ((hothw9 .x13 (by decide)).trans hx13t),
            (hr10 .x16).trans hx16_9eq, (hr10 .x17).trans hx17_9,
            by rw [hr10 .x15, hnc_eq]; exact hsh.1,
            by have hgu10 : getU w10 remPtr (t + 1) = getU w9 remPtr (t + 1) :=
                 getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm10]
               rw [hgu10, hr10 .x15]; exact heq9,
            fun r hr => (hr10 r).trans ((hothw9 r ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩).trans (hotht r hr))⟩)
      ⟨by simp only [show 0 < 5 by decide, ↓reduceIte]; exact hpc2,
       MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _,
       fun j _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
       (hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13),
       by rw [hr2 .x16 (by decide), hx16_1, sext12_zero],
       by rw [hx17_2, sext12_ofNat (by decide)],
       by rw [hr2 .x15 (by decide), hr1 .x15 (by decide)]; exact hbit,
       by rw [hr2 .x15 (by decide), hr1 .x15 (by decide), getU_zero, getU_zero]; ring,
       fun r hr => (hr2 r hr.2.2.2.2.2).trans (hr1 r hr.2.2.2.2.1)⟩
  rcases hInv with ⟨hpcv, hmov, _, _, _, _, _, heqv, hothv⟩
  have hpc31 : v.pc = pcAt (base + 31) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcv
  have hc0 : (v.getReg .x15).toNat = 0 := by
    have hlt320 : 2 * getU u remPtr 5 + (u.getReg .x15).toNat < 2 ^ 320 := by
      have h320 : 2 ^ 320 = 2 ^ 64 * 2 ^ 256 := by rw [show (320 : Nat) = 64 + 256 by decide, Nat.pow_add]
      have h64 : 3 ≤ 2 ^ 64 := by decide
      have hpos : 0 < 2 ^ 256 := Nat.two_pow_pos 256
      rw [h320]
      have haux : ∀ (r b P Q : Nat), r < P → b ≤ 1 → 0 < P → 3 ≤ Q → 2 * r + b < Q * P := by
        intro r b P Q hr hb hP hQ; nlinarith
      exact haux (getU u remPtr 5) (u.getReg .x15).toNat (2 ^ 256) (2 ^ 64) hremLt hbit hpos h64
    rw [show 64 * 5 = 320 by decide] at heqv
    by_contra hne
    have hge : 2 ^ 320 ≤ (v.getReg .x15).toNat * 2 ^ 320 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    exact absurd (lt_of_le_of_lt (le_trans hge (Nat.le_add_left _ _)) (by rw [heqv]; exact hlt320)) (lt_irrefl _)
  rw [hc0, Nat.zero_mul, Nat.add_zero] at heqv
  exact ⟨v, ((GuardedRunsLe.of_exact (ru1.thenDo ru2)).thenDo rv).mono (by decide) (by decide),
    hpc31, hmov, heqv, hothv⟩

/-- Helper 4: Phase C (`[31..43] → 44` if `p ≤ rem` else `71`, `≤ 44` steps, zero memory writes). -/
theorem udiv_phaseC {regions : MemoryRegions} {image : Image}
    {base pPtr remPtr : Nat} {v : State}
    (hslice : SliceAt image base udivrem6x4Code)
    (hpBuf : BufOk regions image pPtr 4 false)
    (hremBuf : BufOk regions image remPtr 5 false)
    (hpc : v.pc = pcAt (base + 31))
    (hx11 : v.getReg .x11 = BitVec.ofNat 64 pPtr)
    (hx13 : v.getReg .x13 = BitVec.ofNat 64 remPtr) :
    ∃ w : State, GuardedRunsLe regions image v w 44 44 ∧
      w.pc = (if getU v pPtr 4 ≤ getU v remPtr 5 then pcAt (base + 44) else pcAt (base + 71)) ∧
      w.mem = v.mem ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 → w.getReg r = v.getReg r) := by
  have haddr4 : v.getReg .x13 + signExtend12 (BitVec.ofNat 12 32) = BitVec.ofNat 64 (remPtr + 8 * 4) := by
    rw [hx13, bv64_add_sext12_nat (by decide)]
  obtain ⟨v1, rv1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpc)
      hpc hremBuf (by decide) haddr4 (by decide)
  have hrem5 : getU v remPtr 5 = getU v remPtr 4 + (rdW v (remPtr + 8 * 4)).toNat * 2 ^ 256 :=
    getU_succ v remPtr 4
  have hpLt := getU_lt v pPtr 4
  by_cases htop : rdW v (remPtr + 8 * 4) ≠ 0#64
  · have hpos : 0 < (rdW v (remPtr + 8 * 4)).toNat := by
      by_contra h0; exact htop (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
    have hge : getU v pPtr 4 ≤ getU v remPtr 5 := by omega
    obtain ⟨v2, rv2, hpc2, hm2, hr2⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpc1) hpc1
        (by rw [hx5_1, getReg_x0]; exact htop) (pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨v2, (GuardedRunsLe.of_exact (rv1.thenDo rv2)).mono (by decide) (by decide),
      by simp only [hge, ↓reduceIte]; exact hpc2, hm2.trans hm1,
      fun r hr => (hr2 r).trans (hr1 r hr.1)⟩
  · have htop0 : rdW v (remPtr + 8 * 4) = 0#64 := Classical.not_not.mp htop
    have hremEq4 : getU v remPtr 5 = getU v remPtr 4 := by
      rw [hrem5, htop0, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
    obtain ⟨v2, rv2, hpc2, hm2, hr2⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpc1) hpc1
        (by rw [hx5_1, htop0, getReg_x0])
    obtain ⟨v3, rv3, hpc3, hm3, hx16_3, hr3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpc2) hpc2 (by decide)
    have hloop : ∀ (t : Nat) (ht : t ≤ 4) (st : State),
        st.pc = pcAt (base + 34) → st.mem = v.mem →
        st.getReg .x16 = BitVec.ofNat 64 t →
        (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 → st.getReg r = v.getReg r) →
        ∃ w : State, GuardedRunsLe regions image st w (1 + 10 * t) (1 + 10 * t) ∧
          w.pc = (if getU v pPtr t ≤ getU v remPtr t then pcAt (base + 44) else pcAt (base + 71)) ∧
          w.mem = v.mem ∧
          (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 → w.getReg r = v.getReg r) := by
      intro t
      induction t with
      | zero =>
        intro _ st hpcst hmst hx16st hothst
        obtain ⟨w, rw1, hpcw, hmw, hrw⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpcst) hpcst
            (by rw [hx16st, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
        exact ⟨w, (GuardedRunsLe.of_exact rw1).mono (by omega) (by omega),
          by rw [getU_zero, getU_zero]; simp only [le_refl, ↓reduceIte]; exact hpcw, hmw.trans hmst,
          fun r hr => (hrw r).trans (hothst r hr)⟩
      | succ m ih =>
        intro hm st hpcst hmst hx16st hothst
        have hne0 : st.getReg .x16 ≠ st.getReg .x0 := by
          rw [hx16st, getReg_x0]; intro h; have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
        obtain ⟨u1, ru1, hpc1, hm1, hr1⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpcst) hpcst hne0
        obtain ⟨u2, ru2, hpc2, hm2, hx16_2, hr2⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpc1) hpc1 (by decide)
        obtain ⟨u3, ru3, hpc3, hm3, hx5_3, hr3⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpc2) hpc2 (by decide)
        obtain ⟨u4, ru4, hpc4, hm4, hx6_4, hr4⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpc3) hpc3 (by decide)
        have hx16_2eq : u2.getReg .x16 = BitVec.ofNat 64 m := by
          rw [hx16_2, hr1 .x16, hx16st]; exact bv64_sub_one (by omega) (by omega)
        have hx5_3eq : u3.getReg .x5 = BitVec.ofNat 64 (8 * m) := by
          rw [hx5_3, hx16_2eq]; exact slli3_eq_mul8 (by omega)
        have haddrR : u4.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (remPtr + 8 * m) := by
          rw [sext12_zero, BitVec.add_zero, hx6_4, hr3 .x13 (by decide), hr2 .x13 (by decide),
              hr1 .x13, hothst .x13 (by decide), hx13, hx5_3eq, bv64_add]
        obtain ⟨u5, ru5, hpc5, hm5, hx28_5, hr5⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpc4)
            hpc4 hremBuf (by omega) haddrR (by decide)
        obtain ⟨u6, ru6, hpc6, hm6, hx7_6, hr6⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpc5) hpc5 (by decide)
        have haddrP : u6.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pPtr + 8 * m) := by
          rw [sext12_zero, BitVec.add_zero, hx7_6, hr5 .x11 (by decide), hr4 .x11 (by decide),
              hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11, hothst .x11 (by decide), hx11,
              hr5 .x5 (by decide), hr4 .x5 (by decide), hx5_3eq, bv64_add]
        obtain ⟨u7, ru7, hpc7, hm7, hx29_7, hr7⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpc6)
            hpc6 hpBuf (by omega) haddrP (by decide)
        have r17 := (((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7
        have hm7v : u7.mem = v.mem :=
          hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hmst))))))
        have hoth7 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 → u7.getReg r = v.getReg r := fun r hr =>
          (hr7 r hr.2.2.2.2.2).trans ((hr6 r hr.2.2.1).trans ((hr5 r hr.2.2.2.2.1).trans ((hr4 r hr.2.1).trans
            ((hr3 r hr.1).trans ((hr2 r hr.2.2.2.1).trans ((hr1 r).trans (hothst r hr)))))))
        have hr_eq : u7.getReg .x28 = rdW v (remPtr + 8 * m) := by
          rw [hr7 .x28 (by decide), hr6 .x28 (by decide), hx28_5]
          unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1, hmst]
        have hp_eq : u7.getReg .x29 = rdW v (pPtr + 8 * m) := by
          rw [hx29_7]; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1, hmst]
        have hpm := getU_lt v pPtr m; have hrm := getU_lt v remPtr m
        by_cases hlt : (rdW v (remPtr + 8 * m)).toNat < (rdW v (pPtr + 8 * m)).toNat
        · have hnotle : ¬(getU v pPtr (m + 1) ≤ getU v remPtr (m + 1)) := by
            rw [getU_succ, getU_succ]
            have h1 : ((rdW v (remPtr + 8 * m)).toNat + 1) * 2 ^ (64 * m) ≤ (rdW v (pPtr + 8 * m)).toNat * 2 ^ (64 * m) :=
              Nat.mul_le_mul_right _ (by omega)
            linarith only [h1, hrm]
          obtain ⟨u8, ru8, hpc8, hm8, hr8⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpc7) hpc7
              (by rw [hr_eq, hp_eq]; exact hlt) (pcAt_br base (by omega) (by decide) (by decide))
          exact ⟨u8, (GuardedRunsLe.of_exact (r17.thenDo ru8)).mono (by omega) (by omega),
            by simp only [hnotle, ↓reduceIte]; exact hpc8, hm8.trans hm7v,
            fun r hr => (hr8 r).trans (hoth7 r hr)⟩
        · obtain ⟨u8, ru8, hpc8, hm8, hr8⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpc7) hpc7
              (by rw [hr_eq, hp_eq]; omega)
          by_cases hgt : (rdW v (pPtr + 8 * m)).toNat < (rdW v (remPtr + 8 * m)).toNat
          · have hle : getU v pPtr (m + 1) ≤ getU v remPtr (m + 1) := by
              rw [getU_succ, getU_succ]
              have h1 : ((rdW v (pPtr + 8 * m)).toNat + 1) * 2 ^ (64 * m) ≤ (rdW v (remPtr + 8 * m)).toNat * 2 ^ (64 * m) :=
                Nat.mul_le_mul_right _ (by omega)
              linarith only [h1, hpm]
            obtain ⟨u9, ru9, hpc9, hm9, hr9⟩ :=
              step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpc8) hpc8
                (by rw [hr8 .x29, hp_eq, hr8 .x28, hr_eq]; exact hgt)
                (pcAt_br base (by omega) (by decide) (by decide))
            exact ⟨u9, (GuardedRunsLe.of_exact ((r17.thenDo ru8).thenDo ru9)).mono (by omega) (by omega),
              by simp only [hle, ↓reduceIte]; exact hpc9, hm9.trans (hm8.trans hm7v),
              fun r hr => (hr9 r).trans ((hr8 r).trans (hoth7 r hr))⟩
          · have heqm : (rdW v (pPtr + 8 * m)).toNat = (rdW v (remPtr + 8 * m)).toNat := by omega
            obtain ⟨u9, ru9, hpc9, hm9, hr9⟩ :=
              step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpc8) hpc8
                (by rw [hr8 .x29, hp_eq, hr8 .x28, hr_eq]; omega)
            obtain ⟨u10, ru10, hpc10, hm10, hr10⟩ :=
              step_j_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpc9) hpc9
                (pcAt_jl base (by omega) (by decide) (by decide))
            have hx16_10 : u10.getReg .x16 = BitVec.ofNat 64 m :=
              (hr10 .x16).trans ((hr9 .x16).trans ((hr8 .x16).trans ((hr7 .x16 (by decide)).trans
                ((hr6 .x16 (by decide)).trans ((hr5 .x16 (by decide)).trans ((hr4 .x16 (by decide)).trans
                  ((hr3 .x16 (by decide)).trans hx16_2eq)))))))
            obtain ⟨w, rw_ih, hpcw, hmw, hothw⟩ :=
              ih (by omega) u10 hpc10 (hm10.trans (hm9.trans (hm8.trans hm7v))) hx16_10
                (fun r hr => (hr10 r).trans ((hr9 r).trans ((hr8 r).trans (hoth7 r hr))))
            have hiff : getU v pPtr (m + 1) ≤ getU v remPtr (m + 1) ↔ getU v pPtr m ≤ getU v remPtr m := by
              rw [getU_succ, getU_succ, heqm]; omega
            refine ⟨w, ((GuardedRunsLe.of_exact (((r17.thenDo ru8).thenDo ru9).thenDo ru10)).thenDo rw_ih).mono
                (by omega) (by omega),
              by rw [hpcw]; simp only [hiff], hmw, hothw⟩
    obtain ⟨w, rwL, hpcw, hmw, hothw⟩ :=
      hloop 4 (le_refl _) v3 hpc3 (hm3.trans (hm2.trans hm1)) (by rw [hx16_3, sext12_ofNat (by decide)])
        (fun r hr => (hr3 r hr.2.2.2.1).trans ((hr2 r).trans (hr1 r hr.1)))
    exact ⟨w, ((GuardedRunsLe.of_exact ((rv1.thenDo rv2).thenDo rv3)).thenDo rwL).mono (by decide) (by decide),
      by rw [hremEq4]; exact hpcw, hmw, hothw⟩


end Submission.Tower
