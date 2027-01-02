import Submission.Compressor.Common.StepLib
import Submission.Compressor.Primal.Layout

/-!
# Verified Relocatable Multi-Limb Restoring Unsigned Division (`biDivRemUCode`)

100% relocatable over abstract `(image : Image)` and `(base : Nat)` via `SliceAt`,
depending ONLY on `Compressor.Common.StepLib` (zero dependency on `BigInt*`):
- `biDivRemUCode` (89 instructions, `O(64 * L_n * L_d)` cycles):
  Computes exact unsigned quotient and remainder for ANY `L_n`-limb dividend `N`
  and ANY positive `L_d`-limb divisor `D`:
  - `getU s' quot L_n = getU s num L_n / getU s den L_d`
  - `getU s' rem (L_d + 1) = getU s num L_n % getU s den L_d`
  - `getU s' rem L_d = getU s num L_n % getU s den L_d`
- Preserves ALL `IsCalleeSaved` registers (`ra, s0..s11`), touches ONLY `quot` and `rem`.
- Shared by `PrefixFloor.lean` (scaling `d_tilde[i] = round(2^(64*L_res)*H*R_fl[i]/M)`)
  and `Lift.lean` (exact upper-triangular back-substitution `z_i = rhs / Z_{ii}`).
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Relocatable Sub-Blocks & Full `biDivRemUCode` (89 instrs)
-- =====================================================================

/-- Sub-block 1 (12 instrs): shifts `rem[0..L_d]` left by 1 bit and inserts `x16 ∈ {0, 1}`
at bit 0. Inputs: `x11 = rem`, `x16 = bit`, `x17 = L_d + 1`. Preserves all `IsNotTemp`. -/
def divShl1AddBitCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  k = 0
  , .base (.ADDI .x6  .x16 (0 : BitVec 12))          -- 1:  carry = bit
  , .base (.BGEU .x5  .x17 (relBranchOff 2 12))      -- 2:  if k >= L_d + 1 done (12)
  , .base (.SLLI .x7  .x5  (3#6))                    -- 3:  8 * k
  , .base (.ADD  .x7  .x11 .x7)                      -- 4:  rem + 8 * k
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 5:  w = rem[k]
  , .base (.SLLI .x29 .x28 (1#6))                    -- 6:  w << 1
  , .base (.OR   .x29 .x29 .x6)                      -- 7:  (w << 1) | carry
  , .base (.SD   .x7  .x29 (0 : BitVec 12))          -- 8:  rem[k] = ...
  , .base (.SRLI .x6  .x28 (63#6))                   -- 9:  carry' = w >>> 63
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 10: k++
  , .base (.JAL  .x0  (relJalOff 11 2))              -- 11: goto 2
  ]

/-- Sub-block 2 (17 instrs): sets `x16 = 1` iff `getU rem (L_d + 1) ≥ getU den L_d`, else `0`.
Inputs: `x11 = rem`, `x13 = den`, `x15 = L_d`. Preserves all `IsNotTemp` except `x16` and memory. -/
def divCmpGeCode : List Instruction :=
  [ .base (.ADDI .x16 .x0  (1 : BitVec 12))          -- 0:  ge = 1
  , .base (.SLLI .x6  .x15 (3#6))                    -- 1:  8 * L_d
  , .base (.ADD  .x7  .x11 .x6)                      -- 2:  rem + 8 * L_d
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 3:  top = rem[L_d]
  , .base (.BNE  .x28 .x0  (relBranchOff 4 17))      -- 4:  if top != 0 goto 17 (ge = 1)
  , .base (.ADDI .x5  .x15 (0 : BitVec 12))          -- 5:  k = L_d
  , .base (.BEQ  .x5  .x0  (relBranchOff 6 17))      -- 6:  if k == 0 goto 17 (ge = 1)
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 7:  k--
  , .base (.SLLI .x6  .x5  (3#6))                    -- 8:  8 * k
  , .base (.ADD  .x7  .x11 .x6)                      -- 9:  rem + 8 * k
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 10: a = rem[k]
  , .base (.ADD  .x7  .x13 .x6)                      -- 11: den + 8 * k
  , .base (.LD   .x29 .x7  (0 : BitVec 12))          -- 12: b = den[k]
  , .base (.BLTU .x28 .x29 (relBranchOff 13 16))     -- 13: if a < b goto 16 (ge = 0)
  , .base (.BLTU .x29 .x28 (relBranchOff 14 17))     -- 14: if b < a goto 17 (ge = 1)
  , .base (.JAL  .x0  (relJalOff 15 6))              -- 15: goto 6
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))          -- 16: ge = 0
  ]

/-- Sub-block 3 (23 instrs): if `x16 != 0`, subtracts `den[0..L_d-1]` from `rem[0..L_d]`
in-place. Inputs: `x11 = rem`, `x13 = den`, `x15 = L_d`, `x16 = ge`. Preserves all `IsNotTemp`. -/
def divSubIfGeCode : List Instruction :=
  [ .base (.BEQ  .x16 .x0  (relBranchOff 0 23))      -- 0:  if ge == 0 skip (23)
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 1:  k = 0
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 2:  borrow = 0
  , .base (.BGEU .x5  .x15 (relBranchOff 3 18))      -- 3:  if k >= L_d goto 18
  , .base (.SLLI .x7  .x5  (3#6))                    -- 4:  8 * k
  , .base (.ADD  .x28 .x11 .x7)                      -- 5:  rem + 8 * k
  , .base (.LD   .x28 .x28 (0 : BitVec 12))          -- 6:  a = rem[k]
  , .base (.ADD  .x29 .x13 .x7)                      -- 7:  den + 8 * k
  , .base (.LD   .x29 .x29 (0 : BitVec 12))          -- 8:  b = den[k]
  , .base (.SLTU .x31 .x28 .x29)                     -- 9:  b1 = a < b
  , .base (.SUB  .x30 .x28 .x29)                     -- 10: d1 = a - b
  , .base (.SLTU .x29 .x30 .x6)                      -- 11: b2 = d1 < borrow
  , .base (.SUB  .x28 .x30 .x6)                      -- 12: d2 = d1 - borrow
  , .base (.OR   .x6  .x31 .x29)                     -- 13: borrow'
  , .base (.ADD  .x7  .x11 .x7)                      -- 14: rem + 8 * k
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 15: rem[k] = d2
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 16: k++
  , .base (.JAL  .x0  (relJalOff 17 3))              -- 17: goto 3
  , .base (.SLLI .x7  .x15 (3#6))                    -- 18: 8 * L_d
  , .base (.ADD  .x7  .x11 .x7)                      -- 19: rem + 8 * L_d
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 20: top = rem[L_d]
  , .base (.SUB  .x28 .x28 .x6)                      -- 21: top' = top - borrow
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 22: rem[L_d] = top'
  ]

/-- Full relocatable restoring unsigned multi-limb division (89 instrs).
Args: `x10 = quot[L_n]`, `x11 = rem[L_d + 1]`, `x12 = num[L_n]`, `x13 = den[L_d]`,
`x14 = L_n`, `x15 = L_d`. Preserves ALL `IsCalleeSaved` (`ra, s0..s11`), returns via `ret`. -/
def biDivRemUCode : List Instruction :=
  -- Init (0..15): zero quot[0..L_n-1], zero rem[0..L_d], set x17 = L_d + 1, x14 = 64 * L_n
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  k = 0
  , .base (.BGEU .x5  .x14 (relBranchOff 1 7))       -- 1:  if k >= L_n goto 7
  , .base (.SLLI .x6  .x5  (3#6))                    -- 2:  8 * k
  , .base (.ADD  .x6  .x10 .x6)                      -- 3:  quot + 8 * k
  , .base (.SD   .x6  .x0  (0 : BitVec 12))          -- 4:  quot[k] = 0
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 5:  k++
  , .base (.JAL  .x0  (relJalOff 6 1))               -- 6:  goto 1
  , .base (.ADDI .x17 .x15 (1 : BitVec 12))          -- 7:  x17 = L_d + 1
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 8:  k = 0
  , .base (.BGEU .x5  .x17 (relBranchOff 9 15))      -- 9:  if k >= L_d + 1 goto 15
  , .base (.SLLI .x6  .x5  (3#6))                    -- 10: 8 * k
  , .base (.ADD  .x6  .x11 .x6)                      -- 11: rem + 8 * k
  , .base (.SD   .x6  .x0  (0 : BitVec 12))          -- 12: rem[k] = 0
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 13: k++
  , .base (.JAL  .x0  (relJalOff 14 9))              -- 14: goto 9
  , .base (.SLLI .x14 .x14 (6#6))                    -- 15: x14 = 64 * L_n
  -- Outer loop header + extract bit m of num (16..24)
  , .base (.BEQ  .x14 .x0  (relBranchOff 16 88))     -- 16: if rem_bits == 0 goto 88 (ret)
  , .base (.ADDI .x14 .x14 (BitVec.ofInt 12 (-1)))   -- 17: m = rem_bits - 1
  , .base (.SRLI .x5  .x14 (6#6))                    -- 18: limb = m / 64
  , .base (.SLLI .x6  .x5  (3#6))                    -- 19: 8 * limb
  , .base (.ADD  .x6  .x12 .x6)                      -- 20: num + 8 * limb
  , .base (.LD   .x6  .x6  (0 : BitVec 12))          -- 21: num[limb]
  , .base (.ANDI .x7  .x14 (63 : BitVec 12))         -- 22: boff = m % 64
  , .base (.SRL  .x16 .x6  .x7)                      -- 23: num[limb] >>> boff
  , .base (.ANDI .x16 .x16 (1 : BitVec 12))          -- 24: bit = (num[limb] >>> boff) & 1
  ] ++
  -- 25..36: rem := 2 * rem + bit (12 instrs)
  divShl1AddBitCode ++
  -- 37..53: ge := (rem >= den) (17 instrs)
  divCmpGeCode ++
  -- 54..76: if ge != 0, rem -= den (23 instrs)
  divSubIfGeCode ++
  -- 77..88: if ge != 0, quot |= (1 << m); loop; ret (12 instrs)
  [ .base (.BEQ  .x16 .x0  (relBranchOff 77 87))     -- 77: if ge == 0 goto 87
  , .base (.SRLI .x5  .x14 (6#6))                    -- 78: limb = m / 64
  , .base (.SLLI .x5  .x5  (3#6))                    -- 79: 8 * limb
  , .base (.ADD  .x5  .x10 .x5)                      -- 80: quot + 8 * limb
  , .base (.ANDI .x6  .x14 (63 : BitVec 12))         -- 81: boff = m % 64
  , .base (.ADDI .x7  .x0  (1 : BitVec 12))          -- 82: 1
  , .base (.SLL  .x7  .x7  .x6)                      -- 83: mask = 1 << boff
  , .base (.LD   .x28 .x5  (0 : BitVec 12))          -- 84: quot[limb]
  , .base (.OR   .x28 .x28 .x7)                      -- 85: quot[limb] | mask
  , .base (.SD   .x5  .x28 (0 : BitVec 12))          -- 86: quot[limb] = ...
  , .base (.JAL  .x0  (relJalOff 87 16))             -- 87: goto 16
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 88: ret
  ]

theorem divShl1AddBitCode_encodable : divShl1AddBitCode.all isEncodable = true := by decide
theorem divCmpGeCode_encodable : divCmpGeCode.all isEncodable = true := by decide
theorem divSubIfGeCode_encodable : divSubIfGeCode.all isEncodable = true := by decide
theorem biDivRemUCode_encodable : biDivRemUCode.all isEncodable = true := by decide

-- =====================================================================
-- Section 2: Bitwise & Borrow Arithmetic Helpers
-- =====================================================================

private theorem bv64_shl1_or_carry (w : BitVec 64) {c : Nat} (hc : c ≤ 1) :
    ((w <<< (1#6).toNat) ||| BitVec.ofNat 64 c).toNat +
      (w >>> (63#6).toNat).toNat * 2 ^ 64 = 2 * w.toNat + c := by
  have hw := w.isLt
  have h1 : (w <<< (1#6).toNat).toNat = (w.toNat * 2) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, show (1#6).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one]
  have h2 : (w >>> (63#6).toNat).toNat = w.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, show (63#6).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
  have hor : ((w <<< (1#6).toNat) ||| BitVec.ofNat 64 c).toNat =
      (w.toNat * 2) % 2 ^ 64 + c := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.toNat_or, Nat.testBit_or, h1, bv64_toNat_eq (by omega)]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have heven : ((w.toNat * 2) % 2 ^ 64) % 2 = 0 := by omega
      rw [heven, show ((w.toNat * 2) % 2 ^ 64 + c) % 2 = c % 2 by omega]
      rfl
    | succ j =>
      have hc0 : c.testBit (j + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : c / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt hc (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_self_pow (Nat.succ_ne_zero j) 2)))
        rw [this, Nat.zero_mod]; rfl
      rw [hc0, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : ((w.toNat * 2) % 2 ^ 64 + c) / 2 ^ (j + 1) = ((w.toNat * 2) % 2 ^ 64) / 2 ^ (j + 1) := by
        have h2e : ((w.toNat * 2) % 2 ^ 64) % 2 = 0 := by omega
        have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ']
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            show ((w.toNat * 2) % 2 ^ 64 + c) / 2 = ((w.toNat * 2) % 2 ^ 64) / 2 by omega]
      rw [hdiv]
  rw [hor, h2]; omega

private theorem bv64_or_pow2_of_bit0 {w : BitVec 64} {b : Nat} (hb : b < 64)
    (hz : (w.toNat / 2 ^ b) % 2 = 0) :
    (w ||| BitVec.ofNat 64 (2 ^ b)).toNat = w.toNat + 2 ^ b := by
  have hp : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_or, Nat.testBit_or, bv64_toNat_eq hp, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i b with hlt | rfl | hgt
  · simp only [show b ≠ i by omega, decide_false, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq]
    have hdvd : 2 ^ (i + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨c, hc⟩ := hdvd
    have hdiv : (w.toNat + 2 ^ b) / 2 ^ i = w.toNat / 2 ^ i + 2 * c := by
      rw [hc, show 2 ^ (i + 1) * c = (2 * c) * 2 ^ i by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (by positivity)]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · simp only [decide_true, Bool.or_true, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (w.toNat + 2 ^ i) / 2 ^ i = w.toNat / 2 ^ i + 1 := by
      rw [show w.toNat + 2 ^ i = w.toNat + 1 * 2 ^ i by ring,
          Nat.add_mul_div_right _ _ (by positivity)]
    rw [hdiv]; exact (decide_eq_true (by omega)).symm
  · simp only [show b ≠ i by omega, decide_false, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ b * (2 * 2 ^ (i - b - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have hdiv : (w.toNat + 2 ^ b) / 2 ^ i = w.toNat / 2 ^ i := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          show w.toNat + 2 ^ b = w.toNat + 1 * 2 ^ b by ring,
          Nat.add_mul_div_right _ _ (by positivity),
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          show (w.toNat / 2 ^ b + 1) / 2 = w.toNat / 2 ^ b / 2 by omega]
    rw [hdiv]

private theorem sub_borrow_step (a b br : BitVec 64) (hbr : br.toNat ≤ 1) :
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
      have hge : b.toNat ≤ a.toNat :=
        Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl]; omega
  have h2 : (a - b - br).toNat + br.toNat =
      (a - b).toNat + (if BitVec.ult (a - b) br then 1#64 else 0#64).toNat * 2 ^ 64 := by
    have hd1 := (a - b).isLt
    by_cases h : BitVec.ult (a - b) br = true
    · simp only [h, ↓reduceIte]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
    · have hf : BitVec.ult (a - b) br = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hge : br.toNat ≤ (a - b).toNat :=
        Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl]; omega
  by_cases hb1 : BitVec.ult a b = true <;>
  by_cases hb2 : BitVec.ult (a - b) br = true
  · simp only [hb1, hb2, ↓reduceIte] at h1 h2
    rw [show (1#64).toNat = 1 from rfl] at h1 h2
    have hlt := (a - b - br).isLt; omega
  · have hb2f : BitVec.ult (a - b) br = false := Bool.eq_false_iff.mpr hb2
    simp only [hb1, hb2f, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    rw [show (1#64 ||| 0#64) = 1#64 by decide]
    simp only [show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl] at h1 h2 ⊢; omega
  · have hb1f : BitVec.ult a b = false := Bool.eq_false_iff.mpr hb1
    simp only [hb1f, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    rw [show (0#64 ||| 1#64) = 1#64 by decide]
    simp only [show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl] at h1 h2 ⊢; omega
  · have hb1f : BitVec.ult a b = false := Bool.eq_false_iff.mpr hb1
    have hb2f : BitVec.ult (a - b) br = false := Bool.eq_false_iff.mpr hb2
    simp only [hb1f, hb2f, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    rw [show (0#64 ||| 0#64) = 0#64 by decide]
    rw [show (0#64).toNat = 0 from rfl] at h1 h2 ⊢; omega

private theorem getU_bit_extract {s : State} {ptr L m : Nat} (hm : m < 64 * L) :
    ((rdW s (ptr + 8 * (m / 64))).toNat / 2 ^ (m % 64)) % 2 = (getU s ptr L / 2 ^ m) % 2 := by
  have hlimb : m / 64 < L := by omega
  have hsp1 := getU_split_at s ptr L (m / 64 + 1) (by omega)
  have hsp2 := getU_split_at s ptr (m / 64 + 1) (m / 64) (by omega)
  have hlo : getU s ptr (m / 64) < 2 ^ (64 * (m / 64)) := getU_lt s ptr (m / 64)
  have h1 : getU s (ptr + 8 * (m / 64)) (m / 64 + 1 - m / 64) = (rdW s (ptr + 8 * (m / 64))).toNat := by
    rw [show m / 64 + 1 - m / 64 = 1 by omega, getU_succ, getU_zero, Nat.zero_add,
        Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  rw [h1] at hsp2
  have hval : getU s ptr L = getU s ptr (m / 64) +
      (rdW s (ptr + 8 * (m / 64))).toNat * 2 ^ (64 * (m / 64)) +
      getU s (ptr + 8 * (m / 64 + 1)) (L - (m / 64 + 1)) * 2 ^ (64 * (m / 64 + 1)) := by omega
  have hpowm : 2 ^ m = 2 ^ (64 * (m / 64)) * 2 ^ (m % 64) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpowhi : 2 ^ (64 * (m / 64 + 1)) = 2 ^ (64 * (m / 64)) * (2 ^ (m % 64) * (2 * 2 ^ (63 - m % 64))) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  set hi_part := getU s (ptr + 8 * (m / 64 + 1)) (L - (m / 64 + 1))
  rw [hval, hpowm, hpowhi, ← Nat.div_div_eq_div_mul]
  have hdiv1 : (getU s ptr (m / 64) + (rdW s (ptr + 8 * (m / 64))).toNat * 2 ^ (64 * (m / 64)) +
      hi_part * (2 ^ (64 * (m / 64)) * (2 ^ (m % 64) * (2 * 2 ^ (63 - m % 64))))) / 2 ^ (64 * (m / 64)) =
      (rdW s (ptr + 8 * (m / 64))).toNat + hi_part * (2 ^ (m % 64) * (2 * 2 ^ (63 - m % 64))) := by
    rw [show getU s ptr (m / 64) + (rdW s (ptr + 8 * (m / 64))).toNat * 2 ^ (64 * (m / 64)) +
        hi_part * (2 ^ (64 * (m / 64)) * (2 ^ (m % 64) * (2 * 2 ^ (63 - m % 64)))) =
        getU s ptr (m / 64) + ((rdW s (ptr + 8 * (m / 64))).toNat +
          hi_part * (2 ^ (m % 64) * (2 * 2 ^ (63 - m % 64)))) * 2 ^ (64 * (m / 64)) by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [hdiv1,
      show hi_part * (2 ^ (m % 64) * (2 * 2 ^ (63 - m % 64))) =
        (2 * (hi_part * 2 ^ (63 - m % 64))) * 2 ^ (m % 64) by ring,
      Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]

-- =====================================================================
-- Section 3: Sub-Block Specs (`divShl1AddBit`, `divCmpGe`, `divSubIfGe`)
-- =====================================================================

private theorem divShl1AddBit_spec {regions : MemoryRegions} {image : Image}
    {base rem M bit : Nat} {s : State}
    (hslice : SliceAt image base divShl1AddBitCode)
    (hrem : BufOk regions image rem M true) (hM : M < 2 ^ 58) (hbit : bit ≤ 1)
    (hfit : getU s rem M < 2 ^ (64 * M - 1)) (hMpos : 0 < M)
    (hpc : s.pc = pcAt base)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 bit)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 M) :
    ∃ s' : State, GuardedRunsLe regions image s s' (3 + 10 * M) (3 + 10 * M) ∧
      s'.pc = pcAt (base + 12) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' rem (rem + 8 * M) ∧
      getU s' rem M = 2 * getU s rem M + bit := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_zero] at hx5_1
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 2) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    (st.getReg .x6).toNat ≤ 1 ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, k ≤ j → j < M → rdW st (rem + 8 * j) = rdW s (rem + 8 * j)) ∧
    getU st rem k + (st.getReg .x6).toNat * 2 ^ (64 * k) = 2 * getU s rem k + bit
  have h0 : Inv 0 s2 := ⟨hpc2, (hr2 .x5 (by decide)).trans hx5_1,
    by rw [hx6_2, hr1 .x16 (by decide), hx16, bv64_toNat_eq (by omega)]; exact hbit,
    fun r hr => (hr2 r hr.2.1).trans (hr1 r hr.1),
    fun j _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
    by rw [getU_zero, getU_zero, hx6_2, hr1 .x16 (by decide), hx16, bv64_toNat_eq (by omega)]; omega⟩
  have hstep : ∀ k st, k < M → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 10 10 ∧
        MemOnlyIn st st' rem (rem + 8 * M) ∧ Inv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hx5_k, hc_k, hreg_k, hrem_k, hval_k⟩
    have hlt_k : (st.getReg .x5).toNat < (st.getReg .x17).toNat := by
      rw [hx5_k, (hreg_k .x17 (by decide)).trans hx17, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_k) hpc_k hlt_k
    obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
    have haddr : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x11 (by decide), hrt1 .x11,
          (hreg_k .x11 (by decide)).trans hx11, hx7_2, hrt1 .x5, hx5_k, slli3_eq_mul8' (by omega), bv64_add]
    obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
        hpct3 hrem.toRead hk haddr (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4 (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hx29_6, hrt6⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5 (by decide)
    have haddr_sd : t6.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
      rw [hrt6 .x7 (by decide), hrt5 .x7 (by decide), hrt4 .x7 (by decide)]; exact haddr
    obtain ⟨t7, rt7, hpct7, hrd7_eq, hrd7_ne, hrt7⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct6)
        hpct6 hrem hk haddr_sd
    obtain ⟨t8, rt8, hpct8, hmt8, hx6_8, hrt8⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7) hpct7 (by decide)
    obtain ⟨t9, rt9, hpct9, hmt9, hx5_9, hrt9⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8) hpct8
        (by decide) ((hrt8 .x5 (by decide)).trans ((hrt7 .x5).trans ((hrt6 .x5 (by decide)).trans
          ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans
            ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5_k)))))))) (by decide)
    obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9) hpct9
        (pcAt_jl base (by omega) (by decide) (by decide))
    have r10 := ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10
    have hm_pre : t6.mem = st.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
    have hm_post : t10.mem = t7.mem := hmt10.trans (hmt9.trans hmt8)
    have hmem_step : MemOnlyIn st t10 rem (rem + 8 * M) := fun a ha hdisj => by
      have hne : a ≠ rem + 8 * k := by omega
      calc rdW t10 a = rdW t7 a := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t6 a := hrd7_ne a ha hne
        _ = rdW st a := by unfold rdW MachineState.getMem; rw [hm_pre]
    have hw_eq : t4.getReg .x28 = rdW s (rem + 8 * k) := by
      rw [hx28_4]; unfold rdW MachineState.getMem
      rw [hmt3, hmt2, hmt1]; exact hrem_k k le_rfl hk
    have hc_eq : t5.getReg .x6 = BitVec.ofNat 64 (st.getReg .x6).toNat := by
      rw [hrt5 .x6 (by decide), hrt4 .x6 (by decide), hrt3 .x6 (by decide),
          hrt2 .x6 (by decide), hrt1 .x6, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hwr_eq : rdW t10 (rem + 8 * k) =
        ((rdW s (rem + 8 * k) <<< (1#6).toNat) ||| BitVec.ofNat 64 (st.getReg .x6).toNat) := by
      rw [show rdW t10 (rem + 8 * k) = rdW t7 (rem + 8 * k) by unfold rdW MachineState.getMem; rw [hm_post],
          hrd7_eq, hx29_6, hx29_5, hw_eq, hc_eq]
    have hcar_eq : t10.getReg .x6 = rdW s (rem + 8 * k) >>> (63#6).toNat := by
      rw [hrt10 .x6, hrt9 .x6 (by decide), hx6_8, hrt7 .x28, hrt6 .x28 (by decide),
          hrt5 .x28 (by decide), hw_eq]
    have hcar_le : (t10.getReg .x6).toNat ≤ 1 := by
      rw [hcar_eq, bv64_srli63_msb']; split_ifs <;> decide
    have hgu_k : getU t10 rem k = getU st rem k := getU_congr fun j hj => by
      have hne : rem + 8 * j ≠ rem + 8 * k := by omega
      calc rdW t10 (rem + 8 * j) = rdW t7 (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t6 (rem + 8 * j) := hrd7_ne _ (by have := hrem.lt_pow64; omega) hne
        _ = rdW st (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
    have hsh := bv64_shl1_or_carry (rdW s (rem + 8 * k)) hc_k
    refine ⟨t10, GuardedRunsLe.of_exact r10, hmem_step, hpct10, (hrt10 .x5).trans hx5_9, hcar_le,
      fun r hr => (hrt10 r).trans ((hrt9 r hr.1).trans ((hrt8 r hr.2.1).trans ((hrt7 r).trans
        ((hrt6 r hr.2.2.2.2.1).trans ((hrt5 r hr.2.2.2.2.1).trans ((hrt4 r hr.2.2.2.1).trans
          ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hreg_k r hr)))))))))),
      fun j hjk hjM => ?_, ?_⟩
    · have hne : rem + 8 * j ≠ rem + 8 * k := by omega
      calc rdW t10 (rem + 8 * j) = rdW t7 (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t6 (rem + 8 * j) := hrd7_ne _ (by have := hrem.lt_pow64; omega) hne
        _ = rdW st (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
        _ = rdW s (rem + 8 * j) := hrem_k j (by omega) hjM
    · rw [getU_succ, getU_succ, hgu_k, hwr_eq, hcar_eq,
          show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
      have hmul := congrArg (· * 2 ^ (64 * k)) hsh
      linarith
  obtain ⟨s3, rloop, hmloop, hpc3, hx5_3, hc_3, hreg3, _, hval3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b rem (rem + 8 * M)) (fun st => MemOnlyIn.refl st rem (rem + 8 * M))
      (fun _ _ _ => MemOnlyIn.trans) M hstep h0
  have hge : (s3.getReg .x17).toNat ≤ (s3.getReg .x5).toNat := by
    rw [hx5_3, (hreg3 .x17 (by decide)).trans hx17, bv64_toNat_eq (by omega)]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc3) hpc3 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  have hc0 : (s3.getReg .x6).toNat = 0 := by
    have hpow : 2 ^ (64 * M) = 2 * 2 ^ (64 * M - 1) := by
      have : 64 * M = (64 * M - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    nlinarith [getU_lt s3 rem M]
  refine ⟨sf, (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo
      (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
    hpcf, fun r hr => (hrf r).trans (hreg3 r hr),
    ((MemOnlyIn.of_mem_eq (hm2.trans hm1) rem (rem + 8 * M)).trans hmloop).trans
      (MemOnlyIn.of_mem_eq hmf rem (rem + 8 * M)),
    ?_⟩
  have hgu_sf : getU sf rem M = getU s3 rem M := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]
  rw [hgu_sf]
  rw [hc0, Nat.zero_mul, Nat.add_zero] at hval3
  exact hval3

private theorem divCmpGe_spec {regions : MemoryRegions} {image : Image}
    {base rem den L_d : Nat} {s : State}
    (hslice : SliceAt image base divCmpGeCode)
    (hrem : BufOk regions image rem (L_d + 1) false)
    (hden : BufOk regions image den L_d false)
    (hLd : L_d < 2 ^ 58)
    (hpc : s.pc = pcAt base)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 den)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 L_d) :
    ∃ s' : State, GuardedRunsLe regions image s s' (8 + 11 * L_d) (8 + 11 * L_d) ∧
      s'.pc = pcAt (base + 17) ∧ s'.mem = s.mem ∧
      (∀ r, IsNotTemp r → r ≠ .x16 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x16 = (if getU s den L_d ≤ getU s rem (L_d + 1) then 1#64 else 0#64) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨p1, rp1, hpcp1, hmp1, hx16_1, hrp1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_one] at hx16_1
  obtain ⟨p2, rp2, hpcp2, hmp2, hx6_2, hrp2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcp1) hpcp1 (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx7_3, hrp3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpcp2) hpcp2 (by decide)
  have haddr_top : p3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * L_d) := by
    rw [sext12_zero, BitVec.add_zero, hx7_3, hrp2 .x11 (by decide), hrp1 .x11 (by decide), hx11,
        hx6_2, hrp1 .x15 (by decide), hx15, slli3_eq_mul8' (by omega), bv64_add]
  obtain ⟨p4, rp4, hpcp4, hmp4, hx28_4, hrp4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpcp3)
      hpcp3 hrem (Nat.lt_succ_self L_d) haddr_top (by decide)
  have r_top := ((rp1.thenDo rp2).thenDo rp3).thenDo rp4
  have hm_p4 : p4.mem = s.mem := hmp4.trans (hmp3.trans (hmp2.trans hmp1))
  have htop_val : p4.getReg .x28 = rdW s (rem + 8 * L_d) := by
    rw [hx28_4]; unfold rdW MachineState.getMem; rw [hmp3, hmp2, hmp1]
  have hp4_keep : ∀ r, IsNotTemp r → r ≠ .x16 → p4.getReg r = s.getReg r := fun r hr h16 =>
    (hrp4 r hr.2.2.2.1).trans ((hrp3 r hr.2.2.1).trans ((hrp2 r hr.2.1).trans (hrp1 r h16)))
  have hp4_16 : p4.getReg .x16 = 1#64 :=
    (hrp4 .x16 (by decide)).trans ((hrp3 .x16 (by decide)).trans ((hrp2 .x16 (by decide)).trans hx16_1))
  by_cases htop : (rdW s (rem + 8 * L_d)).toNat ≠ 0
  · have hne0 : p4.getReg .x28 ≠ p4.getReg .x0 := by
      rw [htop_val, getReg_x0]; intro h; exact htop (congrArg BitVec.toNat h)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpcp4) hpcp4 hne0
        (pcAt_br base (by omega) (by decide) (by decide))
    have hge : getU s den L_d ≤ getU s rem (L_d + 1) := by
      rw [getU_succ]
      have hden_lt := getU_lt s den L_d
      have h1 : 1 * 2 ^ (64 * L_d) ≤ (rdW s (rem + 8 * L_d)).toNat * 2 ^ (64 * L_d) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨sf, (GuardedRunsLe.of_exact (r_top.thenDo rf)).mono (by omega) (by omega),
      hpcf, hmf.trans hm_p4, fun r hr h16 => (hrf r).trans (hp4_keep r hr h16), ?_⟩
    rw [hrf .x16, hp4_16]; simp only [hge, ↓reduceIte]
  · have htop0 : (rdW s (rem + 8 * L_d)).toNat = 0 := Classical.not_not.mp htop
    have heq0 : p4.getReg .x28 = p4.getReg .x0 := by
      rw [htop_val, getReg_x0]; exact BitVec.eq_of_toNat_eq htop0
    obtain ⟨p5, rp5, hpcp5, hmp5, hrp5⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpcp4) hpcp4 heq0
    obtain ⟨p6, rp6, hpcp6, hmp6, hx5_6, hrp6⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpcp5) hpcp5 (by decide)
    have hrem_eq : getU s rem (L_d + 1) = getU s rem L_d := by
      rw [getU_succ, htop0, Nat.zero_mul, Nat.add_zero]
    -- Induction on remaining limbs k from L_d down to 0
    have hloop : ∀ k (hk : k ≤ L_d) (st : State),
        st.pc = pcAt (base + 6) → st.mem = s.mem →
        st.getReg .x5 = BitVec.ofNat 64 k →
        st.getReg .x16 = 1#64 →
        (∀ r, IsNotTemp r → r ≠ .x16 → st.getReg r = s.getReg r) →
        ∃ sf : State, GuardedRunsLe regions image st sf (2 + 11 * k) (2 + 11 * k) ∧
          sf.pc = pcAt (base + 17) ∧ sf.mem = s.mem ∧
          (∀ r, IsNotTemp r → r ≠ .x16 → sf.getReg r = s.getReg r) ∧
          sf.getReg .x16 = (if getU s den k ≤ getU s rem k then 1#64 else 0#64) := by
      intro k
      induction k with
      | zero =>
        intro _ st hpc_k hm_k hx5_k hx16_k hreg_k
        have h0 : st.getReg .x5 = st.getReg .x0 := by rw [hx5_k, getReg_x0]
        obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc_k) hpc_k h0
            (pcAt_br base (by omega) (by decide) (by decide))
        refine ⟨sf, (GuardedRunsLe.of_exact rf).mono (by omega) (by omega),
          hpcf, hmf.trans hm_k, fun r hr h16 => (hrf r).trans (hreg_k r hr h16), ?_⟩
        rw [hrf .x16, hx16_k, getU_zero, getU_zero]; rfl
      | succ k ih =>
        intro hk st hpc_k hm_k hx5_k hx16_k hreg_k
        have hne0 : st.getReg .x5 ≠ st.getReg .x0 := by
          rw [hx5_k, getReg_x0]; intro h
          have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
        obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc_k) hpc_k hne0
        obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct1) hpct1 (by decide)
        have hx5_t2 : t2.getReg .x5 = BitVec.ofNat 64 k := by
          rw [hx5_2, hrt1 .x5, hx5_k, bv64_sub_one (by omega) (by omega)]; rfl
        obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct2) hpct2 (by decide)
        obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct3) hpct3 (by decide)
        have h6_off : t3.getReg .x6 = BitVec.ofNat 64 (8 * k) := by rw [hx6_3, hx5_t2, slli3_eq_mul8' (by omega)]
        have hrem_addr : t4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
          rw [sext12_zero, BitVec.add_zero, hx7_4, hrt3 .x11 (by decide), hrt2 .x11 (by decide), hrt1 .x11,
              (hreg_k .x11 (by decide) (by decide)).trans hx11, h6_off, bv64_add]
        obtain ⟨t5, rt5, hpct5, hmt5, hx28_5, hrt5⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct4)
            hpct4 hrem (by omega) hrem_addr (by decide)
        obtain ⟨t6, rt6, hpct6, hmt6, hx7_6, hrt6⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct5) hpct5 (by decide)
        have hden_addr : t6.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (den + 8 * k) := by
          rw [sext12_zero, BitVec.add_zero, hx7_6, hrt5 .x13 (by decide), hrt4 .x13 (by decide),
              hrt3 .x13 (by decide), hrt2 .x13 (by decide), hrt1 .x13,
              (hreg_k .x13 (by decide) (by decide)).trans hx13,
              hrt5 .x6 (by decide), hrt4 .x6 (by decide), h6_off, bv64_add]
        obtain ⟨t7, rt7, hpct7, hmt7, hx29_7, hrt7⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct6)
            hpct6 hden (by omega) hden_addr (by decide)
        have r7 := (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
        have hm7 : t7.mem = s.mem := hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm_k))))))
        have ha_eq : t7.getReg .x28 = rdW s (rem + 8 * k) := by
          rw [hrt7 .x28 (by decide), hrt6 .x28 (by decide), hx28_5]; unfold rdW MachineState.getMem
          rw [hmt4, hmt3, hmt2, hmt1, hm_k]
        have hb_eq : t7.getReg .x29 = rdW s (den + 8 * k) := by
          rw [hx29_7]; unfold rdW MachineState.getMem; rw [hmt6, hmt5, hmt4, hmt3, hmt2, hmt1, hm_k]
        have ht7_keep : ∀ r, IsNotTemp r → r ≠ .x16 → t7.getReg r = s.getReg r := fun r hr h16 =>
          (hrt7 r hr.2.2.2.2.1).trans ((hrt6 r hr.2.2.1).trans ((hrt5 r hr.2.2.2.1).trans
            ((hrt4 r hr.2.2.1).trans ((hrt3 r hr.2.1).trans ((hrt2 r hr.1).trans
              ((hrt1 r).trans (hreg_k r hr h16)))))))
        have ht7_16 : t7.getReg .x16 = 1#64 :=
          (hrt7 .x16 (by decide)).trans ((hrt6 .x16 (by decide)).trans ((hrt5 .x16 (by decide)).trans
            ((hrt4 .x16 (by decide)).trans ((hrt3 .x16 (by decide)).trans ((hrt2 .x16 (by decide)).trans
              ((hrt1 .x16).trans hx16_k))))))
        have hu_r := getU_lt s rem k; have hu_d := getU_lt s den k
        by_cases hlt : (rdW s (rem + 8 * k)).toNat < (rdW s (den + 8 * k)).toNat
        · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct7) hpct7
              (by rw [ha_eq, hb_eq]; exact hlt) (pcAt_br base (by omega) (by decide) (by decide))
          obtain ⟨t9, rt9, hpct9, hmt9, hx16_9, hrt9⟩ :=
            step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct8) hpct8 (by decide)
          rw [sext12_zero] at hx16_9
          have hnot_le : ¬(getU s den (k + 1) ≤ getU s rem (k + 1)) := by
            rw [getU_succ, getU_succ]; nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * k)]
          refine ⟨t9, (GuardedRunsLe.of_exact ((r7.thenDo rt8).thenDo rt9)).mono (by omega) (by omega),
            hpct9, hmt9.trans (hmt8.trans hm7),
            fun r hr h16 => (hrt9 r h16).trans ((hrt8 r).trans (ht7_keep r hr h16)),
            by rw [hx16_9]; simp only [hnot_le, ↓reduceIte]⟩
        · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct7) hpct7
              (by rw [ha_eq, hb_eq]; exact Nat.le_of_not_lt hlt)
          by_cases hgt : (rdW s (den + 8 * k)).toNat < (rdW s (rem + 8 * k)).toNat
          · obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
              step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct8) hpct8
                (by rw [hrt8 .x29, hrt8 .x28, ha_eq, hb_eq]; exact hgt)
                (pcAt_br base (by omega) (by decide) (by decide))
            have hle : getU s den (k + 1) ≤ getU s rem (k + 1) := by
              rw [getU_succ, getU_succ]; nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * k)]
            refine ⟨t9, (GuardedRunsLe.of_exact ((r7.thenDo rt8).thenDo rt9)).mono (by omega) (by omega),
              hpct9, hmt9.trans (hmt8.trans hm7),
              fun r hr h16 => (hrt9 r).trans ((hrt8 r).trans (ht7_keep r hr h16)),
              by rw [hrt9 .x16, hrt8 .x16, ht7_16]; simp only [hle, ↓reduceIte]⟩
          · have heq : (rdW s (rem + 8 * k)).toNat = (rdW s (den + 8 * k)).toNat := by omega
            obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
              step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct8) hpct8
                (by rw [hrt8 .x29, hrt8 .x28, ha_eq, hb_eq]; exact Nat.le_of_not_lt hgt)
            obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
              step_j_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct9) hpct9
                (pcAt_jl base (by omega) (by decide) (by decide))
            have hx5_10 : t10.getReg .x5 = BitVec.ofNat 64 k :=
              (hrt10 .x5).trans ((hrt9 .x5).trans ((hrt8 .x5).trans ((hrt7 .x5 (by decide)).trans
                ((hrt6 .x5 (by decide)).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans
                  ((hrt3 .x5 (by decide)).trans hx5_t2)))))))
            obtain ⟨sf, rf, hpcf, hmf, hregf, hresf⟩ :=
              ih (by omega) t10 hpct10 (hmt10.trans (hmt9.trans (hmt8.trans hm7))) hx5_10
                ((hrt10 .x16).trans ((hrt9 .x16).trans ((hrt8 .x16).trans ht7_16)))
                (fun r hr h16 => (hrt10 r).trans ((hrt9 r).trans ((hrt8 r).trans (ht7_keep r hr h16))))
            refine ⟨sf, ((GuardedRunsLe.of_exact (((r7.thenDo rt8).thenDo rt9).thenDo rt10)).thenDo rf).mono
                (by omega) (by omega),
              hpcf, hmf, hregf, ?_⟩
            rw [hresf, getU_succ, getU_succ, heq]
            have hiff : getU s den k ≤ getU s rem k ↔
                getU s den k + (rdW s (den + 8 * k)).toNat * 2 ^ (64 * k) ≤
                getU s rem k + (rdW s (den + 8 * k)).toNat * 2 ^ (64 * k) := by omega
            simp only [hiff]
    obtain ⟨sf, rloop, hpcf, hmf, hregf, hresf⟩ :=
      hloop L_d le_rfl p6 hpcp6 (hmp6.trans (hmp5.trans hm_p4))
        (hx5_6.trans ((hrp5 .x15).trans ((hp4_keep .x15 (by decide) (by decide)).trans hx15)))
        ((hrp6 .x16 (by decide)).trans ((hrp5 .x16).trans hp4_16))
        (fun r hr h16 => (hrp6 r hr.1).trans ((hrp5 r).trans (hp4_keep r hr h16)))
    refine ⟨sf, ((GuardedRunsLe.of_exact ((r_top.thenDo rp5).thenDo rp6)).thenDo rloop).mono
        (by omega) (by omega),
      hpcf, hmf, hregf, by rw [hresf, hrem_eq]⟩

private theorem divSubIfGe_limb_step {regions : MemoryRegions} {image : Image}
    {base rem den L_d k : Nat} {s st : State}
    (hslice : SliceAt image base divSubIfGeCode)
    (hrem : BufOk regions image rem (L_d + 1) true) (hden : BufOk regions image den L_d false)
    (hdisj : rem + 8 * (L_d + 1) ≤ den ∨ den + 8 * L_d ≤ rem) (hLd : L_d < 2 ^ 58) (hk : k < L_d)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rem) (hx13 : s.getReg .x13 = BitVec.ofNat 64 den)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 L_d)
    (hpc_k : st.pc = pcAt (base + 3)) (hx5_k : st.getReg .x5 = BitVec.ofNat 64 k)
    (hbr_k : (st.getReg .x6).toNat ≤ 1) (hreg_k : ∀ r, IsNotTemp r → st.getReg r = s.getReg r)
    (hrem_k : ∀ j, k ≤ j → j ≤ L_d → rdW st (rem + 8 * j) = rdW s (rem + 8 * j))
    (hden_k : ∀ j, j < L_d → rdW st (den + 8 * j) = rdW s (den + 8 * j))
    (hdiff_k : getU st rem k + getU s den k = getU s rem k + (st.getReg .x6).toNat * 2 ^ (64 * k)) :
    ∃ st', GuardedRunsLe regions image st st' 15 15 ∧
      MemOnlyIn st st' rem (rem + 8 * (L_d + 1)) ∧
      st'.pc = pcAt (base + 3) ∧ st'.getReg .x5 = BitVec.ofNat 64 (k + 1) ∧
      (st'.getReg .x6).toNat ≤ 1 ∧ (∀ r, IsNotTemp r → st'.getReg r = s.getReg r) ∧
      (∀ j, k + 1 ≤ j → j ≤ L_d → rdW st' (rem + 8 * j) = rdW s (rem + 8 * j)) ∧
      (∀ j, j < L_d → rdW st' (den + 8 * j) = rdW s (den + 8 * j)) ∧
      getU st' rem (k + 1) + getU s den (k + 1) = getU s rem (k + 1) + (st'.getReg .x6).toNat * 2 ^ (64 * (k + 1)) := by
  have hlt_k : (st.getReg .x5).toNat < (st.getReg .x15).toNat := by
    rw [hx5_k, (hreg_k .x15 (by decide)).trans hx15, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc_k) hpc_k hlt_k
  obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct2) hpct2 (by decide)
  have h7_off : t2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by rw [hx7_2, hrt1 .x5, hx5_k, slli3_eq_mul8' (by omega)]
  have hrem_addr : t3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx28_3, hrt2 .x11 (by decide), hrt1 .x11, (hreg_k .x11 (by decide)).trans hx11, h7_off, bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct3) hpct3 hrem.toRead (by omega) hrem_addr (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct4) hpct4 (by decide)
  have hden_addr : t5.getReg .x29 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (den + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx29_5, hrt4 .x13 (by decide), hrt3 .x13 (by decide),
        hrt2 .x13 (by decide), hrt1 .x13, (hreg_k .x13 (by decide)).trans hx13, hrt4 .x7 (by decide), hrt3 .x7 (by decide), h7_off, bv64_add]
  obtain ⟨t6, rt6, hpct6, hmt6, hx29_6, hrt6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct5) hpct5 hden hk hden_addr (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx31_7, hrt7⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx30_8, hrt8⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx29_9, hrt9⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct8) hpct8 (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hx28_10, hrt10⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct9) hpct9 (by decide)
  obtain ⟨t11, rt11, hpct11, hmt11, hx6_11, hrt11⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct10) hpct10 (by decide)
  obtain ⟨t12, rt12, hpct12, hmt12, hx7_12, hrt12⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct11) hpct11 (by decide)
  have hsd_addr : t12.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx7_12,
        hrt11 .x11 (by decide), hrt10 .x11 (by decide), hrt9 .x11 (by decide), hrt8 .x11 (by decide), hrt7 .x11 (by decide),
        hrt6 .x11 (by decide), hrt5 .x11 (by decide), hrt4 .x11 (by decide), hrt3 .x11 (by decide), hrt2 .x11 (by decide),
        hrt1 .x11, (hreg_k .x11 (by decide)).trans hx11,
        hrt11 .x7 (by decide), hrt10 .x7 (by decide), hrt9 .x7 (by decide), hrt8 .x7 (by decide), hrt7 .x7 (by decide),
        hrt6 .x7 (by decide), hrt5 .x7 (by decide), hrt4 .x7 (by decide), hrt3 .x7 (by decide), h7_off, bv64_add]
  obtain ⟨t13, rt13, hpct13, hrd13_eq, hrd13_ne, hrt13⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct12) hpct12 hrem (by omega) hsd_addr
  obtain ⟨t14, rt14, hpct14, hmt14, hx5_14, hrt14⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct13) hpct13
      (by decide) ((hrt13 .x5).trans ((hrt12 .x5 (by decide)).trans ((hrt11 .x5 (by decide)).trans ((hrt10 .x5 (by decide)).trans
        ((hrt9 .x5 (by decide)).trans ((hrt8 .x5 (by decide)).trans ((hrt7 .x5 (by decide)).trans ((hrt6 .x5 (by decide)).trans
          ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5_k))))))))))))) (by decide)
  obtain ⟨t15, rt15, hpct15, hmt15, hrt15⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct14) hpct14 (pcAt_jl base (by omega) (by decide) (by decide))
  have r15 := (((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14).thenDo rt15
  have hm_pre : t12.mem = st.mem := hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))))))
  have hm_post : t15.mem = t13.mem := hmt15.trans hmt14
  have hmem_step : MemOnlyIn st t15 rem (rem + 8 * (L_d + 1)) := fun a ha hdisj' => by
    have hne : a ≠ rem + 8 * k := by omega
    calc rdW t15 a = rdW t13 a := by unfold rdW MachineState.getMem; rw [hm_post]
      _ = rdW t12 a := hrd13_ne a ha hne
      _ = rdW st a := by unfold rdW MachineState.getMem; rw [hm_pre]
  have ha_eq : t6.getReg .x28 = rdW s (rem + 8 * k) := by rw [hrt6 .x28 (by decide), hrt5 .x28 (by decide), hx28_4]; unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]; exact hrem_k k le_rfl (by omega)
  have hb_eq : t6.getReg .x29 = rdW s (den + 8 * k) := by rw [hx29_6]; unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]; exact hden_k k hk
  have hbr_t6 : t6.getReg .x6 = st.getReg .x6 := (hrt6 .x6 (by decide)).trans ((hrt5 .x6 (by decide)).trans ((hrt4 .x6 (by decide)).trans ((hrt3 .x6 (by decide)).trans ((hrt2 .x6 (by decide)).trans (hrt1 .x6)))))
  set a := rdW s (rem + 8 * k); set b := rdW s (den + 8 * k); set br := st.getReg .x6
  have hs_sub := sub_borrow_step a b br hbr_k
  have hd2_eq : rdW t15 (rem + 8 * k) = (a - b) - br := by
    rw [show rdW t15 (rem + 8 * k) = rdW t13 (rem + 8 * k) by unfold rdW MachineState.getMem; rw [hm_post],
        hrd13_eq, hrt12 .x28 (by decide), hrt11 .x28 (by decide), hx28_10, hrt9 .x30 (by decide), hx30_8,
        hrt7 .x28 (by decide), ha_eq, hrt7 .x29 (by decide), hb_eq, hrt9 .x6 (by decide), hrt8 .x6 (by decide), hrt7 .x6 (by decide), hbr_t6]
  have hbout_eq : t15.getReg .x6 = (if BitVec.ult a b then 1#64 else 0#64) ||| (if BitVec.ult (a - b) br then 1#64 else 0#64) := by
    rw [hrt15 .x6, hrt14 .x6 (by decide), hrt13 .x6, hrt12 .x6 (by decide), hx6_11,
        hrt10 .x31 (by decide), hrt9 .x31 (by decide), hrt8 .x31 (by decide), hx31_7, ha_eq, hb_eq,
        hrt10 .x29 (by decide), hx29_9, hx30_8, hrt7 .x28 (by decide), ha_eq, hrt7 .x29 (by decide), hb_eq, hrt8 .x6 (by decide), hrt7 .x6 (by decide), hbr_t6]
  have hgu_k : getU t15 rem k = getU st rem k := getU_congr fun j hj => by
    have hne : rem + 8 * j ≠ rem + 8 * k := by omega
    calc rdW t15 (rem + 8 * j) = rdW t13 (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
      _ = rdW t12 (rem + 8 * j) := hrd13_ne _ (by have := hrem.lt_pow64; omega) hne
      _ = rdW st (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
  refine ⟨t15, GuardedRunsLe.of_exact r15, hmem_step, hpct15, (hrt15 .x5).trans hx5_14, by rw [hbout_eq]; exact hs_sub.1,
    fun r hr => (hrt15 r).trans ((hrt14 r hr.1).trans ((hrt13 r).trans ((hrt12 r hr.2.2.1).trans ((hrt11 r hr.2.1).trans
      ((hrt10 r hr.2.2.2.1).trans ((hrt9 r hr.2.2.2.2.1).trans ((hrt8 r hr.2.2.2.2.2.1).trans ((hrt7 r hr.2.2.2.2.2.2).trans
        ((hrt6 r hr.2.2.2.2.1).trans ((hrt5 r hr.2.2.2.2.1).trans ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.2.1).trans
          ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hreg_k r hr))))))))))))))),
    fun j hjk hjL => by
      have hne : rem + 8 * j ≠ rem + 8 * k := by omega
      calc rdW t15 (rem + 8 * j) = rdW t13 (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t12 (rem + 8 * j) := hrd13_ne _ (by have := hrem.lt_pow64; omega) hne
        _ = rdW st (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
        _ = rdW s (rem + 8 * j) := hrem_k j (by omega) hjL,
    fun j hjL => by
      have hne : den + 8 * j ≠ rem + 8 * k := by rcases hdisj with h | h <;> omega
      calc rdW t15 (den + 8 * j) = rdW t13 (den + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t12 (den + 8 * j) := hrd13_ne _ (by have := hden.lt_pow64; omega) hne
        _ = rdW st (den + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
        _ = rdW s (den + 8 * j) := hden_k j hjL,
    ?_⟩
  rw [getU_succ, getU_succ, getU_succ, hgu_k, hd2_eq, hbout_eq, show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
  have hmul := congrArg (· * 2 ^ (64 * k)) hs_sub.2; linarith

private theorem divSubIfGe_spec {regions : MemoryRegions} {image : Image}
    {base rem den L_d : Nat} {s : State} {ge : Bool}
    (hslice : SliceAt image base divSubIfGeCode)
    (hrem : BufOk regions image rem (L_d + 1) true) (hden : BufOk regions image den L_d false)
    (hdisj : rem + 8 * (L_d + 1) ≤ den ∨ den + 8 * L_d ≤ rem) (hLd : L_d < 2 ^ 58)
    (hfit : ge = true → getU s den L_d ≤ getU s rem (L_d + 1))
    (hpc : s.pc = pcAt base) (hx11 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 den) (hx15 : s.getReg .x15 = BitVec.ofNat 64 L_d)
    (hx16 : s.getReg .x16 = if ge then 1#64 else 0#64) :
    ∃ s' : State, GuardedRunsLe regions image s s' (9 + 15 * L_d) (9 + 15 * L_d) ∧
      s'.pc = pcAt (base + 23) ∧ (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' rem (rem + 8 * (L_d + 1)) ∧
      getU s' rem (L_d + 1) = if ge then getU s rem (L_d + 1) - getU s den L_d else getU s rem (L_d + 1) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  cases ge with
  | false =>
    have h0 : s.getReg .x16 = s.getReg .x0 := by rw [hx16, getReg_x0]; rfl
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 h0 (pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨sf, (GuardedRunsLe.of_exact rf).mono (by omega) (by omega), hpcf, fun r _ => hrf r,
      MemOnlyIn.of_mem_eq hmf _ _, getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]⟩
  | true =>
    have hne0 : s.getReg .x16 ≠ s.getReg .x0 := by rw [hx16, getReg_x0]; decide
    obtain ⟨p1, rp1, hpcp1, hmp1, hrp1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hne0
    obtain ⟨p2, rp2, hpcp2, hmp2, hx5_2, hrp2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcp1) hpcp1 (by decide)
    obtain ⟨p3, rp3, hpcp3, hmp3, hx6_3, hrp3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpcp2) hpcp2 (by decide)
    rw [sext12_zero] at hx5_2 hx6_3
    let Inv : Nat → State → Prop := fun k st =>
      st.pc = pcAt (base + 3) ∧ st.getReg .x5 = BitVec.ofNat 64 k ∧ (st.getReg .x6).toNat ≤ 1 ∧
      (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
      (∀ j, k ≤ j → j ≤ L_d → rdW st (rem + 8 * j) = rdW s (rem + 8 * j)) ∧
      (∀ j, j < L_d → rdW st (den + 8 * j) = rdW s (den + 8 * j)) ∧
      getU st rem k + getU s den k = getU s rem k + (st.getReg .x6).toNat * 2 ^ (64 * k)
    have h0 : Inv 0 p3 := ⟨hpcp3, (hrp3 .x5 (by decide)).trans hx5_2,
      by rw [hx6_3, show (0#64).toNat = 0 from rfl]; exact Nat.zero_le 1,
      fun r hr => (hrp3 r hr.2.1).trans ((hrp2 r hr.1).trans (hrp1 r)),
      fun j _ _ => by unfold rdW MachineState.getMem; rw [hmp3, hmp2, hmp1],
      fun j _ => by unfold rdW MachineState.getMem; rw [hmp3, hmp2, hmp1],
      by rw [getU_zero, getU_zero, getU_zero, hx6_3, show (0#64).toNat = 0 from rfl]; decide⟩
    obtain ⟨s3, rloop, hmloop, hpc3, hx5_3, hbr_3, hreg3, hrem3, _, hdiff3⟩ :=
      GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b rem (rem + 8 * (L_d + 1)))
        (fun st => MemOnlyIn.refl st rem (rem + 8 * (L_d + 1))) (fun _ _ _ => MemOnlyIn.trans) L_d
        (fun k st hk ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
          divSubIfGe_limb_step hslice hrem hden hdisj hLd hk hx11 hx13 hx15 h1 h2 h3 h4 h5 h6 h7) h0
    -- Exit loop at 3 -> jump to 18 (update top limb rem[L_d] -= borrow)
    have hge : (s3.getReg .x15).toNat ≤ (s3.getReg .x5).toNat := by
      rw [hx5_3, (hreg3 .x15 (by decide)).trans hx15, bv64_toNat_eq (by omega)]
    obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 hge
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨u2, ru2, hpcu2, hmu2, hx7_u2, hru2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpcu1) hpcu1 (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx7_u3, hru3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpcu2) hpcu2 (by decide)
    have htop_addr : u3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * L_d) := by
      rw [sext12_zero, BitVec.add_zero, hx7_u3, hru2 .x11 (by decide), hru1 .x11,
          (hreg3 .x11 (by decide)).trans hx11, hx7_u2, hru1 .x15, (hreg3 .x15 (by decide)).trans hx15,
          slli3_eq_mul8' (by omega), bv64_add]
    obtain ⟨u4, ru4, hpcu4, hmu4, hx28_u4, hru4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpcu3)
        hpcu3 hrem.toRead (Nat.lt_succ_self L_d) htop_addr (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx28_u5, hru5⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpcu4) hpcu4 (by decide)
    have htop_sd : u5.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * L_d) := by
      rw [hru5 .x7 (by decide), hru4 .x7 (by decide)]; exact htop_addr
    obtain ⟨sf, rsf, hpcf, hrdf_eq, hrdf_ne, hrf⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpcu5)
        hpcu5 hrem (Nat.lt_succ_self L_d) htop_sd
    have htail := ((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo rsf
    have hm_u5 : u5.mem = s3.mem := hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))
    have hmem_tail : MemOnlyIn s3 sf rem (rem + 8 * (L_d + 1)) := fun a ha hdisj' => by
      have hne : a ≠ rem + 8 * L_d := by omega
      calc rdW sf a = rdW u5 a := hrdf_ne a ha hne
        _ = rdW s3 a := by unfold rdW MachineState.getMem; rw [hm_u5]
    have htop_orig : u4.getReg .x28 = rdW s (rem + 8 * L_d) := by
      rw [hx28_u4]; unfold rdW MachineState.getMem; rw [hmu3, hmu2, hmu1]; exact hrem3 L_d le_rfl le_rfl
    have hbr_u4 : u4.getReg .x6 = s3.getReg .x6 :=
      (hru4 .x6 (by decide)).trans ((hru3 .x6 (by decide)).trans ((hru2 .x6 (by decide)).trans (hru1 .x6)))
    have hge_top : (s3.getReg .x6).toNat ≤ (rdW s (rem + 8 * L_d)).toNat := by
      have hfit' := hfit rfl
      rw [getU_succ] at hfit'
      have hlt_s3 := getU_lt s3 rem L_d
      have hpos : 0 < 2 ^ (64 * L_d) := by positivity
      nlinarith
    have htop_new : (rdW sf (rem + 8 * L_d)).toNat =
        (rdW s (rem + 8 * L_d)).toNat - (s3.getReg .x6).toNat := by
      rw [hrdf_eq, hx28_u5, htop_orig, hbr_u4, BitVec.toNat_sub]
      have hlt := (rdW s (rem + 8 * L_d)).isLt; omega
    have hlo_sf : getU sf rem L_d = getU s3 rem L_d := getU_congr fun j hj => by
      have hne : rem + 8 * j ≠ rem + 8 * L_d := by omega
      calc rdW sf (rem + 8 * j) = rdW u5 (rem + 8 * j) := hrdf_ne _ (by have := hrem.lt_pow64; omega) hne
        _ = rdW s3 (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_u5]
    refine ⟨sf, (((GuardedRunsLe.of_exact ((rp1.thenDo rp2).thenDo rp3)).thenDo rloop).thenDo
        (GuardedRunsLe.of_exact htail)).mono (by omega) (by omega),
      hpcf,
      fun r hr => (hrf r).trans ((hru5 r hr.2.2.2.1).trans ((hru4 r hr.2.2.2.1).trans
        ((hru3 r hr.2.2.1).trans ((hru2 r hr.2.2.1).trans ((hru1 r).trans (hreg3 r hr)))))),
      ((MemOnlyIn.of_mem_eq (hmp3.trans (hmp2.trans hmp1)) rem (rem + 8 * (L_d + 1))).trans hmloop).trans hmem_tail,
      ?_⟩
    simp only [↓reduceIte]
    rw [getU_succ, getU_succ, hlo_sf, htop_new]
    have hsub_mul : ((rdW s (rem + 8 * L_d)).toNat - (s3.getReg .x6).toNat) * 2 ^ (64 * L_d) +
        (s3.getReg .x6).toNat * 2 ^ (64 * L_d) = (rdW s (rem + 8 * L_d)).toNat * 2 ^ (64 * L_d) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge_top]
    omega

-- =====================================================================
-- Section 4: Master Relocatable Spec for `biDivRemUCode` (89 instrs)
-- =====================================================================

/-- Registers preserved across `biDivRemUCode` outer loop iterations. -/
private def DivKeep (r : Reg) : Prop :=
  IsCalleeSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x15 ∨ r = .x17

private instance instDecDivKeep (r : Reg) : Decidable (DivKeep r) := by
  unfold DivKeep; infer_instance

/-- Helper: zero-fill loop (`0..6` or `8..14` inside `biDivRemUCode`). -/
private theorem div_zero_loop {regions : MemoryRegions} {image : Image}
    {base off ptr len : Nat} {r_ptr r_len : Reg} {s : State}
    (hslice : SliceAt image base biDivRemUCode)
    (h0 : biDivRemUCode[off]? = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))))
    (h1 : biDivRemUCode[off + 1]? = some (.base (.BGEU .x5 r_len (relBranchOff (off + 1) (off + 7)))))
    (h2 : biDivRemUCode[off + 2]? = some (.base (.SLLI .x6 .x5 (3#6))))
    (h3 : biDivRemUCode[off + 3]? = some (.base (.ADD .x6 r_ptr .x6)))
    (h4 : biDivRemUCode[off + 4]? = some (.base (.SD .x6 .x0 (0 : BitVec 12))))
    (h5 : biDivRemUCode[off + 5]? = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))))
    (h6 : biDivRemUCode[off + 6]? = some (.base (.JAL .x0 (relJalOff (off + 6) (off + 1)))))
    (hoff : off + 7 ≤ biDivRemUCode.length)
    (hbuf : BufOk regions image ptr len true) (hlen : len < 2 ^ 58)
    (hpc : s.pc = pcAt (base + off))
    (hrp : s.getReg r_ptr = BitVec.ofNat 64 ptr) (hrp_nt : IsNotTemp r_ptr)
    (hrl : s.getReg r_len = BitVec.ofNat 64 len) (hrl_nt : IsNotTemp r_len) :
    ∃ s' : State, GuardedRunsLe regions image s s' (2 + 6 * len) (2 + 6 * len) ∧
      s'.pc = pcAt (base + (off + 7)) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' ptr (ptr + 8 * len) ∧
      getU s' ptr len = 0 := by
  have hfetch : ∀ d (hd : d < 7) (instr : Instruction), biDivRemUCode[off + d]? = some instr →
      ∀ st, st.pc = pcAt (base + (off + d)) → fetch image st = some instr := by
    intro d hd instr hsome st hpc'
    have hlt : off + d < biDivRemUCode.length := by omega
    rw [List.getElem?_eq_getElem hlt] at hsome
    exact hslice.fetch_eq hlt (Option.some.inj hsome) hpc'
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (hfetch 0 (by omega) _ h0 s hpc) hpc (by decide)
  rw [sext12_zero] at hx5_1
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + (off + 1)) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    getU st ptr k = 0
  have hinit : Inv 0 s1 := ⟨by rw [hpc1, Nat.add_assoc], hx5_1, fun r hr => hr1 r hr.1, getU_zero s1 ptr⟩
  have hstep : ∀ k st, k < len → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 6 6 ∧
        MemOnlyIn st st' ptr (ptr + 8 * len) ∧ Inv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hx5_k, hreg_k, hgu_k⟩
    have hlt : (st.getReg .x5).toNat < (st.getReg r_len).toNat := by
      rw [hx5_k, (hreg_k r_len hrl_nt).trans hrl, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (hfetch 1 (by omega) _ h1 st hpc_k) hpc_k hlt
    have hpct1' : t1.pc = pcAt (base + (off + 2)) := by rw [hpct1, Nat.add_assoc]
    obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (hfetch 2 (by omega) _ h2 t1 hpct1') hpct1' (by decide)
    have hpct2' : t2.pc = pcAt (base + (off + 3)) := by rw [hpct2, Nat.add_assoc]
    obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
      step_add_ex (regions := regions) (hfetch 3 (by omega) _ h3 t2 hpct2') hpct2' (by decide)
    have hpct3' : t3.pc = pcAt (base + (off + 4)) := by rw [hpct3, Nat.add_assoc]
    have haddr : t3.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx6_3, hrt2 r_ptr hrp_nt.2.1, hrt1 r_ptr,
          (hreg_k r_ptr hrp_nt).trans hrp, hx6_2, hrt1 .x5, hx5_k, slli3_eq_mul8' (by omega), bv64_add]
    obtain ⟨t4, rt4, hpct4, hrd4_eq, hrd4_ne, hrt4⟩ :=
      step_sd_buf_ex (regions := regions) (hfetch 4 (by omega) _ h4 t3 hpct3') hpct3' hbuf hk haddr
    have hpct4' : t4.pc = pcAt (base + (off + 5)) := by rw [hpct4, Nat.add_assoc]
    obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ :=
      step_addi_nat_ex (regions := regions) (hfetch 5 (by omega) _ h5 t4 hpct4') hpct4'
        (by decide) ((hrt4 .x5).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans
          ((hrt1 .x5).trans hx5_k)))) (by decide)
    have hpct5' : t5.pc = pcAt (base + (off + 6)) := by rw [hpct5, Nat.add_assoc]
    obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
      step_j_ex (regions := regions) (hfetch 6 (by omega) _ h6 t5 hpct5') hpct5'
        (pcAt_jl base (by omega) (by omega) (by omega))
    have hm_pre : t3.mem = st.mem := hmt3.trans (hmt2.trans hmt1)
    have hm_post : t6.mem = t4.mem := hmt6.trans hmt5
    have hmem_step : MemOnlyIn st t6 ptr (ptr + 8 * len) := fun a ha hdisj => by
      have hne : a ≠ ptr + 8 * k := by omega
      calc rdW t6 a = rdW t4 a := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t3 a := hrd4_ne a ha hne
        _ = rdW st a := by unfold rdW MachineState.getMem; rw [hm_pre]
    have hgu_k' : getU t6 ptr k = getU st ptr k := getU_congr fun j hj => by
      have hne : ptr + 8 * j ≠ ptr + 8 * k := by omega
      calc rdW t6 (ptr + 8 * j) = rdW t4 (ptr + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t3 (ptr + 8 * j) := hrd4_ne _ (by have := hbuf.lt_pow64; omega) hne
        _ = rdW st (ptr + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
    have hgu_s : getU t6 ptr (k + 1) = 0 := by
      rw [getU_succ, hgu_k', hgu_k,
          show rdW t6 (ptr + 8 * k) = rdW t4 (ptr + 8 * k) by unfold rdW MachineState.getMem; rw [hm_post],
          hrd4_eq, getReg_x0]; simp only [show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
    exact ⟨t6, GuardedRunsLe.of_exact (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6),
      hmem_step, hpct6, (hrt6 .x5).trans hx5_5,
      fun r hr => (hrt6 r).trans ((hrt5 r hr.1).trans ((hrt4 r).trans ((hrt3 r hr.2.1).trans
        ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hreg_k r hr)))))), hgu_s⟩
  obtain ⟨s2, rloop, hmloop, hpc2, hx5_2, hreg2, hgu2⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b ptr (ptr + 8 * len)) (fun st => MemOnlyIn.refl st ptr (ptr + 8 * len))
      (fun _ _ _ => MemOnlyIn.trans) len hstep hinit
  have hge : (s2.getReg r_len).toNat ≤ (s2.getReg .x5).toNat := by
    rw [hx5_2, (hreg2 r_len hrl_nt).trans hrl, bv64_toNat_eq (by omega)]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (hfetch 1 (by omega) _ h1 s2 hpc2) hpc2 hge
      (pcAt_br base (by omega) (by omega) (by omega))
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf)).mono
      (by omega) (by omega),
    hpcf, fun r hr => (hrf r).trans (hreg2 r hr),
    ((MemOnlyIn.of_mem_eq hm1 _ _).trans hmloop).trans (MemOnlyIn.of_mem_eq hmf _ _),
    (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]).trans hgu2⟩

/-- Helper: extract bit `m` of `num` into `x16` (`16..24` in `biDivRemUCode`). -/
private theorem biDivRemU_extract_bit {regions : MemoryRegions} {image : Image}
    {base num L_n L_d m : Nat} {s st : State}
    (hslice : SliceAt image base biDivRemUCode)
    (hnum : BufOk regions image num L_n false) (hLn : L_n < 2 ^ 50) (hm_lt : m < 64 * L_n)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 num)
    (hpc_m : st.pc = pcAt (base + 16))
    (hx14_m : st.getReg .x14 = BitVec.ofNat 64 (m + 1))
    (hx17_m : st.getReg .x17 = BitVec.ofNat 64 (L_d + 1))
    (hkeep_m : ∀ r, DivKeep r → r ≠ .x17 → st.getReg r = s.getReg r)
    (hnum_m : ∀ j, j < L_n → rdW st (num + 8 * j) = rdW s (num + 8 * j)) :
    ∃ a9 : State, GuardedRuns regions image st a9 9 9 ∧
      a9.pc = pcAt (base + 25) ∧ a9.mem = st.mem ∧
      a9.getReg .x14 = BitVec.ofNat 64 m ∧ a9.getReg .x17 = BitVec.ofNat 64 (L_d + 1) ∧
      (∀ r, DivKeep r → r ≠ .x17 → a9.getReg r = s.getReg r) ∧
      a9.getReg .x16 = BitVec.ofNat 64 ((getU s num L_n / 2 ^ m) % 2) := by
  have hne0 : st.getReg .x14 ≠ st.getReg .x0 := by
    rw [hx14_m, getReg_x0]; intro h; have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
  obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc_m) hpc_m hne0
  obtain ⟨a2, ra2, hpca2, hma2, hx14_a2, hra2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpca1) hpca1 (by decide)
  have hx14_val' : a2.getReg .x14 = BitVec.ofNat 64 m := by rw [hx14_a2, hra1 .x14, hx14_m, bv64_sub_one (by omega) (by omega)]; rfl
  obtain ⟨a3, ra3, hpca3, hma3, hx5_a3, hra3⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx6_a4, hra4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpca3) hpca3 (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx6_a5, hra5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpca4) hpca4 (by decide)
  have hlimb_val : a3.getReg .x5 = BitVec.ofNat 64 (m / 64) := by
    rw [hx5_a3, hx14_val', show (6#6).toNat = 6 from rfl]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
  have hnum_addr : a5.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (num + 8 * (m / 64)) := by
    rw [sext12_zero, BitVec.add_zero, hx6_a5, hra4 .x12 (by decide), hra3 .x12 (by decide), hra2 .x12 (by decide), hra1 .x12,
        (hkeep_m .x12 (by decide) (by decide)).trans hx12, hx6_a4, hlimb_val, slli3_eq_mul8' (by omega), bv64_add]
  obtain ⟨a6, ra6, hpca6, hma6, hx6_a6, hra6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpca5) hpca5 hnum (by omega) hnum_addr (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx7_a7, hra7⟩ := step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpca6) hpca6 (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx16_a8, hra8⟩ := step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpca7) hpca7 (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx16_a9, hra9⟩ := step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpca8) hpca8 (by decide)
  have hboff_val : (a7.getReg .x7).toNat = m % 64 := by
    rw [hx7_a7, hra6 .x14 (by decide), hra5 .x14 (by decide), hra4 .x14 (by decide), hra3 .x14 (by decide),
        hx14_val', show signExtend12 63 = BitVec.ofNat 64 63 by decide, BitVec.toNat_and, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]
    exact Nat.and_two_pow_sub_one_eq_mod m 6
  have hbit_eq : a9.getReg .x16 = BitVec.ofNat 64 ((getU s num L_n / 2 ^ m) % 2) := by
    rw [hx16_a9, hx16_a8, hra7 .x6 (by decide), hx6_a6, sext12_one, hboff_val, Nat.mod_eq_of_lt (by omega)]
    have hwd : rdW a5 (num + 8 * (m / 64)) = rdW s (num + 8 * (m / 64)) := by
      unfold rdW MachineState.getMem; rw [hma5, hma4, hma3, hma2, hma1]; exact hnum_m (m / 64) (by omega)
    rw [hwd]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, getU_bit_extract hm_lt, bv64_toNat_eq (by omega)]
  refine ⟨a9, (((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9,
    hpca9, hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))),
    (hra9 .x14 (by decide)).trans ((hra8 .x14 (by decide)).trans ((hra7 .x14 (by decide)).trans ((hra6 .x14 (by decide)).trans
      ((hra5 .x14 (by decide)).trans ((hra4 .x14 (by decide)).trans ((hra3 .x14 (by decide)).trans hx14_val')))))),
    (hra9 .x17 (by decide)).trans ((hra8 .x17 (by decide)).trans ((hra7 .x17 (by decide)).trans ((hra6 .x17 (by decide)).trans
      ((hra5 .x17 (by decide)).trans ((hra4 .x17 (by decide)).trans ((hra3 .x17 (by decide)).trans ((hra2 .x17 (by decide)).trans ((hra1 .x17).trans hx17_m)))))))),
    fun r hr h17 => by
      have hnt : IsNotTemp r ∧ r ≠ .x14 ∧ r ≠ .x16 := by
        rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hra9 r hnt.2.2).trans ((hra8 r hnt.2.2).trans ((hra7 r hnt.1.2.2.1).trans ((hra6 r hnt.1.2.1).trans
        ((hra5 r hnt.1.2.1).trans ((hra4 r hnt.1.2.1).trans ((hra3 r hnt.1.1).trans ((hra2 r hnt.2.1).trans ((hra1 r).trans (hkeep_m r hr h17))))))))),
    hbit_eq⟩

/-- Helper: set quotient bit `m` when `ge = true` (`77..87` in `biDivRemUCode`). -/
private theorem biDivRemU_set_qbit {regions : MemoryRegions} {image : Image}
    {base quot L_n m : Nat} {s d1 : State}
    (hslice : SliceAt image base biDivRemUCode)
    (hquot : BufOk regions image quot L_n true) (hLn : L_n < 2 ^ 50) (hm_lt : m < 64 * L_n)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 quot)
    (hpcd1 : d1.pc = pcAt (base + 77))
    (hd1_14 : d1.getReg .x14 = BitVec.ofNat 64 m)
    (hd1_16 : d1.getReg .x16 = 1#64)
    (hd1_keep : ∀ r, DivKeep r → r ≠ .x17 → d1.getReg r = s.getReg r)
    (hq_bit0 : ((rdW d1 (quot + 8 * (m / 64))).toNat / 2 ^ (m % 64)) % 2 = 0) :
    ∃ e11 : State, GuardedRuns regions image d1 e11 11 11 ∧
      e11.pc = pcAt (base + 16) ∧
      (∀ r, IsNotTemp r → e11.getReg r = d1.getReg r) ∧
      MemOnlyIn d1 e11 quot (quot + 8 * L_n) ∧
      getU e11 quot L_n = getU d1 quot L_n + 2 ^ m := by
  have hne16 : d1.getReg .x16 ≠ d1.getReg .x0 := by rw [hd1_16, getReg_x0]; decide
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 77) (by decide) hpcd1) hpcd1 hne16
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 78) (by decide) hpce1) hpce1 (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx5_e3, hre3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 79) (by decide) hpce2) hpce2 (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx5_e4, hre4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 80) (by decide) hpce3) hpce3 (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx6_e5, hre5⟩ := step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 81) (by decide) hpce4) hpce4 (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx7_e6, hre6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 82) (by decide) hpce5) hpce5 (by decide)
  rw [sext12_one] at hx7_e6
  obtain ⟨e7, re7, hpce7, hme7, hx7_e7, hre7⟩ := step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 83) (by decide) hpce6) hpce6 (by decide)
  have hlimb_e2 : e2.getReg .x5 = BitVec.ofNat 64 (m / 64) := by
    rw [hx5_e2, hre1 .x14, hd1_14, show (6#6).toNat = 6 from rfl]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
  have hqaddr7 : e7.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (quot + 8 * (m / 64)) := by
    rw [hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), sext12_zero, BitVec.add_zero, hx5_e4,
        hre3 .x10 (by decide), hre2 .x10 (by decide), hre1 .x10, (hd1_keep .x10 (by decide) (by decide)).trans hx10,
        hx5_e3, hlimb_e2, slli3_eq_mul8' (by omega), bv64_add]
  obtain ⟨e8, re8, hpce8, hme8, hx28_e8, hre8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 84) (by decide) hpce7) hpce7 hquot.toRead (by omega) hqaddr7 (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx28_e9, hre9⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 85) (by decide) hpce8) hpce8 (by decide)
  have hqaddr9 : e9.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (quot + 8 * (m / 64)) := by
    rw [hre9 .x5 (by decide), hre8 .x5 (by decide)]; exact hqaddr7
  obtain ⟨e10, re10, hpce10, hrde10_eq, hrde10_ne, hre10⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 86) (by decide) hpce9) hpce9 hquot (by omega) hqaddr9
  obtain ⟨e11, re11, hpce11, hme11, hre11⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 87) (by decide) hpce10) hpce10 (pcAt_jl base (by omega) (by decide) (by decide))
  have hm_e9 : e9.mem = d1.mem := hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))
  have hmask_eq : e7.getReg .x7 = BitVec.ofNat 64 (2 ^ (m % 64)) := by
    rw [hx7_e7, hx7_e6, hre6 .x6 (by decide), hx6_e5, hre4 .x14 (by decide), hre3 .x14 (by decide), hre2 .x14 (by decide),
        hre1 .x14, hd1_14, show signExtend12 63 = BitVec.ofNat 64 63 by decide]
    have hmod : (BitVec.ofNat 64 m &&& BitVec.ofNat 64 63).toNat % 64 = m % 64 := by
      rw [BitVec.toNat_and, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide), Nat.and_two_pow_sub_one_eq_mod m 6, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), bv64_toNat_eq (Nat.pow_lt_pow_right (by decide) (by omega))]
  have hq_e11 : getU e11 quot L_n = getU d1 quot L_n + 2 ^ m := by
    have hother : ∀ j, j < L_n → j ≠ m / 64 → rdW e11 (quot + 8 * j) = rdW d1 (quot + 8 * j) := fun j hj hne => by
      have ha_ne : quot + 8 * j ≠ quot + 8 * (m / 64) := by omega
      calc rdW e11 (quot + 8 * j) = rdW e10 (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hme11]
        _ = rdW e9 (quot + 8 * j) := hrde10_ne _ (by have := hquot.lt_pow64; omega) ha_ne
        _ = rdW d1 (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_e9]
    have hupd := getU_update_limb (s := d1) (s' := e11) (dst := quot) (M := L_n) (k := m / 64) (by omega) hother
    have hwr_e11 : rdW e11 (quot + 8 * (m / 64)) = rdW d1 (quot + 8 * (m / 64)) ||| BitVec.ofNat 64 (2 ^ (m % 64)) := by
      rw [show rdW e11 (quot + 8 * (m / 64)) = rdW e10 (quot + 8 * (m / 64)) by unfold rdW MachineState.getMem; rw [hme11],
          hrde10_eq, hx28_e9, hx28_e8, hre8 .x7 (by decide), hmask_eq]
      congr 1; unfold rdW MachineState.getMem; rw [hme7, hme6, hme5, hme4, hme3, hme2, hme1]
    rw [hwr_e11, bv64_or_pow2_of_bit0 (by omega) hq_bit0] at hupd
    have hpow_m : 2 ^ (m % 64) * 2 ^ (64 * (m / 64)) = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
    linarith
  exact ⟨e11, (((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11,
    hpce11,
    fun r hr => (hre11 r).trans ((hre10 r).trans ((hre9 r hr.2.2.2.1).trans ((hre8 r hr.2.2.2.1).trans ((hre7 r hr.2.2.1).trans
      ((hre6 r hr.2.2.1).trans ((hre5 r hr.2.1).trans ((hre4 r hr.1).trans ((hre3 r hr.1).trans ((hre2 r hr.1).trans (hre1 r)))))))))),
    fun a ha hdisj' => by
      have hne : a ≠ quot + 8 * (m / 64) := by omega
      calc rdW e11 a = rdW e10 a := by unfold rdW MachineState.getMem; rw [hme11]
        _ = rdW e9 a := hrde10_ne a ha hne
        _ = rdW d1 a := by unfold rdW MachineState.getMem; rw [hm_e9],
    hq_e11⟩

/-- Helper: one full outer bit-iteration `m + 1 -> m` of `biDivRemUCode` (`16..87`). -/
private theorem biDivRemU_bit_step {regions : MemoryRegions} {image : Image}
    {base quot rem num den L_n L_d m : Nat} {s st : State}
    (hslice : SliceAt image base biDivRemUCode)
    (hquot : BufOk regions image quot L_n true) (hrem : BufOk regions image rem (L_d + 1) true)
    (hnum : BufOk regions image num L_n false) (hden : BufOk regions image den L_d false)
    (hdisj_qr : quot + 8 * L_n ≤ rem ∨ rem + 8 * (L_d + 1) ≤ quot)
    (hdisj_qn : quot + 8 * L_n ≤ num ∨ num + 8 * L_n ≤ quot)
    (hdisj_qd : quot + 8 * L_n ≤ den ∨ den + 8 * L_d ≤ quot)
    (hdisj_rn : rem + 8 * (L_d + 1) ≤ num ∨ num + 8 * L_n ≤ rem)
    (hdisj_rd : rem + 8 * (L_d + 1) ≤ den ∨ den + 8 * L_d ≤ rem)
    (hLn : L_n < 2 ^ 50) (hLd : L_d < 2 ^ 50) (hm_le : m + 1 ≤ 64 * L_n)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 quot) (hx11 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 num) (hx13 : s.getReg .x13 = BitVec.ofNat 64 den)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 L_d)
    (hpc_m : st.pc = pcAt (base + 16)) (hx14_m : st.getReg .x14 = BitVec.ofNat 64 (m + 1))
    (hx17_m : st.getReg .x17 = BitVec.ofNat 64 (L_d + 1))
    (hkeep_m : ∀ r, DivKeep r → r ≠ .x17 → st.getReg r = s.getReg r)
    (hnum_m : ∀ j, j < L_n → rdW st (num + 8 * j) = rdW s (num + 8 * j))
    (hden_m : ∀ j, j < L_d → rdW st (den + 8 * j) = rdW s (den + 8 * j))
    (hrem_lt : getU st rem (L_d + 1) < getU s den L_d)
    (hq_dvd : 2 ^ (m + 1) ∣ getU st quot L_n)
    (heq_m : (getU st quot L_n / 2 ^ (m + 1)) * getU s den L_d + getU st rem (L_d + 1) = getU s num L_n / 2 ^ (m + 1)) :
    let ModP : Nat → Prop := fun a => InRange a quot (quot + 8 * L_n) ∨ InRange a rem (rem + 8 * (L_d + 1))
    ∃ st' : State, GuardedRunsLe regions image st st' (51 + 36 * L_d) (51 + 36 * L_d) ∧
      MemExcept st st' ModP ∧ m ≤ 64 * L_n ∧ st'.pc = pcAt (base + 16) ∧
      st'.getReg .x14 = BitVec.ofNat 64 m ∧ st'.getReg .x17 = BitVec.ofNat 64 (L_d + 1) ∧
      (∀ r, DivKeep r → r ≠ .x17 → st'.getReg r = s.getReg r) ∧
      (∀ j, j < L_n → rdW st' (num + 8 * j) = rdW s (num + 8 * j)) ∧
      (∀ j, j < L_d → rdW st' (den + 8 * j) = rdW s (den + 8 * j)) ∧
      getU st' rem (L_d + 1) < getU s den L_d ∧ 2 ^ m ∣ getU st' quot L_n ∧
      (getU st' quot L_n / 2 ^ m) * getU s den L_d + getU st' rem (L_d + 1) = getU s num L_n / 2 ^ m := by
  dsimp only; set N := getU s num L_n; set D := getU s den L_d
  let ModP : Nat → Prop := fun a => InRange a quot (quot + 8 * L_n) ∨ InRange a rem (rem + 8 * (L_d + 1))
  have hm_lt : m < 64 * L_n := by omega
  have hsl_shl : SliceAt image (base + 25) divShl1AddBitCode := hslice.of_subslice_eq (off := 25) (by decide) rfl
  have hsl_cmp : SliceAt image (base + 37) divCmpGeCode := hslice.of_subslice_eq (off := 37) (by decide) rfl
  have hsl_sub : SliceAt image (base + 54) divSubIfGeCode := hslice.of_subslice_eq (off := 54) (by decide) rfl
  obtain ⟨a9, ra_all, hpca9, hm_a9, ha9_14, ha9_17, ha9_keep, hbit_eq⟩ :=
    biDivRemU_extract_bit hslice hnum hLn hm_lt hx12 hpc_m hx14_m hx17_m hkeep_m hnum_m
  have hrem_fit : getU a9 rem (L_d + 1) < 2 ^ (64 * (L_d + 1) - 1) := by
    have ha9_r : getU a9 rem (L_d + 1) = getU st rem (L_d + 1) := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_a9]
    rw [ha9_r]
    have hD_lt : D < 2 ^ (64 * L_d) := getU_lt s den L_d
    have hpow : 2 ^ (64 * L_d) ≤ 2 ^ (64 * (L_d + 1) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le (lt_trans hrem_lt hD_lt) hpow
  obtain ⟨b1, rb1, hpcb1, hregb1, hmb1, hrem_b1⟩ :=
    divShl1AddBit_spec hsl_shl hrem (by omega) (by omega : (N / 2 ^ m) % 2 ≤ 1) hrem_fit (by omega)
      hpca9 ((ha9_keep .x11 (by decide) (by decide)).trans hx11) hbit_eq ha9_17
  have hrem_b1_val : getU b1 rem (L_d + 1) = 2 * getU st rem (L_d + 1) + (N / 2 ^ m) % 2 := by
    have ha9_r : getU a9 rem (L_d + 1) = getU st rem (L_d + 1) := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_a9]
    rw [hrem_b1, ha9_r]
  have hden_b1 : getU b1 den L_d = D := getU_congr fun j hj => by
    rw [hmb1.rdW_eq (by have := hden.lt_pow64; omega) (by rcases hdisj_rd with h | h <;> omega)]
    unfold rdW MachineState.getMem; rw [hm_a9]; exact hden_m j hj
  obtain ⟨c1, rc1, hpcc1, hmc1, hregc1, hx16_c1⟩ :=
    divCmpGe_spec hsl_cmp hrem.toRead hden (by omega) (by rw [hpcb1, show base + 25 + 12 = base + 37 by omega])
      ((hregb1 .x11 (by decide)).trans ((ha9_keep .x11 (by decide) (by decide)).trans hx11))
      ((hregb1 .x13 (by decide)).trans ((ha9_keep .x13 (by decide) (by decide)).trans hx13))
      ((hregb1 .x15 (by decide)).trans ((ha9_keep .x15 (by decide) (by decide)).trans hx15))
  set geB : Bool := decide (D ≤ 2 * getU st rem (L_d + 1) + (N / 2 ^ m) % 2)
  have hx16_c1' : c1.getReg .x16 = if geB then 1#64 else 0#64 := by
    rw [hx16_c1, hden_b1, hrem_b1_val]; by_cases h : D ≤ 2 * getU st rem (L_d + 1) + (N / 2 ^ m) % 2
    · simp only [geB, h, decide_true, ↓reduceIte]
    · simp only [geB, h, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrem_c1_eq : getU c1 rem (L_d + 1) = 2 * getU st rem (L_d + 1) + (N / 2 ^ m) % 2 :=
    (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmc1]).trans hrem_b1_val
  have hden_c1_eq : getU c1 den L_d = D := (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmc1]).trans hden_b1
  obtain ⟨d1, rd1, hpcd1, hregd1, hmd1, hrem_d1⟩ :=
    divSubIfGe_spec (ge := geB) hsl_sub hrem hden hdisj_rd (by omega)
      (fun h => by rw [hden_c1_eq, hrem_c1_eq]; exact of_decide_eq_true h)
      (by rw [hpcc1, show base + 37 + 17 = base + 54 by omega])
      ((hregc1 .x11 (by decide) (by decide)).trans ((hregb1 .x11 (by decide)).trans ((ha9_keep .x11 (by decide) (by decide)).trans hx11)))
      ((hregc1 .x13 (by decide) (by decide)).trans ((hregb1 .x13 (by decide)).trans ((ha9_keep .x13 (by decide) (by decide)).trans hx13)))
      ((hregc1 .x15 (by decide) (by decide)).trans ((hregb1 .x15 (by decide)).trans ((ha9_keep .x15 (by decide) (by decide)).trans hx15)))
      hx16_c1'
  have hpcd1' : d1.pc = pcAt (base + 77) := by rw [hpcd1, show base + 54 + 23 = base + 77 by omega]
  have r_mid := (((GuardedRunsLe.of_exact ra_all).thenDo rb1).thenDo rc1).thenDo rd1
  have hm_st_d1 : MemExcept st d1 ModP :=
    ((MemExcept.of_mem_eq hm_a9 ModP).trans (MemExcept.of_memOnlyIn hmb1 fun _ h1 h2 => Or.inr ⟨h1, h2⟩)).trans
      ((MemExcept.of_mem_eq hmc1 ModP).trans (MemExcept.of_memOnlyIn hmd1 fun _ h1 h2 => Or.inr ⟨h1, h2⟩))
  have hd1_keep : ∀ r, DivKeep r → r ≠ .x17 → d1.getReg r = s.getReg r := fun r hr h17 => by
    have hnt : IsNotTemp r ∧ r ≠ .x16 := by
      rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hregd1 r hnt.1).trans ((hregc1 r hnt.1 hnt.2).trans ((hregb1 r hnt.1).trans (ha9_keep r hr h17)))
  have hd1_14 : d1.getReg .x14 = BitVec.ofNat 64 m :=
    (hregd1 .x14 (by decide)).trans ((hregc1 .x14 (by decide) (by decide)).trans ((hregb1 .x14 (by decide)).trans ha9_14))
  have hd1_17 : d1.getReg .x17 = BitVec.ofNat 64 (L_d + 1) :=
    (hregd1 .x17 (by decide)).trans ((hregc1 .x17 (by decide) (by decide)).trans ((hregb1 .x17 (by decide)).trans ha9_17))
  have hd1_16 : d1.getReg .x16 = if geB then 1#64 else 0#64 := (hregd1 .x16 (by decide)).trans hx16_c1'
  have hq_d1_clean : ∀ j, j < L_n → rdW d1 (quot + 8 * j) = rdW st (quot + 8 * j) := fun j hj => by
    have hdisj_j : quot + 8 * j < rem ∨ rem + 8 * (L_d + 1) ≤ quot + 8 * j := by rcases hdisj_qr with h | h <;> omega
    rw [hmd1.rdW_eq (by have := hquot.lt_pow64; omega) hdisj_j,
        show rdW c1 (quot + 8 * j) = rdW b1 (quot + 8 * j) by unfold rdW MachineState.getMem; rw [hmc1],
        hmb1.rdW_eq (by have := hquot.lt_pow64; omega) hdisj_j]; unfold rdW MachineState.getMem; rw [hm_a9]
  have hN_step : N / 2 ^ m = 2 * (N / 2 ^ (m + 1)) + (N / 2 ^ m) % 2 := by
    have : N / 2 ^ (m + 1) = (N / 2 ^ m) / 2 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [this]; omega
  have hq_div_step : getU st quot L_n / 2 ^ m = 2 * (getU st quot L_n / 2 ^ (m + 1)) := by
    obtain ⟨q0, hq0⟩ := hq_dvd
    have h1 : getU st quot L_n / 2 ^ m = 2 * q0 := by
      rw [hq0, Nat.pow_succ, show 2 ^ m * 2 * q0 = (2 * q0) * 2 ^ m by ring, Nat.mul_div_cancel _ (by positivity)]
    have h2 : getU st quot L_n / 2 ^ (m + 1) = q0 := by
      rw [hq0, show 2 ^ (m + 1) * q0 = q0 * 2 ^ (m + 1) by ring, Nat.mul_div_cancel _ (by positivity)]
    rw [h1, h2]
  by_cases hfit : D ≤ 2 * getU st rem (L_d + 1) + (N / 2 ^ m) % 2
  · have hgeT : geB = true := decide_eq_true hfit
    have hq_bit0 : ((rdW d1 (quot + 8 * (m / 64))).toNat / 2 ^ (m % 64)) % 2 = 0 := by
      rw [hq_d1_clean (m / 64) (by omega), getU_bit_extract hm_lt, hq_div_step]; omega
    obtain ⟨e11, r_set, hpce11, he11_nt, hm_d1_e11, hq_e11'⟩ :=
      biDivRemU_set_qbit hslice hquot hLn hm_lt hx10 hpcd1' hd1_14 (by rw [hd1_16, hgeT]; rfl) hd1_keep hq_bit0
    have hq_e11 : getU e11 quot L_n = getU st quot L_n + 2 ^ m := by rw [hq_e11', getU_congr hq_d1_clean]
    have hrem_e11 : getU e11 rem (L_d + 1) = 2 * getU st rem (L_d + 1) + (N / 2 ^ m) % 2 - D := by
      rw [hm_d1_e11.getU_eq hrem.lt_pow64 (by rcases hdisj_qr with h | h <;> omega), hrem_d1, hgeT, hrem_c1_eq, hden_c1_eq]; rfl
    have hm_tot : MemExcept st e11 ModP := hm_st_d1.trans (MemExcept.of_memOnlyIn hm_d1_e11 fun _ h1 h2 => Or.inl ⟨h1, h2⟩)
    refine ⟨e11, (r_mid.thenDo (GuardedRunsLe.of_exact r_set)).mono (by omega) (by omega), hm_tot, by omega, hpce11,
      (he11_nt .x14 (by decide)).trans hd1_14, (he11_nt .x17 (by decide)).trans hd1_17,
      fun r hr h17 => by
        have hnt : IsNotTemp r := by rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (he11_nt r hnt).trans (hd1_keep r hr h17),
      fun j hj => (hm_tot.rdW_eq (by have := hnum.lt_pow64; omega) (by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases hdisj_qn with h' | h' <;> omega
        · rcases hdisj_rn with h' | h' <;> omega)).trans (hnum_m j hj),
      fun j hj => (hm_tot.rdW_eq (by have := hden.lt_pow64; omega) (by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases hdisj_qd with h' | h' <;> omega
        · rcases hdisj_rd with h' | h' <;> omega)).trans (hden_m j hj),
      by rw [hrem_e11]; omega, by rw [hq_e11]; exact dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hq_dvd) dvd_rfl, ?_⟩
    rw [hq_e11, hrem_e11, show getU st quot L_n + 2 ^ m = getU st quot L_n + 1 * 2 ^ m by ring,
        Nat.add_mul_div_right _ _ (by positivity), hq_div_step, hN_step]
    have : (2 * (getU st quot L_n / 2 ^ (m + 1)) + 1) * D = 2 * ((getU st quot L_n / 2 ^ (m + 1)) * D) + D := by ring
    omega
  · have hgeF : geB = false := decide_eq_false hfit
    have heq16 : d1.getReg .x16 = d1.getReg .x0 := by rw [hd1_16, hgeF, getReg_x0]; rfl
    obtain ⟨e1, re1, hpce1, hme1, hre1⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 77) (by decide) hpcd1') hpcd1' heq16 (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 87) (by decide) hpce1) hpce1 (pcAt_jl base (by omega) (by decide) (by decide))
    have hm_d1_e2 : e2.mem = d1.mem := hme2.trans hme1
    have hm_tot : MemExcept st e2 ModP := hm_st_d1.trans (MemExcept.of_mem_eq hm_d1_e2 ModP)
    have hq_e2 : getU e2 quot L_n = getU st quot L_n := (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_d1_e2]).trans (getU_congr hq_d1_clean)
    have hrem_e2 : getU e2 rem (L_d + 1) = 2 * getU st rem (L_d + 1) + (N / 2 ^ m) % 2 := by
      have he2 : getU e2 rem (L_d + 1) = getU d1 rem (L_d + 1) := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_d1_e2]
      rw [he2, hrem_d1, hgeF, hrem_c1_eq]; rfl
    exact ⟨e2, (r_mid.thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))).mono (by omega) (by omega), hm_tot, by omega, hpce2,
      (hre2 .x14).trans ((hre1 .x14).trans hd1_14), (hre2 .x17).trans ((hre1 .x17).trans hd1_17),
      fun r hr h17 => (hre2 r).trans ((hre1 r).trans (hd1_keep r hr h17)),
      fun j hj => (hm_tot.rdW_eq (by have := hnum.lt_pow64; omega) (by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases hdisj_qn with h' | h' <;> omega
        · rcases hdisj_rn with h' | h' <;> omega)).trans (hnum_m j hj),
      fun j hj => (hm_tot.rdW_eq (by have := hden.lt_pow64; omega) (by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases hdisj_qd with h' | h' <;> omega
        · rcases hdisj_rd with h' | h' <;> omega)).trans (hden_m j hj),
      by rw [hrem_e2]; omega, by rw [hq_e2]; exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hq_dvd,
      by rw [hq_e2, hrem_e2, hq_div_step, hN_step]
         have : 2 * (getU st quot L_n / 2 ^ (m + 1)) * D = 2 * ((getU st quot L_n / 2 ^ (m + 1)) * D) := by ring
         omega⟩

/-- **Master Relocatable Spec for `biDivRemUCode` (89 instrs):**
Computes exact multi-limb unsigned quotient and remainder (`getU quot L_n = N / D`,
`getU rem (L_d + 1) = getU rem L_d = N % D`) for ANY `L_n`-limb dividend `N` and
ANY positive `L_d`-limb divisor `D`. Preserves ALL `IsCalleeSaved` (`ra, s0..s11`). -/
theorem biDivRemU_spec {regions : MemoryRegions} {image : Image}
    {base quot rem num den L_n L_d ret : Nat} {s : State}
    (hslice : SliceAt image base biDivRemUCode)
    (hquot : BufOk regions image quot L_n true) (hrem : BufOk regions image rem (L_d + 1) true)
    (hnum : BufOk regions image num L_n false) (hden : BufOk regions image den L_d false)
    (hdisj_qr : quot + 8 * L_n ≤ rem ∨ rem + 8 * (L_d + 1) ≤ quot)
    (hdisj_qn : quot + 8 * L_n ≤ num ∨ num + 8 * L_n ≤ quot)
    (hdisj_qd : quot + 8 * L_n ≤ den ∨ den + 8 * L_d ≤ quot)
    (hdisj_rn : rem + 8 * (L_d + 1) ≤ num ∨ num + 8 * L_n ≤ rem)
    (hdisj_rd : rem + 8 * (L_d + 1) ≤ den ∨ den + 8 * L_d ≤ rem)
    (hLn_pos : 0 < L_n) (hLn : L_n < 2 ^ 50) (hLd_pos : 0 < L_d) (hLd : L_d < 2 ^ 50)
    (hD_pos : 0 < getU s den L_d) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 quot) (hx11 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 num) (hx13 : s.getReg .x13 = BitVec.ofNat 64 den)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L_n) (hx15 : s.getReg .x15 = BitVec.ofNat 64 L_d) :
    let N := getU s num L_n
    let D := getU s den L_d
    ∃ s' : State,
      GuardedRunsLe regions image s s'
        (14 + 6 * L_n + 6 * L_d + 64 * L_n * (51 + 36 * L_d))
        (14 + 6 * L_n + 6 * L_d + 64 * L_n * (51 + 36 * L_d)) ∧
      s'.pc = pcAt ret ∧ (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a quot (quot + 8 * L_n) ∨ InRange a rem (rem + 8 * (L_d + 1))) ∧
      getU s' quot L_n = N / D ∧ getU s' rem (L_d + 1) = N % D ∧ getU s' rem L_d = N % D := by
  dsimp only; set N := getU s num L_n; set D := getU s den L_d
  let ModP : Nat → Prop := fun a => InRange a quot (quot + 8 * L_n) ∨ InRange a rem (rem + 8 * (L_d + 1))
  obtain ⟨z1, rz1, hpcz1, hregz1, hmz1, hqz1⟩ :=
    div_zero_loop hslice (off := 0) (r_ptr := .x10) (r_len := .x14)
      rfl rfl rfl rfl rfl rfl rfl (by decide)
      hquot (by omega) hpc hx10 (by decide) hx14 (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx17_z2, hrz2⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpcz1) hpcz1
      (by decide) ((hregz1 .x15 (by decide)).trans hx15) (by decide)
  obtain ⟨z3, rz3, hpcz3, hregz3, hmz3, hrz3⟩ :=
    div_zero_loop hslice (off := 8) (r_ptr := .x11) (r_len := .x17)
      rfl rfl rfl rfl rfl rfl rfl (by decide)
      hrem (by omega) hpcz2 ((hrz2 .x11 (by decide)).trans ((hregz1 .x11 (by decide)).trans hx11)) (by decide) hx17_z2 (by decide)
  obtain ⟨o0, ro0, hpco0, hmo0, hx14_o0, hro0⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpcz3) hpcz3 (by decide)
  have hm_init : MemExcept s o0 ModP :=
    ((MemExcept.of_memOnlyIn hmz1 fun _ h1 h2 => Or.inl ⟨h1, h2⟩).trans (MemExcept.of_mem_eq hmz2 ModP)).trans
      ((MemExcept.of_memOnlyIn hmz3 fun _ h1 h2 => Or.inr ⟨h1, h2⟩).trans (MemExcept.of_mem_eq hmo0 ModP))
  have hnum_o0 : ∀ j, j < L_n → rdW o0 (num + 8 * j) = rdW s (num + 8 * j) := fun j hj =>
    hm_init.rdW_eq (by have := hnum.lt_pow64; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hdisj_qn with h' | h' <;> omega
      · rcases hdisj_rn with h' | h' <;> omega)
  have hden_o0 : ∀ j, j < L_d → rdW o0 (den + 8 * j) = rdW s (den + 8 * j) := fun j hj =>
    hm_init.rdW_eq (by have := hden.lt_pow64; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hdisj_qd with h' | h' <;> omega
      · rcases hdisj_rd with h' | h' <;> omega)
  have hq_o0 : getU o0 quot L_n = 0 := by
    have hq_z3 : getU z3 quot L_n = getU z1 quot L_n := getU_congr fun j hj => by
      rw [hmz3.rdW_eq (by have := hquot.lt_pow64; omega) (by rcases hdisj_qr with h | h <;> omega)]; unfold rdW MachineState.getMem; rw [hmz2]
    exact ((getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmo0]).trans hq_z3).trans hqz1
  have hr_o0 : getU o0 rem (L_d + 1) = 0 := (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmo0]).trans hrz3
  have hx14_val : o0.getReg .x14 = BitVec.ofNat 64 (64 * L_n) := by
    rw [hx14_o0, hregz3 .x14 (by decide), hrz2 .x14 (by decide), hregz1 .x14 (by decide), hx14, show (6#6).toNat = 6 from rfl]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have ho0_keep : ∀ r, DivKeep r → r ≠ .x17 → o0.getReg r = s.getReg r := fun r hr h17 => by
    have hnt : IsNotTemp r ∧ r ≠ .x14 := by rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hro0 r hnt.2).trans ((hregz3 r hnt.1).trans ((hrz2 r h17).trans (hregz1 r hnt.1)))
  have ho0_17 : o0.getReg .x17 = BitVec.ofNat 64 (L_d + 1) := (hro0 .x17 (by decide)).trans ((hregz3 .x17 (by decide)).trans hx17_z2)
  let OInv : Nat → State → Prop := fun m st =>
    m ≤ 64 * L_n ∧ st.pc = pcAt (base + 16) ∧ st.getReg .x14 = BitVec.ofNat 64 m ∧ st.getReg .x17 = BitVec.ofNat 64 (L_d + 1) ∧
    (∀ r, DivKeep r → r ≠ .x17 → st.getReg r = s.getReg r) ∧
    (∀ j, j < L_n → rdW st (num + 8 * j) = rdW s (num + 8 * j)) ∧ (∀ j, j < L_d → rdW st (den + 8 * j) = rdW s (den + 8 * j)) ∧
    getU st rem (L_d + 1) < D ∧ 2 ^ m ∣ getU st quot L_n ∧ (getU st quot L_n / 2 ^ m) * D + getU st rem (L_d + 1) = N / 2 ^ m
  have ho0 : OInv (64 * L_n) o0 := ⟨le_rfl, hpco0, hx14_val, ho0_17, ho0_keep, hnum_o0, hden_o0,
    by rw [hr_o0]; exact hD_pos, by rw [hq_o0]; exact dvd_zero _,
    by rw [hq_o0, hr_o0, Nat.zero_div, Nat.zero_mul, Nat.add_zero, Nat.div_eq_of_lt (getU_lt s num L_n)]⟩
  obtain ⟨of, roloop, hmoloop, _, hpcof, hx14_of, _, hkeep_of, _, _, hrem_lt_of, _, heq_of⟩ :=
    GuardedRunsLe.loop_down (R := fun a b => MemExcept a b ModP) (fun st => MemExcept.refl st ModP)
      (fun _ _ _ => MemExcept.trans)
      (fun m st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
        biDivRemU_bit_step hslice hquot hrem hnum hden hdisj_qr hdisj_qn hdisj_qd hdisj_rn hdisj_rd
          hLn hLd h1 hx10 hx11 hx12 hx13 hx15 h2 h3 h4 h5 h6 h7 h8 h9 h10)
      (64 * L_n) o0 ho0
  have h0_14 : of.getReg .x14 = of.getReg .x0 := by rw [hx14_of, getReg_x0]
  obtain ⟨ex1, rex1, hpcex1, hmex1, hrex1⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpcof) hpcof h0_14
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rsf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 88) (by decide) hpcex1) hpcex1
      ((hrex1 .x1).trans ((hkeep_of .x1 (by decide) (by decide)).trans hra)) hret
  rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at heq_of
  have hq_sf : getU sf quot L_n = getU of quot L_n :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf, hmex1]
  have hr_sf : getU sf rem (L_d + 1) = getU of rem (L_d + 1) :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf, hmex1]
  have hq_eq : getU sf quot L_n = N / D := by
    rw [hq_sf]; symm; rw [← heq_of, Nat.mul_comm _ D, Nat.mul_add_div hD_pos, Nat.div_eq_of_lt hrem_lt_of, Nat.add_zero]
  have hr_eq : getU sf rem (L_d + 1) = N % D := by
    rw [hr_sf]; symm; rw [← heq_of, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt_of]
  have hr_Ld : getU sf rem L_d = N % D := by
    have hsp := getU_succ sf rem L_d
    rw [hr_eq] at hsp
    have hlt_D : N % D < 2 ^ (64 * L_d) := lt_trans (Nat.mod_lt N hD_pos) (getU_lt s den L_d)
    have htop0 : (rdW sf (rem + 8 * L_d)).toNat = 0 := by
      by_contra hnz
      have : 1 * 2 ^ (64 * L_d) ≤ (rdW sf (rem + 8 * L_d)).toNat * 2 ^ (64 * L_d) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    rw [htop0, Nat.zero_mul, Nat.add_zero] at hsp; exact hsp.symm
  have hrun_tot :=
    ((((rz1.thenDo (GuardedRunsLe.of_exact rz2)).thenDo rz3).thenDo
      (GuardedRunsLe.of_exact ro0)).thenDo roloop).thenDo
      (GuardedRunsLe.of_exact (rex1.thenDo rsf))
  refine ⟨sf, hrun_tot.mono (by omega) (by omega), hpcf,
    fun r hcs => (hrf r).trans ((hrex1 r).trans (hkeep_of r (Or.inl hcs) (by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))),
    (hm_init.trans hmoloop).trans (MemExcept.of_mem_eq (hmf.trans hmex1) ModP),
    hq_eq, hr_eq, hr_Ld⟩

end Compressor.Primal
