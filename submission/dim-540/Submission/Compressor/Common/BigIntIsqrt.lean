import Submission.Compressor.Common.Isqrt64

/-!
# Verified Relocatable Multi-Limb Restoring Integer Square Root (`biIsqrtCode`)

Re-exports `Compressor.Common.Isqrt64` (`isqrt64Code`) and provides `biIsqrtCode`
(73 instrs, `O(64 L^2)` cycles): exact multi-limb restoring `2L → L` unsigned integer
square root (`x10 = res[2L]`, `x11 = rem[2L]`, `x12 = L`, `1 ≤ L < 2^56`).
-/

namespace Compressor.Common

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

-- =====================================================================
-- Section 2: Multi-Limb `2L → L` Restoring `biIsqrtCode` (73 instrs)
-- =====================================================================

/-- Sub-block 1 (13 instrs): sets `x16 = 1` if `getU rem (2*L) ≥ getU res (2*L)`, else `0`.
Inputs: `x10 = res`, `x11 = rem`, `x17 = 2*L`. Preserves all `IsNotTemp` except `x16` and memory. -/
def isqrtCmpGeCode : List Instruction :=
  [ .base (.ADDI .x16 .x0  (1 : BitVec 12))          -- 0:  ge = 1
  , .base (.ADDI .x5  .x17 (0 : BitVec 12))          -- 1:  k = 2*L
  , .base (.BEQ  .x5  .x0  (relBranchOff 2 13))      -- 2:  if k == 0 goto 13
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 3:  k--
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))                    -- 4:  off = 8*k
  , .base (.ADD  .x7  .x11 .x6)                      -- 5:  rem + off
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 6:  a = rem[k]
  , .base (.ADD  .x7  .x10 .x6)                      -- 7:  res + off
  , .base (.LD   .x29 .x7  (0 : BitVec 12))          -- 8:  b = res[k]
  , .base (.BLTU .x28 .x29 (relBranchOff 9 12))      -- 9:  if a < b goto 12 (ge = 0)
  , .base (.BLTU .x29 .x28 (relBranchOff 10 13))     -- 10: if b < a goto 13 (ge = 1)
  , .base (.JAL  .x0  (relJalOff 11 2))              -- 11: goto 2
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))          -- 12: ge = 0
  ]

/-- Sub-block 2 (18 instrs): if `x16 != 0`, subtracts `res[0..2L-1]` from `rem[0..2L-1]` in-place.
Inputs: `x10 = res`, `x11 = rem`, `x16 = ge`, `x17 = 2*L`. Preserves all `IsNotTemp`. -/
def isqrtSubIfGeCode : List Instruction :=
  [ .base (.BEQ  .x16 .x0  (relBranchOff 0 18))      -- 0:  if ge == 0 skip (18)
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 1:  k = 0
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 2:  borrow = 0
  , .base (.BGEU .x5  .x17 (relBranchOff 3 18))      -- 3:  if k >= 2*L done (18)
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))                    -- 4:  off = 8*k
  , .base (.ADD  .x28 .x11 .x7)                      -- 5:  rem + off
  , .base (.LD   .x28 .x28 (0 : BitVec 12))          -- 6:  a = rem[k]
  , .base (.ADD  .x29 .x10 .x7)                      -- 7:  res + off
  , .base (.LD   .x29 .x29 (0 : BitVec 12))          -- 8:  b = res[k]
  , .base (.SLTU .x31 .x28 .x29)                     -- 9:  b1 = a < b
  , .base (.SUB  .x30 .x28 .x29)                     -- 10: d1 = a - b
  , .base (.SLTU .x29 .x30 .x6)                      -- 11: b2 = d1 < borrow
  , .base (.SUB  .x28 .x30 .x6)                      -- 12: d2 = d1 - borrow
  , .base (.OR   .x6  .x31 .x29)                     -- 13: borrow'
  , .base (.ADD  .x7  .x11 .x7)                      -- 14: rem + off
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 15: rem[k] = d2
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 16: k++
  , .base (.JAL  .x0  (relJalOff 17 3))              -- 17: goto 3
  ]

/-- Sub-block 3 (12 instrs): shifts `res[0..2L-1]` right by 1 bit in-place (high-to-low).
Inputs: `x10 = res`, `x17 = 2*L`. Preserves all `IsNotTemp`. -/
def isqrtShr1Code : List Instruction :=
  [ .base (.ADDI .x5  .x17 (0 : BitVec 12))          -- 0:  k = 2*L
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 1:  carry = 0
  , .base (.BEQ  .x5  .x0  (relBranchOff 2 12))      -- 2:  if k == 0 done (12)
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 3:  k--
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))                    -- 4:  off = 8*k
  , .base (.ADD  .x7  .x10 .x7)                      -- 5:  res + off
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 6:  w = res[k]
  , .base (.SRLI .x29 .x28 (1 : BitVec 6))                    -- 7:  w >>> 1
  , .base (.OR   .x29 .x29 .x6)                      -- 8:  (w >>> 1) | carry
  , .base (.SD   .x7  .x29 (0 : BitVec 12))          -- 9:  res[k] = ...
  , .base (.SLLI .x6  .x28 (63 : BitVec 6))                   -- 10: carry' = w << 63
  , .base (.JAL  .x0  (relJalOff 11 2))              -- 11: goto 2
  ]

/-- Full relocatable multi-limb `2L → L` restoring integer square root (73 instrs).
Args: `x10 = res[2L]`, `x11 = rem[2L]` (holding radicand `X`), `x12 = L` (`1 ≤ L < 2^56`).
Returns via `JALR x0, x1, 0` with `getU res L = getU res (2*L) = Nat.sqrt X` and
`getU rem (2*L) = X - (Nat.sqrt X)^2`. -/
def biIsqrtCode : List Instruction :=
  -- Init (0..8): zero res[0..2L-1], set x17 = 2*L, x13 = 64*L
  [ .base (.SLLI .x17 .x12 (1 : BitVec 6))                    -- 0:  x17 = 2*L
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 1:  k = 0
  , .base (.BGEU .x5  .x17 (relBranchOff 2 8))       -- 2:  if k >= 2*L goto 8
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))                    -- 3:  off = 8*k
  , .base (.ADD  .x6  .x10 .x6)                      -- 4:  res + off
  , .base (.SD   .x6  .x0  (0 : BitVec 12))          -- 5:  res[k] = 0
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 6:  k++
  , .base (.JAL  .x0  (relJalOff 7 2))               -- 7:  goto 2
  , .base (.SLLI .x13 .x12 (6 : BitVec 6))                    -- 8:  x13 = 64*L
  -- Outer loop header (9) + bit setup & res[limb] |= mask (9..20)
  , .base (.BEQ  .x13 .x0  (relBranchOff 9 72))      -- 9:  if m_rem == 0 goto 72 (ret)
  , .base (.ADDI .x13 .x13 (BitVec.ofInt 12 (-1)))   -- 10: m = m_rem - 1
  , .base (.SRLI .x5  .x13 (5 : BitVec 6))                    -- 11: limb = m / 32
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                    -- 12: 8 * limb
  , .base (.ADD  .x14 .x10 .x5)                      -- 13: limb_addr = res + 8 * limb
  , .base (.ANDI .x5  .x13 (31 : BitVec 12))         -- 14: m % 32
  , .base (.SLLI .x5  .x5  (1 : BitVec 6))                    -- 15: 2 * (m % 32)
  , .base (.ADDI .x15 .x0  (1 : BitVec 12))          -- 16: 1
  , .base (.SLL  .x15 .x15 .x5)                      -- 17: mask = 1 << (2 * (m % 32))
  , .base (.LD   .x5  .x14 (0 : BitVec 12))          -- 18: res[limb] |= mask (forms tmp)
  , .base (.OR   .x5  .x5  .x15)                     -- 19
  , .base (.SD   .x14 .x5  (0 : BitVec 12))          -- 20
  ] ++
  -- 21..33: compare rem vs res (13 instrs)
  isqrtCmpGeCode ++
  -- 34..51: if ge, rem -= res (18 instrs)
  isqrtSubIfGeCode ++
  -- 52..54: restore res[limb] ^= mask (3 instrs)
  [ .base (.LD   .x5  .x14 (0 : BitVec 12))          -- 52
  , .base (.XOR  .x5  .x5  .x15)                     -- 53
  , .base (.SD   .x14 .x5  (0 : BitVec 12))          -- 54
  ] ++
  -- 55..66: res >>= 1 (12 instrs)
  isqrtShr1Code ++
  -- 67..72: if ge, res[limb] |= mask; loop; ret (6 instrs)
  [ .base (.BEQ  .x16 .x0  (relBranchOff 67 71))     -- 67: if ge == 0 goto 71
  , .base (.LD   .x5  .x14 (0 : BitVec 12))          -- 68
  , .base (.OR   .x5  .x5  .x15)                     -- 69
  , .base (.SD   .x14 .x5  (0 : BitVec 12))          -- 70
  , .base (.JAL  .x0  (relJalOff 71 9))              -- 71: goto 9
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 72: ret
  ]

theorem isqrtCmpGeCode_encodable : isqrtCmpGeCode.all isEncodable = true := by decide
theorem isqrtSubIfGeCode_encodable : isqrtSubIfGeCode.all isEncodable = true := by decide
theorem isqrtShr1Code_encodable : isqrtShr1Code.all isEncodable = true := by decide
theorem biIsqrtCode_encodable : biIsqrtCode.all isEncodable = true := by decide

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

-- Bitwise arithmetic helpers for `biIsqrt`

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

private theorem bv64_or_xor_cancel (w m : BitVec 64) (hand : w &&& m = 0#64) :
    (w ||| m) ^^^ m = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hi0 : (w &&& m).getLsbD i = false := by rw [hand, BitVec.getLsbD_zero]
  rw [BitVec.getLsbD_and] at hi0
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  cases hw : w.getLsbD i <;> cases hm : m.getLsbD i <;> simp_all

private theorem bv64_shr1_or_carry (w : BitVec 64) {c : Nat} (hc : c ≤ 1) :
    ((w >>> (1 : BitVec 6).toNat) ||| (BitVec.ofNat 64 c <<< (63 : BitVec 6).toNat)).toNat =
      w.toNat / 2 + c * 2 ^ 63 := by
  have h1 : (w >>> (1 : BitVec 6).toNat).toNat = w.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have h2 : (BitVec.ofNat 64 c <<< (63 : BitVec 6).toNat).toNat = c * 2 ^ 63 := by
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), show (63 : BitVec 6).toNat = 63 from rfl,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hw := w.isLt
  have hlt1 : w.toNat / 2 < 2 ^ 63 := by omega
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_or, Nat.testBit_or, h1, h2]
  have hmul_tb : (c * 2 ^ 63).testBit i = (decide (63 ≤ i) && c.testBit (i - 63)) := by
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  rw [hmul_tb]
  by_cases hi : i < 63
  · simp only [show ¬(63 ≤ i) by omega, decide_false, Bool.false_and, Bool.or_false,
      Nat.testBit_eq_decide_div_mod_eq]
    have hdvd : 2 ^ (i + 1) ∣ 2 ^ 63 := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨k, hk⟩ := hdvd
    have hdiv : (w.toNat / 2 + c * 2 ^ 63) / 2 ^ i = w.toNat / 2 / 2 ^ i + c * (2 * k) := by
      rw [hk, show c * (2 ^ (i + 1) * k) = (c * (2 * k)) * 2 ^ i by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    rw [hdiv, show c * (2 * k) = 2 * (c * k) by ring, Nat.add_mul_mod_self_left]
  · have h0 : (w.toNat / 2).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h0, Bool.false_or, show 63 ≤ i by omega, decide_true, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (w.toNat / 2 + c * 2 ^ 63) / 2 ^ i = c / 2 ^ (i - 63) := by
      have hi_eq : i = 63 + (i - 63) := by omega
      conv_lhs => rw [hi_eq, Nat.pow_add]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt hlt1, Nat.zero_add]
    rw [hdiv]

private theorem getU_limb_bit0_of_dvd {s : State} {ptr M b : Nat} (hb : b < 64 * M)
    (hdvd : 2 ^ (b + 1) ∣ getU s ptr M) :
    ((rdW s (ptr + 8 * (b / 64))).toNat / 2 ^ (b % 64)) % 2 = 0 := by
  have hq : b / 64 < M := by omega
  have hr : b % 64 < 64 := by omega
  have hsplit := getU_split_at s ptr M (b / 64) (by omega)
  have hsplit2 := getU_split_at s (ptr + 8 * (b / 64)) (M - b / 64) 1 (by omega)
  have hget1 : getU s (ptr + 8 * (b / 64)) 1 = (rdW s (ptr + 8 * (b / 64))).toNat := by
    rw [show (1 : Nat) = 0 + 1 from rfl, getU_succ, getU_zero, Nat.zero_add,
        Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  rw [hget1] at hsplit2
  have hdiv_pow : 2 ^ (b + 1) = 2 ^ (b % 64 + 1) * 2 ^ (64 * (b / 64)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hlt_lo : getU s ptr (b / 64) < 2 ^ (64 * (b / 64)) := getU_lt s ptr (b / 64)
  obtain ⟨k, hk⟩ := hdvd
  rw [hdiv_pow] at hk
  rw [hsplit] at hk
  have hlo0 : getU s ptr (b / 64) = 0 := by
    have hmod := congrArg (· % 2 ^ (64 * (b / 64))) hk
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_lo,
        show 2 ^ (b % 64 + 1) * 2 ^ (64 * (b / 64)) * k =
          (2 ^ (b % 64 + 1) * k) * 2 ^ (64 * (b / 64)) by ring,
        Nat.mul_mod_left] at hmod
    exact hmod
  rw [hlo0, Nat.zero_add] at hk
  have hpos : 0 < 2 ^ (64 * (b / 64)) := by positivity
  have hhi_eq : getU s (ptr + 8 * (b / 64)) (M - b / 64) = 2 ^ (b % 64 + 1) * k := by
    have : getU s (ptr + 8 * (b / 64)) (M - b / 64) * 2 ^ (64 * (b / 64)) =
        (2 ^ (b % 64 + 1) * k) * 2 ^ (64 * (b / 64)) := by linarith
    exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [hsplit2] at hhi_eq
  have h64_dvd : 2 ^ (b % 64 + 1) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨c, hc⟩ := h64_dvd
  have hmod_r : (rdW s (ptr + 8 * (b / 64))).toNat % 2 ^ (b % 64 + 1) = 0 := by
    have h1 := congrArg (· % 2 ^ (b % 64 + 1)) hhi_eq
    rw [hc, show getU s (ptr + 8 * (b / 64) + 8 * 1) (M - b / 64 - 1) * (2 ^ (b % 64 + 1) * c) =
        (getU s (ptr + 8 * (b / 64) + 8 * 1) (M - b / 64 - 1) * c) * 2 ^ (b % 64 + 1) by ring,
        Nat.add_mul_mod_self_right, Nat.mul_mod_right] at h1
    exact h1
  have hpow_r : 2 ^ (b % 64 + 1) = 2 ^ (b % 64) * 2 := Nat.pow_succ 2 (b % 64)
  rw [hpow_r] at hmod_r
  have hdiv_r := Nat.div_add_mod (rdW s (ptr + 8 * (b / 64))).toNat (2 ^ (b % 64))
  have hpos_r : 0 < 2 ^ (b % 64) := by positivity
  have hlt_r : (rdW s (ptr + 8 * (b / 64))).toNat % 2 ^ (b % 64) < 2 ^ (b % 64) :=
    Nat.mod_lt _ hpos_r
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod_r
  have hq_eq : (rdW s (ptr + 8 * (b / 64))).toNat / 2 ^ (b % 64) = 2 * m := by
    rw [hm, show 2 ^ (b % 64) * 2 * m = (2 * m) * 2 ^ (b % 64) by ring,
        Nat.mul_div_cancel _ hpos_r]
  rw [hq_eq]; omega

-- Sub-block 1 spec: `isqrtCmpGeCode`
private theorem isqrtCmpGe_spec {regions : MemoryRegions} {image : Image}
    {base res rem M : Nat} {s : State}
    (hslice : SliceAt image base isqrtCmpGeCode)
    (hres : BufOk regions image res M false) (hrem : BufOk regions image rem M false)
    (hM : M < 2 ^ 61) (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 res)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 M) :
    ∃ s' : State, GuardedRunsLe regions image s s' (4 + 10 * M) (4 + 10 * M) ∧
      s'.pc = pcAt (base + 13) ∧ s'.mem = s.mem ∧
      (∀ r, IsNotTemp r → r ≠ .x16 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x16 = (if getU s res M ≤ getU s rem M then 1#64 else 0#64) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx16_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hloop : ∀ k, k ≤ M → ∀ st : State,
      st.pc = pcAt (base + 2) → st.mem = s.mem →
      st.getReg .x5 = BitVec.ofNat 64 k →
      st.getReg .x16 = 1#64 →
      (∀ r, IsNotTemp r → r ≠ .x16 → st.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRunsLe regions image st sf (2 + 10 * k) (2 + 10 * k) ∧
        sf.pc = pcAt (base + 13) ∧ sf.mem = s.mem ∧
        (∀ r, IsNotTemp r → r ≠ .x16 → sf.getReg r = s.getReg r) ∧
        sf.getReg .x16 = (if getU s res k ≤ getU s rem k then 1#64 else 0#64) := by
    intro k
    induction k with
    | zero =>
      intro _ st hpc_k hm_k hx5_k hx16_k hreg_k
      have h0 : st.getReg .x5 = st.getReg .x0 := by rw [hx5_k, getReg_x0]
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_k)
          hpc_k h0 (pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hpct1, hmt1.trans hm_k,
        fun r hr h16 => (hrt1 r).trans (hreg_k r hr h16), ?_⟩
      rw [hrt1 .x16, hx16_k, getU_zero, getU_zero]; rfl
    | succ k ih =>
      intro hk st hpc_k hm_k hx5_k hx16_k hreg_k
      have hne0 : st.getReg .x5 ≠ st.getReg .x0 := by
        rw [hx5_k, getReg_x0]; intro h
        have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_k) hpc_k hne0
      obtain ⟨t2, rt2, hpct2, hmt2, hx5_2', hrt2⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
      have hx5_dec : t2.getReg .x5 = BitVec.ofNat 64 k := by
        rw [hx5_2', hrt1 .x5, hx5_k, bv64_sub_one (by omega) (by omega)]; rfl
      obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3) hpct3 (by decide)
      have h6_off : t3.getReg .x6 = BitVec.ofNat 64 (8 * k) := by
        rw [hx6_3, hx5_dec, slli3_eq_mul8 (by omega)]
      have hrem_addr : t4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx7_4, hrt3 .x11 (by decide), hrt2 .x11 (by decide),
            hrt1 .x11, (hreg_k .x11 (by decide) (by decide)).trans hx11, h6_off, bv64_add]
      obtain ⟨t5, rt5, hpct5, hmt5, hx28_5, hrt5⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4)
          hpct4 hrem (by omega) hrem_addr (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hx7_6, hrt6⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5 (by decide)
      have hres_addr : t6.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx7_6, hrt5 .x10 (by decide), hrt4 .x10 (by decide),
            hrt3 .x10 (by decide), hrt2 .x10 (by decide), hrt1 .x10,
            (hreg_k .x10 (by decide) (by decide)).trans hx10,
            hrt5 .x6 (by decide), hrt4 .x6 (by decide), h6_off, bv64_add]
      obtain ⟨t7, rt7, hpct7, hmt7, hx29_7, hrt7⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct6)
          hpct6 hres (by omega) hres_addr (by decide)
      have hm7 : t7.mem = s.mem :=
        hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm_k))))))
      have ha_eq : t7.getReg .x28 = rdW s (rem + 8 * k) := by
        rw [hrt7 .x28 (by decide), hrt6 .x28 (by decide), hx28_5]
        unfold rdW MachineState.getMem; rw [hmt4, hmt3, hmt2, hmt1, hm_k]
      have hb_eq : t7.getReg .x29 = rdW s (res + 8 * k) := by
        rw [hx29_7]; unfold rdW MachineState.getMem; rw [hmt6, hmt5, hmt4, hmt3, hmt2, hmt1, hm_k]
      have h7_nt : ∀ r, IsNotTemp r → t7.getReg r = st.getReg r := fun r hr =>
        (hrt7 r hr.2.2.2.2.1).trans ((hrt6 r hr.2.2.1).trans ((hrt5 r hr.2.2.2.1).trans
          ((hrt4 r hr.2.2.1).trans ((hrt3 r hr.2.1).trans ((hrt2 r hr.1).trans (hrt1 r))))))
      have r_pre : GuardedRuns regions image st t7 7 7 :=
        (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
      have hu_res := getU_lt s res k; have hu_rem := getU_lt s rem k
      by_cases hlt : (rdW s (rem + 8 * k)).toNat < (rdW s (res + 8 * k)).toNat
      · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
          step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7)
            hpct7 (by rw [ha_eq, hb_eq]; exact hlt) (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨t9, rt9, hpct9, hmt9, hx16_9, hrt9⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct8) hpct8 (by decide)
        refine ⟨t9, (GuardedRunsLe.of_exact ((r_pre.thenDo rt8).thenDo rt9)).mono (by omega) (by omega),
          hpct9, hmt9.trans (hmt8.trans hm7),
          fun r hr h16 => (hrt9 r h16).trans ((hrt8 r).trans ((h7_nt r hr).trans (hreg_k r hr h16))),
          ?_⟩
        have hnot : ¬(getU s res (k + 1) ≤ getU s rem (k + 1)) := by
          rw [getU_succ, getU_succ]; nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * k)]
        rw [hx16_9, sext12_zero]; simp only [hnot, ↓reduceIte]
      · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
          step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7)
            hpct7 (by rw [ha_eq, hb_eq]; exact Nat.le_of_not_lt hlt)
        by_cases hgt : (rdW s (res + 8 * k)).toNat < (rdW s (rem + 8 * k)).toNat
        · obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8)
              hpct8 (by rw [hrt8 .x29, hrt8 .x28, ha_eq, hb_eq]; exact hgt)
              (pcAt_br base (by omega) (by decide) (by decide))
          refine ⟨t9, (GuardedRunsLe.of_exact ((r_pre.thenDo rt8).thenDo rt9)).mono (by omega) (by omega),
            hpct9, hmt9.trans (hmt8.trans hm7),
            fun r hr h16 => (hrt9 r).trans ((hrt8 r).trans ((h7_nt r hr).trans (hreg_k r hr h16))),
            ?_⟩
          have hle : getU s res (k + 1) ≤ getU s rem (k + 1) := by
            rw [getU_succ, getU_succ]; nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * k)]
          rw [hrt9 .x16, hrt8 .x16, h7_nt .x16 (by decide), hx16_k]; simp only [hle, ↓reduceIte]
        · have heq : (rdW s (rem + 8 * k)).toNat = (rdW s (res + 8 * k)).toNat := by omega
          obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8)
              hpct8 (by rw [hrt8 .x29, hrt8 .x28, ha_eq, hb_eq]; exact Nat.le_of_not_lt hgt)
          obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
            step_j_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9) hpct9
              (pcAt_jl base (by omega) (by decide) (by decide))
          have hx5_10 : t10.getReg .x5 = BitVec.ofNat 64 k := by
            rw [hrt10 .x5, hrt9 .x5, hrt8 .x5, hrt7 .x5 (by decide), hrt6 .x5 (by decide),
                hrt5 .x5 (by decide), hrt4 .x5 (by decide), hrt3 .x5 (by decide), hx5_dec]
          obtain ⟨sf, rf, hpcf, hmf, hregf, hresf⟩ := ih (by omega) t10 hpct10
            (hmt10.trans (hmt9.trans (hmt8.trans hm7))) hx5_10
            ((hrt10 .x16).trans ((hrt9 .x16).trans ((hrt8 .x16).trans ((h7_nt .x16 (by decide)).trans hx16_k))))
            (fun r hr h16 => (hrt10 r).trans ((hrt9 r).trans ((hrt8 r).trans ((h7_nt r hr).trans (hreg_k r hr h16)))))
          refine ⟨sf, ((GuardedRunsLe.of_exact (((r_pre.thenDo rt8).thenDo rt9).thenDo rt10)).thenDo rf).mono
              (by omega) (by omega), hpcf, hmf, hregf, ?_⟩
          rw [hresf, getU_succ, getU_succ, heq]
          have hiff : getU s res k ≤ getU s rem k ↔
              getU s res k + (rdW s (res + 8 * k)).toNat * 2 ^ (64 * k) ≤
              getU s rem k + (rdW s (res + 8 * k)).toNat * 2 ^ (64 * k) := by omega
          simp only [hiff]
  obtain ⟨sf, rloop, hpcf, hmf, hregf, hresf⟩ := hloop M le_rfl s2 hpc2 (hm2.trans hm1)
    (hx5_2.trans ((hr1 .x17 (by decide)).trans hx17))
    ((hr2 .x16 (by decide)).trans (hx16_1.trans sext12_one))
    (fun r hr h16 => (hr2 r hr.1).trans (hr1 r h16))
  exact ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).mono (by omega) (by omega),
    hpcf, hmf, hregf, hresf⟩

-- Sub-block 2 spec: `isqrtSubIfGeCode`
private theorem isqrtSubIfGe_spec {regions : MemoryRegions} {image : Image}
    {base res rem M : Nat} {s : State}
    (hslice : SliceAt image base isqrtSubIfGeCode)
    (hres : BufOk regions image res M false) (hrem : BufOk regions image rem M true)
    (hdisj : res + 8 * M ≤ rem ∨ rem + 8 * M ≤ res)
    (hM : M < 2 ^ 61) (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 res)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (hx16 : s.getReg .x16 = (if getU s res M ≤ getU s rem M then 1#64 else 0#64))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 M) :
    ∃ s' : State, GuardedRunsLe regions image s s' (4 + 15 * M) (4 + 15 * M) ∧
      s'.pc = pcAt (base + 18) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' rem (rem + 8 * M) ∧
      getU s' rem M = if getU s res M ≤ getU s rem M then getU s rem M - getU s res M else getU s rem M := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  by_cases hge : getU s res M ≤ getU s rem M
  · have hne0 : s.getReg .x16 ≠ s.getReg .x0 := by
      rw [hx16, getReg_x0]; simp only [hge, ↓reduceIte]; decide
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hne0
    obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct2) hpct2 (by decide)
    rw [sext12_zero] at hx5_2 hx6_3
    have hm3 : t3.mem = s.mem := hmt3.trans (hmt2.trans hmt1)
    let Inv : Nat → State → Prop := fun k st =>
      st.pc = pcAt (base + 3) ∧
      st.getReg .x5 = BitVec.ofNat 64 k ∧
      (st.getReg .x6).toNat ≤ 1 ∧
      (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
      (∀ j, k ≤ j → j < M → rdW st (rem + 8 * j) = rdW s (rem + 8 * j)) ∧
      (∀ j, j < M → rdW st (res + 8 * j) = rdW s (res + 8 * j)) ∧
      getU st rem k + getU s res k = getU s rem k + (st.getReg .x6).toNat * 2 ^ (64 * k)
    have h0 : Inv 0 t3 := ⟨hpct3, (hrt3 .x5 (by decide)).trans hx5_2,
      by rw [hx6_3, show (0#64).toNat = 0 from rfl]; exact Nat.zero_le 1,
      fun r hr => (hrt3 r hr.2.1).trans ((hrt2 r hr.1).trans (hrt1 r)),
      fun j _ _ => by unfold rdW MachineState.getMem; rw [hm3],
      fun j _ => by unfold rdW MachineState.getMem; rw [hm3],
      by rw [getU_zero, getU_zero, getU_zero, hx6_3, show (0#64).toNat = 0 from rfl]; decide⟩
    have hstep : ∀ k st, k < M → Inv k st →
        ∃ st', GuardedRunsLe regions image st st' 15 15 ∧
          MemOnlyIn st st' rem (rem + 8 * M) ∧ Inv (k + 1) st' := by
      intro k st hk ⟨hpc_k, hx5_k, hbr_k, hreg_k, hrem_d, hrem_s, hdiff_k⟩
      have hx10_k := (hreg_k .x10 (by decide)).trans hx10
      have hx11_k := (hreg_k .x11 (by decide)).trans hx11
      have hx17_k := (hreg_k .x17 (by decide)).trans hx17
      have hlt_k : (st.getReg .x5).toNat < (st.getReg .x17).toNat := by
        rw [hx5_k, hx17_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
      obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc_k) hpc_k hlt_k
      obtain ⟨u2, ru2, hpcu2, hmu2, hx7_2, hru2⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpcu1) hpcu1 (by decide)
      obtain ⟨u3, ru3, hpcu3, hmu3, hx28_3, hru3⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpcu2) hpcu2 (by decide)
      have h7_off : u2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
        rw [hx7_2, hru1 .x5, hx5_k, slli3_eq_mul8 (by omega)]
      have hrem_addr : u3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx28_3, hru2 .x11 (by decide), hru1 .x11, hx11_k, h7_off, bv64_add]
      obtain ⟨u4, ru4, hpcu4, hmu4, hx28_4, hru4⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpcu3)
          hpcu3 hrem.toRead hk hrem_addr (by decide)
      obtain ⟨u5, ru5, hpcu5, hmu5, hx29_5, hru5⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpcu4) hpcu4 (by decide)
      have hres_addr : u5.getReg .x29 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx29_5, hru4 .x10 (by decide), hru3 .x10 (by decide),
            hru2 .x10 (by decide), hru1 .x10, hx10_k, hru4 .x7 (by decide), hru3 .x7 (by decide), h7_off, bv64_add]
      obtain ⟨u6, ru6, hpcu6, hmu6, hx29_6, hru6⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpcu5)
          hpcu5 hres hk hres_addr (by decide)
      obtain ⟨u7, ru7, hpcu7, hmu7, hx31_7, hru7⟩ :=
        step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcu6) hpcu6 (by decide)
      obtain ⟨u8, ru8, hpcu8, hmu8, hx30_8, hru8⟩ :=
        step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpcu7) hpcu7 (by decide)
      obtain ⟨u9, ru9, hpcu9, hmu9, hx29_9, hru9⟩ :=
        step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpcu8) hpcu8 (by decide)
      obtain ⟨u10, ru10, hpcu10, hmu10, hx28_10, hru10⟩ :=
        step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpcu9) hpcu9 (by decide)
      obtain ⟨u11, ru11, hpcu11, hmu11, hx6_11, hru11⟩ :=
        step_or_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpcu10) hpcu10 (by decide)
      obtain ⟨u12, ru12, hpcu12, hmu12, hx7_12, hru12⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpcu11) hpcu11 (by decide)
      have h11_nt : ∀ r, IsNotTemp r → u11.getReg r = s.getReg r := fun r hr =>
        (hru11 r hr.2.1).trans ((hru10 r hr.2.2.2.1).trans ((hru9 r hr.2.2.2.2.1).trans
          ((hru8 r hr.2.2.2.2.2.1).trans ((hru7 r hr.2.2.2.2.2.2).trans ((hru6 r hr.2.2.2.2.1).trans
            ((hru5 r hr.2.2.2.2.1).trans ((hru4 r hr.2.2.2.1).trans ((hru3 r hr.2.2.2.1).trans
              ((hru2 r hr.2.2.1).trans ((hru1 r).trans (hreg_k r hr)))))))))))
      have h11_7 : u11.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
        rw [hru11 .x7 (by decide), hru10 .x7 (by decide), hru9 .x7 (by decide), hru8 .x7 (by decide),
            hru7 .x7 (by decide), hru6 .x7 (by decide), hru5 .x7 (by decide), hru4 .x7 (by decide),
            hru3 .x7 (by decide), h7_off]
      have hwr_addr : u12.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx7_12, h11_nt .x11 (by decide), hx11, h11_7, bv64_add]
      obtain ⟨u13, ru13, hpcu13, hwru13, hfru13, hru13⟩ :=
        step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpcu12)
          hpcu12 hrem hk hwr_addr
      have h13_5 : u13.getReg .x5 = BitVec.ofNat 64 k := by
        rw [hru13 .x5, hru12 .x5 (by decide), hru11 .x5 (by decide), hru10 .x5 (by decide),
            hru9 .x5 (by decide), hru8 .x5 (by decide), hru7 .x5 (by decide), hru6 .x5 (by decide),
            hru5 .x5 (by decide), hru4 .x5 (by decide), hru3 .x5 (by decide), hru2 .x5 (by decide),
            hru1 .x5, hx5_k]
      obtain ⟨u14, ru14, hpcu14, hmu14, hx5_14, hru14⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpcu13)
          hpcu13 (by decide) h13_5 (by decide)
      obtain ⟨u15, ru15, hpcu15, hmu15, hru15⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpcu14) hpcu14
          (pcAt_jl base (by omega) (by decide) (by decide))
      set a := rdW s (rem + 8 * k); set b := rdW s (res + 8 * k); set br := st.getReg .x6
      have ha_eq : u6.getReg .x28 = a := by
        rw [hru6 .x28 (by decide), hru5 .x28 (by decide), hx28_4,
            show rdW u3 (rem + 8 * k) = rdW st (rem + 8 * k) by
              unfold rdW MachineState.getMem; rw [hmu3, hmu2, hmu1]]
        exact hrem_d k le_rfl hk
      have hb_eq : u6.getReg .x29 = b := by
        rw [hx29_6, show rdW u5 (res + 8 * k) = rdW st (res + 8 * k) by
          unfold rdW MachineState.getMem; rw [hmu5, hmu4, hmu3, hmu2, hmu1]]
        exact hrem_s k hk
      have hbr_eq : u8.getReg .x6 = br := by
        rw [hru8 .x6 (by decide), hru7 .x6 (by decide), hru6 .x6 (by decide), hru5 .x6 (by decide),
            hru4 .x6 (by decide), hru3 .x6 (by decide), hru2 .x6 (by decide), hru1 .x6]
      have hb1_eq : u7.getReg .x31 = if BitVec.ult a b then 1#64 else 0#64 := by
        rw [hx31_7, ha_eq, hb_eq]
      have hd1_eq : u8.getReg .x30 = a - b := by
        rw [hx30_8, hru7 .x28 (by decide), hru7 .x29 (by decide), ha_eq, hb_eq]
      have hb2_eq : u9.getReg .x29 = if BitVec.ult (a - b) br then 1#64 else 0#64 := by
        rw [hx29_9, hd1_eq, hbr_eq]
      have hd2_eq : u10.getReg .x28 = a - b - br := by
        rw [hx28_10, hru9 .x30 (by decide), hd1_eq, hru9 .x6 (by decide), hbr_eq]
      have hbout_eq : u15.getReg .x6 =
          (if BitVec.ult a b then 1#64 else 0#64) |||
          (if BitVec.ult (a - b) br then 1#64 else 0#64) := by
        rw [hru15 .x6, hru14 .x6 (by decide), hru13 .x6, hru12 .x6 (by decide), hx6_11,
            hru10 .x31 (by decide), hru9 .x31 (by decide), hru8 .x31 (by decide), hb1_eq,
            hru10 .x29 (by decide), hb2_eq]
      have hm_pre : u12.mem = st.mem := by
        rw [hmu12, hmu11, hmu10, hmu9, hmu8, hmu7, hmu6, hmu5, hmu4, hmu3, hmu2, hmu1]
      have hwr_eq : rdW u15 (rem + 8 * k) = a - b - br := by
        rw [show rdW u15 (rem + 8 * k) = rdW u13 (rem + 8 * k) by
          unfold rdW MachineState.getMem; rw [hmu15, hmu14], hwru13,
          hru12 .x28 (by decide), hru11 .x28 (by decide), hd2_eq]
      have hmem : MemOnlyIn st u15 rem (rem + 8 * M) := fun addr haddr hd => by
        rw [show rdW u15 addr = rdW u13 addr by unfold rdW MachineState.getMem; rw [hmu15, hmu14],
            hfru13 addr haddr (by omega)]
        unfold rdW MachineState.getMem; rw [hm_pre]
      have hprev : getU u15 rem k = getU st rem k := getU_congr fun j hj => by
        rw [show rdW u15 (rem + 8 * j) = rdW u13 (rem + 8 * j) by
          unfold rdW MachineState.getMem; rw [hmu15, hmu14],
          hfru13 (rem + 8 * j) (by have := hrem.lt_pow64; omega) (by omega)]
        unfold rdW MachineState.getMem; rw [hm_pre]
      -- Prove single-limb borrow arithmetic directly
      have hsub_step :
          ((if BitVec.ult a b then 1#64 else 0#64) ||| (if BitVec.ult (a - b) br then 1#64 else 0#64)).toNat ≤ 1 ∧
          (a - b - br).toNat + b.toNat + br.toNat =
            a.toNat + ((if BitVec.ult a b then 1#64 else 0#64) |||
              (if BitVec.ult (a - b) br then 1#64 else 0#64)).toNat * 2 ^ 64 := by
        have ha' := a.isLt; have hb' := b.isLt
        have h1 : (a - b).toNat + b.toNat =
            a.toNat + (if BitVec.ult a b then 1#64 else 0#64).toNat * 2 ^ 64 := by
          by_cases h : BitVec.ult a b = true
          · simp only [h, ↓reduceIte, show (1#64).toNat = 1 from rfl, BitVec.toNat_sub]
            have := BitVec.ult_iff_toNat_lt.mp h; omega
          · have hf : BitVec.ult a b = false := Bool.eq_false_iff.mpr h
            simp only [hf, Bool.false_eq_true, ↓reduceIte, show (0#64).toNat = 0 from rfl, BitVec.toNat_sub]
            have : b.toNat ≤ a.toNat := Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
            omega
        set d1 := a - b
        have hd1' := d1.isLt
        have h2 : (d1 - br).toNat + br.toNat =
            d1.toNat + (if BitVec.ult d1 br then 1#64 else 0#64).toNat * 2 ^ 64 := by
          by_cases h : BitVec.ult d1 br = true
          · simp only [h, ↓reduceIte, show (1#64).toNat = 1 from rfl, BitVec.toNat_sub]
            have := BitVec.ult_iff_toNat_lt.mp h; omega
          · have hf : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr h
            simp only [hf, Bool.false_eq_true, ↓reduceIte, show (0#64).toNat = 0 from rfl, BitVec.toNat_sub]
            have : br.toNat ≤ d1.toNat := Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
            omega
        by_cases hb1 : BitVec.ult a b = true <;> by_cases hb2 : BitVec.ult d1 br = true
        · simp only [hb1, hb2, ↓reduceIte, show (1#64).toNat = 1 from rfl] at h1 h2
          have := (d1 - br).isLt; omega
        · have hb2f : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr hb2
          simp only [hb1, hb2f, Bool.false_eq_true, ↓reduceIte, show (1#64 ||| 0#64) = 1#64 by decide,
            show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl] at h1 h2 ⊢; omega
        · have hb1f : BitVec.ult a b = false := Bool.eq_false_iff.mpr hb1
          simp only [hb1f, hb2, Bool.false_eq_true, ↓reduceIte, show (0#64 ||| 1#64) = 1#64 by decide,
            show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl] at h1 h2 ⊢; omega
        · have hb1f : BitVec.ult a b = false := Bool.eq_false_iff.mpr hb1
          have hb2f : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr hb2
          simp only [hb1f, hb2f, Bool.false_eq_true, ↓reduceIte, show (0#64 ||| 0#64) = 0#64 by decide,
            show (0#64).toNat = 0 from rfl] at h1 h2 ⊢; omega
      have hrun : GuardedRuns regions image st u15 15 15 :=
        (((((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo
          ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12).thenDo ru13).thenDo
          ru14).thenDo ru15
      refine ⟨u15, GuardedRunsLe.of_exact hrun, hmem, hpcu15, (hru15 .x5).trans hx5_14,
        by rw [hbout_eq]; exact hsub_step.1,
        fun r hr => (hru15 r).trans ((hru14 r hr.1).trans ((hru13 r).trans
          ((hru12 r hr.2.2.1).trans (h11_nt r hr)))),
        fun j hj1 hj2 => by
          rw [show rdW u15 (rem + 8 * j) = rdW u13 (rem + 8 * j) by
            unfold rdW MachineState.getMem; rw [hmu15, hmu14],
            hfru13 (rem + 8 * j) (by have := hrem.lt_pow64; omega) (by omega),
            show rdW u12 (rem + 8 * j) = rdW st (rem + 8 * j) by
              unfold rdW MachineState.getMem; rw [hm_pre]]
          exact hrem_d j (by omega) hj2,
        fun j hj => by
          rw [hmem.rdW_eq (by have := hres.lt_pow64; omega) (by rcases hdisj with h | h <;> omega)]
          exact hrem_s j hj,
        ?_⟩
      rw [getU_succ, getU_succ, getU_succ, hprev, hwr_eq, hbout_eq,
          show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
      have hmul := congrArg (· * 2 ^ (64 * k)) hsub_step.2
      linarith
    obtain ⟨sf0, rloop, hmloop, hpcsf0, hx5_sf0, hbr_sf0, hreg_sf0, _, _, hdiff_sf0⟩ :=
      GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b rem (rem + 8 * M))
        (fun st => MemOnlyIn.refl st rem (rem + 8 * M))
        (fun _ _ _ => MemOnlyIn.trans) M hstep h0
    have hge_k : (sf0.getReg .x17).toNat ≤ (sf0.getReg .x5).toNat := by
      rw [hx5_sf0, (hreg_sf0 .x17 (by decide)).trans hx17, bv64_toNat_eq (by omega)]
    obtain ⟨sf, rsf, hpcsf, hmsf, hrsf⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpcsf0)
        hpcsf0 hge_k (pcAt_br base (by omega) (by decide) (by decide))
    have hbr0 : (sf0.getReg .x6).toNat = 0 := by
      have hlt := getU_lt sf0 rem M
      have hpos : 0 < 2 ^ (64 * M) := by positivity
      nlinarith
    have hrun := ((GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3)).thenDo rloop).thenDo
      (GuardedRunsLe.of_exact rsf)
    refine ⟨sf, hrun.mono (by omega) (by omega), hpcsf,
      fun r hr => (hrsf r).trans (hreg_sf0 r hr),
      ((MemOnlyIn.of_mem_eq hm3 rem (rem + 8 * M)).trans hmloop).trans
        (MemOnlyIn.of_mem_eq hmsf rem (rem + 8 * M)),
      ?_⟩
    simp only [hge, ↓reduceIte]
    have hu_sf : getU sf rem M = getU sf0 rem M :=
      getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmsf]
    rw [hu_sf]
    rw [hbr0, Nat.zero_mul, Nat.add_zero] at hdiff_sf0
    omega
  · have h0 : s.getReg .x16 = s.getReg .x0 := by
      rw [hx16, getReg_x0]; simp only [hge, ↓reduceIte]
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 h0
        (pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hpct1,
      fun r _ => hrt1 r, MemOnlyIn.of_mem_eq hmt1 rem (rem + 8 * M), ?_⟩
    simp only [hge, ↓reduceIte]
    exact getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmt1]

-- Sub-block 3 spec: `isqrtShr1Code`
private theorem isqrtShr1_spec {regions : MemoryRegions} {image : Image}
    {base res M : Nat} {s : State}
    (hslice : SliceAt image base isqrtShr1Code)
    (hres : BufOk regions image res M true)
    (hM : M < 2 ^ 61) (heven : getU s res M % 2 = 0)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 res)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 M) :
    ∃ s' : State, GuardedRunsLe regions image s s' (3 + 10 * M) (3 + 10 * M) ∧
      s'.pc = pcAt (base + 12) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' res (res + 8 * M) ∧
      2 * getU s' res M = getU s res M := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_zero] at hx6_2
  let Inv : Nat → State → Prop := fun k st =>
    k ≤ M ∧ st.pc = pcAt (base + 2) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, j < k → rdW st (res + 8 * j) = rdW s (res + 8 * j)) ∧
    ∃ c : Nat, c ≤ 1 ∧ st.getReg .x6 = BitVec.ofNat 64 c <<< (63 : BitVec 6).toNat ∧
      2 * getU st (res + 8 * k) (M - k) + c = getU s (res + 8 * k) (M - k)
  have h0 : Inv M s2 := ⟨le_rfl, hpc2, (hr2 .x5 (by decide)).trans (hx5_1.trans hx17),
    fun r hr => (hr2 r hr.2.1).trans (hr1 r hr.1),
    fun j _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
    ⟨0, Nat.zero_le 1, by rw [hx6_2]; decide,
      by rw [Nat.sub_self, getU_zero, getU_zero]⟩⟩
  have hstep : ∀ k st, Inv (k + 1) st →
      ∃ st', GuardedRunsLe regions image st st' 10 10 ∧
        MemOnlyIn st st' res (res + 8 * M) ∧ Inv k st' := by
    intro k st ⟨hk_le, hpc_k, hx5_k, hreg_k, hlo_k, c, hc, hx6_k, hhi_k⟩
    have hne0 : st.getReg .x5 ≠ st.getReg .x0 := by
      rw [hx5_k, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_k) hpc_k hne0
    obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
    have hx5_dec : t2.getReg .x5 = BitVec.ofNat 64 k := by
      rw [hx5_2, hrt1 .x5, hx5_k, bv64_sub_one (by omega) (by omega)]; rfl
    obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3) hpct3 (by decide)
    have haddr : t4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_4, hrt3 .x10 (by decide), hrt2 .x10 (by decide),
          hrt1 .x10, (hreg_k .x10 (by decide)).trans hx10, hx7_3, hx5_dec,
          slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t5, rt5, hpct5, hmt5, hx28_5, hrt5⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4)
        hpct4 hres.toRead (by omega) haddr (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hx29_6, hrt6⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5 (by decide)
    obtain ⟨t7, rt7, hpct7, hmt7, hx29_7, hrt7⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct6) hpct6 (by decide)
    have h7_addr : t7.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * k) := by
      rw [hrt7 .x7 (by decide), hrt6 .x7 (by decide), hrt5 .x7 (by decide), haddr]
    obtain ⟨t8, rt8, hpct8, hwr8, hfr8, hrt8⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7)
        hpct7 hres (by omega) h7_addr
    obtain ⟨t9, rt9, hpct9, hmt9, hx6_9, hrt9⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8) hpct8 (by decide)
    obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9) hpct9
        (pcAt_jl base (by omega) (by decide) (by decide))
    set w := rdW s (res + 8 * k)
    have hm_pre : t7.mem = st.mem := by rw [hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]
    have hm_post : t10.mem = t8.mem := by rw [hmt10, hmt9]
    have hw_eq : t5.getReg .x28 = w := by
      rw [hx28_5, show rdW t4 (res + 8 * k) = rdW st (res + 8 * k) by
        unfold rdW MachineState.getMem; rw [hmt4, hmt3, hmt2, hmt1]]
      exact hlo_k k (by omega)
    have hwr_val : rdW t10 (res + 8 * k) =
        (w >>> (1 : BitVec 6).toNat) ||| (BitVec.ofNat 64 c <<< (63 : BitVec 6).toNat) := by
      rw [show rdW t10 (res + 8 * k) = rdW t8 (res + 8 * k) by
        unfold rdW MachineState.getMem; rw [hm_post], hwr8, hx29_7, hx29_6, hw_eq,
        hrt6 .x6 (by decide), hrt5 .x6 (by decide), hrt4 .x6 (by decide), hrt3 .x6 (by decide),
        hrt2 .x6 (by decide), hrt1 .x6, hx6_k]
    have hc'_eq : t10.getReg .x6 = BitVec.ofNat 64 (w.toNat % 2) <<< (63 : BitVec 6).toNat := by
      rw [hrt10 .x6, hx6_9, hrt8 .x28, hrt7 .x28 (by decide), hrt6 .x28 (by decide), hw_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega),
          show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have hw := w.isLt
      have hdm := Nat.div_add_mod w.toNat 2
      have hsplit : w.toNat * 2 ^ 63 = (w.toNat % 2) * 2 ^ 63 + (w.toNat / 2) * 2 ^ 64 := by omega
      rw [hsplit, Nat.add_mul_mod_self_right]
    have hmem : MemOnlyIn st t10 res (res + 8 * M) := fun a ha hd => by
      rw [show rdW t10 a = rdW t8 a by unfold rdW MachineState.getMem; rw [hm_post],
          hfr8 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hm_pre]
    have hhi_eq : getU t10 (res + 8 * (k + 1)) (M - (k + 1)) = getU st (res + 8 * (k + 1)) (M - (k + 1)) :=
      getU_congr fun j hj => by
        rw [show rdW t10 (res + 8 * (k + 1) + 8 * j) = rdW t8 (res + 8 * (k + 1) + 8 * j) by
          unfold rdW MachineState.getMem; rw [hm_post],
          hfr8 (res + 8 * (k + 1) + 8 * j) (by have := hres.lt_pow64; omega) (by omega)]
        unfold rdW MachineState.getMem; rw [hm_pre]
    have hstep_sum : 2 * getU t10 (res + 8 * k) (M - k) + w.toNat % 2 = getU s (res + 8 * k) (M - k) := by
      have hs1 := getU_split_at t10 (res + 8 * k) (M - k) 1 (by omega)
      have hs2 := getU_split_at s (res + 8 * k) (M - k) 1 (by omega)
      have haddr_next : res + 8 * k + 8 * 1 = res + 8 * (k + 1) := by omega
      have hlen_next : M - k - 1 = M - (k + 1) := by omega
      have h1_t10 : getU t10 (res + 8 * k) 1 = (rdW t10 (res + 8 * k)).toNat := by
        rw [show (1 : Nat) = 0 + 1 from rfl, getU_succ, getU_zero, Nat.zero_add,
            Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      have h1_s : getU s (res + 8 * k) 1 = w.toNat := by
        rw [show (1 : Nat) = 0 + 1 from rfl, getU_succ, getU_zero, Nat.zero_add,
            Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      rw [h1_t10, haddr_next, hlen_next, hhi_eq, hwr_val, bv64_shr1_or_carry w hc] at hs1
      rw [h1_s, haddr_next, hlen_next] at hs2
      rw [hs1, hs2]
      have hdm := Nat.div_add_mod w.toNat 2
      have h64 : (2 ^ (64 * 1) : Nat) = 2 ^ 64 := rfl
      rw [h64]
      have hmul_hi : (2 * getU st (res + 8 * (k + 1)) (M - (k + 1)) + c) * 2 ^ 64 =
          getU s (res + 8 * (k + 1)) (M - (k + 1)) * 2 ^ 64 := congrArg (· * 2 ^ 64) hhi_k
      have hpow64 : 2 * (c * 2 ^ 63) = c * 2 ^ 64 := by
        rw [show (2 ^ 64 : Nat) = 2 * 2 ^ 63 by decide]; ring
      linarith
    have hrun : GuardedRuns regions image st t10 10 10 :=
      (((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo
        rt7).thenDo rt8).thenDo rt9).thenDo rt10)
    refine ⟨t10, GuardedRunsLe.of_exact hrun, hmem, by omega, hpct10,
      (hrt10 .x5).trans ((hrt9 .x5 (by decide)).trans ((hrt8 .x5).trans ((hrt7 .x5 (by decide)).trans
        ((hrt6 .x5 (by decide)).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans
          ((hrt3 .x5 (by decide)).trans hx5_dec))))))),
      fun r hr => (hrt10 r).trans ((hrt9 r hr.2.1).trans ((hrt8 r).trans ((hrt7 r hr.2.2.2.2.1).trans
        ((hrt6 r hr.2.2.2.2.1).trans ((hrt5 r hr.2.2.2.1).trans ((hrt4 r hr.2.2.1).trans
          ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.1).trans ((hrt1 r).trans (hreg_k r hr)))))))))),
      fun j hj => by
        rw [show rdW t10 (res + 8 * j) = rdW t8 (res + 8 * j) by
          unfold rdW MachineState.getMem; rw [hm_post],
          hfr8 (res + 8 * j) (by have := hres.lt_pow64; omega) (by omega),
          show rdW t7 (res + 8 * j) = rdW st (res + 8 * j) by
            unfold rdW MachineState.getMem; rw [hm_pre]]
        exact hlo_k j (by omega),
      ⟨w.toNat % 2, by omega, hc'_eq, hstep_sum⟩⟩
  obtain ⟨s3, rloop, hmloop, _, hpc3, hx5_3, hreg3, _, c, hc, _, hsum3⟩ :=
    GuardedRunsLe.loop_down (R := fun a b => MemOnlyIn a b res (res + 8 * M))
      (fun st => MemOnlyIn.refl st res (res + 8 * M))
      (fun _ _ _ => MemOnlyIn.trans) hstep M s2 h0
  have h0_5 : s3.getReg .x5 = s3.getReg .x0 := by rw [hx5_3, getReg_x0]
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc3) hpc3 h0_5
      (pcAt_br base (by omega) (by decide) (by decide))
  rw [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at hsum3
  have hc0 : c = 0 := by omega
  have hrun := ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo (GuardedRunsLe.of_exact r4)
  refine ⟨s4, hrun.mono (by omega) (by omega), hpc4,
    fun r hr => (hr4 r).trans (hreg3 r hr),
    ((MemOnlyIn.of_mem_eq (hm2.trans hm1) res (res + 8 * M)).trans hmloop).trans
      (MemOnlyIn.of_mem_eq hm4 res (res + 8 * M)),
    ?_⟩
  have hu4 : getU s4 res M = getU s3 res M :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm4]
  rw [hu4]
  omega

/-- Master relocatable theorem for multi-limb `2L → L` integer square root (`biIsqrtCode`). -/
theorem biIsqrt_spec {regions : MemoryRegions} {image : Image}
    {base res rem L ret : Nat} {s : State}
    (hslice : SliceAt image base biIsqrtCode)
    (hres : BufOk regions image res (2 * L) true)
    (hrem : BufOk regions image rem (2 * L) true)
    (hdisj : res + 16 * L ≤ rem ∨ rem + 16 * L ≤ res)
    (hLpos : 0 < L) (hL : L < 2 ^ 56) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 res)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rem)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State,
      GuardedRunsLe regions image s s'
        (6 + 12 * L + 64 * L * (31 + 70 * L)) (6 + 12 * L + 64 * L * (31 + 70 * L)) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a res (res + 16 * L) ∨ InRange a rem (rem + 16 * L)) ∧
      getU s' res (2 * L) = Nat.sqrt (getU s rem (2 * L)) ∧
      getU s' res L = Nat.sqrt (getU s rem (2 * L)) ∧
      getU s' rem (2 * L) + Nat.sqrt (getU s rem (2 * L)) * Nat.sqrt (getU s rem (2 * L)) =
        getU s rem (2 * L) := by
  set X := getU s rem (2 * L)
  have hX_lt : X < 2 ^ (64 * (2 * L)) := getU_lt s rem (2 * L)
  let ModP : Nat → Prop := fun a => InRange a res (res + 16 * L) ∨ InRange a rem (rem + 16 * L)
  have hsl_cmp : SliceAt image (base + 21) isqrtCmpGeCode :=
    hslice.of_subslice_eq (off := 21) (by decide) rfl
  have hsl_sub : SliceAt image (base + 34) isqrtSubIfGeCode :=
    hslice.of_subslice_eq (off := 34) (by decide) rfl
  have hsl_shr : SliceAt image (base + 55) isqrtShr1Code :=
    hslice.of_subslice_eq (off := 55) (by decide) rfl
  -- Phase 1: Init (0..8): zero res[0..2L-1], set x17 = 2*L, x13 = 64*L
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨z1, rz1, hpcz1, hmz1, hx17_z1, hrz1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx5_z2, hrz2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcz1) hpcz1 (by decide)
  rw [sext12_zero] at hx5_z2
  have hz17 : z2.getReg .x17 = BitVec.ofNat 64 (2 * L) := by
    rw [hrz2 .x17 (by decide), hx17_z1, hx12, slli1_eq_mul2 (by omega)]
  let ZInv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 2) ∧ st.getReg .x5 = BitVec.ofNat 64 k ∧
    st.getReg .x17 = BitVec.ofNat 64 (2 * L) ∧
    (∀ r, IsNotTemp r → r ≠ .x17 → st.getReg r = s.getReg r) ∧
    getU st res k = 0
  have hz0 : ZInv 0 z2 := ⟨hpcz2, hx5_z2, hz17,
    fun r hr h17 => (hrz2 r hr.1).trans (hrz1 r h17), getU_zero z2 res⟩
  have hzstep : ∀ k st, k < 2 * L → ZInv k st →
      ∃ st', GuardedRunsLe regions image st st' 6 6 ∧
        MemOnlyIn st st' res (res + 16 * L) ∧ ZInv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hx5_k, hx17_k, hreg_k, hu_k⟩
    have hlt : (st.getReg .x5).toNat < (st.getReg .x17).toNat := by
      rw [hx5_k, hx17_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_k) hpc_k hlt
    obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
    have haddr : t3.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx6_3, hrt2 .x10 (by decide), hrt1 .x10,
          (hreg_k .x10 (by decide) (by decide)).trans hx10, hx6_2, hrt1 .x5, hx5_k,
          slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t4, rt4, hpct4, hwr4, hfr4, hrt4⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
        hpct3 hres hk haddr
    obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4)
        hpct4 (by decide) ((hrt4 .x5).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans
          ((hrt1 .x5).trans hx5_k)))) (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5
        (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨t6, GuardedRunsLe.of_exact (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6),
      fun a ha hd => by
        rw [show rdW t6 a = rdW t4 a by unfold rdW MachineState.getMem; rw [hmt6, hmt5],
            hfr4 a ha (by omega)]
        unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1],
      hpct6, (hrt6 .x5).trans hx5_5,
      (hrt6 .x17).trans ((hrt5 .x17 (by decide)).trans ((hrt4 .x17).trans
        ((hrt3 .x17 (by decide)).trans ((hrt2 .x17 (by decide)).trans ((hrt1 .x17).trans hx17_k))))),
      fun r hr h17 => (hrt6 r).trans ((hrt5 r hr.1).trans ((hrt4 r).trans ((hrt3 r hr.2.1).trans
        ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hreg_k r hr h17)))))),
      ?_⟩
    rw [getU_succ]
    have hprev : getU t6 res k = getU st res k := getU_congr fun j hj => by
      rw [show rdW t6 (res + 8 * j) = rdW t4 (res + 8 * j) by
        unfold rdW MachineState.getMem; rw [hmt6, hmt5],
        hfr4 (res + 8 * j) (by have := hres.lt_pow64; omega) (by omega)]
      unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
    have hcurr : rdW t6 (res + 8 * k) = 0#64 := by
      rw [show rdW t6 (res + 8 * k) = rdW t4 (res + 8 * k) by
        unfold rdW MachineState.getMem; rw [hmt6, hmt5], hwr4, getReg_x0]
    rw [hprev, hu_k, hcurr, Nat.zero_add]; exact Nat.zero_mul _
  obtain ⟨z3, rzloop, hmzloop, hpcz3, hx5_z3, hx17_z3, hreg_z3, hures_z3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b res (res + 16 * L))
      (fun st => MemOnlyIn.refl st res (res + 16 * L))
      (fun _ _ _ => MemOnlyIn.trans) (2 * L) hzstep hz0
  have hz_ge : (z3.getReg .x17).toNat ≤ (z3.getReg .x5).toNat := by
    rw [hx5_z3, hx17_z3, bv64_toNat_eq (by omega)]
  obtain ⟨z4, rz4, hpcz4, hmz4, hrz4⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpcz3) hpcz3 hz_ge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨o0, ro0, hpco0, hmo0, hx13_o0, hro0⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpcz4) hpcz4 (by decide)
  have hm_init_res : MemOnlyIn s o0 res (res + 16 * L) :=
    ((MemOnlyIn.of_mem_eq (hmz2.trans hmz1) res (res + 16 * L)).trans hmzloop).trans
      (MemOnlyIn.of_mem_eq (hmo0.trans hmz4) res (res + 16 * L))
  have hm_init : MemExcept s o0 ModP :=
    MemExcept.of_memOnlyIn hm_init_res fun a h1 h2 => Or.inl ⟨h1, h2⟩
  have ho0_13 : o0.getReg .x13 = BitVec.ofNat 64 (64 * L) := by
    rw [hx13_o0, hrz4 .x12, hreg_z3 .x12 (by decide) (by decide), hx12]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (6 : BitVec 6).toNat = 6 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Phase 2: Main bit countdown m_rem = 64*L down to 0
  let Keep (r : Reg) : Prop := IsCalleeSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12
  let OInv : Nat → State → Prop := fun m st =>
    m ≤ 64 * L ∧ st.pc = pcAt (base + 9) ∧
    st.getReg .x13 = BitVec.ofNat 64 m ∧
    st.getReg .x17 = BitVec.ofNat 64 (2 * L) ∧
    (∀ r, Keep r → st.getReg r = s.getReg r) ∧
    ∃ Q : Nat, 2 ^ m ∣ Q ∧ Q < 2 ^ (64 * L) ∧
      getU st res (2 * L) = Q * 2 ^ m ∧
      getU st rem (2 * L) + Q * Q = X ∧
      X < (Q + 2 ^ m) * (Q + 2 ^ m)
  have ho0 : OInv (64 * L) o0 := ⟨le_rfl, hpco0, ho0_13,
    (hro0 .x17 (by decide)).trans ((hrz4 .x17).trans hx17_z3),
    fun r hr => by
      have hne : IsNotTemp r ∧ r ≠ .x13 ∧ r ≠ .x17 := by
        rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          rfl | rfl | rfl <;> decide
      exact (hro0 r hne.2.1).trans ((hrz4 r).trans (hreg_z3 r hne.1 hne.2.2)),
    ⟨0, dvd_zero _, by positivity,
      by have hu_o0 : getU o0 res (2 * L) = getU z3 res (2 * L) :=
           getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmo0, hmz4]
         rw [hu_o0, hures_z3, Nat.zero_mul],
      by rw [hm_init_res.getU_eq hrem.lt_pow64 (by rcases hdisj with h | h <;> omega)]; omega,
      by rw [Nat.zero_add, ← Nat.pow_add, show 64 * L + 64 * L = 64 * (2 * L) by omega]; exact hX_lt⟩⟩
  have hostep : ∀ m st, OInv (m + 1) st →
      ∃ st', GuardedRunsLe regions image st st' (31 + 70 * L) (31 + 70 * L) ∧
        MemExcept st st' ModP ∧ OInv m st' := by
    intro m st ⟨hm_le, hpc_m, hx13_m, hx17_m, hreg_m, Q, hdiv, hQ, hres_m, hrem_m, hlt_m⟩
    have hx10_m := (hreg_m .x10 (by decide)).trans hx10
    have hx11_m := (hreg_m .x11 (by decide)).trans hx11
    have hne0 : st.getReg .x13 ≠ st.getReg .x0 := by
      rw [hx13_m, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    -- Instructions 9..20: m := m, compute limb_addr & mask, set res[limb] |= mask
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc_m) hpc_m hne0
    obtain ⟨a2, ra2, hpca2, hma2, hx13_2, hra2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpca1) hpca1 (by decide)
    have hm_reg : a2.getReg .x13 = BitVec.ofNat 64 m := by
      rw [hx13_2, hra1 .x13, hx13_m, bv64_sub_one (by omega) (by omega)]; rfl
    obtain ⟨a3, ra3, hpca3, hma3, hx5_3, hra3⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpca2) hpca2 (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx5_4, hra4⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpca3) hpca3 (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx14_5, hra5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpca4) hpca4 (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx5_6, hra6⟩ :=
      step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpca5) hpca5 (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx5_7, hra7⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpca6) hpca6 (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx15_8, hra8⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpca7) hpca7 (by decide)
    obtain ⟨a9, ra9, hpca9, hma9, hx15_9, hra9⟩ :=
      step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpca8) hpca8 (by decide)
    have hlimb_lt : m / 32 < 2 * L := by omega
    have hbit_lt : 2 * (m % 32) < 64 := by omega
    have ha5_14 : a5.getReg .x14 = BitVec.ofNat 64 (res + 8 * (m / 32)) := by
      have hsr : BitVec.ofNat 64 m >>> (5 : BitVec 6).toNat = BitVec.ofNat 64 (m / 32) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
            show (5 : BitVec 6).toNat = 5 from rfl, Nat.shiftRight_eq_div_pow]
      rw [hx14_5, hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hra1 .x10,
          hx10_m, hx5_4, hx5_3, hm_reg, hsr, slli3_eq_mul8 (by omega), bv64_add]
    have ha9_14 : a9.getReg .x14 = BitVec.ofNat 64 (res + 8 * (m / 32)) :=
      (hra9 .x14 (by decide)).trans ((hra8 .x14 (by decide)).trans
        ((hra7 .x14 (by decide)).trans ((hra6 .x14 (by decide)).trans ha5_14)))
    have ha9_15 : a9.getReg .x15 = BitVec.ofNat 64 (2 ^ (2 * (m % 32))) := by
      have hand31 : BitVec.ofNat 64 m &&& signExtend12 (31 : BitVec 12) = BitVec.ofNat 64 (m % 32) := by
        have hse : signExtend12 (31 : BitVec 12) = 31#64 := by decide
        rw [hse]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, bv64_toNat_eq (by omega), show (31#64).toNat = 31 from rfl,
            bv64_toNat_eq (by omega), show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have h5_7 : a7.getReg .x5 = BitVec.ofNat 64 (2 * (m % 32)) := by
        rw [hx5_7, hx5_6, hra5 .x13 (by decide), hra4 .x13 (by decide), hra3 .x13 (by decide),
            hm_reg, hand31, slli1_eq_mul2 (by omega)]
      rw [hx15_9, hx15_8, sext12_one, hra8 .x5 (by decide), h5_7, bv64_toNat_eq (by omega),
          Nat.mod_eq_of_lt hbit_lt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
          BitVec.toNat_ofNat]
    have haddr14 : a9.getReg .x14 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * (m / 32)) := by
      rw [sext12_zero, BitVec.add_zero, ha9_14]
    obtain ⟨a10, ra10, hpca10, hma10, hx5_10, hra10⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpca9)
        hpca9 hres.toRead hlimb_lt haddr14 (by decide)
    obtain ⟨a11, ra11, hpca11, hma11, hx5_11, hra11⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpca10) hpca10 (by decide)
    have h11_addr : a11.getReg .x14 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * (m / 32)) := by
      rw [hra11 .x14 (by decide), hra10 .x14 (by decide), haddr14]
    obtain ⟨a12, ra12, hpca12, hwra12, hfra12, hra12⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpca11)
        hpca11 hres hlimb_lt h11_addr
    have hma11 : a11.mem = st.mem := by
      rw [hma11, hma10, hma9, hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1]
    have ha12_keep : ∀ r, Keep r → a12.getReg r = s.getReg r := fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
        rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          rfl | rfl | rfl <;> decide
      exact (hra12 r).trans ((hra11 r hne.1).trans ((hra10 r hne.1).trans ((hra9 r hne.2.2.2).trans
        ((hra8 r hne.2.2.2).trans ((hra7 r hne.1).trans ((hra6 r hne.1).trans
          ((hra5 r hne.2.2.1).trans ((hra4 r hne.1).trans ((hra3 r hne.1).trans
            ((hra2 r hne.2.1).trans ((hra1 r).trans (hreg_m r hr))))))))))))
    have ha12_13 : a12.getReg .x13 = BitVec.ofNat 64 m :=
      (hra12 .x13).trans ((hra11 .x13 (by decide)).trans ((hra10 .x13 (by decide)).trans
        ((hra9 .x13 (by decide)).trans ((hra8 .x13 (by decide)).trans ((hra7 .x13 (by decide)).trans
          ((hra6 .x13 (by decide)).trans ((hra5 .x13 (by decide)).trans ((hra4 .x13 (by decide)).trans
            ((hra3 .x13 (by decide)).trans hm_reg)))))))))
    have ha12_14 : a12.getReg .x14 = BitVec.ofNat 64 (res + 8 * (m / 32)) :=
      (hra12 .x14).trans ((hra11 .x14 (by decide)).trans ((hra10 .x14 (by decide)).trans ha9_14))
    have ha12_15 : a12.getReg .x15 = BitVec.ofNat 64 (2 ^ (2 * (m % 32))) :=
      (hra12 .x15).trans ((hra11 .x15 (by decide)).trans ((hra10 .x15 (by decide)).trans ha9_15))
    have ha12_17 : a12.getReg .x17 = BitVec.ofNat 64 (2 * L) :=
      (hra12 .x17).trans ((hra11 .x17 (by decide)).trans ((hra10 .x17 (by decide)).trans
        ((hra9 .x17 (by decide)).trans ((hra8 .x17 (by decide)).trans ((hra7 .x17 (by decide)).trans
          ((hra6 .x17 (by decide)).trans ((hra5 .x17 (by decide)).trans ((hra4 .x17 (by decide)).trans
            ((hra3 .x17 (by decide)).trans ((hra2 .x17 (by decide)).trans ((hra1 .x17).trans hx17_m)))))))))))
    -- Prove getU a12 res (2*L) = Q * 2^(m+1) + 4^m (bit 2*m was 0 in st!)
    have hdvd_res : 2 ^ (2 * m + 1) ∣ getU st res (2 * L) := by
      rw [hres_m]
      obtain ⟨k, rfl⟩ := hdiv
      refine ⟨k * 2, ?_⟩
      rw [show 2 * m + 1 = (m + 1) + m by omega, Nat.pow_add, Nat.pow_succ]; ring
    have hbit0_st : ((rdW st (res + 8 * (m / 32))).toNat / 2 ^ (2 * (m % 32))) % 2 = 0 := by
      have hb := getU_limb_bit0_of_dvd (s := st) (ptr := res) (M := 2 * L) (b := 2 * m) (by omega) hdvd_res
      rw [show 2 * m / 64 = m / 32 by omega, show 2 * m % 64 = 2 * (m % 32) by omega] at hb
      exact hb
    have hwr12_val : rdW a12 (res + 8 * (m / 32)) =
        rdW st (res + 8 * (m / 32)) ||| BitVec.ofNat 64 (2 ^ (2 * (m % 32))) := by
      rw [hwra12, hx5_11, hx5_10, hra10 .x15 (by decide), ha9_15]
      congr 1; unfold rdW MachineState.getMem
      rw [hma9, hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1]
    have hother12 : ∀ j, j < 2 * L → j ≠ m / 32 → rdW a12 (res + 8 * j) = rdW st (res + 8 * j) :=
      fun j hj hne => by
        rw [hfra12 (res + 8 * j) (by have := hres.lt_pow64; omega) (by omega)]
        unfold rdW MachineState.getMem; rw [hma11]
    have hres_a12 : getU a12 res (2 * L) = Q * 2 ^ (m + 1) + 4 ^ m := by
      have hupd := getU_update_limb (s := st) (s' := a12) (dst := res) (M := 2 * L) (k := m / 32)
        hlimb_lt hother12
      rw [hwr12_val, bv64_or_pow2_of_bit0 hbit_lt hbit0_st, hres_m] at hupd
      have h4m : 2 ^ (2 * (m % 32)) * 2 ^ (64 * (m / 32)) = 4 ^ m := by
        rw [← Nat.pow_add, show 2 * (m % 32) + 64 * (m / 32) = 2 * m by omega,
            show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
      linarith
    have hm_st_a12 : MemOnlyIn st a12 res (res + 16 * L) := fun a ha hd => by
      rw [hfra12 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hma11]
    have hrem_a12 : getU a12 rem (2 * L) = getU st rem (2 * L) :=
      hm_st_a12.getU_eq hrem.lt_pow64 (by rcases hdisj with h | h <;> omega)
    -- Step B (21..33): compare rem vs res
    obtain ⟨b1, rb1, hpcb1, hmb1, hregb1, hx16_b1⟩ :=
      isqrtCmpGe_spec hsl_cmp hres.toRead hrem.toRead (by omega) hpca12
        ((ha12_keep .x10 (by decide)).trans hx10) ((ha12_keep .x11 (by decide)).trans hx11) ha12_17
    -- Step C (34..51): if ge, rem -= res
    have hpcb1' : b1.pc = pcAt (base + 34) := by rw [hpcb1, show base + 21 + 13 = base + 34 by omega]
    have hb1_res : getU b1 res (2 * L) = getU a12 res (2 * L) :=
      getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmb1]
    have hb1_rem : getU b1 rem (2 * L) = getU a12 rem (2 * L) :=
      getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmb1]
    have hb1_ge : b1.getReg .x16 = (if getU b1 res (2 * L) ≤ getU b1 rem (2 * L) then 1#64 else 0#64) := by
      rw [hx16_b1, hb1_res, hb1_rem]
    obtain ⟨c1, rc1, hpcc1, hregc1, hmc1, hrem_c1⟩ :=
      isqrtSubIfGe_spec hsl_sub hres.toRead hrem (by rcases hdisj with h | h <;> omega)
        (by omega) hpcb1'
        ((hregb1 .x10 (by decide) (by decide)).trans ((ha12_keep .x10 (by decide)).trans hx10))
        ((hregb1 .x11 (by decide) (by decide)).trans ((ha12_keep .x11 (by decide)).trans hx11))
        hb1_ge ((hregb1 .x17 (by decide) (by decide)).trans ha12_17)
    -- Step D (52..54): restore res[limb] ^= mask (back to st's res!)
    have hpcc1' : c1.pc = pcAt (base + 52) := by rw [hpcc1, show base + 34 + 18 = base + 52 by omega]
    have hc1_14 : c1.getReg .x14 = BitVec.ofNat 64 (res + 8 * (m / 32)) :=
      (hregc1 .x14 (by decide)).trans ((hregb1 .x14 (by decide) (by decide)).trans ha12_14)
    have hc1_15 : c1.getReg .x15 = BitVec.ofNat 64 (2 ^ (2 * (m % 32))) :=
      (hregc1 .x15 (by decide)).trans ((hregb1 .x15 (by decide) (by decide)).trans ha12_15)
    have hc1_addr : c1.getReg .x14 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * (m / 32)) := by
      rw [sext12_zero, BitVec.add_zero, hc1_14]
    obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by decide) hpcc1')
        hpcc1' hres.toRead hlimb_lt hc1_addr (by decide)
    obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ :=
      step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by decide) hpcd1) hpcd1 (by decide)
    have hd2_addr : d2.getReg .x14 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * (m / 32)) := by
      rw [hrd2 .x14 (by decide), hrd1 .x14 (by decide), hc1_addr]
    obtain ⟨d3, rd3, hpcd3, hwrd3, hfrd3, hrd3⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by decide) hpcd2)
        hpcd2 hres hlimb_lt hd2_addr
    have hd3_res_eq : ∀ j, j < 2 * L → rdW d3 (res + 8 * j) = rdW st (res + 8 * j) := fun j hj => by
      by_cases hjm : j = m / 32
      · subst hjm
        have hst_and : rdW st (res + 8 * (m / 32)) &&& BitVec.ofNat 64 (2 ^ (2 * (m % 32))) = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
          by_cases h : 2 * (m % 32) = i
          · subst h
            have hbi : (rdW st (res + 8 * (m / 32))).getLsbD (2 * (m % 32)) = false := by
              change (rdW st (res + 8 * (m / 32))).toNat.testBit (2 * (m % 32)) = false
              rw [Nat.testBit_eq_decide_div_mod_eq, hbit0_st]; rfl
            rw [hbi, Bool.false_and]
          · simp only [h, decide_false, Bool.and_false]
        have hc1_w : rdW c1 (res + 8 * (m / 32)) =
            rdW st (res + 8 * (m / 32)) ||| BitVec.ofNat 64 (2 ^ (2 * (m % 32))) := by
          rw [hmc1.rdW_eq (by have := hres.lt_pow64; omega) (by rcases hdisj with h | h <;> omega),
              show rdW b1 (res + 8 * (m / 32)) = rdW a12 (res + 8 * (m / 32)) by
                unfold rdW MachineState.getMem; rw [hmb1], hwr12_val]
        rw [hwrd3, hx5_d2, hx5_d1, hrd1 .x15 (by decide), hc1_15, hc1_w]
        exact bv64_or_xor_cancel _ _ hst_and
      · rw [hfrd3 (res + 8 * j) (by have := hres.lt_pow64; omega) (by omega),
            show rdW d2 (res + 8 * j) = rdW c1 (res + 8 * j) by
              unfold rdW MachineState.getMem; rw [hmd2, hmd1],
            hmc1.rdW_eq (by have := hres.lt_pow64; omega) (by rcases hdisj with h | h <;> omega),
            show rdW b1 (res + 8 * j) = rdW a12 (res + 8 * j) by
              unfold rdW MachineState.getMem; rw [hmb1]]
        exact hother12 j hj hjm
    have hd3_res : getU d3 res (2 * L) = Q * 2 ^ (m + 1) :=
      (getU_congr hd3_res_eq).trans hres_m
    have hd3_even : getU d3 res (2 * L) % 2 = 0 := by
      rw [hd3_res, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
    have hd3_nt : ∀ r, IsNotTemp r → d3.getReg r = c1.getReg r := fun r hr =>
      (hrd3 r).trans ((hrd2 r hr.1).trans (hrd1 r hr.1))
    -- Step E (55..66): res >>= 1
    obtain ⟨e1, re1, hpce1, hrege1, hme1, hres_e1⟩ :=
      isqrtShr1_spec hsl_shr hres (by omega) hd3_even hpcd3
        ((hd3_nt .x10 (by decide)).trans ((hregc1 .x10 (by decide)).trans
          ((hregb1 .x10 (by decide) (by decide)).trans ((ha12_keep .x10 (by decide)).trans hx10))))
        ((hd3_nt .x17 (by decide)).trans ((hregc1 .x17 (by decide)).trans
          ((hregb1 .x17 (by decide) (by decide)).trans ha12_17)))
    have he1_res : getU e1 res (2 * L) = Q * 2 ^ m := by
      rw [hd3_res, Nat.pow_succ, show Q * (2 ^ m * 2) = 2 * (Q * 2 ^ m) by ring] at hres_e1
      exact Nat.eq_of_mul_eq_mul_left (by decide) hres_e1
    -- Step F (67..71): if ge, res[limb] |= mask; jump back to 9
    have hpce1' : e1.pc = pcAt (base + 67) := by rw [hpce1, show base + 55 + 12 = base + 67 by omega]
    have he1_16 : e1.getReg .x16 = (if Q * 2 ^ (m + 1) + 4 ^ m ≤ getU st rem (2 * L) then 1#64 else 0#64) := by
      rw [hrege1 .x16 (by decide), hd3_nt .x16 (by decide), hregc1 .x16 (by decide), hx16_b1,
          hres_a12, hrem_a12]
    have he1_14 : e1.getReg .x14 = BitVec.ofNat 64 (res + 8 * (m / 32)) :=
      (hrege1 .x14 (by decide)).trans ((hd3_nt .x14 (by decide)).trans hc1_14)
    have he1_15 : e1.getReg .x15 = BitVec.ofNat 64 (2 ^ (2 * (m % 32))) :=
      (hrege1 .x15 (by decide)).trans ((hd3_nt .x15 (by decide)).trans hc1_15)
    have hm_c1_d3 : MemOnlyIn c1 d3 res (res + 16 * L) := fun a ha hd => by
      rw [hfrd3 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmd2, hmd1]
    have hm_st_e1 : MemExcept st e1 ModP :=
      ((((MemExcept.of_memOnlyIn hm_st_a12 fun _ h1 h2 => Or.inl ⟨h1, h2⟩).trans
        (MemExcept.of_mem_eq hmb1 ModP)).trans
        (MemExcept.of_memOnlyIn hmc1 fun _ h1 h2 => Or.inr ⟨h1, by omega⟩)).trans
        (MemExcept.of_memOnlyIn hm_c1_d3 fun _ h1 h2 => Or.inl ⟨h1, h2⟩)).trans
        (MemExcept.of_memOnlyIn hme1 fun _ h1 h2 => Or.inl ⟨h1, by omega⟩)
    have he1_rem : getU e1 rem (2 * L) =
        if Q * 2 ^ (m + 1) + 4 ^ m ≤ getU st rem (2 * L) then
          getU st rem (2 * L) - (Q * 2 ^ (m + 1) + 4 ^ m)
        else getU st rem (2 * L) := by
      rw [hme1.getU_eq hrem.lt_pow64 (by rcases hdisj with h | h <;> omega),
          hm_c1_d3.getU_eq hrem.lt_pow64 (by rcases hdisj with h | h <;> omega), hrem_c1,
          hb1_res, hb1_rem, hres_a12, hrem_a12]
    have r_mid :=
      ((((GuardedRunsLe.of_exact (((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo
        ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12)).thenDo
        rb1).thenDo rc1).thenDo (GuardedRunsLe.of_exact ((rd1.thenDo rd2).thenDo rd3))).thenDo re1
    have hsq_diff : (Q + 2 ^ m) * (Q + 2 ^ m) = Q * Q + (Q * 2 ^ (m + 1) + 4 ^ m) := by
      have h4 : 4 ^ m = 2 ^ m * 2 ^ m := by
        rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
      rw [h4, Nat.pow_succ]; ring
    by_cases hfit : Q * 2 ^ (m + 1) + 4 ^ m ≤ getU st rem (2 * L)
    · have hne_ge : e1.getReg .x16 ≠ e1.getReg .x0 := by
        rw [he1_16, getReg_x0]; simp only [hfit, ↓reduceIte]; decide
      obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 67) (by decide) hpce1') hpce1' hne_ge
      have hf1_addr : f1.getReg .x14 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * (m / 32)) := by
        rw [sext12_zero, BitVec.add_zero, hrf1 .x14, he1_14]
      obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 68) (by decide) hpcf1)
          hpcf1 hres.toRead hlimb_lt hf1_addr (by decide)
      obtain ⟨f3, rf3, hpcf3, hmf3, hx5_f3, hrf3⟩ :=
        step_or_ex (regions := regions) (fetch_of_slice hslice (k := 69) (by decide) hpcf2) hpcf2 (by decide)
      have hf3_addr : f3.getReg .x14 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (res + 8 * (m / 32)) := by
        rw [hrf3 .x14 (by decide), hrf2 .x14 (by decide), hf1_addr]
      obtain ⟨f4, rf4, hpcf4, hwrf4, hfrf4, hrf4⟩ :=
        step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 70) (by decide) hpcf3)
          hpcf3 hres hlimb_lt hf3_addr
      obtain ⟨f5, rf5, hpcf5, hmf5, hrf5⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 71) (by decide) hpcf4) hpcf4
          (pcAt_jl base (by omega) (by decide) (by decide))
      have hm_e1_f5 : MemOnlyIn e1 f5 res (res + 16 * L) := fun a ha hd => by
        rw [show rdW f5 a = rdW f4 a by unfold rdW MachineState.getMem; rw [hmf5],
            hfrf4 a ha (by omega)]
        unfold rdW MachineState.getMem; rw [hmf3, hmf2, hmf1]
      have hdvd_e1 : 2 ^ (2 * m + 1) ∣ getU e1 res (2 * L) := by
        rw [he1_res]; obtain ⟨k, rfl⟩ := hdiv; refine ⟨k, ?_⟩
        rw [show 2 * m + 1 = (m + 1) + m by omega, Nat.pow_add]; ring
      have hbit0_e1 : ((rdW e1 (res + 8 * (m / 32))).toNat / 2 ^ (2 * (m % 32))) % 2 = 0 := by
        have hb := getU_limb_bit0_of_dvd (s := e1) (ptr := res) (M := 2 * L) (b := 2 * m) (by omega) hdvd_e1
        rw [show 2 * m / 64 = m / 32 by omega, show 2 * m % 64 = 2 * (m % 32) by omega] at hb; exact hb
      have hwrf5_val : rdW f5 (res + 8 * (m / 32)) =
          rdW e1 (res + 8 * (m / 32)) ||| BitVec.ofNat 64 (2 ^ (2 * (m % 32))) := by
        rw [show rdW f5 (res + 8 * (m / 32)) = rdW f4 (res + 8 * (m / 32)) by
          unfold rdW MachineState.getMem; rw [hmf5], hwrf4, hx5_f3, hx5_f2,
          hrf2 .x15 (by decide), hrf1 .x15, he1_15]
        congr 1; unfold rdW MachineState.getMem; rw [hmf1]
      have hother_f5 : ∀ j, j < 2 * L → j ≠ m / 32 → rdW f5 (res + 8 * j) = rdW e1 (res + 8 * j) :=
        fun j hj hne => by
          rw [show rdW f5 (res + 8 * j) = rdW f4 (res + 8 * j) by
            unfold rdW MachineState.getMem; rw [hmf5],
            hfrf4 (res + 8 * j) (by have := hres.lt_pow64; omega) (by omega)]
          unfold rdW MachineState.getMem; rw [hmf3, hmf2, hmf1]
      have hres_f5 : getU f5 res (2 * L) = (Q + 2 ^ m) * 2 ^ m := by
        have hupd := getU_update_limb (s := e1) (s' := f5) (dst := res) (M := 2 * L) (k := m / 32)
          hlimb_lt hother_f5
        rw [hwrf5_val, bv64_or_pow2_of_bit0 hbit_lt hbit0_e1, he1_res] at hupd
        have h4m : 2 ^ (2 * (m % 32)) * 2 ^ (64 * (m / 32)) = 2 ^ m * 2 ^ m := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        linarith
      have hQ'_lt : Q + 2 ^ m < 2 ^ (64 * L) := by
        obtain ⟨k, rfl⟩ := hdiv
        have hp : 2 ^ (64 * L) = 2 ^ (m + 1) * 2 ^ (64 * L - (m + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hp] at hQ ⊢
        have hk : k + 1 ≤ 2 ^ (64 * L - (m + 1)) :=
          Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hQ)
        have h2m : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        calc 2 ^ (m + 1) * k + 2 ^ m
            < 2 ^ (m + 1) * k + 2 ^ (m + 1) := Nat.add_lt_add_left h2m _
          _ = 2 ^ (m + 1) * (k + 1) := by ring
          _ ≤ 2 ^ (m + 1) * 2 ^ (64 * L - (m + 1)) := Nat.mul_le_mul_left _ hk
      have hrem_f5 : getU f5 rem (2 * L) + (Q + 2 ^ m) * (Q + 2 ^ m) = X := by
        rw [hm_e1_f5.getU_eq hrem.lt_pow64 (by rcases hdisj with h | h <;> omega), he1_rem]
        simp only [hfit, ↓reduceIte]
        omega
      have hlt_f5 : X < (Q + 2 ^ m + 2 ^ m) * (Q + 2 ^ m + 2 ^ m) := by
        have : Q + 2 ^ m + 2 ^ m = Q + 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
        rw [this]; exact hlt_m
      have hf5_nt : ∀ r, IsNotTemp r → f5.getReg r = e1.getReg r := fun r hr =>
        (hrf5 r).trans ((hrf4 r).trans ((hrf3 r hr.1).trans ((hrf2 r hr.1).trans (hrf1 r))))
      refine ⟨f5, (r_mid.thenDo (GuardedRunsLe.of_exact
          ((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5))).mono (by omega) (by omega),
        hm_st_e1.trans (MemExcept.of_memOnlyIn hm_e1_f5 fun _ h1 h2 => Or.inl ⟨h1, h2⟩),
        by omega, hpcf5,
        (hf5_nt .x13 (by decide)).trans ((hrege1 .x13 (by decide)).trans
          ((hd3_nt .x13 (by decide)).trans ((hregc1 .x13 (by decide)).trans
            ((hregb1 .x13 (by decide) (by decide)).trans ha12_13)))),
        (hf5_nt .x17 (by decide)).trans ((hrege1 .x17 (by decide)).trans
          ((hd3_nt .x17 (by decide)).trans ((hregc1 .x17 (by decide)).trans
            ((hregb1 .x17 (by decide) (by decide)).trans ha12_17)))),
        fun r hr => by
          have hnt : IsNotTemp r ∧ r ≠ .x16 := by
            rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
              rfl | rfl | rfl <;> decide
          exact (hf5_nt r hnt.1).trans ((hrege1 r hnt.1).trans ((hd3_nt r hnt.1).trans
            ((hregc1 r hnt.1).trans ((hregb1 r hnt.1 hnt.2).trans (ha12_keep r hr))))),
        ⟨Q + 2 ^ m, dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdiv) dvd_rfl,
          hQ'_lt, hres_f5, hrem_f5, hlt_f5⟩⟩
    · have h0_ge : e1.getReg .x16 = e1.getReg .x0 := by
        rw [he1_16, getReg_x0]; simp only [hfit, ↓reduceIte]
      obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 67) (by decide) hpce1')
          hpce1' h0_ge (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨f2, rf2, hpcf2, hmf2, hrf2⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 71) (by decide) hpcf1) hpcf1
          (pcAt_jl base (by omega) (by decide) (by decide))
      have hm_f2 : f2.mem = e1.mem := hmf2.trans hmf1
      refine ⟨f2, (r_mid.thenDo (GuardedRunsLe.of_exact (rf1.thenDo rf2))).mono (by omega) (by omega),
        hm_st_e1.trans (MemExcept.of_mem_eq hm_f2 ModP),
        by omega, hpcf2,
        (hrf2 .x13).trans ((hrf1 .x13).trans ((hrege1 .x13 (by decide)).trans
          ((hd3_nt .x13 (by decide)).trans ((hregc1 .x13 (by decide)).trans
            ((hregb1 .x13 (by decide) (by decide)).trans ha12_13))))),
        (hrf2 .x17).trans ((hrf1 .x17).trans ((hrege1 .x17 (by decide)).trans
          ((hd3_nt .x17 (by decide)).trans ((hregc1 .x17 (by decide)).trans
            ((hregb1 .x17 (by decide) (by decide)).trans ha12_17))))),
        fun r hr => by
          have hnt : IsNotTemp r ∧ r ≠ .x16 := by
            rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
              rfl | rfl | rfl <;> decide
          exact (hrf2 r).trans ((hrf1 r).trans ((hrege1 r hnt.1).trans ((hd3_nt r hnt.1).trans
            ((hregc1 r hnt.1).trans ((hregb1 r hnt.1 hnt.2).trans (ha12_keep r hr)))))),
        ⟨Q, dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdiv, hQ,
          (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_f2]).trans he1_res,
          by have hu_f2 : getU f2 rem (2 * L) = getU e1 rem (2 * L) :=
               getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_f2]
             rw [hu_f2, he1_rem]
             simp only [hfit, ↓reduceIte]; exact hrem_m,
          by omega⟩⟩
  obtain ⟨of, roloop, hmoloop, _, hpcof, hx13_of, _, hreg_of, Q, _, hQ, hres_of, hrem_of, hlt_of⟩ :=
    GuardedRunsLe.loop_down (R := fun a b => MemExcept a b ModP)
      (fun st => MemExcept.refl st ModP)
      (fun _ _ _ => MemExcept.trans) hostep (64 * L) o0 ho0
  have h0_13 : of.getReg .x13 = of.getReg .x0 := by rw [hx13_of, getReg_x0]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcof) hpcof h0_13
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rsf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 72) (by decide) hpce1) hpce1
      ((hre1 .x1).trans ((hreg_of .x1 (by decide)).trans hra)) hret
  have hQ_eq : Q = Nat.sqrt X := by
    apply Nat.le_antisymm
    · exact Nat.le_sqrt.mpr (by omega)
    · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by rw [Nat.pow_two]; simpa using hlt_of))
  have hres_sf_2L : getU sf res (2 * L) = Nat.sqrt X := by
    have hu_sf : getU sf res (2 * L) = getU of res (2 * L) :=
      getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf, hme1]
    rw [hu_sf, hres_of, Nat.pow_zero, Nat.mul_one, hQ_eq]
  have hres_sf_L : getU sf res L = Nat.sqrt X := by
    have hsp := getU_split_at sf res (2 * L) L (by omega)
    rw [hres_sf_2L, ← hQ_eq] at hsp
    have hhi0 : getU sf (res + 8 * L) (2 * L - L) = 0 := by
      have hpos : 0 < 2 ^ (64 * L) := by positivity
      nlinarith
    rw [hhi0, Nat.zero_mul, Nat.add_zero] at hsp
    rw [← hsp, hQ_eq]
  have hrem_sf : getU sf rem (2 * L) + Nat.sqrt X * Nat.sqrt X = X := by
    have hu_sf : getU sf rem (2 * L) = getU of rem (2 * L) :=
      getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf, hme1]
    rw [hu_sf, ← hQ_eq]
    exact hrem_of
  have hrun_tot :=
    ((((GuardedRunsLe.of_exact (rz1.thenDo rz2)).thenDo rzloop).thenDo
      (GuardedRunsLe.of_exact (rz4.thenDo ro0))).thenDo roloop).thenDo
      (GuardedRunsLe.of_exact (re1.thenDo rsf))
  refine ⟨sf, hrun_tot.mono (by omega) (by omega), hpcf,
    fun r hcs => (hrf r).trans ((hre1 r).trans (hreg_of r (Or.inl hcs))),
    (hm_init.trans hmoloop).trans (MemExcept.of_mem_eq (hmf.trans hme1) ModP),
    hres_sf_2L, hres_sf_L, hrem_sf⟩

end Compressor.Common
