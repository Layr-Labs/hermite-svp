import Submission.Step0.Step0DivU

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

private theorem pcAt_jl_abs {fromIdx toIdx : Nat}
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt fromIdx + signExtend21 (relJalOff fromIdx toIdx) = pcAt toIdx := by
  have h := pcAt_add_signExtend21_rel (base := 0) (fromIdx := fromIdx) (toIdx := toIdx) hlo hhi
  simpa only [Nat.zero_add] using h

private theorem isCalleeSaved_isNotTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- Section 6: Signed Euclidean Floor Division `biDivFloorSCode` (59 instrs)
-- =====================================================================

/-- Relocatable signed Euclidean floor division `getS quot L = getS num L / getS den L`
for ALL `L`-limb signed `num` and ALL positive `L`-limb `den` (`0 < getS den L`).
Args: `x10 = quot[L]`, `x11 = rem[L+1]`, `x12 = num[L]`, `x13 = den[L]`, `x14 = L`,
`x15 = scratch[L + 5]` (`scratch[0..4]` saves `ra, s2..s5`; `scratch[5..L+4]` holds `absNum`),
`ra = pcAt ret`. Preserves ALL `IsCalleeSaved`! -/
def biDivFloorSCode (myBase baseDivU baseNeg : Nat) : List Instruction :=
  -- Save ra, s2..s5 (x1, x18..x21) at scratch[0..4] (0..9)
  [ .base (.SD   .x15 .x1  (0 : BitVec 12))          -- 0:  scratch[0] = ra
  , .base (.SD   .x15 .x18 (8 : BitVec 12))          -- 1:  scratch[1] = x18
  , .base (.SD   .x15 .x19 (16 : BitVec 12))         -- 2:  scratch[2] = x19
  , .base (.SD   .x15 .x20 (24 : BitVec 12))         -- 3:  scratch[3] = x20
  , .base (.SD   .x15 .x21 (32 : BitVec 12))         -- 4:  scratch[4] = x21
  , .base (.ADDI .x18 .x15 (0 : BitVec 12))          -- 5:  x18 = scratch
  -- Check sign bit of num[L - 1] (6..10)
  , .base (.ADDI .x5  .x14 (BitVec.ofInt 12 (-1)))   -- 6:  L - 1
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 7:  8*(L - 1)
  , .base (.ADD  .x5  .x12 .x5)                      -- 8:  num + 8*(L - 1)
  , .base (.LD   .x5  .x5  (0 : BitVec 12))          -- 9:  top = num[L - 1]
  , .base (.BLT  .x5  .x0  (relBranchOff 10 13))     -- 10: if top <s 0 goto 13 (neg path)
  -- Non-negative path (11..12): direct call to biDivU
  , .base (.JAL  .x1  (relJalOff (myBase + 11) baseDivU)) -- 11: biDivU(quot, rem, num, den, L)
  , .base (.JAL  .x0  (relJalOff 12 50))             -- 12: goto 50 (epilogue)
  -- Negative path (13..49): save quot, rem, den in x19, x20, x21
  , .base (.ADDI .x19 .x10 (0 : BitVec 12))          -- 13: x19 = quot
  , .base (.ADDI .x20 .x11 (0 : BitVec 12))          -- 14: x20 = rem
  , .base (.ADDI .x21 .x13 (0 : BitVec 12))          -- 15: x21 = den
  -- absNum = -num via biNeg(scratch + 40, num, L) (16..19)
  , .base (.ADDI .x10 .x18 (40 : BitVec 12))         -- 16: x10 = scratch + 40
  , .base (.ADDI .x11 .x12 (0 : BitVec 12))          -- 17: x11 = num
  , .base (.ADDI .x12 .x14 (0 : BitVec 12))          -- 18: x12 = L
  , .base (.JAL  .x1  (relJalOff (myBase + 19) baseNeg))  -- 19: biNeg(absNum, num, L)
  -- (quot, rem) = biDivU(quot, rem, absNum, den, L) (20..24)
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))          -- 20: x10 = quot
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))          -- 21: x11 = rem
  , .base (.ADDI .x12 .x18 (40 : BitVec 12))         -- 22: x12 = absNum
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))          -- 23: x13 = den
  , .base (.JAL  .x1  (relJalOff (myBase + 24) baseDivU)) -- 24: biDivU
  -- Scan rem[0..L-1] for nonzero (25..33)
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 25: k = 0
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 26: acc = 0
  , .base (.BGEU .x5  .x14 (relBranchOff 27 34))     -- 27: if k >= L goto 34
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))           -- 28: 8*k
  , .base (.ADD  .x7  .x20 .x7)                      -- 29: rem + 8*k
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 30: rem[k]
  , .base (.OR   .x6  .x6  .x28)                     -- 31: acc |= rem[k]
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 32: k++
  , .base (.JAL  .x0  (relJalOff 33 27))             -- 33: goto 27
  -- If acc != 0, quot += 1 (34..45)
  , .base (.BEQ  .x6  .x0  (relBranchOff 34 46))     -- 34: if acc == 0 skip inc (46)
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 35: k = 0
  , .base (.ADDI .x6  .x0  (1 : BitVec 12))          -- 36: carry = 1
  , .base (.BGEU .x5  .x14 (relBranchOff 37 46))     -- 37: if k >= L goto 46
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))           -- 38: 8*k
  , .base (.ADD  .x7  .x19 .x7)                      -- 39: quot + 8*k
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 40: w = quot[k]
  , .base (.ADD  .x29 .x28 .x6)                      -- 41: s = w + carry
  , .base (.SLTU .x6  .x29 .x28)                     -- 42: carry' = s < w
  , .base (.SD   .x7  .x29 (0 : BitVec 12))          -- 43: quot[k] = s
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 44: k++
  , .base (.JAL  .x0  (relJalOff 45 37))             -- 45: goto 37
  -- Negate quot in-place via biNeg(quot, quot, L) (46..49)
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))          -- 46: x10 = quot
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))          -- 47: x11 = quot
  , .base (.ADDI .x12 .x14 (0 : BitVec 12))          -- 48: x12 = L
  , .base (.JAL  .x1  (relJalOff (myBase + 49) baseNeg))  -- 49: biNeg(quot, quot, L)
  -- Epilogue (50..55): restore ra, x18..x21 & ret
  , .base (.LD   .x1  .x18 (0 : BitVec 12))          -- 50: ra = scratch[0]
  , .base (.LD   .x21 .x18 (32 : BitVec 12))         -- 51: x21 = scratch[4]
  , .base (.LD   .x20 .x18 (24 : BitVec 12))         -- 52: x20 = scratch[3]
  , .base (.LD   .x19 .x18 (16 : BitVec 12))         -- 53: x19 = scratch[2]
  , .base (.LD   .x18 .x18 (8 : BitVec 12))          -- 54: x18 = scratch[1]
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 55: ret
  ]

theorem biDivFloorSCode_len (b0 b1 b2 : Nat) : (biDivFloorSCode b0 b1 b2).length = 56 := rfl

private theorem bor_eq_zero_iff (a b : BitVec 64) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro t ht
      have h1 := congrArg (fun v => v.getLsbD t) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
      rw [BitVec.getLsbD_zero]; exact h1.1
    · apply BitVec.eq_of_getLsbD_eq; intro t ht
      have h1 := congrArg (fun v => v.getLsbD t) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
      rw [BitVec.getLsbD_zero]; exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

/-- Pure signed Euclidean floor-division arithmetic bridge for `biDivFloorSCode`. -/
theorem int_ediv_neg_of_nat_div {N D : Int} (hN : N < 0) (hD : 0 < D) :
    let a := (-N).toNat
    let d := D.toNat
    N / D = -(((a / d + if a % d = 0 then 0 else 1 : Nat) : Int)) := by
  dsimp only
  have ha : ((-N).toNat : Int) = -N := Int.toNat_of_nonneg (by omega)
  have hd : (D.toNat : Int) = D := Int.toNat_of_nonneg (by omega)
  have hd_pos : 0 < D.toNat := by omega
  have hdm := Nat.div_add_mod (-N).toNat D.toNat
  have hrm := Nat.mod_lt (-N).toNat hd_pos
  have hdmZ : (D.toNat : Int) * (((-N).toNat / D.toNat : Nat) : Int) + (((-N).toNat % D.toNat : Nat) : Int) = -N := by
    have hZ := congrArg (Nat.cast (R := Int)) hdm
    simpa only [Nat.cast_add, Nat.cast_mul, ha] using hZ
  rw [hd] at hdmZ
  split_ifs with h0
  · rw [Nat.add_zero]
    have hN_eq : N = (-(((-N).toNat / D.toNat : Nat) : Int)) * D := by
      have : (((-N).toNat % D.toNat : Nat) : Int) = 0 := by rw [h0]; rfl
      linarith
    conv_lhs => rw [hN_eq]
    rw [Int.mul_ediv_cancel _ hD.ne']
  · have hr_pos : 0 < (-N).toNat % D.toNat := by omega
    have hN_eq : N = ((D.toNat - (-N).toNat % D.toNat : Nat) : Int) +
        (-((((-N).toNat / D.toNat + 1 : Nat) : Int))) * D := by
      have hsub : ((D.toNat - (-N).toNat % D.toNat : Nat) : Int) = D - (((-N).toNat % D.toNat : Nat) : Int) := by
        rw [Int.ofNat_sub (by omega), hd]
      rw [hsub, Nat.cast_add, Nat.cast_one]; linarith
    have hr_lt : ((D.toNat - (-N).toNat % D.toNat : Nat) : Int) < D := by
      rw [Int.ofNat_sub (by omega), hd]; omega
    conv_lhs => rw [hN_eq]
    rw [Int.add_mul_ediv_right _ _ hD.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hr_lt, Int.zero_add]

private theorem getU_of_biNeg_neg {s s' : State} {dst src L : Nat} (hL : 1 ≤ L)
    (hneg : getS s src L < 0)
    (hmod : ((getU s' dst L : Int) + (getU s src L : Int)) % (2 ^ (64 * L) : Int) = 0) :
    getU s' dst L = (-getS s src L).toNat := by
  have h1 := getS_eq_getU_sub_sign s src L (by omega)
  have htop : ¬((rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63) := by
    intro hlt; rw [if_pos hlt, Int.sub_zero] at h1; omega
  rw [if_neg htop] at h1
  have hlt_src := getU_lt s src L
  have hlt_dst := getU_lt s' dst L
  have hsrc_ge : 2 ^ (64 * L - 1) ≤ getU s src L := by
    have hsp := getU_succ s src (L - 1)
    rw [show L - 1 + 1 = L by omega] at hsp
    have hge63 : 2 ^ 63 ≤ (rdW s (src + 8 * (L - 1))).toNat := by omega
    have hpow : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
      rw [← Nat.pow_add, show 63 + 64 * (L - 1) = 64 * L - 1 by omega]
    have hmul := Nat.mul_le_mul_right (2 ^ (64 * (L - 1))) hge63
    omega
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have h2pos : (0 : Int) < (2 ^ (64 * L) : Int) := pow_pos (by decide) _
  have hq1 : q = 1 := by
    have hlo : (0 : Int) < (getU s' dst L : Int) + (getU s src L : Int) := by
      have : 0 < 2 ^ (64 * L - 1) := Nat.pow_pos (by decide)
      omega
    have hhi : (getU s' dst L : Int) + (getU s src L : Int) < 2 * (2 ^ (64 * L) : Int) := by
      have h1' : (getU s' dst L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast hlt_dst
      have h2' : (getU s src L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast hlt_src
      omega
    nlinarith
  rw [hq1, mul_one] at hq
  have hEq : (getU s' dst L : Int) = -getS s src L := by omega
  omega

private theorem getS_of_biNeg_pos {s s' : State} {dst src L : Nat} (hL : 1 ≤ L)
    (hpos : 0 < getU s src L) (hle : getU s src L ≤ 2 ^ (64 * L - 1))
    (hmod : ((getU s' dst L : Int) + (getU s src L : Int)) % (2 ^ (64 * L) : Int) = 0) :
    getS s' dst L = -(getU s src L : Int) := by
  have hlt_src := getU_lt s src L
  have hlt_dst := getU_lt s' dst L
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have h2pos : (0 : Int) < (2 ^ (64 * L) : Int) := pow_pos (by decide) _
  have hq1 : q = 1 := by
    have hlo : (0 : Int) < (getU s' dst L : Int) + (getU s src L : Int) := by omega
    have hhi : (getU s' dst L : Int) + (getU s src L : Int) < 2 * (2 ^ (64 * L) : Int) := by
      have h1' : (getU s' dst L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast hlt_dst
      have h2' : (getU s src L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast hlt_src
      omega
    nlinarith
  rw [hq1, mul_one] at hq
  have hdst_ge : 2 ^ (64 * L - 1) ≤ getU s' dst L := by
    have h2eq : 2 ^ (64 * L) = 2 * 2 ^ (64 * L - 1) := by
      conv_lhs => rw [show 64 * L = 1 + (64 * L - 1) by omega]
      rw [Nat.pow_add, Nat.pow_one]
    have hqN : getU s' dst L + getU s src L = 2 ^ (64 * L) := by exact_mod_cast hq
    omega
  have htop_ge : ¬((rdW s' (dst + 8 * (L - 1))).toNat < 2 ^ 63) := by
    intro hlt
    have hsp := getU_succ s' dst (L - 1)
    rw [show L - 1 + 1 = L by omega] at hsp
    have hlt_lo := getU_lt s' dst (L - 1)
    have hpow : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
      rw [← Nat.pow_add, show 63 + 64 * (L - 1) = 64 * L - 1 by omega]
    have hle_m : (rdW s' (dst + 8 * (L - 1))).toNat + 1 ≤ 2 ^ 63 := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ (64 * (L - 1))) hle_m
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  rw [getS_eq_getU_sub_sign s' dst L (by omega), if_neg htop_ge]
  omega

/-- Complete relocatable specification of `biDivFloorSCode` (56 instrs):
exact signed Euclidean floor division `getS sf quot L = getS s0 num L / getS s0 den L`
for ALL `L`-limb signed `num` and ALL positive `L`-limb `den` (`0 < getS s0 den L`),
preserving ALL `IsCalleeSaved` registers! -/
theorem biDivFloorS_spec {regions : MemoryRegions} {image : Image}
    {myBase baseDivU baseNeg quot rem num den L scr ret : Nat} {s0 : State}
    (hslice : SliceAt image myBase (biDivFloorSCode myBase baseDivU baseNeg))
    (hs_divU : SliceAt image baseDivU biDivUCode)
    (hs_neg : SliceAt image baseNeg biNegCode)
    (hjal_div1 : -(1048576 : Int) ≤ 4 * ((baseDivU : Int) - ((myBase + 11 : Nat) : Int)) ∧
      4 * ((baseDivU : Int) - ((myBase + 11 : Nat) : Int)) < 1048576)
    (hjal_neg1 : -(1048576 : Int) ≤ 4 * ((baseNeg : Int) - ((myBase + 19 : Nat) : Int)) ∧
      4 * ((baseNeg : Int) - ((myBase + 19 : Nat) : Int)) < 1048576)
    (hjal_div2 : -(1048576 : Int) ≤ 4 * ((baseDivU : Int) - ((myBase + 24 : Nat) : Int)) ∧
      4 * ((baseDivU : Int) - ((myBase + 24 : Nat) : Int)) < 1048576)
    (hjal_neg2 : -(1048576 : Int) ≤ 4 * ((baseNeg : Int) - ((myBase + 49 : Nat) : Int)) ∧
      4 * ((baseNeg : Int) - ((myBase + 49 : Nat) : Int)) < 1048576)
    (hbase_lt : 0x1000 + 4 * (myBase + 56) < 2 ^ 64)
    (hquot : BufOk regions image quot L true)
    (hrem : BufOk regions image rem (L + 1) true)
    (hnum : BufOk regions image num L false)
    (hden : BufOk regions image den L false)
    (hscr : BufOk regions image scr (L + 5) true)
    (hdisj_qr : quot + 8 * L ≤ rem ∨ rem + 8 * (L + 1) ≤ quot)
    (hdisj_qn : quot + 8 * L ≤ num ∨ num + 8 * L ≤ quot)
    (hdisj_rn : rem + 8 * (L + 1) ≤ num ∨ num + 8 * L ≤ rem)
    (hdisj_qd : quot + 8 * L ≤ den ∨ den + 8 * L ≤ quot)
    (hdisj_rd : rem + 8 * (L + 1) ≤ den ∨ den + 8 * L ≤ rem)
    (hdisj_sq : scr + 8 * (L + 5) ≤ quot ∨ quot + 8 * L ≤ scr)
    (hdisj_sr : scr + 8 * (L + 5) ≤ rem ∨ rem + 8 * (L + 1) ≤ scr)
    (hdisj_sn : scr + 8 * (L + 5) ≤ num ∨ num + 8 * L ≤ scr)
    (hdisj_sd : scr + 8 * (L + 5) ≤ den ∨ den + 8 * L ≤ scr)
    (hL1 : 1 ≤ L) (hL : L < 2 ^ 56) (hden_pos : 0 < getS s0 den L)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 quot)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 rem)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 num)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 den)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 scr) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf
        (64 * L * (35 * L + 47) + 52 * L + 64) (64 * L * (35 * L + 47) + 52 * L + 64) ∧
      sf.pc = pcAt ret ∧
      (∀ a, a < 2 ^ 64 → (a + 8 ≤ quot ∨ quot + 8 * L ≤ a) →
        (a + 8 ≤ rem ∨ rem + 8 * (L + 1) ≤ a) →
        (a + 8 ≤ scr ∨ scr + 8 * (L + 5) ≤ a) → rdW sf a = rdW s0 a) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      getS sf quot L = getS s0 num L / getS s0 den L := by
  have hfl : ∀ k < 56, k < (biDivFloorSCode myBase baseDivU baseNeg).length := fun k hk => by
    rw [biDivFloorSCode_len]; exact hk
  have hscr_lt := hscr.lt_pow64
  have hquot_lt := hquot.lt_pow64
  have hrem_lt := hrem.lt_pow64
  have hnum_lt := hnum.lt_pow64
  have hden_lt := hden.lt_pow64
  -- `den > 0` signed implies `getU s0 den L = (getS s0 den L).toNat` and `0 < getU s0 den L < 2^(64*L-1)`
  have hden_top : (rdW s0 (den + 8 * (L - 1))).toNat < 2 ^ 63 := by
    by_contra hge
    have h1 := getS_eq_getU_sub_sign s0 den L (by omega)
    rw [if_neg hge] at h1
    have hlt : (getU s0 den L : Int) < (2 : Int) ^ (64 * L) := by exact_mod_cast getU_lt s0 den L
    omega
  have hden_u_eq : (getU s0 den L : Int) = getS s0 den L := by
    rw [getS_eq_getU_sub_sign s0 den L (by omega), if_pos hden_top, Int.sub_zero]
  have hden_u_pos : 0 < getU s0 den L := by omega
  -- Prologue (0..9): save ra, x18..x21 at scr[0..4], set x18 = scr, load x5 = num[L-1]
  have hsc0 : s0.getReg .x15 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 0) := by
    rw [hx15, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc) hpc hscr (by omega) hsc0
  have hsc1 : s1.getReg .x15 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 1) := by
    rw [hr1 .x15, hx15, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpc1) hpc1 hscr (by omega) hsc1
  have hsc2 : s2.getReg .x15 + signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 2) := by
    rw [hr2 .x15, hr1 .x15, hx15, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpc2) hpc2 hscr (by omega) hsc2
  have hsc3 : s3.getReg .x15 + signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 3) := by
    rw [hr3 .x15, hr2 .x15, hr1 .x15, hx15, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 by decide, bv64_add]
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpc3) hpc3 hscr (by omega) hsc3
  have hsc4 : s4.getReg .x15 + signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 4) := by
    rw [hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hx15,
        show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add]
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpc4) hpc4 hscr (by omega) hsc4
  obtain ⟨s6, r6, hpc6, hm6, hx18_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpc8) hpc8 (by decide)
  have hreg5 : ∀ r, s5.getReg r = s0.getReg r := fun r =>
    (hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))
  have h5_7 : s7.getReg .x5 = BitVec.ofNat 64 (L - 1) := by
    rw [hx5_7, hr6 .x14 (by decide), hreg5 .x14, hx14]; exact bv64_sub_one hL1 (by omega)
  have h5_8 : s8.getReg .x5 = BitVec.ofNat 64 (8 * (L - 1)) := by
    rw [hx5_8, h5_7]; exact slli3_eq_mul8 (by omega)
  have h5_9 : s9.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (num + 8 * (L - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_9, hr8 .x12 (by decide), hr7 .x12 (by decide),
        hr6 .x12 (by decide), hreg5 .x12, hx12, h5_8, bv64_add]
  obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpc9) hpc9
      hnum (by omega) h5_9 (by decide)
  have hm10_5 : s10.mem = s5.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6)))
  have hmem10_oth : ∀ a, a < 2 ^ 64 → (a + 8 ≤ scr ∨ scr + 40 ≤ a) → rdW s10 a = rdW s0 a := fun a ha hd => by
    have : rdW s10 a = rdW s5 a := by unfold rdW MachineState.getMem; rw [hm10_5]
    rw [this, hfr5 a ha (by omega), hfr4 a ha (by omega), hfr3 a ha (by omega),
        hfr2 a ha (by omega), hfr1 a ha (by omega)]
  have hmem10_save :
      rdW s10 (scr + 0) = s0.getReg .x1 ∧ rdW s10 (scr + 8) = s0.getReg .x18 ∧
      rdW s10 (scr + 16) = s0.getReg .x19 ∧ rdW s10 (scr + 24) = s0.getReg .x20 ∧
      rdW s10 (scr + 32) = s0.getReg .x21 := by
    have h105 : ∀ a, rdW s10 a = rdW s5 a := fun a => by unfold rdW MachineState.getMem; rw [hm10_5]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h105, hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
          hfr3 _ (by omega) (by omega), hfr2 _ (by omega) (by omega), show scr + 0 = scr + 8 * 0 by omega, hwr1]
    · rw [h105, hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
          hfr3 _ (by omega) (by omega), show scr + 8 = scr + 8 * 1 by omega, hwr2, hr1 .x18]
    · rw [h105, hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
          show scr + 16 = scr + 8 * 2 by omega, hwr3, hr2 .x19, hr1 .x19]
    · rw [h105, hfr5 _ (by omega) (by omega), show scr + 24 = scr + 8 * 3 by omega,
          hwr4, hr3 .x20, hr2 .x20, hr1 .x20]
    · rw [h105, show scr + 32 = scr + 8 * 4 by omega, hwr5, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21]
  have htop_10 : s10.getReg .x5 = rdW s0 (num + 8 * (L - 1)) := by
    rw [hx5_10]
    have : rdW s9 (num + 8 * (L - 1)) = rdW s10 (num + 8 * (L - 1)) := by unfold rdW MachineState.getMem; rw [hm10]
    rw [this]; exact hmem10_oth _ (by omega) (by rcases hdisj_sn with h | h <;> omega)
  have hreg10 : ∀ r, r ≠ .x5 → r ≠ .x18 → s10.getReg r = s0.getReg r := fun r h5 h18 =>
    (hr10 r h5).trans ((hr9 r h5).trans ((hr8 r h5).trans ((hr7 r h5).trans ((hr6 r h18).trans (hreg5 r)))))
  have hx18_10 : s10.getReg .x18 = BitVec.ofNat 64 scr := by
    rw [hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide),
        hr7 .x18 (by decide), hx18_6, hreg5 .x15, hx15]
  have rpro := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
  -- Shared epilogue helper (50..55): restores x1, x18..x21 from scr[0..4] and returns to ret
  have hepi : ∀ (se : State) (st_pre : Nat),
      GuardedRunsLe regions image s0 se st_pre st_pre →
      st_pre ≤ 64 * L * (35 * L + 47) + 52 * L + 58 →
      se.pc = pcAt (myBase + 50) →
      se.getReg .x18 = BitVec.ofNat 64 scr →
      rdW se (scr + 0) = s0.getReg .x1 → rdW se (scr + 8) = s0.getReg .x18 →
      rdW se (scr + 16) = s0.getReg .x19 → rdW se (scr + 24) = s0.getReg .x20 →
      rdW se (scr + 32) = s0.getReg .x21 →
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → se.getReg r = s0.getReg r) →
      (∀ a, a < 2 ^ 64 → (a + 8 ≤ quot ∨ quot + 8 * L ≤ a) →
        (a + 8 ≤ rem ∨ rem + 8 * (L + 1) ≤ a) →
        (a + 8 ≤ scr ∨ scr + 8 * (L + 5) ≤ a) → rdW se a = rdW s0 a) →
      getS se quot L = getS s0 num L / getS s0 den L →
      ∃ sf : State, GuardedRunsLe regions image s0 sf
          (64 * L * (35 * L + 47) + 52 * L + 64) (64 * L * (35 * L + 47) + 52 * L + 64) ∧
        sf.pc = pcAt ret ∧
        (∀ a, a < 2 ^ 64 → (a + 8 ≤ quot ∨ quot + 8 * L ≤ a) →
          (a + 8 ≤ rem ∨ rem + 8 * (L + 1) ≤ a) →
          (a + 8 ≤ scr ∨ scr + 8 * (L + 5) ≤ a) → rdW sf a = rdW s0 a) ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        getS sf quot L = getS s0 num L / getS s0 den L := by
    intro se st_pre re hst hpce hx18e hs0 hs1 hs2 hs3 hs4 hrege hmeme hgete
    have hsc0e : se.getReg .x18 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 0) := by
      rw [hx18e, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
    obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpce) hpce hscr.toRead (by omega) hsc0e (by decide)
    have hsc4e : e1.getReg .x18 + signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 4) := by
      rw [hre1 .x18 (by decide), hx18e, show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add]
    obtain ⟨e2, re2, hpce2, hme2, hx21_e2, hre2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 51) (hfl 51 (by decide)) hpce1) hpce1 hscr.toRead (by omega) hsc4e (by decide)
    have hsc3e : e2.getReg .x18 + signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 3) := by
      rw [hre2 .x18 (by decide), hre1 .x18 (by decide), hx18e,
          show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 by decide, bv64_add]
    obtain ⟨e3, re3, hpce3, hme3, hx20_e3, hre3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hpce2) hpce2 hscr.toRead (by omega) hsc3e (by decide)
    have hsc2e : e3.getReg .x18 + signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 2) := by
      rw [hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), hx18e,
          show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]
    obtain ⟨e4, re4, hpce4, hme4, hx19_e4, hre4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpce3) hpce3 hscr.toRead (by omega) hsc2e (by decide)
    have hsc1e : e4.getReg .x18 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (scr + 8 * 1) := by
      rw [hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), hx18e,
          show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
    obtain ⟨e5, re5, hpce5, hme5, hx18_e5, hre5⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 54) (hfl 54 (by decide)) hpce4) hpce4 hscr.toRead (by omega) hsc1e (by decide)
    have hx1_e5 : e5.getReg .x1 = pcAt ret := by
      rw [hre5 .x1 (by decide), hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide),
          hx1_e1, Nat.mul_zero, hs0, hra]
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 55) (hfl 55 (by decide)) hpce5) hpce5 hx1_e5 hret
    have hmem_sf : sf.mem = se.mem := hmf.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))
    have rd_e : ∀ (st : State), st.mem = se.mem → ∀ a, rdW st a = rdW se a :=
      fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
    have rtot := re.thenDo (GuardedRunsLe.of_exact (((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo rf))
    refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
      fun a ha hq hr hs => by rw [rd_e sf hmem_sf a]; exact hmeme a ha hq hr hs,
      fun r hcs => by
        by_cases h1 : r = .x1
        · subst h1; rw [hrf .x1, hx1_e5, hra]
        · by_cases h18 : r = .x18
          · subst h18; rw [hrf .x18, hx18_e5, rd_e e4 (hme4.trans (hme3.trans (hme2.trans hme1))), hs1]
          · by_cases h19 : r = .x19
            · subst h19; rw [hrf .x19, hre5 .x19 (by decide), hx19_e4, rd_e e3 (hme3.trans (hme2.trans hme1)), hs2]
            · by_cases h20 : r = .x20
              · subst h20; rw [hrf .x20, hre5 .x20 (by decide), hre4 .x20 (by decide), hx20_e3,
                    rd_e e2 (hme2.trans hme1), hs3]
              · by_cases h21 : r = .x21
                · subst h21; rw [hrf .x21, hre5 .x21 (by decide), hre4 .x21 (by decide),
                      hre3 .x21 (by decide), hx21_e2, rd_e e1 hme1, hs4]
                · exact (hrf r).trans ((hre5 r h18).trans ((hre4 r h19).trans ((hre3 r h20).trans
                    ((hre2 r h21).trans ((hre1 r h1).trans (hrege r hcs h1 h18 h19 h20 h21))))))
      , by rw [← hgete]; exact getS_congr fun j _ => rd_e sf hmem_sf _⟩
  -- Branch on sign of `num[L - 1]`
  by_cases hneg : (rdW s0 (num + 8 * (L - 1))).toNat < 2 ^ 63
  · -- Non-negative path (10 nt → 11 JAL biDivU → 12 JAL 50)
    have hge0 : (s10.getReg .x0).toInt ≤ (s10.getReg .x5).toInt := by
      rw [htop_10, getReg_x0, show (0#64).toInt = 0 from rfl, bv64_toInt_eq, if_pos hneg]; omega
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ :=
      step_blt_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpc10) hpc10 hge0
    obtain ⟨sdiv0, rjal1, hpc_d0, hm_d0, hx1_d0, hr_d0⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpc11) hpc11
        (pcAt_jl_abs hjal_div1.1 hjal_div1.2) (by decide)
    have hmd0 : sdiv0.mem = s10.mem := hm_d0.trans hm11
    have hden_d0 : 0 < getU sdiv0 den L := by
      have : getU sdiv0 den L = getU s0 den L := getU_congr fun j hj => by
        have : rdW sdiv0 (den + 8 * j) = rdW s10 (den + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd0]
        rw [this]; exact hmem10_oth _ (by omega) (by rcases hdisj_sd with h | h <;> omega)
      rw [this]; exact hden_u_pos
    obtain ⟨s12, rdiv, hpc12, hmem12, hreg12, hq12, _, _⟩ :=
      biDivU_spec hs_divU hquot hrem hnum hden hdisj_qr hdisj_qn hdisj_rn hdisj_qd hdisj_rd hL1 hL
        hden_d0 (by omega) hpc_d0 hx1_d0
        ((hr_d0 .x10 (by decide)).trans ((hr11 .x10).trans ((hreg10 .x10 (by decide) (by decide)).trans hx10)))
        ((hr_d0 .x11 (by decide)).trans ((hr11 .x11).trans ((hreg10 .x11 (by decide) (by decide)).trans hx11)))
        ((hr_d0 .x12 (by decide)).trans ((hr11 .x12).trans ((hreg10 .x12 (by decide) (by decide)).trans hx12)))
        ((hr_d0 .x13 (by decide)).trans ((hr11 .x13).trans ((hreg10 .x13 (by decide) (by decide)).trans hx13)))
        ((hr_d0 .x14 (by decide)).trans ((hr11 .x14).trans ((hreg10 .x14 (by decide) (by decide)).trans hx14)))
    obtain ⟨se, rj50, hpce, hme, hre⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpc12) hpc12
        (pcAt_jl myBase (by omega) (by decide) (by decide))
    have hnum_d0 : getU sdiv0 num L = getU s0 num L := getU_congr fun j hj => by
      have : rdW sdiv0 (num + 8 * j) = rdW s10 (num + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd0]
      rw [this]; exact hmem10_oth _ (by omega) (by rcases hdisj_sn with h | h <;> omega)
    have hden_d0_eq : getU sdiv0 den L = getU s0 den L := getU_congr fun j hj => by
      have : rdW sdiv0 (den + 8 * j) = rdW s10 (den + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd0]
      rw [this]; exact hmem10_oth _ (by omega) (by rcases hdisj_sd with h | h <;> omega)
    have hq_lt63 : getU s12 quot L < 2 ^ (64 * L - 1) := by
      rw [hq12, hnum_d0, hden_d0_eq]
      have hnum_lt63 : getU s0 num L < 2 ^ (64 * L - 1) := by
        have hsp := getU_succ s0 num (L - 1); rw [show L - 1 + 1 = L by omega] at hsp
        have hlt_lo := getU_lt s0 num (L - 1)
        have hpow : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
          rw [← Nat.pow_add, show 63 + 64 * (L - 1) = 64 * L - 1 by omega]
        have hle_m : (rdW s0 (num + 8 * (L - 1))).toNat + 1 ≤ 2 ^ 63 := by omega
        have hmul := Nat.mul_le_mul_right (2 ^ (64 * (L - 1))) hle_m
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnum_lt63
    have hq_top : (rdW se (quot + 8 * (L - 1))).toNat < 2 ^ 63 := by
      have : rdW se (quot + 8 * (L - 1)) = rdW s12 (quot + 8 * (L - 1)) := by unfold rdW MachineState.getMem; rw [hme]
      rw [this]
      by_contra hge
      have hsp := getU_succ s12 quot (L - 1); rw [show L - 1 + 1 = L by omega] at hsp
      have hpow : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
        rw [← Nat.pow_add, show 63 + 64 * (L - 1) = 64 * L - 1 by omega]
      have hmul := Nat.mul_le_mul_right (2 ^ (64 * (L - 1))) (show 2 ^ 63 ≤ (rdW s12 (quot + 8 * (L - 1))).toNat by omega)
      omega
    have hget_se : getS se quot L = getS s0 num L / getS s0 den L := by
      rw [getS_eq_getU_sub_sign se quot L (by omega), if_pos hq_top, Int.sub_zero,
          getS_eq_getU_sub_sign s0 num L (by omega), if_pos hneg, Int.sub_zero, ← hden_u_eq,
          show getU se quot L = getU s12 quot L from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme],
          hq12, hnum_d0, hden_d0_eq, ← Int.natCast_ediv]
    have hscr_se : ∀ k < 5, rdW se (scr + 8 * k) = rdW s10 (scr + 8 * k) := fun k hk => by
      have : rdW se (scr + 8 * k) = rdW s12 (scr + 8 * k) := by unfold rdW MachineState.getMem; rw [hme]
      rw [this, hmem12 (scr + 8 * k) (by omega)
        (by rcases hdisj_sq with h | h <;> omega) (by rcases hdisj_sr with h | h <;> omega)]
      unfold rdW MachineState.getMem; rw [hmd0]
    have rtot := ((GuardedRunsLe.of_exact ((rpro.thenDo r11).thenDo rjal1)).thenDo rdiv).thenDo (GuardedRunsLe.of_exact rj50)
    exact hepi se _ rtot (by omega) hpce
      ((hre .x18).trans ((hreg12 .x18 (by decide)).trans ((hr_d0 .x18 (by decide)).trans ((hr11 .x18).trans hx18_10))))
      (by simpa only [Nat.mul_zero] using (hscr_se 0 (by decide)).trans hmem10_save.1)
      (by simpa only [Nat.mul_one] using (hscr_se 1 (by decide)).trans hmem10_save.2.1)
      (by simpa only using (hscr_se 2 (by decide)).trans hmem10_save.2.2.1)
      (by simpa only using (hscr_se 3 (by decide)).trans hmem10_save.2.2.2.1)
      (by simpa only using (hscr_se 4 (by decide)).trans hmem10_save.2.2.2.2)
      (fun r hcs h1 h18 _ _ _ => (hre r).trans ((hreg12 r (isCalleeSaved_isDivPreserved hcs)).trans
        ((hr_d0 r h1).trans ((hr11 r).trans (hreg10 r (isCalleeSaved_isNotTemp hcs).1 h18)))))
      (fun a ha hq hr hs => by
        have : rdW se a = rdW s12 a := by unfold rdW MachineState.getMem; rw [hme]
        rw [this, hmem12 a ha hq hr]
        have : rdW sdiv0 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmd0]
        rw [this]; exact hmem10_oth a ha (by omega))
      hget_se
  · -- Negative path (10 taken → 13..49 → 50)
    have hlt0 : (s10.getReg .x5).toInt < (s10.getReg .x0).toInt := by
      rw [htop_10, getReg_x0, show (0#64).toInt = 0 from rfl, bv64_toInt_eq, if_neg hneg]
      have hlt := (rdW s0 (num + 8 * (L - 1))).isLt; omega
    have hnum_neg : getS s0 num L < 0 := by
      rw [getS_eq_getU_sub_sign s0 num L (by omega), if_neg hneg]
      have hlt : (getU s0 num L : Int) < (2 : Int) ^ (64 * L) := by exact_mod_cast getU_lt s0 num L
      omega
    obtain ⟨s13, r13, hpc13, hm13, hr13⟩ :=
      step_blt_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpc10) hpc10 hlt0
        (pcAt_br myBase (by omega) (by decide) (by decide))
    -- 13..19: save quot/rem/den in x19..x21, call biNeg(scr+40, num, L)
    obtain ⟨s14, r14, hpc14, hm14, hx19_14, hr14⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpc13) hpc13 (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx20_15, hr15⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpc14) hpc14 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx21_16, hr16⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpc15) hpc15 (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpc16) hpc16
        (by decide)
        ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans ((hr14 .x18 (by decide)).trans ((hr13 .x18).trans hx18_10))))
        (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx11_18, hr18⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpc17) hpc17 (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpc18) hpc18 (by decide)
    obtain ⟨sn0, rjn1, hpc_n0, hm_n0, hx1_n0, hr_n0⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpc19) hpc19
        (pcAt_jl_abs hjal_neg1.1 hjal_neg1.2) (by decide)
    have hmn0 : sn0.mem = s10.mem :=
      hm_n0.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))
    have habs_buf : BufOk regions image (scr + 40) L true := by
      have hsub := hscr.sub (off := 5) (n := L) (by omega)
      simpa only [show scr + 8 * 5 = scr + 40 by omega] using hsub
    obtain ⟨s20, rneg1, hpc20, hreg20, hmem20, hmod_neg1⟩ :=
      biNeg_spec hs_neg habs_buf hnum (by rcases hdisj_sn with h | h <;> omega) (by omega) (by omega)
        hpc_n0 hx1_n0
        ((hr_n0 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans hx10_17)))
        ((hr_n0 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans (hx11_18.trans ((hr17 .x12 (by decide)).trans
          ((hr16 .x12 (by decide)).trans ((hr15 .x12 (by decide)).trans ((hr14 .x12 (by decide)).trans
            ((hr13 .x12).trans ((hreg10 .x12 (by decide) (by decide)).trans hx12)))))))))
        ((hr_n0 .x12 (by decide)).trans (hx12_19.trans ((hr18 .x14 (by decide)).trans ((hr17 .x14 (by decide)).trans
          ((hr16 .x14 (by decide)).trans ((hr15 .x14 (by decide)).trans ((hr14 .x14 (by decide)).trans
            ((hr13 .x14).trans ((hreg10 .x14 (by decide) (by decide)).trans hx14)))))))))
    have hnum_n0 : getS sn0 num L = getS s0 num L := getS_congr fun j hj => by
      have : rdW sn0 (num + 8 * j) = rdW s10 (num + 8 * j) := by unfold rdW MachineState.getMem; rw [hmn0]
      rw [this]; exact hmem10_oth _ (by omega) (by rcases hdisj_sn with h | h <;> omega)
    have habs_val : getU s20 (scr + 40) L = (-getS s0 num L).toNat := by
      have hneg_n0 : getS sn0 num L < 0 := hnum_n0.symm ▸ hnum_neg
      rw [← hnum_n0]; exact getU_of_biNeg_neg hL1 hneg_n0 hmod_neg1
    -- Helper: preserved regs at s20
    have hreg20_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        s20.getReg r = s0.getReg r := fun r hcs h1 h18 h19 h20 h21 =>
      (hreg20 r (isCalleeSaved_isNotTemp hcs)).trans ((hr_n0 r h1).trans ((hr19 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hr18 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hr17 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            ((hr16 r h21).trans ((hr15 r h20).trans ((hr14 r h19).trans ((hr13 r).trans
              (hreg10 r (isCalleeSaved_isNotTemp hcs).1 h18)))))))))
    have hx18_20 : s20.getReg .x18 = BitVec.ofNat 64 scr := by
      rw [hreg20 .x18 (by decide), hr_n0 .x18 (by decide), hr19 .x18 (by decide), hr18 .x18 (by decide),
          hr17 .x18 (by decide), hr16 .x18 (by decide), hr15 .x18 (by decide), hr14 .x18 (by decide),
          hr13 .x18, hx18_10]
    have hx19_20 : s20.getReg .x19 = BitVec.ofNat 64 quot := by
      rw [hreg20 .x19 (by decide), hr_n0 .x19 (by decide), hr19 .x19 (by decide), hr18 .x19 (by decide),
          hr17 .x19 (by decide), hr16 .x19 (by decide), hr15 .x19 (by decide), hx19_14, hr13 .x10,
          hreg10 .x10 (by decide) (by decide), hx10]
    have hx20_20 : s20.getReg .x20 = BitVec.ofNat 64 rem := by
      rw [hreg20 .x20 (by decide), hr_n0 .x20 (by decide), hr19 .x20 (by decide), hr18 .x20 (by decide),
          hr17 .x20 (by decide), hr16 .x20 (by decide), hx20_15, hr14 .x11 (by decide), hr13 .x11,
          hreg10 .x11 (by decide) (by decide), hx11]
    have hx21_20 : s20.getReg .x21 = BitVec.ofNat 64 den := by
      rw [hreg20 .x21 (by decide), hr_n0 .x21 (by decide), hr19 .x21 (by decide), hr18 .x21 (by decide),
          hr17 .x21 (by decide), hx21_16, hr15 .x13 (by decide), hr14 .x13 (by decide), hr13 .x13,
          hreg10 .x13 (by decide) (by decide), hx13]
    have hx14_20 : s20.getReg .x14 = BitVec.ofNat 64 L := by
      rw [hreg20 .x14 (by decide), hr_n0 .x14 (by decide), hr19 .x14 (by decide), hr18 .x14 (by decide),
          hr17 .x14 (by decide), hr16 .x14 (by decide), hr15 .x14 (by decide), hr14 .x14 (by decide),
          hr13 .x14, hreg10 .x14 (by decide) (by decide), hx14]
    -- 20..24: call biDivU(quot, rem, scr+40, den, L)
    obtain ⟨s21, r21, hpc21, hm21, hx10_21, hr21⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpc20) hpc20 (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx11_22, hr22⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpc21) hpc21 (by decide)
    obtain ⟨s23, r23, hpc23, hm23, hx12_23, hr23⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpc22) hpc22
        (by decide) ((hr22 .x18 (by decide)).trans ((hr21 .x18 (by decide)).trans hx18_20)) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx13_24, hr24⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpc23) hpc23 (by decide)
    obtain ⟨sd0, rjd2, hpc_d2, hm_d2, hx1_d2, hr_d2⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpc24) hpc24
        (pcAt_jl_abs hjal_div2.1 hjal_div2.2) (by decide)
    have hmd2 : sd0.mem = s20.mem := hm_d2.trans (hm24.trans (hm23.trans (hm22.trans hm21)))
    have hden_d2_eq : getU sd0 den L = getU s0 den L := getU_congr fun j hj => by
      have : rdW sd0 (den + 8 * j) = rdW s20 (den + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd2]
      rw [this, hmem20 (den + 8 * j) (by omega) (by rcases hdisj_sd with h | h <;> omega)]
      have : rdW sn0 (den + 8 * j) = rdW s10 (den + 8 * j) := by unfold rdW MachineState.getMem; rw [hmn0]
      rw [this]; exact hmem10_oth _ (by omega) (by rcases hdisj_sd with h | h <;> omega)
    have habs_d2 : getU sd0 (scr + 40) L = (-getS s0 num L).toNat := by
      rw [← habs_val]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd2]
    obtain ⟨s25, rdiv2, hpc25, hmem25, hreg25, hq25, hr25, _⟩ :=
      biDivU_spec hs_divU hquot hrem habs_buf.toRead hden hdisj_qr
        (by rcases hdisj_sq with h | h <;> omega) (by rcases hdisj_sr with h | h <;> omega)
        hdisj_qd hdisj_rd hL1 hL (hden_d2_eq.symm ▸ hden_u_pos) (by omega) hpc_d2 hx1_d2
        ((hr_d2 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans
          ((hr22 .x10 (by decide)).trans (hx10_21.trans hx19_20)))))
        ((hr_d2 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans ((hr23 .x11 (by decide)).trans
          (hx11_22.trans ((hr21 .x20 (by decide)).trans hx20_20)))))
        ((hr_d2 .x12 (by decide)).trans ((hr24 .x12 (by decide)).trans hx12_23))
        ((hr_d2 .x13 (by decide)).trans (hx13_24.trans ((hr23 .x21 (by decide)).trans
          ((hr22 .x21 (by decide)).trans ((hr21 .x21 (by decide)).trans hx21_20)))))
        ((hr_d2 .x14 (by decide)).trans ((hr24 .x14 (by decide)).trans ((hr23 .x14 (by decide)).trans
          ((hr22 .x14 (by decide)).trans ((hr21 .x14 (by decide)).trans hx14_20)))))
    rw [habs_d2, hden_d2_eq] at hq25 hr25
    have hreg25_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        s25.getReg r = s0.getReg r := fun r hcs h1 h18 h19 h20 h21 =>
      (hreg25 r (isCalleeSaved_isDivPreserved hcs)).trans ((hr_d2 r h1).trans
        ((hr24 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hr23 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            ((hr22 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
              ((hr21 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
                (hreg20_cs r hcs h1 h18 h19 h20 h21))))))
    have hx18_25 : s25.getReg .x18 = BitVec.ofNat 64 scr := by
      rw [hreg25 .x18 (by decide), hr_d2 .x18 (by decide), hr24 .x18 (by decide), hr23 .x18 (by decide),
          hr22 .x18 (by decide), hr21 .x18 (by decide), hx18_20]
    have hx19_25 : s25.getReg .x19 = BitVec.ofNat 64 quot := by
      rw [hreg25 .x19 (by decide), hr_d2 .x19 (by decide), hr24 .x19 (by decide), hr23 .x19 (by decide),
          hr22 .x19 (by decide), hr21 .x19 (by decide), hx19_20]
    have hx20_25 : s25.getReg .x20 = BitVec.ofNat 64 rem := by
      rw [hreg25 .x20 (by decide), hr_d2 .x20 (by decide), hr24 .x20 (by decide), hr23 .x20 (by decide),
          hr22 .x20 (by decide), hr21 .x20 (by decide), hx20_20]
    have hx14_25 : s25.getReg .x14 = BitVec.ofNat 64 L := by
      rw [hreg25 .x14 (by decide), hr_d2 .x14 (by decide), hr24 .x14 (by decide), hr23 .x14 (by decide),
          hr22 .x14 (by decide), hr21 .x14 (by decide), hx14_20]
    -- 25..33: OR-scan rem[0..L-1] into x6
    obtain ⟨s26, r26, hpc26, hm26, hx5_26, hr26⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpc25) hpc25 (by decide)
    obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpc26) hpc26 (by decide)
    rw [sext12_zero] at hx5_26 hx6_27
    have hscan : ∀ k ≤ L, ∃ sk : State, GuardedRunsLe regions image s27 sk (7 * k) (7 * k) ∧
        sk.pc = pcAt (myBase + 27) ∧ sk.mem = s25.mem ∧
        sk.getReg .x5 = BitVec.ofNat 64 k ∧
        (sk.getReg .x6 = 0#64 ↔ ∀ j < k, rdW s25 (rem + 8 * j) = 0#64) ∧
        (∀ r, IsNotTemp r → sk.getReg r = s25.getReg r) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨s27, GuardedRunsLe.zero _ _ _, hpc27, hm27.trans hm26, (hr27 .x5 (by decide)).trans hx5_26,
          ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => hx6_27⟩,
          fun r hr => (hr27 r hr.2.1).trans (hr26 r hr.1)⟩
      | succ k ih =>
        intro hk
        obtain ⟨sk, rk, hpck, hmk, hx5k, hiffk, hregk⟩ := ih (by omega)
        have hlt : (sk.getReg .x5).toNat < (sk.getReg .x14).toNat := by
          rw [hx5k, hregk .x14 (by decide), hx14_25, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
        obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
          step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpck) hpck hlt
        obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpct1) hpct1 (by decide)
        obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpct2) hpct2 (by decide)
        have h7_2 : t2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
          rw [hx7_2, hrt1 .x5, hx5k]; exact slli3_eq_mul8 (by omega)
        have h7_3 : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
          rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x20 (by decide), hrt1 .x20,
              hregk .x20 (by decide), hx20_25, h7_2, bv64_add]
        obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpct3) hpct3
            hrem.toRead (by omega) h7_3 (by decide)
        obtain ⟨t5, rt5, hpct5, hmt5, hx6_5, hrt5⟩ :=
          step_or_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpct4) hpct4 (by decide)
        obtain ⟨t6, rt6, hpct6, hmt6, hx5_6, hrt6⟩ :=
          step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpct5) hpct5
            (by decide)
            ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans
              ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5k)))))
            (by decide)
        obtain ⟨t7, rt7, hpct7, hmt7, hrt7⟩ :=
          step_j_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpct6) hpct6
            (pcAt_jl myBase (by omega) (by decide) (by decide))
        have hx6_7 : t7.getReg .x6 = (sk.getReg .x6 ||| rdW s25 (rem + 8 * k)) := by
          rw [hrt7 .x6, hrt6 .x6 (by decide), hx6_5, hrt4 .x6 (by decide), hrt3 .x6 (by decide),
              hrt2 .x6 (by decide), hrt1 .x6, hx28_4]
          congr 1; unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1, hmk]
        have rstep := (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
        refine ⟨t7, (rk.thenDo (GuardedRunsLe.of_exact rstep)).mono (by omega) (by omega),
          hpct7, hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmk)))))),
          (hrt7 .x5).trans hx5_6, ?_,
          fun r hr => (hrt7 r).trans ((hrt6 r hr.1).trans ((hrt5 r hr.2.1).trans ((hrt4 r hr.2.2.2.1).trans
            ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hregk r hr)))))))⟩
        rw [hx6_7, bor_eq_zero_iff, hiffk]
        exact ⟨fun ⟨h1, h2⟩ j hj => if hjk : j = k then hjk ▸ h2 else h1 j (by omega),
          fun h => ⟨fun j hj => h j (by omega), h k (by omega)⟩⟩
    obtain ⟨s34, rscan, hpc34, hm34, hx5_34, hiff34, hreg34⟩ := hscan L le_rfl
    obtain ⟨s34', r34, hpc34', hm34', hr34'⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpc34) hpc34
        (by rw [hx5_34, hreg34 .x14 (by decide), hx14_25])
        (pcAt_br myBase (by omega) (by decide) (by decide))
    have hrem0_iff : s34'.getReg .x6 = 0#64 ↔ (-getS s0 num L).toNat % getU s0 den L = 0 := by
      rw [hr34' .x6, hiff34, ← getU_eq_zero_iff, hr25]
    -- 34..45: conditional increment `quot += 1` if rem != 0 → reach pc = myBase + 46
    set a := (-getS s0 num L).toNat
    set d := getU s0 den L
    set q_adj := a / d + if a % d = 0 then 0 else 1
    have ha_le : a ≤ 2 ^ (64 * L - 1) := by
      have hge_min := (getS_bounds s0 num L (by omega)).1
      have haZ : (a : Int) ≤ ((2 ^ (64 * L - 1) : Nat) : Int) := by push_cast; omega
      exact_mod_cast haZ
    have hq_adj_bounds : 0 < q_adj ∧ q_adj ≤ 2 ^ (64 * L - 1) := by
      have ha_pos : 0 < a := by omega
      by_cases hr0 : a % d = 0
      · simp only [q_adj, hr0, ↓reduceIte, Nat.add_zero]
        have hdm := Nat.div_add_mod a d; rw [hr0, Nat.add_zero] at hdm
        exact ⟨by by_contra h0; rw [show a / d = 0 by omega, Nat.mul_zero] at hdm; omega,
          (Nat.div_le_self a d).trans ha_le⟩
      · simp only [q_adj, hr0, ↓reduceIte]
        have hd2 : 2 ≤ d := by
          by_contra hd1; have : d = 1 := by omega
          rw [this, Nat.mod_one] at hr0; exact hr0 rfl
        have hdiv_lt : a / d + 1 ≤ 2 ^ (64 * L - 1) := by
          have h2le : 2 * (a / d) ≤ a := by
            have := Nat.div_mul_le_self a d
            have := Nat.mul_le_mul_left (a / d) hd2
            omega
          have hpow_ge2 : 2 ≤ 2 ^ (64 * L - 1) := by
            have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 64 * L - 1 by omega)
            simpa only [Nat.pow_one] using this
          omega
        exact ⟨by omega, hdiv_lt⟩
    have hinc : ∃ s46 : State, GuardedRunsLe regions image s34' s46 (10 * L + 4) (10 * L + 4) ∧
        s46.pc = pcAt (myBase + 46) ∧
        MemOnlyIn s25 s46 quot (quot + 8 * L) ∧
        (∀ r, IsNotTemp r → s46.getReg r = s25.getReg r) ∧
        getU s46 quot L = q_adj := by
      by_cases hr0 : a % d = 0
      · have hx6_0 : s34'.getReg .x6 = s34'.getReg .x0 := by rw [getReg_x0]; exact hrem0_iff.mpr hr0
        obtain ⟨s46, r46, hpc46, hm46, hr46⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpc34') hpc34' hx6_0
            (pcAt_br myBase (by omega) (by decide) (by decide))
        refine ⟨s46, (GuardedRunsLe.of_exact r46).mono (by omega) (by omega), hpc46,
          MemOnlyIn.of_mem_eq (hm46.trans (hm34'.trans hm34)) _ _,
          fun r hr => (hr46 r).trans ((hr34' r).trans (hreg34 r hr)),
          by
            have : getU s46 quot L = getU s25 quot L :=
              getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm46, hm34', hm34]
            rw [this, hq25]; simp only [q_adj, hr0, ↓reduceIte, Nat.add_zero]⟩
      · have hx6_ne : s34'.getReg .x6 ≠ s34'.getReg .x0 := by
          rw [getReg_x0]; intro h; exact hr0 (hrem0_iff.mp h)
        obtain ⟨s35, r35, hpc35, hm35, hr35⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpc34') hpc34' hx6_ne
        obtain ⟨s36, r36, hpc36, hm36, hx5_36, hr36⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpc35) hpc35 (by decide)
        obtain ⟨s37, r37, hpc37, hm37, hx6_37, hr37⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpc36) hpc36 (by decide)
        rw [sext12_zero] at hx5_36; rw [sext12_one] at hx6_37
        have hadd1 : ∀ k ≤ L, ∃ sk : State, GuardedRunsLe regions image s37 sk (10 * k) (10 * k) ∧
            sk.pc = pcAt (myBase + 37) ∧ sk.getReg .x5 = BitVec.ofNat 64 k ∧
            (sk.getReg .x6).toNat ≤ 1 ∧
            (∀ r, IsNotTemp r → sk.getReg r = s25.getReg r) ∧
            MemOnlyIn s25 sk quot (quot + 8 * k) ∧
            getU sk quot k + (sk.getReg .x6).toNat * 2 ^ (64 * k) = getU s25 quot k + 1 := by
          intro k
          induction k with
          | zero =>
            intro _
            exact ⟨s37, GuardedRunsLe.zero _ _ _, hpc37, (hr37 .x5 (by decide)).trans hx5_36,
              by rw [hx6_37, show (1#64).toNat = 1 from rfl],
              fun r hr => (hr37 r hr.2.1).trans ((hr36 r hr.1).trans ((hr35 r).trans ((hr34' r).trans (hreg34 r hr)))),
              MemOnlyIn.of_mem_eq (hm37.trans (hm36.trans (hm35.trans (hm34'.trans hm34)))) _ _,
              by rw [getU_zero, getU_zero, hx6_37, show (1#64).toNat = 1 from rfl]; decide⟩
          | succ k ih =>
            intro hk
            obtain ⟨sk, rk, hpck, hx5k, hck, hregk, hmemk, hsumk⟩ := ih (by omega)
            have hlt : (sk.getReg .x5).toNat < (sk.getReg .x14).toNat := by
              rw [hx5k, hregk .x14 (by decide), hx14_25, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
            obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
              step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpck) hpck hlt
            obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
              step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpct1) hpct1 (by decide)
            obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
              step_add_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpct2) hpct2 (by decide)
            have h7_2 : t2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
              rw [hx7_2, hrt1 .x5, hx5k]; exact slli3_eq_mul8 (by omega)
            have h7_3 : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (quot + 8 * k) := by
              rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x19 (by decide), hrt1 .x19,
                  hregk .x19 (by decide), hx19_25, h7_2, bv64_add]
            obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
              step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpct3) hpct3
                hquot.toRead (by omega) h7_3 (by decide)
            obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ :=
              step_add_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpct4) hpct4 (by decide)
            obtain ⟨t6, rt6, hpct6, hmt6, hx6_6, hrt6⟩ :=
              step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpct5) hpct5 (by decide)
            have h7_6 : t6.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (quot + 8 * k) := by
              rw [hrt6 .x7 (by decide), hrt5 .x7 (by decide), hrt4 .x7 (by decide), h7_3]
            obtain ⟨t7, rt7, hpct7, hwr7, hfr7, hrt7⟩ :=
              step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpct6) hpct6
                hquot (by omega) h7_6
            obtain ⟨t8, rt8, hpct8, hmt8, hx5_8, hrt8⟩ :=
              step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpct7) hpct7
                (by decide)
                ((hrt7 .x5).trans ((hrt6 .x5 (by decide)).trans ((hrt5 .x5 (by decide)).trans
                  ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans
                    ((hrt1 .x5).trans hx5k)))))))
                (by decide)
            obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
              step_j_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpct8) hpct8
                (pcAt_jl myBase (by omega) (by decide) (by decide))
            set w := rdW s25 (quot + 8 * k)
            set c := sk.getReg .x6
            have hw_eq : t4.getReg .x28 = w := by
              rw [hx28_4]; have : rdW t3 (quot + 8 * k) = rdW sk (quot + 8 * k) := by
                unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
              rw [this]; exact hmemk (quot + 8 * k) (by omega) (by omega)
            have hc_4 : t4.getReg .x6 = c := by
              rw [hrt4 .x6 (by decide), hrt3 .x6 (by decide), hrt2 .x6 (by decide), hrt1 .x6]
            have h29_5 : t5.getReg .x29 = w + c := by rw [hx29_5, hw_eq, hc_4]
            have h6_9 : t9.getReg .x6 = (if BitVec.ult (w + c) w then 1#64 else 0#64) := by
              rw [hrt9 .x6, hrt8 .x6 (by decide), hrt7 .x6, hx6_6, h29_5, hrt5 .x28 (by decide), hw_eq]
            have hm_pre : t6.mem = sk.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
            have hm_post : t9.mem = t7.mem := hmt9.trans hmt8
            have hwr_t9 : rdW t9 (quot + 8 * k) = w + c := by
              have : rdW t9 (quot + 8 * k) = rdW t7 (quot + 8 * k) := by unfold rdW MachineState.getMem; rw [hm_post]
              rw [this, hwr7, hrt6 .x29 (by decide), h29_5]
            have hprev : getU t9 quot k = getU sk quot k := getU_congr fun j hj => by
              have : rdW t9 (quot + 8 * j) = rdW t7 (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
              rw [this, hfr7 (quot + 8 * j) (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hm_pre]
            have hwc : (w + c).toNat + (if BitVec.ult (w + c) w then 1#64 else 0#64).toNat * 2 ^ 64 =
                w.toNat + c.toNat := by
              have hwlt := w.isLt
              by_cases hu : BitVec.ult (w + c) w = true
              · simp only [hu, ↓reduceIte, show (1#64).toNat = 1 from rfl]
                have := BitVec.ult_iff_toNat_lt.mp hu; rw [BitVec.toNat_add] at this ⊢; omega
              · have huf := Bool.eq_false_iff.mpr hu
                simp only [huf, Bool.false_eq_true, ↓reduceIte, show (0#64).toNat = 0 from rfl]
                have : w.toNat ≤ (w + c).toNat := Nat.le_of_not_lt fun h => hu (BitVec.ult_iff_toNat_lt.mpr h)
                rw [BitVec.toNat_add] at this ⊢; omega
            have rstep := (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9
            refine ⟨t9, (rk.thenDo (GuardedRunsLe.of_exact rstep)).mono (by omega) (by omega),
              hpct9, (hrt9 .x5).trans hx5_8,
              by rw [h6_9]; split_ifs <;> decide,
              fun r hr => (hrt9 r).trans ((hrt8 r hr.1).trans ((hrt7 r).trans ((hrt6 r hr.2.1).trans
                ((hrt5 r hr.2.2.2.2.1).trans ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.1).trans
                  ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hregk r hr))))))))),
              fun addr ha hd => by
                have : rdW t9 addr = rdW t7 addr := by unfold rdW MachineState.getMem; rw [hm_post]
                rw [this, hfr7 addr ha (by omega)]
                have : rdW t6 addr = rdW sk addr := by unfold rdW MachineState.getMem; rw [hm_pre]
                rw [this]; exact hmemk addr ha (by omega),
              ?_⟩
            rw [getU_succ, getU_succ, hprev, hwr_t9, h6_9,
                show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
            have hmul := congrArg (· * 2 ^ (64 * k)) hwc
            linarith
        obtain ⟨sl, radd, hpcl, hx5l, hcl, hregl, hmeml, hsuml⟩ := hadd1 L le_rfl
        obtain ⟨s46, r46, hpc46, hm46, hr46⟩ :=
          step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpcl) hpcl
            (by rw [hx5l, hregl .x14 (by decide), hx14_25])
            (pcAt_br myBase (by omega) (by decide) (by decide))
        have hq_adj_lt : getU s25 quot L + 1 < 2 ^ (64 * L) := by
          have hlt2 : 2 ^ (64 * L - 1) < 2 ^ (64 * L) := Nat.pow_lt_pow_right (by decide) (by omega)
          have : q_adj = a / d + 1 := by simp only [q_adj, hr0, ↓reduceIte]
          rw [hq25]; omega
        have hc0 : (sl.getReg .x6).toNat = 0 := by
          by_contra hne
          have : 2 ^ (64 * L) ≤ (sl.getReg .x6).toNat * 2 ^ (64 * L) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [hc0, Nat.zero_mul, Nat.add_zero] at hsuml
        have rtot := ((GuardedRunsLe.of_exact ((r35.thenDo r36).thenDo r37)).thenDo radd).thenDo (GuardedRunsLe.of_exact r46)
        refine ⟨s46, rtot.mono (by omega) (by omega), hpc46,
          hmeml.trans (MemOnlyIn.of_mem_eq hm46 _ _),
          fun r hr => (hr46 r).trans (hregl r hr),
          by
            have : getU s46 quot L = getU sl quot L := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm46]
            rw [this, hsuml, hq25]; simp only [q_adj, hr0, ↓reduceIte]⟩
    obtain ⟨s46, rinc, hpc46, hmem46, hreg46, hq46⟩ := hinc
    -- 46..49: in-place biNeg(quot, quot, L) → pc = myBase + 50
    obtain ⟨s47, r47, hpc47, hm47, hx10_47, hr47⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpc46) hpc46 (by decide)
    obtain ⟨s48, r48, hpc48, hm48, hx11_48, hr48⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpc47) hpc47 (by decide)
    obtain ⟨s49, r49, hpc49, hm49, hx12_49, hr49⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpc48) hpc48 (by decide)
    obtain ⟨sn2, rjn2, hpc_n2, hm_n2, hx1_n2, hr_n2⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpc49) hpc49
        (pcAt_jl_abs hjal_neg2.1 hjal_neg2.2) (by decide)
    have hmn2 : sn2.mem = s46.mem := hm_n2.trans (hm49.trans (hm48.trans hm47))
    obtain ⟨se, rneg2, hpce, hreg_e, hmem_e, hmod_neg2⟩ :=
      biNeg_spec hs_neg hquot hquot.toRead (Or.inl rfl) (by omega) (by omega) hpc_n2 hx1_n2
        ((hr_n2 .x10 (by decide)).trans ((hr49 .x10 (by decide)).trans ((hr48 .x10 (by decide)).trans
          (hx10_47.trans ((hreg46 .x19 (by decide)).trans hx19_25)))))
        ((hr_n2 .x11 (by decide)).trans ((hr49 .x11 (by decide)).trans (hx11_48.trans
          ((hr47 .x19 (by decide)).trans ((hreg46 .x19 (by decide)).trans hx19_25)))))
        ((hr_n2 .x12 (by decide)).trans (hx12_49.trans ((hr48 .x14 (by decide)).trans
          ((hr47 .x14 (by decide)).trans ((hreg46 .x14 (by decide)).trans hx14_25)))))
    have hq_sn2 : getU sn2 quot L = q_adj := by
      rw [← hq46]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmn2]
    have hget_se : getS se quot L = getS s0 num L / getS s0 den L := by
      have hneg_res := getS_of_biNeg_pos hL1 (hq_sn2.symm ▸ hq_adj_bounds.1) (hq_sn2.symm ▸ hq_adj_bounds.2) hmod_neg2
      rw [hneg_res, hq_sn2]
      have hed := int_ediv_neg_of_nat_div hnum_neg hden_pos
      have hd_eq : (getS s0 den L).toNat = d := by omega
      simpa only [a, d, q_adj, hd_eq] using hed.symm
    have hscr_se : ∀ k < 5, rdW se (scr + 8 * k) = rdW s10 (scr + 8 * k) := fun k hk => by
      rw [hmem_e (scr + 8 * k) (by omega) (by rcases hdisj_sq with h | h <;> omega)]
      have : rdW sn2 (scr + 8 * k) = rdW s46 (scr + 8 * k) := by unfold rdW MachineState.getMem; rw [hmn2]
      rw [this, hmem46 (scr + 8 * k) (by omega) (by rcases hdisj_sq with h | h <;> omega),
          hmem25 (scr + 8 * k) (by omega) (by rcases hdisj_sq with h | h <;> omega) (by rcases hdisj_sr with h | h <;> omega)]
      have : rdW sd0 (scr + 8 * k) = rdW s20 (scr + 8 * k) := by unfold rdW MachineState.getMem; rw [hmd2]
      rw [this, hmem20 (scr + 8 * k) (by omega) (by omega)]
      unfold rdW MachineState.getMem; rw [hmn0]
    have rneg_pre := (((((((rpro.thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19).thenDo rjn1
    have rmid := (((r21.thenDo r22).thenDo r23).thenDo r24).thenDo rjd2
    have rtail_pre := ((r47.thenDo r48).thenDo r49).thenDo rjn2
    have rtot := ((((((((GuardedRunsLe.of_exact rneg_pre).thenDo rneg1).thenDo
      (GuardedRunsLe.of_exact rmid)).thenDo rdiv2).thenDo
      (GuardedRunsLe.of_exact (r26.thenDo r27))).thenDo rscan).thenDo
      (GuardedRunsLe.of_exact r34)).thenDo rinc).thenDo
      ((GuardedRunsLe.of_exact rtail_pre).thenDo rneg2)
    exact hepi se _ rtot (by omega) hpce
      ((hreg_e .x18 (by decide)).trans ((hr_n2 .x18 (by decide)).trans ((hr49 .x18 (by decide)).trans
        ((hr48 .x18 (by decide)).trans ((hr47 .x18 (by decide)).trans ((hreg46 .x18 (by decide)).trans hx18_25))))))
      (by simpa only [Nat.mul_zero] using (hscr_se 0 (by decide)).trans hmem10_save.1)
      (by simpa only [Nat.mul_one] using (hscr_se 1 (by decide)).trans hmem10_save.2.1)
      (by simpa only using (hscr_se 2 (by decide)).trans hmem10_save.2.2.1)
      (by simpa only using (hscr_se 3 (by decide)).trans hmem10_save.2.2.2.1)
      (by simpa only using (hscr_se 4 (by decide)).trans hmem10_save.2.2.2.2)
      (fun r hcs h1 h18 h19 h20 h21 =>
        (hreg_e r (isCalleeSaved_isNotTemp hcs)).trans ((hr_n2 r h1).trans
          ((hr49 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            ((hr48 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
              ((hr47 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
                ((hreg46 r (isCalleeSaved_isNotTemp hcs)).trans (hreg25_cs r hcs h1 h18 h19 h20 h21)))))))
      (fun a ha hq hr hs => by
        rw [hmem_e a ha (by omega)]
        have : rdW sn2 a = rdW s46 a := by unfold rdW MachineState.getMem; rw [hmn2]
        rw [this, hmem46 a ha (by omega), hmem25 a ha hq hr]
        have : rdW sd0 a = rdW s20 a := by unfold rdW MachineState.getMem; rw [hmd2]
        rw [this, hmem20 a ha (by omega)]
        have : rdW sn0 a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmn0]
        rw [this]; exact hmem10_oth a ha (by omega))
      hget_se

end Submission.Step0
