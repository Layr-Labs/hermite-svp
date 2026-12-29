import Submission.Step0.FPArith65
import Submission.Step0.GenFPGramShift

/-!
# Verified Relocatable Fixed-Point `log2Fp32` & `exp2Frac32` (`Step0Log2`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`,
zero hardcoded PCs, zero `.rodata`, zero bare `by simp`:
1. **`biLog2FpCode`** (`46` instrs, pure leaf, ZERO memory writes, preserves ALL `IsCalleeSaved`):
   Computes exact `x10 = BitVec.ofNat 64 (log2Fp32 (getU s0 ptr L))` for any `1 ≤ L ≤ 16` and
   `0 < getU s0 ptr L`, in `≤ 6 * L + 740` cycles!
2. **`biExp2Frac32Code`** (`44` instrs, calls `B.bIsqrt`, preserves ALL `IsCalleeSaved`):
   Computes exact `x10 = BitVec.ofNat 64 (exp2Frac32 F)` for any `F < 2^32`, in `≤ 200000` cycles!
-/

set_option autoImplicit false

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

theorem log2_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem log2_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

-- =====================================================================
-- Section 1: Pure Bit-Vector & Arithmetic Helpers for `log2Fp32` / `exp2Frac32`
-- =====================================================================

private theorem nat_log2_eq_of_bounds {x e : Nat} (hlo : 2 ^ e ≤ x) (hhi : x < 2 ^ (e + 1)) :
    Nat.log2 x = e := by
  have h1 : e ≤ Nat.log2 x := (Nat.le_log2 (by omega)).mpr hlo
  have h2 : Nat.log2 x < e + 1 := (Nat.log2_lt (by omega)).mpr hhi
  omega

private theorem getU_top_nonzero_exists {s : State} {ptr L : Nat} (hpos : 0 < getU s ptr L) :
    ∃ idx < L, rdW s (ptr + 8 * idx) ≠ 0#64 ∧
      ∀ j, idx < j → j < L → rdW s (ptr + 8 * j) = 0#64 := by
  induction L with
  | zero => rw [getU_zero] at hpos; omega
  | succ k ih =>
    by_cases htop : rdW s (ptr + 8 * k) = 0#64
    · have hlt : 0 < getU s ptr k := by
        rw [getU_succ, htop, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hpos
        exact hpos
      obtain ⟨idx, hidx, hnz, hall⟩ := ih hlt
      refine ⟨idx, by omega, hnz, fun j hj1 hj2 => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact htop
      · exact hall j hj1 (by omega)
    · exact ⟨k, by omega, htop, fun j hj1 hj2 => by omega⟩

private theorem getU_eq_prefix_of_hi_zero {s : State} {ptr idx L : Nat} (hidx : idx < L)
    (hhi : ∀ j, idx < j → j < L → rdW s (ptr + 8 * j) = 0#64) :
    getU s ptr L = getU s ptr (idx + 1) := by
  have hsp := getU_split_at s ptr L (idx + 1) (by omega)
  have hz : getU s (ptr + 8 * (idx + 1)) (L - (idx + 1)) = 0 :=
    (getU_eq_zero_iff _ _ _).mpr fun j hj => by
      rw [show ptr + 8 * (idx + 1) + 8 * j = ptr + 8 * (idx + 1 + j) by omega]
      exact hhi (idx + 1 + j) (by omega) (by omega)
  rw [hsp, hz, Nat.zero_mul, Nat.add_zero]

private theorem log2_getU_eq {s : State} {ptr idx L : Nat} (hidx : idx < L)
    (hnz : rdW s (ptr + 8 * idx) ≠ 0#64)
    (hhi : ∀ j, idx < j → j < L → rdW s (ptr + 8 * j) = 0#64) :
    Nat.log2 (getU s ptr L) = 64 * idx + Nat.log2 (rdW s (ptr + 8 * idx)).toNat := by
  set w := (rdW s (ptr + 8 * idx)).toNat
  have hw_pos : 0 < w := by
    by_contra h0; apply hnz; apply BitVec.eq_of_toNat_eq
    rw [show (0#64).toNat = 0 from rfl]; omega
  set b := Nat.log2 w
  have hb_lo : 2 ^ b ≤ w := Nat.log2_self_le (by omega)
  have hb_hi : w < 2 ^ (b + 1) := Nat.lt_log2_self
  have hpref : getU s ptr L = getU s ptr idx + w * 2 ^ (64 * idx) := by
    rw [getU_eq_prefix_of_hi_zero hidx hhi, getU_succ]
  have hlo_lt : getU s ptr idx < 2 ^ (64 * idx) := getU_lt s ptr idx
  refine nat_log2_eq_of_bounds ?_ ?_
  · rw [hpref, Nat.pow_add, Nat.mul_comm]
    have hmul : 2 ^ b * 2 ^ (64 * idx) ≤ w * 2 ^ (64 * idx) := Nat.mul_le_mul_right _ hb_lo
    omega
  · rw [hpref, show 64 * idx + b + 1 = 64 * idx + (b + 1) by omega, Nat.pow_add, Nat.mul_comm]
    have hw1 : w + 1 ≤ 2 ^ (b + 1) := by omega
    have hmul : (w + 1) * 2 ^ (64 * idx) ≤ 2 ^ (b + 1) * 2 ^ (64 * idx) := Nat.mul_le_mul_right _ hw1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_comm (2 ^ (64 * idx)) w, Nat.mul_comm (2 ^ (64 * idx)) (2 ^ (b + 1))]
    omega

private theorem log2_word_le63 (w : BitVec 64) : Nat.log2 w.toNat ≤ 63 := by
  by_cases h0 : w.toNat = 0
  · rw [h0]; decide
  · have hlt : Nat.log2 w.toNat < 64 := (Nat.log2_lt h0).mpr w.isLt
    omega

theorem rv64_mulhu_toNat (a b : BitVec 64) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  have hcomb := rv64_mul_mulhu_combine a b
  have hlo : (a * b).toNat < 2 ^ 64 := (a * b).isLt
  omega

theorem mul_lo_hi_div63 (a b : BitVec 64) :
    (a.toNat * b.toNat) / 2 ^ 63 =
      2 * (rv64_mulhu a b).toNat + ((a * b) >>> (63 : BitVec 6).toNat).toNat := by
  have hhi := rv64_mulhu_toNat a b
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul a b
  have hshr : ((a * b) >>> (63 : BitVec 6).toNat).toNat = ((a.toNat * b.toNat) % 2 ^ 64) / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, hlo, show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
  rw [hhi, hshr]
  set P := a.toNat * b.toNat
  have hdm : P = 2 ^ 64 * (P / 2 ^ 64) + P % 2 ^ 64 := (Nat.div_add_mod P (2 ^ 64)).symm
  have h64 : (2 ^ 64 : Nat) = 2 ^ 63 * 2 := Nat.pow_succ 2 63
  conv_lhs => rw [hdm, h64, Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), ← h64]

private theorem hi_toInt_lt_zero_iff (hi : BitVec 64) :
    hi.toInt < (0#64).toInt ↔ 2 ^ 63 ≤ hi.toNat := by
  rw [show (0#64).toInt = 0 from rfl, BitVec.toInt_eq_toNat_cond]
  have hlt := hi.isLt
  split_ifs with h
  · constructor <;> intro <;> omega
  · constructor <;> intro <;> omega

private theorem bv64_sll_toNat_eq {w : BitVec 64} {sh : Nat} (hsh : sh < 64)
    (hlt : w.toNat * 2 ^ sh < 2 ^ 64) :
    (w <<< ((BitVec.ofNat 64 sh).toNat % 64)).toNat = w.toNat * 2 ^ sh := by
  have hm : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
    rw [bv64_toNat_eq (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh]
  rw [hm, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

private theorem bv64_sll_nat {a : Nat} {sh : BitVec 6} (hlt : a * 2 ^ sh.toNat < 2 ^ 64) :
    BitVec.ofNat 64 a <<< sh.toNat = BitVec.ofNat 64 (a * 2 ^ sh.toNat) := by
  have ha : a < 2 ^ 64 := by
    have hp : 1 ≤ 2 ^ sh.toNat := Nat.one_le_pow sh.toNat 2 (by decide)
    have : a * 1 ≤ a * 2 ^ sh.toNat := Nat.mul_le_mul_left a hp
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq ha, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt, bv64_toNat_eq hlt]

theorem bv64_srl_toNat_eq (w : BitVec 64) {sh : Nat} (hsh : sh < 64) :
    (w >>> ((BitVec.ofNat 64 sh).toNat % 64)).toNat = w.toNat / 2 ^ sh := by
  have hm : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
    rw [bv64_toNat_eq (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh]
  rw [hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

-- =====================================================================
-- Section 2: Relocatable `biLog2FpCode` (46 instrs, pure leaf)
-- =====================================================================

/-- Relocatable 46-instruction pure-leaf fixed-point `log2Fp32` on an `L`-limb unsigned integer
(`1 ≤ L ≤ 16`, `0 < getU s0 ptr L`). Zero memory writes, preserves ALL `IsCalleeSaved`!
Args: `x10 = ptr`, `x11 = L`, `ra = pcAt ret`. Output: `x10 = BitVec.ofNat 64 (log2Fp32 (getU s0 ptr L))`. -/
def biLog2FpCode : List Instruction :=
  -- Phase 1: Find highest nonzero limb `idx` (x12) and value `w` (x11) (0..6)
  [ .base (.ADDI .x12 .x11 (BitVec.ofInt 12 (-1)))   -- 0:  idx = L - 1
  , .base (.SLLI .x5  .x12 (3 : BitVec 6))           -- 1:  8 * idx
  , .base (.ADD  .x5  .x10 .x5)                      -- 2:  ptr + 8 * idx
  , .base (.LD   .x11 .x5  (0 : BitVec 12))          -- 3:  w = *(ptr + 8*idx)
  , .base (.BNE  .x11 .x0  (relBranchOff 4 7))       -- 4:  if w != 0 goto 7
  , .base (.ADDI .x12 .x12 (BitVec.ofInt 12 (-1)))   -- 5:  idx -= 1
  , .base (.JAL  .x0  (relJalOff 6 1))               -- 6:  goto 1
  -- Phase 2: Find MSB bit `b` (x13) of `w` (`2^b ≤ w < 2^(b+1)`) (7..13)
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))          -- 7:  b = 0
  , .base (.ADDI .x5  .x11 (0 : BitVec 12))          -- 8:  tmp = w
  , .base (.SRLI .x6  .x5  (1 : BitVec 6))           -- 9:  next = tmp >>> 1
  , .base (.BEQ  .x6  .x0  (relBranchOff 10 14))     -- 10: if next == 0 goto 14
  , .base (.ADDI .x5  .x6  (0 : BitVec 12))          -- 11: tmp = next
  , .base (.ADDI .x13 .x13 (1 : BitVec 12))          -- 12: b += 1
  , .base (.JAL  .x0  (relJalOff 13 9))              -- 13: goto 9
  -- Phase 3: Compute normalized mantissa `m0` (x14 ∈ [2^63, 2^64)) (14..26)
  , .base (.ADDI .x5  .x0  (63 : BitVec 12))         -- 14: 63
  , .base (.SUB  .x5  .x5  .x13)                     -- 15: sh = 63 - b
  , .base (.ADDI .x14 .x11 (0 : BitVec 12))          -- 16: m0 = w
  , .base (.BEQ  .x5  .x0  (relBranchOff 17 27))     -- 17: if sh == 0 goto 27
  , .base (.SLL  .x14 .x11 .x5)                      -- 18: m0 = w << sh
  , .base (.BEQ  .x12 .x0  (relBranchOff 19 27))     -- 19: if idx == 0 goto 27
  , .base (.ADDI .x6  .x12 (BitVec.ofInt 12 (-1)))   -- 20: idx - 1
  , .base (.SLLI .x6  .x6  (3 : BitVec 6))           -- 21: 8 * (idx - 1)
  , .base (.ADD  .x6  .x10 .x6)                      -- 22: ptr + 8 * (idx - 1)
  , .base (.LD   .x7  .x6  (0 : BitVec 12))          -- 23: w_prev = *(ptr + 8*(idx-1))
  , .base (.ADDI .x6  .x13 (1 : BitVec 12))          -- 24: b + 1
  , .base (.SRL  .x7  .x7  .x6)                      -- 25: lo = w_prev >>> (b + 1)
  , .base (.ADD  .x14 .x14 .x7)                      -- 26: m0 = (w << sh) + (w_prev >>> (b + 1))
  -- Phase 4: `e = 64 * idx + b` (x13) & 32-step repeated squaring (27..42)
  , .base (.SLLI .x5  .x12 (6 : BitVec 6))           -- 27: 64 * idx
  , .base (.ADD  .x13 .x13 .x5)                      -- 28: e = 64 * idx + b
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))          -- 29: acc = 0
  , .base (.ADDI .x12 .x0  (32 : BitVec 12))         -- 30: rem = 32
  , .base (.MULHU .x5 .x14 .x14)                     -- 31: hi = (m * m) >>> 64 (2 cyc)
  , .base (.SLLI .x15 .x15 (1 : BitVec 6))           -- 32: acc <<= 1
  , .base (.BLT  .x5  .x0  (relBranchOff 33 39))     -- 33: if hi >= 2^63 (sq >= 2^64) goto 39
  , .base (.MUL  .x6  .x14 .x14)                     -- 34: lo = (m * m) mod 2^64 (2 cyc)
  , .base (.SLLI .x14 .x5  (1 : BitVec 6))           -- 35: 2 * hi
  , .base (.SRLI .x6  .x6  (63 : BitVec 6))          -- 36: lo >>> 63
  , .base (.ADD  .x14 .x14 .x6)                      -- 37: m = 2*hi + (lo >>> 63) = sq
  , .base (.JAL  .x0  (relJalOff 38 41))             -- 38: goto 41
  , .base (.ADDI .x14 .x5  (0 : BitVec 12))          -- 39: m = hi = sq / 2
  , .base (.ADDI .x15 .x15 (1 : BitVec 12))          -- 40: acc += 1
  , .base (.ADDI .x12 .x12 (BitVec.ofInt 12 (-1)))   -- 41: rem -= 1
  , .base (.BNE  .x12 .x0  (relBranchOff 42 31))     -- 42: if rem != 0 goto 31
  -- Phase 5: Combine `(e << 32) + acc` and return (43..45)
  , .base (.SLLI .x10 .x13 (32 : BitVec 6))          -- 43: e << 32
  , .base (.ADD  .x10 .x10 .x15)                     -- 44: (e << 32) + acc
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 45: ret
  ]

theorem biLog2FpCode_length : biLog2FpCode.length = 46 := rfl

theorem biLog2FpCode_encodable : biLog2FpCode.all isEncodable = true := by decide

private def IsLog2Kept (r : Reg) : Prop :=
  IsCalleeSaved r ∨ r = .x1

private theorem isLog2Kept_ne (r : Reg) (h : IsLog2Kept r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
  rcases h with hcs | rfl
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide

/-- Phase 1 (0..6): scan down from `L - 1` to the unique highest nonzero limb `idx`. -/
private theorem log2Fp_phase1 {regions : MemoryRegions} {image : Image}
    {base ptr L idx : Nat} {s0 : State}
    (hslice : SliceAt image base biLog2FpCode)
    (hbuf : BufOk regions image ptr L false)
    (hL1 : 1 ≤ L) (hL16 : L ≤ 16) (hidx : idx < L)
    (hnz : rdW s0 (ptr + 8 * idx) ≠ 0#64)
    (hhi : ∀ j, idx < j → j < L → rdW s0 (ptr + 8 * j) = 0#64)
    (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 ptr)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 (6 * (L - idx)) (6 * (L - idx)) ∧
      s1.pc = pcAt (base + 7) ∧ s1.mem = s0.mem ∧
      s1.getReg .x10 = BitVec.ofNat 64 ptr ∧
      s1.getReg .x11 = rdW s0 (ptr + 8 * idx) ∧
      s1.getReg .x12 = BitVec.ofNat 64 idx ∧
      (∀ r, IsLog2Kept r → s1.getReg r = s0.getReg r) := by
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨t0, r0, hpct0, hmt0, hx12_0, hrt0⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  have h12_0 : t0.getReg .x12 = BitVec.ofNat 64 (L - 1) := by
    rw [hx12_0, hx11, bv64_sub_one hL1 (by omega)]
  have hloop : ∀ d, idx + d < L → ∀ st,
      st.pc = pcAt (base + 1) → st.mem = s0.mem →
      st.getReg .x10 = BitVec.ofNat 64 ptr →
      st.getReg .x12 = BitVec.ofNat 64 (idx + d) →
      (∀ r, IsLog2Kept r → st.getReg r = s0.getReg r) →
      ∃ sf, GuardedRunsLe regions image st sf (6 * d + 4) (6 * d + 4) ∧
        sf.pc = pcAt (base + 7) ∧ sf.mem = s0.mem ∧
        sf.getReg .x10 = BitVec.ofNat 64 ptr ∧
        sf.getReg .x11 = rdW s0 (ptr + 8 * idx) ∧
        sf.getReg .x12 = BitVec.ofNat 64 idx ∧
        (∀ r, IsLog2Kept r → sf.getReg r = s0.getReg r) := by
    intro d
    induction d with
    | zero =>
      intro hd st hpcs hms hx10s hx12s hregs
      obtain ⟨a1, ra1, hpca1, hma1, hx5_1, hra1⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcs) hpcs (by decide)
      obtain ⟨a2, ra2, hpca2, hma2, hx5_2, hra2⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpca1) hpca1 (by decide)
      have h5_1 : a1.getReg .x5 = BitVec.ofNat 64 (8 * idx) := by
        rw [hx5_1, hx12s, Nat.add_zero]; exact slli3_eq_mul8 (by omega)
      have h5_2 : a2.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * idx) := by
        rw [sext12_zero, BitVec.add_zero, hx5_2, hra1 .x10 (by decide), hx10s, h5_1, bv64_add]
      obtain ⟨a3, ra3, hpca3, hma3, hx11_3, hra3⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpca2) hpca2
          hbuf hidx h5_2 (by decide)
      have h11_3 : a3.getReg .x11 = rdW s0 (ptr + 8 * idx) := by
        rw [hx11_3]; unfold rdW MachineState.getMem; rw [hma2, hma1, hms]
      obtain ⟨sf, ra4, hpcf, hmf, hrf⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpca3) hpca3
          (by rw [h11_3, getReg_x0]; exact hnz) (log2_pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨sf, (GuardedRunsLe.of_exact (((ra1.thenDo ra2).thenDo ra3).thenDo ra4)).mono (by omega) (by omega),
        hpcf, hmf.trans (hma3.trans (hma2.trans (hma1.trans hms))),
        (hrf .x10).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans ((hra1 .x10 (by decide)).trans hx10s))),
        (hrf .x11).trans h11_3,
        by rw [hrf .x12, hra3 .x12 (by decide), hra2 .x12 (by decide), hra1 .x12 (by decide), hx12s, Nat.add_zero],
        fun r hr => (hrf r).trans ((hra3 r (isLog2Kept_ne r hr).2.2.2.2.1).trans
          ((hra2 r (isLog2Kept_ne r hr).1).trans ((hra1 r (isLog2Kept_ne r hr).1).trans (hregs r hr))))⟩
    | succ d ih =>
      intro hd st hpcs hms hx10s hx12s hregs
      obtain ⟨a1, ra1, hpca1, hma1, hx5_1, hra1⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcs) hpcs (by decide)
      obtain ⟨a2, ra2, hpca2, hma2, hx5_2, hra2⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpca1) hpca1 (by decide)
      have h5_1 : a1.getReg .x5 = BitVec.ofNat 64 (8 * (idx + (d + 1))) := by
        rw [hx5_1, hx12s]; exact slli3_eq_mul8 (by omega)
      have h5_2 : a2.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * (idx + (d + 1))) := by
        rw [sext12_zero, BitVec.add_zero, hx5_2, hra1 .x10 (by decide), hx10s, h5_1, bv64_add]
      obtain ⟨a3, ra3, hpca3, hma3, hx11_3, hra3⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpca2) hpca2
          hbuf hd h5_2 (by decide)
      have h11_3 : a3.getReg .x11 = 0#64 := by
        rw [hx11_3]; unfold rdW MachineState.getMem; rw [hma2, hma1, hms]
        exact hhi (idx + (d + 1)) (by omega) hd
      obtain ⟨a4, ra4, hpca4, hma4, hra4⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpca3) hpca3
          (by rw [h11_3, getReg_x0])
      obtain ⟨a5, ra5, hpca5, hma5, hx12_5, hra5⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpca4) hpca4 (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hra6⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpca5) hpca5
          (log2_pcAt_jl base (by omega) (by decide) (by decide))
      have h12_6 : a6.getReg .x12 = BitVec.ofNat 64 (idx + d) := by
        rw [hra6 .x12, hx12_5, hra4 .x12, hra3 .x12 (by decide), hra2 .x12 (by decide),
            hra1 .x12 (by decide), hx12s, bv64_sub_one (by omega) (by omega),
            show idx + (d + 1) - 1 = idx + d by omega]
      obtain ⟨sf, rrest, hpcf, hmf, hx10f, hx11f, hx12f, hregf⟩ := ih (by omega) a6 hpca6
        (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hms))))))
        ((hra6 .x10).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10).trans
          ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans ((hra1 .x10 (by decide)).trans hx10s))))))
        h12_6
        (fun r hr => (hra6 r).trans ((hra5 r (isLog2Kept_ne r hr).2.2.2.2.2.1).trans ((hra4 r).trans
          ((hra3 r (isLog2Kept_ne r hr).2.2.2.2.1).trans ((hra2 r (isLog2Kept_ne r hr).1).trans
            ((hra1 r (isLog2Kept_ne r hr).1).trans (hregs r hr)))))))
      have rstep := ((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6
      exact ⟨sf, ((GuardedRunsLe.of_exact rstep).thenDo rrest).mono (by omega) (by omega),
        hpcf, hmf, hx10f, hx11f, hx12f, hregf⟩
  obtain ⟨sf, rloop, hpcf, hmf, hx10f, hx11f, hx12f, hregf⟩ :=
    hloop (L - 1 - idx) (by omega) t0 hpct0 hmt0
      ((hrt0 .x10 (by decide)).trans hx10)
      (by rw [h12_0, show idx + (L - 1 - idx) = L - 1 by omega])
      (fun r hr => hrt0 r (isLog2Kept_ne r hr).2.2.2.2.2.1)
  exact ⟨sf, ((GuardedRunsLe.of_exact r0).thenDo rloop).mono (by omega) (by omega),
    hpcf, hmf, hx10f, hx11f, hx12f, hregf⟩

/-- Phase 2 (7..13): compute `b = Nat.log2 w.toNat ∈ [0, 63]`. -/
private theorem log2Fp_phase2 {regions : MemoryRegions} {image : Image}
    {base : Nat} {s0 : State} {w : BitVec 64}
    (hslice : SliceAt image base biLog2FpCode) (hw : w ≠ 0#64)
    (hpc : s0.pc = pcAt (base + 7))
    (hx11 : s0.getReg .x11 = w) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 324 324 ∧
      s1.pc = pcAt (base + 14) ∧ s1.mem = s0.mem ∧
      s1.getReg .x10 = s0.getReg .x10 ∧
      s1.getReg .x11 = w ∧
      s1.getReg .x12 = s0.getReg .x12 ∧
      s1.getReg .x13 = BitVec.ofNat 64 (Nat.log2 w.toNat) ∧
      (∀ r, IsLog2Kept r → s1.getReg r = s0.getReg r) := by
  obtain ⟨t1, r1, hpct1, hmt1, hx13_1, hrt1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpct2, hmt2, hx5_2, hrt2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct1) hpct1 (by decide)
  have hw_pos : 0 < w.toNat := by
    by_contra h0; apply hw; apply BitVec.eq_of_toNat_eq
    rw [show (0#64).toNat = 0 from rfl]; omega
  have hloop : ∀ d (b : Nat) (tmp : BitVec 64) (st : State),
      Nat.log2 tmp.toNat = d → 0 < tmp.toNat → b + d ≤ 63 →
      st.pc = pcAt (base + 9) → st.mem = s0.mem →
      st.getReg .x5 = tmp → st.getReg .x13 = BitVec.ofNat 64 b →
      st.getReg .x10 = s0.getReg .x10 → st.getReg .x11 = w → st.getReg .x12 = s0.getReg .x12 →
      (∀ r, IsLog2Kept r → st.getReg r = s0.getReg r) →
      ∃ sf, GuardedRunsLe regions image st sf (5 * d + 2) (5 * d + 2) ∧
        sf.pc = pcAt (base + 14) ∧ sf.mem = s0.mem ∧
        sf.getReg .x10 = s0.getReg .x10 ∧ sf.getReg .x11 = w ∧ sf.getReg .x12 = s0.getReg .x12 ∧
        sf.getReg .x13 = BitVec.ofNat 64 (b + d) ∧
        (∀ r, IsLog2Kept r → sf.getReg r = s0.getReg r) := by
    intro d
    induction d with
    | zero =>
      intro b tmp st hlog hpos hbd hpcs hms hx5s hx13s hx10s hx11s hx12s hregs
      obtain ⟨a1, ra1, hpca1, hma1, hx6_1, hra1⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcs) hpcs (by decide)
      have hshr0 : a1.getReg .x6 = 0#64 := by
        rw [hx6_1, hx5s]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 from rfl,
            Nat.shiftRight_eq_div_pow, show (2 ^ 1 : Nat) = 2 from rfl, show (0#64).toNat = 0 from rfl]
        have hlt2 : tmp.toNat < 2 := by
          have := @Nat.lt_log2_self tmp.toNat; rw [hlog] at this; exact this
        omega
      obtain ⟨sf, ra2, hpcf, hmf, hrf⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpca1) hpca1
          (by rw [hshr0, getReg_x0]) (log2_pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨sf, (GuardedRunsLe.of_exact (ra1.thenDo ra2)).mono (by omega) (by omega),
        hpcf, hmf.trans (hma1.trans hms),
        (hrf .x10).trans ((hra1 .x10 (by decide)).trans hx10s),
        (hrf .x11).trans ((hra1 .x11 (by decide)).trans hx11s),
        (hrf .x12).trans ((hra1 .x12 (by decide)).trans hx12s),
        by rw [hrf .x13, hra1 .x13 (by decide), hx13s, Nat.add_zero],
        fun r hr => (hrf r).trans ((hra1 r (isLog2Kept_ne r hr).2.1).trans (hregs r hr))⟩
    | succ d ih =>
      intro b tmp st hlog hpos hbd hpcs hms hx5s hx13s hx10s hx11s hx12s hregs
      obtain ⟨a1, ra1, hpca1, hma1, hx6_1, hra1⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcs) hpcs (by decide)
      set next := tmp >>> (1 : BitVec 6).toNat
      have hnext_val : next.toNat = tmp.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
      have hge2 : 2 ≤ tmp.toNat := by
        have h1 : 2 ^ (d + 1) ≤ tmp.toNat := by rw [← hlog]; exact Nat.log2_self_le (by omega)
        have h2 : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hnext_pos : 0 < next.toNat := by omega
      have hnext_nz : a1.getReg .x6 ≠ a1.getReg .x0 := by
        rw [hx6_1, hx5s, getReg_x0]; intro h
        have h1 : next.toNat = (0#64).toNat := congrArg BitVec.toNat h
        rw [hnext_val, show (0#64).toNat = 0 from rfl] at h1; omega
      have hnext_log : Nat.log2 next.toNat = d := by
        rw [hnext_val]
        have hlo : 2 ^ (d + 1) ≤ tmp.toNat := by rw [← hlog]; exact Nat.log2_self_le (by omega)
        have hhi : tmp.toNat < 2 ^ (d + 2) := by
          have h := Nat.lt_log2_self (n := tmp.toNat)
          rw [hlog] at h; exact h
        refine nat_log2_eq_of_bounds ?_ ?_
        · rw [Nat.pow_succ] at hlo; exact (Nat.le_div_iff_mul_le (by decide)).mpr hlo
        · rw [Nat.pow_succ] at hhi; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hhi
      obtain ⟨a2, ra2, hpca2, hma2, hra2⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpca1) hpca1 hnext_nz
      obtain ⟨a3, ra3, hpca3, hma3, hx5_3, hra3⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpca2) hpca2 (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx13_4, hra4⟩ :=
        step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 12) (by decide) hpca3) hpca3
          (by decide) ((hra3 .x13 (by decide)).trans ((hra2 .x13).trans ((hra1 .x13 (by decide)).trans hx13s)))
          (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hra5⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpca4) hpca4
          (log2_pcAt_jl base (by omega) (by decide) (by decide))
      obtain ⟨sf, rrest, hpcf, hmf, hx10f, hx11f, hx12f, hx13f, hregf⟩ :=
        ih (b + 1) next a5 hnext_log hnext_pos (by omega) hpca5
          (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hms)))))
          ((hra5 .x5).trans ((hra4 .x5 (by decide)).trans (hx5_3.trans ((hra2 .x6).trans (hx6_1.trans (by rw [hx5s]))))))
          ((hra5 .x13).trans hx13_4)
          ((hra5 .x10).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans
            ((hra2 .x10).trans ((hra1 .x10 (by decide)).trans hx10s)))))
          ((hra5 .x11).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans
            ((hra2 .x11).trans ((hra1 .x11 (by decide)).trans hx11s)))))
          ((hra5 .x12).trans ((hra4 .x12 (by decide)).trans ((hra3 .x12 (by decide)).trans
            ((hra2 .x12).trans ((hra1 .x12 (by decide)).trans hx12s)))))
          (fun r hr => (hra5 r).trans ((hra4 r (isLog2Kept_ne r hr).2.2.2.2.2.2.1).trans
            ((hra3 r (isLog2Kept_ne r hr).1).trans ((hra2 r).trans
              ((hra1 r (isLog2Kept_ne r hr).2.1).trans (hregs r hr))))))
      have rstep := (((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5
      exact ⟨sf, ((GuardedRunsLe.of_exact rstep).thenDo rrest).mono (by omega) (by omega),
        hpcf, hmf, hx10f, hx11f, hx12f, by rw [hx13f, show b + 1 + d = b + (d + 1) by omega], hregf⟩
  have hb63 := log2_word_le63 w
  obtain ⟨sf, rloop, hpcf, hmf, hx10f, hx11f, hx12f, hx13f, hregf⟩ :=
    hloop (Nat.log2 w.toNat) 0 w t2 rfl hw_pos (by omega) hpct2 (hmt2.trans hmt1)
      (hx5_2.trans ((hrt1 .x11 (by decide)).trans hx11))
      ((hrt2 .x13 (by decide)).trans (hx13_1.trans sext12_zero))
      ((hrt2 .x10 (by decide)).trans (hrt1 .x10 (by decide)))
      ((hrt2 .x11 (by decide)).trans ((hrt1 .x11 (by decide)).trans hx11))
      ((hrt2 .x12 (by decide)).trans (hrt1 .x12 (by decide)))
      (fun r hr => (hrt2 r (isLog2Kept_ne r hr).1).trans (hrt1 r (isLog2Kept_ne r hr).2.2.2.2.2.2.1))
  exact ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).mono (by omega) (by omega),
    hpcf, hmf, hx10f, hx11f, hx12f, by simpa only [Nat.zero_add] using hx13f, hregf⟩

/-- Phase 3 (14..26): normalize 64-bit mantissa `m0` matching `log2Fp32`. -/
private theorem log2Fp_phase3 {regions : MemoryRegions} {image : Image}
    {base ptr L idx : Nat} {s0 : State}
    (hslice : SliceAt image base biLog2FpCode)
    (hbuf : BufOk regions image ptr L false)
    (hidx : idx < L)
    (hnz : rdW s0 (ptr + 8 * idx) ≠ 0#64)
    (hhi : ∀ j, idx < j → j < L → rdW s0 (ptr + 8 * j) = 0#64)
    (hpc : s0.pc = pcAt (base + 14))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 ptr)
    (hx11 : s0.getReg .x11 = rdW s0 (ptr + 8 * idx))
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 idx)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 (Nat.log2 (rdW s0 (ptr + 8 * idx)).toNat)) :
    let x := getU s0 ptr L
    let e := Nat.log2 x
    let m0 := if 63 ≤ e then x / 2 ^ (e - 63) else x * 2 ^ (63 - e)
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 13 13 ∧
      s1.pc = pcAt (base + 27) ∧ s1.mem = s0.mem ∧
      s1.getReg .x12 = BitVec.ofNat 64 idx ∧
      s1.getReg .x13 = BitVec.ofNat 64 (Nat.log2 (rdW s0 (ptr + 8 * idx)).toNat) ∧
      s1.getReg .x14 = BitVec.ofNat 64 m0 ∧
      (∀ r, IsLog2Kept r → s1.getReg r = s0.getReg r) := by
  dsimp only
  set w := rdW s0 (ptr + 8 * idx)
  set b := Nat.log2 w.toNat
  have hb63 : b ≤ 63 := log2_word_le63 w
  have hw_lt : w.toNat < 2 ^ (b + 1) := Nat.lt_log2_self
  have he_eq : Nat.log2 (getU s0 ptr L) = 64 * idx + b := log2_getU_eq hidx hnz hhi
  have hpref : getU s0 ptr L = getU s0 ptr idx + w.toNat * 2 ^ (64 * idx) := by
    rw [getU_eq_prefix_of_hi_zero hidx hhi, getU_succ]
  obtain ⟨t1, r1, hpct1, hmt1, hx5_1, hrt1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpct2, hmt2, hx5_2, hrt2⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, r3, hpct3, hmt3, hx14_3, hrt3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct2) hpct2 (by decide)
  have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 (63 - b) := by
    rw [hx5_2, hx5_1, show signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 by decide,
        hrt1 .x13 (by decide), hx13]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv64_toNat_eq (by omega : b < 2 ^ 64), bv64_toNat_eq (by decide : 63 < 2 ^ 64),
        bv64_toNat_eq (by omega : 63 - b < 2 ^ 64)]
    omega
  have h14_3 : t3.getReg .x14 = w := by
    rw [hx14_3, hrt2 .x11 (by decide), hrt1 .x11 (by decide), hx11]
  have h5_3 : t3.getReg .x5 = BitVec.ofNat 64 (63 - b) := (hrt3 .x5 (by decide)).trans h5_2
  have h12_3 : t3.getReg .x12 = BitVec.ofNat 64 idx :=
    (hrt3 .x12 (by decide)).trans ((hrt2 .x12 (by decide)).trans ((hrt1 .x12 (by decide)).trans hx12))
  have h13_3 : t3.getReg .x13 = BitVec.ofNat 64 b :=
    (hrt3 .x13 (by decide)).trans ((hrt2 .x13 (by decide)).trans ((hrt1 .x13 (by decide)).trans hx13))
  have h10_3 : t3.getReg .x10 = BitVec.ofNat 64 ptr :=
    (hrt3 .x10 (by decide)).trans ((hrt2 .x10 (by decide)).trans ((hrt1 .x10 (by decide)).trans hx10))
  have h11_3 : t3.getReg .x11 = w :=
    (hrt3 .x11 (by decide)).trans ((hrt2 .x11 (by decide)).trans ((hrt1 .x11 (by decide)).trans hx11))
  have hm3 : t3.mem = s0.mem := hmt3.trans (hmt2.trans hmt1)
  have hreg3 : ∀ r, IsLog2Kept r → t3.getReg r = s0.getReg r := fun r hr =>
    (hrt3 r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.1).trans
      ((hrt2 r (isLog2Kept_ne r hr).1).trans (hrt1 r (isLog2Kept_ne r hr).1))
  have r123 := (r1.thenDo r2).thenDo r3
  by_cases hb : b = 63
  · have h5z : t3.getReg .x5 = t3.getReg .x0 := by rw [h5_3, hb, getReg_x0]
    obtain ⟨sf, r4, hpcf, hmf, hrf⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct3) hpct3 h5z
        (log2_pcAt_br base (by omega) (by decide) (by decide))
    have hm0_eq : (if 63 ≤ Nat.log2 (getU s0 ptr L)
        then getU s0 ptr L / 2 ^ (Nat.log2 (getU s0 ptr L) - 63)
        else getU s0 ptr L * 2 ^ (63 - Nat.log2 (getU s0 ptr L))) = w.toNat := by
      rw [he_eq, hb, if_pos (by omega), show 64 * idx + 63 - 63 = 64 * idx by omega,
          hpref, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
          Nat.div_eq_of_lt (getU_lt s0 ptr idx), Nat.zero_add]
    refine ⟨sf, (GuardedRunsLe.of_exact (r123.thenDo r4)).mono (by omega) (by omega),
      hpcf, hmf.trans hm3, (hrf .x12).trans h12_3, (hrf .x13).trans h13_3,
      by rw [hrf .x14, h14_3, hm0_eq]; exact (BitVec.eq_of_toNat_eq (bv64_toNat_eq w.isLt)).symm,
      fun r hr => (hrf r).trans (hreg3 r hr)⟩
  · have hb_lt : b < 63 := by omega
    have h5nz : t3.getReg .x5 ≠ t3.getReg .x0 := by
      rw [h5_3, getReg_x0]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨t4, r4, hpct4, hmt4, hrt4⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct3) hpct3 h5nz
    obtain ⟨t5, r5, hpct5, hmt5, hx14_5, hrt5⟩ :=
      step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct4) hpct4 (by decide)
    have hmul_lt : w.toNat * 2 ^ (63 - b) < 2 ^ 64 := by
      calc w.toNat * 2 ^ (63 - b) < 2 ^ (b + 1) * 2 ^ (63 - b) :=
            Nat.mul_lt_mul_of_pos_right hw_lt (Nat.pow_pos (by decide))
        _ = 2 ^ 64 := by rw [← Nat.pow_add, show b + 1 + (63 - b) = 64 by omega]
    have h14_5 : t5.getReg .x14 = BitVec.ofNat 64 (w.toNat * 2 ^ (63 - b)) := by
      rw [hx14_5, hrt4 .x11, h11_3, hrt4 .x5, h5_3]
      apply BitVec.eq_of_toNat_eq
      rw [bv64_sll_toNat_eq (by omega) hmul_lt, bv64_toNat_eq hmul_lt]
    have h12_5 : t5.getReg .x12 = BitVec.ofNat 64 idx := (hrt5 .x12 (by decide)).trans ((hrt4 .x12).trans h12_3)
    have h13_5 : t5.getReg .x13 = BitVec.ofNat 64 b := (hrt5 .x13 (by decide)).trans ((hrt4 .x13).trans h13_3)
    have h10_5 : t5.getReg .x10 = BitVec.ofNat 64 ptr := (hrt5 .x10 (by decide)).trans ((hrt4 .x10).trans h10_3)
    have hm5 : t5.mem = s0.mem := hmt5.trans (hmt4.trans hm3)
    have hreg5 : ∀ r, IsLog2Kept r → t5.getReg r = s0.getReg r := fun r hr =>
      (hrt5 r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.1).trans ((hrt4 r).trans (hreg3 r hr))
    have r12345 := (r123.thenDo r4).thenDo r5
    by_cases hidx0 : idx = 0
    · have h12z : t5.getReg .x12 = t5.getReg .x0 := by rw [h12_5, hidx0, getReg_x0]
      obtain ⟨sf, r6, hpcf, hmf, hrf⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct5) hpct5 h12z
          (log2_pcAt_br base (by omega) (by decide) (by decide))
      have hm0_eq : (if 63 ≤ Nat.log2 (getU s0 ptr L)
          then getU s0 ptr L / 2 ^ (Nat.log2 (getU s0 ptr L) - 63)
          else getU s0 ptr L * 2 ^ (63 - Nat.log2 (getU s0 ptr L))) = w.toNat * 2 ^ (63 - b) := by
        rw [he_eq, hidx0, Nat.mul_zero, Nat.zero_add, if_neg (by omega), hpref, hidx0,
            getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
      exact ⟨sf, (GuardedRunsLe.of_exact (r12345.thenDo r6)).mono (by omega) (by omega),
        hpcf, hmf.trans hm5, (hrf .x12).trans h12_5, (hrf .x13).trans h13_5,
        by rw [hrf .x14, h14_5, hm0_eq], fun r hr => (hrf r).trans (hreg5 r hr)⟩
    · have hidx_pos : 1 ≤ idx := by omega
      have h12nz : t5.getReg .x12 ≠ t5.getReg .x0 := by
        rw [h12_5, getReg_x0]; intro h; have := congrArg BitVec.toNat h
        have hlt_i : idx < 2 ^ 64 := lt_of_lt_of_le hidx (by have := hbuf.lt_pow64; omega)
        rw [bv64_toNat_eq hlt_i, show (0#64).toNat = 0 from rfl] at this; omega
      obtain ⟨t6, r6, hpct6, hmt6, hrt6⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct5) hpct5 h12nz
      obtain ⟨t7, r7, hpct7, hmt7, hx6_7, hrt7⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct6) hpct6 (by decide)
      obtain ⟨t8, r8, hpct8, hmt8, hx6_8, hrt8⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct7) hpct7 (by decide)
      obtain ⟨t9, r9, hpct9, hmt9, hx6_9, hrt9⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpct8) hpct8 (by decide)
      have hidx_lt64 : idx < 2 ^ 64 := lt_of_lt_of_le hidx (by have := hbuf.lt_pow64; omega)
      have h6_7 : t7.getReg .x6 = BitVec.ofNat 64 (idx - 1) := by
        rw [hx6_7, hrt6 .x12, h12_5, bv64_sub_one hidx_pos hidx_lt64]
      have h6_8 : t8.getReg .x6 = BitVec.ofNat 64 (8 * (idx - 1)) := by
        rw [hx6_8, h6_7]; exact slli3_eq_mul8 (by have := hbuf.lt_pow64; omega)
      have h6_9 : t9.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * (idx - 1)) := by
        rw [sext12_zero, BitVec.add_zero, hx6_9, hrt8 .x10 (by decide), hrt7 .x10 (by decide),
            hrt6 .x10, h10_5, h6_8, bv64_add]
      obtain ⟨t10, r10, hpct10, hmt10, hx7_10, hrt10⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpct9) hpct9
          hbuf (by omega) h6_9 (by decide)
      obtain ⟨t11, r11, hpct11, hmt11, hx6_11, hrt11⟩ :=
        step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 24) (by decide) hpct10) hpct10
          (by decide) ((hrt10 .x13 (by decide)).trans ((hrt9 .x13 (by decide)).trans
            ((hrt8 .x13 (by decide)).trans ((hrt7 .x13 (by decide)).trans ((hrt6 .x13).trans h13_5)))))
          (by decide)
      obtain ⟨t12, r12, hpct12, hmt12, hx7_12, hrt12⟩ :=
        step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpct11) hpct11 (by decide)
      obtain ⟨sf, r13, hpcf, hmf, hx14_f, hrf⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpct12) hpct12 (by decide)
      set wp := rdW s0 (ptr + 8 * (idx - 1))
      have h7_10 : t10.getReg .x7 = wp := by
        rw [hx7_10]; unfold rdW MachineState.getMem; rw [hmt9, hmt8, hmt7, hmt6, hm5]; rfl
      have h7_12 : t12.getReg .x7 = BitVec.ofNat 64 (wp.toNat / 2 ^ (b + 1)) := by
        rw [hx7_12, hrt11 .x7 (by decide), h7_10, hx6_11]
        apply BitVec.eq_of_toNat_eq
        rw [bv64_srl_toNat_eq wp (by omega),
            bv64_toNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) wp.isLt)]
      have h14_f : sf.getReg .x14 = BitVec.ofNat 64 (w.toNat * 2 ^ (63 - b) + wp.toNat / 2 ^ (b + 1)) := by
        rw [hx14_f, hrt12 .x14 (by decide), hrt11 .x14 (by decide), hrt10 .x14 (by decide),
            hrt9 .x14 (by decide), hrt8 .x14 (by decide), hrt7 .x14 (by decide), hrt6 .x14,
            h14_5, h7_12, bv64_add]
      have hm0_eq : (if 63 ≤ Nat.log2 (getU s0 ptr L)
          then getU s0 ptr L / 2 ^ (Nat.log2 (getU s0 ptr L) - 63)
          else getU s0 ptr L * 2 ^ (63 - Nat.log2 (getU s0 ptr L))) =
          w.toNat * 2 ^ (63 - b) + wp.toNat / 2 ^ (b + 1) := by
        rw [he_eq, if_pos (by omega)]
        have hexp : 64 * idx + b - 63 = 64 * (idx - 1) + (b + 1) := by omega
        rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        have hpref2 : getU s0 ptr L =
            getU s0 ptr (idx - 1) + (wp.toNat + w.toNat * 2 ^ 64) * 2 ^ (64 * (idx - 1)) := by
          have h1 : getU s0 ptr idx = getU s0 ptr (idx - 1) + wp.toNat * 2 ^ (64 * (idx - 1)) := by
            conv_lhs => rw [show idx = (idx - 1) + 1 by omega]
            exact getU_succ s0 ptr (idx - 1)
          have hpow : 2 ^ (64 * idx) = 2 ^ 64 * 2 ^ (64 * (idx - 1)) := by
            rw [← Nat.pow_add, show 64 + 64 * (idx - 1) = 64 * idx by omega]
          rw [hpref, h1, hpow]; ring
        rw [hpref2, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
            Nat.div_eq_of_lt (getU_lt s0 ptr (idx - 1)), Nat.zero_add]
        have h64 : 2 ^ 64 = 2 ^ (63 - b) * 2 ^ (b + 1) := by
          rw [← Nat.pow_add, show 63 - b + (b + 1) = 64 by omega]
        rw [h64, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.add_comm]
      have rtail := ((((((r6.thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13
      exact ⟨sf, (GuardedRunsLe.of_exact (r12345.thenDo rtail)).mono (by omega) (by omega),
        hpcf, hmf.trans (hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans hm5))))))),
        (hrf .x12 (by decide)).trans ((hrt12 .x12 (by decide)).trans ((hrt11 .x12 (by decide)).trans
          ((hrt10 .x12 (by decide)).trans ((hrt9 .x12 (by decide)).trans ((hrt8 .x12 (by decide)).trans
            ((hrt7 .x12 (by decide)).trans ((hrt6 .x12).trans h12_5))))))),
        (hrf .x13 (by decide)).trans ((hrt12 .x13 (by decide)).trans ((hrt11 .x13 (by decide)).trans
          ((hrt10 .x13 (by decide)).trans ((hrt9 .x13 (by decide)).trans ((hrt8 .x13 (by decide)).trans
            ((hrt7 .x13 (by decide)).trans ((hrt6 .x13).trans h13_5))))))),
        by rw [h14_f, hm0_eq],
        fun r hr => (hrf r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.1).trans
          ((hrt12 r (isLog2Kept_ne r hr).2.2.1).trans ((hrt11 r (isLog2Kept_ne r hr).2.1).trans
            ((hrt10 r (isLog2Kept_ne r hr).2.2.1).trans ((hrt9 r (isLog2Kept_ne r hr).2.1).trans
              ((hrt8 r (isLog2Kept_ne r hr).2.1).trans ((hrt7 r (isLog2Kept_ne r hr).2.1).trans
                ((hrt6 r).trans (hreg5 r hr))))))))⟩

/-- Phase 4 (31..42): single repeated-squaring iteration matching `log2FracIter`. -/
private theorem log2Fp_sq_step {regions : MemoryRegions} {image : Image}
    {base rem m acc : Nat} {s : State}
    (hslice : SliceAt image base biLog2FpCode)
    (hrem : 1 ≤ rem) (hrem32 : rem ≤ 32)
    (hm_lo : 2 ^ 63 ≤ m) (hm_hi : m < 2 ^ 64)
    (hacc_lt : acc < 2 ^ (32 - rem))
    (hpc : s.pc = pcAt (base + 31))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 rem)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 m)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 acc) :
    let sq := (m * m) / 2 ^ 63
    let m' := if 2 ^ 64 ≤ sq then sq / 2 else sq
    let acc' := if 2 ^ 64 ≤ sq then 2 * acc + 1 else 2 * acc
    ∃ s' : State, GuardedRunsLe regions image s s' 10 12 ∧
      s'.pc = (if rem = 1 then pcAt (base + 43) else pcAt (base + 31)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x12 = BitVec.ofNat 64 (rem - 1) ∧
      s'.getReg .x13 = s.getReg .x13 ∧
      s'.getReg .x14 = BitVec.ofNat 64 m' ∧
      s'.getReg .x15 = BitVec.ofNat 64 acc' ∧
      (∀ r, IsLog2Kept r → s'.getReg r = s.getReg r) := by
  dsimp only
  set mv := BitVec.ofNat 64 m
  have hmv : mv.toNat = m := bv64_toNat_eq hm_hi
  have hacc_lt64 : 2 * acc + 1 < 2 ^ 64 := by
    have hpow : 2 ^ (32 - rem) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨t1, r1, hpct1, hmt1, hx5_1, hrt1⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpct2, hmt2, hx15_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpct1) hpct1 (by decide)
  have h5_2 : t2.getReg .x5 = rv64_mulhu mv mv := by
    rw [hrt2 .x5 (by decide), hx5_1, hx14]
  have h15_2 : t2.getReg .x15 = BitVec.ofNat 64 (2 * acc) := by
    rw [hx15_2, hrt1 .x15 (by decide), hx15, bv64_sll_nat (a := acc) (sh := 1) (by rw [show (1 : BitVec 6).toNat = 1 from rfl]; omega)]
    congr 1; rw [show (1 : BitVec 6).toNat = 1 from rfl]; ring
  have h14_2 : t2.getReg .x14 = mv := (hrt2 .x14 (by decide)).trans ((hrt1 .x14 (by decide)).trans hx14)
  have h12_2 : t2.getReg .x12 = BitVec.ofNat 64 rem := (hrt2 .x12 (by decide)).trans ((hrt1 .x12 (by decide)).trans hx12)
  have h13_2 : t2.getReg .x13 = s.getReg .x13 := (hrt2 .x13 (by decide)).trans (hrt1 .x13 (by decide))
  have hsq_eq : (m * m) / 2 ^ 63 =
      2 * (rv64_mulhu mv mv).toNat + ((mv * mv) >>> (63 : BitVec 6).toNat).toNat := by
    have h := mul_lo_hi_div63 mv mv; rwa [hmv] at h
  have hbit_le : ((mv * mv) >>> (63 : BitVec 6).toNat).toNat ≤ 1 := by
    rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
    have hlt := (mv * mv).isLt
    have h64 : 2 ^ 64 = 2 * 2 ^ 63 := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hge_iff : 2 ^ 64 ≤ (m * m) / 2 ^ 63 ↔ 2 ^ 63 ≤ (rv64_mulhu mv mv).toNat := by
    rw [hsq_eq]; have h64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  -- Run branch to idx 41
  have hto41 : ∃ u : State, GuardedRunsLe regions image t2 u 6 7 ∧
      u.pc = pcAt (base + 41) ∧ u.mem = t2.mem ∧
      u.getReg .x12 = BitVec.ofNat 64 rem ∧ u.getReg .x13 = s.getReg .x13 ∧
      u.getReg .x14 = BitVec.ofNat 64 (if 2 ^ 64 ≤ (m * m) / 2 ^ 63 then (m * m) / 2 ^ 63 / 2 else (m * m) / 2 ^ 63) ∧
      u.getReg .x15 = BitVec.ofNat 64 (if 2 ^ 64 ≤ (m * m) / 2 ^ 63 then 2 * acc + 1 else 2 * acc) ∧
      (∀ r, IsLog2Kept r → u.getReg r = t2.getReg r) := by
    by_cases hge : 2 ^ 64 ≤ (m * m) / 2 ^ 63
    · have hhi_ge : 2 ^ 63 ≤ (rv64_mulhu mv mv).toNat := hge_iff.mp hge
      obtain ⟨t3, r3, hpct3, hmt3, hrt3⟩ :=
        step_blt_taken_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpct2) hpct2
          (by rw [h5_2]; exact (hi_toInt_lt_zero_iff _).mpr hhi_ge) (log2_pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t4, r4, hpct4, hmt4, hx14_4, hrt4⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpct3) hpct3 (by decide)
      obtain ⟨t5, r5, hpct5, hmt5, hx15_5, hrt5⟩ :=
        step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 40) (by decide) hpct4) hpct4
          (by decide) ((hrt4 .x15 (by decide)).trans ((hrt3 .x15).trans h15_2)) (by decide)
      have hdiv2 : (m * m) / 2 ^ 63 / 2 = (rv64_mulhu mv mv).toNat := by rw [hsq_eq]; omega
      refine ⟨t5, (GuardedRunsLe.of_exact ((r3.thenDo r4).thenDo r5)).mono (by omega) (by omega),
        hpct5, hmt5.trans (hmt4.trans hmt3),
        (hrt5 .x12 (by decide)).trans ((hrt4 .x12 (by decide)).trans ((hrt3 .x12).trans h12_2)),
        (hrt5 .x13 (by decide)).trans ((hrt4 .x13 (by decide)).trans ((hrt3 .x13).trans h13_2)),
        by rw [if_pos hge, hdiv2, hrt5 .x14 (by decide), hx14_4, hrt3 .x5, h5_2]
           exact (BitVec.eq_of_toNat_eq (bv64_toNat_eq (rv64_mulhu mv mv).isLt)).symm,
        by rw [if_pos hge, hx15_5],
        fun r hr => (hrt5 r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.2).trans
          ((hrt4 r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.1).trans (hrt3 r))⟩
    · have hhi_lt : (rv64_mulhu mv mv).toNat < 2 ^ 63 := by have := mt hge_iff.mpr hge; omega
      have hge0 : (t2.getReg .x0).toInt ≤ (t2.getReg .x5).toInt := by
        rw [h5_2, getReg_x0]; have := mt (hi_toInt_lt_zero_iff (rv64_mulhu mv mv)).mp (by omega); omega
      obtain ⟨t3, r3, hpct3, hmt3, hrt3⟩ :=
        step_blt_nt_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpct2) hpct2 hge0
      obtain ⟨t4, r4, hpct4, hmt4, hx6_4, hrt4⟩ :=
        step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpct3) hpct3 (by decide)
      obtain ⟨t5, r5, hpct5, hmt5, hx14_5, hrt5⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpct4) hpct4 (by decide)
      obtain ⟨t6, r6, hpct6, hmt6, hx6_6, hrt6⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpct5) hpct5 (by decide)
      obtain ⟨t7, r7, hpct7, hmt7, hx14_7, hrt7⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpct6) hpct6 (by decide)
      obtain ⟨t8, r8, hpct8, hmt8, hrt8⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpct7) hpct7
          (log2_pcAt_jl base (by omega) (by decide) (by decide))
      have h14_5 : t5.getReg .x14 = BitVec.ofNat 64 (2 * (rv64_mulhu mv mv).toNat) := by
        rw [hx14_5, hrt4 .x5 (by decide), hrt3 .x5, h5_2]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftLeft_eq,
            show 2 ^ 1 = 2 from rfl, Nat.mul_comm,
            Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
      have h6_6 : t6.getReg .x6 = (mv * mv) >>> (63 : BitVec 6).toNat := by
        rw [hx6_6, hrt5 .x6 (by decide), hx6_4, hrt3 .x14, h14_2]
      have h14_7 : t7.getReg .x14 = BitVec.ofNat 64 ((m * m) / 2 ^ 63) := by
        rw [hx14_7, hrt6 .x14 (by decide), h14_5, h6_6, hsq_eq]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv64_toNat_eq (by omega),
            Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
      have rbr := ((((r3.thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
      refine ⟨t8, (GuardedRunsLe.of_exact rbr).mono (by omega) (by omega),
        hpct8, hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans hmt3)))),
        (hrt8 .x12).trans ((hrt7 .x12 (by decide)).trans ((hrt6 .x12 (by decide)).trans
          ((hrt5 .x12 (by decide)).trans ((hrt4 .x12 (by decide)).trans ((hrt3 .x12).trans h12_2))))),
        (hrt8 .x13).trans ((hrt7 .x13 (by decide)).trans ((hrt6 .x13 (by decide)).trans
          ((hrt5 .x13 (by decide)).trans ((hrt4 .x13 (by decide)).trans ((hrt3 .x13).trans h13_2))))),
        by rw [if_neg hge, hrt8 .x14, h14_7],
        by rw [if_neg hge, hrt8 .x15, hrt7 .x15 (by decide), hrt6 .x15 (by decide),
               hrt5 .x15 (by decide), hrt4 .x15 (by decide), hrt3 .x15, h15_2],
        fun r hr => (hrt8 r).trans ((hrt7 r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.1).trans
          ((hrt6 r (isLog2Kept_ne r hr).2.1).trans ((hrt5 r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.1).trans
            ((hrt4 r (isLog2Kept_ne r hr).2.1).trans (hrt3 r)))))⟩
  obtain ⟨u, r41, hpcu, hmu, hx12u, hx13u, hx14u, hx15u, hregu⟩ := hto41
  obtain ⟨u1, ru1, hpcu1, hmu1, hx12u1, hru1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpcu) hpcu (by decide)
  have h12u1 : u1.getReg .x12 = BitVec.ofNat 64 (rem - 1) := by
    rw [hx12u1, hx12u, bv64_sub_one hrem (by omega)]
  by_cases hrem1 : rem = 1
  · have hz : u1.getReg .x12 = u1.getReg .x0 := by rw [h12u1, hrem1, getReg_x0]
    obtain ⟨sf, ru2, hpcf, hmf, hrf⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpcu1) hpcu1 hz
    refine ⟨sf, (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo r41).thenDo
        (GuardedRunsLe.of_exact (ru1.thenDo ru2))).mono (by omega) (by omega),
      by rw [if_pos hrem1]; exact hpcf,
      hmf.trans (hmu1.trans (hmu.trans (hmt2.trans hmt1))),
      (hrf .x12).trans h12u1, (hrf .x13).trans ((hru1 .x13 (by decide)).trans hx13u),
      (hrf .x14).trans ((hru1 .x14 (by decide)).trans hx14u),
      (hrf .x15).trans ((hru1 .x15 (by decide)).trans hx15u),
      fun r hr => (hrf r).trans ((hru1 r (isLog2Kept_ne r hr).2.2.2.2.2.1).trans
        ((hregu r hr).trans ((hrt2 r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.2).trans
          (hrt1 r (isLog2Kept_ne r hr).1))))⟩
  · have hnz : u1.getReg .x12 ≠ u1.getReg .x0 := by
      rw [h12u1, getReg_x0]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨sf, ru2, hpcf, hmf, hrf⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpcu1) hpcu1 hnz
        (log2_pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨sf, (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo r41).thenDo
        (GuardedRunsLe.of_exact (ru1.thenDo ru2))).mono (by omega) (by omega),
      by rw [if_neg hrem1]; exact hpcf,
      hmf.trans (hmu1.trans (hmu.trans (hmt2.trans hmt1))),
      (hrf .x12).trans h12u1, (hrf .x13).trans ((hru1 .x13 (by decide)).trans hx13u),
      (hrf .x14).trans ((hru1 .x14 (by decide)).trans hx14u),
      (hrf .x15).trans ((hru1 .x15 (by decide)).trans hx15u),
      fun r hr => (hrf r).trans ((hru1 r (isLog2Kept_ne r hr).2.2.2.2.2.1).trans
        ((hregu r hr).trans ((hrt2 r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.2).trans
          (hrt1 r (isLog2Kept_ne r hr).1))))⟩

/-- **Headline Verified `biLog2FpCode` Specification:**
Computes exact `log2Fp32 (getU s0 ptr L)` in `x10` for any `1 ≤ L ≤ 16` and `0 < getU s0 ptr L`,
zero memory writes, preserves ALL `IsCalleeSaved`, `≤ 6 * L + 740` cycles! -/
theorem biLog2Fp_spec {regions : MemoryRegions} {image : Image}
    {base ptr L ret : Nat} {s0 : State}
    (hslice : SliceAt image base biLog2FpCode)
    (hbuf : BufOk regions image ptr L false)
    (hL1 : 1 ≤ L) (hL16 : L ≤ 16) (hpos : 0 < getU s0 ptr L)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 ptr)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (6 * L + 740) (6 * L + 740) ∧
      sf.pc = pcAt ret ∧ sf.mem = s0.mem ∧
      sf.getReg .x10 = BitVec.ofNat 64 (log2Fp32 (getU s0 ptr L)) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  obtain ⟨idx, hidx, hnz, hhi⟩ := getU_top_nonzero_exists hpos
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hx11_1, hx12_1, hreg1⟩ :=
    log2Fp_phase1 hslice hbuf hL1 hL16 hidx hnz hhi hpc hx10 hx11
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hx11_2, hx12_2, hx13_2, hreg2⟩ :=
    log2Fp_phase2 (regions := regions) hslice hnz hpc1 hx11_1
  have hnz2 : rdW s2 (ptr + 8 * idx) ≠ 0#64 := by
    unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hnz
  have hhi2 : ∀ j, idx < j → j < L → rdW s2 (ptr + 8 * j) = 0#64 := fun j hj1 hj2 => by
    unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hhi j hj1 hj2
  have hu2_eq : getU s2 ptr L = getU s0 ptr L :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm2, hm1]
  have hw2_eq : rdW s2 (ptr + 8 * idx) = rdW s0 (ptr + 8 * idx) := by
    unfold rdW MachineState.getMem; rw [hm2, hm1]
  obtain ⟨s3, r3, hpc3, hm3, hx12_3, hx13_3, hx14_3, hreg3⟩ :=
    log2Fp_phase3 hslice hbuf hidx hnz2 hhi2 hpc2 (hx10_2.trans hx10_1)
      (hx11_2.trans hw2_eq.symm) (hx12_2.trans hx12_1) (by rw [hx13_2, hw2_eq])
  rw [hw2_eq] at hx13_3
  rw [hu2_eq] at hx14_3
  -- Phase 4 setup (27..30)
  obtain ⟨t1, rt1, hpct1, hmt1, hx5_t1, hrt1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx13_t2, hrt2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx15_t3, hrt3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx12_t4, hrt4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpct3) hpct3 (by decide)
  set x := getU s0 ptr L
  set e := Nat.log2 x
  set m0 := if 63 ≤ e then x / 2 ^ (e - 63) else x * 2 ^ (63 - e)
  have he_eq : e = 64 * idx + Nat.log2 (rdW s0 (ptr + 8 * idx)).toNat := log2_getU_eq hidx hnz hhi
  have he_lt : e < 1024 := by
    have hb63 := log2_word_le63 (rdW s0 (ptr + 8 * idx)); omega
  have h13_t4 : t4.getReg .x13 = BitVec.ofNat 64 e := by
    rw [hrt4 .x13 (by decide), hrt3 .x13 (by decide), hx13_t2, hrt1 .x13 (by decide), hx13_3,
        hx5_t1, hx12_3, bv64_sll_nat (a := idx) (sh := 6) (by rw [show (6 : BitVec 6).toNat = 6 from rfl]; omega),
        bv64_add, he_eq]
    congr 1; rw [show (6 : BitVec 6).toNat = 6 from rfl]; ring
  have h14_t4 : t4.getReg .x14 = BitVec.ofNat 64 m0 :=
    (hrt4 .x14 (by decide)).trans ((hrt3 .x14 (by decide)).trans
      ((hrt2 .x14 (by decide)).trans ((hrt1 .x14 (by decide)).trans hx14_3)))
  have h15_t4 : t4.getReg .x15 = BitVec.ofNat 64 0 :=
    (hrt4 .x15 (by decide)).trans (hx15_t3.trans sext12_zero)
  have h12_t4 : t4.getReg .x12 = BitVec.ofNat 64 32 :=
    hx12_t4.trans (by decide)
  -- Check m0 ∈ [2^63, 2^64)
  have hm0_bounds : 2 ^ 63 ≤ m0 ∧ m0 < 2 ^ 64 := by
    have hlo : 2 ^ e ≤ x := Nat.log2_self_le (by omega)
    have hhi_x : x < 2 ^ (e + 1) := Nat.lt_log2_self
    dsimp only [m0]
    split_ifs with he63
    · constructor
      · have hpe : 2 ^ e = 2 ^ 63 * 2 ^ (e - 63) := by rw [← Nat.pow_add, show 63 + (e - 63) = e by omega]
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (hpe ▸ hlo)
      · have hpe1 : 2 ^ (e + 1) = 2 ^ 64 * 2 ^ (e - 63) := by rw [← Nat.pow_add, show 64 + (e - 63) = e + 1 by omega]
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (hpe1 ▸ hhi_x)
    · constructor
      · have hp63 : 2 ^ 63 = 2 ^ e * 2 ^ (63 - e) := by rw [← Nat.pow_add, show e + (63 - e) = 63 by omega]
        rw [hp63]; exact Nat.mul_le_mul_right _ hlo
      · have hp64 : 2 ^ 64 = 2 ^ (e + 1) * 2 ^ (63 - e) := by rw [← Nat.pow_add, show e + 1 + (63 - e) = 64 by omega]
        rw [hp64]; exact Nat.mul_lt_mul_of_pos_right hhi_x (Nat.pow_pos (by decide))
  -- 32-step repeated-squaring induction
  have hsq_loop : ∀ rem (hrem : 1 ≤ rem) (hrem32 : rem ≤ 32) (m acc : Nat) (st : State),
      2 ^ 63 ≤ m → m < 2 ^ 64 → acc < 2 ^ (32 - rem) →
      st.pc = pcAt (base + 31) → st.mem = s0.mem →
      st.getReg .x12 = BitVec.ofNat 64 rem →
      st.getReg .x13 = BitVec.ofNat 64 e →
      st.getReg .x14 = BitVec.ofNat 64 m →
      st.getReg .x15 = BitVec.ofNat 64 acc →
      (∀ r, IsLog2Kept r → st.getReg r = s0.getReg r) →
      ∃ sf, GuardedRunsLe regions image st sf (10 * rem) (12 * rem) ∧
        sf.pc = pcAt (base + 43) ∧ sf.mem = s0.mem ∧
        sf.getReg .x13 = BitVec.ofNat 64 e ∧
        sf.getReg .x15 = BitVec.ofNat 64 (log2FracIter rem m acc) ∧
        (∀ r, IsLog2Kept r → sf.getReg r = s0.getReg r) := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr32 m acc st hml hmhi hacc hpcs hms hx12s hx13s hx14s hx15s hregs
      obtain ⟨st1, rs1, hpcs1, hms1, hx12s1, hx13s1, hx14s1, hx15s1, hregs1⟩ :=
        log2Fp_sq_step hslice (by omega) hr32 hml hmhi hacc hpcs hx12s hx14s hx15s
      cases r with
      | zero =>
        simp only [show 0 + 1 = 1 from rfl, ↓reduceIte] at hpcs1
        refine ⟨st1, rs1.mono (by omega) (by omega), hpcs1, hms1.trans hms,
          hx13s1.trans hx13s, ?_, fun r' hr' => (hregs1 r' hr').trans (hregs r' hr')⟩
        rw [hx15s1]; unfold log2FracIter; dsimp only; split_ifs <;> rfl
      | succ r' =>
        simp only [show ¬(r' + 1 + 1 = 1) by omega, ↓reduceIte] at hpcs1
        set sq := (m * m) / 2 ^ 63
        set m' := if 2 ^ 64 ≤ sq then sq / 2 else sq
        set acc' := if 2 ^ 64 ≤ sq then 2 * acc + 1 else 2 * acc
        have hsq_ge : 2 ^ 63 ≤ sq :=
          (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (Nat.mul_le_mul hml hml)
        have hsq_lt : sq < 2 ^ 65 := by
          have hm2 : m * m < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hmhi hmhi
          have hp : 2 ^ 64 * 2 ^ 64 = 2 ^ 65 * 2 ^ 63 := by rw [← Nat.pow_add, ← Nat.pow_add]
          exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (hp ▸ hm2)
        have hm'_b : 2 ^ 63 ≤ m' ∧ m' < 2 ^ 64 := by
          dsimp only [m']; split_ifs with hge
          · exact ⟨(Nat.le_div_iff_mul_le (by decide)).mpr (by rw [← Nat.pow_succ]; exact hge),
              (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← Nat.pow_succ]; exact hsq_lt)⟩
          · exact ⟨hsq_ge, by omega⟩
        have hacc'_lt : acc' < 2 ^ (32 - (r' + 1)) := by
          have hp : 2 ^ (32 - (r' + 1)) = 2 * 2 ^ (32 - (r' + 1 + 1)) := by
            rw [show 32 - (r' + 1) = (32 - (r' + 1 + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          dsimp only [acc']; split_ifs <;> omega
        obtain ⟨sf, rrest, hpcf, hmf, hx13f, hx15f, hregf⟩ :=
          ih (by omega) (by omega) m' acc' st1 hm'_b.1 hm'_b.2 hacc'_lt hpcs1 (hms1.trans hms)
            (by simpa only [Nat.add_sub_cancel] using hx12s1) (hx13s1.trans hx13s) hx14s1 hx15s1
            (fun r0 hr0 => (hregs1 r0 hr0).trans (hregs r0 hr0))
        refine ⟨sf, (rs1.thenDo rrest).mono (by omega) (by omega), hpcf, hmf, hx13f, ?_, hregf⟩
        rw [hx15f]
        conv_rhs => unfold log2FracIter
        dsimp only [m', acc']; split_ifs <;> rfl
  have hm_t4 : t4.mem = s0.mem := hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans (hm3.trans (hm2.trans hm1)))))
  have hreg_t4 : ∀ r, IsLog2Kept r → t4.getReg r = s0.getReg r := fun r hr =>
    (hrt4 r (isLog2Kept_ne r hr).2.2.2.2.2.1).trans ((hrt3 r (isLog2Kept_ne r hr).2.2.2.2.2.2.2.2).trans
      ((hrt2 r (isLog2Kept_ne r hr).2.2.2.2.2.2.1).trans ((hrt1 r (isLog2Kept_ne r hr).1).trans
        ((hreg3 r hr).trans ((hreg2 r hr).trans (hreg1 r hr))))))
  obtain ⟨s4, r4, hpc4, hm4, hx13_4, hx15_4, hreg4⟩ :=
    hsq_loop 32 (by decide) le_rfl m0 0 t4 hm0_bounds.1 hm0_bounds.2 (by decide) hpct4 hm_t4
      h12_t4 h13_t4 h14_t4 h15_t4 hreg_t4
  -- Phase 5 (43..45): `(e << 32) + acc` and return
  obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx10_u2, hru2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpcu1) hpcu1 (by decide)
  obtain ⟨sf, ru3, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpcu2) hpcu2
      ((hru2 .x1 (by decide)).trans ((hru1 .x1 (by decide)).trans ((hreg4 .x1 (Or.inr rfl)).trans hra))) hret
  have h10_f : sf.getReg .x10 = BitVec.ofNat 64 (log2Fp32 x) := by
    rw [hrf .x10, hx10_u2, hx10_u1, hx13_4, hru1 .x15 (by decide), hx15_4,
        bv64_sll_nat (a := e) (sh := 32) (by rw [show (32 : BitVec 6).toNat = 32 from rfl]; omega), bv64_add]
    rw [show (32 : BitVec 6).toNat = 32 from rfl]; unfold log2Fp32; rfl
  have rtot := ((((r1.thenDo r2).thenDo r3).thenDo (GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4))).thenDo r4).thenDo
    (GuardedRunsLe.of_exact ((ru1.thenDo ru2).thenDo ru3))
  exact ⟨sf, rtot.mono (by omega) (by omega), hpcf, hmf.trans (hmu2.trans (hmu1.trans hm4)),
    h10_f, fun r hcs => (hrf r).trans ((hru2 r (isLog2Kept_ne r (Or.inl hcs)).2.2.2.1).trans
      ((hru1 r (isLog2Kept_ne r (Or.inl hcs)).2.2.2.1).trans (hreg4 r (Or.inl hcs))))⟩


end Submission.Step0
