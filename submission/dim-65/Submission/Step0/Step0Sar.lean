import Submission.Step0.Step0Shift

/-!
# Verified Relocatable Multi-Limb Arithmetic Right Shift (`Step0Sar`)

100% relocatable `biSarBitsCode` (53 instrs): arbitrary signed arithmetic right-shift by
`0 ≤ shiftBits < 64*L` (disjoint or in-place!), proving exact Euclidean floor division
`getS sf dst L = getS s0 src L / (2 : Int) ^ shiftBits`.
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
private theorem notTemp_ne_x28 {r : Reg} (h : IsNotTemp r) : r ≠ .x28 := h.2.2.2.1

private def IsSarPreserved (r : Reg) : Prop :=
  IsNotTemp r ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17

private instance instDecIsSarPreserved (r : Reg) : Decidable (IsSarPreserved r) := by
  unfold IsSarPreserved; infer_instance

private theorem isCalleeSaved_isSarPreserved {r : Reg} (h : IsCalleeSaved r) : IsSarPreserved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

-- =====================================================================
-- Section 4: Relocatable `biSarBitsCode` (53 instrs)
-- =====================================================================

/-- Relocatable `biSarBitsCode` (53 instrs): arbitrary signed arithmetic right-shift of `L`-limb
signed integer `src` by `shiftBits` (`0 ≤ shiftBits < 64*L`) into `dst` (disjoint or in-place!).
Args: `x10 = dst`, `x11 = src`, `x12 = L`, `x13 = shiftBits`, `ra = pcAt ret`. -/
def biSarBitsCode : List Instruction :=
  -- Setup (0..9): w = shiftBits / 64, b = shiftBits % 64, k = L - w, sgn = src[L-1] >>a 63
  [ .base (.SRLI .x14 .x13 (6 : BitVec 6))           -- 0:  w = shiftBits >>> 6
  , .base (.ANDI .x15 .x13 (63 : BitVec 12))         -- 1:  b = shiftBits & 63
  , .base (.SUB  .x16 .x12 .x14)                     -- 2:  k = L - w
  , .base (.ADDI .x5  .x12 (BitVec.ofInt 12 (-1)))   -- 3:  L - 1
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 4:  8*(L - 1)
  , .base (.ADD  .x5  .x11 .x5)                      -- 5:  src + 8*(L - 1)
  , .base (.LD   .x17 .x5  (0 : BitVec 12))          -- 6:  top = src[L - 1]
  , .base (.SRAI .x17 .x17 (63 : BitVec 6))          -- 7:  sgn = top >>a 63
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 8:  j = 0
  , .base (.BNE  .x15 .x0  (relBranchOff 9 20))      -- 9:  if b != 0 goto 20
  -- b == 0 word-copy loop (10..19)
  , .base (.BGEU .x5  .x16 (relBranchOff 10 46))     -- 10: if j >= k goto 46 (sign-fill)
  , .base (.ADD  .x6  .x5  .x14)                     -- 11: j + w
  , .base (.SLLI .x6  .x6  (3 : BitVec 6))           -- 12: 8*(j + w)
  , .base (.ADD  .x6  .x11 .x6)                      -- 13: src + 8*(j + w)
  , .base (.LD   .x28 .x6  (0 : BitVec 12))          -- 14: val = src[j + w]
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 15: 8*j
  , .base (.ADD  .x6  .x10 .x6)                      -- 16: dst + 8*j
  , .base (.SD   .x6  .x28 (0 : BitVec 12))          -- 17: dst[j] = val
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 18: j++
  , .base (.JAL  .x0  (relJalOff 19 10))             -- 19: goto 10
  -- b != 0 setup (20..22): inv = 64 - b in x31, km1 = k - 1 in x30
  , .base (.ADDI .x31 .x0  (64 : BitVec 12))         -- 20: 64
  , .base (.SUB  .x31 .x31 .x15)                     -- 21: inv = 64 - b
  , .base (.ADDI .x30 .x16 (BitVec.ofInt 12 (-1)))   -- 22: km1 = k - 1
  -- b != 0 pair-combine loop j = 0 .. k - 2 (23..36)
  , .base (.BGEU .x5  .x30 (relBranchOff 23 37))     -- 23: if j >= k - 1 goto 37
  , .base (.ADD  .x6  .x5  .x14)                     -- 24: j + w
  , .base (.SLLI .x6  .x6  (3 : BitVec 6))           -- 25: 8*(j + w)
  , .base (.ADD  .x6  .x11 .x6)                      -- 26: src + 8*(j + w)
  , .base (.LD   .x28 .x6  (0 : BitVec 12))          -- 27: lo = src[j + w]
  , .base (.LD   .x29 .x6  (8 : BitVec 12))          -- 28: hi = src[j + w + 1]
  , .base (.SRL  .x28 .x28 .x15)                     -- 29: lo >>> b
  , .base (.SLL  .x29 .x29 .x31)                     -- 30: hi <<< (64 - b)
  , .base (.OR   .x28 .x28 .x29)                     -- 31: combined
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 32: 8*j
  , .base (.ADD  .x6  .x10 .x6)                      -- 33: dst + 8*j
  , .base (.SD   .x6  .x28 (0 : BitVec 12))          -- 34: dst[j] = combined
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 35: j++
  , .base (.JAL  .x0  (relJalOff 36 23))             -- 36: goto 23
  -- b != 0 top limb j = k - 1 (37..45)
  , .base (.ADDI .x6  .x12 (BitVec.ofInt 12 (-1)))   -- 37: L - 1
  , .base (.SLLI .x6  .x6  (3 : BitVec 6))           -- 38: 8*(L - 1)
  , .base (.ADD  .x6  .x11 .x6)                      -- 39: src + 8*(L - 1)
  , .base (.LD   .x28 .x6  (0 : BitVec 12))          -- 40: top = src[L - 1]
  , .base (.SRA  .x28 .x28 .x15)                     -- 41: top >>a b
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 42: 8*(k - 1)
  , .base (.ADD  .x6  .x10 .x6)                      -- 43: dst + 8*(k - 1)
  , .base (.SD   .x6  .x28 (0 : BitVec 12))          -- 44: dst[k - 1] = top >>a b
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 45: j = k
  -- Sign-fill loop j = k .. L - 1 (46..51) + ret (52)
  , .base (.BGEU .x5  .x12 (relBranchOff 46 52))     -- 46: if j >= L goto 52
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 47: 8*j
  , .base (.ADD  .x6  .x10 .x6)                      -- 48: dst + 8*j
  , .base (.SD   .x6  .x17 (0 : BitVec 12))          -- 49: dst[j] = sgn
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 50: j++
  , .base (.JAL  .x0  (relJalOff 51 46))             -- 51: goto 46
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 52: ret
  ]

theorem biSarBitsCode_encodable : biSarBitsCode.all isEncodable = true := by decide

private theorem bv64_sub_ofNat {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem bv64_srli6_eq_div64 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> (6 : BitVec 6).toNat = BitVec.ofNat 64 (a / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq ha, bv64_toNat_eq (by omega),
      show (6 : BitVec 6).toNat = 6 from rfl, Nat.shiftRight_eq_div_pow]

private theorem bv64_andi63_eq_mod64 {a : Nat} (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a &&& signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 (a % 64) := by
  rw [show signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      decide_eq_true ht, Bool.true_and, Bool.true_and, Bool.true_and,
      show (64 : Nat) = 2 ^ 6 by decide, Nat.testBit_mod_two_pow]
  by_cases h6 : t < 6
  · have h63 : (63 : Nat).testBit t = true := by interval_cases t <;> decide
    rw [h63, Bool.and_true, decide_eq_true h6, Bool.true_and]
  · have h63 : (63 : Nat).testBit t = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hge : 2 ^ 6 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega : 63 < 2 ^ t)]; decide
    rw [h63, Bool.and_false, decide_eq_false h6, Bool.false_and]

private theorem biSar_setup {regions : MemoryRegions} {image : Image}
    {base src L sh : Nat} {s0 : State}
    (hslice : SliceAt image base biSarBitsCode)
    (hsrc : BufOk regions image src L false)
    (hL1 : 1 ≤ L) (hL : L < 2 ^ 56) (hsh : sh < 64 * L)
    (hpc : s0.pc = pcAt base)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 L)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 sh) :
    ∃ s9 : State, GuardedRuns regions image s0 s9 9 9 ∧
      s9.pc = pcAt (base + 9) ∧ s9.mem = s0.mem ∧
      s9.getReg .x5 = BitVec.ofNat 64 0 ∧
      s9.getReg .x14 = BitVec.ofNat 64 (sh / 64) ∧
      s9.getReg .x15 = BitVec.ofNat 64 (sh % 64) ∧
      s9.getReg .x16 = BitVec.ofNat 64 (L - sh / 64) ∧
      s9.getReg .x17 = BitVec.sshiftRight (rdW s0 (src + 8 * (L - 1))) 63 ∧
      (∀ r, IsSarPreserved r → s9.getReg r = s0.getReg r) := by
  have hsrc_lt := hsrc.lt_pow64
  obtain ⟨s1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx15_2, hr2⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx16_3, hr3⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  have h14 : s1.getReg .x14 = BitVec.ofNat 64 (sh / 64) := by
    rw [hx14_1, hx13]; exact bv64_srli6_eq_div64 (by omega)
  have h15 : s2.getReg .x15 = BitVec.ofNat 64 (sh % 64) := by
    rw [hx15_2, hr1 .x13 (by decide), hx13]; exact bv64_andi63_eq_mod64 (by omega)
  have h16 : s3.getReg .x16 = BitVec.ofNat 64 (L - sh / 64) := by
    rw [hx16_3, hr2 .x12 (by decide), hr1 .x12 (by decide), hx12, hr2 .x14 (by decide), h14]
    exact bv64_sub_ofNat (by omega) (by omega)
  have h5_4 : s4.getReg .x5 = BitVec.ofNat 64 (L - 1) := by
    rw [hx5_4, hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12]
    exact bv64_sub_one (by omega) (by omega)
  have h5_5 : s5.getReg .x5 = BitVec.ofNat 64 (8 * (L - 1)) := by
    rw [hx5_5, h5_4]; exact slli3_eq_mul8 (by omega)
  have h5_6 : s6.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * (L - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_6, hr5 .x11 (by decide), hr4 .x11 (by decide),
        hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11, h5_5, bv64_add]
  obtain ⟨s7, r7, hpc7, hm7, hx17_7, hr7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6
      hsrc (by omega) h5_6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx17_8, hr8⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  have hmem6 : s6.mem = s0.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hmem9 : s9.mem = s0.mem := hm9.trans (hm8.trans (hm7.trans hmem6))
  have h17_val : s9.getReg .x17 = BitVec.sshiftRight (rdW s0 (src + 8 * (L - 1))) 63 := by
    rw [hr9 .x17 (by decide), hx17_8, hx17_7]
    have : rdW s6 (src + 8 * (L - 1)) = rdW s0 (src + 8 * (L - 1)) := by
      unfold rdW MachineState.getMem; rw [hmem6]
    rw [this]; rfl
  refine ⟨s9, (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9,
    hpc9, hmem9,
    by rw [hx5_9, sext12_zero],
    by rw [hr9 .x14 (by decide), hr8 .x14 (by decide), hr7 .x14 (by decide), hr6 .x14 (by decide),
           hr5 .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide), hr2 .x14 (by decide), h14],
    by rw [hr9 .x15 (by decide), hr8 .x15 (by decide), hr7 .x15 (by decide), hr6 .x15 (by decide),
           hr5 .x15 (by decide), hr4 .x15 (by decide), hr3 .x15 (by decide), h15],
    by rw [hr9 .x16 (by decide), hr8 .x16 (by decide), hr7 .x16 (by decide), hr6 .x16 (by decide),
           hr5 .x16 (by decide), hr4 .x16 (by decide), h16],
    h17_val,
    fun r hp =>
      (hr9 r (notTemp_ne_x5 hp.1)).trans ((hr8 r hp.2.2.2.2).trans ((hr7 r hp.2.2.2.2).trans
        ((hr6 r (notTemp_ne_x5 hp.1)).trans ((hr5 r (notTemp_ne_x5 hp.1)).trans
          ((hr4 r (notTemp_ne_x5 hp.1)).trans ((hr3 r hp.2.2.2.1).trans
            ((hr2 r hp.2.2.1).trans (hr1 r hp.2.1))))))))⟩

private theorem biSar_word_step {regions : MemoryRegions} {image : Image}
    {base dst src L w j : Nat} {s0 s : State}
    (hslice : SliceAt image base biSarBitsCode)
    (hdst : BufOk regions image dst L true)
    (hsrc : BufOk regions image src L false)
    (hw : w < L) (hj : j < L - w) (hL : L < 2 ^ 56)
    (hdisj : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hpc : s.pc = pcAt (base + 10))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 j)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 w)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (L - w))
    (hreg : ∀ r, IsNotTemp r → s.getReg r = s0.getReg r)
    (hmem : MemOnlyIn s0 s dst (dst + 8 * j))
    (hlo : ∀ t < j, rdW s (dst + 8 * t) = rdW s0 (src + 8 * (w + t))) :
    ∃ s' : State, GuardedRuns regions image s s' 10 10 ∧
      s'.pc = pcAt (base + 10) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (j + 1) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 s' dst (dst + 8 * (j + 1)) ∧
      (∀ t < j + 1, rdW s' (dst + 8 * t) = rdW s0 (src + 8 * (w + t))) := by
  have hdst_lt := hdst.lt_pow64
  have hsrc_lt := hsrc.lt_pow64
  have hnt : (s.getReg .x5).toNat < (s.getReg .x16).toNat := by
    rw [hx5, hx16, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc) hpc hnt
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc3) hpc3 (by decide)
  have h6_2 : s2.getReg .x6 = BitVec.ofNat 64 (w + j) := by
    rw [hx6_2, hr1 .x5, hx5, hr1 .x14, hx14, bv64_add, Nat.add_comm]
  have h6_3 : s3.getReg .x6 = BitVec.ofNat 64 (8 * (w + j)) := by
    rw [hx6_3, h6_2]; exact slli3_eq_mul8 (by omega)
  have h6_4 : s4.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * (w + j)) := by
    rw [sext12_zero, BitVec.add_zero, hx6_4, hr3 .x11 (by decide), hr2 .x11 (by decide),
        hr1 .x11, hx11, h6_3, bv64_add]
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc4) hpc4
      hsrc (by omega) h6_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc6) hpc6 (by decide)
  have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 (8 * j) := by
    rw [hx6_6, hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide),
        hr2 .x5 (by decide), hr1 .x5, hx5]
    exact slli3_eq_mul8 (by omega)
  have h6_7 : s7.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * j) := by
    rw [sext12_zero, BitVec.add_zero, hx6_7, hr6 .x10 (by decide), hr5 .x10 (by decide),
        hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10, hx10, h6_6, bv64_add]
  obtain ⟨s8, r8, hpc8, hm8_eq, hm8_oth, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc7) hpc7
      hdst (by omega) h6_7
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc8) hpc8
      (by decide)
      ((hr8 .x5).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
        ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans
          ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))
      (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc9) hpc9
      (pcAt_jl base (by omega) (by decide) (by decide))
  have h28_val : s7.getReg .x28 = rdW s0 (src + 8 * (w + j)) := by
    rw [hr7 .x28 (by decide), hr6 .x28 (by decide), hx28_5]
    have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have : rdW s4 (src + 8 * (w + j)) = rdW s (src + 8 * (w + j)) := by unfold rdW MachineState.getMem; rw [hm40]
    rw [this]
    exact hmem (src + 8 * (w + j)) (by omega) (by rcases hdisj with rfl | h | h <;> omega)
  have hmem_s10 : ∀ a, a < 2 ^ 64 →
      rdW s10 a = if a = dst + 8 * j then rdW s0 (src + 8 * (w + j)) else rdW s a := by
    intro a ha
    have h108 : rdW s10 a = rdW s8 a := by unfold rdW MachineState.getMem; rw [hm10, hm9]
    rw [h108]
    by_cases heq : a = dst + 8 * j
    · subst heq; simp only [↓reduceIte]; exact hm8_eq.trans h28_val
    · simp only [heq, ↓reduceIte]
      rw [hm8_oth a ha heq]; unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  refine ⟨s10, ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10,
    hpc10, (hr10 .x5).trans hx5_9,
    fun r hnt_r =>
      (hr10 r).trans ((hr9 r (notTemp_ne_x5 hnt_r)).trans ((hr8 r).trans ((hr7 r (notTemp_ne_x6 hnt_r)).trans
        ((hr6 r (notTemp_ne_x6 hnt_r)).trans ((hr5 r (notTemp_ne_x28 hnt_r)).trans
          ((hr4 r (notTemp_ne_x6 hnt_r)).trans ((hr3 r (notTemp_ne_x6 hnt_r)).trans
            ((hr2 r (notTemp_ne_x6 hnt_r)).trans ((hr1 r).trans (hreg r hnt_r)))))))))),
    fun a ha hdisj_a => by rw [hmem_s10 a ha, if_neg (by omega)]; exact hmem a ha (by omega),
    fun t ht => by
      rw [hmem_s10 (dst + 8 * t) (by omega)]
      by_cases htj : t = j
      · subst htj; rw [if_pos rfl]
      · rw [if_neg (by omega)]; exact hlo t (by omega)⟩

private theorem biSar_bit_step {regions : MemoryRegions} {image : Image}
    {base dst src L w b j : Nat} {s0 s : State}
    (hslice : SliceAt image base biSarBitsCode)
    (hdst : BufOk regions image dst L true)
    (hsrc : BufOk regions image src L false)
    (hw : w < L) (hb1 : 1 ≤ b) (hb64 : b < 64) (hj : j < L - w - 1) (hL : L < 2 ^ 56)
    (hdisj : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hpc : s.pc = pcAt (base + 23))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 j)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 w)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 b)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (L - w - 1))
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 (64 - b))
    (hreg : ∀ r, IsNotTemp r → s.getReg r = s0.getReg r)
    (hmem : MemOnlyIn s0 s dst (dst + 8 * j))
    (hlo : ∀ t < j, rdW s (dst + 8 * t) =
      (rdW s0 (src + 8 * (w + t)) >>> b) ||| (rdW s0 (src + 8 * (w + t + 1)) <<< (64 - b))) :
    ∃ s' : State, GuardedRuns regions image s s' 14 14 ∧
      s'.pc = pcAt (base + 23) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (j + 1) ∧
      s'.getReg .x30 = BitVec.ofNat 64 (L - w - 1) ∧
      s'.getReg .x31 = BitVec.ofNat 64 (64 - b) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 s' dst (dst + 8 * (j + 1)) ∧
      (∀ t < j + 1, rdW s' (dst + 8 * t) =
        (rdW s0 (src + 8 * (w + t)) >>> b) ||| (rdW s0 (src + 8 * (w + t + 1)) <<< (64 - b))) := by
  have hdst_lt := hdst.lt_pow64
  have hsrc_lt := hsrc.lt_pow64
  have hnt : (s.getReg .x5).toNat < (s.getReg .x30).toNat := by
    rw [hx5, hx30, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpc) hpc hnt
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpc3) hpc3 (by decide)
  have h6_2 : s2.getReg .x6 = BitVec.ofNat 64 (w + j) := by
    rw [hx6_2, hr1 .x5, hx5, hr1 .x14, hx14, bv64_add, Nat.add_comm]
  have h6_3 : s3.getReg .x6 = BitVec.ofNat 64 (8 * (w + j)) := by
    rw [hx6_3, h6_2]; exact slli3_eq_mul8 (by omega)
  have h6_4_raw : s4.getReg .x6 = BitVec.ofNat 64 (src + 8 * (w + j)) := by
    rw [hx6_4, hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11, hx11, h6_3, bv64_add]
  have h6_4_0 : s4.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * (w + j)) := by
    rw [h6_4_raw, sext12_zero, BitVec.add_zero]
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc4) hpc4
      hsrc (by omega) h6_4_0 (by decide)
  have h6_5_8 : s5.getReg .x6 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (src + 8 * (w + j + 1)) := by
    rw [hr5 .x6 (by decide), h6_4_raw, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
    rfl
  obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpc5) hpc5
      hsrc (by omega) h6_5_8 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ :=
    step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpc10) hpc10 (by decide)
  have h5_at9 : s9.getReg .x5 = BitVec.ofNat 64 j := by
    rw [hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5 (by decide),
        hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5, hx5]
  have h6_10 : s10.getReg .x6 = BitVec.ofNat 64 (8 * j) := by
    rw [hx6_10, h5_at9]; exact slli3_eq_mul8 (by omega)
  have h6_11 : s11.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * j) := by
    rw [sext12_zero, BitVec.add_zero, hx6_11,
        hr10 .x10 (by decide), hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide),
        hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide),
        hr2 .x10 (by decide), hr1 .x10, hx10, h6_10, bv64_add]
  obtain ⟨s12, r12, hpc12, hm12_eq, hm12_oth, hr12⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpc11) hpc11
      hdst (by omega) h6_11
  obtain ⟨s13, r13, hpc13, hm13, hx5_13, hr13⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpc12) hpc12
      (by decide)
      ((hr12 .x5).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans h5_at9)))
      (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hr14⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpc13) hpc13
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hlo_rd : rdW s4 (src + 8 * (w + j)) = rdW s0 (src + 8 * (w + j)) := by
    have : rdW s4 (src + 8 * (w + j)) = rdW s (src + 8 * (w + j)) := by unfold rdW MachineState.getMem; rw [hm40]
    rw [this]; exact hmem (src + 8 * (w + j)) (by omega) (by rcases hdisj with rfl | h | h <;> omega)
  have hhi_rd : rdW s5 (src + 8 * (w + j + 1)) = rdW s0 (src + 8 * (w + j + 1)) := by
    have : rdW s5 (src + 8 * (w + j + 1)) = rdW s (src + 8 * (w + j + 1)) := by
      unfold rdW MachineState.getMem; rw [hm5, hm40]
    rw [this]; exact hmem (src + 8 * (w + j + 1)) (by omega) (by rcases hdisj with rfl | h | h <;> omega)
  have h15_6 : (s6.getReg .x15).toNat % 64 = b := by
    rw [hr6 .x15 (by decide), hr5 .x15 (by decide), hr4 .x15 (by decide), hr3 .x15 (by decide),
        hr2 .x15 (by decide), hr1 .x15, hx15, bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hb64]
  have h31_7 : (s7.getReg .x31).toNat % 64 = 64 - b := by
    rw [hr7 .x31 (by decide), hr6 .x31 (by decide), hr5 .x31 (by decide), hr4 .x31 (by decide),
        hr3 .x31 (by decide), hr2 .x31 (by decide), hr1 .x31, hx31, bv64_toNat_eq (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have h28_11 : s11.getReg .x28 =
      (rdW s0 (src + 8 * (w + j)) >>> b) ||| (rdW s0 (src + 8 * (w + j + 1)) <<< (64 - b)) := by
    rw [hr11 .x28 (by decide), hr10 .x28 (by decide), hx28_9,
        hr8 .x28 (by decide), hx28_7, hr6 .x28 (by decide), hx28_5, hlo_rd, h15_6,
        hx29_8, hr7 .x29 (by decide), hx29_6, hhi_rd, h31_7]
  have hmem_s14 : ∀ a, a < 2 ^ 64 →
      rdW s14 a = if a = dst + 8 * j then
        (rdW s0 (src + 8 * (w + j)) >>> b) ||| (rdW s0 (src + 8 * (w + j + 1)) <<< (64 - b))
      else rdW s a := by
    intro a ha
    have h1412 : rdW s14 a = rdW s12 a := by unfold rdW MachineState.getMem; rw [hm14, hm13]
    rw [h1412]
    by_cases heq : a = dst + 8 * j
    · subst heq; simp only [↓reduceIte]; exact hm12_eq.trans h28_11
    · simp only [heq, ↓reduceIte]
      rw [hm12_oth a ha heq]; unfold rdW MachineState.getMem
      rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm40]
  have htot := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14
  refine ⟨s14, htot, hpc14, (hr14 .x5).trans hx5_13,
    by rw [hr14 .x30, hr13 .x30 (by decide), hr12 .x30, hr11 .x30 (by decide), hr10 .x30 (by decide),
           hr9 .x30 (by decide), hr8 .x30 (by decide), hr7 .x30 (by decide), hr6 .x30 (by decide),
           hr5 .x30 (by decide), hr4 .x30 (by decide), hr3 .x30 (by decide), hr2 .x30 (by decide),
           hr1 .x30, hx30],
    by rw [hr14 .x31, hr13 .x31 (by decide), hr12 .x31, hr11 .x31 (by decide), hr10 .x31 (by decide),
           hr9 .x31 (by decide), hr8 .x31 (by decide), hr7 .x31 (by decide), hr6 .x31 (by decide),
           hr5 .x31 (by decide), hr4 .x31 (by decide), hr3 .x31 (by decide), hr2 .x31 (by decide),
           hr1 .x31, hx31],
    fun r hnt_r =>
      (hr14 r).trans ((hr13 r (notTemp_ne_x5 hnt_r)).trans ((hr12 r).trans
        ((hr11 r (notTemp_ne_x6 hnt_r)).trans ((hr10 r (notTemp_ne_x6 hnt_r)).trans
          ((hr9 r (notTemp_ne_x28 hnt_r)).trans ((hr8 r hnt_r.2.2.2.2.1).trans
            ((hr7 r (notTemp_ne_x28 hnt_r)).trans ((hr6 r hnt_r.2.2.2.2.1).trans
              ((hr5 r (notTemp_ne_x28 hnt_r)).trans ((hr4 r (notTemp_ne_x6 hnt_r)).trans
                ((hr3 r (notTemp_ne_x6 hnt_r)).trans ((hr2 r (notTemp_ne_x6 hnt_r)).trans
                  ((hr1 r).trans (hreg r hnt_r)))))))))))))),
    fun a ha hdisj_a => by rw [hmem_s14 a ha, if_neg (by omega)]; exact hmem a ha (by omega),
    fun t ht => by
      rw [hmem_s14 (dst + 8 * t) (by omega)]
      by_cases htj : t = j
      · subst htj; rw [if_pos rfl]
      · rw [if_neg (by omega)]; exact hlo t (by omega)⟩

private theorem biSar_top_step {regions : MemoryRegions} {image : Image}
    {base dst src L w b : Nat} {s0 s : State}
    (hslice : SliceAt image base biSarBitsCode)
    (hdst : BufOk regions image dst L true)
    (hsrc : BufOk regions image src L false)
    (hw : w < L) (hb64 : b < 64) (hL : L < 2 ^ 56)
    (hdisj : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hpc : s.pc = pcAt (base + 37))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (L - w - 1))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 b)
    (hreg : ∀ r, IsNotTemp r → s.getReg r = s0.getReg r)
    (hmem : MemOnlyIn s0 s dst (dst + 8 * (L - w - 1))) :
    ∃ s' : State, GuardedRuns regions image s s' 9 9 ∧
      s'.pc = pcAt (base + 46) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (L - w) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 s' dst (dst + 8 * (L - w)) ∧
      rdW s' (dst + 8 * (L - w - 1)) = BitVec.sshiftRight (rdW s0 (src + 8 * (L - 1))) b ∧
      (∀ a, a < 2 ^ 64 → a ≠ dst + 8 * (L - w - 1) → rdW s' a = rdW s a) := by
  have hdst_lt := hdst.lt_pow64
  have hsrc_lt := hsrc.lt_pow64
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpc2) hpc2 (by decide)
  have h6_1 : s1.getReg .x6 = BitVec.ofNat 64 (L - 1) := by
    rw [hx6_1, hx12]; exact bv64_sub_one (by omega) (by omega)
  have h6_2 : s2.getReg .x6 = BitVec.ofNat 64 (8 * (L - 1)) := by
    rw [hx6_2, h6_1]; exact slli3_eq_mul8 (by omega)
  have h6_3 : s3.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * (L - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx6_3, hr2 .x11 (by decide), hr1 .x11 (by decide), hx11, h6_2, bv64_add]
  obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpc3) hpc3
      hsrc (by omega) h6_3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ :=
    step_sra_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpc6) hpc6 (by decide)
  have h5_5 : s5.getReg .x5 = BitVec.ofNat 64 (L - w - 1) := by
    rw [hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide),
        hr1 .x5 (by decide), hx5]
  have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 (8 * (L - w - 1)) := by
    rw [hx6_6, h5_5]; exact slli3_eq_mul8 (by omega)
  have h6_7 : s7.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * (L - w - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx6_7, hr6 .x10 (by decide), hr5 .x10 (by decide),
        hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide),
        hx10, h6_6, bv64_add]
  obtain ⟨s8, r8, hpc8, hm8_eq, hm8_oth, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpc7) hpc7
      hdst (by omega) h6_7
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpc8) hpc8
      (by decide) ((hr8 .x5).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans h5_5)))
      (by decide)
  have htop_rd : rdW s3 (src + 8 * (L - 1)) = rdW s0 (src + 8 * (L - 1)) := by
    have hm30 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have : rdW s3 (src + 8 * (L - 1)) = rdW s (src + 8 * (L - 1)) := by unfold rdW MachineState.getMem; rw [hm30]
    rw [this]
    exact hmem (src + 8 * (L - 1)) (by omega) (by rcases hdisj with rfl | h | h <;> omega)
  have h15_4 : (s4.getReg .x15).toNat % 64 = b := by
    rw [hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15 (by decide),
        hx15, bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hb64]
  have h28_7 : s7.getReg .x28 = BitVec.sshiftRight (rdW s0 (src + 8 * (L - 1))) b := by
    rw [hr7 .x28 (by decide), hr6 .x28 (by decide), hx28_5, hx28_4, htop_rd, h15_4]
  have hmem_oth : ∀ a, a < 2 ^ 64 → a ≠ dst + 8 * (L - w - 1) → rdW s9 a = rdW s a := by
    intro a ha hne
    have h98 : rdW s9 a = rdW s8 a := by unfold rdW MachineState.getMem; rw [hm9]
    rw [h98, hm8_oth a ha hne]; unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  refine ⟨s9, (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9,
    hpc9, by rw [hx5_9, show L - w - 1 + 1 = L - w by omega],
    fun r hnt_r =>
      (hr9 r (notTemp_ne_x5 hnt_r)).trans ((hr8 r).trans ((hr7 r (notTemp_ne_x6 hnt_r)).trans
        ((hr6 r (notTemp_ne_x6 hnt_r)).trans ((hr5 r (notTemp_ne_x28 hnt_r)).trans
          ((hr4 r (notTemp_ne_x28 hnt_r)).trans ((hr3 r (notTemp_ne_x6 hnt_r)).trans
            ((hr2 r (notTemp_ne_x6 hnt_r)).trans ((hr1 r (notTemp_ne_x6 hnt_r)).trans (hreg r hnt_r))))))))),
    fun a ha hdisj_a => by rw [hmem_oth a ha (by omega)]; exact hmem a ha (by omega),
    by
      have h98 : rdW s9 (dst + 8 * (L - w - 1)) = rdW s8 (dst + 8 * (L - w - 1)) := by
        unfold rdW MachineState.getMem; rw [hm9]
      rw [h98]; exact hm8_eq.trans h28_7,
    hmem_oth⟩

private theorem biSar_fill_step {regions : MemoryRegions} {image : Image}
    {base dst L j : Nat} {sgn : BitVec 64} {s0 s : State}
    (hslice : SliceAt image base biSarBitsCode)
    (hdst : BufOk regions image dst L true)
    (hj : j < L) (hL : L < 2 ^ 56)
    (hpc : s.pc = pcAt (base + 46))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 j)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L)
    (hx17 : s.getReg .x17 = sgn)
    (hreg : ∀ r, IsNotTemp r → s.getReg r = s0.getReg r)
    (hmem : MemOnlyIn s0 s dst (dst + 8 * j)) :
    ∃ s' : State, GuardedRuns regions image s s' 6 6 ∧
      s'.pc = pcAt (base + 46) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (j + 1) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 s' dst (dst + 8 * (j + 1)) ∧
      rdW s' (dst + 8 * j) = sgn ∧
      (∀ a, a < 2 ^ 64 → a ≠ dst + 8 * j → rdW s' a = rdW s a) := by
  have hdst_lt := hdst.lt_pow64
  have hnt : (s.getReg .x5).toNat < (s.getReg .x12).toNat := by
    rw [hx5, hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by decide) hpc) hpc hnt
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by decide) hpc2) hpc2 (by decide)
  have h6_2 : s2.getReg .x6 = BitVec.ofNat 64 (8 * j) := by
    rw [hx6_2, hr1 .x5, hx5]; exact slli3_eq_mul8 (by omega)
  have h6_3 : s3.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * j) := by
    rw [sext12_zero, BitVec.add_zero, hx6_3, hr2 .x10 (by decide), hr1 .x10, hx10, h6_2, bv64_add]
  obtain ⟨s4, r4, hpc4, hm4_eq, hm4_oth, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by decide) hpc3) hpc3
      hdst hj h6_3
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by decide) hpc4) hpc4
      (by decide)
      ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))
      (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by decide) hpc5) hpc5
      (pcAt_jl base (by omega) (by decide) (by decide))
  have h17_3 : s3.getReg .x17 = sgn := by
    rw [hr3 .x17 (by decide), hr2 .x17 (by decide), hr1 .x17, hx17]
  have hmem_oth : ∀ a, a < 2 ^ 64 → a ≠ dst + 8 * j → rdW s6 a = rdW s a := by
    intro a ha hne
    have h64 : rdW s6 a = rdW s4 a := by unfold rdW MachineState.getMem; rw [hm6, hm5]
    rw [h64, hm4_oth a ha hne]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
  refine ⟨s6, ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6,
    hpc6, (hr6 .x5).trans hx5_5,
    fun r hnt_r =>
      (hr6 r).trans ((hr5 r (notTemp_ne_x5 hnt_r)).trans ((hr4 r).trans
        ((hr3 r (notTemp_ne_x6 hnt_r)).trans ((hr2 r (notTemp_ne_x6 hnt_r)).trans
          ((hr1 r).trans (hreg r hnt_r)))))),
    fun a ha hdisj => by rw [hmem_oth a ha (by omega)]; exact hmem a ha (by omega),
    by
      have h64 : rdW s6 (dst + 8 * j) = rdW s4 (dst + 8 * j) := by
        unfold rdW MachineState.getMem; rw [hm6, hm5]
      rw [h64]; exact hm4_eq.trans h17_3,
    hmem_oth⟩

/-- Complete relocatable specification of `biSarBitsCode` (53 instrs, `≤ 14 * L + 26` cycles):
exact Euclidean signed arithmetic right-shift `getS sf dst L = getS s0 src L / (2 : Int) ^ shiftBits`
for ANY `0 ≤ shiftBits < 64 * L`, disjoint OR in-place! -/
theorem biSarBits_spec {regions : MemoryRegions} {image : Image}
    {base dst src L sh ret : Nat} {s0 : State}
    (hslice : SliceAt image base biSarBitsCode)
    (hdst : BufOk regions image dst L true)
    (hsrc : BufOk regions image src L false)
    (hL1 : 1 ≤ L) (hL : L < 2 ^ 56) (hsh : sh < 64 * L)
    (hdisj : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base)
    (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 L)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 sh) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (14 * L + 26) (14 * L + 26) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s0 sf dst (dst + 8 * L) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      getS sf dst L = getS s0 src L / (2 : Int) ^ sh := by
  set w := sh / 64
  set b := sh % 64
  set k := L - w
  set sgn := BitVec.sshiftRight (rdW s0 (src + 8 * (L - 1))) 63
  have hw : w < L := by omega
  have hb64 : b < 64 := Nat.mod_lt sh (by decide)
  have hdst_lt := hdst.lt_pow64
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hx14_9, hx15_9, hx16_9, hx17_9, hreg9⟩ :=
    biSar_setup hslice hsrc hL1 hL hsh hpc hx11 hx12 hx13
  have hmem_s0_s9 : ∀ {st : State} {lo hi : Nat}, MemOnlyIn s0 st lo hi → MemOnlyIn s9 st lo hi :=
    fun h => (MemOnlyIn.of_mem_eq hm9.symm _ _).trans h
  have hmem_s9_s0 : ∀ {st : State} {lo hi : Nat}, MemOnlyIn s9 st lo hi → MemOnlyIn s0 st lo hi :=
    fun h => (MemOnlyIn.of_mem_eq hm9 _ _).trans h
  have hrd_s9 : ∀ a, rdW s9 a = rdW s0 a := fun a => by unfold rdW MachineState.getMem; rw [hm9]
  -- Helper to run the common sign-fill tail from pc = base + 46 with x5 = k
  have htail_run : ∀ (sm : State) (st_pre : Nat),
      GuardedRunsLe regions image s0 sm st_pre st_pre →
      st_pre ≤ 14 * k + 24 →
      sm.pc = pcAt (base + 46) →
      sm.getReg .x5 = BitVec.ofNat 64 k →
      (∀ r, IsNotTemp r → sm.getReg r = s9.getReg r) →
      MemOnlyIn s0 sm dst (dst + 8 * k) →
      getS sm dst k = getS s0 src L / (2 : Int) ^ sh →
      BitVec.sshiftRight (rdW sm (dst + 8 * (k - 1))) 63 = sgn →
      ∃ sf : State, GuardedRunsLe regions image s0 sf (14 * L + 26) (14 * L + 26) ∧
        sf.pc = pcAt ret ∧
        MemOnlyIn s0 sf dst (dst + 8 * L) ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        getS sf dst L = getS s0 src L / (2 : Int) ^ sh := by
    intro sm st_pre rm hst_pre hpcm hx5m hregm hmemm hgetm htopm
    have hfill : ∀ d ≤ w, ∃ sk : State, GuardedRuns regions image sm sk (6 * d) (6 * d) ∧
        sk.pc = pcAt (base + 46) ∧
        sk.getReg .x5 = BitVec.ofNat 64 (k + d) ∧
        (∀ r, IsNotTemp r → sk.getReg r = s9.getReg r) ∧
        MemOnlyIn s0 sk dst (dst + 8 * (k + d)) ∧
        (∀ t < k, rdW sk (dst + 8 * t) = rdW sm (dst + 8 * t)) ∧
        (∀ t, k ≤ t → t < k + d → rdW sk (dst + 8 * t) = sgn) := by
      intro d
      induction d with
      | zero =>
        intro _
        exact ⟨sm, GuardedRuns.zero _ _ _, hpcm, hx5m, hregm, hmemm, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
      | succ d ih =>
        intro hd
        obtain ⟨sk, rk, hpck, hx5k, hregk, hmemk, hlok, hhik⟩ := ih (by omega)
        obtain ⟨sk1, rstep, hpck1, hx5k1, hregk1, hmemk1, hwr, hoth⟩ :=
          biSar_fill_step hslice hdst (by omega) hL hpck hx5k
            ((hregk .x10 (by decide)).trans ((hreg9 .x10 (by decide)).trans hx10))
            ((hregk .x12 (by decide)).trans ((hreg9 .x12 (by decide)).trans hx12))
            ((hregk .x17 (by decide)).trans hx17_9) hregk (hmem_s0_s9 hmemk)
        refine ⟨sk1, by simpa only [Nat.mul_succ] using rk.thenDo rstep, hpck1,
          by rwa [show k + (d + 1) = k + d + 1 by omega], hregk1,
          by rw [show k + (d + 1) = k + d + 1 by omega]; exact hmem_s9_s0 hmemk1,
          fun t ht => by rw [hoth (dst + 8 * t) (by omega) (by omega)]; exact hlok t ht,
          fun t h1 h2 => by
            by_cases hte : t = k + d
            · subst hte; exact hwr
            · rw [hoth (dst + 8 * t) (by omega) (by omega)]; exact hhik t h1 (by omega)⟩
    obtain ⟨sf0, rfill, hpcf0, hx5f0, hregf0, hmemf0, hlof0, hhif0⟩ := hfill w le_rfl
    rw [show k + w = L by omega] at hx5f0 hmemf0 hhif0
    have hge : (sf0.getReg .x12).toNat ≤ (sf0.getReg .x5).toNat := by
      rw [hx5f0, (hregf0 .x12 (by decide)).trans ((hreg9 .x12 (by decide)).trans hx12)]
    obtain ⟨sf1, rf1, hpcf1, hmf1, hrf1⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by decide) hpcf0) hpcf0 hge
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rf2, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by decide) hpcf1) hpcf1
        ((hrf1 .x1).trans ((hregf0 .x1 (by decide)).trans ((hreg9 .x1 (by decide)).trans hra))) hret
    have htot := ((rm.thenDo (GuardedRunsLe.of_exact rfill)).thenDo (GuardedRunsLe.of_exact rf1)).thenDo
      (GuardedRunsLe.of_exact rf2)
    have hmem_sf : sf.mem = sf0.mem := hmf.trans hmf1
    have hsext := getS_signExtend_eq (s := sm) (s' := sf) (dst := dst) (src := dst) (L1 := k) (L2 := L)
      (by omega) (by omega)
      (fun t ht => by
        have : rdW sf (dst + 8 * t) = rdW sf0 (dst + 8 * t) := by unfold rdW MachineState.getMem; rw [hmem_sf]
        rw [this]; exact hlof0 t ht)
      (fun t h1 h2 => by
        have : rdW sf (dst + 8 * t) = rdW sf0 (dst + 8 * t) := by unfold rdW MachineState.getMem; rw [hmem_sf]
        rw [this, hhif0 t h1 h2, htopm])
    exact ⟨sf, htot.mono (by omega) (by omega), hpcf,
      hmemf0.trans (MemOnlyIn.of_mem_eq hmem_sf _ _),
      fun r hcs => (hrf r).trans ((hrf1 r).trans
        ((hregf0 r (isCalleeSaved_isNotTemp hcs)).trans (hreg9 r (isCalleeSaved_isSarPreserved hcs)))),
      hsext.trans hgetm⟩
  -- Branch on `b = 0` vs `1 ≤ b < 64`
  by_cases hb0 : b = 0
  · have hbe : s9.getReg .x15 = s9.getReg .x0 := by
      rw [hx15_9, show sh % 64 = 0 from hb0, getReg_x0]
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 hbe
    have hloop : ∀ n ≤ k, ∃ sn : State, GuardedRuns regions image s10 sn (10 * n) (10 * n) ∧
        sn.pc = pcAt (base + 10) ∧
        sn.getReg .x5 = BitVec.ofNat 64 n ∧
        (∀ r, IsNotTemp r → sn.getReg r = s9.getReg r) ∧
        MemOnlyIn s0 sn dst (dst + 8 * n) ∧
        (∀ t < n, rdW sn (dst + 8 * t) = rdW s0 (src + 8 * (w + t))) := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨s10, GuardedRuns.zero _ _ _, hpc10, (hr10 .x5).trans hx5_9,
          fun r _ => hr10 r, MemOnlyIn.of_mem_eq (hm10.trans hm9) _ _,
          fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
      | succ n ih =>
        intro hn
        obtain ⟨sn, rn, hpcn, hx5n, hregn, hmemn, hlon⟩ := ih (by omega)
        obtain ⟨sn1, rstep, hpcn1, hx5n1, hregn1, hmemn1, hlon1⟩ :=
          biSar_word_step hslice hdst hsrc hw (by omega) hL hdisj hpcn hx5n
            ((hregn .x10 (by decide)).trans ((hreg9 .x10 (by decide)).trans hx10))
            ((hregn .x11 (by decide)).trans ((hreg9 .x11 (by decide)).trans hx11))
            ((hregn .x14 (by decide)).trans hx14_9)
            ((hregn .x16 (by decide)).trans hx16_9)
            hregn (hmem_s0_s9 hmemn) (fun t ht => (hlon t ht).trans (hrd_s9 _).symm)
        exact ⟨sn1, by simpa only [Nat.mul_succ] using rn.thenDo rstep, hpcn1, hx5n1, hregn1,
          hmem_s9_s0 hmemn1, fun t ht => (hlon1 t ht).trans (hrd_s9 _)⟩
    obtain ⟨sc, rloop, hpcc, hx5c, hregc, hmemc, hloc⟩ := hloop k le_rfl
    have hge : (sc.getReg .x16).toNat ≤ (sc.getReg .x5).toNat := by
      rw [hx5c, (hregc .x16 (by decide)).trans hx16_9]
    obtain ⟨sm, rm, hpcm, hmm, hrm⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpcc) hpcc hge
        (pcAt_br base (by omega) (by decide) (by decide))
    have hsh_eq : sh = 64 * w := by omega
    have hgetm : getS sm dst k = getS s0 src L / (2 : Int) ^ sh := by
      rw [hsh_eq, ← getS_word_shift s0 src L w hw]
      exact getS_signExtend_eq (L1 := k) (L2 := k) (by omega) le_rfl
        (fun t ht => by
          have : rdW sm (dst + 8 * t) = rdW sc (dst + 8 * t) := by unfold rdW MachineState.getMem; rw [hmm]
          rw [this, hloc t ht, show src + 8 * w + 8 * t = src + 8 * (w + t) by omega])
        (fun _ h1 h2 => by omega)
    have htopm : BitVec.sshiftRight (rdW sm (dst + 8 * (k - 1))) 63 = sgn := by
      have : rdW sm (dst + 8 * (k - 1)) = rdW sc (dst + 8 * (k - 1)) := by unfold rdW MachineState.getMem; rw [hmm]
      rw [this, hloc (k - 1) (by omega), show w + (k - 1) = L - 1 by omega]
    exact htail_run sm (9 + 1 + 10 * k + 1)
      (GuardedRunsLe.of_exact (((r9.thenDo r10).thenDo rloop).thenDo rm)) (by omega)
      hpcm ((hrm .x5).trans hx5c) (fun r hnt => (hrm r).trans (hregc r hnt))
      (hmemc.trans (MemOnlyIn.of_mem_eq hmm _ _)) hgetm htopm
  · have hb1 : 1 ≤ b := by omega
    have hne : s9.getReg .x15 ≠ s9.getReg .x0 := by
      rw [hx15_9, getReg_x0]
      intro he; have := congrArg BitVec.toNat he
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨s20, r20, hpc20, hm20, hr20⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 hne
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨s21, r21, hpc21, hm21, hx31_21, hr21⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc20) hpc20 (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx31_22, hr22⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc21) hpc21 (by decide)
    obtain ⟨s23, r23, hpc23, hm23, hx30_23, hr23⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc22) hpc22 (by decide)
    have hx31_val : s23.getReg .x31 = BitVec.ofNat 64 (64 - b) := by
      rw [hr23 .x31 (by decide), hx31_22, hx31_21, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide,
          hr21 .x15 (by decide), hr20 .x15, hx15_9]
      exact bv64_sub_ofNat (by omega) (by decide)
    have hx30_val : s23.getReg .x30 = BitVec.ofNat 64 (k - 1) := by
      rw [hx30_23, hr22 .x16 (by decide), hr21 .x16 (by decide), hr20 .x16, hx16_9]
      exact bv64_sub_one (by omega) (by omega)
    have hx5_23 : s23.getReg .x5 = BitVec.ofNat 64 0 := by
      rw [hr23 .x5 (by decide), hr22 .x5 (by decide), hr21 .x5 (by decide), hr20 .x5, hx5_9]
    have hreg23 : ∀ r, IsNotTemp r → s23.getReg r = s9.getReg r := fun r hnt =>
      (hr23 r hnt.2.2.2.2.2.1).trans ((hr22 r hnt.2.2.2.2.2.2).trans
        ((hr21 r hnt.2.2.2.2.2.2).trans (hr20 r)))
    have hm23_0 : s23.mem = s0.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans hm9)))
    have hloop : ∀ n ≤ k - 1, ∃ sn : State, GuardedRuns regions image s23 sn (14 * n) (14 * n) ∧
        sn.pc = pcAt (base + 23) ∧
        sn.getReg .x5 = BitVec.ofNat 64 n ∧
        sn.getReg .x30 = BitVec.ofNat 64 (k - 1) ∧
        sn.getReg .x31 = BitVec.ofNat 64 (64 - b) ∧
        (∀ r, IsNotTemp r → sn.getReg r = s9.getReg r) ∧
        MemOnlyIn s0 sn dst (dst + 8 * n) ∧
        (∀ t < n, rdW sn (dst + 8 * t) =
          (rdW s0 (src + 8 * (w + t)) >>> b) ||| (rdW s0 (src + 8 * (w + t + 1)) <<< (64 - b))) := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨s23, GuardedRuns.zero _ _ _, hpc23, hx5_23, hx30_val, hx31_val, hreg23,
          MemOnlyIn.of_mem_eq hm23_0 _ _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
      | succ n ih =>
        intro hn
        obtain ⟨sn, rn, hpcn, hx5n, hx30n, hx31n, hregn, hmemn, hlon⟩ := ih (by omega)
        obtain ⟨sn1, rstep, hpcn1, hx5n1, hx30n1, hx31n1, hregn1, hmemn1, hlon1⟩ :=
          biSar_bit_step hslice hdst hsrc hw hb1 hb64 (by omega) hL hdisj hpcn hx5n
            ((hregn .x10 (by decide)).trans ((hreg9 .x10 (by decide)).trans hx10))
            ((hregn .x11 (by decide)).trans ((hreg9 .x11 (by decide)).trans hx11))
            ((hregn .x14 (by decide)).trans hx14_9)
            ((hregn .x15 (by decide)).trans hx15_9)
            hx30n hx31n hregn (hmem_s0_s9 hmemn)
            (fun t ht => by rw [hlon t ht, hrd_s9, hrd_s9])
        exact ⟨sn1, by simpa only [Nat.mul_succ] using rn.thenDo rstep,
          hpcn1, hx5n1, hx30n1, hx31n1, hregn1, hmem_s9_s0 hmemn1,
          fun t ht => by rw [hlon1 t ht, hrd_s9, hrd_s9]⟩
    obtain ⟨sc, rloop, hpcc, hx5c, hx30c, _, hregc, hmemc, hloc⟩ := hloop (k - 1) le_rfl
    have hge : (sc.getReg .x30).toNat ≤ (sc.getReg .x5).toNat := by rw [hx5c, hx30c]
    obtain ⟨s37, r37, hpc37, hm37, hr37⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpcc) hpcc hge
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sm, rtop, hpcm, hx5m, hregm, hmemm, htop_wr, htop_oth⟩ :=
      biSar_top_step hslice hdst hsrc hw hb64 hL hdisj hpc37
        ((hr37 .x5).trans hx5c)
        ((hr37 .x10).trans ((hregc .x10 (by decide)).trans ((hreg9 .x10 (by decide)).trans hx10)))
        ((hr37 .x11).trans ((hregc .x11 (by decide)).trans ((hreg9 .x11 (by decide)).trans hx11)))
        ((hr37 .x12).trans ((hregc .x12 (by decide)).trans ((hreg9 .x12 (by decide)).trans hx12)))
        ((hr37 .x15).trans ((hregc .x15 (by decide)).trans hx15_9))
        (fun r hnt => (hr37 r).trans (hregc r hnt))
        (hmem_s0_s9 (hmemc.trans (MemOnlyIn.of_mem_eq hm37 _ _)))
    have hgetm : getS sm dst k = getS s0 src L / (2 : Int) ^ sh := by
      have hsh_eq : (2 : Int) ^ sh = (2 : Int) ^ (64 * w) * (2 : Int) ^ b := by
        rw [← pow_add, show 64 * w + b = sh by omega]
      rw [hsh_eq, ← Int.ediv_ediv_of_nonneg (x := getS s0 src L) (y := (2 : Int) ^ (64 * w)) (z := (2 : Int) ^ b)
            (hy := pow_nonneg (by decide) _),
          ← getS_word_shift s0 src L w hw]
      refine getS_bit_shift (p := src + 8 * w) (by omega) hb1 hb64 ?_ ?_
      · intro t ht
        rw [htop_oth (dst + 8 * t) (by omega) (by omega)]
        have : rdW s37 (dst + 8 * t) = rdW sc (dst + 8 * t) := by unfold rdW MachineState.getMem; rw [hm37]
        rw [this, hloc t ht,
            show src + 8 * w + 8 * t = src + 8 * (w + t) by omega,
            show src + 8 * w + 8 * (t + 1) = src + 8 * (w + t + 1) by omega]
      · rw [htop_wr, hrd_s9, show src + 8 * w + 8 * (k - 1) = src + 8 * (L - 1) by omega]
    have htopm : BitVec.sshiftRight (rdW sm (dst + 8 * (k - 1))) 63 = sgn := by
      rw [htop_wr, hrd_s9]; exact bv64_sshiftRight_srai63 _ hb64
    have rpre := ((((((r9.thenDo r20).thenDo r21).thenDo r22).thenDo r23).thenDo rloop).thenDo r37).thenDo rtop
    exact htail_run sm (9 + 1 + 1 + 1 + 1 + 14 * (k - 1) + 1 + 9)
      (GuardedRunsLe.of_exact rpre) (by omega)
      hpcm hx5m hregm (hmem_s9_s0 hmemm) hgetm htopm

end Submission.Step0
