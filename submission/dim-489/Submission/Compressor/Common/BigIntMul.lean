import Submission.Compressor.Common.StepLib

/-!
# Verified Relocatable Multi-Limb Multiplication (`biMulUCode`, `biMulSCode`)

Zero global headers, zero scratch buffers, zero hardcoded PCs, 100% relocatable via `SliceAt`:
- `biMulUCode` (41 instrs): unsigned `L × L → 2L` schoolbook multiplication,
  `getU s' dst (2 * L) = getU s pa L * getU s pb L`.
- `biMulSCode` (91 instrs): signed two's-complement `L × L → 2L` multiplication,
  `getS s' dst (2 * L) = getS s pa L * getS s pb L` for ALL signed `L`-limb inputs
  (including `-2^(64*L - 1)`), constructed by composing `biMulUCore` + two conditional
  in-place upper-half subtractions via `SliceAt.append`!

Both routines preserve `IsCalleeSaved` (`ra, s0..s11`), touch ONLY `MemOnlyIn s s' dst (dst + 16*L)`,
and return via `JALR x0, x1, 0`.
-/

namespace Compressor.Common

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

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

-- =====================================================================
-- Section 1: Single-limb MAC & Borrow Helpers
-- =====================================================================

private theorem mul_mac_step (ai bj old carry : BitVec 64) :
    let lo  := ai * bj
    let hi  := rv64_mulhu ai bj
    let s1  := old + lo
    let c1  := if BitVec.ult s1 old then 1#64 else 0#64
    let s2  := s1 + carry
    let c2  := if BitVec.ult s2 s1 then 1#64 else 0#64
    let cout := hi + c1 + c2
    cout.toNat = hi.toNat + c1.toNat + c2.toNat ∧
    s2.toNat + cout.toNat * 2 ^ 64 = ai.toNat * bj.toNat + old.toNat + carry.toNat := by
  dsimp only
  have hai := ai.isLt; have hbj := bj.isLt; have hold := old.isLt; have hcar := carry.isLt
  have hmul := rv64_mul_mulhu_combine ai bj
  have h1 : (old + ai * bj).toNat +
      (if BitVec.ult (old + ai * bj) old then 1#64 else 0#64).toNat * 2 ^ 64 =
      old.toNat + (ai * bj).toNat := by
    by_cases h : BitVec.ult (old + ai * bj) old = true
    · simp only [h, ↓reduceIte]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_add] at hlt ⊢; rw [show (1#64).toNat = 1 from rfl]; omega
    · have hf : BitVec.ult (old + ai * bj) old = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hge : old.toNat ≤ (old + ai * bj).toNat :=
        Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_add] at hge ⊢; rw [show (0#64).toNat = 0 from rfl]; omega
  set s1 := old + ai * bj
  have hs1 := s1.isLt
  have h2 : (s1 + carry).toNat +
      (if BitVec.ult (s1 + carry) s1 then 1#64 else 0#64).toNat * 2 ^ 64 =
      s1.toNat + carry.toNat := by
    by_cases h : BitVec.ult (s1 + carry) s1 = true
    · simp only [h, ↓reduceIte]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_add s1 carry] at hlt ⊢; rw [show (1#64).toNat = 1 from rfl]; omega
    · have hf : BitVec.ult (s1 + carry) s1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hge : s1.toNat ≤ (s1 + carry).toNat :=
        Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_add s1 carry] at hge ⊢; rw [show (0#64).toNat = 0 from rfl]; omega
  have hsum : (s1 + carry).toNat +
      ((rv64_mulhu ai bj).toNat +
       (if BitVec.ult s1 old then 1#64 else 0#64).toNat +
       (if BitVec.ult (s1 + carry) s1 then 1#64 else 0#64).toNat) * 2 ^ 64 =
      ai.toNat * bj.toNat + old.toNat + carry.toNat := by
    linarith
  have hbound : ai.toNat * bj.toNat + old.toNat + carry.toNat < 2 ^ 64 * 2 ^ 64 := by nlinarith
  have hcout_lt : (rv64_mulhu ai bj).toNat +
      (if BitVec.ult s1 old then 1#64 else 0#64).toNat +
      (if BitVec.ult (s1 + carry) s1 then 1#64 else 0#64).toNat < 2 ^ 64 := by
    nlinarith
  have hcout_eq : (rv64_mulhu ai bj +
      (if BitVec.ult s1 old then 1#64 else 0#64) +
      (if BitVec.ult (s1 + carry) s1 then 1#64 else 0#64)).toNat =
      (rv64_mulhu ai bj).toNat +
      (if BitVec.ult s1 old then 1#64 else 0#64).toNat +
      (if BitVec.ult (s1 + carry) s1 then 1#64 else 0#64).toNat := by
    simp only [BitVec.toNat_add, Nat.mod_add_mod]
    exact Nat.mod_eq_of_lt hcout_lt
  exact ⟨hcout_eq, by rw [hcout_eq]; exact hsum⟩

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
  set d1 := a - b
  have hd1 := d1.isLt
  have h2 : (d1 - br).toNat + br.toNat =
      d1.toNat + (if BitVec.ult d1 br then 1#64 else 0#64).toNat * 2 ^ 64 := by
    by_cases h : BitVec.ult d1 br = true
    · simp only [h, ↓reduceIte]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
    · have hf : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hge : br.toNat ≤ d1.toNat :=
        Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl]; omega
  by_cases hb1 : BitVec.ult a b = true <;>
  by_cases hb2 : BitVec.ult d1 br = true
  · simp only [hb1, hb2, ↓reduceIte, show (1#64).toNat = 1 from rfl] at h1 h2
    have hlt := (d1 - br).isLt; omega
  · have hb2f : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr hb2
    simp only [hb1, hb2f, Bool.false_eq_true, ↓reduceIte,
      show (1#64 ||| 0#64) = 1#64 by decide, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl] at h1 h2 ⊢
    omega
  · have hb1f : BitVec.ult a b = false := Bool.eq_false_iff.mpr hb1
    simp only [hb1f, hb2, Bool.false_eq_true, ↓reduceIte,
      show (0#64 ||| 1#64) = 1#64 by decide, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl] at h1 h2 ⊢
    omega
  · have hb1f : BitVec.ult a b = false := Bool.eq_false_iff.mpr hb1
    have hb2f : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr hb2
    simp only [hb1f, hb2f, Bool.false_eq_true, ↓reduceIte,
      show (0#64 ||| 0#64) = 0#64 by decide, show (0#64).toNat = 0 from rfl] at h1 h2 ⊢
    omega

/-- Registers preserved by `biMulUCore` and `biSubHiIfNegCode`: `IsCalleeSaved` + args `x10..x13`. -/
def MulPreserved (r : Reg) : Prop :=
  IsCalleeSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13

instance instDecMulPreserved (r : Reg) : Decidable (MulPreserved r) := by
  unfold MulPreserved; infer_instance

-- =====================================================================
-- Section 2: `biMulUCore` (40 instrs) & `biMulUCode` (41 instrs)
-- =====================================================================

/-- Relocatable unsigned `L × L → 2L` schoolbook multiply body (40 instrs, falls through to `base + 40`).
Args: `x10 = dst`, `x11 = pa`, `x12 = pb`, `x13 = L`. Preserves `MulPreserved` (`ra, s0..s11, x10..x13`). -/
def biMulUCore : List Instruction :=
  [ .base (.SLLI  .x14 .x13 (1 : BitVec 6))                    -- 0:  2*L
  , .base (.ADDI  .x5  .x0  (0 : BitVec 12))          -- 1:  k = 0
  , .base (.BGEU  .x5  .x14 (relBranchOff 2 8))       -- 2:  if k >= 2*L goto 8
  , .base (.SLLI  .x6  .x5  (3 : BitVec 6))                    -- 3:  off = 8*k
  , .base (.ADD   .x6  .x10 .x6)                      -- 4:  dst + off
  , .base (.SD    .x6  .x0  (0 : BitVec 12))          -- 5:  dst[k] = 0
  , .base (.ADDI  .x5  .x5  (1 : BitVec 12))          -- 6:  k++
  , .base (.JAL   .x0  (relJalOff 7 2))               -- 7:  goto 2
  , .base (.ADDI  .x14 .x0  (0 : BitVec 12))          -- 8:  i = 0
  , .base (.BGEU  .x14 .x13 (relBranchOff 9 40))      -- 9:  if i >= L goto 40
  , .base (.SLLI  .x5  .x14 (3 : BitVec 6))                    -- 10: 8*i
  , .base (.ADD   .x5  .x11 .x5)                      -- 11: pa + 8*i
  , .base (.LD    .x17 .x5  (0 : BitVec 12))          -- 12: ai = pa[i]
  , .base (.ADDI  .x15 .x0  (0 : BitVec 12))          -- 13: j = 0
  , .base (.ADDI  .x16 .x0  (0 : BitVec 12))          -- 14: carry = 0
  , .base (.BGEU  .x15 .x13 (relBranchOff 15 34))     -- 15: if j >= L goto 34
  , .base (.SLLI  .x5  .x15 (3 : BitVec 6))                    -- 16: 8*j
  , .base (.ADD   .x5  .x12 .x5)                      -- 17: pb + 8*j
  , .base (.LD    .x6  .x5  (0 : BitVec 12))          -- 18: bj = pb[j]
  , .base (.MUL   .x7  .x17 .x6)                      -- 19: lo = ai * bj
  , .base (.MULHU .x28 .x17 .x6)                      -- 20: hi = mulhu(ai, bj)
  , .base (.ADD   .x5  .x14 .x15)                     -- 21: i + j
  , .base (.SLLI  .x5  .x5  (3 : BitVec 6))                    -- 22: 8*(i+j)
  , .base (.ADD   .x5  .x10 .x5)                      -- 23: dptr = dst + 8*(i+j)
  , .base (.LD    .x29 .x5  (0 : BitVec 12))          -- 24: old = dst[i+j]
  , .base (.ADD   .x30 .x29 .x7)                      -- 25: s1 = old + lo
  , .base (.SLTU  .x31 .x30 .x29)                     -- 26: c1 = s1 < old
  , .base (.ADD   .x29 .x30 .x16)                     -- 27: s2 = s1 + carry
  , .base (.SLTU  .x30 .x29 .x30)                     -- 28: c2 = s2 < s1
  , .base (.SD    .x5  .x29 (0 : BitVec 12))          -- 29: dst[i+j] = s2
  , .base (.ADD   .x16 .x28 .x31)                     -- 30: carry' = hi + c1
  , .base (.ADD   .x16 .x16 .x30)                     -- 31: carry' += c2
  , .base (.ADDI  .x15 .x15 (1 : BitVec 12))          -- 32: j++
  , .base (.JAL   .x0  (relJalOff 33 15))             -- 33: goto 15
  , .base (.ADD   .x5  .x14 .x13)                     -- 34: i + L
  , .base (.SLLI  .x5  .x5  (3 : BitVec 6))                    -- 35: 8*(i+L)
  , .base (.ADD   .x5  .x10 .x5)                      -- 36: dst + 8*(i+L)
  , .base (.SD    .x5  .x16 (0 : BitVec 12))          -- 37: dst[i+L] = carry
  , .base (.ADDI  .x14 .x14 (1 : BitVec 12))          -- 38: i++
  , .base (.JAL   .x0  (relJalOff 39 9))              -- 39: goto 9
  ]

/-- Callable unsigned `L × L → 2L` multiply (`biMulUCore ++ [ret]`, 41 instrs). -/
def biMulUCode : List Instruction :=
  biMulUCore ++ [.base (.JALR .x0 .x1 (0 : BitVec 12))]

theorem biMulUCore_encodable : biMulUCore.all isEncodable = true := by decide
theorem biMulUCode_encodable : biMulUCode.all isEncodable = true := by decide

private theorem biMulU_inner_step {regions : MemoryRegions} {image : Image}
    {base dst pa pb L i j : Nat} {s0 st : State} {ai : BitVec 64}
    (hslice : SliceAt image base biMulUCore)
    (hdst : BufOk regions image dst (2 * L) true)
    (hpb : BufOk regions image pb L false)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hi : i < L) (hj : j < L) (hL : L < 2 ^ 59)
    (hpc : st.pc = pcAt (base + 15))
    (hreg : ∀ r, MulPreserved r → st.getReg r = s0.getReg r)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dst)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L)
    (hx14 : st.getReg .x14 = BitVec.ofNat 64 i)
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 j)
    (hx17 : st.getReg .x17 = ai)
    (hpb_eq : ∀ t, t < L → rdW st (pb + 8 * t) = rdW s0 (pb + 8 * t))
    (hzero_hi : ∀ t, i + L ≤ t → t < 2 * L → rdW st (dst + 8 * t) = 0#64)
    (hinv : getU st dst (2 * L) + (st.getReg .x16).toNat * 2 ^ (64 * (i + j)) =
      getU s0 pa i * getU s0 pb L + ai.toNat * getU s0 pb j * 2 ^ (64 * i)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 19 21 ∧
      MemOnlyIn st st' dst (dst + 16 * L) ∧
      st'.pc = pcAt (base + 15) ∧
      (∀ r, MulPreserved r → st'.getReg r = s0.getReg r) ∧
      st'.getReg .x14 = BitVec.ofNat 64 i ∧
      st'.getReg .x15 = BitVec.ofNat 64 (j + 1) ∧
      st'.getReg .x17 = ai ∧
      (∀ t, t < L → rdW st' (pb + 8 * t) = rdW s0 (pb + 8 * t)) ∧
      (∀ t, i + L ≤ t → t < 2 * L → rdW st' (dst + 8 * t) = 0#64) ∧
      getU st' dst (2 * L) + (st'.getReg .x16).toNat * 2 ^ (64 * (i + (j + 1))) =
        getU s0 pa i * getU s0 pb L + ai.toNat * getU s0 pb (j + 1) * 2 ^ (64 * i) := by
  have hx10_k := (hreg .x10 (by decide)).trans hx10
  have hx12_k := (hreg .x12 (by decide)).trans hx12
  have hx13_k := (hreg .x13 (by decide)).trans hx13
  have hlt : (st.getReg .x15).toNat < (st.getReg .x13).toNat := by
    rw [hx15, hx13_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc) hpc hlt
  obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct2) hpct2 (by decide)
  have hpb_addr : t3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pb + 8 * j) := by
    rw [sext12_zero, BitVec.add_zero, hx5_3, hrt2 .x12 (by decide), hrt1 .x12, hx12_k,
        hx5_2, hrt1 .x15, hx15, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx6_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct3)
      hpct3 hpb hj hpb_addr (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx7_5, hrt5⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx28_6, hrt6⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct5) hpct5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx5_7, hrt7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx5_8, hrt8⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx5_9, hrt9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpct8) hpct8 (by decide)
  have h6_p : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → t6.getReg r = st.getReg r :=
    fun r h5 h6 h7 h28 =>
      (hrt6 r h28).trans ((hrt5 r h7).trans ((hrt4 r h6).trans ((hrt3 r h5).trans
        ((hrt2 r h5).trans (hrt1 r)))))
  have hdst_addr : t9.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * (i + j)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_9, hrt8 .x10 (by decide), hrt7 .x10 (by decide),
        h6_p .x10 (by decide) (by decide) (by decide) (by decide), hx10_k,
        hx5_8, hx5_7, h6_p .x14 (by decide) (by decide) (by decide) (by decide),
        h6_p .x15 (by decide) (by decide) (by decide) (by decide), hx14, hx15,
        bv64_add, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t10, rt10, hpct10, hmt10, hx29_10, hrt10⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpct9)
      hpct9 hdst.toRead (by omega) hdst_addr (by decide)
  obtain ⟨t11, rt11, hpct11, hmt11, hx30_11, hrt11⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpct10) hpct10 (by decide)
  obtain ⟨t12, rt12, hpct12, hmt12, hx31_12, hrt12⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpct11) hpct11 (by decide)
  obtain ⟨t13, rt13, hpct13, hmt13, hx29_13, hrt13⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpct12) hpct12 (by decide)
  obtain ⟨t14, rt14, hpct14, hmt14, hx30_14, hrt14⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpct13) hpct13 (by decide)
  have h14_addr : t14.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * (i + j)) := by
    rw [hrt14 .x5 (by decide), hrt13 .x5 (by decide), hrt12 .x5 (by decide),
        hrt11 .x5 (by decide), hrt10 .x5 (by decide), hdst_addr]
  obtain ⟨t15, rt15, hpct15, hwr15, hfr15, hrt15⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpct14)
      hpct14 hdst (by omega) h14_addr
  obtain ⟨t16, rt16, hpct16, hmt16, hx16_16, hrt16⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpct15) hpct15 (by decide)
  obtain ⟨t17, rt17, hpct17, hmt17, hx16_17, hrt17⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpct16) hpct16 (by decide)
  have h17_15 : t17.getReg .x15 = BitVec.ofNat 64 j := by
    rw [hrt17 .x15 (by decide), hrt16 .x15 (by decide), hrt15 .x15, hrt14 .x15 (by decide),
        hrt13 .x15 (by decide), hrt12 .x15 (by decide), hrt11 .x15 (by decide),
        hrt10 .x15 (by decide), hrt9 .x15 (by decide), hrt8 .x15 (by decide),
        hrt7 .x15 (by decide), h6_p .x15 (by decide) (by decide) (by decide) (by decide), hx15]
  obtain ⟨t18, rt18, hpct18, hmt18, hx15_18, hrt18⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpct17)
      hpct17 (by decide) h17_15 (by decide)
  obtain ⟨t19, rt19, hpct19, hmt19, hrt19⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpct18) hpct18
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hm_pre : t14.mem = st.mem := by
    rw [hmt14, hmt13, hmt12, hmt11, hmt10, hmt9, hmt8, hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]
  have hm_post : t19.mem = t15.mem := by rw [hmt19, hmt18, hmt17, hmt16]
  set bj := rdW s0 (pb + 8 * j)
  set old := rdW st (dst + 8 * (i + j))
  set carry := st.getReg .x16
  have hbj_eq : t4.getReg .x6 = bj := by
    rw [hx6_4, show rdW t3 (pb + 8 * j) = rdW st (pb + 8 * j) by
      unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
    exact hpb_eq j hj
  have hlo_eq : t5.getReg .x7 = ai * bj := by
    rw [hx7_5, hrt4 .x17 (by decide), hrt3 .x17 (by decide), hrt2 .x17 (by decide),
        hrt1 .x17, hx17, hbj_eq]
  have hhi_eq : t6.getReg .x28 = rv64_mulhu ai bj := by
    rw [hx28_6, hrt5 .x17 (by decide), hrt4 .x17 (by decide), hrt3 .x17 (by decide),
        hrt2 .x17 (by decide), hrt1 .x17, hx17, hrt5 .x6 (by decide), hbj_eq]
  have hold_eq : t10.getReg .x29 = old := by
    rw [hx29_10]; dsimp only [old]; unfold rdW MachineState.getMem
    rw [hmt9, hmt8, hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]
  have h10_7 : t10.getReg .x7 = ai * bj := by
    rw [hrt10 .x7 (by decide), hrt9 .x7 (by decide), hrt8 .x7 (by decide),
        hrt7 .x7 (by decide), hrt6 .x7 (by decide), hlo_eq]
  have hs1_eq : t11.getReg .x30 = old + ai * bj := by rw [hx30_11, hold_eq, h10_7]
  have hc1_eq : t12.getReg .x31 = if BitVec.ult (old + ai * bj) old then 1#64 else 0#64 := by
    rw [hx31_12, hs1_eq, hrt11 .x29 (by decide), hold_eq]
  have h12_16 : t12.getReg .x16 = carry := by
    rw [hrt12 .x16 (by decide), hrt11 .x16 (by decide), hrt10 .x16 (by decide),
        hrt9 .x16 (by decide), hrt8 .x16 (by decide), hrt7 .x16 (by decide),
        h6_p .x16 (by decide) (by decide) (by decide) (by decide)]
  have hs2_eq : t13.getReg .x29 = old + ai * bj + carry := by
    rw [hx29_13, hrt12 .x30 (by decide), hs1_eq, h12_16]
  have hc2_eq : t14.getReg .x30 =
      if BitVec.ult (old + ai * bj + carry) (old + ai * bj) then 1#64 else 0#64 := by
    rw [hx30_14, hs2_eq, hrt13 .x30 (by decide), hrt12 .x30 (by decide), hs1_eq]
  have hcout_eq : t19.getReg .x16 =
      rv64_mulhu ai bj +
      (if BitVec.ult (old + ai * bj) old then 1#64 else 0#64) +
      (if BitVec.ult (old + ai * bj + carry) (old + ai * bj) then 1#64 else 0#64) := by
    rw [hrt19 .x16, hrt18 .x16 (by decide), hx16_17, hx16_16,
        hrt15 .x28, hrt14 .x28 (by decide), hrt13 .x28 (by decide), hrt12 .x28 (by decide),
        hrt11 .x28 (by decide), hrt10 .x28 (by decide), hrt9 .x28 (by decide),
        hrt8 .x28 (by decide), hrt7 .x28 (by decide), hhi_eq,
        hrt15 .x31, hrt14 .x31 (by decide), hrt13 .x31 (by decide), hc1_eq,
        hrt16 .x30 (by decide), hrt15 .x30, hc2_eq]
  have hwr_eq : rdW t19 (dst + 8 * (i + j)) = old + ai * bj + carry := by
    rw [show rdW t19 (dst + 8 * (i + j)) = rdW t15 (dst + 8 * (i + j)) by
      unfold rdW MachineState.getMem; rw [hm_post], hwr15, hrt14 .x29 (by decide), hs2_eq]
  have hother_dst : ∀ k, k < 2 * L → k ≠ i + j → rdW t19 (dst + 8 * k) = rdW st (dst + 8 * k) :=
    fun k hk hne => by
      rw [show rdW t19 (dst + 8 * k) = rdW t15 (dst + 8 * k) by
        unfold rdW MachineState.getMem; rw [hm_post]]
      rw [hfr15 (dst + 8 * k) (by have := hdst.lt_pow64; omega) (by omega)]
      unfold rdW MachineState.getMem; rw [hm_pre]
  have hmem : MemOnlyIn st t19 dst (dst + 16 * L) := fun addr haddr hdisj => by
    rw [show rdW t19 addr = rdW t15 addr by unfold rdW MachineState.getMem; rw [hm_post]]
    rw [hfr15 addr haddr (by omega)]
    unfold rdW MachineState.getMem; rw [hm_pre]
  have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x15 → r ≠ .x16 →
      r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t19.getReg r = st.getReg r :=
    fun r h5 h6 h7 h15 h16 h28 h29 h30 h31 =>
      (hrt19 r).trans ((hrt18 r h15).trans ((hrt17 r h16).trans ((hrt16 r h16).trans
        ((hrt15 r).trans ((hrt14 r h30).trans ((hrt13 r h29).trans ((hrt12 r h31).trans
          ((hrt11 r h30).trans ((hrt10 r h29).trans ((hrt9 r h5).trans ((hrt8 r h5).trans
            ((hrt7 r h5).trans (h6_p r h5 h6 h7 h28)))))))))))))
  have hrun : GuardedRuns regions image st t19 19 21 :=
    (((((((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo
      rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo
      rt14).thenDo rt15).thenDo rt16).thenDo rt17).thenDo rt18).thenDo rt19
  have hupd := getU_update_limb (s := st) (s' := t19) (dst := dst) (M := 2 * L) (k := i + j)
    (by omega) hother_dst
  have hmac := mul_mac_step ai bj old carry
  refine ⟨t19, GuardedRunsLe.of_exact hrun, hmem, hpct19,
    fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧
          r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
        rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          rfl | rfl | rfl | rfl <;> decide
      exact (hkeep r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1
        hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2).trans (hreg r hr),
    (hkeep .x14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx14,
    (hrt19 .x15).trans hx15_18,
    (hkeep .x17 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx17,
    fun t ht => by
      rw [hmem.rdW_eq (by have := hpb.lt_pow64; omega) (by rcases hdisj_b with h | h <;> omega)]
      exact hpb_eq t ht,
    fun t ht1 ht2 => by rw [hother_dst t ht2 (by omega)]; exact hzero_hi t ht1 ht2,
    ?_⟩
  rw [hwr_eq] at hupd
  rw [getU_succ s0 pb j, hcout_eq]
  have hpow1 : 2 ^ (64 * (i + (j + 1))) = 2 ^ 64 * 2 ^ (64 * (i + j)) := by
    rw [show 64 * (i + (j + 1)) = 64 + 64 * (i + j) by omega, Nat.pow_add]
  have hpow2 : 2 ^ (64 * (i + j)) = 2 ^ (64 * j) * 2 ^ (64 * i) := by
    rw [show 64 * (i + j) = 64 * j + 64 * i by omega, Nat.pow_add]
  rw [hpow1]
  have hmul_eq : ((old + ai * bj + carry).toNat +
      (rv64_mulhu ai bj +
        (if BitVec.ult (old + ai * bj) old then 1#64 else 0#64) +
        (if BitVec.ult (old + ai * bj + carry) (old + ai * bj) then 1#64 else 0#64)).toNat * 2 ^ 64) *
      2 ^ (64 * (i + j)) =
      (ai.toNat * bj.toNat + old.toNat + carry.toNat) * 2 ^ (64 * (i + j)) :=
    congrArg (· * 2 ^ (64 * (i + j))) hmac.2
  have hrhs : ai.toNat * (getU s0 pb j + bj.toNat * 2 ^ (64 * j)) * 2 ^ (64 * i) =
      ai.toNat * getU s0 pb j * 2 ^ (64 * i) + ai.toNat * bj.toNat * 2 ^ (64 * (i + j)) := by
    rw [hpow2]; ring
  rw [hrhs]
  linarith

theorem biMulUCore_spec {regions : MemoryRegions} {image : Image}
    {base dst pa pb L : Nat} {s : State}
    (hslice : SliceAt image base biMulUCore)
    (hdst : BufOk regions image dst (2 * L) true)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hdisj_a : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 59)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (5 + 12 * L + L * (13 + 19 * L)) (5 + 12 * L + L * (13 + 21 * L)) ∧
      s'.pc = pcAt (base + 40) ∧
      (∀ r, MulPreserved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 16 * L) ∧
      getU s' dst (2 * L) = getU s pa L * getU s pb L := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  -- Phase 1: zero dst[0..2L-1] (indices 0..7)
  obtain ⟨z1, rz1, hpcz1, hmz1, hx14_z1, hrz1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx5_z2, hrz2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcz1) hpcz1 (by decide)
  rw [sext12_zero] at hx5_z2
  have hz14 : z2.getReg .x14 = BitVec.ofNat 64 (2 * L) := by
    rw [hrz2 .x14 (by decide), hx14_z1, hx13, slli1_eq_mul2 (by omega)]
  let ZInv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 2) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    st.getReg .x14 = BitVec.ofNat 64 (2 * L) ∧
    (∀ r, MulPreserved r → st.getReg r = s.getReg r) ∧
    (∀ j, j < k → rdW st (dst + 8 * j) = 0#64)
  have hz0 : ZInv 0 z2 := ⟨hpcz2, hx5_z2, hz14,
    fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x14 := by
        rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          rfl | rfl | rfl | rfl <;> decide
      exact (hrz2 r hne.1).trans (hrz1 r hne.2),
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have hzstep : ∀ k st, k < 2 * L → ZInv k st →
      ∃ st', GuardedRunsLe regions image st st' 6 6 ∧
        MemOnlyIn st st' dst (dst + 16 * L) ∧ ZInv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hx5_k, hx14_k, hreg_k, hdone_k⟩
    have hlt : (st.getReg .x5).toNat < (st.getReg .x14).toNat := by
      rw [hx5_k, hx14_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_k) hpc_k hlt
    obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
    have haddr : t3.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx6_3, hrt2 .x10 (by decide), hrt1 .x10,
          (hreg_k .x10 (by decide)).trans hx10, hx6_2, hrt1 .x5, hx5_k,
          slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t4, rt4, hpct4, hwr4, hfr4, hrt4⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
        hpct3 hdst hk haddr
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
      (hrt6 .x14).trans ((hrt5 .x14 (by decide)).trans ((hrt4 .x14).trans
        ((hrt3 .x14 (by decide)).trans ((hrt2 .x14 (by decide)).trans ((hrt1 .x14).trans hx14_k))))),
      fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 := by
          rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
            rfl | rfl | rfl | rfl <;> decide
        exact (hrt6 r).trans ((hrt5 r hne.1).trans ((hrt4 r).trans ((hrt3 r hne.2).trans
          ((hrt2 r hne.2).trans ((hrt1 r).trans (hreg_k r hr)))))),
      fun j hj => by
        rw [show rdW t6 (dst + 8 * j) = rdW t4 (dst + 8 * j) by
          unfold rdW MachineState.getMem; rw [hmt6, hmt5]]
        by_cases hjk : j = k
        · subst hjk; rw [hwr4, getReg_x0]
        · rw [hfr4 (dst + 8 * j) (by have := hdst.lt_pow64; omega) (by omega)]
          rw [show rdW t3 (dst + 8 * j) = rdW st (dst + 8 * j) by
            unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
          exact hdone_k j (by omega)⟩
  obtain ⟨z3, rzloop, hmzloop, hpcz3, hx5_z3, hx14_z3, hreg_z3, hzero_z3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 16 * L))
      (fun st => MemOnlyIn.refl st dst (dst + 16 * L))
      (fun _ _ _ => MemOnlyIn.trans) (2 * L) hzstep hz0
  have hz_ge : (z3.getReg .x14).toNat ≤ (z3.getReg .x5).toNat := by
    rw [hx5_z3, hx14_z3, bv64_toNat_eq (by omega)]
  obtain ⟨z4, rz4, hpcz4, hmz4, hrz4⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpcz3) hpcz3 hz_ge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨o0, ro0, hpco0, hmo0, hx14_o0, hro0⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpcz4) hpcz4 (by decide)
  rw [sext12_zero] at hx14_o0
  have hm_pre_outer : MemOnlyIn s o0 dst (dst + 16 * L) :=
    ((MemOnlyIn.of_mem_eq (hmz2.trans hmz1) dst (dst + 16 * L)).trans hmzloop).trans
      (MemOnlyIn.of_mem_eq (hmo0.trans hmz4) dst (dst + 16 * L))
  -- Phase 2: outer loop i = 0..L-1 (indices 9..39)
  let OInv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 9) ∧
    st.getReg .x14 = BitVec.ofNat 64 i ∧
    (∀ r, MulPreserved r → st.getReg r = s.getReg r) ∧
    (∀ t, t < L → rdW st (pa + 8 * t) = rdW s (pa + 8 * t)) ∧
    (∀ t, t < L → rdW st (pb + 8 * t) = rdW s (pb + 8 * t)) ∧
    (∀ t, i + L ≤ t → t < 2 * L → rdW st (dst + 8 * t) = 0#64) ∧
    getU st dst (2 * L) = getU s pa i * getU s pb L
  have ho0 : OInv 0 o0 := ⟨hpco0, hx14_o0,
    fun r hr => by
      have hne : r ≠ .x14 := by
        rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          rfl | rfl | rfl | rfl <;> decide
      exact (hro0 r hne).trans ((hrz4 r).trans (hreg_z3 r hr)),
    fun t ht => hm_pre_outer.rdW_eq (by have := hpa.lt_pow64; omega) (by rcases hdisj_a with h | h <;> omega),
    fun t ht => hm_pre_outer.rdW_eq (by have := hpb.lt_pow64; omega) (by rcases hdisj_b with h | h <;> omega),
    fun t _ ht => by
      rw [show rdW o0 (dst + 8 * t) = rdW z3 (dst + 8 * t) by
        unfold rdW MachineState.getMem; rw [hmo0, hmz4]]
      exact hzero_z3 t ht,
    by
      rw [getU_zero, Nat.zero_mul, getU_eq_zero_iff]
      intro t ht
      rw [show rdW o0 (dst + 8 * t) = rdW z3 (dst + 8 * t) by
        unfold rdW MachineState.getMem; rw [hmo0, hmz4]]
      exact hzero_z3 t ht⟩
  have hostep : ∀ i st, i < L → OInv i st →
      ∃ st', GuardedRunsLe regions image st st' (13 + 19 * L) (13 + 21 * L) ∧
        MemOnlyIn st st' dst (dst + 16 * L) ∧ OInv (i + 1) st' := by
    intro i st hi ⟨hpc_i, hx14_i, hreg_i, hpa_i, hpb_i, hzero_i, hu_i⟩
    have hx10_i := (hreg_i .x10 (by decide)).trans hx10
    have hx11_i := (hreg_i .x11 (by decide)).trans hx11
    have hx13_i := (hreg_i .x13 (by decide)).trans hx13
    have hlt_i : (st.getReg .x14).toNat < (st.getReg .x13).toNat := by
      rw [hx14_i, hx13_i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
    obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc_i) hpc_i hlt_i
    obtain ⟨u2, ru2, hpcu2, hmu2, hx5_2, hru2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpcu1) hpcu1 (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx5_3, hru3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpcu2) hpcu2 (by decide)
    have hpa_addr : u3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pa + 8 * i) := by
      rw [sext12_zero, BitVec.add_zero, hx5_3, hru2 .x11 (by decide), hru1 .x11, hx11_i,
          hx5_2, hru1 .x14, hx14_i, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨u4, ru4, hpcu4, hmu4, hx17_4, hru4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpcu3)
        hpcu3 hpa hi hpa_addr (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx15_5, hru5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpcu4) hpcu4 (by decide)
    obtain ⟨u6, ru6, hpcu6, hmu6, hx16_6, hru6⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpcu5) hpcu5 (by decide)
    rw [sext12_zero] at hx15_5 hx16_6
    have hm_u6 : u6.mem = st.mem := by rw [hmu6, hmu5, hmu4, hmu3, hmu2, hmu1]
    set ai := rdW s (pa + 8 * i)
    have hai_u6 : u6.getReg .x17 = ai := by
      rw [hru6 .x17 (by decide), hru5 .x17 (by decide), hx17_4]
      rw [show rdW u3 (pa + 8 * i) = rdW st (pa + 8 * i) by
        unfold rdW MachineState.getMem; rw [hmu3, hmu2, hmu1]]
      exact hpa_i i hi
    have hu6_reg : ∀ r, MulPreserved r → u6.getReg r = s.getReg r := fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 := by
        rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          rfl | rfl | rfl | rfl <;> decide
      exact (hru6 r hne.2.2.1).trans ((hru5 r hne.2.1).trans ((hru4 r hne.2.2.2).trans
        ((hru3 r hne.1).trans ((hru2 r hne.1).trans ((hru1 r).trans (hreg_i r hr))))))
    have hu6_14 : u6.getReg .x14 = BitVec.ofNat 64 i :=
      (hru6 .x14 (by decide)).trans ((hru5 .x14 (by decide)).trans ((hru4 .x14 (by decide)).trans
        ((hru3 .x14 (by decide)).trans ((hru2 .x14 (by decide)).trans ((hru1 .x14).trans hx14_i)))))
    let IInv : Nat → State → Prop := fun j ist =>
      ist.pc = pcAt (base + 15) ∧
      (∀ r, MulPreserved r → ist.getReg r = s.getReg r) ∧
      ist.getReg .x14 = BitVec.ofNat 64 i ∧
      ist.getReg .x15 = BitVec.ofNat 64 j ∧
      ist.getReg .x17 = ai ∧
      (∀ t, t < L → rdW ist (pb + 8 * t) = rdW s (pb + 8 * t)) ∧
      (∀ t, i + L ≤ t → t < 2 * L → rdW ist (dst + 8 * t) = 0#64) ∧
      getU ist dst (2 * L) + (ist.getReg .x16).toNat * 2 ^ (64 * (i + j)) =
        getU s pa i * getU s pb L + ai.toNat * getU s pb j * 2 ^ (64 * i)
    have hi0 : IInv 0 u6 := ⟨hpcu6, hu6_reg, hu6_14, (hru6 .x15 (by decide)).trans hx15_5, hai_u6,
      fun t ht => by rw [show rdW u6 (pb + 8 * t) = rdW st (pb + 8 * t) by
        unfold rdW MachineState.getMem; rw [hm_u6]]; exact hpb_i t ht,
      fun t ht1 ht2 => by rw [show rdW u6 (dst + 8 * t) = rdW st (dst + 8 * t) by
        unfold rdW MachineState.getMem; rw [hm_u6]]; exact hzero_i t ht1 ht2,
      by
        rw [show getU u6 dst (2 * L) = getU st dst (2 * L) from getU_congr fun t _ => by
          unfold rdW MachineState.getMem; rw [hm_u6],
          hx16_6, show (0#64).toNat = 0 from rfl, getU_zero, hu_i]
        ring⟩
    obtain ⟨v0, riloop, hmil, hpcv0, hreg_v0, hx14_v0, hx15_v0, _, hpb_v0, hzero_v0, hinv_v0⟩ :=
      GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 16 * L))
        (fun ist => MemOnlyIn.refl ist dst (dst + 16 * L))
        (fun _ _ _ => MemOnlyIn.trans) L
        (fun j ist hj ⟨hpci, hri, hx14i, hx15i, hx17i, hpbi, hzi, hinvi⟩ =>
          biMulU_inner_step hslice hdst hpb hdisj_b hi hj hL hpci hri hx10 hx12 hx13
            hx14i hx15i hx17i hpbi hzi hinvi) hi0
    -- Exit inner loop (15 -> 34) and store carry at dst[i+L] (34..39)
    have hge_j : (v0.getReg .x13).toNat ≤ (v0.getReg .x15).toNat := by
      rw [hx15_v0, (hreg_v0 .x13 (by decide)).trans hx13, bv64_toNat_eq (by omega)]
    obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpcv0) hpcv0 hge_j
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨v2, rv2, hpcv2, hmv2, hx5_v2, hrv2⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpcv1) hpcv1 (by decide)
    obtain ⟨v3, rv3, hpcv3, hmv3, hx5_v3, hrv3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpcv2) hpcv2 (by decide)
    obtain ⟨v4, rv4, hpcv4, hmv4, hx5_v4, hrv4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpcv3) hpcv3 (by decide)
    have hcar_addr : v4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * (i + L)) := by
      rw [sext12_zero, BitVec.add_zero, hx5_v4, hrv3 .x10 (by decide), hrv2 .x10 (by decide),
          hrv1 .x10, (hreg_v0 .x10 (by decide)).trans hx10, hx5_v3, hx5_v2,
          hrv1 .x14, hx14_v0, hrv1 .x13, (hreg_v0 .x13 (by decide)).trans hx13,
          bv64_add, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨v5, rv5, hpcv5, hwrv5, hfrv5, hrv5⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpcv4)
        hpcv4 hdst (by omega) hcar_addr
    have hv5_14 : v5.getReg .x14 = BitVec.ofNat 64 i := by
      rw [hrv5 .x14, hrv4 .x14 (by decide), hrv3 .x14 (by decide), hrv2 .x14 (by decide),
          hrv1 .x14, hx14_v0]
    obtain ⟨v6, rv6, hpcv6, hmv6, hx14_v6, hrv6⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpcv5)
        hpcv5 (by decide) hv5_14 (by decide)
    obtain ⟨v7, rv7, hpcv7, hmv7, hrv7⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpcv6) hpcv6
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hm_v4 : v4.mem = v0.mem := by rw [hmv4, hmv3, hmv2, hmv1]
    have hm_v7_v5 : v7.mem = v5.mem := by rw [hmv7, hmv6]
    have hmem_tail : MemOnlyIn v0 v7 dst (dst + 16 * L) := fun addr haddr hd => by
      rw [show rdW v7 addr = rdW v5 addr by unfold rdW MachineState.getMem; rw [hm_v7_v5],
          hfrv5 addr haddr (by omega)]
      unfold rdW MachineState.getMem; rw [hm_v4]
    have hmem_all : MemOnlyIn st v7 dst (dst + 16 * L) :=
      ((MemOnlyIn.of_mem_eq hm_u6 dst (dst + 16 * L)).trans hmil).trans hmem_tail
    have hother_v7 : ∀ t, t < 2 * L → t ≠ i + L → rdW v7 (dst + 8 * t) = rdW v0 (dst + 8 * t) :=
      fun t ht hne => by
        rw [show rdW v7 (dst + 8 * t) = rdW v5 (dst + 8 * t) by
          unfold rdW MachineState.getMem; rw [hm_v7_v5],
          hfrv5 (dst + 8 * t) (by have := hdst.lt_pow64; omega) (by omega)]
        unfold rdW MachineState.getMem; rw [hm_v4]
    have hupd_c := getU_update_limb (s := v0) (s' := v7) (dst := dst) (M := 2 * L) (k := i + L)
      (by omega) hother_v7
    have hwr_c : rdW v7 (dst + 8 * (i + L)) = v0.getReg .x16 := by
      rw [show rdW v7 (dst + 8 * (i + L)) = rdW v5 (dst + 8 * (i + L)) by
        unfold rdW MachineState.getMem; rw [hm_v7_v5], hwrv5,
        hrv4 .x16 (by decide), hrv3 .x16 (by decide), hrv2 .x16 (by decide), hrv1 .x16]
    have hold_c : rdW v0 (dst + 8 * (i + L)) = 0#64 := hzero_v0 (i + L) le_rfl (by omega)
    have hrun_outer :=
      ((GuardedRunsLe.of_exact (((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6)).thenDo
        riloop).thenDo
      (GuardedRunsLe.of_exact ((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7))
    refine ⟨v7, hrun_outer.mono (by omega) (by omega), hmem_all, hpcv7,
      (hrv7 .x14).trans hx14_v6,
      fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x14 := by
          rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
            rfl | rfl | rfl | rfl <;> decide
        exact (hrv7 r).trans ((hrv6 r hne.2).trans ((hrv5 r).trans ((hrv4 r hne.1).trans
          ((hrv3 r hne.1).trans ((hrv2 r hne.1).trans ((hrv1 r).trans (hreg_v0 r hr))))))),
      fun t ht => by
        rw [hmem_all.rdW_eq (by have := hpa.lt_pow64; omega) (by rcases hdisj_a with h | h <;> omega)]
        exact hpa_i t ht,
      fun t ht => by
        rw [hmem_tail.rdW_eq (by have := hpb.lt_pow64; omega) (by rcases hdisj_b with h | h <;> omega)]
        exact hpb_v0 t ht,
      fun t ht1 ht2 => by rw [hother_v7 t ht2 (by omega)]; exact hzero_v0 t (by omega) ht2,
      ?_⟩
    rw [hwr_c, hold_c, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hupd_c
    rw [hupd_c, hinv_v0, getU_succ s pa i]
    dsimp [ai]; ring
  obtain ⟨of, roloop, hmoloop, hpcof, hx14_of, hreg_of, _, _, _, hu_of⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 16 * L))
      (fun st => MemOnlyIn.refl st dst (dst + 16 * L))
      (fun _ _ _ => MemOnlyIn.trans) L hostep ho0
  have hge_i : (of.getReg .x13).toNat ≤ (of.getReg .x14).toNat := by
    rw [hx14_of, (hreg_of .x13 (by decide)).trans hx13, bv64_toNat_eq (by omega)]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcof) hpcof hge_i
      (pcAt_br base (by omega) (by decide) (by decide))
  have hrun_tot :=
    ((((GuardedRunsLe.of_exact (rz1.thenDo rz2)).thenDo rzloop).thenDo
      (GuardedRunsLe.of_exact (rz4.thenDo ro0))).thenDo roloop).thenDo (GuardedRunsLe.of_exact rf)
  refine ⟨sf, hrun_tot.mono (by omega) (by omega), hpcf,
    fun r hr => (hrf r).trans (hreg_of r hr),
    (hm_pre_outer.trans hmoloop).trans (MemOnlyIn.of_mem_eq hmf dst (dst + 16 * L)),
    ?_⟩
  have hu_sf : getU sf dst (2 * L) = getU of dst (2 * L) :=
    getU_congr fun t _ => by unfold rdW MachineState.getMem; rw [hmf]
  rw [hu_sf]; exact hu_of

theorem biMulU_spec {regions : MemoryRegions} {image : Image}
    {base dst pa pb L ret : Nat} {s : State}
    (hslice : SliceAt image base biMulUCode)
    (hdst : BufOk regions image dst (2 * L) true)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hdisj_a : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 59) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (6 + 12 * L + L * (13 + 19 * L)) (6 + 12 * L + L * (13 + 21 * L)) ∧
      s'.pc = pcAt ret ∧
      (∀ r, MulPreserved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 16 * L) ∧
      getU s' dst (2 * L) = getU s pa L * getU s pb L := by
  obtain ⟨s1, r1, hpc1, hreg1, hm1, hu1⟩ :=
    biMulUCore_spec hslice.left hdst hpa hpb hdisj_a hdisj_b hL hpc hx10 hx11 hx12 hx13
  obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice.right (k := 0) (by decide) hpc1) hpc1
      ((hreg1 .x1 (by decide)).trans hra) hret
  refine ⟨s2, (r1.thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega), hpc2,
    fun r hr => (hr2 r).trans (hreg1 r hr),
    hm1.trans (MemOnlyIn.of_mem_eq hm2 dst (dst + 16 * L)),
    ?_⟩
  have hu2 : getU s2 dst (2 * L) = getU s1 dst (2 * L) :=
    getU_congr fun t _ => by unfold rdW MachineState.getMem; rw [hm2]
  rw [hu2]; exact hu1

-- =====================================================================
-- Section 3: Signed `L × L → 2L` Multiplication (`biMulSCode`)
-- =====================================================================

/-- Conditional in-place upper-half subtraction (22 instrs):
if `pcheck[L-1].toInt < 0`, sets `dstHi[0..L-1] -= psub[0..L-1]` (mod `2^(64*L)`), else no-op.
Inputs: `x13 = L`, `x14 = pcheck`, `x15 = psub`, `x16 = dstHi`. Preserves `MulPreserved` & `x16`. -/
def biSubHiIfNegCode : List Instruction :=
  [ .base (.ADDI .x5  .x13 (BitVec.ofInt 12 (-1)))   -- 0:  L - 1
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                    -- 1:  8*(L-1)
  , .base (.ADD  .x5  .x14 .x5)                      -- 2:  pcheck + 8*(L-1)
  , .base (.LD   .x5  .x5  (0 : BitVec 12))          -- 3:  top limb
  , .base (.BGE  .x5  .x0  (relBranchOff 4 22))      -- 4:  if top >= 0 skip (22)
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 5:  k = 0
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 6:  borrow = 0
  , .base (.BGEU .x5  .x13 (relBranchOff 7 22))      -- 7:  if k >= L done (22)
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))                    -- 8:  off = 8*k
  , .base (.ADD  .x28 .x16 .x7)                      -- 9:  dstHi + off
  , .base (.LD   .x28 .x28 (0 : BitVec 12))          -- 10: a = dstHi[k]
  , .base (.ADD  .x29 .x15 .x7)                      -- 11: psub + off
  , .base (.LD   .x29 .x29 (0 : BitVec 12))          -- 12: b = psub[k]
  , .base (.SLTU .x31 .x28 .x29)                     -- 13: b1 = a < b
  , .base (.SUB  .x30 .x28 .x29)                     -- 14: d1 = a - b
  , .base (.SLTU .x29 .x30 .x6)                      -- 15: b2 = d1 < borrow
  , .base (.SUB  .x28 .x30 .x6)                      -- 16: d2 = d1 - borrow
  , .base (.OR   .x6  .x31 .x29)                     -- 17: borrow' = b1 | b2
  , .base (.ADD  .x7  .x16 .x7)                      -- 18: dstHi + off
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 19: dstHi[k] = d2
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 20: k++
  , .base (.JAL  .x0  (relJalOff 21 7))              -- 21: goto 7
  ]

/-- Callable signed two's-complement `L × L → 2L` multiply (91 instrs, zero scratch/header!). -/
def biMulSCode : List Instruction :=
  biMulUCore ++
  [ .base (.SLLI .x5  .x13 (3 : BitVec 6))
  , .base (.ADD  .x16 .x10 .x5)
  , .base (.ADDI .x14 .x11 (0 : BitVec 12))
  , .base (.ADDI .x15 .x12 (0 : BitVec 12))
  ] ++ biSubHiIfNegCode ++
  [ .base (.ADDI .x14 .x12 (0 : BitVec 12))
  , .base (.ADDI .x15 .x11 (0 : BitVec 12))
  ] ++ biSubHiIfNegCode ++
  [ .base (.JALR .x0  .x1  (0 : BitVec 12)) ]

theorem biSubHiIfNegCode_encodable : biSubHiIfNegCode.all isEncodable = true := by decide
theorem biMulSCode_encodable : biMulSCode.all isEncodable = true := by decide

private theorem biSubHiIfNeg_spec {regions : MemoryRegions} {image : Image}
    {base dstHi pcheck psub L : Nat} {s : State}
    (hslice : SliceAt image base biSubHiIfNegCode)
    (hdst : BufOk regions image dstHi L true)
    (hchk : BufOk regions image pcheck L false) (hsub : BufOk regions image psub L false)
    (hdisj_sub : dstHi + 8 * L ≤ psub ∨ psub + 8 * L ≤ dstHi)
    (hLpos : 0 < L) (hL : L < 2 ^ 61)
    (hpc : s.pc = pcAt base)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 pcheck)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 psub)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 dstHi) :
    ∃ s' : State, GuardedRunsLe regions image s s' (8 + 15 * L) (8 + 15 * L) ∧
      s'.pc = pcAt (base + 22) ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dstHi (dstHi + 8 * L) ∧
      ((getU s' dstHi L : Int) -
        ((getU s dstHi L : Int) -
          (if (rdW s (pcheck + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (getU s psub L : Int)))) %
        (2 ^ (64 * L) : Int) = 0 := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨t1, rt1, hpct1, hmt1, hx5_1, hrt1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct2) hpct2 (by decide)
  have hchk_addr : t3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pcheck + 8 * (L - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_3, hrt2 .x14 (by decide), hrt1 .x14 (by decide), hx14,
        hx5_2, hx5_1, hx13, bv64_sub_one hLpos (by omega), slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx5_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct3)
      hpct3 hchk (by omega) hchk_addr (by decide)
  have hm4 : t4.mem = s.mem := hmt4.trans (hmt3.trans (hmt2.trans hmt1))
  have htop_eq : t4.getReg .x5 = rdW s (pcheck + 8 * (L - 1)) := by
    rw [hx5_4]; unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
  have h4_nt : ∀ r, IsNotTemp r → t4.getReg r = s.getReg r := fun r hr =>
    (hrt4 r hr.1).trans ((hrt3 r hr.1).trans ((hrt2 r hr.1).trans (hrt1 r hr.1)))
  have r_pre : GuardedRuns regions image s t4 4 4 := ((rt1.thenDo rt2).thenDo rt3).thenDo rt4
  by_cases hpos : (rdW s (pcheck + 8 * (L - 1))).toNat < 2 ^ 63
  · have hge0 : (t4.getReg .x0).toInt ≤ (t4.getReg .x5).toInt := by
      rw [getReg_x0, htop_eq, show (0#64).toInt = 0 by decide, bv64_toInt_eq]
      simp only [hpos, ↓reduceIte]; omega
    obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ :=
      step_bge_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct4)
        hpct4 hge0 (pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨t5, (GuardedRunsLe.of_exact (r_pre.thenDo rt5)).mono (by omega) (by omega), hpct5,
      fun r hr => (hrt5 r).trans (h4_nt r hr),
      MemOnlyIn.of_mem_eq (hmt5.trans hm4) dstHi (dstHi + 8 * L),
      ?_⟩
    have hge_u : getU t5 dstHi L = getU s dstHi L :=
      getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmt5, hm4]
    rw [hge_u]
    simp only [hpos, ↓reduceIte, Int.sub_zero, Int.sub_self, Int.zero_emod]
  · have hlt0 : (t4.getReg .x5).toInt < (t4.getReg .x0).toInt := by
      rw [getReg_x0, htop_eq, show (0#64).toInt = 0 by decide, bv64_toInt_eq]
      simp only [hpos, ↓reduceIte]
      have := (rdW s (pcheck + 8 * (L - 1))).isLt; omega
    obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ :=
      step_bge_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct4) hpct4 hlt0
    obtain ⟨t6, rt6, hpct6, hmt6, hx5_6, hrt6⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct5) hpct5 (by decide)
    obtain ⟨t7, rt7, hpct7, hmt7, hx6_7, hrt7⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct6) hpct6 (by decide)
    rw [sext12_zero] at hx5_6 hx6_7
    have hm7 : t7.mem = s.mem := hmt7.trans (hmt6.trans (hmt5.trans hm4))
    let SInv : Nat → State → Prop := fun k st =>
      st.pc = pcAt (base + 7) ∧
      st.getReg .x5 = BitVec.ofNat 64 k ∧
      (st.getReg .x6).toNat ≤ 1 ∧
      (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
      (∀ j, k ≤ j → j < L → rdW st (dstHi + 8 * j) = rdW s (dstHi + 8 * j)) ∧
      (∀ j, j < L → rdW st (psub + 8 * j) = rdW s (psub + 8 * j)) ∧
      getU st dstHi k + getU s psub k = getU s dstHi k + (st.getReg .x6).toNat * 2 ^ (64 * k)
    have hs0 : SInv 0 t7 := ⟨hpct7, (hrt7 .x5 (by decide)).trans hx5_6,
      by rw [hx6_7, show (0#64).toNat = 0 from rfl]; exact Nat.zero_le 1,
      fun r hr => (hrt7 r hr.2.1).trans ((hrt6 r hr.1).trans ((hrt5 r).trans (h4_nt r hr))),
      fun j _ _ => by unfold rdW MachineState.getMem; rw [hm7],
      fun j _ => by unfold rdW MachineState.getMem; rw [hm7],
      by rw [getU_zero, getU_zero, getU_zero, hx6_7, show (0#64).toNat = 0 from rfl]; decide⟩
    have hsstep : ∀ k st, k < L → SInv k st →
        ∃ st', GuardedRunsLe regions image st st' 15 15 ∧
          MemOnlyIn st st' dstHi (dstHi + 8 * L) ∧ SInv (k + 1) st' := by
      intro k st hk ⟨hpc_k, hx5_k, hbr_k, hreg_k, hrem_d, hrem_s, hdiff_k⟩
      have hx13_k := (hreg_k .x13 (by decide)).trans hx13
      have hx15_k := (hreg_k .x15 (by decide)).trans hx15
      have hx16_k := (hreg_k .x16 (by decide)).trans hx16
      have hlt_k : (st.getReg .x5).toNat < (st.getReg .x13).toNat := by
        rw [hx5_k, hx13_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
      obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc_k) hpc_k hlt_k
      obtain ⟨u2, ru2, hpcu2, hmu2, hx7_2, hru2⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpcu1) hpcu1 (by decide)
      obtain ⟨u3, ru3, hpcu3, hmu3, hx28_3, hru3⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcu2) hpcu2 (by decide)
      have h7_off : u2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
        rw [hx7_2, hru1 .x5, hx5_k, slli3_eq_mul8 (by omega)]
      have hd_addr : u3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dstHi + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx28_3, hru2 .x16 (by decide), hru1 .x16, hx16_k, h7_off, bv64_add]
      obtain ⟨u4, ru4, hpcu4, hmu4, hx28_4, hru4⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpcu3)
          hpcu3 hdst.toRead hk hd_addr (by decide)
      obtain ⟨u5, ru5, hpcu5, hmu5, hx29_5, hru5⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpcu4) hpcu4 (by decide)
      have hs_addr : u5.getReg .x29 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (psub + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx29_5, hru4 .x15 (by decide), hru3 .x15 (by decide),
            hru2 .x15 (by decide), hru1 .x15, hx15_k, hru4 .x7 (by decide), hru3 .x7 (by decide), h7_off, bv64_add]
      obtain ⟨u6, ru6, hpcu6, hmu6, hx29_6, hru6⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpcu5)
          hpcu5 hsub hk hs_addr (by decide)
      obtain ⟨u7, ru7, hpcu7, hmu7, hx31_7, hru7⟩ :=
        step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpcu6) hpcu6 (by decide)
      obtain ⟨u8, ru8, hpcu8, hmu8, hx30_8, hru8⟩ :=
        step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpcu7) hpcu7 (by decide)
      obtain ⟨u9, ru9, hpcu9, hmu9, hx29_9, hru9⟩ :=
        step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpcu8) hpcu8 (by decide)
      obtain ⟨u10, ru10, hpcu10, hmu10, hx28_10, hru10⟩ :=
        step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpcu9) hpcu9 (by decide)
      obtain ⟨u11, ru11, hpcu11, hmu11, hx6_11, hru11⟩ :=
        step_or_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpcu10) hpcu10 (by decide)
      obtain ⟨u12, ru12, hpcu12, hmu12, hx7_12, hru12⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpcu11) hpcu11 (by decide)
      have h11_nt : ∀ r, IsNotTemp r → u11.getReg r = s.getReg r := fun r hr =>
        (hru11 r hr.2.1).trans ((hru10 r hr.2.2.2.1).trans ((hru9 r hr.2.2.2.2.1).trans
          ((hru8 r hr.2.2.2.2.2.1).trans ((hru7 r hr.2.2.2.2.2.2).trans ((hru6 r hr.2.2.2.2.1).trans
            ((hru5 r hr.2.2.2.2.1).trans ((hru4 r hr.2.2.2.1).trans ((hru3 r hr.2.2.2.1).trans
              ((hru2 r hr.2.2.1).trans ((hru1 r).trans (hreg_k r hr)))))))))))
      have h11_7 : u11.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
        rw [hru11 .x7 (by decide), hru10 .x7 (by decide), hru9 .x7 (by decide), hru8 .x7 (by decide),
            hru7 .x7 (by decide), hru6 .x7 (by decide), hru5 .x7 (by decide), hru4 .x7 (by decide),
            hru3 .x7 (by decide), h7_off]
      have hd_wr_addr : u12.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dstHi + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx7_12, h11_nt .x16 (by decide), hx16, h11_7, bv64_add]
      obtain ⟨u13, ru13, hpcu13, hwru13, hfru13, hru13⟩ :=
        step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpcu12)
          hpcu12 hdst hk hd_wr_addr
      have h13_5 : u13.getReg .x5 = BitVec.ofNat 64 k := by
        rw [hru13 .x5, hru12 .x5 (by decide), hru11 .x5 (by decide), hru10 .x5 (by decide),
            hru9 .x5 (by decide), hru8 .x5 (by decide), hru7 .x5 (by decide), hru6 .x5 (by decide),
            hru5 .x5 (by decide), hru4 .x5 (by decide), hru3 .x5 (by decide), hru2 .x5 (by decide),
            hru1 .x5, hx5_k]
      obtain ⟨u14, ru14, hpcu14, hmu14, hx5_14, hru14⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpcu13)
          hpcu13 (by decide) h13_5 (by decide)
      obtain ⟨u15, ru15, hpcu15, hmu15, hru15⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpcu14) hpcu14
          (pcAt_jl base (by omega) (by decide) (by decide))
      set a := rdW s (dstHi + 8 * k)
      set b := rdW s (psub + 8 * k)
      set br := st.getReg .x6
      have ha_eq : u6.getReg .x28 = a := by
        rw [hru6 .x28 (by decide), hru5 .x28 (by decide), hx28_4,
            show rdW u3 (dstHi + 8 * k) = rdW st (dstHi + 8 * k) by
              unfold rdW MachineState.getMem; rw [hmu3, hmu2, hmu1]]
        exact hrem_d k le_rfl hk
      have hb_eq : u6.getReg .x29 = b := by
        rw [hx29_6, show rdW u5 (psub + 8 * k) = rdW st (psub + 8 * k) by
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
      have hwr_eq : rdW u15 (dstHi + 8 * k) = a - b - br := by
        rw [show rdW u15 (dstHi + 8 * k) = rdW u13 (dstHi + 8 * k) by
          unfold rdW MachineState.getMem; rw [hmu15, hmu14], hwru13,
          hru12 .x28 (by decide), hru11 .x28 (by decide), hd2_eq]
      have hmem : MemOnlyIn st u15 dstHi (dstHi + 8 * L) := fun addr haddr hd => by
        rw [show rdW u15 addr = rdW u13 addr by unfold rdW MachineState.getMem; rw [hmu15, hmu14],
            hfru13 addr haddr (by omega)]
        unfold rdW MachineState.getMem; rw [hm_pre]
      have hprev : getU u15 dstHi k = getU st dstHi k := getU_congr fun j hj => by
        rw [show rdW u15 (dstHi + 8 * j) = rdW u13 (dstHi + 8 * j) by
          unfold rdW MachineState.getMem; rw [hmu15, hmu14],
          hfru13 (dstHi + 8 * j) (by have := hdst.lt_pow64; omega) (by omega)]
        unfold rdW MachineState.getMem; rw [hm_pre]
      have hstep_arith := sub_borrow_step a b br hbr_k
      have hrun : GuardedRuns regions image st u15 15 15 :=
        (((((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo
          ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12).thenDo ru13).thenDo
          ru14).thenDo ru15
      refine ⟨u15, GuardedRunsLe.of_exact hrun, hmem, hpcu15, (hru15 .x5).trans hx5_14,
        by rw [hbout_eq]; exact hstep_arith.1,
        fun r hr => (hru15 r).trans ((hru14 r hr.1).trans ((hru13 r).trans
          ((hru12 r hr.2.2.1).trans (h11_nt r hr)))),
        fun j hj1 hj2 => by
          rw [show rdW u15 (dstHi + 8 * j) = rdW u13 (dstHi + 8 * j) by
            unfold rdW MachineState.getMem; rw [hmu15, hmu14],
            hfru13 (dstHi + 8 * j) (by have := hdst.lt_pow64; omega) (by omega),
            show rdW u12 (dstHi + 8 * j) = rdW st (dstHi + 8 * j) by
              unfold rdW MachineState.getMem; rw [hm_pre]]
          exact hrem_d j (by omega) hj2,
        fun j hj => by
          rw [hmem.rdW_eq (by have := hsub.lt_pow64; omega) (by rcases hdisj_sub with h | h <;> omega)]
          exact hrem_s j hj,
        ?_⟩
      rw [getU_succ, getU_succ, getU_succ, hprev, hwr_eq, hbout_eq,
          show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
      have hmul := congrArg (· * 2 ^ (64 * k)) hstep_arith.2
      linarith
    obtain ⟨sf0, rsloop, hmsloop, hpcsf0, hx5_sf0, _, hreg_sf0, _, _, hdiff_sf0⟩ :=
      GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dstHi (dstHi + 8 * L))
        (fun st => MemOnlyIn.refl st dstHi (dstHi + 8 * L))
        (fun _ _ _ => MemOnlyIn.trans) L hsstep hs0
    have hge_k : (sf0.getReg .x13).toNat ≤ (sf0.getReg .x5).toNat := by
      rw [hx5_sf0, (hreg_sf0 .x13 (by decide)).trans hx13, bv64_toNat_eq (by omega)]
    obtain ⟨sf, rsf, hpcsf, hmsf, hrsf⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpcsf0) hpcsf0 hge_k
        (pcAt_br base (by omega) (by decide) (by decide))
    have hrun_tot := ((GuardedRunsLe.of_exact (((r_pre.thenDo rt5).thenDo rt6).thenDo rt7)).thenDo
      rsloop).thenDo (GuardedRunsLe.of_exact rsf)
    refine ⟨sf, hrun_tot.mono (by omega) (by omega), hpcsf,
      fun r hr => (hrsf r).trans (hreg_sf0 r hr),
      ((MemOnlyIn.of_mem_eq hm7 dstHi (dstHi + 8 * L)).trans hmsloop).trans
        (MemOnlyIn.of_mem_eq hmsf dstHi (dstHi + 8 * L)),
      ?_⟩
    have hu_sf : getU sf dstHi L = getU sf0 dstHi L :=
      getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmsf]
    rw [hu_sf]
    simp only [hpos, ↓reduceIte]
    have hd_int : (getU sf0 dstHi L : Int) + (getU s psub L : Int) =
        (getU s dstHi L : Int) + ((sf0.getReg .x6).toNat : Int) * (2 ^ (64 * L) : Int) := by
      exact_mod_cast hdiff_sf0
    have hmod_eq : (getU sf0 dstHi L : Int) - ((getU s dstHi L : Int) - (getU s psub L : Int)) =
        (2 ^ (64 * L) : Int) * ((sf0.getReg .x6).toNat : Int) := by linarith
    rw [hmod_eq, Int.mul_emod_right]

theorem biMulS_spec {regions : MemoryRegions} {image : Image}
    {base dst pa pb L ret : Nat} {s : State}
    (hslice : SliceAt image base biMulSCode)
    (hdst : BufOk regions image dst (2 * L) true)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hdisj_a : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hLpos : 0 < L) (hL : L < 2 ^ 59) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L) :
    ∃ s' : State,
      GuardedRunsLe regions image s s'
        (28 + 42 * L + L * (13 + 19 * L)) (28 + 42 * L + L * (13 + 21 * L)) ∧
      s'.pc = pcAt ret ∧
      (∀ r, MulPreserved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 16 * L) ∧
      getS s' dst (2 * L) = getS s pa L * getS s pb L := by
  -- Slice out sub-blocks cleanly via SliceAt.of_subslice_eq
  have hsl_u : SliceAt image (base + 0) biMulUCore :=
    hslice.of_subslice_eq (off := 0) (by decide) rfl
  have hsl_c1 : SliceAt image (base + 44) biSubHiIfNegCode :=
    hslice.of_subslice_eq (off := 44) (by decide) rfl
  have hsl_c2 : SliceAt image (base + 68) biSubHiIfNegCode :=
    hslice.of_subslice_eq (off := 68) (by decide) rfl
  -- Step 1: Unsigned L×L → 2L multiply
  obtain ⟨s1, r1, hpc1, hreg1, hm1, hu1⟩ :=
    biMulUCore_spec (base := base) hsl_u hdst hpa hpb hdisj_a hdisj_b hL hpc hx10 hx11 hx12 hx13
  -- Step 2: Setup dstHi = dst + 8*L, pcheck = pa, psub = pb (indices 40..43)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx16_p2, hrp2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpcp1) hpcp1 (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx14_p3, hrp3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpcp2) hpcp2 (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx15_p4, hrp4⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpcp3) hpcp3 (by decide)
  have hm_p4 : p4.mem = s1.mem := hmp4.trans (hmp3.trans (hmp2.trans hmp1))
  have hp4_reg : ∀ r, MulPreserved r → p4.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
      rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        rfl | rfl | rfl | rfl <;> decide
    exact (hrp4 r hne.2.2.1).trans ((hrp3 r hne.2.1).trans ((hrp2 r hne.2.2.2).trans
      ((hrp1 r hne.1).trans (hreg1 r hr))))
  have hp4_16 : p4.getReg .x16 = BitVec.ofNat 64 (dst + 8 * L) := by
    rw [hrp4 .x16 (by decide), hrp3 .x16 (by decide), hx16_p2, hrp1 .x10 (by decide),
        (hreg1 .x10 (by decide)).trans hx10, hx5_p1, (hreg1 .x13 (by decide)).trans hx13,
        slli3_eq_mul8 (by omega), bv64_add]
  have hp4_14 : p4.getReg .x14 = BitVec.ofNat 64 pa := by
    rw [hrp4 .x14 (by decide), hx14_p3, hrp2 .x11 (by decide), hrp1 .x11 (by decide),
        (hreg1 .x11 (by decide)).trans hx11]
  have hp4_15 : p4.getReg .x15 = BitVec.ofNat 64 pb := by
    rw [hx15_p4, hrp3 .x12 (by decide), hrp2 .x12 (by decide), hrp1 .x12 (by decide),
        (hreg1 .x12 (by decide)).trans hx12]
  have hdstHi : BufOk regions image (dst + 8 * L) L true := hdst.sub (off := L) (n := L) (by omega)
  -- Step 3: First sign correction (if pa < 0, dstHi -= pb)
  obtain ⟨c1, rc1, hpcc1, hregc1, hmc1, hmodc1⟩ :=
    biSubHiIfNeg_spec hsl_c1 hdstHi hpa hpb (by rcases hdisj_b with h | h <;> omega)
      hLpos (by omega) hpcp4 ((hp4_reg .x13 (by decide)).trans hx13) hp4_14 hp4_15 hp4_16
  -- Step 4: Setup pcheck = pb, psub = pa (indices 66..67)
  have hpcc1' : c1.pc = pcAt (base + 66) := by rw [hpcc1, show base + 44 + 22 = base + 66 by omega]
  obtain ⟨q1, rq1, hpcq1, hmq1, hx14_q1, hrq1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 66) (by decide) hpcc1') hpcc1' (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx15_q2, hrq2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 67) (by decide) hpcq1) hpcq1 (by decide)
  have hm_q2 : q2.mem = c1.mem := hmq2.trans hmq1
  have hq2_reg : ∀ r, MulPreserved r → q2.getReg r = s.getReg r := fun r hr => by
    have hne : IsNotTemp r ∧ r ≠ .x14 ∧ r ≠ .x15 := by
      rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        rfl | rfl | rfl | rfl <;> decide
    exact (hrq2 r hne.2.2).trans ((hrq1 r hne.2.1).trans ((hregc1 r hne.1).trans (hp4_reg r hr)))
  have hq2_16 : q2.getReg .x16 = BitVec.ofNat 64 (dst + 8 * L) := by
    rw [hrq2 .x16 (by decide), hrq1 .x16 (by decide), hregc1 .x16 (by decide), hp4_16]
  have hq2_14 : q2.getReg .x14 = BitVec.ofNat 64 pb := by
    rw [hrq2 .x14 (by decide), hx14_q1, hregc1 .x12 (by decide), (hp4_reg .x12 (by decide)).trans hx12]
  have hq2_15 : q2.getReg .x15 = BitVec.ofNat 64 pa := by
    rw [hx15_q2, hrq1 .x11 (by decide), hregc1 .x11 (by decide), (hp4_reg .x11 (by decide)).trans hx11]
  -- Step 5: Second sign correction (if pb < 0, dstHi -= pa)
  obtain ⟨c2, rc2, hpcc2, hregc2, hmc2, hmodc2⟩ :=
    biSubHiIfNeg_spec hsl_c2 hdstHi hpb hpa (by rcases hdisj_a with h | h <;> omega)
      hLpos (by omega) hpcq2 ((hq2_reg .x13 (by decide)).trans hx13) hq2_14 hq2_15 hq2_16
  -- Step 6: Return (index 90)
  have hpcc2' : c2.pc = pcAt (base + 90) := by rw [hpcc2, show base + 68 + 22 = base + 90 by omega]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 90) (by decide) hpcc2') hpcc2'
      ((hregc2 .x1 (by decide)).trans ((hq2_reg .x1 (by decide)).trans hra)) hret
  -- Frame and exact signed 2L-limb product proof
  have hmc1_full : MemOnlyIn p4 c1 dst (dst + 16 * L) := hmc1.mono (by omega) (by omega)
  have hmc2_full : MemOnlyIn q2 c2 dst (dst + 16 * L) := hmc2.mono (by omega) (by omega)
  have hmem_s_p4 : MemOnlyIn s p4 dst (dst + 16 * L) :=
    hm1.trans (MemOnlyIn.of_mem_eq hm_p4 dst (dst + 16 * L))
  have hmem_s_q2 : MemOnlyIn s q2 dst (dst + 16 * L) :=
    (hmem_s_p4.trans hmc1_full).trans (MemOnlyIn.of_mem_eq hm_q2 dst (dst + 16 * L))
  have hmem_s_sf : MemOnlyIn s sf dst (dst + 16 * L) :=
    (hmem_s_q2.trans hmc2_full).trans (MemOnlyIn.of_mem_eq hmf dst (dst + 16 * L))
  have hrun_tot :=
    ((((r1.thenDo (GuardedRunsLe.of_exact (((rp1.thenDo rp2).thenDo rp3).thenDo rp4))).thenDo
      rc1).thenDo (GuardedRunsLe.of_exact (rq1.thenDo rq2))).thenDo rc2).thenDo
      (GuardedRunsLe.of_exact rf)
  refine ⟨sf, hrun_tot.mono (by omega) (by omega), hpcf,
    fun r hr => by
      have hnt : IsNotTemp r := by
        rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          rfl | rfl | rfl | rfl <;> decide
      exact (hrf r).trans ((hregc2 r hnt).trans (hq2_reg r hr)),
    hmem_s_sf,
    ?_⟩
  -- Prove getS sf dst (2*L) = getS s pa L * getS s pb L
  have ⟨ha_lo, ha_hi⟩ := getS_bounds s pa L hLpos
  have ⟨hb_lo, hb_hi⟩ := getS_bounds s pb L hLpos
  have hpow2L : (2 ^ (64 * (2 * L) - 1) : Int) = 2 * (2 ^ (64 * L - 1) : Int) * (2 ^ (64 * L - 1) : Int) := by
    have : 2 ^ (64 * (2 * L) - 1) = 2 * 2 ^ (64 * L - 1) * 2 ^ (64 * L - 1) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    exact_mod_cast this
  have hpos_h : (0 : Int) < 2 ^ (64 * L - 1) := by positivity
  have hprod_lo : -(2 ^ (64 * (2 * L) - 1) : Int) ≤ getS s pa L * getS s pb L := by
    rw [hpow2L]; nlinarith
  have hprod_hi : getS s pa L * getS s pb L < (2 ^ (64 * (2 * L) - 1) : Int) := by
    rw [hpow2L]; nlinarith
  apply getS_eq_val_of_getU (by omega) hprod_lo hprod_hi
  -- Relate sf, c2, c1, p4, s1, s on dst[0..L-1], dstHi, pa, pb
  have hlo_eq : getU sf dst L = getU s1 dst L := by
    refine getU_congr fun j hj => ?_
    rw [show rdW sf (dst + 8 * j) = rdW c2 (dst + 8 * j) by unfold rdW MachineState.getMem; rw [hmf]]
    rw [hmc2.rdW_eq (by have := hdst.lt_pow64; omega) (by omega)]
    rw [show rdW q2 (dst + 8 * j) = rdW c1 (dst + 8 * j) by unfold rdW MachineState.getMem; rw [hm_q2]]
    rw [hmc1.rdW_eq (by have := hdst.lt_pow64; omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hm_p4]
  have hhi_sf : getU sf (dst + 8 * L) L = getU c2 (dst + 8 * L) L :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]
  have hhi_q2 : getU q2 (dst + 8 * L) L = getU c1 (dst + 8 * L) L :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_q2]
  have hhi_p4 : getU p4 (dst + 8 * L) L = getU s1 (dst + 8 * L) L :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_p4]
  have hpa_q2 : getU q2 pa L = getU s pa L := hmem_s_q2.getU_eq hpa.lt_pow64 hdisj_a.symm
  have hpb_p4 : getU p4 pb L = getU s pb L := hmem_s_p4.getU_eq hpb.lt_pow64 hdisj_b.symm
  have htop_a : rdW p4 (pa + 8 * (L - 1)) = rdW s (pa + 8 * (L - 1)) :=
    hmem_s_p4.rdW_eq (by have := hpa.lt_pow64; omega) (by rcases hdisj_a with h | h <;> omega)
  have htop_b : rdW q2 (pb + 8 * (L - 1)) = rdW s (pb + 8 * (L - 1)) :=
    hmem_s_q2.rdW_eq (by have := hpb.lt_pow64; omega) (by rcases hdisj_b with h | h <;> omega)
  rw [htop_a, hhi_p4, hpb_p4] at hmodc1
  rw [htop_b, hhi_q2, hpa_q2] at hmodc2
  obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hmodc1
  obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hmodc2
  have hsplit_sf := getU_split_at sf dst (2 * L) L (by omega)
  have hsplit_s1 := getU_split_at s1 dst (2 * L) L (by omega)
  rw [show 2 * L - L = L by omega] at hsplit_sf hsplit_s1
  rw [hsplit_sf, hlo_eq, hhi_sf]
  have hs1_cast : (getU s1 dst L : Int) + (getU s1 (dst + 8 * L) L : Int) * (2 ^ (64 * L) : Int) =
      (getU s pa L : Int) * (getU s pb L : Int) := by
    have : getU s1 dst L + getU s1 (dst + 8 * L) L * 2 ^ (64 * L) = getU s pa L * getU s pb L := by
      rw [← hsplit_s1, hu1]
    exact_mod_cast this
  rw [getS_eq_getU_sub_sign s pa L hLpos, getS_eq_getU_sub_sign s pb L hLpos]
  have hpow_sq : (2 ^ (64 * (2 * L)) : Int) = (2 ^ (64 * L) : Int) * (2 ^ (64 * L) : Int) := by
    rw [← pow_add, show 64 * L + 64 * L = 64 * (2 * L) by omega]
  set sa : Int := if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  set sb : Int := if (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  have hk1' : (getU c1 (dst + 8 * L) L : Int) =
      (getU s1 (dst + 8 * L) L : Int) - sa * (getU s pb L : Int) + (2 ^ (64 * L) : Int) * k1 := by
    dsimp only [sa]
    by_cases h : (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 <;>
      simp only [h, ↓reduceIte] at hk1 ⊢ <;> linarith
  have hk2' : (getU c2 (dst + 8 * L) L : Int) =
      (getU c1 (dst + 8 * L) L : Int) - sb * (getU s pa L : Int) + (2 ^ (64 * L) : Int) * k2 := by
    dsimp only [sb]
    by_cases h : (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 <;>
      simp only [h, ↓reduceIte] at hk2 ⊢ <;> linarith
  have ha_s : (if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int)) =
      sa * (2 ^ (64 * L) : Int) := by
    dsimp only [sa]
    by_cases h : (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 <;>
      simp only [h, ↓reduceIte, zero_mul, one_mul]
  have hb_s : (if (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int)) =
      sb * (2 ^ (64 * L) : Int) := by
    dsimp only [sb]
    by_cases h : (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 <;>
      simp only [h, ↓reduceIte, zero_mul, one_mul]
  have hdiff_final :
      ((getU s1 dst L + getU c2 (dst + 8 * L) L * 2 ^ (64 * L) : Nat) : Int) -
      (((getU s pa L : Int) - (if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int))) *
       ((getU s pb L : Int) - (if (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int)))) =
      (2 ^ (64 * (2 * L)) : Int) * (k1 + k2 - sa * sb) := by
    rw [ha_s, hb_s]
    push_cast
    rw [hpow_sq, hk2', hk1']
    have hsub : (getU s1 dst L : Int) = (getU s pa L : Int) * (getU s pb L : Int) -
        (getU s1 (dst + 8 * L) L : Int) * (2 ^ (64 * L) : Int) := by linarith
    rw [hsub]; ring
  rw [hdiff_final, Int.mul_emod_right]

end Compressor.Common
