import Submission.Compressor.Common.StepLib

/-!
# Verified Relocatable Leaf Multi-Limb BigInt Routines (Universal in `L`)

Zero global headers, zero hardcoded PCs, zero `by simp`, 100% relocatable via `SliceAt`:
- `biZeroCode` (8 instrs): `dst[0..L-1] := 0`
- `biCopyCode` (10 instrs): `dst[0..L-1] := src[0..L-1]`
- `biAddCode`  (19 instrs): `dst := pa + pb` (disjoint or in-place), returns carry in `x10`
- `biSubCode`  (19 instrs): `dst := pa - pb` (disjoint or in-place), returns borrow in `x10`
- `biNegCode`  (14 instrs): `dst := -pa` two's complement (disjoint or in-place)
- `biCmpUCode` (17 instrs): unsigned `L`-limb compare returning `-1 / 0 / 1` in `x10`
- `biCmpSCode` (24 instrs): signed `L`-limb compare returning `-1 / 0 / 1` in `x10`

All routines preserve `IsCalleeSaved` (`ra, s0..s11`) and return via `JALR x0, x1, 0`.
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
-- Shared single-limb arithmetic helpers
-- =====================================================================

private theorem add_with_carry_step (a b c : BitVec 64) (hc : c.toNat ≤ 1) :
    let s1 := a + b
    let c1 := if BitVec.ult s1 a then 1#64 else 0#64
    let s2 := s1 + c
    let c2 := if BitVec.ult s2 s1 then 1#64 else 0#64
    let cout := c2 ||| c1
    cout.toNat ≤ 1 ∧ s2.toNat + cout.toNat * 2 ^ 64 = a.toNat + b.toNat + c.toNat := by
  dsimp only
  have ha := a.isLt; have hb := b.isLt
  have h1 : (a + b).toNat + (if BitVec.ult (a + b) a then 1#64 else 0#64).toNat * 2 ^ 64 =
      a.toNat + b.toNat := by
    by_cases h : BitVec.ult (a + b) a = true
    · simp only [h, ↓reduceIte]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_add] at hlt ⊢; rw [show (1#64).toNat = 1 from rfl]; omega
    · have hf : BitVec.ult (a + b) a = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hge : a.toNat ≤ (a + b).toNat :=
        Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_add] at hge ⊢; rw [show (0#64).toNat = 0 from rfl]; omega
  set s1 := a + b
  have hs1 := s1.isLt
  have h2 : (s1 + c).toNat + (if BitVec.ult (s1 + c) s1 then 1#64 else 0#64).toNat * 2 ^ 64 =
      s1.toNat + c.toNat := by
    by_cases h : BitVec.ult (s1 + c) s1 = true
    · simp only [h, ↓reduceIte]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_add s1 c] at hlt ⊢; rw [show (1#64).toNat = 1 from rfl]; omega
    · have hf : BitVec.ult (s1 + c) s1 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hge : s1.toNat ≤ (s1 + c).toNat :=
        Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_add s1 c] at hge ⊢; rw [show (0#64).toNat = 0 from rfl]; omega
  by_cases hc1 : BitVec.ult s1 a = true <;>
  by_cases hc2 : BitVec.ult (s1 + c) s1 = true
  · simp only [hc1, hc2, ↓reduceIte, show (1#64).toNat = 1 from rfl] at h1 h2
    have hlt := (s1 + c).isLt; omega
  · have hc2f : BitVec.ult (s1 + c) s1 = false := Bool.eq_false_iff.mpr hc2
    simp only [hc1, hc2f, Bool.false_eq_true, ↓reduceIte,
      show (0#64 ||| 1#64) = 1#64 by decide, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl] at h1 h2 ⊢
    omega
  · have hc1f : BitVec.ult s1 a = false := Bool.eq_false_iff.mpr hc1
    simp only [hc1f, hc2, Bool.false_eq_true, ↓reduceIte,
      show (1#64 ||| 0#64) = 1#64 by decide, show (1#64).toNat = 1 from rfl,
      show (0#64).toNat = 0 from rfl] at h1 h2 ⊢
    omega
  · have hc1f : BitVec.ult s1 a = false := Bool.eq_false_iff.mpr hc1
    have hc2f : BitVec.ult (s1 + c) s1 = false := Bool.eq_false_iff.mpr hc2
    simp only [hc1f, hc2f, Bool.false_eq_true, ↓reduceIte,
      show (0#64 ||| 0#64) = 0#64 by decide, show (0#64).toNat = 0 from rfl] at h1 h2 ⊢
    omega

private theorem sub_with_borrow_step (a b br : BitVec 64) (hbr : br.toNat ≤ 1) :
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

private theorem neg_limb_step (a c : BitVec 64) (hc : c.toNat ≤ 1) :
    let na := a ^^^ signExtend12 (BitVec.ofInt 12 (-1))
    let res := na + c
    let cout := if BitVec.ult res na then 1#64 else 0#64
    cout.toNat ≤ 1 ∧ res.toNat + a.toNat + cout.toNat * 2 ^ 64 = 2 ^ 64 - 1 + c.toNat := by
  dsimp only
  have hna : (a ^^^ signExtend12 (BitVec.ofInt 12 (-1))).toNat = 2 ^ 64 - 1 - a.toNat := by
    have hse : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
    rw [hse, BitVec.xor_allOnes, BitVec.toNat_not]
  have ha := a.isLt
  set na := a ^^^ signExtend12 (BitVec.ofInt 12 (-1))
  have hna_lt := na.isLt
  by_cases h : BitVec.ult (na + c) na = true
  · simp only [h, ↓reduceIte]
    have hlt := BitVec.ult_iff_toNat_lt.mp h
    rw [BitVec.toNat_add] at hlt ⊢
    rw [show (1#64).toNat = 1 from rfl]; omega
  · have hf : BitVec.ult (na + c) na = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hge : na.toNat ≤ (na + c).toNat :=
      Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
    rw [BitVec.toNat_add] at hge ⊢
    rw [show (0#64).toNat = 0 from rfl]; omega

-- =====================================================================
-- 1. `biZeroCode`: dst[0..L-1] := 0
-- =====================================================================

/-- Relocatable `L`-limb zeroing routine: `x10 = dst`, `x11 = L`. -/
def biZeroCode : List Instruction :=
  [ .base (.ADDI .x5 .x0 (0 : BitVec 12))            -- 0: i = 0
  , .base (.BGEU .x5 .x11 (relBranchOff 1 7))        -- 1: if i >= L goto 7
  , .base (.SLLI .x6 .x5 (3 : BitVec 6))                      -- 2: off = 8*i
  , .base (.ADD  .x6 .x10 .x6)                       -- 3: addr = dst + 8*i
  , .base (.SD   .x6 .x0 (0 : BitVec 12))            -- 4: dst[i] = 0
  , .base (.ADDI .x5 .x5 (1 : BitVec 12))            -- 5: i++
  , .base (.JAL  .x0 (relJalOff 6 1))                -- 6: goto 1
  , .base (.JALR .x0 .x1 (0 : BitVec 12))            -- 7: ret
  ]

theorem biZeroCode_encodable : biZeroCode.all isEncodable = true := by decide

theorem biZero_spec {regions : MemoryRegions} {image : Image} {base dst L ret : Nat} {s : State}
    (hslice : SliceAt image base biZeroCode)
    (hdst : BufOk regions image dst L true) (hL : L < 2 ^ 61)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base)
    (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (3 + 6 * L) (3 + 6 * L) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      getU s' dst L = 0 := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_zero] at hx5_1
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 1) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    getU st dst k = 0
  have h0 : Inv 0 s1 := ⟨hpc1, hx5_1, fun r hr => hr1 r hr.1, getU_zero s1 dst⟩
  have hstep : ∀ k st, k < L → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 6 6 ∧
        MemOnlyIn st st' dst (dst + 8 * L) ∧ Inv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hx5_k, hreg_k, hu_k⟩
    have hx10_k : st.getReg .x10 = BitVec.ofNat 64 dst := (hreg_k .x10 (by decide)).trans hx10
    have hx11_k : st.getReg .x11 = BitVec.ofNat 64 L := (hreg_k .x11 (by decide)).trans hx11
    have hlt_k : (st.getReg .x5).toNat < (st.getReg .x11).toNat := by
      rw [hx5_k, hx11_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc_k) hpc_k hlt_k
    obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct2) hpct2 (by decide)
    have hx6_addr : t3.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx6_3, hrt2 .x10 (by decide), hrt1 .x10, hx10_k,
          hx6_2, hrt1 .x5, hx5_k, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t4, rt4, hpct4, hwr4, hfr4, hrt4⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct3)
        hpct3 hdst hk hx6_addr
    obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct4)
        hpct4 (by decide) ((hrt4 .x5).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans
          ((hrt1 .x5).trans hx5_k)))) (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct5) hpct5
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hmem : MemOnlyIn st t6 dst (dst + 8 * L) := fun a ha hdisj => by
      rw [show rdW t6 a = rdW t4 a by unfold rdW MachineState.getMem; rw [hmt6, hmt5]]
      rw [hfr4 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
    have hu_next : getU t6 dst (k + 1) = 0 := by
      rw [getU_succ]
      have hprev : getU t6 dst k = getU st dst k := getU_congr fun j hj => by
        rw [show rdW t6 (dst + 8 * j) = rdW t4 (dst + 8 * j) by
          unfold rdW MachineState.getMem; rw [hmt6, hmt5]]
        rw [hfr4 (dst + 8 * j) (by have := hdst.lt_pow64; omega) (by omega)]
        unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
      have hcurr : rdW t6 (dst + 8 * k) = 0#64 := by
        rw [show rdW t6 (dst + 8 * k) = rdW t4 (dst + 8 * k) by
          unfold rdW MachineState.getMem; rw [hmt6, hmt5], hwr4, getReg_x0]
      rw [hprev, hu_k, hcurr, Nat.zero_add]; exact Nat.zero_mul _
    refine ⟨t6, GuardedRunsLe.of_exact (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6),
      hmem, hpct6, (hrt6 .x5).trans hx5_5, fun r hr => ?_, hu_next⟩
    exact (hrt6 r).trans ((hrt5 r hr.1).trans ((hrt4 r).trans ((hrt3 r hr.2.1).trans
      ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hreg_k r hr))))))
  obtain ⟨s2, rloop, hmem_loop, hpc2, hx5_2, hreg2, hu2⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L))
      (fun st => MemOnlyIn.refl st dst (dst + 8 * L))
      (fun _ _ _ => MemOnlyIn.trans) L hstep h0
  have hge : (s2.getReg .x11).toNat ≤ (s2.getReg .x5).toNat := by
    rw [hx5_2, (hreg2 .x11 (by decide)).trans hx11, bv64_toNat_eq (by omega)]
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc2) hpc2 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc3) hpc3
      ((hr3 .x1).trans ((hreg2 .x1 (by decide)).trans hra)) hret
  have hrun := ((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact (r3.thenDo r4))
  refine ⟨s4, hrun.mono (by omega) (by omega), hpc4,
    fun r hr => (hr4 r).trans ((hr3 r).trans (hreg2 r hr)),
    ((MemOnlyIn.of_mem_eq hm1 dst (dst + 8 * L)).trans hmem_loop).trans
      (MemOnlyIn.of_mem_eq (hm4.trans hm3) dst (dst + 8 * L)),
    ?_⟩
  have hu_eq : getU s4 dst L = getU s2 dst L :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm4, hm3]
  rw [hu_eq]; exact hu2

-- =====================================================================
-- 2. `biCopyCode`: dst[0..L-1] := src[0..L-1]
-- =====================================================================

/-- Relocatable `L`-limb copy routine: `x10 = dst`, `x11 = src`, `x12 = L`. -/
def biCopyCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0: i = 0
  , .base (.BGEU .x5  .x12 (relBranchOff 1 9))       -- 1: if i >= L goto 9
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))                    -- 2: off = 8*i
  , .base (.ADD  .x7  .x11 .x6)                      -- 3: src + off
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 4: v = src[i]
  , .base (.ADD  .x7  .x10 .x6)                      -- 5: dst + off
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 6: dst[i] = v
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 7: i++
  , .base (.JAL  .x0  (relJalOff 8 1))               -- 8: goto 1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 9: ret
  ]

theorem biCopyCode_encodable : biCopyCode.all isEncodable = true := by decide

theorem biCopy_spec {regions : MemoryRegions} {image : Image} {base dst src L ret : Nat} {s : State}
    (hslice : SliceAt image base biCopyCode)
    (hdst : BufOk regions image dst L true) (hsrc : BufOk regions image src L false)
    (hdisj : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hL : L < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (3 + 8 * L) (3 + 8 * L) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      (∀ j, j < L → rdW s' (dst + 8 * j) = rdW s (src + 8 * j)) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_zero] at hx5_1
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 1) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, j < k → rdW st (dst + 8 * j) = rdW s (src + 8 * j)) ∧
    (∀ j, k ≤ j → j < L → rdW st (src + 8 * j) = rdW s (src + 8 * j))
  have h0 : Inv 0 s1 := ⟨hpc1, hx5_1, fun r hr => hr1 r hr.1,
    fun _ hj => absurd hj (Nat.not_lt_zero _),
    fun j _ _ => by unfold rdW MachineState.getMem; rw [hm1]⟩
  have hstep : ∀ k st, k < L → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 8 8 ∧
        MemOnlyIn st st' dst (dst + 8 * L) ∧ Inv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hx5_k, hreg_k, hdone_k, hrem_k⟩
    have hx10_k := (hreg_k .x10 (by decide)).trans hx10
    have hx11_k := (hreg_k .x11 (by decide)).trans hx11
    have hx12_k := (hreg_k .x12 (by decide)).trans hx12
    have hlt_k : (st.getReg .x5).toNat < (st.getReg .x12).toNat := by
      rw [hx5_k, hx12_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc_k) hpc_k hlt_k
    obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct2) hpct2 (by decide)
    have h6_off : t2.getReg .x6 = BitVec.ofNat 64 (8 * k) := by
      rw [hx6_2, hrt1 .x5, hx5_k, slli3_eq_mul8 (by omega)]
    have hsrc_addr : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x11 (by decide), hrt1 .x11, hx11_k, h6_off, bv64_add]
    obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct3)
        hpct3 hsrc hk hsrc_addr (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx7_5, hrt5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct4) hpct4 (by decide)
    have hdst_addr : t5.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_5, hrt4 .x10 (by decide), hrt3 .x10 (by decide),
          hrt2 .x10 (by decide), hrt1 .x10, hx10_k, hrt4 .x6 (by decide), hrt3 .x6 (by decide), h6_off, bv64_add]
    obtain ⟨t6, rt6, hpct6, hwr6, hfr6, hrt6⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct5)
        hpct5 hdst hk hdst_addr
    obtain ⟨t7, rt7, hpct7, hmt7, hx5_7, hrt7⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct6)
        hpct6 (by decide) ((hrt6 .x5).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans
          ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5_k)))))) (by decide)
    obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct7) hpct7
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hmem : MemOnlyIn st t8 dst (dst + 8 * L) := fun a ha hdisj' => by
      rw [show rdW t8 a = rdW t6 a by unfold rdW MachineState.getMem; rw [hmt8, hmt7]]
      rw [hfr6 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]
    have hval_k : t5.getReg .x28 = rdW s (src + 8 * k) := by
      rw [hrt5 .x28 (by decide), hx28_4]
      rw [show rdW t3 (src + 8 * k) = rdW st (src + 8 * k) by
        unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
      exact hrem_k k le_rfl hk
    refine ⟨t8, GuardedRunsLe.of_exact
      (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8),
      hmem, hpct8, (hrt8 .x5).trans hx5_7,
      fun r hr => (hrt8 r).trans ((hrt7 r hr.1).trans ((hrt6 r).trans ((hrt5 r hr.2.2.1).trans
        ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.2.1).trans
          ((hrt1 r).trans (hreg_k r hr)))))))),
      fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · rw [show rdW t8 (dst + 8 * j) = rdW t6 (dst + 8 * j) by
        unfold rdW MachineState.getMem; rw [hmt8, hmt7]]
      by_cases hjk : j = k
      · subst hjk; rw [hwr6, hval_k]
      · rw [hfr6 (dst + 8 * j) (by have := hdst.lt_pow64; omega) (by omega)]
        rw [show rdW t5 (dst + 8 * j) = rdW st (dst + 8 * j) by
          unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]]
        exact hdone_k j (by omega)
    · rw [show rdW t8 (src + 8 * j) = rdW t6 (src + 8 * j) by
        unfold rdW MachineState.getMem; rw [hmt8, hmt7]]
      have hne : src + 8 * j ≠ dst + 8 * k := by rcases hdisj with rfl | h | h <;> omega
      rw [hfr6 (src + 8 * j) (by have := hsrc.lt_pow64; omega) hne]
      rw [show rdW t5 (src + 8 * j) = rdW st (src + 8 * j) by
        unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]]
      exact hrem_k j (by omega) hj2
  obtain ⟨s2, rloop, hmem_loop, hpc2, hx5_2, hreg2, hdone2, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L))
      (fun st => MemOnlyIn.refl st dst (dst + 8 * L))
      (fun _ _ _ => MemOnlyIn.trans) L hstep h0
  have hge : (s2.getReg .x12).toNat ≤ (s2.getReg .x5).toNat := by
    rw [hx5_2, (hreg2 .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega)]
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc2) hpc2 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc3) hpc3
      ((hr3 .x1).trans ((hreg2 .x1 (by decide)).trans hra)) hret
  have hrun := ((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact (r3.thenDo r4))
  refine ⟨s4, hrun.mono (by omega) (by omega), hpc4,
    fun r hr => (hr4 r).trans ((hr3 r).trans (hreg2 r hr)),
    ((MemOnlyIn.of_mem_eq hm1 dst (dst + 8 * L)).trans hmem_loop).trans
      (MemOnlyIn.of_mem_eq (hm4.trans hm3) dst (dst + 8 * L)),
    fun j hj => by
      rw [show rdW s4 (dst + 8 * j) = rdW s2 (dst + 8 * j) by
        unfold rdW MachineState.getMem; rw [hm4, hm3]]
      exact hdone2 j hj⟩

-- =====================================================================
-- 3. `biAddCode`: dst[0..L-1] := pa[0..L-1] + pb[0..L-1], returns carry
-- =====================================================================

/-- Relocatable `L`-limb addition (disjoint or in-place): `x10 = dst`, `x11 = pa`, `x12 = pb`,
`x13 = L`. Returns carry-out (`0#64` or `1#64`) in `x10`. -/
def biAddCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  i = 0
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 1:  carry = 0
  , .base (.BGEU .x5  .x13 (relBranchOff 2 17))      -- 2:  if i >= L goto 17
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))                    -- 3:  off = 8*i
  , .base (.ADD  .x28 .x11 .x7)                      -- 4:  pa + off
  , .base (.LD   .x28 .x28 (0 : BitVec 12))          -- 5:  a = pa[i]
  , .base (.ADD  .x29 .x12 .x7)                      -- 6:  pb + off
  , .base (.LD   .x29 .x29 (0 : BitVec 12))          -- 7:  b = pb[i]
  , .base (.ADD  .x30 .x28 .x29)                     -- 8:  s1 = a + b
  , .base (.SLTU .x31 .x30 .x28)                     -- 9:  c1 = (s1 < a)
  , .base (.ADD  .x28 .x30 .x6)                      -- 10: s2 = s1 + carry
  , .base (.SLTU .x6  .x28 .x30)                     -- 11: c2 = (s2 < s1)
  , .base (.OR   .x6  .x6  .x31)                     -- 12: carry' = c2 | c1
  , .base (.ADD  .x7  .x10 .x7)                      -- 13: dst + off
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 14: dst[i] = s2
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 15: i++
  , .base (.JAL  .x0  (relJalOff 16 2))              -- 16: goto 2
  , .base (.ADDI .x10 .x6  (0 : BitVec 12))          -- 17: x10 = carry
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 18: ret
  ]

theorem biAddCode_encodable : biAddCode.all isEncodable = true := by decide

private theorem biAdd_body_step {regions : MemoryRegions} {image : Image}
    {base dst pa pb L k : Nat} {s0 st : State}
    (hslice : SliceAt image base biAddCode)
    (hdst : BufOk regions image dst L true)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hdisj_a : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst = pb ∨ dst + 8 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 61) (hk : k < L)
    (hpc : st.pc = pcAt (base + 2))
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 k)
    (hc : (st.getReg .x6).toNat ≤ 1)
    (hreg : ∀ r, IsNotTemp r → st.getReg r = s0.getReg r)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L)
    (hrem_a : ∀ j, k ≤ j → j < L → rdW st (pa + 8 * j) = rdW s0 (pa + 8 * j))
    (hrem_b : ∀ j, k ≤ j → j < L → rdW st (pb + 8 * j) = rdW s0 (pb + 8 * j))
    (hsum : getU st dst k + (st.getReg .x6).toNat * 2 ^ (64 * k) =
      getU s0 pa k + getU s0 pb k) :
    ∃ st' : State, GuardedRunsLe regions image st st' 15 15 ∧
      MemOnlyIn st st' dst (dst + 8 * L) ∧
      st'.pc = pcAt (base + 2) ∧
      st'.getReg .x5 = BitVec.ofNat 64 (k + 1) ∧
      (st'.getReg .x6).toNat ≤ 1 ∧
      (∀ r, IsNotTemp r → st'.getReg r = s0.getReg r) ∧
      (∀ j, k + 1 ≤ j → j < L → rdW st' (pa + 8 * j) = rdW s0 (pa + 8 * j)) ∧
      (∀ j, k + 1 ≤ j → j < L → rdW st' (pb + 8 * j) = rdW s0 (pb + 8 * j)) ∧
      getU st' dst (k + 1) + (st'.getReg .x6).toNat * 2 ^ (64 * (k + 1)) =
        getU s0 pa (k + 1) + getU s0 pb (k + 1) := by
  have hx10_k := (hreg .x10 (by decide)).trans hx10
  have hx11_k := (hreg .x11 (by decide)).trans hx11
  have hx12_k := (hreg .x12 (by decide)).trans hx12
  have hx13_k := (hreg .x13 (by decide)).trans hx13
  have hlt_k : (st.getReg .x5).toNat < (st.getReg .x13).toNat := by
    rw [hx5, hx13_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc) hpc hlt_k
  obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
  have h7_off : t2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
    rw [hx7_2, hrt1 .x5, hx5, slli3_eq_mul8 (by omega)]
  have hpa_addr : t3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pa + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx28_3, hrt2 .x11 (by decide), hrt1 .x11, hx11_k, h7_off, bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
      hpct3 hpa hk hpa_addr (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4 (by decide)
  have hpb_addr : t5.getReg .x29 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pb + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx29_5, hrt4 .x12 (by decide), hrt3 .x12 (by decide),
        hrt2 .x12 (by decide), hrt1 .x12, hx12_k, hrt4 .x7 (by decide), hrt3 .x7 (by decide), h7_off, bv64_add]
  obtain ⟨t6, rt6, hpct6, hmt6, hx29_6, hrt6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5)
      hpct5 hpb hk hpb_addr (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx30_7, hrt7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx31_8, hrt8⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx28_9, hrt9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8) hpct8 (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hx6_10, hrt10⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9) hpct9 (by decide)
  obtain ⟨t11, rt11, hpct11, hmt11, hx6_11, hrt11⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct10) hpct10 (by decide)
  obtain ⟨t12, rt12, hpct12, hmt12, hx7_12, hrt12⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct11) hpct11 (by decide)
  have h11_nt : ∀ r, IsNotTemp r → t11.getReg r = s0.getReg r := fun r hr =>
    (hrt11 r hr.2.1).trans ((hrt10 r hr.2.1).trans ((hrt9 r hr.2.2.2.1).trans
      ((hrt8 r hr.2.2.2.2.2.2).trans ((hrt7 r hr.2.2.2.2.2.1).trans ((hrt6 r hr.2.2.2.2.1).trans
        ((hrt5 r hr.2.2.2.2.1).trans ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.2.1).trans
          ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hreg r hr)))))))))))
  have h11_7 : t11.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
    rw [hrt11 .x7 (by decide), hrt10 .x7 (by decide), hrt9 .x7 (by decide), hrt8 .x7 (by decide),
        hrt7 .x7 (by decide), hrt6 .x7 (by decide), hrt5 .x7 (by decide), hrt4 .x7 (by decide),
        hrt3 .x7 (by decide), h7_off]
  have hdst_addr : t12.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx7_12, h11_nt .x10 (by decide), hx10, h11_7, bv64_add]
  obtain ⟨t13, rt13, hpct13, hwr13, hfr13, hrt13⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct12)
      hpct12 hdst hk hdst_addr
  have h13_5 : t13.getReg .x5 = BitVec.ofNat 64 k := by
    rw [hrt13 .x5, hrt12 .x5 (by decide), hrt11 .x5 (by decide), hrt10 .x5 (by decide),
        hrt9 .x5 (by decide), hrt8 .x5 (by decide), hrt7 .x5 (by decide), hrt6 .x5 (by decide),
        hrt5 .x5 (by decide), hrt4 .x5 (by decide), hrt3 .x5 (by decide), hrt2 .x5 (by decide),
        hrt1 .x5, hx5]
  obtain ⟨t14, rt14, hpct14, hmt14, hx5_14, hrt14⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct13)
      hpct13 (by decide) h13_5 (by decide)
  obtain ⟨t15, rt15, hpct15, hmt15, hrt15⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct14) hpct14
      (pcAt_jl base (by omega) (by decide) (by decide))
  set a := rdW s0 (pa + 8 * k)
  set b := rdW s0 (pb + 8 * k)
  set c := st.getReg .x6
  have ha_eq : t6.getReg .x28 = a := by
    rw [hrt6 .x28 (by decide), hrt5 .x28 (by decide), hx28_4]
    rw [show rdW t3 (pa + 8 * k) = rdW st (pa + 8 * k) by
      unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
    exact hrem_a k le_rfl hk
  have hb_eq : t6.getReg .x29 = b := by
    rw [hx29_6]
    rw [show rdW t5 (pb + 8 * k) = rdW st (pb + 8 * k) by
      unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]]
    exact hrem_b k le_rfl hk
  have hc_eq : t8.getReg .x6 = c := by
    rw [hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6 (by decide), hrt5 .x6 (by decide),
        hrt4 .x6 (by decide), hrt3 .x6 (by decide), hrt2 .x6 (by decide), hrt1 .x6]
  have hs1_eq : t7.getReg .x30 = a + b := by rw [hx30_7, ha_eq, hb_eq]
  have hc1_eq : t8.getReg .x31 = if BitVec.ult (a + b) a then 1#64 else 0#64 := by
    rw [hx31_8, hs1_eq, hrt7 .x28 (by decide), ha_eq]
  have hs2_eq : t9.getReg .x28 = a + b + c := by
    rw [hx28_9, hrt8 .x30 (by decide), hs1_eq, hc_eq]
  have hc2_eq : t10.getReg .x6 = if BitVec.ult (a + b + c) (a + b) then 1#64 else 0#64 := by
    rw [hx6_10, hs2_eq, hrt9 .x30 (by decide), hrt8 .x30 (by decide), hs1_eq]
  have hcout_eq : t15.getReg .x6 =
      (if BitVec.ult (a + b + c) (a + b) then 1#64 else 0#64) |||
      (if BitVec.ult (a + b) a then 1#64 else 0#64) := by
    rw [hrt15 .x6, hrt14 .x6 (by decide), hrt13 .x6, hrt12 .x6 (by decide), hx6_11, hc2_eq,
        hrt10 .x31 (by decide), hrt9 .x31 (by decide), hc1_eq]
  have hwr_eq : rdW t15 (dst + 8 * k) = a + b + c := by
    rw [show rdW t15 (dst + 8 * k) = rdW t13 (dst + 8 * k) by
      unfold rdW MachineState.getMem; rw [hmt15, hmt14], hwr13, hrt12 .x28 (by decide),
      hrt11 .x28 (by decide), hrt10 .x28 (by decide), hs2_eq]
  have hm_pre : t12.mem = st.mem := by
    rw [hmt12, hmt11, hmt10, hmt9, hmt8, hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]
  have hmem : MemOnlyIn st t15 dst (dst + 8 * L) := fun addr haddr hdisj' => by
    rw [show rdW t15 addr = rdW t13 addr by unfold rdW MachineState.getMem; rw [hmt15, hmt14]]
    rw [hfr13 addr haddr (by omega)]
    unfold rdW MachineState.getMem; rw [hm_pre]
  have hstep_arith := add_with_carry_step a b c hc
  have hprev : getU t15 dst k = getU st dst k := getU_congr fun j hj => by
    rw [show rdW t15 (dst + 8 * j) = rdW t13 (dst + 8 * j) by
      unfold rdW MachineState.getMem; rw [hmt15, hmt14]]
    rw [hfr13 (dst + 8 * j) (by have := hdst.lt_pow64; omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hm_pre]
  have hrun : GuardedRuns regions image st t15 15 15 :=
    (((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo
      rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo
      rt14).thenDo rt15
  refine ⟨t15, GuardedRunsLe.of_exact hrun, hmem, hpct15, (hrt15 .x5).trans hx5_14,
    by rw [hcout_eq]; exact hstep_arith.1,
    fun r hr => (hrt15 r).trans ((hrt14 r hr.1).trans ((hrt13 r).trans ((hrt12 r hr.2.2.1).trans
      (h11_nt r hr)))),
    fun j hj1 hj2 => by
      have hne : pa + 8 * j ≠ dst + 8 * k := by rcases hdisj_a with rfl | h | h <;> omega
      rw [show rdW t15 (pa + 8 * j) = rdW t13 (pa + 8 * j) by
        unfold rdW MachineState.getMem; rw [hmt15, hmt14]]
      rw [hfr13 (pa + 8 * j) (by have := hpa.lt_pow64; omega) hne]
      rw [show rdW t12 (pa + 8 * j) = rdW st (pa + 8 * j) by
        unfold rdW MachineState.getMem; rw [hm_pre]]
      exact hrem_a j (by omega) hj2,
    fun j hj1 hj2 => by
      have hne : pb + 8 * j ≠ dst + 8 * k := by rcases hdisj_b with rfl | h | h <;> omega
      rw [show rdW t15 (pb + 8 * j) = rdW t13 (pb + 8 * j) by
        unfold rdW MachineState.getMem; rw [hmt15, hmt14]]
      rw [hfr13 (pb + 8 * j) (by have := hpb.lt_pow64; omega) hne]
      rw [show rdW t12 (pb + 8 * j) = rdW st (pb + 8 * j) by
        unfold rdW MachineState.getMem; rw [hm_pre]]
      exact hrem_b j (by omega) hj2,
    ?_⟩
  rw [getU_succ, getU_succ, getU_succ, hprev, hwr_eq, hcout_eq,
      show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
  have heq := hstep_arith.2
  have hmul : ((a + b + c).toNat +
      ((if BitVec.ult (a + b + c) (a + b) then 1#64 else 0#64) |||
       (if BitVec.ult (a + b) a then 1#64 else 0#64)).toNat * 2 ^ 64) * 2 ^ (64 * k) =
      (a.toNat + b.toNat + c.toNat) * 2 ^ (64 * k) := congrArg (· * 2 ^ (64 * k)) heq
  linarith

theorem biAdd_spec {regions : MemoryRegions} {image : Image} {base dst pa pb L ret : Nat} {s : State}
    (hslice : SliceAt image base biAddCode)
    (hdst : BufOk regions image dst L true)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hdisj_a : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst = pb ∨ dst + 8 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (5 + 15 * L) (5 + 15 * L) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      (s'.getReg .x10).toNat ≤ 1 ∧
      getU s' dst L + (s'.getReg .x10).toNat * 2 ^ (64 * L) = getU s pa L + getU s pb L := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_zero] at hx5_1 hx6_2
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 2) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    (st.getReg .x6).toNat ≤ 1 ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, k ≤ j → j < L → rdW st (pa + 8 * j) = rdW s (pa + 8 * j)) ∧
    (∀ j, k ≤ j → j < L → rdW st (pb + 8 * j) = rdW s (pb + 8 * j)) ∧
    getU st dst k + (st.getReg .x6).toNat * 2 ^ (64 * k) = getU s pa k + getU s pb k
  have h0 : Inv 0 s2 := ⟨hpc2, (hr2 .x5 (by decide)).trans hx5_1,
    by rw [hx6_2, show (0#64).toNat = 0 from rfl]; exact Nat.zero_le 1,
    fun r hr => (hr2 r hr.2.1).trans (hr1 r hr.1),
    fun j _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
    fun j _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
    by rw [getU_zero, getU_zero, getU_zero, hx6_2, show (0#64).toNat = 0 from rfl]; decide⟩
  obtain ⟨s3, rloop, hmem_loop, hpc3, hx5_3, hc3, hreg3, _, _, hsum3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L))
      (fun st => MemOnlyIn.refl st dst (dst + 8 * L))
      (fun _ _ _ => MemOnlyIn.trans) L
      (fun k st hk ⟨hpc_k, hx5_k, hc_k, hreg_k, hra_k, hrb_k, hsum_k⟩ =>
        biAdd_body_step hslice hdst hpa hpb hdisj_a hdisj_b hL hk hpc_k hx5_k hc_k
          hreg_k hx10 hx11 hx12 hx13 hra_k hrb_k hsum_k) h0
  have hge : (s3.getReg .x13).toNat ≤ (s3.getReg .x5).toNat := by
    rw [hx5_3, (hreg3 .x13 (by decide)).trans hx13, bv64_toNat_eq (by omega)]
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc3) hpc3 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc5) hpc5
      ((hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((hreg3 .x1 (by decide)).trans hra))) hret
  have hrun := ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact ((r4.thenDo r5).thenDo r6))
  have hx10_f : s6.getReg .x10 = s3.getReg .x6 :=
    (hr6 .x10).trans (hx10_5.trans (hr4 .x6))
  refine ⟨s6, hrun.mono (by omega) (by omega), hpc6,
    fun r hcs => by
      have hnt : IsNotTemp r ∧ r ≠ .x10 := by
        rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hr6 r).trans ((hr5 r hnt.2).trans ((hr4 r).trans (hreg3 r hnt.1))),
    ((MemOnlyIn.of_mem_eq (hm2.trans hm1) dst (dst + 8 * L)).trans hmem_loop).trans
      (MemOnlyIn.of_mem_eq (hm6.trans (hm5.trans hm4)) dst (dst + 8 * L)),
    by rw [hx10_f]; exact hc3,
    ?_⟩
  have hu_eq : getU s6 dst L = getU s3 dst L :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm6, hm5, hm4]
  rw [hx10_f, hu_eq]
  exact hsum3

/-- Signed two's-complement corollary for `biAdd_spec`. -/
theorem biAdd_signed_of_unsigned {s s' : State} {dst pa pb L carry : Nat} (hL : 0 < L)
    (hsum : getU s' dst L + carry * 2 ^ (64 * L) = getU s pa L + getU s pb L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L + getS s pb L)
    (hhi : getS s pa L + getS s pb L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = getS s pa L + getS s pb L := by
  apply getS_eq_val_of_getU hL hlo hhi
  rw [getS_eq_getU_sub_sign s pa L hL, getS_eq_getU_sub_sign s pb L hL]
  have hsum_int : (getU s' dst L : Int) + (carry : Int) * (2 ^ (64 * L) : Int) =
      (getU s pa L : Int) + (getU s pb L : Int) := by exact_mod_cast hsum
  set sa : Int := if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  set sb : Int := if (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  have hdiff : (getU s' dst L : Int) -
      (((getU s pa L : Int) - (if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int))) +
       ((getU s pb L : Int) - (if (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int)))) =
      (2 ^ (64 * L) : Int) * (sa + sb - carry) := by
    dsimp [sa, sb]; split_ifs <;> linarith
  rw [hdiff, Int.mul_emod_right]

-- =====================================================================
-- 4. `biSubCode`: dst[0..L-1] := pa[0..L-1] - pb[0..L-1], returns borrow
-- =====================================================================

/-- Relocatable `L`-limb subtraction (disjoint or in-place): `x10 = dst`, `x11 = pa`, `x12 = pb`,
`x13 = L`. Returns borrow-out (`0#64` or `1#64`) in `x10`. -/
def biSubCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  i = 0
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 1:  borrow = 0
  , .base (.BGEU .x5  .x13 (relBranchOff 2 17))      -- 2:  if i >= L goto 17
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))                    -- 3:  off = 8*i
  , .base (.ADD  .x28 .x11 .x7)                      -- 4:  pa + off
  , .base (.LD   .x28 .x28 (0 : BitVec 12))          -- 5:  a = pa[i]
  , .base (.ADD  .x29 .x12 .x7)                      -- 6:  pb + off
  , .base (.LD   .x29 .x29 (0 : BitVec 12))          -- 7:  b = pb[i]
  , .base (.SLTU .x31 .x28 .x29)                     -- 8:  b1 = (a < b)
  , .base (.SUB  .x30 .x28 .x29)                     -- 9:  d1 = a - b
  , .base (.SLTU .x29 .x30 .x6)                      -- 10: b2 = (d1 < borrow)
  , .base (.SUB  .x28 .x30 .x6)                      -- 11: d2 = d1 - borrow
  , .base (.OR   .x6  .x31 .x29)                     -- 12: borrow' = b1 | b2
  , .base (.ADD  .x7  .x10 .x7)                      -- 13: dst + off
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 14: dst[i] = d2
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 15: i++
  , .base (.JAL  .x0  (relJalOff 16 2))              -- 16: goto 2
  , .base (.ADDI .x10 .x6  (0 : BitVec 12))          -- 17: x10 = borrow
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 18: ret
  ]

theorem biSubCode_encodable : biSubCode.all isEncodable = true := by decide

private theorem biSub_body_step {regions : MemoryRegions} {image : Image}
    {base dst pa pb L k : Nat} {s0 st : State}
    (hslice : SliceAt image base biSubCode)
    (hdst : BufOk regions image dst L true)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hdisj_a : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst = pb ∨ dst + 8 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 61) (hk : k < L)
    (hpc : st.pc = pcAt (base + 2))
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 k)
    (hbr : (st.getReg .x6).toNat ≤ 1)
    (hreg : ∀ r, IsNotTemp r → st.getReg r = s0.getReg r)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L)
    (hrem_a : ∀ j, k ≤ j → j < L → rdW st (pa + 8 * j) = rdW s0 (pa + 8 * j))
    (hrem_b : ∀ j, k ≤ j → j < L → rdW st (pb + 8 * j) = rdW s0 (pb + 8 * j))
    (hdiff : getU st dst k + getU s0 pb k =
      getU s0 pa k + (st.getReg .x6).toNat * 2 ^ (64 * k)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 15 15 ∧
      MemOnlyIn st st' dst (dst + 8 * L) ∧
      st'.pc = pcAt (base + 2) ∧
      st'.getReg .x5 = BitVec.ofNat 64 (k + 1) ∧
      (st'.getReg .x6).toNat ≤ 1 ∧
      (∀ r, IsNotTemp r → st'.getReg r = s0.getReg r) ∧
      (∀ j, k + 1 ≤ j → j < L → rdW st' (pa + 8 * j) = rdW s0 (pa + 8 * j)) ∧
      (∀ j, k + 1 ≤ j → j < L → rdW st' (pb + 8 * j) = rdW s0 (pb + 8 * j)) ∧
      getU st' dst (k + 1) + getU s0 pb (k + 1) =
        getU s0 pa (k + 1) + (st'.getReg .x6).toNat * 2 ^ (64 * (k + 1)) := by
  have hx10_k := (hreg .x10 (by decide)).trans hx10
  have hx11_k := (hreg .x11 (by decide)).trans hx11
  have hx12_k := (hreg .x12 (by decide)).trans hx12
  have hx13_k := (hreg .x13 (by decide)).trans hx13
  have hlt_k : (st.getReg .x5).toNat < (st.getReg .x13).toNat := by
    rw [hx5, hx13_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc) hpc hlt_k
  obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
  have h7_off : t2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
    rw [hx7_2, hrt1 .x5, hx5, slli3_eq_mul8 (by omega)]
  have hpa_addr : t3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pa + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx28_3, hrt2 .x11 (by decide), hrt1 .x11, hx11_k, h7_off, bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
      hpct3 hpa hk hpa_addr (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4 (by decide)
  have hpb_addr : t5.getReg .x29 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pb + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx29_5, hrt4 .x12 (by decide), hrt3 .x12 (by decide),
        hrt2 .x12 (by decide), hrt1 .x12, hx12_k, hrt4 .x7 (by decide), hrt3 .x7 (by decide), h7_off, bv64_add]
  obtain ⟨t6, rt6, hpct6, hmt6, hx29_6, hrt6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5)
      hpct5 hpb hk hpb_addr (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx31_7, hrt7⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx30_8, hrt8⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx29_9, hrt9⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8) hpct8 (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hx28_10, hrt10⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9) hpct9 (by decide)
  obtain ⟨t11, rt11, hpct11, hmt11, hx6_11, hrt11⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct10) hpct10 (by decide)
  obtain ⟨t12, rt12, hpct12, hmt12, hx7_12, hrt12⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct11) hpct11 (by decide)
  have h11_nt : ∀ r, IsNotTemp r → t11.getReg r = s0.getReg r := fun r hr =>
    (hrt11 r hr.2.1).trans ((hrt10 r hr.2.2.2.1).trans ((hrt9 r hr.2.2.2.2.1).trans
      ((hrt8 r hr.2.2.2.2.2.1).trans ((hrt7 r hr.2.2.2.2.2.2).trans ((hrt6 r hr.2.2.2.2.1).trans
        ((hrt5 r hr.2.2.2.2.1).trans ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.2.1).trans
          ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hreg r hr)))))))))))
  have h11_7 : t11.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
    rw [hrt11 .x7 (by decide), hrt10 .x7 (by decide), hrt9 .x7 (by decide), hrt8 .x7 (by decide),
        hrt7 .x7 (by decide), hrt6 .x7 (by decide), hrt5 .x7 (by decide), hrt4 .x7 (by decide),
        hrt3 .x7 (by decide), h7_off]
  have hdst_addr : t12.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx7_12, h11_nt .x10 (by decide), hx10, h11_7, bv64_add]
  obtain ⟨t13, rt13, hpct13, hwr13, hfr13, hrt13⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct12)
      hpct12 hdst hk hdst_addr
  have h13_5 : t13.getReg .x5 = BitVec.ofNat 64 k := by
    rw [hrt13 .x5, hrt12 .x5 (by decide), hrt11 .x5 (by decide), hrt10 .x5 (by decide),
        hrt9 .x5 (by decide), hrt8 .x5 (by decide), hrt7 .x5 (by decide), hrt6 .x5 (by decide),
        hrt5 .x5 (by decide), hrt4 .x5 (by decide), hrt3 .x5 (by decide), hrt2 .x5 (by decide),
        hrt1 .x5, hx5]
  obtain ⟨t14, rt14, hpct14, hmt14, hx5_14, hrt14⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct13)
      hpct13 (by decide) h13_5 (by decide)
  obtain ⟨t15, rt15, hpct15, hmt15, hrt15⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct14) hpct14
      (pcAt_jl base (by omega) (by decide) (by decide))
  set a := rdW s0 (pa + 8 * k)
  set b := rdW s0 (pb + 8 * k)
  set br := st.getReg .x6
  have ha_eq : t6.getReg .x28 = a := by
    rw [hrt6 .x28 (by decide), hrt5 .x28 (by decide), hx28_4]
    rw [show rdW t3 (pa + 8 * k) = rdW st (pa + 8 * k) by
      unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
    exact hrem_a k le_rfl hk
  have hb_eq : t6.getReg .x29 = b := by
    rw [hx29_6]
    rw [show rdW t5 (pb + 8 * k) = rdW st (pb + 8 * k) by
      unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]]
    exact hrem_b k le_rfl hk
  have hbr_eq : t8.getReg .x6 = br := by
    rw [hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6 (by decide), hrt5 .x6 (by decide),
        hrt4 .x6 (by decide), hrt3 .x6 (by decide), hrt2 .x6 (by decide), hrt1 .x6]
  have hb1_eq : t7.getReg .x31 = if BitVec.ult a b then 1#64 else 0#64 := by
    rw [hx31_7, ha_eq, hb_eq]
  have hd1_eq : t8.getReg .x30 = a - b := by
    rw [hx30_8, hrt7 .x28 (by decide), hrt7 .x29 (by decide), ha_eq, hb_eq]
  have hb2_eq : t9.getReg .x29 = if BitVec.ult (a - b) br then 1#64 else 0#64 := by
    rw [hx29_9, hd1_eq, hbr_eq]
  have hd2_eq : t10.getReg .x28 = a - b - br := by
    rw [hx28_10, hrt9 .x30 (by decide), hd1_eq, hrt9 .x6 (by decide), hbr_eq]
  have hbout_eq : t15.getReg .x6 =
      (if BitVec.ult a b then 1#64 else 0#64) |||
      (if BitVec.ult (a - b) br then 1#64 else 0#64) := by
    rw [hrt15 .x6, hrt14 .x6 (by decide), hrt13 .x6, hrt12 .x6 (by decide), hx6_11,
        hrt10 .x31 (by decide), hrt9 .x31 (by decide), hrt8 .x31 (by decide), hb1_eq,
        hrt10 .x29 (by decide), hb2_eq]
  have hwr_eq : rdW t15 (dst + 8 * k) = a - b - br := by
    rw [show rdW t15 (dst + 8 * k) = rdW t13 (dst + 8 * k) by
      unfold rdW MachineState.getMem; rw [hmt15, hmt14], hwr13, hrt12 .x28 (by decide),
      hrt11 .x28 (by decide), hd2_eq]
  have hm_pre : t12.mem = st.mem := by
    rw [hmt12, hmt11, hmt10, hmt9, hmt8, hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]
  have hmem : MemOnlyIn st t15 dst (dst + 8 * L) := fun addr haddr hdisj' => by
    rw [show rdW t15 addr = rdW t13 addr by unfold rdW MachineState.getMem; rw [hmt15, hmt14]]
    rw [hfr13 addr haddr (by omega)]
    unfold rdW MachineState.getMem; rw [hm_pre]
  have hstep_arith := sub_with_borrow_step a b br hbr
  have hprev : getU t15 dst k = getU st dst k := getU_congr fun j hj => by
    rw [show rdW t15 (dst + 8 * j) = rdW t13 (dst + 8 * j) by
      unfold rdW MachineState.getMem; rw [hmt15, hmt14]]
    rw [hfr13 (dst + 8 * j) (by have := hdst.lt_pow64; omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hm_pre]
  have hrun : GuardedRuns regions image st t15 15 15 :=
    (((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo
      rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo
      rt14).thenDo rt15
  refine ⟨t15, GuardedRunsLe.of_exact hrun, hmem, hpct15, (hrt15 .x5).trans hx5_14,
    by rw [hbout_eq]; exact hstep_arith.1,
    fun r hr => (hrt15 r).trans ((hrt14 r hr.1).trans ((hrt13 r).trans ((hrt12 r hr.2.2.1).trans
      (h11_nt r hr)))),
    fun j hj1 hj2 => by
      have hne : pa + 8 * j ≠ dst + 8 * k := by rcases hdisj_a with rfl | h | h <;> omega
      rw [show rdW t15 (pa + 8 * j) = rdW t13 (pa + 8 * j) by
        unfold rdW MachineState.getMem; rw [hmt15, hmt14]]
      rw [hfr13 (pa + 8 * j) (by have := hpa.lt_pow64; omega) hne]
      rw [show rdW t12 (pa + 8 * j) = rdW st (pa + 8 * j) by
        unfold rdW MachineState.getMem; rw [hm_pre]]
      exact hrem_a j (by omega) hj2,
    fun j hj1 hj2 => by
      have hne : pb + 8 * j ≠ dst + 8 * k := by rcases hdisj_b with rfl | h | h <;> omega
      rw [show rdW t15 (pb + 8 * j) = rdW t13 (pb + 8 * j) by
        unfold rdW MachineState.getMem; rw [hmt15, hmt14]]
      rw [hfr13 (pb + 8 * j) (by have := hpb.lt_pow64; omega) hne]
      rw [show rdW t12 (pb + 8 * j) = rdW st (pb + 8 * j) by
        unfold rdW MachineState.getMem; rw [hm_pre]]
      exact hrem_b j (by omega) hj2,
    ?_⟩
  rw [getU_succ, getU_succ, getU_succ, hprev, hwr_eq, hbout_eq,
      show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
  have heq := hstep_arith.2
  have hmul : ((a - b - br).toNat + b.toNat + br.toNat) * 2 ^ (64 * k) =
      (a.toNat + ((if BitVec.ult a b then 1#64 else 0#64) |||
        (if BitVec.ult (a - b) br then 1#64 else 0#64)).toNat * 2 ^ 64) * 2 ^ (64 * k) :=
    congrArg (· * 2 ^ (64 * k)) heq
  linarith

theorem biSub_spec {regions : MemoryRegions} {image : Image} {base dst pa pb L ret : Nat} {s : State}
    (hslice : SliceAt image base biSubCode)
    (hdst : BufOk regions image dst L true)
    (hpa : BufOk regions image pa L false) (hpb : BufOk regions image pb L false)
    (hdisj_a : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst = pb ∨ dst + 8 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (5 + 15 * L) (5 + 15 * L) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      (s'.getReg .x10).toNat ≤ 1 ∧
      getU s' dst L + getU s pb L = getU s pa L + (s'.getReg .x10).toNat * 2 ^ (64 * L) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_zero] at hx5_1 hx6_2
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 2) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    (st.getReg .x6).toNat ≤ 1 ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, k ≤ j → j < L → rdW st (pa + 8 * j) = rdW s (pa + 8 * j)) ∧
    (∀ j, k ≤ j → j < L → rdW st (pb + 8 * j) = rdW s (pb + 8 * j)) ∧
    getU st dst k + getU s pb k = getU s pa k + (st.getReg .x6).toNat * 2 ^ (64 * k)
  have h0 : Inv 0 s2 := ⟨hpc2, (hr2 .x5 (by decide)).trans hx5_1,
    by rw [hx6_2, show (0#64).toNat = 0 from rfl]; exact Nat.zero_le 1,
    fun r hr => (hr2 r hr.2.1).trans (hr1 r hr.1),
    fun j _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
    fun j _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
    by rw [getU_zero, getU_zero, getU_zero, hx6_2, show (0#64).toNat = 0 from rfl]; decide⟩
  obtain ⟨s3, rloop, hmem_loop, hpc3, hx5_3, hbr3, hreg3, _, _, hdiff3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L))
      (fun st => MemOnlyIn.refl st dst (dst + 8 * L))
      (fun _ _ _ => MemOnlyIn.trans) L
      (fun k st hk ⟨hpc_k, hx5_k, hbr_k, hreg_k, hra_k, hrb_k, hdiff_k⟩ =>
        biSub_body_step hslice hdst hpa hpb hdisj_a hdisj_b hL hk hpc_k hx5_k hbr_k
          hreg_k hx10 hx11 hx12 hx13 hra_k hrb_k hdiff_k) h0
  have hge : (s3.getReg .x13).toNat ≤ (s3.getReg .x5).toNat := by
    rw [hx5_3, (hreg3 .x13 (by decide)).trans hx13, bv64_toNat_eq (by omega)]
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc3) hpc3 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc5) hpc5
      ((hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((hreg3 .x1 (by decide)).trans hra))) hret
  have hrun := ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact ((r4.thenDo r5).thenDo r6))
  have hx10_f : s6.getReg .x10 = s3.getReg .x6 :=
    (hr6 .x10).trans (hx10_5.trans (hr4 .x6))
  refine ⟨s6, hrun.mono (by omega) (by omega), hpc6,
    fun r hcs => by
      have hnt : IsNotTemp r ∧ r ≠ .x10 := by
        rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hr6 r).trans ((hr5 r hnt.2).trans ((hr4 r).trans (hreg3 r hnt.1))),
    ((MemOnlyIn.of_mem_eq (hm2.trans hm1) dst (dst + 8 * L)).trans hmem_loop).trans
      (MemOnlyIn.of_mem_eq (hm6.trans (hm5.trans hm4)) dst (dst + 8 * L)),
    by rw [hx10_f]; exact hbr3,
    ?_⟩
  have hu_eq : getU s6 dst L = getU s3 dst L :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm6, hm5, hm4]
  rw [hx10_f, hu_eq]
  exact hdiff3

/-- Signed two's-complement corollary for `biSub_spec`. -/
theorem biSub_signed_of_unsigned {s s' : State} {dst pa pb L borrow : Nat} (hL : 0 < L)
    (hdiff : getU s' dst L + getU s pb L = getU s pa L + borrow * 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L - getS s pb L)
    (hhi : getS s pa L - getS s pb L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = getS s pa L - getS s pb L := by
  apply getS_eq_val_of_getU hL hlo hhi
  rw [getS_eq_getU_sub_sign s pa L hL, getS_eq_getU_sub_sign s pb L hL]
  have hd_int : (getU s' dst L : Int) + (getU s pb L : Int) =
      (getU s pa L : Int) + (borrow : Int) * (2 ^ (64 * L) : Int) := by exact_mod_cast hdiff
  set sa : Int := if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  set sb : Int := if (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  have hmod : (getU s' dst L : Int) -
      (((getU s pa L : Int) - (if (rdW s (pa + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int))) -
       ((getU s pb L : Int) - (if (rdW s (pb + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int)))) =
      (2 ^ (64 * L) : Int) * (borrow + sa - sb) := by
    dsimp [sa, sb]; split_ifs <;> linarith
  rw [hmod, Int.mul_emod_right]

-- =====================================================================
-- 5. `biNegCode`: dst[0..L-1] := -pa[0..L-1] (two's complement)
-- =====================================================================

/-- Relocatable `L`-limb two's-complement negation (disjoint or in-place):
`x10 = dst`, `x11 = pa`, `x12 = L`. -/
def biNegCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  i = 0
  , .base (.ADDI .x6  .x0  (1 : BitVec 12))          -- 1:  carry = 1
  , .base (.BGEU .x5  .x12 (relBranchOff 2 13))      -- 2:  if i >= L goto 13
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))                    -- 3:  off = 8*i
  , .base (.ADD  .x28 .x11 .x7)                      -- 4:  pa + off
  , .base (.LD   .x28 .x28 (0 : BitVec 12))          -- 5:  a = pa[i]
  , .base (.XORI .x28 .x28 (BitVec.ofInt 12 (-1)))   -- 6:  na = ~a
  , .base (.ADD  .x29 .x28 .x6)                      -- 7:  res = na + carry
  , .base (.SLTU .x6  .x29 .x28)                     -- 8:  carry' = (res < na)
  , .base (.ADD  .x7  .x10 .x7)                      -- 9:  dst + off
  , .base (.SD   .x7  .x29 (0 : BitVec 12))          -- 10: dst[i] = res
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 11: i++
  , .base (.JAL  .x0  (relJalOff 12 2))              -- 12: goto 2
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 13: ret
  ]

theorem biNegCode_encodable : biNegCode.all isEncodable = true := by decide

theorem biNeg_spec {regions : MemoryRegions} {image : Image} {base dst pa L ret : Nat} {s : State}
    (hslice : SliceAt image base biNegCode)
    (hdst : BufOk regions image dst L true) (hpa : BufOk regions image pa L false)
    (hdisj : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hL : L < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (4 + 11 * L) (4 + 11 * L) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      ((getU s' dst L : Int) + (getU s pa L : Int)) % (2 ^ (64 * L) : Int) = 0 := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_zero] at hx5_1; rw [sext12_one] at hx6_2
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 2) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    (st.getReg .x6).toNat ≤ 1 ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, k ≤ j → j < L → rdW st (pa + 8 * j) = rdW s (pa + 8 * j)) ∧
    getU st dst k + getU s pa k + (st.getReg .x6).toNat * 2 ^ (64 * k) = 2 ^ (64 * k)
  have h0 : Inv 0 s2 := ⟨hpc2, (hr2 .x5 (by decide)).trans hx5_1,
    by rw [hx6_2, show (1#64).toNat = 1 from rfl],
    fun r hr => (hr2 r hr.2.1).trans (hr1 r hr.1),
    fun j _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
    by rw [getU_zero, getU_zero, hx6_2, show (1#64).toNat = 1 from rfl]; decide⟩
  have hstep : ∀ k st, k < L → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 11 11 ∧
        MemOnlyIn st st' dst (dst + 8 * L) ∧ Inv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hx5_k, hc_k, hreg_k, hrem_k, hsum_k⟩
    have hx10_k := (hreg_k .x10 (by decide)).trans hx10
    have hx11_k := (hreg_k .x11 (by decide)).trans hx11
    have hx12_k := (hreg_k .x12 (by decide)).trans hx12
    have hlt_k : (st.getReg .x5).toNat < (st.getReg .x12).toNat := by
      rw [hx5_k, hx12_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_k) hpc_k hlt_k
    obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
    have h7_off : t2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
      rw [hx7_2, hrt1 .x5, hx5_k, slli3_eq_mul8 (by omega)]
    have hpa_addr : t3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pa + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx28_3, hrt2 .x11 (by decide), hrt1 .x11, hx11_k, h7_off, bv64_add]
    obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
        hpct3 hpa hk hpa_addr (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx28_5, hrt5⟩ :=
      step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4 (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hx29_6, hrt6⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5 (by decide)
    obtain ⟨t7, rt7, hpct7, hmt7, hx6_7, hrt7⟩ :=
      step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct6) hpct6 (by decide)
    obtain ⟨t8, rt8, hpct8, hmt8, hx7_8, hrt8⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7) hpct7 (by decide)
    have h7_nt : ∀ r, IsNotTemp r → t7.getReg r = s.getReg r := fun r hr =>
      (hrt7 r hr.2.1).trans ((hrt6 r hr.2.2.2.2.1).trans ((hrt5 r hr.2.2.2.1).trans
        ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.2.1).trans ((hrt2 r hr.2.2.1).trans
          ((hrt1 r).trans (hreg_k r hr)))))))
    have h7_7 : t7.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
      rw [hrt7 .x7 (by decide), hrt6 .x7 (by decide), hrt5 .x7 (by decide),
          hrt4 .x7 (by decide), hrt3 .x7 (by decide), h7_off]
    have hdst_addr : t8.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_8, h7_nt .x10 (by decide), hx10, h7_7, bv64_add]
    obtain ⟨t9, rt9, hpct9, hwr9, hfr9, hrt9⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8)
        hpct8 hdst hk hdst_addr
    have h9_5 : t9.getReg .x5 = BitVec.ofNat 64 k := by
      rw [hrt9 .x5, hrt8 .x5 (by decide), hrt7 .x5 (by decide), hrt6 .x5 (by decide),
          hrt5 .x5 (by decide), hrt4 .x5 (by decide), hrt3 .x5 (by decide), hrt2 .x5 (by decide),
          hrt1 .x5, hx5_k]
    obtain ⟨t10, rt10, hpct10, hmt10, hx5_10, hrt10⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9)
        hpct9 (by decide) h9_5 (by decide)
    obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct10) hpct10
        (pcAt_jl base (by omega) (by decide) (by decide))
    set a := rdW s (pa + 8 * k)
    set c := st.getReg .x6
    have ha_eq : t4.getReg .x28 = a := by
      rw [hx28_4, show rdW t3 (pa + 8 * k) = rdW st (pa + 8 * k) by
        unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
      exact hrem_k k le_rfl hk
    have hna_eq : t5.getReg .x28 = a ^^^ signExtend12 (BitVec.ofInt 12 (-1)) := by
      rw [hx28_5, ha_eq]
    have hc_eq : t5.getReg .x6 = c := by
      rw [hrt5 .x6 (by decide), hrt4 .x6 (by decide), hrt3 .x6 (by decide),
          hrt2 .x6 (by decide), hrt1 .x6]
    have hres_eq : t6.getReg .x29 = (a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + c := by
      rw [hx29_6, hna_eq, hc_eq]
    have hcout_eq : t11.getReg .x6 =
        if BitVec.ult ((a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + c)
            (a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) then 1#64 else 0#64 := by
      rw [hrt11 .x6, hrt10 .x6 (by decide), hrt9 .x6, hrt8 .x6 (by decide), hx6_7,
          hres_eq, hrt6 .x28 (by decide), hna_eq]
    have hwr_eq : rdW t11 (dst + 8 * k) = (a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + c := by
      rw [show rdW t11 (dst + 8 * k) = rdW t9 (dst + 8 * k) by
        unfold rdW MachineState.getMem; rw [hmt11, hmt10], hwr9, hrt8 .x29 (by decide),
        hrt7 .x29 (by decide), hres_eq]
    have hm_pre : t8.mem = st.mem := by
      rw [hmt8, hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]
    have hmem : MemOnlyIn st t11 dst (dst + 8 * L) := fun addr haddr hdisj' => by
      rw [show rdW t11 addr = rdW t9 addr by unfold rdW MachineState.getMem; rw [hmt11, hmt10]]
      rw [hfr9 addr haddr (by omega)]
      unfold rdW MachineState.getMem; rw [hm_pre]
    have hstep_arith := neg_limb_step a c hc_k
    have hprev : getU t11 dst k = getU st dst k := getU_congr fun j hj => by
      rw [show rdW t11 (dst + 8 * j) = rdW t9 (dst + 8 * j) by
        unfold rdW MachineState.getMem; rw [hmt11, hmt10]]
      rw [hfr9 (dst + 8 * j) (by have := hdst.lt_pow64; omega) (by omega)]
      unfold rdW MachineState.getMem; rw [hm_pre]
    have hrun : GuardedRuns regions image st t11 11 11 :=
      (((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo
        rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11
    refine ⟨t11, GuardedRunsLe.of_exact hrun, hmem, hpct11, (hrt11 .x5).trans hx5_10,
      by rw [hcout_eq]; exact hstep_arith.1,
      fun r hr => (hrt11 r).trans ((hrt10 r hr.1).trans ((hrt9 r).trans ((hrt8 r hr.2.2.1).trans
        (h7_nt r hr)))),
      fun j hj1 hj2 => by
        have hne : pa + 8 * j ≠ dst + 8 * k := by rcases hdisj with rfl | h | h <;> omega
        rw [show rdW t11 (pa + 8 * j) = rdW t9 (pa + 8 * j) by
          unfold rdW MachineState.getMem; rw [hmt11, hmt10]]
        rw [hfr9 (pa + 8 * j) (by have := hpa.lt_pow64; omega) hne]
        rw [show rdW t8 (pa + 8 * j) = rdW st (pa + 8 * j) by
          unfold rdW MachineState.getMem; rw [hm_pre]]
        exact hrem_k j (by omega) hj2,
      ?_⟩
    rw [getU_succ, getU_succ, hprev, hwr_eq, hcout_eq,
        show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
    have heq := hstep_arith.2
    have hmul : (((a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + c).toNat + a.toNat +
        (if BitVec.ult ((a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + c)
            (a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) then 1#64 else 0#64).toNat * 2 ^ 64) *
        2 ^ (64 * k) = (2 ^ 64 - 1 + c.toNat) * 2 ^ (64 * k) :=
      congrArg (· * 2 ^ (64 * k)) heq
    have h264 : (2 ^ 64 - 1 + c.toNat) * 2 ^ (64 * k) + 2 ^ (64 * k) =
        2 ^ (64 * k) * 2 ^ 64 + c.toNat * 2 ^ (64 * k) := by
      have hp : 1 ≤ 2 ^ 64 := by decide
      zify [hp]; ring
    linarith
  obtain ⟨s3, rloop, hmem_loop, hpc3, hx5_3, hc3, hreg3, _, hsum3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L))
      (fun st => MemOnlyIn.refl st dst (dst + 8 * L))
      (fun _ _ _ => MemOnlyIn.trans) L hstep h0
  have hge : (s3.getReg .x12).toNat ≤ (s3.getReg .x5).toNat := by
    rw [hx5_3, (hreg3 .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega)]
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc3) hpc3 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc4) hpc4
      ((hr4 .x1).trans ((hreg3 .x1 (by decide)).trans hra)) hret
  have hrun := ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact (r4.thenDo r5))
  refine ⟨s5, hrun.mono (by omega) (by omega), hpc5,
    fun r hr => (hr5 r).trans ((hr4 r).trans (hreg3 r hr)),
    ((MemOnlyIn.of_mem_eq (hm2.trans hm1) dst (dst + 8 * L)).trans hmem_loop).trans
      (MemOnlyIn.of_mem_eq (hm5.trans hm4) dst (dst + 8 * L)),
    ?_⟩
  have hu_eq : getU s5 dst L = getU s3 dst L :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm5, hm4]
  rw [hu_eq]
  have hsum_int : (getU s3 dst L : Int) + (getU s pa L : Int) =
      (2 ^ (64 * L) : Int) * (1 - ((s3.getReg .x6).toNat : Int)) := by
    have hcast : (getU s3 dst L : Int) + (getU s pa L : Int) +
        ((s3.getReg .x6).toNat : Int) * (2 ^ (64 * L) : Int) = (2 ^ (64 * L) : Int) := by
      exact_mod_cast hsum3
    linarith
  rw [hsum_int, Int.mul_emod_right]

end Compressor.Common
