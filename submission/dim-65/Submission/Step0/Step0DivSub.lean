import Submission.Common.BigIntLeaf

/-!
# Verified Relocatable Multi-Limb Division (`Step0Div`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`,
preserving `IsCalleeSaved`, zero hardcoded PCs, zero bare `by simp`:
1. `biDivUCode` (86 instrs, leaf — zero external callees):
   Restoring unsigned `L`-limb division with `(L+1)`-limb remainder buffer so `2 * rem + b` never
   overflows! Proves exact `getU sf quot L = getU s0 num L / getU s0 den L` and
   `getU sf rem L = getU s0 num L % getU s0 den L` (`rdW sf (rem + 8*L) = 0#64`) in
   `≤ 64 * L * (35 * L + 48) + 12 * L + 16` cycles.
2. `biDivFloorSCode (myBase baseDivU baseNeg : Nat)` (58 instrs):
   Signed Euclidean floor division `getS sf quot L = getS s0 num L / getS s0 den L` for ALL
   `L`-limb signed `num` (including `-2^(64*L - 1)`) and ALL positive `L`-limb `den` (`getS den L > 0`),
   wrapping `biDivUCode` + `biNegCode` with an `(L + 5)`-word scratch buffer!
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

private theorem pcAt_jl_abs {fromIdx toIdx : Nat}
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt fromIdx + signExtend21 (relJalOff fromIdx toIdx) = pcAt toIdx := by
  have h := pcAt_add_signExtend21_rel (base := 0) (fromIdx := fromIdx) (toIdx := toIdx) hlo hhi
  simpa only [Nat.zero_add] using h

private theorem isCalleeSaved_isNotTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def IsDivPreserved (r : Reg) : Prop :=
  IsNotTemp r ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17

instance instDecIsDivPreserved (r : Reg) : Decidable (IsDivPreserved r) := by
  unfold IsDivPreserved; infer_instance

theorem isCalleeSaved_isDivPreserved {r : Reg} (h : IsCalleeSaved r) : IsDivPreserved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

-- =====================================================================
-- Section 1: Single-Limb Arithmetic Helpers for Division
-- =====================================================================

private theorem shl1_or_carry_step (w c : BitVec 64) (hc : c.toNat ≤ 1) :
    let lo := (w <<< (1 : BitVec 6).toNat) ||| c
    let cout := w >>> (63 : BitVec 6).toNat
    cout.toNat ≤ 1 ∧ lo.toNat + cout.toNat * 2 ^ 64 = 2 * w.toNat + c.toNat := by
  dsimp only
  have hw := w.isLt
  have hcout : (w >>> (63 : BitVec 6).toNat).toNat = w.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
  have hsh : (w <<< (1 : BitVec 6).toNat).toNat = (2 * w.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftLeft_eq]; ring_nf
  have hlo : ((w <<< (1 : BitVec 6).toNat) ||| c).toNat = (2 * w.toNat) % 2 ^ 64 + c.toNat := by
    rw [BitVec.toNat_or, hsh]
    have heven : ((2 * w.toNat) % 2 ^ 64) % 2 = 0 := by omega
    have hmul : (2 * w.toNat) % 2 ^ 64 = ((2 * w.toNat) % 2 ^ 64 / 2) * 2 := by omega
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or]
    cases j with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, heven]
      have : ((2 * w.toNat) % 2 ^ 64 + c.toNat) % 2 = c.toNat % 2 := by omega
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one c.toNat with hc | hc <;> rw [hc] <;> decide
    | succ j =>
      have hc0 : c.toNat.testBit (j + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge : 2 ≤ 2 ^ (j + 1) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j + 1 by omega)
          simpa only [Nat.pow_one] using this
        rw [Nat.div_eq_of_lt (by omega : c.toNat < 2 ^ (j + 1))]; decide
      rw [hc0, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
      congr 1; omega
  refine ⟨by omega, ?_⟩
  rw [hlo, hcout]; omega

private theorem sub_borrow_step (a b br : BitVec 64) (hbr : br.toNat ≤ 1) :
    let b1 := if BitVec.ult a b then 1#64 else 0#64
    let d1 := a - b
    let b2 := if BitVec.ult d1 br then 1#64 else 0#64
    let d2 := d1 - br
    let bout := b1 ||| b2
    bout.toNat ≤ 1 ∧ d2.toNat + b.toNat + br.toNat = a.toNat + bout.toNat * 2 ^ 64 := by
  dsimp only
  have ha := a.isLt; have hb := b.isLt
  have h1 : (a - b).toNat + b.toNat = a.toNat + (if BitVec.ult a b then 1#64 else 0#64).toNat * 2 ^ 64 := by
    by_cases h : BitVec.ult a b = true
    · simp only [h, ↓reduceIte, show (1#64).toNat = 1 from rfl]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_sub]; omega
    · have hf : BitVec.ult a b = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, show (0#64).toNat = 0 from rfl]
      have hge : b.toNat ≤ a.toNat := Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_sub]; omega
  set d1 := a - b
  have hd1 := d1.isLt
  have h2 : (d1 - br).toNat + br.toNat = d1.toNat + (if BitVec.ult d1 br then 1#64 else 0#64).toNat * 2 ^ 64 := by
    by_cases h : BitVec.ult d1 br = true
    · simp only [h, ↓reduceIte, show (1#64).toNat = 1 from rfl]
      have hlt := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_sub]; omega
    · have hf : BitVec.ult d1 br = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, show (0#64).toNat = 0 from rfl]
      have hge : br.toNat ≤ d1.toNat := Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_sub]; omega
  by_cases hb1 : BitVec.ult a b = true <;> by_cases hb2 : BitVec.ult d1 br = true
  · simp only [hb1, hb2, ↓reduceIte, show (1#64).toNat = 1 from rfl] at h1 h2
    have hlt1 := BitVec.ult_iff_toNat_lt.mp hb1
    have hlt2 := BitVec.ult_iff_toNat_lt.mp hb2
    rw [show d1 = a - b from rfl, BitVec.toNat_sub] at hlt2
    omega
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

private theorem bv64_or_pow2_of_bit_zero {w : BitVec 64} {bi : Nat} (hbi : bi < 64)
    (h0 : (w.toNat / 2 ^ bi) % 2 = 0) :
    (w ||| (1#64 <<< bi)).toNat = w.toNat + 2 ^ bi := by
  have h1s : (1#64 <<< bi).toNat = 2 ^ bi := by
    rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hbi)]
  rw [BitVec.toNat_or, h1s]
  have hsplit : w.toNat = w.toNat % 2 ^ bi + (w.toNat / 2 ^ bi) * 2 ^ bi := by
    have := Nat.div_add_mod w.toNat (2 ^ bi); rw [Nat.mul_comm] at this; omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hjb : j = bi
  · subst hjb
    rw [decide_eq_true rfl, Bool.or_true, Nat.testBit_eq_decide_div_mod_eq,
        Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2))]
    have : (w.toNat / 2 ^ j + 1) % 2 = 1 := by omega
    rw [this]; decide
  · rw [decide_eq_false (Ne.symm hjb), Bool.or_false]
    by_cases hlt : j < bi
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ bi = 2 ^ j * 2 ^ (bi - j) := by rw [← Nat.pow_add, show j + (bi - j) = bi by omega]
      have heven : 2 ∣ 2 ^ (bi - j) := by
        rw [show bi - j = (bi - j - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
      obtain ⟨t, ht⟩ := heven
      rw [ht, show (w.toNat / 2 ^ j + 2 * t) % 2 = (w.toNat / 2 ^ j) % 2 by omega]
    · have hgt : bi < j := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ j = 2 ^ bi * 2 ^ (j - bi) := by rw [← Nat.pow_add, show bi + (j - bi) = j by omega]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_right _ (Nat.pow_pos (by decide))]
      have h2j : 2 ^ (j - bi) = 2 * 2 ^ (j - bi - 1) := by
        conv_lhs => rw [show j - bi = 1 + (j - bi - 1) by omega]
        rw [Nat.pow_add, Nat.pow_one]
      rw [h2j, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          show (w.toNat / 2 ^ bi + 1) / 2 = w.toNat / 2 ^ bi / 2 by omega]

theorem bv64_andi1_eq_mod2 (w : BitVec 64) :
    (w &&& signExtend12 (1 : BitVec 12)) = BitVec.ofNat 64 (w.toNat % 2) := by
  rw [sext12_one]
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, decide_eq_true ht, Bool.true_and]
  cases t with
  | zero =>
    rw [show Nat.testBit 1 0 = true from rfl, Bool.and_true,
        BitVec.getLsbD_ofNat, decide_eq_true (by decide : 0 < 64), Bool.true_and,
        BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_zero, Nat.testBit_zero, Nat.mod_mod]
    decide
  | succ j =>
    have h1 : Nat.testBit 1 (j + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_self_pow (Nat.succ_ne_zero j) 2))]
      decide
    have hm : (w.toNat % 2).testBit (j + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide))
            (Nat.le_self_pow (Nat.succ_ne_zero j) 2))]
      decide
    rw [h1, Bool.and_false, BitVec.getLsbD_ofNat, decide_eq_true ht, Bool.true_and, hm]

theorem bv64_andi63_mod64 {a : Nat} (ha : a < 2 ^ 64) :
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

theorem bv64_srli6_div64 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> (6 : BitVec 6).toNat = BitVec.ofNat 64 (a / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq ha, bv64_toNat_eq (by omega),
      show (6 : BitVec 6).toNat = 6 from rfl, Nat.shiftRight_eq_div_pow]

-- =====================================================================
-- Section 2: Sub-block 1 `divShl1Code` (11 instrs)
-- =====================================================================

/-- Sub-block 1 (11 instrs): shifts `rem[0..L]` left by 1 bit and inserts bit `x6 ∈ {0, 1}` at LSB.
Inputs: `x11 = rem`, `x17 = L + 1`, `x6 = carry ∈ {0, 1}`. Preserves all `IsNotTemp`. -/
def divShl1Code : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  k = 0
  , .base (.BGEU .x5  .x17 (relBranchOff 1 11))      -- 1:  if k >= L + 1 done (11)
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))           -- 2:  off = 8*k
  , .base (.ADD  .x7  .x11 .x7)                      -- 3:  rem + off
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 4:  w = rem[k]
  , .base (.SLLI .x29 .x28 (1 : BitVec 6))           -- 5:  w << 1
  , .base (.OR   .x29 .x29 .x6)                      -- 6:  (w << 1) | carry
  , .base (.SD   .x7  .x29 (0 : BitVec 12))          -- 7:  rem[k] = ...
  , .base (.SRLI .x6  .x28 (63 : BitVec 6))          -- 8:  carry' = w >>> 63
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 9:  k++
  , .base (.JAL  .x0  (relJalOff 10 1))              -- 10: goto 1
  ]

theorem divShl1_spec {regions : MemoryRegions} {image : Image}
    {base rem L b : Nat} {s0 : State}
    (hslice : SliceAt image base divShl1Code)
    (hrem : BufOk regions image rem (L + 1) true)
    (hL : L < 2 ^ 56) (hb : b ≤ 1)
    (hfit : getU s0 rem (L + 1) < 2 ^ (64 * L))
    (hpc : s0.pc = pcAt base)
    (hx6 : s0.getReg .x6 = BitVec.ofNat 64 b)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 rem)
    (hx17 : s0.getReg .x17 = BitVec.ofNat 64 (L + 1)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (10 * L + 12) (10 * L + 12) ∧
      sf.pc = pcAt (base + 11) ∧
      MemOnlyIn s0 sf rem (rem + 8 * (L + 1)) ∧
      (∀ r, IsNotTemp r → sf.getReg r = s0.getReg r) ∧
      getU sf rem (L + 1) = 2 * getU s0 rem (L + 1) + b := by
  have hrem_lt := hrem.lt_pow64
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx5_1
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 1) ∧
    st.getReg .x5 = BitVec.ofNat 64 k ∧
    (st.getReg .x6).toNat ≤ 1 ∧
    (∀ r, IsNotTemp r → st.getReg r = s0.getReg r) ∧
    (∀ j, k ≤ j → j < L + 1 → rdW st (rem + 8 * j) = rdW s0 (rem + 8 * j)) ∧
    getU st rem k + (st.getReg .x6).toNat * 2 ^ (64 * k) = 2 * getU s0 rem k + b
  have h0 : Inv 0 s1 := ⟨hpc1, hx5_1,
    by rw [hr1 .x6 (by decide), hx6, bv64_toNat_eq (by omega)]; exact hb,
    fun r hr => hr1 r hr.1,
    fun j _ _ => by unfold rdW MachineState.getMem; rw [hm1],
    by rw [getU_zero, getU_zero, hr1 .x6 (by decide), hx6, bv64_toNat_eq (by omega)]; omega⟩
  have hstep : ∀ k st, k < L + 1 → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 10 10 ∧
        MemOnlyIn st st' rem (rem + 8 * (L + 1)) ∧ Inv (k + 1) st' := by
    intro k st hk ⟨hpck, hx5k, hc_k, hregk, htailk, hsumk⟩
    have hx11k := (hregk .x11 (by decide)).trans hx11
    have hx17k := (hregk .x17 (by decide)).trans hx17
    have hlt : (st.getReg .x5).toNat < (st.getReg .x17).toNat := by
      rw [hx5k, hx17k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpck) hpck hlt
    obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct2) hpct2 (by decide)
    have h7_2 : t2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
      rw [hx7_2, hrt1 .x5, hx5k]; exact slli3_eq_mul8 (by omega)
    have h7_3 : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
      rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x11 (by decide), hrt1 .x11, hx11k, h7_2, bv64_add]
    obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct3) hpct3
        hrem.toRead hk h7_3 (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct4) hpct4 (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hx29_6, hrt6⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct5) hpct5 (by decide)
    have h7_6 : t6.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
      rw [hrt6 .x7 (by decide), hrt5 .x7 (by decide), hrt4 .x7 (by decide), h7_3]
    obtain ⟨t7, rt7, hpct7, hwr7, hfr7, hrt7⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct6) hpct6
        hrem hk h7_6
    obtain ⟨t8, rt8, hpct8, hmt8, hx6_8, hrt8⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct7) hpct7 (by decide)
    obtain ⟨t9, rt9, hpct9, hmt9, hx5_9, hrt9⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct8) hpct8
        (by decide)
        ((hrt8 .x5 (by decide)).trans ((hrt7 .x5).trans ((hrt6 .x5 (by decide)).trans
          ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans
            ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5k))))))))
        (by decide)
    obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct9) hpct9
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hm_pre : t6.mem = st.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
    have hw_eq : t4.getReg .x28 = rdW s0 (rem + 8 * k) := by
      rw [hx28_4]
      have : rdW t3 (rem + 8 * k) = rdW st (rem + 8 * k) := by
        unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
      rw [this]; exact htailk k le_rfl hk
    set w := rdW s0 (rem + 8 * k)
    set c := st.getReg .x6
    have hc_5 : t5.getReg .x6 = c := by
      rw [hrt5 .x6 (by decide), hrt4 .x6 (by decide), hrt3 .x6 (by decide), hrt2 .x6 (by decide), hrt1 .x6]
    have h29_6 : t6.getReg .x29 = ((w <<< (1 : BitVec 6).toNat) ||| c) := by
      rw [hx29_6, hx29_5, hw_eq, hc_5]
    have h6_10 : t10.getReg .x6 = w >>> (63 : BitVec 6).toNat := by
      rw [hrt10 .x6, hrt9 .x6 (by decide), hx6_8, hrt7 .x28, hrt6 .x28 (by decide),
          hrt5 .x28 (by decide), hw_eq]
    have hm_post : t10.mem = t7.mem := hmt10.trans (hmt9.trans hmt8)
    have hmem_t10 : MemOnlyIn st t10 rem (rem + 8 * (L + 1)) := fun a ha hdisj => by
      have : rdW t10 a = rdW t7 a := by unfold rdW MachineState.getMem; rw [hm_post]
      rw [this, hfr7 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hm_pre]
    have hprev : getU t10 rem k = getU st rem k := getU_congr fun j hj => by
      have : rdW t10 (rem + 8 * j) = rdW t7 (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
      rw [this, hfr7 (rem + 8 * j) (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hm_pre]
    have hwr_t10 : rdW t10 (rem + 8 * k) = ((w <<< (1 : BitVec 6).toNat) ||| c) := by
      have : rdW t10 (rem + 8 * k) = rdW t7 (rem + 8 * k) := by unfold rdW MachineState.getMem; rw [hm_post]
      rw [this, hwr7, h29_6]
    have harith := shl1_or_carry_step w c hc_k
    have hrun := ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10
    refine ⟨t10, GuardedRunsLe.of_exact hrun, hmem_t10, hpct10, (hrt10 .x5).trans hx5_9,
      by rw [h6_10]; exact harith.1,
      fun r hr =>
        (hrt10 r).trans ((hrt9 r hr.1).trans ((hrt8 r hr.2.1).trans ((hrt7 r).trans
          ((hrt6 r hr.2.2.2.2.1).trans ((hrt5 r hr.2.2.2.2.1).trans ((hrt4 r hr.2.2.2.1).trans
            ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hregk r hr)))))))))),
      fun j hj1 hj2 => by
        have : rdW t10 (rem + 8 * j) = rdW t7 (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
        rw [this, hfr7 (rem + 8 * j) (by omega) (by omega)]
        have : rdW t6 (rem + 8 * j) = rdW st (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
        rw [this]; exact htailk j (by omega) hj2,
      ?_⟩
    rw [getU_succ, getU_succ, hprev, hwr_t10, h6_10,
        show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
    have hmul := congrArg (· * 2 ^ (64 * k)) harith.2
    linarith
  obtain ⟨sl, rloop, hmem_l, hpcl, hx5l, hcl, hregl, _, hsuml⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b rem (rem + 8 * (L + 1)))
      (fun st => MemOnlyIn.refl st _ _) (fun _ _ _ => MemOnlyIn.trans) (L + 1) hstep h0
  have hge : (sl.getReg .x17).toNat ≤ (sl.getReg .x5).toNat := by
    rw [hx5l, (hregl .x17 (by decide)).trans hx17]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcl) hpcl hge
      (pcAt_br base (by omega) (by decide) (by decide))
  have hcout0 : (sl.getReg .x6).toNat = 0 := by
    have hlt2 : 2 * getU s0 rem (L + 1) + b < 2 ^ (64 * (L + 1)) := by
      have h264 : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by
        rw [show 64 * (L + 1) = 64 + 64 * L by omega, Nat.pow_add]
      have hge2 : 2 ≤ 2 ^ 64 := by decide
      have : 2 * 2 ^ (64 * L) ≤ 2 ^ 64 * 2 ^ (64 * L) := Nat.mul_le_mul_right _ hge2
      omega
    by_contra hne
    have h1 : 1 ≤ (sl.getReg .x6).toNat := by omega
    have : 2 ^ (64 * (L + 1)) ≤ (sl.getReg .x6).toNat * 2 ^ (64 * (L + 1)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [hcout0, Nat.zero_mul, Nat.add_zero] at hsuml
  have htot := ((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf)
  refine ⟨sf, htot.mono (by omega) (by omega), hpcf,
    ((MemOnlyIn.of_mem_eq hm1 _ _).trans hmem_l).trans (MemOnlyIn.of_mem_eq hmf _ _),
    fun r hr => (hrf r).trans (hregl r hr),
    by
      have : getU sf rem (L + 1) = getU sl rem (L + 1) :=
        getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hsuml]⟩

-- =====================================================================
-- Section 3: Sub-block 2 `divCmpGeCode` (17 instrs)
-- =====================================================================

/-- Sub-block 2 (17 instrs): sets `x16 = 1` iff `getU rem (L + 1) ≥ getU den L`, else `0`.
Inputs: `x11 = rem`, `x13 = den`, `x14 = L`. Preserves memory and all `IsNotTemp` except `x16`. -/
def divCmpGeCode : List Instruction :=
  [ .base (.ADDI .x16 .x0  (1 : BitVec 12))          -- 0:  ge = 1
  , .base (.SLLI .x6  .x14 (3 : BitVec 6))           -- 1:  8 * L
  , .base (.ADD  .x7  .x11 .x6)                      -- 2:  rem + 8 * L
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 3:  rem[L]
  , .base (.BNE  .x28 .x0  (relBranchOff 4 17))      -- 4:  if rem[L] != 0 → ge = 1
  , .base (.ADDI .x5  .x14 (0 : BitVec 12))          -- 5:  k = L
  , .base (.BEQ  .x5  .x0  (relBranchOff 6 17))      -- 6:  if k == 0 → ge = 1
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 7:  k--
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 8:  8 * k
  , .base (.ADD  .x7  .x11 .x6)                      -- 9:  rem + 8 * k
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 10: a = rem[k]
  , .base (.ADD  .x7  .x13 .x6)                      -- 11: den + 8 * k
  , .base (.LD   .x29 .x7  (0 : BitVec 12))          -- 12: b = den[k]
  , .base (.BLTU .x28 .x29 (relBranchOff 13 16))     -- 13: if a < b → ge = 0
  , .base (.BLTU .x29 .x28 (relBranchOff 14 17))     -- 14: if b < a → ge = 1
  , .base (.JAL  .x0  (relJalOff 15 6))              -- 15: goto 6
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))          -- 16: ge = 0
  ]

theorem divCmpGe_spec {regions : MemoryRegions} {image : Image}
    {base rem den L : Nat} {s0 : State}
    (hslice : SliceAt image base divCmpGeCode)
    (hrem : BufOk regions image rem (L + 1) false)
    (hden : BufOk regions image den L false)
    (hL : L < 2 ^ 56)
    (hpc : s0.pc = pcAt base)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 rem)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 den)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (10 * L + 8) (10 * L + 8) ∧
      sf.pc = pcAt (base + 17) ∧ sf.mem = s0.mem ∧
      sf.getReg .x16 = (if getU s0 den L ≤ getU s0 rem (L + 1) then 1#64 else 0#64) ∧
      (∀ r, IsNotTemp r → r ≠ .x16 → sf.getReg r = s0.getReg r) := by
  have hrem_lt := hrem.lt_pow64
  have hden_lt := hden.lt_pow64
  obtain ⟨s1, r1, hpc1, hm1, hx16_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  have h6_2 : s2.getReg .x6 = BitVec.ofNat 64 (8 * L) := by
    rw [hx6_2, hr1 .x14 (by decide), hx14]; exact slli3_eq_mul8 (by omega)
  have h7_3 : s3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * L) := by
    rw [sext12_zero, BitVec.add_zero, hx7_3, hr2 .x11 (by decide), hr1 .x11 (by decide), hx11, h6_2, bv64_add]
  obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3
      hrem (by omega) h7_3 (by decide)
  have hm40 : s4.mem = s0.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hx28_val : s4.getReg .x28 = rdW s0 (rem + 8 * L) := by
    rw [hx28_4]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
  have hx16_val : s4.getReg .x16 = 1#64 := by
    rw [hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide), hx16_1, sext12_one]
  have hreg4 : ∀ r, IsNotTemp r → r ≠ .x16 → s4.getReg r = s0.getReg r := fun r hr h16 =>
    (hr4 r hr.2.2.2.1).trans ((hr3 r hr.2.2.1).trans ((hr2 r hr.2.1).trans (hr1 r h16)))
  have hrem_split : getU s0 rem (L + 1) = getU s0 rem L + (rdW s0 (rem + 8 * L)).toNat * 2 ^ (64 * L) :=
    getU_succ s0 rem L
  by_cases htop0 : rdW s0 (rem + 8 * L) = 0#64
  · have hbe : s4.getReg .x28 = s4.getReg .x0 := by rw [hx28_val, htop0, getReg_x0]
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 hbe
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
    have hrem_eq : getU s0 rem (L + 1) = getU s0 rem L := by
      rw [hrem_split, htop0, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
    rw [hrem_eq]
    have hloop : ∀ k ≤ L, ∀ st : State,
        st.pc = pcAt (base + 6) → st.mem = s0.mem →
        st.getReg .x5 = BitVec.ofNat 64 k → st.getReg .x16 = 1#64 →
        (∀ r, IsNotTemp r → r ≠ .x16 → st.getReg r = s0.getReg r) →
        (∀ j, k ≤ j → j < L → rdW s0 (rem + 8 * j) = rdW s0 (den + 8 * j)) →
        ∃ sf : State, GuardedRunsLe regions image st sf (10 * k + 2) (10 * k + 2) ∧
          sf.pc = pcAt (base + 17) ∧ sf.mem = s0.mem ∧
          sf.getReg .x16 = (if getU s0 den L ≤ getU s0 rem L then 1#64 else 0#64) ∧
          (∀ r, IsNotTemp r → r ≠ .x16 → sf.getReg r = s0.getReg r) := by
      intro k
      induction k with
      | zero =>
        intro _ st hpcs hms hx5s hx16s hregs heq_hi
        have hbz : st.getReg .x5 = st.getReg .x0 := by rw [hx5s, getReg_x0]
        obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpcs) hpcs hbz
            (pcAt_br base (by omega) (by decide) (by decide))
        have hget_eq : getU s0 rem L = getU s0 den L := by
          unfold getU
          exact Finset.sum_congr rfl fun j hj => by rw [heq_hi j (Nat.zero_le j) (Finset.mem_range.mp hj)]
        refine ⟨sf, (GuardedRunsLe.of_exact rf).mono (by omega) (by omega), hpcf, hmf.trans hms,
          by rw [hget_eq, if_pos le_rfl, hrf .x16, hx16s],
          fun r hr h16 => (hrf r).trans (hregs r hr h16)⟩
      | succ k ih =>
        intro hk st hpcs hms hx5s hx16s hregs heq_hi
        have hnz : st.getReg .x5 ≠ st.getReg .x0 := by
          rw [hx5s, getReg_x0]; intro h; have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
        obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpcs) hpcs hnz
        obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct1) hpct1 (by decide)
        have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 k := by
          rw [hx5_2, hrt1 .x5, hx5s, bv64_sub_one (by omega) (by omega), Nat.add_sub_cancel]
        obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct2) hpct2 (by decide)
        obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct3) hpct3 (by decide)
        have h6_3 : t3.getReg .x6 = BitVec.ofNat 64 (8 * k) := by
          rw [hx6_3, h5_2]; exact slli3_eq_mul8 (by omega)
        have h7_4 : t4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
          rw [sext12_zero, BitVec.add_zero, hx7_4, hrt3 .x11 (by decide), hrt2 .x11 (by decide),
              hrt1 .x11, hregs .x11 (by decide) (by decide), hx11, h6_3, bv64_add]
        obtain ⟨t5, rt5, hpct5, hmt5, hx28_5, hrt5⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct4) hpct4
            hrem (by omega) h7_4 (by decide)
        obtain ⟨t6, rt6, hpct6, hmt6, hx7_6, hrt6⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct5) hpct5 (by decide)
        have h7_6 : t6.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (den + 8 * k) := by
          rw [sext12_zero, BitVec.add_zero, hx7_6, hrt5 .x13 (by decide), hrt4 .x13 (by decide),
              hrt3 .x13 (by decide), hrt2 .x13 (by decide), hrt1 .x13,
              hregs .x13 (by decide) (by decide), hx13,
              hrt5 .x6 (by decide), hrt4 .x6 (by decide), h6_3, bv64_add]
        obtain ⟨t7, rt7, hpct7, hmt7, hx29_7, hrt7⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct6) hpct6
            hden (by omega) h7_6 (by decide)
        have hm7 : t7.mem = s0.mem :=
          hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hms))))))
        have ha_eq : t7.getReg .x28 = rdW s0 (rem + 8 * k) := by
          rw [hrt7 .x28 (by decide), hrt6 .x28 (by decide), hx28_5]
          unfold rdW MachineState.getMem; rw [hmt4, hmt3, hmt2, hmt1, hms]
        have hb_eq : t7.getReg .x29 = rdW s0 (den + 8 * k) := by
          rw [hx29_7]; unfold rdW MachineState.getMem
          rw [hmt6, hmt5, hmt4, hmt3, hmt2, hmt1, hms]
        have hreg7 : ∀ r, IsNotTemp r → r ≠ .x16 → t7.getReg r = s0.getReg r := fun r hr h16 =>
          (hrt7 r hr.2.2.2.2.1).trans ((hrt6 r hr.2.2.1).trans ((hrt5 r hr.2.2.2.1).trans
            ((hrt4 r hr.2.2.1).trans ((hrt3 r hr.2.1).trans ((hrt2 r hr.1).trans
              ((hrt1 r).trans (hregs r hr h16)))))))
        have hx16_7 : t7.getReg .x16 = 1#64 := by
          rw [hrt7 .x16 (by decide), hrt6 .x16 (by decide), hrt5 .x16 (by decide),
              hrt4 .x16 (by decide), hrt3 .x16 (by decide), hrt2 .x16 (by decide), hrt1 .x16, hx16s]
        have rpre := (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
        have hhi_eq : getU s0 (rem + 8 * (k + 1)) (L - (k + 1)) = getU s0 (den + 8 * (k + 1)) (L - (k + 1)) := by
          unfold getU
          exact Finset.sum_congr rfl fun j hj => by
            have hj' : j < L - (k + 1) := Finset.mem_range.mp hj
            rw [show rem + 8 * (k + 1) + 8 * j = rem + 8 * (k + 1 + j) by omega,
                show den + 8 * (k + 1) + 8 * j = den + 8 * (k + 1 + j) by omega,
                heq_hi (k + 1 + j) (by omega) (by omega)]
        have hsp_r := getU_split_at s0 rem L (k + 1) hk
        have hsp_d := getU_split_at s0 den L (k + 1) hk
        rcases Nat.lt_trichotomy (rdW s0 (rem + 8 * k)).toNat (rdW s0 (den + 8 * k)).toNat with hlt | heq | hgt
        · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct7) hpct7
              (by rw [ha_eq, hb_eq]; exact hlt) (pcAt_br base (by omega) (by decide) (by decide))
          obtain ⟨sf, rf, hpcf, hmf, hx16f, hrf⟩ :=
            step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct8) hpct8 (by decide)
          have hlt_full : getU s0 rem L < getU s0 den L := by
            rw [hsp_r, hsp_d, hhi_eq, getU_succ, getU_succ]
            have hlt_lo := getU_lt s0 rem k
            have hge_diff : (rdW s0 (rem + 8 * k)).toNat + 1 ≤ (rdW s0 (den + 8 * k)).toNat := by omega
            have hmul := Nat.mul_le_mul_right (2 ^ (64 * k)) hge_diff
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          refine ⟨sf, (GuardedRunsLe.of_exact ((rpre.thenDo rt8).thenDo rf)).mono (by omega) (by omega),
            hpcf, hmf.trans (hmt8.trans hm7),
            by rw [if_neg (by omega), hx16f, sext12_zero],
            fun r hr h16 => (hrf r h16).trans ((hrt8 r).trans (hreg7 r hr h16))⟩
        · have hab : rdW s0 (rem + 8 * k) = rdW s0 (den + 8 * k) := BitVec.eq_of_toNat_eq heq
          obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct7) hpct7
              (by rw [ha_eq, hb_eq, heq])
          obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct8) hpct8
              (by rw [hrt8 .x28, hrt8 .x29, ha_eq, hb_eq, heq])
          obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
            step_j_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct9) hpct9
              (pcAt_jl base (by omega) (by decide) (by decide))
          obtain ⟨sf, rf, hpcf, hmf, hx16f, hrf⟩ :=
            ih (by omega) t10 hpct10 (hmt10.trans (hmt9.trans (hmt8.trans hm7)))
              (by rw [hrt10 .x5, hrt9 .x5, hrt8 .x5, hrt7 .x5 (by decide), hrt6 .x5 (by decide),
                      hrt5 .x5 (by decide), hrt4 .x5 (by decide), hrt3 .x5 (by decide), h5_2])
              (by rw [hrt10 .x16, hrt9 .x16, hrt8 .x16, hx16_7])
              (fun r hr h16 => (hrt10 r).trans ((hrt9 r).trans ((hrt8 r).trans (hreg7 r hr h16))))
              (fun j hj1 hj2 => by
                by_cases hjk : j = k
                · subst hjk; exact hab
                · exact heq_hi j (by omega) hj2)
          have rtot := (GuardedRunsLe.of_exact (((rpre.thenDo rt8).thenDo rt9).thenDo rt10)).thenDo rf
          exact ⟨sf, rtot.mono (by omega) (by omega), hpcf, hmf, hx16f, hrf⟩
        · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct7) hpct7
              (by rw [ha_eq, hb_eq]; omega)
          obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct8) hpct8
              (by rw [hrt8 .x28, hrt8 .x29, ha_eq, hb_eq]; exact hgt)
              (pcAt_br base (by omega) (by decide) (by decide))
          have hge_full : getU s0 den L ≤ getU s0 rem L := by
            rw [hsp_r, hsp_d, hhi_eq, getU_succ, getU_succ]
            have hlt_lo := getU_lt s0 den k
            have hge_diff : (rdW s0 (den + 8 * k)).toNat + 1 ≤ (rdW s0 (rem + 8 * k)).toNat := by omega
            have hmul := Nat.mul_le_mul_right (2 ^ (64 * k)) hge_diff
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          refine ⟨sf, (GuardedRunsLe.of_exact ((rpre.thenDo rt8).thenDo rf)).mono (by omega) (by omega),
            hpcf, hmf.trans (hmt8.trans hm7),
            by rw [if_pos hge_full, hrf .x16, hrt8 .x16, hx16_7],
            fun r hr h16 => (hrf r).trans ((hrt8 r).trans (hreg7 r hr h16))⟩
    obtain ⟨sf, rloop, hpcf, hmf, hx16f, hrf⟩ :=
      hloop L le_rfl s6 hpc6 (hm6.trans (hm5.trans hm40))
        (by rw [hx5_6, hr5 .x14, hreg4 .x14 (by decide) (by decide), hx14])
        (by rw [hr6 .x16 (by decide), hr5 .x16, hx16_val])
        (fun r hr h16 => (hr6 r hr.1).trans ((hr5 r).trans (hreg4 r hr h16)))
        (fun _ h1 h2 => by omega)
    have rpre := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
    exact ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rloop).mono (by omega) (by omega),
      hpcf, hmf, hx16f, hrf⟩
  · have hne : s4.getReg .x28 ≠ s4.getReg .x0 := by rw [hx28_val, getReg_x0]; exact htop0
    obtain ⟨sf, r5, hpcf, hmf, hrf⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 hne
        (pcAt_br base (by omega) (by decide) (by decide))
    have hge_full : getU s0 den L ≤ getU s0 rem (L + 1) := by
      rw [hrem_split]
      have hpos : 1 ≤ (rdW s0 (rem + 8 * L)).toNat := by
        by_contra h0
        apply htop0; apply BitVec.eq_of_toNat_eq; rw [show (0#64).toNat = 0 from rfl]; omega
      have hlt_d := getU_lt s0 den L
      have hmul : 2 ^ (64 * L) ≤ (rdW s0 (rem + 8 * L)).toNat * 2 ^ (64 * L) :=
        Nat.le_mul_of_pos_left _ hpos
      omega
    have rtot := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
    exact ⟨sf, (GuardedRunsLe.of_exact rtot).mono (by omega) (by omega), hpcf, hmf.trans hm40,
      by rw [if_pos hge_full, hrf .x16, hx16_val],
      fun r hr h16 => (hrf r).trans (hreg4 r hr h16)⟩

-- =====================================================================
-- Section 4: Sub-block 3 `divSubSetBitCode` (31 instrs)
-- =====================================================================

/-- Sub-block 3 (31 instrs): if `x16 != 0`, subtracts `den[0..L-1]` from `rem[0..L]` in-place and
sets bit `x15` (`0 ≤ bit < 64*L`) of `quot[0..L-1]`. Preserves all `IsNotTemp`. -/
def divSubSetBitCode : List Instruction :=
  [ .base (.BEQ  .x16 .x0  (relBranchOff 0 31))      -- 0:  if ge == 0 skip (31)
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 1:  k = 0
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 2:  borrow = 0
  , .base (.BGEU .x5  .x14 (relBranchOff 3 18))      -- 3:  if k >= L goto 18
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))           -- 4:  8*k
  , .base (.ADD  .x28 .x11 .x7)                      -- 5:  rem + 8*k
  , .base (.LD   .x28 .x28 (0 : BitVec 12))          -- 6:  a = rem[k]
  , .base (.ADD  .x29 .x13 .x7)                      -- 7:  den + 8*k
  , .base (.LD   .x29 .x29 (0 : BitVec 12))          -- 8:  b = den[k]
  , .base (.SLTU .x31 .x28 .x29)                     -- 9:  b1 = a < b
  , .base (.SUB  .x30 .x28 .x29)                     -- 10: d1 = a - b
  , .base (.SLTU .x29 .x30 .x6)                      -- 11: b2 = d1 < borrow
  , .base (.SUB  .x28 .x30 .x6)                      -- 12: d2 = d1 - borrow
  , .base (.OR   .x6  .x31 .x29)                     -- 13: borrow'
  , .base (.ADD  .x7  .x11 .x7)                      -- 14: rem + 8*k
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 15: rem[k] = d2
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 16: k++
  , .base (.JAL  .x0  (relJalOff 17 3))              -- 17: goto 3
  -- Subtract borrow from rem[L] (18..22)
  , .base (.SLLI .x7  .x14 (3 : BitVec 6))           -- 18: 8*L
  , .base (.ADD  .x7  .x11 .x7)                      -- 19: rem + 8*L
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 20: rem[L]
  , .base (.SUB  .x28 .x28 .x6)                      -- 21: rem[L] - borrow
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 22: rem[L] = ...
  -- Set bit `bit` in `quot` (23..30)
  , .base (.SRLI .x5  .x15 (6 : BitVec 6))           -- 23: w = bit / 64
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 24: 8*w
  , .base (.ADD  .x7  .x10 .x5)                      -- 25: quot + 8*w
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 26: quot[w]
  , .base (.ADDI .x29 .x0  (1 : BitVec 12))          -- 27: 1
  , .base (.SLL  .x29 .x29 .x15)                     -- 28: 1 << (bit % 64)
  , .base (.OR   .x28 .x28 .x29)                     -- 29: quot[w] | mask
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 30: quot[w] = ...
  ]

private theorem divSub_loop_step {regions : MemoryRegions} {image : Image}
    {base rem den L k : Nat} {s0 st : State}
    (hslice : SliceAt image base divSubSetBitCode)
    (hrem : BufOk regions image rem (L + 1) true)
    (hden : BufOk regions image den L false)
    (hdisj_rd : rem + 8 * (L + 1) ≤ den ∨ den + 8 * L ≤ rem)
    (hL : L < 2 ^ 56) (hk : k < L)
    (hpc : st.pc = pcAt (base + 3))
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 k)
    (hbr : (st.getReg .x6).toNat ≤ 1)
    (hreg : ∀ r, IsNotTemp r → st.getReg r = s0.getReg r)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 rem)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 den)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L)
    (hmem : MemOnlyIn s0 st rem (rem + 8 * k))
    (hdiff : getU st rem k + getU s0 den k = getU s0 rem k + (st.getReg .x6).toNat * 2 ^ (64 * k)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 15 15 ∧
      st'.pc = pcAt (base + 3) ∧
      st'.getReg .x5 = BitVec.ofNat 64 (k + 1) ∧
      (st'.getReg .x6).toNat ≤ 1 ∧
      (∀ r, IsNotTemp r → st'.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 st' rem (rem + 8 * (k + 1)) ∧
      getU st' rem (k + 1) + getU s0 den (k + 1) =
        getU s0 rem (k + 1) + (st'.getReg .x6).toNat * 2 ^ (64 * (k + 1)) := by
  have hrem_lt := hrem.lt_pow64
  have hden_lt := hden.lt_pow64
  have hx11k := (hreg .x11 (by decide)).trans hx11
  have hx13k := (hreg .x13 (by decide)).trans hx13
  have hx14k := (hreg .x14 (by decide)).trans hx14
  have hlt : (st.getReg .x5).toNat < (st.getReg .x14).toNat := by
    rw [hx5, hx14k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc) hpc hlt
  obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct2) hpct2 (by decide)
  have h7_2 : t2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by
    rw [hx7_2, hrt1 .x5, hx5]; exact slli3_eq_mul8 (by omega)
  have h28_3 : t3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx28_3, hrt2 .x11 (by decide), hrt1 .x11, hx11k, h7_2, bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct3) hpct3
      hrem.toRead (by omega) h28_3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct4) hpct4 (by decide)
  have h29_5 : t5.getReg .x29 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (den + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx29_5, hrt4 .x13 (by decide), hrt3 .x13 (by decide),
        hrt2 .x13 (by decide), hrt1 .x13, hx13k,
        hrt4 .x7 (by decide), hrt3 .x7 (by decide), h7_2, bv64_add]
  obtain ⟨t6, rt6, hpct6, hmt6, hx29_6, hrt6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct5) hpct5
      hden hk h29_5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx31_7, hrt7⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx30_8, hrt8⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx29_9, hrt9⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct8) hpct8 (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hx28_10, hrt10⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct9) hpct9 (by decide)
  obtain ⟨t11, rt11, hpct11, hmt11, hx6_11, hrt11⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct10) hpct10 (by decide)
  obtain ⟨t12, rt12, hpct12, hmt12, hx7_12, hrt12⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct11) hpct11 (by decide)
  have h11_nt : ∀ r, IsNotTemp r → t11.getReg r = s0.getReg r := fun r hr =>
    (hrt11 r hr.2.1).trans ((hrt10 r hr.2.2.2.1).trans ((hrt9 r hr.2.2.2.2.1).trans
      ((hrt8 r hr.2.2.2.2.2.1).trans ((hrt7 r hr.2.2.2.2.2.2).trans ((hrt6 r hr.2.2.2.2.1).trans
        ((hrt5 r hr.2.2.2.2.1).trans ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.2.1).trans
          ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hreg r hr)))))))))))
  have h7_12 : t12.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx7_12, h11_nt .x11 (by decide), hx11,
        hrt11 .x7 (by decide), hrt10 .x7 (by decide), hrt9 .x7 (by decide), hrt8 .x7 (by decide),
        hrt7 .x7 (by decide), hrt6 .x7 (by decide), hrt5 .x7 (by decide), hrt4 .x7 (by decide),
        hrt3 .x7 (by decide), h7_2, bv64_add]
  obtain ⟨t13, rt13, hpct13, hwr13, hfr13, hrt13⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct12) hpct12
      hrem (by omega) h7_12
  obtain ⟨t14, rt14, hpct14, hmt14, hx5_14, hrt14⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct13) hpct13
      (by decide)
      ((hrt13 .x5).trans ((hrt12 .x5 (by decide)).trans ((hrt11 .x5 (by decide)).trans
        ((hrt10 .x5 (by decide)).trans ((hrt9 .x5 (by decide)).trans ((hrt8 .x5 (by decide)).trans
          ((hrt7 .x5 (by decide)).trans ((hrt6 .x5 (by decide)).trans ((hrt5 .x5 (by decide)).trans
            ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans
              ((hrt1 .x5).trans hx5)))))))))))))
      (by decide)
  obtain ⟨t15, rt15, hpct15, hmt15, hrt15⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct14) hpct14
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hm12 : t12.mem = st.mem :=
    hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans
      (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))))))
  set a := rdW s0 (rem + 8 * k)
  set b := rdW s0 (den + 8 * k)
  set br := st.getReg .x6
  have ha_val : t6.getReg .x28 = a := by
    rw [hrt6 .x28 (by decide), hrt5 .x28 (by decide), hx28_4]
    have : rdW t3 (rem + 8 * k) = rdW st (rem + 8 * k) := by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
    rw [this]; exact hmem (rem + 8 * k) (by omega) (by omega)
  have hb_val : t6.getReg .x29 = b := by
    rw [hx29_6]
    have : rdW t5 (den + 8 * k) = rdW st (den + 8 * k) := by
      unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]
    rw [this]; exact hmem (den + 8 * k) (by omega) (by rcases hdisj_rd with h | h <;> omega)
  have hbr_8 : t8.getReg .x6 = br := by
    rw [hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6 (by decide), hrt5 .x6 (by decide),
        hrt4 .x6 (by decide), hrt3 .x6 (by decide), hrt2 .x6 (by decide), hrt1 .x6]
  have hd1_val : t8.getReg .x30 = a - b := by
    rw [hx30_8, hrt7 .x28 (by decide), hrt7 .x29 (by decide), ha_val, hb_val]
  have hd2_val : t12.getReg .x28 = (a - b) - br := by
    rw [hrt12 .x28 (by decide), hrt11 .x28 (by decide), hx28_10, hrt9 .x30 (by decide), hd1_val,
        hrt9 .x6 (by decide), hbr_8]
  have hbout_val : t15.getReg .x6 =
      ((if BitVec.ult a b then 1#64 else 0#64) ||| (if BitVec.ult (a - b) br then 1#64 else 0#64)) := by
    rw [hrt15 .x6, hrt14 .x6 (by decide), hrt13 .x6, hrt12 .x6 (by decide), hx6_11,
        hrt10 .x31 (by decide), hrt9 .x31 (by decide), hrt8 .x31 (by decide), hx31_7, ha_val, hb_val,
        hrt10 .x29 (by decide), hx29_9, hd1_val, hbr_8]
  have hm_post : t15.mem = t13.mem := hmt15.trans hmt14
  have hwr_t15 : rdW t15 (rem + 8 * k) = (a - b) - br := by
    have : rdW t15 (rem + 8 * k) = rdW t13 (rem + 8 * k) := by unfold rdW MachineState.getMem; rw [hm_post]
    rw [this, hwr13, hd2_val]
  have hprev : getU t15 rem k = getU st rem k := getU_congr fun j hj => by
    have : rdW t15 (rem + 8 * j) = rdW t13 (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
    rw [this, hfr13 (rem + 8 * j) (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hm12]
  have harith := sub_borrow_step a b br hbr
  have hrun := (((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14).thenDo rt15
  refine ⟨t15, GuardedRunsLe.of_exact hrun, hpct15, (hrt15 .x5).trans hx5_14,
    by rw [hbout_val]; exact harith.1,
    fun r hr => (hrt15 r).trans ((hrt14 r hr.1).trans ((hrt13 r).trans ((hrt12 r hr.2.2.1).trans (h11_nt r hr)))),
    fun addr ha hdisj => by
      have : rdW t15 addr = rdW t13 addr := by unfold rdW MachineState.getMem; rw [hm_post]
      rw [this, hfr13 addr ha (by omega)]
      have : rdW t12 addr = rdW st addr := by unfold rdW MachineState.getMem; rw [hm12]
      rw [this]; exact hmem addr ha (by omega),
    ?_⟩
  rw [getU_succ, getU_succ, getU_succ, hprev, hwr_t15, hbout_val,
      show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
  have hmul := congrArg (· * 2 ^ (64 * k)) harith.2
  linarith

theorem divSubSetBit_spec {regions : MemoryRegions} {image : Image}
    {base quot rem den L bit : Nat} {ge : Bool} {s0 : State}
    (hslice : SliceAt image base divSubSetBitCode)
    (hquot : BufOk regions image quot L true)
    (hrem : BufOk regions image rem (L + 1) true)
    (hden : BufOk regions image den L false)
    (hdisj_qr : quot + 8 * L ≤ rem ∨ rem + 8 * (L + 1) ≤ quot)
    (hdisj_rd : rem + 8 * (L + 1) ≤ den ∨ den + 8 * L ≤ rem)
    (hL : L < 2 ^ 56) (hbit : bit < 64 * L)
    (hge_cond : ge = true → getU s0 den L ≤ getU s0 rem (L + 1))
    (hbit0 : ((rdW s0 (quot + 8 * (bit / 64))).toNat / 2 ^ (bit % 64)) % 2 = 0)
    (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 quot)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 rem)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 den)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 bit)
    (hx16 : s0.getReg .x16 = if ge then 1#64 else 0#64) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (15 * L + 17) (15 * L + 17) ∧
      sf.pc = pcAt (base + 31) ∧
      (∀ a, a < 2 ^ 64 → (a + 8 ≤ quot ∨ quot + 8 * L ≤ a) →
        (a + 8 ≤ rem ∨ rem + 8 * (L + 1) ≤ a) → rdW sf a = rdW s0 a) ∧
      (∀ r, IsNotTemp r → sf.getReg r = s0.getReg r) ∧
      getU sf rem (L + 1) = (if ge then getU s0 rem (L + 1) - getU s0 den L else getU s0 rem (L + 1)) ∧
      getU sf quot L = (if ge then getU s0 quot L + 2 ^ bit else getU s0 quot L) := by
  have hquot_lt := hquot.lt_pow64
  have hrem_lt := hrem.lt_pow64
  cases ge with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hx16 ⊢
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc
        (by rw [hx16, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
    exact ⟨sf, (GuardedRunsLe.of_exact rf).mono (by omega) (by omega), hpcf,
      fun a _ _ _ => by unfold rdW MachineState.getMem; rw [hmf],
      fun r _ => hrf r,
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]⟩
  | true =>
    simp only [↓reduceIte] at hx16 ⊢
    have hge_le := hge_cond rfl
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc
        (by rw [hx16, getReg_x0]; decide)
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
    rw [sext12_zero] at hx5_2 hx6_3
    have hloop : ∀ k ≤ L, ∃ sk : State, GuardedRunsLe regions image s3 sk (15 * k) (15 * k) ∧
        sk.pc = pcAt (base + 3) ∧
        sk.getReg .x5 = BitVec.ofNat 64 k ∧
        (sk.getReg .x6).toNat ≤ 1 ∧
        (∀ r, IsNotTemp r → sk.getReg r = s0.getReg r) ∧
        MemOnlyIn s0 sk rem (rem + 8 * k) ∧
        getU sk rem k + getU s0 den k = getU s0 rem k + (sk.getReg .x6).toNat * 2 ^ (64 * k) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨s3, GuardedRunsLe.zero _ _ _, hpc3, (hr3 .x5 (by decide)).trans hx5_2,
          by rw [hx6_3, show (0#64).toNat = 0 from rfl]; omega,
          fun r hr => (hr3 r hr.2.1).trans ((hr2 r hr.1).trans (hr1 r)),
          MemOnlyIn.of_mem_eq (hm3.trans (hm2.trans hm1)) _ _,
          by rw [getU_zero, getU_zero, getU_zero, hx6_3, show (0#64).toNat = 0 from rfl]; decide⟩
      | succ k ih =>
        intro hk
        obtain ⟨sk, rk, hpck, hx5k, hbrk, hregk, hmemk, hdiffk⟩ := ih (by omega)
        obtain ⟨sk1, rstep, hpck1, hx5k1, hbrk1, hregk1, hmemk1, hdiffk1⟩ :=
          divSub_loop_step hslice hrem hden hdisj_rd hL (by omega) hpck hx5k hbrk hregk
            hx11 hx13 hx14 hmemk hdiffk
        exact ⟨sk1, (rk.thenDo rstep).mono (by omega) (by omega), hpck1, hx5k1, hbrk1, hregk1, hmemk1, hdiffk1⟩
    obtain ⟨sl, rloop, hpcl, hx5l, hbrl, hregl, hmeml, hdiffl⟩ := hloop L le_rfl
    -- Exit loop (3 → 18) + subtract borrow from rem[L] (18..22)
    have hge_L : (sl.getReg .x14).toNat ≤ (sl.getReg .x5).toNat := by
      rw [hx5l, (hregl .x14 (by decide)).trans hx14]
    obtain ⟨t0, rt0, hpct0, hmt0, hrt0⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpcl) hpcl hge_L
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t1, rt1, hpct1, hmt1, hx7_1, hrt1⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct0) hpct0 (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct1) hpct1 (by decide)
    have h7_1 : t1.getReg .x7 = BitVec.ofNat 64 (8 * L) := by
      rw [hx7_1, hrt0 .x14, hregl .x14 (by decide), hx14]; exact slli3_eq_mul8 (by omega)
    have h7_2 : t2.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * L) := by
      rw [sext12_zero, BitVec.add_zero, hx7_2, hrt1 .x11 (by decide), hrt0 .x11,
          hregl .x11 (by decide), hx11, h7_1, bv64_add]
    obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct2) hpct2
        hrem.toRead (by omega) h7_2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct3) hpct3 (by decide)
    have h7_4 : t4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * L) := by
      rw [hrt4 .x7 (by decide), hrt3 .x7 (by decide), h7_2]
    obtain ⟨t5, rt5, hpct5, hwr5, hfr5, hrt5⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpct4) hpct4
        hrem (by omega) h7_4
    -- Set bit `bit` in `quot` (23..30)
    have hreg5 : ∀ r, IsNotTemp r → t5.getReg r = s0.getReg r := fun r hr =>
      (hrt5 r).trans ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.2.1).trans
        ((hrt2 r hr.2.2.1).trans ((hrt1 r hr.2.2.1).trans ((hrt0 r).trans (hregl r hr))))))
    obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpct5) hpct5 (by decide)
    obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpcu1) hpcu1 (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx7_u3, hru3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpcu2) hpcu2 (by decide)
    have h5_u1 : u1.getReg .x5 = BitVec.ofNat 64 (bit / 64) := by
      rw [hx5_u1, hreg5 .x15 (by decide), hx15]; exact bv64_srli6_div64 (by omega)
    have h5_u2 : u2.getReg .x5 = BitVec.ofNat 64 (8 * (bit / 64)) := by
      rw [hx5_u2, h5_u1]; exact slli3_eq_mul8 (by omega)
    have h7_u3 : u3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (quot + 8 * (bit / 64)) := by
      rw [sext12_zero, BitVec.add_zero, hx7_u3, hru2 .x10 (by decide), hru1 .x10 (by decide),
          hreg5 .x10 (by decide), hx10, h5_u2, bv64_add]
    obtain ⟨u4, ru4, hpcu4, hmu4, hx28_u4, hru4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpcu3) hpcu3
        hquot.toRead (by omega) h7_u3 (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx29_u5, hru5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpcu4) hpcu4 (by decide)
    obtain ⟨u6, ru6, hpcu6, hmu6, hx29_u6, hru6⟩ :=
      step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpcu5) hpcu5 (by decide)
    obtain ⟨u7, ru7, hpcu7, hmu7, hx28_u7, hru7⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpcu6) hpcu6 (by decide)
    have h7_u7 : u7.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (quot + 8 * (bit / 64)) := by
      rw [hru7 .x7 (by decide), hru6 .x7 (by decide), hru5 .x7 (by decide), hru4 .x7 (by decide), h7_u3]
    obtain ⟨sf, ru8, hpcf, hwr_q, hfr_q, hru8⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpcu7) hpcu7
        hquot (by omega) h7_u7
    -- Prove memory & arithmetic postconditions
    have hm_t4 : t4.mem = sl.mem := hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmt0)))
    have hm_u7 : u7.mem = t5.mem :=
      hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))
    have hremL_orig : rdW t2 (rem + 8 * L) = rdW s0 (rem + 8 * L) := by
      have : rdW t2 (rem + 8 * L) = rdW sl (rem + 8 * L) := by
        unfold rdW MachineState.getMem; rw [hmt2, hmt1, hmt0]
      rw [this]; exact hmeml (rem + 8 * L) (by omega) (by omega)
    have hbr_3 : t3.getReg .x6 = sl.getReg .x6 := by
      rw [hrt3 .x6 (by decide), hrt2 .x6 (by decide), hrt1 .x6 (by decide), hrt0 .x6]
    have hremL_ge : (sl.getReg .x6).toNat ≤ (rdW s0 (rem + 8 * L)).toNat := by
      have hsp := getU_succ s0 rem L
      have hlt_sl := getU_lt sl rem L
      by_contra hgt
      have h1 : (rdW s0 (rem + 8 * L)).toNat + 1 ≤ (sl.getReg .x6).toNat := by omega
      have h2 : ((rdW s0 (rem + 8 * L)).toNat + 1) * 2 ^ (64 * L) ≤ (sl.getReg .x6).toNat * 2 ^ (64 * L) :=
        Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    have hremL_wr : rdW t5 (rem + 8 * L) = rdW s0 (rem + 8 * L) - sl.getReg .x6 := by
      rw [hwr5, hx28_4, hx28_3, hremL_orig, hbr_3]
    have hrem_t5 : getU t5 rem (L + 1) = getU s0 rem (L + 1) - getU s0 den L := by
      rw [getU_succ t5 rem L, getU_succ s0 rem L, hremL_wr]
      have hlo_eq : getU t5 rem L = getU sl rem L := getU_congr fun j hj => by
        rw [hfr5 (rem + 8 * j) (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hm_t4]
      rw [hlo_eq, BitVec.toNat_sub]
      have htop_sub : (2 ^ 64 - (sl.getReg .x6).toNat + (rdW s0 (rem + 8 * L)).toNat) % 2 ^ 64 =
          (rdW s0 (rem + 8 * L)).toNat - (sl.getReg .x6).toNat := by
        have := (rdW s0 (rem + 8 * L)).isLt; omega
      rw [htop_sub, Nat.sub_mul]
      have hmul_le : (sl.getReg .x6).toNat * 2 ^ (64 * L) ≤ (rdW s0 (rem + 8 * L)).toNat * 2 ^ (64 * L) :=
        Nat.mul_le_mul_right _ hremL_ge
      omega
    have hrem_sf : getU sf rem (L + 1) = getU s0 rem (L + 1) - getU s0 den L := by
      rw [← hrem_t5]
      refine getU_congr fun j hj => ?_
      rw [hfr_q (rem + 8 * j) (by omega) (by rcases hdisj_qr with h | h <;> omega)]
      unfold rdW MachineState.getMem; rw [hm_u7]
    have hq_orig : ∀ j < L, rdW u7 (quot + 8 * j) = rdW s0 (quot + 8 * j) := fun j hj => by
      have : rdW u7 (quot + 8 * j) = rdW t5 (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_u7]
      rw [this, hfr5 (quot + 8 * j) (by omega) (by rcases hdisj_qr with h | h <;> omega)]
      have : rdW t4 (quot + 8 * j) = rdW sl (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_t4]
      rw [this]; exact hmeml (quot + 8 * j) (by omega) (by rcases hdisj_qr with h | h <;> omega)
    have hq_wr_val : u7.getReg .x28 = rdW s0 (quot + 8 * (bit / 64)) ||| (1#64 <<< (bit % 64)) := by
      rw [hx28_u7, hru6 .x28 (by decide), hru5 .x28 (by decide), hx28_u4,
          show rdW u3 (quot + 8 * (bit / 64)) = rdW u7 (quot + 8 * (bit / 64)) by
            unfold rdW MachineState.getMem; rw [hmu7, hmu6, hmu5, hmu4],
          hq_orig (bit / 64) (by omega),
          hx29_u6, hx29_u5, sext12_one,
          hru5 .x15 (by decide), hru4 .x15 (by decide), hru3 .x15 (by decide),
          hru2 .x15 (by decide), hru1 .x15 (by decide), hreg5 .x15 (by decide), hx15,
          bv64_toNat_eq (by omega)]
    have hquot_sf : getU sf quot L = getU s0 quot L + 2 ^ bit := by
      unfold getU
      set w := bit / 64
      have hw : w ∈ Finset.range L := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hw, ← Finset.add_sum_erase _ (fun i => (rdW s0 (quot + 8 * i)).toNat * 2 ^ (64 * i)) hw]
      have hoth : ∑ i ∈ (Finset.range L).erase w, (rdW sf (quot + 8 * i)).toNat * 2 ^ (64 * i) =
          ∑ i ∈ (Finset.range L).erase w, (rdW s0 (quot + 8 * i)).toNat * 2 ^ (64 * i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne := (Finset.mem_erase.mp hi).1
        have hiL := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
        rw [hfr_q (quot + 8 * i) (by omega) (by omega), hq_orig i hiL]
      rw [hoth, hwr_q, hq_wr_val, bv64_or_pow2_of_bit_zero (Nat.mod_lt bit (by decide)) hbit0,
          Nat.add_mul, ← Nat.pow_add, show bit % 64 + 64 * w = bit by omega]
      omega
    have rtail := ((((((((((((rt0.thenDo rt1).thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo
      ru1).thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8
    have rtot := ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rloop).thenDo
      (GuardedRunsLe.of_exact rtail)
    refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
      fun a ha hnq hnr => by
        rw [hfr_q a ha (by omega)]
        have : rdW u7 a = rdW t5 a := by unfold rdW MachineState.getMem; rw [hm_u7]
        rw [this, hfr5 a ha (by omega)]
        have : rdW t4 a = rdW sl a := by unfold rdW MachineState.getMem; rw [hm_t4]
        rw [this]; exact hmeml a ha (by omega),
      fun r hr =>
        (hru8 r).trans ((hru7 r hr.2.2.2.1).trans ((hru6 r hr.2.2.2.2.1).trans
          ((hru5 r hr.2.2.2.2.1).trans ((hru4 r hr.2.2.2.1).trans ((hru3 r hr.2.2.1).trans
            ((hru2 r hr.1).trans ((hru1 r hr.1).trans (hreg5 r hr)))))))),
      hrem_sf, hquot_sf⟩

-- =====================================================================

end Submission.Step0
