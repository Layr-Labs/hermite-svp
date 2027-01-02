import Submission.Compressor.Babai.Layout

/-!
# Project 3: Babai Compression — Relocatable RV64IM Bit-Writer (`BitWriter`)

Zero `DIVU`/`REMU`, 100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`,
`(base : Nat)`.

Provides:
1. `zeroBufCode` (6 instrs, `4*W + 2` cycles): zeroes `W` aligned 64-bit words of `PackedVec`,
   establishing `BitsWritten s' outPtr W []` with `MemOnlyIn s s' outPtr (outPtr + 8 * W)`.
2. `writeCoord2MCode ovfRel` (70 instrs): writes one 2-Mode Pure-Shift Rice coordinate
   `encodeCoord2M cp u` (LSB-first `Unary` `0^Q 1` or `Shifted-3` + `m`-bit `encodeFixedLE`)
   into `outPtr` with wrap-free exact `B`-bit overflow check jumping to `base + ovfRel`,
   maintaining canonical zero-padding (`BitsWritten`) and strict `MemOnlyIn` framing.
-/

namespace Compressor.Babai

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Pure Bit-Level Memory Update Lemmas for `BitsWritten`
-- =====================================================================

/-- Setting bit `pos` (where `pos = bs.length` and `pos < 64 * W`) via `word |= (1 << (pos & 63))`
transforms `BitsWritten s ptr W bs` into `BitsWritten s' ptr W (bs ++ [true])`. -/
theorem bitsWritten_set_one {s s' : State} {ptr W : Nat} {bs : List Bool}
    (hw : BitsWritten s ptr W bs) (hlt : bs.length < 64 * W) (hpos_lt : bs.length < 2 ^ 64)
    (hwr : rdW s' (ptr + 8 * (bs.length / 64)) =
      rdW s (ptr + 8 * (bs.length / 64)) ||| (1#64 <<< ((BitVec.ofNat 64 bs.length).toNat % 64)))
    (hoth : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * (bs.length / 64) → rdW s' a = rdW s a)
    (hptr : ptr + 8 * W ≤ 2 ^ 64) :
    BitsWritten s' ptr W (bs ++ [true]) := by
  have hsh : (BitVec.ofNat 64 bs.length).toNat % 64 = bs.length % 64 := by
    rw [bv64_toNat_eq hpos_lt]
  rw [hsh] at hwr
  refine ⟨by rw [List.length_append, List.length_singleton]; omega, fun i hi b hb => ?_⟩
  have haddr_lt : ptr + 8 * i < 2 ^ 64 := by omega
  by_cases hi_eq : i = bs.length / 64
  · subst hi_eq
    rw [hwr, BitVec.getLsbD_or, hw.2 _ hi b hb, BitVec.getLsbD_shiftLeft]
    by_cases hb_eq : b = bs.length % 64
    · subst hb_eq
      have hidx : 64 * (bs.length / 64) + bs.length % 64 = bs.length := by omega
      have hlt_new : bs.length < (bs ++ [true]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [hidx, Nat.lt_irrefl, hlt_new, ↓reduceDIte,
        List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      simp only [hb, decide_true, Bool.true_and, decide_false, Bool.not_false,
        BitVec.getLsbD_ofNat, Nat.testBit_zero, Nat.one_mod, Bool.false_or,
        show (0 : Nat) < 64 by decide]
    · have hbit0 : (decide (b < 64) && !decide (b < bs.length % 64) &&
          (1#64).getLsbD (b - bs.length % 64)) = false := by
        by_cases hltb : b < bs.length % 64
        · simp only [hltb, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
        · have hpos : 0 < b - bs.length % 64 := by omega
          have h1 : (1#64).getLsbD (b - bs.length % 64) = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : 1 / 2 ^ (b - bs.length % 64) = 0 := Nat.div_eq_of_lt (by
              have : 2 ^ 1 ≤ 2 ^ (b - bs.length % 64) := Nat.pow_le_pow_right (by decide) hpos
              omega)
            rw [hdiv]; simp only [Nat.zero_mod, show decide (0 = 1) = false from rfl, Bool.and_false]
          rw [h1, Bool.and_false]
      rw [hbit0, Bool.or_false]
      have hne_idx : 64 * (bs.length / 64) + b ≠ bs.length := by omega
      by_cases hlt_old : 64 * (bs.length / 64) + b < bs.length
      · have hlt_new : 64 * (bs.length / 64) + b < (bs ++ [true]).length := by
          rw [List.length_append, List.length_singleton]; omega
        simp only [hlt_old, hlt_new, ↓reduceDIte, List.getElem_append_left hlt_old]
      · have hnot_new : ¬(64 * (bs.length / 64) + b < (bs ++ [true]).length) := by
          rw [List.length_append, List.length_singleton]; omega
        simp only [hlt_old, hnot_new, ↓reduceDIte]
  · have hne : ptr + 8 * i ≠ ptr + 8 * (bs.length / 64) := by omega
    rw [hoth (ptr + 8 * i) haddr_lt hne, hw.2 i hi b hb]
    have hne_idx : 64 * i + b ≠ bs.length := by omega
    by_cases hlt_old : 64 * i + b < bs.length
    · have hlt_new : 64 * i + b < (bs ++ [true]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [hlt_old, hlt_new, ↓reduceDIte, List.getElem_append_left hlt_old]
    · have hnot_new : ¬(64 * i + b < (bs ++ [true]).length) := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [hlt_old, hnot_new, ↓reduceDIte]

/-- Appending `k` zero bits (`List.replicate k false`) requires ZERO memory writes since
`BitsWritten` already guarantees all bits `≥ bs.length` are `false`! -/
theorem bitsWritten_append_zeros {s : State} {ptr W k : Nat} {bs : List Bool}
    (hw : BitsWritten s ptr W bs) (hlen : bs.length + k ≤ 64 * W) :
    BitsWritten s ptr W (bs ++ List.replicate k false) := by
  refine ⟨by rw [List.length_append, List.length_replicate]; exact hlen, fun i hi b hb => ?_⟩
  rw [hw.2 i hi b hb]
  by_cases hlt_old : 64 * i + b < bs.length
  · have hlt_new : 64 * i + b < (bs ++ List.replicate k false).length := by
      rw [List.length_append, List.length_replicate]; omega
    simp only [hlt_old, hlt_new, ↓reduceDIte, List.getElem_append_left hlt_old]
  · simp only [hlt_old, ↓reduceDIte]
    by_cases hlt_new : 64 * i + b < (bs ++ List.replicate k false).length
    · simp only [hlt_new, ↓reduceDIte, List.getElem_append_right (Nat.le_of_not_lt hlt_old),
        List.getElem_replicate]
    · simp only [hlt_new, ↓reduceDIte]

/-- Bit `j` of `encodeFixedLE m v` equals `v.testBit j` for `j < m`. -/
theorem encodeFixedLE_getElem (m v j : Nat) (hj : j < m) :
    (encodeFixedLE m v)[j]'(by rw [encodeFixedLE_length]; exact hj) = v.testBit j := by
  induction m generalizing v j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    cases j with
    | zero =>
      simp only [encodeFixedLE, List.getElem_cons_zero, Nat.testBit_zero]
    | succ j' =>
      simp only [encodeFixedLE, List.getElem_cons_succ, Nat.testBit_succ]
      exact ih (v / 2) j' (Nat.lt_of_succ_lt_succ hj)

/-- Writing `width` LSB-first bits (`1 ≤ width < 64`) of `val` (`val.toNat < 2^width`) at `pos = bs.length`
into word `pos / 64` (and word `pos / 64 + 1` iff `pos % 64 + width > 64`) updates
`BitsWritten s ptr W bs` to `BitsWritten s' ptr W (bs ++ encodeFixedLE width val.toNat)`. -/
theorem bitsWritten_write_bits {s s' : State} {ptr W width : Nat} {val : BitVec 64} {bs : List Bool}
    (hw : BitsWritten s ptr W bs)
    (hw1 : 1 ≤ width) (hw64 : width < 64)
    (hval : val.toNat < 2 ^ width)
    (hlen : bs.length + width ≤ 64 * W)
    (hptr : ptr + 8 * W ≤ 2 ^ 64)
    (hw0 : rdW s' (ptr + 8 * (bs.length / 64)) =
      rdW s (ptr + 8 * (bs.length / 64)) ||| (val <<< (bs.length % 64)))
    (hw1_spill : bs.length % 64 + width > 64 →
      rdW s' (ptr + 8 * (bs.length / 64 + 1)) = val >>> (64 - bs.length % 64))
    (hoth : ∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * (bs.length / 64) →
      (bs.length % 64 + width > 64 → a ≠ ptr + 8 * (bs.length / 64 + 1)) →
      rdW s' a = rdW s a) :
    BitsWritten s' ptr W (bs ++ encodeFixedLE width val.toNat) := by
  have hlen_enc : (bs ++ encodeFixedLE width val.toNat).length = bs.length + width := by
    rw [List.length_append, encodeFixedLE_length]
  have hval_bit_hi : ∀ t, width ≤ t → val.getLsbD t = false := by
    intro t ht
    rw [BitVec.getLsbD_eq_getElem?_getD]
    by_cases ht64 : t < 64
    · rw [BitVec.getElem?_eq_getElem ht64, Option.getD_some, BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ width ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
      have hdiv : val.toNat / 2 ^ t = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hval hpow)
      rw [hdiv]; rfl
    · rw [BitVec.getElem?_eq_none (Nat.le_of_not_lt ht64)]; rfl
  refine ⟨by rw [hlen_enc]; exact hlen, fun i hi b hb => ?_⟩
  have haddr_lt : ptr + 8 * i < 2 ^ 64 := by omega
  by_cases hi0 : i = bs.length / 64
  · subst hi0
    rw [hw0, BitVec.getLsbD_or, hw.2 _ hi b hb, BitVec.getLsbD_shiftLeft]
    by_cases hlt_old : 64 * (bs.length / 64) + b < bs.length
    · have hb_lt : b < bs.length % 64 := by omega
      have hlt_new : 64 * (bs.length / 64) + b < (bs ++ encodeFixedLE width val.toNat).length := by
        rw [hlen_enc]; omega
      simp only [hb, decide_true, Bool.true_and, hb_lt, Bool.not_true, Bool.false_and,
        Bool.or_false, hlt_old, hlt_new, ↓reduceDIte, List.getElem_append_left hlt_old]
    · have hb_ge : bs.length % 64 ≤ b := by omega
      have hnot_lt : ¬(b < bs.length % 64) := by omega
      simp only [hlt_old, ↓reduceDIte, Bool.false_or, hb, decide_true, Bool.true_and, hnot_lt,
        decide_false, Bool.not_false]
      by_cases hlt_new : 64 * (bs.length / 64) + b < (bs ++ encodeFixedLE width val.toNat).length
      · have hdiff : 64 * (bs.length / 64) + b - bs.length = b - bs.length % 64 := by omega
        have hdiff_lt : b - bs.length % 64 < width := by rw [hlen_enc] at hlt_new; omega
        simp only [hlt_new, ↓reduceDIte, List.getElem_append_right (Nat.le_of_not_lt hlt_old), hdiff]
        rw [encodeFixedLE_getElem width val.toNat (b - bs.length % 64) hdiff_lt]
        rfl
      · simp only [hlt_new, ↓reduceDIte]
        rw [hlen_enc] at hlt_new
        exact hval_bit_hi (b - bs.length % 64) (by omega)
  · by_cases hsp : bs.length % 64 + width > 64 ∧ i = bs.length / 64 + 1
    · rcases hsp with ⟨hspill, rfl⟩
      rw [hw1_spill hspill, BitVec.getLsbD_ushiftRight]
      by_cases hlt_new : 64 * (bs.length / 64 + 1) + b < (bs ++ encodeFixedLE width val.toNat).length
      · have hge_old : bs.length ≤ 64 * (bs.length / 64 + 1) + b := by omega
        have hdiff : 64 * (bs.length / 64 + 1) + b - bs.length = (64 - bs.length % 64) + b := by omega
        have hdiff_lt : (64 - bs.length % 64) + b < width := by rw [hlen_enc] at hlt_new; omega
        simp only [hlt_new, ↓reduceDIte, List.getElem_append_right hge_old, hdiff]
        rw [encodeFixedLE_getElem width val.toNat ((64 - bs.length % 64) + b) hdiff_lt]
        rfl
      · simp only [hlt_new, ↓reduceDIte]
        rw [hlen_enc] at hlt_new
        exact hval_bit_hi (64 - bs.length % 64 + b) (by omega)
    · have hne0 : ptr + 8 * i ≠ ptr + 8 * (bs.length / 64) := by omega
      have hne1 : bs.length % 64 + width > 64 → ptr + 8 * i ≠ ptr + 8 * (bs.length / 64 + 1) := by
        intro hsp' heq; exact hsp ⟨hsp', by omega⟩
      rw [hoth (ptr + 8 * i) haddr_lt hne0 hne1, hw.2 i hi b hb]
      by_cases hlt_old : 64 * i + b < bs.length
      · have hlt_new : 64 * i + b < (bs ++ encodeFixedLE width val.toNat).length := by
          rw [hlen_enc]; omega
        simp only [hlt_old, hlt_new, ↓reduceDIte, List.getElem_append_left hlt_old]
      · have hnot_new : ¬(64 * i + b < (bs ++ encodeFixedLE width val.toNat).length) := by
          rw [hlen_enc]
          by_cases hlt_i : i < bs.length / 64
          · omega
          · have hge_i : bs.length / 64 + 1 ≤ i := by omega
            by_cases hsp' : bs.length % 64 + width > 64
            · have : bs.length / 64 + 2 ≤ i := by
                have : i ≠ bs.length / 64 + 1 := fun h => hsp ⟨hsp', h⟩
                omega
              omega
            · omega
        simp only [hlt_old, hnot_new, ↓reduceDIte]

-- =====================================================================
-- Section 2: Relocatable `zeroBufCode` (6 instructions, `4*W + 2` cycles)
-- =====================================================================

/-- Relocatable 6-instruction buffer zeroer: zeroes `W` aligned 64-bit words at `x12` (`outPtr`).
Inputs: `x12 = outPtr`, `x6 = W`.
Clobbers ONLY `x5, x6`. Preserves all other registers (including `x12`, `IsBabaiSaved`).
Exact cost: `4*W + 2` steps & cycles. -/
def zeroBufCode : List Instruction :=
  [ .base (.ADDI .x5  .x12 (0 : BitVec 12))          -- 0: cur = outPtr
  , .base (.BEQ  .x6  .x0  (relBranchOff 1 6))       -- 1: if W == 0 goto 6
  , .base (.SD   .x5  .x0  (0 : BitVec 12))          -- 2: *cur = 0
  , .base (.ADDI .x5  .x5  (8 : BitVec 12))          -- 3: cur += 8
  , .base (.ADDI .x6  .x6  (BitVec.ofInt 12 (-1)))   -- 4: rem -= 1
  , .base (.BNE  .x6  .x0  (relBranchOff 5 2))       -- 5: if rem != 0 goto 2
  ]

theorem zeroBufCode_encodable : zeroBufCode.all isEncodable = true := by decide

theorem zeroBuf_spec {regions : MemoryRegions} {image : Image} {base outPtr W : Nat} {s : State}
    (hslice : SliceAt image base zeroBufCode)
    (hbuf : BufOk regions image outPtr W true)
    (hW_lt : W < 2 ^ 64)
    (hpc : s.pc = pcAt base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 W) :
    ∃ s' : State, GuardedRuns regions image s s' (4 * W + 2) (4 * W + 2) ∧
      s'.pc = pcAt (base + 6) ∧
      MemOnlyIn s s' outPtr (outPtr + 8 * W) ∧
      BitsWritten s' outPtr W [] ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → s'.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hx6_1 : s1.getReg .x6 = BitVec.ofNat 64 W := (hr1 .x6 (by decide)).trans hx6
  have hx5_val : s1.getReg .x5 = BitVec.ofNat 64 outPtr := hx5_1.trans hx12
  cases W with
  | zero =>
    have heq : s1.getReg .x6 = s1.getReg .x0 := by rw [hx6_1, getReg_x0]
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1)
        hpc1 heq (pcAt_add_signExtend13_rel (base := base) (fromIdx := 1) (toIdx := 6) (by omega) (by omega))
    refine ⟨s2, r1.thenDo r2, hpc2, MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _,
      bitsWritten_nil_of_zero fun i hi => absurd hi (Nat.not_lt_zero _),
      fun r h5 _ => (hr2 r).trans (hr1 r h5)⟩
  | succ n =>
    have hne : s1.getReg .x6 ≠ s1.getReg .x0 := by
      rw [hx6_1, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq hW_lt, show (0#64).toNat = 0 from rfl] at this
      omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 hne
    have hmem2 : s2.mem = s.mem := hm2.trans hm1
    let Inv : Nat → State → Prop := fun k st =>
      st.pc = pcAt (base + if k < n + 1 then 2 else 6) ∧
      st.getReg .x5 = BitVec.ofNat 64 (outPtr + 8 * k) ∧
      st.getReg .x6 = BitVec.ofNat 64 (n + 1 - k) ∧
      MemOnlyIn s st outPtr (outPtr + 8 * (n + 1)) ∧
      (∀ i, i < k → rdW st (outPtr + 8 * i) = 0#64) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → st.getReg r = s.getReg r)
    have hloop : ∀ k, k ≤ n + 1 →
        ∃ sm, GuardedRuns regions image s2 sm (4 * k) (4 * k) ∧ Inv k sm := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨s2, GuardedRuns.zero regions image s2,
          by simp only [Nat.zero_lt_succ, ↓reduceIte]; exact hpc2,
          by rw [hr2 .x5, hx5_val, Nat.mul_zero, Nat.add_zero],
          by rw [hr2 .x6, hx6_1, Nat.sub_zero],
          MemOnlyIn.of_mem_eq hmem2 _ _,
          fun i hi => absurd hi (Nat.not_lt_zero _),
          fun r h5 _ => (hr2 r).trans (hr1 r h5)⟩
      | succ k ih =>
        obtain ⟨sm, rm, hpcm, hx5m, hx6m, hmemm, hzm, hregm⟩ := ih (Nat.le_of_succ_le hk)
        have hlt : k < n + 1 := hk
        have hpc_m : sm.pc = pcAt (base + 2) := by simpa only [hlt, ↓reduceIte] using hpcm
        have haddr : sm.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (outPtr + 8 * k) := by
          rw [hx5m, sext12_zero, BitVec.add_zero]
        obtain ⟨t1, rt1, hpct1, hwr1, hoth1, hrt1⟩ :=
          step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc_m)
            hpc_m hbuf hlt haddr
        obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
          step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1)
            hpct1 (by decide) ((hrt1 .x5).trans hx5m) (by decide)
        obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2)
            hpct2 (by decide)
        have hx6_val3 : t3.getReg .x6 = BitVec.ofNat 64 (n + 1 - (k + 1)) := by
          rw [hx6_3, hrt2 .x6 (by decide), hrt1 .x6, hx6m,
              bv64_sub_one (by omega) (by omega), show n + 1 - k - 1 = n + 1 - (k + 1) by omega]
        have hx5_val3 : t3.getReg .x5 = BitVec.ofNat 64 (outPtr + 8 * (k + 1)) := by
          rw [hrt3 .x5 (by decide), hx5_2, show outPtr + 8 * k + 8 = outPtr + 8 * (k + 1) by omega]
        have hmem_t1_t3 : t3.mem = t1.mem := hmt3.trans hmt2
        have hbuf_lt : outPtr + 8 * (n + 1) ≤ 2 ^ 64 := hbuf.lt_pow64
        have hmem3 : MemOnlyIn s t3 outPtr (outPtr + 8 * (n + 1)) := by
          refine hmemm.trans ?_
          intro a ha hdisj
          have : rdW t3 a = rdW t1 a := by unfold rdW MachineState.getMem; rw [hmem_t1_t3]
          rw [this]
          exact hoth1 a ha (by omega)
        have hz3 : ∀ i, i < k + 1 → rdW t3 (outPtr + 8 * i) = 0#64 := by
          intro i hi
          have : rdW t3 (outPtr + 8 * i) = rdW t1 (outPtr + 8 * i) := by
            unfold rdW MachineState.getMem; rw [hmem_t1_t3]
          rw [this]
          by_cases hik : i = k
          · subst hik; rw [hwr1, getReg_x0]
          · rw [hoth1 (outPtr + 8 * i) (by omega) (by omega)]; exact hzm i (by omega)
        have hreg3 : ∀ r, r ≠ .x5 → r ≠ .x6 → t3.getReg r = s.getReg r := fun r h5 h6 =>
          (hrt3 r h6).trans ((hrt2 r h5).trans ((hrt1 r).trans (hregm r h5 h6)))
        have r3 : GuardedRuns regions image sm t3 3 3 := (rt1.thenDo rt2).thenDo rt3
        have hst : 4 * k + 4 = 4 * (k + 1) := by omega
        by_cases hmore : k + 1 < n + 1
        · have hne' : t3.getReg .x6 ≠ t3.getReg .x0 := by
            rw [hx6_val3, getReg_x0]; intro h
            have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this
            omega
          obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
            step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
              hpct3 hne' (pcAt_add_signExtend13_rel (base := base) (fromIdx := 5) (toIdx := 2) (by omega) (by omega))
          refine ⟨t4, hst ▸ (rm.thenDo (r3.thenDo rt4)),
            by simp only [hmore, ↓reduceIte]; exact hpct4,
            (hrt4 .x5).trans hx5_val3, (hrt4 .x6).trans hx6_val3,
            hmem3.trans (MemOnlyIn.of_mem_eq hmt4 _ _),
            fun i hi => by
              have : rdW t4 (outPtr + 8 * i) = rdW t3 (outPtr + 8 * i) := by
                unfold rdW MachineState.getMem; rw [hmt4]
              rw [this]; exact hz3 i hi,
            fun r h5 h6 => (hrt4 r).trans (hreg3 r h5 h6)⟩
        · have heq' : t3.getReg .x6 = t3.getReg .x0 := by
            rw [hx6_val3, getReg_x0, show n + 1 - (k + 1) = 0 by omega]
          obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
            step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
              hpct3 heq'
          refine ⟨t4, hst ▸ (rm.thenDo (r3.thenDo rt4)),
            by simp only [hmore, ↓reduceIte]; exact hpct4,
            (hrt4 .x5).trans hx5_val3, (hrt4 .x6).trans hx6_val3,
            hmem3.trans (MemOnlyIn.of_mem_eq hmt4 _ _),
            fun i hi => by
              have : rdW t4 (outPtr + 8 * i) = rdW t3 (outPtr + 8 * i) := by
                unfold rdW MachineState.getMem; rw [hmt4]
              rw [this]; exact hz3 i hi,
            fun r h5 h6 => (hrt4 r).trans (hreg3 r h5 h6)⟩
    obtain ⟨sf, rf, hpcf, _, _, hmemf, hzf, hregf⟩ := hloop (n + 1) le_rfl
    have hpc6 : sf.pc = pcAt (base + 6) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcf
    have htot : 1 + 1 + 4 * (n + 1) = 4 * (n + 1) + 2 := by omega
    exact ⟨sf, htot ▸ ((r1.thenDo r2).thenDo rf), hpc6, hmemf, bitsWritten_nil_of_zero hzf, hregf⟩

-- =====================================================================
-- Section 3: Relocatable `writeCoord2MCode` (70 instrs, Zero `DIVU`/`REMU`)
-- =====================================================================

/-- Registers preserved by `writeCoord2MCode`: everything except `x5, x6, x7, x10, x13, x28..x31`
(notably preserves `x11, x12, x14, x15, x16, x17` and ALL `IsBabaiSaved` registers!). -/
def WriteCoordPreserved (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧
  r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

instance instDecWriteCoordPreserved (r : Reg) : Decidable (WriteCoordPreserved r) := by
  unfold WriteCoordPreserved; infer_instance

/-- Relocatable 70-instruction 2-Mode Pure-Shift Rice coordinate bit-writer (`Unary` + `Shifted-3`
+ LSB-first `m`-bit remainder, ZERO `DIVU`/`REMU`):
- Inputs: `x10 = u`, `x28 = m` (`0 ≤ m < 64`), `x29 = mode` (`0` = unary, `1` = shifted3),
  `x12 = outPtr`, `x13 = bitPos` (`bitPos ≤ B`), `x14 = B`.
- Exits:
  - Normal success: falls through to `base + 70` with updated `x13 = bitPos'` and `BitsWritten`.
  - Overflow (`> B` bits needed): jumps to `base + ovfRel` (with `ovfRel ≤ 500`). -/
def writeCoord2MCode (ovfRel : Nat) : List Instruction :=
  -- [0..5] Split u into Q (x5) and rem (x10), dispatch on mode (x29)
  [ .base (.SRL  .x5  .x10 .x28)                     -- 0:  Q = u >>> m
  , .base (.ADDI .x6  .x0  (1 : BitVec 12))          -- 1:  1
  , .base (.SLL  .x6  .x6  .x28)                     -- 2:  1 << m
  , .base (.ADDI .x6  .x6  (BitVec.ofInt 12 (-1)))   -- 3:  (1 << m) - 1
  , .base (.AND  .x10 .x10 .x6)                      -- 4:  rem = u & ((1 << m) - 1)
  , .base (.BNE  .x29 .x0  (relBranchOff 5 19))      -- 5:  if mode != 0 goto shifted3 (19)
  -- [6..18] Mode 0 (Unary): write 0^Q 1 (O(1), zero loop!)
  , .base (.SUB  .x6  .x14 .x13)                     -- 6:  remBits = B - bitPos
  , .base (.BGEU .x5  .x6  (relBranchOff 7 ovfRel))  -- 7:  if Q >= remBits -> overflow
  , .base (.ADD  .x13 .x13 .x5)                      -- 8:  bitPos += Q
  , .base (.SRLI .x6  .x13 (6#6))                    -- 9:  wIdx = bitPos >> 6
  , .base (.SLLI .x6  .x6  (3#6))                    -- 10: wIdx * 8
  , .base (.ADD  .x6  .x12 .x6)                      -- 11: addr = outPtr + 8 * wIdx
  , .base (.LD   .x7  .x6  (0 : BitVec 12))          -- 12: w0 = *addr
  , .base (.ADDI .x30 .x0  (1 : BitVec 12))          -- 13: 1
  , .base (.SLL  .x30 .x30 .x13)                     -- 14: 1 << (bitPos & 63)
  , .base (.OR   .x7  .x7  .x30)                     -- 15: w0 |= 1 << bOff
  , .base (.SD   .x6  .x7  (0 : BitVec 12))          -- 16: *addr = w0
  , .base (.ADDI .x13 .x13 (1 : BitVec 12))          -- 17: bitPos += 1
  , .base (.JAL  .x0  (relJalOff 18 53))             -- 18: goto writeRem (53)
  -- [19..37] Mode 1 (Shifted-3), Q < 3: write 2-bit tag Q
  , .base (.ADDI .x6  .x0  (3 : BitVec 12))          -- 19: 3
  , .base (.BGEU .x5  .x6  (relBranchOff 20 38))     -- 20: if Q >= 3 goto s3_ones (38)
  , .base (.SUB  .x6  .x14 .x13)                     -- 21: remBits = B - bitPos
  , .base (.ADDI .x7  .x0  (2 : BitVec 12))          -- 22: 2
  , .base (.BLTU .x6  .x7  (relBranchOff 23 ovfRel)) -- 23: if remBits < 2 -> overflow
  , .base (.SRLI .x6  .x13 (6#6))                    -- 24: wIdx
  , .base (.SLLI .x6  .x6  (3#6))                    -- 25: wIdx * 8
  , .base (.ADD  .x6  .x12 .x6)                      -- 26: addr
  , .base (.LD   .x7  .x6  (0 : BitVec 12))          -- 27: w0 = *addr
  , .base (.SLL  .x30 .x5  .x13)                     -- 28: Q << bOff
  , .base (.OR   .x7  .x7  .x30)                     -- 29: w0 |= Q << bOff
  , .base (.SD   .x6  .x7  (0 : BitVec 12))          -- 30: *addr = w0
  , .base (.ANDI .x30 .x13 (63 : BitVec 12))         -- 31: bOff = bitPos & 63
  , .base (.ADDI .x31 .x0  (63 : BitVec 12))         -- 32: 63
  , .base (.BNE  .x30 .x31 (relBranchOff 33 36))     -- 33: if bOff != 63 goto 36
  , .base (.SRLI .x30 .x5  (1#6))                    -- 34: hi = Q >> 1
  , .base (.SD   .x6  .x30 (8 : BitVec 12))          -- 35: *(addr + 8) = hi
  , .base (.ADDI .x13 .x13 (2 : BitVec 12))          -- 36: bitPos += 2
  , .base (.JAL  .x0  (relJalOff 37 53))             -- 37: goto writeRem (53)
  -- [38..52] Mode 1 (Shifted-3), Q >= 3: write (Q-1) ones then 0 (10 cyc/bit)
  , .base (.SUB  .x6  .x14 .x13)                     -- 38: remBits = B - bitPos
  , .base (.BLTU .x6  .x5  (relBranchOff 39 ovfRel)) -- 39: if remBits < Q -> overflow
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 40: cnt = Q - 1 (>= 2)
  , .base (.ADDI .x31 .x0  (1 : BitVec 12))          -- 41: const 1
  , .base (.SRLI .x6  .x13 (6#6))                    -- 42: wIdx
  , .base (.SLLI .x6  .x6  (3#6))                    -- 43: wIdx * 8
  , .base (.ADD  .x6  .x12 .x6)                      -- 44: addr
  , .base (.LD   .x7  .x6  (0 : BitVec 12))          -- 45: w0 = *addr
  , .base (.SLL  .x30 .x31 .x13)                     -- 46: 1 << bOff
  , .base (.OR   .x7  .x7  .x30)                     -- 47: w0 |= 1 << bOff
  , .base (.SD   .x6  .x7  (0 : BitVec 12))          -- 48: *addr = w0
  , .base (.ADDI .x13 .x13 (1 : BitVec 12))          -- 49: bitPos += 1
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 50: cnt -= 1
  , .base (.BNE  .x5  .x0  (relBranchOff 51 42))     -- 51: if cnt != 0 goto 42
  , .base (.ADDI .x13 .x13 (1 : BitVec 12))          -- 52: bitPos += 1 (trailing 0!)
  -- [53..69] Write m-bit LSB-first remainder rem (x10), 0 <= m < 64
  , .base (.BEQ  .x28 .x0  (relBranchOff 53 70))     -- 53: if m == 0 goto done (70)
  , .base (.SUB  .x6  .x14 .x13)                     -- 54: remBits = B - bitPos
  , .base (.BLTU .x6  .x28 (relBranchOff 55 ovfRel)) -- 55: if remBits < m -> overflow
  , .base (.SRLI .x6  .x13 (6#6))                    -- 56: wIdx
  , .base (.SLLI .x6  .x6  (3#6))                    -- 57: wIdx * 8
  , .base (.ADD  .x6  .x12 .x6)                      -- 58: addr
  , .base (.LD   .x7  .x6  (0 : BitVec 12))          -- 59: w0 = *addr
  , .base (.SLL  .x30 .x10 .x13)                     -- 60: rem << bOff
  , .base (.OR   .x7  .x7  .x30)                     -- 61: w0 |= rem << bOff
  , .base (.SD   .x6  .x7  (0 : BitVec 12))          -- 62: *addr = w0
  , .base (.ANDI .x30 .x13 (63 : BitVec 12))         -- 63: bOff = bitPos & 63
  , .base (.ADDI .x31 .x0  (64 : BitVec 12))         -- 64: 64
  , .base (.SUB  .x31 .x31 .x30)                     -- 65: remInWord = 64 - bOff
  , .base (.BGEU .x31 .x28 (relBranchOff 66 69))     -- 66: if remInWord >= m goto 69
  , .base (.SRL  .x30 .x10 .x31)                     -- 67: hi = rem >> remInWord
  , .base (.SD   .x6  .x30 (8 : BitVec 12))          -- 68: *(addr + 8) = hi
  , .base (.ADD  .x13 .x13 .x28)                     -- 69: bitPos += m
  ]

theorem writeCoord2MCode_length (ovfRel : Nat) : (writeCoord2MCode ovfRel).length = 70 := rfl

theorem wcFetch {image : Image} {base ovfRel : Nat} {s : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (k : Nat) (hk : k < 70) (hpc : s.pc = pcAt (base + k)) :
    fetch image s =
      some ((writeCoord2MCode ovfRel)[k]'(by rw [writeCoord2MCode_length]; exact hk)) :=
  fetch_of_slice hslice (k := k) (by rw [writeCoord2MCode_length]; exact hk) hpc

theorem writeCoord2MCode_encodable (ovfRel : Nat) :
    (writeCoord2MCode ovfRel).all isEncodable = true := by
  unfold writeCoord2MCode
  simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
    relBranchOff_even, relJalOff_even]
  rfl

-- Helper bitvector identities for BitWriter

theorem bv64_sub_nat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

theorem bv64_widx_byte_addr {outPtr pos : Nat} (hpos : pos < 2 ^ 64) :
    BitVec.ofNat 64 outPtr +
      ((BitVec.ofNat 64 pos >>> (6#6).toNat) <<< (3#6).toNat) =
    BitVec.ofNat 64 (outPtr + 8 * (pos / 64)) := by
  have hdiv : BitVec.ofNat 64 pos >>> (6#6).toNat = BitVec.ofNat 64 (pos / 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hpos, show (6#6).toNat = 6 from rfl,
        Nat.shiftRight_eq_div_pow, show (2 ^ 6 : Nat) = 64 from rfl, bv64_toNat_eq (by omega)]
  have hmul : BitVec.ofNat 64 (pos / 64) <<< (3#6).toNat = BitVec.ofNat 64 (8 * (pos / 64)) :=
    slli3_eq_mul8 (by omega)
  rw [hdiv, hmul, bv64_add]

theorem bv64_andi63 {pos : Nat} (hpos : pos < 2 ^ 64) :
    BitVec.ofNat 64 pos &&& signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 (pos % 64) := by
  rw [show signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv64_toNat_eq hpos, show (BitVec.ofNat 64 63).toNat = 63 from rfl,
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 6 : Nat) = 64 from rfl, bv64_toNat_eq (by omega)]

theorem bv64_rem_mask {u : BitVec 64} {m : Nat} (hm : m < 64) :
    let mask : BitVec 64 := (1#64 <<< m) + signExtend12 (BitVec.ofInt 12 (-1))
    (u &&& mask).toNat = u.toNat % 2 ^ m := by
  dsimp only
  have h1m : 1#64 <<< m = BitVec.ofNat 64 (2 ^ m) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
        bv64_toNat_eq (Nat.pow_lt_pow_right (by decide) hm),
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hm)]
  have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpow_lt : 2 ^ m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hm
  rw [h1m, bv64_sub_one hpow_pos hpow_lt, BitVec.toNat_and, bv64_toNat_eq (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod u.toNat m

theorem bv64_srl_pow {u : BitVec 64} {m : Nat} (hm : m < 64) :
    u >>> ((BitVec.ofNat 64 m).toNat % 64) = BitVec.ofNat 64 (u.toNat / 2 ^ m) := by
  rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hu := u.isLt
  have hdiv : u.toNat / 2 ^ m < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu
  rw [bv64_toNat_eq hdiv]

-- Sub-lemma 1: Block [0..5] — split `u` into `Q` and `rem`, dispatch on `mode`
theorem writeCoord_split {regions : MemoryRegions} {image : Image} {base ovfRel m : Nat}
    {mode : RiceMode} {s : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hm : m < 64) (hpc : s.pc = pcAt (base + 0))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 m)
    (hx29 : s.getReg .x29 = match mode with | .unary => 0#64 | .shifted3 => 1#64) :
    ∃ s' : State, GuardedRuns regions image s s' 6 6 ∧
      s'.pc = pcAt (base + match mode with | .unary => 6 | .shifted3 => 19) ∧
      s'.mem = s.mem ∧
      s'.getReg .x5 = BitVec.ofNat 64 ((s.getReg .x10).toNat / 2 ^ m) ∧
      (s'.getReg .x10).toNat = (s.getReg .x10).toNat % 2 ^ m ∧
      s'.getReg .x28 = BitVec.ofNat 64 m ∧
      (∀ r, WriteCoordPreserved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x13 = s.getReg .x13 := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_srl_ex (regions := regions) (wcFetch hslice 0 (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_li12_ex (regions := regions) (wcFetch hslice 1 (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_sll_ex (regions := regions) (wcFetch hslice 2 (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_addi_ex (regions := regions) (wcFetch hslice 3 (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ :=
    step_and_ex (regions := regions) (wcFetch hslice 4 (by decide) hpc4) hpc4 (by decide)
  have hQ : s5.getReg .x5 = BitVec.ofNat 64 ((s.getReg .x10).toNat / 2 ^ m) := by
    rw [hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide),
        hx5_1, hx28, bv64_srl_pow hm]
  have hrem : (s5.getReg .x10).toNat = (s.getReg .x10).toNat % 2 ^ m := by
    rw [hx10_5, hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide),
        hr1 .x10 (by decide), hx6_4, hx6_3, hx6_2, sext12_one,
        hr2 .x28 (by decide), hr1 .x28 (by decide), hx28, bv64_toNat_eq (by omega),
        Nat.mod_eq_of_lt hm]
    exact bv64_rem_mask hm
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 m := by
    rw [hr5 .x28 (by decide), hr4 .x28 (by decide), hr3 .x28 (by decide),
        hr2 .x28 (by decide), hr1 .x28 (by decide), hx28]
  have hx29_5 : s5.getReg .x29 = s.getReg .x29 :=
    (hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans
      ((hr2 .x29 (by decide)).trans (hr1 .x29 (by decide)))))
  have hx13_5 : s5.getReg .x13 = s.getReg .x13 := by
    rw [hr5 .x13 (by decide), hr4 .x13 (by decide), hr3 .x13 (by decide),
        hr2 .x13 (by decide), hr1 .x13 (by decide)]
  have hpres5 : ∀ r, WriteCoordPreserved r → s5.getReg r = s.getReg r := by
    intro r ⟨h5, h6, _, h10, _, _, _, _, _⟩
    rw [hr5 r h10, hr4 r h6, hr3 r h6, hr2 r h6, hr1 r h5]
  have hm_all : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have r_pre : GuardedRuns regions image s s5 5 5 := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
  cases mode with
  | unary =>
    have heq : s5.getReg .x29 = s5.getReg .x0 := by rw [hx29_5, hx29, getReg_x0]
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
      step_bne_nt_ex (regions := regions) (wcFetch hslice 5 (by decide) hpc5) hpc5 heq
    exact ⟨s6, r_pre.thenDo r6, hpc6, hm6.trans hm_all, (hr6 .x5).trans hQ,
      by rw [hr6 .x10]; exact hrem, (hr6 .x28).trans hx28_5,
      fun r hr => (hr6 r).trans (hpres5 r hr), (hr6 .x13).trans hx13_5⟩
  | shifted3 =>
    have hne : s5.getReg .x29 ≠ s5.getReg .x0 := by rw [hx29_5, hx29, getReg_x0]; decide
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ :=
      step_bne_taken_ex (regions := regions) (wcFetch hslice 5 (by decide) hpc5)
        hpc5 hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 5) (toIdx := 19) (by omega) (by omega))
    exact ⟨s6, r_pre.thenDo r6, hpc6, hm6.trans hm_all, (hr6 .x5).trans hQ,
      by rw [hr6 .x10]; exact hrem, (hr6 .x28).trans hx28_5,
      fun r hr => (hr6 r).trans (hpres5 r hr), (hr6 .x13).trans hx13_5⟩

-- Sub-lemma 2: Block [6..18] — Mode 0 (`Unary`: write `0^Q 1`, O(1)!)
theorem writeCoord_unary {regions : MemoryRegions} {image : Image}
    {base ovfRel outPtr B Q : Nat} {bs : List Bool} {s : State}
    (hslice : SliceAt image base (writeCoord2MCode ovfRel))
    (hovf : ovfRel ≤ 500)
    (hbuf : BufOk regions image outPtr (wordsPerVec B) true)
    (hB_lt : B < 2 ^ 58) (hQ_lt : Q < 2 ^ 64)
    (hbs_le : bs.length ≤ B) (hw : BitsWritten s outPtr (wordsPerVec B) bs)
    (hpc : s.pc = pcAt (base + 6))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 Q)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 bs.length)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B) :
    (bs.length + (Q + 1) > B ∧
      ∃ sf : State, GuardedRuns regions image s sf 2 2 ∧
        sf.pc = pcAt (base + ovfRel) ∧ sf.mem = s.mem ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) ∨
    (bs.length + (Q + 1) ≤ B ∧
      ∃ sf : State, GuardedRuns regions image s sf 13 13 ∧
        sf.pc = pcAt (base + 53) ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec B) ∧
        BitsWritten sf outPtr (wordsPerVec B) (bs ++ encodeUnary0 Q) ∧
        sf.getReg .x13 = BitVec.ofNat 64 (bs.length + (Q + 1)) ∧
        sf.getReg .x10 = s.getReg .x10 ∧
        sf.getReg .x28 = s.getReg .x28 ∧
        (∀ r, WriteCoordPreserved r → sf.getReg r = s.getReg r)) := by
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ :=
    step_sub_ex (regions := regions) (wcFetch hslice 6 (by decide) hpc) hpc (by decide)
  have hx6_val : s1.getReg .x6 = BitVec.ofNat 64 (B - bs.length) := by
    rw [hx6_1, hx14, hx13, bv64_sub_nat hbs_le (by omega)]
  have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 Q := (hr1 .x5 (by decide)).trans hx5
  by_cases hfit : bs.length + (Q + 1) ≤ B
  · right
    have hlt_cond : (s1.getReg .x5).toNat < (s1.getReg .x6).toNat := by
      rw [hx5_1, hx6_val, bv64_toNat_eq hQ_lt, bv64_toNat_eq (by omega)]; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_bgeu_nt_ex (regions := regions) (wcFetch hslice 7 (by decide) hpc1)
        hpc1 hlt_cond
    obtain ⟨s3, r3, hpc3, hm3, hx13_3, hr3⟩ :=
      step_add_ex (regions := regions) (wcFetch hslice 8 (by decide) hpc2) hpc2 (by decide)
    have hpos1 : s3.getReg .x13 = BitVec.ofNat 64 (bs.length + Q) := by
      rw [hx13_3, hr2 .x13, hr1 .x13 (by decide), hx13, hr2 .x5, hx5_1, bv64_add]
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
      step_srli_ex (regions := regions) (wcFetch hslice 9 (by decide) hpc3) hpc3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
      step_slli_ex (regions := regions) (wcFetch hslice 10 (by decide) hpc4) hpc4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
      step_add_ex (regions := regions) (wcFetch hslice 11 (by decide) hpc5) hpc5 (by decide)
    have h12_5 : s5.getReg .x12 = BitVec.ofNat 64 outPtr := by
      rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hr3 .x12 (by decide),
          hr2 .x12, hr1 .x12 (by decide), hx12]
    have haddr6 : s6.getReg .x6 = BitVec.ofNat 64 (outPtr + 8 * ((bs.length + Q) / 64)) := by
      rw [hx6_6, h12_5, hx6_5, hx6_4, hpos1, bv64_widx_byte_addr (by omega)]
    have hwidx_lt : (bs.length + Q) / 64 < wordsPerVec B := by unfold wordsPerVec; omega
    have hld_addr : s6.getReg .x6 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (outPtr + 8 * ((bs.length + Q) / 64)) := by
      rw [haddr6, sext12_zero, BitVec.add_zero]
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
      step_ld_buf_ex (regions := regions) (wcFetch hslice 12 (by decide) hpc6)
        hpc6 hbuf.toRead hwidx_lt hld_addr (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ :=
      step_li12_ex (regions := regions) (wcFetch hslice 13 (by decide) hpc7) hpc7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ :=
      step_sll_ex (regions := regions) (wcFetch hslice 14 (by decide) hpc8) hpc8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ :=
      step_or_ex (regions := regions) (wcFetch hslice 15 (by decide) hpc9) hpc9 (by decide)
    have haddr10 : s10.getReg .x6 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (outPtr + 8 * ((bs.length + Q) / 64)) := by
      rw [hr10 .x6 (by decide), hr9 .x6 (by decide), hr8 .x6 (by decide),
          hr7 .x6 (by decide), haddr6, sext12_zero, BitVec.add_zero]
    obtain ⟨s11, r11, hpc11, hwr11, hoth11, hr11⟩ :=
      step_sd_buf_ex (regions := regions) (wcFetch hslice 16 (by decide) hpc10)
        hpc10 hbuf hwidx_lt haddr10
    have h13_11 : s11.getReg .x13 = BitVec.ofNat 64 (bs.length + Q) := by
      rw [hr11 .x13, hr10 .x13 (by decide), hr9 .x13 (by decide), hr8 .x13 (by decide),
          hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hr4 .x13 (by decide), hpos1]
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ :=
      step_addi_nat_ex (regions := regions) (wcFetch hslice 17 (by decide) hpc11)
        hpc11 (by decide) h13_11 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hr13⟩ :=
      step_j_ex (regions := regions) (wcFetch hslice 18 (by decide) hpc12)
        hpc12 (pcAt_add_signExtend21_rel (base := base) (fromIdx := 18) (toIdx := 53) (by omega) (by omega))
    have hmem10 : s10.mem = s.mem :=
      hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans
        (hm3.trans (hm2.trans hm1))))))))
    have hmem_s13 : s13.mem = s11.mem := hm13.trans hm12
    have hbuf_lt : outPtr + 8 * wordsPerVec B ≤ 2 ^ 64 := hbuf.lt_pow64
    have hmo : MemOnlyIn s s13 outPtr (outPtr + 8 * wordsPerVec B) := by
      intro a ha hdisj
      have h1 : rdW s13 a = rdW s11 a := by unfold rdW MachineState.getMem; rw [hmem_s13]
      have h2 : rdW s10 a = rdW s a := by unfold rdW MachineState.getMem; rw [hmem10]
      rw [h1, hoth11 a ha (by omega), h2]
    have hbw_z : BitsWritten s10 outPtr (wordsPerVec B) (bs ++ List.replicate Q false) := by
      have hsame : BitsWritten s10 outPtr (wordsPerVec B) bs := by
        refine ⟨hw.1, fun i hi b hb => ?_⟩
        have : rdW s10 (outPtr + 8 * i) = rdW s (outPtr + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hmem10]
        rw [this]; exact hw.2 i hi b hb
      exact bitsWritten_append_zeros hsame (by unfold wordsPerVec; omega)
    have hbw13 : BitsWritten s13 outPtr (wordsPerVec B) (bs ++ encodeUnary0 Q) := by
      have hlen_z : (bs ++ List.replicate Q false).length = bs.length + Q := by
        rw [List.length_append, List.length_replicate]
      have h13_8 : s8.getReg .x13 = BitVec.ofNat 64 (bs.length + Q) := by
        rw [hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide),
            hr5 .x13 (by decide), hr4 .x13 (by decide), hpos1]
      have hx7_10_eq : s10.getReg .x7 =
          rdW s10 (outPtr + 8 * ((bs ++ List.replicate Q false).length / 64)) |||
            (1#64 <<< ((BitVec.ofNat 64 (bs ++ List.replicate Q false).length).toNat % 64)) := by
        rw [hx7_10, hr9 .x7 (by decide), hr8 .x7 (by decide), hx7_7, hx30_9, hx30_8, sext12_one,
            h13_8, hlen_z]
        congr 1
        unfold rdW MachineState.getMem
        rw [hm10, hm9, hm8, hm7]
      have hwr13 : rdW s13 (outPtr + 8 * ((bs ++ List.replicate Q false).length / 64)) =
          rdW s10 (outPtr + 8 * ((bs ++ List.replicate Q false).length / 64)) |||
            (1#64 <<< ((BitVec.ofNat 64 (bs ++ List.replicate Q false).length).toNat % 64)) := by
        have : rdW s13 (outPtr + 8 * ((bs ++ List.replicate Q false).length / 64)) =
            rdW s11 (outPtr + 8 * ((bs.length + Q) / 64)) := by
          rw [hlen_z]; unfold rdW MachineState.getMem; rw [hmem_s13]
        rw [this, hwr11, hx7_10_eq]
      have hoth13 : ∀ a, a < 2 ^ 64 → a ≠ outPtr + 8 * ((bs ++ List.replicate Q false).length / 64) →
          rdW s13 a = rdW s10 a := by
        intro a ha hne
        have : rdW s13 a = rdW s11 a := by unfold rdW MachineState.getMem; rw [hmem_s13]
        rw [this]; rw [hlen_z] at hne; exact hoth11 a ha hne
      have h1 := bitsWritten_set_one hbw_z (by rw [hlen_z]; unfold wordsPerVec; omega)
        (by rw [hlen_z]; omega) hwr13 hoth13 hbuf_lt
      simpa only [encodeUnary0, List.append_assoc] using h1
    have hrun : GuardedRuns regions image s s13 13 13 :=
      ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13)
    have hreg_keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x30 → s13.getReg r = s.getReg r := by
      intro r h6 h7 h13 h30
      rw [hr13 r, hr12 r h13, hr11 r, hr10 r h7, hr9 r h30, hr8 r h30, hr7 r h7, hr6 r h6,
          hr5 r h6, hr4 r h6, hr3 r h13, hr2 r, hr1 r h6]
    exact ⟨hfit, s13, hrun, hpc13, hmo, hbw13,
      by rw [hr13 .x13, hx13_12, show bs.length + Q + 1 = bs.length + (Q + 1) by omega],
      hreg_keep .x10 (by decide) (by decide) (by decide) (by decide),
      hreg_keep .x28 (by decide) (by decide) (by decide) (by decide),
      fun r ⟨_, h6, h7, _, h13, _, _, h30, _⟩ => hreg_keep r h6 h7 h13 h30⟩
  · left
    have hge_cond : (s1.getReg .x6).toNat ≤ (s1.getReg .x5).toNat := by
      rw [hx5_1, hx6_val, bv64_toNat_eq hQ_lt, bv64_toNat_eq (by omega)]; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_bgeu_taken_ex (regions := regions) (wcFetch hslice 7 (by decide) hpc1)
        hpc1 hge_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 7) (toIdx := ovfRel) (by omega) (by omega))
    exact ⟨by omega, s2, r1.thenDo r2, hpc2, hm2.trans hm1,
      fun r ⟨_, h6, _, _, _, _, _, _, _⟩ => (hr2 r).trans (hr1 r h6)⟩


end Compressor.Babai
