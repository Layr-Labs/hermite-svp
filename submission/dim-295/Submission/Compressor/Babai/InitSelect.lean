import Submission.Compressor.Babai.Layout
import Submission.Compressor.Babai.InitMath

/-!
# Project 3: Babai Compression — Relocatable RV64IM Coordinate Parameter Selector (`InitSelect`)

Pure 64-bit integer RV64IM implementation (`initSelectCoordCode`, 68 instructions) and exact
formal verification (`initSelectCoord_spec`) of `initSelectCoord D_k csSq`.
Zero floating-point, zero memory writes, preserves `InitSelectPreserved` (`x10..x17` and all
`IsBabaiSaved`), runs in `≤ 240` cycles.
-/

namespace Compressor.Babai

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Relocatable `initSelectCoordCode` (68 Instructions)
-- =====================================================================

/-- Registers preserved by `initSelectCoordCode`: `x10..x17` and all `IsBabaiSaved`. -/
def InitSelectPreserved (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

instance instDecInitSelectPreserved (r : Reg) : Decidable (InitSelectPreserved r) := by
  unfold InitSelectPreserved; infer_instance

/-- `initSelectCoordCode` head [0..15] (16 instrs): fast paths `D_k ≥ 16*csSq`, `D_k ≥ csSq`,
and search loop setup (`x29 = 13*D_k`, `x30 = 576*csSq`, `x5 = 1`, `x28 = 16`, `x31 = 0`). -/
def initSelectHeadCode : List Instruction :=
  [ .base (.SLLI .x28 .x14 (4#6))                   -- 0: 16 * csSq
  , .base (.BLTU .x5  .x28 (relBranchOff 1 5))      -- 1: if D_k < 16*csSq goto 5
  , .base (.ADDI .x6  .x0  (2 : BitVec 12))         -- 2: meta = 2 (m=0, unary, cent=true)
  , .base (.ADDI .x7  .x0  (1024 : BitVec 12))      -- 3: phi = 1024
  , .base (.JAL  .x0  (relJalOff 4 68))             -- 4: goto 68
  , .base (.BLTU .x5  .x14 (relBranchOff 5 10))     -- 5: if D_k < csSq goto 10
  , .base (.ADDI .x6  .x0  (5 : BitVec 12))         -- 6: meta = 5 (m=1, s3, floor)
  , .base (.ADDI .x7  .x0  (3 : BitVec 12))         -- 7: 3
  , .base (.SLLI .x7  .x7  (10#6))                  -- 8: phi = 3072
  , .base (.JAL  .x0  (relJalOff 9 68))             -- 9: goto 68
  , .base (.ADDI .x29 .x0  (13 : BitVec 12))        -- 10: 13
  , .base (.MUL  .x29 .x29 .x5)                     -- 11: 13 * D_k (2 cyc)
  , .base (.SLLI .x30 .x15 (6#6))                   -- 12: 576 * csSq
  , .base (.ADDI .x5  .x0  (1 : BitVec 12))         -- 13: m = 1
  , .base (.ADDI .x28 .x0  (16 : BitVec 12))        -- 14: p = 16
  , .base (.ADDI .x31 .x0  (0 : BitVec 12))         -- 15: prevNum = 0
  ]

/-- `initSelectCoordCode` search loop [16..23] (8 instrs). -/
def initSelectSearchCode : List Instruction :=
  [ .base (.ADDI .x6  .x28 (BitVec.ofInt 12 (-1)))  -- 16: t = p - 1
  , .base (.MUL  .x6  .x6  .x6)                     -- 17: t * t (2 cyc)
  , .base (.MUL  .x6  .x29 .x6)                     -- 18: num = 13 * D_k * t * t (2 cyc)
  , .base (.BGEU .x6  .x30 (relBranchOff 19 24))    -- 19: if num >= 576*csSq goto 24
  , .base (.ADDI .x31 .x6  (0 : BitVec 12))         -- 20: prevNum = num
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))         -- 21: m += 1
  , .base (.SLLI .x28 .x28 (1#6))                   -- 22: p *= 2
  , .base (.JAL  .x0  (relJalOff 23 16))            -- 23: goto 16
  ]

/-- Dispatch sub-blocks [24..67] of `initSelectCoordCode` (44 instrs total). -/
def initDispM1Code : List Instruction :=
  [ .base (.ADDI .x28 .x0  (1 : BitVec 12))         -- 24: 1
  , .base (.BNE  .x5  .x28 (relBranchOff 25 30))    -- 25: if m != 1 goto 30
  , .base (.ADDI .x6  .x0  (5 : BitVec 12))         -- 26: meta = 5
  , .base (.ADDI .x7  .x0  (3 : BitVec 12))         -- 27: 3
  , .base (.SLLI .x7  .x7  (10#6))                  -- 28: phi = 3072
  , .base (.JAL  .x0  (relJalOff 29 68))            -- 29: goto 68
  ]

def initDispLe1152Code : List Instruction :=
  [ .base (.SLLI .x28 .x15 (7#6))                   -- 30: 1152 * csSq
  , .base (.BLTU .x28 .x6  (relBranchOff 31 37))    -- 31: if 1152*csSq < num goto 37
  , .base (.SLLI .x6  .x5  (2#6))                   -- 32: 4 * m
  , .base (.ADDI .x6  .x6  (1 : BitVec 12))         -- 33: 4 * m + 1 (s3, floor)
  , .base (.ADDI .x7  .x5  (2 : BitVec 12))         -- 34: m + 2
  , .base (.SLLI .x7  .x7  (10#6))                  -- 35: (m + 2) * 1024
  , .base (.JAL  .x0  (relJalOff 36 68))            -- 36: goto 68
  ]

def initDispLt1536Code : List Instruction :=
  [ .base (.SLLI .x28 .x14 (1#6))                   -- 37: 2 * csSq
  , .base (.ADD  .x28 .x28 .x14)                    -- 38: 3 * csSq
  , .base (.SLLI .x28 .x28 (9#6))                   -- 39: 1536 * csSq
  , .base (.BGEU .x6  .x28 (relBranchOff 40 50))    -- 40: if num >= 1536*csSq goto 50
  , .base (.SLLI .x29 .x15 (17#6))                  -- 41: 1179648 * csSq
  , .base (.ADD  .x29 .x29 .x6)                     -- 42: 1179648 * csSq + num
  , .base (.ADDI .x29 .x29 (BitVec.ofInt 12 (-1)))  -- 43: 1179648 * csSq + num - 1
  , .base (.DIVU .x29 .x29 .x6)                     -- 44: q (4 cyc)
  , .base (.ADDI .x7  .x5  (1 : BitVec 12))         -- 45: m + 1
  , .base (.SLLI .x7  .x7  (10#6))                  -- 46: (m + 1) * 1024
  , .base (.ADD  .x7  .x7  .x29)                    -- 47: phi = (m + 1)*1024 + q
  , .base (.SLLI .x6  .x5  (2#6))                   -- 48: meta = 4 * m (unary, floor)
  , .base (.JAL  .x0  (relJalOff 49 68))            -- 49: goto 68
  ]

def initDispLe2304Code : List Instruction :=
  [ .base (.SLLI .x28 .x15 (8#6))                   -- 50: 2304 * csSq
  , .base (.BLTU .x28 .x6  (relBranchOff 51 59))    -- 51: if 2304*csSq < num goto 59
  , .base (.SLLI .x29 .x6  (1#6))                   -- 52: 2 * num
  , .base (.DIVU .x29 .x29 .x15)                    -- 53: (2 * num) / (9 * csSq) (4 cyc)
  , .base (.ADDI .x7  .x5  (2 : BitVec 12))         -- 54: m + 2
  , .base (.SLLI .x7  .x7  (10#6))                  -- 55: (m + 2) * 1024
  , .base (.SUB  .x7  .x7  .x29)                    -- 56: phi = (m + 2)*1024 - q
  , .base (.SLLI .x6  .x5  (2#6))                   -- 57: meta = 4 * m (unary, floor)
  , .base (.JAL  .x0  (relJalOff 58 68))            -- 58: goto 68
  ]

def initDispOverCode : List Instruction :=
  [ .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))  -- 59: m - 1
  , .base (.SLLI .x29 .x15 (17#6))                  -- 60: 1179648 * csSq
  , .base (.ADD  .x29 .x29 .x31)                    -- 61: 1179648 * csSq + prevNum
  , .base (.ADDI .x29 .x29 (BitVec.ofInt 12 (-1)))  -- 62: 1179648 * csSq + prevNum - 1
  , .base (.DIVU .x29 .x29 .x31)                    -- 63: q (4 cyc)
  , .base (.SLLI .x7  .x5  (10#6))                  -- 64: (m - 1) * 1024
  , .base (.ADD  .x7  .x7  .x29)                    -- 65: phi = (m - 1)*1024 + q
  , .base (.SLLI .x6  .x5  (2#6))                   -- 66: 4 * (m - 1)
  , .base (.ADDI .x6  .x6  (1 : BitVec 12))         -- 67: meta = 4*(m - 1) + 1 (s3, floor)
  ]

/-- Complete 68-instruction per-coordinate `2M-Adapt` selector matching `initSelectCoord`. -/
def initSelectCoordCode : List Instruction :=
  initSelectHeadCode ++ initSelectSearchCode ++
  initDispM1Code ++ initDispLe1152Code ++ initDispLt1536Code ++
  initDispLe2304Code ++ initDispOverCode

theorem initSelectCoordCode_encodable : initSelectCoordCode.all isEncodable = true := by
  unfold initSelectCoordCode initSelectHeadCode initSelectSearchCode
    initDispM1Code initDispLe1152Code initDispLt1536Code initDispLe2304Code initDispOverCode
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

-- =====================================================================
-- Section 2: Bitvector Arithmetic Helpers & Subslice Extractors
-- =====================================================================

theorem bv64_sll_nat {a k : Nat} (hk : k < 64) (hlt : a * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 a <<< (BitVec.ofNat 6 k).toNat = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha_lt : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos k)) hlt
  have hk_eq : (BitVec.ofNat 6 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq ha_lt, hk_eq, Nat.shiftLeft_eq,
      bv64_toNat_eq hlt, Nat.mod_eq_of_lt hlt]

theorem bv64_divu_nat {a b : Nat} (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  have hb_ne : BitVec.ofNat 64 b ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq hb, show (0#64).toNat = 0 from rfl] at this
    omega
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu_eq hb_ne, bv64_toNat_eq ha, bv64_toNat_eq hb,
      bv64_toNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)]

theorem bv64_sub_nat_init {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem islice_selectHead {image : Image} {base : Nat}
    (h : SliceAt image base initSelectCoordCode) : SliceAt image (base + 0) initSelectHeadCode :=
  h.of_subslice_eq (by decide) rfl

private theorem islice_selectSearch {image : Image} {base : Nat}
    (h : SliceAt image base initSelectCoordCode) : SliceAt image (base + 16) initSelectSearchCode :=
  h.of_subslice_eq (by decide) rfl

private theorem islice_dispM1 {image : Image} {base : Nat}
    (h : SliceAt image base initSelectCoordCode) : SliceAt image (base + 24) initDispM1Code :=
  h.of_subslice_eq (by decide) rfl

private theorem islice_dispLe1152 {image : Image} {base : Nat}
    (h : SliceAt image base initSelectCoordCode) : SliceAt image (base + 30) initDispLe1152Code :=
  h.of_subslice_eq (by decide) rfl

private theorem islice_dispLt1536 {image : Image} {base : Nat}
    (h : SliceAt image base initSelectCoordCode) : SliceAt image (base + 37) initDispLt1536Code :=
  h.of_subslice_eq (by decide) rfl

private theorem islice_dispLe2304 {image : Image} {base : Nat}
    (h : SliceAt image base initSelectCoordCode) : SliceAt image (base + 50) initDispLe2304Code :=
  h.of_subslice_eq (by decide) rfl

private theorem islice_dispOver {image : Image} {base : Nat}
    (h : SliceAt image base initSelectCoordCode) : SliceAt image (base + 59) initDispOverCode :=
  h.of_subslice_eq (by decide) rfl

-- =====================================================================
-- Section 3: Verification of `initSelectCoordCode` (Exact Match!)
-- =====================================================================

/-- Helper: `initSearchLoop` returns `m_final ≥ m`. -/
private theorem initSearchLoop_ge_m {D_k csSq : Nat}
    (hD0 : 0 < D_k) (hcs_lt : csSq < 2 ^ 42) :
    ∀ fuel m prev, 1 ≤ m → m + fuel = 26 →
      (m ≥ 2 → prev = 13 * D_k * (2 ^ (m + 2) - 1) * (2 ^ (m + 2) - 1) ∧ prev < 576 * csSq) →
      m ≤ (initSearchLoop D_k csSq fuel m (2 ^ (m + 3)) prev).1 := by
  intro fuel; induction fuel with
  | zero =>
    intro m prev _ hs hp
    obtain ⟨pe, pl⟩ := hp (by omega)
    have hpow : 2 ^ 24 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have htp : 2 ^ 24 - 1 ≤ 2 ^ (m + 2) - 1 := by omega
    have hsq := Nat.mul_le_mul htp htp
    have hbig : 576 * 2 ^ 42 ≤ 13 * (2 ^ 24 - 1) * (2 ^ 24 - 1) := by decide
    have hge : 13 * (2 ^ 24 - 1) * (2 ^ 24 - 1) ≤ prev := by
      rw [pe]; have := Nat.mul_le_mul (Nat.mul_le_mul_left 13 hD0) hsq; nlinarith
    omega
  | succ f ih =>
    intro m prev hm hs hp
    unfold initSearchLoop; dsimp only
    split_ifs with hst
    · exact le_rfl
    · rw [show 2 * 2 ^ (m + 3) = 2 ^ (m + 1 + 3) by
        rw [show m + 1 + 3 = m + 3 + 1 by omega, pow_succ]; ring]
      have := ih (m + 1) (13 * D_k * (2 ^ (m + 3) - 1) * (2 ^ (m + 3) - 1))
        (by omega) (by omega) (fun _ => ⟨by simp only [show m + 1 + 2 = m + 3 by omega],
          Nat.lt_of_not_ge hst⟩)
      omega

/-- Search loop [16..23] matches `initSearchLoop` identically. -/
private theorem initSelect_search_spec {regions : MemoryRegions} {image : Image}
    {base D_k csSq : Nat}
    (hslice : SliceAt image base initSelectCoordCode)
    (hD0 : 0 < D_k) (hD_lt : D_k < csSq) (hcs_lt : csSq < 2 ^ 42) :
    ∀ (fuel m prevNum : Nat) (s : State),
      1 ≤ m → m + fuel = 26 →
      (m ≥ 2 → prevNum = 13 * D_k * (2 ^ (m + 2) - 1) * (2 ^ (m + 2) - 1) ∧ prevNum < 576 * csSq) →
      s.pc = pcAt (base + 16) →
      s.getReg .x5 = BitVec.ofNat 64 m →
      s.getReg .x28 = BitVec.ofNat 64 (2 ^ (m + 3)) →
      s.getReg .x29 = BitVec.ofNat 64 (13 * D_k) →
      s.getReg .x30 = BitVec.ofNat 64 (576 * csSq) →
      s.getReg .x31 = BitVec.ofNat 64 prevNum →
      let res := initSearchLoop D_k csSq fuel m (2 ^ (m + 3)) prevNum
      ∃ sf : State,
        GuardedRunsLe regions image s sf (8 * (res.1 - m) + 4) (10 * (res.1 - m) + 6) ∧
        sf.pc = pcAt (base + 24) ∧ sf.mem = s.mem ∧
        sf.getReg .x5 = BitVec.ofNat 64 res.1 ∧
        sf.getReg .x6 = BitVec.ofNat 64 res.2.1 ∧
        sf.getReg .x31 = BitVec.ofNat 64 res.2.2 ∧
        (∀ r, InitSelectPreserved r → sf.getReg r = s.getReg r) := by
  have hsc := islice_selectSearch hslice
  intro fuel
  induction fuel with
  | zero =>
    intro m prevNum _ _ hsum hprev _ _ _ _ _ _
    obtain ⟨hp_eq, hp_lt⟩ := hprev (by omega)
    have hpow : 2 ^ 24 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have htp : 2 ^ 24 - 1 ≤ 2 ^ (m + 2) - 1 := by omega
    have hsq := Nat.mul_le_mul htp htp
    have hbig : 576 * 2 ^ 42 ≤ 13 * (2 ^ 24 - 1) * (2 ^ 24 - 1) := by decide
    have hge : 13 * (2 ^ 24 - 1) * (2 ^ 24 - 1) ≤ prevNum := by
      rw [hp_eq]
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 13 hD0) hsq
      nlinarith
    omega
  | succ f ih =>
    intro m prevNum s hm1 hsum hprev hpc hx5 hx28 hx29 hx30 hx31
    have hpc0 : s.pc = pcAt (base + 16 + 0) := hpc
    obtain ⟨s1, r1, hpc1, hm1s, hx6_1, hr1⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hsc (k := 0) (by decide) hpc0) hpc0 (by decide)
    obtain ⟨s2, r2, hpc2, hm2s, hx6_2, hr2⟩ :=
      step_mul_ex (regions := regions) (fetch_of_slice hsc (k := 1) (by decide) hpc1) hpc1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3s, hx6_3, hr3⟩ :=
      step_mul_ex (regions := regions) (fetch_of_slice hsc (k := 2) (by decide) hpc2) hpc2 (by decide)
    have hp_pos : 0 < 2 ^ (m + 3) := Nat.two_pow_pos _
    have hp_lt : 2 ^ (m + 3) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    set t := 2 ^ (m + 3) - 1
    set num := 13 * D_k * t * t
    have hx6_1_val : s1.getReg .x6 = BitVec.ofNat 64 t := by
      rw [hx6_1, hx28, bv64_sub_one hp_pos hp_lt]
    have hx6_2_val : s2.getReg .x6 = BitVec.ofNat 64 (t * t) := by
      rw [hx6_2, hx6_1_val, ← BitVec.ofNat_mul]
    have hx6_3_val : s3.getReg .x6 = BitVec.ofNat 64 num := by
      rw [hx6_3, hr2 .x29 (by decide), hr1 .x29 (by decide), hx29, hx6_2_val, ← BitVec.ofNat_mul]
      congr 1; dsimp only [num]; ring
    have hnum_lt : num < 2925 * csSq := by
      by_cases hm_eq : m = 1
      · subst hm_eq
        have hcalc : num = 2925 * D_k := by dsimp only [num, t]; ring
        omega
      · obtain ⟨hp_eq, hp_lt⟩ := hprev (by omega)
        set tp := 2 ^ (m + 2) - 1
        have htp_ge : 15 ≤ tp := by
          have : 2 ^ 4 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have ht_le : 15 * t ≤ 31 * tp := by
          have : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by rw [pow_succ]; ring
          omega
        have hsq : 225 * (t * t) ≤ 961 * (tp * tp) := by nlinarith
        have h1 : 225 * num = 13 * D_k * (225 * (t * t)) := by dsimp only [num]; ring
        have h2 : 961 * prevNum = 13 * D_k * (961 * (tp * tp)) := by rw [hp_eq]; ring
        have hmul : 225 * num ≤ 961 * prevNum := by rw [h1, h2]; exact Nat.mul_le_mul_left _ hsq
        nlinarith
    have hx30_3 : s3.getReg .x30 = BitVec.ofNat 64 (576 * csSq) :=
      (hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans hx30))
    have hkeep3 : ∀ r, r ≠ .x6 → s3.getReg r = s.getReg r := fun r h6 =>
      (hr3 r h6).trans ((hr2 r h6).trans (hr1 r h6))
    have hmem3 : s3.mem = s.mem := hm3s.trans (hm2s.trans hm1s)
    have hpc3' : s3.pc = pcAt (base + 19) := by simpa only [Nat.add_assoc] using hpc3
    unfold initSearchLoop; dsimp only
    by_cases hstop : 576 * csSq ≤ num
    · have hstop' : 576 * csSq ≤ 13 * D_k * (2 ^ (m + 3) - 1) * (2 ^ (m + 3) - 1) := hstop
      simp only [hstop', ↓reduceIte]
      have hge_cond : (s3.getReg .x30).toNat ≤ (s3.getReg .x6).toNat := by
        rw [hx30_3, hx6_3_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hstop
      obtain ⟨s4, r4, hpc4, hm4s, hr4⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsc (k := 3) (by decide) hpc3)
          hpc3' hge_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 19) (toIdx := 24) (by omega) (by omega))
      exact ⟨s4, (GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4)).mono (by omega) (by omega),
        hpc4, hm4s.trans hmem3, (hr4 .x5).trans ((hkeep3 .x5 (by decide)).trans hx5),
        (hr4 .x6).trans hx6_3_val, (hr4 .x31).trans ((hkeep3 .x31 (by decide)).trans hx31),
        fun r hr => (hr4 r).trans (hkeep3 r hr.2.1)⟩
    · have hstop' : ¬(576 * csSq ≤ 13 * D_k * (2 ^ (m + 3) - 1) * (2 ^ (m + 3) - 1)) := hstop
      simp only [hstop', ↓reduceIte]
      have hlt_cond : (s3.getReg .x6).toNat < (s3.getReg .x30).toNat := by
        rw [hx6_3_val, hx30_3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨s4, r4, hpc4, hm4s, hr4⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsc (k := 3) (by decide) hpc3) hpc3 hlt_cond
      obtain ⟨s5, r5, hpc5, hm5s, hx31_5, hr5⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hsc (k := 4) (by decide) hpc4) hpc4 (by decide)
      obtain ⟨s6, r6, hpc6, hm6s, hx5_6, hr6⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hsc (k := 5) (by decide) hpc5) hpc5
          (by decide) ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hkeep3 .x5 (by decide)).trans hx5))) (by decide)
      obtain ⟨s7, r7, hpc7, hm7s, hx28_7, hr7⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hsc (k := 6) (by decide) hpc6) hpc6 (by decide)
      have hpc7' : s7.pc = pcAt (base + 23) := by simpa only [Nat.add_assoc] using hpc7
      obtain ⟨s8, r8, hpc8, hm8s, hr8⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hsc (k := 7) (by decide) hpc7) hpc7'
          (pcAt_add_signExtend21_rel (base := base) (fromIdx := 23) (toIdx := 16) (by omega) (by omega))
      have h2p : 2 * 2 ^ (m + 3) = 2 ^ (m + 1 + 3) := by
        rw [show m + 1 + 3 = m + 3 + 1 by omega, pow_succ]; ring
      have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 (2 ^ (m + 1 + 3)) := by
        rw [hr8 .x28, hx28_7, hr6 .x28 (by decide), hr5 .x28 (by decide), hr4 .x28,
            hkeep3 .x28 (by decide), hx28]
        have hlt2 : 2 ^ (m + 3) * 2 ^ 1 < 2 ^ 64 := by
          rw [pow_one, ← pow_succ]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        rw [bv64_sll_nat (a := 2 ^ (m + 3)) (k := 1) (by decide) hlt2]
        congr 1
      have hkeep8 : ∀ r, InitSelectPreserved r → s8.getReg r = s.getReg r :=
        fun r ⟨h5, h6, _, h28, _, _, h31⟩ =>
          (hr8 r).trans ((hr7 r h28).trans ((hr6 r h5).trans ((hr5 r h31).trans ((hr4 r).trans (hkeep3 r h6)))))
      have hmem8 : s8.mem = s.mem :=
        hm8s.trans (hm7s.trans (hm6s.trans (hm5s.trans (hm4s.trans hmem3))))
      have r8_all : GuardedRuns regions image s s8 8 10 :=
        (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)
      have hnum_def : 13 * D_k * (2 ^ (m + 3) - 1) * (2 ^ (m + 3) - 1) = num := rfl
      rw [h2p, hnum_def]
      obtain ⟨sf, rf, hpcf, hmf, hx5f, hx6f, hx31f, hpresf⟩ :=
        ih (m + 1) num s8 (by omega) (by omega)
          (fun _ => ⟨by simp only [show m + 1 + 2 = m + 3 by omega]; rfl, Nat.lt_of_not_ge hstop⟩)
          hpc8 ((hr8 .x5).trans ((hr7 .x5 (by decide)).trans hx5_6)) hx28_8
          ((hr8 .x29).trans ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans
            ((hr5 .x29 (by decide)).trans ((hr4 .x29).trans ((hkeep3 .x29 (by decide)).trans hx29))))))
          ((hr8 .x30).trans ((hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans
            ((hr5 .x30 (by decide)).trans ((hr4 .x30).trans hx30_3)))))
          ((hr8 .x31).trans ((hr7 .x31 (by decide)).trans ((hr6 .x31 (by decide)).trans
            (hx31_5.trans ((hr4 .x6).trans hx6_3_val)))))
      have hm_le := initSearchLoop_ge_m hD0 hcs_lt f (m + 1) num (by omega) (by omega)
        (fun _ => ⟨by simp only [show m + 1 + 2 = m + 3 by omega]; rfl, Nat.lt_of_not_ge hstop⟩)
      exact ⟨sf, ((GuardedRunsLe.of_exact r8_all).thenDo rf).mono (by omega) (by omega),
        hpcf, hmf.trans hmem8, hx5f, hx6f, hx31f, fun r hr => (hpresf r hr).trans (hkeep8 r hr)⟩

/-- Dispatch branch 1 & 2 (`[24..36]`): `m = 1` or `num ≤ 1152 * csSq`, else fall through to `37`. -/
private theorem initSelect_disp_part1 {regions : MemoryRegions} {image : Image}
    {base csSq m num prevNum : Nat} {s : State}
    (hslice : SliceAt image base initSelectCoordCode)
    (hcs_lt : csSq < 2 ^ 42) (hm1 : 1 ≤ m) (hm21 : m ≤ 21) (hnum_lt : num < 2925 * csSq)
    (hpc : s.pc = pcAt (base + 24))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 m)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 num)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (9 * csSq))
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 prevNum) :
    (m = 1 ∧ ∃ sf : State, GuardedRunsLe regions image s sf 6 6 ∧
      sf.pc = pcAt (base + 68) ∧ sf.mem = s.mem ∧
      sf.getReg .x6 = packCoordParam ⟨1, .shifted3, false⟩ ∧
      sf.getReg .x7 = BitVec.ofNat 64 3072 ∧
      (∀ r, InitSelectPreserved r → sf.getReg r = s.getReg r)) ∨
    (m ≠ 1 ∧ num ≤ 1152 * csSq ∧ ∃ sf : State, GuardedRunsLe regions image s sf 9 9 ∧
      sf.pc = pcAt (base + 68) ∧ sf.mem = s.mem ∧
      sf.getReg .x6 = packCoordParam ⟨m, .shifted3, false⟩ ∧
      sf.getReg .x7 = BitVec.ofNat 64 ((m + 2) * 1024) ∧
      (∀ r, InitSelectPreserved r → sf.getReg r = s.getReg r)) ∨
    (m ≠ 1 ∧ 1152 * csSq < num ∧ ∃ sf : State, GuardedRuns regions image s sf 4 4 ∧
      sf.pc = pcAt (base + 37) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 m ∧ sf.getReg .x6 = BitVec.ofNat 64 num ∧
      sf.getReg .x31 = BitVec.ofNat 64 prevNum ∧
      (∀ r, InitSelectPreserved r → sf.getReg r = s.getReg r)) := by
  have hd1 := islice_dispM1 hslice
  have hd2 := islice_dispLe1152 hslice
  have hpc0 : s.pc = pcAt (base + 24 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1s, hx28_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hd1 (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 m := (hr1 .x5 (by decide)).trans hx5
  have hpc1' : s1.pc = pcAt (base + 25) := by simpa only [Nat.add_assoc] using hpc1
  by_cases hm_eq : m = 1
  · left
    have heq : s1.getReg .x5 = s1.getReg .x28 := by rw [hx5_1, hx28_1, sext12_one, hm_eq]
    obtain ⟨s2, r2, hpc2, hm2s, hr2⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hd1 (k := 1) (by decide) hpc1) hpc1 heq
    obtain ⟨s3, r3, hpc3, hm3s, hx6_3, hr3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hd1 (k := 2) (by decide) hpc2) hpc2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4s, hx7_4, hr4⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hd1 (k := 3) (by decide) hpc3) hpc3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5s, hx7_5, hr5⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd1 (k := 4) (by decide) hpc4) hpc4 (by decide)
    have hpc5' : s5.pc = pcAt (base + 29) := by simpa only [Nat.add_assoc] using hpc5
    obtain ⟨s6, r6, hpc6, hm6s, hr6⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hd1 (k := 5) (by decide) hpc5) hpc5'
        (pcAt_add_signExtend21_rel (base := base) (fromIdx := 29) (toIdx := 68) (by omega) (by omega))
    exact ⟨hm_eq, s6, GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6),
      hpc6, hm6s.trans (hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s)))),
      by rw [hr6 .x6, hr5 .x6 (by decide), hr4 .x6 (by decide), hx6_3]; decide,
      by rw [hr6 .x7, hx7_5, hx7_4]; decide,
      fun r ⟨_, h6, h7, h28, _, _, _⟩ => (hr6 r).trans ((hr5 r h7).trans ((hr4 r h7).trans
        ((hr3 r h6).trans ((hr2 r).trans (hr1 r h28)))))⟩
  · right
    have hne : s1.getReg .x5 ≠ s1.getReg .x28 := by
      rw [hx5_1, hx28_1, sext12_one]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (1#64).toNat = 1 from rfl] at this; omega
    obtain ⟨s2, r2, hpc2, hm2s, hr2⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hd1 (k := 1) (by decide) hpc1) hpc1' hne
        (pcAt_add_signExtend13_rel (base := base) (fromIdx := 25) (toIdx := 30) (by omega) (by omega))
    have hpc2_0 : s2.pc = pcAt (base + 30 + 0) := hpc2
    obtain ⟨s3, r3, hpc3, hm3s, hx28_3, hr3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd2 (k := 0) (by decide) hpc2_0) hpc2_0 (by decide)
    have hx28_val : s3.getReg .x28 = BitVec.ofNat 64 (1152 * csSq) := by
      rw [hx28_3, hr2 .x15, hr1 .x15 (by decide), hx15,
          bv64_sll_nat (a := 9 * csSq) (k := 7) (by decide) (by omega)]
      congr 1; ring
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 num :=
      (hr3 .x6 (by decide)).trans ((hr2 .x6).trans ((hr1 .x6 (by decide)).trans hx6))
    have hpc3' : s3.pc = pcAt (base + 31) := by simpa only [Nat.add_assoc] using hpc3
    by_cases h1152 : num ≤ 1152 * csSq
    · left
      have hge_cond : (s3.getReg .x6).toNat ≤ (s3.getReg .x28).toNat := by
        rw [hx6_3, hx28_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h1152
      obtain ⟨s4, r4, hpc4, hm4s, hr4⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hd2 (k := 1) (by decide) hpc3) hpc3 hge_cond
      obtain ⟨s5, r5, hpc5, hm5s, hx6_5, hr5⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hd2 (k := 2) (by decide) hpc4) hpc4 (by decide)
      have hx6_5_val : s5.getReg .x6 = BitVec.ofNat 64 (4 * m) := by
        rw [hx6_5, hr4 .x5, hr3 .x5 (by decide), hr2 .x5, hx5_1,
            bv64_sll_nat (a := m) (k := 2) (by decide) (by omega)]
        congr 1; ring
      obtain ⟨s6, r6, hpc6, hm6s, hx6_6, hr6⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hd2 (k := 3) (by decide) hpc5) hpc5
          (by decide) hx6_5_val (by decide)
      obtain ⟨s7, r7, hpc7, hm7s, hx7_7, hr7⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hd2 (k := 4) (by decide) hpc6) hpc6
          (by decide) ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
            ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1))))) (by decide)
      obtain ⟨s8, r8, hpc8, hm8s, hx7_8, hr8⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hd2 (k := 5) (by decide) hpc7) hpc7 (by decide)
      have hpc8' : s8.pc = pcAt (base + 36) := by simpa only [Nat.add_assoc] using hpc8
      obtain ⟨s9, r9, hpc9, hm9s, hr9⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hd2 (k := 6) (by decide) hpc8) hpc8'
          (pcAt_add_signExtend21_rel (base := base) (fromIdx := 36) (toIdx := 68) (by omega) (by omega))
      exact ⟨hm_eq, h1152, s9, GuardedRunsLe.of_exact
          ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9),
        hpc9, hm9s.trans (hm8s.trans (hm7s.trans (hm6s.trans (hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s))))))),
        by rw [hr9 .x6, hr8 .x6 (by decide), hr7 .x6 (by decide), hx6_6]
           simp only [packCoordParam, Bool.false_eq_true, ↓reduceIte, Nat.add_zero],
        by rw [hr9 .x7, hx7_8, hx7_7, bv64_sll_nat (a := m + 2) (k := 10) (by decide) (by omega)]; congr 1,
        fun r ⟨_, h6, h7, h28, _, _, _⟩ => (hr9 r).trans ((hr8 r h7).trans ((hr7 r h7).trans
          ((hr6 r h6).trans ((hr5 r h6).trans ((hr4 r).trans ((hr3 r h28).trans ((hr2 r).trans (hr1 r h28))))))))⟩
    · right
      have hlt_cond : (s3.getReg .x28).toNat < (s3.getReg .x6).toNat := by
        rw [hx28_val, hx6_3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨s4, r4, hpc4, hm4s, hr4⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hd2 (k := 1) (by decide) hpc3) hpc3' hlt_cond
          (pcAt_add_signExtend13_rel (base := base) (fromIdx := 31) (toIdx := 37) (by omega) (by omega))
      exact ⟨hm_eq, Nat.lt_of_not_ge h1152, s4, ((r1.thenDo r2).thenDo r3).thenDo r4,
        hpc4, hm4s.trans (hm3s.trans (hm2s.trans hm1s)),
        (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1)),
        (hr4 .x6).trans hx6_3,
        (hr4 .x31).trans ((hr3 .x31 (by decide)).trans ((hr2 .x31).trans ((hr1 .x31 (by decide)).trans hx31))),
        fun r ⟨_, _, _, h28, _, _, _⟩ => (hr4 r).trans ((hr3 r h28).trans ((hr2 r).trans (hr1 r h28)))⟩

/-- Dispatch branch 3 (`[37..49]`): `num < 1536 * csSq`, else fall through to `50`. -/
private theorem initSelect_disp_part2 {regions : MemoryRegions} {image : Image}
    {base csSq m num prevNum : Nat} {s : State}
    (hslice : SliceAt image base initSelectCoordCode)
    (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42) (hm21 : m ≤ 21)
    (hnum_gt : 1152 * csSq < num) (hnum_lt : num < 2925 * csSq)
    (hpc : s.pc = pcAt (base + 37))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 m)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 num)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 csSq)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (9 * csSq))
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 prevNum) :
    (num < 1536 * csSq ∧ ∃ sf : State, GuardedRunsLe regions image s sf 13 16 ∧
      sf.pc = pcAt (base + 68) ∧ sf.mem = s.mem ∧
      sf.getReg .x6 = packCoordParam ⟨m, .unary, false⟩ ∧
      sf.getReg .x7 = BitVec.ofNat 64 ((m + 1) * 1024 + (1179648 * csSq + num - 1) / num) ∧
      (∀ r, InitSelectPreserved r → sf.getReg r = s.getReg r)) ∨
    (1536 * csSq ≤ num ∧ ∃ sf : State, GuardedRuns regions image s sf 4 4 ∧
      sf.pc = pcAt (base + 50) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 m ∧ sf.getReg .x6 = BitVec.ofNat 64 num ∧
      sf.getReg .x31 = BitVec.ofNat 64 prevNum ∧
      (∀ r, InitSelectPreserved r → sf.getReg r = s.getReg r)) := by
  have hd3 := islice_dispLt1536 hslice
  have hpc0 : s.pc = pcAt (base + 37 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1s, hx28_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hd3 (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2s, hx28_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hd3 (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3s, hx28_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hd3 (k := 2) (by decide) hpc2) hpc2 (by decide)
  have hx28_val : s3.getReg .x28 = BitVec.ofNat 64 (1536 * csSq) := by
    have h1 : s1.getReg .x28 = BitVec.ofNat 64 (2 * csSq) := by
      rw [hx28_1, hx14, bv64_sll_nat (a := csSq) (k := 1) (by decide) (by omega)]; congr 1; ring
    have h2 : s2.getReg .x28 = BitVec.ofNat 64 (3 * csSq) := by
      rw [hx28_2, h1, hr1 .x14 (by decide), hx14, bv64_add]; congr 1; omega
    rw [hx28_3, h2, bv64_sll_nat (a := 3 * csSq) (k := 9) (by decide) (by omega)]; congr 1; ring
  have hkeep3 : ∀ r, r ≠ .x28 → s3.getReg r = s.getReg r := fun r h28 =>
    (hr3 r h28).trans ((hr2 r h28).trans (hr1 r h28))
  have hmem3 : s3.mem = s.mem := hm3s.trans (hm2s.trans hm1s)
  have hpc3' : s3.pc = pcAt (base + 40) := by simpa only [Nat.add_assoc] using hpc3
  by_cases h1536 : num < 1536 * csSq
  · left
    have hlt_cond : (s3.getReg .x6).toNat < (s3.getReg .x28).toNat := by
      rw [hkeep3 .x6 (by decide), hx6, hx28_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h1536
    obtain ⟨s4, r4, hpc4, hm4s, hr4⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hd3 (k := 3) (by decide) hpc3) hpc3 hlt_cond
    obtain ⟨s5, r5, hpc5, hm5s, hx29_5, hr5⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd3 (k := 4) (by decide) hpc4) hpc4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6s, hx29_6, hr6⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hd3 (k := 5) (by decide) hpc5) hpc5 (by decide)
    obtain ⟨s7, r7, hpc7, hm7s, hx29_7, hr7⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hd3 (k := 6) (by decide) hpc6) hpc6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8s, hx29_8, hr8⟩ :=
      step_divu_ex (regions := regions) (fetch_of_slice hd3 (k := 7) (by decide) hpc7) hpc7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9s, hx7_9, hr9⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hd3 (k := 8) (by decide) hpc8) hpc8 (by decide)
        ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
          ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hkeep3 .x5 (by decide)).trans hx5)))))) (by decide)
    obtain ⟨s10, r10, hpc10, hm10s, hx7_10, hr10⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd3 (k := 9) (by decide) hpc9) hpc9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11s, hx7_11, hr11⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hd3 (k := 10) (by decide) hpc10) hpc10 (by decide)
    obtain ⟨s12, r12, hpc12, hm12s, hx6_12, hr12⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd3 (k := 11) (by decide) hpc11) hpc11 (by decide)
    have hpc12' : s12.pc = pcAt (base + 49) := by simpa only [Nat.add_assoc] using hpc12
    obtain ⟨s13, r13, hpc13, hm13s, hr13⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hd3 (k := 12) (by decide) hpc12) hpc12'
        (pcAt_add_signExtend21_rel (base := base) (fromIdx := 49) (toIdx := 68) (by omega) (by omega))
    have hx29_val : s8.getReg .x29 = BitVec.ofNat 64 ((1179648 * csSq + num - 1) / num) := by
      have h5 : s5.getReg .x29 = BitVec.ofNat 64 (1179648 * csSq) := by
        rw [hx29_5, hr4 .x15, hkeep3 .x15 (by decide), hx15,
            bv64_sll_nat (a := 9 * csSq) (k := 17) (by decide) (by omega)]
        congr 1; ring
      have h6 : s6.getReg .x29 = BitVec.ofNat 64 (1179648 * csSq + num) := by
        rw [hx29_6, h5, hr5 .x6 (by decide), hr4 .x6, hkeep3 .x6 (by decide), hx6, bv64_add]
      have h7 : s7.getReg .x29 = BitVec.ofNat 64 (1179648 * csSq + num - 1) := by
        rw [hx29_7, h6, bv64_sub_one (by omega) (by omega)]
      rw [hx29_8, h7, hr7 .x6 (by decide), hr6 .x6 (by decide), hr5 .x6 (by decide), hr4 .x6,
          hkeep3 .x6 (by decide), hx6, bv64_divu_nat (by omega) (by omega) (by omega)]
    have hrun := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13)
    refine ⟨h1536, s13, GuardedRunsLe.of_exact hrun, hpc13,
      hm13s.trans (hm12s.trans (hm11s.trans (hm10s.trans (hm9s.trans (hm8s.trans (hm7s.trans
        (hm6s.trans (hm5s.trans (hm4s.trans hmem3))))))))),
      ?_, ?_, fun r ⟨_, h6, h7, h28, h29, _, _⟩ =>
        (hr13 r).trans ((hr12 r h6).trans ((hr11 r h7).trans ((hr10 r h7).trans ((hr9 r h7).trans
          ((hr8 r h29).trans ((hr7 r h29).trans ((hr6 r h29).trans ((hr5 r h29).trans
            ((hr4 r).trans (hkeep3 r h28))))))))))⟩
    · rw [hr13 .x6, hx6_12, hr11 .x5 (by decide), hr10 .x5 (by decide), hr9 .x5 (by decide),
          hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide),
          hr4 .x5, hkeep3 .x5 (by decide), hx5, bv64_sll_nat (a := m) (k := 2) (by decide) (by omega)]
      simp only [packCoordParam, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; congr 1; ring
    · rw [hr13 .x7, hr12 .x7 (by decide), hx7_11, hx7_10, hx7_9,
          bv64_sll_nat (a := m + 1) (k := 10) (by decide) (by omega),
          hr10 .x29 (by decide), hr9 .x29 (by decide), hx29_val, bv64_add]
      congr 1
  · right
    have hge_cond : (s3.getReg .x28).toNat ≤ (s3.getReg .x6).toNat := by
      rw [hx28_val, hkeep3 .x6 (by decide), hx6, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨s4, r4, hpc4, hm4s, hr4⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hd3 (k := 3) (by decide) hpc3) hpc3' hge_cond
        (pcAt_add_signExtend13_rel (base := base) (fromIdx := 40) (toIdx := 50) (by omega) (by omega))
    exact ⟨Nat.le_of_not_lt h1536, s4, ((r1.thenDo r2).thenDo r3).thenDo r4, hpc4, hm4s.trans hmem3,
      (hr4 .x5).trans ((hkeep3 .x5 (by decide)).trans hx5),
      (hr4 .x6).trans ((hkeep3 .x6 (by decide)).trans hx6),
      (hr4 .x31).trans ((hkeep3 .x31 (by decide)).trans hx31),
      fun r ⟨_, _, _, h28, _, _, _⟩ => (hr4 r).trans (hkeep3 r h28)⟩

/-- Dispatch branches 4 & 5 (`[50..67]`): `num ≤ 2304 * csSq` vs overshoot `num > 2304 * csSq`. -/
private theorem initSelect_disp_part3 {regions : MemoryRegions} {image : Image}
    {base csSq m num prevNum : Nat} {s : State}
    (hslice : SliceAt image base initSelectCoordCode)
    (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42) (hm2 : 2 ≤ m) (hm21 : m ≤ 21)
    (hnum_lt : num < 2925 * csSq) (hp_pos : 0 < prevNum) (hp_lt : prevNum < 576 * csSq)
    (hpc : s.pc = pcAt (base + 50))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 m)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 num)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (9 * csSq))
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 prevNum) :
    ∃ sf : State, GuardedRunsLe regions image s sf 11 14 ∧
      sf.pc = pcAt (base + 68) ∧ sf.mem = s.mem ∧
      sf.getReg .x6 = packCoordParam
        (if num ≤ 2304 * csSq then ⟨m, .unary, false⟩ else ⟨m - 1, .shifted3, false⟩) ∧
      sf.getReg .x7 = BitVec.ofNat 64
        (if num ≤ 2304 * csSq then (m + 2) * 1024 - (2 * num) / (9 * csSq)
         else (m - 1) * 1024 + (1179648 * csSq + prevNum - 1) / prevNum) ∧
      (∀ r, InitSelectPreserved r → sf.getReg r = s.getReg r) := by
  have hd4 := islice_dispLe2304 hslice
  have hd5 := islice_dispOver hslice
  have hpc0 : s.pc = pcAt (base + 50 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1s, hx28_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hd4 (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hx28_val : s1.getReg .x28 = BitVec.ofNat 64 (2304 * csSq) := by
    rw [hx28_1, hx15, bv64_sll_nat (a := 9 * csSq) (k := 8) (by decide) (by omega)]; congr 1; ring
  have hpc1' : s1.pc = pcAt (base + 51) := by simpa only [Nat.add_assoc] using hpc1
  by_cases h2304 : num ≤ 2304 * csSq
  · simp only [h2304, ↓reduceIte]
    have hge_cond : (s1.getReg .x6).toNat ≤ (s1.getReg .x28).toNat := by
      rw [hr1 .x6 (by decide), hx6, hx28_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h2304
    obtain ⟨s2, r2, hpc2, hm2s, hr2⟩ :=
      step_bltu_nt_ex (regions := regions) (fetch_of_slice hd4 (k := 1) (by decide) hpc1) hpc1 hge_cond
    obtain ⟨s3, r3, hpc3, hm3s, hx29_3, hr3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd4 (k := 2) (by decide) hpc2) hpc2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4s, hx29_4, hr4⟩ :=
      step_divu_ex (regions := regions) (fetch_of_slice hd4 (k := 3) (by decide) hpc3) hpc3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5s, hx7_5, hr5⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hd4 (k := 4) (by decide) hpc4) hpc4 (by decide)
        ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans ((hr1 .x5 (by decide)).trans hx5)))) (by decide)
    obtain ⟨s6, r6, hpc6, hm6s, hx7_6, hr6⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd4 (k := 5) (by decide) hpc5) hpc5 (by decide)
    obtain ⟨s7, r7, hpc7, hm7s, hx7_7, hr7⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hd4 (k := 6) (by decide) hpc6) hpc6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8s, hx6_8, hr8⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd4 (k := 7) (by decide) hpc7) hpc7 (by decide)
    have hpc8' : s8.pc = pcAt (base + 58) := by simpa only [Nat.add_assoc] using hpc8
    obtain ⟨s9, r9, hpc9, hm9s, hr9⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hd4 (k := 8) (by decide) hpc8) hpc8'
        (pcAt_add_signExtend21_rel (base := base) (fromIdx := 58) (toIdx := 68) (by omega) (by omega))
    have hx29_val : s4.getReg .x29 = BitVec.ofNat 64 ((2 * num) / (9 * csSq)) := by
      have h3 : s3.getReg .x29 = BitVec.ofNat 64 (2 * num) := by
        rw [hx29_3, hr2 .x6, hr1 .x6 (by decide), hx6,
            bv64_sll_nat (a := num) (k := 1) (by decide) (by omega)]; congr 1; ring
      rw [hx29_4, h3, hr3 .x15 (by decide), hr2 .x15, hr1 .x15 (by decide), hx15,
          bv64_divu_nat (by omega) (by omega) (by omega)]
    have hq_le : (2 * num) / (9 * csSq) ≤ (m + 2) * 1024 := by
      have : (2 * num) / (9 * csSq) ≤ 512 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
      omega
    have hrun := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9)
    refine ⟨s9, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hpc9,
      hm9s.trans (hm8s.trans (hm7s.trans (hm6s.trans (hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s))))))),
      ?_, ?_, fun r ⟨_, h6, h7, h28, h29, _, _⟩ =>
        (hr9 r).trans ((hr8 r h6).trans ((hr7 r h7).trans ((hr6 r h7).trans ((hr5 r h7).trans
          ((hr4 r h29).trans ((hr3 r h29).trans ((hr2 r).trans (hr1 r h28))))))))⟩
    · rw [hr9 .x6, hx6_8, hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide),
          hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5, hr1 .x5 (by decide), hx5,
          bv64_sll_nat (a := m) (k := 2) (by decide) (by omega)]
      simp only [packCoordParam, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; congr 1; ring
    · rw [hr9 .x7, hr8 .x7 (by decide), hx7_7, hx7_6, hx7_5,
          bv64_sll_nat (a := m + 2) (k := 10) (by decide) (by omega),
          hr6 .x29 (by decide), hr5 .x29 (by decide), hx29_val,
          show (m + 2) * 2 ^ 10 = (m + 2) * 1024 by ring,
          bv64_sub_nat_init hq_le]
  · simp only [h2304, ↓reduceIte]
    have hlt_cond : (s1.getReg .x28).toNat < (s1.getReg .x6).toNat := by
      rw [hx28_val, hr1 .x6 (by decide), hx6, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨s2, r2, hpc2, hm2s, hr2⟩ :=
      step_bltu_taken_ex (regions := regions) (fetch_of_slice hd4 (k := 1) (by decide) hpc1) hpc1' hlt_cond
        (pcAt_add_signExtend13_rel (base := base) (fromIdx := 51) (toIdx := 59) (by omega) (by omega))
    have hpc2_0 : s2.pc = pcAt (base + 59 + 0) := hpc2
    obtain ⟨s3, r3, hpc3, hm3s, hx5_3, hr3⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hd5 (k := 0) (by decide) hpc2_0) hpc2_0 (by decide)
    obtain ⟨s4, r4, hpc4, hm4s, hx29_4, hr4⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd5 (k := 1) (by decide) hpc3) hpc3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5s, hx29_5, hr5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hd5 (k := 2) (by decide) hpc4) hpc4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6s, hx29_6, hr6⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hd5 (k := 3) (by decide) hpc5) hpc5 (by decide)
    obtain ⟨s7, r7, hpc7, hm7s, hx29_7, hr7⟩ :=
      step_divu_ex (regions := regions) (fetch_of_slice hd5 (k := 4) (by decide) hpc6) hpc6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8s, hx7_8, hr8⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd5 (k := 5) (by decide) hpc7) hpc7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9s, hx7_9, hr9⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hd5 (k := 6) (by decide) hpc8) hpc8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10s, hx6_10, hr10⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hd5 (k := 7) (by decide) hpc9) hpc9 (by decide)
    have hx5_val : s3.getReg .x5 = BitVec.ofNat 64 (m - 1) := by
      rw [hx5_3, hr2 .x5, hr1 .x5 (by decide), hx5, bv64_sub_one (by omega) (by omega)]
    have hx6_10_val : s10.getReg .x6 = BitVec.ofNat 64 (4 * (m - 1)) := by
      rw [hx6_10, hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5 (by decide),
          hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hx5_val,
          bv64_sll_nat (a := m - 1) (k := 2) (by decide) (by omega)]; congr 1; ring
    obtain ⟨s11, r11, hpc11, hm11s, hx6_11, hr11⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hd5 (k := 8) (by decide) hpc10) hpc10
        (by decide) hx6_10_val (by decide)
    have hx29_val : s7.getReg .x29 = BitVec.ofNat 64 ((1179648 * csSq + prevNum - 1) / prevNum) := by
      have h4 : s4.getReg .x29 = BitVec.ofNat 64 (1179648 * csSq) := by
        rw [hx29_4, hr3 .x15 (by decide), hr2 .x15, hr1 .x15 (by decide), hx15,
            bv64_sll_nat (a := 9 * csSq) (k := 17) (by decide) (by omega)]; congr 1; ring
      have h31 : s4.getReg .x31 = BitVec.ofNat 64 prevNum :=
        (hr4 .x31 (by decide)).trans ((hr3 .x31 (by decide)).trans ((hr2 .x31).trans ((hr1 .x31 (by decide)).trans hx31)))
      have h5 : s5.getReg .x29 = BitVec.ofNat 64 (1179648 * csSq + prevNum) := by
        rw [hx29_5, h4, h31, bv64_add]
      have h6 : s6.getReg .x29 = BitVec.ofNat 64 (1179648 * csSq + prevNum - 1) := by
        rw [hx29_6, h5, bv64_sub_one (by omega) (by omega)]
      rw [hx29_7, h6, hr6 .x31 (by decide), hr5 .x31 (by decide), h31,
          bv64_divu_nat (by omega) hp_pos (by omega)]
    have hrun := ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
    refine ⟨s11, GuardedRunsLe.of_exact hrun, by simpa only [Nat.add_assoc] using hpc11,
      hm11s.trans (hm10s.trans (hm9s.trans (hm8s.trans (hm7s.trans (hm6s.trans (hm5s.trans
        (hm4s.trans (hm3s.trans (hm2s.trans hm1s))))))))),
      by rw [hx6_11]; simp only [packCoordParam, Bool.false_eq_true, ↓reduceIte, Nat.add_zero],
      by rw [hr11 .x7 (by decide), hr10 .x7 (by decide), hx7_9, hx7_8,
             hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hx5_val,
             bv64_sll_nat (a := m - 1) (k := 10) (by decide) (by omega),
             hr8 .x29 (by decide), hx29_val, bv64_add]; congr 1,
      fun r ⟨h5, h6, h7, h28, h29, _, _⟩ =>
        (hr11 r h6).trans ((hr10 r h6).trans ((hr9 r h7).trans ((hr8 r h7).trans ((hr7 r h29).trans
          ((hr6 r h29).trans ((hr5 r h29).trans ((hr4 r h29).trans ((hr3 r h5).trans
            ((hr2 r).trans (hr1 r h28))))))))))⟩

/-- **Master `initSelectCoordCode` Spec (`≤ 240` cycles, ZERO memory writes):**
Computes `x6 = packCoordParam (initSelectCoord D_k csSq).1` and
`x7 = BitVec.ofNat 64 (initSelectCoord D_k csSq).2` identically! -/
theorem initSelectCoord_spec {regions : MemoryRegions} {image : Image}
    {base D_k csSq : Nat} {s : State}
    (hslice : SliceAt image base initSelectCoordCode)
    (hD0 : 0 < D_k) (hD_lt42 : D_k < 2 ^ 42) (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hpc : s.pc = pcAt base)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 D_k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 csSq)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (9 * csSq)) :
    ∃ sf : State, GuardedRunsLe regions image s sf 240 240 ∧
      sf.pc = pcAt (base + 68) ∧ sf.mem = s.mem ∧
      sf.getReg .x6 = packCoordParam (initSelectCoord D_k csSq).1 ∧
      sf.getReg .x7 = BitVec.ofNat 64 (initSelectCoord D_k csSq).2 ∧
      (∀ r, InitSelectPreserved r → sf.getReg r = s.getReg r) := by
  have hhd := islice_selectHead hslice
  have hpc0 : s.pc = pcAt (base + 0 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1s, hx28_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hhd (k := 0) (by decide) hpc0) hpc0 (by decide)
  have hx28_val : s1.getReg .x28 = BitVec.ofNat 64 (16 * csSq) := by
    rw [hx28_1, hx14, bv64_sll_nat (a := csSq) (k := 4) (by decide) (by omega)]; congr 1; ring
  have hpc1' : s1.pc = pcAt (base + 1) := by simpa only [Nat.add_assoc] using hpc1
  unfold initSelectCoord
  by_cases h16 : 16 * csSq ≤ D_k
  · simp only [h16, ↓reduceIte]
    have hge_cond : (s1.getReg .x28).toNat ≤ (s1.getReg .x5).toNat := by
      rw [hx28_val, hr1 .x5 (by decide), hx5, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h16
    obtain ⟨s2, r2, hpc2, hm2s, hr2⟩ :=
      step_bltu_nt_ex (regions := regions) (fetch_of_slice hhd (k := 1) (by decide) hpc1) hpc1 hge_cond
    obtain ⟨s3, r3, hpc3, hm3s, hx6_3, hr3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hhd (k := 2) (by decide) hpc2) hpc2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4s, hx7_4, hr4⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hhd (k := 3) (by decide) hpc3) hpc3 (by decide)
    have hpc4' : s4.pc = pcAt (base + 4) := by simpa only [Nat.add_assoc] using hpc4
    obtain ⟨s5, r5, hpc5, hm5s, hr5⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hhd (k := 4) (by decide) hpc4) hpc4'
        (pcAt_add_signExtend21_rel (base := base) (fromIdx := 4) (toIdx := 68) (by omega) (by omega))
    exact ⟨s5, (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).mono (by omega) (by omega),
      hpc5, hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s))),
      by rw [hr5 .x6, hr4 .x6 (by decide), hx6_3]; decide,
      by rw [hr5 .x7, hx7_4]; decide,
      fun r ⟨_, h6, h7, h28, _, _, _⟩ => (hr5 r).trans ((hr4 r h7).trans ((hr3 r h6).trans ((hr2 r).trans (hr1 r h28))))⟩
  · simp only [h16, ↓reduceIte]
    have hlt16 : (s1.getReg .x5).toNat < (s1.getReg .x28).toNat := by
      rw [hr1 .x5 (by decide), hx5, hx28_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨s2, r2, hpc2, hm2s, hr2⟩ :=
      step_bltu_taken_ex (regions := regions) (fetch_of_slice hhd (k := 1) (by decide) hpc1) hpc1' hlt16
        (pcAt_add_signExtend13_rel (base := base) (fromIdx := 1) (toIdx := 5) (by omega) (by omega))
    have hpc2_5 : s2.pc = pcAt (base + 0 + 5) := hpc2
    by_cases h1 : csSq ≤ D_k
    · simp only [h1, ↓reduceIte]
      have hge1 : (s2.getReg .x14).toNat ≤ (s2.getReg .x5).toNat := by
        rw [hr2 .x14, hr1 .x14 (by decide), hx14, hr2 .x5, hr1 .x5 (by decide), hx5,
            bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h1
      obtain ⟨s3, r3, hpc3, hm3s, hr3⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hhd (k := 5) (by decide) hpc2_5) hpc2_5 hge1
      obtain ⟨s4, r4, hpc4, hm4s, hx6_4, hr4⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hhd (k := 6) (by decide) hpc3) hpc3 (by decide)
      obtain ⟨s5, r5, hpc5, hm5s, hx7_5, hr5⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hhd (k := 7) (by decide) hpc4) hpc4 (by decide)
      obtain ⟨s6, r6, hpc6, hm6s, hx7_6, hr6⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hhd (k := 8) (by decide) hpc5) hpc5 (by decide)
      have hpc6' : s6.pc = pcAt (base + 9) := by simpa only [Nat.add_assoc] using hpc6
      obtain ⟨s7, r7, hpc7, hm7s, hr7⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hhd (k := 9) (by decide) hpc6) hpc6'
          (pcAt_add_signExtend21_rel (base := base) (fromIdx := 9) (toIdx := 68) (by omega) (by omega))
      exact ⟨s7, (GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).mono
          (by omega) (by omega),
        hpc7, hm7s.trans (hm6s.trans (hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s))))),
        by rw [hr7 .x6, hr6 .x6 (by decide), hr5 .x6 (by decide), hx6_4]; decide,
        by rw [hr7 .x7, hx7_6, hx7_5]; decide,
        fun r ⟨_, h6, h7, h28, _, _, _⟩ => (hr7 r).trans ((hr6 r h7).trans ((hr5 r h7).trans
          ((hr4 r h6).trans ((hr3 r).trans ((hr2 r).trans (hr1 r h28))))))⟩
    · simp only [h1, ↓reduceIte]
      have hD_lt : D_k < csSq := Nat.lt_of_not_ge h1
      have hlt1 : (s2.getReg .x5).toNat < (s2.getReg .x14).toNat := by
        rw [hr2 .x5, hr1 .x5 (by decide), hx5, hr2 .x14, hr1 .x14 (by decide), hx14,
            bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hD_lt
      obtain ⟨s3, r3, hpc3, hm3s, hr3⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hhd (k := 5) (by decide) hpc2_5) hpc2 hlt1
          (pcAt_add_signExtend13_rel (base := base) (fromIdx := 5) (toIdx := 10) (by omega) (by omega))
      have hpc3_10 : s3.pc = pcAt (base + 0 + 10) := hpc3
      obtain ⟨s4, r4, hpc4, hm4s, hx29_4, hr4⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hhd (k := 10) (by decide) hpc3_10) hpc3_10 (by decide)
      obtain ⟨s5, r5, hpc5, hm5s, hx29_5, hr5⟩ :=
        step_mul_ex (regions := regions) (fetch_of_slice hhd (k := 11) (by decide) hpc4) hpc4 (by decide)
      obtain ⟨s6, r6, hpc6, hm6s, hx30_6, hr6⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hhd (k := 12) (by decide) hpc5) hpc5 (by decide)
      obtain ⟨s7, r7, hpc7, hm7s, hx5_7, hr7⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hhd (k := 13) (by decide) hpc6) hpc6 (by decide)
      obtain ⟨s8, r8, hpc8, hm8s, hx28_8, hr8⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hhd (k := 14) (by decide) hpc7) hpc7 (by decide)
      obtain ⟨s9, r9, hpc9, hm9s, hx31_9, hr9⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hhd (k := 15) (by decide) hpc8) hpc8 (by decide)
      have hkeep9 : ∀ r, InitSelectPreserved r → s9.getReg r = s.getReg r :=
        fun r ⟨h5, _, _, h28, h29, h30, h31⟩ =>
          (hr9 r h31).trans ((hr8 r h28).trans ((hr7 r h5).trans ((hr6 r h30).trans
            ((hr5 r h29).trans ((hr4 r h29).trans ((hr3 r).trans ((hr2 r).trans (hr1 r h28))))))))
      have hmem9 : s9.mem = s.mem :=
        hm9s.trans (hm8s.trans (hm7s.trans (hm6s.trans (hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s)))))))
      have r9_pre : GuardedRuns regions image s s9 9 10 :=
        ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9)
      have hx29_9 : s9.getReg .x29 = BitVec.ofNat 64 (13 * D_k) := by
        rw [hr9 .x29 (by decide), hr8 .x29 (by decide), hr7 .x29 (by decide), hr6 .x29 (by decide),
            hx29_5, hx29_4, show signExtend12 (13 : BitVec 12) = BitVec.ofNat 64 13 by decide,
            hr4 .x5 (by decide), hr3 .x5, hr2 .x5, hr1 .x5 (by decide), hx5, ← BitVec.ofNat_mul]
      have hx30_9 : s9.getReg .x30 = BitVec.ofNat 64 (576 * csSq) := by
        rw [hr9 .x30 (by decide), hr8 .x30 (by decide), hr7 .x30 (by decide), hx30_6,
            hr5 .x15 (by decide), hr4 .x15 (by decide), hr3 .x15, hr2 .x15, hr1 .x15 (by decide),
            hx15, bv64_sll_nat (a := 9 * csSq) (k := 6) (by decide) (by omega)]
        congr 1; ring
      have hpc9' : s9.pc = pcAt (base + 16) := by simpa only [Nat.add_assoc] using hpc9
      have hs_val := initSearchLoop_valid hD0 hD_lt hcs_lt
      have hsrch := initSelect_search_spec (regions := regions) hslice hD0 hD_lt hcs_lt 25 1 0 s9 le_rfl rfl
        (fun h => absurd h (by omega)) hpc9'
        ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans (hx5_7.trans sext12_one)))
        ((hr9 .x28 (by decide)).trans (hx28_8.trans (show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide)))
        hx29_9 hx30_9 (hx31_9.trans sext12_zero)
      have h16_pow : (2 ^ (1 + 3) : Nat) = 16 := rfl
      rw [h16_pow] at hsrch
      rcases hres : initSearchLoop D_k csSq 25 1 16 0 with ⟨m, num, prevNum⟩
      rw [hres] at hs_val hsrch
      dsimp only at hs_val hsrch ⊢
      rcases hs_val with ⟨hm1, hm21, _, _, hnum_lt, hprev⟩
      obtain ⟨s10, r10, hpc10, hm10s, hx5_10, hx6_10, hx31_10, hpres10⟩ := hsrch
      have r10_all := (GuardedRunsLe.of_exact r9_pre).thenDo r10
      have hmem10 : s10.mem = s.mem := hm10s.trans hmem9
      have hkeep10 : ∀ r, InitSelectPreserved r → s10.getReg r = s.getReg r :=
        fun r hr => (hpres10 r hr).trans (hkeep9 r hr)
      rcases initSelect_disp_part1 hslice hcs_lt hm1 hm21 hnum_lt hpc10 hx5_10 hx6_10
          ((hkeep10 .x15 (by decide)).trans hx15) hx31_10 with
        ⟨hm_eq, sf, rf, hpcf, hmf, hx6f, hx7f, hpresf⟩ |
        ⟨hm_ne, h1152, sf, rf, hpcf, hmf, hx6f, hx7f, hpresf⟩ |
        ⟨hm_ne, h1152, s11, r11, hpc11, hm11s, hx5_11, hx6_11, hx31_11, hpres11⟩
      · simp only [hm_eq, ↓reduceIte]
        exact ⟨sf, (r10_all.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans hmem10,
          hx6f, hx7f, fun r hr => (hpresf r hr).trans (hkeep10 r hr)⟩
      · simp only [hm_ne, h1152, ↓reduceIte]
        exact ⟨sf, (r10_all.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans hmem10,
          hx6f, hx7f, fun r hr => (hpresf r hr).trans (hkeep10 r hr)⟩
      · have hnot1152 : ¬(num ≤ 1152 * csSq) := by omega
        simp only [hm_ne, hnot1152, ↓reduceIte]
        have r11_all := r10_all.thenDo (GuardedRunsLe.of_exact r11)
        have hmem11 : s11.mem = s.mem := hm11s.trans hmem10
        have hkeep11 : ∀ r, InitSelectPreserved r → s11.getReg r = s.getReg r :=
          fun r hr => (hpres11 r hr).trans (hkeep10 r hr)
        rcases initSelect_disp_part2 hslice hcs0 hcs_lt hm21 h1152 hnum_lt hpc11 hx5_11 hx6_11
            ((hkeep11 .x14 (by decide)).trans hx14) ((hkeep11 .x15 (by decide)).trans hx15) hx31_11 with
          ⟨h1536, sf, rf, hpcf, hmf, hx6f, hx7f, hpresf⟩ |
          ⟨h1536, s12, r12, hpc12, hm12s, hx5_12, hx6_12, hx31_12, hpres12⟩
        · simp only [h1536, ↓reduceIte]
          exact ⟨sf, (r11_all.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans hmem11,
            hx6f, hx7f, fun r hr => (hpresf r hr).trans (hkeep11 r hr)⟩
        · have hnot1536 : ¬(num < 1536 * csSq) := by omega
          simp only [hnot1536, ↓reduceIte]
          obtain ⟨_, hp_lt, hp_pos⟩ := hprev (by omega)
          have hkeep12 : ∀ r, InitSelectPreserved r → s12.getReg r = s.getReg r :=
            fun r hr => (hpres12 r hr).trans (hkeep11 r hr)
          obtain ⟨sf, rf, hpcf, hmf, hx6f, hx7f, hpresf⟩ :=
            initSelect_disp_part3 hslice hcs0 hcs_lt (by omega) hm21 hnum_lt hp_pos hp_lt
              hpc12 hx5_12 hx6_12 ((hkeep12 .x15 (by decide)).trans hx15) hx31_12
          refine ⟨sf, ((r11_all.thenDo (GuardedRunsLe.of_exact r12)).thenDo rf).mono (by omega) (by omega),
            hpcf, hmf.trans (hm12s.trans hmem11), ?_, ?_, fun r hr => (hpresf r hr).trans (hkeep12 r hr)⟩
          · split_ifs at hx6f ⊢ <;> exact hx6f
          · split_ifs at hx7f ⊢ <;> exact hx7f

end Compressor.Babai
