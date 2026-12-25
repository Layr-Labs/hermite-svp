import Submission.FPBkzLayout
import Submission.FPBkzEnumMath

/-!
# Certified RV64IM Fixed-Point Enumeration (`fpbkz_enum`, `1452..1766`)

Certifies the iterative depth-first enumeration over projected block `[pos, pos+m)`:
1. `enum_enter` (`1493..1622`): center computation, exact remainder/radius interval.
2. `enum_try_c` (`1623..1726`): fixed-point partial projected norm `rho[u]` and branching.
3. `enum_leaf`/`enum_next_c`/`enum_backtrack` (`1727..1766`): leaf recording and DFS traversal.
4. `run_fpbkz_enum` (`1452..1766`): Blichfeldt-optimality and weighted `θ₃` cycle bound.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.FPBkz

-- =====================================================================
-- 1. Memory Footprint Predicates for `fpbkz_enum`
-- =====================================================================

/-- Header slots written by `bi_div_u` (`sb+40`, `sb+160..207`). -/
def DivHdr (sb a : Nat) : Prop := a = sb + 40 ∨ InRange a (sb + 160) (sb + 208)

/-- Exact addresses modified when recording a new shortest leaf (`OFF_FOUND`, `best_c`, `R_cur`). -/
def RecordMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (a : Nat) : Prop :=
  a = bl.bkzBase + OFF_FOUND ∨
  InRange a (bl.bkzBase + OFF_BEST_C) (bl.bkzBase + OFF_BEST_C + 8 * BKZ_BETA) ∨
  InRange a bl.rCurAddr (bl.rCurAddr + 8 * FP_L_W)

/-- Addresses modified by the inner enumeration loops (excludes saved `ra`, `pos`, `m`). -/
def EnumLoopMod {regions : MemoryRegions} {k inL outL : Nat} 
    (bl : BkzLayout regions k inL outL) (a : Nat) : Prop :=
  InRange a bl.lay.tb (bl.lay.slot 20) ∨ MulsHdr bl.lay.sb a ∨ DivHdr bl.lay.sb a ∨
  InRange a (bl.bkzBase + OFF_FOUND) bl.bkzEnd

/-- Exact set of addresses modified by `fpbkz_enum`. -/
def EnumMod {regions : MemoryRegions} {k inL outL : Nat} 
    (bl : BkzLayout regions k inL outL) (a : Nat) : Prop :=
  EnumLoopMod bl a ∨ a = bl.bkzBase + OFF_RA_SUB ∨
  a = bl.bkzBase + OFF_POS ∨ a = bl.bkzBase + OFF_M

theorem enumLoopMod_subset_bkzMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat} (ha : EnumLoopMod bl a) : bl.BkzMod a := by
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hslot : bl.lay.slot 20 ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have hb_sb : bl.lay.bBase ≤ bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase; omega
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hend : bl.bkzEnd = bl.bkzBase + 8 * BKZ_EXTRA_WORDS := rfl
  have htb_slot : bl.lay.tb ≤ bl.lay.slot 20 := by unfold FPLayout.slot; omega
  rcases ha with h | h | h | h
  · simp only [InRange] at h; exact ⟨by omega, by rw [hend]; unfold BKZ_EXTRA_WORDS; omega⟩
  · simp only [MulsHdr, InRange] at h
    rcases h with rfl | rfl | h | rfl <;>
      exact ⟨by omega, by rw [hend]; unfold BKZ_EXTRA_WORDS; omega⟩
  · simp only [DivHdr, InRange] at h
    rcases h with rfl | h <;>
      exact ⟨by omega, by rw [hend]; unfold BKZ_EXTRA_WORDS; omega⟩
  · simp only [InRange] at h; exact ⟨by omega, h.2⟩

theorem enumMod_subset_bkzMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat} (ha : EnumMod bl a) : bl.BkzMod a := by
  rcases ha with h | rfl | rfl | rfl
  · exact enumLoopMod_subset_bkzMod bl h
  · exact bl.bkzRange_subset_bkzMod (by unfold OFF_RA_SUB; omega)
      (by unfold BkzLayout.bkzEnd OFF_RA_SUB BKZ_EXTRA_WORDS; omega)
  · exact bl.bkzRange_subset_bkzMod (by unfold OFF_POS; omega)
      (by unfold BkzLayout.bkzEnd OFF_POS BKZ_EXTRA_WORDS; omega)
  · exact bl.bkzRange_subset_bkzMod (by unfold OFF_M; omega)
      (by unfold BkzLayout.bkzEnd OFF_M BKZ_EXTRA_WORDS; omega)

/-- Coarse shape: every address touched by `fpbkz_enum` lies below `bBase` or above `bkzBase`. -/
theorem enumMod_lt_bBase_or_bkz {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat} (ha : EnumMod bl a) :
    a < bl.lay.bBase ∨ bl.bkzBase ≤ a := by
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hslot : bl.lay.slot 20 ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have htb_slot : bl.lay.tb ≤ bl.lay.slot 20 := by unfold FPLayout.slot; omega
  have hb_sb : bl.lay.bBase ≤ bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase; omega
  rcases ha with (h | h | h | h) | h | h | h
  · simp only [InRange] at h; left; omega
  · simp only [MulsHdr, InRange] at h
    rcases h with rfl | rfl | h | rfl <;> left <;> omega
  · simp only [DivHdr, InRange] at h
    rcases h with rfl | h <;> left <;> omega
  · simp only [InRange, OFF_FOUND] at h; right; omega
  · simp only [OFF_RA_SUB] at h; right; omega
  · simp only [OFF_POS] at h; right; omega
  · simp only [OFF_M] at h; right; omega

theorem enumMod_disjoint_hdr_run {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) :
    ¬EnumMod bl (bl.bkzBase + OFF_RA_RUN) ∧ ¬EnumMod bl (bl.bkzBase + OFF_TOUR) := by
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hslot : bl.lay.slot 20 ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have htb_slot : bl.lay.tb ≤ bl.lay.slot 20 := by unfold FPLayout.slot; omega
  have hb_sb : bl.lay.bBase ≤ bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase; omega
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hsb256 : bl.lay.sb + 256 ≤ bl.bkzBase := by
    rw [hbkz, bl.lay.sbEnd_eq]
    have h : 32 ≤ 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
        3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU := by omega
    omega
  constructor <;> intro h
  · rcases h with (h | h | h | h) | h | h | h
    · simp only [InRange] at h; omega
    · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
    · simp only [DivHdr, InRange] at h; rcases h with h | h <;> omega
    · simp only [InRange, OFF_FOUND, OFF_RA_RUN] at h; omega
    · simp only [OFF_RA_RUN, OFF_RA_SUB] at h; omega
    · simp only [OFF_RA_RUN, OFF_POS] at h; omega
    · simp only [OFF_RA_RUN, OFF_M] at h; omega
  · rcases h with (h | h | h | h) | h | h | h
    · simp only [InRange] at h; omega
    · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
    · simp only [DivHdr, InRange] at h; rcases h with h | h <;> omega
    · simp only [InRange, OFF_FOUND, OFF_TOUR] at h; omega
    · simp only [OFF_TOUR, OFF_RA_SUB] at h; omega
    · simp only [OFF_TOUR, OFF_POS] at h; omega
    · simp only [OFF_TOUR, OFF_M] at h; omega

theorem enumMod_disjoint_slot20 {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {w : Nat} (hw : w < FP_L_W) :
    ¬EnumMod bl (bl.lay.slot 20 + 8 * w) := by
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hslot : bl.lay.slot 20 ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have htb_slot : bl.lay.tb ≤ bl.lay.slot 20 := by unfold FPLayout.slot; omega
  have hb_sb : bl.lay.bBase ≤ bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase; omega
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hlt : bl.lay.slot 20 + 8 * w < bl.lay.bBase := by
    have h20 : bl.lay.slot 20 + 8 * FP_L_W ≤ bl.lay.bBase := by
      unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
    omega
  have hge : bl.lay.tb ≤ bl.lay.slot 20 + 8 * w := by
    unfold FPLayout.slot; omega
  intro h
  rcases h with (h | h | h | h) | h | h | h
  · simp only [InRange] at h; omega
  · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
  · simp only [DivHdr, InRange] at h; rcases h with h | h <;> omega
  · simp only [InRange] at h; omega
  · simp only [OFF_RA_SUB] at h; omega
  · simp only [OFF_POS] at h; omega
  · simp only [OFF_M] at h; omega

theorem enumMod_disjoint_sb104_120 {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) :
    ¬EnumMod bl (bl.lay.sb + 104) ∧ ¬EnumMod bl (bl.lay.sb + 120) := by
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hsb256 : bl.lay.sb + 256 ≤ bl.bkzBase := by
    rw [hbkz, bl.lay.sbEnd_eq]
    have h : 32 ≤ 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
        3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU := by omega
    omega
  constructor <;> intro h
  · rcases h with (h | h | h | h) | h | h | h
    · simp only [InRange] at h; omega
    · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
    · simp only [DivHdr, InRange] at h; rcases h with h | h <;> omega
    · simp only [InRange, OFF_FOUND] at h; omega
    · simp only [OFF_RA_SUB] at h; omega
    · simp only [OFF_POS] at h; omega
    · simp only [OFF_M] at h; omega
  · rcases h with (h | h | h | h) | h | h | h
    · simp only [InRange] at h; omega
    · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
    · simp only [DivHdr, InRange] at h; rcases h with h | h <;> omega
    · simp only [InRange, OFF_FOUND] at h; omega
    · simp only [OFF_RA_SUB] at h; omega
    · simp only [OFF_POS] at h; omega
    · simp only [OFF_M] at h; omega

-- =====================================================================
-- 2. Tiny Bitvec / Limb Helpers
-- =====================================================================

/-- `LUI 3` followed by `ADDI 3968` (sign-extended `-128`) yields `OFF_CENTER = 12160`. -/
theorem lui_3_addi_3968 :
    ((7 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64 +
      signExtend12 (1184 : BitVec 12) = BitVec.ofNat 64 OFF_CENTER := by
  unfold OFF_CENTER BKZ_BETA FP_L_W
  decide

/-- If the `2L`-limb signed product fits in signed `L` limbs, the low `L` limbs hold it exactly. -/
theorem getS_low_of_mul_s {s : State} {ptr L : Nat} (hL : 0 < L) {v : Int}
    (hv : getS s ptr (2 * L) = v)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ v) (hhi : v < 2 ^ (64 * L - 1)) :
    getS s ptr L = v := by
  have h := getS_trunc_eq (s := s) (s' := s) (dst := ptr) (src := ptr) (Ls := 2 * L) (Ld := L)
    hL (by omega) (fun _ _ => rfl) (by rw [hv]; exact hlo) (by rw [hv]; exact hhi)
  rw [hv] at h
  exact h

/-- Copying the upper `FP_L_W` limbs after word-aligned division by `2^FP_P` is exact for
nonnegative values that fit in signed `FP_L_W` limbs. -/
theorem getS_shift_P_copy {s : State} {ptr : Nat}
    (hlo : 0 ≤ getS s ptr (2 * FP_L_W))
    (hhi : getS s ptr (2 * FP_L_W) / (2 : Int) ^ FP_P < 2 ^ (64 * FP_L_W - 1)) :
    getS s (ptr + 8 * FP_P_WORDS) FP_L_W = getS s ptr (2 * FP_L_W) / (2 : Int) ^ FP_P := by
  have hfl := getS_floor_div_pow2_eq (s := s) (ptr := ptr) (P_words := FP_P_WORDS)
    (M := 2 * FP_L_W) (by decide)
  have hP : 64 * FP_P_WORDS = FP_P := rfl
  rw [hP] at hfl
  have hq_nn : 0 ≤ getS s ptr (2 * FP_L_W) / (2 : Int) ^ FP_P :=
    Int.ediv_nonneg hlo (by positivity)
  have hfitlo : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ getS s ptr (2 * FP_L_W) / (2 : Int) ^ FP_P := by
    have : (0 : Int) < 2 ^ (64 * FP_L_W - 1) := by positivity
    omega
  have htr := getS_trunc_eq (s := s) (s' := s) (dst := ptr + 8 * FP_P_WORDS)
    (src := ptr + 8 * FP_P_WORDS) (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := FP_L_W)
    (by decide) (by decide) (fun _ _ => rfl) (by rw [hfl]; exact hfitlo) (by rw [hfl]; exact hhi)
  rw [htr, hfl]

/-- Sign of the top limb is the sign of the full `FP_L_W`-limb signed integer. -/
theorem getS_neg_iff_top_slt {s : State} {ptr : Nat} :
    ((rdW s (ptr + 8 * (FP_L_W - 1))).slt 0#64) = decide (getS s ptr FP_L_W < 0) := by
  have h := top_word_slt_zero_iff (s := s) (pr := ptr) (L := FP_L_W - 1)
  rw [show FP_L_W - 1 + 1 = FP_L_W by decide] at h
  by_cases hneg : getS s ptr FP_L_W < 0
  · have hs : (rdW s (ptr + 8 * (FP_L_W - 1))).slt 0#64 = true := h.mpr hneg
    simp [hneg, hs]
  · have hs : (rdW s (ptr + 8 * (FP_L_W - 1))).slt 0#64 = false :=
      Bool.eq_false_of_not_eq_true (fun hs => hneg (h.mp hs))
    simp [hneg, hs]

-- =====================================================================
-- 3. `enum_rad_lp` (`1598..1601` → `1602`): smallest `rad ≥ 1` with `q < rad²`
-- =====================================================================

theorem enum_rad_lp_loop {regions : MemoryRegions} {q r_max : Nat}
    (hq : q < r_max ^ 2) (hr_max : r_max ^ 2 < 2 ^ 63) :
    ∀ (rem rad : Nat) (s : State),
      r_max - rad = rem → 1 ≤ rad → rad ≤ r_max →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_rad_lp) →
      s.getReg .x6 = BitVec.ofNat 64 q →
      s.getReg .x7 = BitVec.ofNat 64 rad →
      ∃ (rad' : Nat) (sf : State),
        GuardedRunsLe regions s sf (5 * rem + 2) (6 * rem + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_rad_done) ∧
        sf.mem = s.mem ∧
        sf.getReg .x7 = BitVec.ofNat 64 rad' ∧
        (∀ r, r ≠ .x7 → r ≠ .x29 → sf.getReg r = s.getReg r) ∧
        1 ≤ rad' ∧ rad' ≤ r_max ∧ q < rad' ^ 2 := by
  intro rem
  induction rem with
  | zero =>
    intro rad s hrem hrad1 hrad2 hpc hx6 hx7
    have hrad : rad = r_max := by omega
    subst rad
    obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_mul_nat_ex (regions := regions) (s := s)
      (idx := 1598) (rd := .x29) (rs1 := .x7) (rs2 := .x7) (a := r_max) (b := r_max)
      (by omega) hpc dec_1598 hx7 hx7 (by decide)
    have hlt : (BitVec.ofNat 64 q).slt (BitVec.ofNat 64 (r_max * r_max)) = true :=
      bv64_bge_false_of_lt (by nlinarith) (by nlinarith)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1599) (target := 1602) (by omega) hpc1 dec_1599
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr1 .x6 (by decide)).trans hx6, hx29_1, hlt, hpc1]
        simp only [ite_true]
        exact congrArg s1.setPC (pc_branch_fwd (idx := 1599) (off := 12)
          (target := 1602) (by decide) (by omega)))
    refine ⟨r_max, s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono
      (by omega) (by omega), hpc2, hm2.trans hm1, ?_, ?_, hrad1, le_rfl, hq⟩
    · rw [hr2 .x7, hr1 .x7 (by decide), hx7]
    · intro r _ hr29
      exact (hr2 r).trans ((hr1 r hr29))
  | succ rem ih =>
    intro rad s hrem hrad1 hrad2 hpc hx6 hx7
    have hrad_lt : rad < r_max := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_mul_nat_ex (regions := regions) (s := s)
      (idx := 1598) (rd := .x29) (rs1 := .x7) (rs2 := .x7) (a := rad) (b := rad)
      (by omega) hpc dec_1598 hx7 hx7 (by decide)
    have hx6_1 : s1.getReg .x6 = BitVec.ofNat 64 q := (hr1 .x6 (by decide)).trans hx6
    have hx7_1 : s1.getReg .x7 = BitVec.ofNat 64 rad := (hr1 .x7 (by decide)).trans hx7
    by_cases hltq : q < rad * rad
    · have hlt : (BitVec.ofNat 64 q).slt (BitVec.ofNat 64 (rad * rad)) = true :=
        bv64_bge_false_of_lt (by nlinarith) (by nlinarith)
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
        (idx := 1599) (target := 1602) (by omega) hpc1 dec_1599
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx6_1, hx29_1, hlt, hpc1]
          simp only [ite_true]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1599) (off := 12)
            (target := 1602) (by decide) (by omega)))
      refine ⟨rad, s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono
        (by omega) (by omega), hpc2, hm2.trans hm1, ?_, ?_, hrad1, by omega, by nlinarith⟩
      · rw [hr2 .x7, hx7_1]
      · intro r _ hr29
        exact (hr2 r).trans ((hr1 r hr29))
    · have hslt : (BitVec.ofNat 64 q).slt (BitVec.ofNat 64 (rad * rad)) = false :=
        bv64_bge_true_of_ge (by nlinarith) (by nlinarith)
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
        (idx := 1599) (target := 1600) (by omega) hpc1 dec_1599
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx6_1, hx29_1, hslt, hpc1]
          simp only [Bool.false_eq_true, ite_false]
          exact congrArg s1.setPC (pc_add4 1599))
      have hx7_2 : s2.getReg .x7 = BitVec.ofNat 64 rad := (hr2 .x7).trans hx7_1
      obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
        (idx := 1600) (rd := .x7) (rs1 := .x7) (a := rad) (off := 1) (imm := 1)
        (by omega) hpc2 dec_1600 hx7_2 (by decide) rfl (by decide)
      have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 q := (hr3 .x6 (by decide)).trans ((hr2 .x6).trans hx6_1)
      obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_j_ex (regions := regions) (s := s3)
        (idx := 1601) (target := lbl_enum_rad_lp) (off := 2097140)
        (by omega) hpc3 dec_1601
        (pc_jal_bwd (idx := 1601) (off := 2097140) (target := 1598)
          (by decide) (by decide) (by omega) (by omega))
      have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 (rad + 1) := (hr4 .x7).trans hx7_3
      have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 q := (hr4 .x6).trans hx6_3
      obtain ⟨rad', sf, hrun, hpcf, hmf, hx7f, hrf, h1, h2, h3⟩ :=
        ih (rad + 1) s4 (by omega) (by omega) (by omega) hpc4 hx6_4 hx7_4
      have hmem : sf.mem = s.mem := hmf.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
      refine ⟨rad', sf, ?_, hpcf, hmem, hx7f, ?_, by omega, h2, h3⟩
      · exact (GuardedRunsLe.of_exact (r1.thenDo (r2.thenDo (r3.thenDo r4)))).thenDo hrun |>.mono
          (by omega) (by omega)
      · intro r hr7 hr29
        exact (hrf r hr7 hr29).trans ((hr4 r).trans ((hr3 r hr7).trans
          ((hr2 r).trans ((hr1 r hr29)))))

-- =====================================================================
-- 4. `enum_nz_lp` (`1731..1736`): scan `c[0..m-1]` for the first nonzero
-- =====================================================================

theorem enum_nz_lp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {m : Nat} (hm : m ≤ BKZ_BETA)
    (cw : Nat → BitVec 64) :
    ∀ (rem t : Nat) (s : State),
      t + rem = m →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_nz_lp) →
      s.getReg .x5 = BitVec.ofNat 64 t →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x7 = BitVec.ofNat 64 (bl.cAddr t) →
      (∀ i, t ≤ i → i < m → rdW s (bl.cAddr i) = cw i) →
      ∃ (i : Nat) (sf : State),
        GuardedRunsLe regions s sf (6 * rem + 1) (6 * rem + 1) ∧
        t ≤ i ∧ i ≤ m ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * (if i < m then lbl_enum_record else lbl_enum_next_c)) ∧
        sf.mem = s.mem ∧
        sf.getReg .x5 = BitVec.ofNat 64 i ∧
        sf.getReg .x7 = BitVec.ofNat 64 (bl.cAddr i) ∧
        (∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x29 → sf.getReg r = s.getReg r) ∧
        (∀ j, t ≤ j → j < i → cw j = 0#64) ∧
        (i < m → cw i ≠ 0#64) := by
  have hm63 : m < 2 ^ 63 := by unfold BKZ_BETA at hm; omega
  intro rem
  induction rem with
  | zero =>
    intro t s htm hpc hx5 hx6 hx7 hmem
    have htm_eq : t = m := by omega
    subst t
    have hslt : (BitVec.ofNat 64 m).slt (BitVec.ofNat 64 m) = false :=
      bv64_bge_true_of_ge le_rfl hm63
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 1731) (target := lbl_enum_next_c) (by omega) hpc dec_1731
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5, hx6, hslt, hpc]
        exact congrArg s.setPC (pc_branch_fwd (idx := 1731) (off := 72)
          (target := 1749) (by decide) (by omega)))
    refine ⟨m, s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega),
      le_rfl, le_rfl, ?_, hm1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg (show ¬(m < m) from by omega)]; exact hpc1
    · rw [hr1 .x5, hx5]
    · rw [hr1 .x7, hx7]
    · intro r hr5 hr7 hr29
      exact hr1 r
    · intro j hj hji; omega
    · intro h; omega
  | succ rem ih =>
    intro t s htm hpc hx5 hx6 hx7 hmem
    have htm_lt : t < m := by omega
    have htm63 : t < 2 ^ 63 := by omega
    have hslt : (BitVec.ofNat 64 t).slt (BitVec.ofNat 64 m) = true :=
      bv64_bge_false_of_lt htm_lt hm63
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 1731) (target := 1732) (by omega) hpc dec_1731
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5, hx6, hslt, hpc, pc_add4]
        rfl)
    have hcw_t : rdW s1 (bl.cAddr t) = cw t := by
      rw [rdW_of_mem_eq hm1]; exact hmem t le_rfl htm_lt
    have hcw_ok : WordOk regions (bl.cAddr t) false := (bl.c_word_ok (by omega)).toRead
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1732) (rd := .x29) (rs1 := .x7) (off := 0) (addr := bl.cAddr t)
      (by omega) hpc1 dec_1732 (by rw [(hr1 .x7).trans hx7, sext12_zero, BitVec.add_zero])
      hcw_ok.1 hcw_ok.2.1 hcw_ok.2.2 (by decide)
    have hx29_val : s2.getReg .x29 = cw t := by rw [hx29_2, hcw_t]
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 t := (hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)
    have hx7_2 : s2.getReg .x7 = BitVec.ofNat 64 (bl.cAddr t) :=
      (hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)
    by_cases hz : cw t = 0#64
    · -- zero: continue at t+1
      have hbne : (cw t != 0#64) = false := by rw [hz]; decide
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
        (idx := 1733) (target := 1734) (by omega) hpc2 dec_1733
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx29_val, getReg_x0, hbne, hpc2, pc_add4]
          rfl)
      obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
        (idx := 1734) (rd := .x5) (rs1 := .x5) (a := t) (off := 1) (imm := 1)
        (by omega) hpc3 dec_1734 ((hr3 .x5).trans hx5_2) (by decide) rfl (by decide)
      have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 (bl.cAddr t) :=
        (hr4 .x7 (by decide)).trans ((hr3 .x7).trans hx7_2)
      obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_addi_nat_ex (regions := regions) (s := s4)
        (idx := 1735) (rd := .x7) (rs1 := .x7) (a := bl.cAddr t) (off := 8) (imm := 8)
        (by omega) hpc4 dec_1735 hx7_4 (by decide) rfl (by decide)
      have hcaddr : bl.cAddr t + 8 = bl.cAddr (t + 1) := by unfold BkzLayout.cAddr; ring
      have hx7_5' : s5.getReg .x7 = BitVec.ofNat 64 (bl.cAddr (t + 1)) := by rw [hx7_5, hcaddr]
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (regions := regions) (s := s5)
        (idx := 1736) (target := lbl_enum_nz_lp) (off := 2097132)
        (by omega) hpc5 dec_1736
        (pc_jal_bwd (idx := 1736) (off := 2097132) (target := 1731)
          (by decide) (by decide) (by omega) (by omega))
      have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 (t + 1) :=
        (hr6 .x5).trans ((hr5 .x5 (by decide)).trans hx5_4)
      have hx7_6 : s6.getReg .x7 = BitVec.ofNat 64 (bl.cAddr (t + 1)) := (hr6 .x7).trans hx7_5'
      have hx6_6 : s6.getReg .x6 = BitVec.ofNat 64 m :=
        (hr6 .x6).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans
          ((hr3 .x6).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))))
      have hmem6 : ∀ i, t + 1 ≤ i → i < m → rdW s6 (bl.cAddr i) = cw i := by
        have hmem6' : s6.mem = s.mem :=
          hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
        intro i hi him
        rw [rdW_of_mem_eq hmem6']
        exact hmem i (by omega) him
      obtain ⟨i, sf, hrun, hti, him, hpcf, hmf, hx5f, hx7f, hrf, hz_i, hnz_i⟩ :=
        ih (t + 1) s6 (by omega) hpc6 hx5_6 hx6_6 hx7_6 hmem6
      have hmemf : sf.mem = s.mem := hmf.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
      refine ⟨i, sf, ?_, by omega, him, hpcf, hmemf, hx5f, hx7f, ?_, ?_, hnz_i⟩
      · exact (GuardedRunsLe.of_exact (r1.thenDo (r2.thenDo (r3.thenDo (r4.thenDo (r5.thenDo r6)))))).thenDo
          hrun |>.mono (by omega) (by omega)
      · intro r hr5x hr7x hr29x
        exact (hrf r hr5x hr7x hr29x).trans ((hr6 r).trans ((hr5 r hr7x).trans
          ((hr4 r hr5x).trans ((hr3 r).trans ((hr2 r hr29x).trans ((hr1 r)))))))
      · intro j htj hji
        by_cases hj : j = t
        · subst hj; exact hz
        · exact hz_i j (by omega) hji
    · -- nonzero: exit to enum_record
      have hbne : (cw t != 0#64) = true := by
        have hne : cw t ≠ 0#64 := hz
        simpa [bne_iff_ne] using hne
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
        (idx := 1733) (target := lbl_enum_record) (by omega) hpc2 dec_1733
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx29_val, getReg_x0, hbne, hpc2]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 1733) (off := 16)
            (target := 1737) (by decide) (by omega)))
      refine ⟨t, s3, (GuardedRunsLe.of_exact (r1.thenDo (r2.thenDo r3))).mono (by omega) (by omega),
        le_rfl, by omega, ?_, hm3.trans (hm2.trans hm1), ?_, ?_, ?_, ?_, ?_⟩
      · rw [if_pos htm_lt]; exact hpc3
      · rw [hr3 .x5, hx5_2]
      · rw [hr3 .x7, hx7_2]
      · intro r hr5 hr7 hr29
        exact (hr3 r).trans ((hr2 r hr29).trans (hr1 r))
      · intro j hj hji; omega
      · intro _; exact hz

-- =====================================================================
-- 5. `enum_record` (`1737..1748`): found := 1, best_c := c, R_cur := rho[0]
-- =====================================================================

private theorem not_isSReg_x1_e : ¬ IsSReg .x1 := by simp [IsSReg]
private theorem not_isSReg_x5_e : ¬ IsSReg .x5 := by simp [IsSReg]
private theorem not_isSReg_x10_e : ¬ IsSReg .x10 := by simp [IsSReg]
private theorem not_isSReg_x11_e : ¬ IsSReg .x11 := by simp [IsSReg]
private theorem not_isSReg_x12_e : ¬ IsSReg .x12 := by simp [IsSReg]
private theorem not_isSReg_x28_e : ¬ IsSReg .x28 := by simp [IsSReg]
private theorem not_isSReg_x29_e : ¬ IsSReg .x29 := by simp [IsSReg]
private theorem not_isSReg_x30_e : ¬ IsSReg .x30 := by simp [IsSReg]
private theorem not_isSReg_x31_e : ¬ IsSReg .x31 := by simp [IsSReg]

private theorem fpRegs_of_ne_e {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State} {rd : Reg}
    (h : ∀ r, r ≠ rd → s'.getReg r = s.getReg r) (hns : ¬ IsSReg rd) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hrs => h r (fun heq => hns (heq ▸ hrs))) hr

private theorem fpRegs_of_get_bkz_base_e {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hrs => h r
    (fun heq => not_isSReg_x28_e (heq ▸ hrs))
    (fun heq => not_isSReg_x30_e (heq ▸ hrs))
    (fun heq => not_isSReg_x31_e (heq ▸ hrs))) hr

private theorem enumLoopMod_of_bkz_range {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat}
    (h1 : bl.bkzBase + OFF_FOUND ≤ a) (h2 : a < bl.bkzEnd) : EnumLoopMod bl a :=
  Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

private theorem enum_record_step {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {m : Nat} (hm : m ≤ BKZ_BETA)
    (cw : Nat → BitVec 64) (rhow : Nat → BitVec 64)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1737))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 bl.bkzBase)
    (hregs : FPRegs bl.lay s)
    (hm_mem : rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m)
    (hc_mem : ∀ i, i < m → rdW s (bl.cAddr i) = cw i)
    (hrho_mem : ∀ j, j < FP_L_W → rdW s (bl.rhoAddr 0 + 8 * j) = rhow j) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 1200 1200 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_next_c) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (RecordMod bl) ∧
      rdW sf (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 1 ∧
      (∀ i, i < m → rdW sf (bl.bestCAddr i) = cw i) ∧
      (∀ j, j < FP_L_W → rdW sf (bl.rCurAddr + 8 * j) = rhow j) ∧
      (∀ i, i < m → rdW sf (bl.cAddr i) = cw i) ∧
      (∀ j, j < FP_L_W → rdW sf (bl.rhoAddr 0 + 8 * j) = rhow j) := by
  have hk1 := bl.lay.hk1
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hfound_w := bl.hdr_word_ok (w := 5) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  -- 1737: x5 := 1
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_addi_nat_ex (regions := regions) (s := s)
    (idx := 1737) (rd := .x5) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc dec_1737 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs1 := fpRegs_of_ne_e hr1 not_isSReg_x5_e hregs
  have hx28_1 : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr1 .x28 (by decide)).trans hx28
  -- 1738: found := 1
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1738) (addr := bl.bkzBase + OFF_FOUND) (by omega) hpc1 dec_1738
    (by rw [hx28_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hfound_w.1 hfound_w.2.1 hfound_w.2.2
  have hregs2 : FPRegs bl.lay s2 := FPRegs.of_sregs (fun r _ => hr2 r) hregs1
  have hwr2_val : rdW s2 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 1 := by
    rw [hwr2, hx5_1]
  have hmem2 : MemExcept s s2 (RecordMod bl) := by
    have h1 := MemExcept.of_mem_eq hm1 (RecordMod bl)
    have h2 : MemExcept s1 s2 (RecordMod bl) := by
      intro a ha hnot
      apply hfr2 a ha
      intro heq
      apply hnot
      exact Or.inl heq
    exact h1.trans h2
  -- 1739: x10 := bkzBase + OFF_BEST_C
  obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
    (idx := 1739) (rd := .x10) (rs1 := .x28) (a := bl.bkzBase) (off := 416) (imm := 416)
    (by omega) hpc2 dec_1739 ((hr2 .x28).trans hx28_1) (by decide) rfl (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 not_isSReg_x10_e hregs2
  -- 1740: x11 := bkzBase + OFF_C
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
    (idx := 1740) (rd := .x11) (rs1 := .x28) (a := bl.bkzBase) (off := 128) (imm := 128)
    (by omega) hpc3 dec_1740 ((hr3 .x28 (by decide)).trans ((hr2 .x28).trans hx28_1))
    (by decide) rfl (by decide)
  have hregs4 := fpRegs_of_ne_e hr4 not_isSReg_x11_e hregs3
  -- 1741: x12 := m
  obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 1741) (addr := bl.bkzBase + OFF_M) (by omega) hpc4 dec_1741
    (by rw [(hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28).trans hx28_1)),
            show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
  have hregs5 := fpRegs_of_ne_e hr5 not_isSReg_x12_e hregs4
  have hm_s5 : rdW s5 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [rdW_of_mem_eq (hm5.trans (hm4.trans hm3)),
        hfr2 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega)
          (by unfold OFF_M OFF_FOUND; omega),
        rdW_of_mem_eq hm1]
    exact hm_mem
  have hx12_val : s5.getReg .x12 = BitVec.ofNat 64 m := by
    rw [hx12_5, ← rdW_of_mem_eq hm5, hm_s5]
  have hx10_5 : s5.getReg .x10 = BitVec.ofNat 64 (bl.bkzBase + 416) :=
    (hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans hx10_3)
  have hx11_5 : s5.getReg .x11 = BitVec.ofNat 64 (bl.bkzBase + 128) :=
    (hr5 .x11 (by decide)).trans hx11_4
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
      ((hr3 .x28 (by decide)).trans ((hr2 .x28).trans hx28_1)))
  have hc_s5 : ∀ i, i < m → rdW s5 (bl.cAddr i) = cw i := by
    intro i hi
    have hbound : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
    have hne : bl.cAddr i ≠ bl.bkzBase + OFF_FOUND := by
      unfold BkzLayout.cAddr OFF_C OFF_FOUND BKZ_BETA at *
      omega
    rw [rdW_of_mem_eq (hm5.trans (hm4.trans hm3)),
        hfr2 _ (by
          unfold BkzLayout.cAddr OFF_C BKZ_EXTRA_WORDS at *
          unfold BKZ_BETA at hm
          omega) (by simpa using hne),
        rdW_of_mem_eq hm1]
    exact hc_mem i hi
  have hrho_s5 : ∀ j, j < FP_L_W → rdW s5 (bl.rhoAddr 0 + 8 * j) = rhow j := by
    intro j hj
    have hbound : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
    have hne : bl.rhoAddr 0 + 8 * j ≠ bl.bkzBase + OFF_FOUND := by
      unfold BkzLayout.rhoAddr OFF_RHO OFF_FOUND
      omega
    rw [rdW_of_mem_eq (hm5.trans (hm4.trans hm3)),
        hfr2 _ (by
          unfold BkzLayout.rhoAddr OFF_RHO BKZ_EXTRA_WORDS FP_L_W at *
          omega) (by simpa using hne),
        rdW_of_mem_eq hm1]
    exact hrho_mem j hj
  -- 1742: JAL bi_copy (best_c := c)
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (s := s5)
    (idx := 1742) (target := lbl_bi_copy) (rd := .x1) (by omega) hpc5 dec_1742
    (pc_jal_bwd (idx := 1742) (off := 2090580) (target := 99)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 not_isSReg_x1_e hregs5
  have hdst_best : bl.bkzBase + 416 = bl.bkzBase + OFF_BEST_C := by unfold OFF_BEST_C; rfl
  have hsrc_c : bl.bkzBase + 128 = bl.bkzBase + OFF_C := by unfold OFF_C; rfl
  obtain ⟨s7, r7, hpc7, hr7, hmem7, hcp7⟩ := run_bi_copy_words (regions := regions) (s := s6)
    (dst := bl.bkzBase + OFF_BEST_C) (src := bl.bkzBase + OFF_C) (L := m) (ret := 1743)
    (bl.bestC_buf_ok hm) (bl.c_buf_ok hm).toRead
    (Or.inr (Or.inr (by unfold OFF_C OFF_BEST_C BKZ_BETA at *; omega)))
    (by unfold BKZ_BETA at hm; omega) (by omega) hpc6 hx1_6
    (by rw [hr6 .x10 (by decide), hx10_5, hdst_best])
    (by rw [hr6 .x11 (by decide), hx11_5, hsrc_c])
    ((hr6 .x12 (by decide)).trans hx12_val)
  have hregs7 := FPRegs.of_leaf hr7 hregs6
  have hmem7' : MemExcept s6 s7 (RecordMod bl) := by
    apply MemExcept.of_memOnlyIn hmem7
    intro a ha1 ha2
    exact Or.inr (Or.inl ⟨ha1, by unfold BKZ_BETA at hm ⊢; omega⟩)
  have hbest_s7 : ∀ i, i < m → rdW s7 (bl.bestCAddr i) = cw i := by
    intro i hi
    have hci : rdW s6 (bl.cAddr i) = cw i := by
      exact (rdW_of_mem_eq hm6 (bl.cAddr i)).trans (hc_s5 i hi)
    have hcp := hcp7 i hi
    have h1 : bl.bkzBase + OFF_BEST_C + 8 * i = bl.bestCAddr i := by
      unfold BkzLayout.bestCAddr; rfl
    have h2 : bl.bkzBase + OFF_C + 8 * i = bl.cAddr i := by
      unfold BkzLayout.cAddr; rfl
    rw [h1, h2] at hcp
    rw [hcp]; exact hci
  have hc_s7 : ∀ i, i < m → rdW s7 (bl.cAddr i) = cw i := by
    intro i hi
    have hbound : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
    rw [hmem7.rdW_eq (by
        unfold BkzLayout.cAddr OFF_C BKZ_EXTRA_WORDS at *
        unfold BKZ_BETA at hm
        omega)
      (Or.inl (by
        unfold BkzLayout.cAddr OFF_C OFF_BEST_C BKZ_BETA at *
        omega))]
    rw [rdW_of_mem_eq hm6]
    exact hc_s5 i hi
  have hrho_s7 : ∀ j, j < FP_L_W → rdW s7 (bl.rhoAddr 0 + 8 * j) = rhow j := by
    intro j hj
    have hbound : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
    rw [hmem7.rdW_eq (by
        unfold BkzLayout.rhoAddr OFF_RHO BKZ_EXTRA_WORDS FP_L_W at *
        omega)
      (Or.inr (by
        unfold BkzLayout.rhoAddr OFF_RHO OFF_BEST_C BKZ_BETA at *
        omega))]
    rw [rdW_of_mem_eq hm6]
    exact hrho_s5 j hj
  -- 1743: get_bkz_base
  obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := call_get_bkz_base bl.lay hk1 (idx := 1743)
    (by omega) hpc7 dec_1743
    (pc_jal_bwd (idx := 1743) (off := 2095960) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs7
  have hregs8 := fpRegs_of_get_bkz_base_e hr8 hregs7
  have hx28_8' : s8.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by
    rw [hx28_8]; rfl
  -- 1744: x10 := rCurAddr
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_addi_nat_ex (regions := regions) (s := s8)
    (idx := 1744) (rd := .x10) (rs1 := .x28) (a := bl.bkzBase) (off := 1280) (imm := 1280)
    (by omega) hpc8 dec_1744 hx28_8' (by decide) rfl (by decide)
  have hregs9 := fpRegs_of_ne_e hr9 not_isSReg_x10_e hregs8
  -- 1745: x5 := 1688
  obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_addi_nat_ex (regions := regions) (s := s9)
    (idx := 1745) (rd := .x5) (rs1 := .x0) (a := 0) (off := 2032) (imm := 2032)
    (by omega) hpc9 dec_1745 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs10 := fpRegs_of_ne_e hr10 not_isSReg_x5_e hregs9
  -- 1746: x11 := rhoAddr 0
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (regions := regions) (s := s10)
    (idx := 1746) (rd := .x11) (rs1 := .x28) (rs2 := .x5) (a := bl.bkzBase) (b := 2032)
    (by omega) hpc10 dec_1746 ((hr10 .x28 (by decide)).trans ((hr9 .x28 (by decide)).trans hx28_8')) hx5_10 (by decide)
  have hregs11 := fpRegs_of_ne_e hr11 not_isSReg_x11_e hregs10
  -- 1747: x12 := FP_L_W
  obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11)
    (idx := 1747) (rd := .x12) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc11 dec_1747 hregs11.hx9 (by decide) rfl (by decide)
  have hregs12 := fpRegs_of_ne_e hr12 not_isSReg_x12_e hregs11
  have hx12_12' : s12.getReg .x12 = BitVec.ofNat 64 FP_L_W := by
    rw [hx12_12]; simp
  -- 1748: JAL bi_copy (R_cur := rho[0])
  obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (s := s12)
    (idx := 1748) (target := lbl_bi_copy) (rd := .x1) (by omega) hpc12 dec_1748
    (pc_jal_bwd (idx := 1748) (off := 2090556) (target := 99)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs13 := fpRegs_of_ne_e hr13 not_isSReg_x1_e hregs12
  have hx10_13 : s13.getReg .x10 = BitVec.ofNat 64 bl.rCurAddr := by
    rw [(hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans hx10_9)))]
    unfold BkzLayout.rCurAddr OFF_R_CUR; rfl
  have hx11_13 : s13.getReg .x11 = BitVec.ofNat 64 (bl.rhoAddr 0) := by
    rw [(hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)]
    unfold BkzLayout.rhoAddr; rfl
  obtain ⟨s14, r14, hpc14, hr14, hmem14, hcp14⟩ := run_bi_copy_words (regions := regions) (s := s13)
    (dst := bl.rCurAddr) (src := bl.rhoAddr 0) (L := FP_L_W) (ret := 1749)
    bl.rCur_ok (bl.rho_ok (u := 0) (by decide)).toRead
    (Or.inr (Or.inl (by unfold BkzLayout.rCurAddr BkzLayout.rhoAddr OFF_R_CUR OFF_RHO FP_L_W; omega)))
    (by decide) (by omega) hpc13 hx1_13 hx10_13 hx11_13
    ((hr13 .x12 (by decide)).trans hx12_12')
  have hregs14 := FPRegs.of_leaf hr14 hregs13
  have hmem14' : MemExcept s13 s14 (RecordMod bl) :=
    MemExcept.of_memOnlyIn hmem14 (fun _ ha1 ha2 => Or.inr (Or.inr ⟨ha1, ha2⟩))
  -- Assemble final state
  have hmem_all : MemExcept s s14 (RecordMod bl) := by
    have h1 : MemExcept s s6 (RecordMod bl) := by
      have heq : s6.mem = s2.mem := hm6.trans (hm5.trans (hm4.trans hm3))
      exact hmem2.trans (MemExcept.of_mem_eq heq _)
    have h2 : MemExcept s7 s8 (RecordMod bl) := MemExcept.of_mem_eq hm8 _
    have h3 : MemExcept s8 s13 (RecordMod bl) := by
      have heq : s13.mem = s8.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))
      exact MemExcept.of_mem_eq heq _
    exact h1.trans (hmem7'.trans (h2.trans (h3.trans hmem14')))
  have hR_s14 : ∀ j, j < FP_L_W → rdW s14 (bl.rCurAddr + 8 * j) = rhow j := by
    intro j hj
    have hcp := hcp14 j hj
    have hrho13 : rdW s13 (bl.rhoAddr 0 + 8 * j) = rhow j := by
      rw [rdW_of_mem_eq (show s13.mem = s7.mem from hm13.trans (hm12.trans (hm11.trans
        (hm10.trans (hm9.trans hm8)))))]
      exact hrho_s7 j hj
    rw [hcp]; exact hrho13
  have hbest_s14 : ∀ i, i < m → rdW s14 (bl.bestCAddr i) = cw i := by
    intro i hi
    have hbound : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
    rw [hmem14.rdW_eq (by
        unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_EXTRA_WORDS at *
        unfold BKZ_BETA at hm
        omega)
      (Or.inl (by
        unfold BkzLayout.bestCAddr BkzLayout.rCurAddr OFF_BEST_C OFF_R_CUR BKZ_BETA at *
        omega))]
    rw [rdW_of_mem_eq (show s13.mem = s7.mem from hm13.trans (hm12.trans (hm11.trans
      (hm10.trans (hm9.trans hm8)))))]
    exact hbest_s7 i hi
  have hc_s14 : ∀ i, i < m → rdW s14 (bl.cAddr i) = cw i := by
    intro i hi
    have hbound : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
    have hmem14c : rdW s14 (bl.cAddr i) = rdW s13 (bl.cAddr i) := by
      apply hmem14.rdW_eq (by
          unfold BkzLayout.cAddr OFF_C BKZ_EXTRA_WORDS at *
          unfold BKZ_BETA at hm
          omega)
        (Or.inl (by
          unfold BkzLayout.cAddr BkzLayout.rCurAddr OFF_C OFF_R_CUR BKZ_BETA at *
          omega))
    rw [hmem14c, rdW_of_mem_eq (show s13.mem = s7.mem from hm13.trans (hm12.trans
      (hm11.trans (hm10.trans (hm9.trans hm8)))))]
    exact hc_s7 i hi
  have hrho_s14 : ∀ j, j < FP_L_W → rdW s14 (bl.rhoAddr 0 + 8 * j) = rhow j := by
    intro j hj
    have hbound : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
    have hmem14r : rdW s14 (bl.rhoAddr 0 + 8 * j) = rdW s13 (bl.rhoAddr 0 + 8 * j) := by
      apply hmem14.rdW_eq (by
          unfold BkzLayout.rhoAddr OFF_RHO BKZ_EXTRA_WORDS FP_L_W at *
          omega)
        (Or.inr (by
          unfold BkzLayout.rCurAddr BkzLayout.rhoAddr OFF_R_CUR OFF_RHO FP_L_W
          omega))
    rw [hmem14r, rdW_of_mem_eq (show s13.mem = s7.mem from hm13.trans (hm12.trans
      (hm11.trans (hm10.trans (hm9.trans hm8)))))]
    exact hrho_s7 j hj
  have hfound_s14 : rdW s14 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 1 := by
    have h1 : rdW s14 (bl.bkzBase + OFF_FOUND) = rdW s13 (bl.bkzBase + OFF_FOUND) := by
      apply hmem14.rdW_eq (by unfold OFF_FOUND BKZ_EXTRA_WORDS at *; omega)
        (Or.inl (by unfold BkzLayout.rCurAddr OFF_R_CUR OFF_FOUND; omega))
    have h2 : rdW s13 (bl.bkzBase + OFF_FOUND) = rdW s7 (bl.bkzBase + OFF_FOUND) := by
      rw [rdW_of_mem_eq (show s13.mem = s7.mem from hm13.trans (hm12.trans
        (hm11.trans (hm10.trans (hm9.trans hm8)))))]
    have h3 : rdW s7 (bl.bkzBase + OFF_FOUND) = rdW s2 (bl.bkzBase + OFF_FOUND) := by
      rw [hmem7.rdW_eq (by unfold OFF_FOUND BKZ_EXTRA_WORDS at *; omega)
        (Or.inl (by unfold OFF_BEST_C OFF_FOUND BKZ_BETA at *; omega)),
        rdW_of_mem_eq (show s6.mem = s2.mem from hm6.trans (hm5.trans (hm4.trans hm3)))]
    rw [h1, h2, h3]
    exact hwr2_val
  have hrun : GuardedRunsLe regions s s14 _ _ :=
    ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)
      |>.thenDo (GuardedRunsLe.of_exact r4)
      |>.thenDo (GuardedRunsLe.of_exact r5)
      |>.thenDo (GuardedRunsLe.of_exact r6)
      |>.thenDo r7
      |>.thenDo r8
      |>.thenDo (GuardedRunsLe.of_exact r9)
      |>.thenDo (GuardedRunsLe.of_exact r10)
      |>.thenDo (GuardedRunsLe.of_exact r11)
      |>.thenDo (GuardedRunsLe.of_exact r12)
      |>.thenDo (GuardedRunsLe.of_exact r13)
      |>.thenDo r14
  exact ⟨s14, hrun.mono (by unfold FP_L_W BKZ_BETA at *; omega)
    (by unfold FP_L_W BKZ_BETA at *; omega),
    hpc14, hregs14, hmem_all, hfound_s14, hbest_s14, hR_s14, hc_s14, hrho_s14⟩

-- =====================================================================
-- 6. `enum_leaf` (`1727..1748`): skip recording or record the new minimum
-- =====================================================================

private theorem enum_leaf_nonneg {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {m found : Nat}
    (cmp : Int) (hcmp : 0 ≤ cmp) (hcmp_hi : cmp < 2 ^ 63)
    (cw bw rcw rhow : Nat → BitVec 64)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_leaf))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 bl.bkzBase)
    (hx10 : s.getReg .x10 = BitVec.ofInt 64 cmp)
    (hregs : FPRegs bl.lay s)
    (hm_mem : rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m)
    (hfound_mem : rdW s (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 found)
    (hc_mem : ∀ i, i < m → rdW s (bl.cAddr i) = cw i)
    (hbest_mem : ∀ i, i < m → rdW s (bl.bestCAddr i) = bw i)
    (hR_mem : ∀ j, j < FP_L_W → rdW s (bl.rCurAddr + 8 * j) = rcw j)
    (hrho_mem : ∀ j, j < FP_L_W → rdW s (bl.rhoAddr 0 + 8 * j) = rhow j) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 1 1 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_next_c) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (RecordMod bl) ∧
      rdW sf (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 found ∧
      (∀ i, i < m → rdW sf (bl.bestCAddr i) = bw i) ∧
      (∀ j, j < FP_L_W → rdW sf (bl.rCurAddr + 8 * j) = rcw j) ∧
      (∀ i, i < m → rdW sf (bl.cAddr i) = cw i) ∧
      (∀ j, j < FP_L_W → rdW sf (bl.rhoAddr 0 + 8 * j) = rhow j) := by
  have hslt : (BitVec.ofInt 64 cmp).slt 0#64 = false := by
    have h := bv64_slt_ofInt (x := cmp) (y := 0) (by omega) hcmp_hi
      (by decide) (by decide)
    rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, h]
    simp [show ¬(cmp < 0) from by omega]
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
    (idx := 1727) (target := lbl_enum_next_c) (by omega) hpc dec_1727
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by
      dsimp only [execInstrBr]
      rw [hx10, getReg_x0, hslt, hpc]
      exact congrArg s.setPC (pc_branch_fwd (idx := 1727) (off := 88)
        (target := 1749) (by decide) (by omega)))
  have hmem : MemExcept s s1 (RecordMod bl) := MemExcept.of_mem_eq hm1 _
  have hregs1 : FPRegs bl.lay s1 := FPRegs.of_sregs (fun r _ => hr1 r) hregs
  refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1, hregs1, hmem,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [rdW_of_mem_eq hm1]; exact hfound_mem
  · intro i hi; rw [rdW_of_mem_eq hm1]; exact hbest_mem i hi
  · intro j hj; rw [rdW_of_mem_eq hm1]; exact hR_mem j hj
  · intro i hi; rw [rdW_of_mem_eq hm1]; exact hc_mem i hi
  · intro j hj; rw [rdW_of_mem_eq hm1]; exact hrho_mem j hj

private theorem enum_leaf_neg {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {m found : Nat} (hm : m ≤ BKZ_BETA)
    (cmp : Int) (hcmp : cmp < 0) (hcmp_lo : -(2 ^ 63 : Int) ≤ cmp)
    (cw bw rcw rhow : Nat → BitVec 64)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_leaf))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 bl.bkzBase)
    (hx10 : s.getReg .x10 = BitVec.ofInt 64 cmp)
    (hregs : FPRegs bl.lay s)
    (hm_mem : rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m)
    (hfound_mem : rdW s (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 found)
    (hc_mem : ∀ i, i < m → rdW s (bl.cAddr i) = cw i)
    (hbest_mem : ∀ i, i < m → rdW s (bl.bestCAddr i) = bw i)
    (hR_mem : ∀ j, j < FP_L_W → rdW s (bl.rCurAddr + 8 * j) = rcw j)
    (hrho_mem : ∀ j, j < FP_L_W → rdW s (bl.rhoAddr 0 + 8 * j) = rhow j) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 2000 2000 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_next_c) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (RecordMod bl) ∧
      ((rdW sf (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 found ∧
        (∀ i, i < m → rdW sf (bl.bestCAddr i) = bw i) ∧
        (∀ j, j < FP_L_W → rdW sf (bl.rCurAddr + 8 * j) = rcw j) ∧
        (∀ i, i < m → cw i = 0#64)) ∨
       (rdW sf (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 1 ∧
        (∀ i, i < m → rdW sf (bl.bestCAddr i) = cw i) ∧
        (∀ j, j < FP_L_W → rdW sf (bl.rCurAddr + 8 * j) = rhow j) ∧
        (∃ i, i < m ∧ cw i ≠ 0#64))) ∧
      (∀ i, i < m → rdW sf (bl.cAddr i) = cw i) ∧
      (∀ j, j < FP_L_W → rdW sf (bl.rhoAddr 0 + 8 * j) = rhow j) := by
  have hslt : (BitVec.ofInt 64 cmp).slt 0#64 = true := by
    have h := bv64_slt_ofInt (x := cmp) (y := 0) hcmp_lo (by omega)
      (by decide) (by decide)
    rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, h]
    simp [hcmp]
  -- 1727: BGE not taken (cmp < 0)
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
    (idx := 1727) (target := 1728) (by omega) hpc dec_1727
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by
      dsimp only [execInstrBr]
      rw [hx10, getReg_x0, hslt, hpc, pc_add4]
      rfl)
  have hregs1 : FPRegs bl.lay s1 := FPRegs.of_sregs (fun r _ => hr1 r) hregs
  have hx28_1 : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := (hr1 .x28).trans hx28
  have hmw := bl.hdr_word_ok (w := 4) (by decide)
  -- 1728: x6 := m
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1728) (addr := bl.bkzBase + OFF_M) (by omega) hpc1 dec_1728
    (by rw [hx28_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hmw.toRead.1 hmw.toRead.2.1 hmw.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  have hm_s2 : rdW s2 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [rdW_of_mem_eq (hm2.trans hm1)]; exact hm_mem
  have hm_s1 : rdW s1 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [← rdW_of_mem_eq hm2]; exact hm_s2
  have hx6_val : s2.getReg .x6 = BitVec.ofNat 64 m := by rw [hx6_2, hm_s1]
  -- 1729: x5 := 0
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
    (idx := 1729) (rd := .x5) (rs1 := .x0) (a := 0) (off := 0) (imm := 0)
    (by omega) hpc2 dec_1729 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 not_isSReg_x5_e hregs2
  have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)
  -- 1730: x7 := cAddr 0
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
    (idx := 1730) (rd := .x7) (rs1 := .x28) (a := bl.bkzBase) (off := 128) (imm := 128)
    (by omega) hpc3 dec_1730 hx28_3 (by decide) rfl (by decide)
  have hregs4 := fpRegs_of_ne_e hr4 (by simp [IsSReg]) hregs3
  have hx7_c0 : s4.getReg .x7 = BitVec.ofNat 64 (bl.cAddr 0) := by
    rw [hx7_4]; unfold BkzLayout.cAddr; rfl
  have hmem4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hc_s4 : ∀ i, 0 ≤ i → i < m → rdW s4 (bl.cAddr i) = cw i := by
    intro i _ hi
    rw [rdW_of_mem_eq hmem4]
    exact hc_mem i hi
  have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 0 :=
    (hr4 .x5 (by decide)).trans hx5_3
  have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 m :=
    (hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_val)
  -- nonzero scan
  obtain ⟨i, sf, hrun, hi0, him, hpcf, hmf, hx5f, hx7f, hrf, hz, hnz⟩ :=
    enum_nz_lp_loop bl hm cw m 0 s4 (by omega) hpc4 hx5_4 hx6_4 hx7_c0 hc_s4
  have hmemf : sf.mem = s.mem := hmf.trans hmem4
  have hregs_f : FPRegs bl.lay sf := by
    apply FPRegs.of_sregs _ hregs4
    intro r hrs
    exact hrf r (by rcases hrs with h|h|h|h|h|h|h|h|h|h|h|h <;> simp_all [IsSReg])
      (by rcases hrs with h|h|h|h|h|h|h|h|h|h|h|h <;> simp_all [IsSReg])
      (by rcases hrs with h|h|h|h|h|h|h|h|h|h|h|h <;> simp_all [IsSReg])
  have hc_sf : ∀ j, j < m → rdW sf (bl.cAddr j) = cw j := by
    intro j hj
    rw [rdW_of_mem_eq hmemf]
    exact hc_mem j hj
  have hm_sf : rdW sf (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [rdW_of_mem_eq hmemf]; exact hm_mem
  have hrho_sf : ∀ j, j < FP_L_W → rdW sf (bl.rhoAddr 0 + 8 * j) = rhow j := by
    intro j hj
    rw [rdW_of_mem_eq hmemf]; exact hrho_mem j hj
  have hx28_f : sf.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by
    rw [hrf .x28 (by decide) (by decide) (by decide)]
    exact (hr4 .x28 (by decide)).trans hx28_3
  by_cases hi : i < m
  · -- found a nonzero coefficient: record
    have hpc_rec : sf.pc = BitVec.ofNat 64 (4096 + 4 * 1737) := by
      rw [hpcf, if_pos hi]
      rfl
    obtain ⟨s5, r5, hpc5, hregs5, hmem5, hfound5, hbest5, hR5, hc5, hrho5⟩ :=
      enum_record_step bl hm cw rhow hpc_rec hx28_f hregs_f hm_sf hc_sf hrho_sf
    have hmem_all : MemExcept s s5 (RecordMod bl) := by
      have h1 : MemExcept s s4 (RecordMod bl) := MemExcept.of_mem_eq hmem4 _
      have h2 : MemExcept s4 sf (RecordMod bl) := MemExcept.of_mem_eq hmf _
      exact h1.trans (h2.trans hmem5)
    refine ⟨s5, ((GuardedRunsLe.of_exact (r1.thenDo (r2.thenDo (r3.thenDo r4)))).thenDo
      hrun).thenDo r5 |>.mono (by unfold FP_L_W BKZ_BETA at *; omega)
      (by unfold FP_L_W BKZ_BETA at *; omega), hpc5, hregs5, hmem_all,
      Or.inr ⟨hfound5, hbest5, hR5, ⟨i, hi, hnz hi⟩⟩, hc5, hrho5⟩
  · -- all zero: nothing recorded
    have hi_eq : i = m := by omega
    have hpc_skip : sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_next_c) := by
      rw [hpcf, if_neg hi]
    have hz_all : ∀ j, j < m → cw j = 0#64 := by
      intro j hj
      exact hz j (by omega) (by omega)
    have hmem_all : MemExcept s sf (RecordMod bl) := by
      have h1 : MemExcept s s4 (RecordMod bl) := MemExcept.of_mem_eq hmem4 _
      have h2 : MemExcept s4 sf (RecordMod bl) := MemExcept.of_mem_eq hmf _
      exact h1.trans h2
    refine ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo (r2.thenDo (r3.thenDo r4)))).thenDo
      hrun).mono (by unfold FP_L_W BKZ_BETA at *; omega)
      (by unfold FP_L_W BKZ_BETA at *; omega), hpc_skip, hregs_f, hmem_all,
      Or.inl ⟨?_, ?_, ?_, hz_all⟩, hc_sf, hrho_sf⟩
    · rw [rdW_of_mem_eq hmemf]; exact hfound_mem
    · intro j hj; rw [rdW_of_mem_eq hmemf]; exact hbest_mem j hj
    · intro j hj; rw [rdW_of_mem_eq hmemf]; exact hR_mem j hj

-- =====================================================================
-- 7. `enum_center_lp` (`1506..1562`): fixed-point center accumulation
-- =====================================================================

/-- Memory touched by `enum_center_lp`: scratch slots `< 20`, `bi_mul_s` header, `OFF_J`,
and the current center row. -/
def CenterMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (u a : Nat) : Prop :=
  InRange a bl.lay.tb (bl.lay.slot 20) ∨ MulsHdr bl.lay.sb a ∨
  a = bl.bkzBase + OFF_J ∨
  InRange a (bl.centerAddr u) (bl.centerAddr u + 8 * FP_L_W)

private theorem centerMod_subset_enumLoop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a : Nat} (hu : u < BKZ_BETA)
    (h : CenterMod bl u a) : EnumLoopMod bl a := by
  have hcenter : bl.bkzBase + OFF_FOUND ≤ bl.centerAddr u ∧
      bl.centerAddr u + 8 * FP_L_W ≤ bl.bkzEnd := by
    unfold BkzLayout.centerAddr OFF_CENTER OFF_FOUND BkzLayout.bkzEnd BKZ_EXTRA_WORDS
      BKZ_BETA FP_L_W at *
    omega
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (by
      simp only [h, OFF_J]
      exact ⟨by unfold OFF_FOUND; omega, by unfold BkzLayout.bkzEnd BKZ_EXTRA_WORDS; omega⟩)))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp only [InRange] at h; omega,
      by simp only [InRange] at h; omega⟩))

private theorem centerMod_disjoint_c {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u t : Nat} (hu : u < BKZ_BETA) (ht : t < BKZ_BETA) :
    ¬CenterMod bl u (bl.cAddr t) := by
  intro h
  unfold BKZ_BETA at hu ht
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hslot : bl.lay.slot 20 ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have hb_sb : bl.lay.bBase ≤ bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase; omega
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hsb256 : bl.lay.sb + 256 ≤ bl.bkzBase := by
    rw [hbkz, bl.lay.sbEnd_eq]
    have h : 32 ≤ 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
        3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU := by omega
    omega
  rcases h with h | h | h | h
  · simp only [InRange] at h
    unfold BkzLayout.cAddr OFF_C at h
    omega
  · simp only [MulsHdr, InRange] at h
    rcases h with h | h | h | h <;>
      unfold BkzLayout.cAddr OFF_C at h <;> omega
  · unfold BkzLayout.cAddr OFF_C OFF_J at h
    omega
  · simp only [InRange] at h
    unfold BkzLayout.cAddr BkzLayout.centerAddr OFF_C OFF_CENTER BKZ_BETA FP_L_W at h
    omega

private theorem muAddr_lt_bkzBase {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a b : Nat} (ha : a < k) (hb : b < a) :
    bl.lay.muAddr a b + 8 * FP_L_MU ≤ bl.bkzBase := by
  have hidx := bl.lay.muTriIdx_lt ha hb
  have hmul := Nat.mul_le_mul_right (8 * FP_L_MU) (Nat.succ_le_of_lt hidx)
  unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muAddr
  unfold FP_L_MU at *
  omega

private theorem centerMod_disjoint_mu {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a b w : Nat} (ha : a < k) (hb : b < a)
    (hw : w < FP_L_MU) (hu : u < BKZ_BETA) :
    ¬CenterMod bl u (bl.lay.muAddr a b + 8 * w) := by
  intro h
  have hmu : bl.lay.muAddr a b + 8 * FP_L_MU ≤ bl.bkzBase := muAddr_lt_bkzBase bl ha hb
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hslot : bl.lay.slot 20 ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have htb_b : bl.lay.tb ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W at *
    omega
  have hb_sb : bl.lay.bBase ≤ bl.lay.muBase := by
    unfold FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
    omega
  have hmu_ge : bl.lay.muBase ≤ bl.lay.muAddr a b := by
    unfold FPLayout.muAddr; omega
  rcases h with h | h | h | h
  · simp only [InRange] at h; omega
  · simp only [MulsHdr, InRange] at h
    rcases h with h | h | h | h <;> omega
  · simp only [OFF_J] at h; omega
  · simp only [InRange] at h
    unfold BkzLayout.centerAddr OFF_CENTER BKZ_BETA FP_L_W at h
    omega

private theorem centerMod_disjoint_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u off : Nat} (hu : u < BKZ_BETA)
    (hoff : off = OFF_M ∨ off = OFF_U ∨ off = OFF_POS) :
    ¬CenterMod bl u (bl.bkzBase + off) := by
  intro h
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hslot : bl.lay.slot 20 ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have hb_sb : bl.lay.bBase ≤ bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase; omega
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hsb256 : bl.lay.sb + 256 ≤ bl.bkzBase := by
    rw [hbkz, bl.lay.sbEnd_eq]
    have h : 32 ≤ 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
        3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU := by omega
    omega
  rcases h with h | h | h | h
  · simp only [InRange] at h
    rcases hoff with rfl | rfl | rfl <;> simp only [OFF_M, OFF_U, OFF_POS] at h <;> omega
  · simp only [MulsHdr, InRange] at h
    rcases h with h | h | h | h <;>
      rcases hoff with rfl | rfl | rfl <;>
      simp only [OFF_M, OFF_U, OFF_POS] at h <;> omega
  · rcases hoff with rfl | rfl | rfl <;> simp only [OFF_M, OFF_U, OFF_POS, OFF_J] at h <;> omega
  · simp only [InRange] at h
    unfold BkzLayout.centerAddr OFF_CENTER BKZ_BETA FP_L_W at h
    rcases hoff with rfl | rfl | rfl <;> simp only [OFF_M, OFF_U, OFF_POS] at h <;> omega

private theorem inRange_of_slot_range {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {n a : Nat} (hn : n < 20)
    (h1 : bl.lay.slot n ≤ a) (h2 : a < bl.lay.slot n + 8 * FP_L_W) :
    InRange a bl.lay.tb (bl.lay.slot 20) := by
  have hle : bl.lay.slot n + 8 * FP_L_W ≤ bl.lay.slot 20 := by
    unfold FPLayout.slot FP_L_W
    have h := Nat.mul_le_mul_right (8 * 50) (show n + 1 ≤ 20 by omega)
    rw [Nat.succ_mul] at h
    omega
  exact ⟨by unfold FPLayout.slot at h1; omega, by omega⟩

private theorem inRange_of_slot2_range {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {n a : Nat} (hn : n + 2 ≤ 20)
    (h1 : bl.lay.slot n ≤ a) (h2 : a < bl.lay.slot n + 2 * (8 * FP_L_W)) :
    InRange a bl.lay.tb (bl.lay.slot 20) := by
  have hle : bl.lay.slot n + 2 * (8 * FP_L_W) ≤ bl.lay.slot 20 := by
    unfold FPLayout.slot FP_L_W
    have h := Nat.mul_le_mul_right (8 * 50) (show n + 2 ≤ 20 by omega)
    nlinarith [h]
  exact ⟨by unfold FPLayout.slot at h1; omega, by omega⟩

private theorem centerMod_of_slot_range {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u n a : Nat} (hn : n < 20)
    (h1 : bl.lay.slot n ≤ a) (h2 : a < bl.lay.slot n + 8 * FP_L_W) : CenterMod bl u a :=
  Or.inl (inRange_of_slot_range bl hn h1 h2)

private theorem centerMod_of_slot2_range {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u n a : Nat} (hn : n + 2 ≤ 20)
    (h1 : bl.lay.slot n ≤ a) (h2 : a < bl.lay.slot n + 2 * (8 * FP_L_W)) : CenterMod bl u a :=
  Or.inl (inRange_of_slot2_range bl hn h1 h2)

private theorem slot0_add_le_bkzBase {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) : bl.lay.slot 0 + 8 * FP_L_W ≤ bl.bkzBase := by
  rw [show bl.bkzBase = bl.lay.sbEnd from rfl, bl.lay.sbEnd_eq]
  simp only [FPLayout.slot, FPLayout.tb, Nat.zero_mul, Nat.add_zero]
  have h : 32 + 21 * FP_L_W ≤ 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
      3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU := by omega
  unfold FP_L_W at *
  omega
def SlotMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (a : Nat) : Prop :=
  InRange a bl.lay.tb (bl.lay.slot 20) ∨ MulsHdr bl.lay.sb a

/-- `CenterMod` without the `OFF_J` write, used for the iterations before `1561`. -/
def CenterModNoJ {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (u a : Nat) : Prop :=
  InRange a bl.lay.tb (bl.lay.slot 20) ∨ MulsHdr bl.lay.sb a ∨
  InRange a (bl.centerAddr u) (bl.centerAddr u + 8 * FP_L_W)

private theorem centerModNoJ_subset_centerMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a : Nat} (h : CenterModNoJ bl u a) : CenterMod bl u a := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

private theorem centerModNoJ_disjoint_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u off : Nat} (hu : u < BKZ_BETA)
    (hoff : off = OFF_J ∨ off = OFF_M ∨ off = OFF_U ∨ off = OFF_POS) :
    ¬CenterModNoJ bl u (bl.bkzBase + off) := by
  intro h
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hslot : bl.lay.slot 20 ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have hb_sb : bl.lay.bBase ≤ bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase; omega
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hsb256 : bl.lay.sb + 256 ≤ bl.bkzBase := by
    rw [hbkz, bl.lay.sbEnd_eq]
    have h : 32 ≤ 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
        3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU := by omega
    omega
  rcases h with h | h | h
  · simp only [InRange] at h
    rcases hoff with rfl | rfl | rfl | rfl <;>
      simp only [OFF_J, OFF_M, OFF_U, OFF_POS] at h <;> omega
  · simp only [MulsHdr, InRange] at h
    rcases h with h | h | h | h <;>
      rcases hoff with rfl | rfl | rfl | rfl <;>
      simp only [OFF_J, OFF_M, OFF_U, OFF_POS] at h <;> omega
  · simp only [InRange] at h
    unfold BkzLayout.centerAddr OFF_CENTER BKZ_BETA FP_L_W at h
    rcases hoff with rfl | rfl | rfl | rfl <;>
      simp only [OFF_J, OFF_M, OFF_U, OFF_POS] at h <;> omega

private theorem rdW_eq_of_memOnlyIn_slot0_hdr {regions : MemoryRegions} {k inL outL : Nat}
    {bl : BkzLayout regions k inL outL} {s s' : State} {off : Nat}
    (h : MemOnlyIn s s' (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_W))
    (haddr : bl.bkzBase + off < 2 ^ 64) :
    rdW s' (bl.bkzBase + off) = rdW s (bl.bkzBase + off) :=
  h.rdW_eq haddr (Or.inr (le_trans (slot0_add_le_bkzBase bl) (Nat.le_add_right _ _)))

private theorem rdW_eq_of_memOnlyIn_slot0_c {regions : MemoryRegions} {k inL outL : Nat}
    {bl : BkzLayout regions k inL outL} {s s' : State} {t : Nat} (ht : t < BKZ_BETA)
    (h : MemOnlyIn s s' (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_W))
    (haddr : bl.cAddr t < 2 ^ 64) :
    rdW s' (bl.cAddr t) = rdW s (bl.cAddr t) := by
  apply h.rdW_eq haddr
  right
  have h1 := slot0_add_le_bkzBase bl
  unfold BkzLayout.cAddr
  omega

private theorem getS_eq_of_memOnlyIn_slot0_mu {regions : MemoryRegions} {k inL outL : Nat}
    {bl : BkzLayout regions k inL outL} {s s' : State} {a b : Nat} (ha : a < k) (hb : b < a)
    (h : MemOnlyIn s s' (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_W)) :
    getS s' (bl.lay.muAddr a b) FP_L_MU = getS s (bl.lay.muAddr a b) FP_L_MU := by
  apply h.getS_eq (bl.lay.muAddr_ok ha hb).lt_pow64
  right
  have h1 : bl.lay.slot 0 + 8 * FP_L_W ≤ bl.lay.muAddr a b := by
    have h2 : bl.lay.slot 0 + 8 * FP_L_W ≤ bl.lay.bBase := by
      unfold FPLayout.slot FPLayout.bBase FP_L_W
      have h := Nat.mul_le_mul_right (8 * 50) (show 0 + 1 ≤ 21 by omega)
      nlinarith [h]
    have h3 : bl.lay.bBase ≤ bl.lay.muBase := by
      unfold FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
      omega
    have h4 : bl.lay.muBase ≤ bl.lay.muAddr a b := by unfold FPLayout.muAddr; omega
    omega
  exact h1

private theorem enum_center_iter {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos u m j : Nat} {A : Int} {MU : Nat → Nat → Int} {cv : Nat → Int}
    (hm : m ≤ BKZ_BETA) (huj : u < j) (hjm : j < m) (hpos : pos + m ≤ k)
    (hcv64 : -(2 ^ 63 : Int) ≤ cv j ∧ cv j < 2 ^ 63)
    (hprod : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ cv j * MU (pos + j) (pos + u) ∧
      cv j * MU (pos + j) (pos + u) < 2 ^ (64 * FP_L_W - 1))
    (hsub : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ A - cv j * MU (pos + j) (pos + u) ∧
      A - cv j * MU (pos + j) (pos + u) < 2 ^ (64 * FP_L_W - 1))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_center_lp))
    (hregs : FPRegs bl.lay s)
    (hJ : rdW s (bl.bkzBase + OFF_J) = BitVec.ofNat 64 j)
    (hM : rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u)
    (hP : rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos)
    (hcj : rdW s (bl.cAddr j) = BitVec.ofInt 64 (cv j))
    (hMUj : getS s (bl.lay.muAddr (pos + j) (pos + u)) FP_L_MU = MU (pos + j) (pos + u))
    (hacc : getS s (bl.centerAddr u) FP_L_W = A) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 204000 204000 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_center_lp) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (CenterMod bl u) ∧
      rdW sf (bl.bkzBase + OFF_J) = BitVec.ofNat 64 (j + 1) ∧
      rdW sf (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m ∧
      rdW sf (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u ∧
      rdW sf (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos ∧
      getS sf (bl.centerAddr u) FP_L_W = A - cv j * MU (pos + j) (pos + u) := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hjk : j < k := by omega
  have hujk : u < k := by omega
  have hposj : pos + j < k := by omega
  have hposu : pos + u < k := by omega
  have hposj1 : pos + j - 1 < k := by omega
  have hmu_lt : pos + u < pos + j := by omega
  have hju63 : j < 2 ^ 63 := by unfold FP_N at hkN; omega
  have hmu63 : pos + j < 2 ^ 63 := by unfold FP_N at hkN; omega
  have hmul64 : (pos + j) * (pos + j - 1) < 2 ^ 64 := by
    have h1 : pos + j ≤ 1024 := by unfold FP_N at hkN; omega
    have h2 : (pos + j) * (pos + j - 1) ≤ 1024 * 1024 := Nat.mul_le_mul h1 (by omega)
    omega
  have hslot0_ok : BufOk regions (bl.lay.slot 0) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 0) (w := 1) (by decide)
  have hslot1_ok : BufOk regions (bl.lay.slot 1) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 1) (w := 1) (by decide)
  have hslot16_ok : BufOk regions (bl.lay.slot 16) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 16) (w := 1) (by decide)
  have hslot16_2_ok : BufOk regions (bl.lay.slot 16) (2 * FP_L_W) true := by
    simpa using bl.lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hslot9_ok : BufOk regions (bl.lay.slot 9) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hslot10_ok : BufOk regions (bl.lay.slot 10) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hj_w := bl.hdr_word_ok (w := 7) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hp_w := bl.hdr_word_ok (w := 3) (by decide)
  -- 1506: get_bkz_base
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1506)
    (by omega) hpc dec_1506
    (pc_jal_bwd (idx := 1506) (off := 2096908) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  -- 1507: x5 := j
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1507) (addr := bl.bkzBase + OFF_J) (by omega) hpc1 dec_1507
    (by rw [hx28_1, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  have hx5_val : s2.getReg .x5 = BitVec.ofNat 64 j := by
    rw [hx5_2, rdW_of_mem_eq hm1]; exact hJ
  -- 1508: x6 := m
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 1508) (addr := bl.bkzBase + OFF_M) (by omega) hpc2 dec_1508
    (by rw [(hr2 .x28 (by decide)).trans hx28_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  have hx6_val : s3.getReg .x6 = BitVec.ofNat 64 m := by
    rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1)]; exact hM
  -- 1509: BGE not taken (j < m)
  have hslt : (BitVec.ofNat 64 j).slt (BitVec.ofNat 64 m) = true :=
    bv64_bge_false_of_lt hjm (by unfold BKZ_BETA at hm; omega)
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
    (idx := 1509) (target := 1510) (by omega) hpc3 dec_1509
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by
      dsimp only [execInstrBr]
      rw [(hr3 .x5 (by decide)).trans hx5_val, hx6_val, hslt, hpc3, pc_add4]
      rfl)
  have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
  have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))
  have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 j := (hr4 .x5).trans ((hr3 .x5 (by decide)).trans hx5_val)
  have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 m := (hr4 .x6).trans hx6_val
  -- 1510..1511: x7 := pos + j
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 1510) (addr := bl.bkzBase + OFF_POS) (by omega) hpc4 dec_1510
    (by rw [hx28_4, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hp_w.toRead.1 hp_w.toRead.2.1 hp_w.toRead.2.2 (by decide)
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  have hx6_pos : s5.getReg .x6 = BitVec.ofNat 64 pos := by
    rw [hx6_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1)))]; exact hP
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
    (idx := 1511) (rd := .x7) (rs1 := .x6) (rs2 := .x5) (a := pos) (b := j)
    (by omega) hpc5 dec_1511 hx6_pos ((hr5 .x5 (by decide)).trans hx5_4) (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 (by simp [IsSReg]) hregs5
  -- 1512..1514: x30 := (pos+j)*(pos+j-1)/2
  obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_addi_neg1_ex (regions := regions) (s := s6)
    (idx := 1512) (rd := .x29) (rs1 := .x7) (a := pos + j) (by omega) hpc6 dec_1512 hx7_6
    (by omega) (by omega) (by decide)
  have hregs7 := fpRegs_of_ne_e hr7 not_isSReg_x29_e hregs6
  obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_mul_nat_ex (regions := regions) (s := s7)
    (idx := 1513) (rd := .x30) (rs1 := .x7) (rs2 := .x29) (a := pos + j) (b := pos + j - 1)
    (by omega) hpc7 dec_1513 ((hr7 .x7 (by decide)).trans hx7_6) hx29_7 (by decide)
  have hregs8 := fpRegs_of_ne_e hr8 not_isSReg_x30_e hregs7
  obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_srli1_nat_ex (regions := regions) (s := s8)
    (idx := 1514) (rd := .x30) (rs1 := .x30) (a := (pos + j) * (pos + j - 1))
    (by omega) hpc8 dec_1514 hx30_8 hmul64 (by decide)
  have hregs9 := fpRegs_of_ne_e hr9 not_isSReg_x30_e hregs8
  -- 1515..1517: x30 := muTriIdx (pos+j) (pos+u)
  obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
    (idx := 1515) (addr := bl.bkzBase + OFF_U) (by omega) hpc9 dec_1515
    (by rw [(hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans
      ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans
      ((hr5 .x28 (by decide)).trans hx28_4)))),
      show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs10 := fpRegs_of_ne_e hr10 not_isSReg_x29_e hregs9
  have hx29_u : s10.getReg .x29 = BitVec.ofNat 64 u := by
    rw [hx29_10, rdW_of_mem_eq (hm9.trans (hm8.trans (hm7.trans (hm6.trans
      (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))]; exact hU
  obtain ⟨s11, r11, hpc11, hm11, hx29_11, hr11⟩ := step_add_nat_ex (regions := regions) (s := s10)
    (idx := 1516) (rd := .x29) (rs1 := .x6) (rs2 := .x29) (a := pos) (b := u)
    (by omega) hpc10 dec_1516 ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans
      ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans
      ((hr6 .x6 (by decide)).trans hx6_pos))))) hx29_u (by decide)
  have hregs11 := fpRegs_of_ne_e hr11 not_isSReg_x29_e hregs10
  obtain ⟨s12, r12, hpc12, hm12, hx30_12, hr12⟩ := step_add_nat_ex (regions := regions) (s := s11)
    (idx := 1517) (rd := .x30) (rs1 := .x30) (rs2 := .x29)
    (a := (pos + j) * (pos + j - 1) / 2) (b := pos + u)
    (by omega) hpc11 dec_1517 ((hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans
      hx30_9)) hx29_11 (by decide)
  have hregs12 := fpRegs_of_ne_e hr12 not_isSReg_x30_e hregs11
  -- 1518..1520: x11 := muAddr (pos+j) (pos+u)
  obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
    (idx := 1518) (rd := .x29) (rs1 := .x0) (a := 0) (off := 8 * FP_L_MU) (imm := 544)
    (by omega) hpc12 dec_1518 (by rw [getReg_x0]) (by decide) (by decide) (by decide)
  have hregs13 := fpRegs_of_ne_e hr13 not_isSReg_x29_e hregs12
  obtain ⟨s14, r14, hpc14, hm14, hx30_14, hr14⟩ := step_mul_nat_ex (regions := regions) (s := s13)
    (idx := 1519) (rd := .x30) (rs1 := .x30) (rs2 := .x29)
    (a := (pos + j) * (pos + j - 1) / 2 + (pos + u)) (b := 8 * FP_L_MU)
    (by omega) hpc13 dec_1519 ((hr13 .x30 (by decide)).trans hx30_12) hx29_13 (by decide)
  have hregs14 := fpRegs_of_ne_e hr14 not_isSReg_x30_e hregs13
  have hx26_14 : s14.getReg .x26 = BitVec.ofNat 64 bl.lay.muBase := by
    rw [hr14 .x26 (by decide), hr13 .x26 (by decide), hr12 .x26 (by decide),
        hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide),
        hr8 .x26 (by decide), hr7 .x26 (by decide), hr6 .x26 (by decide),
        hr5 .x26 (by decide), hregs4.hx26]
  obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_add_nat_ex (regions := regions) (s := s14)
    (idx := 1520) (rd := .x11) (rs1 := .x26) (rs2 := .x30)
    (a := bl.lay.muBase) (b := ((pos + j) * (pos + j - 1) / 2 + (pos + u)) * (8 * FP_L_MU))
    (by omega) hpc14 dec_1520 hx26_14 hx30_14 (by decide)
  have hregs15 := fpRegs_of_ne_e hr15 not_isSReg_x11_e hregs14
  have hx11_mu : s15.getReg .x11 = BitVec.ofNat 64 (bl.lay.muAddr (pos + j) (pos + u)) := by
    rw [hx11_15]
    unfold FPLayout.muAddr FPLayout.muTriIdx
    rfl
  -- 1521..1524: bi_sext(slot0, muAddr, FP_L_MU, FP_L_W)
  obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_addi_nat_ex (regions := regions) (s := s15)
    (idx := 1521) (rd := .x10) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc15 dec_1521 hregs15.hx22 (by decide) rfl (by decide)
  have hregs16 := fpRegs_of_ne_e hr16 not_isSReg_x10_e hregs15
  obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_addi_nat_ex (regions := regions) (s := s16)
    (idx := 1522) (rd := .x12) (rs1 := .x0) (a := 0) (off := FP_L_MU) (imm := 68)
    (by omega) hpc16 dec_1522 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs17 := fpRegs_of_ne_e hr17 not_isSReg_x12_e hregs16
  obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_addi_nat_ex (regions := regions) (s := s17)
    (idx := 1523) (rd := .x13) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc17 dec_1523 hregs17.hx9 (by decide) rfl (by decide)
  have hregs18 := fpRegs_of_ne_e hr18 (by simp [IsSReg]) hregs17
  obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (regions := regions) (s := s18)
    (idx := 1524) (target := lbl_bi_sext) (rd := .x1) (by omega) hpc18 dec_1524
    (pc_jal_bwd (idx := 1524) (off := 2094148) (target := 773)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs19 := fpRegs_of_ne_e hr19 not_isSReg_x1_e hregs18
  have hmu_ok := (bl.lay.muAddr_ok (a := pos + j) (b := pos + u) (by omega) hmu_lt).toRead
  have hsext_alias : bl.lay.slot 0 + 8 * FP_L_W ≤ bl.lay.muAddr (pos + j) (pos + u) := by
    have h1 : bl.lay.slot 0 + 8 * FP_L_W ≤ bl.lay.muBase := by
      unfold FPLayout.slot FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
        FPLayout.btmpBase FPLayout.bBase FP_L_W
      have h := Nat.mul_le_mul_right (8 * 50) (show 1 ≤ 21 by omega)
      rw [show 1 * (8 * 50) = 8 * 50 from rfl] at h
      omega
    have h2 : bl.lay.muBase ≤ bl.lay.muAddr (pos + j) (pos + u) := by
      unfold FPLayout.muAddr; omega
    omega
  obtain ⟨s20, r20, hpc20, hr20, hmem20, _, hsext20, _⟩ := run_bi_sext (regions := regions)
    (s := s19) (dst := bl.lay.slot 0) (src := bl.lay.muAddr (pos + j) (pos + u))
    (Ls := FP_L_MU) (Ld := FP_L_W) (ret := 1525)
    hslot0_ok hmu_ok (Or.inr (Or.inl hsext_alias)) (by decide) (by decide) (by decide) (by decide)
    (by omega) hpc19 hx1_19
    ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans
      (by rw [hx10_16]; unfold FPLayout.slot; simp))))
    ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans
      ((hr16 .x11 (by decide)).trans hx11_mu))))
    ((hr19 .x12 (by decide)).trans ((hr18 .x12 (by decide)).trans (by simpa using hx12_17)))
    ((hr19 .x13 (by decide)).trans (by simpa using hx13_18))
  have hregs20 := FPRegs.of_leaf hr20 hregs19
  have hmem20' : MemExcept s19 s20 (CenterMod bl u) :=
    MemExcept.of_memOnlyIn hmem20 (fun a ha1 ha2 => centerMod_of_slot_range bl (u := u) (n := 0)
      (by decide) ha1 ha2)
  have hmem19 : s19.mem = s.mem := by
    rw [hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8,
        hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hslot0_val : getS s20 (bl.lay.slot 0) FP_L_W = MU (pos + j) (pos + u) := by
    rw [hsext20 (by decide), getS_of_mem_eq hmem19]
    exact hMUj
  -- 1525: get_bkz_base
  obtain ⟨s21, r21, hpc21, hm21, hx28_21, hr21⟩ := call_get_bkz_base bl.lay hk1 (idx := 1525)
    (by omega) hpc20 dec_1525
    (pc_jal_bwd (idx := 1525) (off := 2096832) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs20
  have hregs21 := fpRegs_of_get_bkz_base_e hr21 hregs20
  have hx28_21' : s21.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_21]; rfl
  -- 1526..1530: x11 := c[j]
  obtain ⟨s22, r22, hpc22, hm22, hx5_22, hr22⟩ := step_ld_ex (regions := regions) (s := s21)
    (idx := 1526) (addr := bl.bkzBase + OFF_J) (by omega) hpc21 dec_1526
    (by rw [hx28_21', show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
  have hregs22 := fpRegs_of_ne_e hr22 (by simp [IsSReg]) hregs21
  have hx5_j : s22.getReg .x5 = BitVec.ofNat 64 j := by
    rw [hx5_22, rdW_of_mem_eq hm21,
        rdW_eq_of_memOnlyIn_slot0_hdr hmem20 (by unfold OFF_J BKZ_EXTRA_WORDS at *; omega),
        rdW_of_mem_eq hmem19]
    exact hJ
  obtain ⟨s23, r23, hpc23, hm23, hx5_23, hr23⟩ := step_slli3_nat_ex (regions := regions) (s := s22)
    (idx := 1527) (rd := .x5) (rs1 := .x5) (a := j) (by omega) hpc22 dec_1527 hx5_j
    (by unfold BKZ_BETA at hm; omega) (by decide)
  have hregs23 := fpRegs_of_ne_e hr23 (by simp [IsSReg]) hregs22
  obtain ⟨s24, r24, hpc24, hm24, hx6_24, hr24⟩ := step_addi_nat_ex (regions := regions) (s := s23)
    (idx := 1528) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := 128) (imm := 128)
    (by omega) hpc23 dec_1528 ((hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans hx28_21')) (by decide) rfl (by decide)
  have hregs24 := fpRegs_of_ne_e hr24 (by simp [IsSReg]) hregs23
  obtain ⟨s25, r25, hpc25, hm25, hx6_25, hr25⟩ := step_add_nat_ex (regions := regions) (s := s24)
    (idx := 1529) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + 128) (b := 8 * j)
    (by omega) hpc24 dec_1529 hx6_24 ((hr24 .x5 (by decide)).trans hx5_23) (by decide)
  have hregs25 := fpRegs_of_ne_e hr25 (by simp [IsSReg]) hregs24
  have hx6_caddr : s25.getReg .x6 = BitVec.ofNat 64 (bl.cAddr j) := by
    rw [hx6_25]; unfold BkzLayout.cAddr; rfl
  have hcj_ok := (bl.c_word_ok (u := j) (by omega)).toRead
  obtain ⟨s26, r26, hpc26, hm26, hx11_26, hr26⟩ := step_ld_ex (regions := regions) (s := s25)
    (idx := 1530) (addr := bl.cAddr j) (by omega) hpc25 dec_1530
    (by rw [hx6_caddr, sext12_zero, BitVec.add_zero])
    hcj_ok.1 hcj_ok.2.1 hcj_ok.2.2 (by decide)
  have hregs26 := fpRegs_of_ne_e hr26 not_isSReg_x11_e hregs25
  have hx11_cv : s26.getReg .x11 = BitVec.ofInt 64 (cv j) := by
    have hmem25_21 : s25.mem = s21.mem := by rw [hm25, hm24, hm23, hm22]
    rw [hx11_26, rdW_of_mem_eq hmem25_21, rdW_of_mem_eq hm21,
        rdW_eq_of_memOnlyIn_slot0_c (by omega) hmem20 (by
          have hb := bl.hbkz_lt
          unfold BkzLayout.cAddr OFF_C BKZ_EXTRA_WORDS BKZ_BETA at *
          omega),
        rdW_of_mem_eq hmem19]
    exact hcj
  -- 1531..1535: bi_set_i64(slot1, c[j], FP_L_W)
  obtain ⟨s27, r27, hpc27, hm27, hx10_27, hr27⟩ := step_addi_nat_ex (regions := regions) (s := s26)
    (idx := 1531) (rd := .x10) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc26 dec_1531 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs27 := fpRegs_of_ne_e hr27 not_isSReg_x10_e hregs26
  obtain ⟨s28, r28, hpc28, hm28, hx10_28, hr28⟩ := step_mul_nat_ex (regions := regions) (s := s27)
    (idx := 1532) (rd := .x10) (rs1 := .x10) (rs2 := .x18) (a := 1) (b := 8 * FP_L_W)
    (by omega) hpc27 dec_1532 hx10_27 hregs27.hx18 (by decide)
  have hregs28 := fpRegs_of_ne_e hr28 not_isSReg_x10_e hregs27
  obtain ⟨s29, r29, hpc29, hm29, hx10_29, hr29⟩ := step_add_nat_ex (regions := regions) (s := s28)
    (idx := 1533) (rd := .x10) (rs1 := .x22) (rs2 := .x10) (a := bl.lay.tb) (b := 8 * FP_L_W)
    (by omega) hpc28 dec_1533 hregs28.hx22 hx10_28 (by decide)
  have hregs29 := fpRegs_of_ne_e hr29 not_isSReg_x10_e hregs28
  have hx10_slot1 : s29.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 1) := by
    rw [hx10_29]; unfold FPLayout.slot; rfl
  obtain ⟨s30, r30, hpc30, hm30, hx12_30, hr30⟩ := step_addi_nat_ex (regions := regions) (s := s29)
    (idx := 1534) (rd := .x12) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc29 dec_1534 hregs29.hx9 (by decide) rfl (by decide)
  have hregs30 := fpRegs_of_ne_e hr30 not_isSReg_x12_e hregs29
  obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (regions := regions) (s := s30)
    (idx := 1535) (target := lbl_bi_set_i64) (rd := .x1) (by omega) hpc30 dec_1535
    (pc_jal_bwd (idx := 1535) (off := 2091448) (target := 109)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs31 := fpRegs_of_ne_e hr31 not_isSReg_x1_e hregs30
  obtain ⟨s32, r32, hpc32, hr32, hmem32, hset32⟩ := run_bi_set_i64 (regions := regions) (s := s31)
    (dst := bl.lay.slot 1) (L := FP_L_W) (ret := 1536) (val := BitVec.ofInt 64 (cv j))
    hslot1_ok (by decide) (by decide) (by omega) hpc31 hx1_31
    ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans hx10_slot1))
    ((hr31 .x11 (by decide)).trans ((hr30 .x11 (by decide)).trans ((hr29 .x11 (by decide)).trans
      ((hr28 .x11 (by decide)).trans ((hr27 .x11 (by decide)).trans hx11_cv)))))
    ((hr31 .x12 (by decide)).trans (by simpa using hx12_30))
  have hregs32 := FPRegs.of_leaf hr32 hregs31
  have hmem32' : MemExcept s31 s32 (CenterMod bl u) :=
    MemExcept.of_memOnlyIn hmem32 (fun a ha1 ha2 => centerMod_of_slot_range bl (u := u) (n := 1)
      (by decide) ha1 ha2)
  have hslot1_val : getS s32 (bl.lay.slot 1) FP_L_W = cv j := by
    rw [hset32]
    exact bv64_toInt_ofInt hcv64.1 hcv64.2
  -- 1536..1544: bi_mul_s(slot16, slot0, slot1, FP_L_W)
  obtain ⟨s33, r33, hpc33, hm33, hx10_33, hr33⟩ := step_addi_nat_ex (regions := regions) (s := s32)
    (idx := 1536) (rd := .x10) (rs1 := .x0) (a := 0) (off := 16) (imm := 16)
    (by omega) hpc32 dec_1536 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs33 := fpRegs_of_ne_e hr33 not_isSReg_x10_e hregs32
  obtain ⟨s34, r34, hpc34, hm34, hx10_34, hr34⟩ := step_mul_nat_ex (regions := regions) (s := s33)
    (idx := 1537) (rd := .x10) (rs1 := .x10) (rs2 := .x18) (a := 16) (b := 8 * FP_L_W)
    (by omega) hpc33 dec_1537 hx10_33 hregs33.hx18 (by decide)
  have hregs34 := fpRegs_of_ne_e hr34 not_isSReg_x10_e hregs33
  obtain ⟨s35, r35, hpc35, hm35, hx10_35, hr35⟩ := step_add_nat_ex (regions := regions) (s := s34)
    (idx := 1538) (rd := .x10) (rs1 := .x22) (rs2 := .x10) (a := bl.lay.tb) (b := 16 * (8 * FP_L_W))
    (by omega) hpc34 dec_1538 hregs34.hx22 hx10_34 (by decide)
  have hregs35 := fpRegs_of_ne_e hr35 not_isSReg_x10_e hregs34
  have hx10_slot16 : s35.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 16) := by
    rw [hx10_35]; unfold FPLayout.slot; rfl
  obtain ⟨s36, r36, hpc36, hm36, hx11_36, hr36⟩ := step_addi_nat_ex (regions := regions) (s := s35)
    (idx := 1539) (rd := .x11) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc35 dec_1539 hregs35.hx22 (by decide) rfl (by decide)
  have hregs36 := fpRegs_of_ne_e hr36 not_isSReg_x11_e hregs35
  have hx11_slot0 : s36.getReg .x11 = BitVec.ofNat 64 (bl.lay.slot 0) := by
    rw [hx11_36]; unfold FPLayout.slot; rfl
  obtain ⟨s37, r37, hpc37, hm37, hx12_37, hr37⟩ := step_addi_nat_ex (regions := regions) (s := s36)
    (idx := 1540) (rd := .x12) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc36 dec_1540 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs37 := fpRegs_of_ne_e hr37 not_isSReg_x12_e hregs36
  obtain ⟨s38, r38, hpc38, hm38, hx12_38, hr38⟩ := step_mul_nat_ex (regions := regions) (s := s37)
    (idx := 1541) (rd := .x12) (rs1 := .x12) (rs2 := .x18) (a := 1) (b := 8 * FP_L_W)
    (by omega) hpc37 dec_1541 hx12_37 hregs37.hx18 (by decide)
  have hregs38 := fpRegs_of_ne_e hr38 not_isSReg_x12_e hregs37
  obtain ⟨s39, r39, hpc39, hm39, hx12_39, hr39⟩ := step_add_nat_ex (regions := regions) (s := s38)
    (idx := 1542) (rd := .x12) (rs1 := .x22) (rs2 := .x12) (a := bl.lay.tb) (b := 8 * FP_L_W)
    (by omega) hpc38 dec_1542 hregs38.hx22 hx12_38 (by decide)
  have hregs39 := fpRegs_of_ne_e hr39 not_isSReg_x12_e hregs38
  have hx12_slot1 : s39.getReg .x12 = BitVec.ofNat 64 (bl.lay.slot 1) := by
    rw [hx12_39]; unfold FPLayout.slot; rfl
  obtain ⟨s40, r40, hpc40, hm40, hx13_40, hr40⟩ := step_addi_nat_ex (regions := regions) (s := s39)
    (idx := 1543) (rd := .x13) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc39 dec_1543 hregs39.hx9 (by decide) rfl (by decide)
  have hregs40 := fpRegs_of_ne_e hr40 (by simp [IsSReg]) hregs39
  obtain ⟨s41, r41, hpc41, hm41, hx1_41, hr41⟩ := step_jal_ex (regions := regions) (s := s40)
    (idx := 1544) (target := lbl_bi_mul_s) (rd := .x1) (by omega) hpc40 dec_1544
    (pc_jal_bwd (idx := 1544) (off := 2092052) (target := 269)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs41 := fpRegs_of_ne_e hr41 not_isSReg_x1_e hregs40
  have hslot0_val31 : getS s31 (bl.lay.slot 0) FP_L_W = MU (pos + j) (pos + u) := by
    have hmem31 : s31.mem = s20.mem := by
      rw [hm31, hm30, hm29, hm28, hm27, hm26, hm25, hm24, hm23, hm22, hm21]
    rw [getS_of_mem_eq hmem31]
    exact hslot0_val
  have hslot1_val41 : getS s41 (bl.lay.slot 1) FP_L_W = cv j := by
    have hmem41 : s41.mem = s32.mem := by
      rw [hm41, hm40, hm39, hm38, hm37, hm36, hm35, hm34, hm33]
    rw [getS_of_mem_eq hmem41]
    exact hslot1_val
  have hslot0_val41 : getS s41 (bl.lay.slot 0) FP_L_W = MU (pos + j) (pos + u) := by
    have hmem41 : s41.mem = s32.mem := by
      rw [hm41, hm40, hm39, hm38, hm37, hm36, hm35, hm34, hm33]
    rw [getS_of_mem_eq hmem41,
      hmem32.getS_eq hslot0_ok.lt_pow64 (Or.inl (by
        unfold FPLayout.slot FP_L_W; omega))]
    exact hslot0_val31
  -- arithmetic side conditions for bi_mul_s scratch/alias
  obtain ⟨s42, r42, hpc42, hr42, hmem42, hmul42⟩ := run_bi_mul_s (regions := regions) (s := s41)
    (dst := bl.lay.slot 16) (pa := bl.lay.slot 0) (pb := bl.lay.slot 1) (L := FP_L_W)
    (sb := bl.lay.sb) (tb := bl.lay.tb) (ret := 1545)
    hslot16_2_ok hslot0_ok.toRead hslot1_ok.toRead hslot9_ok hslot10_ok bl.lay.hdr_ok
    (by decide) (by decide) (by omega)
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.tb FP_L_W; omega))
    (Or.inr (by unfold FPLayout.tb FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FPLayout.tb FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FPLayout.tb FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FPLayout.tb FP_L_W; omega))
    hpc41 hx1_41
    ((hr41 .x10 (by decide)).trans ((hr40 .x10 (by decide)).trans ((hr39 .x10 (by decide)).trans
      ((hr38 .x10 (by decide)).trans ((hr37 .x10 (by decide)).trans ((hr36 .x10 (by decide)).trans
      hx10_slot16))))))
    ((hr41 .x11 (by decide)).trans ((hr40 .x11 (by decide)).trans ((hr39 .x11 (by decide)).trans
      ((hr38 .x11 (by decide)).trans ((hr37 .x11 (by decide)).trans hx11_slot0)))))
    ((hr41 .x12 (by decide)).trans ((hr40 .x12 (by decide)).trans hx12_slot1))
    ((hr41 .x13 (by decide)).trans (by simpa using hx13_40))
    hregs41.hx18 hregs41.hx21 hregs41.hx22
  have hregs42 := FPRegs.of_calleeSaved hr42 hregs41
  have hmem42' : MemExcept s41 s42 (CenterMod bl u) := by
    apply MemExcept.mono hmem42
    intro a ha
    rcases ha with h | h | h
    · exact centerMod_of_slot2_range bl (u := u) (n := 16) (by decide) h.1 h.2
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨by simp only [InRange, FPLayout.slot, FP_L_W] at h ⊢; omega,
        by simp only [InRange, FPLayout.slot, FP_L_W] at h ⊢; omega⟩
  have hmem_slots : MemExcept s s42 (SlotMod bl) := by
    have h20s : MemExcept s19 s20 (SlotMod bl) :=
      MemExcept.of_memOnlyIn hmem20 (fun a ha1 ha2 => Or.inl
        (inRange_of_slot_range bl (n := 0) (by decide) ha1 ha2))
    have h32s : MemExcept s31 s32 (SlotMod bl) :=
      MemExcept.of_memOnlyIn hmem32 (fun a ha1 ha2 => Or.inl
        (inRange_of_slot_range bl (n := 1) (by decide) ha1 ha2))
    have h42s : MemExcept s41 s42 (SlotMod bl) := by
      apply MemExcept.mono hmem42
      intro a ha
      rcases ha with h | h | h
      · exact Or.inl (inRange_of_slot2_range bl (n := 16) (by decide) h.1 h.2)
      · exact Or.inr h
      · exact Or.inl ⟨by simp only [InRange, FPLayout.slot, FP_L_W] at h ⊢; omega,
          by simp only [InRange, FPLayout.slot, FP_L_W] at h ⊢; omega⟩
    have h1 : MemExcept s s19 (SlotMod bl) := MemExcept.of_mem_eq hmem19 _
    have h2 : MemExcept s20 s21 (SlotMod bl) := MemExcept.of_mem_eq hm21 _
    have h3 : MemExcept s21 s31 (SlotMod bl) := by
      have heq : s31.mem = s21.mem := by rw [hm31, hm30, hm29, hm28, hm27, hm26, hm25, hm24, hm23, hm22]
      exact MemExcept.of_mem_eq heq _
    have h4 : MemExcept s32 s41 (SlotMod bl) := by
      have heq : s41.mem = s32.mem := by rw [hm41, hm40, hm39, hm38, hm37, hm36, hm35, hm34, hm33]
      exact MemExcept.of_mem_eq heq _
    exact h1.trans (h20s.trans (h2.trans (h3.trans (h32s.trans (h4.trans h42s)))))
  have hslot16_val : getS s42 (bl.lay.slot 16) FP_L_W =
      MU (pos + j) (pos + u) * cv j := by
    apply getS_low_of_mul_s (by decide)
    · rw [hmul42]
      rw [hslot0_val41, hslot1_val41]
    · rw [Int.mul_comm]
      exact hprod.1
    · rw [Int.mul_comm]
      exact hprod.2
  -- 1545: get_bkz_base
  obtain ⟨s43, r43, hpc43, hm43, hx28_43, hr43⟩ := call_get_bkz_base bl.lay hk1 (idx := 1545)
    (by omega) hpc42 dec_1545
    (pc_jal_bwd (idx := 1545) (off := 2096752) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs42
  have hregs43 := fpRegs_of_get_bkz_base_e hr43 hregs42
  have hx28_43' : s43.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_43]; rfl
  -- 1546..1557: center[u] := center[u] - slot16
  obtain ⟨s44, r44, hpc44, hm44, hx5_44, hr44⟩ := step_ld_ex (regions := regions) (s := s43)
    (idx := 1546) (addr := bl.bkzBase + OFF_U) (by omega) hpc43 dec_1546
    (by rw [hx28_43', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs44 := fpRegs_of_ne_e hr44 (by simp [IsSReg]) hregs43
  have hx5_u : s44.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_44, rdW_of_mem_eq hm43]
    have hu_lt64 : bl.bkzBase + OFF_U < 2 ^ 64 := by unfold OFF_U BKZ_EXTRA_WORDS at *; omega
    rw [hmem_slots _ hu_lt64 (by
      have hslot20_bkz : bl.lay.slot 20 ≤ bl.bkzBase := by
        unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
          FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.slot FP_L_W; omega
      have hsb_bkz : bl.lay.sb + 256 ≤ bl.bkzBase := by
        unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
          FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb; omega
      rintro (h | h)
      · unfold InRange at h; omega
      · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega)]
    exact hU
  obtain ⟨s45, r45, hpc45, hm45, hx6_45, hr45⟩ := step_mul_nat_ex (regions := regions) (s := s44)
    (idx := 1547) (rd := .x6) (rs1 := .x5) (rs2 := .x18) (a := u) (b := 8 * FP_L_W)
    (by omega) hpc44 dec_1547 hx5_u hregs44.hx18 (by decide)
  have hregs45 := fpRegs_of_ne_e hr45 (by simp [IsSReg]) hregs44
  obtain ⟨s46, r46, hpc46, hm46, hx7_46, hr46⟩ := step_lui_ex (regions := regions) (s := s45)
    (idx := 1548) (rd := .x7) (imm := 7)
    (val := ((7 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)
    (by omega) hpc45 dec_1548 (by decide) rfl
  have hregs46 := fpRegs_of_ne_e hr46 (by simp [IsSReg]) hregs45
  obtain ⟨s47, r47, hpc47, hm47, hx7_47, hr47⟩ := step_addi_bv_ex (regions := regions) (s := s46)
    (idx := 1549) (rd := .x7) (rs1 := .x7) (off := 1184)
    (v1 := ((7 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)
    (by omega) hpc46 dec_1549 (by decide) hx7_46
  have hregs47 := fpRegs_of_ne_e hr47 (by simp [IsSReg]) hregs46
  have hx7_off : s47.getReg .x7 = BitVec.ofNat 64 OFF_CENTER := by
    rw [hx7_47]
    exact lui_3_addi_3968
  obtain ⟨s48, r48, hpc48, hm48, hx10_48, hr48⟩ := step_add_nat_ex (regions := regions) (s := s47)
    (idx := 1550) (rd := .x10) (rs1 := .x28) (rs2 := .x7) (a := bl.bkzBase) (b := OFF_CENTER)
    (by omega) hpc47 dec_1550 ((hr47 .x28 (by decide)).trans ((hr46 .x28 (by decide)).trans
      ((hr45 .x28 (by decide)).trans ((hr44 .x28 (by decide)).trans hx28_43')))) hx7_off (by decide)
  have hregs48 := fpRegs_of_ne_e hr48 not_isSReg_x10_e hregs47
  obtain ⟨s49, r49, hpc49, hm49, hx10_49, hr49⟩ := step_add_nat_ex (regions := regions) (s := s48)
    (idx := 1551) (rd := .x10) (rs1 := .x10) (rs2 := .x6) (a := bl.bkzBase + OFF_CENTER)
    (b := u * (8 * FP_L_W)) (by omega) hpc48 dec_1551 hx10_48
    ((hr48 .x6 (by decide)).trans ((hr47 .x6 (by decide)).trans ((hr46 .x6 (by decide)).trans
      hx6_45))) (by decide)
  have hregs49 := fpRegs_of_ne_e hr49 not_isSReg_x10_e hregs48
  have hx10_center : s49.getReg .x10 = BitVec.ofNat 64 (bl.centerAddr u) := by
    rw [hx10_49]; unfold BkzLayout.centerAddr; rfl
  obtain ⟨s50, r50, hpc50, hm50, hx11_50, hr50⟩ := step_addi_bv_ex (regions := regions) (s := s49)
    (idx := 1552) (rd := .x11) (rs1 := .x10) (off := 0) (v1 := BitVec.ofNat 64 (bl.centerAddr u))
    (by omega) hpc49 dec_1552 (by decide) hx10_center
  have hregs50 := fpRegs_of_ne_e hr50 not_isSReg_x11_e hregs49
  have hx11_center : s50.getReg .x11 = BitVec.ofNat 64 (bl.centerAddr u) := by
    rw [hx11_50, show signExtend12 (0 : BitVec 12) = 0 by decide]; simp
  obtain ⟨s51, r51, hpc51, hm51, hx12_51, hr51⟩ := step_addi_nat_ex (regions := regions) (s := s50)
    (idx := 1553) (rd := .x12) (rs1 := .x0) (a := 0) (off := 16) (imm := 16)
    (by omega) hpc50 dec_1553 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs51 := fpRegs_of_ne_e hr51 not_isSReg_x12_e hregs50
  obtain ⟨s52, r52, hpc52, hm52, hx12_52, hr52⟩ := step_mul_nat_ex (regions := regions) (s := s51)
    (idx := 1554) (rd := .x12) (rs1 := .x12) (rs2 := .x18) (a := 16) (b := 8 * FP_L_W)
    (by omega) hpc51 dec_1554 hx12_51 hregs51.hx18 (by decide)
  have hregs52 := fpRegs_of_ne_e hr52 not_isSReg_x12_e hregs51
  obtain ⟨s53, r53, hpc53, hm53, hx12_53, hr53⟩ := step_add_nat_ex (regions := regions) (s := s52)
    (idx := 1555) (rd := .x12) (rs1 := .x22) (rs2 := .x12) (a := bl.lay.tb) (b := 16 * (8 * FP_L_W))
    (by omega) hpc52 dec_1555 hregs52.hx22 hx12_52 (by decide)
  have hregs53 := fpRegs_of_ne_e hr53 not_isSReg_x12_e hregs52
  have hx12_slot16 : s53.getReg .x12 = BitVec.ofNat 64 (bl.lay.slot 16) := by
    rw [hx12_53]; unfold FPLayout.slot; rfl
  obtain ⟨s54, r54, hpc54, hm54, hx13_54, hr54⟩ := step_addi_nat_ex (regions := regions) (s := s53)
    (idx := 1556) (rd := .x13) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc53 dec_1556 hregs53.hx9 (by decide) rfl (by decide)
  have hregs54 := fpRegs_of_ne_e hr54 (by simp [IsSReg]) hregs53
  obtain ⟨s55, r55, hpc55, hm55, hx1_55, hr55⟩ := step_jal_ex (regions := regions) (s := s54)
    (idx := 1557) (target := lbl_bi_sub) (rd := .x1) (by omega) hpc54 dec_1557
    (pc_jal_bwd (idx := 1557) (off := 2091528) (target := 151)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs55 := fpRegs_of_ne_e hr55 not_isSReg_x1_e hregs54
  have hcenter_ok := bl.center_ok (u := u) (by omega)
  have hsub_alias : bl.centerAddr u + 8 * FP_L_W ≤ bl.lay.slot 16 ∨
      bl.lay.slot 16 + 8 * FP_L_W ≤ bl.centerAddr u := Or.inr (by
    have h1 : bl.lay.slot 16 + 8 * FP_L_W ≤ bl.lay.bBase := by
      unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
    have h2 : bl.lay.bBase ≤ bl.bkzBase := by
      unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
        FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
      omega
    have h3 : bl.bkzBase ≤ bl.centerAddr u := by
      unfold BkzLayout.centerAddr; omega
    omega)
  obtain ⟨s56, r56, hpc56, hr56, hmem56, hsub56⟩ := run_bi_sub (regions := regions) (s := s55)
    (dst := bl.centerAddr u) (pa := bl.centerAddr u) (pb := bl.lay.slot 16) (L := FP_L_W) (ret := 1558)
    hcenter_ok hcenter_ok.toRead hslot16_ok.toRead (Or.inl rfl) (Or.inr hsub_alias)
    (by decide) (by omega) hpc55 hx1_55
    ((hr55 .x10 (by decide)).trans ((hr54 .x10 (by decide)).trans ((hr53 .x10 (by decide)).trans
      ((hr52 .x10 (by decide)).trans ((hr51 .x10 (by decide)).trans ((hr50 .x10 (by decide)).trans
      hx10_center))))))
    ((hr55 .x11 (by decide)).trans ((hr54 .x11 (by decide)).trans ((hr53 .x11 (by decide)).trans
      ((hr52 .x11 (by decide)).trans ((hr51 .x11 (by decide)).trans hx11_center)))))
    ((hr55 .x12 (by decide)).trans ((hr54 .x12 (by decide)).trans hx12_slot16))
    ((hr55 .x13 (by decide)).trans (by simpa using hx13_54))
  have hregs56 := FPRegs.of_leaf hr56 hregs55
  have hmem_pre : MemExcept s s56 (CenterModNoJ bl u) := by
    have h42n : MemExcept s s42 (CenterModNoJ bl u) :=
      hmem_slots.mono (fun a ha => by rcases ha with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    have h56n : MemExcept s55 s56 (CenterModNoJ bl u) :=
      MemExcept.of_memOnlyIn hmem56 (fun a ha1 ha2 => Or.inr (Or.inr ⟨ha1, ha2⟩))
    have h5 : MemExcept s42 s55 (CenterModNoJ bl u) := by
      have heq : s55.mem = s42.mem := by
        rw [hm55, hm54, hm53, hm52, hm51, hm50, hm49, hm48, hm47, hm46, hm45, hm44, hm43]
      exact MemExcept.of_mem_eq heq _
    exact h42n.trans (h5.trans h56n)
  have hcenter_val : getS s56 (bl.centerAddr u) FP_L_W =
      A - cv j * MU (pos + j) (pos + u) := by
    have hpa : getS s55 (bl.centerAddr u) FP_L_W = A := by
      rw [getS_of_mem_eq (show s55.mem = s42.mem from hm55.trans (hm54.trans (hm53.trans
        (hm52.trans (hm51.trans (hm50.trans (hm49.trans (hm48.trans (hm47.trans (hm46.trans
        (hm45.trans (hm44.trans hm43))))))))))))]
      have hmem_center : getS s42 (bl.centerAddr u) FP_L_W = getS s (bl.centerAddr u) FP_L_W := by
        apply MemExcept.getS_eq hmem_slots (bl.center_ok (u := u) (by omega)).lt_pow64
        intro v hv
        have hcenter_ge : bl.bkzBase ≤ bl.centerAddr u := by
          unfold BkzLayout.centerAddr; omega
        have hslot20_bkz : bl.lay.slot 20 ≤ bl.bkzBase := by
          have h1 : bl.lay.slot 20 ≤ bl.lay.bBase := by
            unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
          have h2 : bl.lay.bBase ≤ bl.lay.sbEnd := by
            unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
              FPLayout.btmpBase
            omega
          have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
          omega
        have hsb_bkz : bl.lay.sb + 256 ≤ bl.bkzBase := by
          unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
            FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb; omega
        intro h
        rcases h with h | h
        · simp only [InRange] at h; omega
        · simp only [MulsHdr, InRange] at h
          rcases h with h | h | h | h <;> omega
      rw [hmem_center]
      exact hacc
    have hpb : getS s55 (bl.lay.slot 16) FP_L_W = MU (pos + j) (pos + u) * cv j := by
      rw [getS_of_mem_eq (show s55.mem = s42.mem from hm55.trans (hm54.trans (hm53.trans
        (hm52.trans (hm51.trans (hm50.trans (hm49.trans (hm48.trans (hm47.trans (hm46.trans
        (hm45.trans (hm44.trans hm43))))))))))))]
      exact hslot16_val
    have hres := getS_sub_of_mod (s := s55) (s' := s56) (dst := bl.centerAddr u)
      (pa := bl.centerAddr u) (pb := bl.lay.slot 16) (M := FP_L_W) (by decide) hsub56
      (by rw [hpa, hpb, Int.mul_comm]; exact hsub.1)
      (by rw [hpa, hpb, Int.mul_comm]; exact hsub.2)
    rw [hres, hpa, hpb]
    ring
  -- 1558..1562: j := j + 1; jump back
  obtain ⟨s57, r57, hpc57, hm57, hx28_57, hr57⟩ := call_get_bkz_base bl.lay hk1 (idx := 1558)
    (by omega) hpc56 dec_1558
    (pc_jal_bwd (idx := 1558) (off := 2096700) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs56
  have hregs57 := fpRegs_of_get_bkz_base_e hr57 hregs56
  have hx28_57' : s57.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_57]; rfl
  obtain ⟨s58, r58, hpc58, hm58, hx5_58, hr58⟩ := step_ld_ex (regions := regions) (s := s57)
    (idx := 1559) (addr := bl.bkzBase + OFF_J) (by omega) hpc57 dec_1559
    (by rw [hx28_57', show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
  have hregs58 := fpRegs_of_ne_e hr58 (by simp [IsSReg]) hregs57
  have hx5_j58 : s58.getReg .x5 = BitVec.ofNat 64 j := by
    rw [hx5_58, rdW_of_mem_eq hm57]
    have hpres := hmem_pre (bl.bkzBase + OFF_J) (by unfold OFF_J BKZ_EXTRA_WORDS at *; omega)
      (centerModNoJ_disjoint_hdr bl (u := u) (by omega) (Or.inl rfl))
    rw [hpres]
    exact hJ
  obtain ⟨s59, r59, hpc59, hm59, hx5_59, hr59⟩ := step_addi_nat_ex (regions := regions) (s := s58)
    (idx := 1560) (rd := .x5) (rs1 := .x5) (a := j) (off := 1) (imm := 1)
    (by omega) hpc58 dec_1560 hx5_j58 (by decide) rfl (by decide)
  have hregs59 := fpRegs_of_ne_e hr59 (by simp [IsSReg]) hregs58
  obtain ⟨s60, r60, hpc60, hwr60, hfr60, hr60⟩ := step_sd_ex (regions := regions) (s := s59)
    (idx := 1561) (addr := bl.bkzBase + OFF_J) (by omega) hpc59 dec_1561
    (by rw [(hr59 .x28 (by decide)).trans ((hr58 .x28 (by decide)).trans hx28_57'), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hj_w.1 hj_w.2.1 hj_w.2.2
  have hregs60 : FPRegs bl.lay s60 := FPRegs.of_sregs (fun r _ => hr60 r) hregs59
  obtain ⟨s61, r61, hpc61, hm61, hr61⟩ := step_j_ex (regions := regions) (s := s60)
    (idx := 1562) (target := lbl_enum_center_lp) (off := 2096928)
    (by omega) hpc60 dec_1562
    (pc_jal_bwd (idx := 1562) (off := 2096928) (target := 1506)
      (by decide) (by decide) (by omega) (by omega))
  have hregs61 : FPRegs bl.lay s61 := FPRegs.of_sregs (fun r _ => hr61 r) hregs60
  have hmem_all : MemExcept s s61 (CenterMod bl u) := by
    have hpreC : MemExcept s s56 (CenterMod bl u) :=
      hmem_pre.mono (fun a ha => centerModNoJ_subset_centerMod bl ha)
    have h1 : MemExcept s56 s57 (CenterMod bl u) := MemExcept.of_mem_eq hm57 _
    have h2 : MemExcept s57 s58 (CenterMod bl u) := MemExcept.of_mem_eq hm58 _
    have h3 : MemExcept s58 s59 (CenterMod bl u) := MemExcept.of_mem_eq hm59 _
    have h4 : MemExcept s59 s60 (CenterMod bl u) := by
      intro a ha hnot
      apply hfr60 a ha
      intro heq
      apply hnot
      rw [heq]
      exact Or.inr (Or.inr (Or.inl rfl))
    have h5 : MemExcept s60 s61 (CenterMod bl u) := MemExcept.of_mem_eq hm61 _
    exact hpreC.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))
  refine ⟨s61, ?_, hpc61, hregs61, hmem_all, ?_, ?_, ?_, ?_, ?_⟩
  · -- cycle bound
    have hrun :=
      r1.thenDo (GuardedRunsLe.of_exact r2)
      |>.thenDo (GuardedRunsLe.of_exact r3)
      |>.thenDo (GuardedRunsLe.of_exact r4)
      |>.thenDo (GuardedRunsLe.of_exact r5)
      |>.thenDo (GuardedRunsLe.of_exact r6)
      |>.thenDo (GuardedRunsLe.of_exact r7)
      |>.thenDo (GuardedRunsLe.of_exact r8)
      |>.thenDo (GuardedRunsLe.of_exact r9)
      |>.thenDo (GuardedRunsLe.of_exact r10)
      |>.thenDo (GuardedRunsLe.of_exact r11)
      |>.thenDo (GuardedRunsLe.of_exact r12)
      |>.thenDo (GuardedRunsLe.of_exact r13)
      |>.thenDo (GuardedRunsLe.of_exact r14)
      |>.thenDo (GuardedRunsLe.of_exact r15)
      |>.thenDo (GuardedRunsLe.of_exact r16)
      |>.thenDo (GuardedRunsLe.of_exact r17)
      |>.thenDo (GuardedRunsLe.of_exact r18)
      |>.thenDo (GuardedRunsLe.of_exact r19)
      |>.thenDo r20
      |>.thenDo r21
      |>.thenDo (GuardedRunsLe.of_exact r22)
      |>.thenDo (GuardedRunsLe.of_exact r23)
      |>.thenDo (GuardedRunsLe.of_exact r24)
      |>.thenDo (GuardedRunsLe.of_exact r25)
      |>.thenDo (GuardedRunsLe.of_exact r26)
      |>.thenDo (GuardedRunsLe.of_exact r27)
      |>.thenDo (GuardedRunsLe.of_exact r28)
      |>.thenDo (GuardedRunsLe.of_exact r29)
      |>.thenDo (GuardedRunsLe.of_exact r30)
      |>.thenDo (GuardedRunsLe.of_exact r31)
      |>.thenDo r32
      |>.thenDo (GuardedRunsLe.of_exact r33)
      |>.thenDo (GuardedRunsLe.of_exact r34)
      |>.thenDo (GuardedRunsLe.of_exact r35)
      |>.thenDo (GuardedRunsLe.of_exact r36)
      |>.thenDo (GuardedRunsLe.of_exact r37)
      |>.thenDo (GuardedRunsLe.of_exact r38)
      |>.thenDo (GuardedRunsLe.of_exact r39)
      |>.thenDo (GuardedRunsLe.of_exact r40)
      |>.thenDo (GuardedRunsLe.of_exact r41)
      |>.thenDo r42
      |>.thenDo r43
      |>.thenDo (GuardedRunsLe.of_exact r44)
      |>.thenDo (GuardedRunsLe.of_exact r45)
      |>.thenDo (GuardedRunsLe.of_exact r46)
      |>.thenDo (GuardedRunsLe.of_exact r47)
      |>.thenDo (GuardedRunsLe.of_exact r48)
      |>.thenDo (GuardedRunsLe.of_exact r49)
      |>.thenDo (GuardedRunsLe.of_exact r50)
      |>.thenDo (GuardedRunsLe.of_exact r51)
      |>.thenDo (GuardedRunsLe.of_exact r52)
      |>.thenDo (GuardedRunsLe.of_exact r53)
      |>.thenDo (GuardedRunsLe.of_exact r54)
      |>.thenDo (GuardedRunsLe.of_exact r55)
      |>.thenDo r56
      |>.thenDo r57
      |>.thenDo (GuardedRunsLe.of_exact r58)
      |>.thenDo (GuardedRunsLe.of_exact r59)
      |>.thenDo (GuardedRunsLe.of_exact r60)
      |>.thenDo (GuardedRunsLe.of_exact r61)
    exact hrun.mono (by unfold FP_L_W FP_L_MU BKZ_BETA at *; omega)
      (by unfold FP_L_W FP_L_MU BKZ_BETA at *; omega)
  · rw [rdW_of_mem_eq hm61, hwr60, hx5_59]
  · have hlt : bl.bkzBase + OFF_M < 2 ^ 64 := by unfold OFF_M BKZ_EXTRA_WORDS at *; omega
    have hpres := hmem_pre (bl.bkzBase + OFF_M) hlt
      (centerModNoJ_disjoint_hdr bl (u := u) (by omega) (Or.inr (Or.inl rfl)))
    rw [rdW_of_mem_eq hm61, hfr60 _ hlt (by unfold OFF_M OFF_J; omega),
        rdW_of_mem_eq (hm59.trans (hm58.trans hm57)), hpres]
    exact hM
  · have hlt : bl.bkzBase + OFF_U < 2 ^ 64 := by unfold OFF_U BKZ_EXTRA_WORDS at *; omega
    have hpres := hmem_pre (bl.bkzBase + OFF_U) hlt
      (centerModNoJ_disjoint_hdr bl (u := u) (by omega) (Or.inr (Or.inr (Or.inl rfl))))
    rw [rdW_of_mem_eq hm61, hfr60 _ hlt (by unfold OFF_U OFF_J; omega),
        rdW_of_mem_eq (hm59.trans (hm58.trans hm57)), hpres]
    exact hU
  · have hlt : bl.bkzBase + OFF_POS < 2 ^ 64 := by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega
    have hpres := hmem_pre (bl.bkzBase + OFF_POS) hlt
      (centerModNoJ_disjoint_hdr bl (u := u) (by omega) (Or.inr (Or.inr (Or.inr rfl))))
    rw [rdW_of_mem_eq hm61, hfr60 _ hlt (by unfold OFF_POS OFF_J; omega),
        rdW_of_mem_eq (hm59.trans (hm58.trans hm57)), hpres]
    exact hP
  · have hget : getS s60 (bl.centerAddr u) FP_L_W = getS s59 (bl.centerAddr u) FP_L_W := by
      apply getS_congr
      intro i hi
      apply hfr60
      · have hc := (bl.center_ok (u := u) (by omega)).lt_pow64
        unfold FP_L_W at hi hc
        omega
      · intro heq
        unfold BkzLayout.centerAddr OFF_CENTER OFF_J BKZ_BETA FP_L_W at *
        omega
    rw [getS_of_mem_eq hm61, hget]
    have hmem59_56 : s59.mem = s56.mem := by rw [hm59, hm58, hm57]
    rw [getS_of_mem_eq hmem59_56]
    exact hcenter_val

-- =====================================================================
-- 6b. `enum_center_lp_loop` (`1506..1562 → 1563`)
-- =====================================================================

private theorem centerMod_subset_enumLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a : Nat} (hu : u < BKZ_BETA) (ha : CenterMod bl u a) :
    EnumLoopMod bl a := by
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  rcases ha with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [h]; unfold OFF_FOUND OFF_J; omega,
      by rw [h]; unfold BkzLayout.bkzEnd OFF_J BKZ_EXTRA_WORDS; omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp only [InRange, BkzLayout.centerAddr, OFF_FOUND,
      OFF_CENTER, BKZ_BETA, FP_L_W] at h ⊢; omega,
      by simp only [InRange, BkzLayout.centerAddr, BkzLayout.bkzEnd, OFF_CENTER,
        BKZ_BETA, FP_L_W, BKZ_EXTRA_WORDS] at h hu ⊢; omega⟩))

private theorem enum_center_lp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos u m : Nat} {MU : Nat → Nat → Int} {cv : Nat → Int}
    (hm : m ≤ BKZ_BETA) (hpos : pos + m ≤ k)
    (hcv_bnd : ∀ t, u < t → t < m → |cv t| < 2 ^ 29)
    (hMU_bnd : ∀ t, u < t → t < m → |MU (pos + t) (pos + u)| < 2 ^ (FP_P + 2)) :
    ∀ (rem j : Nat) (A : Int) (s : State),
      j + rem = m → u < j →
      |A| ≤ (j - (u + 1) : Int) * (2 ^ 29 * 2 ^ (FP_P + 2)) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_center_lp) →
      FPRegs bl.lay s →
      rdW s (bl.bkzBase + OFF_J) = BitVec.ofNat 64 j →
      rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m →
      rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u →
      rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      (∀ t, j ≤ t → t < m → rdW s (bl.cAddr t) = BitVec.ofInt 64 (cv t)) →
      (∀ t, j ≤ t → t < m → getS s (bl.lay.muAddr (pos + t) (pos + u)) FP_L_MU = MU (pos + t) (pos + u)) →
      getS s (bl.centerAddr u) FP_L_W = A →
      ∃ sf : State,
        GuardedRunsLe regions s sf (rem * 204000 + 20) (rem * 204000 + 20) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_center_done) ∧
        FPRegs bl.lay sf ∧
        MemExcept s sf (CenterMod bl u) ∧
        getS sf (bl.centerAddr u) FP_L_W =
          A - ∑ t ∈ Finset.Ico j m, cv t * MU (pos + t) (pos + u) := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt := bl.hbkz_lt
  have hj_w := bl.hdr_word_ok (w := 7) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro j A s hjm huj _ hpc hregs hJ hM hU hP _ _ hacc
    have hjeq : j = m := by omega
    subst j
    have hm63 : m < 2 ^ 63 := by unfold BKZ_BETA at hm; omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1506)
      (by omega) hpc dec_1506
      (pc_jal_bwd (idx := 1506) (off := 2096908) (target := 1445)
        (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
    have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1507) (addr := bl.bkzBase + OFF_J) (by omega) hpc1 dec_1507
      (by rw [hx28_1', show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl,
              bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1508) (addr := bl.bkzBase + OFF_M) (by omega) hpc2 dec_1508
      (by rw [(hr2 .x28 (by decide)).trans hx28_1', show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl,
              bv64_add_sext12_nat (by decide)]; rfl)
      hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
    have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 m := by
      rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1]; exact hJ
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 m := by
      rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1)]; exact hM
    have hslt : (BitVec.ofNat 64 m).slt (BitVec.ofNat 64 m) = false :=
      bv64_bge_true_of_ge le_rfl hm63
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 1509) (target := lbl_enum_center_done) (by omega) hpc3 dec_1509
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_3, hx6_3', hslt, hpc3]
        exact congrArg s3.setPC (pc_branch_fwd (idx := 1509) (off := 216)
          (target := 1563) (by decide) (by omega)))
    have hregs4 : FPRegs bl.lay s4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
    have hmeq : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    refine ⟨s4, (r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
      |>.thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, hregs4, MemExcept.of_mem_eq hmeq _, ?_⟩
    rw [getS_of_mem_eq hmeq, hacc]; simp
  | succ rem ih =>
    intro j A s hjm huj hA hpc hregs hJ hM hU hP hc_eq hMU_eq hacc
    have hjm_lt : j < m := by omega
    have hcv_j := hcv_bnd j huj hjm_lt
    have hMU_j := hMU_bnd j huj hjm_lt
    have hprod_abs : |cv j * MU (pos + j) (pos + u)| < 2 ^ 29 * 2 ^ (FP_P + 2) := by
      rw [abs_mul]
      exact mul_lt_mul_of_nonneg hcv_j hMU_j (abs_nonneg _) (abs_nonneg _)
    have hpow_fit : (36 : Int) * (2 ^ 29 * 2 ^ (FP_P + 2)) < 2 ^ (64 * FP_L_W - 1) := by
      have h1 : (36 : Int) * (2 ^ 29 * 2 ^ (FP_P + 2)) ≤ 2 ^ 6 * (2 ^ 29 * 2 ^ (FP_P + 2)) := by
        have : (0 : Int) ≤ 2 ^ 29 * 2 ^ (FP_P + 2) := by positivity
        linarith
      have h2 : (2 : Int) ^ 6 * (2 ^ 29 * 2 ^ (FP_P + 2)) = 2 ^ (FP_P + 37) := by
        have hexp : 6 + (29 + (FP_P + 2)) = FP_P + 37 := by omega
        rw [← pow_add, ← pow_add, hexp]
      have h3 : (2 : Int) ^ (FP_P + 37) < 2 ^ (64 * FP_L_W - 1) :=
        pow_lt_pow_right₀ (by norm_num) (by unfold FP_P FP_L_W; decide)
      omega
    have hprod_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ cv j * MU (pos + j) (pos + u) ∧
        cv j * MU (pos + j) (pos + u) < 2 ^ (64 * FP_L_W - 1) := by
      rw [abs_lt] at hprod_abs
      have hpos_p : (0 : Int) < 2 ^ 29 * 2 ^ (FP_P + 2) := by positivity
      omega
    have hnext_abs : |A - cv j * MU (pos + j) (pos + u)| ≤
        ((j + 1) - (u + 1) : Int) * (2 ^ 29 * 2 ^ (FP_P + 2)) := by
      have htri := abs_sub A (cv j * MU (pos + j) (pos + u))
      have hstep : (j - (u + 1) : Int) * (2 ^ 29 * 2 ^ (FP_P + 2)) + 2 ^ 29 * 2 ^ (FP_P + 2) =
          ((j + 1) - (u + 1) : Int) * (2 ^ 29 * 2 ^ (FP_P + 2)) := by ring
      linarith
    have hsub_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ A - cv j * MU (pos + j) (pos + u) ∧
        A - cv j * MU (pos + j) (pos + u) < 2 ^ (64 * FP_L_W - 1) := by
      have hle26 : ((j + 1) - (u + 1) : Int) ≤ 36 := by unfold BKZ_BETA at hm; omega
      have hpos_p : (0 : Int) ≤ 2 ^ 29 * 2 ^ (FP_P + 2) := by positivity
      have hmul26 : ((j + 1) - (u + 1) : Int) * (2 ^ 29 * 2 ^ (FP_P + 2)) ≤
          36 * (2 ^ 29 * 2 ^ (FP_P + 2)) := mul_le_mul_of_nonneg_right hle26 hpos_p
      rw [abs_le] at hnext_abs
      omega
    have hcv64 : -(2 ^ 63 : Int) ≤ cv j ∧ cv j < 2 ^ 63 := by
      rw [abs_lt] at hcv_j; omega
    obtain ⟨s1, r1, hpc1, hregs1, hmem1, hJ1, hM1, hU1, hP1, hacc1⟩ :=
      enum_center_iter bl hm huj hjm_lt hpos hcv64 hprod_fit hsub_fit
        hpc hregs hJ hM hU hP (hc_eq j le_rfl hjm_lt) (hMU_eq j le_rfl hjm_lt) hacc
    have hc_eq1 : ∀ t, j + 1 ≤ t → t < m → rdW s1 (bl.cAddr t) = BitVec.ofInt 64 (cv t) := by
      intro t ht1 ht2
      have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
      have hlt64 : bl.cAddr t < 2 ^ 64 := by
        unfold BkzLayout.cAddr OFF_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega
      rw [hmem1 _ hlt64 (centerMod_disjoint_c bl (u := u) (t := t) (by omega) (by omega))]
      exact hc_eq t (by omega) ht2
    have hMU_eq1 : ∀ t, j + 1 ≤ t → t < m →
        getS s1 (bl.lay.muAddr (pos + t) (pos + u)) FP_L_MU = MU (pos + t) (pos + u) := by
      intro t ht1 ht2
      rw [MemExcept.getS_eq hmem1
        (bl.lay.muAddr_ok (a := pos + t) (b := pos + u) (by omega) (by omega)).lt_pow64
        (fun w hw => centerMod_disjoint_mu bl (u := u) (a := pos + t) (b := pos + u)
          (by omega) (by omega) hw (by omega))]
      exact hMU_eq t (by omega) ht2
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, haccf⟩ :=
      ih (j + 1) (A - cv j * MU (pos + j) (pos + u)) s1 (by omega) (by omega) hnext_abs
        hpc1 hregs1 hJ1 hM1 hU1 hP1 hc_eq1 hMU_eq1 hacc1
    refine ⟨sf, (r1.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hmem1.trans hmemf, ?_⟩
    rw [haccf, Finset.sum_eq_sum_Ico_succ_bot hjm_lt]
    ring

-- =====================================================================
-- 6c. `enum_next_c_step` (`1749..1757 → 1623`) & `enum_backtrack_step` (`1758..1766`)
-- =====================================================================

private theorem enum_next_c_step {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u : Nat} {cu : Int}
    (hu : u < BKZ_BETA)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_next_c))
    (hregs : FPRegs bl.lay s)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u)
    (hcu : rdW s (bl.cAddr u) = BitVec.ofInt 64 cu) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 25 25 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_try_c) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (fun a => a = bl.cAddr u) ∧
      rdW sf (bl.cAddr u) = BitVec.ofInt 64 (cu + 1) := by
  have hk1 := bl.lay.hk1
  have hbkz_lt := bl.hbkz_lt
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hcu_w := bl.c_word_ok hu
  have hu8 : 8 * u < 2 ^ 64 := by unfold BKZ_BETA at hu; omega
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1749)
    (by omega) hpc dec_1749
    (pc_jal_bwd (idx := 1749) (off := 2095936) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1750) (addr := bl.bkzBase + OFF_U) (by omega) hpc1 dec_1750
    (by rw [hx28_1', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  have hx5_u : s2.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_2, rdW_of_mem_eq hm1]; exact hU
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_slli3_nat_ex (regions := regions) (s := s2)
    (idx := 1751) (rd := .x5) (rs1 := .x5) (a := u)
    (by omega) hpc2 dec_1751 hx5_u (by omega) (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
    (idx := 1752) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_C) (imm := 128)
    (by omega) hpc3 dec_1752 ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1'))
    (by decide) rfl (by decide)
  have hregs4 := fpRegs_of_ne_e hr4 (by simp [IsSReg]) hregs3
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_add_nat_ex (regions := regions) (s := s4)
    (idx := 1753) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + OFF_C) (b := 8 * u)
    (by omega) hpc4 dec_1753 hx6_4 ((hr4 .x5 (by decide)).trans hx5_3) (by decide)
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  have hx6_cu : s5.getReg .x6 = BitVec.ofNat 64 (bl.cAddr u) := by
    rw [hx6_5]; unfold BkzLayout.cAddr; rfl
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 1754) (addr := bl.cAddr u) (by omega) hpc5 dec_1754
    (by rw [hx6_cu, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hcu_w.toRead.1 hcu_w.toRead.2.1 hcu_w.toRead.2.2 (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 (by simp [IsSReg]) hregs5
  have hmeq6 : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hx7_cu : s6.getReg .x7 = BitVec.ofInt 64 cu := by
    rw [hx7_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))]; exact hcu
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_addi_bv_ex (regions := regions) (s := s6)
    (idx := 1755) (rd := .x7) (rs1 := .x7) (off := 1) (v1 := BitVec.ofInt 64 cu)
    (by omega) hpc6 dec_1755 (by decide) hx7_cu
  have hregs7 := fpRegs_of_ne_e hr7 (by simp [IsSReg]) hregs6
  have hx7_inc : s7.getReg .x7 = BitVec.ofInt 64 (cu + 1) := by
    rw [hx7_7, show signExtend12 (1 : BitVec 12) = BitVec.ofInt 64 1 by decide]
    rw [← BitVec.ofInt_add]
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
    (idx := 1756) (addr := bl.cAddr u) (by omega) hpc7 dec_1756
    (by rw [(hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_cu),
            show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hcu_w.1 hcu_w.2.1 hcu_w.2.2
  have hregs8 : FPRegs bl.lay s8 := FPRegs.of_sregs (fun r _ => hr8 r) hregs7
  obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
    (idx := 1757) (target := lbl_enum_try_c) (off := 2096616)
    (by omega) hpc8 dec_1757
    (pc_jal_bwd (idx := 1757) (off := 2096616) (target := 1623)
      (by decide) (by decide) (by omega) (by omega))
  have hregs9 : FPRegs bl.lay s9 := FPRegs.of_sregs (fun r _ => hr9 r) hregs8
  have hmem : MemExcept s s9 (fun a => a = bl.cAddr u) := by
    have hmeq7 : s7.mem = s.mem := hm7.trans hmeq6
    intro a ha hne
    rw [rdW_of_mem_eq hm9, hfr8 a ha hne, rdW_of_mem_eq hmeq7]
  have hrun := r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
    |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
    |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
  refine ⟨s9, hrun.mono (by omega) (by omega), hpc9, hregs9, hmem, ?_⟩
  rw [rdW_of_mem_eq hm9, hwr8, hx7_inc]

private theorem enum_backtrack_lt_step {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u m : Nat}
    (hm : m ≤ BKZ_BETA) (hu1 : u + 1 < m)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_backtrack))
    (hregs : FPRegs bl.lay s)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u)
    (hM : rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 25 25 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_next_c) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (fun a => a = bl.bkzBase + OFF_U) ∧
      rdW sf (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (u + 1) := by
  have hk1 := bl.lay.hk1
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  have hm63 : m < 2 ^ 63 := by unfold BKZ_BETA at hm; omega
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1758)
    (by omega) hpc dec_1758
    (pc_jal_bwd (idx := 1758) (off := 2095900) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1759) (addr := bl.bkzBase + OFF_U) (by omega) hpc1 dec_1759
    (by rw [hx28_1', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  have hx5_u : s2.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_2, rdW_of_mem_eq hm1]; exact hU
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
    (idx := 1760) (rd := .x5) (rs1 := .x5) (a := u) (off := 1) (imm := 1)
    (by omega) hpc2 dec_1760 hx5_u (by decide) rfl (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
    (idx := 1761) (addr := bl.bkzBase + OFF_U) (by omega) hpc3 dec_1761
    (by rw [(hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1'),
            show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.1 hu_w.2.1 hu_w.2.2
  have hregs4 : FPRegs bl.lay s4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 1762) (addr := bl.bkzBase + OFF_M) (by omega) hpc4 dec_1762
    (by rw [(hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1')),
            show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  have hx5_5 : s5.getReg .x5 = BitVec.ofNat 64 (u + 1) :=
    (hr5 .x5 (by decide)).trans ((hr4 .x5).trans hx5_3)
  have hx6_5' : s5.getReg .x6 = BitVec.ofNat 64 m := by
    rw [hx6_5, hfr4 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_M OFF_U; omega),
        rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
    exact hM
  have hslt : (BitVec.ofNat 64 (u + 1)).slt (BitVec.ofNat 64 m) = true :=
    bv64_bge_false_of_lt hu1 hm63
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_br_ex (regions := regions) (s := s5)
    (idx := 1763) (target := lbl_enum_next_c) (by omega) hpc5 dec_1763
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by
      dsimp only [execInstrBr]
      rw [hx5_5, hx6_5', hslt, hpc5]
      simp only [ite_true]
      exact congrArg s5.setPC (pc_branch_bwd (idx := 1763) (off := 8136)
        (target := 1749) (by decide) (by decide) (by omega) (by omega)))
  have hregs6 : FPRegs bl.lay s6 := FPRegs.of_sregs (fun r _ => hr6 r) hregs5
  have hmem : MemExcept s s6 (fun a => a = bl.bkzBase + OFF_U) := by
    intro a ha hne
    rw [rdW_of_mem_eq (hm6.trans hm5), hfr4 a ha hne, rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
  have hrun := r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
    |>.thenDo (GuardedRunsLe.of_exact r6)
  refine ⟨s6, hrun.mono (by omega) (by omega), hpc6, hregs6, hmem, ?_⟩
  rw [rdW_of_mem_eq (hm6.trans hm5), hwr4, hx5_3]

private theorem enum_backtrack_done_step {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {m found ret : Nat}
    (hm1 : 1 ≤ m) (hm : m ≤ BKZ_BETA) (hret : 4096 + 4 * ret < 2 ^ 64)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_backtrack))
    (hregs : FPRegs bl.lay s)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (m - 1))
    (hM : rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m)
    (hF : rdW s (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 found)
    (hRA : rdW s (bl.bkzBase + OFF_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 25 25 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (fun a => a = bl.bkzBase + OFF_U) ∧
      sf.getReg .x10 = BitVec.ofNat 64 found := by
  have hk1 := bl.lay.hk1
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  have hf_w := bl.hdr_word_ok (w := 5) (by decide)
  have hra_w := bl.hdr_word_ok (w := 1) (by decide)
  have hm63 : m < 2 ^ 63 := by unfold BKZ_BETA at hm; omega
  obtain ⟨s1, r1, hpc1, hm1', hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1758)
    (by omega) hpc dec_1758
    (pc_jal_bwd (idx := 1758) (off := 2095900) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1759) (addr := bl.bkzBase + OFF_U) (by omega) hpc1 dec_1759
    (by rw [hx28_1', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  have hx5_u : s2.getReg .x5 = BitVec.ofNat 64 (m - 1) := by
    rw [hx5_2, rdW_of_mem_eq hm1']; exact hU
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
    (idx := 1760) (rd := .x5) (rs1 := .x5) (a := m - 1) (off := 1) (imm := 1)
    (by omega) hpc2 dec_1760 hx5_u (by decide) rfl (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  have hx5_m : s3.getReg .x5 = BitVec.ofNat 64 m := by
    rw [hx5_3, show m - 1 + 1 = m by omega]
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
    (idx := 1761) (addr := bl.bkzBase + OFF_U) (by omega) hpc3 dec_1761
    (by rw [(hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1'),
            show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.1 hu_w.2.1 hu_w.2.2
  have hregs4 : FPRegs bl.lay s4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
  have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1'))
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 1762) (addr := bl.bkzBase + OFF_M) (by omega) hpc4 dec_1762
    (by rw [hx28_4, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  have hx5_5 : s5.getReg .x5 = BitVec.ofNat 64 m :=
    (hr5 .x5 (by decide)).trans ((hr4 .x5).trans hx5_m)
  have hx6_5' : s5.getReg .x6 = BitVec.ofNat 64 m := by
    rw [hx6_5, hfr4 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_M OFF_U; omega),
        rdW_of_mem_eq (hm3.trans (hm2.trans hm1'))]
    exact hM
  have hslt : (BitVec.ofNat 64 m).slt (BitVec.ofNat 64 m) = false :=
    bv64_bge_true_of_ge le_rfl hm63
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_br_ex (regions := regions) (s := s5)
    (idx := 1763) (target := 1764) (by omega) hpc5 dec_1763
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by
      dsimp only [execInstrBr]
      rw [hx5_5, hx6_5', hslt, hpc5]
      simp only [Bool.false_eq_true, ite_false]
      exact congrArg s5.setPC (pc_add4 1763))
  have hregs6 : FPRegs bl.lay s6 := FPRegs.of_sregs (fun r _ => hr6 r) hregs5
  have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr6 .x28).trans ((hr5 .x28 (by decide)).trans hx28_4)
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
    (idx := 1764) (addr := bl.bkzBase + OFF_FOUND) (by omega) hpc6 dec_1764
    (by rw [hx28_6, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hf_w.toRead.1 hf_w.toRead.2.1 hf_w.toRead.2.2 (by decide)
  have hregs7 := fpRegs_of_ne_e hr7 not_isSReg_x10_e hregs6
  obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
    (idx := 1765) (addr := bl.bkzBase + OFF_RA_SUB) (by omega) hpc7 dec_1765
    (by rw [(hr7 .x28 (by decide)).trans hx28_6, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hra_w.toRead.1 hra_w.toRead.2.1 hra_w.toRead.2.2 (by decide)
  have hregs8 := fpRegs_of_ne_e hr8 not_isSReg_x1_e hregs7
  have hx1_ret : s8.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hx1_8, rdW_of_mem_eq (hm7.trans (hm6.trans hm5)),
        hfr4 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_SUB OFF_U; omega),
        rdW_of_mem_eq (hm3.trans (hm2.trans hm1'))]
    exact hRA
  obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_ret_reg_ex (regions := regions) (s := s8)
    (idx := 1766) (rs1 := .x1) (target := ret)
    (by omega) hpc8 dec_1766 hx1_ret hret
  have hregs9 : FPRegs bl.lay s9 := FPRegs.of_sregs (fun r _ => hr9 r) hregs8
  have hmem : MemExcept s s9 (fun a => a = bl.bkzBase + OFF_U) := by
    intro a ha hne
    rw [rdW_of_mem_eq (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5)))),
        hfr4 a ha hne, rdW_of_mem_eq (hm3.trans (hm2.trans hm1'))]
  have hrun := r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
    |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
    |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
  refine ⟨s9, hrun.mono (by omega) (by omega), hpc9, hregs9, hmem, ?_⟩
  rw [hr9 .x10, hr8 .x10 (by decide), hx10_7, rdW_of_mem_eq (hm6.trans hm5),
      hfr4 _ (by unfold OFF_FOUND BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_FOUND OFF_U; omega),
      rdW_of_mem_eq (hm3.trans (hm2.trans hm1'))]
  exact hF

-- =====================================================================
-- 7. Footprint Predicates & Limb Helpers for `enum_enter` / `enum_try_c`
-- =====================================================================

private theorem getU_eq_toNat_of_getS {s : State} {ptr L : Nat} {v : Int}
    (hv : getS s ptr L = v) (hnn : 0 ≤ v) : getU s ptr L = v.toNat := by
  have hlt := getU_lt s ptr L
  simp only [getS] at hv
  split_ifs at hv with h
  · omega
  · exfalso; omega

private theorem rdW_eq_of_getU_lt64 {s : State} {ptr L : Nat} (hL : 1 ≤ L)
    (hlt : getU s ptr L < 2 ^ 64) : rdW s ptr = BitVec.ofNat 64 (getU s ptr L) := by
  have h1 := getU_split s ptr 1 (L - 1)
  rw [show 1 + (L - 1) = L by omega, getU_succ, getU_zero] at h1
  simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.one_mul, Nat.mul_one] at h1
  have hhi0 : getU s (ptr + 8) (L - 1) = 0 := by omega
  have hto : (rdW s ptr).toNat = getU s ptr L := by omega
  apply BitVec.eq_of_toNat_eq
  rw [hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem getS_zero_lo_set_hi {s : State} {ptr : Nat} {x : Int}
    (hlo : getU s ptr FP_P_WORDS = 0)
    (hhi : getS s (ptr + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) = x) :
    getS s ptr FP_L_W = x * (2 : Int) ^ FP_P := by
  have hsplit := getU_split s ptr FP_P_WORDS (FP_L_W - FP_P_WORDS)
  have hsum : FP_P_WORDS + (FP_L_W - FP_P_WORDS) = FP_L_W := by decide
  rw [hsum, hlo, Nat.zero_add] at hsplit
  have hP : 64 * FP_P_WORDS = FP_P := rfl
  have hmul_pow : (2 : Nat) ^ (64 * FP_L_W) = 2 ^ FP_P * 2 ^ (64 * (FP_L_W - FP_P_WORDS)) := by
    have hexp : FP_P + 64 * (FP_L_W - FP_P_WORDS) = 64 * FP_L_W := by unfold FP_P FP_L_W FP_P_WORDS; decide
    rw [← pow_add, hexp]
  have hhalf_pow : (2 : Nat) ^ (64 * FP_L_W - 1) = 2 ^ FP_P * 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
    have hexp : FP_P + (64 * (FP_L_W - FP_P_WORDS) - 1) = 64 * FP_L_W - 1 := by unfold FP_P FP_L_W FP_P_WORDS; decide
    rw [← pow_add, hexp]
  have hP_pos : 0 < 2 ^ FP_P := by positivity
  simp only [getS] at hhi ⊢
  rw [hsplit, hhalf_pow, hmul_pow]
  have hiff : 2 ^ (64 * FP_P_WORDS) * getU s (ptr + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) <
      2 ^ FP_P * 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) ↔
      getU s (ptr + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
    rw [hP]; exact Nat.mul_lt_mul_left hP_pos
  simp only [hiff]
  split_ifs at hhi ⊢
  · rw [← hhi, hP]; push_cast; ring
  · rw [← hhi, hP]; push_cast; ring

/-- Footprint of `enum_enter` at level `u`: slots, `MulsHdr`, `DivHdr`, `OFF_J`, `c/lo/hi/center[u]`. -/
def EnterMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (u a : Nat) : Prop :=
  InRange a bl.lay.tb (bl.lay.slot 20) ∨ MulsHdr bl.lay.sb a ∨ DivHdr bl.lay.sb a ∨
  a = bl.bkzBase + OFF_J ∨ a = bl.cAddr u ∨ a = bl.loAddr u ∨ a = bl.hiAddr u ∨
  InRange a (bl.centerAddr u) (bl.centerAddr u + 8 * FP_L_W)

/-- Footprint of `enum_try_c` at level `u`: slots, `MulsHdr`, `rho[u]`, and `OFF_U`. -/
def TryMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (u a : Nat) : Prop :=
  InRange a bl.lay.tb (bl.lay.slot 20) ∨ MulsHdr bl.lay.sb a ∨
  a = bl.bkzBase + OFF_U ∨ InRange a (bl.rhoAddr u) (bl.rhoAddr u + 8 * FP_L_W)

/-- Footprint of the entire DFS subtree rooted at level `u`: only touches level `≤ u` arrays,
plus `found`, `best_c`, `R_cur`, `OFF_U`, `OFF_J`, and scratch slots. -/
def SubtreeMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (u a : Nat) : Prop :=
  InRange a bl.lay.tb (bl.lay.slot 20) ∨ MulsHdr bl.lay.sb a ∨ DivHdr bl.lay.sb a ∨
  a = bl.bkzBase + OFF_FOUND ∨ a = bl.bkzBase + OFF_U ∨ a = bl.bkzBase + OFF_J ∨
  InRange a (bl.bkzBase + OFF_BEST_C) (bl.bkzBase + OFF_BEST_C + 8 * BKZ_BETA) ∨
  InRange a bl.rCurAddr (bl.rCurAddr + 8 * FP_L_W) ∨
  (∃ t ≤ u, a = bl.cAddr t ∨ a = bl.loAddr t ∨ a = bl.hiAddr t ∨
    InRange a (bl.rhoAddr t) (bl.rhoAddr t + 8 * FP_L_W) ∨
    InRange a (bl.centerAddr t) (bl.centerAddr t + 8 * FP_L_W))

private theorem sb256_le_bkzBase {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) : bl.lay.sb + 256 ≤ bl.bkzBase := by
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  rw [hbkz, bl.lay.sbEnd_eq]
  have h : 32 ≤ 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
      3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU := by omega
  omega

private theorem slot20_le_bBase {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) : bl.lay.slot 20 ≤ bl.lay.bBase := by
  unfold FPLayout.slot FPLayout.bBase FP_L_W; omega

private theorem bBase_le_bkzBase {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) : bl.lay.bBase ≤ bl.bkzBase := by
  unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
    FPLayout.rBase FPLayout.dBase FPLayout.btmpBase; omega

private theorem slot20_le_bkzBase {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) : bl.lay.slot 20 ≤ bl.bkzBase :=
  le_trans (slot20_le_bBase bl) (bBase_le_bkzBase bl)

private theorem dAddr_bounds {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {r : Nat} (hr : r < k) :
    bl.lay.bBase ≤ bl.lay.dAddr r ∧ bl.lay.dAddr r + 8 * FP_L_W ≤ bl.bkzBase := by
  have h1 : bl.lay.bBase ≤ bl.lay.dBase := by
    unfold FPLayout.dBase FPLayout.btmpBase; omega
  have h2 : bl.lay.dAddr r + 8 * FP_L_W ≤ bl.lay.rBase := by
    unfold FPLayout.dAddr FPLayout.rBase
    have hmul := Nat.mul_le_mul_right (8 * FP_L_W) (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at hmul; omega
  have h3 : bl.lay.rBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase; omega
  exact ⟨by unfold FPLayout.dAddr; omega, by omega⟩

private theorem centerMod_subset_enterMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a : Nat} (ha : CenterMod bl u a) : EnterMod bl u a := by
  rcases ha with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

private theorem enterMod_subset_subtreeMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a : Nat} (ha : EnterMod bl u a) : SubtreeMod bl u a := by
  rcases ha with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, le_rfl, Or.inl h⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, le_rfl, Or.inr (Or.inl h)⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, le_rfl, Or.inr (Or.inr (Or.inl h))⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, le_rfl, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩)))))))

private theorem tryMod_subset_subtreeMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a : Nat} (ha : TryMod bl u a) : SubtreeMod bl u a := by
  rcases ha with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, le_rfl, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩)))))))

private theorem subtreeMod_mono {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u1 u2 a : Nat} (hle : u1 ≤ u2) (ha : SubtreeMod bl u1 a) :
    SubtreeMod bl u2 a := by
  rcases ha with h | h | h | h | h | h | h | h | ⟨t, ht, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, le_trans ht hle, h⟩)))))))

private theorem subtreeMod_subset_enumLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a : Nat} (hu : u < BKZ_BETA) (ha : SubtreeMod bl u a) :
    EnumLoopMod bl a := by
  rcases ha with h | h | h | h | h | h | h | h | ⟨t, ht, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [h],
      by rw [h]; unfold BkzLayout.bkzEnd OFF_FOUND BKZ_EXTRA_WORDS; omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [h]; unfold OFF_FOUND OFF_U; omega,
      by rw [h]; unfold BkzLayout.bkzEnd OFF_U BKZ_EXTRA_WORDS; omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [h]; unfold OFF_FOUND OFF_J; omega,
      by rw [h]; unfold BkzLayout.bkzEnd OFF_J BKZ_EXTRA_WORDS; omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp only [InRange, OFF_FOUND, OFF_BEST_C] at h ⊢; omega,
      by simp only [InRange, BkzLayout.bkzEnd, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at h ⊢; omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp only [InRange, BkzLayout.rCurAddr, OFF_FOUND, OFF_R_CUR] at h ⊢; omega,
      by simp only [InRange, BkzLayout.rCurAddr, BkzLayout.bkzEnd, OFF_R_CUR, FP_L_W, BKZ_EXTRA_WORDS] at h ⊢; omega⟩))
  · rcases h with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [h]; unfold BkzLayout.cAddr OFF_FOUND OFF_C; omega,
        by rw [h]; simp only [BkzLayout.cAddr, BkzLayout.bkzEnd, OFF_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hu ht ⊢; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [h]; unfold BkzLayout.loAddr OFF_FOUND OFF_LO; omega,
        by rw [h]; simp only [BkzLayout.loAddr, BkzLayout.bkzEnd, OFF_LO, BKZ_BETA, BKZ_EXTRA_WORDS] at hu ht ⊢; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [h]; unfold BkzLayout.hiAddr OFF_FOUND OFF_HI; omega,
        by rw [h]; simp only [BkzLayout.hiAddr, BkzLayout.bkzEnd, OFF_HI, BKZ_BETA, BKZ_EXTRA_WORDS] at hu ht ⊢; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp only [InRange, BkzLayout.rhoAddr, OFF_FOUND, OFF_RHO] at h ⊢; omega,
        by simp only [InRange, BkzLayout.rhoAddr, BkzLayout.bkzEnd, OFF_RHO, FP_L_W, BKZ_BETA, BKZ_EXTRA_WORDS] at h hu ht ⊢; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp only [InRange, BkzLayout.centerAddr, OFF_FOUND, OFF_CENTER] at h ⊢; omega,
        by simp only [InRange, BkzLayout.centerAddr, BkzLayout.bkzEnd, OFF_CENTER, FP_L_W, BKZ_BETA, BKZ_EXTRA_WORDS] at h hu ht ⊢; omega⟩))

private theorem subtreeMod_disjoint_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u off : Nat}
    (hoff : off = OFF_RA_SUB ∨ off = OFF_POS ∨ off = OFF_M) :
    ¬ SubtreeMod bl u (bl.bkzBase + off) := by
  have h1 := slot20_le_bkzBase bl
  have h2 := sb256_le_bkzBase bl
  rintro (h | h | h | h | h | h | h | h | ⟨t, _, h⟩)
  · simp only [InRange] at h; omega
  · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
  · simp only [DivHdr, InRange] at h; rcases h with h | h <;> omega
  · rcases hoff with rfl | rfl | rfl <;> simp only [OFF_RA_SUB, OFF_POS, OFF_M, OFF_FOUND] at h <;> omega
  · rcases hoff with rfl | rfl | rfl <;> simp only [OFF_RA_SUB, OFF_POS, OFF_M, OFF_U] at h <;> omega
  · rcases hoff with rfl | rfl | rfl <;> simp only [OFF_RA_SUB, OFF_POS, OFF_M, OFF_J] at h <;> omega
  · simp only [InRange] at h
    rcases hoff with rfl | rfl | rfl <;> simp only [OFF_RA_SUB, OFF_POS, OFF_M, OFF_BEST_C] at h <;> omega
  · simp only [InRange, BkzLayout.rCurAddr] at h
    rcases hoff with rfl | rfl | rfl <;> simp only [OFF_RA_SUB, OFF_POS, OFF_M, OFF_R_CUR] at h <;> omega
  · rcases h with h | h | h | h | h
    · rcases hoff with rfl | rfl | rfl <;> simp only [BkzLayout.cAddr, OFF_RA_SUB, OFF_POS, OFF_M, OFF_C] at h <;> omega
    · rcases hoff with rfl | rfl | rfl <;> simp only [BkzLayout.loAddr, OFF_RA_SUB, OFF_POS, OFF_M, OFF_LO] at h <;> omega
    · rcases hoff with rfl | rfl | rfl <;> simp only [BkzLayout.hiAddr, OFF_RA_SUB, OFF_POS, OFF_M, OFF_HI] at h <;> omega
    · simp only [InRange, BkzLayout.rhoAddr] at h
      rcases hoff with rfl | rfl | rfl <;> simp only [OFF_RA_SUB, OFF_POS, OFF_M, OFF_RHO] at h <;> omega
    · simp only [InRange, BkzLayout.centerAddr] at h
      rcases hoff with rfl | rfl | rfl <;> simp only [OFF_RA_SUB, OFF_POS, OFF_M, OFF_CENTER] at h <;> omega

private theorem subtreeMod_disjoint_bBase_bkz {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a : Nat}
    (hlo : bl.lay.bBase ≤ a) (hhi : a < bl.bkzBase) : ¬ SubtreeMod bl u a := by
  have h1 := slot20_le_bBase bl
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have h2 : bl.lay.sb + 256 ≤ bl.lay.bBase := by unfold FPLayout.bBase FPLayout.tb; omega
  rintro (h | h | h | h | h | h | h | h | ⟨t, _, h⟩)
  · simp only [InRange] at h; omega
  · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
  · simp only [DivHdr, InRange] at h; rcases h with h | h <;> omega
  · omega
  · omega
  · omega
  · simp only [InRange] at h; omega
  · simp only [InRange, BkzLayout.rCurAddr] at h; omega
  · rcases h with h | h | h | h | h
    · unfold BkzLayout.cAddr at h; omega
    · unfold BkzLayout.loAddr at h; omega
    · unfold BkzLayout.hiAddr at h; omega
    · simp only [InRange, BkzLayout.rhoAddr] at h; omega
    · simp only [InRange, BkzLayout.centerAddr] at h; omega

private theorem subtreeMod_disjoint_gt {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u s_idx : Nat} (hu : u < BKZ_BETA) (hs : u < s_idx) (hsm : s_idx ≤ BKZ_BETA) :
    (s_idx < BKZ_BETA → ¬ SubtreeMod bl u (bl.cAddr s_idx) ∧
      ¬ SubtreeMod bl u (bl.loAddr s_idx) ∧ ¬ SubtreeMod bl u (bl.hiAddr s_idx) ∧
      (∀ w < FP_L_W, ¬ SubtreeMod bl u (bl.centerAddr s_idx + 8 * w))) ∧
    (∀ w < FP_L_W, ¬ SubtreeMod bl u (bl.rhoAddr s_idx + 8 * w)) := by
  have h1 := slot20_le_bkzBase bl
  have h2 := sb256_le_bkzBase bl
  constructor
  · intro hs_lt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (h | h | h | h | h | h | h | h | ⟨t, ht, h⟩)
      · simp only [InRange, BkzLayout.cAddr] at h; omega
      · simp only [MulsHdr, InRange, BkzLayout.cAddr] at h; rcases h with h | h | h | h <;> omega
      · simp only [DivHdr, InRange, BkzLayout.cAddr] at h; rcases h with h | h <;> omega
      · unfold BkzLayout.cAddr OFF_C OFF_FOUND at h; omega
      · unfold BkzLayout.cAddr OFF_C OFF_U at h; omega
      · unfold BkzLayout.cAddr OFF_C OFF_J at h; omega
      · simp only [InRange, BkzLayout.cAddr, OFF_C, OFF_BEST_C, BKZ_BETA] at h hs_lt; omega
      · simp only [InRange, BkzLayout.cAddr, BkzLayout.rCurAddr, OFF_C, OFF_R_CUR, BKZ_BETA] at h hs_lt; omega
      · rcases h with h | h | h | h | h
        · simp only [BkzLayout.cAddr] at h; omega
        · simp only [BkzLayout.cAddr, BkzLayout.loAddr, OFF_C, OFF_LO, BKZ_BETA] at h hu hs hsm hs_lt; omega
        · simp only [BkzLayout.cAddr, BkzLayout.hiAddr, OFF_C, OFF_HI, BKZ_BETA] at h hu hs hsm hs_lt; omega
        · simp only [InRange, BkzLayout.cAddr, BkzLayout.rhoAddr, OFF_C, OFF_RHO, BKZ_BETA] at h hu hs hsm hs_lt; omega
        · simp only [InRange, BkzLayout.cAddr, BkzLayout.centerAddr, OFF_C, OFF_CENTER, BKZ_BETA] at h hu hs hsm hs_lt; omega
    · rintro (h | h | h | h | h | h | h | h | ⟨t, ht, h⟩)
      · simp only [InRange, BkzLayout.loAddr] at h; omega
      · simp only [MulsHdr, InRange, BkzLayout.loAddr] at h; rcases h with h | h | h | h <;> omega
      · simp only [DivHdr, InRange, BkzLayout.loAddr] at h; rcases h with h | h <;> omega
      · simp only [BkzLayout.loAddr, OFF_LO, OFF_FOUND] at h; omega
      · simp only [BkzLayout.loAddr, OFF_LO, OFF_U] at h; omega
      · simp only [BkzLayout.loAddr, OFF_LO, OFF_J] at h; omega
      · simp only [InRange, BkzLayout.loAddr, OFF_LO, OFF_BEST_C, BKZ_BETA] at h hs_lt; omega
      · simp only [InRange, BkzLayout.loAddr, BkzLayout.rCurAddr, OFF_LO, OFF_R_CUR, BKZ_BETA] at h hs_lt; omega
      · rcases h with h | h | h | h | h
        · simp only [BkzLayout.loAddr, BkzLayout.cAddr, OFF_LO, OFF_C, BKZ_BETA] at h hu hs hsm hs_lt; omega
        · simp only [BkzLayout.loAddr] at h; omega
        · simp only [BkzLayout.loAddr, BkzLayout.hiAddr, OFF_LO, OFF_HI, BKZ_BETA] at h hu hs hsm hs_lt; omega
        · simp only [InRange, BkzLayout.loAddr, BkzLayout.rhoAddr, OFF_LO, OFF_RHO, BKZ_BETA] at h hu hs hsm hs_lt; omega
        · simp only [InRange, BkzLayout.loAddr, BkzLayout.centerAddr, OFF_LO, OFF_CENTER, BKZ_BETA] at h hu hs hsm hs_lt; omega
    · rintro (h | h | h | h | h | h | h | h | ⟨t, ht, h⟩)
      · simp only [InRange, BkzLayout.hiAddr] at h; omega
      · simp only [MulsHdr, InRange, BkzLayout.hiAddr] at h; rcases h with h | h | h | h <;> omega
      · simp only [DivHdr, InRange, BkzLayout.hiAddr] at h; rcases h with h | h <;> omega
      · simp only [BkzLayout.hiAddr, OFF_HI, OFF_FOUND] at h; omega
      · simp only [BkzLayout.hiAddr, OFF_HI, OFF_U] at h; omega
      · simp only [BkzLayout.hiAddr, OFF_HI, OFF_J] at h; omega
      · simp only [InRange, BkzLayout.hiAddr, OFF_HI, OFF_BEST_C, BKZ_BETA] at h hs_lt; omega
      · simp only [InRange, BkzLayout.hiAddr, BkzLayout.rCurAddr, OFF_HI, OFF_R_CUR, BKZ_BETA] at h hs_lt; omega
      · rcases h with h | h | h | h | h
        · simp only [BkzLayout.hiAddr, BkzLayout.cAddr, OFF_HI, OFF_C, BKZ_BETA] at h hu hs hsm hs_lt; omega
        · simp only [BkzLayout.hiAddr, BkzLayout.loAddr, OFF_HI, OFF_LO, BKZ_BETA] at h hu hs hsm hs_lt; omega
        · simp only [BkzLayout.hiAddr] at h; omega
        · simp only [InRange, BkzLayout.hiAddr, BkzLayout.rhoAddr, OFF_HI, OFF_RHO, BKZ_BETA] at h hu hs hsm hs_lt; omega
        · simp only [InRange, BkzLayout.hiAddr, BkzLayout.centerAddr, OFF_HI, OFF_CENTER, BKZ_BETA] at h hu hs hsm hs_lt; omega
    · intro w hw
      rintro (h | h | h | h | h | h | h | h | ⟨t, ht, h⟩)
      · simp only [InRange, BkzLayout.centerAddr] at h; omega
      · simp only [MulsHdr, InRange, BkzLayout.centerAddr] at h; rcases h with h | h | h | h <;> omega
      · simp only [DivHdr, InRange, BkzLayout.centerAddr] at h; rcases h with h | h <;> omega
      · simp only [BkzLayout.centerAddr, OFF_CENTER, OFF_FOUND, BKZ_BETA, FP_L_W] at h; omega
      · simp only [BkzLayout.centerAddr, OFF_CENTER, OFF_U, BKZ_BETA, FP_L_W] at h; omega
      · simp only [BkzLayout.centerAddr, OFF_CENTER, OFF_J, BKZ_BETA, FP_L_W] at h; omega
      · simp only [InRange, BkzLayout.centerAddr, OFF_CENTER, OFF_BEST_C, BKZ_BETA, FP_L_W] at h; omega
      · simp only [InRange, BkzLayout.centerAddr, BkzLayout.rCurAddr, OFF_CENTER, OFF_R_CUR, BKZ_BETA, FP_L_W] at h; omega
      · rcases h with h | h | h | h | h
        · simp only [BkzLayout.centerAddr, BkzLayout.cAddr, OFF_CENTER, OFF_C, BKZ_BETA, FP_L_W] at h hu hs hsm hs_lt; omega
        · simp only [BkzLayout.centerAddr, BkzLayout.loAddr, OFF_CENTER, OFF_LO, BKZ_BETA, FP_L_W] at h hu hs hsm hs_lt; omega
        · simp only [BkzLayout.centerAddr, BkzLayout.hiAddr, OFF_CENTER, OFF_HI, BKZ_BETA, FP_L_W] at h hu hs hsm hs_lt; omega
        · simp only [InRange, BkzLayout.centerAddr, BkzLayout.rhoAddr, OFF_CENTER, OFF_RHO, BKZ_BETA, FP_L_W] at h hu hs hsm hs_lt hw
          omega
        · simp only [InRange, BkzLayout.centerAddr, OFF_CENTER, BKZ_BETA, FP_L_W] at h hu hs hsm hs_lt hw
          omega
  · intro w hw
    rintro (h | h | h | h | h | h | h | h | ⟨t, ht, h⟩)
    · simp only [InRange, BkzLayout.rhoAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.rhoAddr] at h; rcases h with h | h | h | h <;> omega
    · simp only [DivHdr, InRange, BkzLayout.rhoAddr] at h; rcases h with h | h <;> omega
    · simp only [BkzLayout.rhoAddr, OFF_RHO, OFF_FOUND] at h; omega
    · simp only [BkzLayout.rhoAddr, OFF_RHO, OFF_U] at h; omega
    · simp only [BkzLayout.rhoAddr, OFF_RHO, OFF_J] at h; omega
    · simp only [InRange, BkzLayout.rhoAddr, OFF_RHO, OFF_BEST_C, BKZ_BETA] at h; omega
    · simp only [InRange, BkzLayout.rhoAddr, BkzLayout.rCurAddr, OFF_RHO, OFF_R_CUR, FP_L_W] at h; omega
    · rcases h with h | h | h | h | h
      · simp only [BkzLayout.rhoAddr, BkzLayout.cAddr, OFF_RHO, OFF_C, BKZ_BETA] at h hu hs hsm; omega
      · simp only [BkzLayout.rhoAddr, BkzLayout.loAddr, OFF_RHO, OFF_LO, BKZ_BETA] at h hu hs hsm; omega
      · simp only [BkzLayout.rhoAddr, BkzLayout.hiAddr, OFF_RHO, OFF_HI, BKZ_BETA] at h hu hs hsm; omega
      · simp only [InRange, BkzLayout.rhoAddr, OFF_RHO, FP_L_W] at h hu hs hsm hw
        omega
      · simp only [InRange, BkzLayout.rhoAddr, BkzLayout.centerAddr, OFF_RHO, OFF_CENTER, BKZ_BETA, FP_L_W] at h hu hs hsm hw
        omega

private theorem fpCenter_div_powP_bounds {k pos m u : Nat} {MU : Nat → Nat → Int} {cv : Fin m → Int}
    (hm : m ≤ BKZ_BETA)
    (hcv_bnd : ∀ t : Fin m, u < t.val → |cv t| < 2 ^ 29)
    (hMU_bnd : ∀ t : Fin m, u < t.val → |MU (pos + t.val) (pos + u)| < 2 ^ (FP_P + 2)) :
    -(2 ^ 63 : Int) ≤ fpCenter MU pos m cv u / (2 : Int) ^ FP_P ∧
    fpCenter MU pos m cv u / (2 : Int) ^ FP_P < 2 ^ 63 := by
  have hP_pos : (0 : Int) < 2 ^ FP_P := by positivity
  have hpos_p : (0 : Int) < 2 ^ 29 * 2 ^ (FP_P + 2) := by positivity
  have hcent_abs : |fpCenter MU pos m cv u| < 36 * (2 ^ 29 * 2 ^ (FP_P + 2)) := by
    unfold fpCenter; rw [abs_neg]
    calc |∑ j : Fin m, if u < j.val then cv j * MU (pos + j.val) (pos + u) else 0|
        ≤ ∑ j : Fin m, |if u < j.val then cv j * MU (pos + j.val) (pos + u) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (2 ^ 29 * 2 ^ (FP_P + 2) - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · rw [abs_mul]
            have h3 := mul_lt_mul_of_nonneg (hcv_bnd j hj) (hMU_bnd j hj) (abs_nonneg _) (abs_nonneg _)
            linarith
          · simp only [abs_zero]; linarith
      _ = (m : Int) * (2 ^ 29 * 2 ^ (FP_P + 2) - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 36 * (2 ^ 29 * 2 ^ (FP_P + 2) - 1) := by
          have hm26 : (m : Int) ≤ 36 := by unfold BKZ_BETA at hm; omega
          exact mul_le_mul_of_nonneg_right hm26 (by linarith)
      _ < 36 * (2 ^ 29 * 2 ^ (FP_P + 2)) := by linarith
  have hmul_eq : (36 : Int) * (2 ^ 29 * 2 ^ (FP_P + 2)) = (36 * 2 ^ 31) * 2 ^ FP_P := by
    rw [pow_add]; ring
  have hlt2 : (36 : Int) * 2 ^ 31 < 2 ^ 38 := by decide
  have hbound : (36 : Int) * (2 ^ 29 * 2 ^ (FP_P + 2)) < (2 ^ 38 : Int) * 2 ^ FP_P := by
    rw [hmul_eq]; exact mul_lt_mul_of_pos_right hlt2 hP_pos
  rw [abs_lt] at hcent_abs
  have hq_lt : fpCenter MU pos m cv u / (2 : Int) ^ FP_P < 2 ^ 38 :=
    Int.ediv_lt_of_lt_mul hP_pos (by linarith)
  have hq_ge : -(2 ^ 38 : Int) ≤ fpCenter MU pos m cv u / (2 : Int) ^ FP_P :=
    Int.le_ediv_of_mul_le hP_pos (by linarith)
  have h30 : (2 ^ 38 : Int) < 2 ^ 63 := by decide
  exact ⟨by linarith, by linarith⟩

private theorem enterMod_disjoint_u {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u : Nat} :
    ¬ EnterMod bl u (bl.bkzBase + OFF_U) := by
  have h1 := slot20_le_bkzBase bl; have h2 := sb256_le_bkzBase bl
  rintro (h | h | h | h | h | h | h | h)
  · simp only [InRange] at h; omega
  · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
  · simp only [DivHdr, InRange] at h; rcases h with h | h <;> omega
  · unfold OFF_U OFF_J at h; omega
  · unfold BkzLayout.cAddr OFF_U OFF_C at h; omega
  · unfold BkzLayout.loAddr OFF_U OFF_LO at h; omega
  · unfold BkzLayout.hiAddr OFF_U OFF_HI at h; omega
  · simp only [InRange, BkzLayout.centerAddr, OFF_U, OFF_CENTER] at h; omega

private theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

private theorem getS_congr_addr {s s' : State} {ptr1 ptr2 L : Nat}
    (h : ∀ i, i < L → rdW s' (ptr1 + 8 * i) = rdW s (ptr2 + 8 * i)) :
    getS s' ptr1 L = getS s ptr2 L := by
  have hu : getU s' ptr1 L = getU s ptr2 L := by
    unfold getU
    exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
  unfold getS; rw [hu]

private theorem enum_enter_phase2 {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos m u remN DuN : Nat}
    (hm : m ≤ BKZ_BETA) (hu : u < m) (hpos : pos + m ≤ k)
    (hDu_pos : 0 < DuN) (hq_lt : remN / DuN < (radMax u) ^ 2)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1577))
    (hregs : FPRegs bl.lay s)
    (hP : rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u)
    (hremU : getU s (bl.lay.slot 0) FP_L_W = remN)
    (hDuU : getU s (bl.lay.dAddr (pos + u)) FP_L_W = DuN) :
    ∃ (rad : Nat) (sf : State),
      GuardedRunsLe regions s sf 23200000 23200000 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1602) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (fun a => InRange a bl.lay.tb (bl.lay.slot 20) ∨ DivHdr bl.lay.sb a) ∧
      sf.getReg .x7 = BitVec.ofNat 64 rad ∧
      1 ≤ rad ∧ rad ≤ radMax u ∧ remN / DuN < rad ^ 2 := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hp_w := bl.hdr_word_ok (w := 3) (by decide)
  have hslot0_ok : BufOk regions (bl.lay.slot 0) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 0) (w := 1) (by decide)
  have hslot1_ok : BufOk regions (bl.lay.slot 1) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 1) (w := 1) (by decide)
  have hslot2_ok : BufOk regions (bl.lay.slot 2) (FP_L_W + 1) true := by
    have h := bl.lay.slot_ok (idx := 2) (w := 2) (by decide)
    exact h.sub (off := 0) (n := FP_L_W + 1) (by unfold FP_L_W; decide)
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1577)
    (by omega) hpc dec_1577
    (pc_jal_bwd (idx := 1577) (off := 2096624) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1578) (addr := bl.bkzBase + OFF_POS) (by omega) hpc1 dec_1578
    (by rw [hx28_1', show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hp_w.toRead.1 hp_w.toRead.2.1 hp_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 1579) (addr := bl.bkzBase + OFF_U) (by omega) hpc2 dec_1579
    (by rw [(hr2 .x28 (by decide)).trans hx28_1', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  have hx5_p3 : s3.getReg .x5 = BitVec.ofNat 64 pos := by
    rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1]; exact hP
  have hx6_u3 : s3.getReg .x6 = BitVec.ofNat 64 u := by
    rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1)]; exact hU
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_add_nat_ex (regions := regions) (s := s3)
    (idx := 1580) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (a := pos) (b := u)
    (by omega) hpc3 dec_1580 hx5_p3 hx6_u3 (by decide)
  have hregs4 := fpRegs_of_ne_e hr4 (by simp [IsSReg]) hregs3
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4)
    (idx := 1581) (rd := .x5) (rs1 := .x5) (rs2 := .x18) (a := pos + u) (b := 8 * FP_L_W)
    (by omega) hpc4 dec_1581 hx5_4 hregs4.hx18 (by decide)
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  obtain ⟨s6, r6, hpc6, hm6, hx13_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
    (idx := 1582) (rd := .x13) (rs1 := .x23) (rs2 := .x5) (a := bl.lay.dBase) (b := (pos + u) * (8 * FP_L_W))
    (by omega) hpc5 dec_1582 hregs5.hx23 hx5_5 (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 (by simp [IsSReg]) hregs5
  have hx13_d6 : s6.getReg .x13 = BitVec.ofNat 64 (bl.lay.dAddr (pos + u)) := by
    rw [hx13_6]; unfold FPLayout.dAddr; rfl
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := s6)
    (idx := 1583) (rd := .x10) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc6 dec_1583 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs7 := fpRegs_of_ne_e hr7 not_isSReg_x10_e hregs6
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_mul_nat_ex (regions := regions) (s := s7)
    (idx := 1584) (rd := .x10) (rs1 := .x10) (rs2 := .x18) (a := 1) (b := 8 * FP_L_W)
    (by omega) hpc7 dec_1584 (by simpa using hx10_7) hregs7.hx18 (by decide)
  have hregs8 := fpRegs_of_ne_e hr8 not_isSReg_x10_e hregs7
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_add_nat_ex (regions := regions) (s := s8)
    (idx := 1585) (rd := .x10) (rs1 := .x22) (rs2 := .x10) (a := bl.lay.tb) (b := 1 * (8 * FP_L_W))
    (by omega) hpc8 dec_1585 hregs8.hx22 hx10_8 (by decide)
  have hregs9 := fpRegs_of_ne_e hr9 not_isSReg_x10_e hregs8
  have hx10_slot1 : s9.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 1) := by
    rw [hx10_9]; unfold FPLayout.slot; rfl
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_addi_nat_ex (regions := regions) (s := s9)
    (idx := 1586) (rd := .x11) (rs1 := .x0) (a := 0) (off := 2) (imm := 2)
    (by omega) hpc9 dec_1586 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs10 := fpRegs_of_ne_e hr10 not_isSReg_x11_e hregs9
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_mul_nat_ex (regions := regions) (s := s10)
    (idx := 1587) (rd := .x11) (rs1 := .x11) (rs2 := .x18) (a := 2) (b := 8 * FP_L_W)
    (by omega) hpc10 dec_1587 (by simpa using hx11_10) hregs10.hx18 (by decide)
  have hregs11 := fpRegs_of_ne_e hr11 not_isSReg_x11_e hregs10
  obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (regions := regions) (s := s11)
    (idx := 1588) (rd := .x11) (rs1 := .x22) (rs2 := .x11) (a := bl.lay.tb) (b := 2 * (8 * FP_L_W))
    (by omega) hpc11 dec_1588 hregs11.hx22 hx11_11 (by decide)
  have hregs12 := fpRegs_of_ne_e hr12 not_isSReg_x11_e hregs11
  have hx11_slot2 : s12.getReg .x11 = BitVec.ofNat 64 (bl.lay.slot 2) := by
    rw [hx11_12]; unfold FPLayout.slot; rfl
  obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
    (idx := 1589) (rd := .x12) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc12 dec_1589 hregs12.hx22 (by decide) rfl (by decide)
  have hregs13 := fpRegs_of_ne_e hr13 not_isSReg_x12_e hregs12
  have hx12_slot0 : s13.getReg .x12 = BitVec.ofNat 64 (bl.lay.slot 0) := by
    rw [hx12_13]; unfold FPLayout.slot; simp
  obtain ⟨s14, r14, hpc14, hm14, hx14_14, hr14⟩ := step_addi_nat_ex (regions := regions) (s := s13)
    (idx := 1590) (rd := .x14) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc13 dec_1590 hregs13.hx9 (by decide) rfl (by decide)
  have hregs14 := fpRegs_of_ne_e hr14 (by simp [IsSReg]) hregs13
  obtain ⟨s15, r15, hpc15, hm15, hx15_15, hr15⟩ := step_addi_nat_ex (regions := regions) (s := s14)
    (idx := 1591) (rd := .x15) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc14 dec_1591 hregs14.hx9 (by decide) rfl (by decide)
  have hregs15 := fpRegs_of_ne_e hr15 (by simp [IsSReg]) hregs14
  obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
    (idx := 1592) (target := lbl_bi_div_u) (rd := .x1) (by omega) hpc15 dec_1592
    (pc_jal_bwd (idx := 1592) (off := 2092132) (target := 337)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs16 := fpRegs_of_ne_e hr16 not_isSReg_x1_e hregs15
  have hmeq16 : s16.mem = s.mem :=
    hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans
      (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans
        (hm3.trans (hm2.trans hm1))))))))))))))
  have hd_bnd := dAddr_bounds bl (r := pos + u) (by omega)
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  have hslot_le_b : bl.lay.slot 2 + 8 * (FP_L_W + 1) ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have hslot1_le_b : bl.lay.slot 1 + 8 * FP_L_W ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_W; omega
  have hsb_le_b : bl.lay.sb + 256 ≤ bl.lay.bBase := by unfold FPLayout.bBase FPLayout.tb; omega
  have hd_U16 : getU s16 (bl.lay.dAddr (pos + u)) FP_L_W = DuN := by
    rw [getU_congr fun j _ => rdW_of_mem_eq hmeq16 _]; exact hDuU
  have hrem_U16 : getU s16 (bl.lay.slot 0) FP_L_W = remN := by
    rw [getU_congr fun j _ => rdW_of_mem_eq hmeq16 _]; exact hremU
  obtain ⟨s17, r17, hpc17, hr17, _, hmem17, hdiv17, _⟩ := run_bi_div_u (regions := regions) (s := s16)
    (pq := bl.lay.slot 1) (pr := bl.lay.slot 2) (pa := bl.lay.slot 0) (pb := bl.lay.dAddr (pos + u))
    (sb := bl.lay.sb) (M := FP_L_W) (L := FP_L_W) (ret := 1593)
    hslot1_ok hslot2_ok hslot0_ok.toRead (bl.lay.dAddr_ok (by omega)).toRead bl.lay.hdr_ok
    (Or.inl (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inl (by omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inl (by omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by omega))
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hd_U16]; exact hDu_pos) (by omega) hpc16 hx1_16
    ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans
      ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans
        ((hr10 .x10 (by decide)).trans hx10_slot1)))))))
    ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans
      ((hr13 .x11 (by decide)).trans hx11_slot2))))
    ((hr16 .x12 (by decide)).trans ((hr15 .x12 (by decide)).trans ((hr14 .x12 (by decide)).trans hx12_slot0)))
    ((hr16 .x13 (by decide)).trans ((hr15 .x13 (by decide)).trans ((hr14 .x13 (by decide)).trans
      ((hr13 .x13 (by decide)).trans ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans
        ((hr10 .x13 (by decide)).trans ((hr9 .x13 (by decide)).trans ((hr8 .x13 (by decide)).trans
          ((hr7 .x13 (by decide)).trans hx13_d6))))))))))
    ((hr16 .x14 (by decide)).trans ((hr15 .x14 (by decide)).trans (by simpa using hx14_14)))
    ((hr16 .x15 (by decide)).trans (by simpa using hx15_15))
    hregs16.hx21
  have hregs17 : FPRegs bl.lay s17 := FPRegs.of_sregs (fun r hr => hr17 r
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs16
  have hq_nat : getU s17 (bl.lay.slot 1) FP_L_W = remN / DuN := by rw [hdiv17, hrem_U16, hd_U16]
  have hrmax_sq_lt : (radMax u) ^ 2 < 2 ^ 63 := by
    have h46 := radMax_le_46 u
    calc (radMax u) ^ 2 ≤ 207 ^ 2 := Nat.pow_le_pow_left h46 2
      _ < 2 ^ 63 := by decide
  obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_addi_nat_ex (regions := regions) (s := s17)
    (idx := 1593) (rd := .x5) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc17 dec_1593 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs18 := fpRegs_of_ne_e hr18 (by simp [IsSReg]) hregs17
  obtain ⟨s19, r19, hpc19, hm19, hx5_19, hr19⟩ := step_mul_nat_ex (regions := regions) (s := s18)
    (idx := 1594) (rd := .x5) (rs1 := .x5) (rs2 := .x18) (a := 1) (b := 8 * FP_L_W)
    (by omega) hpc18 dec_1594 (by simpa using hx5_18) hregs18.hx18 (by decide)
  have hregs19 := fpRegs_of_ne_e hr19 (by simp [IsSReg]) hregs18
  obtain ⟨s20, r20, hpc20, hm20, hx5_20, hr20⟩ := step_add_nat_ex (regions := regions) (s := s19)
    (idx := 1595) (rd := .x5) (rs1 := .x22) (rs2 := .x5) (a := bl.lay.tb) (b := 1 * (8 * FP_L_W))
    (by omega) hpc19 dec_1595 hregs19.hx22 hx5_19 (by decide)
  have hregs20 := fpRegs_of_ne_e hr20 (by simp [IsSReg]) hregs19
  have hx5_slot1 : s20.getReg .x5 = BitVec.ofNat 64 (bl.lay.slot 1) := by
    rw [hx5_20]; unfold FPLayout.slot; rfl
  have hslot1_w0 : WordOk regions (bl.lay.slot 1 + 8 * 0) false :=
    WordOk.toRead (hslot1_ok.word (i := 0) (by decide))
  obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_ld_ex (regions := regions) (s := s20)
    (idx := 1596) (addr := bl.lay.slot 1) (by omega) hpc20 dec_1596
    (by rw [hx5_slot1, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    (by simpa using hslot1_w0.1) (by simpa using hslot1_w0.2.1) (by simpa using hslot1_w0.2.2) (by decide)
  have hregs21 := fpRegs_of_ne_e hr21 (by simp [IsSReg]) hregs20
  have hx6_q21 : s21.getReg .x6 = BitVec.ofNat 64 (remN / DuN) := by
    rw [hx6_21, rdW_of_mem_eq (hm20.trans (hm19.trans hm18)),
        rdW_eq_of_getU_lt64 (L := FP_L_W) (by decide) (by omega), hq_nat]
  obtain ⟨s22, r22, hpc22, hm22, hx7_22, hr22⟩ := step_addi_nat_ex (regions := regions) (s := s21)
    (idx := 1597) (rd := .x7) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc21 dec_1597 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs22 := fpRegs_of_ne_e hr22 (by simp [IsSReg]) hregs21
  obtain ⟨rad, s23, r23, hpc23, hm23, hx7_23, hr23, hrad1, hrad_le, hq_rad⟩ :=
    enum_rad_lp_loop (regions := regions) (q := remN / DuN) (r_max := radMax u)
      hq_lt hrmax_sq_lt (radMax u - 1) 1 s22 rfl le_rfl (radMax_pos u)
      hpc22 ((hr22 .x6 (by decide)).trans hx6_q21) (by simpa using hx7_22)
  have hregs23 : FPRegs bl.lay s23 := FPRegs.of_sregs (fun r hr => hr23 r
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs22
  have hmeq23_17 : s23.mem = s17.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18))))
  have hmem_all : MemExcept s s23 (fun a => InRange a bl.lay.tb (bl.lay.slot 20) ∨ DivHdr bl.lay.sb a) := by
    have hdivM : MemExcept s16 s17 (fun a => InRange a bl.lay.tb (bl.lay.slot 20) ∨ DivHdr bl.lay.sb a) :=
      hmem17.mono fun a ha => by
        rcases ha with h | h | h | h
        · exact Or.inl (inRange_of_slot_range bl (n := 1) (by decide) h.1 h.2)
        · exact Or.inl ⟨by simp only [InRange, FPLayout.slot, FP_L_W] at h ⊢; omega,
            by simp only [InRange, FPLayout.slot, FP_L_W] at h ⊢; omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    exact (MemExcept.of_mem_eq hmeq16 _).trans (hdivM.trans (MemExcept.of_mem_eq hmeq23_17 _))
  have hrun :=
    r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
    |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
    |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
    |>.thenDo (GuardedRunsLe.of_exact r10) |>.thenDo (GuardedRunsLe.of_exact r11)
    |>.thenDo (GuardedRunsLe.of_exact r12) |>.thenDo (GuardedRunsLe.of_exact r13)
    |>.thenDo (GuardedRunsLe.of_exact r14) |>.thenDo (GuardedRunsLe.of_exact r15)
    |>.thenDo (GuardedRunsLe.of_exact r16) |>.thenDo r17
    |>.thenDo (GuardedRunsLe.of_exact r18) |>.thenDo (GuardedRunsLe.of_exact r19)
    |>.thenDo (GuardedRunsLe.of_exact r20) |>.thenDo (GuardedRunsLe.of_exact r21)
    |>.thenDo (GuardedRunsLe.of_exact r22) |>.thenDo r23
  have hrad46 := radMax_le_46 u
  refine ⟨rad, s23, hrun.mono (by unfold FP_L_W; omega) (by unfold FP_L_W; omega),
    hpc23, hregs23, hmem_all, hx7_23, hrad1, hrad_le, hq_rad⟩

private theorem enum_enter_phase3 {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u rad : Nat} {c_mid : Int}
    (huB : u < BKZ_BETA)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1602))
    (hregs : FPRegs bl.lay s)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 rad)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u)
    (hcmid : rdW s (bl.centerAddr u + 8 * FP_P_WORDS) = BitVec.ofInt 64 c_mid) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 50 50 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_try_c) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (fun a => a = bl.loAddr u ∨ a = bl.hiAddr u ∨ a = bl.cAddr u) ∧
      rdW sf (bl.loAddr u) = BitVec.ofInt 64 (c_mid - rad) ∧
      rdW sf (bl.hiAddr u) = BitVec.ofInt 64 (c_mid + rad + 1) ∧
      rdW sf (bl.cAddr u) = BitVec.ofInt 64 (c_mid - rad) := by
  have hk1 := bl.lay.hk1
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hcenter_ok := bl.center_ok huB
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1602)
    (by omega) hpc dec_1602
    (pc_jal_bwd (idx := 1602) (off := 2096524) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1603) (addr := bl.bkzBase + OFF_U) (by omega) hpc1 dec_1603
    (by rw [hx28_1', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  have hx5_u2 : s2.getReg .x5 = BitVec.ofNat 64 u := by rw [hx5_2, rdW_of_mem_eq hm1]; exact hU
  obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_mul_nat_ex (regions := regions) (s := s2)
    (idx := 1604) (rd := .x29) (rs1 := .x5) (rs2 := .x18) (a := u) (b := 8 * FP_L_W)
    (by omega) hpc2 dec_1604 hx5_u2 hregs2.hx18 (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_lui_ex (regions := regions) (s := s3)
    (idx := 1605) (rd := .x30) (imm := 7)
    (val := ((7 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)
    (by omega) hpc3 dec_1605 (by decide) rfl
  have hregs4 := fpRegs_of_ne_e hr4 (by simp [IsSReg]) hregs3
  obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_addi_bv_ex (regions := regions) (s := s4)
    (idx := 1606) (rd := .x30) (rs1 := .x30) (off := 1184)
    (v1 := ((7 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)
    (by omega) hpc4 dec_1606 (by decide) hx30_4
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  have hx30_off5 : s5.getReg .x30 = BitVec.ofNat 64 OFF_CENTER := by rw [hx30_5]; exact lui_3_addi_3968
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans
      ((hr2 .x28 (by decide)).trans hx28_1')))
  obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
    (idx := 1607) (rd := .x30) (rs1 := .x28) (rs2 := .x30) (a := bl.bkzBase) (b := OFF_CENTER)
    (by omega) hpc5 dec_1607 hx28_5 hx30_off5 (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 (by simp [IsSReg]) hregs5
  obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6)
    (idx := 1608) (rd := .x30) (rs1 := .x30) (rs2 := .x29) (a := bl.bkzBase + OFF_CENTER) (b := u * (8 * FP_L_W))
    (by omega) hpc6 dec_1608 hx30_6
    ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans hx29_3))) (by decide)
  have hregs7 := fpRegs_of_ne_e hr7 (by simp [IsSReg]) hregs6
  have hx30_c7 : s7.getReg .x30 = BitVec.ofNat 64 (bl.centerAddr u) := by
    rw [hx30_7]; unfold BkzLayout.centerAddr; rfl
  have hcw33 : WordOk regions (bl.centerAddr u + 8 * FP_P_WORDS) false :=
    WordOk.toRead (hcenter_ok.word (i := FP_P_WORDS) (by decide))
  obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
    (idx := 1609) (addr := bl.centerAddr u + 8 * FP_P_WORDS) (by omega) hpc7 dec_1609
    (by rw [hx30_c7, show (536 : BitVec 12) = BitVec.ofNat 12 536 from rfl,
            bv64_add_sext12_nat (by decide)]; unfold FP_P_WORDS; rfl)
    hcw33.1 hcw33.2.1 hcw33.2.2 (by decide)
  have hregs8 := fpRegs_of_ne_e hr8 (by simp [IsSReg]) hregs7
  have hmeq7 : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hx29_cmid : s8.getReg .x29 = BitVec.ofInt 64 c_mid := by
    rw [hx29_8, rdW_of_mem_eq hmeq7]; exact hcmid
  have hx7_rad8 : s8.getReg .x7 = BitVec.ofInt 64 (rad : Int) := by
    have h := (hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans
      ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans
        ((hr2 .x7 (by decide)).trans ((hr1 .x7 (by decide) (by decide) (by decide)).trans hx7)))))))
    rw [h]; exact (BitVec.ofInt_natCast 64 rad).symm
  obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_sub_bv_ex (regions := regions) (s := s8)
    (idx := 1610) (rd := .x30) (rs1 := .x29) (rs2 := .x7)
    (v1 := BitVec.ofInt 64 c_mid) (v2 := BitVec.ofInt 64 rad)
    (by omega) hpc8 dec_1610 (by decide) hx29_cmid hx7_rad8
  have hregs9 := fpRegs_of_ne_e hr9 (by simp [IsSReg]) hregs8
  have hx30_lo : s9.getReg .x30 = BitVec.ofInt 64 (c_mid - rad) := by
    rw [hx30_9, bv64_ofInt_sub]
  obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9)
    (idx := 1611) (rd := .x29) (val := BitVec.ofInt 64 (c_mid + rad))
    (by omega) hpc9 dec_1611 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr9 .x29 (by decide)).trans hx29_cmid, (hr9 .x7 (by decide)).trans hx7_rad8, ← BitVec.ofInt_add])
    (by decide)
  have hregs10 := fpRegs_of_ne_e hr10 (by simp [IsSReg]) hregs9
  obtain ⟨s11, r11, hpc11, hm11, hx29_11, hr11⟩ := step_addi_bv_ex (regions := regions) (s := s10)
    (idx := 1612) (rd := .x29) (rs1 := .x29) (off := 1) (v1 := BitVec.ofInt 64 (c_mid + rad))
    (by omega) hpc10 dec_1612 (by decide) hx29_10
  have hregs11 := fpRegs_of_ne_e hr11 (by simp [IsSReg]) hregs10
  have hx29_hi : s11.getReg .x29 = BitVec.ofInt 64 (c_mid + rad + 1) := by
    rw [hx29_11, show signExtend12 (1 : BitVec 12) = BitVec.ofInt 64 1 by decide, ← BitVec.ofInt_add]
  have hx5_u11 : s11.getReg .x5 = BitVec.ofNat 64 u :=
    (hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans
      ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
        ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_u2))))))))
  have hx28_11 : s11.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans ((hr9 .x28 (by decide)).trans
      ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans hx28_5)))))
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_slli3_nat_ex (regions := regions) (s := s11)
    (idx := 1613) (rd := .x5) (rs1 := .x5) (a := u)
    (by omega) hpc11 dec_1613 hx5_u11 (by unfold BKZ_BETA at huB; omega) (by decide)
  have hregs12 := fpRegs_of_ne_e hr12 (by simp [IsSReg]) hregs11
  have hx28_12 : s12.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := (hr12 .x28 (by decide)).trans hx28_11
  obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
    (idx := 1614) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_LO) (imm := 704)
    (by omega) hpc12 dec_1614 hx28_12 (by decide) rfl (by decide)
  have hregs13 := fpRegs_of_ne_e hr13 (by simp [IsSReg]) hregs12
  obtain ⟨s14, r14, hpc14, hm14, hx6_14, hr14⟩ := step_add_nat_ex (regions := regions) (s := s13)
    (idx := 1615) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + OFF_LO) (b := 8 * u)
    (by omega) hpc13 dec_1615 hx6_13 ((hr13 .x5 (by decide)).trans hx5_12) (by decide)
  have hregs14 := fpRegs_of_ne_e hr14 (by simp [IsSReg]) hregs13
  have hx6_lo14 : s14.getReg .x6 = BitVec.ofNat 64 (bl.loAddr u) := by rw [hx6_14]; unfold BkzLayout.loAddr; rfl
  have hlo_w := bl.lo_word_ok huB
  obtain ⟨s15, r15, hpc15, hwr15, hfr15, hr15⟩ := step_sd_ex (regions := regions) (s := s14)
    (idx := 1616) (addr := bl.loAddr u) (by omega) hpc14 dec_1616
    (by rw [hx6_lo14, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hlo_w.1 hlo_w.2.1 hlo_w.2.2
  have hregs15 : FPRegs bl.lay s15 := FPRegs.of_sregs (fun r _ => hr15 r) hregs14
  have hx28_15 : s15.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr15 .x28).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans hx28_12))
  have hx5_15 : s15.getReg .x5 = BitVec.ofNat 64 (8 * u) :=
    (hr15 .x5).trans ((hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans hx5_12))
  obtain ⟨s16, r16, hpc16, hm16, hx6_16, hr16⟩ := step_addi_nat_ex (regions := regions) (s := s15)
    (idx := 1617) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_HI) (imm := 992)
    (by omega) hpc15 dec_1617 hx28_15 (by decide) rfl (by decide)
  have hregs16 := fpRegs_of_ne_e hr16 (by simp [IsSReg]) hregs15
  obtain ⟨s17, r17, hpc17, hm17, hx6_17, hr17⟩ := step_add_nat_ex (regions := regions) (s := s16)
    (idx := 1618) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + OFF_HI) (b := 8 * u)
    (by omega) hpc16 dec_1618 hx6_16 ((hr16 .x5 (by decide)).trans hx5_15) (by decide)
  have hregs17 := fpRegs_of_ne_e hr17 (by simp [IsSReg]) hregs16
  have hx6_hi17 : s17.getReg .x6 = BitVec.ofNat 64 (bl.hiAddr u) := by rw [hx6_17]; unfold BkzLayout.hiAddr; rfl
  have hhi_w := bl.hi_word_ok huB
  obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
    (idx := 1619) (addr := bl.hiAddr u) (by omega) hpc17 dec_1619
    (by rw [hx6_hi17, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hhi_w.1 hhi_w.2.1 hhi_w.2.2
  have hregs18 : FPRegs bl.lay s18 := FPRegs.of_sregs (fun r _ => hr18 r) hregs17
  have hx28_18 : s18.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr18 .x28).trans ((hr17 .x28 (by decide)).trans ((hr16 .x28 (by decide)).trans hx28_15))
  have hx5_18 : s18.getReg .x5 = BitVec.ofNat 64 (8 * u) :=
    (hr18 .x5).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans hx5_15))
  obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_addi_nat_ex (regions := regions) (s := s18)
    (idx := 1620) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_C) (imm := 128)
    (by omega) hpc18 dec_1620 hx28_18 (by decide) rfl (by decide)
  have hregs19 := fpRegs_of_ne_e hr19 (by simp [IsSReg]) hregs18
  obtain ⟨s20, r20, hpc20, hm20, hx6_20, hr20⟩ := step_add_nat_ex (regions := regions) (s := s19)
    (idx := 1621) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + OFF_C) (b := 8 * u)
    (by omega) hpc19 dec_1621 hx6_19 ((hr19 .x5 (by decide)).trans hx5_18) (by decide)
  have hregs20 := fpRegs_of_ne_e hr20 (by simp [IsSReg]) hregs19
  have hx6_c20 : s20.getReg .x6 = BitVec.ofNat 64 (bl.cAddr u) := by rw [hx6_20]; unfold BkzLayout.cAddr; rfl
  have hc_w := bl.c_word_ok huB
  obtain ⟨s21, r21, hpc21, hwr21, hfr21, hr21⟩ := step_sd_ex (regions := regions) (s := s20)
    (idx := 1622) (addr := bl.cAddr u) (by omega) hpc20 dec_1622
    (by rw [hx6_c20, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hc_w.1 hc_w.2.1 hc_w.2.2
  have hregs21 : FPRegs bl.lay s21 := FPRegs.of_sregs (fun r _ => hr21 r) hregs20
  have hx30_lo14 : s14.getReg .x30 = BitVec.ofInt 64 (c_mid - rad) :=
    (hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans
      ((hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans hx30_lo))))
  have hx29_hi17 : s17.getReg .x29 = BitVec.ofInt 64 (c_mid + rad + 1) :=
    (hr17 .x29 (by decide)).trans ((hr16 .x29 (by decide)).trans ((hr15 .x29).trans
      ((hr14 .x29 (by decide)).trans ((hr13 .x29 (by decide)).trans ((hr12 .x29 (by decide)).trans hx29_hi)))))
  have hx30_lo20 : s20.getReg .x30 = BitVec.ofInt 64 (c_mid - rad) :=
    (hr20 .x30 (by decide)).trans ((hr19 .x30 (by decide)).trans ((hr18 .x30).trans
      ((hr17 .x30 (by decide)).trans ((hr16 .x30 (by decide)).trans ((hr15 .x30).trans hx30_lo14)))))
  have hmeq14 : s14.mem = s.mem :=
    hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans hmeq7))))))
  have hmem_all : MemExcept s s21 (fun a => a = bl.loAddr u ∨ a = bl.hiAddr u ∨ a = bl.cAddr u) := by
    have h15 : MemExcept s14 s15 (fun a => a = bl.loAddr u ∨ a = bl.hiAddr u ∨ a = bl.cAddr u) :=
      fun a ha hnot => hfr15 a ha (fun heq => hnot (Or.inl heq))
    have h18 : MemExcept s17 s18 (fun a => a = bl.loAddr u ∨ a = bl.hiAddr u ∨ a = bl.cAddr u) :=
      fun a ha hnot => hfr18 a ha (fun heq => hnot (Or.inr (Or.inl heq)))
    have h21 : MemExcept s20 s21 (fun a => a = bl.loAddr u ∨ a = bl.hiAddr u ∨ a = bl.cAddr u) :=
      fun a ha hnot => hfr21 a ha (fun heq => hnot (Or.inr (Or.inr heq)))
    exact (MemExcept.of_mem_eq hmeq14 _).trans
      (h15.trans ((MemExcept.of_mem_eq (hm17.trans hm16) _).trans
        (h18.trans ((MemExcept.of_mem_eq (hm20.trans hm19) _).trans h21))))
  have hlo21 : rdW s21 (bl.loAddr u) = BitVec.ofInt 64 (c_mid - rad) := by
    have hlt64 : bl.loAddr u < 2 ^ 64 := by simp only [BkzLayout.loAddr, OFF_LO, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega
    rw [hfr21 _ hlt64 (by simp only [BkzLayout.loAddr, BkzLayout.cAddr, OFF_LO, OFF_C, BKZ_BETA] at huB ⊢; omega),
        rdW_of_mem_eq (hm20.trans hm19),
        hfr18 _ hlt64 (by simp only [BkzLayout.loAddr, BkzLayout.hiAddr, OFF_LO, OFF_HI, BKZ_BETA] at huB ⊢; omega),
        rdW_of_mem_eq (hm17.trans hm16), hwr15, hx30_lo14]
  have hhi21 : rdW s21 (bl.hiAddr u) = BitVec.ofInt 64 (c_mid + rad + 1) := by
    have hlt64 : bl.hiAddr u < 2 ^ 64 := by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega
    rw [hfr21 _ hlt64 (by simp only [BkzLayout.hiAddr, BkzLayout.cAddr, OFF_HI, OFF_C, BKZ_BETA] at huB ⊢; omega),
        rdW_of_mem_eq (hm20.trans hm19), hwr18, hx29_hi17]
  have hc21 : rdW s21 (bl.cAddr u) = BitVec.ofInt 64 (c_mid - rad) := by rw [hwr21, hx30_lo20]
  have hrun :=
    r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
    |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
    |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
    |>.thenDo (GuardedRunsLe.of_exact r10) |>.thenDo (GuardedRunsLe.of_exact r11)
    |>.thenDo (GuardedRunsLe.of_exact r12) |>.thenDo (GuardedRunsLe.of_exact r13)
    |>.thenDo (GuardedRunsLe.of_exact r14) |>.thenDo (GuardedRunsLe.of_exact r15)
    |>.thenDo (GuardedRunsLe.of_exact r16) |>.thenDo (GuardedRunsLe.of_exact r17)
    |>.thenDo (GuardedRunsLe.of_exact r18) |>.thenDo (GuardedRunsLe.of_exact r19)
    |>.thenDo (GuardedRunsLe.of_exact r20) |>.thenDo (GuardedRunsLe.of_exact r21)
  exact ⟨s21, hrun.mono (by omega) (by simp only [instructionCycles]; omega), hpc21, hregs21, hmem_all, hlo21, hhi21, hc21⟩

/-- Opaque signed `FP_L_W`-limb range predicate so `omega` never reduces `2^3199`. -/
private def FitsW (x : Int) : Prop :=
  -(2 ^ (64 * FP_L_W - 1) : Int) ≤ x ∧ x < 2 ^ (64 * FP_L_W - 1)

private theorem fitsW_sub_of_bounds {a b : Int}
    (ha0 : 0 ≤ a) (ha : a < 2 ^ (64 * FP_L_W - 2))
    (hb0 : 0 ≤ b) (hb : b < 2 ^ (64 * FP_L_W - 2)) : FitsW (a - b) := by
  have hpow2 : (2 : Int) ^ (64 * FP_L_W - 1) = 2 * 2 ^ (64 * FP_L_W - 2) := by
    have hexp : 64 * FP_L_W - 1 = (64 * FP_L_W - 2) + 1 := by unfold FP_L_W; decide
    rw [hexp, pow_succ]; ring
  exact ⟨by linarith, by linarith⟩

-- =====================================================================
-- 8. `enum_enter_step` (`1493..1622`): compute center, interval `[lo, hi]`
-- =====================================================================

private theorem enum_enter_step {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos m u : Nat}
    {MU : Nat → Nat → Int} {D : Nat → Int} {cv : Fin m → Int} {R_cur rho_next : Int}
    (hm : m ≤ BKZ_BETA) (hu : u < m) (hpos : pos + m ≤ k)
    (hcv_bnd : ∀ t : Fin m, u < t.val → |cv t| < 2 ^ 29)
    (hMU_bnd : ∀ t : Fin m, u < t.val → |MU (pos + t.val) (pos + u)| < 2 ^ (FP_P + 2))
    (hDu_pos : 0 < D (pos + u))
    (hrem_fit : FitsW (R_cur - rho_next))
    (hq_lt : rho_next ≤ R_cur → ((R_cur - rho_next) / D (pos + u)).toNat < (radMax u) ^ 2)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_enter))
    (hregs : FPRegs bl.lay s)
    (hP : rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos)
    (hM : rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u)
    (hR : getS s bl.rCurAddr FP_L_W = R_cur)
    (hrho : getS s (bl.rhoAddr (u + 1)) FP_L_W = rho_next)
    (hDu : getS s (bl.lay.dAddr (pos + u)) FP_L_W = D (pos + u))
    (hc_eq : ∀ t : Fin m, u < t.val → rdW s (bl.cAddr t.val) = BitVec.ofInt 64 (cv t))
    (hMU_eq : ∀ t : Fin m, u < t.val → getS s (bl.lay.muAddr (pos + t.val) (pos + u)) FP_L_MU = MU (pos + t.val) (pos + u)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (23350000 + (35 - u) * 204000) (23350000 + (35 - u) * 204000) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (EnterMod bl u) ∧
      getS sf (bl.centerAddr u) FP_L_W = fpCenter MU pos m cv u ∧
      ((R_cur < rho_next ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_backtrack)) ∨
       (∃ rad : Nat, rho_next ≤ R_cur ∧
         1 ≤ rad ∧ rad ≤ radMax u ∧
         ((R_cur - rho_next) / D (pos + u)).toNat < rad ^ 2 ∧
         sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_try_c) ∧
         rdW sf (bl.loAddr u) = BitVec.ofInt 64 (fpCenter MU pos m cv u / (2 : Int) ^ FP_P - rad) ∧
         rdW sf (bl.hiAddr u) = BitVec.ofInt 64 (fpCenter MU pos m cv u / (2 : Int) ^ FP_P + rad + 1) ∧
         rdW sf (bl.cAddr u) = BitVec.ofInt 64 (fpCenter MU pos m cv u / (2 : Int) ^ FP_P - rad))) := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have huB : u < BKZ_BETA := by omega
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hj_w := bl.hdr_word_ok (w := 7) (by decide)
  have hp_w := bl.hdr_word_ok (w := 3) (by decide)
  have hcenter_ok := bl.center_ok huB
  have hslot0_ok : BufOk regions (bl.lay.slot 0) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 0) (w := 1) (by decide)
  have hslot1_ok : BufOk regions (bl.lay.slot 1) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 1) (w := 1) (by decide)
  have hslot2_ok : BufOk regions (bl.lay.slot 2) (FP_L_W + 1) true := by
    have h := bl.lay.slot_ok (idx := 2) (w := 2) (by decide)
    exact h.sub (off := 0) (n := FP_L_W + 1) (by unfold FP_L_W; decide)
  -- 1493..1501: bi_zero(centerAddr u, FP_L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1493)
    (by omega) hpc dec_1493
    (pc_jal_bwd (idx := 1493) (off := 2096960) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1494) (addr := bl.bkzBase + OFF_U) (by omega) hpc1 dec_1494
    (by rw [hx28_1', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  have hx5_u2 : s2.getReg .x5 = BitVec.ofNat 64 u := by rw [hx5_2, rdW_of_mem_eq hm1]; exact hU
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_mul_nat_ex (regions := regions) (s := s2)
    (idx := 1495) (rd := .x6) (rs1 := .x5) (rs2 := .x18) (a := u) (b := 8 * FP_L_W)
    (by omega) hpc2 dec_1495 hx5_u2 hregs2.hx18 (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_lui_ex (regions := regions) (s := s3)
    (idx := 1496) (rd := .x7) (imm := 7)
    (val := ((7 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)
    (by omega) hpc3 dec_1496 (by decide) rfl
  have hregs4 := fpRegs_of_ne_e hr4 (by simp [IsSReg]) hregs3
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_addi_bv_ex (regions := regions) (s := s4)
    (idx := 1497) (rd := .x7) (rs1 := .x7) (off := 1184)
    (v1 := ((7 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)
    (by omega) hpc4 dec_1497 (by decide) hx7_4
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  have hx7_off5 : s5.getReg .x7 = BitVec.ofNat 64 OFF_CENTER := by rw [hx7_5]; exact lui_3_addi_3968
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
    (idx := 1498) (rd := .x10) (rs1 := .x28) (rs2 := .x7) (a := bl.bkzBase) (b := OFF_CENTER)
    (by omega) hpc5 dec_1498
    ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans
      ((hr2 .x28 (by decide)).trans hx28_1')))) hx7_off5 (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 not_isSReg_x10_e hregs5
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6)
    (idx := 1499) (rd := .x10) (rs1 := .x10) (rs2 := .x6) (a := bl.bkzBase + OFF_CENTER) (b := u * (8 * FP_L_W))
    (by omega) hpc6 dec_1499 hx10_6
    ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3))) (by decide)
  have hregs7 := fpRegs_of_ne_e hr7 not_isSReg_x10_e hregs6
  have hx10_c7 : s7.getReg .x10 = BitVec.ofNat 64 (bl.centerAddr u) := by
    rw [hx10_7]; unfold BkzLayout.centerAddr; rfl
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7)
    (idx := 1500) (rd := .x11) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc7 dec_1500 hregs7.hx9 (by decide) rfl (by decide)
  have hregs8 := fpRegs_of_ne_e hr8 not_isSReg_x11_e hregs7
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8)
    (idx := 1501) (target := lbl_bi_zero) (rd := .x1) (by omega) hpc8 dec_1501
    (pc_jal_bwd (idx := 1501) (off := 2091512) (target := 91)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs9 := fpRegs_of_ne_e hr9 not_isSReg_x1_e hregs8
  obtain ⟨s10, r10, hpc10, hr10, hmem10, hzero10⟩ := run_bi_zero (regions := regions) (s := s9)
    (dst := bl.centerAddr u) (L := FP_L_W) (ret := 1502)
    hcenter_ok (by decide) (by omega) hpc9 hx1_9
    ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_c7))
    ((hr9 .x11 (by decide)).trans (by simpa using hx11_8))
  have hregs10 := FPRegs.of_leaf hr10 hregs9
  have hmeq9 : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  -- 1502..1505: OFF_J := u + 1
  obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := call_get_bkz_base bl.lay hk1 (idx := 1502)
    (by omega) hpc10 dec_1502
    (pc_jal_bwd (idx := 1502) (off := 2096924) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs10
  have hregs11 := fpRegs_of_get_bkz_base_e hr11 hregs10
  have hx28_11' : s11.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_11]; rfl
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11)
    (idx := 1503) (addr := bl.bkzBase + OFF_U) (by omega) hpc11 dec_1503
    (by rw [hx28_11', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs12 := fpRegs_of_ne_e hr12 (by simp [IsSReg]) hregs11
  have hcenter_ne_hdr : ∀ off, off < OFF_CENTER → bl.bkzBase + off < bl.centerAddr u := by
    intro off hoff; unfold BkzLayout.centerAddr; omega
  have hx5_u12 : s12.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_12, rdW_of_mem_eq hm11,
        hmem10.rdW_eq (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega)
          (Or.inl (hcenter_ne_hdr OFF_U (by unfold OFF_U OFF_CENTER BKZ_BETA FP_L_W; decide))),
        rdW_of_mem_eq hmeq9]
    exact hU
  obtain ⟨s13, r13, hpc13, hm13, hx5_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
    (idx := 1504) (rd := .x5) (rs1 := .x5) (a := u) (off := 1) (imm := 1)
    (by omega) hpc12 dec_1504 hx5_u12 (by decide) rfl (by decide)
  have hregs13 := fpRegs_of_ne_e hr13 (by simp [IsSReg]) hregs12
  obtain ⟨s14, r14, hpc14, hwr14, hfr14, hr14⟩ := step_sd_ex (regions := regions) (s := s13)
    (idx := 1505) (addr := bl.bkzBase + OFF_J) (by omega) hpc13 dec_1505
    (by rw [(hr13 .x28 (by decide)).trans ((hr12 .x28 (by decide)).trans hx28_11'),
            show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hj_w.1 hj_w.2.1 hj_w.2.2
  have hregs14 : FPRegs bl.lay s14 := FPRegs.of_sregs (fun r _ => hr14 r) hregs13
  have hmem_s14 : MemExcept s s14 (CenterMod bl u) := by
    have h1 : MemExcept s s10 (CenterMod bl u) :=
      (MemExcept.of_mem_eq hmeq9 _).trans
        (MemExcept.of_memOnlyIn hmem10 (fun a h1 h2 => Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
    have h2 : MemExcept s10 s13 (CenterMod bl u) :=
      MemExcept.of_mem_eq (hm13.trans (hm12.trans hm11)) _
    have h3 : MemExcept s13 s14 (CenterMod bl u) := fun a ha hnot =>
      hfr14 a ha (fun heq => hnot (by rw [heq]; exact Or.inr (Or.inr (Or.inl rfl))))
    exact h1.trans (h2.trans h3)
  -- 1506..1562: enum_center_lp_loop
  let cvNat : Nat → Int := fun t => if ht : t < m then cv ⟨t, ht⟩ else 0
  have hcvNat_bnd : ∀ t, u < t → t < m → |cvNat t| < 2 ^ 29 := by
    intro t ht1 ht2; simp only [cvNat, dif_pos ht2]; exact hcv_bnd ⟨t, ht2⟩ ht1
  have hMUNat_bnd : ∀ t, u < t → t < m → |MU (pos + t) (pos + u)| < 2 ^ (FP_P + 2) := by
    intro t ht1 ht2; exact hMU_bnd ⟨t, ht2⟩ ht1
  have hJ14 : rdW s14 (bl.bkzBase + OFF_J) = BitVec.ofNat 64 (u + 1) := by rw [hwr14, hx5_13]
  have hM14 : rdW s14 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [hmem_s14 _ (by simp only [OFF_M, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega)
      (centerMod_disjoint_hdr bl huB (Or.inl rfl))]; exact hM
  have hU14 : rdW s14 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u := by
    rw [hmem_s14 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega)
      (centerMod_disjoint_hdr bl huB (Or.inr (Or.inl rfl)))]; exact hU
  have hP14 : rdW s14 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
    rw [hmem_s14 _ (by simp only [OFF_POS, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega)
      (centerMod_disjoint_hdr bl huB (Or.inr (Or.inr rfl)))]; exact hP
  have hc14 : ∀ t, u + 1 ≤ t → t < m → rdW s14 (bl.cAddr t) = BitVec.ofInt 64 (cvNat t) := by
    intro t ht1 ht2
    rw [hmem_s14 _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt hm ⊢; omega)
      (centerMod_disjoint_c bl huB (by omega))]
    simp only [cvNat, dif_pos ht2]
    exact hc_eq ⟨t, ht2⟩ (by dsimp; omega)
  have hMU14 : ∀ t, u + 1 ≤ t → t < m → getS s14 (bl.lay.muAddr (pos + t) (pos + u)) FP_L_MU = MU (pos + t) (pos + u) := by
    intro t ht1 ht2
    rw [MemExcept.getS_eq hmem_s14 (bl.lay.muAddr_ok (a := pos + t) (b := pos + u) (by omega) (by omega)).lt_pow64
      (fun w hw => centerMod_disjoint_mu bl (by omega) (by omega) hw huB)]
    exact hMU_eq ⟨t, ht2⟩ (by dsimp; omega)
  have hacc14 : getS s14 (bl.centerAddr u) FP_L_W = 0 := by
    have hget : getS s14 (bl.centerAddr u) FP_L_W = getS s10 (bl.centerAddr u) FP_L_W := by
      apply getS_congr; intro w hw
      rw [hfr14 _ (by have hlt := hcenter_ok.lt_pow64; unfold FP_L_W at hw hlt; omega)
        (by unfold BkzLayout.centerAddr OFF_CENTER OFF_J BKZ_BETA FP_L_W; omega),
        rdW_of_mem_eq (hm13.trans (hm12.trans hm11))]
    rw [hget]; simp only [getS, hzero10]; rw [if_pos (by positivity)]; rfl
  obtain ⟨s15, r15, hpc15, hregs15, hmem15, hcent15⟩ :=
    enum_center_lp_loop bl (pos := pos) (u := u) (m := m) (MU := MU) (cv := cvNat)
      hm hpos hcvNat_bnd hMUNat_bnd (m - (u + 1)) (u + 1) 0 s14
      (by omega) (by omega) (by simp) hpc14 hregs14 hJ14 hM14 hU14 hP14 hc14 hMU14 hacc14
  have hcent_eq : getS s15 (bl.centerAddr u) FP_L_W = fpCenter MU pos m cv u := by
    rw [hcent15, zero_sub]
    unfold fpCenter
    refine congrArg Neg.neg ?_
    rw [← Finset.sum_filter (p := fun j : Fin m => u < j.val)]
    symm
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢; exact ⟨by omega, j.isLt⟩
    · intro j1 _ j2 _ h; exact Fin.ext h
    · intro t ht; simp only [Finset.mem_Ico] at ht
      exact ⟨⟨t, ht.2⟩, by simp only [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    · intro j _; simp only [cvNat, dif_pos j.isLt]
  have hmem_s15 : MemExcept s s15 (CenterMod bl u) := hmem_s14.trans hmem15
  -- Helper: CenterMod is disjoint from rCurAddr, rhoAddr (u+1), and dAddr (pos+u)
  have hcent_disj_rCur : ∀ w < FP_L_W, ¬ CenterMod bl u (bl.rCurAddr + 8 * w) := by
    intro w hw; have h1 := slot20_le_bkzBase bl; have h2 := sb256_le_bkzBase bl
    rintro (h | h | h | h)
    · simp only [InRange, BkzLayout.rCurAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.rCurAddr] at h; rcases h with h | h | h | h <;> omega
    · unfold BkzLayout.rCurAddr OFF_R_CUR OFF_J at h; omega
    · simp only [InRange, BkzLayout.rCurAddr, BkzLayout.centerAddr, OFF_R_CUR, OFF_CENTER, BKZ_BETA, FP_L_W] at h hw huB; omega
  have hcent_disj_rho : ∀ w < FP_L_W, ¬ CenterMod bl u (bl.rhoAddr (u + 1) + 8 * w) := by
    intro w hw; have h1 := slot20_le_bkzBase bl; have h2 := sb256_le_bkzBase bl
    rintro (h | h | h | h)
    · simp only [InRange, BkzLayout.rhoAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.rhoAddr] at h; rcases h with h | h | h | h <;> omega
    · unfold BkzLayout.rhoAddr OFF_RHO OFF_J at h; omega
    · simp only [InRange, BkzLayout.rhoAddr, BkzLayout.centerAddr, OFF_RHO, OFF_CENTER, BKZ_BETA, FP_L_W] at h hw huB
      omega
  -- 1563..1573: slot 0 := R_cur - rho[u+1]
  obtain ⟨s16, r16, hpc16, hm16, hx28_16, hr16⟩ := call_get_bkz_base bl.lay hk1 (idx := 1563)
    (by omega) hpc15 dec_1563
    (pc_jal_bwd (idx := 1563) (off := 2096680) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs15
  have hregs16 := fpRegs_of_get_bkz_base_e hr16 hregs15
  have hx28_16' : s16.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_16]; rfl
  obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16)
    (idx := 1564) (addr := bl.bkzBase + OFF_U) (by omega) hpc16 dec_1564
    (by rw [hx28_16', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs17 := fpRegs_of_ne_e hr17 (by simp [IsSReg]) hregs16
  have hx5_u17 : s17.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_17, rdW_of_mem_eq hm16,
        hmem_s15 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (centerMod_disjoint_hdr bl huB (Or.inr (Or.inl rfl)))]
    exact hU
  obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_addi_nat_ex (regions := regions) (s := s17)
    (idx := 1565) (rd := .x5) (rs1 := .x5) (a := u) (off := 1) (imm := 1)
    (by omega) hpc17 dec_1565 hx5_u17 (by decide) rfl (by decide)
  have hregs18 := fpRegs_of_ne_e hr18 (by simp [IsSReg]) hregs17
  obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_mul_nat_ex (regions := regions) (s := s18)
    (idx := 1566) (rd := .x6) (rs1 := .x5) (rs2 := .x18) (a := u + 1) (b := 8 * FP_L_W)
    (by omega) hpc18 dec_1566 hx5_18 hregs18.hx18 (by decide)
  have hregs19 := fpRegs_of_ne_e hr19 (by simp [IsSReg]) hregs18
  obtain ⟨s20, r20, hpc20, hm20, hx7_20, hr20⟩ := step_addi_nat_ex (regions := regions) (s := s19)
    (idx := 1567) (rd := .x7) (rs1 := .x0) (a := 0) (off := 2032) (imm := 2032)
    (by omega) hpc19 dec_1567 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs20 := fpRegs_of_ne_e hr20 (by simp [IsSReg]) hregs19
  have hx28_20 : s20.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans ((hr18 .x28 (by decide)).trans
      ((hr17 .x28 (by decide)).trans hx28_16')))
  obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_add_nat_ex (regions := regions) (s := s20)
    (idx := 1568) (rd := .x12) (rs1 := .x28) (rs2 := .x7) (a := bl.bkzBase) (b := 2032)
    (by omega) hpc20 dec_1568 hx28_20 (by simpa using hx7_20) (by decide)
  have hregs21 := fpRegs_of_ne_e hr21 not_isSReg_x12_e hregs20
  obtain ⟨s22, r22, hpc22, hm22, hx12_22, hr22⟩ := step_add_nat_ex (regions := regions) (s := s21)
    (idx := 1569) (rd := .x12) (rs1 := .x12) (rs2 := .x6) (a := bl.bkzBase + 2032) (b := (u + 1) * (8 * FP_L_W))
    (by omega) hpc21 dec_1569 hx12_21
    ((hr21 .x6 (by decide)).trans ((hr20 .x6 (by decide)).trans hx6_19)) (by decide)
  have hregs22 := fpRegs_of_ne_e hr22 not_isSReg_x12_e hregs21
  have hx12_rho22 : s22.getReg .x12 = BitVec.ofNat 64 (bl.rhoAddr (u + 1)) := by
    rw [hx12_22]; unfold BkzLayout.rhoAddr OFF_RHO; rfl
  obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_addi_nat_ex (regions := regions) (s := s22)
    (idx := 1570) (rd := .x11) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_R_CUR) (imm := 1280)
    (by omega) hpc22 dec_1570
    ((hr22 .x28 (by decide)).trans ((hr21 .x28 (by decide)).trans hx28_20)) (by decide) rfl (by decide)
  have hregs23 := fpRegs_of_ne_e hr23 not_isSReg_x11_e hregs22
  have hx11_rCur23 : s23.getReg .x11 = BitVec.ofNat 64 bl.rCurAddr := by
    rw [hx11_23]; unfold BkzLayout.rCurAddr; rfl
  obtain ⟨s24, r24, hpc24, hm24, hx10_24, hr24⟩ := step_addi_nat_ex (regions := regions) (s := s23)
    (idx := 1571) (rd := .x10) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc23 dec_1571 hregs23.hx22 (by decide) rfl (by decide)
  have hregs24 := fpRegs_of_ne_e hr24 not_isSReg_x10_e hregs23
  have hx10_slot0_24 : s24.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 0) := by
    rw [hx10_24]; unfold FPLayout.slot; simp
  obtain ⟨s25, r25, hpc25, hm25, hx13_25, hr25⟩ := step_addi_nat_ex (regions := regions) (s := s24)
    (idx := 1572) (rd := .x13) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc24 dec_1572 hregs24.hx9 (by decide) rfl (by decide)
  have hregs25 := fpRegs_of_ne_e hr25 (by simp [IsSReg]) hregs24
  obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (regions := regions) (s := s25)
    (idx := 1573) (target := lbl_bi_sub) (rd := .x1) (by omega) hpc25 dec_1573
    (pc_jal_bwd (idx := 1573) (off := 2091464) (target := 151)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs26 := fpRegs_of_ne_e hr26 not_isSReg_x1_e hregs25
  have hslot0_lt_bkz := slot0_add_le_bkzBase bl
  obtain ⟨s27, r27, hpc27, hr27, hmem27, hsub27⟩ := run_bi_sub (regions := regions) (s := s26)
    (dst := bl.lay.slot 0) (pa := bl.rCurAddr) (pb := bl.rhoAddr (u + 1)) (L := FP_L_W) (ret := 1574)
    hslot0_ok bl.rCur_ok.toRead (bl.rho_ok (u := u + 1) (by omega)).toRead
    (Or.inr (Or.inl (by unfold BkzLayout.rCurAddr; omega)))
    (Or.inr (Or.inl (by unfold BkzLayout.rhoAddr; omega)))
    (by decide) (by omega) hpc26 hx1_26
    ((hr26 .x10 (by decide)).trans ((hr25 .x10 (by decide)).trans hx10_slot0_24))
    ((hr26 .x11 (by decide)).trans ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans hx11_rCur23)))
    ((hr26 .x12 (by decide)).trans ((hr25 .x12 (by decide)).trans ((hr24 .x12 (by decide)).trans
      ((hr23 .x12 (by decide)).trans hx12_rho22))))
    ((hr26 .x13 (by decide)).trans (by simpa using hx13_25))
  have hregs27 := FPRegs.of_leaf hr27 hregs26
  have hmeq26_15 : s26.mem = s15.mem :=
    hm26.trans (hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans
      (hm19.trans (hm18.trans (hm17.trans hm16)))))))))
  have hslot0_val27 : getS s27 (bl.lay.slot 0) FP_L_W = R_cur - rho_next := by
    have hpa : getS s26 bl.rCurAddr FP_L_W = R_cur := by
      rw [getS_of_mem_eq hmeq26_15, MemExcept.getS_eq hmem_s15 bl.rCur_ok.lt_pow64 hcent_disj_rCur]
      exact hR
    have hpb : getS s26 (bl.rhoAddr (u + 1)) FP_L_W = rho_next := by
      rw [getS_of_mem_eq hmeq26_15, MemExcept.getS_eq hmem_s15 (bl.rho_ok (u := u + 1) (by omega)).lt_pow64 hcent_disj_rho]
      exact hrho
    have hres := getS_sub_of_mod (s := s26) (s' := s27) (dst := bl.lay.slot 0)
      (pa := bl.rCurAddr) (pb := bl.rhoAddr (u + 1)) (M := FP_L_W) (by decide) hsub27
      (by rw [hpa, hpb]; exact hrem_fit.1)
      (by rw [hpa, hpb]; exact hrem_fit.2)
    rw [hres, hpa, hpb]
  clear hsub27
  have hmem_s27 : MemExcept s s27 (EnterMod bl u) :=
    (hmem_s15.mono (fun _ h => centerMod_subset_enterMod bl h)).trans
      ((MemExcept.of_mem_eq hmeq26_15 _).trans
        (MemExcept.of_memOnlyIn hmem27 (fun a h1 h2 => Or.inl (inRange_of_slot_range bl (n := 0) (by decide) h1 h2))))
  -- 1574..1576: sign check on slot 0 top word
  obtain ⟨s28, r28, hpc28, hm28, hx5_28, hr28⟩ := step_addi_nat_ex (regions := regions) (s := s27)
    (idx := 1574) (rd := .x5) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc27 dec_1574 hregs27.hx22 (by decide) rfl (by decide)
  have hregs28 := fpRegs_of_ne_e hr28 not_isSReg_x5_e hregs27
  have hx5_slot0_28 : s28.getReg .x5 = BitVec.ofNat 64 (bl.lay.slot 0) := by
    rw [hx5_28]; unfold FPLayout.slot; simp
  have htop_w : WordOk regions (bl.lay.slot 0 + 8 * (FP_L_W - 1)) false :=
    WordOk.toRead (hslot0_ok.word (i := FP_L_W - 1) (by decide))
  obtain ⟨s29, r29, hpc29, hm29, hx6_29, hr29⟩ := step_ld_ex (regions := regions) (s := s28)
    (idx := 1575) (addr := bl.lay.slot 0 + 8 * (FP_L_W - 1)) (by omega) hpc28 dec_1575
    (by rw [hx5_slot0_28, show (744 : BitVec 12) = BitVec.ofNat 12 744 from rfl,
            bv64_add_sext12_nat (by decide)]; unfold FP_L_W; rfl)
    htop_w.1 htop_w.2.1 htop_w.2.2 (by decide)
  have hregs29 := fpRegs_of_ne_e hr29 (by simp [IsSReg]) hregs28
  have hx6_slt : (s29.getReg .x6).slt 0#64 = decide (R_cur < rho_next) := by
    rw [hx6_29, rdW_of_mem_eq hm28, getS_neg_iff_top_slt, hslot0_val27]
    simp [sub_lt_zero]
  have hrun_pre : GuardedRunsLe regions s s29 ((m - (u + 1)) * 204000 + 4000) ((m - (u + 1)) * 204000 + 4000) := by
    have hr :=
      r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
      |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
      |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
      |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
      |>.thenDo r10 |>.thenDo r11 |>.thenDo (GuardedRunsLe.of_exact r12)
      |>.thenDo (GuardedRunsLe.of_exact r13) |>.thenDo (GuardedRunsLe.of_exact r14)
      |>.thenDo r15 |>.thenDo r16 |>.thenDo (GuardedRunsLe.of_exact r17)
      |>.thenDo (GuardedRunsLe.of_exact r18) |>.thenDo (GuardedRunsLe.of_exact r19)
      |>.thenDo (GuardedRunsLe.of_exact r20) |>.thenDo (GuardedRunsLe.of_exact r21)
      |>.thenDo (GuardedRunsLe.of_exact r22) |>.thenDo (GuardedRunsLe.of_exact r23)
      |>.thenDo (GuardedRunsLe.of_exact r24) |>.thenDo (GuardedRunsLe.of_exact r25)
      |>.thenDo (GuardedRunsLe.of_exact r26) |>.thenDo r27
      |>.thenDo (GuardedRunsLe.of_exact r28) |>.thenDo (GuardedRunsLe.of_exact r29)
    exact hr.mono (by simp only [FP_L_W]; omega) (by simp only [FP_L_W]; omega)
  have hcent29 : getS s29 (bl.centerAddr u) FP_L_W = fpCenter MU pos m cv u := by
    rw [getS_of_mem_eq (hm29.trans hm28),
        hmem27.getS_eq hcenter_ok.lt_pow64 (Or.inr (le_trans hslot0_lt_bkz (by unfold BkzLayout.centerAddr; omega))),
        getS_of_mem_eq hmeq26_15]
    exact hcent_eq
  by_cases hneg : R_cur < rho_next
  · -- Branch taken to lbl_enum_backtrack (1758)!
    have hslt_t : (s29.getReg .x6).slt 0#64 = true := by rw [hx6_slt, decide_eq_true hneg]
    obtain ⟨s30, r30, hpc30, hm30, hr30⟩ := step_br_ex (regions := regions) (s := s29)
      (idx := 1576) (target := lbl_enum_backtrack) (by omega) hpc29 dec_1576
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [getReg_x0, hslt_t, hpc29]
        simp only [ite_true]
        exact congrArg s29.setPC (pc_branch_fwd (idx := 1576) (off := 728)
          (target := 1758) (by decide) (by omega)))
    have hregs30 : FPRegs bl.lay s30 := FPRegs.of_sregs (fun r _ => hr30 r) hregs29
    have hmem30 : MemExcept s s30 (EnterMod bl u) :=
      hmem_s27.trans (MemExcept.of_mem_eq (hm30.trans (hm29.trans hm28)) _)
    refine ⟨s30, (hrun_pre.thenDo (GuardedRunsLe.of_exact r30)).mono
      (by simp only [BKZ_BETA] at hm hu ⊢; omega) (by simp only [BKZ_BETA] at hm hu ⊢; omega),
      hregs30, hmem30, ?_, Or.inl ⟨hneg, hpc30⟩⟩
    rw [getS_of_mem_eq hm30]; exact hcent29
  · -- Nonnegative remainder: divide by D[pos+u], find rad, set lo/hi/c[u]!
    have hle : rho_next ≤ R_cur := not_lt.mp hneg
    have hslt_f : (s29.getReg .x6).slt 0#64 = false := by rw [hx6_slt, decide_eq_false hneg]
    obtain ⟨s30, r30, hpc30, hm30, hr30⟩ := step_br_ex (regions := regions) (s := s29)
      (idx := 1576) (target := 1577) (by omega) hpc29 dec_1576
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [getReg_x0, hslt_f, hpc29]
        simp only [Bool.false_eq_true, ite_false]
        exact congrArg s29.setPC (pc_add4 1576))
    have hregs30 : FPRegs bl.lay s30 := FPRegs.of_sregs (fun r _ => hr30 r) hregs29
    have hmeq30_27 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
    have hmem_s30 : MemExcept s s30 (EnterMod bl u) := hmem_s27.trans (MemExcept.of_mem_eq hmeq30_27 _)
    have hP30 : rdW s30 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
      rw [hmem_s30 _ (by simp only [OFF_POS, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega)
        (fun h => subtreeMod_disjoint_hdr bl (u := u) (Or.inr (Or.inl rfl)) (enterMod_subset_subtreeMod bl h))]
      exact hP
    have hU30 : rdW s30 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u := by
      rw [hmem_s30 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (enterMod_disjoint_u bl)]
      exact hU
    have hremU30 : getU s30 (bl.lay.slot 0) FP_L_W = (R_cur - rho_next).toNat :=
      getU_eq_toNat_of_getS (by rw [getS_of_mem_eq hmeq30_27]; exact hslot0_val27) (Int.sub_nonneg.mpr hle)
    have hd_bnd := dAddr_bounds bl (r := pos + u) (by omega)
    have hDuU30 : getU s30 (bl.lay.dAddr (pos + u)) FP_L_W = (D (pos + u)).toNat := by
      apply getU_eq_toNat_of_getS _ hDu_pos.le
      rw [MemExcept.getS_eq hmem_s30 (bl.lay.dAddr_ok (by omega)).lt_pow64
        (fun w hw h => subtreeMod_disjoint_bBase_bkz bl (u := u) (a := bl.lay.dAddr (pos + u) + 8 * w)
          (by omega) (by omega) (enterMod_subset_subtreeMod bl h))]
      exact hDu
    have hdiv_toNat : (R_cur - rho_next).toNat / (D (pos + u)).toNat = ((R_cur - rho_next) / D (pos + u)).toNat := by
      have h1 : (R_cur - rho_next) / D (pos + u) = ↑((R_cur - rho_next).toNat / (D (pos + u)).toNat) := by
        have ha : (R_cur - rho_next) = ↑(R_cur - rho_next).toNat := (Int.toNat_of_nonneg (Int.sub_nonneg.mpr hle)).symm
        have hb : D (pos + u) = ↑(D (pos + u)).toNat := (Int.toNat_of_nonneg hDu_pos.le).symm
        conv_lhs => rw [ha, hb]
        rfl
      rw [h1]; exact (Int.toNat_natCast _).symm
    obtain ⟨rad, s31, r31, hpc31, hregs31, hmem31, hx7_31, hrad1, hrad_le, hq_rad⟩ :=
      enum_enter_phase2 bl hm hu hpos (Int.lt_toNat.mpr hDu_pos) (by rw [hdiv_toNat]; exact hq_lt hle)
        hpc30 hregs30 hP30 hU30 hremU30 hDuU30
    have hdisj_bkz : ∀ a, bl.bkzBase ≤ a → ¬ (InRange a bl.lay.tb (bl.lay.slot 20) ∨ DivHdr bl.lay.sb a) := by
      intro a ha; have h1 := slot20_le_bkzBase bl; have h2 := sb256_le_bkzBase bl
      rintro (h | h)
      · simp only [InRange] at h; omega
      · simp only [DivHdr, InRange] at h; rcases h with h | h <;> omega
    have hU31 : rdW s31 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u := by
      rw [hmem31 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (hdisj_bkz _ (by omega))]; exact hU30
    have hcent31 : getS s31 (bl.centerAddr u) FP_L_W = fpCenter MU pos m cv u := by
      rw [MemExcept.getS_eq hmem31 hcenter_ok.lt_pow64 (fun w _ => hdisj_bkz _ (by unfold BkzLayout.centerAddr; omega)),
          getS_of_mem_eq hm30]
      exact hcent29
    have hcmid_bnd := fpCenter_div_powP_bounds (k := k) hm hcv_bnd hMU_bnd
    have hcmid31 : rdW s31 (bl.centerAddr u + 8 * FP_P_WORDS) = BitVec.ofInt 64 (fpCenter MU pos m cv u / (2 : Int) ^ FP_P) := by
      have hto := rdW_shift_P_eq (s := s31) (ptr := bl.centerAddr u)
        (by rw [hcent31]; exact hcmid_bnd.1) (by rw [hcent31]; exact hcmid_bnd.2)
      rw [hcent31] at hto; rw [← hto, BitVec.ofInt_toInt]
    obtain ⟨s32, r32, hpc32, hregs32, hmem32, hlo32, hhi32, hc32⟩ :=
      enum_enter_phase3 bl huB hpc31 hregs31 hx7_31 hU31 hcmid31
    have hmem_s32 : MemExcept s s32 (EnterMod bl u) :=
      hmem_s30.trans
        ((hmem31.mono fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))).trans
          (hmem32.mono fun _ h => by
            rcases h with h | h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hcent32 : getS s32 (bl.centerAddr u) FP_L_W = fpCenter MU pos m cv u := by
      rw [← hcent31]
      exact MemExcept.getS_eq hmem32 hcenter_ok.lt_pow64 (fun w hw => by
        rintro (h | h | h)
        · simp only [BkzLayout.centerAddr, BkzLayout.loAddr, OFF_CENTER, OFF_LO, BKZ_BETA, FP_L_W] at h huB; omega
        · simp only [BkzLayout.centerAddr, BkzLayout.hiAddr, OFF_CENTER, OFF_HI, BKZ_BETA, FP_L_W] at h huB; omega
        · simp only [BkzLayout.centerAddr, BkzLayout.cAddr, OFF_CENTER, OFF_C, BKZ_BETA, FP_L_W] at h huB; omega)
    have hrun_all := ((hrun_pre.thenDo (GuardedRunsLe.of_exact r30)).thenDo r31).thenDo r32
    refine ⟨s32, hrun_all.mono
      (by simp only [BKZ_BETA] at hm hu ⊢; omega)
      (by simp only [BKZ_BETA] at hm hu ⊢; omega),
      hregs32, hmem_s32, hcent32,
      Or.inr ⟨rad, hle, hrad1, hrad_le, by rwa [← hdiv_toNat], hpc32, hlo32, hhi32, hc32⟩⟩

-- =====================================================================
-- 9. `enum_try_c` (`1623..1726`): loop exit and partial norm update
-- =====================================================================

private theorem enum_try_c_exit {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u : Nat} {cu hiu : Int}
    (huB : u < BKZ_BETA)
    (hcu64 : -(2 ^ 63 : Int) ≤ cu ∧ cu < 2 ^ 63)
    (hhi64 : -(2 ^ 63 : Int) ≤ hiu ∧ hiu < 2 ^ 63)
    (hgt : hiu < cu)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_try_c))
    (hregs : FPRegs bl.lay s)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u)
    (hcu : rdW s (bl.cAddr u) = BitVec.ofInt 64 cu)
    (hhi : rdW s (bl.hiAddr u) = BitVec.ofInt 64 hiu) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 25 25 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_backtrack) ∧
      sf.mem = s.mem ∧
      FPRegs bl.lay sf := by
  have hk1 := bl.lay.hk1
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hc_w := bl.c_word_ok huB
  have hhi_w := bl.hi_word_ok huB
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1623)
    (by omega) hpc dec_1623
    (pc_jal_bwd (idx := 1623) (off := 2096440) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1624) (addr := bl.bkzBase + OFF_U) (by omega) hpc1 dec_1624
    (by rw [hx28_1', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  have hx5_u2 : s2.getReg .x5 = BitVec.ofNat 64 u := by rw [hx5_2, rdW_of_mem_eq hm1]; exact hU
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_slli3_nat_ex (regions := regions) (s := s2)
    (idx := 1625) (rd := .x5) (rs1 := .x5) (a := u)
    (by omega) hpc2 dec_1625 hx5_u2 (by unfold BKZ_BETA at huB; omega) (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1')
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
    (idx := 1626) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_C) (imm := 128)
    (by omega) hpc3 dec_1626 hx28_3 (by decide) rfl (by decide)
  have hregs4 := fpRegs_of_ne_e hr4 (by simp [IsSReg]) hregs3
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_add_nat_ex (regions := regions) (s := s4)
    (idx := 1627) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + OFF_C) (b := 8 * u)
    (by omega) hpc4 dec_1627 hx6_4 ((hr4 .x5 (by decide)).trans hx5_3) (by decide)
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  have hx6_c5 : s5.getReg .x6 = BitVec.ofNat 64 (bl.cAddr u) := by rw [hx6_5]; unfold BkzLayout.cAddr; rfl
  obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 1628) (addr := bl.cAddr u) (by omega) hpc5 dec_1628
    (by rw [hx6_c5, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hc_w.toRead.1 hc_w.toRead.2.1 hc_w.toRead.2.2 (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 (by simp [IsSReg]) hregs5
  have hmeq5 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hx29_cu6 : s6.getReg .x29 = BitVec.ofInt 64 cu := by rw [hx29_6, rdW_of_mem_eq hmeq5]; exact hcu
  have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans hx28_3))
  have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 (8 * u) :=
    (hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3))
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := s6)
    (idx := 1629) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_HI) (imm := 992)
    (by omega) hpc6 dec_1629 hx28_6 (by decide) rfl (by decide)
  have hregs7 := fpRegs_of_ne_e hr7 (by simp [IsSReg]) hregs6
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_add_nat_ex (regions := regions) (s := s7)
    (idx := 1630) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + OFF_HI) (b := 8 * u)
    (by omega) hpc7 dec_1630 hx6_7 ((hr7 .x5 (by decide)).trans hx5_6) (by decide)
  have hregs8 := fpRegs_of_ne_e hr8 (by simp [IsSReg]) hregs7
  have hx6_hi8 : s8.getReg .x6 = BitVec.ofNat 64 (bl.hiAddr u) := by rw [hx6_8]; unfold BkzLayout.hiAddr; rfl
  obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1631) (addr := bl.hiAddr u) (by omega) hpc8 dec_1631
    (by rw [hx6_hi8, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hhi_w.toRead.1 hhi_w.toRead.2.1 hhi_w.toRead.2.2 (by decide)
  have hregs9 := fpRegs_of_ne_e hr9 (by simp [IsSReg]) hregs8
  have hmeq9 : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans hmeq5)))
  have hx30_hi9 : s9.getReg .x30 = BitVec.ofInt 64 hiu := by
    rw [hx30_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hmeq5)))]; exact hhi
  have hx29_cu9 : s9.getReg .x29 = BitVec.ofInt 64 cu :=
    (hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans hx29_cu6))
  have hslt : (BitVec.ofInt 64 hiu).slt (BitVec.ofInt 64 cu) = true := by
    rw [bv64_slt_ofInt hhi64.1 hhi64.2 hcu64.1 hcu64.2, decide_eq_true hgt]
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
    (idx := 1632) (target := lbl_enum_backtrack) (by omega) hpc9 dec_1632
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by
      dsimp only [execInstrBr]
      rw [hx30_hi9, hx29_cu9, hslt, hpc9]
      simp only [ite_true]
      exact congrArg s9.setPC (pc_branch_fwd (idx := 1632) (off := 504)
        (target := 1758) (by decide) (by omega)))
  have hregs10 : FPRegs bl.lay s10 := FPRegs.of_sregs (fun r _ => hr10 r) hregs9
  have hrun :=
    r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
    |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
    |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
    |>.thenDo (GuardedRunsLe.of_exact r10)
  exact ⟨s10, hrun.mono (by omega) (by omega), hpc10, hm10.trans hmeq9, hregs10⟩

private theorem enum_try_c_diff_t1 {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u : Nat} {cu hiu cent : Int}
    (huB : u < BKZ_BETA)
    (hcu64 : -(2 ^ 63 : Int) ≤ cu ∧ cu < 2 ^ 63)
    (hhi64 : -(2 ^ 63 : Int) ≤ hiu ∧ hiu < 2 ^ 63)
    (hle : cu ≤ hiu)
    (hdiff_fit : FitsW (cu * (2 : Int) ^ FP_P - cent))
    (ht1_fit : (cu * (2 : Int) ^ FP_P - cent) ^ 2 / (2 : Int) ^ FP_P < 2 ^ (64 * FP_L_W - 1))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_try_c))
    (hregs : FPRegs bl.lay s)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u)
    (hcu : rdW s (bl.cAddr u) = BitVec.ofInt 64 cu)
    (hhi : rdW s (bl.hiAddr u) = BitVec.ofInt 64 hiu)
    (hcent : getS s (bl.centerAddr u) FP_L_W = cent) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 202000 202000 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1675) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (SlotMod bl) ∧
      getS sf (bl.lay.slot 1) FP_L_W = (cu * (2 : Int) ^ FP_P - cent) ^ 2 / (2 : Int) ^ FP_P := by
  have hk1 := bl.lay.hk1
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hc_w := bl.c_word_ok huB
  have hhi_w := bl.hi_word_ok huB
  have hcenter_ok := bl.center_ok huB
  have hslot0_ok : BufOk regions (bl.lay.slot 0) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 0) (w := 1) (by decide)
  have hslot0_lo_ok : BufOk regions (bl.lay.slot 0) FP_P_WORDS true :=
    hslot0_ok.sub (off := 0) (n := FP_P_WORDS) (by decide)
  have hslot0_hi_ok : BufOk regions (bl.lay.slot 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
    hslot0_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by decide)
  have hslot1_ok : BufOk regions (bl.lay.slot 1) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 1) (w := 1) (by decide)
  have hslot9_ok : BufOk regions (bl.lay.slot 9) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hslot10_ok : BufOk regions (bl.lay.slot 10) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hslot16_2_ok : BufOk regions (bl.lay.slot 16) (2 * FP_L_W) true := by
    simpa using bl.lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hslot16_hi_ok : BufOk regions (bl.lay.slot 16 + 8 * FP_P_WORDS) FP_L_W true :=
    hslot16_2_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by decide)
  -- 1623..1632: fall through BLT (hiu >= cu)
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1623)
    (by omega) hpc dec_1623
    (pc_jal_bwd (idx := 1623) (off := 2096440) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1624) (addr := bl.bkzBase + OFF_U) (by omega) hpc1 dec_1624
    (by rw [hx28_1', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  have hx5_u2 : s2.getReg .x5 = BitVec.ofNat 64 u := by rw [hx5_2, rdW_of_mem_eq hm1]; exact hU
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_slli3_nat_ex (regions := regions) (s := s2)
    (idx := 1625) (rd := .x5) (rs1 := .x5) (a := u)
    (by omega) hpc2 dec_1625 hx5_u2 (by unfold BKZ_BETA at huB; omega) (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1')
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
    (idx := 1626) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_C) (imm := 128)
    (by omega) hpc3 dec_1626 hx28_3 (by decide) rfl (by decide)
  have hregs4 := fpRegs_of_ne_e hr4 (by simp [IsSReg]) hregs3
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_add_nat_ex (regions := regions) (s := s4)
    (idx := 1627) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + OFF_C) (b := 8 * u)
    (by omega) hpc4 dec_1627 hx6_4 ((hr4 .x5 (by decide)).trans hx5_3) (by decide)
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  have hx6_c5 : s5.getReg .x6 = BitVec.ofNat 64 (bl.cAddr u) := by rw [hx6_5]; unfold BkzLayout.cAddr; rfl
  obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 1628) (addr := bl.cAddr u) (by omega) hpc5 dec_1628
    (by rw [hx6_c5, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hc_w.toRead.1 hc_w.toRead.2.1 hc_w.toRead.2.2 (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 (by simp [IsSReg]) hregs5
  have hmeq5 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hx29_cu6 : s6.getReg .x29 = BitVec.ofInt 64 cu := by rw [hx29_6, rdW_of_mem_eq hmeq5]; exact hcu
  have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans hx28_3))
  have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 (8 * u) :=
    (hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3))
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := s6)
    (idx := 1629) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_HI) (imm := 992)
    (by omega) hpc6 dec_1629 hx28_6 (by decide) rfl (by decide)
  have hregs7 := fpRegs_of_ne_e hr7 (by simp [IsSReg]) hregs6
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_add_nat_ex (regions := regions) (s := s7)
    (idx := 1630) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + OFF_HI) (b := 8 * u)
    (by omega) hpc7 dec_1630 hx6_7 ((hr7 .x5 (by decide)).trans hx5_6) (by decide)
  have hregs8 := fpRegs_of_ne_e hr8 (by simp [IsSReg]) hregs7
  have hx6_hi8 : s8.getReg .x6 = BitVec.ofNat 64 (bl.hiAddr u) := by rw [hx6_8]; unfold BkzLayout.hiAddr; rfl
  obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1631) (addr := bl.hiAddr u) (by omega) hpc8 dec_1631
    (by rw [hx6_hi8, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hhi_w.toRead.1 hhi_w.toRead.2.1 hhi_w.toRead.2.2 (by decide)
  have hregs9 := fpRegs_of_ne_e hr9 (by simp [IsSReg]) hregs8
  have hx30_hi9 : s9.getReg .x30 = BitVec.ofInt 64 hiu := by
    rw [hx30_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hmeq5)))]; exact hhi
  have hx29_cu9 : s9.getReg .x29 = BitVec.ofInt 64 cu :=
    (hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans hx29_cu6))
  have hslt : (BitVec.ofInt 64 hiu).slt (BitVec.ofInt 64 cu) = false := by
    rw [bv64_slt_ofInt hhi64.1 hhi64.2 hcu64.1 hcu64.2, decide_eq_false (not_lt.mpr hle)]
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
    (idx := 1632) (target := 1633) (by omega) hpc9 dec_1632
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by
      dsimp only [execInstrBr]
      rw [hx30_hi9, hx29_cu9, hslt, hpc9]
      simp only [Bool.false_eq_true, ite_false]
      exact congrArg s9.setPC (pc_add4 1632))
  have hregs10 : FPRegs bl.lay s10 := FPRegs.of_sregs (fun r _ => hr10 r) hregs9
  have hmeq10 : s10.mem = s.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hmeq5))))
  -- 1633..1635: bi_zero(slot 0, 33)
  obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_addi_nat_ex (regions := regions) (s := s10)
    (idx := 1633) (rd := .x10) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc10 dec_1633 hregs10.hx22 (by decide) rfl (by decide)
  have hregs11 := fpRegs_of_ne_e hr11 not_isSReg_x10_e hregs10
  have hx10_slot0 : s11.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 0) := by rw [hx10_11]; unfold FPLayout.slot; simp
  obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11)
    (idx := 1634) (rd := .x11) (rs1 := .x0) (a := 0) (off := FP_P_WORDS) (imm := 67)
    (by omega) hpc11 dec_1634 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs12 := fpRegs_of_ne_e hr12 not_isSReg_x11_e hregs11
  obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (s := s12)
    (idx := 1635) (target := lbl_bi_zero) (rd := .x1) (by omega) hpc12 dec_1635
    (pc_jal_bwd (idx := 1635) (off := 2090976) (target := 91)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs13 := fpRegs_of_ne_e hr13 not_isSReg_x1_e hregs12
  obtain ⟨s14, r14, hpc14, hr14, hmem14, hzero14⟩ := run_bi_zero (regions := regions) (s := s13)
    (dst := bl.lay.slot 0) (L := FP_P_WORDS) (ret := 1636)
    hslot0_lo_ok (by decide) (by omega) hpc13 hx1_13
    ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_slot0))
    ((hr13 .x11 (by decide)).trans (by simpa using hx11_12))
  have hregs14 := FPRegs.of_leaf hr14 hregs13
  have hmeq13 : s13.mem = s.mem := hm13.trans (hm12.trans (hm11.trans hmeq10))
  -- 1636..1646: bi_set_i64(slot 0 + 264, c[u], 17)
  obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := call_get_bkz_base bl.lay hk1 (idx := 1636)
    (by omega) hpc14 dec_1636
    (pc_jal_bwd (idx := 1636) (off := 2096388) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs14
  have hregs15 := fpRegs_of_get_bkz_base_e hr15 hregs14
  have hx28_15' : s15.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_15]; rfl
  have hslot0_lo_bkz : bl.lay.slot 0 + 8 * FP_P_WORDS ≤ bl.bkzBase := by
    have h1 := slot0_add_le_bkzBase bl; unfold FP_P_WORDS FP_L_W at *; omega
  obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
    (idx := 1637) (addr := bl.bkzBase + OFF_U) (by omega) hpc15 dec_1637
    (by rw [hx28_15', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs16 := fpRegs_of_ne_e hr16 (by simp [IsSReg]) hregs15
  have hx5_u16 : s16.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_16, rdW_of_mem_eq hm15,
        hmem14.rdW_eq (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (Or.inr (by omega)),
        rdW_of_mem_eq hmeq13]
    exact hU
  obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_slli3_nat_ex (regions := regions) (s := s16)
    (idx := 1638) (rd := .x5) (rs1 := .x5) (a := u)
    (by omega) hpc16 dec_1638 hx5_u16 (by unfold BKZ_BETA at huB; omega) (by decide)
  have hregs17 := fpRegs_of_ne_e hr17 (by simp [IsSReg]) hregs16
  obtain ⟨s18, r18, hpc18, hm18, hx6_18, hr18⟩ := step_addi_nat_ex (regions := regions) (s := s17)
    (idx := 1639) (rd := .x6) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_C) (imm := 128)
    (by omega) hpc17 dec_1639 ((hr17 .x28 (by decide)).trans ((hr16 .x28 (by decide)).trans hx28_15'))
    (by decide) rfl (by decide)
  have hregs18 := fpRegs_of_ne_e hr18 (by simp [IsSReg]) hregs17
  obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_add_nat_ex (regions := regions) (s := s18)
    (idx := 1640) (rd := .x6) (rs1 := .x6) (rs2 := .x5) (a := bl.bkzBase + OFF_C) (b := 8 * u)
    (by omega) hpc18 dec_1640 hx6_18 ((hr18 .x5 (by decide)).trans hx5_17) (by decide)
  have hregs19 := fpRegs_of_ne_e hr19 (by simp [IsSReg]) hregs18
  have hx6_c19 : s19.getReg .x6 = BitVec.ofNat 64 (bl.cAddr u) := by rw [hx6_19]; unfold BkzLayout.cAddr; rfl
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_ld_ex (regions := regions) (s := s19)
    (idx := 1641) (addr := bl.cAddr u) (by omega) hpc19 dec_1641
    (by rw [hx6_c19, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl,
            bv64_add_sext12_nat (by decide)]; simp)
    hc_w.toRead.1 hc_w.toRead.2.1 hc_w.toRead.2.2 (by decide)
  have hregs20 := fpRegs_of_ne_e hr20 not_isSReg_x11_e hregs19
  have hmeq19_14 : s19.mem = s14.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15)))
  have hx11_cu20 : s20.getReg .x11 = BitVec.ofInt 64 cu := by
    rw [hx11_20, rdW_of_mem_eq hmeq19_14,
        hmem14.rdW_eq (by simp only [BkzLayout.cAddr, OFF_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega)
          (Or.inr (by unfold BkzLayout.cAddr; omega)),
        rdW_of_mem_eq hmeq13]
    exact hcu
  obtain ⟨s21, r21, hpc21, hm21, hx10_21, hr21⟩ := step_addi_nat_ex (regions := regions) (s := s20)
    (idx := 1642) (rd := .x10) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc20 dec_1642 hregs20.hx22 (by decide) rfl (by decide)
  have hregs21 := fpRegs_of_ne_e hr21 not_isSReg_x10_e hregs20
  obtain ⟨s22, r22, hpc22, hm22, hx7_22, hr22⟩ := step_addi_nat_ex (regions := regions) (s := s21)
    (idx := 1643) (rd := .x7) (rs1 := .x0) (a := 0) (off := 8 * FP_P_WORDS) (imm := 536)
    (by omega) hpc21 dec_1643 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs22 := fpRegs_of_ne_e hr22 (by simp [IsSReg]) hregs21
  obtain ⟨s23, r23, hpc23, hm23, hx10_23, hr23⟩ := step_add_nat_ex (regions := regions) (s := s22)
    (idx := 1644) (rd := .x10) (rs1 := .x10) (rs2 := .x7) (a := bl.lay.tb) (b := 8 * FP_P_WORDS)
    (by omega) hpc22 dec_1644 ((hr22 .x10 (by decide)).trans (by simpa using hx10_21)) (by simpa using hx7_22) (by decide)
  have hregs23 := fpRegs_of_ne_e hr23 not_isSReg_x10_e hregs22
  have hx10_hi23 : s23.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 0 + 8 * FP_P_WORDS) := by
    rw [hx10_23]; unfold FPLayout.slot; simp
  obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_addi_nat_ex (regions := regions) (s := s23)
    (idx := 1645) (rd := .x12) (rs1 := .x0) (a := 0) (off := FP_L_W - FP_P_WORDS) (imm := 27)
    (by omega) hpc23 dec_1645 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs24 := fpRegs_of_ne_e hr24 not_isSReg_x12_e hregs23
  obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (s := s24)
    (idx := 1646) (target := lbl_bi_set_i64) (rd := .x1) (by omega) hpc24 dec_1646
    (pc_jal_bwd (idx := 1646) (off := 2091004) (target := 109)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs25 := fpRegs_of_ne_e hr25 not_isSReg_x1_e hregs24
  obtain ⟨s26, r26, hpc26, hr26, hmem26, hset26⟩ := run_bi_set_i64 (regions := regions) (s := s25)
    (dst := bl.lay.slot 0 + 8 * FP_P_WORDS) (L := FP_L_W - FP_P_WORDS) (ret := 1647) (val := BitVec.ofInt 64 cu)
    hslot0_hi_ok (by decide) (by decide) (by omega) hpc25 hx1_25
    ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans hx10_hi23))
    ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans ((hr23 .x11 (by decide)).trans
      ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans hx11_cu20)))))
    ((hr25 .x12 (by decide)).trans (by simpa using hx12_24))
  have hregs26 := FPRegs.of_leaf hr26 hregs25
  have hmeq25_14 : s25.mem = s14.mem :=
    hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans hmeq19_14)))))
  have hslot0_val26 : getS s26 (bl.lay.slot 0) FP_L_W = cu * (2 : Int) ^ FP_P := by
    apply getS_zero_lo_set_hi
    · have hgetU : getU s26 (bl.lay.slot 0) FP_P_WORDS = getU s14 (bl.lay.slot 0) FP_P_WORDS := by
        apply getU_congr; intro j hj
        rw [hmem26.rdW_eq (by have hlt := hslot0_lo_ok.lt_pow64; unfold FP_P_WORDS at hj hlt; omega)
          (Or.inl (by unfold FP_P_WORDS at hj ⊢; omega)), rdW_of_mem_eq hmeq25_14]
      rw [hgetU]; exact hzero14
    · rw [hset26, bv64_toInt_ofInt hcu64.1 hcu64.2]
  have hmem_s26 : MemExcept s s26 (SlotMod bl) := by
    have h14 : MemExcept s13 s14 (SlotMod bl) :=
      MemExcept.of_memOnlyIn hmem14 (fun a h1 h2 => Or.inl (inRange_of_slot_range bl (n := 0) (by decide) h1
        (by simp only [FP_P_WORDS, FP_L_W] at h2 ⊢; omega)))
    have h26 : MemExcept s25 s26 (SlotMod bl) :=
      MemExcept.of_memOnlyIn hmem26 (fun a h1 h2 => Or.inl (inRange_of_slot_range bl (n := 0) (by decide)
        (by omega) (by simp only [FP_P_WORDS, FP_L_W] at h2 ⊢; omega)))
    exact (MemExcept.of_mem_eq hmeq13 _).trans (h14.trans ((MemExcept.of_mem_eq hmeq25_14 _).trans h26))
  -- 1647..1657: slot 0 := slot 0 - center[u]
  obtain ⟨s27, r27, hpc27, hm27, hx28_27, hr27⟩ := call_get_bkz_base bl.lay hk1 (idx := 1647)
    (by omega) hpc26 dec_1647
    (pc_jal_bwd (idx := 1647) (off := 2096344) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs26
  have hregs27 := fpRegs_of_get_bkz_base_e hr27 hregs26
  have hx28_27' : s27.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_27]; rfl
  have hslotMod_disj_bkz : ∀ a, bl.bkzBase ≤ a → ¬ SlotMod bl a := by
    intro a ha; have h1 := slot20_le_bkzBase bl; have h2 := sb256_le_bkzBase bl
    rintro (h | h)
    · simp only [InRange] at h; omega
    · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
  obtain ⟨s28, r28, hpc28, hm28, hx5_28, hr28⟩ := step_ld_ex (regions := regions) (s := s27)
    (idx := 1648) (addr := bl.bkzBase + OFF_U) (by omega) hpc27 dec_1648
    (by rw [hx28_27', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs28 := fpRegs_of_ne_e hr28 (by simp [IsSReg]) hregs27
  have hx5_u28 : s28.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_28, rdW_of_mem_eq hm27,
        hmem_s26 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (hslotMod_disj_bkz _ (by omega))]
    exact hU
  obtain ⟨s29, r29, hpc29, hm29, hx6_29, hr29⟩ := step_mul_nat_ex (regions := regions) (s := s28)
    (idx := 1649) (rd := .x6) (rs1 := .x5) (rs2 := .x18) (a := u) (b := 8 * FP_L_W)
    (by omega) hpc28 dec_1649 hx5_u28 hregs28.hx18 (by decide)
  have hregs29 := fpRegs_of_ne_e hr29 (by simp [IsSReg]) hregs28
  obtain ⟨s30, r30, hpc30, hm30, hx7_30, hr30⟩ := step_lui_ex (regions := regions) (s := s29)
    (idx := 1650) (rd := .x7) (imm := 7)
    (val := ((7 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)
    (by omega) hpc29 dec_1650 (by decide) rfl
  have hregs30 := fpRegs_of_ne_e hr30 (by simp [IsSReg]) hregs29
  obtain ⟨s31, r31, hpc31, hm31, hx7_31, hr31⟩ := step_addi_bv_ex (regions := regions) (s := s30)
    (idx := 1651) (rd := .x7) (rs1 := .x7) (off := 1184)
    (v1 := ((7 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)
    (by omega) hpc30 dec_1651 (by decide) hx7_30
  have hregs31 := fpRegs_of_ne_e hr31 (by simp [IsSReg]) hregs30
  have hx7_off31 : s31.getReg .x7 = BitVec.ofNat 64 OFF_CENTER := by rw [hx7_31]; exact lui_3_addi_3968
  obtain ⟨s32, r32, hpc32, hm32, hx12_32, hr32⟩ := step_add_nat_ex (regions := regions) (s := s31)
    (idx := 1652) (rd := .x12) (rs1 := .x28) (rs2 := .x7) (a := bl.bkzBase) (b := OFF_CENTER)
    (by omega) hpc31 dec_1652
    ((hr31 .x28 (by decide)).trans ((hr30 .x28 (by decide)).trans ((hr29 .x28 (by decide)).trans
      ((hr28 .x28 (by decide)).trans hx28_27')))) hx7_off31 (by decide)
  have hregs32 := fpRegs_of_ne_e hr32 not_isSReg_x12_e hregs31
  obtain ⟨s33, r33, hpc33, hm33, hx12_33, hr33⟩ := step_add_nat_ex (regions := regions) (s := s32)
    (idx := 1653) (rd := .x12) (rs1 := .x12) (rs2 := .x6) (a := bl.bkzBase + OFF_CENTER) (b := u * (8 * FP_L_W))
    (by omega) hpc32 dec_1653 hx12_32
    ((hr32 .x6 (by decide)).trans ((hr31 .x6 (by decide)).trans ((hr30 .x6 (by decide)).trans hx6_29))) (by decide)
  have hregs33 := fpRegs_of_ne_e hr33 not_isSReg_x12_e hregs32
  have hx12_cent33 : s33.getReg .x12 = BitVec.ofNat 64 (bl.centerAddr u) := by
    rw [hx12_33]; unfold BkzLayout.centerAddr; rfl
  obtain ⟨s34, r34, hpc34, hm34, hx10_34, hr34⟩ := step_addi_nat_ex (regions := regions) (s := s33)
    (idx := 1654) (rd := .x10) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc33 dec_1654 hregs33.hx22 (by decide) rfl (by decide)
  have hregs34 := fpRegs_of_ne_e hr34 not_isSReg_x10_e hregs33
  have hx10_s0_34 : s34.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 0) := by rw [hx10_34]; unfold FPLayout.slot; simp
  obtain ⟨s35, r35, hpc35, hm35, hx11_35, hr35⟩ := step_addi_nat_ex (regions := regions) (s := s34)
    (idx := 1655) (rd := .x11) (rs1 := .x10) (a := bl.lay.slot 0) (off := 0) (imm := 0)
    (by omega) hpc34 dec_1655 hx10_s0_34 (by decide) rfl (by decide)
  have hregs35 := fpRegs_of_ne_e hr35 not_isSReg_x11_e hregs34
  obtain ⟨s36, r36, hpc36, hm36, hx13_36, hr36⟩ := step_addi_nat_ex (regions := regions) (s := s35)
    (idx := 1656) (rd := .x13) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc35 dec_1656 hregs35.hx9 (by decide) rfl (by decide)
  have hregs36 := fpRegs_of_ne_e hr36 (by simp [IsSReg]) hregs35
  obtain ⟨s37, r37, hpc37, hm37, hx1_37, hr37⟩ := step_jal_ex (regions := regions) (s := s36)
    (idx := 1657) (target := lbl_bi_sub) (rd := .x1) (by omega) hpc36 dec_1657
    (pc_jal_bwd (idx := 1657) (off := 2091128) (target := 151)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs37 := fpRegs_of_ne_e hr37 not_isSReg_x1_e hregs36
  have hslot0_lt_bkz := slot0_add_le_bkzBase bl
  obtain ⟨s38, r38, hpc38, hr38, hmem38, hsub38⟩ := run_bi_sub (regions := regions) (s := s37)
    (dst := bl.lay.slot 0) (pa := bl.lay.slot 0) (pb := bl.centerAddr u) (L := FP_L_W) (ret := 1658)
    hslot0_ok hslot0_ok.toRead hcenter_ok.toRead (Or.inl rfl)
    (Or.inr (Or.inl (by unfold BkzLayout.centerAddr; omega)))
    (by decide) (by omega) hpc37 hx1_37
    ((hr37 .x10 (by decide)).trans ((hr36 .x10 (by decide)).trans ((hr35 .x10 (by decide)).trans hx10_s0_34)))
    ((hr37 .x11 (by decide)).trans ((hr36 .x11 (by decide)).trans (by simpa using hx11_35)))
    ((hr37 .x12 (by decide)).trans ((hr36 .x12 (by decide)).trans ((hr35 .x12 (by decide)).trans
      ((hr34 .x12 (by decide)).trans hx12_cent33))))
    ((hr37 .x13 (by decide)).trans (by simpa using hx13_36))
  have hregs38 := FPRegs.of_leaf hr38 hregs37
  have hmeq37_26 : s37.mem = s26.mem :=
    hm37.trans (hm36.trans (hm35.trans (hm34.trans (hm33.trans (hm32.trans (hm31.trans
      (hm30.trans (hm29.trans (hm28.trans hm27)))))))))
  have hdiff38 : getS s38 (bl.lay.slot 0) FP_L_W = cu * (2 : Int) ^ FP_P - cent := by
    have hpa : getS s37 (bl.lay.slot 0) FP_L_W = cu * (2 : Int) ^ FP_P := by
      rw [getS_of_mem_eq hmeq37_26]; exact hslot0_val26
    have hpb : getS s37 (bl.centerAddr u) FP_L_W = cent := by
      rw [getS_of_mem_eq hmeq37_26,
          MemExcept.getS_eq hmem_s26 hcenter_ok.lt_pow64 (fun w _ => hslotMod_disj_bkz _ (by unfold BkzLayout.centerAddr; omega))]
      exact hcent
    have hres := getS_sub_of_mod (s := s37) (s' := s38) (dst := bl.lay.slot 0)
      (pa := bl.lay.slot 0) (pb := bl.centerAddr u) (M := FP_L_W) (by decide) hsub38
      (by rw [hpa, hpb]; exact hdiff_fit.1) (by rw [hpa, hpb]; exact hdiff_fit.2)
    rw [hres, hpa, hpb]
  clear hsub38
  -- 1658..1664: slot 16 := slot 0 * slot 0
  obtain ⟨s39, r39, hpc39, hm39, hx10_39, hr39⟩ := step_addi_nat_ex (regions := regions) (s := s38)
    (idx := 1658) (rd := .x10) (rs1 := .x0) (a := 0) (off := 16) (imm := 16)
    (by omega) hpc38 dec_1658 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs39 := fpRegs_of_ne_e hr39 not_isSReg_x10_e hregs38
  obtain ⟨s40, r40, hpc40, hm40, hx10_40, hr40⟩ := step_mul_nat_ex (regions := regions) (s := s39)
    (idx := 1659) (rd := .x10) (rs1 := .x10) (rs2 := .x18) (a := 16) (b := 8 * FP_L_W)
    (by omega) hpc39 dec_1659 (by simpa using hx10_39) hregs39.hx18 (by decide)
  have hregs40 := fpRegs_of_ne_e hr40 not_isSReg_x10_e hregs39
  obtain ⟨s41, r41, hpc41, hm41, hx10_41, hr41⟩ := step_add_nat_ex (regions := regions) (s := s40)
    (idx := 1660) (rd := .x10) (rs1 := .x22) (rs2 := .x10) (a := bl.lay.tb) (b := 16 * (8 * FP_L_W))
    (by omega) hpc40 dec_1660 hregs40.hx22 hx10_40 (by decide)
  have hregs41 := fpRegs_of_ne_e hr41 not_isSReg_x10_e hregs40
  have hx10_s16 : s41.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 16) := by rw [hx10_41]; unfold FPLayout.slot; rfl
  obtain ⟨s42, r42, hpc42, hm42, hx11_42, hr42⟩ := step_addi_nat_ex (regions := regions) (s := s41)
    (idx := 1661) (rd := .x11) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc41 dec_1661 hregs41.hx22 (by decide) rfl (by decide)
  have hregs42 := fpRegs_of_ne_e hr42 not_isSReg_x11_e hregs41
  have hx11_s0 : s42.getReg .x11 = BitVec.ofNat 64 (bl.lay.slot 0) := by rw [hx11_42]; unfold FPLayout.slot; simp
  obtain ⟨s43, r43, hpc43, hm43, hx12_43, hr43⟩ := step_addi_nat_ex (regions := regions) (s := s42)
    (idx := 1662) (rd := .x12) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc42 dec_1662 hregs42.hx22 (by decide) rfl (by decide)
  have hregs43 := fpRegs_of_ne_e hr43 not_isSReg_x12_e hregs42
  have hx12_s0 : s43.getReg .x12 = BitVec.ofNat 64 (bl.lay.slot 0) := by rw [hx12_43]; unfold FPLayout.slot; simp
  obtain ⟨s44, r44, hpc44, hm44, hx13_44, hr44⟩ := step_addi_nat_ex (regions := regions) (s := s43)
    (idx := 1663) (rd := .x13) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc43 dec_1663 hregs43.hx9 (by decide) rfl (by decide)
  have hregs44 := fpRegs_of_ne_e hr44 (by simp [IsSReg]) hregs43
  obtain ⟨s45, r45, hpc45, hm45, hx1_45, hr45⟩ := step_jal_ex (regions := regions) (s := s44)
    (idx := 1664) (target := lbl_bi_mul_s) (rd := .x1) (by omega) hpc44 dec_1664
    (pc_jal_bwd (idx := 1664) (off := 2091572) (target := 269)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs45 := fpRegs_of_ne_e hr45 not_isSReg_x1_e hregs44
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  obtain ⟨s46, r46, hpc46, hr46, hmem46, hmul46⟩ := run_bi_mul_s (regions := regions) (s := s45)
    (dst := bl.lay.slot 16) (pa := bl.lay.slot 0) (pb := bl.lay.slot 0) (L := FP_L_W)
    (sb := bl.lay.sb) (tb := bl.lay.tb) (ret := 1665)
    hslot16_2_ok hslot0_ok.toRead hslot0_ok.toRead hslot9_ok hslot10_ok bl.lay.hdr_ok
    (by decide) (by decide) (by omega)
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FP_L_W; omega))
    (Or.inr (by unfold FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    hpc45 hx1_45
    ((hr45 .x10 (by decide)).trans ((hr44 .x10 (by decide)).trans ((hr43 .x10 (by decide)).trans
      ((hr42 .x10 (by decide)).trans hx10_s16))))
    ((hr45 .x11 (by decide)).trans ((hr44 .x11 (by decide)).trans ((hr43 .x11 (by decide)).trans hx11_s0)))
    ((hr45 .x12 (by decide)).trans ((hr44 .x12 (by decide)).trans hx12_s0))
    ((hr45 .x13 (by decide)).trans (by simpa using hx13_44))
    hregs45.hx18 hregs45.hx21 hregs45.hx22
  have hregs46 := FPRegs.of_calleeSaved hr46 hregs45
  have hmeq45_38 : s45.mem = s38.mem :=
    hm45.trans (hm44.trans (hm43.trans (hm42.trans (hm41.trans (hm40.trans hm39)))))
  have hsq46 : getS s46 (bl.lay.slot 16) (2 * FP_L_W) = (cu * (2 : Int) ^ FP_P - cent) ^ 2 := by
    rw [hmul46, getS_of_mem_eq hmeq45_38, hdiff38, sq]
  -- 1665..1674: slot 1 := copy(slot 16 + 264, 50)
  obtain ⟨s47, r47, hpc47, hm47, hx10_47, hr47⟩ := step_addi_nat_ex (regions := regions) (s := s46)
    (idx := 1665) (rd := .x10) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc46 dec_1665 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs47 := fpRegs_of_ne_e hr47 not_isSReg_x10_e hregs46
  obtain ⟨s48, r48, hpc48, hm48, hx10_48, hr48⟩ := step_mul_nat_ex (regions := regions) (s := s47)
    (idx := 1666) (rd := .x10) (rs1 := .x10) (rs2 := .x18) (a := 1) (b := 8 * FP_L_W)
    (by omega) hpc47 dec_1666 (by simpa using hx10_47) hregs47.hx18 (by decide)
  have hregs48 := fpRegs_of_ne_e hr48 not_isSReg_x10_e hregs47
  obtain ⟨s49, r49, hpc49, hm49, hx10_49, hr49⟩ := step_add_nat_ex (regions := regions) (s := s48)
    (idx := 1667) (rd := .x10) (rs1 := .x22) (rs2 := .x10) (a := bl.lay.tb) (b := 1 * (8 * FP_L_W))
    (by omega) hpc48 dec_1667 hregs48.hx22 hx10_48 (by decide)
  have hregs49 := fpRegs_of_ne_e hr49 not_isSReg_x10_e hregs48
  have hx10_s1 : s49.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 1) := by rw [hx10_49]; unfold FPLayout.slot; rfl
  obtain ⟨s50, r50, hpc50, hm50, hx11_50, hr50⟩ := step_addi_nat_ex (regions := regions) (s := s49)
    (idx := 1668) (rd := .x11) (rs1 := .x0) (a := 0) (off := 16) (imm := 16)
    (by omega) hpc49 dec_1668 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs50 := fpRegs_of_ne_e hr50 not_isSReg_x11_e hregs49
  obtain ⟨s51, r51, hpc51, hm51, hx11_51, hr51⟩ := step_mul_nat_ex (regions := regions) (s := s50)
    (idx := 1669) (rd := .x11) (rs1 := .x11) (rs2 := .x18) (a := 16) (b := 8 * FP_L_W)
    (by omega) hpc50 dec_1669 (by simpa using hx11_50) hregs50.hx18 (by decide)
  have hregs51 := fpRegs_of_ne_e hr51 not_isSReg_x11_e hregs50
  obtain ⟨s52, r52, hpc52, hm52, hx11_52, hr52⟩ := step_add_nat_ex (regions := regions) (s := s51)
    (idx := 1670) (rd := .x11) (rs1 := .x22) (rs2 := .x11) (a := bl.lay.tb) (b := 16 * (8 * FP_L_W))
    (by omega) hpc51 dec_1670 hregs51.hx22 hx11_51 (by decide)
  have hregs52 := fpRegs_of_ne_e hr52 not_isSReg_x11_e hregs51
  obtain ⟨s53, r53, hpc53, hm53, hx5_53, hr53⟩ := step_addi_nat_ex (regions := regions) (s := s52)
    (idx := 1671) (rd := .x5) (rs1 := .x0) (a := 0) (off := 8 * FP_P_WORDS) (imm := 536)
    (by omega) hpc52 dec_1671 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs53 := fpRegs_of_ne_e hr53 not_isSReg_x5_e hregs52
  obtain ⟨s54, r54, hpc54, hm54, hx11_54, hr54⟩ := step_add_nat_ex (regions := regions) (s := s53)
    (idx := 1672) (rd := .x11) (rs1 := .x11) (rs2 := .x5) (a := bl.lay.slot 16) (b := 8 * FP_P_WORDS)
    (by omega) hpc53 dec_1672 ((hr53 .x11 (by decide)).trans (by rw [hx11_52]; unfold FPLayout.slot; rfl))
    (by simpa using hx5_53) (by decide)
  have hregs54 := fpRegs_of_ne_e hr54 not_isSReg_x11_e hregs53
  obtain ⟨s55, r55, hpc55, hm55, hx12_55, hr55⟩ := step_addi_nat_ex (regions := regions) (s := s54)
    (idx := 1673) (rd := .x12) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc54 dec_1673 hregs54.hx9 (by decide) rfl (by decide)
  have hregs55 := fpRegs_of_ne_e hr55 not_isSReg_x12_e hregs54
  obtain ⟨s56, r56, hpc56, hm56, hx1_56, hr56⟩ := step_jal_ex (regions := regions) (s := s55)
    (idx := 1674) (target := lbl_bi_copy) (rd := .x1) (by omega) hpc55 dec_1674
    (pc_jal_bwd (idx := 1674) (off := 2090852) (target := 99)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs56 := fpRegs_of_ne_e hr56 not_isSReg_x1_e hregs55
  obtain ⟨s57, r57, hpc57, hr57, hmem57, hcp57⟩ := run_bi_copy_words (regions := regions) (s := s56)
    (dst := bl.lay.slot 1) (src := bl.lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 1675)
    hslot1_ok hslot16_hi_ok.toRead
    (Or.inr (Or.inl (by unfold FPLayout.slot FP_L_W FP_P_WORDS; omega)))
    (by decide) (by omega) hpc56 hx1_56
    ((hr56 .x10 (by decide)).trans ((hr55 .x10 (by decide)).trans ((hr54 .x10 (by decide)).trans
      ((hr53 .x10 (by decide)).trans ((hr52 .x10 (by decide)).trans ((hr51 .x10 (by decide)).trans
        ((hr50 .x10 (by decide)).trans hx10_s1)))))))
    ((hr56 .x11 (by decide)).trans ((hr55 .x11 (by decide)).trans hx11_54))
    ((hr56 .x12 (by decide)).trans (by simpa using hx12_55))
  have hregs57 := FPRegs.of_leaf hr57 hregs56
  have hmeq56_46 : s56.mem = s46.mem :=
    hm56.trans (hm55.trans (hm54.trans (hm53.trans (hm52.trans (hm51.trans (hm50.trans
      (hm49.trans (hm48.trans hm47))))))))
  have ht1_57 : getS s57 (bl.lay.slot 1) FP_L_W = (cu * (2 : Int) ^ FP_P - cent) ^ 2 / (2 : Int) ^ FP_P := by
    have hget : getS s57 (bl.lay.slot 1) FP_L_W = getS s46 (bl.lay.slot 16 + 8 * FP_P_WORDS) FP_L_W := by
      apply getS_congr_addr; intro j hj
      rw [hcp57 j hj, rdW_of_mem_eq hmeq56_46]
    rw [hget, getS_shift_P_copy (by rw [hsq46]; exact sq_nonneg _) (by rw [hsq46]; exact ht1_fit), hsq46]
  have hmem_all : MemExcept s s57 (SlotMod bl) := by
    have h38 : MemExcept s37 s38 (SlotMod bl) :=
      MemExcept.of_memOnlyIn hmem38 (fun a h1 h2 => Or.inl (inRange_of_slot_range bl (n := 0) (by decide) h1 h2))
    have h46 : MemExcept s45 s46 (SlotMod bl) := hmem46.mono fun a ha => by
      rcases ha with h | h | h
      · exact Or.inl (inRange_of_slot2_range bl (n := 16) (by decide) h.1 h.2)
      · exact Or.inr h
      · exact Or.inl ⟨by simp only [InRange, FP_L_W] at h ⊢; omega,
          by simp only [InRange, FPLayout.slot, FP_L_W] at h ⊢; omega⟩
    have h57 : MemExcept s56 s57 (SlotMod bl) :=
      MemExcept.of_memOnlyIn hmem57 (fun a h1 h2 => Or.inl (inRange_of_slot_range bl (n := 1) (by decide) h1 h2))
    exact hmem_s26.trans ((MemExcept.of_mem_eq hmeq37_26 _).trans
      (h38.trans ((MemExcept.of_mem_eq hmeq45_38 _).trans
        (h46.trans ((MemExcept.of_mem_eq hmeq56_46 _).trans h57)))))
  have hr_a :=
    r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
    |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
    |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
    |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
    |>.thenDo (GuardedRunsLe.of_exact r10) |>.thenDo (GuardedRunsLe.of_exact r11)
    |>.thenDo (GuardedRunsLe.of_exact r12) |>.thenDo (GuardedRunsLe.of_exact r13)
    |>.thenDo r14 |>.thenDo r15 |>.thenDo (GuardedRunsLe.of_exact r16)
    |>.thenDo (GuardedRunsLe.of_exact r17) |>.thenDo (GuardedRunsLe.of_exact r18)
    |>.thenDo (GuardedRunsLe.of_exact r19) |>.thenDo (GuardedRunsLe.of_exact r20)
    |>.thenDo (GuardedRunsLe.of_exact r21) |>.thenDo (GuardedRunsLe.of_exact r22)
    |>.thenDo (GuardedRunsLe.of_exact r23) |>.thenDo (GuardedRunsLe.of_exact r24)
    |>.thenDo (GuardedRunsLe.of_exact r25) |>.thenDo r26
  have hr_b :=
    r27.thenDo (GuardedRunsLe.of_exact r28) |>.thenDo (GuardedRunsLe.of_exact r29)
    |>.thenDo (GuardedRunsLe.of_exact r30) |>.thenDo (GuardedRunsLe.of_exact r31)
    |>.thenDo (GuardedRunsLe.of_exact r32) |>.thenDo (GuardedRunsLe.of_exact r33)
    |>.thenDo (GuardedRunsLe.of_exact r34) |>.thenDo (GuardedRunsLe.of_exact r35)
    |>.thenDo (GuardedRunsLe.of_exact r36) |>.thenDo (GuardedRunsLe.of_exact r37)
    |>.thenDo r38 |>.thenDo (GuardedRunsLe.of_exact r39)
    |>.thenDo (GuardedRunsLe.of_exact r40) |>.thenDo (GuardedRunsLe.of_exact r41)
    |>.thenDo (GuardedRunsLe.of_exact r42) |>.thenDo (GuardedRunsLe.of_exact r43)
    |>.thenDo (GuardedRunsLe.of_exact r44) |>.thenDo (GuardedRunsLe.of_exact r45)
    |>.thenDo r46 |>.thenDo (GuardedRunsLe.of_exact r47)
    |>.thenDo (GuardedRunsLe.of_exact r48) |>.thenDo (GuardedRunsLe.of_exact r49)
    |>.thenDo (GuardedRunsLe.of_exact r50) |>.thenDo (GuardedRunsLe.of_exact r51)
    |>.thenDo (GuardedRunsLe.of_exact r52) |>.thenDo (GuardedRunsLe.of_exact r53)
    |>.thenDo (GuardedRunsLe.of_exact r54) |>.thenDo (GuardedRunsLe.of_exact r55)
    |>.thenDo (GuardedRunsLe.of_exact r56) |>.thenDo r57
  exact ⟨s57, (hr_a.thenDo hr_b).mono
    (by simp only [FP_L_W, FP_P_WORDS]; omega) (by simp only [FP_L_W, FP_P_WORDS]; omega),
    hpc57, hregs57, hmem_all, ht1_57⟩

private theorem enum_try_c_term_rho {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos m u : Nat} {t1 Du rho_next R_cur : Int}
    (hm : m ≤ BKZ_BETA) (hu : u < m) (hpos : pos + m ≤ k)
    (ht1_nn : 0 ≤ t1) (hDu_nn : 0 ≤ Du)
    (hterm_fit : (t1 * Du) / (2 : Int) ^ FP_P < 2 ^ (64 * FP_L_W - 1))
    (hrho_fit : FitsW (rho_next + (t1 * Du) / (2 : Int) ^ FP_P))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1675))
    (hregs : FPRegs bl.lay s)
    (hP : rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos)
    (hU : rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u)
    (ht1 : getS s (bl.lay.slot 1) FP_L_W = t1)
    (hDu : getS s (bl.lay.dAddr (pos + u)) FP_L_W = Du)
    (hrho_n : getS s (bl.rhoAddr (u + 1)) FP_L_W = rho_next)
    (hR : getS s bl.rCurAddr FP_L_W = R_cur) :
    let rho_u : Int := rho_next + (t1 * Du) / (2 : Int) ^ FP_P
    ∃ sf : State,
      GuardedRunsLe regions s sf 204000 204000 ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (TryMod bl u) ∧
      getS sf (bl.rhoAddr u) FP_L_W = rho_u ∧
      ((u = 0 ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_leaf) ∧
        sf.getReg .x28 = BitVec.ofNat 64 bl.bkzBase ∧
        sf.getReg .x10 = (if rho_u < R_cur then BitVec.ofInt 64 (-1)
                          else if R_cur < rho_u then 1#64 else 0#64) ∧
        rdW sf (bl.bkzBase + OFF_U) = BitVec.ofNat 64 0) ∨
       (0 < u ∧ R_cur < rho_u ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_next_c) ∧
        rdW sf (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u) ∨
       (0 < u ∧ rho_u ≤ R_cur ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_enter) ∧
        rdW sf (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (u - 1))) := by
  intro rho_u
  have hk1 := bl.lay.hk1
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have huB : u < BKZ_BETA := by omega
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hp_w := bl.hdr_word_ok (w := 3) (by decide)
  have hslot1_ok : BufOk regions (bl.lay.slot 1) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 1) (w := 1) (by decide)
  have hslot2_ok : BufOk regions (bl.lay.slot 2) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 2) (w := 1) (by decide)
  have hslot9_ok : BufOk regions (bl.lay.slot 9) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hslot10_ok : BufOk regions (bl.lay.slot 10) FP_L_W true := by
    simpa using bl.lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hslot16_2_ok : BufOk regions (bl.lay.slot 16) (2 * FP_L_W) true := by
    simpa using bl.lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hslot16_hi_ok : BufOk regions (bl.lay.slot 16 + 8 * FP_P_WORDS) FP_L_W true :=
    hslot16_2_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by decide)
  have hrho_u_ok := bl.rho_ok (u := u) (by omega)
  have hrho_u1_ok := bl.rho_ok (u := u + 1) (by omega)
  have hd_bnd := dAddr_bounds bl (r := pos + u) (by omega)
  have htb : bl.lay.tb = bl.lay.sb + 256 := rfl
  -- 1675..1688: slot 16 := slot 1 * dAddr(pos+u)
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1675)
    (by omega) hpc dec_1675
    (pc_jal_bwd (idx := 1675) (off := 2096232) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1676) (addr := bl.bkzBase + OFF_POS) (by omega) hpc1 dec_1676
    (by rw [hx28_1', show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hp_w.toRead.1 hp_w.toRead.2.1 hp_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_e hr2 (by simp [IsSReg]) hregs1
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 1677) (addr := bl.bkzBase + OFF_U) (by omega) hpc2 dec_1677
    (by rw [(hr2 .x28 (by decide)).trans hx28_1', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs3 := fpRegs_of_ne_e hr3 (by simp [IsSReg]) hregs2
  have hx5_p3 : s3.getReg .x5 = BitVec.ofNat 64 pos := by rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1]; exact hP
  have hx6_u3 : s3.getReg .x6 = BitVec.ofNat 64 u := by rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1)]; exact hU
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_add_nat_ex (regions := regions) (s := s3)
    (idx := 1678) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (a := pos) (b := u)
    (by omega) hpc3 dec_1678 hx5_p3 hx6_u3 (by decide)
  have hregs4 := fpRegs_of_ne_e hr4 (by simp [IsSReg]) hregs3
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4)
    (idx := 1679) (rd := .x5) (rs1 := .x5) (rs2 := .x18) (a := pos + u) (b := 8 * FP_L_W)
    (by omega) hpc4 dec_1679 hx5_4 hregs4.hx18 (by decide)
  have hregs5 := fpRegs_of_ne_e hr5 (by simp [IsSReg]) hregs4
  obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
    (idx := 1680) (rd := .x12) (rs1 := .x23) (rs2 := .x5) (a := bl.lay.dBase) (b := (pos + u) * (8 * FP_L_W))
    (by omega) hpc5 dec_1680 hregs5.hx23 hx5_5 (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 not_isSReg_x12_e hregs5
  have hx12_d6 : s6.getReg .x12 = BitVec.ofNat 64 (bl.lay.dAddr (pos + u)) := by rw [hx12_6]; unfold FPLayout.dAddr; rfl
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := s6)
    (idx := 1681) (rd := .x10) (rs1 := .x0) (a := 0) (off := 16) (imm := 16)
    (by omega) hpc6 dec_1681 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs7 := fpRegs_of_ne_e hr7 not_isSReg_x10_e hregs6
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_mul_nat_ex (regions := regions) (s := s7)
    (idx := 1682) (rd := .x10) (rs1 := .x10) (rs2 := .x18) (a := 16) (b := 8 * FP_L_W)
    (by omega) hpc7 dec_1682 (by simpa using hx10_7) hregs7.hx18 (by decide)
  have hregs8 := fpRegs_of_ne_e hr8 not_isSReg_x10_e hregs7
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_add_nat_ex (regions := regions) (s := s8)
    (idx := 1683) (rd := .x10) (rs1 := .x22) (rs2 := .x10) (a := bl.lay.tb) (b := 16 * (8 * FP_L_W))
    (by omega) hpc8 dec_1683 hregs8.hx22 hx10_8 (by decide)
  have hregs9 := fpRegs_of_ne_e hr9 not_isSReg_x10_e hregs8
  have hx10_s16 : s9.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 16) := by rw [hx10_9]; unfold FPLayout.slot; rfl
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_addi_nat_ex (regions := regions) (s := s9)
    (idx := 1684) (rd := .x11) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc9 dec_1684 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs10 := fpRegs_of_ne_e hr10 not_isSReg_x11_e hregs9
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_mul_nat_ex (regions := regions) (s := s10)
    (idx := 1685) (rd := .x11) (rs1 := .x11) (rs2 := .x18) (a := 1) (b := 8 * FP_L_W)
    (by omega) hpc10 dec_1685 (by simpa using hx11_10) hregs10.hx18 (by decide)
  have hregs11 := fpRegs_of_ne_e hr11 not_isSReg_x11_e hregs10
  obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (regions := regions) (s := s11)
    (idx := 1686) (rd := .x11) (rs1 := .x22) (rs2 := .x11) (a := bl.lay.tb) (b := 1 * (8 * FP_L_W))
    (by omega) hpc11 dec_1686 hregs11.hx22 hx11_11 (by decide)
  have hregs12 := fpRegs_of_ne_e hr12 not_isSReg_x11_e hregs11
  have hx11_s1 : s12.getReg .x11 = BitVec.ofNat 64 (bl.lay.slot 1) := by rw [hx11_12]; unfold FPLayout.slot; rfl
  obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
    (idx := 1687) (rd := .x13) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc12 dec_1687 hregs12.hx9 (by decide) rfl (by decide)
  have hregs13 := fpRegs_of_ne_e hr13 (by simp [IsSReg]) hregs12
  obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
    (idx := 1688) (target := lbl_bi_mul_s) (rd := .x1) (by omega) hpc13 dec_1688
    (pc_jal_bwd (idx := 1688) (off := 2091476) (target := 269)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs14 := fpRegs_of_ne_e hr14 not_isSReg_x1_e hregs13
  have hslot11_le_b : bl.lay.tb + 11 * (8 * FP_L_W) ≤ bl.lay.bBase := by unfold FPLayout.bBase FP_L_W; omega
  have hsb_le_b : bl.lay.sb + 256 ≤ bl.lay.bBase := by unfold FPLayout.bBase FPLayout.tb; omega
  obtain ⟨s15, r15, hpc15, hr15, hmem15, hmul15⟩ := run_bi_mul_s (regions := regions) (s := s14)
    (dst := bl.lay.slot 16) (pa := bl.lay.slot 1) (pb := bl.lay.dAddr (pos + u)) (L := FP_L_W)
    (sb := bl.lay.sb) (tb := bl.lay.tb) (ret := 1689)
    hslot16_2_ok hslot1_ok.toRead (bl.lay.dAddr_ok (by omega)).toRead hslot9_ok hslot10_ok bl.lay.hdr_ok
    (by decide) (by decide) (by omega)
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inl (by omega))
    (Or.inl (by omega))
    (Or.inr (by unfold FP_L_W; omega))
    (Or.inr (by unfold FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by omega))
    hpc14 hx1_14
    ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans hx10_s16)))))
    ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans hx11_s1))
    ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans
      ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans
        ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans hx12_d6))))))))
    ((hr14 .x13 (by decide)).trans (by simpa using hx13_13))
    hregs14.hx18 hregs14.hx21 hregs14.hx22
  have hregs15 := FPRegs.of_calleeSaved hr15 hregs14
  have hmeq14 : s14.mem = s.mem :=
    hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans
      (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
  have hprod15 : getS s15 (bl.lay.slot 16) (2 * FP_L_W) = t1 * Du := by
    rw [hmul15, getS_of_mem_eq hmeq14, getS_of_mem_eq hmeq14, ht1, hDu]
  -- 1689..1698: slot 2 := copy(slot 16 + 264, 50)
  obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_addi_nat_ex (regions := regions) (s := s15)
    (idx := 1689) (rd := .x10) (rs1 := .x0) (a := 0) (off := 2) (imm := 2)
    (by omega) hpc15 dec_1689 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs16 := fpRegs_of_ne_e hr16 not_isSReg_x10_e hregs15
  obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_mul_nat_ex (regions := regions) (s := s16)
    (idx := 1690) (rd := .x10) (rs1 := .x10) (rs2 := .x18) (a := 2) (b := 8 * FP_L_W)
    (by omega) hpc16 dec_1690 (by simpa using hx10_16) hregs16.hx18 (by decide)
  have hregs17 := fpRegs_of_ne_e hr17 not_isSReg_x10_e hregs16
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_add_nat_ex (regions := regions) (s := s17)
    (idx := 1691) (rd := .x10) (rs1 := .x22) (rs2 := .x10) (a := bl.lay.tb) (b := 2 * (8 * FP_L_W))
    (by omega) hpc17 dec_1691 hregs17.hx22 hx10_17 (by decide)
  have hregs18 := fpRegs_of_ne_e hr18 not_isSReg_x10_e hregs17
  have hx10_s2 : s18.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 2) := by rw [hx10_18]; unfold FPLayout.slot; rfl
  obtain ⟨s19, r19, hpc19, hm19, hx11_19, hr19⟩ := step_addi_nat_ex (regions := regions) (s := s18)
    (idx := 1692) (rd := .x11) (rs1 := .x0) (a := 0) (off := 16) (imm := 16)
    (by omega) hpc18 dec_1692 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs19 := fpRegs_of_ne_e hr19 not_isSReg_x11_e hregs18
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_mul_nat_ex (regions := regions) (s := s19)
    (idx := 1693) (rd := .x11) (rs1 := .x11) (rs2 := .x18) (a := 16) (b := 8 * FP_L_W)
    (by omega) hpc19 dec_1693 (by simpa using hx11_19) hregs19.hx18 (by decide)
  have hregs20 := fpRegs_of_ne_e hr20 not_isSReg_x11_e hregs19
  obtain ⟨s21, r21, hpc21, hm21, hx11_21, hr21⟩ := step_add_nat_ex (regions := regions) (s := s20)
    (idx := 1694) (rd := .x11) (rs1 := .x22) (rs2 := .x11) (a := bl.lay.tb) (b := 16 * (8 * FP_L_W))
    (by omega) hpc20 dec_1694 hregs20.hx22 hx11_20 (by decide)
  have hregs21 := fpRegs_of_ne_e hr21 not_isSReg_x11_e hregs20
  obtain ⟨s22, r22, hpc22, hm22, hx5_22, hr22⟩ := step_addi_nat_ex (regions := regions) (s := s21)
    (idx := 1695) (rd := .x5) (rs1 := .x0) (a := 0) (off := 8 * FP_P_WORDS) (imm := 536)
    (by omega) hpc21 dec_1695 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs22 := fpRegs_of_ne_e hr22 not_isSReg_x5_e hregs21
  obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_add_nat_ex (regions := regions) (s := s22)
    (idx := 1696) (rd := .x11) (rs1 := .x11) (rs2 := .x5) (a := bl.lay.slot 16) (b := 8 * FP_P_WORDS)
    (by omega) hpc22 dec_1696 ((hr22 .x11 (by decide)).trans (by rw [hx11_21]; unfold FPLayout.slot; rfl))
    (by simpa using hx5_22) (by decide)
  have hregs23 := fpRegs_of_ne_e hr23 not_isSReg_x11_e hregs22
  obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_addi_nat_ex (regions := regions) (s := s23)
    (idx := 1697) (rd := .x12) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc23 dec_1697 hregs23.hx9 (by decide) rfl (by decide)
  have hregs24 := fpRegs_of_ne_e hr24 not_isSReg_x12_e hregs23
  obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (s := s24)
    (idx := 1698) (target := lbl_bi_copy) (rd := .x1) (by omega) hpc24 dec_1698
    (pc_jal_bwd (idx := 1698) (off := 2090756) (target := 99)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs25 := fpRegs_of_ne_e hr25 not_isSReg_x1_e hregs24
  obtain ⟨s26, r26, hpc26, hr26, hmem26, hcp26⟩ := run_bi_copy_words (regions := regions) (s := s25)
    (dst := bl.lay.slot 2) (src := bl.lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 1699)
    hslot2_ok hslot16_hi_ok.toRead
    (Or.inr (Or.inl (by unfold FPLayout.slot FP_L_W FP_P_WORDS; omega)))
    (by decide) (by omega) hpc25 hx1_25
    ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans
      ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans
        ((hr19 .x10 (by decide)).trans hx10_s2)))))))
    ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans hx11_23))
    ((hr25 .x12 (by decide)).trans (by simpa using hx12_24))
  have hregs26 := FPRegs.of_leaf hr26 hregs25
  have hmeq25_15 : s25.mem = s15.mem :=
    hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans
      (hm18.trans (hm17.trans hm16))))))))
  have hterm26 : getS s26 (bl.lay.slot 2) FP_L_W = (t1 * Du) / (2 : Int) ^ FP_P := by
    have hget : getS s26 (bl.lay.slot 2) FP_L_W = getS s15 (bl.lay.slot 16 + 8 * FP_P_WORDS) FP_L_W := by
      apply getS_congr_addr; intro j hj; rw [hcp26 j hj, rdW_of_mem_eq hmeq25_15]
    rw [hget, getS_shift_P_copy (by rw [hprod15]; exact mul_nonneg ht1_nn hDu_nn) (by rw [hprod15]; exact hterm_fit), hprod15]
  have hmem_s26 : MemExcept s s26 (SlotMod bl) := by
    have h15 : MemExcept s14 s15 (SlotMod bl) := hmem15.mono fun a ha => by
      rcases ha with h | h | h
      · exact Or.inl (inRange_of_slot2_range bl (n := 16) (by decide) h.1 h.2)
      · exact Or.inr h
      · exact Or.inl ⟨by simp only [InRange, FP_L_W] at h ⊢; omega,
          by simp only [InRange, FPLayout.slot, FP_L_W] at h ⊢; omega⟩
    have h26 : MemExcept s25 s26 (SlotMod bl) :=
      MemExcept.of_memOnlyIn hmem26 (fun a h1 h2 => Or.inl (inRange_of_slot_range bl (n := 2) (by decide) h1 h2))
    exact (MemExcept.of_mem_eq hmeq14 _).trans (h15.trans ((MemExcept.of_mem_eq hmeq25_15 _).trans h26))
  have hslotMod_disj_bkz : ∀ a, bl.bkzBase ≤ a → ¬ SlotMod bl a := by
    intro a ha; have h1 := slot20_le_bkzBase bl; have h2 := sb256_le_bkzBase bl
    rintro (h | h)
    · simp only [InRange] at h; omega
    · simp only [MulsHdr, InRange] at h; rcases h with h | h | h | h <;> omega
  -- 1699..1710: rho[u] := rho[u+1] + slot 2
  obtain ⟨s27, r27, hpc27, hm27, hx28_27, hr27⟩ := call_get_bkz_base bl.lay hk1 (idx := 1699)
    (by omega) hpc26 dec_1699
    (pc_jal_bwd (idx := 1699) (off := 2096136) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs26
  have hregs27 := fpRegs_of_get_bkz_base_e hr27 hregs26
  have hx28_27' : s27.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_27]; rfl
  obtain ⟨s28, r28, hpc28, hm28, hx5_28, hr28⟩ := step_ld_ex (regions := regions) (s := s27)
    (idx := 1700) (addr := bl.bkzBase + OFF_U) (by omega) hpc27 dec_1700
    (by rw [hx28_27', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs28 := fpRegs_of_ne_e hr28 (by simp [IsSReg]) hregs27
  have hx5_u28 : s28.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_28, rdW_of_mem_eq hm27,
        hmem_s26 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (hslotMod_disj_bkz _ (by omega))]
    exact hU
  obtain ⟨s29, r29, hpc29, hm29, hx6_29, hr29⟩ := step_mul_nat_ex (regions := regions) (s := s28)
    (idx := 1701) (rd := .x6) (rs1 := .x5) (rs2 := .x18) (a := u) (b := 8 * FP_L_W)
    (by omega) hpc28 dec_1701 hx5_u28 hregs28.hx18 (by decide)
  have hregs29 := fpRegs_of_ne_e hr29 (by simp [IsSReg]) hregs28
  obtain ⟨s30, r30, hpc30, hm30, hx7_30, hr30⟩ := step_addi_nat_ex (regions := regions) (s := s29)
    (idx := 1702) (rd := .x7) (rs1 := .x0) (a := 0) (off := 2032) (imm := 2032)
    (by omega) hpc29 dec_1702 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs30 := fpRegs_of_ne_e hr30 (by simp [IsSReg]) hregs29
  obtain ⟨s31, r31, hpc31, hm31, hx10_31, hr31⟩ := step_add_nat_ex (regions := regions) (s := s30)
    (idx := 1703) (rd := .x10) (rs1 := .x28) (rs2 := .x7) (a := bl.bkzBase) (b := 2032)
    (by omega) hpc30 dec_1703
    ((hr30 .x28 (by decide)).trans ((hr29 .x28 (by decide)).trans ((hr28 .x28 (by decide)).trans hx28_27')))
    (by simpa using hx7_30) (by decide)
  have hregs31 := fpRegs_of_ne_e hr31 not_isSReg_x10_e hregs30
  obtain ⟨s32, r32, hpc32, hm32, hx10_32, hr32⟩ := step_add_nat_ex (regions := regions) (s := s31)
    (idx := 1704) (rd := .x10) (rs1 := .x10) (rs2 := .x6) (a := bl.bkzBase + 2032) (b := u * (8 * FP_L_W))
    (by omega) hpc31 dec_1704 hx10_31
    ((hr31 .x6 (by decide)).trans ((hr30 .x6 (by decide)).trans hx6_29)) (by decide)
  have hregs32 := fpRegs_of_ne_e hr32 not_isSReg_x10_e hregs31
  have hx10_rhou : s32.getReg .x10 = BitVec.ofNat 64 (bl.rhoAddr u) := by
    rw [hx10_32]; unfold BkzLayout.rhoAddr OFF_RHO; rfl
  obtain ⟨s33, r33, hpc33, hm33, hx11_33, hr33⟩ := step_add_nat_ex (regions := regions) (s := s32)
    (idx := 1705) (rd := .x11) (rs1 := .x10) (rs2 := .x18) (a := bl.rhoAddr u) (b := 8 * FP_L_W)
    (by omega) hpc32 dec_1705 hx10_rhou hregs32.hx18 (by decide)
  have hregs33 := fpRegs_of_ne_e hr33 not_isSReg_x11_e hregs32
  have hx11_rhou1 : s33.getReg .x11 = BitVec.ofNat 64 (bl.rhoAddr (u + 1)) := by
    rw [hx11_33]; exact congrArg (BitVec.ofNat 64) (by unfold BkzLayout.rhoAddr; rw [Nat.add_mul, one_mul, Nat.add_assoc])
  obtain ⟨s34, r34, hpc34, hm34, hx12_34, hr34⟩ := step_addi_nat_ex (regions := regions) (s := s33)
    (idx := 1706) (rd := .x12) (rs1 := .x0) (a := 0) (off := 2) (imm := 2)
    (by omega) hpc33 dec_1706 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs34 := fpRegs_of_ne_e hr34 not_isSReg_x12_e hregs33
  obtain ⟨s35, r35, hpc35, hm35, hx12_35, hr35⟩ := step_mul_nat_ex (regions := regions) (s := s34)
    (idx := 1707) (rd := .x12) (rs1 := .x12) (rs2 := .x18) (a := 2) (b := 8 * FP_L_W)
    (by omega) hpc34 dec_1707 (by simpa using hx12_34) hregs34.hx18 (by decide)
  have hregs35 := fpRegs_of_ne_e hr35 not_isSReg_x12_e hregs34
  obtain ⟨s36, r36, hpc36, hm36, hx12_36, hr36⟩ := step_add_nat_ex (regions := regions) (s := s35)
    (idx := 1708) (rd := .x12) (rs1 := .x22) (rs2 := .x12) (a := bl.lay.tb) (b := 2 * (8 * FP_L_W))
    (by omega) hpc35 dec_1708 hregs35.hx22 hx12_35 (by decide)
  have hregs36 := fpRegs_of_ne_e hr36 not_isSReg_x12_e hregs35
  have hx12_s2 : s36.getReg .x12 = BitVec.ofNat 64 (bl.lay.slot 2) := by rw [hx12_36]; unfold FPLayout.slot; rfl
  obtain ⟨s37, r37, hpc37, hm37, hx13_37, hr37⟩ := step_addi_nat_ex (regions := regions) (s := s36)
    (idx := 1709) (rd := .x13) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc36 dec_1709 hregs36.hx9 (by decide) rfl (by decide)
  have hregs37 := fpRegs_of_ne_e hr37 (by simp [IsSReg]) hregs36
  obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (regions := regions) (s := s37)
    (idx := 1710) (target := lbl_bi_add) (rd := .x1) (by omega) hpc37 dec_1710
    (pc_jal_bwd (idx := 1710) (off := 2090844) (target := 133)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs38 := fpRegs_of_ne_e hr38 not_isSReg_x1_e hregs37
  have hslot2_le_bkz : bl.lay.slot 2 + 8 * FP_L_W ≤ bl.bkzBase := by
    have h1 := slot20_le_bkzBase bl; unfold FPLayout.slot FP_L_W at h1 ⊢; omega
  obtain ⟨s39, r39, hpc39, hr39, hmem39, hadd39⟩ := run_bi_add (regions := regions) (s := s38)
    (dst := bl.rhoAddr u) (pa := bl.rhoAddr (u + 1)) (pb := bl.lay.slot 2) (L := FP_L_W) (ret := 1711)
    hrho_u_ok hrho_u1_ok.toRead hslot2_ok.toRead
    (Or.inr (Or.inl (by unfold BkzLayout.rhoAddr; rw [Nat.add_mul, one_mul]; omega)))
    (Or.inr (Or.inr (by unfold BkzLayout.rhoAddr; omega)))
    (by decide) (by omega) hpc38 hx1_38
    ((hr38 .x10 (by decide)).trans ((hr37 .x10 (by decide)).trans ((hr36 .x10 (by decide)).trans
      ((hr35 .x10 (by decide)).trans ((hr34 .x10 (by decide)).trans ((hr33 .x10 (by decide)).trans hx10_rhou))))))
    ((hr38 .x11 (by decide)).trans ((hr37 .x11 (by decide)).trans ((hr36 .x11 (by decide)).trans
      ((hr35 .x11 (by decide)).trans ((hr34 .x11 (by decide)).trans hx11_rhou1)))))
    ((hr38 .x12 (by decide)).trans ((hr37 .x12 (by decide)).trans hx12_s2))
    ((hr38 .x13 (by decide)).trans (by simpa using hx13_37))
  have hregs39 := FPRegs.of_leaf hr39 hregs38
  have hmeq38_26 : s38.mem = s26.mem :=
    hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans (hm33.trans (hm32.trans
      (hm31.trans (hm30.trans (hm29.trans (hm28.trans hm27))))))))))
  have hrhou39 : getS s39 (bl.rhoAddr u) FP_L_W = rho_u := by
    have hpa : getS s38 (bl.rhoAddr (u + 1)) FP_L_W = rho_next := by
      rw [getS_of_mem_eq hmeq38_26,
          MemExcept.getS_eq hmem_s26 hrho_u1_ok.lt_pow64 (fun w _ => hslotMod_disj_bkz _ (by unfold BkzLayout.rhoAddr; omega))]
      exact hrho_n
    have hpb : getS s38 (bl.lay.slot 2) FP_L_W = (t1 * Du) / (2 : Int) ^ FP_P := by
      rw [getS_of_mem_eq hmeq38_26]; exact hterm26
    have hres := getS_add_of_bi_add (s := s38) (s' := s39) (dst := bl.rhoAddr u)
      (pa := bl.rhoAddr (u + 1)) (pb := bl.lay.slot 2) (M := FP_L_W) (by decide) hadd39
      (by rw [hpa, hpb]; exact hrho_fit.1) (by rw [hpa, hpb]; exact hrho_fit.2)
    rw [hres, hpa, hpb]
  clear hadd39
  have hmem_s39 : MemExcept s s39 (TryMod bl u) :=
    (hmem_s26.mono fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)).trans
      ((MemExcept.of_mem_eq hmeq38_26 _).trans
        (MemExcept.of_memOnlyIn hmem39 (fun a h1 h2 => Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))))
  -- 1711..1719: cmp := bi_cmp_s(rho[u], R_cur, 50)
  obtain ⟨s40, r40, hpc40, hm40, hx28_40, hr40⟩ := call_get_bkz_base bl.lay hk1 (idx := 1711)
    (by omega) hpc39 dec_1711
    (pc_jal_bwd (idx := 1711) (off := 2096088) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs39
  have hregs40 := fpRegs_of_get_bkz_base_e hr40 hregs39
  have hx28_40' : s40.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_40]; rfl
  obtain ⟨s41, r41, hpc41, hm41, hx5_41, hr41⟩ := step_ld_ex (regions := regions) (s := s40)
    (idx := 1712) (addr := bl.bkzBase + OFF_U) (by omega) hpc40 dec_1712
    (by rw [hx28_40', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs41 := fpRegs_of_ne_e hr41 (by simp [IsSReg]) hregs40
  have hx5_u41 : s41.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_41, rdW_of_mem_eq hm40,
        hmem39.rdW_eq (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega)
          (Or.inl (by unfold BkzLayout.rhoAddr OFF_U OFF_RHO; omega)),
        rdW_of_mem_eq hmeq38_26,
        hmem_s26 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (hslotMod_disj_bkz _ (by omega))]
    exact hU
  obtain ⟨s42, r42, hpc42, hm42, hx6_42, hr42⟩ := step_mul_nat_ex (regions := regions) (s := s41)
    (idx := 1713) (rd := .x6) (rs1 := .x5) (rs2 := .x18) (a := u) (b := 8 * FP_L_W)
    (by omega) hpc41 dec_1713 hx5_u41 hregs41.hx18 (by decide)
  have hregs42 := fpRegs_of_ne_e hr42 (by simp [IsSReg]) hregs41
  obtain ⟨s43, r43, hpc43, hm43, hx7_43, hr43⟩ := step_addi_nat_ex (regions := regions) (s := s42)
    (idx := 1714) (rd := .x7) (rs1 := .x0) (a := 0) (off := 2032) (imm := 2032)
    (by omega) hpc42 dec_1714 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs43 := fpRegs_of_ne_e hr43 (by simp [IsSReg]) hregs42
  have hx28_43 : s43.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
    (hr43 .x28 (by decide)).trans ((hr42 .x28 (by decide)).trans ((hr41 .x28 (by decide)).trans hx28_40'))
  obtain ⟨s44, r44, hpc44, hm44, hx10_44, hr44⟩ := step_add_nat_ex (regions := regions) (s := s43)
    (idx := 1715) (rd := .x10) (rs1 := .x28) (rs2 := .x7) (a := bl.bkzBase) (b := 2032)
    (by omega) hpc43 dec_1715 hx28_43 (by simpa using hx7_43) (by decide)
  have hregs44 := fpRegs_of_ne_e hr44 not_isSReg_x10_e hregs43
  obtain ⟨s45, r45, hpc45, hm45, hx10_45, hr45⟩ := step_add_nat_ex (regions := regions) (s := s44)
    (idx := 1716) (rd := .x10) (rs1 := .x10) (rs2 := .x6) (a := bl.bkzBase + 2032) (b := u * (8 * FP_L_W))
    (by omega) hpc44 dec_1716 hx10_44
    ((hr44 .x6 (by decide)).trans ((hr43 .x6 (by decide)).trans hx6_42)) (by decide)
  have hregs45 := fpRegs_of_ne_e hr45 not_isSReg_x10_e hregs44
  have hx10_rhou45 : s45.getReg .x10 = BitVec.ofNat 64 (bl.rhoAddr u) := by
    rw [hx10_45]; unfold BkzLayout.rhoAddr OFF_RHO; rfl
  obtain ⟨s46, r46, hpc46, hm46, hx11_46, hr46⟩ := step_addi_nat_ex (regions := regions) (s := s45)
    (idx := 1717) (rd := .x11) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_R_CUR) (imm := 1280)
    (by omega) hpc45 dec_1717
    ((hr45 .x28 (by decide)).trans ((hr44 .x28 (by decide)).trans hx28_43)) (by decide) rfl (by decide)
  have hregs46 := fpRegs_of_ne_e hr46 not_isSReg_x11_e hregs45
  have hx11_rCur46 : s46.getReg .x11 = BitVec.ofNat 64 bl.rCurAddr := by rw [hx11_46]; unfold BkzLayout.rCurAddr; rfl
  obtain ⟨s47, r47, hpc47, hm47, hx12_47, hr47⟩ := step_addi_nat_ex (regions := regions) (s := s46)
    (idx := 1718) (rd := .x12) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc46 dec_1718 hregs46.hx9 (by decide) rfl (by decide)
  have hregs47 := fpRegs_of_ne_e hr47 not_isSReg_x12_e hregs46
  obtain ⟨s48, r48, hpc48, hm48, hx1_48, hr48⟩ := step_jal_ex (regions := regions) (s := s47)
    (idx := 1719) (target := lbl_bi_cmp_s) (rd := .x1) (by omega) hpc47 dec_1719
    (pc_jal_bwd (idx := 1719) (off := 2091000) (target := 181)
      (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs48 := fpRegs_of_ne_e hr48 not_isSReg_x1_e hregs47
  obtain ⟨s49, r49, hpc49, hm49, hr49, hx10_49⟩ := run_bi_cmp_s (regions := regions) (s := s48)
    (pa := bl.rhoAddr u) (pb := bl.rCurAddr) (L := FP_L_W) (ret := 1720)
    hrho_u_ok.toRead bl.rCur_ok.toRead (by decide) (by decide) (by omega) hpc48 hx1_48
    ((hr48 .x10 (by decide)).trans ((hr47 .x10 (by decide)).trans ((hr46 .x10 (by decide)).trans hx10_rhou45)))
    ((hr48 .x11 (by decide)).trans ((hr47 .x11 (by decide)).trans hx11_rCur46))
    ((hr48 .x12 (by decide)).trans (by simpa using hx12_47))
  have hregs49 : FPRegs bl.lay s49 := FPRegs.of_sregs (fun r hr => hr49 r
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs48
  have hmeq48_39 : s48.mem = s39.mem :=
    hm48.trans (hm47.trans (hm46.trans (hm45.trans (hm44.trans (hm43.trans (hm42.trans (hm41.trans hm40)))))))
  have hR48 : getS s48 bl.rCurAddr FP_L_W = R_cur := by
    rw [getS_of_mem_eq hmeq48_39,
        hmem39.getS_eq bl.rCur_ok.lt_pow64 (Or.inl (by unfold BkzLayout.rCurAddr BkzLayout.rhoAddr OFF_R_CUR OFF_RHO FP_L_W; omega)),
        getS_of_mem_eq hmeq38_26,
        MemExcept.getS_eq hmem_s26 bl.rCur_ok.lt_pow64 (fun w _ => hslotMod_disj_bkz _ (by unfold BkzLayout.rCurAddr; omega))]
    exact hR
  have hx10_cmp49 : s49.getReg .x10 = (if rho_u < R_cur then BitVec.ofInt 64 (-1)
      else if R_cur < rho_u then 1#64 else 0#64) := by
    have hrho48 : getS s48 (bl.rhoAddr u) FP_L_W = rho_u := by
      rw [getS_of_mem_eq hmeq48_39]; exact hrhou39
    rw [hx10_49, hrho48, hR48]
  -- 1720..1721: x28 := bkzBase, x5 := u
  obtain ⟨s50, r50, hpc50, hm50, hx28_50, hr50⟩ := call_get_bkz_base bl.lay hk1 (idx := 1720)
    (by omega) hpc49 dec_1720
    (pc_jal_bwd (idx := 1720) (off := 2096052) (target := 1445)
      (by decide) (by decide) (by omega) (by omega)) hregs49
  have hregs50 := fpRegs_of_get_bkz_base_e hr50 hregs49
  have hx28_50' : s50.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_50]; rfl
  obtain ⟨s51, r51, hpc51, hm51, hx5_51, hr51⟩ := step_ld_ex (regions := regions) (s := s50)
    (idx := 1721) (addr := bl.bkzBase + OFF_U) (by omega) hpc50 dec_1721
    (by rw [hx28_50', show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
            bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
  have hregs51 := fpRegs_of_ne_e hr51 (by simp [IsSReg]) hregs50
  have hmeq51_39 : s51.mem = s39.mem := hm51.trans (hm50.trans (hm49.trans hmeq48_39))
  have hx5_u51 : s51.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_51, rdW_of_mem_eq (hm50.trans (hm49.trans hmeq48_39)),
        hmem39.rdW_eq (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega)
          (Or.inl (by unfold BkzLayout.rhoAddr OFF_U OFF_RHO; omega)),
        rdW_of_mem_eq hmeq38_26,
        hmem_s26 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (hslotMod_disj_bkz _ (by omega))]
    exact hU
  have hx10_51 : s51.getReg .x10 = (if rho_u < R_cur then BitVec.ofInt 64 (-1)
      else if R_cur < rho_u then 1#64 else 0#64) :=
    (hr51 .x10 (by decide)).trans ((hr50 .x10 (by decide) (by decide) (by decide)).trans hx10_cmp49)
  have hx28_51 : s51.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := (hr51 .x28 (by decide)).trans hx28_50'
  have hrun_51 : GuardedRunsLe regions s s51 203900 203900 := by
    have ha :=
      r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
      |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
      |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
      |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
      |>.thenDo (GuardedRunsLe.of_exact r10) |>.thenDo (GuardedRunsLe.of_exact r11)
      |>.thenDo (GuardedRunsLe.of_exact r12) |>.thenDo (GuardedRunsLe.of_exact r13)
      |>.thenDo (GuardedRunsLe.of_exact r14) |>.thenDo r15
      |>.thenDo (GuardedRunsLe.of_exact r16) |>.thenDo (GuardedRunsLe.of_exact r17)
      |>.thenDo (GuardedRunsLe.of_exact r18) |>.thenDo (GuardedRunsLe.of_exact r19)
      |>.thenDo (GuardedRunsLe.of_exact r20) |>.thenDo (GuardedRunsLe.of_exact r21)
      |>.thenDo (GuardedRunsLe.of_exact r22) |>.thenDo (GuardedRunsLe.of_exact r23)
      |>.thenDo (GuardedRunsLe.of_exact r24) |>.thenDo (GuardedRunsLe.of_exact r25)
      |>.thenDo r26
    have hb :=
      r27.thenDo (GuardedRunsLe.of_exact r28) |>.thenDo (GuardedRunsLe.of_exact r29)
      |>.thenDo (GuardedRunsLe.of_exact r30) |>.thenDo (GuardedRunsLe.of_exact r31)
      |>.thenDo (GuardedRunsLe.of_exact r32) |>.thenDo (GuardedRunsLe.of_exact r33)
      |>.thenDo (GuardedRunsLe.of_exact r34) |>.thenDo (GuardedRunsLe.of_exact r35)
      |>.thenDo (GuardedRunsLe.of_exact r36) |>.thenDo (GuardedRunsLe.of_exact r37)
      |>.thenDo (GuardedRunsLe.of_exact r38) |>.thenDo r39
      |>.thenDo r40 |>.thenDo (GuardedRunsLe.of_exact r41)
      |>.thenDo (GuardedRunsLe.of_exact r42) |>.thenDo (GuardedRunsLe.of_exact r43)
      |>.thenDo (GuardedRunsLe.of_exact r44) |>.thenDo (GuardedRunsLe.of_exact r45)
      |>.thenDo (GuardedRunsLe.of_exact r46) |>.thenDo (GuardedRunsLe.of_exact r47)
      |>.thenDo (GuardedRunsLe.of_exact r48) |>.thenDo r49
      |>.thenDo r50 |>.thenDo (GuardedRunsLe.of_exact r51)
    exact (ha.thenDo hb).mono (by simp only [FP_L_W]; omega) (by simp only [FP_L_W]; omega)
  by_cases hu0 : u = 0
  · -- Branch taken at 1722 to lbl_enum_leaf (1727)
    have hbeq : (BitVec.ofNat 64 u == 0#64) = true := by subst hu0; decide
    obtain ⟨s52, r52, hpc52, hm52, hr52⟩ := step_br_ex (regions := regions) (s := s51)
      (idx := 1722) (target := lbl_enum_leaf) (by omega) hpc51 dec_1722
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_u51, getReg_x0, hbeq, hpc51]
        simp only [ite_true]
        exact congrArg s51.setPC (pc_branch_fwd (idx := 1722) (off := 20)
          (target := 1727) (by decide) (by omega)))
    have hregs52 : FPRegs bl.lay s52 := FPRegs.of_sregs (fun r _ => hr52 r) hregs51
    refine ⟨s52, (hrun_51.thenDo (GuardedRunsLe.of_exact r52)).mono (by omega) (by omega),
      hregs52, hmem_s39.trans (MemExcept.of_mem_eq (hm52.trans hmeq51_39) _),
      by rw [getS_of_mem_eq (hm52.trans hmeq51_39)]; exact hrhou39,
      Or.inl ⟨hu0, hpc52, (hr52 .x28).trans hx28_51, (hr52 .x10).trans hx10_51, ?_⟩⟩
    rw [rdW_of_mem_eq (hm52.trans hmeq51_39),
        hmem39.rdW_eq (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega)
          (Or.inl (by unfold BkzLayout.rhoAddr OFF_U OFF_RHO; omega)),
        rdW_of_mem_eq hmeq38_26,
        hmem_s26 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (hslotMod_disj_bkz _ (by omega)),
        hU, hu0]
  · -- u > 0: fall through 1722 to 1723
    have hupos : 0 < u := Nat.pos_of_ne_zero hu0
    have hbeq : (BitVec.ofNat 64 u == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold BKZ_BETA at huB; omega)] at h
      simp at h; omega
    obtain ⟨s52, r52, hpc52, hm52, hr52⟩ := step_br_ex (regions := regions) (s := s51)
      (idx := 1722) (target := 1723) (by omega) hpc51 dec_1722
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_u51, getReg_x0, hbeq, hpc51]
        simp only [Bool.false_eq_true, ite_false]
        exact congrArg s51.setPC (pc_add4 1722))
    have hregs52 : FPRegs bl.lay s52 := FPRegs.of_sregs (fun r _ => hr52 r) hregs51
    have hx10_52 : s52.getReg .x10 = (if rho_u < R_cur then BitVec.ofInt 64 (-1)
        else if R_cur < rho_u then 1#64 else 0#64) := (hr52 .x10).trans hx10_51
    by_cases hgt : R_cur < rho_u
    · -- Branch taken at 1723 to lbl_enum_next_c (1749)
      have hx10_one : s52.getReg .x10 = 1#64 := by
        rw [hx10_52, if_neg (not_lt.mpr hgt.le), if_pos hgt]
      have hslt_t : (0#64 : BitVec 64).slt 1#64 = true := by decide
      obtain ⟨s53, r53, hpc53, hm53, hr53⟩ := step_br_ex (regions := regions) (s := s52)
        (idx := 1723) (target := lbl_enum_next_c) (by omega) hpc52 dec_1723
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [getReg_x0, hx10_one, hslt_t, hpc52]
          simp only [ite_true]
          exact congrArg s52.setPC (pc_branch_fwd (idx := 1723) (off := 104)
            (target := 1749) (by decide) (by omega)))
      have hregs53 : FPRegs bl.lay s53 := FPRegs.of_sregs (fun r _ => hr53 r) hregs52
      have hmeq53_39 : s53.mem = s39.mem := hm53.trans (hm52.trans hmeq51_39)
      refine ⟨s53, ((hrun_51.thenDo (GuardedRunsLe.of_exact r52)).thenDo (GuardedRunsLe.of_exact r53)).mono (by omega) (by omega),
        hregs53, hmem_s39.trans (MemExcept.of_mem_eq hmeq53_39 _),
        by rw [getS_of_mem_eq hmeq53_39]; exact hrhou39,
        Or.inr (Or.inl ⟨hupos, hgt, hpc53, ?_⟩)⟩
      rw [rdW_of_mem_eq hmeq53_39,
          hmem39.rdW_eq (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega)
            (Or.inl (by unfold BkzLayout.rhoAddr OFF_U OFF_RHO; omega)),
          rdW_of_mem_eq hmeq38_26,
          hmem_s26 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (hslotMod_disj_bkz _ (by omega))]
      exact hU
    · -- rho_u ≤ R_cur: descend to u - 1 and jump to lbl_enum_enter (1493)
      have hle : rho_u ≤ R_cur := not_lt.mp hgt
      have hslt_f : (0#64 : BitVec 64).slt (s52.getReg .x10) = false := by
        rw [hx10_52, if_neg hgt]
        split_ifs <;> decide
      obtain ⟨s53, r53, hpc53, hm53, hr53⟩ := step_br_ex (regions := regions) (s := s52)
        (idx := 1723) (target := 1724) (by omega) hpc52 dec_1723
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [getReg_x0, hslt_f, hpc52]
          simp only [Bool.false_eq_true, ite_false]
          exact congrArg s52.setPC (pc_add4 1723))
      have hregs53 : FPRegs bl.lay s53 := FPRegs.of_sregs (fun r _ => hr53 r) hregs52
      obtain ⟨s54, r54, hpc54, hm54, hx5_54, hr54⟩ := step_addi_neg1_ex (regions := regions) (s := s53)
        (idx := 1724) (rd := .x5) (rs1 := .x5) (a := u)
        (by omega) hpc53 dec_1724 ((hr53 .x5).trans ((hr52 .x5).trans hx5_u51)) hupos
        (by unfold BKZ_BETA at huB; omega) (by decide)
      have hregs54 := fpRegs_of_ne_e hr54 (by simp [IsSReg]) hregs53
      obtain ⟨s55, r55, hpc55, hwr55, hfr55, hr55⟩ := step_sd_ex (regions := regions) (s := s54)
        (idx := 1725) (addr := bl.bkzBase + OFF_U) (by omega) hpc54 dec_1725
        (by rw [(hr54 .x28 (by decide)).trans ((hr53 .x28).trans ((hr52 .x28).trans hx28_51)),
                show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
                bv64_add_sext12_nat (by decide)]; rfl)
        hu_w.1 hu_w.2.1 hu_w.2.2
      have hregs55 : FPRegs bl.lay s55 := FPRegs.of_sregs (fun r _ => hr55 r) hregs54
      obtain ⟨s56, r56, hpc56, hm56, hr56⟩ := step_j_ex (regions := regions) (s := s55)
        (idx := 1726) (target := lbl_enum_enter) (off := 2096220)
        (by omega) hpc55 dec_1726
        (pc_jal_bwd (idx := 1726) (off := 2096220) (target := 1493)
          (by decide) (by decide) (by omega) (by omega))
      have hregs56 : FPRegs bl.lay s56 := FPRegs.of_sregs (fun r _ => hr56 r) hregs55
      have hmeq54_39 : s54.mem = s39.mem := hm54.trans (hm53.trans (hm52.trans hmeq51_39))
      have hmem55 : MemExcept s54 s55 (TryMod bl u) :=
        fun a ha hnot => hfr55 a ha (fun heq => hnot (by rw [heq]; exact Or.inr (Or.inr (Or.inl rfl))))
      have hmem56 : MemExcept s s56 (TryMod bl u) :=
        hmem_s39.trans ((MemExcept.of_mem_eq hmeq54_39 _).trans
          (hmem55.trans (MemExcept.of_mem_eq hm56 _)))
      have hrhou56 : getS s56 (bl.rhoAddr u) FP_L_W = rho_u := by
        rw [← hrhou39, getS_of_mem_eq hm56]; apply getS_congr; intro w hw
        rw [hfr55 _ (by have hlt := hrho_u_ok.lt_pow64; unfold FP_L_W at hw hlt; omega)
              (by unfold BkzLayout.rhoAddr OFF_RHO OFF_U; omega),
            rdW_of_mem_eq hmeq54_39]
      have hrun :=
        hrun_51.thenDo (GuardedRunsLe.of_exact r52) |>.thenDo (GuardedRunsLe.of_exact r53)
        |>.thenDo (GuardedRunsLe.of_exact r54) |>.thenDo (GuardedRunsLe.of_exact r55)
        |>.thenDo (GuardedRunsLe.of_exact r56)
      refine ⟨s56, hrun.mono (by omega) (by omega), hregs56, hmem56, hrhou56,
        Or.inr (Or.inr ⟨hupos, hle, hpc56, ?_⟩)⟩
      rw [rdW_of_mem_eq hm56, hwr55, hx5_54]

-- =====================================================================
-- 10. Standalone Arithmetic & Finset Helpers for `enum_subtree`
-- =====================================================================

private theorem recordMod_subset_subtreeMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u a : Nat} (ha : RecordMod bl a) :
    SubtreeMod bl u a := by
  rcases ha with h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

private theorem fp_D_lt_524 {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 1024) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {r : Nat} (hr : r < k) (hgs_ub : gsSqQ B r hr ≤ (2 : ℚ) ^ 1116) :
    0 < D r ∧ D r < (2 : Int) ^ (FP_P + 1118) := by
  obtain ⟨_, hhi, hpos⟩ := fp_D_pos_576 hk inv hr
  have hgs_pos : 0 < gsSqQ B r hr := (bStar_props B inv.hdet r hr).2.1
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have h1 : (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (1 + 1 / (2 : ℚ) ^ 1216) * gsSqQ B r hr := by linarith
  have h2 : (1 + 1 / (2 : ℚ) ^ 1216 : ℚ) * gsSqQ B r hr < 2 * (2 : ℚ) ^ 1116 := by
    have hlt2 : (1 + 1 / (2 : ℚ) ^ 1216 : ℚ) < 2 := by
      have : (1 : ℚ) < (2 : ℚ) ^ 1216 := one_lt_pow₀ (by norm_num) (by decide)
      have : 1 / (2 : ℚ) ^ 1216 < 1 := (div_lt_one (by positivity)).mpr this
      linarith
    nlinarith
  have h3 : (D r : ℚ) < 2 * (2 : ℚ) ^ 1116 * (2 : ℚ) ^ FP_P :=
    (div_lt_iff₀ hP_pos).mp (h1.trans_lt h2)
  have h4 : (D r : ℚ) < (2 : ℚ) ^ (FP_P + 1118) := by
    have heq : (2 : ℚ) ^ (FP_P + 1118) = 4 * ((2 : ℚ) ^ 1116 * (2 : ℚ) ^ FP_P) := by
      have h524 : (2 : ℚ) ^ (FP_P + 1118) = (2 : ℚ) ^ FP_P * ((2 : ℚ) ^ 1116 * (2 : ℚ) ^ 2) := by
        rw [← pow_add, ← pow_add]
      rw [h524]; ring
    have hpos522 : (0 : ℚ) < (2 : ℚ) ^ 1116 * (2 : ℚ) ^ FP_P := by positivity
    exact calc (D r : ℚ)
        < 2 * ((2 : ℚ) ^ 1116 * (2 : ℚ) ^ FP_P) := by rwa [← mul_assoc]
      _ < 4 * ((2 : ℚ) ^ 1116 * (2 : ℚ) ^ FP_P) := mul_lt_mul_of_pos_right (by norm_num) hpos522
      _ = (2 : ℚ) ^ (FP_P + 1118) := heq.symm
  exact ⟨hpos, by exact_mod_cast h4⟩

private theorem fitsW_of_range_524 {a b : Int}
    (ha0 : 0 ≤ a) (ha : a < (2 : Int) ^ (FP_P + 1118))
    (hb0 : 0 ≤ b) (hb : b < (2 : Int) ^ (FP_P + 1118)) : FitsW (a - b) := by
  have hlt : (2 : Int) ^ (FP_P + 1118) ≤ (2 : Int) ^ (64 * FP_L_W - 2) :=
    pow_le_pow_right₀ (by norm_num) (by unfold FP_P FP_L_W; decide)
  exact fitsW_sub_of_bounds ha0 (ha.trans_le hlt) hb0 (hb.trans_le hlt)

private theorem fitsW_sub_of_le_R0 {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 1024) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos : Nat} (hpos : pos < k) (hgs_ub : gsSqQ B pos hpos ≤ (2 : ℚ) ^ 1116)
    {a b : Int} (ha0 : 0 ≤ a) (ha : a ≤ (999 * D pos) / 1000)
    (hb0 : 0 ≤ b) (hb : b ≤ (999 * D pos) / 1000) : FitsW (a - b) := by
  have hD0_lt := (fp_D_lt_524 hk inv hpos hgs_ub).2
  have hR0_le := (fp_R0_bounds hk inv hpos).2.1
  exact fitsW_of_range_524 ha0 (lt_of_le_of_lt (ha.trans hR0_le) hD0_lt)
    hb0 (lt_of_le_of_lt (hb.trans hR0_le) hD0_lt)

private def LtPowW (x : Int) : Prop := x < 2 ^ (64 * FP_L_W - 1)

private def IsMid (MU : Nat → Nat → Int) (pos m u : Nat) (cv : Fin m → Int) (x : Int) : Prop :=
  x = fpCenter MU pos m cv u / (2 : Int) ^ FP_P

private def IsEqT1 {regions : MemoryRegions} {k inL outL : Nat}
    (s : State) (bl : BkzLayout regions k inL outL) (cu cent : Int) : Prop :=
  getS s (bl.lay.slot 1) FP_L_W = (cu * (2 : Int) ^ FP_P - cent) ^ 2 / (2 : Int) ^ FP_P

private theorem fpRho_nonneg_of_D {MU : Nat → Nat → Int} {D : Nat → Int} {pos m : Nat}
    (hD : ∀ t : Fin m, 0 ≤ D (pos + t.val)) (c : Fin m → Int) (u : Nat) :
    0 ≤ fpRho MU D pos m c u := by
  unfold fpRho
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · unfold fpTerm
    exact Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (sq_nonneg _) (by positivity)) (hD t)) (by positivity)
  · exact le_rfl

private theorem fpRho_updC_eq {MU : Nat → Nat → Int} {D : Nat → Int} {pos m u : Nat}
    (hu : u < m) (cv : Fin m → Int) (z : Int) :
    fpRho MU D pos m (updC cv u hu z) u =
      fpRho MU D pos m cv (u + 1) +
      (((z * (2 : Int) ^ FP_P - fpCenter MU pos m cv u) ^ 2 / (2 : Int) ^ FP_P) * D (pos + u)) / (2 : Int) ^ FP_P := by
  rw [fpRho_step MU D pos m (updC cv u hu z) hu]
  have hrho_eq : fpRho MU D pos m (updC cv u hu z) (u + 1) = fpRho MU D pos m cv (u + 1) :=
    fpRho_congr fun j hj => by unfold updC; rw [if_neg (by omega)]
  have hcent_eq : fpCenter MU pos m (updC cv u hu z) u = fpCenter MU pos m cv u :=
    fpCenter_congr fun j hj => by unfold updC; rw [if_neg (by omega)]
  have hcu_eq : updC cv u hu z ⟨u, hu⟩ = z := by unfold updC; simp
  rw [hrho_eq]
  unfold fpTerm fpDiff
  rw [hcu_eq, hcent_eq]

private theorem updC_diff_le {MU : Nat → Nat → Int} {pos m u : Nat} (hu : u < m)
    {cv : Fin m → Int} {z : Int}
    (hgt : ∀ t : Fin m, u < t.val →
      |(cv t : ℚ) - (fpCenter MU pos m cv t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat))
    (hu_le : |(z : ℚ) - (fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax u + 1 : Nat)) :
    ∀ t : Fin m, u ≤ t.val →
      |(updC cv u hu z t : ℚ) - (fpCenter MU pos m (updC cv u hu z) t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤
        (radMax t.val + 1 : Nat) := by
  intro t ht
  have hcent : fpCenter MU pos m (updC cv u hu z) t.val = fpCenter MU pos m cv t.val :=
    fpCenter_congr fun j hj => by unfold updC; rw [if_neg (by omega)]
  rw [hcent]
  unfold updC
  split_ifs with heq
  · rw [heq]; exact hu_le
  · exact hgt t (by omega)

private theorem enum_suffix_bounds {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 1024) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m u : Nat} (hm1 : 1 ≤ m) (hm26 : m ≤ 36) (hpos : pos + m ≤ k) (hu : u < m)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116 * gsSqQ B pos (by omega))
    {cv : Fin m → Int}
    (hdl_gt : ∀ t : Fin m, u < t.val →
      |(cv t : ℚ) - (fpCenter MU pos m cv t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) :
    (∀ t : Fin m, u < t.val → |cv t| < 2 ^ 28) ∧
    (∀ t : Fin m, u < t.val → |MU (pos + t.val) (pos + u)| < 2 ^ (FP_P + 2)) ∧
    |fpCenter MU pos m cv u / (2 : Int) ^ FP_P| < 2 ^ 28 := by
  have hacc := fp_rho_accuracy hk inv hm1 hpos hm26 hgs_ratio_ub cv (u := u + 1) (by omega)
    (fun t ht => hdl_gt t (by omega))
  have hcv20 : ∀ t : Fin m, u < t.val → |cv t| < 2 ^ 28 := by
    intro t ht
    have h1 := (hacc.1 t (by omega)).trans_lt (cMagBound_lt_pow20 (by omega))
    exact_mod_cast h1
  have hMU2 : ∀ t : Fin m, u < t.val → |MU (pos + t.val) (pos + u)| < 2 ^ (FP_P + 2) := by
    intro t ht
    have h1 := fp_MU_abs_le hk inv (by omega : pos + t.val < k) (by omega : pos + u < pos + t.val)
    have hP : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP] at h1
    have h2 : |(MU (pos + t.val) (pos + u) : ℚ)| < (2 : ℚ) ^ (FP_P + 2) := by
      have : (2 : ℚ) ^ (FP_P + 2) = 4 * (2 : ℚ) ^ FP_P := by rw [pow_add]; ring
      rw [this]; linarith
    exact_mod_cast h2
  have hcmid : |fpCenter MU pos m cv u / (2 : Int) ^ FP_P| < 2 ^ 28 := by
    have htail : (∑ j : Fin m, if u < j.val then |(cv j : ℚ)| else 0) ≤ cSumBound (u + 1) := by
      have heq : (∑ j : Fin m, if u < j.val then |(cv j : ℚ)| else 0) =
          ∑ j : Fin m, if u + 1 ≤ j.val then |(cv j : ℚ)| else 0 :=
        Finset.sum_congr rfl fun j _ => by simp only [Nat.lt_iff_add_one_le]
      rw [heq]; exact hacc.2.1
    have hcent_mag : |(fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P| ≤ (502 / 1000 : ℚ) * cSumBound (u + 1) := by
      unfold fpCenter
      push_cast
      rw [neg_div, abs_neg, Finset.sum_div]
      calc |∑ j : Fin m, (if u < j.val then (cv j : ℚ) * (MU (pos + j.val) (pos + u) : ℚ) else 0) / (2 : ℚ) ^ FP_P|
          ≤ ∑ j : Fin m, |(if u < j.val then (cv j : ℚ) * (MU (pos + j.val) (pos + u) : ℚ) else 0) / (2 : ℚ) ^ FP_P| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (if u < j.val then |(cv j : ℚ)| else 0) * (502 / 1000 : ℚ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hj
            · rw [mul_div_assoc, abs_mul]
              exact mul_le_mul_of_nonneg_left (fp_MU_abs_le hk inv (by omega) (by omega)) (abs_nonneg _)
            · simp
        _ = (∑ j : Fin m, if u < j.val then |(cv j : ℚ)| else 0) * (502 / 1000 : ℚ) := by rw [← Finset.sum_mul]
        _ ≤ cSumBound (u + 1) * (502 / 1000 : ℚ) := mul_le_mul_of_nonneg_right htail (by norm_num)
        _ = (502 / 1000 : ℚ) * cSumBound (u + 1) := by ring
    have hlt20 : (502 / 1000 : ℚ) * cSumBound (u + 1) + 1 < (2 : ℚ) ^ 28 := by
      have h1 := cMagBound_lt_pow20 (u := u) (by omega)
      unfold cMagBound at h1
      have h2 : (1 : ℚ) ≤ ((radMax u + 1 : Nat) : ℚ) := by exact_mod_cast (by omega : 1 ≤ radMax u + 1)
      linarith
    have hP_pos : (0 : Int) < (2 : Int) ^ FP_P := by positivity
    have hP_posQ : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    set cm := fpCenter MU pos m cv u / (2 : Int) ^ FP_P
    have hlo : (cm : ℚ) ≤ (fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P := by
      rw [le_div_iff₀ hP_posQ]
      have := Int.mul_ediv_add_emod (fpCenter MU pos m cv u) ((2 : Int) ^ FP_P)
      have hm := Int.emod_nonneg (fpCenter MU pos m cv u) (ne_of_gt hP_pos)
      exact_mod_cast (show cm * (2 : Int) ^ FP_P ≤ fpCenter MU pos m cv u by dsimp [cm]; linarith)
    have hhi : (fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P < (cm : ℚ) + 1 := by
      rw [div_lt_iff₀ hP_posQ]
      have := Int.mul_ediv_add_emod (fpCenter MU pos m cv u) ((2 : Int) ^ FP_P)
      have hm := Int.emod_lt_of_pos (fpCenter MU pos m cv u) hP_pos
      have h1 : fpCenter MU pos m cv u < (cm + 1) * (2 : Int) ^ FP_P := by dsimp [cm]; linarith
      have h2 : (fpCenter MU pos m cv u : ℚ) < ((cm + 1 : Int) : ℚ) * (2 : ℚ) ^ FP_P := by exact_mod_cast h1
      push_cast at h2; exact h2
    rw [abs_le] at hcent_mag
    have hcmQ : |(cm : ℚ)| < (2 : ℚ) ^ 28 := by rw [abs_lt]; constructor <;> linarith
    exact_mod_cast hcmQ
  exact ⟨hcv20, hMU2, hcmid⟩

private theorem enum_iter_bounds {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 1024) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m u rad : Nat} (hm1 : 1 ≤ m) (hm26 : m ≤ 36) (hpos : pos + m ≤ k) (hu : u < m)
    (hgs_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116 * gsSqQ B pos (by omega))
    {cv : Fin m → Int}
    (hdl_gt : ∀ t : Fin m, u < t.val →
      |(cv t : ℚ) - (fpCenter MU pos m cv t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat))
    (hrho_le : fpRho MU D pos m cv (u + 1) ≤ (999 * D pos) / 1000)
    (hrad_le : rad ≤ radMax u) {cur_c : Int}
    (hlo : fpCenter MU pos m cv u / (2 : Int) ^ FP_P - rad ≤ cur_c)
    (hhi : cur_c ≤ fpCenter MU pos m cv u / (2 : Int) ^ FP_P + rad + 1) :
    let diff := cur_c * (2 : Int) ^ FP_P - fpCenter MU pos m cv u
    let t1 := diff ^ 2 / (2 : Int) ^ FP_P
    let term := (t1 * D (pos + u)) / (2 : Int) ^ FP_P
    |(cur_c : ℚ) - (fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax u + 1 : Nat) ∧
    cur_c ∈ enumCoordBox ∧
    FitsW diff ∧
    LtPowW t1 ∧
    LtPowW term ∧
    FitsW (fpRho MU D pos m cv (u + 1) + term) := by
  intro diff t1 term
  have hdiff_rad := fp_in_interval_diff_le cv hlo hhi
  have hrad_cast : ((rad + 1 : Nat) : ℚ) ≤ ((radMax u + 1 : Nat) : ℚ) := by exact_mod_cast (by omega : rad + 1 ≤ radMax u + 1)
  have hdiff_max : |(cur_c : ℚ) - (fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax u + 1 : Nat) :=
    hdiff_rad.trans hrad_cast
  have hdl_u := updC_diff_le hu hdl_gt hdiff_max
  have hacc_u := fp_rho_accuracy hk inv hm1 hpos hm26 hgs_ratio_ub (updC cv u hu cur_c) (u := u) (by omega) hdl_u
  have hcur_mag : |(cur_c : ℚ)| < (2 : ℚ) ^ 28 := by
    have h1 := (hacc_u.1 ⟨u, hu⟩ le_rfl).trans_lt (cMagBound_lt_pow20 (by omega))
    simpa [updC] using h1
  have hcur_box : cur_c ∈ enumCoordBox := by
    rw [mem_enumCoordBox]
    have h1 : |cur_c| < 2 ^ 28 := by exact_mod_cast hcur_mag
    rw [abs_lt] at h1; omega
  have h47 : |(cur_c : ℚ) - (fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P| ≤ 208 := by
    have := radMax_le_46 u
    have hle : ((radMax u + 1 : Nat) : ℚ) ≤ 208 := by exact_mod_cast (show radMax u + 1 ≤ 208 by omega)
    linarith
  have hP_posQ : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hdiff_absQ : |(diff : ℚ)| ≤ 208 * (2 : ℚ) ^ FP_P := by
    have h1 : |(cur_c : ℚ) - (fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P| * (2 : ℚ) ^ FP_P ≤ 208 * (2 : ℚ) ^ FP_P :=
      mul_le_mul_of_nonneg_right h47 hP_posQ.le
    have h2 : ((cur_c : ℚ) - (fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ FP_P = (diff : ℚ) := by
      dsimp only [diff]; push_cast; field_simp
    have h1' : |((cur_c : ℚ) - (fpCenter MU pos m cv u : ℚ) / (2 : ℚ) ^ FP_P) * (2 : ℚ) ^ FP_P| ≤ 208 * (2 : ℚ) ^ FP_P := by
      rw [abs_mul, abs_of_pos hP_posQ]; exact h1
    rwa [h2] at h1'
  have hdiff_abs : |diff| ≤ 208 * (2 : Int) ^ FP_P := by exact_mod_cast hdiff_absQ
  have hpow_diff : (208 : Int) * (2 : Int) ^ FP_P < (2 : Int) ^ (64 * FP_L_W - 1) := by
    have h1 : (208 : Int) < (2 : Int) ^ 8 := by decide
    have h2 : (2 : Int) ^ 8 * (2 : Int) ^ FP_P ≤ (2 : Int) ^ (64 * FP_L_W - 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold FP_P FP_L_W; decide)
    have hP_pos : (0 : Int) < (2 : Int) ^ FP_P := by positivity
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 hP_pos) h2
  have hdiff_fit : FitsW diff := by
    rw [abs_le] at hdiff_abs
    exact ⟨by linarith, by linarith⟩
  have ht1_le : t1 ≤ 43264 * (2 : Int) ^ FP_P := by
    have hsq : diff ^ 2 ≤ (208 * (2 : Int) ^ FP_P) ^ 2 := by
      rw [← sq_abs diff, sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hdiff_abs
    have hmul : diff ^ 2 ≤ (43264 * (2 : Int) ^ FP_P) * (2 : Int) ^ FP_P := by
      calc diff ^ 2 ≤ (208 * (2 : Int) ^ FP_P) ^ 2 := hsq
        _ = (43264 * (2 : Int) ^ FP_P) * (2 : Int) ^ FP_P := by
          rw [mul_pow, show (208 : Int) ^ 2 = 43264 by decide, sq, mul_assoc]
    exact Int.ediv_le_of_le_mul (by positivity) hmul
  have ht1_nn : 0 ≤ t1 := Int.ediv_nonneg (sq_nonneg _) (by positivity)
  have hpow_t1 : (43264 : Int) * (2 : Int) ^ FP_P < (2 : Int) ^ (64 * FP_L_W - 1) := by
    have h1 : (43264 : Int) < (2 : Int) ^ 16 := by decide
    have h2 : (2 : Int) ^ 16 * (2 : Int) ^ FP_P ≤ (2 : Int) ^ (64 * FP_L_W - 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold FP_P FP_L_W; decide)
    have hP_pos : (0 : Int) < (2 : Int) ^ FP_P := by positivity
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 hP_pos) h2
  have ht1_fit : t1 < 2 ^ (64 * FP_L_W - 1) := lt_of_le_of_lt ht1_le hpow_t1
  obtain ⟨hDu_pos, hDu_lt⟩ := fp_D_lt_524 hk inv (r := pos + u) (by omega) (hgs_ub (pos + u) (by omega))
  obtain ⟨hD0_pos, hD0_lt⟩ := fp_D_lt_524 hk inv (r := pos) (by omega) (hgs_ub pos (by omega))
  have hterm_nn : 0 ≤ term := Int.ediv_nonneg (mul_nonneg ht1_nn hDu_pos.le) (by positivity)
  have hterm_lt : term < (2 : Int) ^ (FP_P + 1134) := by
    have hmul : t1 * D (pos + u) < ((2 : Int) ^ (FP_P + 1134)) * (2 : Int) ^ FP_P := by
      have h1 : t1 < (2 : Int) ^ 16 * (2 : Int) ^ FP_P := by
        have hlt12 : (43264 : Int) < (2 : Int) ^ 16 := by decide
        have hP_pos : (0 : Int) < (2 : Int) ^ FP_P := by positivity
        exact lt_of_le_of_lt ht1_le (mul_lt_mul_of_pos_right hlt12 hP_pos)
      have h2 := mul_lt_mul'' h1 hDu_lt ht1_nn hDu_pos.le
      have heq : (2 : Int) ^ 16 * (2 : Int) ^ FP_P * (2 : Int) ^ (FP_P + 1118) =
          (2 : Int) ^ (FP_P + 1134) * (2 : Int) ^ FP_P := by
        have h12 : (2 : Int) ^ 16 * (2 : Int) ^ (FP_P + 1118) = (2 : Int) ^ (FP_P + 1134) := by
          rw [← pow_add, show 16 + (FP_P + 1118) = FP_P + 1134 by decide]
        calc (2 : Int) ^ 16 * (2 : Int) ^ FP_P * (2 : Int) ^ (FP_P + 1118)
            = ((2 : Int) ^ 16 * (2 : Int) ^ (FP_P + 1118)) * (2 : Int) ^ FP_P := by ring
          _ = (2 : Int) ^ (FP_P + 1134) * (2 : Int) ^ FP_P := by rw [h12]
      linarith
    exact (Int.ediv_lt_iff_lt_mul (by positivity)).mpr hmul
  have hpow536 : (2 : Int) ^ (FP_P + 1134) < (2 : Int) ^ (64 * FP_L_W - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by unfold FP_P FP_L_W; decide)
  have hterm_fit : term < 2 ^ (64 * FP_L_W - 1) := hterm_lt.trans hpow536
  have hrho_nn : 0 ≤ fpRho MU D pos m cv (u + 1) :=
    fpRho_nonneg_of_D (fun t => (fp_D_pos_576 hk inv (by omega)).2.2.le) cv (u + 1)
  have hR0_le_D0 : (999 * D pos) / 1000 ≤ D pos := (fp_R0_bounds hk inv (by omega)).2.1
  have hsum_fit : FitsW (fpRho MU D pos m cv (u + 1) + term) := by
    have hpow2 : (2 : Int) ^ (FP_P + 1134) + (2 : Int) ^ (FP_P + 1134) ≤ (2 : Int) ^ (64 * FP_L_W - 1) := by
      have h1 : (2 : Int) ^ (FP_P + 1134) + (2 : Int) ^ (FP_P + 1134) = (2 : Int) ^ (FP_P + 1135) := by
        rw [show FP_P + 1135 = (FP_P + 1134) + 1 by decide, pow_succ (2 : Int) (FP_P + 1134), mul_two]
      rw [h1]; exact pow_le_pow_right₀ (by norm_num) (by unfold FP_P FP_L_W; decide)
    have h524_le : (2 : Int) ^ (FP_P + 1118) ≤ (2 : Int) ^ (FP_P + 1134) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    have hneg_lo : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ 0 := by
      have : (0 : Int) < 2 ^ (64 * FP_L_W - 1) := by positivity
      linarith
    exact ⟨by linarith, by linarith⟩
  exact ⟨hdiff_max, hcur_box, hdiff_fit, ht1_fit, hterm_fit, hsum_fit⟩

private theorem finset_icc_filter_step (cur hi : Int) (hle : cur ≤ hi) (P : Int → Prop) [DecidablePred P]
    (f : Int → Nat) :
    ∑ z ∈ (Finset.Icc cur hi).filter P, f z =
      (if P cur then f cur else 0) + ∑ z ∈ (Finset.Icc (cur + 1) hi).filter P, f z := by
  have hnotmem : cur ∉ (Finset.Icc (cur + 1) hi).filter P := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  by_cases hP : P cur
  · rw [if_pos hP]
    have heq : (Finset.Icc cur hi).filter P = insert cur ((Finset.Icc (cur + 1) hi).filter P) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hcz : z = cur
        · exact Or.inl hcz
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨le_rfl, hle⟩, hP⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    rw [heq, Finset.sum_insert hnotmem]
  · rw [if_neg hP, zero_add]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hne : z ≠ cur := fun hz => hP (hz ▸ hp)
      exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨by omega, h2⟩, hp⟩

private theorem bv64_ofInt_ne_zero_of_ne {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63)
    (hne : z ≠ 0) : BitVec.ofInt 64 z ≠ 0#64 := by
  intro heq
  have h := congrArg BitVec.toInt heq
  rw [bv64_toInt_ofInt hlo hhi] at h
  exact hne (by simpa using h)

private theorem enterMod_disjoint_state {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u : Nat} (hu : u < BKZ_BETA) :
    ¬ EnterMod bl u (bl.bkzBase + OFF_FOUND) ∧
    (∀ w < FP_L_W, ¬ EnterMod bl u (bl.rCurAddr + 8 * w)) ∧
    (∀ t < BKZ_BETA, ¬ EnterMod bl u (bl.bestCAddr t)) := by
  have h1 := slot20_le_bkzBase bl
  have h2 := sb256_le_bkzBase bl
  refine ⟨?_, ?_, ?_⟩
  · rintro (h|h|h|h|h|h|h|h)
    · simp only [InRange] at h; omega
    · simp only [MulsHdr, InRange] at h; rcases h with h|h|h|h <;> omega
    · simp only [DivHdr, InRange] at h; rcases h with h|h <;> omega
    · simp only [OFF_FOUND, OFF_J] at h; omega
    · simp only [BkzLayout.cAddr, OFF_FOUND, OFF_C] at h; omega
    · simp only [BkzLayout.loAddr, OFF_FOUND, OFF_LO] at h; omega
    · simp only [BkzLayout.hiAddr, OFF_FOUND, OFF_HI] at h; omega
    · simp only [InRange, BkzLayout.centerAddr, OFF_FOUND, OFF_CENTER] at h; omega
  · intro w hw
    rintro (h|h|h|h|h|h|h|h)
    · simp only [InRange, BkzLayout.rCurAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.rCurAddr] at h; rcases h with h|h|h|h <;> omega
    · simp only [DivHdr, InRange, BkzLayout.rCurAddr] at h; rcases h with h|h <;> omega
    · simp only [BkzLayout.rCurAddr, OFF_R_CUR, OFF_J] at h; omega
    · simp only [BkzLayout.rCurAddr, BkzLayout.cAddr, OFF_R_CUR, OFF_C, BKZ_BETA] at h hu; omega
    · simp only [BkzLayout.rCurAddr, BkzLayout.loAddr, OFF_R_CUR, OFF_LO, BKZ_BETA] at h hu; omega
    · simp only [BkzLayout.rCurAddr, BkzLayout.hiAddr, OFF_R_CUR, OFF_HI, BKZ_BETA] at h hu; omega
    · simp only [InRange, BkzLayout.rCurAddr, BkzLayout.centerAddr, OFF_R_CUR, OFF_CENTER, FP_L_W] at h hw; omega
  · intro t ht
    rintro (h|h|h|h|h|h|h|h)
    · simp only [InRange, BkzLayout.bestCAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.bestCAddr] at h; rcases h with h|h|h|h <;> omega
    · simp only [DivHdr, InRange, BkzLayout.bestCAddr] at h; rcases h with h|h <;> omega
    · simp only [BkzLayout.bestCAddr, OFF_BEST_C, OFF_J] at h; omega
    · simp only [BkzLayout.bestCAddr, BkzLayout.cAddr, OFF_BEST_C, OFF_C, BKZ_BETA] at h ht hu; omega
    · simp only [BkzLayout.bestCAddr, BkzLayout.loAddr, OFF_BEST_C, OFF_LO, BKZ_BETA] at h ht hu; omega
    · simp only [BkzLayout.bestCAddr, BkzLayout.hiAddr, OFF_BEST_C, OFF_HI, BKZ_BETA] at h ht hu; omega
    · simp only [InRange, BkzLayout.bestCAddr, BkzLayout.centerAddr, OFF_BEST_C, OFF_CENTER, BKZ_BETA] at h ht; omega

private theorem tryMod_disjoint_state {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u : Nat} :
    ¬ TryMod bl u (bl.bkzBase + OFF_FOUND) ∧
    (∀ w < FP_L_W, ¬ TryMod bl u (bl.rCurAddr + 8 * w)) ∧
    (∀ t < BKZ_BETA, ¬ TryMod bl u (bl.bestCAddr t)) ∧
    (∀ t < BKZ_BETA, ¬ TryMod bl u (bl.cAddr t)) ∧
    (∀ t < BKZ_BETA, ¬ TryMod bl u (bl.hiAddr t)) ∧
    (∀ w < FP_L_W, ¬ TryMod bl u (bl.centerAddr u + 8 * w)) := by
  have h1 := slot20_le_bkzBase bl
  have h2 := sb256_le_bkzBase bl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (h|h|h|h)
    · simp only [InRange] at h; omega
    · simp only [MulsHdr, InRange] at h; rcases h with h|h|h|h <;> omega
    · simp only [OFF_FOUND, OFF_U] at h; omega
    · simp only [InRange, BkzLayout.rhoAddr, OFF_FOUND, OFF_RHO] at h; omega
  · intro w hw; rintro (h|h|h|h)
    · simp only [InRange, BkzLayout.rCurAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.rCurAddr] at h; rcases h with h|h|h|h <;> omega
    · simp only [BkzLayout.rCurAddr, OFF_R_CUR, OFF_U] at h; omega
    · simp only [InRange, BkzLayout.rCurAddr, BkzLayout.rhoAddr, OFF_R_CUR, OFF_RHO, FP_L_W] at h hw; omega
  · intro t ht; rintro (h|h|h|h)
    · simp only [InRange, BkzLayout.bestCAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.bestCAddr] at h; rcases h with h|h|h|h <;> omega
    · simp only [BkzLayout.bestCAddr, OFF_BEST_C, OFF_U] at h; omega
    · simp only [InRange, BkzLayout.bestCAddr, BkzLayout.rhoAddr, OFF_BEST_C, OFF_RHO, BKZ_BETA] at h ht; omega
  · intro t ht; rintro (h|h|h|h)
    · simp only [InRange, BkzLayout.cAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.cAddr] at h; rcases h with h|h|h|h <;> omega
    · simp only [BkzLayout.cAddr, OFF_C, OFF_U] at h; omega
    · simp only [InRange, BkzLayout.cAddr, BkzLayout.rhoAddr, OFF_C, OFF_RHO, BKZ_BETA] at h ht; omega
  · intro t ht; rintro (h|h|h|h)
    · simp only [InRange, BkzLayout.hiAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.hiAddr] at h; rcases h with h|h|h|h <;> omega
    · simp only [BkzLayout.hiAddr, OFF_HI, OFF_U] at h; omega
    · simp only [InRange, BkzLayout.hiAddr, BkzLayout.rhoAddr, OFF_HI, OFF_RHO, BKZ_BETA] at h ht; omega
  · intro w hw; rintro (h|h|h|h)
    · simp only [InRange, BkzLayout.centerAddr] at h; omega
    · simp only [MulsHdr, InRange, BkzLayout.centerAddr] at h; rcases h with h|h|h|h <;> omega
    · simp only [BkzLayout.centerAddr, OFF_CENTER, OFF_U] at h; omega
    · simp only [InRange, BkzLayout.centerAddr, BkzLayout.rhoAddr, OFF_CENTER, OFF_RHO, BKZ_BETA, FP_L_W] at h hw; omega

private theorem tryMod_disjoint_u_of_eq {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u : Nat} (hu : u < BKZ_BETA) :
    ∀ w < FP_L_W, ¬ TryMod bl u (bl.rhoAddr (u + 1) + 8 * w) := by
  have h1 := slot20_le_bkzBase bl
  have h2 := sb256_le_bkzBase bl
  intro w hw; rintro (h|h|h|h)
  · simp only [InRange, BkzLayout.rhoAddr] at h; omega
  · simp only [MulsHdr, InRange, BkzLayout.rhoAddr] at h; rcases h with h|h|h|h <;> omega
  · simp only [BkzLayout.rhoAddr, OFF_RHO, OFF_U] at h; omega
  · simp only [InRange, BkzLayout.rhoAddr, FP_L_W] at h hw
    rw [Nat.add_mul, one_mul] at h; omega

private theorem slotMod_disjoint_bkz {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat} (ha : bl.bkzBase ≤ a) : ¬ SlotMod bl a := by
  have h1 := slot20_le_bkzBase bl
  have h2 := sb256_le_bkzBase bl
  rintro (h | h)
  · simp only [InRange] at h; omega
  · simp only [MulsHdr, InRange] at h; rcases h with h|h|h|h <;> omega

private theorem recordMod_disjoint_arrays {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {u : Nat} (hu : u < BKZ_BETA) :
    ¬ RecordMod bl (bl.bkzBase + OFF_U) ∧
    ¬ RecordMod bl (bl.hiAddr u) ∧
    ¬ RecordMod bl (bl.cAddr u) ∧
    (∀ w < FP_L_W, ¬ RecordMod bl (bl.centerAddr u + 8 * w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (h|h|h)
    · simp only [OFF_U, OFF_FOUND] at h; omega
    · simp only [InRange, OFF_U, OFF_BEST_C] at h; omega
    · simp only [InRange, BkzLayout.rCurAddr, OFF_U, OFF_R_CUR] at h; omega
  · rintro (h|h|h)
    · simp only [BkzLayout.hiAddr, OFF_HI, OFF_FOUND] at h; omega
    · simp only [InRange, BkzLayout.hiAddr, OFF_HI, OFF_BEST_C, BKZ_BETA] at h hu; omega
    · simp only [InRange, BkzLayout.hiAddr, BkzLayout.rCurAddr, OFF_HI, OFF_R_CUR, BKZ_BETA] at h hu; omega
  · rintro (h|h|h)
    · simp only [BkzLayout.cAddr, OFF_C, OFF_FOUND] at h; omega
    · simp only [InRange, BkzLayout.cAddr, OFF_C, OFF_BEST_C, BKZ_BETA] at h hu; omega
    · simp only [InRange, BkzLayout.cAddr, BkzLayout.rCurAddr, OFF_C, OFF_R_CUR, BKZ_BETA] at h hu; omega
  · intro w hw; rintro (h|h|h)
    · simp only [BkzLayout.centerAddr, OFF_CENTER, OFF_FOUND] at h; omega
    · simp only [InRange, BkzLayout.centerAddr, OFF_CENTER, OFF_BEST_C, BKZ_BETA] at h hu; omega
    · simp only [InRange, BkzLayout.centerAddr, BkzLayout.rCurAddr, OFF_CENTER, OFF_R_CUR, FP_L_W] at h hw; omega

-- =====================================================================
-- 11. `enum_subtree`: Certified Recursive DFS Subtree Execution
-- =====================================================================

private theorem enum_leaf_branch {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL)
    {MU : Nat → Nat → Int} {D : Nat → Int} {pos m : Nat}
    (hmB : m ≤ BKZ_BETA) (hu : 0 < m)
    {cv : Fin m → Int} {cur_c R0 R_in R_now : Int} {f_now : Nat} {bc_now : Fin m → Int} {s3 : State}
    (hcur64 : -(2 ^ 63 : Int) ≤ cur_c ∧ cur_c < 2 ^ 63)
    (hcv20 : ∀ t : Fin m, 0 < t.val → |cv t| < 2 ^ 28)
    (hD_nn : ∀ t : Fin m, 0 ≤ D (pos + t.val))
    (hR_le : R_in ≤ R0) (hRn_nn : 0 ≤ R_now) (hRn_le : R_now ≤ R_in)
    (hfn01 : f_now = 0 ∨ f_now = 1) (hfn0 : f_now = 0 → R_now = R0)
    (hfn1 : f_now = 1 → bc_now ≠ 0 ∧ R_now < R0 ∧ R_now = fpRho MU D pos m bc_now 0 ∧
      (∀ t : Fin m, |(bc_now t : ℚ) - (fpCenter MU pos m bc_now t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
      (∀ t : Fin m, rdW s3 (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_now t)))
    (hdl_gt : ∀ t : Fin m, 0 < t.val →
      |(cv t : ℚ) - (fpCenter MU pos m cv t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat))
    (hdiff_max : |(cur_c : ℚ) - (fpCenter MU pos m cv 0 : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax 0 + 1 : Nat))
    (hpc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_leaf))
    (hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 bl.bkzBase)
    (hx10_3 : s3.getReg .x10 =
      if fpRho MU D pos m (updC cv 0 hu cur_c) 0 < R_now then BitVec.ofInt 64 (-1)
      else if R_now < fpRho MU D pos m (updC cv 0 hu cur_c) 0 then BitVec.ofInt 64 1 else BitVec.ofInt 64 0)
    (hregs3 : FPRegs bl.lay s3)
    (hM3 : rdW s3 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m)
    (hF3 : rdW s3 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_now)
    (hR3 : getS s3 bl.rCurAddr FP_L_W = R_now)
    (hrho0_3 : getS s3 (bl.rhoAddr 0) FP_L_W = fpRho MU D pos m (updC cv 0 hu cur_c) 0)
    (hc3_all : ∀ i (hi : i < m), rdW s3 (bl.cAddr i) = BitVec.ofInt 64 (updC cv 0 hu cur_c ⟨i, hi⟩)) :
    ∃ (s4 : State) (R_a : Int) (f_a : Nat) (bc_a : Fin m → Int),
      GuardedRunsLe regions s3 s4 2000 2000 ∧
      s4.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_next_c) ∧
      FPRegs bl.lay s4 ∧
      MemExcept s3 s4 (RecordMod bl) ∧
      rdW s4 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_a ∧
      getS s4 bl.rCurAddr FP_L_W = R_a ∧
      0 ≤ R_a ∧ R_a ≤ R_now ∧
      (f_a = 0 ∨ f_a = 1) ∧
      (f_a = 0 → R_a = R0) ∧
      (f_a = 1 → bc_a ≠ 0 ∧ R_a < R0 ∧ R_a = fpRho MU D pos m bc_a 0 ∧
        (∀ t : Fin m, |(bc_a t : ℚ) - (fpCenter MU pos m bc_a t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
        (∀ t : Fin m, rdW s4 (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_a t))) ∧
      (updC cv 0 hu cur_c ≠ 0 → R_a ≤ fpRho MU D pos m (updC cv 0 hu cur_c) 0) := by
  set cv' := updC cv 0 hu cur_c
  let cw : Nat → BitVec 64 := fun i => rdW s3 (bl.cAddr i)
  let bw : Nat → BitVec 64 := fun i => rdW s3 (bl.bestCAddr i)
  let rcw : Nat → BitVec 64 := fun j => rdW s3 (bl.rCurAddr + 8 * j)
  let rhow : Nat → BitVec 64 := fun j => rdW s3 (bl.rhoAddr 0 + 8 * j)
  by_cases hltR : fpRho MU D pos m cv' 0 < R_now
  · have hx10_neg : s3.getReg .x10 = BitVec.ofInt 64 (-1) := by rw [hx10_3, if_pos hltR]
    obtain ⟨s4, r4, hpc4, hregs4, hmem4, hrec4, _, _⟩ :=
      enum_leaf_neg bl hmB (-1) (by decide) (by decide) cw bw rcw rhow
        hpc3 hx28_3 hx10_neg hregs3 hM3 hF3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    rcases hrec4 with ⟨hF4, hbw4, hR4, hall0⟩ | ⟨hF4, hbw4, hR4, hex_nz⟩
    · have hcv'_zero : cv' = 0 := by
        funext t
        have hcz := hall0 t.val t.isLt
        dsimp [cw] at hcz; rw [hc3_all t.val t.isLt] at hcz
        have h64 : -(2 ^ 63 : Int) ≤ cv' t ∧ cv' t < 2 ^ 63 := by
          by_cases ht0 : t.val = 0
          · have : cv' t = cur_c := by simp [cv', updC, ht0]
            rw [this]; exact hcur64
          · have : cv' t = cv t := by simp [cv', updC, ht0]
            rw [this]
            have h20 := hcv20 t (Nat.pos_of_ne_zero ht0)
            rw [abs_lt] at h20
            exact ⟨by linarith, by linarith⟩
        by_contra hne
        exact bv64_ofInt_ne_zero_of_ne h64.1 h64.2 hne hcz
      have hR4_eq : getS s4 bl.rCurAddr FP_L_W = R_now := by
        rw [← hR3]; exact getS_congr (fun j hj => hR4 j hj)
      exact ⟨s4, R_now, f_now, bc_now, r4, hpc4, hregs4, hmem4, hF4, hR4_eq,
        hRn_nn, le_rfl, hfn01, hfn0,
        fun h => ⟨(hfn1 h).1, (hfn1 h).2.1, (hfn1 h).2.2.1, (hfn1 h).2.2.2.1,
          fun t => by rw [hbw4 t.val t.isLt]; exact (hfn1 h).2.2.2.2 t⟩,
        fun hne => absurd hcv'_zero hne⟩
    · have hcv'_ne : cv' ≠ 0 := by
        obtain ⟨i, hi, hne⟩ := hex_nz
        intro hz
        dsimp [cw] at hne; rw [hc3_all i hi, hz] at hne
        exact hne rfl
      have hR4_eq : getS s4 bl.rCurAddr FP_L_W = fpRho MU D pos m cv' 0 := by
        rw [← hrho0_3]; exact getS_congr_addr (fun j hj => hR4 j hj)
      have hrho_nn0 : 0 ≤ fpRho MU D pos m cv' 0 := fpRho_nonneg_of_D hD_nn cv' 0
      have hdl_all : ∀ t : Fin m, |(cv' t : ℚ) - (fpCenter MU pos m cv' t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat) :=
        fun t => updC_diff_le hu hdl_gt hdiff_max t (Nat.zero_le _)
      exact ⟨s4, fpRho MU D pos m cv' 0, 1, cv', r4, hpc4, hregs4, hmem4, hF4, hR4_eq,
        hrho_nn0, hltR.le, Or.inr rfl, fun h => absurd h (by decide),
        fun _ => ⟨hcv'_ne, lt_of_lt_of_le hltR (hRn_le.trans hR_le), rfl, hdl_all,
          fun t => by rw [hbw4 t.val t.isLt]; dsimp [cw]; exact hc3_all t.val t.isLt⟩,
        fun _ => le_rfl⟩
  · have hleR : R_now ≤ fpRho MU D pos m cv' 0 := not_lt.mp hltR
    have hx10_nn : ∃ cmp : Int, 0 ≤ cmp ∧ cmp < 2 ^ 63 ∧ s3.getReg .x10 = BitVec.ofInt 64 cmp := by
      rw [hx10_3, if_neg hltR]
      split_ifs
      · exact ⟨1, by decide, by decide, rfl⟩
      · exact ⟨0, by decide, by decide, rfl⟩
    obtain ⟨cmp, hcmp0, hcmp63, hx10_cmp⟩ := hx10_nn
    obtain ⟨s4, r4, hpc4, hregs4, hmem4, hF4, hbw4, hR4, _, _⟩ :=
      enum_leaf_nonneg bl cmp hcmp0 hcmp63 cw bw rcw rhow
        hpc3 hx28_3 hx10_cmp hregs3 hM3 hF3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    have hR4_eq : getS s4 bl.rCurAddr FP_L_W = R_now := by
      rw [← hR3]; exact getS_congr (fun j hj => hR4 j hj)
    exact ⟨s4, R_now, f_now, bc_now, r4.mono (by decide) (by decide), hpc4, hregs4, hmem4, hF4, hR4_eq,
      hRn_nn, le_rfl, hfn01, hfn0,
      fun h => ⟨(hfn1 h).1, (hfn1 h).2.1, (hfn1 h).2.2.1, (hfn1 h).2.2.2.1,
        fun t => by rw [hbw4 t.val t.isLt]; exact (hfn1 h).2.2.2.2 t⟩,
      fun _ => hleR⟩

private theorem enum_loop_zero {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 1024) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm1 : 1 ≤ m) (hm26 : m ≤ 36) (hpos : pos + m ≤ k) (hu : 0 < m)
    (hgs_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116 * gsSqQ B pos (by omega))
    {cv : Fin m → Int} {R0 R_in cmid lo0 hi0 : Int} {rad : Nat} {s : State}
    (hR0_eq : R0 = (999 * D pos) / 1000)
    (hcmid_is : IsMid MU pos m 0 cv cmid)
    (hlo_def : lo0 = cmid - rad) (hhi_def : hi0 = cmid + rad + 1)
    (hcmid20' : |cmid| < 2 ^ 28) (hrad46 : rad ≤ 207) (hrad_le : rad ≤ radMax 0)
    (hhi64 : -(2 ^ 63 : Int) ≤ hi0 ∧ hi0 < 2 ^ 63)
    (hD_nn : ∀ t : Fin m, 0 ≤ D (pos + t.val))
    (hDu_pos : 0 < D (pos + 0))
    (hcv20 : ∀ t : Fin m, 0 < t.val → |cv t| < 2 ^ 28)
    (hdl_gt : ∀ t : Fin m, 0 < t.val →
      |(cv t : ℚ) - (fpCenter MU pos m cv t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat))
    (hR_le : R_in ≤ R0) (hrho_le : fpRho MU D pos m cv 1 ≤ R0)
    (hP : rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos)
    (hM : rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m)
    (hrho : getS s (bl.rhoAddr 1) FP_L_W = fpRho MU D pos m cv 1)
    (hc_eq : ∀ t : Fin m, 0 < t.val → rdW s (bl.cAddr t.val) = BitVec.ofInt 64 (cv t))
    (hD_eq : ∀ r, r < k → getS s (bl.lay.dAddr r) FP_L_W = D r) :
    ∀ (rem_c : Nat) (cur_c : Int) (R_now : Int) (f_now : Nat) (bc_now : Fin m → Int) (st : State),
      lo0 ≤ cur_c → cur_c ≤ hi0 + 1 → (hi0 + 1 - cur_c).toNat = rem_c →
      0 ≤ R_now → R_now ≤ R_in →
      (f_now = 0 ∨ f_now = 1) →
      (f_now = 0 → R_now = R0) →
      (f_now = 1 → bc_now ≠ 0 ∧ R_now < R0 ∧ R_now = fpRho MU D pos m bc_now 0 ∧
        (∀ t : Fin m, |(bc_now t : ℚ) - (fpCenter MU pos m bc_now t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
        (∀ t : Fin m, rdW st (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_now t))) →
      st.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_try_c) →
      FPRegs bl.lay st →
      MemExcept s st (SubtreeMod bl 0) →
      rdW st (bl.bkzBase + OFF_U) = BitVec.ofNat 64 0 →
      rdW st (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_now →
      getS st bl.rCurAddr FP_L_W = R_now →
      rdW st (bl.cAddr 0) = BitVec.ofInt 64 cur_c →
      rdW st (bl.hiAddr 0) = BitVec.ofInt 64 hi0 →
      getS st (bl.centerAddr 0) FP_L_W = fpCenter MU pos m cv 0 →
      ∃ (sf : State) (R_out : Int) (f_out : Nat) (bc_out : Fin m → Int),
        GuardedRunsLe regions st sf (rem_c * 409000 + 25) (rem_c * 409000 + 25) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_backtrack) ∧
        FPRegs bl.lay sf ∧
        MemExcept st sf (SubtreeMod bl 0) ∧
        rdW sf (bl.bkzBase + OFF_U) = BitVec.ofNat 64 0 ∧
        rdW sf (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_out ∧
        getS sf bl.rCurAddr FP_L_W = R_out ∧
        0 ≤ R_out ∧ R_out ≤ R_now ∧
        (f_out = 0 ∨ f_out = 1) ∧
        (f_out = 0 → R_out = R0) ∧
        (f_out = 1 → bc_out ≠ 0 ∧ R_out < R0 ∧ R_out = fpRho MU D pos m bc_out 0 ∧
          (∀ t : Fin m, |(bc_out t : ℚ) - (fpCenter MU pos m bc_out t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
          (∀ t : Fin m, rdW sf (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_out t))) ∧
        (∀ cStar : Fin m → Int, cStar ≠ 0 →
          (∀ t : Fin m, 0 < t.val → cStar t = cv t) →
          cur_c ≤ cStar ⟨0, hu⟩ → cStar ⟨0, hu⟩ ≤ hi0 →
          fpRho MU D pos m cStar 0 < R0 →
          (∀ t : Fin m, |(cStar t : ℚ) - (fpCenter MU pos m cStar t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) →
          R_out ≤ fpRho MU D pos m cStar 0) := by
  have hmB : m ≤ BKZ_BETA := hm26
  have huB : 0 < BKZ_BETA := by decide
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  intro rem_c
  induction rem_c with
  | zero =>
    intro cur_c R_now f_now bc_now st hlo_c hhi_c hrem hRn_nn hRn_le hfn01 hfn0 hfn1 hpct hregst hmemt hUt hFt hRt hct hhit _
    have hgt : hi0 < cur_c := by have h0 := Int.toNat_eq_zero.mp hrem; linarith
    have hcur64 : -(2 ^ 63 : Int) ≤ cur_c ∧ cur_c < 2 ^ 63 := by
      rw [abs_lt] at hcmid20'
      have hradI : (rad : Int) ≤ 207 := by exact_mod_cast hrad46
      exact ⟨by linarith, by linarith⟩
    obtain ⟨sf, rf, hpcf, hmf, hregsf⟩ := enum_try_c_exit bl huB hcur64 hhi64 hgt hpct hregst hUt hct hhit
    refine ⟨sf, R_now, f_now, bc_now, rf.mono (by decide) (by decide), hpcf, hregsf,
      MemExcept.of_mem_eq hmf _, by rw [rdW_of_mem_eq hmf]; exact hUt,
      by rw [rdW_of_mem_eq hmf]; exact hFt, by rw [getS_of_mem_eq hmf]; exact hRt,
      hRn_nn, le_rfl, hfn01, hfn0,
      fun h => ⟨(hfn1 h).1, (hfn1 h).2.1, (hfn1 h).2.2.1, (hfn1 h).2.2.2.1,
        fun t => by rw [rdW_of_mem_eq hmf]; exact (hfn1 h).2.2.2.2 t⟩,
      fun _ _ _ h1 h2 _ _ => absurd (h1.trans h2) (not_le.mpr hgt)⟩
  | succ rem_c ih_c =>
    intro cur_c R_now f_now bc_now st hlo_c hhi_c hrem hRn_nn hRn_le hfn01 hfn0 hfn1 hpct hregst hmemt hUt hFt hRt hct hhit hcentt
    have hcle : cur_c ≤ hi0 := by
      by_contra h
      have h0 : (hi0 + 1 - cur_c).toNat = 0 := Int.toNat_eq_zero.mpr (by linarith)
      rw [h0] at hrem; exact Nat.succ_ne_zero _ hrem.symm
    have hcur64 : -(2 ^ 63 : Int) ≤ cur_c ∧ cur_c < 2 ^ 63 := by
      rw [abs_lt] at hcmid20'
      have hradI : (rad : Int) ≤ 207 := by exact_mod_cast hrad46
      exact ⟨by linarith, by linarith⟩
    have hiter := enum_iter_bounds (cur_c := cur_c) hk inv hm1 hm26 hpos hu hgs_ub hgs_ratio_ub hdl_gt (hR0_eq ▸ hrho_le) hrad_le
      (by rw [← hcmid_is, ← hlo_def]; exact hlo_c) (by rw [← hcmid_is, ← hhi_def]; exact hcle)
    have hdiff_max := hiter.1
    have hdiff_fit := hiter.2.2.1
    have ht1_fit := hiter.2.2.2.1
    have hterm_fit := hiter.2.2.2.2.1
    have hrho_fit := hiter.2.2.2.2.2
    clear hiter
    obtain ⟨s2, r2, hpc2, hregs2, hmem2, ht1_2⟩ := enum_try_c_diff_t1 bl huB hcur64 hhi64 hcle hdiff_fit ht1_fit
      hpct hregst hUt hct hhit hcentt
    have ht1_ok : IsEqT1 s2 bl cur_c (fpCenter MU pos m cv 0) := ht1_2
    clear ht1_2 ht1_fit hdiff_fit
    have hmem2_sub : MemExcept st s2 (SubtreeMod bl 0) := hmem2.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)
    have hmem_s_s2 : MemExcept s s2 (SubtreeMod bl 0) := hmemt.trans hmem2_sub
    have hP2 : rdW s2 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
      rw [hmem_s_s2 _ (by simp only [OFF_POS, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (subtreeMod_disjoint_hdr bl (Or.inr (Or.inl rfl)))]; exact hP
    have hU2 : rdW s2 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 0 := by
      rw [hmem2 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (slotMod_disjoint_bkz bl (by omega))]; exact hUt
    have hD2 : getS s2 (bl.lay.dAddr (pos + 0)) FP_L_W = D (pos + 0) := by
      have hd := dAddr_bounds bl (r := pos + 0) (by omega)
      rw [MemExcept.getS_eq hmem_s_s2 (bl.lay.dAddr_ok (by omega)).lt_pow64
        (fun w hw => subtreeMod_disjoint_bBase_bkz bl (by omega) (by omega))]; exact hD_eq (pos + 0) (by omega)
    have hrho1_2 : getS s2 (bl.rhoAddr 1) FP_L_W = fpRho MU D pos m cv 1 := by
      rw [MemExcept.getS_eq hmem_s_s2 (bl.rho_ok (u := 1) (by decide)).lt_pow64
        (subtreeMod_disjoint_gt bl (u := 0) (s_idx := 1) huB (by omega) (by decide)).2]; exact hrho
    have hR2 : getS s2 bl.rCurAddr FP_L_W = R_now := by
      rw [MemExcept.getS_eq hmem2 bl.rCur_ok.lt_pow64 (fun w _ => slotMod_disjoint_bkz bl (by unfold BkzLayout.rCurAddr; omega))]; exact hRt
    obtain ⟨s3, r3, hregs3, hmem3, hrho0_3, hbr3⟩ := enum_try_c_term_rho bl hmB hu hpos
      (Int.ediv_nonneg (sq_nonneg _) (by positivity)) hDu_pos.le hterm_fit hrho_fit
      hpc2 hregs2 hP2 hU2 ht1_ok hD2 hrho1_2 hR2
    clear ht1_ok hterm_fit hrho_fit
    rcases hbr3 with ⟨_, hpc3, hx28_3, hx10_3, hU3⟩ | ⟨hgt0, _⟩ | ⟨hgt0, _⟩
    · set cv' := updC cv 0 hu cur_c
      have hrho0_eq : fpRho MU D pos m cv 1 +
          (((cur_c * (2 : Int) ^ FP_P - fpCenter MU pos m cv 0) ^ 2 / (2 : Int) ^ FP_P) * D (pos + 0)) / (2 : Int) ^ FP_P =
          fpRho MU D pos m cv' 0 := (fpRho_updC_eq hu cv cur_c).symm
      rw [hrho0_eq] at hrho0_3 hx10_3
      clear hrho0_eq
      have hmem3_sub : MemExcept s2 s3 (SubtreeMod bl 0) := hmem3.mono fun _ h => tryMod_subset_subtreeMod bl h
      have hmem_st_s3 : MemExcept st s3 (SubtreeMod bl 0) := hmem2_sub.trans hmem3_sub
      have hmem_s_s3 : MemExcept s s3 (SubtreeMod bl 0) := hmemt.trans hmem_st_s3
      have ⟨htry_f, htry_r, htry_bc, htry_c, htry_hi, htry_cent⟩ := tryMod_disjoint_state bl (u := 0)
      have hM3 : rdW s3 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
        rw [hmem_s_s3 _ (by simp only [OFF_M, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (subtreeMod_disjoint_hdr bl (Or.inr (Or.inr rfl)))]; exact hM
      have hF3 : rdW s3 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_now := by
        rw [hmem3 _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) htry_f,
            hmem2 _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (slotMod_disjoint_bkz bl (by omega))]; exact hFt
      have hR3 : getS s3 bl.rCurAddr FP_L_W = R_now := by
        rw [MemExcept.getS_eq hmem3 bl.rCur_ok.lt_pow64 htry_r]; exact hR2
      have hbc3 : f_now = 1 → ∀ t : Fin m, rdW s3 (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_now t) := by
        intro h1 t; have htB : t.val < BKZ_BETA := by omega
        rw [hmem3 _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega) (htry_bc t.val htB),
            hmem2 _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega)
              (slotMod_disjoint_bkz bl (by unfold BkzLayout.bestCAddr; omega))]
        exact (hfn1 h1).2.2.2.2 t
      have hc3_all : ∀ i (hi : i < m), rdW s3 (bl.cAddr i) = BitVec.ofInt 64 (cv' ⟨i, hi⟩) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          rw [hmem3 _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (htry_c 0 huB),
              hmem2 _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (slotMod_disjoint_bkz bl (by unfold BkzLayout.cAddr; omega)),
              hct]
          simp [cv', updC]
        · have hiB : i < BKZ_BETA := by omega
          rw [hmem_s_s3 _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt hiB ⊢; omega)
            ((subtreeMod_disjoint_gt bl (u := 0) (s_idx := i) huB (by omega) (by omega)).1 hiB).1,
            hc_eq ⟨i, hi⟩ (by dsimp; omega)]
          simp [cv', updC, hi0]
      have hhi3 : rdW s3 (bl.hiAddr 0) = BitVec.ofInt 64 hi0 := by
        rw [hmem3 _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (htry_hi 0 huB),
            hmem2 _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (slotMod_disjoint_bkz bl (by unfold BkzLayout.hiAddr; omega))]
        exact hhit
      have hcent3 : getS s3 (bl.centerAddr 0) FP_L_W = fpCenter MU pos m cv 0 := by
        rw [MemExcept.getS_eq hmem3 (bl.center_ok huB).lt_pow64 htry_cent,
            MemExcept.getS_eq hmem2 (bl.center_ok huB).lt_pow64 (fun w _ => slotMod_disjoint_bkz bl (by unfold BkzLayout.centerAddr; omega))]
        exact hcentt
      obtain ⟨s4, R_a, f_a, bc_a, r4, hpc4, hregs4, hmem4, hF4, hR4, hRa_nn, hRa_le, hfa01, hfa0, hfa1, hopt_cur⟩ :=
        enum_leaf_branch bl hmB hu hcur64 hcv20 hD_nn hR_le hRn_nn hRn_le hfn01 hfn0
          (fun h => ⟨(hfn1 h).1, (hfn1 h).2.1, (hfn1 h).2.2.1, (hfn1 h).2.2.2.1, hbc3 h⟩)
          hdl_gt hdiff_max hpc3 hx28_3 hx10_3 hregs3 hM3 hF3 hR3 hrho0_3 hc3_all
      have ⟨hrec_u, hrec_hi, hrec_c, hrec_cent⟩ := recordMod_disjoint_arrays bl huB
      have hU4 : rdW s4 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 0 := by
        rw [hmem4 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) hrec_u]; exact hU3
      have hc4 : rdW s4 (bl.cAddr 0) = BitVec.ofInt 64 cur_c := by
        rw [hmem4 _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) hrec_c]
        simpa [cv', updC] using hc3_all 0 hu
      obtain ⟨s5, r5, hpc5, hregs5, hmem5, hc5⟩ := enum_next_c_step bl huB hpc4 hregs4 hU4 hc4
      have hmem4_sub : MemExcept s3 s4 (SubtreeMod bl 0) := hmem4.mono fun _ h => recordMod_subset_subtreeMod bl h
      have hmem5_sub : MemExcept s4 s5 (SubtreeMod bl 0) := hmem5.mono fun a ha => by
        subst ha; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, le_rfl, Or.inl rfl⟩)))))))
      have hmem_st_s5 : MemExcept st s5 (SubtreeMod bl 0) := hmem_st_s3.trans (hmem4_sub.trans hmem5_sub)
      have hU5 : rdW s5 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 0 := by
        rw [hmem5 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (by unfold BkzLayout.cAddr OFF_C OFF_U; omega)]; exact hU4
      have hF5 : rdW s5 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_a := by
        rw [hmem5 _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (by unfold BkzLayout.cAddr OFF_C OFF_FOUND; omega)]; exact hF4
      have hR5 : getS s5 bl.rCurAddr FP_L_W = R_a := by
        rw [MemExcept.getS_eq hmem5 bl.rCur_ok.lt_pow64 (fun w _ => by unfold BkzLayout.rCurAddr BkzLayout.cAddr OFF_R_CUR OFF_C; omega)]; exact hR4
      have hhi5 : rdW s5 (bl.hiAddr 0) = BitVec.ofInt 64 hi0 := by
        rw [hmem5 _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (by unfold BkzLayout.hiAddr BkzLayout.cAddr OFF_HI OFF_C; omega),
            hmem4 _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) hrec_hi]; exact hhi3
      have hcent5 : getS s5 (bl.centerAddr 0) FP_L_W = fpCenter MU pos m cv 0 := by
        rw [MemExcept.getS_eq hmem5 (bl.center_ok huB).lt_pow64 (fun w _ => by unfold BkzLayout.centerAddr BkzLayout.cAddr OFF_CENTER OFF_C; omega),
            MemExcept.getS_eq hmem4 (bl.center_ok huB).lt_pow64 hrec_cent]; exact hcent3
      have hbc5 : f_a = 1 → ∀ t : Fin m, rdW s5 (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_a t) := by
        intro h1 t; have htB : t.val < BKZ_BETA := by omega
        rw [hmem5 _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega)
              (by unfold BkzLayout.bestCAddr BkzLayout.cAddr OFF_BEST_C OFF_C; omega)]
        exact (hfa1 h1).2.2.2.2 t
      have hrem_next : (hi0 + 1 - (cur_c + 1)).toNat = rem_c := by
        have hpos_d : (0 : Int) ≤ hi0 + 1 - (cur_c + 1) := by linarith
        have h1 : hi0 + 1 - cur_c = (hi0 + 1 - (cur_c + 1)) + 1 := by ring
        have h2 : (hi0 + 1 - cur_c).toNat = (hi0 + 1 - (cur_c + 1)).toNat + 1 := by
          rw [h1]; exact Int.toNat_add hpos_d (by decide)
        rw [h2] at hrem; exact Nat.succ.inj hrem
      obtain ⟨sf, R_out, f_out, bc_out, rf, hpcf, hregsf, hmemf, hUf, hFf, hRf, hRo_nn, hRo_le, hfo01, hfo0, hfo1, hopt_rest⟩ :=
        ih_c (cur_c + 1) R_a f_a bc_a s5 (by linarith) (by linarith) hrem_next hRa_nn (hRa_le.trans hRn_le)
          hfa01 hfa0 (fun h => ⟨(hfa1 h).1, (hfa1 h).2.1, (hfa1 h).2.2.1, (hfa1 h).2.2.2.1, hbc5 h⟩)
          hpc5 hregs5 (hmemt.trans hmem_st_s5) hU5 hF5 hR5 hc5 hhi5 hcent5
      have hcy_step : 202000 + 204000 + 2000 + 25 + (rem_c * 409000 + 25) ≤ (rem_c + 1) * 409000 + 25 := by
        rw [Nat.add_mul, one_mul]; omega
      refine ⟨sf, R_out, f_out, bc_out,
        (((r2.thenDo r3).thenDo r4).thenDo r5).thenDo rf |>.mono hcy_step hcy_step,
        hpcf, hregsf, hmem_st_s5.trans hmemf, hUf, hFf, hRf, hRo_nn, hRo_le.trans hRa_le, hfo01, hfo0, hfo1, ?_⟩
      intro cStar hcStar_ne hagree hlo_s hhi_s hlt_s hdl_s
      by_cases heq0 : cStar ⟨0, hu⟩ = cur_c
      · have hcStar_eq : cStar = cv' := by
          funext t; unfold cv' updC
          by_cases ht0 : t.val = 0
          · rw [if_pos ht0]; have : t = ⟨0, hu⟩ := Fin.ext ht0; rw [this, heq0]
          · rw [if_neg ht0]; exact hagree t (Nat.pos_of_ne_zero ht0)
        rw [hcStar_eq] at hcStar_ne ⊢
        exact hRo_le.trans (hopt_cur hcStar_ne)
      · exact hopt_rest cStar hcStar_ne hagree (by omega) hhi_s hlt_s hdl_s
    · exact absurd hgt0 (by decide)
    · exact absurd hgt0 (by decide)

private theorem enum_loop_succ {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 1024) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m u : Nat} (hm1 : 1 ≤ m) (hm26 : m ≤ 36) (hpos : pos + m ≤ k) (hu : u + 1 < m)
    (hgs_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116 * gsSqQ B pos (by omega))
    {cv : Fin m → Int} {R0 R_in cmid loU hiU : Int} {rad : Nat} {s : State}
    (hR0_eq : R0 = (999 * D pos) / 1000)
    (hcmid_is : IsMid MU pos m (u + 1) cv cmid)
    (hlo_def : loU = cmid - rad) (hhi_def : hiU = cmid + rad + 1)
    (hcmid20' : |cmid| < 2 ^ 28) (hrad46 : rad ≤ 207) (hrad_le : rad ≤ radMax (u + 1))
    (hhi64 : -(2 ^ 63 : Int) ≤ hiU ∧ hiU < 2 ^ 63)
    (hD_nn : ∀ t : Fin m, 0 ≤ D (pos + t.val))
    (hDu_pos : 0 < D (pos + (u + 1)))
    (hdl_gt : ∀ t : Fin m, u + 1 < t.val →
      |(cv t : ℚ) - (fpCenter MU pos m cv t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat))
    (hR_le : R_in ≤ R0) (hrho_le : fpRho MU D pos m cv (u + 2) ≤ R0)
    (hP : rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos)
    (hM : rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m)
    (hrho : getS s (bl.rhoAddr (u + 2)) FP_L_W = fpRho MU D pos m cv (u + 2))
    (hc_eq : ∀ t : Fin m, u + 1 < t.val → rdW s (bl.cAddr t.val) = BitVec.ofInt 64 (cv t))
    (hD_eq : ∀ r, r < k → getS s (bl.lay.dAddr r) FP_L_W = D r)
    (hMU_eq : ∀ a b, a < k → b < a → getS s (bl.lay.muAddr a b) FP_L_MU = MU a b)
    (hchild : ∀ (cv' : Fin m → Int) (Rc : Int) (fc : Nat) (bcc : Fin m → Int) (sc : State),
      (∀ t : Fin m, u < t.val →
        |(cv' t : ℚ) - (fpCenter MU pos m cv' t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) →
      0 ≤ Rc → Rc ≤ R0 →
      (fc = 0 ∨ fc = 1) →
      (fc = 0 → Rc = R0) →
      (fc = 1 → bcc ≠ 0 ∧ Rc < R0 ∧ Rc = fpRho MU D pos m bcc 0 ∧
        (∀ t : Fin m, |(bcc t : ℚ) - (fpCenter MU pos m bcc t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
        (∀ t : Fin m, rdW sc (bl.bestCAddr t.val) = BitVec.ofInt 64 (bcc t))) →
      fpRho MU D pos m cv' (u + 1) ≤ R0 →
      sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_enter) →
      FPRegs bl.lay sc →
      rdW sc (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW sc (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m →
      rdW sc (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u →
      rdW sc (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 fc →
      getS sc bl.rCurAddr FP_L_W = Rc →
      getS sc (bl.rhoAddr (u + 1)) FP_L_W = fpRho MU D pos m cv' (u + 1) →
      (∀ t : Fin m, u < t.val → rdW sc (bl.cAddr t.val) = BitVec.ofInt 64 (cv' t)) →
      (∀ r, r < k → getS sc (bl.lay.dAddr r) FP_L_W = D r) →
      (∀ a b, a < k → b < a → getS sc (bl.lay.muAddr a b) FP_L_MU = MU a b) →
      ∃ (sf : State) (R_out : Int) (f_out : Nat) (bc_out : Fin m → Int),
        GuardedRunsLe regions sc sf
          (enumSubtreeCost MU D pos m R0 u (by omega) cv')
          (enumSubtreeCost MU D pos m R0 u (by omega) cv') ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_backtrack) ∧
        FPRegs bl.lay sf ∧
        MemExcept sc sf (SubtreeMod bl u) ∧
        rdW sf (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u ∧
        rdW sf (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_out ∧
        getS sf bl.rCurAddr FP_L_W = R_out ∧
        0 ≤ R_out ∧ R_out ≤ Rc ∧
        (f_out = 0 ∨ f_out = 1) ∧
        (f_out = 0 → R_out = R0) ∧
        (f_out = 1 → bc_out ≠ 0 ∧ R_out < R0 ∧ R_out = fpRho MU D pos m bc_out 0 ∧
          (∀ t : Fin m, |(bc_out t : ℚ) - (fpCenter MU pos m bc_out t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
          (∀ t : Fin m, rdW sf (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_out t))) ∧
        (∀ cStar : Fin m → Int, cStar ≠ 0 →
          (∀ t : Fin m, u < t.val → cStar t = cv' t) →
          fpRho MU D pos m cStar 0 < R0 →
          (∀ t : Fin m, |(cStar t : ℚ) - (fpCenter MU pos m cStar t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) →
          R_out ≤ fpRho MU D pos m cStar 0)) :
    let Pchild : Int → Prop := fun z => fpRho MU D pos m (updC cv (u + 1) hu z) (u + 1) ≤ R0
    let childCost : Int → Nat := fun z => enumSubtreeCost MU D pos m R0 u (by omega) (updC cv (u + 1) hu z)
    ∀ (rem_c : Nat) (cur_c : Int) (R_now : Int) (f_now : Nat) (bc_now : Fin m → Int) (st : State),
      loU ≤ cur_c → cur_c ≤ hiU + 1 → (hiU + 1 - cur_c).toNat = rem_c →
      0 ≤ R_now → R_now ≤ R_in →
      (f_now = 0 ∨ f_now = 1) →
      (f_now = 0 → R_now = R0) →
      (f_now = 1 → bc_now ≠ 0 ∧ R_now < R0 ∧ R_now = fpRho MU D pos m bc_now 0 ∧
        (∀ t : Fin m, |(bc_now t : ℚ) - (fpCenter MU pos m bc_now t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
        (∀ t : Fin m, rdW st (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_now t))) →
      st.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_try_c) →
      FPRegs bl.lay st →
      MemExcept s st (SubtreeMod bl (u + 1)) →
      rdW st (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (u + 1) →
      rdW st (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_now →
      getS st bl.rCurAddr FP_L_W = R_now →
      rdW st (bl.cAddr (u + 1)) = BitVec.ofInt 64 cur_c →
      rdW st (bl.hiAddr (u + 1)) = BitVec.ofInt 64 hiU →
      getS st (bl.centerAddr (u + 1)) FP_L_W = fpCenter MU pos m cv (u + 1) →
      ∃ (sf : State) (R_out : Int) (f_out : Nat) (bc_out : Fin m → Int),
        GuardedRunsLe regions st sf
          (rem_c * 409000 + 25 + ∑ z ∈ (Finset.Icc cur_c hiU).filter Pchild, childCost z)
          (rem_c * 409000 + 25 + ∑ z ∈ (Finset.Icc cur_c hiU).filter Pchild, childCost z) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_backtrack) ∧
        FPRegs bl.lay sf ∧
        MemExcept st sf (SubtreeMod bl (u + 1)) ∧
        rdW sf (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (u + 1) ∧
        rdW sf (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_out ∧
        getS sf bl.rCurAddr FP_L_W = R_out ∧
        0 ≤ R_out ∧ R_out ≤ R_now ∧
        (f_out = 0 ∨ f_out = 1) ∧
        (f_out = 0 → R_out = R0) ∧
        (f_out = 1 → bc_out ≠ 0 ∧ R_out < R0 ∧ R_out = fpRho MU D pos m bc_out 0 ∧
          (∀ t : Fin m, |(bc_out t : ℚ) - (fpCenter MU pos m bc_out t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
          (∀ t : Fin m, rdW sf (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_out t))) ∧
        (∀ cStar : Fin m → Int, cStar ≠ 0 →
          (∀ t : Fin m, u + 1 < t.val → cStar t = cv t) →
          cur_c ≤ cStar ⟨u + 1, hu⟩ → cStar ⟨u + 1, hu⟩ ≤ hiU →
          fpRho MU D pos m cStar 0 < R0 →
          (∀ t : Fin m, |(cStar t : ℚ) - (fpCenter MU pos m cStar t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) →
          R_out ≤ fpRho MU D pos m cStar 0) := by
  have hmB : m ≤ BKZ_BETA := hm26
  have huB : u + 1 < BKZ_BETA := by omega
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  intro Pchild childCost rem_c
  induction rem_c with
  | zero =>
    intro cur_c R_now f_now bc_now st hlo_c hhi_c hrem hRn_nn hRn_le hfn01 hfn0 hfn1 hpct hregst hmemt hUt hFt hRt hct hhit _
    have hgt : hiU < cur_c := by have h0 := Int.toNat_eq_zero.mp hrem; linarith
    have hcur64 : -(2 ^ 63 : Int) ≤ cur_c ∧ cur_c < 2 ^ 63 := by
      rw [abs_lt] at hcmid20'
      have hradI : (rad : Int) ≤ 207 := by exact_mod_cast hrad46
      exact ⟨by linarith, by linarith⟩
    obtain ⟨sf, rf, hpcf, hmf, hregsf⟩ := enum_try_c_exit bl huB hcur64 hhi64 hgt hpct hregst hUt hct hhit
    have hcy0 : 25 ≤ 0 * 409000 + 25 + ∑ z ∈ (Finset.Icc cur_c hiU).filter Pchild, childCost z := Nat.le_add_right 25 _
    refine ⟨sf, R_now, f_now, bc_now, rf.mono hcy0 hcy0, hpcf, hregsf,
      MemExcept.of_mem_eq hmf _, by rw [rdW_of_mem_eq hmf]; exact hUt,
      by rw [rdW_of_mem_eq hmf]; exact hFt, by rw [getS_of_mem_eq hmf]; exact hRt,
      hRn_nn, le_rfl, hfn01, hfn0,
      fun h => ⟨(hfn1 h).1, (hfn1 h).2.1, (hfn1 h).2.2.1, (hfn1 h).2.2.2.1,
        fun t => by rw [rdW_of_mem_eq hmf]; exact (hfn1 h).2.2.2.2 t⟩,
      fun _ _ _ h1 h2 _ _ => absurd (h1.trans h2) (not_le.mpr hgt)⟩
  | succ rem_c ih_c =>
    intro cur_c R_now f_now bc_now st hlo_c hhi_c hrem hRn_nn hRn_le hfn01 hfn0 hfn1 hpct hregst hmemt hUt hFt hRt hct hhit hcentt
    have hcle : cur_c ≤ hiU := by
      by_contra h
      have h0 : (hiU + 1 - cur_c).toNat = 0 := Int.toNat_eq_zero.mpr (by linarith)
      rw [h0] at hrem; exact Nat.succ_ne_zero _ hrem.symm
    have hcur64 : -(2 ^ 63 : Int) ≤ cur_c ∧ cur_c < 2 ^ 63 := by
      rw [abs_lt] at hcmid20'
      have hradI : (rad : Int) ≤ 207 := by exact_mod_cast hrad46
      exact ⟨by linarith, by linarith⟩
    have hiter := enum_iter_bounds (cur_c := cur_c) hk inv hm1 hm26 hpos hu hgs_ub hgs_ratio_ub hdl_gt (hR0_eq ▸ hrho_le) hrad_le
      (by rw [← hcmid_is, ← hlo_def]; exact hlo_c) (by rw [← hcmid_is, ← hhi_def]; exact hcle)
    have hdiff_max := hiter.1
    have hdiff_fit := hiter.2.2.1
    have ht1_fit := hiter.2.2.2.1
    have hterm_fit := hiter.2.2.2.2.1
    have hrho_fit := hiter.2.2.2.2.2
    clear hiter
    obtain ⟨s2, r2, hpc2, hregs2, hmem2, ht1_2⟩ := enum_try_c_diff_t1 bl huB hcur64 hhi64 hcle hdiff_fit ht1_fit
      hpct hregst hUt hct hhit hcentt
    have ht1_ok : IsEqT1 s2 bl cur_c (fpCenter MU pos m cv (u + 1)) := ht1_2
    clear ht1_2 ht1_fit hdiff_fit
    have hmem2_sub : MemExcept st s2 (SubtreeMod bl (u + 1)) := hmem2.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)
    have hmem_s_s2 : MemExcept s s2 (SubtreeMod bl (u + 1)) := hmemt.trans hmem2_sub
    have hP2 : rdW s2 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
      rw [hmem_s_s2 _ (by simp only [OFF_POS, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (subtreeMod_disjoint_hdr bl (Or.inr (Or.inl rfl)))]; exact hP
    have hU2 : rdW s2 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (u + 1) := by
      rw [hmem2 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (slotMod_disjoint_bkz bl (by omega))]; exact hUt
    have hD2 : getS s2 (bl.lay.dAddr (pos + (u + 1))) FP_L_W = D (pos + (u + 1)) := by
      have hd := dAddr_bounds bl (r := pos + (u + 1)) (by omega)
      rw [MemExcept.getS_eq hmem_s_s2 (bl.lay.dAddr_ok (by omega)).lt_pow64
        (fun w hw => subtreeMod_disjoint_bBase_bkz bl (by omega) (by omega))]; exact hD_eq (pos + (u + 1)) (by omega)
    have hrho_next2 : getS s2 (bl.rhoAddr (u + 2)) FP_L_W = fpRho MU D pos m cv (u + 2) := by
      rw [MemExcept.getS_eq hmem_s_s2 (bl.rho_ok (u := u + 2) (by omega)).lt_pow64
        (subtreeMod_disjoint_gt bl (u := u + 1) (s_idx := u + 2) huB (by omega) (by omega)).2]; exact hrho
    have hR2 : getS s2 bl.rCurAddr FP_L_W = R_now := by
      rw [MemExcept.getS_eq hmem2 bl.rCur_ok.lt_pow64 (fun w _ => slotMod_disjoint_bkz bl (by unfold BkzLayout.rCurAddr; omega))]; exact hRt
    obtain ⟨s3, r3, hregs3, hmem3, hrho_u_3, hbr3⟩ := enum_try_c_term_rho bl hmB hu hpos
      (Int.ediv_nonneg (sq_nonneg _) (by positivity)) hDu_pos.le hterm_fit hrho_fit
      hpc2 hregs2 hP2 hU2 ht1_ok hD2 hrho_next2 hR2
    clear ht1_ok hterm_fit hrho_fit
    set cv' := updC cv (u + 1) hu cur_c
    have hrho_u_eq : fpRho MU D pos m cv (u + 2) +
        (((cur_c * (2 : Int) ^ FP_P - fpCenter MU pos m cv (u + 1)) ^ 2 / (2 : Int) ^ FP_P) * D (pos + (u + 1))) / (2 : Int) ^ FP_P =
        fpRho MU D pos m cv' (u + 1) := (fpRho_updC_eq hu cv cur_c).symm
    rw [hrho_u_eq] at hrho_u_3 hbr3
    clear hrho_u_eq
    have hmem3_sub : MemExcept s2 s3 (SubtreeMod bl (u + 1)) := hmem3.mono fun _ h => tryMod_subset_subtreeMod bl h
    have hmem_st_s3 : MemExcept st s3 (SubtreeMod bl (u + 1)) := hmem2_sub.trans hmem3_sub
    have hmem_s_s3 : MemExcept s s3 (SubtreeMod bl (u + 1)) := hmemt.trans hmem_st_s3
    have ⟨htry_f, htry_r, htry_bc, htry_c, htry_hi, htry_cent⟩ := tryMod_disjoint_state bl (u := u + 1)
    have hF3 : rdW s3 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_now := by
      rw [hmem3 _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) htry_f,
          hmem2 _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (slotMod_disjoint_bkz bl (by omega))]; exact hFt
    have hR3 : getS s3 bl.rCurAddr FP_L_W = R_now := by
      rw [MemExcept.getS_eq hmem3 bl.rCur_ok.lt_pow64 htry_r]; exact hR2
    have hbc3 : f_now = 1 → ∀ t : Fin m, rdW s3 (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_now t) := by
      intro h1 t; have htB : t.val < BKZ_BETA := by omega
      rw [hmem3 _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega) (htry_bc t.val htB),
          hmem2 _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega)
            (slotMod_disjoint_bkz bl (by unfold BkzLayout.bestCAddr; omega))]
      exact (hfn1 h1).2.2.2.2 t
    have hc3_u : rdW s3 (bl.cAddr (u + 1)) = BitVec.ofInt 64 cur_c := by
      rw [hmem3 _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega) (htry_c (u + 1) huB),
          hmem2 _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega)
            (slotMod_disjoint_bkz bl (by unfold BkzLayout.cAddr; omega))]
      exact hct
    have hhi3 : rdW s3 (bl.hiAddr (u + 1)) = BitVec.ofInt 64 hiU := by
      rw [hmem3 _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega) (htry_hi (u + 1) huB),
          hmem2 _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega)
            (slotMod_disjoint_bkz bl (by unfold BkzLayout.hiAddr; omega))]
      exact hhit
    have hcent3 : getS s3 (bl.centerAddr (u + 1)) FP_L_W = fpCenter MU pos m cv (u + 1) := by
      rw [MemExcept.getS_eq hmem3 (bl.center_ok huB).lt_pow64 htry_cent,
          MemExcept.getS_eq hmem2 (bl.center_ok huB).lt_pow64 (fun w _ => slotMod_disjoint_bkz bl (by unfold BkzLayout.centerAddr; omega))]
      exact hcentt
    have hsum_step := finset_icc_filter_step cur_c hiU hcle Pchild childCost
    have hrem_next : (hiU + 1 - (cur_c + 1)).toNat = rem_c := by
      have hpos_d : (0 : Int) ≤ hiU + 1 - (cur_c + 1) := by linarith
      have h1 : hiU + 1 - cur_c = (hiU + 1 - (cur_c + 1)) + 1 := by ring
      have h2 : (hiU + 1 - cur_c).toNat = (hiU + 1 - (cur_c + 1)).toNat + 1 := by
        rw [h1]; exact Int.toNat_add hpos_d (by decide)
      rw [h2] at hrem; exact Nat.succ.inj hrem
    rcases hbr3 with ⟨h0, _⟩ | ⟨_, hgt_R, hpc3, hU3⟩ | ⟨_, hle_R, hpc3, hU3⟩
    · exact absurd h0 (Nat.succ_ne_zero _)
    · -- Pruned: R_now < fpRho cv' (u + 1), jump to lbl_enum_next_c
      obtain ⟨s5, r5, hpc5, hregs5, hmem5, hc5⟩ := enum_next_c_step bl huB hpc3 hregs3 hU3 hc3_u
      have hmem5_sub : MemExcept s3 s5 (SubtreeMod bl (u + 1)) := hmem5.mono fun a ha => by
        subst ha; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u + 1, le_rfl, Or.inl rfl⟩)))))))
      have hmem_st_s5 : MemExcept st s5 (SubtreeMod bl (u + 1)) := hmem_st_s3.trans hmem5_sub
      have hU5 : rdW s5 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (u + 1) := by
        rw [hmem5 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (by unfold BkzLayout.cAddr OFF_C OFF_U; omega)]; exact hU3
      have hF5 : rdW s5 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_now := by
        rw [hmem5 _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (by unfold BkzLayout.cAddr OFF_C OFF_FOUND; omega)]; exact hF3
      have hR5 : getS s5 bl.rCurAddr FP_L_W = R_now := by
        rw [MemExcept.getS_eq hmem5 bl.rCur_ok.lt_pow64 (fun w _ => by simp only [BkzLayout.rCurAddr, BkzLayout.cAddr, OFF_R_CUR, OFF_C, BKZ_BETA] at huB ⊢; omega)]; exact hR3
      have hhi5 : rdW s5 (bl.hiAddr (u + 1)) = BitVec.ofInt 64 hiU := by
        rw [hmem5 _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega)
              (by simp only [BkzLayout.hiAddr, BkzLayout.cAddr, OFF_HI, OFF_C, BKZ_BETA] at huB ⊢; omega)]; exact hhi3
      have hcent5 : getS s5 (bl.centerAddr (u + 1)) FP_L_W = fpCenter MU pos m cv (u + 1) := by
        rw [MemExcept.getS_eq hmem5 (bl.center_ok huB).lt_pow64 (fun w _ => by simp only [BkzLayout.centerAddr, BkzLayout.cAddr, OFF_CENTER, OFF_C, BKZ_BETA] at huB ⊢; omega)]; exact hcent3
      have hbc5 : f_now = 1 → ∀ t : Fin m, rdW s5 (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_now t) := by
        intro h1 t; have htB : t.val < BKZ_BETA := by omega
        rw [hmem5 _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega)
              (by simp only [BkzLayout.bestCAddr, BkzLayout.cAddr, OFF_BEST_C, OFF_C, BKZ_BETA] at huB htB ⊢; omega)]
        exact hbc3 h1 t
      obtain ⟨sf, R_out, f_out, bc_out, rf, hpcf, hregsf, hmemf, hUf, hFf, hRf, hRo_nn, hRo_le, hfo01, hfo0, hfo1, hopt_rest⟩ :=
        ih_c (cur_c + 1) R_now f_now bc_now s5 (by linarith) (by linarith) hrem_next hRn_nn hRn_le
          hfn01 hfn0 (fun h => ⟨(hfn1 h).1, (hfn1 h).2.1, (hfn1 h).2.2.1, (hfn1 h).2.2.2.1, hbc5 h⟩)
          hpc5 hregs5 (hmemt.trans hmem_st_s5) hU5 hF5 hR5 hc5 hhi5 hcent5
      have hcy_le : 202000 + 204000 + 25 + (rem_c * 409000 + 25 + ∑ z ∈ (Finset.Icc (cur_c + 1) hiU).filter Pchild, childCost z) ≤
          (rem_c + 1) * 409000 + 25 + ∑ z ∈ (Finset.Icc cur_c hiU).filter Pchild, childCost z := by
        rw [hsum_step, Nat.add_mul, one_mul]; omega
      refine ⟨sf, R_out, f_out, bc_out,
        ((r2.thenDo r3).thenDo r5).thenDo rf |>.mono hcy_le hcy_le,
        hpcf, hregsf, hmem_st_s5.trans hmemf, hUf, hFf, hRf, hRo_nn, hRo_le, hfo01, hfo0, hfo1, ?_⟩
      intro cStar hcStar_ne hagree hlo_s hhi_s hlt_s hdl_s
      by_cases heqU : cStar ⟨u + 1, hu⟩ = cur_c
      · have hrho_eq : fpRho MU D pos m cStar (u + 1) = fpRho MU D pos m cv' (u + 1) :=
          fpRho_congr fun j hj => by
            unfold cv' updC
            by_cases hju : j.val = u + 1
            · rw [if_pos hju]; have : j = ⟨u + 1, hu⟩ := Fin.ext hju; rw [this, heqU]
            · rw [if_neg hju]; exact hagree j (by omega)
        have hanti := fpRho_antitone (MU := MU) (D := D) (pos := pos) (m := m) (c := cStar) (a := 0) (b := u + 1) (by omega) hD_nn
        linarith
      · exact hopt_rest cStar hcStar_ne hagree (by omega) hhi_s hlt_s hdl_s
    · -- Descend to level u via hchild!
      have hPcur : Pchild cur_c := hle_R.trans (hRn_le.trans hR_le)
      have hP3 : rdW s3 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
        rw [hmem_s_s3 _ (by simp only [OFF_POS, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (subtreeMod_disjoint_hdr bl (Or.inr (Or.inl rfl)))]; exact hP
      have hM3 : rdW s3 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
        rw [hmem_s_s3 _ (by simp only [OFF_M, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (subtreeMod_disjoint_hdr bl (Or.inr (Or.inr rfl)))]; exact hM
      have hc3_gt : ∀ t : Fin m, u < t.val → rdW s3 (bl.cAddr t.val) = BitVec.ofInt 64 (cv' t) := by
        intro t ht
        by_cases htu : t.val = u + 1
        · rw [htu, hc3_u]; simp [cv', updC, htu]
        · have htB : t.val < BKZ_BETA := by omega
          rw [hmem_s_s3 _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega)
                ((subtreeMod_disjoint_gt bl (u := u + 1) (s_idx := t.val) huB (by omega) (by omega)).1 htB).1,
              hc_eq t (by omega)]
          simp [cv', updC, htu]
      have hD3_all : ∀ r, r < k → getS s3 (bl.lay.dAddr r) FP_L_W = D r := fun r hr => by
        have hd := dAddr_bounds bl hr
        rw [MemExcept.getS_eq hmem_s_s3 (bl.lay.dAddr_ok hr).lt_pow64
          (fun w hw => subtreeMod_disjoint_bBase_bkz bl (by omega) (by omega))]; exact hD_eq r hr
      have hMU3_all : ∀ a b, a < k → b < a → getS s3 (bl.lay.muAddr a b) FP_L_MU = MU a b := fun a b ha hb => by
        have hlo_mu : bl.lay.bBase ≤ bl.lay.muAddr a b := by
          have h1 : bl.lay.bBase ≤ bl.lay.muBase := by
            unfold FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase; omega
          unfold FPLayout.muAddr; omega
        have hhi_mu : bl.lay.muAddr a b + 8 * FP_L_MU ≤ bl.bkzBase := by
          have htri : a * (a - 1) / 2 + b + 1 ≤ k * (k - 1) / 2 := by
            have hle : (a + 1) * a / 2 ≤ k * (k - 1) / 2 :=
              Nat.div_le_div_right (Nat.mul_le_mul ha (by omega))
            have hstep : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
              have h2 : a * (a - 1) + 2 * a = (a + 1) * a := by cases a <;> simp <;> ring
              omega
            omega
          have hmul : (a * (a - 1) / 2 + b) * (8 * FP_L_MU) + 8 * FP_L_MU ≤ k * (k - 1) / 2 * (8 * FP_L_MU) := by
            have h := Nat.mul_le_mul_right (8 * FP_L_MU) htri
            rw [Nat.add_mul, one_mul] at h; exact h
          unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muAddr FPLayout.muTriIdx; omega
        rw [MemExcept.getS_eq hmem_s_s3 (bl.lay.muAddr_ok ha hb).lt_pow64
          (fun w hw => subtreeMod_disjoint_bBase_bkz bl (by omega) (by omega))]; exact hMU_eq a b ha hb
      have hU3' : rdW s3 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u := by simpa using hU3
      obtain ⟨s4, R_a, f_a, bc_a, r4, hpc4, hregs4, hmem4, hU4, hF4, hR4, hRa_nn, hRa_le, hfa01, hfa0, hfa1, hopt_child⟩ :=
        hchild cv' R_now f_now bc_now s3
          (fun t ht => updC_diff_le hu hdl_gt hdiff_max t (by omega))
          hRn_nn (hRn_le.trans hR_le) hfn01 hfn0
          (fun h => ⟨(hfn1 h).1, (hfn1 h).2.1, (hfn1 h).2.2.1, (hfn1 h).2.2.2.1, hbc3 h⟩)
          hPcur hpc3 hregs3 hP3 hM3 hU3' hF3 hR3 hrho_u_3 hc3_gt hD3_all hMU3_all
      have hM4 : rdW s4 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
        rw [hmem4 _ (by simp only [OFF_M, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (subtreeMod_disjoint_hdr bl (Or.inr (Or.inr rfl)))]; exact hM3
      obtain ⟨s4b, r4b, hpc4b, hregs4b, hmem4b, hU4b⟩ :=
        enum_backtrack_lt_step bl hmB hu hpc4 hregs4 hU4 hM4
      have hdisj_u1 := (subtreeMod_disjoint_gt bl (u := u) (s_idx := u + 1) (by omega) (by omega) (by omega)).1 huB
      have hc4b : rdW s4b (bl.cAddr (u + 1)) = BitVec.ofInt 64 cur_c := by
        rw [hmem4b _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega)
              (by unfold BkzLayout.cAddr OFF_C OFF_U; omega),
            hmem4 _ (by simp only [BkzLayout.cAddr, OFF_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega) hdisj_u1.1]
        exact hc3_u
      obtain ⟨s5, r5, hpc5, hregs5, hmem5, hc5⟩ := enum_next_c_step bl huB hpc4b hregs4b hU4b hc4b
      have hmem4_sub : MemExcept s3 s4 (SubtreeMod bl (u + 1)) := hmem4.mono fun _ h => subtreeMod_mono bl (by omega) h
      have hmem4b_sub : MemExcept s4 s4b (SubtreeMod bl (u + 1)) := hmem4b.mono fun a ha => by
        subst ha; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hmem5_sub : MemExcept s4b s5 (SubtreeMod bl (u + 1)) := hmem5.mono fun a ha => by
        subst ha; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u + 1, le_rfl, Or.inl rfl⟩)))))))
      have hmem_st_s5 : MemExcept st s5 (SubtreeMod bl (u + 1)) :=
        hmem_st_s3.trans (hmem4_sub.trans (hmem4b_sub.trans hmem5_sub))
      have hU5 : rdW s5 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (u + 1) := by
        rw [hmem5 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (by unfold BkzLayout.cAddr OFF_C OFF_U; omega)]; exact hU4b
      have hF5 : rdW s5 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_a := by
        rw [hmem5 _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (by unfold BkzLayout.cAddr OFF_C OFF_FOUND; omega),
            hmem4b _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (by unfold OFF_FOUND OFF_U; omega)]; exact hF4
      have hR5 : getS s5 bl.rCurAddr FP_L_W = R_a := by
        rw [MemExcept.getS_eq hmem5 bl.rCur_ok.lt_pow64 (fun w _ => by simp only [BkzLayout.rCurAddr, BkzLayout.cAddr, OFF_R_CUR, OFF_C, BKZ_BETA] at huB ⊢; omega),
            MemExcept.getS_eq hmem4b bl.rCur_ok.lt_pow64 (fun w _ => by unfold BkzLayout.rCurAddr OFF_R_CUR OFF_U; omega)]; exact hR4
      have hhi5 : rdW s5 (bl.hiAddr (u + 1)) = BitVec.ofInt 64 hiU := by
        rw [hmem5 _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega)
              (by simp only [BkzLayout.hiAddr, BkzLayout.cAddr, OFF_HI, OFF_C, BKZ_BETA] at huB ⊢; omega),
            hmem4b _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega)
              (by unfold BkzLayout.hiAddr OFF_HI OFF_U; omega),
            hmem4 _ (by simp only [BkzLayout.hiAddr, OFF_HI, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega) hdisj_u1.2.2.1]; exact hhi3
      have hcent5 : getS s5 (bl.centerAddr (u + 1)) FP_L_W = fpCenter MU pos m cv (u + 1) := by
        rw [MemExcept.getS_eq hmem5 (bl.center_ok huB).lt_pow64 (fun w _ => by simp only [BkzLayout.centerAddr, BkzLayout.cAddr, OFF_CENTER, OFF_C, BKZ_BETA] at huB ⊢; omega),
            MemExcept.getS_eq hmem4b (bl.center_ok huB).lt_pow64 (fun w _ => by unfold BkzLayout.centerAddr OFF_CENTER OFF_U; omega),
            MemExcept.getS_eq hmem4 (bl.center_ok huB).lt_pow64 hdisj_u1.2.2.2]; exact hcent3
      have hbc5 : f_a = 1 → ∀ t : Fin m, rdW s5 (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_a t) := by
        intro h1 t; have htB : t.val < BKZ_BETA := by omega
        rw [hmem5 _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega)
              (by simp only [BkzLayout.bestCAddr, BkzLayout.cAddr, OFF_BEST_C, OFF_C, BKZ_BETA] at huB htB ⊢; omega),
            hmem4b _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega)
              (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_U; omega)]
        exact (hfa1 h1).2.2.2.2 t
      obtain ⟨sf, R_out, f_out, bc_out, rf, hpcf, hregsf, hmemf, hUf, hFf, hRf, hRo_nn, hRo_le, hfo01, hfo0, hfo1, hopt_rest⟩ :=
        ih_c (cur_c + 1) R_a f_a bc_a s5 (by linarith) (by linarith) hrem_next hRa_nn (hRa_le.trans hRn_le)
          hfa01 hfa0 (fun h => ⟨(hfa1 h).1, (hfa1 h).2.1, (hfa1 h).2.2.1, (hfa1 h).2.2.2.1, hbc5 h⟩)
          hpc5 hregs5 (hmemt.trans hmem_st_s5) hU5 hF5 hR5 hc5 hhi5 hcent5
      have hcy_le : 202000 + 204000 + childCost cur_c + 25 + 25 +
          (rem_c * 409000 + 25 + ∑ z ∈ (Finset.Icc (cur_c + 1) hiU).filter Pchild, childCost z) ≤
          (rem_c + 1) * 409000 + 25 + ∑ z ∈ (Finset.Icc cur_c hiU).filter Pchild, childCost z := by
        rw [hsum_step, if_pos hPcur, Nat.add_mul, one_mul]; omega
      refine ⟨sf, R_out, f_out, bc_out,
        ((((r2.thenDo r3).thenDo r4).thenDo r4b).thenDo r5).thenDo rf |>.mono hcy_le hcy_le,
        hpcf, hregsf, hmem_st_s5.trans hmemf, hUf, hFf, hRf, hRo_nn, hRo_le.trans hRa_le, hfo01, hfo0, hfo1, ?_⟩
      intro cStar hcStar_ne hagree hlo_s hhi_s hlt_s hdl_s
      by_cases heqU : cStar ⟨u + 1, hu⟩ = cur_c
      · have hagree_u : ∀ t : Fin m, u < t.val → cStar t = cv' t := by
          intro t ht; unfold cv' updC
          by_cases htu : t.val = u + 1
          · rw [if_pos htu]; have : t = ⟨u + 1, hu⟩ := Fin.ext htu; rw [this, heqU]
          · rw [if_neg htu]; exact hagree t (by omega)
        exact hRo_le.trans (hopt_child cStar hcStar_ne hagree_u hlt_s hdl_s)
      · exact hopt_rest cStar hcStar_ne hagree (by omega) hhi_s hlt_s hdl_s

private theorem enum_subtree {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 1024) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m : Nat} (hm1 : 1 ≤ m) (hm26 : m ≤ 36) (hpos : pos + m ≤ k)
    (hgs_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116 * gsSqQ B pos (by omega)) :
    ∀ (u : Nat) (hu : u < m) (cv : Fin m → Int)
      (R_in : Int) (f_in : Nat) (bc_in : Fin m → Int) (s : State),
      let R0 := (999 * D pos) / 1000
      (∀ t : Fin m, u < t.val →
        |(cv t : ℚ) - (fpCenter MU pos m cv t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) →
      0 ≤ R_in → R_in ≤ R0 →
      (f_in = 0 ∨ f_in = 1) →
      (f_in = 0 → R_in = R0) →
      (f_in = 1 → bc_in ≠ 0 ∧ R_in < R0 ∧ R_in = fpRho MU D pos m bc_in 0 ∧
        (∀ t : Fin m, |(bc_in t : ℚ) - (fpCenter MU pos m bc_in t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
        (∀ t : Fin m, rdW s (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_in t))) →
      fpRho MU D pos m cv (u + 1) ≤ R0 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_enter) →
      FPRegs bl.lay s →
      rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m →
      rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u →
      rdW s (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_in →
      getS s bl.rCurAddr FP_L_W = R_in →
      getS s (bl.rhoAddr (u + 1)) FP_L_W = fpRho MU D pos m cv (u + 1) →
      (∀ t : Fin m, u < t.val → rdW s (bl.cAddr t.val) = BitVec.ofInt 64 (cv t)) →
      (∀ r, r < k → getS s (bl.lay.dAddr r) FP_L_W = D r) →
      (∀ a b, a < k → b < a → getS s (bl.lay.muAddr a b) FP_L_MU = MU a b) →
      ∃ (sf : State) (R_out : Int) (f_out : Nat) (bc_out : Fin m → Int),
        GuardedRunsLe regions s sf
          (enumSubtreeCost MU D pos m R0 u hu cv)
          (enumSubtreeCost MU D pos m R0 u hu cv) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_enum_backtrack) ∧
        FPRegs bl.lay sf ∧
        MemExcept s sf (SubtreeMod bl u) ∧
        rdW sf (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u ∧
        rdW sf (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_out ∧
        getS sf bl.rCurAddr FP_L_W = R_out ∧
        0 ≤ R_out ∧ R_out ≤ R_in ∧
        (f_out = 0 ∨ f_out = 1) ∧
        (f_out = 0 → R_out = R0) ∧
        (f_out = 1 → bc_out ≠ 0 ∧ R_out < R0 ∧ R_out = fpRho MU D pos m bc_out 0 ∧
          (∀ t : Fin m, |(bc_out t : ℚ) - (fpCenter MU pos m bc_out t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
          (∀ t : Fin m, rdW sf (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_out t))) ∧
        (∀ cStar : Fin m → Int, cStar ≠ 0 →
          (∀ t : Fin m, u < t.val → cStar t = cv t) →
          fpRho MU D pos m cStar 0 < R0 →
          (∀ t : Fin m, |(cStar t : ℚ) - (fpCenter MU pos m cStar t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) →
          R_out ≤ fpRho MU D pos m cStar 0) := by
  have hmB : m ≤ BKZ_BETA := hm26
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hD_nn : ∀ t : Fin m, 0 ≤ D (pos + t.val) := fun t => (fp_D_pos_576 hk inv (by omega)).2.2.le
  intro u
  induction u with
  | zero =>
    intro hu cv R_in f_in bc_in s R0 hdl_gt hR_nn hR_le hf01 hf0 hf1 hrho_le hpc hregs hP hM hU hF hR hrho hc_eq hD_eq hMU_eq
    have huB : 0 < BKZ_BETA := by decide
    obtain ⟨hcv20, hMU2, hcmid20⟩ := enum_suffix_bounds hk inv hm1 hm26 hpos hu hgs_ratio_ub hdl_gt
    have hDu_pos : 0 < D (pos + 0) := (fp_D_pos_576 hk inv (by omega)).2.2
    have hrho_nn : 0 ≤ fpRho MU D pos m cv 1 := fpRho_nonneg_of_D hD_nn cv 1
    have hrem_fit : FitsW (R_in - fpRho MU D pos m cv 1) :=
      fitsW_sub_of_le_R0 hk inv (by omega) (hgs_ub pos (by omega)) hR_nn hR_le hrho_nn hrho_le
    obtain ⟨s1, r1, hregs1, hmem1, hcent1, hent1⟩ := enum_enter_step bl hmB hu hpos
      (fun t ht => lt_trans (hcv20 t ht) (by decide)) hMU2 hDu_pos hrem_fit
      (fun hle => fp_qrem_lt_radMax_sq hk inv hpos hm26 hu (Int.sub_nonneg.mpr hle) (by linarith))
      hpc hregs hP hM hU hR hrho (hD_eq (pos + 0) (by omega))
      hc_eq (fun t ht => hMU_eq (pos + t.val) (pos + 0) (by omega) (by omega))
    clear hMU2 hrem_fit
    have hmem1_sub : MemExcept s s1 (SubtreeMod bl 0) := hmem1.mono fun _ h => enterMod_subset_subtreeMod bl h
    have ⟨hent_f, hent_r, hent_bc⟩ := enterMod_disjoint_state bl huB
    have hU1 : rdW s1 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 0 := by
      rw [hmem1 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (enterMod_disjoint_u bl)]; exact hU
    have hF1 : rdW s1 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_in := by
      rw [hmem1 _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) hent_f]; exact hF
    have hR1 : getS s1 bl.rCurAddr FP_L_W = R_in := by
      rw [MemExcept.getS_eq hmem1 bl.rCur_ok.lt_pow64 hent_r]; exact hR
    have hbest1 : f_in = 1 → ∀ t : Fin m, rdW s1 (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_in t) := by
      intro hf1' t; have htB : t.val < BKZ_BETA := by omega
      rw [hmem1 _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega) (hent_bc t.val htB)]
      exact (hf1 hf1').2.2.2.2 t
    rcases hent1 with ⟨hR_lt_rho, hpc1⟩ | ⟨rad, hrho_le_R, hrad1, hrad_le, hq_rad, hpc1, hlo1, hhi1, hc1⟩
    · refine ⟨s1, R_in, f_in, bc_in,
        r1.mono (by unfold enumSubtreeCost enumNodeCy; omega) (by unfold enumSubtreeCost enumNodeCy; omega),
        hpc1, hregs1, hmem1_sub, hU1, hF1, hR1, hR_nn, le_rfl, hf01, hf0,
        fun h => ⟨(hf1 h).1, (hf1 h).2.1, (hf1 h).2.2.1, (hf1 h).2.2.2.1, hbest1 h⟩, ?_⟩
      intro cStar _ hagree _ _
      have h1 : fpRho MU D pos m cv 1 = fpRho MU D pos m cStar 1 := fpRho_congr fun j hj => (hagree j (by omega)).symm
      have h2 := fpRho_antitone (MU := MU) (D := D) (pos := pos) (m := m) (c := cStar) (a := 0) (b := 1) (by omega) hD_nn
      linarith
    · obtain ⟨cmid, hcmid_is⟩ : ∃ x : Int, IsMid MU pos m 0 cv x := ⟨_, rfl⟩
      have hcmid20' : |cmid| < 2 ^ 28 := by rw [hcmid_is]; exact hcmid20
      clear hcmid20
      rw [← hcmid_is] at hlo1 hhi1 hc1
      set lo0 := cmid - rad
      set hi0 := cmid + rad + 1
      have hrad46 : rad ≤ 207 := hrad_le.trans (radMax_le_46 0)
      have hhi64 : -(2 ^ 63 : Int) ≤ hi0 ∧ hi0 < 2 ^ 63 := by
        rw [abs_lt] at hcmid20'
        have hradI : (rad : Int) ≤ 207 := by exact_mod_cast hrad46
        exact ⟨by dsimp [hi0]; linarith, by dsimp [hi0]; linarith⟩
      have hrem0_le : (hi0 + 1 - lo0).toNat = 2 * rad + 2 := by
        have h1 : hi0 + 1 - lo0 = ((2 * rad + 2 : Nat) : Int) := by dsimp [lo0, hi0]; push_cast; ring
        rw [h1]; exact Int.toNat_natCast _
      obtain ⟨sf, R_out, f_out, bc_out, rloop, hpcf, hregsf, hmemf, hUf, hFf, hRf, hRo_nn, hRo_le, hfo01, hfo0, hfo1, hopt_lo⟩ :=
        enum_loop_zero bl hk inv hm1 hm26 hpos hu hgs_ub hgs_ratio_ub
          rfl hcmid_is rfl rfl hcmid20' hrad46 hrad_le hhi64 hD_nn hDu_pos hcv20 hdl_gt hR_le hrho_le
          hP hM hrho hc_eq hD_eq
          (2 * rad + 2) lo0 R_in f_in bc_in s1 le_rfl (by dsimp [lo0, hi0]; linarith) hrem0_le
          hR_nn le_rfl hf01 hf0 (fun h => ⟨(hf1 h).1, (hf1 h).2.1, (hf1 h).2.2.1, (hf1 h).2.2.2.1, hbest1 h⟩)
          hpc1 hregs1 hmem1_sub hU1 hF1 hR1 hc1 hhi1 hcent1
      have hcy : (23350000 + (35 - 0) * 204000) + ((2 * rad + 2) * 409000 + 25) ≤ enumSubtreeCost MU D pos m R0 0 hu cv := by
        unfold enumSubtreeCost enumNodeCy
        have : rad ≤ radMax 0 := hrad_le
        omega
      refine ⟨sf, R_out, f_out, bc_out, (r1.thenDo rloop).mono hcy hcy,
        hpcf, hregsf, hmem1_sub.trans hmemf, hUf, hFf, hRf, hRo_nn, hRo_le, hfo01, hfo0, hfo1, ?_⟩
      intro cStar hcStar_ne hagree hlt_R0 hdl_s
      by_cases hle_Rin : R_in ≤ fpRho MU D pos m cStar 0
      · exact hRo_le.trans hle_Rin
      · have hlt_Rin : fpRho MU D pos m cStar 0 < R_in := not_le.mp hle_Rin
        have hrho1_eq : fpRho MU D pos m cStar 1 = fpRho MU D pos m cv 1 :=
          fpRho_congr fun j hj => hagree j (by omega)
        have hcent0_eq : fpCenter MU pos m cStar 0 = fpCenter MU pos m cv 0 :=
          fpCenter_congr fun j hj => hagree j (by omega)
        have hterm_le : fpTerm MU D pos m cStar 0 hu ≤ R_in - fpRho MU D pos m cv 1 := by
          have hstep := fpRho_step MU D pos m cStar hu
          linarith
        have hq_int : (R_in - fpRho MU D pos m cv 1) / D (pos + 0) < (rad : Int) ^ 2 := by
          have hnn : 0 ≤ (R_in - fpRho MU D pos m cv 1) / D (pos + 0) :=
            Int.ediv_nonneg (Int.sub_nonneg.mpr hrho_le_R) hDu_pos.le
          have hcast : ((((R_in - fpRho MU D pos m cv 1) / D (pos + 0)).toNat : Nat) : Int) < ((rad ^ 2 : Nat) : Int) := by
            exact_mod_cast hq_rad
          rw [Int.toNat_of_nonneg hnn] at hcast
          push_cast at hcast; exact hcast
        have hint := fp_pruning_interval hu cStar hDu_pos (Int.sub_nonneg.mpr hrho_le_R) (by omega) hq_int hterm_le
        rw [hcent0_eq, ← hcmid_is] at hint
        exact hopt_lo cStar hcStar_ne hagree hint.1 hint.2 hlt_R0 hdl_s
  | succ u ih =>
    intro hu cv R_in f_in bc_in s R0 hdl_gt hR_nn hR_le hf01 hf0 hf1 hrho_le hpc hregs hP hM hU hF hR hrho hc_eq hD_eq hMU_eq
    have huB : u + 1 < BKZ_BETA := by omega
    obtain ⟨hcv20, hMU2, hcmid20⟩ := enum_suffix_bounds hk inv hm1 hm26 hpos hu hgs_ratio_ub hdl_gt
    have hDu_pos : 0 < D (pos + (u + 1)) := (fp_D_pos_576 hk inv (by omega)).2.2
    have hrho_nn : 0 ≤ fpRho MU D pos m cv (u + 2) := fpRho_nonneg_of_D hD_nn cv (u + 2)
    have hrem_fit : FitsW (R_in - fpRho MU D pos m cv (u + 2)) :=
      fitsW_sub_of_le_R0 hk inv (by omega) (hgs_ub pos (by omega)) hR_nn hR_le hrho_nn hrho_le
    obtain ⟨s1, r1, hregs1, hmem1, hcent1, hent1⟩ := enum_enter_step bl hmB hu hpos
      (fun t ht => lt_trans (hcv20 t ht) (by decide)) hMU2 hDu_pos hrem_fit
      (fun hle => fp_qrem_lt_radMax_sq hk inv hpos hm26 hu (Int.sub_nonneg.mpr hle) (by linarith))
      hpc hregs hP hM hU hR hrho (hD_eq (pos + (u + 1)) (by omega))
      hc_eq (fun t ht => hMU_eq (pos + t.val) (pos + (u + 1)) (by omega) (by omega))
    clear hMU2 hrem_fit
    have hmem1_sub : MemExcept s s1 (SubtreeMod bl (u + 1)) := hmem1.mono fun _ h => enterMod_subset_subtreeMod bl h
    have ⟨hent_f, hent_r, hent_bc⟩ := enterMod_disjoint_state bl huB
    have hU1 : rdW s1 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (u + 1) := by
      rw [hmem1 _ (by simp only [OFF_U, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) (enterMod_disjoint_u bl)]; exact hU
    have hF1 : rdW s1 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 f_in := by
      rw [hmem1 _ (by simp only [OFF_FOUND, BKZ_EXTRA_WORDS] at hbkz_lt ⊢; omega) hent_f]; exact hF
    have hR1 : getS s1 bl.rCurAddr FP_L_W = R_in := by
      rw [MemExcept.getS_eq hmem1 bl.rCur_ok.lt_pow64 hent_r]; exact hR
    have hbest1 : f_in = 1 → ∀ t : Fin m, rdW s1 (bl.bestCAddr t.val) = BitVec.ofInt 64 (bc_in t) := by
      intro hf1' t; have htB : t.val < BKZ_BETA := by omega
      rw [hmem1 _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt htB ⊢; omega) (hent_bc t.val htB)]
      exact (hf1 hf1').2.2.2.2 t
    rcases hent1 with ⟨hR_lt_rho, hpc1⟩ | ⟨rad, hrho_le_R, hrad1, hrad_le, hq_rad, hpc1, hlo1, hhi1, hc1⟩
    · refine ⟨s1, R_in, f_in, bc_in,
        r1.mono (by dsimp only [enumSubtreeCost]; unfold enumNodeCy; omega)
                (by dsimp only [enumSubtreeCost]; unfold enumNodeCy; omega),
        hpc1, hregs1, hmem1_sub, hU1, hF1, hR1, hR_nn, le_rfl, hf01, hf0,
        fun h => ⟨(hf1 h).1, (hf1 h).2.1, (hf1 h).2.2.1, (hf1 h).2.2.2.1, hbest1 h⟩, ?_⟩
      intro cStar _ hagree _ _
      have h1 : fpRho MU D pos m cv (u + 2) = fpRho MU D pos m cStar (u + 2) := fpRho_congr fun j hj => (hagree j (by omega)).symm
      have h2 := fpRho_antitone (MU := MU) (D := D) (pos := pos) (m := m) (c := cStar) (a := 0) (b := u + 2) (by omega) hD_nn
      linarith
    · obtain ⟨cmid, hcmid_is⟩ : ∃ x : Int, IsMid MU pos m (u + 1) cv x :=
        ⟨fpCenter MU pos m cv (u + 1) / (2 : Int) ^ FP_P, rfl⟩
      have hcmid20' : |cmid| < 2 ^ 28 := by rw [hcmid_is]; exact hcmid20
      clear hcmid20
      rw [← hcmid_is] at hlo1 hhi1 hc1
      set loU := cmid - rad
      set hiU := cmid + rad + 1
      have hrad46 : rad ≤ 207 := hrad_le.trans (radMax_le_46 (u + 1))
      have hhi64 : -(2 ^ 63 : Int) ≤ hiU ∧ hiU < 2 ^ 63 := by
        rw [abs_lt] at hcmid20'
        have hradI : (rad : Int) ≤ 207 := by exact_mod_cast hrad46
        exact ⟨by dsimp [hiU]; linarith, by dsimp [hiU]; linarith⟩
      let Pchild : Int → Prop := fun z => fpRho MU D pos m (updC cv (u + 1) hu z) (u + 1) ≤ R0
      let childCost : Int → Nat := fun z => enumSubtreeCost MU D pos m R0 u (by omega) (updC cv (u + 1) hu z)
      have hrem0_le : (hiU + 1 - loU).toNat = 2 * rad + 2 := by
        have h1 : hiU + 1 - loU = ((2 * rad + 2 : Nat) : Int) := by dsimp [loU, hiU]; push_cast; ring
        rw [h1]; exact Int.toNat_natCast _
      obtain ⟨sf, R_out, f_out, bc_out, rloop, hpcf, hregsf, hmemf, hUf, hFf, hRf, hRo_nn, hRo_le, hfo01, hfo0, hfo1, hopt_lo⟩ :=
        enum_loop_succ bl hk inv hm1 hm26 hpos hu hgs_ub hgs_ratio_ub
          rfl hcmid_is rfl rfl hcmid20' hrad46 hrad_le hhi64 hD_nn hDu_pos hdl_gt hR_le hrho_le
          hP hM hrho hc_eq hD_eq hMU_eq
          (fun cv' Rc fc bcc sc => ih (by omega) cv' Rc fc bcc sc)
          (2 * rad + 2) loU R_in f_in bc_in s1 le_rfl (by dsimp [loU, hiU]; linarith) hrem0_le
          hR_nn le_rfl hf01 hf0 (fun h => ⟨(hf1 h).1, (hf1 h).2.1, (hf1 h).2.2.1, (hf1 h).2.2.2.1, hbest1 h⟩)
          hpc1 hregs1 hmem1_sub hU1 hF1 hR1 hc1 hhi1 hcent1
      have hsub_box : (Finset.Icc loU hiU).filter Pchild ⊆ enumCoordBox.filter Pchild := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_Icc] at hz ⊢
        exact ⟨(enum_iter_bounds hk inv hm1 hm26 hpos hu hgs_ub hgs_ratio_ub hdl_gt hrho_le hrad_le
          (by rw [← hcmid_is]; exact hz.1.1) (by rw [← hcmid_is]; exact hz.1.2)).2.1, hz.2⟩
      have hsum_le : ∑ z ∈ (Finset.Icc loU hiU).filter Pchild, childCost z ≤
          ∑ z ∈ enumCoordBox.filter Pchild, childCost z :=
        Finset.sum_le_sum_of_subset hsub_box
      have hcy : (23350000 + (35 - (u + 1)) * 204000) +
          ((2 * rad + 2) * 409000 + 25 + ∑ z ∈ (Finset.Icc loU hiU).filter Pchild, childCost z) ≤
          enumSubtreeCost MU D pos m R0 (u + 1) hu cv := by
        dsimp only [enumSubtreeCost, childCost, Pchild] at hsum_le ⊢
        unfold enumNodeCy
        have : rad ≤ radMax (u + 1) := hrad_le
        omega
      refine ⟨sf, R_out, f_out, bc_out, (r1.thenDo rloop).mono hcy hcy,
        hpcf, hregsf, hmem1_sub.trans hmemf, hUf, hFf, hRf, hRo_nn, hRo_le, hfo01, hfo0, hfo1, ?_⟩
      intro cStar hcStar_ne hagree hlt_R0 hdl_s
      by_cases hle_Rin : R_in ≤ fpRho MU D pos m cStar 0
      · exact hRo_le.trans hle_Rin
      · have hlt_Rin : fpRho MU D pos m cStar 0 < R_in := not_le.mp hle_Rin
        have hrho_next_eq : fpRho MU D pos m cStar (u + 2) = fpRho MU D pos m cv (u + 2) :=
          fpRho_congr fun j hj => hagree j (by omega)
        have hcent_eq : fpCenter MU pos m cStar (u + 1) = fpCenter MU pos m cv (u + 1) :=
          fpCenter_congr fun j hj => hagree j (by omega)
        have hterm_le : fpTerm MU D pos m cStar (u + 1) hu ≤ R_in - fpRho MU D pos m cv (u + 2) := by
          have hstep := fpRho_step MU D pos m cStar hu
          have hanti := fpRho_antitone (MU := MU) (D := D) (pos := pos) (m := m) (c := cStar) (a := 0) (b := u + 1) (by omega) hD_nn
          linarith
        have hq_int : (R_in - fpRho MU D pos m cv (u + 2)) / D (pos + (u + 1)) < (rad : Int) ^ 2 := by
          have hnn : 0 ≤ (R_in - fpRho MU D pos m cv (u + 2)) / D (pos + (u + 1)) :=
            Int.ediv_nonneg (Int.sub_nonneg.mpr hrho_le_R) hDu_pos.le
          have hcast : ((((R_in - fpRho MU D pos m cv (u + 2)) / D (pos + (u + 1))).toNat : Nat) : Int) < ((rad ^ 2 : Nat) : Int) := by
            exact_mod_cast hq_rad
          rw [Int.toNat_of_nonneg hnn] at hcast
          push_cast at hcast; exact hcast
        have hint := fp_pruning_interval hu cStar hDu_pos (Int.sub_nonneg.mpr hrho_le_R) (by omega) hq_int hterm_le
        rw [hcent_eq, ← hcmid_is] at hint
        exact hopt_lo cStar hcStar_ne hagree hint.1 hint.2 hlt_R0 hdl_s

-- =====================================================================
-- 12. `run_fpbkz_enum` (`1452..1766`): Full Certified Enumeration Entrypoint
-- =====================================================================

private theorem enum_setup_999 {Dpos : Int} (hpos : 0 < Dpos) (hlt : Dpos < (2 : Int) ^ (FP_P + 1118)) :
    Dpos.toNat * 999 < 2 ^ (64 * FP_L_W) ∧
    (Dpos.toNat * 999) / 1000 < 2 ^ (64 * FP_L_W - 1) ∧
    (((Dpos.toNat * 999) / 1000 : Nat) : Int) = (999 * Dpos) / 1000 := by
  have h1 : Dpos.toNat < 2 ^ (FP_P + 1118) := by
    have : (Dpos.toNat : Int) < ((2 ^ (FP_P + 1118) : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hpos.le]; push_cast; exact hlt
    exact_mod_cast this
  have h2 : Dpos.toNat * 999 < 2 ^ (FP_P + 1128) := by
    have h999 : 999 < 2 ^ 10 := by decide
    have hpow : 2 ^ (FP_P + 1118) * 2 ^ 10 = 2 ^ (FP_P + 1128) := by rw [← pow_add]
    calc Dpos.toNat * 999 < 2 ^ (FP_P + 1118) * 2 ^ 10 := Nat.mul_lt_mul'' h1 h999
      _ = 2 ^ (FP_P + 1128) := hpow
  have hpow1 : 2 ^ (FP_P + 1128) ≤ 2 ^ (64 * FP_L_W - 1) :=
    Nat.pow_le_pow_right (by decide) (by unfold FP_P FP_L_W; decide)
  have hpow2 : 2 ^ (64 * FP_L_W - 1) ≤ 2 ^ (64 * FP_L_W) :=
    Nat.pow_le_pow_right (by decide) (by unfold FP_L_W; decide)
  have hq_lt : (Dpos.toNat * 999) / 1000 < 2 ^ (64 * FP_L_W - 1) :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le h2 hpow1)
  have heq : (((Dpos.toNat * 999) / 1000 : Nat) : Int) = (999 * Dpos) / 1000 := by
    have hD : Dpos = (Dpos.toNat : Int) := (Int.toNat_of_nonneg hpos.le).symm
    conv_rhs => rw [hD, Int.mul_comm]
    rfl
  exact ⟨lt_of_lt_of_le h2 (le_trans hpow1 hpow2), hq_lt, heq⟩

/-- Full certified `fpbkz_enum(a0 = pos, a1 = m)` (`1452..1766`). -/
theorem run_fpbkz_enum {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 1024) (inv : FPCholeskyInv B MU D k FP_P (339 / 250))
    {pos m ret : Nat} (hm2 : 2 ≤ m) (hm26 : m ≤ 36) (hstop : pos + m ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hgs_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 1116 * gsSqQ B pos (by omega))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fpbkz_enum))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pos)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hregs : FPRegs bl.lay s)
    (hD_eq : ∀ r, r < k → getS s (bl.lay.dAddr r) FP_L_W = D r)
    (hMU_eq : ∀ a b, a < k → b < a → getS s (bl.lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ (sf : State) (found : Nat) (best_c : Fin m → Int),
      GuardedRunsLe regions s sf 6290000000000000000000000000000000000000000000000 6290000000000000000000000000000000000000000000000 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (EnumMod bl) ∧
      sf.getReg .x10 = BitVec.ofNat 64 found ∧
      rdW sf (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos ∧
      rdW sf (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m ∧
      (found = 0 ∨ found = 1) ∧
      (found = 1 →
        (∃ u : Fin m, best_c u ≠ 0) ∧
        (∀ u : Fin m, (best_c u).natAbs < 2 ^ 28) ∧
        (∑ u : Fin m, (best_c u).natAbs < 2 ^ 30) ∧
        (∀ u : Fin m, rdW sf (bl.bestCAddr u.val) = BitVec.ofInt 64 (best_c u)) ∧
        (projSqNormQ B pos m hstop best_c : ℝ) ≤
          (1005 / 1000 : ℝ) * blichConst m *
            (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) ∧
      (found = 0 →
        (gsSqQ B pos (by omega) : ℝ) ≤
          (1005 / 1000 : ℝ) * blichConst m *
            (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
  have hk1 := bl.lay.hk1
  have hbkz_lt := bl.hbkz_lt
  have hbkz : bl.bkzBase = bl.lay.sbEnd := rfl
  have hmB : m ≤ BKZ_BETA := hm26
  have hra_w := bl.hdr_word_ok (w := 1) (by decide)
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  have hf_w := bl.hdr_word_ok (w := 5) (by decide)
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hslot0_ok : BufOk regions (bl.lay.slot 0) FP_L_W true := by simpa using bl.lay.slot_ok (idx := 0) (w := 1) (by decide)
  have hslot1_ok : BufOk regions (bl.lay.slot 1) FP_L_W true := by simpa using bl.lay.slot_ok (idx := 1) (w := 1) (by decide)
  have hslot1_1_ok : BufOk regions (bl.lay.slot 1) 1 true := hslot1_ok.sub (off := 0) (n := 1) (by decide)
  have hslot2_ok : BufOk regions (bl.lay.slot 2) 2 true :=
    (bl.lay.slot_ok (idx := 2) (w := 1) (by decide)).sub (off := 0) (n := 2) (by decide)
  have hrhom_ok : BufOk regions (bl.rhoAddr m) FP_L_W true := bl.rho_ok hmB
  have hDpos_ok := bl.lay.dAddr_ok (j := pos) (by omega)
  -- 1452..1456: save ra, pos, m; found := 0
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1452)
    (by omega) hpc dec_1452
    (pc_jal_bwd (idx := 1452) (off := 2097124) (target := 1445) (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_get_bkz_base_e hr1 hregs
  have hx28_1' : s1.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_1]; rfl
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1453) (addr := bl.bkzBase + OFF_RA_SUB) (by omega) hpc1 dec_1453
    (by rw [hx28_1', show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hra_w.1 hra_w.2.1 hra_w.2.2
  have hregs2 : FPRegs bl.lay s2 := FPRegs.of_sregs (fun r _ => hr2 r) hregs1
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
    (idx := 1454) (addr := bl.bkzBase + OFF_POS) (by omega) hpc2 dec_1454
    (by rw [(hr2 .x28).trans hx28_1', show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hpos_w.1 hpos_w.2.1 hpos_w.2.2
  have hregs3 : FPRegs bl.lay s3 := FPRegs.of_sregs (fun r _ => hr3 r) hregs2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
    (idx := 1455) (addr := bl.bkzBase + OFF_M) (by omega) hpc3 dec_1455
    (by rw [(hr3 .x28).trans ((hr2 .x28).trans hx28_1'), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.1 hm_w.2.1 hm_w.2.2
  have hregs4 : FPRegs bl.lay s4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4)
    (idx := 1456) (addr := bl.bkzBase + OFF_FOUND) (by omega) hpc4 dec_1456
    (by rw [(hr4 .x28).trans ((hr3 .x28).trans ((hr2 .x28).trans hx28_1')), show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hf_w.1 hf_w.2.1 hf_w.2.2
  have hregs5 : FPRegs bl.lay s5 := FPRegs.of_sregs (fun r _ => hr5 r) hregs4
  have hmem_s5 : MemExcept s s5 (EnumMod bl) := by
    have h2 : MemExcept s1 s2 (EnumMod bl) := fun a ha hn => hfr2 a ha (fun heq => hn (by rw [heq]; exact Or.inr (Or.inl rfl)))
    have h3 : MemExcept s2 s3 (EnumMod bl) := fun a ha hn => hfr3 a ha (fun heq => hn (by rw [heq]; exact Or.inr (Or.inr (Or.inl rfl))))
    have h4 : MemExcept s3 s4 (EnumMod bl) := fun a ha hn => hfr4 a ha (fun heq => hn (by rw [heq]; exact Or.inr (Or.inr (Or.inr rfl))))
    have h5 : MemExcept s4 s5 (EnumMod bl) := fun a ha hn => hfr5 a ha (fun heq => hn (by
      rw [heq]; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨le_rfl, by unfold BkzLayout.bkzEnd OFF_FOUND BKZ_EXTRA_WORDS; omega⟩)))))
    exact (MemExcept.of_mem_eq hm1 _).trans (h2.trans (h3.trans (h4.trans h5)))
  have hRA5 : rdW s5 (bl.bkzBase + OFF_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr5 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_SUB OFF_FOUND; omega),
        hfr4 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_SUB OFF_M; omega),
        hfr3 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_SUB OFF_POS; omega),
        hwr2, hr1 .x1 (by decide) (by decide) (by decide), hra]
  have hP5 : rdW s5 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
    rw [hfr5 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_POS OFF_FOUND; omega),
        hfr4 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_POS OFF_M; omega),
        hwr3, hr2 .x10, hr1 .x10 (by decide) (by decide) (by decide), hx10]
  have hM5 : rdW s5 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [hfr5 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_M OFF_FOUND; omega),
        hwr4, hr3 .x11, hr2 .x11, hr1 .x11 (by decide) (by decide) (by decide), hx11]
  have hF5 : rdW s5 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 0 := by
    rw [hwr5, getReg_x0]
  -- 1457..1462: bi_mul_small(slot 0, dAddr pos, 999, FP_L_W)
  have hx10_5 : s5.getReg .x10 = BitVec.ofNat 64 pos :=
    (hr5 .x10).trans ((hr4 .x10).trans ((hr3 .x10).trans ((hr2 .x10).trans ((hr1 .x10 (by decide) (by decide) (by decide)).trans hx10))))
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_mul_nat_ex (regions := regions) (s := s5)
    (idx := 1457) (rd := .x11) (rs1 := .x10) (rs2 := .x18) (a := pos) (b := 8 * FP_L_W)
    (by omega) hpc5 dec_1457 hx10_5 hregs5.hx18 (by decide)
  have hregs6 := fpRegs_of_ne_e hr6 not_isSReg_x11_e hregs5
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6)
    (idx := 1458) (rd := .x11) (rs1 := .x23) (rs2 := .x11) (a := bl.lay.dBase) (b := pos * (8 * FP_L_W))
    (by omega) hpc6 dec_1458 hregs6.hx23 hx11_6 (by decide)
  have hregs7 := fpRegs_of_ne_e hr7 not_isSReg_x11_e hregs6
  have hx11_dpos : s7.getReg .x11 = BitVec.ofNat 64 (bl.lay.dAddr pos) := by rw [hx11_7]; unfold FPLayout.dAddr; rfl
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7)
    (idx := 1459) (rd := .x10) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc7 dec_1459 hregs7.hx22 (by decide) rfl (by decide)
  have hregs8 := fpRegs_of_ne_e hr8 not_isSReg_x10_e hregs7
  have hx10_s0 : s8.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 0) := by rw [hx10_8]; unfold FPLayout.slot; simp
  obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_addi_nat_ex (regions := regions) (s := s8)
    (idx := 1460) (rd := .x12) (rs1 := .x0) (a := 0) (off := 999) (imm := 999)
    (by omega) hpc8 dec_1460 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs9 := fpRegs_of_ne_e hr9 not_isSReg_x12_e hregs8
  obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_addi_nat_ex (regions := regions) (s := s9)
    (idx := 1461) (rd := .x13) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc9 dec_1461 hregs9.hx9 (by decide) rfl (by decide)
  have hregs10 := fpRegs_of_ne_e hr10 (by simp [IsSReg]) hregs9
  obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (s := s10)
    (idx := 1462) (target := lbl_bi_mul_small) (rd := .x1) (by omega) hpc10 dec_1462
    (pc_jal_bwd (idx := 1462) (off := 2094332) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs11 := fpRegs_of_ne_e hr11 not_isSReg_x1_e hregs10
  have hd_bnd := dAddr_bounds bl (r := pos) (by omega)
  have hslot0_le_d : bl.lay.slot 0 + 8 * FP_L_W ≤ bl.lay.dAddr pos := by
    have h1 := slot20_le_bBase bl; unfold FPLayout.slot FP_L_W at h1 ⊢; omega
  obtain ⟨s12, r12, hpc12, hr12, hmem12, hmul12⟩ := run_bi_mul_small (regions := regions) (s := s11)
    (dst := bl.lay.slot 0) (pa := bl.lay.dAddr pos) (L2 := FP_L_W) (ret := 1463) (m := BitVec.ofNat 64 999)
    hslot0_ok hDpos_ok.toRead (Or.inr (Or.inl hslot0_le_d)) (by decide) (by omega) hpc11 hx1_11
    ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_s0)))
    ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_dpos))))
    ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans (by simpa using hx12_9)))
    ((hr11 .x13 (by decide)).trans (by simpa using hx13_10))
  have hregs12 := FPRegs.of_leaf hr12 hregs11
  have hmeq11_5 : s11.mem = s5.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6))))
  have hslot0_val12 : getU s12 (bl.lay.slot 0) FP_L_W = (D pos).toNat * 999 := by
    obtain ⟨hDpos_pos, hDpos_lt⟩ := fp_D_lt_524 hk inv (r := pos) (by omega) (hgs_ub pos (by omega))
    have h999_lt := (enum_setup_999 hDpos_pos hDpos_lt).1
    have hD11 : getU s11 (bl.lay.dAddr pos) FP_L_W = (D pos).toNat := by
      apply getU_eq_toNat_of_getS _ hDpos_pos.le
      rw [getS_of_mem_eq hmeq11_5, MemExcept.getS_eq hmem_s5 hDpos_ok.lt_pow64 (fun w hw h => by
        rcases enumMod_lt_bBase_or_bkz bl h with hlt | hge <;> omega)]
      exact hD_eq pos (by omega)
    rw [hmul12, hD11, show (BitVec.ofNat 64 999).toNat = 999 by decide, Nat.mod_eq_of_lt h999_lt]
  -- 1463..1468: bi_set_i64(slot 1, 1000, 1)
  obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
    (idx := 1463) (rd := .x10) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc12 dec_1463 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs13 := fpRegs_of_ne_e hr13 not_isSReg_x10_e hregs12
  obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_mul_nat_ex (regions := regions) (s := s13)
    (idx := 1464) (rd := .x10) (rs1 := .x10) (rs2 := .x18) (a := 1) (b := 8 * FP_L_W)
    (by omega) hpc13 dec_1464 (by simpa using hx10_13) hregs13.hx18 (by decide)
  have hregs14 := fpRegs_of_ne_e hr14 not_isSReg_x10_e hregs13
  obtain ⟨s15, r15, hpc15, hm15, hx10_15, hr15⟩ := step_add_nat_ex (regions := regions) (s := s14)
    (idx := 1465) (rd := .x10) (rs1 := .x22) (rs2 := .x10) (a := bl.lay.tb) (b := 1 * (8 * FP_L_W))
    (by omega) hpc14 dec_1465 hregs14.hx22 hx10_14 (by decide)
  have hregs15 := fpRegs_of_ne_e hr15 not_isSReg_x10_e hregs14
  have hx10_s1 : s15.getReg .x10 = BitVec.ofNat 64 (bl.lay.slot 1) := by rw [hx10_15]; unfold FPLayout.slot; rfl
  obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_addi_nat_ex (regions := regions) (s := s15)
    (idx := 1466) (rd := .x11) (rs1 := .x0) (a := 0) (off := 1000) (imm := 1000)
    (by omega) hpc15 dec_1466 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs16 := fpRegs_of_ne_e hr16 not_isSReg_x11_e hregs15
  obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_addi_nat_ex (regions := regions) (s := s16)
    (idx := 1467) (rd := .x12) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc16 dec_1467 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs17 := fpRegs_of_ne_e hr17 not_isSReg_x12_e hregs16
  obtain ⟨s18, r18, hpc18, hm18, hx1_18, hr18⟩ := step_jal_ex (regions := regions) (s := s17)
    (idx := 1468) (target := lbl_bi_set_i64) (rd := .x1) (by omega) hpc17 dec_1468
    (pc_jal_bwd (idx := 1468) (off := 2091716) (target := 109) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs18 := fpRegs_of_ne_e hr18 not_isSReg_x1_e hregs17
  obtain ⟨s19, r19, hpc19, hr19, hmem19, hset19⟩ := run_bi_set_i64 (regions := regions) (s := s18)
    (dst := bl.lay.slot 1) (val := BitVec.ofNat 64 1000) (L := 1) (ret := 1469)
    hslot1_1_ok (by decide) (by decide) (by omega) hpc18 hx1_18
    ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans hx10_s1)))
    ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans (by simpa using hx11_16)))
    ((hr18 .x12 (by decide)).trans (by simpa using hx12_17))
  have hregs19 := FPRegs.of_leaf hr19 hregs18
  have hmeq18_12 : s18.mem = s12.mem := hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))
  have hslot1_val19 : getU s19 (bl.lay.slot 1) 1 = 1000 := by
    have h1 : getS s19 (bl.lay.slot 1) 1 = 1000 := by rw [hset19]; decide
    exact getU_eq_toNat_of_getS h1 (by omega)
  -- 1469..1480: bi_div_u(rCurAddr, slot 2, slot 0, slot 1, FP_L_W, 1)
  obtain ⟨s20, r20, hpc20, hm20, hx28_20, hr20⟩ := call_get_bkz_base bl.lay hk1 (idx := 1469)
    (by omega) hpc19 dec_1469
    (pc_jal_bwd (idx := 1469) (off := 2097056) (target := 1445) (by decide) (by decide) (by omega) (by omega)) hregs19
  have hregs20 := fpRegs_of_get_bkz_base_e hr20 hregs19
  have hx28_20' : s20.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_20]; rfl
  obtain ⟨s21, r21, hpc21, hm21, hx10_21, hr21⟩ := step_addi_nat_ex (regions := regions) (s := s20)
    (idx := 1470) (rd := .x10) (rs1 := .x28) (a := bl.bkzBase) (off := OFF_R_CUR) (imm := 1280)
    (by omega) hpc20 dec_1470 hx28_20' (by decide) rfl (by decide)
  have hregs21 := fpRegs_of_ne_e hr21 not_isSReg_x10_e hregs20
  have hx10_rCur : s21.getReg .x10 = BitVec.ofNat 64 bl.rCurAddr := by rw [hx10_21]; unfold BkzLayout.rCurAddr; rfl
  obtain ⟨s22, r22, hpc22, hm22, hx11_22, hr22⟩ := step_addi_nat_ex (regions := regions) (s := s21)
    (idx := 1471) (rd := .x11) (rs1 := .x0) (a := 0) (off := 2) (imm := 2)
    (by omega) hpc21 dec_1471 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs22 := fpRegs_of_ne_e hr22 not_isSReg_x11_e hregs21
  obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_mul_nat_ex (regions := regions) (s := s22)
    (idx := 1472) (rd := .x11) (rs1 := .x11) (rs2 := .x18) (a := 2) (b := 8 * FP_L_W)
    (by omega) hpc22 dec_1472 (by simpa using hx11_22) hregs22.hx18 (by decide)
  have hregs23 := fpRegs_of_ne_e hr23 not_isSReg_x11_e hregs22
  obtain ⟨s24, r24, hpc24, hm24, hx11_24, hr24⟩ := step_add_nat_ex (regions := regions) (s := s23)
    (idx := 1473) (rd := .x11) (rs1 := .x22) (rs2 := .x11) (a := bl.lay.tb) (b := 2 * (8 * FP_L_W))
    (by omega) hpc23 dec_1473 hregs23.hx22 hx11_23 (by decide)
  have hregs24 := fpRegs_of_ne_e hr24 not_isSReg_x11_e hregs23
  have hx11_s2 : s24.getReg .x11 = BitVec.ofNat 64 (bl.lay.slot 2) := by rw [hx11_24]; unfold FPLayout.slot; rfl
  obtain ⟨s25, r25, hpc25, hm25, hx12_25, hr25⟩ := step_addi_nat_ex (regions := regions) (s := s24)
    (idx := 1474) (rd := .x12) (rs1 := .x22) (a := bl.lay.tb) (off := 0) (imm := 0)
    (by omega) hpc24 dec_1474 hregs24.hx22 (by decide) rfl (by decide)
  have hregs25 := fpRegs_of_ne_e hr25 not_isSReg_x12_e hregs24
  have hx12_s0 : s25.getReg .x12 = BitVec.ofNat 64 (bl.lay.slot 0) := by rw [hx12_25]; unfold FPLayout.slot; simp
  obtain ⟨s26, r26, hpc26, hm26, hx13_26, hr26⟩ := step_addi_nat_ex (regions := regions) (s := s25)
    (idx := 1475) (rd := .x13) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc25 dec_1475 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs26 := fpRegs_of_ne_e hr26 (by simp [IsSReg]) hregs25
  obtain ⟨s27, r27, hpc27, hm27, hx13_27, hr27⟩ := step_mul_nat_ex (regions := regions) (s := s26)
    (idx := 1476) (rd := .x13) (rs1 := .x13) (rs2 := .x18) (a := 1) (b := 8 * FP_L_W)
    (by omega) hpc26 dec_1476 (by simpa using hx13_26) hregs26.hx18 (by decide)
  have hregs27 := fpRegs_of_ne_e hr27 (by simp [IsSReg]) hregs26
  obtain ⟨s28, r28, hpc28, hm28, hx13_28, hr28⟩ := step_add_nat_ex (regions := regions) (s := s27)
    (idx := 1477) (rd := .x13) (rs1 := .x22) (rs2 := .x13) (a := bl.lay.tb) (b := 1 * (8 * FP_L_W))
    (by omega) hpc27 dec_1477 hregs27.hx22 hx13_27 (by decide)
  have hregs28 := fpRegs_of_ne_e hr28 (by simp [IsSReg]) hregs27
  have hx13_s1 : s28.getReg .x13 = BitVec.ofNat 64 (bl.lay.slot 1) := by rw [hx13_28]; unfold FPLayout.slot; rfl
  obtain ⟨s29, r29, hpc29, hm29, hx14_29, hr29⟩ := step_addi_nat_ex (regions := regions) (s := s28)
    (idx := 1478) (rd := .x14) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc28 dec_1478 hregs28.hx9 (by decide) rfl (by decide)
  have hregs29 := fpRegs_of_ne_e hr29 (by simp [IsSReg]) hregs28
  obtain ⟨s30, r30, hpc30, hm30, hx15_30, hr30⟩ := step_addi_nat_ex (regions := regions) (s := s29)
    (idx := 1479) (rd := .x15) (rs1 := .x0) (a := 0) (off := 1) (imm := 1)
    (by omega) hpc29 dec_1479 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs30 := fpRegs_of_ne_e hr30 (by simp [IsSReg]) hregs29
  obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (regions := regions) (s := s30)
    (idx := 1480) (target := lbl_bi_div_u) (rd := .x1) (by omega) hpc30 dec_1480
    (pc_jal_bwd (idx := 1480) (off := 2092580) (target := 337) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs31 := fpRegs_of_ne_e hr31 not_isSReg_x1_e hregs30
  have hmeq31_19 : s31.mem = s19.mem :=
    hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans
      (hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans hm20))))))))))
  have hslot20_le_bkz := slot20_le_bkzBase bl
  have hsb256_le_bkz := sb256_le_bkzBase bl
  have hs1_31 : getU s31 (bl.lay.slot 1) 1 = 1000 := by
    rw [getU_congr fun _ _ => rdW_of_mem_eq hmeq31_19 _]; exact hslot1_val19
  have hs0_31 : getU s31 (bl.lay.slot 0) FP_L_W = (D pos).toNat * 999 := by
    rw [getU_congr fun _ _ => rdW_of_mem_eq hmeq31_19 _,
        hmem19.getU_eq hslot0_ok.lt_pow64 (Or.inl (by unfold FPLayout.slot FP_L_W; omega)),
        getU_congr fun _ _ => rdW_of_mem_eq hmeq18_12 _]
    exact hslot0_val12
  obtain ⟨s32, r32, hpc32, hr32, _, hmem32, hq32, _⟩ := run_bi_div_u (regions := regions) (s := s31)
    (pq := bl.rCurAddr) (pr := bl.lay.slot 2) (pa := bl.lay.slot 0) (pb := bl.lay.slot 1)
    (sb := bl.lay.sb) (M := FP_L_W) (L := 1) (ret := 1481)
    bl.rCur_ok hslot2_ok hslot0_ok.toRead hslot1_1_ok.toRead bl.lay.hdr_ok
    (Or.inr (by simp only [BkzLayout.rCurAddr, FPLayout.slot, FP_L_W] at hslot20_le_bkz ⊢; omega))
    (Or.inr (by simp only [BkzLayout.rCurAddr, FPLayout.slot, FP_L_W] at hslot20_le_bkz ⊢; omega))
    (Or.inr (by simp only [BkzLayout.rCurAddr, FPLayout.slot, FP_L_W] at hslot20_le_bkz ⊢; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold FPLayout.slot FP_L_W; omega))
    (Or.inr (by unfold BkzLayout.rCurAddr; omega))
    (Or.inr (by unfold FPLayout.slot FPLayout.tb; omega))
    (Or.inr (by unfold FPLayout.slot FPLayout.tb; omega))
    (Or.inr (by unfold FPLayout.slot FPLayout.tb; omega))
    (by decide) (by decide) (by decide) (by decide) (by rw [hs1_31]; decide) (by omega) hpc31 hx1_31
    ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans ((hr29 .x10 (by decide)).trans
      ((hr28 .x10 (by decide)).trans ((hr27 .x10 (by decide)).trans ((hr26 .x10 (by decide)).trans
        ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans
          ((hr22 .x10 (by decide)).trans hx10_rCur))))))))))
    ((hr31 .x11 (by decide)).trans ((hr30 .x11 (by decide)).trans ((hr29 .x11 (by decide)).trans
      ((hr28 .x11 (by decide)).trans ((hr27 .x11 (by decide)).trans ((hr26 .x11 (by decide)).trans
        ((hr25 .x11 (by decide)).trans hx11_s2)))))))
    ((hr31 .x12 (by decide)).trans ((hr30 .x12 (by decide)).trans ((hr29 .x12 (by decide)).trans
      ((hr28 .x12 (by decide)).trans ((hr27 .x12 (by decide)).trans ((hr26 .x12 (by decide)).trans hx12_s0))))))
    ((hr31 .x13 (by decide)).trans ((hr30 .x13 (by decide)).trans ((hr29 .x13 (by decide)).trans hx13_s1)))
    ((hr31 .x14 (by decide)).trans ((hr30 .x14 (by decide)).trans (by simpa using hx14_29)))
    ((hr31 .x15 (by decide)).trans (by simpa using hx15_30))
    hregs31.hx21
  have hregs32 : FPRegs bl.lay s32 := FPRegs.of_sregs (fun r hr => hr32 r
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs31
  have hR0_32 : getS s32 bl.rCurAddr FP_L_W = (999 * D pos) / 1000 := by
    obtain ⟨hDpos_pos, hDpos_lt⟩ := fp_D_lt_524 hk inv (r := pos) (by omega) (hgs_ub pos (by omega))
    obtain ⟨_, hq999_lt, hq999_eq⟩ := enum_setup_999 hDpos_pos hDpos_lt
    rw [hs0_31, hs1_31] at hq32
    unfold getS; rw [hq32, if_pos hq999_lt]; exact hq999_eq
  have hmem32_enum : MemExcept s31 s32 (EnumLoopMod bl) := hmem32.mono fun a ha => by
    rcases ha with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr ⟨by simp only [InRange, BkzLayout.rCurAddr, OFF_R_CUR, OFF_FOUND] at h ⊢; omega,
        by simp only [InRange, BkzLayout.rCurAddr, BkzLayout.bkzEnd, OFF_R_CUR, FP_L_W, BKZ_EXTRA_WORDS] at h ⊢; omega⟩))
    · exact Or.inl ⟨by simp only [InRange, FPLayout.slot] at h ⊢; omega,
        by simp only [InRange, FPLayout.slot, FP_L_W] at h ⊢; omega⟩
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
  have hmem_s5_s32 : MemExcept s5 s32 (EnumLoopMod bl) := by
    have h12 : MemExcept s11 s12 (EnumLoopMod bl) :=
      MemExcept.of_memOnlyIn hmem12 (fun _ h1 h2 => Or.inl (inRange_of_slot_range bl (n := 0) (by decide) h1 h2))
    have h19 : MemExcept s18 s19 (EnumLoopMod bl) :=
      MemExcept.of_memOnlyIn hmem19 (fun _ h1 h2 => Or.inl (inRange_of_slot_range bl (n := 1) (by decide) h1 (by unfold FP_L_W; omega)))
    exact (MemExcept.of_mem_eq hmeq11_5 _).trans (h12.trans ((MemExcept.of_mem_eq hmeq18_12 _).trans
      (h19.trans ((MemExcept.of_mem_eq hmeq31_19 _).trans hmem32_enum))))
  -- 1481..1488: bi_zero(rhoAddr m, FP_L_W)
  obtain ⟨s33, r33, hpc33, hm33, hx28_33, hr33⟩ := call_get_bkz_base bl.lay hk1 (idx := 1481)
    (by omega) hpc32 dec_1481
    (pc_jal_bwd (idx := 1481) (off := 2097008) (target := 1445) (by decide) (by decide) (by omega) (by omega)) hregs32
  have hregs33 := fpRegs_of_get_bkz_base_e hr33 hregs32
  have hx28_33' : s33.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_33]; rfl
  have hM32 : rdW s32 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [hmem_s5_s32 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (by
      rintro (h|h|h|h)
      · simp only [InRange] at h; omega
      · simp only [MulsHdr, InRange] at h; rcases h with h|h|h|h <;> omega
      · simp only [DivHdr, InRange] at h; rcases h with h|h <;> omega
      · simp only [InRange, OFF_M, OFF_FOUND] at h; omega)]; exact hM5
  obtain ⟨s34, r34, hpc34, hm34, hx5_34, hr34⟩ := step_ld_ex (regions := regions) (s := s33)
    (idx := 1482) (addr := bl.bkzBase + OFF_M) (by omega) hpc33 dec_1482
    (by rw [hx28_33', show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
  have hregs34 := fpRegs_of_ne_e hr34 (by simp [IsSReg]) hregs33
  have hx5_m34 : s34.getReg .x5 = BitVec.ofNat 64 m := by rw [hx5_34, rdW_of_mem_eq hm33]; exact hM32
  obtain ⟨s35, r35, hpc35, hm35, hx6_35, hr35⟩ := step_mul_nat_ex (regions := regions) (s := s34)
    (idx := 1483) (rd := .x6) (rs1 := .x5) (rs2 := .x18) (a := m) (b := 8 * FP_L_W)
    (by omega) hpc34 dec_1483 hx5_m34 hregs34.hx18 (by decide)
  have hregs35 := fpRegs_of_ne_e hr35 (by simp [IsSReg]) hregs34
  obtain ⟨s36, r36, hpc36, hm36, hx7_36, hr36⟩ := step_addi_nat_ex (regions := regions) (s := s35)
    (idx := 1484) (rd := .x7) (rs1 := .x0) (a := 0) (off := 2032) (imm := 2032)
    (by omega) hpc35 dec_1484 (by rw [getReg_x0]) (by decide) rfl (by decide)
  have hregs36 := fpRegs_of_ne_e hr36 (by simp [IsSReg]) hregs35
  obtain ⟨s37, r37, hpc37, hm37, hx10_37, hr37⟩ := step_add_nat_ex (regions := regions) (s := s36)
    (idx := 1485) (rd := .x10) (rs1 := .x28) (rs2 := .x7) (a := bl.bkzBase) (b := 2032)
    (by omega) hpc36 dec_1485
    ((hr36 .x28 (by decide)).trans ((hr35 .x28 (by decide)).trans ((hr34 .x28 (by decide)).trans hx28_33')))
    (by simpa using hx7_36) (by decide)
  have hregs37 := fpRegs_of_ne_e hr37 not_isSReg_x10_e hregs36
  obtain ⟨s38, r38, hpc38, hm38, hx10_38, hr38⟩ := step_add_nat_ex (regions := regions) (s := s37)
    (idx := 1486) (rd := .x10) (rs1 := .x10) (rs2 := .x6) (a := bl.bkzBase + 2032) (b := m * (8 * FP_L_W))
    (by omega) hpc37 dec_1486 hx10_37
    ((hr37 .x6 (by decide)).trans ((hr36 .x6 (by decide)).trans hx6_35)) (by decide)
  have hregs38 := fpRegs_of_ne_e hr38 not_isSReg_x10_e hregs37
  have hx10_rhom : s38.getReg .x10 = BitVec.ofNat 64 (bl.rhoAddr m) := by rw [hx10_38]; unfold BkzLayout.rhoAddr OFF_RHO; rfl
  obtain ⟨s39, r39, hpc39, hm39, hx11_39, hr39⟩ := step_addi_nat_ex (regions := regions) (s := s38)
    (idx := 1487) (rd := .x11) (rs1 := .x9) (a := FP_L_W) (off := 0) (imm := 0)
    (by omega) hpc38 dec_1487 hregs38.hx9 (by decide) rfl (by decide)
  have hregs39 := fpRegs_of_ne_e hr39 not_isSReg_x11_e hregs38
  obtain ⟨s40, r40, hpc40, hm40, hx1_40, hr40⟩ := step_jal_ex (regions := regions) (s := s39)
    (idx := 1488) (target := lbl_bi_zero) (rd := .x1) (by omega) hpc39 dec_1488
    (pc_jal_bwd (idx := 1488) (off := 2091564) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs40 := fpRegs_of_ne_e hr40 not_isSReg_x1_e hregs39
  obtain ⟨s41, r41, hpc41, hr41, hmem41, hzero41⟩ := run_bi_zero (regions := regions) (s := s40)
    (dst := bl.rhoAddr m) (L := FP_L_W) (ret := 1489)
    hrhom_ok (by decide) (by omega) hpc40 hx1_40
    ((hr40 .x10 (by decide)).trans ((hr39 .x10 (by decide)).trans hx10_rhom))
    ((hr40 .x11 (by decide)).trans (by simpa using hx11_39))
  have hregs41 := FPRegs.of_leaf hr41 hregs40
  have hmeq40_32 : s40.mem = s32.mem :=
    hm40.trans (hm39.trans (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33))))))
  -- 1489..1492: OFF_U := m - 1
  obtain ⟨s42, r42, hpc42, hm42, hx28_42, hr42⟩ := call_get_bkz_base bl.lay hk1 (idx := 1489)
    (by omega) hpc41 dec_1489
    (pc_jal_bwd (idx := 1489) (off := 2096976) (target := 1445) (by decide) (by decide) (by omega) (by omega)) hregs41
  have hregs42 := fpRegs_of_get_bkz_base_e hr42 hregs41
  have hx28_42' : s42.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := by rw [hx28_42]; rfl
  have hM41 : rdW s41 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [hmem41.rdW_eq (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (Or.inl (by unfold BkzLayout.rhoAddr OFF_RHO OFF_M; omega)),
        rdW_of_mem_eq hmeq40_32]; exact hM32
  obtain ⟨s43, r43, hpc43, hm43, hx5_43, hr43⟩ := step_ld_ex (regions := regions) (s := s42)
    (idx := 1490) (addr := bl.bkzBase + OFF_M) (by omega) hpc42 dec_1490
    (by rw [hx28_42', show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
  have hregs43 := fpRegs_of_ne_e hr43 (by simp [IsSReg]) hregs42
  obtain ⟨s44, r44, hpc44, hm44, hx5_44, hr44⟩ := step_addi_neg1_ex (regions := regions) (s := s43)
    (idx := 1491) (rd := .x5) (rs1 := .x5) (a := m) (by omega) hpc43 dec_1491
    (by rw [hx5_43, rdW_of_mem_eq hm42]; exact hM41) (by omega) (by omega) (by decide)
  have hregs44 := fpRegs_of_ne_e hr44 (by simp [IsSReg]) hregs43
  obtain ⟨s45, r45, hpc45, hwr45, hfr45, hr45⟩ := step_sd_ex (regions := regions) (s := s44)
    (idx := 1492) (addr := bl.bkzBase + OFF_U) (by omega) hpc44 dec_1492
    (by rw [(hr44 .x28 (by decide)).trans ((hr43 .x28 (by decide)).trans hx28_42'),
            show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.1 hu_w.2.1 hu_w.2.2
  have hregs45 : FPRegs bl.lay s45 := FPRegs.of_sregs (fun r _ => hr45 r) hregs44
  have hmeq44_41 : s44.mem = s41.mem := hm44.trans (hm43.trans hm42)
  have hmem_s5_s45 : MemExcept s5 s45 (EnumLoopMod bl) := by
    have h41 : MemExcept s40 s41 (EnumLoopMod bl) := MemExcept.of_memOnlyIn hmem41 (fun _ h1 h2 =>
      Or.inr (Or.inr (Or.inr ⟨by simp only [BkzLayout.rhoAddr, OFF_RHO, OFF_FOUND] at h1 ⊢; omega,
        by simp only [BkzLayout.rhoAddr, BkzLayout.bkzEnd, OFF_RHO, FP_L_W, BKZ_BETA, BKZ_EXTRA_WORDS] at h2 hmB ⊢; omega⟩)))
    have h45 : MemExcept s44 s45 (EnumLoopMod bl) := fun a ha hn => hfr45 a ha (fun heq => hn (by
      rw [heq]; exact Or.inr (Or.inr (Or.inr ⟨by unfold OFF_U OFF_FOUND; omega,
        by unfold BkzLayout.bkzEnd OFF_U BKZ_EXTRA_WORDS; omega⟩))))
    exact hmem_s5_s32.trans ((MemExcept.of_mem_eq hmeq40_32 _).trans (h41.trans ((MemExcept.of_mem_eq hmeq44_41 _).trans h45)))
  have hmem_s_s45 : MemExcept s s45 (EnumMod bl) := hmem_s5.trans (hmem_s5_s45.mono fun _ h => Or.inl h)
  -- Verify preconditions of enum_subtree at u = m - 1
  have hR0_nn := (fp_R0_bounds hk inv (by omega : pos < k)).1
  have hdisj_hdr_loop : ∀ off, (off = OFF_RA_SUB ∨ off = OFF_POS ∨ off = OFF_M) → ¬ EnumLoopMod bl (bl.bkzBase + off) := by
    intro off hoff
    rintro (h|h|h|h)
    · simp only [InRange] at h; omega
    · simp only [MulsHdr, InRange] at h; rcases h with h|h|h|h <;> omega
    · simp only [DivHdr, InRange] at h; rcases h with h|h <;> omega
    · simp only [InRange] at h; rcases hoff with rfl|rfl|rfl <;> simp only [OFF_RA_SUB, OFF_POS, OFF_M, OFF_FOUND] at h <;> omega
  have hP45 : rdW s45 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
    rw [hmem_s5_s45 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (hdisj_hdr_loop _ (Or.inr (Or.inl rfl)))]; exact hP5
  have hM45 : rdW s45 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [hmem_s5_s45 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (hdisj_hdr_loop _ (Or.inr (Or.inr rfl)))]; exact hM5
  have hRA45 : rdW s45 (bl.bkzBase + OFF_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem_s5_s45 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (hdisj_hdr_loop _ (Or.inl rfl))]; exact hRA5
  have hU45 : rdW s45 (bl.bkzBase + OFF_U) = BitVec.ofNat 64 (m - 1) := by rw [hwr45, hx5_44]
  have hF45 : rdW s45 (bl.bkzBase + OFF_FOUND) = BitVec.ofNat 64 0 := by
    rw [hfr45 _ (by unfold OFF_FOUND BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_FOUND OFF_U; omega),
        rdW_of_mem_eq hmeq44_41,
        hmem41.rdW_eq (by unfold OFF_FOUND BKZ_EXTRA_WORDS at *; omega) (Or.inl (by unfold BkzLayout.rhoAddr OFF_RHO OFF_FOUND; omega)),
        rdW_of_mem_eq hmeq40_32,
        hmem32 _ (by unfold OFF_FOUND BKZ_EXTRA_WORDS at *; omega) (by
          rintro (h|h|h|h)
          · simp only [InRange, BkzLayout.rCurAddr, OFF_R_CUR, OFF_FOUND] at h; omega
          · simp only [InRange, FPLayout.slot, FP_L_W] at h hslot20_le_bkz ⊢; omega
          · simp only [OFF_FOUND] at h hsb256_le_bkz ⊢; omega
          · simp only [InRange, OFF_FOUND] at h hsb256_le_bkz ⊢; omega),
        rdW_of_mem_eq hmeq31_19,
        hmem19.rdW_eq (by unfold OFF_FOUND BKZ_EXTRA_WORDS at *; omega) (Or.inr (by unfold FPLayout.slot FP_L_W at hslot20_le_bkz ⊢; omega)),
        rdW_of_mem_eq hmeq18_12,
        hmem12.rdW_eq (by unfold OFF_FOUND BKZ_EXTRA_WORDS at *; omega) (Or.inr (by unfold FPLayout.slot FP_L_W at hslot20_le_bkz ⊢; omega)),
        rdW_of_mem_eq hmeq11_5]
    exact hF5
  have hR45 : getS s45 bl.rCurAddr FP_L_W = (999 * D pos) / 1000 := by
    rw [← hR0_32]
    apply getS_congr; intro j hj
    rw [hfr45 _ (by have := bl.rCur_ok.lt_pow64; unfold FP_L_W at hj this; omega) (by unfold BkzLayout.rCurAddr OFF_R_CUR OFF_U; omega),
        rdW_of_mem_eq hmeq44_41,
        hmem41.rdW_eq (by have := bl.rCur_ok.lt_pow64; unfold FP_L_W at hj this; omega)
          (Or.inl (by simp only [BkzLayout.rCurAddr, BkzLayout.rhoAddr, OFF_R_CUR, OFF_RHO, FP_L_W] at hj ⊢; omega)),
        rdW_of_mem_eq hmeq40_32]
  have hrhom45 : getS s45 (bl.rhoAddr (m - 1 + 1)) FP_L_W = fpRho MU D pos m (fun _ => 0) (m - 1 + 1) := by
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq, fpRho_m]
    have h41 : getS s41 (bl.rhoAddr m) FP_L_W = 0 := by
      unfold getS; rw [hzero41, if_pos (by positivity)]; rfl
    rw [← h41]; apply getS_congr; intro j hj
    rw [hfr45 _ (by have := hrhom_ok.lt_pow64; unfold FP_L_W at hj this; omega) (by unfold BkzLayout.rhoAddr OFF_RHO OFF_U; omega),
        rdW_of_mem_eq hmeq44_41]
  have hD45 : ∀ r, r < k → getS s45 (bl.lay.dAddr r) FP_L_W = D r := fun r hr => by
    have hd := dAddr_bounds bl hr
    rw [MemExcept.getS_eq hmem_s_s45 (bl.lay.dAddr_ok hr).lt_pow64
      (fun w hw h => by rcases enumMod_lt_bBase_or_bkz bl h with hlt | hge <;> omega)]
    exact hD_eq r hr
  have hMU45 : ∀ a b, a < k → b < a → getS s45 (bl.lay.muAddr a b) FP_L_MU = MU a b := fun a b ha hb => by
    have hlo_mu : bl.lay.bBase ≤ bl.lay.muAddr a b := by
      have h1 : bl.lay.bBase ≤ bl.lay.muBase := by
        unfold FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase; omega
      unfold FPLayout.muAddr; omega
    have hhi_mu : bl.lay.muAddr a b + 8 * FP_L_MU ≤ bl.bkzBase := by
      have htri : a * (a - 1) / 2 + b + 1 ≤ k * (k - 1) / 2 := by
        have hle : (a + 1) * a / 2 ≤ k * (k - 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul ha (by omega))
        have hstep : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
          have h2 : a * (a - 1) + 2 * a = (a + 1) * a := by cases a <;> simp <;> ring
          omega
        omega
      have hmul : (a * (a - 1) / 2 + b) * (8 * FP_L_MU) + 8 * FP_L_MU ≤ k * (k - 1) / 2 * (8 * FP_L_MU) := by
        have h := Nat.mul_le_mul_right (8 * FP_L_MU) htri
        rw [Nat.add_mul, one_mul] at h; exact h
      unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muAddr FPLayout.muTriIdx; omega
    rw [MemExcept.getS_eq hmem_s_s45 (bl.lay.muAddr_ok ha hb).lt_pow64
      (fun w hw h => by rcases enumMod_lt_bBase_or_bkz bl h with hlt | hge <;> omega)]
    exact hMU_eq a b ha hb
  -- Execute entire DFS subtree from u = m - 1!
  obtain ⟨s46, R_out, f_out, bc_out, rsub, hpc46, hregs46, hmem46, hU46, hF46, _, _, _, hfo01, hfo0, hfo1, hopt⟩ :=
    enum_subtree bl hk inv (by omega) hmB hstop hgs_ub hgs_ratio_ub
      (m - 1) (by omega) (fun _ => 0) ((999 * D pos) / 1000) 0 (fun _ => 0) s45
      (fun t ht => absurd ht (by omega)) hR0_nn le_rfl (Or.inl rfl) (fun _ => rfl)
      (fun h => by omega) (by rw [show m - 1 + 1 = m by omega, fpRho_m]; exact hR0_nn)
      hpc45 hregs45 hP45 hM45 hU45 hF45 hR45 hrhom45 (fun t ht => absurd ht (by omega)) hD45 hMU45
  have hP46 : rdW s46 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
    rw [hmem46 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (subtreeMod_disjoint_hdr bl (Or.inr (Or.inl rfl)))]; exact hP45
  have hM46 : rdW s46 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [hmem46 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (subtreeMod_disjoint_hdr bl (Or.inr (Or.inr rfl)))]; exact hM45
  have hRA46 : rdW s46 (bl.bkzBase + OFF_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem46 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (subtreeMod_disjoint_hdr bl (Or.inl rfl))]; exact hRA45
  -- 1758..1766: final backtrack & return to caller
  obtain ⟨sf, rdone, hpcf, hregsf, hmemf, hx10f⟩ :=
    enum_backtrack_done_step bl (by omega) hmB hret hpc46 hregs46 hU46 hM46 hF46 hRA46
  have hmem46_enum : MemExcept s45 s46 (EnumMod bl) :=
    hmem46.mono fun _ h => Or.inl (subtreeMod_subset_enumLoopMod bl (by omega) h)
  have hmemf_enum : MemExcept s46 sf (EnumMod bl) := hmemf.mono fun a ha => by
    subst ha; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by unfold OFF_U OFF_FOUND; omega,
      by unfold BkzLayout.bkzEnd OFF_U BKZ_EXTRA_WORDS; omega⟩)))
  have hmem_all : MemExcept s sf (EnumMod bl) := hmem_s_s45.trans (hmem46_enum.trans hmemf_enum)
  -- Setup cycle bound + enumSubtreeCost_le_bound + backtrack done
  have hr_setup : GuardedRunsLe regions s s45 1000000 1000000 := by
    have ha :=
      r1.thenDo (GuardedRunsLe.of_exact r2) |>.thenDo (GuardedRunsLe.of_exact r3)
      |>.thenDo (GuardedRunsLe.of_exact r4) |>.thenDo (GuardedRunsLe.of_exact r5)
      |>.thenDo (GuardedRunsLe.of_exact r6) |>.thenDo (GuardedRunsLe.of_exact r7)
      |>.thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
      |>.thenDo (GuardedRunsLe.of_exact r10) |>.thenDo (GuardedRunsLe.of_exact r11)
      |>.thenDo r12 |>.thenDo (GuardedRunsLe.of_exact r13) |>.thenDo (GuardedRunsLe.of_exact r14)
      |>.thenDo (GuardedRunsLe.of_exact r15) |>.thenDo (GuardedRunsLe.of_exact r16)
      |>.thenDo (GuardedRunsLe.of_exact r17) |>.thenDo (GuardedRunsLe.of_exact r18)
      |>.thenDo r19 |>.thenDo r20 |>.thenDo (GuardedRunsLe.of_exact r21)
      |>.thenDo (GuardedRunsLe.of_exact r22) |>.thenDo (GuardedRunsLe.of_exact r23)
      |>.thenDo (GuardedRunsLe.of_exact r24) |>.thenDo (GuardedRunsLe.of_exact r25)
    have hb :=
      (GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)
      |>.thenDo (GuardedRunsLe.of_exact r28) |>.thenDo (GuardedRunsLe.of_exact r29)
      |>.thenDo (GuardedRunsLe.of_exact r30) |>.thenDo (GuardedRunsLe.of_exact r31)
      |>.thenDo r32 |>.thenDo r33 |>.thenDo (GuardedRunsLe.of_exact r34)
      |>.thenDo (GuardedRunsLe.of_exact r35) |>.thenDo (GuardedRunsLe.of_exact r36)
      |>.thenDo (GuardedRunsLe.of_exact r37) |>.thenDo (GuardedRunsLe.of_exact r38)
      |>.thenDo (GuardedRunsLe.of_exact r39) |>.thenDo (GuardedRunsLe.of_exact r40)
      |>.thenDo r41 |>.thenDo r42 |>.thenDo (GuardedRunsLe.of_exact r43)
      |>.thenDo (GuardedRunsLe.of_exact r44) |>.thenDo (GuardedRunsLe.of_exact r45)
    exact (ha.thenDo hb).mono (by simp only [FP_L_W]; omega) (by simp only [FP_L_W]; omega)
  have hsub_cy := enumSubtreeCost_le_bound hk inv (by omega) hstop hmB hgs_ratio_ub
  have hcy_tot : 1000000 + enumSubtreeCost MU D pos m ((999 * D pos) / 1000) (m - 1) (by omega) (fun _ => 0) + 25 ≤
      6290000000000000000000000000000000000000000000000 := by omega
  have hblich := enum_blichfeldt_conclusion hk inv hm2 hstop hmB hgs_ratio_ub bc_out
    (fun cStar hne hlt hdl => hopt cStar hne (fun t ht => absurd ht (by omega)) hlt hdl)
    hfo0 (fun h => ⟨(hfo1 h).2.1, (hfo1 h).2.2.1, (hfo1 h).2.2.2.1⟩)
  have hPf : rdW sf (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
    rw [hmemf _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_POS OFF_U; omega)]; exact hP46
  have hMf : rdW sf (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [hmemf _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_M OFF_U; omega)]; exact hM46
  refine ⟨sf, f_out, bc_out, ((hr_setup.thenDo rsub).thenDo rdone).mono hcy_tot hcy_tot,
    hpcf, hregsf, hmem_all, hx10f, hPf, hMf, hfo01, ?_, hblich.2⟩
  intro hf1'
  obtain ⟨hbc_ne, _, _, hbc_dl, hbc_mem⟩ := hfo1 hf1'
  have hacc := fp_rho_accuracy hk inv (by omega) hstop hmB hgs_ratio_ub bc_out (u := 0) (Nat.zero_le m) (fun t _ => hbc_dl t)
  have hnz : ∃ u : Fin m, bc_out u ≠ 0 := by
    by_contra hall; push Not at hall; exact hbc_ne (funext hall)
  have hmax : ∀ u : Fin m, (bc_out u).natAbs < 2 ^ 28 := fun u => by
    have h1 := (hacc.1 u (Nat.zero_le _)).trans_lt (cMagBound_lt_pow20 (by omega))
    have h2 : |bc_out u| < (2 : Int) ^ 28 := by exact_mod_cast h1
    have h3 : ((bc_out u).natAbs : Int) = |bc_out u| := Int.natCast_natAbs (bc_out u)
    omega
  have hsum : ∑ u : Fin m, (bc_out u).natAbs < 2 ^ 30 := by
    have h1 := hacc.2.1.trans_lt (cSumBound_lt_pow22 (by decide))
    have h2 : (∑ u : Fin m, ((bc_out u).natAbs : ℚ)) = ∑ u : Fin m, if 0 ≤ u.val then |(bc_out u : ℚ)| else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Nat.zero_le, ↓reduceIte]
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← h2] at h1
    have h3 : ((∑ u : Fin m, (bc_out u).natAbs : Nat) : ℚ) < ((2 ^ 30 : Nat) : ℚ) := by push_cast; exact h1
    exact_mod_cast h3
  have hmem_sf : ∀ u : Fin m, rdW sf (bl.bestCAddr u.val) = BitVec.ofInt 64 (bc_out u) := fun u => by
    have huB : u.val < BKZ_BETA := by omega
    rw [hmemf _ (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, BKZ_BETA, BKZ_EXTRA_WORDS] at hbkz_lt huB ⊢; omega)
          (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_U; omega)]
    exact hbc_mem u
  exact ⟨hnz, hmax, hsum, hmem_sf, hblich.1 hf1'⟩

end HermiteSVP.Gen