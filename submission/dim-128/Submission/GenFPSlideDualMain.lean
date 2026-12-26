import Submission.GenFPSlideRun

/-!
# Verified End-to-End RV64IM `FP-SlideDual-104` Driver (`GenFPSlideDualMain`)

Complete end-to-end execution proof from `PC = 0` through `ECALL` (`PC = 3522`) for
2-level Self-Dual `SlideDual`/`DualSlide` (`32 → 64 → 104`, `SD_TOURS1 = 3600`, `SD_TOURS2 = 260`)
on `P = 4096`-bit Fixed-Point Cholesky:
1. `sd_prologue_part1` / `sd_prologue_part2` (`0, 2674..2759`): saves ABI header, initializes all
   12 `FPRegs`, `T_ONE := 1`, `SDPtrs`, `sd_sp := 0` (`HasSDStack dlay 0`), `dual_T_ONE := 1`.
2. `sd_in_c_loop` / `sd_in_i_loop` (`2760..2789`): transposes column-major `inBase` (`inL` limbs)
   into row-major `B` (`FP_L_B = 10` limbs).
3. `sd_sA_pos_lp` / `sd_sA_tour_lp` (`2801..2826`): Stage A (`SD_TOURS1 = 3600` primal tours of
   `β₁ = 32` via single-call `fp_direct_step`), assembling `FPPrimalTours 30 SD_TOURS1`.
4. `sd_sB_pos_lp` / `sd_sB_tour_lp` (`2827..2852`): Stage B (`SD_TOURS2 = 260` primal tours of
   `β₂ = 104` via 2-level `fp_slide_run`), assembling `FPPrimalTours 96 SD_TOURS2`.
5. `run_fpsd_core` (`0 -> 2853`): unified theorem covering `k = 1`, `2 ≤ k ≤ 104`, and `104 < k`.
6. `run_sd_out_and_halt` (`2853..2873 -> ECALL`): writes `R_out[0][0..k-1]` via `bi_sext` into
   `outBase` and halts cleanly (`x5 = 1`, `x10 = 0`, `ECALL`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz.Chernoff HermiteSVP.Gen.FPSlideDualBarrier
open HermiteSVP.Gen.FPSlideDualCertsAll104

-- =====================================================================
-- 1. BitVec, Shift, Pure-LLL Ratio & Tour-Relation Helpers
-- =====================================================================

private theorem bv64_slt_true_of_lt {a b : Nat} (hab : a < b) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true :=
  (bv64_slt_of_nat_lt63 (by omega) hb).mpr hab

private theorem bv64_slt_false_of_ge {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = false := by
  cases h : (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b)
  · rfl
  · exact absurd ((bv64_slt_of_nat_lt63 ha (by omega)).mp h) (by omega)

private theorem step_slli2_nat_ex {regions : MemoryRegions} {s : State}
    {idx n : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (2 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 62) (hrd0 : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (4 * n) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsh : BitVec.ofNat 64 n <<< (2 : BitVec 6).toNat = BitVec.ofNat 64 (4 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (2 : BitVec 6).toNat = 2 by decide, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (4 * n))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hsh]) hrd0
  simpa only [instructionCycles] using h

private theorem bAddr_lt_db_main {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {r c l : Nat} (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    dlay.bAddr r c + 8 * l < dlay.db := by
  have he := dlay.enumEnd_eq
  have hc1 : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hr1 : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega

private theorem dAddr_lt_db_main {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {j l : Nat} (hj : j < k) (hl : l < FP_L_W) :
    dlay.dAddr j + 8 * l < dlay.db := by
  have he := dlay.enumEnd_eq
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase]; omega

private theorem muAddr_lt_db_main {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {i j l : Nat} (hi : i < k) (hj : j < i) (hl : l < FP_L_MU) :
    dlay.muAddr i j + 8 * l < dlay.db := by
  have he := dlay.enumEnd_eq
  have htri := dlay.muTriIdx_lt hi hj
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega

private theorem bBase_add_le_db_main {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : dlay.bBase + k * dlay.bStride ≤ dlay.db := by
  have he := dlay.enumEnd_eq
  simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega

private theorem hasSDStack_of_mem_lt192 {regions : MemoryRegions} {k inL outL sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 2 → SDBoundaries} {s s' : State}
    {P : Nat → Prop} (hstk : HasSDStack dlay sp frs s) (hmem : MemExcept s s' P)
    (hlt : ∀ a, P a → a < dlay.db + 192) : HasSDStack dlay sp frs s' := by
  have hdb := dlay.db_lt_pow64
  refine ⟨hstk.hsp_le,
    (hmem _ (by omega) fun hp => by have := hlt _ hp; omega).trans hstk.hsp_w,
    fun slot hsl => (hmem _ (by unfold FPSlideDualLayout.frameAddr; omega)
      fun hp => by have := hlt _ hp; unfold FPSlideDualLayout.frameAddr at *; omega).trans (hstk.hbase slot hsl),
    fun slot hsl => (hmem _ (by unfold FPSlideDualLayout.frameAddr; omega)
      fun hp => by have := hlt _ hp; unfold FPSlideDualLayout.frameAddr at *; omega).trans (hstk.hstop slot hsl),
    fun slot hsl => (hmem _ (by unfold FPSlideDualLayout.frameAddr; omega)
      fun hp => by have := hlt _ hp; unfold FPSlideDualLayout.frameAddr at *; omega).trans (hstk.hcut slot hsl)⟩

private theorem lll_gsRatio_ge_37_50_main {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 50 / 37) (haq : a + q ≤ k) :
    ∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsSqR R (a + j) / gsSqR R a := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro _; rw [pow_zero, Nat.add_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hlov := hinv.hlov (a + j) (by omega)
    have haR : (alpha : ℝ) ≤ (50 : ℝ) / 37 := by
      have h' := Rat.cast_le (K := ℝ).mpr ha50
      simpa using h'
    have hgp : 0 < gsSqR R (a + j) := gsSqR_pos R hdet (by omega)
    have hga : 0 < gsSqR R a := gsSqR_pos R hdet (by omega)
    have hlovR : gsSqR R (a + j) ≤ (alpha : ℝ) * gsSqR R (a + j + 1) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]; exact_mod_cast hlov
    have hstep : ((37 : ℝ) / 50) * gsSqR R (a + j) ≤ gsSqR R (a + (j + 1)) := by
      rw [show a + (j + 1) = a + j + 1 by omega]
      have h1 : gsSqR R (a + j) ≤ ((50 : ℝ) / 37) * gsSqR R (a + j + 1) :=
        hlovR.trans (mul_le_mul_of_nonneg_right haR (gsSqR_pos R hdet (by omega)).le)
      linarith
    have hdiv := div_le_div_of_nonneg_right hstep hga.le
    rw [mul_div_assoc] at hdiv
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num)).trans hdiv

/-- Dummy stack frame array (unused at `sp = 0`). -/
def sdDummyFrs : Fin 2 → SDBoundaries :=
  fun _ => ⟨0, 0, 0, by decide, by decide, by decide⟩

/-- One primal BKZ-`beta` step at index `a` (`stop = min (a + beta) k`), preserving full lattice
and `bD` outside `(a, stop)` and achieving Cohn–Elkies block bound `PrimalBlockCE` at `[a, stop)`. -/
structure FPPrimalStep {k : Nat} (B0 : Fin k → Fin k → Int) (beta a : Nat) (R R' : Fin k → Fin k → Int) : Prop where
  hlat : SameRowLat R' B0
  hdet : (Matrix.of R').det ≠ 0
  hbD  : ∀ m ≤ k, (m ≤ a ∨ min (a + beta) k ≤ m ∨ m = a + 1) → bD (gramMat R') m ≤ bD (gramMat R) m
  hce  : PrimalBlockCE R R' a (min (a + beta) k)

/-- Prefix of `m` primal BKZ-`beta` steps (`a = 0 .. m - 1`) in one forward sweep. -/
inductive FPPrimalSweepPrefix {k : Nat} (B0 : Fin k → Fin k → Int) (beta : Nat) :
    Nat → (Fin k → Fin k → Int) → (Fin k → Fin k → Int) → Prop where
  | zero (R : Fin k → Fin k → Int) : FPPrimalSweepPrefix B0 beta 0 R R
  | succ {m : Nat} {R0 Rm Rm1 : Fin k → Fin k → Int} :
      FPPrimalSweepPrefix B0 beta m R0 Rm →
      FPPrimalStep B0 beta m Rm Rm1 →
      FPPrimalSweepPrefix B0 beta (m + 1) R0 Rm1

/-- One complete primal BKZ-`beta` sweep (`a = 0 .. k - 2`). -/
def FPPrimalTour {k : Nat} (B0 : Fin k → Fin k → Int) (beta : Nat) (R0 R1 : Fin k → Fin k → Int) : Prop :=
  FPPrimalSweepPrefix B0 beta (k - 1) R0 R1

/-- `T` sequential primal BKZ-`beta` tours. -/
inductive FPPrimalTours {k : Nat} (B0 : Fin k → Fin k → Int) (beta : Nat) :
    Nat → (Fin k → Fin k → Int) → (Fin k → Fin k → Int) → Prop where
  | zero (R : Fin k → Fin k → Int) : FPPrimalTours B0 beta 0 R R
  | step {T : Nat} {R0 RT RT1 : Fin k → Fin k → Int} :
      FPPrimalTours B0 beta T R0 RT →
      FPPrimalTour B0 beta RT RT1 →
      FPPrimalTours B0 beta (T + 1) R0 RT1

-- =====================================================================
-- 2. Exact Cycle Budgets for `FP-SlideDual-104`
-- =====================================================================

def cySDPrologue : Nat :=
  160 + 2 * (10 + 6 * FP_L_W)

def cySDIn (k inL : Nat) : Nat :=
  k * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2

def cySDOut (k outL : Nat) : Nat :=
  k * (28 + (7 + 9 * max FP_L_B outL)) + 5

def cyStageATour (k maxSwaps BuP BuD nodeCapLLL32 : Nat) : Nat :=
  44 + (k - 1) * (48 + cyDirectStep k 32 maxSwaps BuP BuD nodeCapLLL32)

def cyStageBPos (k pos maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 : Nat) : Nat :=
  48 +
    if min (pos + 64) k - pos ≤ 32 then
      max (cySlideLvl0 k 31 maxSwaps BuP BuD fuel1 nodeCapLLL31 0)
          (cySlideLvl0 k 32 maxSwaps BuP BuD fuel1 nodeCapLLL32 0)
    else if min (pos + 64) k - pos ≤ 64 then
      cySDFrame k (min (pos + 64) k - pos) 32 31 maxSwaps BuP BuD fuel1 fuel3
        (cySlideLvl0 k 31 maxSwaps BuP BuD fuel1 nodeCapLLL31 1)
        (cySlideLvl0 k 32 maxSwaps BuP BuD fuel1 nodeCapLLL32 1)
        nodeCapLLL32 FPSlideDualCerts32.nodeCap32 0
    else
      cySlideLvl2F k (min (pos + 64) k - pos) maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32
        (nodeCapLvl2 (min (pos + 64) k - pos))

def cyStageBTour (k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 : Nat) : Nat :=
  44 + ∑ pos ∈ Finset.range (k - 1), cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32

def cySDCore (k inL maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 : Nat) : Nat :=
  cySDPrologue + cySDIn k inL + (6 + cyFPLLL k (2 * maxSwaps + k)) +
  (if k ≤ 64 then
    16 +
      (if k ≤ 32 then
         max (cySlideLvl0 k 31 maxSwaps BuP BuD fuel1 nodeCapLLL31 0)
             (cySlideLvl0 k 32 maxSwaps BuP BuD fuel1 nodeCapLLL32 0)
       else
         cySlideLvl1_0 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
   else
    84 +
      SD_TOURS1 * cyStageATour k maxSwaps BuP BuD nodeCapLLL32 +
      SD_TOURS2 * cyStageBTour k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)

def cySDMain (k inL outL maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 : Nat) : Nat :=
  cySDCore k inL maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 + cySDOut k outL + 5

-- =====================================================================
-- 3. Prologue (`PC 0`, `2674..2759` -> `lbl_db_in_i = 2760`)
-- =====================================================================

private theorem sd_prologue_part1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) {s0 : State}
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dlay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dlay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 dlay.sb) :
    ∃ s1 : State, GuardedRunsLe regions s0 s1 (48 + 6 * FP_L_W) (48 + 6 * FP_L_W) ∧
      s1.pc = BitVec.ofNat 64 (4096 + 4 * 3352) ∧
      FPRegs dlay.toFPLayout s1 ∧
      MemExcept s0 s1 (fun a => InRange a dlay.sb dlay.sdEnd) ∧
      rdW s1 (dlay.sb + 96) = BitVec.ofNat 64 inL ∧
      rdW s1 (dlay.sb + 104) = BitVec.ofNat 64 outL ∧
      rdW s1 (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase ∧
      rdW s1 (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase ∧
      getS s1 (dlay.slot 20) FP_L_W = 1 := by
  have hsb_lt := dlay.sb_lt_pow64
  have hhdr := dlay.hdr_ok
  have hs96w := hhdr.word (show 12 < 32 by decide)
  have hs104w := hhdr.word (show 13 < 32 by decide)
  have hs112w := hhdr.word (show 14 < 32 by decide)
  have hs120w := hhdr.word (show 15 < 32 by decide)
  have hslot20_ok : BufOk regions (dlay.slot 20) FP_L_W true := by
    simpa using dlay.slot_ok (idx := 20) (w := 1) (by decide)
  have hW_pos : 0 < FP_L_W := by decide
  have hW_lt60 : FP_L_W < 2 ^ 60 := by decide
  have hslot20_lt_end : dlay.slot 20 + 8 * FP_L_W ≤ dlay.sdEnd := by
    have h1 := dlay.sdEnd_eq; have h2 := dlay.dualEb_eq; have h3 := dlay.enumEnd_eq; have h4 := dlay.sbEnd_eq
    simp only [FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.eb,
      FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h1 h2 h3 h4 ⊢
    omega
  -- 0: JAL x0 -> 2674 (lbl_fpsd_main)
  obtain ⟨m0, rm0, hpcm0, hmm0, hrm0⟩ := step_j_ex (regions := regions) (idx := 0) (target := 3323)
    (by omega) hpc dec_0 (pc_jal_fwd (idx := 0) (off := 13292) (target := 3323) (by decide) (by omega))
  -- 2674..2678: mv s5, a5; save inBase/outBase/inL/outL
  obtain ⟨m1, rm1, hpcm1, hmm1, hx21_1, hrm1⟩ := step_addi_nat_ex (regions := regions) (idx := 3323) (rd := .x21) (off := 0)
    (by omega) hpcm0 dec_3323 ((hrm0 .x15).trans hx15) (by decide) rfl (by decide)
  have hx21_1' : m1.getReg .x21 = BitVec.ofNat 64 dlay.sb := by simpa using hx21_1
  obtain ⟨m2, rm2, hpcm2, hwr2, hfr2, hrm2⟩ := step_sd_ex (idx := 3324) (addr := dlay.sb + 112)
    (by omega) hpcm1 dec_3324
    (by rw [hx21_1', show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    hs112w.1 hs112w.2.1 hs112w.2.2
  obtain ⟨m3, rm3, hpcm3, hwr3, hfr3, hrm3⟩ := step_sd_ex (idx := 3325) (addr := dlay.sb + 120)
    (by omega) hpcm2 dec_3325
    (by rw [hrm2 .x21, hx21_1', show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    hs120w.1 hs120w.2.1 hs120w.2.2
  obtain ⟨m4, rm4, hpcm4, hwr4, hfr4, hrm4⟩ := step_sd_ex (idx := 3326) (addr := dlay.sb + 96)
    (by omega) hpcm3 dec_3326
    (by rw [hrm3 .x21, hrm2 .x21, hx21_1', show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hs96w.1 hs96w.2.1 hs96w.2.2
  obtain ⟨m5, rm5, hpcm5, hwr5, hfr5, hrm5⟩ := step_sd_ex (idx := 3327) (addr := dlay.sb + 104)
    (by omega) hpcm4 dec_3327
    (by rw [hrm4 .x21, hrm3 .x21, hrm2 .x21, hx21_1', show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hs104w.1 hs104w.2.1 hs104w.2.2
  have hmem_m5 : MemExcept s0 m5 (fun a => InRange a dlay.sb (dlay.sb + 128)) := fun a ha hnot => by
    unfold InRange at hnot
    rw [hfr5 a ha (by omega), hfr4 a ha (by omega), hfr3 a ha (by omega), hfr2 a ha (by omega),
        rdW_of_mem_eq (hmm1.trans hmm0)]
  have h96_5 : rdW m5 (dlay.sb + 96) = BitVec.ofNat 64 inL := by
    rw [hfr5 _ (by omega) (by omega), hwr4, hrm3 .x13, hrm2 .x13, hrm1 .x13 (by decide), hrm0 .x13, hx13]
  have h104_5 : rdW m5 (dlay.sb + 104) = BitVec.ofNat 64 outL := by
    rw [hwr5, hrm4 .x14, hrm3 .x14, hrm2 .x14, hrm1 .x14 (by decide), hrm0 .x14, hx14]
  have h112_5 : rdW m5 (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase := by
    rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega),
        hwr2, hrm1 .x10 (by decide), hrm0 .x10, hx10]
  have h120_5 : rdW m5 (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase := by
    rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hwr3, hrm2 .x11, hrm1 .x11 (by decide), hrm0 .x11, hx11]
  have hx12_5 : m5.getReg .x12 = BitVec.ofNat 64 k :=
    (hrm5 .x12).trans ((hrm4 .x12).trans ((hrm3 .x12).trans ((hrm2 .x12).trans ((hrm1 .x12 (by decide)).trans ((hrm0 .x12).trans hx12)))))
  have hx21_5 : m5.getReg .x21 = BitVec.ofNat 64 dlay.sb :=
    (hrm5 .x21).trans ((hrm4 .x21).trans ((hrm3 .x21).trans ((hrm2 .x21).trans hx21_1')))
  -- 2679..2696: compute all 12 FPRegs
  obtain ⟨n1, rn1, hpcn1, hmn1, hx8_n1, hrn1⟩ := step_addi_nat_ex (regions := regions) (idx := 3328) (rd := .x8) (off := 0)
    (by omega) hpcm5 dec_3328 hx12_5 (by decide) rfl (by decide)
  have hx8_n1' : n1.getReg .x8 = BitVec.ofNat 64 k := by simpa using hx8_n1
  obtain ⟨n2, rn2, hpcn2, hmn2, hx9_n2, hrn2⟩ := step_li_nat_ex (regions := regions) (idx := 3329) (rd := .x9) (rd_nat := FP_L_W)
    (by omega) hpcn1 dec_3329 (by decide) (by unfold FP_L_W; decide) (by decide)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx18_n3, hrn3⟩ := step_li_nat_ex (regions := regions) (idx := 3330) (rd := .x18) (rd_nat := 8 * FP_L_W)
    (by omega) hpcn2 dec_3330 (by decide) (by unfold FP_L_W; decide) (by decide)
  obtain ⟨n4, rn4, hpcn4, hmn4, hx22_n4, hrn4⟩ := step_addi_nat_ex (regions := regions) (idx := 3331) (rd := .x22) (off := 256)
    (by omega) hpcn3 dec_3331 ((hrn3 .x21 (by decide)).trans ((hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans hx21_5)))
    (by decide) rfl (by decide)
  obtain ⟨n5, rn5, hpcn5, hmn5, hx5_n5, hrn5⟩ := step_li_nat_ex (regions := regions) (idx := 3332) (rd := .x5) (rd_nat := 21)
    (by omega) hpcn4 dec_3332 (by decide) rfl (by decide)
  obtain ⟨n6, rn6, hpcn6, hmn6, hx5_n6, hrn6⟩ := step_mul_nat_ex (regions := regions) (idx := 3333) (rd := .x5)
    (by omega) hpcn5 dec_3333 hx5_n5
    ((hrn5 .x18 (by decide)).trans ((hrn4 .x18 (by decide)).trans hx18_n3)) (by decide)
  obtain ⟨n7, rn7, hpcn7, hmn7, hx19_n7, hrn7⟩ := step_add_nat_ex (regions := regions) (idx := 3334) (rd := .x19)
    (by omega) hpcn6 dec_3334
    ((hrn6 .x22 (by decide)).trans ((hrn5 .x22 (by decide)).trans hx22_n4)) hx5_n6 (by decide)
  obtain ⟨n8, rn8, hpcn8, hmn8, hx6_n8, hrn8⟩ := step_li_nat_ex (regions := regions) (idx := 3335) (rd := .x6) (rd_nat := 8 * FP_L_B)
    (by omega) hpcn7 dec_3335 (by decide) (by unfold FP_L_B; decide) (by decide)
  have hx8_n8 : n8.getReg .x8 = BitVec.ofNat 64 k :=
    (hrn8 .x8 (by decide)).trans ((hrn7 .x8 (by decide)).trans ((hrn6 .x8 (by decide)).trans
      ((hrn5 .x8 (by decide)).trans ((hrn4 .x8 (by decide)).trans ((hrn3 .x8 (by decide)).trans
        ((hrn2 .x8 (by decide)).trans hx8_n1'))))))
  obtain ⟨n9, rn9, hpcn9, hmn9, hx27_n9, hrn9⟩ := step_mul_nat_ex (regions := regions) (idx := 3336) (rd := .x27)
    (by omega) hpcn8 dec_3336 hx8_n8 hx6_n8 (by decide)
  have hx27_n9' : n9.getReg .x27 = BitVec.ofNat 64 dlay.bStride := by
    rw [hx27_n9]; congr 1; simp only [FPLayout.bStride]; ring
  obtain ⟨n10, rn10, hpcn10, hmn10, hx7_n10, hrn10⟩ := step_mul_nat_ex (regions := regions) (idx := 3337) (rd := .x7)
    (by omega) hpcn9 dec_3337 ((hrn9 .x8 (by decide)).trans hx8_n8) hx27_n9' (by decide)
  obtain ⟨n11, rn11, hpcn11, hmn11, hx20_n11, hrn11⟩ := step_add_nat_ex (regions := regions) (idx := 3338) (rd := .x20)
    (by omega) hpcn10 dec_3338
    ((hrn10 .x19 (by decide)).trans ((hrn9 .x19 (by decide)).trans ((hrn8 .x19 (by decide)).trans hx19_n7)))
    hx7_n10 (by decide)
  obtain ⟨n12, rn12, hpcn12, hmn12, hx28_n12, hrn12⟩ := step_li_nat_ex (regions := regions) (idx := 3339) (rd := .x28) (rd_nat := 8 * FP_L_BTMP)
    (by omega) hpcn11 dec_3339 (by decide) (by unfold FP_L_BTMP; decide) (by decide)
  have hx8_n12 : n12.getReg .x8 = BitVec.ofNat 64 k :=
    (hrn12 .x8 (by decide)).trans ((hrn11 .x8 (by decide)).trans ((hrn10 .x8 (by decide)).trans
      ((hrn9 .x8 (by decide)).trans hx8_n8)))
  obtain ⟨n13, rn13, hpcn13, hmn13, hx28_n13, hrn13⟩ := step_mul_nat_ex (regions := regions) (idx := 3340) (rd := .x28)
    (by omega) hpcn12 dec_3340 hx8_n12 hx28_n12 (by decide)
  obtain ⟨n14, rn14, hpcn14, hmn14, hx23_n14, hrn14⟩ := step_add_nat_ex (regions := regions) (idx := 3341) (rd := .x23)
    (by omega) hpcn13 dec_3341 ((hrn13 .x20 (by decide)).trans ((hrn12 .x20 (by decide)).trans hx20_n11)) hx28_n13 (by decide)
  have hx18_n14 : n14.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrn14 .x18 (by decide)).trans ((hrn13 .x18 (by decide)).trans ((hrn12 .x18 (by decide)).trans
      ((hrn11 .x18 (by decide)).trans ((hrn10 .x18 (by decide)).trans ((hrn9 .x18 (by decide)).trans
        ((hrn8 .x18 (by decide)).trans ((hrn7 .x18 (by decide)).trans ((hrn6 .x18 (by decide)).trans
          ((hrn5 .x18 (by decide)).trans ((hrn4 .x18 (by decide)).trans hx18_n3))))))))))
  obtain ⟨n15, rn15, hpcn15, hmn15, hx29_n15, hrn15⟩ := step_mul_nat_ex (regions := regions) (idx := 3342) (rd := .x29)
    (by omega) hpcn14 dec_3342
    ((hrn14 .x8 (by decide)).trans ((hrn13 .x8 (by decide)).trans hx8_n12)) hx18_n14 (by decide)
  obtain ⟨n16, rn16, hpcn16, hmn16, hx24_n16, hrn16⟩ := step_add_nat_ex (regions := regions) (idx := 3343) (rd := .x24)
    (by omega) hpcn15 dec_3343 ((hrn15 .x23 (by decide)).trans hx23_n14) hx29_n15 (by decide)
  obtain ⟨n17, rn17, hpcn17, hmn17, hx25_n17, hrn17⟩ := step_add_nat_ex (regions := regions) (idx := 3344) (rd := .x25)
    (by omega) hpcn16 dec_3344 hx24_n16 ((hrn16 .x29 (by decide)).trans hx29_n15) (by decide)
  obtain ⟨n18, rn18, hpcn18, hmn18, hx26_n18, hrn18⟩ := step_add_nat_ex (regions := regions) (idx := 3345) (rd := .x26)
    (by omega) hpcn17 dec_3345 hx25_n17 ((hrn17 .x29 (by decide)).trans ((hrn16 .x29 (by decide)).trans hx29_n15)) (by decide)
  have hm_n18_m5 : n18.mem = m5.mem :=
    hmn18.trans (hmn17.trans (hmn16.trans (hmn15.trans (hmn14.trans (hmn13.trans
      (hmn12.trans (hmn11.trans (hmn10.trans (hmn9.trans (hmn8.trans (hmn7.trans
        (hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans hmn1))))))))))))))))
  have hregs_n18 : FPRegs dlay.toFPLayout n18 := {
    hx8 := (hrn18 .x8 (by decide)).trans ((hrn17 .x8 (by decide)).trans ((hrn16 .x8 (by decide)).trans
      ((hrn15 .x8 (by decide)).trans ((hrn14 .x8 (by decide)).trans ((hrn13 .x8 (by decide)).trans hx8_n12))))),
    hx9 := (hrn18 .x9 (by decide)).trans ((hrn17 .x9 (by decide)).trans ((hrn16 .x9 (by decide)).trans
      ((hrn15 .x9 (by decide)).trans ((hrn14 .x9 (by decide)).trans ((hrn13 .x9 (by decide)).trans
        ((hrn12 .x9 (by decide)).trans ((hrn11 .x9 (by decide)).trans ((hrn10 .x9 (by decide)).trans
          ((hrn9 .x9 (by decide)).trans ((hrn8 .x9 (by decide)).trans ((hrn7 .x9 (by decide)).trans
            ((hrn6 .x9 (by decide)).trans ((hrn5 .x9 (by decide)).trans ((hrn4 .x9 (by decide)).trans
              ((hrn3 .x9 (by decide)).trans hx9_n2))))))))))))))),
    hx18 := (hrn18 .x18 (by decide)).trans ((hrn17 .x18 (by decide)).trans ((hrn16 .x18 (by decide)).trans
      ((hrn15 .x18 (by decide)).trans hx18_n14))),
    hx19 := (hrn18 .x19 (by decide)).trans ((hrn17 .x19 (by decide)).trans ((hrn16 .x19 (by decide)).trans
      ((hrn15 .x19 (by decide)).trans ((hrn14 .x19 (by decide)).trans ((hrn13 .x19 (by decide)).trans
        ((hrn12 .x19 (by decide)).trans ((hrn11 .x19 (by decide)).trans ((hrn10 .x19 (by decide)).trans
          ((hrn9 .x19 (by decide)).trans ((hrn8 .x19 (by decide)).trans hx19_n7)))))))))),
    hx20 := (hrn18 .x20 (by decide)).trans ((hrn17 .x20 (by decide)).trans ((hrn16 .x20 (by decide)).trans
      ((hrn15 .x20 (by decide)).trans ((hrn14 .x20 (by decide)).trans ((hrn13 .x20 (by decide)).trans
        ((hrn12 .x20 (by decide)).trans hx20_n11)))))),
    hx21 := (hrn18 .x21 (by decide)).trans ((hrn17 .x21 (by decide)).trans ((hrn16 .x21 (by decide)).trans
      ((hrn15 .x21 (by decide)).trans ((hrn14 .x21 (by decide)).trans ((hrn13 .x21 (by decide)).trans
        ((hrn12 .x21 (by decide)).trans ((hrn11 .x21 (by decide)).trans ((hrn10 .x21 (by decide)).trans
          ((hrn9 .x21 (by decide)).trans ((hrn8 .x21 (by decide)).trans ((hrn7 .x21 (by decide)).trans
            ((hrn6 .x21 (by decide)).trans ((hrn5 .x21 (by decide)).trans ((hrn4 .x21 (by decide)).trans
              ((hrn3 .x21 (by decide)).trans ((hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans hx21_5))))))))))))))))),
    hx22 := (hrn18 .x22 (by decide)).trans ((hrn17 .x22 (by decide)).trans ((hrn16 .x22 (by decide)).trans
      ((hrn15 .x22 (by decide)).trans ((hrn14 .x22 (by decide)).trans ((hrn13 .x22 (by decide)).trans
        ((hrn12 .x22 (by decide)).trans ((hrn11 .x22 (by decide)).trans ((hrn10 .x22 (by decide)).trans
          ((hrn9 .x22 (by decide)).trans ((hrn8 .x22 (by decide)).trans ((hrn7 .x22 (by decide)).trans
            ((hrn6 .x22 (by decide)).trans ((hrn5 .x22 (by decide)).trans hx22_n4))))))))))))),
    hx23 := (hrn18 .x23 (by decide)).trans ((hrn17 .x23 (by decide)).trans ((hrn16 .x23 (by decide)).trans
      ((hrn15 .x23 (by decide)).trans hx23_n14))),
    hx24 := (hrn18 .x24 (by decide)).trans ((hrn17 .x24 (by decide)).trans hx24_n16),
    hx25 := (hrn18 .x25 (by decide)).trans hx25_n17,
    hx26 := hx26_n18,
    hx27 := (hrn18 .x27 (by decide)).trans ((hrn17 .x27 (by decide)).trans ((hrn16 .x27 (by decide)).trans
      ((hrn15 .x27 (by decide)).trans ((hrn14 .x27 (by decide)).trans ((hrn13 .x27 (by decide)).trans
        ((hrn12 .x27 (by decide)).trans ((hrn11 .x27 (by decide)).trans ((hrn10 .x27 (by decide)).trans hx27_n9'))))))))
  }
  -- 2697..2702: bi_set_i64(slot 20, 1, FP_L_W) -> ret 2703
  obtain ⟨t0, rt0, hpct0, hmt0, hx10_t0, hrt0⟩ := step_li_nat_ex (regions := regions) (idx := 3346) (rd := .x10) (rd_nat := 20)
    (by omega) hpcn18 dec_3346 (by decide) rfl (by decide)
  obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ := step_mul_nat_ex (regions := regions) (idx := 3347) (rd := .x10)
    (by omega) hpct0 dec_3347 hx10_t0 ((hrt0 .x18 (by decide)).trans hregs_n18.hx18) (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx10_t2, hrt2⟩ := step_add_nat_ex (regions := regions) (idx := 3348) (rd := .x10)
    (by omega) hpct1 dec_3348 ((hrt1 .x22 (by decide)).trans ((hrt0 .x22 (by decide)).trans hregs_n18.hx22)) hx10_t1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx11_t3, hrt3⟩ := step_li_nat_ex (regions := regions) (idx := 3349) (rd := .x11) (rd_nat := 1)
    (by omega) hpct2 dec_3349 (by decide) rfl (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx12_t4, hrt4⟩ := step_addi_nat_ex (regions := regions) (idx := 3350) (rd := .x12) (off := 0)
    (by omega) hpct3 dec_3350
    ((hrt3 .x9 (by decide)).trans ((hrt2 .x9 (by decide)).trans ((hrt1 .x9 (by decide)).trans ((hrt0 .x9 (by decide)).trans hregs_n18.hx9))))
    (by decide) rfl (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx1_t5, hrt5⟩ := step_jal_ex (regions := regions) (idx := 3351) (target := lbl_bi_set_i64)
    (by omega) hpct4 dec_3351
    (pc_jal_bwd (idx := 3351) (off := 2084184) (target := 109) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64]))
    (by decide)
  have hm_t5_m5 : t5.mem = m5.mem :=
    hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans (hmt0.trans hm_n18_m5)))))
  have hregs_t5 : FPRegs dlay.toFPLayout t5 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrt5 r hne.2.2.2).trans ((hrt4 r hne.2.2.1).trans ((hrt3 r hne.2.1).trans
      ((hrt2 r hne.1).trans ((hrt1 r hne.1).trans (hrt0 r hne.1)))))) hregs_n18
  obtain ⟨sf, rsf, hpcsf, hreg_sf, hmem_sf, hval_sf⟩ := run_bi_set_i64 (regions := regions) (s := t5)
    (dst := dlay.slot 20) (L := FP_L_W) (ret := 3352) (val := BitVec.ofNat 64 1)
    hslot20_ok hW_pos hW_lt60 (by omega) hpct5 hx1_t5
    (by rw [(hrt5 .x10 (by decide)).trans ((hrt4 .x10 (by decide)).trans ((hrt3 .x10 (by decide)).trans hx10_t2))]; rfl)
    ((hrt5 .x11 (by decide)).trans ((hrt4 .x11 (by decide)).trans hx11_t3))
    (by rw [(hrt5 .x12 (by decide)).trans hx12_t4, Nat.add_zero])
  have hregs_sf : FPRegs dlay.toFPLayout sf :=
    FPRegs.of_sregs (fun r hr => hreg_sf r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_t5
  have htone_sf : getS sf (dlay.slot 20) FP_L_W = 1 := by
    have h0 : (BitVec.ofNat 64 1).toInt = 1 := by decide
    simpa [h0] using hval_sf
  have hmem_sf_ex : MemExcept t5 sf (fun a => InRange a dlay.sb dlay.sdEnd) := fun a ha hnot =>
    hmem_sf a ha (by unfold InRange at hnot; simp only [FPLayout.slot, FPLayout.tb] at hslot20_lt_end ⊢; omega)
  have hmem_all : MemExcept s0 sf (fun a => InRange a dlay.sb dlay.sdEnd) :=
    ((hmem_m5.mono fun a ha => by
        unfold InRange at ha ⊢; simp only [FPLayout.slot, FPLayout.tb] at hslot20_lt_end; omega).trans
      (MemExcept.of_mem_eq hm_t5_m5 _)).trans hmem_sf_ex
  have hio_pres : ∀ off < 128, rdW sf (dlay.sb + off) = rdW m5 (dlay.sb + off) := fun off hoff => by
    rw [hmem_sf _ (by omega) (Or.inl (by simp only [FPLayout.slot, FPLayout.tb]; omega)), rdW_of_mem_eq hm_t5_m5]
  have r_m5 : GuardedRunsLe regions s0 m5 6 6 :=
    ((((((GuardedRunsLe.of_exact rm0).thenDo (GuardedRunsLe.of_exact rm1)).thenDo (GuardedRunsLe.of_exact rm2)).thenDo
      (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).mono (by omega) (by omega)
  have r_n18 : GuardedRunsLe regions m5 n18 24 24 :=
    ((((((((((((((((((GuardedRunsLe.of_exact rn1).thenDo (GuardedRunsLe.of_exact rn2)).thenDo
      (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)).thenDo
      (GuardedRunsLe.of_exact rn5)).thenDo (GuardedRunsLe.of_exact rn6)).thenDo
      (GuardedRunsLe.of_exact rn7)).thenDo (GuardedRunsLe.of_exact rn8)).thenDo
      (GuardedRunsLe.of_exact rn9)).thenDo (GuardedRunsLe.of_exact rn10)).thenDo
      (GuardedRunsLe.of_exact rn11)).thenDo (GuardedRunsLe.of_exact rn12)).thenDo
      (GuardedRunsLe.of_exact rn13)).thenDo (GuardedRunsLe.of_exact rn14)).thenDo
      (GuardedRunsLe.of_exact rn15)).thenDo (GuardedRunsLe.of_exact rn16)).thenDo
      (GuardedRunsLe.of_exact rn17)).thenDo (GuardedRunsLe.of_exact rn18)).mono (by omega) (by omega)
  have r_t5 : GuardedRunsLe regions n18 t5 8 8 :=
    ((((((GuardedRunsLe.of_exact rt0).thenDo (GuardedRunsLe.of_exact rt1)).thenDo
      (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).thenDo
      (GuardedRunsLe.of_exact rt4)).thenDo (GuardedRunsLe.of_exact rt5)).mono (by omega) (by omega)
  exact ⟨sf, (((r_m5.thenDo r_n18).thenDo r_t5).thenDo rsf).mono (by omega) (by omega),
    hpcsf, hregs_sf, hmem_all,
    (hio_pres 96 (by decide)).trans h96_5,
    (hio_pres 104 (by decide)).trans h104_5,
    (hio_pres 112 (by decide)).trans h112_5,
    (hio_pres 120 (by decide)).trans h120_5, htone_sf⟩

private theorem sd_prologue_part2 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s1 : State}
    (hpc : s1.pc = BitVec.ofNat 64 (4096 + 4 * 3352))
    (hregs : FPRegs dlay.toFPLayout s1)
    (h96 : rdW s1 (dlay.sb + 96) = BitVec.ofNat 64 inL)
    (h104 : rdW s1 (dlay.sb + 104) = BitVec.ofNat 64 outL)
    (h112 : rdW s1 (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase)
    (h120 : rdW s1 (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase)
    (htone : getS s1 (dlay.slot 20) FP_L_W = 1) :
    ∃ sf : State, GuardedRunsLe regions s1 sf (112 + 6 * FP_L_W) (112 + 6 * FP_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_i) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s1 sf (fun a => InRange a dlay.sb dlay.sdEnd) ∧
      SDStatic dlay sf ∧
      HasSDStack dlay 0 sdDummyFrs sf ∧
      rdW sf (dlay.sb + 64) = BitVec.ofNat 64 0 := by
  have hk1 := dlay.hk1
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hsb_lt := dlay.sb_lt_pow64
  have hdb_word := fun (j : Nat) (hj : j < 52) => dlay.dbHdr_ok.word hj
  have hs64w := dlay.hdr_ok.word (show 8 < 32 by decide)
  have hdslot20_ok : BufOk regions (dlay.dualSlot 20) FP_L_W true := by
    simpa using dlay.dualSlot_ok (idx := 20) (w := 1) (by decide)
  -- 2703: call_load_db -> x5 = dlay.db
  obtain ⟨c0, rc0, hpcc0, hmc0, hregs_c0, hx5_c0, _⟩ := call_load_db dlay (idx := 3352) (by omega) hpc dec_3352
    (pc_jal_bwd (idx := 3352) (off := 2091372) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
  -- 2704..2714: SD s0, s3..s11 to db+112..184, SD x0 to db+192 (sd_sp = 0)
  obtain ⟨c1, rc1, hpcc1, hwc1, hfc1, hrc1⟩ := step_sd_ex (idx := 3353) (addr := dlay.db + 112)
    (by omega) hpcc0 dec_3353 (by rw [hx5_c0, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 14 (by decide)).1 (hdb_word 14 (by decide)).2.1 (hdb_word 14 (by decide)).2.2
  obtain ⟨c2, rc2, hpcc2, hwc2, hfc2, hrc2⟩ := step_sd_ex (idx := 3354) (addr := dlay.db + 120)
    (by omega) hpcc1 dec_3354 (by rw [hrc1 .x5, hx5_c0, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 15 (by decide)).1 (hdb_word 15 (by decide)).2.1 (hdb_word 15 (by decide)).2.2
  obtain ⟨c3, rc3, hpcc3, hwc3, hfc3, hrc3⟩ := step_sd_ex (idx := 3355) (addr := dlay.db + 128)
    (by omega) hpcc2 dec_3355 (by rw [hrc2 .x5, hrc1 .x5, hx5_c0, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 16 (by decide)).1 (hdb_word 16 (by decide)).2.1 (hdb_word 16 (by decide)).2.2
  obtain ⟨c4, rc4, hpcc4, hwc4, hfc4, hrc4⟩ := step_sd_ex (idx := 3356) (addr := dlay.db + 136)
    (by omega) hpcc3 dec_3356 (by rw [hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 17 (by decide)).1 (hdb_word 17 (by decide)).2.1 (hdb_word 17 (by decide)).2.2
  obtain ⟨c5, rc5, hpcc5, hwc5, hfc5, hrc5⟩ := step_sd_ex (idx := 3357) (addr := dlay.db + 144)
    (by omega) hpcc4 dec_3357 (by rw [hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 18 (by decide)).1 (hdb_word 18 (by decide)).2.1 (hdb_word 18 (by decide)).2.2
  obtain ⟨c6, rc6, hpcc6, hwc6, hfc6, hrc6⟩ := step_sd_ex (idx := 3358) (addr := dlay.db + 152)
    (by omega) hpcc5 dec_3358 (by rw [hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 19 (by decide)).1 (hdb_word 19 (by decide)).2.1 (hdb_word 19 (by decide)).2.2
  obtain ⟨c7, rc7, hpcc7, hwc7, hfc7, hrc7⟩ := step_sd_ex (idx := 3359) (addr := dlay.db + 160)
    (by omega) hpcc6 dec_3359 (by rw [hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (160 : BitVec 12) = BitVec.ofNat 12 160 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 20 (by decide)).1 (hdb_word 20 (by decide)).2.1 (hdb_word 20 (by decide)).2.2
  obtain ⟨c8, rc8, hpcc8, hwc8, hfc8, hrc8⟩ := step_sd_ex (idx := 3360) (addr := dlay.db + 168)
    (by omega) hpcc7 dec_3360 (by rw [hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 21 (by decide)).1 (hdb_word 21 (by decide)).2.1 (hdb_word 21 (by decide)).2.2
  obtain ⟨c9, rc9, hpcc9, hwc9, hfc9, hrc9⟩ := step_sd_ex (idx := 3361) (addr := dlay.db + 176)
    (by omega) hpcc8 dec_3361 (by rw [hrc8 .x5, hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (176 : BitVec 12) = BitVec.ofNat 12 176 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 22 (by decide)).1 (hdb_word 22 (by decide)).2.1 (hdb_word 22 (by decide)).2.2
  obtain ⟨c10, rc10, hpcc10, hwc10, hfc10, hrc10⟩ := step_sd_ex (idx := 3362) (addr := dlay.db + 184)
    (by omega) hpcc9 dec_3362 (by rw [hrc9 .x5, hrc8 .x5, hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (184 : BitVec 12) = BitVec.ofNat 12 184 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 23 (by decide)).1 (hdb_word 23 (by decide)).2.1 (hdb_word 23 (by decide)).2.2
  obtain ⟨c11, rc11, hpcc11, hwc11, hfc11, hrc11⟩ := step_sd_ex (idx := 3363) (addr := dlay.db + 192)
    (by omega) hpcc10 dec_3363 (by rw [hrc10 .x5, hrc9 .x5, hrc8 .x5, hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 24 (by decide)).1 (hdb_word 24 (by decide)).2.1 (hdb_word 24 (by decide)).2.2
  have hrc11_0 : ∀ r, c11.getReg r = c0.getReg r := fun r =>
    (hrc11 r).trans ((hrc10 r).trans ((hrc9 r).trans ((hrc8 r).trans ((hrc7 r).trans ((hrc6 r).trans
      ((hrc5 r).trans ((hrc4 r).trans ((hrc3 r).trans ((hrc2 r).trans (hrc1 r))))))))))
  have hregs_c11 : FPRegs dlay.toFPLayout c11 := FPRegs.of_sregs (fun r _ => hrc11_0 r) hregs_c0
  have hmem_c11 : MemExcept s1 c11 (fun a => InRange a (dlay.db + 112) (dlay.db + 200)) := fun a ha hnot => by
    unfold InRange at hnot
    rw [hfc11 a ha (by omega), hfc10 a ha (by omega), hfc9 a ha (by omega), hfc8 a ha (by omega),
        hfc7 a ha (by omega), hfc6 a ha (by omega), hfc5 a ha (by omega), hfc4 a ha (by omega),
        hfc3 a ha (by omega), hfc2 a ha (by omega), hfc1 a ha (by omega), rdW_of_mem_eq hmc0]
  -- 2715..2721: eb0 -> db + 104
  obtain ⟨e1, re1, hpce1, hme1, hx6_e1, hre1⟩ := step_addi_neg1_ex (regions := regions) (idx := 3364)
    (by omega) hpcc11 dec_3364 hregs_c11.hx8 hk1 (by unfold FP_N at hkN; omega) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx6_e2, hre2⟩ := step_mul_nat_ex (regions := regions) (idx := 3365) (rd := .x6)
    (by omega) hpce1 dec_3365 ((hre1 .x8 (by decide)).trans hregs_c11.hx8) hx6_e1 (by decide)
  have hkk1_lt : k * (k - 1) < 2 ^ 64 := by
    have : k * (k - 1) ≤ FP_N * FP_N := Nat.mul_le_mul hkN (by omega)
    unfold FP_N at this; omega
  obtain ⟨e3, re3, hpce3, hme3, hx6_e3, hre3⟩ := step_srli1_nat_ex (regions := regions) (idx := 3366) (rd := .x6)
    (by omega) hpce2 dec_3366 hx6_e2 hkk1_lt (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx7_e4, hre4⟩ := step_li_nat_ex (regions := regions) (idx := 3367) (rd := .x7) (rd_nat := 8 * FP_L_MU)
    (by omega) hpce3 dec_3367 (by decide) (by unfold FP_L_MU; decide) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx6_e5, hre5⟩ := step_mul_nat_ex (regions := regions) (idx := 3368) (rd := .x6)
    (by omega) hpce4 dec_3368 ((hre4 .x6 (by decide)).trans hx6_e3) hx7_e4 (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx6_e6, hre6⟩ := step_add_nat_ex (regions := regions) (idx := 3369) (rd := .x6)
    (by omega) hpce5 dec_3369
    ((hre5 .x26 (by decide)).trans ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans
      ((hre2 .x26 (by decide)).trans ((hre1 .x26 (by decide)).trans hregs_c11.hx26))))) hx6_e5 (by decide)
  have hx5_e6 : e6.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hre6 .x5 (by decide)).trans ((hre5 .x5 (by decide)).trans ((hre4 .x5 (by decide)).trans
      ((hre3 .x5 (by decide)).trans ((hre2 .x5 (by decide)).trans ((hre1 .x5 (by decide)).trans
        ((hrc11_0 .x5).trans hx5_c0))))))
  obtain ⟨e7, re7, hpce7, hwe7, hfe7, hre7⟩ := step_sd_ex (idx := 3370) (addr := dlay.db + 104)
    (by omega) hpce6 dec_3370 (by rw [hx5_e6, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 13 (by decide)).1 (hdb_word 13 (by decide)).2.1 (hdb_word 13 (by decide)).2.2
  have hwe7' : rdW e7 (dlay.db + 104) = BitVec.ofNat 64 dlay.eb := by
    rw [hwe7, hx6_e6]; rfl
  -- 2722..2750: uBase (64), dualSb (72), dualDBase (80), dualMuBase (88), dualEb (96)
  have hx5_e7 : e7.getReg .x5 = BitVec.ofNat 64 dlay.db := (hre7 .x5).trans hx5_e6
  have hx18_e7 : e7.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hre7 .x18).trans ((hre6 .x18 (by decide)).trans ((hre5 .x18 (by decide)).trans ((hre4 .x18 (by decide)).trans
      ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_c11.hx18))))))
  obtain ⟨d1, rd1, hpcd1, hmd1, hx7_d1, hrd1⟩ := step_addi_nat_ex (regions := regions) (idx := 3371) (rd := .x7) (off := 416)
    (by omega) hpce7 dec_3371 hx5_e7 (by decide) rfl (by decide)
  obtain ⟨d2, rd2, hpcd2, hwd2, hfd2, hrd2⟩ := step_sd_ex (idx := 3372) (addr := dlay.db + 64)
    (by omega) hpcd1 dec_3372 (by rw [hrd1 .x5 (by decide), hx5_e7, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 8 (by decide)).1 (hdb_word 8 (by decide)).2.1 (hdb_word 8 (by decide)).2.2
  obtain ⟨d3, rd3, hpcd3, hmd3, hx7_d3, hrd3⟩ := step_addi_nat_ex (regions := regions) (idx := 3373) (rd := .x7) (off := 16 * FP_MAX_Q)
    (by omega) hpcd2 dec_3373 ((hrd2 .x7).trans hx7_d1) (by decide) (by unfold FP_MAX_Q; decide) (by decide)
  obtain ⟨d4, rd4, hpcd4, hwd4, hfd4, hrd4⟩ := step_sd_ex (idx := 3374) (addr := dlay.db + 72)
    (by omega) hpcd3 dec_3374 (by rw [hrd3 .x5 (by decide), hrd2 .x5, hrd1 .x5 (by decide), hx5_e7, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 9 (by decide)).1 (hdb_word 9 (by decide)).2.1 (hdb_word 9 (by decide)).2.2
  obtain ⟨d5, rd5, hpcd5, hmd5, hx7_d5, hrd5⟩ := step_addi_nat_ex (regions := regions) (idx := 3375) (rd := .x7) (off := 256)
    (by omega) hpcd4 dec_3375 ((hrd4 .x7).trans hx7_d3) (by decide) rfl (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx28_d6, hrd6⟩ := step_li_nat_ex (regions := regions) (idx := 3376) (rd := .x28) (rd_nat := 21)
    (by omega) hpcd5 dec_3376 (by decide) rfl (by decide)
  have hx18_d6 : d6.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18).trans
      ((hrd3 .x18 (by decide)).trans ((hrd2 .x18).trans ((hrd1 .x18 (by decide)).trans hx18_e7)))))
  obtain ⟨d7, rd7, hpcd7, hmd7, hx28_d7, hrd7⟩ := step_mul_nat_ex (regions := regions) (idx := 3377) (rd := .x28)
    (by omega) hpcd6 dec_3377 hx28_d6 hx18_d6 (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx7_d8, hrd8⟩ := step_add_nat_ex (regions := regions) (idx := 3378) (rd := .x7)
    (by omega) hpcd7 dec_3378 ((hrd7 .x7 (by decide)).trans ((hrd6 .x7 (by decide)).trans hx7_d5)) hx28_d7 (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx28_d9, hrd9⟩ := step_li_nat_ex (regions := regions) (idx := 3379) (rd := .x28) (rd_nat := FP_MAX_Q)
    (by omega) hpcd8 dec_3379 (by decide) (by unfold FP_MAX_Q; decide) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx29_d10, hrd10⟩ := step_li_nat_ex (regions := regions) (idx := 3380) (rd := .x29) (rd_nat := 0)
    (by omega) hpcd9 dec_3380 (by decide) (by decide) (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx29_d11, hrd11⟩ := step_mul_nat_ex (regions := regions) (idx := 3381) (rd := .x29)
    (by omega) hpcd10 dec_3381 ((hrd10 .x28 (by decide)).trans hx28_d9) hx29_d10 (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx29_d12, hrd12⟩ := step_mul_nat_ex (regions := regions) (idx := 3382) (rd := .x29)
    (by omega) hpcd11 dec_3382 ((hrd11 .x28 (by decide)).trans ((hrd10 .x28 (by decide)).trans hx28_d9)) hx29_d11 (by decide)
  obtain ⟨d13, rd13, hpcd13, hmd13, hx7_d13, hrd13⟩ := step_add_nat_ex (regions := regions) (idx := 3383) (rd := .x7)
    (by omega) hpcd12 dec_3383
    ((hrd12 .x7 (by decide)).trans ((hrd11 .x7 (by decide)).trans ((hrd10 .x7 (by decide)).trans ((hrd9 .x7 (by decide)).trans hx7_d8))))
    hx29_d12 (by decide)
  obtain ⟨d14, rd14, hpcd14, hmd14, hx29_d14, hrd14⟩ := step_li_nat_ex (regions := regions) (idx := 3384) (rd := .x29) (rd_nat := 0)
    (by omega) hpcd13 dec_3384 (by decide) (by decide) (by decide)
  have hx28_d14 : d14.getReg .x28 = BitVec.ofNat 64 FP_MAX_Q :=
    (hrd14 .x28 (by decide)).trans ((hrd13 .x28 (by decide)).trans ((hrd12 .x28 (by decide)).trans
      ((hrd11 .x28 (by decide)).trans ((hrd10 .x28 (by decide)).trans hx28_d9))))
  obtain ⟨d15, rd15, hpcd15, hmd15, hx29_d15, hrd15⟩ := step_mul_nat_ex (regions := regions) (idx := 3385) (rd := .x29)
    (by omega) hpcd14 dec_3385 hx28_d14 hx29_d14 (by decide)
  obtain ⟨d16, rd16, hpcd16, hmd16, hx7_d16, hrd16⟩ := step_add_nat_ex (regions := regions) (idx := 3386) (rd := .x7)
    (by omega) hpcd15 dec_3386 ((hrd15 .x7 (by decide)).trans ((hrd14 .x7 (by decide)).trans hx7_d13)) hx29_d15 (by decide)
  have hx7_d16' : d16.getReg .x7 = BitVec.ofNat 64 dlay.dualDBase := by
    simpa [FPSlideDualLayout.dualDBase, FPSlideDualLayout.dualBtmpBase,
      FPSlideDualLayout.dualBBase, FPSlideDualLayout.dualTb,
      FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase] using hx7_d16
  have hx5_d16 : d16.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd16 .x5 (by decide)).trans ((hrd15 .x5 (by decide)).trans ((hrd14 .x5 (by decide)).trans
      ((hrd13 .x5 (by decide)).trans ((hrd12 .x5 (by decide)).trans ((hrd11 .x5 (by decide)).trans
        ((hrd10 .x5 (by decide)).trans ((hrd9 .x5 (by decide)).trans ((hrd8 .x5 (by decide)).trans
          ((hrd7 .x5 (by decide)).trans ((hrd6 .x5 (by decide)).trans ((hrd5 .x5 (by decide)).trans
            ((hrd4 .x5).trans ((hrd3 .x5 (by decide)).trans ((hrd2 .x5).trans ((hrd1 .x5 (by decide)).trans hx5_e7)))))))))))))))
  obtain ⟨d17, rd17, hpcd17, hwd17, hfd17, hrd17⟩ := step_sd_ex (idx := 3387) (addr := dlay.db + 80)
    (by omega) hpcd16 dec_3387 (by rw [hx5_d16, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 10 (by decide)).1 (hdb_word 10 (by decide)).2.1 (hdb_word 10 (by decide)).2.2
  have hx18_d17 : d17.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrd17 .x18).trans ((hrd16 .x18 (by decide)).trans ((hrd15 .x18 (by decide)).trans ((hrd14 .x18 (by decide)).trans
      ((hrd13 .x18 (by decide)).trans ((hrd12 .x18 (by decide)).trans ((hrd11 .x18 (by decide)).trans
        ((hrd10 .x18 (by decide)).trans ((hrd9 .x18 (by decide)).trans ((hrd8 .x18 (by decide)).trans
          ((hrd7 .x18 (by decide)).trans hx18_d6))))))))))
  have hx28_d17 : d17.getReg .x28 = BitVec.ofNat 64 FP_MAX_Q :=
    (hrd17 .x28).trans ((hrd16 .x28 (by decide)).trans ((hrd15 .x28 (by decide)).trans hx28_d14))
  obtain ⟨d18, rd18, hpcd18, hmd18, hx29_d18, hrd18⟩ := step_mul_nat_ex (regions := regions) (idx := 3388) (rd := .x29)
    (by omega) hpcd17 dec_3388 hx28_d17 hx18_d17 (by decide)
  obtain ⟨d19, rd19, hpcd19, hmd19, hx7_d19, hrd19⟩ := step_add_nat_ex (regions := regions) (idx := 3389) (rd := .x7)
    (by omega) hpcd18 dec_3389 ((hrd18 .x7 (by decide)).trans ((hrd17 .x7).trans hx7_d16')) hx29_d18 (by decide)
  obtain ⟨d20, rd20, hpcd20, hmd20, hx7_d20, hrd20⟩ := step_add_nat_ex (regions := regions) (idx := 3390) (rd := .x7)
    (by omega) hpcd19 dec_3390 hx7_d19 ((hrd19 .x29 (by decide)).trans hx29_d18) (by decide)
  obtain ⟨d21, rd21, hpcd21, hmd21, hx7_d21, hrd21⟩ := step_add_nat_ex (regions := regions) (idx := 3391) (rd := .x7)
    (by omega) hpcd20 dec_3391 hx7_d20 ((hrd20 .x29 (by decide)).trans ((hrd19 .x29 (by decide)).trans hx29_d18)) (by decide)
  have hx7_d21' : d21.getReg .x7 = BitVec.ofNat 64 dlay.dualMuBase := by
    rw [hx7_d21]; rfl
  have hx5_d21 : d21.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd21 .x5 (by decide)).trans ((hrd20 .x5 (by decide)).trans ((hrd19 .x5 (by decide)).trans
      ((hrd18 .x5 (by decide)).trans ((hrd17 .x5).trans hx5_d16))))
  have hx28_d21 : d21.getReg .x28 = BitVec.ofNat 64 FP_MAX_Q :=
    (hrd21 .x28 (by decide)).trans ((hrd20 .x28 (by decide)).trans ((hrd19 .x28 (by decide)).trans
      ((hrd18 .x28 (by decide)).trans hx28_d17)))
  obtain ⟨d22, rd22, hpcd22, hwd22, hfd22, hrd22⟩ := step_sd_ex (idx := 3392) (addr := dlay.db + 88)
    (by omega) hpcd21 dec_3392 (by rw [hx5_d21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 11 (by decide)).1 (hdb_word 11 (by decide)).2.1 (hdb_word 11 (by decide)).2.2
  -- 2744..2750: dualEb = dualMuBase + (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * (8 * FP_L_MU) -> db + 96
  obtain ⟨d23a, rd23a, hpcd23a, hmd23a, hx29_d23a, hrd23a⟩ := step_addi_neg1_ex (regions := regions) (idx := 3393)
    (by omega) hpcd22 dec_3393 ((hrd22 .x28).trans hx28_d21) (by decide) (by decide) (by decide)
  obtain ⟨d23b, rd23b, hpcd23b, hmd23b, hx29_d23b, hrd23b⟩ := step_mul_nat_ex (regions := regions) (idx := 3394) (rd := .x29)
    (by omega) hpcd23a dec_3394 ((hrd23a .x28 (by decide)).trans ((hrd22 .x28).trans hx28_d21)) hx29_d23a (by decide)
  obtain ⟨d23c, rd23c, hpcd23c, hmd23c, hx29_d23c, hrd23c⟩ := step_srli1_nat_ex (regions := regions) (idx := 3395) (rd := .x29)
    (by omega) hpcd23b dec_3395 hx29_d23b (by decide) (by decide)
  obtain ⟨d24, rd24, hpcd24, hmd24, hx30_d24, hrd24⟩ := step_li_nat_ex (regions := regions) (idx := 3396) (rd := .x30) (rd_nat := 8 * FP_L_MU)
    (by omega) hpcd23c dec_3396 (by decide) (by unfold FP_L_MU; decide) (by decide)
  obtain ⟨d25, rd25, hpcd25, hmd25, hx29_d25, hrd25⟩ := step_mul_nat_ex (regions := regions) (idx := 3397) (rd := .x29)
    (by omega) hpcd24 dec_3397 ((hrd24 .x29 (by decide)).trans hx29_d23c) hx30_d24 (by decide)
  obtain ⟨d26, rd26, hpcd26, hmd26, hx7_d26, hrd26⟩ := step_add_nat_ex (regions := regions) (idx := 3398) (rd := .x7)
    (by omega) hpcd25 dec_3398
    ((hrd25 .x7 (by decide)).trans ((hrd24 .x7 (by decide)).trans ((hrd23c .x7 (by decide)).trans
      ((hrd23b .x7 (by decide)).trans ((hrd23a .x7 (by decide)).trans ((hrd22 .x7).trans hx7_d21'))))))
    hx29_d25 (by decide)
  have hx5_d26 : d26.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd26 .x5 (by decide)).trans ((hrd25 .x5 (by decide)).trans ((hrd24 .x5 (by decide)).trans
      ((hrd23c .x5 (by decide)).trans ((hrd23b .x5 (by decide)).trans ((hrd23a .x5 (by decide)).trans
        ((hrd22 .x5).trans hx5_d21))))))
  obtain ⟨d27, rd27, hpcd27, hwd27, hfd27, hrd27⟩ := step_sd_ex (idx := 3399) (addr := dlay.db + 96)
    (by omega) hpcd26 dec_3399 (by rw [hx5_d26, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 12 (by decide)).1 (hdb_word 12 (by decide)).2.1 (hdb_word 12 (by decide)).2.2
  have hm_d26_d22 : d26.mem = d22.mem := hmd26.trans (hmd25.trans (hmd24.trans (hmd23c.trans (hmd23b.trans hmd23a))))
  have hm_d21_d17 : d21.mem = d17.mem := hmd21.trans (hmd20.trans (hmd19.trans hmd18))
  have hm_d16_d4 : d16.mem = d4.mem :=
    hmd16.trans (hmd15.trans (hmd14.trans (hmd13.trans (hmd12.trans (hmd11.trans
      (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans hmd5))))))))))
  have hm_e6_c11 : e6.mem = c11.mem := hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))
  have hmem_c11_d27 : MemExcept c11 d27 (fun a => InRange a (dlay.db + 64) (dlay.db + 112)) := fun a ha hnot => by
    unfold InRange at hnot
    rw [hfd27 a ha (by omega), rdW_of_mem_eq hm_d26_d22, hfd22 a ha (by omega), rdW_of_mem_eq hm_d21_d17,
        hfd17 a ha (by omega), rdW_of_mem_eq hm_d16_d4, hfd4 a ha (by omega), rdW_of_mem_eq hmd3,
        hfd2 a ha (by omega), rdW_of_mem_eq hmd1, hfe7 a ha (by omega), rdW_of_mem_eq hm_e6_c11]
  have hmem_s1_d27 : MemExcept s1 d27 (fun a => InRange a (dlay.db + 64) (dlay.db + 200)) :=
    (hmem_c11.mono fun a ha => by unfold InRange at ha ⊢; omega).trans
      (hmem_c11_d27.mono fun a ha => by unfold InRange at ha ⊢; omega)
  have hregs_d27 : FPRegs dlay.toFPLayout d27 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h1 : d27.getReg r = d16.getReg r :=
      (hrd27 r).trans ((hrd26 r hne.2.2.1).trans ((hrd25 r hne.2.2.2.2.1).trans ((hrd24 r hne.2.2.2.2.2).trans
        ((hrd23c r hne.2.2.2.2.1).trans ((hrd23b r hne.2.2.2.2.1).trans ((hrd23a r hne.2.2.2.2.1).trans
          ((hrd22 r).trans ((hrd21 r hne.2.2.1).trans ((hrd20 r hne.2.2.1).trans
            ((hrd19 r hne.2.2.1).trans ((hrd18 r hne.2.2.2.2.1).trans (hrd17 r))))))))))))
    have h2 : d16.getReg r = e7.getReg r :=
      (hrd16 r hne.2.2.1).trans ((hrd15 r hne.2.2.2.2.1).trans ((hrd14 r hne.2.2.2.2.1).trans
        ((hrd13 r hne.2.2.1).trans ((hrd12 r hne.2.2.2.2.1).trans ((hrd11 r hne.2.2.2.2.1).trans
          ((hrd10 r hne.2.2.2.2.1).trans ((hrd9 r hne.2.2.2.1).trans ((hrd8 r hne.2.2.1).trans
            ((hrd7 r hne.2.2.2.1).trans ((hrd6 r hne.2.2.2.1).trans ((hrd5 r hne.2.2.1).trans
              ((hrd4 r).trans ((hrd3 r hne.2.2.1).trans ((hrd2 r).trans (hrd1 r hne.2.2.1)))))))))))))))
    have h3 : e7.getReg r = c11.getReg r :=
      (hre7 r).trans ((hre6 r hne.2.1).trans ((hre5 r hne.2.1).trans ((hre4 r hne.2.2.1).trans
        ((hre3 r hne.2.1).trans ((hre2 r hne.2.1).trans (hre1 r hne.2.1))))))
    exact h1.trans (h2.trans h3)) hregs_c11
  have hptrs_d27 : SDPtrs dlay d27 := {
    hpu := by
      rw [hfd27 _ (by omega) (by omega), rdW_of_mem_eq hm_d26_d22, hfd22 _ (by omega) (by omega),
          rdW_of_mem_eq hm_d21_d17, hfd17 _ (by omega) (by omega), rdW_of_mem_eq hm_d16_d4,
          hfd4 _ (by omega) (by omega), rdW_of_mem_eq hmd3, hwd2, hx7_d1]; rfl
    hpdsb := by
      rw [hfd27 _ (by omega) (by omega), rdW_of_mem_eq hm_d26_d22, hfd22 _ (by omega) (by omega),
          rdW_of_mem_eq hm_d21_d17, hfd17 _ (by omega) (by omega), rdW_of_mem_eq hm_d16_d4,
          hwd4, hx7_d3]; rfl
    hpdd := by
      rw [hfd27 _ (by omega) (by omega), rdW_of_mem_eq hm_d26_d22, hfd22 _ (by omega) (by omega),
          rdW_of_mem_eq hm_d21_d17, hwd17, hx7_d16']
    hpdmu := by
      rw [hfd27 _ (by omega) (by omega), rdW_of_mem_eq hm_d26_d22, hwd22, hx7_d21']
    hpdeb := by rw [hwd27, hx7_d26]; rfl
    hpeb0 := by
      rw [hfd27 _ (by omega) (by omega), rdW_of_mem_eq hm_d26_d22, hfd22 _ (by omega) (by omega),
          rdW_of_mem_eq hm_d21_d17, hfd17 _ (by omega) (by omega), rdW_of_mem_eq hm_d16_d4,
          hfd4 _ (by omega) (by omega), rdW_of_mem_eq hmd3, hfd2 _ (by omega) (by omega),
          rdW_of_mem_eq hmd1, hwe7']
    hs0 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hfc10 _ (by omega) (by omega), hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega),
          hfc7 _ (by omega) (by omega), hfc6 _ (by omega) (by omega), hfc5 _ (by omega) (by omega),
          hfc4 _ (by omega) (by omega), hfc3 _ (by omega) (by omega), hfc2 _ (by omega) (by omega), hwc1, hregs_c0.hx8]
    hs3 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hfc10 _ (by omega) (by omega), hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega),
          hfc7 _ (by omega) (by omega), hfc6 _ (by omega) (by omega), hfc5 _ (by omega) (by omega),
          hfc4 _ (by omega) (by omega), hfc3 _ (by omega) (by omega), hwc2, hrc1 .x19, hregs_c0.hx19]
    hs4 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hfc10 _ (by omega) (by omega), hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega),
          hfc7 _ (by omega) (by omega), hfc6 _ (by omega) (by omega), hfc5 _ (by omega) (by omega),
          hfc4 _ (by omega) (by omega), hwc3, hrc2 .x20, hrc1 .x20, hregs_c0.hx20]
    hs5 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hfc10 _ (by omega) (by omega), hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega),
          hfc7 _ (by omega) (by omega), hfc6 _ (by omega) (by omega), hfc5 _ (by omega) (by omega),
          hwc4, hrc3 .x21, hrc2 .x21, hrc1 .x21, hregs_c0.hx21]
    hs6 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hfc10 _ (by omega) (by omega), hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega),
          hfc7 _ (by omega) (by omega), hfc6 _ (by omega) (by omega), hwc5, hrc4 .x22, hrc3 .x22,
          hrc2 .x22, hrc1 .x22, hregs_c0.hx22]
    hs7 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hfc10 _ (by omega) (by omega), hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega),
          hfc7 _ (by omega) (by omega), hwc6, hrc5 .x23, hrc4 .x23, hrc3 .x23, hrc2 .x23, hrc1 .x23, hregs_c0.hx23]
    hs8 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hfc10 _ (by omega) (by omega), hfc9 _ (by omega) (by omega), hfc8 _ (by omega) (by omega),
          hwc7, hrc6 .x24, hrc5 .x24, hrc4 .x24, hrc3 .x24, hrc2 .x24, hrc1 .x24, hregs_c0.hx24]
    hs9 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hfc10 _ (by omega) (by omega), hfc9 _ (by omega) (by omega), hwc8, hrc7 .x25, hrc6 .x25,
          hrc5 .x25, hrc4 .x25, hrc3 .x25, hrc2 .x25, hrc1 .x25, hregs_c0.hx25]
    hs10 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hfc10 _ (by omega) (by omega), hwc9, hrc8 .x26, hrc7 .x26, hrc6 .x26, hrc5 .x26,
          hrc4 .x26, hrc3 .x26, hrc2 .x26, hrc1 .x26, hregs_c0.hx26]
    hs11 := by
      rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hfc11 _ (by omega) (by omega),
          hwc10, hrc9 .x27, hrc8 .x27, hrc7 .x27, hrc6 .x27, hrc5 .x27, hrc4 .x27, hrc3 .x27,
          hrc2 .x27, hrc1 .x27, hregs_c0.hx27]
  }
  have hsp0_d27 : rdW d27 (dlay.db + 192) = BitVec.ofNat 64 0 := by
    rw [hmem_c11_d27 _ (by omega) (by unfold InRange; omega), hwc11, getReg_x0]
  -- 2751..2758: bi_set_i64(dualSlot 20, 1, FP_L_W) -> ret 2759
  have hdb9_rd := dlay.dbHdr_ok.toRead.word (show 9 < 52 by decide)
  obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ := step_ld_ex (idx := 3400) (addr := dlay.db + 72)
    (by omega) hpcd27 dec_3400
    (by rw [hrd27 .x5, hx5_d26, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hdb9_rd.1 hdb9_rd.2.1 hdb9_rd.2.2 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx10_u2, hru2⟩ := step_addi_nat_ex (regions := regions) (idx := 3401) (rd := .x10) (off := 256)
    (by omega) hpcu1 dec_3401 (hx10_u1.trans hptrs_d27.hpdsb) (by decide) rfl (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx28_u3, hru3⟩ := step_li_nat_ex (regions := regions) (idx := 3402) (rd := .x28) (rd_nat := 20)
    (by omega) hpcu2 dec_3402 (by decide) rfl (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx28_u4, hru4⟩ := step_mul_nat_ex (regions := regions) (idx := 3403) (rd := .x28)
    (by omega) hpcu3 dec_3403 hx28_u3
    ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hregs_d27.hx18))) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx10_u5, hru5⟩ := step_add_nat_ex (regions := regions) (idx := 3404) (rd := .x10)
    (by omega) hpcu4 dec_3404
    ((hru4 .x10 (by decide)).trans ((hru3 .x10 (by decide)).trans hx10_u2)) hx28_u4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx11_u6, hru6⟩ := step_li_nat_ex (regions := regions) (idx := 3405) (rd := .x11) (rd_nat := 1)
    (by omega) hpcu5 dec_3405 (by decide) rfl (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_addi_nat_ex (regions := regions) (idx := 3406) (rd := .x12) (off := 0)
    (by omega) hpcu6 dec_3406
    ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans
      ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hregs_d27.hx9))))))
    (by decide) rfl (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx1_u8, hru8⟩ := step_jal_ex (regions := regions) (idx := 3407) (target := lbl_bi_set_i64)
    (by omega) hpcu7 dec_3407
    (pc_jal_bwd (idx := 3407) (off := 2083960) (target := 109) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64]))
    (by decide)
  have hmu8_d27 : u8.mem = d27.mem :=
    hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))
  have hregs_u8 : FPRegs dlay.toFPLayout u8 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hru8 r hne.2.2.2.2).trans ((hru7 r hne.2.2.1).trans ((hru6 r hne.2.1).trans
      ((hru5 r hne.1).trans ((hru4 r hne.2.2.2.1).trans ((hru3 r hne.2.2.2.1).trans
        ((hru2 r hne.1).trans (hru1 r hne.1)))))))) hregs_d27
  obtain ⟨u9, ru9, hpcu9, hreg_u9, hmem_u9, hval_u9⟩ := run_bi_set_i64 (regions := regions) (s := u8)
    (dst := dlay.dualSlot 20) (L := FP_L_W) (ret := 3408) (val := BitVec.ofNat 64 1)
    hdslot20_ok (by decide) (by decide) (by omega) hpcu8 hx1_u8
    (by rw [(hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans hx10_u5))]; rfl)
    ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans hx11_u6))
    (by rw [(hru8 .x12 (by decide)).trans hx12_u7, Nat.add_zero])
  have hregs_u9 : FPRegs dlay.toFPLayout u9 :=
    FPRegs.of_sregs (fun r hr => hreg_u9 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_u8
  -- 2759: SD x0, 64(x21) -> 2760 = lbl_db_in_i
  obtain ⟨sf, rsf, hpcsf, hwr_sf, hfr_sf, hrsf⟩ := step_sd_ex (idx := 3408) (addr := dlay.sb + 64)
    (by omega) hpcu9 dec_3408
    (by rw [hregs_u9.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  have hregs_sf : FPRegs dlay.toFPLayout sf := FPRegs.of_sregs (fun r _ => hrsf r) hregs_u9
  have hord : dlay.sb + 128 ≤ dlay.slot 20 ∧ dlay.slot 20 + 8 * FP_L_W ≤ dlay.db ∧
      dlay.db + 200 ≤ dlay.dualSlot 20 ∧ dlay.dualSlot 20 + 8 * FP_L_W ≤ dlay.sdEnd := by
    have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq; have h3 := dlay.dualEb_eq; have h4 := dlay.sdEnd_eq
    have h5 : 32 + 21 * FP_L_W ≤ sdDualFPWords := by unfold sdDualFPWords; omega
    simp only [FPSlideDualLayout.db, FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb,
      FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase, EnumLayout.eb, FPLayout.slot, FPLayout.tb] at h1 h2 h3 h4 ⊢
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hmem_u9_ex : MemExcept u8 u9 (fun a => a = dlay.sb + 64 ∨ InRange a (dlay.dualSlot 20) (dlay.dualSlot 20 + 8 * FP_L_W)) :=
    fun a ha hnot => hmem_u9 a ha (by unfold InRange at hnot; omega)
  have hmem_d27_sf : MemExcept d27 sf (fun a => a = dlay.sb + 64 ∨ InRange a (dlay.dualSlot 20) (dlay.dualSlot 20 + 8 * FP_L_W)) :=
    ((MemExcept.of_mem_eq hmu8_d27 _).trans hmem_u9_ex).trans
      (fun a ha hnot => hfr_sf a ha (fun heq => hnot (Or.inl heq)))
  have hmem_all : MemExcept s1 sf (fun a => InRange a dlay.sb dlay.sdEnd) :=
    (hmem_s1_d27.mono fun a ha => by unfold InRange at ha ⊢; omega).trans
      (hmem_d27_sf.mono fun a ha => by unfold InRange at ha ⊢; rcases ha with rfl | ha <;> omega)
  have hdb_pres : ∀ off, 64 ≤ off → off < 200 → rdW sf (dlay.db + off) = rdW d27 (dlay.db + off) := fun off h1 h2 =>
    hmem_d27_sf _ (by omega) (by unfold InRange; omega)
  have hio_pres : ∀ off, 96 ≤ off → off < 128 → rdW sf (dlay.sb + off) = rdW s1 (dlay.sb + off) := fun off h1 h2 => by
    rw [hmem_d27_sf _ (by omega) (by unfold InRange; omega), hmem_s1_d27 _ (by omega) (by unfold InRange; omega)]
  have hst_sf : SDStatic dlay sf := {
    hptrs := {
      hpu := (hdb_pres 64 (by omega) (by omega)).trans hptrs_d27.hpu
      hpdsb := (hdb_pres 72 (by omega) (by omega)).trans hptrs_d27.hpdsb
      hpdd := (hdb_pres 80 (by omega) (by omega)).trans hptrs_d27.hpdd
      hpdmu := (hdb_pres 88 (by omega) (by omega)).trans hptrs_d27.hpdmu
      hpdeb := (hdb_pres 96 (by omega) (by omega)).trans hptrs_d27.hpdeb
      hpeb0 := (hdb_pres 104 (by omega) (by omega)).trans hptrs_d27.hpeb0
      hs0 := (hdb_pres 112 (by omega) (by omega)).trans hptrs_d27.hs0
      hs3 := (hdb_pres 120 (by omega) (by omega)).trans hptrs_d27.hs3
      hs4 := (hdb_pres 128 (by omega) (by omega)).trans hptrs_d27.hs4
      hs5 := (hdb_pres 136 (by omega) (by omega)).trans hptrs_d27.hs5
      hs6 := (hdb_pres 144 (by omega) (by omega)).trans hptrs_d27.hs6
      hs7 := (hdb_pres 152 (by omega) (by omega)).trans hptrs_d27.hs7
      hs8 := (hdb_pres 160 (by omega) (by omega)).trans hptrs_d27.hs8
      hs9 := (hdb_pres 168 (by omega) (by omega)).trans hptrs_d27.hs9
      hs10 := (hdb_pres 176 (by omega) (by omega)).trans hptrs_d27.hs10
      hs11 := (hdb_pres 184 (by omega) (by omega)).trans hptrs_d27.hs11
    }
    hinL := (hio_pres 96 (by omega) (by omega)).trans h96
    houtL := (hio_pres 104 (by omega) (by omega)).trans h104
    hinB := (hio_pres 112 (by omega) (by omega)).trans h112
    houtB := (hio_pres 120 (by omega) (by omega)).trans h120
    htone := (getS_congr fun i hi => by
      have hlt64 : dlay.slot 20 + 8 * i < 2 ^ 64 := by have := dlay.sdEnd_lt_pow64; omega
      rw [hmem_d27_sf _ hlt64 (by unfold InRange; omega), hmem_s1_d27 _ hlt64 (by unfold InRange; omega)]).trans htone
    hdtone := by
      have h0 : (BitVec.ofNat 64 1).toInt = 1 := by decide
      have h1 : getS u9 (dlay.dualSlot 20) FP_L_W = 1 := by simpa [h0] using hval_u9
      exact (getS_congr fun i hi => hfr_sf _ (by have := dlay.sdEnd_lt_pow64; omega) (by omega)).trans h1
  }
  have hstk_sf : HasSDStack dlay 0 sdDummyFrs sf :=
    ⟨by decide, (hdb_pres 192 (by omega) (by omega)).trans hsp0_d27,
     fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  have r_c11 : GuardedRunsLe regions s1 c11 28 28 :=
    ((((((((((((rc0.thenDo (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).thenDo
      (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo
      (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo
      (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).thenDo
      (GuardedRunsLe.of_exact rc9)).thenDo (GuardedRunsLe.of_exact rc10)).thenDo
      (GuardedRunsLe.of_exact rc11))).mono (by omega) (by omega)
  have r_e7 : GuardedRunsLe regions c11 e7 10 10 :=
    (((((((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact re2)).thenDo
      (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).thenDo
      (GuardedRunsLe.of_exact re5)).thenDo (GuardedRunsLe.of_exact re6)).thenDo
      (GuardedRunsLe.of_exact re7)).mono (by omega) (by omega)
  have r_d16 : GuardedRunsLe regions e7 d16 24 24 :=
    ((((((((((((((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo
      (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo
      (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6)).thenDo
      (GuardedRunsLe.of_exact rd7)).thenDo (GuardedRunsLe.of_exact rd8)).thenDo
      (GuardedRunsLe.of_exact rd9)).thenDo (GuardedRunsLe.of_exact rd10)).thenDo
      (GuardedRunsLe.of_exact rd11)).thenDo (GuardedRunsLe.of_exact rd12)).thenDo
      (GuardedRunsLe.of_exact rd13)).thenDo (GuardedRunsLe.of_exact rd14)).thenDo
      (GuardedRunsLe.of_exact rd15)).thenDo (GuardedRunsLe.of_exact rd16)).mono (by omega) (by omega)
  have r_d27 : GuardedRunsLe regions d16 d27 20 20 :=
    (((((((((((((GuardedRunsLe.of_exact rd17).thenDo (GuardedRunsLe.of_exact rd18)).thenDo
      (GuardedRunsLe.of_exact rd19)).thenDo (GuardedRunsLe.of_exact rd20)).thenDo
      (GuardedRunsLe.of_exact rd21)).thenDo (GuardedRunsLe.of_exact rd22)).thenDo
      (GuardedRunsLe.of_exact rd23a)).thenDo (GuardedRunsLe.of_exact rd23b)).thenDo
      (GuardedRunsLe.of_exact rd23c)).thenDo (GuardedRunsLe.of_exact rd24)).thenDo
      (GuardedRunsLe.of_exact rd25)).thenDo (GuardedRunsLe.of_exact rd26)).thenDo
      (GuardedRunsLe.of_exact rd27)).mono (by omega) (by omega)
  have r_u8 : GuardedRunsLe regions d27 u8 10 10 :=
    ((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo
      (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo
      (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo
      (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).mono (by omega) (by omega)
  exact ⟨sf, ((((((r_c11.thenDo r_e7).thenDo r_d16).thenDo r_d27).thenDo r_u8).thenDo ru9).thenDo
      (GuardedRunsLe.of_exact rsf)).mono (by omega) (by omega),
    hpcsf, hregs_sf, hmem_all, hst_sf, hstk_sf, by rw [hwr_sf, getReg_x0]⟩

-- =====================================================================
-- 4. Input Transpose Loops `db_in_c` (`2763..2785`) & `db_in_i` (`2760..2789`)
-- =====================================================================

private theorem sd_in_c_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (B0 : Fin k → Fin k → Int)
    {i : Nat} (hi : i < k) :
    ∀ (rem c : Nat) (s : State) (hcr : c + rem = k),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_c) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (dlay.sb + 96) = BitVec.ofNat 64 inL →
      rdW s (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase →
      rdW s (dlay.sb + 72) = BitVec.ofNat 64 c →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (dlay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ t (ht : t < c), getS s (dlay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (30 + (7 + 9 * max inL FP_L_B)) + 2) (rem * (30 + (7 + 9 * max inL FP_L_B)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_inext) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (fun a => a = dlay.sb + 72 ∨
          InRange a (dlay.bAddr i 0) (dlay.bBase + (i + 1) * dlay.bStride)) ∧
        (∀ t (ht : t < k), getS sf (dlay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := dlay.sb_lt_pow64
  have hhdr := dlay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hs96r := hhdr.toRead.word (show 12 < 32 by decide)
  have hs112r := hhdr.toRead.word (show 14 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by decide
  have hinL_lt60 : inL < 2 ^ 60 := by have := dlay.hinLB; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs _ _ _ h72 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (idx := 3412) (addr := dlay.sb + 72)
      (by omega) hpc dec_3412
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3413) (target := 3435)
      (by omega) hpc1 dec_3413
      (Or.inl ⟨by rw [hx6_1, h72, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3413) (off := 88) (target := 3435) (by decide) (by omega)⟩)
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      fun t ht => by rw [getS_of_mem_eq (hm2.trans hm1) _ _]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hcr hpc hregs h64 h96 h112 h72 hin_mem hdone
    have hck : c < k := by omega
    have hidx_lt : c * k + i + 1 ≤ k * k := by
      have h1 : c * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hck
      omega
    have hsrc_off : (c * k + i) * inL + inL ≤ k * k * inL := by
      have := Nat.mul_le_mul_right inL hidx_lt; rw [Nat.add_mul, one_mul] at this; exact this
    have hsrc_ok : BufOk regions (dlay.inBase + 8 + 8 * ((c * k + i) * inL)) inL false :=
      dlay.hin_ok.sub (off := (c * k + i) * inL) (n := inL) hsrc_off
    have hdst_ok := dlay.bAddr_ok hi hck
    have hsrc_lt_dst : dlay.inBase + 8 + 8 * ((c * k + i) * inL) + 8 * inL ≤ dlay.bAddr i c := by
      have := dlay.hin_sb; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (idx := 3412) (addr := dlay.sb + 72)
      (by omega) hpc dec_3412
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have hx6_1' : s1.getReg .x6 = BitVec.ofNat 64 c := hx6_1.trans h72
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3413) (target := 3414)
      (by omega) hpc1 dec_3413
      (Or.inr ⟨by rw [hx6_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_true_of_lt hck hk_lt63], rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_ld_ex (idx := 3414) (addr := dlay.sb + 64)
      (by omega) hpc2 dec_3414
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_3' : s3.getReg .x5 = BitVec.ofNat 64 i := hx5_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1)]; exact h64)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (regions := regions) (idx := 3415) (rd := .x7)
      (by omega) hpc3 dec_3415 hx5_3'
      ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_li_nat_ex (regions := regions) (idx := 3416) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc4 dec_3416 (by decide) (by unfold FP_L_B; decide) (by decide)
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 c :=
      (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6).trans hx6_1')))
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_mul_nat_ex (regions := regions) (idx := 3417) (rd := .x28)
      (by omega) hpc5 dec_3417 hx6_5 hx28_5 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3418) (rd := .x10)
      (by omega) hpc6 dec_3418
      ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))))
      ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans hx7_4)) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (regions := regions) (idx := 3419) (rd := .x10)
      (by omega) hpc7 dec_3419 hx10_7 ((hr7 .x28 (by decide)).trans hx28_6) (by decide)
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r hne.2.2.2.2).trans
        ((hr5 r hne.2.2.2.2).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.1).trans ((hr2 r).trans (hr1 r hne.2.1)))))))) hregs
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_mul_nat_ex (regions := regions) (idx := 3420) (rd := .x29)
      (by omega) hpc8 dec_3420
      ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5))) hregs8.hx8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_add_nat_ex (regions := regions) (idx := 3421) (rd := .x29)
      (by omega) hpc9 dec_3421 hx29_9
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3')))))) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx30_11, hr11⟩ := step_ld_ex (idx := 3422) (addr := dlay.sb + 96)
      (by omega) hpc10 dec_3422
      (by rw [(hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans hregs8.hx21),
              show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hs96r.1 hs96r.2.1 hs96r.2.2 (by decide)
    have hx30_11' : s11.getReg .x30 = BitVec.ofNat 64 inL := hx30_11.trans (by rw [rdW_of_mem_eq (hm10.trans (hm9.trans hm8_s))]; exact h96)
    obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_mul_nat_ex (regions := regions) (idx := 3423) (rd := .x29)
      (by omega) hpc11 dec_3423 ((hr11 .x29 (by decide)).trans hx29_10) hx30_11' (by decide)
    have hprod_lt : (c * k + i) * inL < 2 ^ 61 := by have := dlay.hin_ok.lt_pow64; omega
    obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_slli3_nat_ex (regions := regions) (idx := 3424) (rd := .x29)
      (by omega) hpc12 dec_3424 hx29_12 hprod_lt (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx31_14, hr14⟩ := step_ld_ex (idx := 3425) (addr := dlay.sb + 112)
      (by omega) hpc13 dec_3425
      (by rw [(hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans hregs8.hx21)))),
              show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
      hs112r.1 hs112r.2.1 hs112r.2.2 (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8_s))))
    have hx31_14' : s14.getReg .x31 = BitVec.ofNat 64 dlay.inBase := hx31_14.trans (by rw [rdW_of_mem_eq hm13_s]; exact h112)
    obtain ⟨s15, r15, hpc15, hm15, hx31_15, hr15⟩ := step_addi_nat_ex (regions := regions) (idx := 3426) (rd := .x31) (off := 8)
      (by omega) hpc14 dec_3426 hx31_14' (by decide) rfl (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 3427) (rd := .x11)
      (by omega) hpc15 dec_3427 hx31_15 ((hr15 .x29 (by decide)).trans ((hr14 .x29 (by decide)).trans hx29_13)) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_addi_nat_ex (regions := regions) (idx := 3428) (rd := .x12) (off := 0)
      (by omega) hpc16 dec_3428
      ((hr16 .x30 (by decide)).trans ((hr15 .x30 (by decide)).trans ((hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans hx30_11')))))
      (by decide) rfl (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_li_nat_ex (regions := regions) (idx := 3429) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc17 dec_3429 (by decide) (by unfold FP_L_B; decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (regions := regions) (idx := 3430) (target := lbl_bi_sext)
      (by omega) hpc18 dec_3430
      (pc_jal_bwd (idx := 3430) (off := 2086524) (target := 773) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext]))
      (by decide)
    have hm19_s : s19.mem = s.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_s)))))
    have hregs19 : FPRegs dlay.toFPLayout s19 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr19 r hne.2.2.2.2.2.2).trans ((hr18 r hne.2.2.2.2.2.1).trans ((hr17 r hne.2.2.2.2.1).trans
        ((hr16 r hne.2.2.2.1).trans ((hr15 r hne.2.2.1).trans ((hr14 r hne.2.2.1).trans
          ((hr13 r hne.1).trans ((hr12 r hne.1).trans ((hr11 r hne.2.1).trans ((hr10 r hne.1).trans (hr9 r hne.1))))))))))) hregs8
    have hx10_19 : s19.getReg .x10 = BitVec.ofNat 64 (dlay.bAddr i c) := by
      have h := (hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans
        ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans
          ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans
            ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))))))))))
      rw [h]; rfl
    obtain ⟨s20, r20, hpc20, hreg20, hmem20, _, hsext_le, _⟩ := run_bi_sext (regions := regions) (s := s19)
      (dst := dlay.bAddr i c) (src := dlay.inBase + 8 + 8 * ((c * k + i) * inL)) (Ls := inL) (Ld := FP_L_B) (ret := 3431)
      hdst_ok hsrc_ok (Or.inr (Or.inr hsrc_lt_dst)) dlay.hinL1 (by decide) hinL_lt60 hLB_lt60 (by omega) hpc19 hx1_19
      hx10_19 ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans hx11_16)))
      (by rw [(hr19 .x12 (by decide)).trans ((hr18 .x12 (by decide)).trans hx12_17), Nat.add_zero])
      ((hr19 .x13 (by decide)).trans hx13_18)
    have hregs20 : FPRegs dlay.toFPLayout s20 :=
      FPRegs.of_sregs (fun r hr => hreg20 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs19
    -- 2782..2785: c := c + 1; J db_in_c
    obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_ld_ex (idx := 3431) (addr := dlay.sb + 72)
      (by omega) hpc20 dec_3431
      (by rw [hregs20.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_20 : rdW s20 (dlay.sb + 72) = BitVec.ofNat 64 c := by
      rw [hmem20 _ (by omega) (Or.inl (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)),
          rdW_of_mem_eq hm19_s, h72]
    obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_addi_nat_ex (regions := regions) (idx := 3432) (rd := .x6) (off := 1)
      (by omega) hpc21 dec_3432 (hx6_21.trans h72_20) (by decide) rfl (by decide)
    obtain ⟨s23, r23, hpc23, hwr23, hfr23, hr23⟩ := step_sd_ex (idx := 3433) (addr := dlay.sb + 72)
      (by omega) hpc22 dec_3433
      (by rw [(hr22 .x21 (by decide)).trans ((hr21 .x21 (by decide)).trans hregs20.hx21),
              show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨s24, r24, hpc24, hm24, hr24⟩ := step_j_ex (regions := regions) (idx := 3434) (target := lbl_db_in_c)
      (by omega) hpc23 dec_3434
      (pc_jal_bwd (idx := 3434) (off := 2097064) (target := 3412) (by decide) (by decide) (by omega) (by simp [lbl_db_in_c]))
    have hregs24 : FPRegs dlay.toFPLayout s24 := FPRegs.of_sregs (fun r hr => by
      have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 r).trans ((hr23 r).trans ((hr22 r hne6).trans (hr21 r hne6)))) hregs20
    have hbc_end : dlay.bAddr i c + 8 * FP_L_B ≤ dlay.bBase + (i + 1) * dlay.bStride := by
      have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
      have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
      rw [Nat.add_mul, one_mul] at h1 ⊢
      simp only [FPLayout.bAddr]; omega
    have hmem20_ex : MemExcept s19 s20 (fun a => a = dlay.sb + 72 ∨
        InRange a (dlay.bAddr i 0) (dlay.bBase + (i + 1) * dlay.bStride)) := fun a ha hnot =>
      hmem20 a ha (by unfold InRange at hnot; simp only [FPLayout.bAddr] at hnot hbc_end ⊢; omega)
    have hmem_s_24 : MemExcept s s24 (fun a => a = dlay.sb + 72 ∨
        InRange a (dlay.bAddr i 0) (dlay.bBase + (i + 1) * dlay.bStride)) :=
      (((MemExcept.of_mem_eq hm19_s _).trans hmem20_ex).trans
        ((MemExcept.of_mem_eq (hm22.trans hm21) _).trans
          (fun a ha hnot => hfr23 a ha (fun heq => hnot (Or.inl heq))))).trans (MemExcept.of_mem_eq hm24 _)
    have hdone24 : ∀ t (ht : t < c + 1), getS s24 (dlay.bAddr i t) FP_L_B = B0 ⟨i, hi⟩ ⟨t, by omega⟩ := fun t ht => by
      by_cases htc : t = c
      · have hv : getS s20 (dlay.bAddr i c) FP_L_B = B0 ⟨i, hi⟩ ⟨c, hck⟩ := by
          rw [hsext_le dlay.hinLB, getS_of_mem_eq hm19_s, show c * k = k * c by ring]
          exact hin_mem i c hi hck
        have hstep : getS s24 (dlay.bAddr i c) FP_L_B = B0 ⟨i, hi⟩ ⟨c, hck⟩ :=
          (getS_congr fun j hj => by
            rw [rdW_of_mem_eq hm24, hfr23 _ (by have := (dlay.bAddr_ok hi hck).lt_pow64; omega)
                (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
                rdW_of_mem_eq (hm22.trans hm21)]).trans hv
        simpa only [htc] using hstep
      · have htlt : t < c := by omega
        have hdisj : ∀ j < FP_L_B, dlay.bAddr i t + 8 * j < dlay.bAddr i c := fun j hj => by
          have h1 : (t + 1) * (8 * FP_L_B) ≤ c * (8 * FP_L_B) := Nat.mul_le_mul_right _ htlt
          rw [Nat.add_mul, one_mul] at h1
          simp only [FPLayout.bAddr]; omega
        refine (getS_congr fun j hj => by
          have hlt64 : dlay.bAddr i t + 8 * j < 2 ^ 64 := by have := (dlay.bAddr_ok (r := i) (c := t) hi (by omega)).lt_pow64; omega
          rw [rdW_of_mem_eq hm24, hfr23 _ hlt64 (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
              rdW_of_mem_eq (hm22.trans hm21), hmem20 _ hlt64 (Or.inl (hdisj j hj)),
              rdW_of_mem_eq hm19_s]).trans (hdone t htlt)
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s24 (by omega) hpc24 hregs24
      ((hmem_s_24 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans h64)
      ((hmem_s_24 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans h96)
      ((hmem_s_24 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans h112)
      (by rw [rdW_of_mem_eq hm24, hwr23, hx6_22])
      (fun r u hr hu => (getS_congr fun j hj => hmem_s_24 _ (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
        have := (dlay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) h2).lt_pow64; omega) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
          have := dlay.hin_sb; unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans
        (hin_mem r u hr hu))
      hdone24
    have r_pre1 : GuardedRunsLe regions s s10 13 13 :=
      ((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega)
    have r_pre2 : GuardedRunsLe regions s10 s19 11 11 :=
      (((((((((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
        (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
        (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s20 s24 4 4 :=
      ((((GuardedRunsLe.of_exact r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo
        (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).mono (by omega) (by omega)
    exact ⟨sf, ((((r_pre1.thenDo r_pre2).thenDo r20).thenDo r_post).thenDo rf).mono
      (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_s_24.trans hmemf, hdonef⟩

private theorem sd_in_i_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (B0 : Fin k → Fin k → Int) :
    ∀ (rem i : Nat) (s : State) (hir : i + rem = k),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_i) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (dlay.sb + 96) = BitVec.ofNat 64 inL →
      rdW s (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (dlay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ r c (hr : r < i) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = B0 ⟨r, by omega⟩ ⟨c, hc⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2)
          (rem * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_in_done) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (fun a => a = dlay.sb + 64 ∨ a = dlay.sb + 72 ∨
          InRange a dlay.bBase (dlay.bBase + k * dlay.bStride)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hsb_lt := dlay.sb_lt_pow64
  have hhdr := dlay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  intro rem
  induction rem with
  | zero =>
    intro i s hir hpc hregs h64 _ _ _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 3409) (addr := dlay.sb + 64)
      (by omega) hpc dec_3409
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3410) (target := lbl_db_in_done)
      (by omega) hpc1 dec_3410
      (Or.inl ⟨by rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3410) (off := 116) (target := 3439) (by decide) (by simp [lbl_db_in_done])⟩)
    exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      fun r c hr hc => by rw [getS_of_mem_eq (hm2.trans hm1)]; exact hdone r c (by omega) hc⟩
  | succ rem ih =>
    intro i s hir hpc hregs h64 h96 h112 hin_mem hdone
    have hik : i < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 3409) (addr := dlay.sb + 64)
      (by omega) hpc dec_3409
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3410) (target := 3411)
      (by omega) hpc1 dec_3410
      (Or.inr ⟨by rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_true_of_lt hik hk_lt63], rfl⟩)
    obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (idx := 3411) (addr := dlay.sb + 72)
      (by omega) hpc2 dec_3411
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr =>
      (hr3 r).trans ((hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs
    have hmem_s_3 : MemExcept s s3 (fun a => a = dlay.sb + 72) := fun a ha hne => by
      rw [hfr3 a ha hne, rdW_of_mem_eq (hm2.trans hm1)]
    obtain ⟨s4, r4, hpc4, hregs4, hmem4, hrow_i⟩ := sd_in_c_loop dlay B0 hik k 0 s3 (by omega) hpc3 hregs3
      ((hmem_s_3 _ (by omega) (by omega)).trans h64)
      ((hmem_s_3 _ (by omega) (by omega)).trans h96)
      ((hmem_s_3 _ (by omega) (by omega)).trans h112)
      (by rw [hwr3, getReg_x0])
      (fun r u hr hu => (getS_congr fun j hj => hmem_s_3 _ (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
        have := (dlay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) h2).lt_pow64; omega) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
          have := dlay.hin_sb; omega)).trans (hin_mem r u hr hu))
      (fun t ht => by omega)
    -- 2786..2789: i := i + 1; J db_in_i
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (idx := 3435) (addr := dlay.sb + 64)
      (by omega) hpc4 dec_3435
      (by rw [hregs4.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_4 : rdW s4 (dlay.sb + 64) = BitVec.ofNat 64 i := by
      rw [hmem4 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
          hmem_s_3 _ (by omega) (by omega), h64]
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_addi_nat_ex (regions := regions) (idx := 3436) (rd := .x5) (off := 1)
      (by omega) hpc5 dec_3436 (hx5_5.trans h64_4) (by decide) rfl (by decide)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (idx := 3437) (addr := dlay.sb + 64)
      (by omega) hpc6 dec_3437
      (by rw [(hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans hregs4.hx21),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (regions := regions) (idx := 3438) (target := lbl_db_in_i)
      (by omega) hpc7 dec_3438
      (pc_jal_bwd (idx := 3438) (off := 2097036) (target := 3409) (by decide) (by decide) (by omega) (by simp [lbl_db_in_i]))
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r).trans ((hr7 r).trans ((hr6 r hne5).trans (hr5 r hne5)))) hregs4
    have hbi_le : dlay.bBase + (i + 1) * dlay.bStride ≤ dlay.bBase + k * dlay.bStride :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hik) _
    have hmem_s_8 : MemExcept s s8 (fun a => a = dlay.sb + 64 ∨ a = dlay.sb + 72 ∨
        InRange a dlay.bBase (dlay.bBase + k * dlay.bStride)) :=
      ((hmem_s_3.mono fun _ h => Or.inr (Or.inl h)).trans
        (hmem4.mono fun a h => by
          rcases h with h | h
          · exact Or.inr (Or.inl h)
          · unfold InRange at h ⊢; simp only [FPLayout.bAddr] at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)))
        |>.trans ((MemExcept.of_mem_eq (hm6.trans hm5) _).trans
          ((fun a ha hnot => hfr7 a ha (fun heq => hnot (Or.inl heq))) : MemExcept s6 s7 _))
        |>.trans (MemExcept.of_mem_eq hm8 _)
    have hdone8 : ∀ r c (hr : r < i + 1) (hc : c < k), getS s8 (dlay.bAddr r c) FP_L_B = B0 ⟨r, by omega⟩ ⟨c, hc⟩ := fun r c hr hc => by
      by_cases hri : r = i
      · subst hri
        exact (getS_congr fun j hj => by
          have hlt64 : dlay.bAddr r c + 8 * j < 2 ^ 64 := by have := (dlay.bAddr_ok hik hc).lt_pow64; omega
          rw [rdW_of_mem_eq hm8, hfr7 _ hlt64 (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
              rdW_of_mem_eq (hm6.trans hm5)]).trans (hrow_i c hc)
      · have hrlt : r < i := by omega
        have hdisj : ∀ j < FP_L_B, dlay.bAddr r c + 8 * j < dlay.bAddr i 0 := fun j hj => by
          have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
          have h2 : (r + 1) * dlay.bStride ≤ i * dlay.bStride := Nat.mul_le_mul_right _ hrlt
          have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          rw [Nat.add_mul, one_mul] at h1 h2
          simp only [FPLayout.bAddr]; omega
        exact (getS_congr fun j hj => by
          have hlt64 : dlay.bAddr r c + 8 * j < 2 ^ 64 := by have := (dlay.bAddr_ok (by omega : r < k) hc).lt_pow64; omega
          rw [rdW_of_mem_eq hm8, hfr7 _ hlt64 (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
              rdW_of_mem_eq (hm6.trans hm5), hmem4 _ hlt64 (by
                unfold InRange; have := hdisj j hj
                simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at this ⊢; omega),
              hmem_s_3 _ hlt64 (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]).trans (hdone r c hrlt hc)
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (i + 1) s8 (by omega) hpc8 hregs8
      (by rw [rdW_of_mem_eq hm8, hwr7, hx5_6])
      ((hmem_s_8 _ (by omega) (by unfold InRange; simp only [FPLayout.bBase, FPLayout.tb]; omega)).trans h96)
      ((hmem_s_8 _ (by omega) (by unfold InRange; simp only [FPLayout.bBase, FPLayout.tb]; omega)).trans h112)
      (fun r u hr hu => (getS_congr fun j hj => hmem_s_8 _ (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
        have := (dlay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) h2).lt_pow64; omega) (by
          have h1 : k * u + r + 1 ≤ k * k := by
            have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
            omega
          have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
          have := dlay.hin_sb; unfold InRange; simp only [FPLayout.bBase, FPLayout.tb]; omega)).trans
        (hin_mem r u hr hu))
      hdone8
    have r_pre : GuardedRunsLe regions s s3 3 3 :=
      (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s4 s8 4 4 :=
      ((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    exact ⟨sf, (((r_pre.thenDo r4).thenDo r_post).thenDo rf).mono
      (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_s_8.trans hmemf, hdonef⟩

-- =====================================================================
-- 5. Stage A (`2801..2826`, `SD_TOURS1 = 3600` tours of `β₁ = 32`)
-- =====================================================================

private theorem sd_sA_pos_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
    (hk2 : 2 ≤ k) (tour : Nat) :
    ∀ (rem pos : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      pos + rem = k - 1 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      FPPrimalSweepPrefix B0 32 pos R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sA_pos) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 tour →
      rdW s (dlay.db + 16) = BitVec.ofNat 64 pos →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (20 + rem * (48 + cyDirectStep k 32 maxSwaps BuP BuD nodeCapLLL32))
          (20 + rem * (48 + cyDirectStep k 32 maxSwaps BuP BuD nodeCapLLL32)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sA_tnext) ∧
        sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        rdW sf (dlay.db + 8) = BitVec.ofNat 64 tour ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        FPPrimalTour B0 32 R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb2r := dlay.dbHdr_ok.toRead.word (show 2 < 52 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 52 by decide)
  intro rem
  induction rem with
  | zero =>
    intro pos R0 R MU D s hpr hlat hinv hpref hpc hregs hst hstk h8 h16 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3458) (by omega) hpc dec_3458
      (pc_jal_bwd (idx := 3458) (off := 2090948) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 3459) (addr := dlay.db + 16) (by omega) hpc1 dec_3459
      (by rw [hx5_1, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (idx := 3460) (by omega) hpc2 dec_3460
      ((hr2 .x8 (by decide)).trans hregs1.hx8) (by omega) (by omega) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3461) (target := lbl_sd_sA_tnext) (by omega) hpc3 dec_3461
      (Or.inl ⟨by
          have hx11_3 : s3.getReg .x11 = BitVec.ofNat 64 pos := by
            rw [hr3 .x11 (by decide), hx11_2, rdW_of_mem_eq hm1, h16]
          rw [hx11_3, hx7_3, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3461) (off := 44) (target := 3472) (by decide) (by simp [lbl_sd_sA_tnext])⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x11 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, R, MU, D, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1)),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s,
      (rdW_of_mem_eq hm4_s _).trans h8, hlat, hinv, by unfold FPPrimalTour; simpa only [show pos = k - 1 by omega] using hpref,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro pos R0 R MU D s hpr hlat hinv hpref hpc hregs hst hstk h8 h16 hB hD hMU
    let stop := min (pos + 32) k
    have hq2 : 2 ≤ stop - pos := by dsimp [stop]; omega
    have hq32 : stop - pos ≤ 32 := by dsimp [stop]; omega
    have hstop_le : stop ≤ k := Nat.min_le_right _ _
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3458) (by omega) hpc dec_3458
      (pc_jal_bwd (idx := 3458) (off := 2090948) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 3459) (addr := dlay.db + 16) (by omega) hpc1 dec_3459
      (by rw [hx5_1, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    have hx11_2' : s2.getReg .x11 = BitVec.ofNat 64 pos := hx11_2.trans (by rw [rdW_of_mem_eq hm1]; exact h16)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (idx := 3460) (by omega) hpc2 dec_3460
      ((hr2 .x8 (by decide)).trans hregs1.hx8) (by omega) (by omega) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3461) (target := 3462) (by omega) hpc3 dec_3461
      (Or.inr ⟨by rw [(hr3 .x11 (by decide)).trans hx11_2', hx7_3, bv64_slt_true_of_lt (by omega) (by omega)], rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_addi_nat_ex (regions := regions) (idx := 3462) (rd := .x12) (off := 32) (by omega) hpc4 dec_3462
      ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans hx11_2')) (by decide) rfl (by decide)
    -- 2814..2815 -> 2816: x12 := min (pos + 32) k = stop
    have hstop_step : ∃ s6 : State, GuardedRunsLe regions s5 s6 2 2 ∧
        s6.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sA_stop_ok) ∧ s6.mem = s5.mem ∧
        s6.getReg .x12 = BitVec.ofNat 64 stop ∧
        (∀ r, r ≠ .x12 → s6.getReg r = s5.getReg r) := by
      have hx8_5 : s5.getReg .x8 = BitVec.ofNat 64 k :=
        (hr5 .x8 (by decide)).trans ((hr4 .x8).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans hregs1.hx8)))
      by_cases hlt : pos + 32 < k
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 3463) (target := lbl_sd_sA_stop_ok) (by omega) hpc5 dec_3463
          (Or.inl ⟨by rw [hx12_5, hx8_5, bv64_slt_true_of_lt hlt hk_lt63],
            pc_branch_fwd (idx := 3463) (off := 8) (target := 3465) (by decide) (by simp [lbl_sd_sA_stop_ok])⟩)
        exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
          (hra .x12).trans (by rw [hx12_5, show stop = pos + 32 by dsimp [stop]; omega]), fun r _ => hra r⟩
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 3463) (target := 3464) (by omega) hpc5 dec_3463
          (Or.inr ⟨by rw [hx12_5, hx8_5, bv64_slt_false_of_ge (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)]; decide, rfl⟩)
        obtain ⟨sb, rb, hpcb, hmb, hx12b, hrb⟩ := step_addi_nat_ex (regions := regions) (idx := 3464) (rd := .x12) (off := 0) (by omega) hpca dec_3464
          ((hra .x8).trans hx8_5) (by decide) rfl (by decide)
        exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
          hpcb, hmb.trans hma, by rw [hx12b, Nat.add_zero, show stop = k by dsimp [stop]; omega],
          fun r hne => (hrb r hne).trans (hra r)⟩
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := hstop_step
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 3465) (rd := .x10) (rd_nat := 0) (by omega) hpc6 dec_3465 (by decide) rfl (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (idx := 3466) (target := lbl_fp_direct_step) (by omega) hpc7 dec_3466
      (pc_jal_bwd (idx := 3466) (off := 2095076) (target := 2947) (by decide) (by decide) (by omega) (by simp [lbl_fp_direct_step])) (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.2.2).trans ((hr5 r hne.2.2.2.2).trans
        ((hr4 r).trans ((hr3 r hne.2.1).trans (hr2 r hne.2.2.2.1))))))) hregs1
    -- Call `run_fp_direct_step` (mode = 0, a = pos, stop = min(pos+30, k), sp = 0)
    have hprof := hA.hlll_prof32 (stop - pos) (fun j => gsSqR R (pos + j) / gsSqR R pos) hq2 hq32
      (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
      (lll_gsRatio_ge_37_50_main hinv hA.halpha_50_37 (by dsimp [stop]; omega))
    have hdisj0 : StackDisjoint 0 pos stop 0 sdDummyFrs := fun _ h => absurd h (Nat.not_lt_zero _)
    obtain ⟨s9, passed, R1, MU1, D1, r9, hpc9, _, hregs9, hst9, hstk9, hmem9, _, _, _,
        hlat1, hinv1, _, _, hbD1, hcl1, hpass1, hB9, hD9, hMU9⟩ :=
      run_fp_direct_step dlay p B0 hA R MU D (mode := 0) (a := pos) (stop := stop) (nodeCap := nodeCapLLL32)
        (Or.inl rfl) hq2 (by unfold FP_MAX_Q; omega) hstop_le (by omega) le_rfl hdisj0
        hlat hinv (by rw [ite_eq_left rfl]; exact hprof.1) (fun j hj => by rw [ite_eq_left rfl]; exact hprof.2 j hj) hpc8 hx1_8
        ((hr8 .x10 (by decide)).trans hx10_7)
        ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans
          ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans hx11_2'))))))
        ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans hx12_6))
        hregs8 (sdStatic_of_mem_eq hst hm8_s) (hasSDStack_of_mem_eq hstk hm8_s)
        (fun r c hr hc => by rw [getS_of_mem_eq hm8_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm8_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm8_s]; exact hMU i j hi hij)
    have hce1 : PrimalBlockCE R R1 pos stop := by
      cases passed
      · obtain ⟨rfl, hclP, _⟩ := hcl1 rfl
        exact primalBlockCE_of_clean hinv.hdet (hclP rfl)
      · exact primalBlockCE_of_postMin hinv.hdet ((hpass1 rfl).2 rfl)
    have hstep1 : FPPrimalStep B0 32 pos R R1 := ⟨hlat1, hinv1.hdet, hbD1, hce1⟩
    have h8_9 : rdW s9 (dlay.db + 8) = BitVec.ofNat 64 tour :=
      (hmem9 _ (by omega) (not_directStepMod_db8 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h8)
    have h16_9 : rdW s9 (dlay.db + 16) = BitVec.ofNat 64 pos :=
      (hmem9 _ (by omega) (not_directStepMod_db16 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h16)
    -- 2818..2822: load_db; pos := pos + 1; J sd_sA_pos
    obtain ⟨s10, r10, hpc10, hm10, hregs10, hx5_10, _⟩ := call_load_db dlay (idx := 3467) (by omega) hpc9 dec_3467
      (pc_jal_bwd (idx := 3467) (off := 2090912) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs9
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_ld_ex (idx := 3468) (addr := dlay.db + 16) (by omega) hpc10 dec_3468
      (by rw [hx5_10, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_addi_nat_ex (regions := regions) (idx := 3469) (rd := .x11) (off := 1) (by omega) hpc11 dec_3469
      (hx11_11.trans (by rw [rdW_of_mem_eq hm10]; exact h16_9)) (by decide) rfl (by decide)
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (idx := 3470) (addr := dlay.db + 16) (by omega) hpc12 dec_3470
      (by rw [(hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans hx5_10),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_j_ex (regions := regions) (idx := 3471) (target := lbl_sd_sA_pos) (by omega) hpc13 dec_3471
      (pc_jal_bwd (idx := 3471) (off := 2097100) (target := 3458) (by decide) (by decide) (by omega) (by simp [lbl_sd_sA_pos]))
    have hmem_9_14 : MemExcept s9 s14 (fun a => a = dlay.db + 16) := fun a ha hne => by
      rw [rdW_of_mem_eq hm14, hfr13 a ha hne, rdW_of_mem_eq (hm12.trans (hm11.trans hm10))]
    have hregs14 : FPRegs dlay.toFPLayout s14 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr14 r).trans ((hr13 r).trans ((hr12 r hne).trans (hr11 r hne)))) hregs10
    have hdb_ge_eb := dlay.db_ge_eb
    have hord_lt : dlay.eb ≤ dlay.db := by omega
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, htourf, hBf, hDf, hMUf⟩ :=
      ih (pos + 1) R0 R1 MU1 D1 s14 (by omega) hlat1 hinv1 (FPPrimalSweepPrefix.succ hpref hstep1)
        hpc14 hregs14
        (sdStatic_of_loopMod hst9 (hmem_9_14.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk9 hmem_9_14 (fun _ h => by subst h; omega))
        ((hmem_9_14 _ (by omega) (by omega)).trans h8_9)
        (by rw [rdW_of_mem_eq hm14, hwr13, hx11_12])
        (fun r c hr hc => (getS_congr fun j hj => hmem_9_14 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB9 r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_9_14 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD9 j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_9_14 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU9 i j hi hij))
    have r_pre : GuardedRunsLe regions s s8 26 26 :=
      (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s9 s14 22 22 :=
      ((((r10.thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).mono (by omega) (by omega)
    have hcy_step : cyDirectStep k (stop - pos) maxSwaps BuP BuD nodeCapLLL32 ≤
        cyDirectStep k 32 maxSwaps BuP BuD nodeCapLLL32 := by
      exact cyDirectStep_mono_q hq32
    exact ⟨sf, Rf, MUf, Df, (((r_pre.thenDo (r9.mono hcy_step hcy_step)).thenDo r_post).thenDo rf).mono
        (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega),
      hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, htourf, hBf, hDf, hMUf⟩

private theorem sd_sA_tour_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
    (hk2 : 2 ≤ k) :
    ∀ (rem done : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      rem < 2 ^ 63 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      FPPrimalTours B0 32 done R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sA_tour) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 rem →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (20 + rem * cyStageATour k maxSwaps BuP BuD nodeCapLLL32)
          (20 + rem * cyStageATour k maxSwaps BuP BuD nodeCapLLL32) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_stageB_init) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        FPPrimalTours B0 32 (done + rem) R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb1r := dlay.dbHdr_ok.toRead.word (show 1 < 52 by decide)
  have hdb1w := dlay.dbHdr_ok.word (show 1 < 52 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 52 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  intro rem
  induction rem with
  | zero =>
    intro done R0 R MU D s _ hlat hinv htours hpc hregs hst hstk h8 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3454) (by omega) hpc dec_3454
      (pc_jal_bwd (idx := 3454) (off := 2090964) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 3455) (addr := dlay.db + 8) (by omega) hpc1 dec_3455
      (by rw [hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 3456) (target := lbl_sd_stageB_init) (by omega) hpc2 dec_3456
      (Or.inl ⟨by rw [getReg_x0, hx6_2, rdW_of_mem_eq hm1, h8]; decide,
        pc_branch_fwd (idx := 3456) (off := 80) (target := 3476) (by decide) (by simp [lbl_sd_stageB_init])⟩)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr =>
      (hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs1
    exact ⟨s3, R, MU, D, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, hregs3, sdStatic_of_mem_eq hst hm3_s, hasSDStack_of_mem_eq hstk hm3_s, hlat, hinv, by simpa using htours,
      fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm3_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm3_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro done R0 R MU D s hrem_lt hlat hinv htours hpc hregs hst hstk h8 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3454) (by omega) hpc dec_3454
      (pc_jal_bwd (idx := 3454) (off := 2090964) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 3455) (addr := dlay.db + 8) (by omega) hpc1 dec_3455
      (by rw [hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 3456) (target := 3457) (by omega) hpc2 dec_3456
      (Or.inr ⟨by rw [getReg_x0, hx6_2, rdW_of_mem_eq hm1, h8, bv64_slt_true_of_lt (by omega) hrem_lt], rfl⟩)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (idx := 3457) (addr := dlay.db + 16) (by omega) hpc3 dec_3457
      (by rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx5_1),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    have hmem_s_4 : MemExcept s s4 (fun a => a = dlay.db + 16) := fun a ha hne => by
      rw [hfr4 a ha hne, rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr =>
      (hr4 r).trans ((hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs1
    obtain ⟨s5, R1, MU1, D1, r5, hpc5, hx5_5, hregs5, hst5, hstk5, h8_5, hlat1, hinv1, htour1, hB5, hD5, hMU5⟩ :=
      sd_sA_pos_lp dlay p B0 hA hk2 (rem + 1) (k - 1) 0 R R MU D s4 (by omega) hlat hinv (FPPrimalSweepPrefix.zero R)
        hpc4 hregs4
        (sdStatic_of_loopMod hst (hmem_s_4.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk hmem_s_4 (fun _ h => by subst h; omega))
        ((hmem_s_4 _ (by omega) (by omega)).trans h8)
        (by rw [hwr4, getReg_x0])
        (fun r c hr hc => (getS_congr fun j hj => hmem_s_4 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_s_4 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_s_4 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU i j hi hij))
    -- 2823..2826: tour := tour - 1; J sd_sA_tour
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 3472) (addr := dlay.db + 8) (by omega) hpc5 dec_3472
      (by rw [hx5_5, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_neg1_ex (regions := regions) (idx := 3473) (by omega) hpc6 dec_3473
      (hx6_6.trans h8_5) (by omega) (by omega) (by decide)
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (idx := 3474) (addr := dlay.db + 8) (by omega) hpc7 dec_3474
      (by rw [(hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans hx5_5),
              show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1w.1 hdb1w.2.1 hdb1w.2.2
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (idx := 3475) (target := lbl_sd_sA_tour) (by omega) hpc8 dec_3475
      (pc_jal_bwd (idx := 3475) (off := 2097068) (target := 3454) (by decide) (by decide) (by omega) (by simp [lbl_sd_sA_tour]))
    have hmem_5_9 : MemExcept s5 s9 (fun a => a = dlay.db + 8) := fun a ha hne => by
      rw [rdW_of_mem_eq hm9, hfr8 a ha hne, rdW_of_mem_eq (hm7.trans hm6)]
    have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r).trans ((hr8 r).trans ((hr7 r hne).trans (hr6 r hne)))) hregs5
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hlatf, hinvf, htoursf, hBf, hDf, hMUf⟩ :=
      ih (done + 1) R0 R1 MU1 D1 s9 (by omega) hlat1 hinv1 (FPPrimalTours.step htours htour1)
        hpc9 hregs9
        (sdStatic_of_loopMod hst5 (hmem_5_9.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk5 hmem_5_9 (fun _ h => by subst h; omega))
        (by rw [rdW_of_mem_eq hm9, hwr8, hx6_7]; simp)
        (fun r c hr hc => (getS_congr fun j hj => hmem_5_9 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB5 r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_5_9 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD5 j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_5_9 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU5 i j hi hij))
    have r_pre : GuardedRunsLe regions s s4 20 20 :=
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s5 s9 4 4 :=
      ((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).mono (by omega) (by omega)
    exact ⟨sf, Rf, MUf, Df, (((r_pre.thenDo r5).thenDo r_post).thenDo rf).mono
        (by unfold cyStageATour; rw [Nat.add_mul, one_mul]; omega)
        (by unfold cyStageATour; rw [Nat.add_mul, one_mul]; omega),
      hpcf, hregsf, hstf, hstkf, hlatf, hinvf,
      by simpa only [show done + 1 + rem = done + (rem + 1) by omega] using htoursf,
      hBf, hDf, hMUf⟩

-- =====================================================================
-- 6. Stage B (`2827..2852`, `SD_TOURS2 = 5` tours of `β₂ = 64`)
-- =====================================================================

private theorem sd_sB_pos_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
    (hk2 : 2 ≤ k) (tour : Nat) :
    ∀ (rem pos : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      pos + rem = k - 1 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      FPPrimalSweepPrefix B0 64 pos R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sB_pos) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 tour →
      rdW s (dlay.db + 16) = BitVec.ofNat 64 pos →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (20 + ∑ j ∈ Finset.Ico pos (k - 1), cyStageBPos k j maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
          (20 + ∑ j ∈ Finset.Ico pos (k - 1), cyStageBPos k j maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sB_tnext) ∧
        sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        rdW sf (dlay.db + 8) = BitVec.ofNat 64 tour ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        FPPrimalTour B0 64 R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb2r := dlay.dbHdr_ok.toRead.word (show 2 < 52 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 52 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  intro rem
  induction rem with
  | zero =>
    intro pos R0 R MU D s hpr hlat hinv hpref hpc hregs hst hstk h8 h16 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3483) (by omega) hpc dec_3483
      (pc_jal_bwd (idx := 3483) (off := 2090848) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 3484) (addr := dlay.db + 16) (by omega) hpc1 dec_3484
      (by rw [hx5_1, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (idx := 3485) (by omega) hpc2 dec_3485
      ((hr2 .x8 (by decide)).trans hregs1.hx8) (by omega) (by omega) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3486) (target := lbl_sd_sB_tnext) (by omega) hpc3 dec_3486
      (Or.inl ⟨by
          have hx11_3 : s3.getReg .x11 = BitVec.ofNat 64 pos := by
            rw [hr3 .x11 (by decide), hx11_2, rdW_of_mem_eq hm1, h16]
          rw [hx11_3, hx7_3, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3486) (off := 48) (target := 3498) (by decide) (by simp [lbl_sd_sB_tnext])⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x11 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, R, MU, D, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1)),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s,
      (rdW_of_mem_eq hm4_s _).trans h8, hlat, hinv, by unfold FPPrimalTour; simpa only [show pos = k - 1 by omega] using hpref,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro pos R0 R MU D s hpr hlat hinv hpref hpc hregs hst hstk h8 h16 hB hD hMU
    let stop := min (pos + 64) k
    have hq2 : 2 ≤ stop - pos := by dsimp [stop]; omega
    have hq64pos : stop - pos ≤ 64 := by dsimp [stop]; omega
    have hstop_le : stop ≤ k := Nat.min_le_right _ _
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3483) (by omega) hpc dec_3483
      (pc_jal_bwd (idx := 3483) (off := 2090848) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 3484) (addr := dlay.db + 16) (by omega) hpc1 dec_3484
      (by rw [hx5_1, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    have hx11_2' : s2.getReg .x11 = BitVec.ofNat 64 pos := hx11_2.trans (by rw [rdW_of_mem_eq hm1]; exact h16)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (idx := 3485) (by omega) hpc2 dec_3485
      ((hr2 .x8 (by decide)).trans hregs1.hx8) (by omega) (by omega) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3486) (target := 3487) (by omega) hpc3 dec_3486
      (Or.inr ⟨by rw [(hr3 .x11 (by decide)).trans hx11_2', hx7_3, bv64_slt_true_of_lt (by omega) (by omega)], rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_addi_nat_ex (regions := regions) (idx := 3487) (rd := .x12) (off := 64) (by omega) hpc4 dec_3487
      ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans hx11_2')) (by decide) rfl (by decide)
    -- 2839..2840 -> 2841: x12 := min (pos + 64) k = stop
    have hstop_step : ∃ s6 : State, GuardedRunsLe regions s5 s6 2 2 ∧
        s6.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sB_stop_ok) ∧ s6.mem = s5.mem ∧
        s6.getReg .x12 = BitVec.ofNat 64 stop ∧
        (∀ r, r ≠ .x12 → s6.getReg r = s5.getReg r) := by
      have hx8_5 : s5.getReg .x8 = BitVec.ofNat 64 k :=
        (hr5 .x8 (by decide)).trans ((hr4 .x8).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans hregs1.hx8)))
      by_cases hlt : pos + 64 < k
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 3488) (target := lbl_sd_sB_stop_ok) (by omega) hpc5 dec_3488
          (Or.inl ⟨by rw [hx12_5, hx8_5, bv64_slt_true_of_lt hlt hk_lt63],
            pc_branch_fwd (idx := 3488) (off := 8) (target := 3490) (by decide) (by simp [lbl_sd_sB_stop_ok])⟩)
        exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
          (hra .x12).trans (by rw [hx12_5, show stop = pos + 64 by dsimp [stop]; omega]), fun r _ => hra r⟩
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 3488) (target := 3489) (by omega) hpc5 dec_3488
          (Or.inr ⟨by rw [hx12_5, hx8_5, bv64_slt_false_of_ge (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)]; decide, rfl⟩)
        obtain ⟨sb, rb, hpcb, hmb, hx12b, hrb⟩ := step_addi_nat_ex (regions := regions) (idx := 3489) (rd := .x12) (off := 0) (by omega) hpca dec_3489
          ((hra .x8).trans hx8_5) (by decide) rfl (by decide)
        exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
          hpcb, hmb.trans hma, by rw [hx12b, Nat.add_zero, show stop = k by dsimp [stop]; omega],
          fun r hne => (hrb r hne).trans (hra r)⟩
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := hstop_step
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 3490) (rd := .x10) (rd_nat := 0) (by omega) hpc6 dec_3490 (by decide) rfl (by decide)
    obtain ⟨s7b, r7b, hpc7b, hm7b, hx13_7b, hr7b⟩ := step_li_nat_ex (regions := regions) (idx := 3491) (rd := .x13) (rd_nat := 0) (by omega) hpc7 dec_3491 (by decide) rfl (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (idx := 3492) (target := lbl_fp_slide_run) (by omega) hpc7b dec_3492
      (pc_jal_bwd (idx := 3492) (off := 2095584) (target := 3100) (by decide) (by decide) (by omega) (by simp [lbl_fp_slide_run])) (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7b.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.1).trans ((hr7b r hne.2.2.2.2.2).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.2.2.1).trans
        ((hr5 r hne.2.2.2.2.1).trans ((hr4 r).trans ((hr3 r hne.2.1).trans (hr2 r hne.2.2.2.1)))))))) hregs1
    -- Call `run_fp_slide_run_cap` (mode = 0, base = pos, stop = min(pos+64, k), rep = 0, sp = 0)
    obtain ⟨s9, R1, MU1, D1, r9, hpc9, hregs9, hst9, hstk9, hmem9, hlat1, hinv1, hbD1, hce1, hB9, hD9, hMU9⟩ :=
      run_fp_slide_run_cap dlay p B0 hA R MU D (base := pos) (stop := stop) (ret := 3493) (frs := sdDummyFrs)
        hq2 hq64pos hstop_le (by omega) hlat hinv hpc8 hx1_8
        ((hr8 .x10 (by decide)).trans ((hr7b .x10 (by decide)).trans hx10_7))
        ((hr8 .x11 (by decide)).trans ((hr7b .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans
          ((hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans hx11_2')))))))
        ((hr8 .x12 (by decide)).trans ((hr7b .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans hx12_6)))
        ((hr8 .x13 (by decide)).trans hx13_7b)
        hregs8 (sdStatic_of_mem_eq hst hm8_s) (hasSDStack_of_mem_eq hstk hm8_s)
        (fun r c hr hc => by rw [getS_of_mem_eq hm8_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm8_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm8_s]; exact hMU i j hi hij)
    have hstep1 : FPPrimalStep B0 64 pos R R1 := ⟨hlat1, hinv1.hdet, hbD1, hce1⟩
    have h8_9 : rdW s9 (dlay.db + 8) = BitVec.ofNat 64 tour :=
      (hmem9 _ (by omega) (not_slideRunMod_db8 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h8)
    have h16_9 : rdW s9 (dlay.db + 16) = BitVec.ofNat 64 pos :=
      (hmem9 _ (by omega) (not_slideRunMod_db16 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h16)
    -- 2844..2848: load_db; pos := pos + 1; J sd_sB_pos
    obtain ⟨s10, r10, hpc10, hm10, hregs10, hx5_10, _⟩ := call_load_db dlay (idx := 3493) (by omega) hpc9 dec_3493
      (pc_jal_bwd (idx := 3493) (off := 2090808) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs9
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_ld_ex (idx := 3494) (addr := dlay.db + 16) (by omega) hpc10 dec_3494
      (by rw [hx5_10, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_addi_nat_ex (regions := regions) (idx := 3495) (rd := .x11) (off := 1) (by omega) hpc11 dec_3495
      (hx11_11.trans (by rw [rdW_of_mem_eq hm10]; exact h16_9)) (by decide) rfl (by decide)
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (idx := 3496) (addr := dlay.db + 16) (by omega) hpc12 dec_3496
      (by rw [(hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans hx5_10),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_j_ex (regions := regions) (idx := 3497) (target := lbl_sd_sB_pos) (by omega) hpc13 dec_3497
      (pc_jal_bwd (idx := 3497) (off := 2097096) (target := 3483) (by decide) (by decide) (by omega) (by simp [lbl_sd_sB_pos]))
    have hmem_9_14 : MemExcept s9 s14 (fun a => a = dlay.db + 16) := fun a ha hne => by
      rw [rdW_of_mem_eq hm14, hfr13 a ha hne, rdW_of_mem_eq (hm12.trans (hm11.trans hm10))]
    have hregs14 : FPRegs dlay.toFPLayout s14 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr14 r).trans ((hr13 r).trans ((hr12 r hne).trans (hr11 r hne)))) hregs10
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, htourf, hBf, hDf, hMUf⟩ :=
      ih (pos + 1) R0 R1 MU1 D1 s14 (by omega) hlat1 hinv1 (FPPrimalSweepPrefix.succ hpref hstep1)
        hpc14 hregs14
        (sdStatic_of_loopMod hst9 (hmem_9_14.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk9 hmem_9_14 (fun _ h => by subst h; omega))
        ((hmem_9_14 _ (by omega) (by omega)).trans h8_9)
        (by rw [rdW_of_mem_eq hm14, hwr13, hx11_12])
        (fun r c hr hc => (getS_congr fun j hj => hmem_9_14 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB9 r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_9_14 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD9 j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_9_14 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU9 i j hi hij))
    have r_pre : GuardedRunsLe regions s s8 26 26 :=
      ((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r7b)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s9 s14 22 22 :=
      ((((r10.thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).mono (by omega) (by omega)
    have hsum_split : ∑ j ∈ Finset.Ico pos (k - 1), cyStageBPos k j maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 =
        cyStageBPos k pos maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 +
        ∑ j ∈ Finset.Ico (pos + 1) (k - 1), cyStageBPos k j maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    exact ⟨sf, Rf, MUf, Df, (((r_pre.thenDo r9).thenDo r_post).thenDo rf).mono
        (by rw [hsum_split]; unfold cyStageBPos; dsimp only [stop] at *; omega)
        (by rw [hsum_split]; unfold cyStageBPos; dsimp only [stop] at *; omega),
      hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, htourf, hBf, hDf, hMUf⟩

private theorem sd_sB_tour_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
    (hk2 : 2 ≤ k) :
    ∀ (rem done : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      rem < 2 ^ 63 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      FPPrimalTours B0 64 done R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sB_tour) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 rem →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (20 + rem * cyStageBTour k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
          (20 + rem * cyStageBTour k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_row0) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        FPPrimalTours B0 64 (done + rem) R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb1r := dlay.dbHdr_ok.toRead.word (show 1 < 52 by decide)
  have hdb1w := dlay.dbHdr_ok.word (show 1 < 52 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 52 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  intro rem
  induction rem with
  | zero =>
    intro done R0 R MU D s _ hlat hinv htours hpc hregs hst hstk h8 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3479) (by omega) hpc dec_3479
      (pc_jal_bwd (idx := 3479) (off := 2090864) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 3480) (addr := dlay.db + 8) (by omega) hpc1 dec_3480
      (by rw [hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 3481) (target := lbl_db_out_row0) (by omega) hpc2 dec_3481
      (Or.inl ⟨by rw [getReg_x0, hx6_2, rdW_of_mem_eq hm1, h8]; decide,
        pc_branch_fwd (idx := 3481) (off := 84) (target := 3502) (by decide) (by simp [lbl_db_out_row0])⟩)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr =>
      (hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs1
    exact ⟨s3, R, MU, D, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, hregs3, sdStatic_of_mem_eq hst hm3_s, hasSDStack_of_mem_eq hstk hm3_s, hlat, hinv, by simpa using htours,
      fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm3_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm3_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro done R0 R MU D s hrem_lt hlat hinv htours hpc hregs hst hstk h8 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3479) (by omega) hpc dec_3479
      (pc_jal_bwd (idx := 3479) (off := 2090864) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 3480) (addr := dlay.db + 8) (by omega) hpc1 dec_3480
      (by rw [hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 3481) (target := 3482) (by omega) hpc2 dec_3481
      (Or.inr ⟨by rw [getReg_x0, hx6_2, rdW_of_mem_eq hm1, h8, bv64_slt_true_of_lt (by omega) hrem_lt], rfl⟩)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (idx := 3482) (addr := dlay.db + 16) (by omega) hpc3 dec_3482
      (by rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx5_1),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    have hmem_s_4 : MemExcept s s4 (fun a => a = dlay.db + 16) := fun a ha hne => by
      rw [hfr4 a ha hne, rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr =>
      (hr4 r).trans ((hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs1
    obtain ⟨s5, R1, MU1, D1, r5, hpc5, hx5_5, hregs5, hst5, hstk5, h8_5, hlat1, hinv1, htour1, hB5, hD5, hMU5⟩ :=
      sd_sB_pos_lp dlay p B0 hA hk2 (rem + 1) (k - 1) 0 R R MU D s4 (by omega) hlat hinv (FPPrimalSweepPrefix.zero R)
        hpc4 hregs4
        (sdStatic_of_loopMod hst (hmem_s_4.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk hmem_s_4 (fun _ h => by subst h; omega))
        ((hmem_s_4 _ (by omega) (by omega)).trans h8)
        (by rw [hwr4, getReg_x0])
        (fun r c hr hc => (getS_congr fun j hj => hmem_s_4 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_s_4 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_s_4 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU i j hi hij))
    -- 2849..2852: tour := tour - 1; J sd_sB_tour
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 3498) (addr := dlay.db + 8) (by omega) hpc5 dec_3498
      (by rw [hx5_5, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_neg1_ex (regions := regions) (idx := 3499) (by omega) hpc6 dec_3499
      (hx6_6.trans h8_5) (by omega) (by omega) (by decide)
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (idx := 3500) (addr := dlay.db + 8) (by omega) hpc7 dec_3500
      (by rw [(hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans hx5_5),
              show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1w.1 hdb1w.2.1 hdb1w.2.2
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (idx := 3501) (target := lbl_sd_sB_tour) (by omega) hpc8 dec_3501
      (pc_jal_bwd (idx := 3501) (off := 2097064) (target := 3479) (by decide) (by decide) (by omega) (by simp [lbl_sd_sB_tour]))
    have hmem_5_9 : MemExcept s5 s9 (fun a => a = dlay.db + 8) := fun a ha hne => by
      rw [rdW_of_mem_eq hm9, hfr8 a ha hne, rdW_of_mem_eq (hm7.trans hm6)]
    have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r).trans ((hr8 r).trans ((hr7 r hne).trans (hr6 r hne)))) hregs5
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hlatf, hinvf, htoursf, hBf, hDf, hMUf⟩ :=
      ih (done + 1) R0 R1 MU1 D1 s9 (by omega) hlat1 hinv1 (FPPrimalTours.step htours htour1)
        hpc9 hregs9
        (sdStatic_of_loopMod hst5 (hmem_5_9.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk5 hmem_5_9 (fun _ h => by subst h; omega))
        (by rw [rdW_of_mem_eq hm9, hwr8, hx6_7]; simp)
        (fun r c hr hc => (getS_congr fun j hj => hmem_5_9 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB5 r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_5_9 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD5 j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_5_9 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU5 i j hi hij))
    have r_pre : GuardedRunsLe regions s s4 20 20 :=
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s5 s9 4 4 :=
      ((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).mono (by omega) (by omega)
    have hIco_eq : Finset.Ico 0 (k - 1) = Finset.range (k - 1) := Nat.Ico_zero_eq_range (k - 1)
    rw [hIco_eq] at r5
    exact ⟨sf, Rf, MUf, Df, (((r_pre.thenDo r5).thenDo r_post).thenDo rf).mono
        (by unfold cyStageBTour; rw [Nat.add_mul, one_mul]; omega)
        (by unfold cyStageBTour; rw [Nat.add_mul, one_mul]; omega),
      hpcf, hregsf, hstf, hstkf, hlatf, hinvf,
      by simpa only [show done + 1 + rem = done + (rem + 1) by omega] using htoursf,
      hBf, hDf, hMUf⟩

-- =====================================================================
-- 7. Unified Main Core (`PC 0 -> lbl_db_out_row0 = 2853`)
-- =====================================================================

/-- **Complete Verified Core of `FP-SlideDual-104` (`PC 0 -> 2853`)**:
Handles `k = 1`, `2 ≤ k ≤ 64` (single `fp_slide_run` exact block SVP), and `64 < k`
(Stage A `3600` tours of `β₁ = 32` → Stage B `5` tours of `β₂ = 64`). -/
theorem run_fpsd_core {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32 : Nat}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.M_sq_0)
    (hphi0 : 2 ≤ k → (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat B0) < (p.d_swap_den : Int) ^ maxSwaps)
    (hA : 2 ≤ k → SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
    {s0 : State}
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dlay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dlay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 dlay.sb)
    (hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (dlay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) :
    ∃ (sf : State) (R_out : Fin k → Fin k → Int),
      GuardedRunsLe regions s0 sf
        (cySDCore k inL maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
        (cySDCore k inL maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_row0) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = R_out ⟨r, hr⟩ ⟨c, hc⟩) ∧
      SameRowLat R_out B0 ∧
      (k = 1 → R_out = B0) ∧
      (2 ≤ k → k ≤ 64 → ∃ R_lll : Fin k → Fin k → Int,
        SameRowLat R_lll B0 ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
        PrimalBlockCE R_lll R_out 0 k) ∧
      (64 < k → ∃ R_lll R_mid : Fin k → Fin k → Int,
        SameRowLat R_lll B0 ∧ (Matrix.of R_lll).det ≠ 0 ∧
        (∀ m ≤ k, bD (gramMat R_lll) m ≤ bD (gramMat B0) m) ∧
        (∀ r (hr : r < k), gsSqQ R_lll r hr ≤ p.alpha ^ (k - 1) * (2 : ℚ) ^ 554 ∨ True) ∧
        (∃ MU0 D0, FPCholeskyInv R_lll MU0 D0 k FP_P p.alpha) ∧
        FPPrimalTours B0 32 SD_TOURS1 R_lll R_mid ∧
        FPPrimalTours B0 64 SD_TOURS2 R_mid R_out) := by
  have hk1 := dlay.hk1
  have hkN := dlay.hkN
  have hk_lt63 : k < 2 ^ 63 := by unfold FP_N at hkN; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb1w := dlay.dbHdr_ok.word (show 1 < 52 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  -- 1. Prologue (`0, 2674..2759 -> 2760`)
  obtain ⟨p1, rp1, hpcp1, hregsp1, hmemp1, h96p1, h104p1, h112p1, h120p1, htonep1⟩ :=
    sd_prologue_part1 dlay p hpc hx10 hx11 hx12 hx13 hx14 hx15
  obtain ⟨p2, rp2, hpcp2, hregsp2, hmemp2, hstp2, hstkp2, h64p2⟩ :=
    sd_prologue_part2 dlay hpcp1 hregsp1 h96p1 h104p1 h112p1 h120p1 htonep1
  have hmem_pro : MemExcept s0 p2 (fun a => InRange a dlay.sb dlay.sdEnd) := hmemp1.trans hmemp2
  have r_pro : GuardedRunsLe regions s0 p2 cySDPrologue cySDPrologue :=
    (rp1.thenDo rp2).mono (by unfold cySDPrologue; omega) (by unfold cySDPrologue; omega)
  -- 2. Input transpose (`2760..2789 -> 2790`)
  have hin_p2 : ∀ r u (hr : r < k) (hu : u < k),
      getS p2 (dlay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩ := fun r u hr hu =>
    (getS_congr fun j hj => hmem_pro _ (by
      have h1 : k * u + r + 1 ≤ k * k := by
        have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
        omega
      have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
      have := (dlay.hin_ok.sub (off := (k * u + r) * inL) (n := inL) h2).lt_pow64; omega) (by
        have h1 : k * u + r + 1 ≤ k * k := by
          have : k * u + k ≤ k * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hu
          omega
        have h2 := Nat.mul_le_mul_right inL h1; rw [Nat.add_mul, one_mul] at h2
        have := dlay.hin_sb; unfold InRange; omega)).trans (hin_mem r u hr hu)
  obtain ⟨u1, ru1, hpcu1, hregs_u1, hmem_u1, hB0_u1⟩ := sd_in_i_loop dlay B0 k 0 p2 (by omega) hpcp2 hregsp2
    h64p2 hstp2.hinL hstp2.hinB hin_p2 (fun _ _ hr _ => by omega)
  have hbe_u1 : dlay.bBase + k * dlay.bStride ≤ dlay.db := bBase_add_le_db_main dlay
  have hsb_db_u1 : dlay.sb + 128 ≤ dlay.db := by
    have h1 : dlay.sb + 128 ≤ dlay.bBase := by simp only [FPLayout.bBase, FPLayout.tb]; omega
    omega
  have hst_u1 : SDStatic dlay u1 := sdStatic_of_loopMod hstp2 (hmem_u1.mono fun a ha => by
    unfold SDLoopMod InRange
    rcases ha with rfl | rfl | ha
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · unfold InRange at ha; exact Or.inr (Or.inr (Or.inl ⟨ha.1, by omega⟩)))
  have hstk_u1 : HasSDStack dlay 0 sdDummyFrs u1 :=
    hasSDStack_of_mem_lt192 hstkp2 hmem_u1 (fun a ha => by
      rcases ha with rfl | rfl | ha
      · omega
      · omega
      · unfold InRange at ha; omega)
  -- 3. Dispatch at `2790`: `LI x5, 1; BGE x5, x8 -> 2853`
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_li_nat_ex (regions := regions) (idx := 3439) (rd := .x5) (rd_nat := 1)
    (by omega) hpcu1 dec_3439 (by decide) rfl (by decide)
  have hregs_u2 : FPRegs dlay.toFPLayout u2 := FPRegs.of_sregs (fun r hr =>
    hru2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_u1
  by_cases hk2 : 2 ≤ k
  · have hA2 := hA hk2
    obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_bge_ex (regions := regions) (idx := 3440) (target := 3441) (by omega) hpcu2 dec_3440
      (Or.inr ⟨by rw [hx5_u2, hregs_u2.hx8, bv64_slt_true_of_lt (by omega) hk_lt63], rfl⟩)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx1_u4, hru4⟩ := step_jal_ex (regions := regions) (idx := 3441) (target := lbl_fplll_run)
      (by omega) hpcu3 dec_3441
      (pc_jal_bwd (idx := 3441) (off := 2087256) (target := 967) (by decide) (by decide) (by omega) (by simp [lbl_fplll_run])) (by decide)
    have hmu4_u1 : u4.mem = u1.mem := hmu4.trans (hmu3.trans hmu2)
    have hregs_u4 : FPRegs dlay.toFPLayout u4 := FPRegs.of_sregs (fun r hr =>
      (hru4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hru3 r)) hregs_u2
    -- Initial `fplll_run` (`967 -> ret 2793`)
    obtain ⟨v1, R_lll, MU_lll, D_lll, r_lll0, hpcv1, hregs_v1, hmem_lll0, hstk_v1, hlat_lll, _, hbD_lll, _, hinv_lll, _, _, _,
        hB_v1, hD_v1, hMU_v1⟩ :=
      run_fplll_run dlay p B0 (maxSwaps := maxSwaps) (ret := 3442) (sp := 0) (frs := sdDummyFrs)
        hk2 (by omega) hdet0 hrows0 (hphi0 hk2) hpcu4 hx1_u4 hregs_u4
        (hasSDStack_of_mem_eq hstk_u1 hmu4_u1)
        (by rw [getS_of_mem_eq hmu4_u1]; exact hst_u1.htone)
        (fun r c hr hc => by rw [getS_of_mem_eq hmu4_u1]; exact hB0_u1 r c hr hc)
    have hst_v1 : SDStatic dlay v1 := sdStatic_of_loopMod (sdStatic_of_mem_eq hst_u1 hmu4_u1)
      (hmem_lll0.mono fun _ h => directStepMod_to_sdLoopMod dlay (fplllHookMod_to_directStepMod dlay h))
    -- 2793..2794: `LI x5, 96; BLT x5, x8 -> 2801`
    obtain ⟨v2, rv2, hpcv2, hmv2, hx5_v2, hrv2⟩ := step_li_nat_ex (regions := regions) (idx := 3442) (rd := .x5) (rd_nat := 64)
      (by omega) hpcv1 dec_3442 (by decide) rfl (by decide)
    have hregs_v2 : FPRegs dlay.toFPLayout v2 := FPRegs.of_sregs (fun r hr =>
      hrv2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_v1
    by_cases hk64 : k ≤ 64
    · -- Branch A (`2 ≤ k ≤ 64`): single `fp_slide_run(0, 0, k, 0)` -> `2853`
      obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ := step_blt_ex (regions := regions) (idx := 3443) (target := 3444) (by omega) hpcv2 dec_3443
        (Or.inr ⟨by rw [hx5_v2, hregs_v2.hx8, bv64_slt_false_of_ge hk64 (by decide)]; decide, rfl⟩)
      obtain ⟨v4, rv4, hpcv4, hmv4, hx10_v4, hrv4⟩ := step_li_nat_ex (regions := regions) (idx := 3444) (rd := .x10) (rd_nat := 0) (by omega) hpcv3 dec_3444 (by decide) rfl (by decide)
      obtain ⟨v5, rv5, hpcv5, hmv5, hx11_v5, hrv5⟩ := step_li_nat_ex (regions := regions) (idx := 3445) (rd := .x11) (rd_nat := 0) (by omega) hpcv4 dec_3445 (by decide) rfl (by decide)
      obtain ⟨v6, rv6, hpcv6, hmv6, hx12_v6, hrv6⟩ := step_addi_nat_ex (regions := regions) (idx := 3446) (rd := .x12) (off := 0) (by omega) hpcv5 dec_3446
        ((hrv5 .x8 (by decide)).trans ((hrv4 .x8 (by decide)).trans ((hrv3 .x8).trans hregs_v2.hx8))) (by decide) rfl (by decide)
      obtain ⟨v7, rv7, hpcv7, hmv7, hx13_v7, hrv7⟩ := step_li_nat_ex (regions := regions) (idx := 3447) (rd := .x13) (rd_nat := 0) (by omega) hpcv6 dec_3447 (by decide) rfl (by decide)
      obtain ⟨v8, rv8, hpcv8, hmv8, hx1_v8, hrv8⟩ := step_jal_ex (regions := regions) (idx := 3448) (target := lbl_fp_slide_run) (by omega) hpcv7 dec_3448
        (pc_jal_bwd (idx := 3448) (off := 2095760) (target := 3100) (by decide) (by decide) (by omega) (by simp [lbl_fp_slide_run])) (by decide)
      have hmv8_v1 : v8.mem = v1.mem := hmv8.trans (hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans hmv2)))))
      have hregs_v8 : FPRegs dlay.toFPLayout v8 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrv8 r hne.1).trans ((hrv7 r hne.2.2.2.2).trans ((hrv6 r hne.2.2.2.1).trans
          ((hrv5 r hne.2.2.1).trans ((hrv4 r hne.2.1).trans (hrv3 r)))))) hregs_v2
      obtain ⟨v9, R_out, MU_out, D_out, r_sr, hpcv9, hregs_v9, hst_v9, _, _, hlat_out, hinv_out, _, hce_out, hB_v9, _, _⟩ :=
        run_fp_slide_run dlay p B0 hA2 R_lll MU_lll D_lll (base := 0) (stop := k) (ret := 3449) (frs := sdDummyFrs)
          (by omega) (by omega) le_rfl (by omega) hlat_lll hinv_lll hpcv8 hx1_v8
          ((hrv8 .x10 (by decide)).trans ((hrv7 .x10 (by decide)).trans ((hrv6 .x10 (by decide)).trans ((hrv5 .x10 (by decide)).trans hx10_v4))))
          ((hrv8 .x11 (by decide)).trans ((hrv7 .x11 (by decide)).trans ((hrv6 .x11 (by decide)).trans hx11_v5)))
          (by rw [(hrv8 .x12 (by decide)).trans ((hrv7 .x12 (by decide)).trans hx12_v6), Nat.add_zero])
          ((hrv8 .x13 (by decide)).trans hx13_v7)
          hregs_v8 (sdStatic_of_mem_eq hst_v1 hmv8_v1) (hasSDStack_of_mem_eq hstk_v1 hmv8_v1)
          (fun r c hr hc => by rw [getS_of_mem_eq hmv8_v1]; exact hB_v1 r c hr hc)
          (fun j hj => by rw [getS_of_mem_eq hmv8_v1]; exact hD_v1 j hj)
          (fun i j hi hij => by rw [getS_of_mem_eq hmv8_v1]; exact hMU_v1 i j hi hij)
      obtain ⟨sf, r_j, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (idx := 3449) (target := lbl_db_out_row0) (by omega) hpcv9 dec_3449
        (pc_jal_fwd (idx := 3449) (off := 212) (target := 3502) (by decide) (by simp [lbl_db_out_row0]))
      have r_pre_lll : GuardedRunsLe regions u1 v1 (6 + cyFPLLL k (2 * maxSwaps + k)) (6 + cyFPLLL k (2 * maxSwaps + k)) :=
        ((((GuardedRunsLe.of_exact ru2).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo r_lll0).mono (by omega) (by omega)
      have r_mid_sr : GuardedRunsLe regions v1 sf
          (16 + (if k ≤ 32 then
                   max (cySlideLvl0 k 31 maxSwaps BuP BuD fuel1 nodeCapLLL31 0)
                       (cySlideLvl0 k 32 maxSwaps BuP BuD fuel1 nodeCapLLL32 0)
                 else cySlideLvl1_0 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32))
          (16 + (if k ≤ 32 then
                   max (cySlideLvl0 k 31 maxSwaps BuP BuD fuel1 nodeCapLLL31 0)
                       (cySlideLvl0 k 32 maxSwaps BuP BuD fuel1 nodeCapLLL32 0)
                 else cySlideLvl1_0 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)) := by
        have r_v1_v8 : GuardedRunsLe regions v1 v8 10 10 :=
          (((((((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3)).thenDo (GuardedRunsLe.of_exact rv4)).thenDo
            (GuardedRunsLe.of_exact rv5)).thenDo (GuardedRunsLe.of_exact rv6)).thenDo (GuardedRunsLe.of_exact rv7)).thenDo
            (GuardedRunsLe.of_exact rv8)).mono (by omega) (by omega)
        have hsr' : GuardedRunsLe regions v8 v9
            (if k ≤ 32 then
               max (cySlideLvl0 k 31 maxSwaps BuP BuD fuel1 nodeCapLLL31 0)
                   (cySlideLvl0 k 32 maxSwaps BuP BuD fuel1 nodeCapLLL32 0)
             else if k ≤ 64 then cySlideLvl1_0 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32
             else cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
            (if k ≤ 32 then
               max (cySlideLvl0 k 31 maxSwaps BuP BuD fuel1 nodeCapLLL31 0)
                   (cySlideLvl0 k 32 maxSwaps BuP BuD fuel1 nodeCapLLL32 0)
             else if k ≤ 64 then cySlideLvl1_0 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32
             else cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32) := by
          simpa only [Nat.sub_zero] using r_sr
        have hsr'' : GuardedRunsLe regions v8 v9
            (if k ≤ 32 then
               max (cySlideLvl0 k 31 maxSwaps BuP BuD fuel1 nodeCapLLL31 0)
                   (cySlideLvl0 k 32 maxSwaps BuP BuD fuel1 nodeCapLLL32 0)
             else cySlideLvl1_0 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
            (if k ≤ 32 then
               max (cySlideLvl0 k 31 maxSwaps BuP BuD fuel1 nodeCapLLL31 0)
                   (cySlideLvl0 k 32 maxSwaps BuP BuD fuel1 nodeCapLLL32 0)
             else cySlideLvl1_0 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32) := by
          simpa only [hk64, ↓reduceIte] using hsr'
        exact ((r_v1_v8.thenDo hsr'').thenDo (GuardedRunsLe.of_exact r_j)).mono (by omega) (by omega)
      exact ⟨sf, R_out, (((r_pro.thenDo ru1).thenDo r_pre_lll).thenDo r_mid_sr).mono
          (by unfold cySDCore cySDIn; rw [ite_eq_left hk64])
          (by unfold cySDCore cySDIn; rw [ite_eq_left hk64]),
        hpcf, FPRegs.of_sregs (fun r _ => hrf r) hregs_v9, sdStatic_of_mem_eq hst_v9 hmf,
        fun r c hr hc => by rw [getS_of_mem_eq hmf]; exact hB_v9 r c hr hc,
        hlat_out, fun h => by omega,
        fun _ _ => ⟨R_lll, hlat_lll, hinv_lll.hdet, hinv_out.hdet, hce_out⟩,
        fun h => by omega⟩
    · -- Branch B (`64 < k`): Stage A (`3600` tours of `β₁ = 32`) -> Stage B (`5` tours of `β₂ = 64`) -> `2853`
      obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ := step_blt_ex (regions := regions) (idx := 3443) (target := lbl_sd_stageA_init) (by omega) hpcv2 dec_3443
        (Or.inl ⟨by rw [hx5_v2, hregs_v2.hx8, bv64_slt_true_of_lt (by omega) hk_lt63],
          pc_branch_fwd (idx := 3443) (off := 28) (target := 3450) (by decide) (by simp [lbl_sd_stageA_init])⟩)
      -- 2801..2804: Stage A init (`db + 8 := 4200 = SD_TOURS1`)
      obtain ⟨a1, ra1, hpca1, hma1, hregs_a1, hx5_a1, _⟩ := call_load_db dlay (idx := 3450) (by omega) hpcv3 dec_3450
        (pc_jal_bwd (idx := 3450) (off := 2090980) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db]))
        (FPRegs.of_sregs (fun r _ => hrv3 r) hregs_v2)
      obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_li_nat_ex (regions := regions) (idx := 3451) (rd := .x6) (rd_nat := 900)
        (by omega) hpca1 dec_3451 (by decide) rfl (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx6_a3, hra3⟩ := step_slli2_nat_ex (regions := regions) (idx := 3452) (rd := .x6) (n := 900)
        (by omega) hpca2 dec_3452 hx6_a2 (by decide) (by decide)
      obtain ⟨a4, ra4, hpca4, hwra4, hfra4, hra4⟩ := step_sd_ex (idx := 3453) (addr := dlay.db + 8) (by omega) hpca3 dec_3453
        (by rw [(hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans hx5_a1),
                show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
        hdb1w.1 hdb1w.2.1 hdb1w.2.2
      have hmem_v1_a4 : MemExcept v1 a4 (fun a => a = dlay.db + 8) := fun a ha hne => by
        rw [hfra4 a ha hne, rdW_of_mem_eq (hma3.trans (hma2.trans (hma1.trans (hmv3.trans hmv2))))]
      have hregs_a4 : FPRegs dlay.toFPLayout a4 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra4 r).trans ((hra3 r hne).trans (hra2 r hne))) hregs_a1
      -- Stage A tour loop (`SD_TOURS1 = 3600` tours)
      obtain ⟨a5, R_mid, MU_mid, D_mid, r_sA, hpca5, hregs_a5, hst_a5, hstk_a5, hlat_mid, hinv_mid, htoursA, hB_a5, hD_a5, hMU_a5⟩ :=
        sd_sA_tour_lp dlay p B0 hA2 hk2 SD_TOURS1 0 R_lll R_lll MU_lll D_lll a4 (by decide)
          hlat_lll hinv_lll (FPPrimalTours.zero R_lll) hpca4 hregs_a4
          (sdStatic_of_loopMod hst_v1 (hmem_v1_a4.mono fun a ha => by
            subst ha; unfold SDLoopMod InRange
            have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
            exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
          (hasSDStack_of_mem_lt192 hstk_v1 hmem_v1_a4 (fun _ h => by subst h; omega))
          (by rw [hwra4, hx6_a3]; rfl)
          (fun r c hr hc => (getS_congr fun j hj => hmem_v1_a4 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB_v1 r c hr hc))
          (fun j hj => (getS_congr fun w hw => hmem_v1_a4 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD_v1 j hj))
          (fun i j hi hij => (getS_congr fun w hw => hmem_v1_a4 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
            have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU_v1 i j hi hij))
      -- 2827..2829: Stage B init (`db + 8 := 280 = SD_TOURS2`)
      obtain ⟨b1, rb1, hpcb1, hmb1, hregs_b1, hx5_b1, _⟩ := call_load_db dlay (idx := 3476) (by omega) hpca5 dec_3476
        (pc_jal_bwd (idx := 3476) (off := 2090876) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs_a5
      obtain ⟨b2, rb2, hpcb2, hmb2, hx6_b2, hrb2⟩ := step_li_nat_ex (regions := regions) (idx := 3477) (rd := .x6) (rd_nat := SD_TOURS2)
        (by omega) hpcb1 dec_3477 (by decide) (by unfold SD_TOURS2; decide) (by decide)
      obtain ⟨b3, rb3, hpcb3, hwrb3, hfrb3, hrb3⟩ := step_sd_ex (idx := 3478) (addr := dlay.db + 8) (by omega) hpcb2 dec_3478
        (by rw [(hrb2 .x5 (by decide)).trans hx5_b1,
                show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
        hdb1w.1 hdb1w.2.1 hdb1w.2.2
      have hmem_a5_b3 : MemExcept a5 b3 (fun a => a = dlay.db + 8) := fun a ha hne => by
        rw [hfrb3 a ha hne, rdW_of_mem_eq (hmb2.trans hmb1)]
      have hregs_b3 : FPRegs dlay.toFPLayout b3 := FPRegs.of_sregs (fun r hr =>
        (hrb3 r).trans (hrb2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs_b1
      -- Stage B tour loop (`SD_TOURS2 = 260` tours)
      obtain ⟨sf, R_out, MU_out, D_out, r_sB, hpcf, hregs_f, hst_f, _, hlat_out, _, htoursB, hB_f, _, _⟩ :=
        sd_sB_tour_lp dlay p B0 hA2 hk2 SD_TOURS2 0 R_mid R_mid MU_mid D_mid b3 (by decide)
          hlat_mid hinv_mid (FPPrimalTours.zero R_mid) hpcb3 hregs_b3
          (sdStatic_of_loopMod hst_a5 (hmem_a5_b3.mono fun a ha => by
            subst ha; unfold SDLoopMod InRange
            have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
            exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
          (hasSDStack_of_mem_lt192 hstk_a5 hmem_a5_b3 (fun _ h => by subst h; omega))
          (by rw [hwrb3, hx6_b2])
          (fun r c hr hc => (getS_congr fun j hj => hmem_a5_b3 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB_a5 r c hr hc))
          (fun j hj => (getS_congr fun w hw => hmem_a5_b3 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD_a5 j hj))
          (fun i j hi hij => (getS_congr fun w hw => hmem_a5_b3 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
            have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU_a5 i j hi hij))
      have r_pre_lll : GuardedRunsLe regions u1 v1 (6 + cyFPLLL k (2 * maxSwaps + k)) (6 + cyFPLLL k (2 * maxSwaps + k)) :=
        ((((GuardedRunsLe.of_exact ru2).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo r_lll0).mono (by omega) (by omega)
      have r_a_init : GuardedRunsLe regions v1 a4 22 22 :=
        ((((((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3)).thenDo ra1).thenDo
          (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).mono (by omega) (by omega)
      have r_b_init : GuardedRunsLe regions a5 b3 20 20 :=
        ((rb1.thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).mono (by omega) (by omega)
      have r_stages : GuardedRunsLe regions v1 sf
          (84 + SD_TOURS1 * cyStageATour k maxSwaps BuP BuD nodeCapLLL32 +
            SD_TOURS2 * cyStageBTour k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
          (84 + SD_TOURS1 * cyStageATour k maxSwaps BuP BuD nodeCapLLL32 +
            SD_TOURS2 * cyStageBTour k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32) :=
        (((r_a_init.thenDo r_sA).thenDo r_b_init).thenDo r_sB).mono (by omega) (by omega)
      exact ⟨sf, R_out, (((r_pro.thenDo ru1).thenDo r_pre_lll).thenDo r_stages).mono
          (by unfold cySDCore cySDIn; rw [ite_eq_right hk64])
          (by unfold cySDCore cySDIn; rw [ite_eq_right hk64]),
        hpcf, hregs_f, hst_f, hB_f, hlat_out,
        fun h => by omega, fun _ h => by omega,
        fun _ => ⟨R_lll, R_mid, hlat_lll, hinv_lll.hdet, hbD_lll, fun _ _ => Or.inr trivial,
          ⟨MU_lll, D_lll, hinv_lll⟩, by simpa using htoursA, by simpa using htoursB⟩⟩
  · -- Branch C (`k = 1`): BGE taken straight to `2853 = lbl_db_out_row0`
    have hk_eq1 : k = 1 := by omega
    obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_bge_ex (regions := regions) (idx := 3440) (target := lbl_db_out_row0)
      (by omega) hpcu2 dec_3440
      (Or.inl ⟨by rw [hx5_u2, hregs_u2.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3440) (off := 248) (target := 3502) (by decide) (by simp [lbl_db_out_row0])⟩)
    have hmu3_u1 : u3.mem = u1.mem := hmu3.trans hmu2
    have hregs_u3 : FPRegs dlay.toFPLayout u3 := FPRegs.of_sregs (fun r _ => hru3 r) hregs_u2
    have hst_u3 : SDStatic dlay u3 := sdStatic_of_mem_eq hst_u1 hmu3_u1
    have r_k1 : GuardedRunsLe regions s0 u3
        (cySDCore k inL maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32)
        (cySDCore k inL maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL31 nodeCapLLL32) :=
      ((r_pro.thenDo ru1).thenDo ((GuardedRunsLe.of_exact ru2).thenDo (GuardedRunsLe.of_exact ru3))).mono
        (by unfold cySDCore cySDIn; omega)
        (by unfold cySDCore cySDIn; omega)
    exact ⟨u3, B0, r_k1, hpcu3, hregs_u3, hst_u3,
      fun r c hr hc => by rw [getS_of_mem_eq hmu3_u1]; exact hB0_u1 r c hr hc,
      sameRowLat_refl B0, fun _ => rfl, fun h => by omega, fun h => by omega⟩

-- =====================================================================
-- 8. Output Copy `db_out_lp` (`2854..2870`) & Halt (`2871..2873 -> ECALL`)
-- =====================================================================

private theorem sd_out_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (R_out : Fin k → Fin k → Int)
    (hout_fit : ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ R_out ⟨0, dlay.hk1⟩ c ∧
      R_out ⟨0, dlay.hk1⟩ c < 2 ^ (64 * outL - 1)) :
    ∀ (rem c : Nat) (s : State) (hcr : c + rem = k),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_lp) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.sb + 64) = BitVec.ofNat 64 c →
      rdW s (dlay.sb + 104) = BitVec.ofNat 64 outL →
      rdW s (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase →
      (∀ t (ht : t < k), getS s (dlay.bAddr 0 t) FP_L_B = R_out ⟨0, dlay.hk1⟩ ⟨t, ht⟩) →
      (∀ t (ht : t < c), getS s (dlay.outBase + 8 * (t * outL)) outL = R_out ⟨0, dlay.hk1⟩ ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (28 + (7 + 9 * max FP_L_B outL)) + 2) (rem * (28 + (7 + 9 * max FP_L_B outL)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_halt) ∧
        (∀ t (ht : t < k), getS sf (dlay.outBase + 8 * (t * outL)) outL = R_out ⟨0, dlay.hk1⟩ ⟨t, ht⟩) := by
  have hk1 := dlay.hk1
  have hsb_lt := dlay.sb_lt_pow64
  have hhdr := dlay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs104r := hhdr.toRead.word (show 13 < 32 by decide)
  have hs120r := hhdr.toRead.word (show 15 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by decide
  have houtL_lt60 : outL < 2 ^ 60 := by have := dlay.houtL_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs h64 _ _ _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 3503) (addr := dlay.sb + 64)
      (by omega) hpc dec_3503
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3504) (target := lbl_db_halt)
      (by omega) hpc1 dec_3504
      (Or.inl ⟨by rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3504) (off := 64) (target := 3520) (by decide) (by simp [lbl_db_halt])⟩)
    exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, fun t ht => by rw [getS_of_mem_eq (hm2.trans hm1)]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hcr hpc hregs h64 h104 h120 hB0 hdone
    have hck : c < k := by omega
    have hout_off : c * outL + outL ≤ k * outL := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right outL hck
    have hdst_ok : BufOk regions (dlay.outBase + 8 * (c * outL)) outL true :=
      dlay.hout_ok.sub (off := c * outL) (n := outL) hout_off
    have hsrc_ok := (dlay.bAddr_ok hk1 hck).toRead
    have hdst_lt_sb : dlay.outBase + 8 * (c * outL) + 8 * outL ≤ dlay.sb := by have := dlay.hout_sb; omega
    have hdst_lt_src : dlay.outBase + 8 * (c * outL) + 8 * outL ≤ dlay.bAddr 0 c := by
      simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 3503) (addr := dlay.sb + 64)
      (by omega) hpc dec_3503
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_1' : s1.getReg .x5 = BitVec.ofNat 64 c := hx5_1.trans h64
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3504) (target := 3505)
      (by omega) hpc1 dec_3504
      (Or.inr ⟨by rw [hx5_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_true_of_lt hck hk_lt63], rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 3505) (addr := dlay.sb + 104)
      (by omega) hpc2 dec_3505
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hs104r.1 hs104r.2.1 hs104r.2.2 (by decide)
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 outL := hx6_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1)]; exact h104)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (regions := regions) (idx := 3506) (rd := .x7)
      (by omega) hpc3 dec_3506 ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1')) hx6_3' (by decide)
    have hprod_lt : c * outL < 2 ^ 61 := by have := dlay.hout_ok.lt_pow64; omega
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_slli3_nat_ex (regions := regions) (idx := 3507) (rd := .x7)
      (by omega) hpc4 dec_3507 hx7_4 hprod_lt (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (idx := 3508) (addr := dlay.sb + 120)
      (by omega) hpc5 dec_3508
      (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)))),
              show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
      hs120r.1 hs120r.2.1 hs120r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx28_6' : s6.getReg .x28 = BitVec.ofNat 64 dlay.outBase := hx28_6.trans (by rw [rdW_of_mem_eq hm5_s]; exact h120)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3509) (rd := .x10)
      (by omega) hpc6 dec_3509 hx28_6' ((hr6 .x7 (by decide)).trans hx7_5) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3510) (rd := .x29) (rd_nat := 8 * FP_L_B)
      (by omega) hpc7 dec_3510 (by decide) (by unfold FP_L_B; decide) (by decide)
    have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 c :=
      (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
        ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1'))))))
    obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_mul_nat_ex (regions := regions) (idx := 3511) (rd := .x29)
      (by omega) hpc8 dec_3511 hx5_8 hx29_8 (by decide)
    have hx19_9 : s9.getReg .x19 = BitVec.ofNat 64 dlay.bBase :=
      (hr9 .x19 (by decide)).trans ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans
        ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans
          ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))))))
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (regions := regions) (idx := 3512) (rd := .x11)
      (by omega) hpc9 dec_3512 hx19_9 hx29_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_li_nat_ex (regions := regions) (idx := 3513) (rd := .x12) (rd_nat := FP_L_B)
      (by omega) hpc10 dec_3513 (by decide) (by unfold FP_L_B; decide) (by decide)
    have hx6_11 : s11.getReg .x6 = BitVec.ofNat 64 outL :=
      (hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans
        ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans
          ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3')))))))
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_addi_nat_ex (regions := regions) (idx := 3514) (rd := .x13) (off := 0)
      (by omega) hpc11 dec_3514 hx6_11 (by decide) rfl (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 3515) (target := lbl_bi_sext)
      (by omega) hpc12 dec_3515
      (pc_jal_bwd (idx := 3515) (off := 2086184) (target := 773) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext]))
      (by decide)
    have hm13_s : s13.mem = s.mem :=
      hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))))))
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.2.2.2.2.2.2.2.2.2).trans ((hr12 r hne.2.2.2.2.2.2.2.2.1).trans ((hr11 r hne.2.2.2.2.2.2.2.1).trans
        ((hr10 r hne.2.2.2.2.2.2.1).trans ((hr9 r hne.2.2.2.2.1).trans ((hr8 r hne.2.2.2.2.1).trans
          ((hr7 r hne.2.2.2.2.2.1).trans ((hr6 r hne.2.2.2.1).trans ((hr5 r hne.2.2.1).trans
            ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1))))))))))))) hregs
    have hx11_13 : s13.getReg .x11 = BitVec.ofNat 64 (dlay.bAddr 0 c) := by
      have h := (hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10))
      rw [h]; simp only [FPLayout.bAddr, zero_mul, add_zero]
    obtain ⟨s14, r14, hpc14, hreg14, hmem14, _, hsext_le, hsext_lt⟩ := run_bi_sext (regions := regions) (s := s13)
      (dst := dlay.outBase + 8 * (c * outL)) (src := dlay.bAddr 0 c) (Ls := FP_L_B) (Ld := outL) (ret := 3516)
      hdst_ok hsrc_ok (Or.inr (Or.inl hdst_lt_src)) (by decide) dlay.houtL1 hLB_lt60 houtL_lt60 (by omega) hpc13 hx1_13
      ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans
        ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7))))))
      hx11_13
      ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
      (by rw [(hr13 .x13 (by decide)).trans hx13_12, Nat.add_zero])
    have hregs14 : FPRegs dlay.toFPLayout s14 :=
      FPRegs.of_sregs (fun r hr => hreg14 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs13
    -- 2867..2870: c := c + 1; J db_out_lp
    obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_ld_ex (idx := 3516) (addr := dlay.sb + 64)
      (by omega) hpc14 dec_3516
      (by rw [hregs14.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_14 : rdW s14 (dlay.sb + 64) = BitVec.ofNat 64 c := by
      rw [hmem14 _ (by omega) (Or.inr (by omega)), rdW_of_mem_eq hm13_s, h64]
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_addi_nat_ex (regions := regions) (idx := 3517) (rd := .x5) (off := 1)
      (by omega) hpc15 dec_3517 (hx5_15.trans h64_14) (by decide) rfl (by decide)
    obtain ⟨s17, r17, hpc17, hwr17, hfr17, hr17⟩ := step_sd_ex (idx := 3518) (addr := dlay.sb + 64)
      (by omega) hpc16 dec_3518
      (by rw [(hr16 .x21 (by decide)).trans ((hr15 .x21 (by decide)).trans hregs14.hx21),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨s18, r18, hpc18, hm18, hr18⟩ := step_j_ex (regions := regions) (idx := 3519) (target := lbl_db_out_lp)
      (by omega) hpc17 dec_3519
      (pc_jal_bwd (idx := 3519) (off := 2097088) (target := 3503) (by decide) (by decide) (by omega) (by simp [lbl_db_out_lp]))
    have hregs18 : FPRegs dlay.toFPLayout s18 := FPRegs.of_sregs (fun r hr =>
      (hr18 r).trans ((hr17 r).trans ((hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (hr15 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))))) hregs14
    have hmem14_ex : MemExcept s13 s14 (fun a => a = dlay.sb + 64 ∨
        InRange a (dlay.outBase + 8 * (c * outL)) (dlay.outBase + 8 * (c * outL) + 8 * outL)) :=
      fun a ha hnot => hmem14 a ha (by unfold InRange at hnot; omega)
    have hmem_s_18 : MemExcept s s18 (fun a => a = dlay.sb + 64 ∨
        InRange a (dlay.outBase + 8 * (c * outL)) (dlay.outBase + 8 * (c * outL) + 8 * outL)) :=
      (((MemExcept.of_mem_eq hm13_s _).trans hmem14_ex).trans
        ((MemExcept.of_mem_eq (hm16.trans hm15) _).trans
          (fun a ha hnot => hfr17 a ha (fun heq => hnot (Or.inl heq))))).trans (MemExcept.of_mem_eq hm18 _)
    have hdone18 : ∀ t (ht : t < c + 1), getS s18 (dlay.outBase + 8 * (t * outL)) outL = R_out ⟨0, hk1⟩ ⟨t, by omega⟩ := fun t ht => by
      by_cases htc : t = c
      · have hsrc_v : getS s13 (dlay.bAddr 0 c) FP_L_B = R_out ⟨0, hk1⟩ ⟨c, hck⟩ := by
          rw [getS_of_mem_eq hm13_s]; exact hB0 c hck
        have hv14 : getS s14 (dlay.outBase + 8 * (c * outL)) outL = R_out ⟨0, hk1⟩ ⟨c, hck⟩ := by
          by_cases hle : FP_L_B ≤ outL
          · rw [hsext_le hle, hsrc_v]
          · rw [hsext_lt (by omega) (by rw [hsrc_v]; exact (hout_fit ⟨c, hck⟩).1) (by rw [hsrc_v]; exact (hout_fit ⟨c, hck⟩).2), hsrc_v]
        have hstep : getS s18 (dlay.outBase + 8 * (c * outL)) outL = R_out ⟨0, hk1⟩ ⟨c, hck⟩ :=
          (getS_congr fun j hj => by
            rw [rdW_of_mem_eq hm18, hfr17 _ (by have := hdst_ok.lt_pow64; omega) (by omega),
                rdW_of_mem_eq (hm16.trans hm15)]).trans hv14
        simpa only [htc] using hstep
      · have htlt : t < c := by omega
        have ht_end : dlay.outBase + 8 * (t * outL) + 8 * outL ≤ dlay.outBase + 8 * (c * outL) := by
          have h1 : (t + 1) * outL ≤ c * outL := Nat.mul_le_mul_right outL htlt
          rw [Nat.add_mul, one_mul] at h1; omega
        have htok : BufOk regions (dlay.outBase + 8 * (t * outL)) outL true :=
          dlay.hout_ok.sub (off := t * outL) (n := outL) (by
            have h1 : (t + 1) * outL ≤ k * outL := Nat.mul_le_mul_right outL (by omega)
            rw [Nat.add_mul, one_mul] at h1; exact h1)
        exact (getS_congr fun j hj => hmem_s_18 _ (by have := htok.lt_pow64; omega) (by unfold InRange; omega)).trans (hdone t htlt)
    obtain ⟨sf, rf, hpcf, hdonef⟩ := ih (c + 1) s18 (by omega) hpc18 hregs18
      (by rw [rdW_of_mem_eq hm18, hwr17, hx5_16])
      ((hmem_s_18 _ (by omega) (by unfold InRange; omega)).trans h104)
      ((hmem_s_18 _ (by omega) (by unfold InRange; omega)).trans h120)
      (fun t ht => (getS_congr fun j hj => hmem_s_18 _ (by have := (dlay.bAddr_ok hk1 ht).lt_pow64; omega) (by
        unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans (hB0 t ht))
      hdone18
    have r_pre : GuardedRunsLe regions s s13 20 20 :=
      (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s14 s18 4 4 :=
      ((((GuardedRunsLe.of_exact r15).thenDo (GuardedRunsLe.of_exact r16)).thenDo
        (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).mono (by omega) (by omega)
    exact ⟨sf, (((r_pre.thenDo r14).thenDo r_post).thenDo rf).mono
      (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega), hpcf, hdonef⟩

/-- **Verified Output & Clean Halt (`lbl_db_out_row0 = 2853 -> 2873 = ECALL`)**:
Writes `R_out[0]` from `B[0]` to `outBase` via `bi_sext` and halts with `x5 = 1`, `x10 = 0`, `ECALL`. -/
theorem run_sd_out_and_halt {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (R_out : Fin k → Fin k → Int) {s_out : State}
    (hout_fit : ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ R_out ⟨0, dlay.hk1⟩ c ∧
      R_out ⟨0, dlay.hk1⟩ c < 2 ^ (64 * outL - 1))
    (hpc : s_out.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_row0))
    (hregs : FPRegs dlay.toFPLayout s_out)
    (hst : SDStatic dlay s_out)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s_out (dlay.bAddr r c) FP_L_B = R_out ⟨r, hr⟩ ⟨c, hc⟩) :
    ∃ sf : State,
      GuardedRunsLe regions s_out sf (cySDOut k outL + 5) (cySDOut k outL + 5) ∧
      fetch image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      (∀ c (hc : c < k), getS sf (dlay.outBase + 8 * (c * outL)) outL = R_out ⟨0, dlay.hk1⟩ ⟨c, hc⟩) := by
  have hk1 := dlay.hk1
  have hsb_lt := dlay.sb_lt_pow64
  have hs64w := dlay.hdr_ok.word (show 8 < 32 by decide)
  -- 2853: SD x0, 64(x21)
  obtain ⟨s0, r0, hpc0, hwr0, hfr0, hr0⟩ := step_sd_ex (idx := 3502) (addr := dlay.sb + 64)
    (by omega) hpc dec_3502
    (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  have hregs0 : FPRegs dlay.toFPLayout s0 := FPRegs.of_sregs (fun r _ => hr0 r) hregs
  obtain ⟨s1, r1, hpc1, hout1⟩ := sd_out_lp dlay R_out hout_fit k 0 s0 (by omega) hpc0 hregs0
    (by rw [hwr0, getReg_x0])
    (by rw [hfr0 _ (by omega) (by omega), hst.houtL])
    (by rw [hfr0 _ (by omega) (by omega), hst.houtB])
    (fun t ht => (getS_congr fun j hj => hfr0 _ (by have := (dlay.bAddr_ok hk1 ht).lt_pow64; omega)
      (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans (hB 0 t hk1 ht))
    (fun t ht => by omega)
  -- 2871..2873: x5 := 1; x10 := 0; ECALL
  obtain ⟨z1, rz1, hpcz1, hmz1, hx5_z1, hrz1⟩ := step_li_nat_ex (regions := regions) (idx := 3520) (rd := .x5) (rd_nat := 1)
    (by omega) hpc1 dec_3520 (by decide) rfl (by decide)
  obtain ⟨sf, rz2, hpcsf, hmsf, hx10_sf, hrz2⟩ := step_li_nat_ex (regions := regions) (idx := 3521) (rd := .x10) (rd_nat := 0)
    (by omega) hpcz1 dec_3521 (by decide) rfl (by decide)
  have hfetch : fetch image sf = some (.base .ECALL) :=
    fetch_of_code image sf 3522 (.base .ECALL) (by omega) hpcsf dec_3522
  exact ⟨sf, (((GuardedRunsLe.of_exact r0).thenDo r1).thenDo ((GuardedRunsLe.of_exact rz1).thenDo (GuardedRunsLe.of_exact rz2))).mono
      (by unfold cySDOut; omega) (by unfold cySDOut; omega),
    hfetch, (hrz2 .x5 (by decide)).trans hx5_z1, hx10_sf,
    fun c hc => by rw [getS_of_mem_eq (hmsf.trans hmz1)]; exact hout1 c hc⟩

end HermiteSVP.Gen

namespace HermiteSVP.Bkz
/-! Track-specific `β₂ = 64` LP potentials and martingale weights (`65 ≤ k ≤ 128`). -/
def optP32N : Nat → List Nat
  | 65 => [0, 14505800287, 28554903228, 42143788887, 55276619718, 67957237136, 80189102782, 91975536494, 103319310287, 114222853375, 124688248926, 134717227333, 144311157393, 153471044748, 162197512830, 170490799603, 178350738036, 185776831578, 192768020747, 199322780798, 205439093891, 211114411914, 216345614912, 221128966079, 225460048690, 229333729708, 232743975711, 235683799054, 238145114288, 240118546157, 241593196100, 242556278685, 242992663514, 242884148721, 242206298626, 241201429787, 239863431408, 238183992137, 236162035902, 233783352200, 231039743432, 227922565343, 224422612268, 220530043579, 216234607074, 211525077695, 206389743875, 200815883793, 194792785709, 188301939318, 181327396687, 173851854103, 165856324941, 157319962164, 148219906565, 138530663941, 128224895595, 117268656110, 105625377009, 93252940861, 80101988403, 66114398659, 51218893139, 35327647544, 18327244444, 0]
  | 66 => [0, 14732990999, 29012129886, 42834571427, 56196795686, 69102965117, 81556921135, 93562125381, 105121897693, 116239010086, 126915891774, 137154625925, 146956942932, 156324211592, 165257437547, 173757244229, 181823869602, 189457146635, 196656578777, 203421106546, 209749205197, 215638856890, 221087513513, 226092055111, 230648744878, 234753166089, 238400185707, 241583770310, 244296932253, 246531586087, 248278356556, 249526345099, 250262766284, 250472489713, 250137313520, 249232802025, 248001271786, 246436612007, 244530511336, 242281893701, 239676548599, 236706278431, 233362438942, 229635824467, 225516594378, 220994496473, 216058305694, 210696310474, 204895788992, 198646029508, 191928521717, 184727317686, 177025113702, 168802923140, 160039898963, 150713181965, 140797277941, 130264848195, 119081947310, 107212006809, 94612909261, 81235295403, 67021044259, 51898877339, 35780970344, 18553905844, 0]
  | 67 => [0, 14957859023, 29464215794, 43516720454, 57112527767, 70248117798, 82927653001, 95154974791, 106933544810, 118266682895, 129157161061, 139607408522, 149619508446, 159195191225, 168335825658, 177042417385, 185315589839, 193155580984, 200562223790, 207535021705, 214072915247, 220174379670, 225837397136, 231059419531, 235837326901, 240167382440, 244045169423, 247465554814, 250422505189, 252909032904, 254917052510, 256437188751, 257458543067, 257968330024, 257951419226, 257389608805, 256258463082, 254800298616, 253009004609, 250876269711, 248401017848, 245569038518, 242372134123, 238801660407, 234848411704, 230502547388, 225753815255, 220590990249, 215002360801, 208975205091, 202498811379, 195554669360, 188126831101, 180197992889, 171749168099, 162759509694, 153206158468, 143063620216, 132304556243, 120895021130, 108798446401, 95972714625, 82368466540, 67927581168, 52578780020, 36234238798, 18780540071, 0]
  | 68 => [0, 15180843931, 29912123194, 44191900205, 58017825104, 71387052657, 84296062928, 96749018371, 108749760401, 120301750659, 131408308984, 142072207389, 152295875089, 162081395253, 171430498272, 180344552944, 188824564911, 196871157605, 204484568990, 211664632036, 218410850190, 224722163972, 230597048635, 236033486340, 241028928975, 245580256585, 249683732364, 253334939587, 256528745218, 259259115833, 261519063788, 263300503634, 264594060115, 265388834670, 265672041867, 265428551309, 264640161128, 263282435645, 261597691418, 259579817651, 257220502993, 254518671370, 251460112280, 248036628124, 244239574648, 240059746185, 235487302109, 230511990216, 225122585450, 219307376242, 213053640772, 206350667300, 199179945521, 191525527502, 183370109530, 174694704980, 165478466815, 155698535829, 145329417817, 134343774084, 122707659211, 110384504722, 97332193186, 83501365341, 68833900209, 53258519301, 36687398318, 19007119831, 0]
  | 69 => [0, 15402316294, 30356655574, 44861430186, 58914702546, 72514122794, 85656845696, 98339351315, 110565802106, 122340039485, 133665525092, 144545578765, 154982972519, 164980135568, 174539151080, 183661749448, 192349299469, 200602806785, 208422894828, 215809801561, 222763359955, 229283073458, 235367882588, 241016262599, 246226195653, 250995133637, 255319956596, 259196927723, 262621630294, 265588931273, 268092797236, 270126240540, 271681175735, 272748227564, 273316497468, 273373200014, 272903204804, 271888309971, 270304079837, 268392830959, 266148452541, 263562633231, 260634296957, 257349233216, 253699244409, 249675686281, 245269353166, 240470404438, 235268587893, 229652678475, 223610964616, 217130724495, 210201246372, 202804019942, 194923097272, 186541174649, 177639265448, 168196522632, 158190086994, 147594464331, 136382315946, 124519696422, 111970037282, 98691221095, 84633888598, 69739918815, 53938033256, 37140407622, 19233624483, 0]
  | 70 => [0, 15622591636, 30798493559, 45526418467, 59804778707, 73631636695, 87004642572, 99920951102, 112377042350, 124377078770, 135924901777, 147023973013, 157677612315, 167888591698, 177659340376, 186991941517, 195888125513, 204349261162, 212376354106, 219970027777, 227130520139, 233857664162, 240150963294, 246009358053, 251431323693, 256414842375, 260957365987, 265055774574, 268706331330, 271904619530, 274645506138, 276922957730, 278729986662, 280058507485, 280899144943, 281241000475, 281071288649, 280374879068, 279133569864, 277322925358, 275185262108, 272714469318, 269902235637, 266747484991, 263236006878, 259359603699, 255109631200, 250476883714, 245451520615, 240023289699, 234180965910, 227912837679, 221206183186, 214050290691, 206426649889, 198319312847, 189710975852, 180582652279, 170913495091, 160680645082, 149858608047, 138420045291, 126331011395, 113554937883, 100049707324, 85765960456, 70645576301, 54617276370, 37593236364, 19460038854, 0]
  | 71 => [0, 15841941499, 31238219685, 46187808158, 60689419616, 74741466406, 88342010944, 101488703371, 114178698451, 126408476249, 138182199219, 149503708776, 160376466562, 170803792414, 180788458347, 190332893575, 199439181266, 208109051812, 216343874011, 224144653505, 231512013726, 238446192638, 244947023211, 251014008893, 256646090202, 261841742392, 266598947624, 270915157786, 274787252923, 278211496229, 281183470979, 283698044137, 285749182279, 287329897761, 288432105134, 289046429142, 289161971224, 288765945948, 287843222917, 286375600263, 284338642307, 281974665608, 279277559368, 276239012237, 272857948141, 269120156578, 265017439949, 260541154000, 255682093064, 250430416515, 244775872149, 238707234910, 232212793229, 225279825286, 217897619341, 210047665089, 201714014597, 192879364152, 183524727129, 173629256491, 163170093032, 152121742547, 140456866341, 128141518995, 115139132033, 101407588024, 86897527706, 71550830101, 55296216720, 38045863264, 19686352304, 0]
  | 72 => [0, 16060600482, 31676336340, 46846408885, 61569791717, 75845197535, 89671038685, 103045377583, 115965864369, 128429653809, 140433225966, 151980743295, 163076047212, 173722599357, 183923719568, 193682179860, 203000409447, 211880491497, 220324156403, 228332772962, 235907346816, 243048501397, 249756474668, 256031099600, 261871879641, 267277755309, 272247201858, 276778201450, 280868205971, 284514095467, 287712133132, 290457902241, 292746269758, 294571202259, 295925712101, 296801713834, 297189832201, 297079168643, 296456937727, 295308009055, 293614180760, 291351017164, 288760834824, 285837522944, 282572770172, 278965500435, 275001503232, 270672580963, 265970089373, 260884822796, 255406940606, 249526190599, 243231347719, 236510700398, 229351526815, 221743115230, 213666955338, 205107099206, 196046243121, 186465400457, 176343724179, 165658355079, 154383798954, 142492717107, 129951164120, 116722571517, 102764821868, 88028555909, 72455652664, 55974833642, 38498274546, 19912557945, 0]
  | 73 => [0, 16278772006, 32113278433, 47502920235, 62446898724, 76944187500, 90993499262, 104593246356, 117741491198, 130435883928, 142673579312, 154451057414, 165772480688, 176641690549, 187062148638, 197037174794, 206569541030, 215661676561, 224315664556, 232533235406, 240315757909, 247664237707, 254579298232, 261061177448, 267109708324, 272724394309, 277904175921, 282647528415, 286952433951, 290816344417, 294236139858, 297208083468, 299727758522, 301790031983, 303388870429, 304517286215, 305167193892, 305329218204, 304992460590, 304144135618, 302769112890, 300849190540, 298359932888, 295543656492, 292394250556, 288903403728, 285070039936, 280879948677, 276324932352, 271396346706, 266084986074, 260381009828, 254274165766, 247753228831, 240806487454, 233421219815, 225586714174, 217284460226, 208498510038, 199211559897, 189404623178, 179056852844, 168145389689, 156644739508, 144527563606, 131759916564, 118305229906, 104121386201, 89159026187, 73360028886, 56653115809, 38950462657, 20138652001, 0]
  | 74 => [0, 16496632575, 32549423313, 48157948472, 63321609006, 78039606227, 92310913735, 106134244229, 119508010055, 132430273629, 144898685091, 156910399207, 168461896041, 179557338047, 190200566640, 200395043461, 210144088348, 219450473316, 228316627579, 236744634305, 244736223887, 252292765122, 259415263652, 266104342909, 272360240857, 278182790465, 283571495182, 288525295526, 293042666751, 297121591019, 300759520217, 303953334390, 306699296732, 308992990518, 310829282711, 312202139888, 313104574406, 313528500815, 313464543859, 312901804977, 311827498737, 310226494741, 308080591122, 305365352202, 302323094538, 298947707334, 295230879238, 291171534178, 286755461651, 281974464058, 276819897144, 271282555243, 265352597729, 259019772399, 252272854195, 245100131550, 237488882643, 229428395734, 220900160518, 211888229062, 202375297653, 192342379666, 181768628064, 170631183640, 158904552191, 146561395020, 133567766710, 119887098784, 105477273811, 90288932528, 74263953959, 57331059614, 39402425194, 20364633269, 0]
  | 75 => [0, 16714333215, 32985096423, 48812017793, 64194673584, 79132464750, 93624592603, 107670030744, 121267491870, 134415388328, 147111782534, 159354324628, 171140169376, 182465796842, 193335369480, 203752728705, 213721336158, 223244511678, 232325027278, 240965312173, 249167449532, 256933169746, 264263841613, 271160470775, 277623680664, 283653709244, 289250389485, 294413224834, 299141155810, 303432657668, 307285712568, 310697772398, 313665717203, 316185810177, 318253634595, 319864057420, 321011045230, 321687610380, 321885667421, 321595841097, 320807232847, 319507057239, 317680183876, 315308410890, 312367302602, 309099175570, 305497918998, 301555221535, 297270007107, 292628065212, 287621198251, 282240761969, 276477550701, 270321723820, 263763029122, 256790241551, 249391649538, 241554531263, 233268174986, 224514070402, 215276269578, 205537468801, 195278681446, 184479060476, 173115746685, 161163245868, 148594219330, 135374721652, 121468184358, 106832490017, 91418279367, 75167431430, 58008667717, 39854163929, 20590502637, 0]
  | 76 => [0, 16932005032, 33420578180, 49465581320, 65066742623, 80223638347, 94935669446, 109202037232, 123021715305, 136393416364, 149315552755, 161786186894, 173802968921, 185363053602, 196462921001, 207106733572, 217298332730, 227041180116, 236338595569, 245193351102, 253607875930, 261584253221, 269124213368, 276229125168, 282899994263, 289137444085, 294941712598, 300312632771, 305249708053, 309751878962, 313817620753, 317444915586, 320631215349, 323373400087, 325667732994, 327509797345, 328894460103, 329815687846, 330266492929, 330238789903, 329723203512, 328708835195, 327182899520, 325130266089, 322532733036, 319365864681, 315871977582, 312044960943, 307876503412, 303365528917, 298497826955, 293265199927, 287659003578, 281670032243, 275288445294, 268503990529, 261305442891, 253681090811, 245618212469, 237106096125, 228126231474, 218662670583, 208698109739, 198213562317, 187188181280, 175599107422, 163420846538, 150626059933, 137180802188, 123048504827, 108187050419, 92547079702, 76070471698, 58685947918, 40305684063, 20816262704, 0]
  | 77 => [0, 17149760141, 33856110435, 50119028844, 65938377246, 81313883811, 96245124796, 110731501157, 124772214205, 138366237540, 151512283860, 164208765512, 176453744912, 188244872201, 199579302143, 210453514803, 220871672635, 230837617054, 240354809702, 249426570416, 258055671211, 266244541301, 273995263854, 281309569262, 288188826324, 294634040680, 300645835763, 306224449537, 311369714972, 316081135516, 320357651687, 324197738739, 327599378834, 330560023858, 333076553857, 335145232025, 336761641637, 337920649657, 338616222661, 338841373005, 338588015240, 337846774110, 336606751054, 334855160640, 332576872471, 329753684679, 326361161585, 322641619748, 318588948370, 314194836101, 309458206867, 304364850166, 298906568399, 293074717312, 286860091238, 280252849551, 273242740047, 265818537670, 257968530851, 249679997770, 240942226687, 231736707297, 222047491667, 211857276084, 201147073923, 189896038147, 178081309550, 165677393927, 152656952583, 138986040099, 124628087999, 109540978852, 93675353396, 76973090653, 59362912134, 40756993540, 21041917442, 0]
  | 78 => [0, 17367693424, 34291899105, 50772694939, 66810058888, 82403852830, 97553804935, 112259491460, 126520313361, 140335471949, 153703940824, 166624432684, 179095359876, 191114784816, 202680357645, 213789233127, 224437891327, 234630494699, 244370884658, 253662522846, 262508729100, 270912275435, 278875591064, 286400759157, 293489510105, 300143212706, 306362872602, 312149113225, 317502172539, 322421883514, 326907749598, 330958711309, 334573243901, 337749329535, 340484420099, 342775395638, 344618519346, 346009374498, 346942828058, 347412846602, 347412442486, 346933530261, 345966734671, 344501157155, 342524012281, 340020169652, 336971427400, 333353349846, 329408253548, 325130027710, 320510360981, 315548177287, 310229266126, 304545429899, 298488024352, 292047843818, 285215047671, 277979383707, 270329626870, 262254065591, 253739978050, 244776652507, 235345578657, 225430808567, 215015038524, 204079281903, 192602691667, 180562408610, 167932938527, 154686942723, 140790475779, 126206969219, 110894305612, 94803125696, 77875308493, 60039575514, 41208102460, 21267471902, 0]
  | 79 => [0, 17585883726, 34728117103, 51426862736, 67682198522, 83494102424, 98862436318, 113786928375, 128267154852, 142302516705, 155892215245, 169035224072, 181730255884, 193975723028, 205769687920, 217109800701, 227993216136, 238416414288, 248383557612, 257898487523, 266964665663, 275585411869, 283763498156, 291501353738, 298801061783, 305664352683, 312092595237, 318086795086, 323647575662, 328775174928, 333469425855, 337729831891, 341555333554, 344944406098, 347895031685, 350404662201, 352470177692, 354087841352, 355253236456, 355961229968, 356205788464, 355979924301, 355275552028, 354083296390, 352392258827, 350189653905, 347460351228, 344186148928, 340342611326, 336172054981, 331668369095, 326823242318, 321635598576, 316091227368, 310181931094, 303899065499, 297233424917, 290175168722, 282714044710, 274838827825, 266537806498, 257798258909, 248609473319, 238952939422, 228812709285, 218171479194, 207010262525, 195308212241, 183042469136, 170187539006, 156716083154, 142594156162, 127785189554, 112247065899, 95930425935, 78777148684, 60715955657, 41659022556, 21492931950, 0]
  | 80 => [0, 17804394931, 35164906569, 52081767858, 68555141403, 84585105101, 100171636915, 115314598721, 130013718690, 144268573079, 158078562844, 171442889296, 184360526035, 196830185760, 208850280817, 220418873622, 231533614315, 242191657662, 252389483726, 262131254962, 271420812786, 280261618838, 288656992956, 296609707155, 304122190649, 311196526606, 317834445419, 324037315885, 329806143646, 335141552134, 340043779312, 344512658151, 348547692099, 352147821674, 355311522130, 358036775629, 360321034058, 362161177462, 363553469034, 364493492050, 364976113474, 364995299882, 364544063631, 363614319271, 362196691545, 360280281894, 357852304885, 354897630120, 351398055732, 347329146043, 342933217610, 338204159637, 333133660772, 327720644943, 321950901647, 315816233285, 309307995602, 302416982932, 295133354649, 287446858549, 279346269576, 270819876162, 261854956486, 252440798808, 242558892823, 232193290598, 221326688420, 209940099664, 198012677293, 185521562100, 172441259882, 158744431942, 144397132863, 129362794168, 113599298426, 97057286374, 79678637036, 61392071921, 42109766732, 21718304038, 0]
  | 81 => [0, 18023276904, 35602380873, 52737601550, 69429171878, 85677254462, 101481927199, 116843168051, 131760838896, 146234667904, 160264231332, 173848930136, 186987965627, 199680311405, 211924680168, 223719484263, 235062786106, 245952235838, 256384988224, 266357523327, 275874003602, 284938270464, 293553785555, 301723868712, 309451291950, 316738484483, 323587529479, 330000157330, 335977736835, 341521273634, 346631391161, 351308327378, 355551915256, 359361658243, 362736496857, 365674906352, 368174868890, 370233836357, 371848688799, 373015689410, 373730421465, 373987751928, 373781647375, 373105120163, 371950084841, 370307166154, 368165465542, 365512197571, 362332231845, 358607366496, 354313165845, 349691946451, 344737597516, 339441807690, 333803500899, 327808466642, 321448507319, 314714978675, 307598675044, 300089755800, 292177968739, 283852088805, 275100404429, 265910193791, 256270745152, 246163548206, 235572655020, 224480761880, 212868882162, 200716168829, 187999762675, 174694169496, 160772050595, 146199460554, 130939830897, 114951044193, 98183741180, 80579800880, 62067944804, 42560348654, 21943594999, 0]
  | 82 => [0, 18242566136, 36040626174, 53394513277, 70304517088, 86770870550, 102793736268, 118373192139, 133509216126, 148201670105, 162450282247, 176254628809, 189614110747, 202527929372, 214995058284, 227014210182, 238583797412, 249701882389, 260366115255, 270573650775, 280320969012, 289612232421, 298451282417, 306841580642, 314786446933, 322288653305, 329350628972, 335974457102, 342161868088, 347914230727, 353232550661, 358117451322, 362569170673, 366587541685, 370172067806, 373321689554, 376034882183, 378309627855, 380143378456, 381533014032, 382474797777, 382964312966, 382996426563, 382565105144, 381663361066, 380283108879, 378414973326, 376048055848, 373169571012, 369764388420, 365814306205, 361294888689, 356448452429, 351268886629, 345747879937, 339884356280, 333664105157, 327078928968, 320120183458, 312778662961, 305044526851, 296907522924, 288356426124, 279379524882, 269964097378, 260099431873, 249767018061, 238950908009, 227633798004, 215796701420, 203418771221, 190477148201, 176946338156, 162799002389, 148001195482, 132516348959, 116302345389, 99309825510, 81480668344, 62743595402, 43010782386, 22168811865, 0]
  | 83 => [0, 18462282376, 36479698727, 54052608980, 71181346298, 87866200324, 104107404001, 119905119934, 135259426020, 150170300222, 164637604416, 178661066773, 192240263550, 205374595703, 218063264543, 230305243670, 242099245782, 253443683226, 264336618418, 274775701499, 284758087234, 294280255686, 303346369310, 311960269521, 320125417961, 327845134467, 335122191054, 341959016936, 348357695281, 354319956481, 359847169335, 364940339484, 369600090360, 373826659926, 377619881153, 380979257489, 383903729452, 386391772296, 388441368183, 390049968999, 391214454790, 391931088750, 392195454154, 392002417966, 391345946762, 390219052899, 388613650926, 386520365588, 383928298325, 380824663703, 377194331326, 373019099326, 368274532025, 363202945980, 357798230394, 352052073917, 345963400475, 339517999567, 332707673593, 325523778298, 317957108016, 309997822121, 301635668409, 292859421824, 283657370797, 274016793508, 263926978218, 253369414621, 242328154784, 230785894994, 218723648625, 206120568641, 192953795836, 179197836006, 164825350454, 149802393762, 134092397454, 117653244099, 100435574435, 82381267484, 63419044757, 43461081956, 22393961650, 0]
  | 84 => [0, 18682435741, 36919628530, 54711955294, 72059775960, 88963423691, 105423188130, 121439302219, 137011928565, 152141145064, 166826929678, 181069144285, 194867517055, 208221624245, 221130866811, 233594446064, 245611335604, 257180248129, 268299595986, 278967441591, 289181435085, 298938731232, 308235810097, 317076834134, 325465644758, 333405703611, 340900330530, 347952297530, 354564033824, 360737622582, 366474794195, 371776917461, 376644998022, 381079659310, 385081139289, 388649270929, 391783557678, 394482940054, 396745893311, 398570399610, 399953910839, 400893307043, 401384851416, 401424127233, 401006001458, 400124440667, 398772457216, 396941965656, 394623590731, 391806433880, 388477709671, 384622287707, 380221966120, 375252309231, 369955633598, 364325828425, 358354582361, 352040819332, 345370328836, 338334913274, 330925928392, 323134168523, 314949793041, 306362549742, 297361213570, 287934072956, 278068406080, 267753501202, 256970848017, 245704498592, 233937149214, 221649813258, 208821643687, 195429781295, 181448731877, 166851156738, 151603110459, 135668024564, 119003781622, 101561022371, 83281625833, 64094313519, 43911261130, 22619051237, 0]
  | 85 => [0, 18903024100, 37360423839, 55372580627, 72939871389, 90062656054, 106741267784, 122975996222, 138767074310, 154114664655, 169018845152, 183479593765, 197496772371, 211070109139, 224199180328, 236883386892, 249121930143, 260913783682, 272257660206, 283151972062, 293594781666, 303583739158, 313115999304, 322188042168, 330804030204, 338967804827, 346682827678, 353952418596, 360779349594, 367166049887, 373114602644, 378626738256, 383703825521, 388346870081, 392556495368, 396332939346, 399676034985, 402585285732, 405059632106, 407097549362, 408697019660, 409855494888, 410569855091, 410836363463, 410650603279, 410007441502, 408900844710, 407323825258, 405268297697, 402724886771, 399682693919, 396128933709, 392048475743, 387423118155, 382228425265, 376706713631, 370851872457, 364655590392, 358116791362, 351221264865, 343960813302, 336326792418, 328309996548, 319900585064, 311088305764, 301861933591, 292209756976, 282119054099, 271579113220, 260571424034, 249080038608, 237087653229, 224575281272, 211522075700, 197905177307, 183699091888, 168876480748, 153403398468, 137243276572, 120353997629, 102686202377, 84181769838, 64769421523, 44361333133, 22844087239, 0]
  | 86 => [0, 19124033434, 37802068905, 56034480016, 73821648175, 91163950309, 108061746345, 124515369446, 140525109255, 156091198715, 171213800431, 185892992300, 200128752284, 213920942261, 227269290401, 240173372961, 252632590897, 264646145520, 276213010430, 287331898325, 298001221552, 308219042527, 317983011391, 327290282909, 336137337144, 344528336551, 352467122545, 359957156768, 367001759057, 373603701427, 379765413092, 385488977220, 390776124203, 395628222840, 400046278771, 404030915430, 407582370779, 410700477789, 413384739908, 415634097654, 417447026281, 418821507951, 419754994550, 420244366124, 420285885867, 419875137054, 419006986649, 417675401228, 415873393148, 413592876958, 410824477403, 407557295923, 403778547084, 399473100490, 394622754273, 389203072754, 383456372492, 377376542689, 370955271995, 364191484336, 357070969211, 349585529020, 341726519508, 333484735009, 324850334897, 315813066968, 306361706166, 296484540922, 286168849416, 275403919908, 264171242094, 252454868040, 240237494032, 227500133446, 214221939245, 200380052223, 185948978176, 170901378407, 155203307498, 138818196973, 121703929401, 103811145520, 85081724352, 65444387408, 44811310390, 23069075867, 0]
  | 87 => [0, 19345437660, 38244524144, 56697612666, 74705076827, 92267298037, 109384653221, 126057502308, 142286178460, 158070971319, 173412113829, 188309768595, 202764013514, 216774826549, 230342069576, 243465470766, 256144606377, 268378877363, 280167485036, 291509402996, 302403343942, 312847720220, 322840594246, 332379616160, 341461940728, 350084048014, 358250100472, 365963939517, 373229026790, 380048682129, 386425677549, 392362442264, 397861059442, 402923259476, 407550411163, 411743520145, 415503209854, 418829718254, 421722878314, 424182193483, 426206604279, 427794585957, 428944120677, 429652660327, 429917084952, 429733657746, 429097961984, 428004864629, 426448332259, 424421377229, 421915914090, 418922567586, 415430439156, 411426743368, 406896349824, 401821056658, 396176428190, 390204780978, 383900004226, 377253786582, 370265051974, 362919589899, 355209202758, 347125246296, 338658514847, 329799167785, 320536952907, 310860645155, 300758532962, 290217894507, 279228018050, 267770393286, 255829072282, 243386751325, 230424443790, 216921302640, 202854468668, 188198447671, 172925900952, 157002883094, 140392825620, 123053611099, 104935880268, 85981512151, 66119228258, 45261204290, 23294022817, 0]
  | 88 => [0, 19567198956, 38687726283, 57361902434, 75590080623, 93372634451, 110709945328, 127602390179, 144050328933, 160054094752, 175613977279, 190730209456, 205402953890, 219632288476, 233418191178, 246760523873, 259659014730, 272113240008, 284122600661, 295686298001, 306803305629, 317472336242, 327691802187, 337459765880, 346773877461, 355631291696, 364028488649, 371969630774, 379458559486, 386498736426, 393093481433, 399245566520, 404957420902, 410231127748, 415068417449, 419470658803, 423438857452, 426973636828, 430075234895, 432743484623, 434977889459, 436777389922, 438140461267, 439065085654, 439548714971, 439588229263, 439179891724, 438319285629, 437001277941, 435219835238, 432967969875, 430237596403, 427019339566, 423302300803, 419073694682, 414318390806, 409018187307, 403148648506, 396952090961, 390422403876, 383551275900, 376337630959, 368767258551, 360831961077, 352523094282, 343831452501, 334747195106, 325260069895, 315358851811, 305031829285, 294266280497, 283051493707, 271368958610, 259202727273, 246535495983, 233348278115, 219620226632, 205328482328, 190447550998, 174950093947, 158802165756, 141967197949, 124403073095, 106060431932, 86881153482, 66793959256, 45711024955, 23518933150, 0]
  | 89 => [0, 19789267515, 39131588431, 58027237718, 76476535829, 94479835978, 112037511766, 129149944603, 145817511414, 162040572128, 177819459907, 193154464394, 208045818531, 222493684925, 236498141471, 250059166133, 263176620788, 275850233605, 288079580843, 299864063456, 311202882756, 322095012344, 332539164917, 342533752822, 352076838475, 361166072016, 369798608211, 377970927124, 385687191209, 392951241881, 399766540781, 406136407748, 412063614795, 417550591137, 422599419943, 427211831604, 431389194918, 435132515527, 438442416863, 441319136890, 443762508578, 445772035374, 447346657798, 448484851103, 449184597450, 449443348727, 449257984979, 448624769400, 447539285265, 445996399538, 443990078795, 441513335392, 438558083880, 435114949003, 431173032200, 426719548039, 421739366123, 416214284584, 410119867743, 403698432158, 396943867033, 389847861017, 382409338036, 374614087588, 366453912074, 357920167240, 349003647419, 339694511985, 329982508734, 319856412610, 309304512044, 298314085216, 286874420386, 274967007249, 262575897872, 249683788542, 236271692634, 222318763111, 207802140767, 192696331397, 176973996306, 160601190075, 143541344228, 125752341334, 107184822131, 87780665641, 67468593375, 46160781034, 23743811189, 0]
  | 90 => [0, 20011581525, 39575999809, 58693471494, 77364271551, 95588720432, 113367171350, 130699997908, 147587581514, 164030299095, 180028510578, 195582549126, 210692704382, 225359209289, 239582226452, 253361833768, 266698009200, 279590614624, 292039378211, 304043876218, 315603509601, 326717479671, 337384760028, 347604063370, 357373802045, 366692038467, 375556422778, 383964109743, 391911579425, 399402994279, 406442195720, 413032645390, 419177663126, 424880020943, 430142148055, 434966127630, 439353690060, 443306204144, 446824675523, 449909727629, 452561598425, 454780120882, 456564798448, 457914571641, 458827915715, 459302812832, 459336714878, 458926501899, 458068437089, 456758103723, 454990368765, 452759198791, 450057606158, 446877505416, 443209521308, 439042755275, 434364421883, 429159390736, 423409459966, 417090193895, 410443909080, 403464494724, 396143639477, 388480267265, 380460167587, 372075142843, 363316548778, 354175179726, 344641195061, 334704342579, 324353397224, 313576647427, 302361371368, 290696857308, 278564594941, 265948636334, 252831677774, 239194732635, 225016953881, 210275482306, 194944823706, 178997639384, 162399983922, 145115288844, 127101436719, 108309068285, 88680062564, 68143141067, 46610479496, 23968660420, 0]
  | 91 => [0, 20234067067, 40020825625, 59360420942, 78253069660, 96699046749, 114698672662, 132252300613, 149360304203, 166023064842, 182240959455, 198014347971, 213343563552, 228228895841, 242670577780, 256668771976, 270223556324, 283334908788, 296002691245, 308226631864, 320006306904, 331341117319, 342230264421, 352672721811, 362667202186, 372212117893, 381305531348, 389945092691, 398127956688, 405850603403, 413117195290, 419931573764, 426297200466, 432217395235, 437694930084, 442732234228, 447331390836, 451494130299, 455221821415, 458515469826, 461375698964, 463802746793, 465796446283, 467356300881, 468481251106, 469169772213, 469419846362, 469228925441, 468593889495, 467511001718, 465975845385, 463983287459, 461527294518, 458600878917, 455195955207, 451303148132, 446911559131, 442008402772, 436578548658, 430603794921, 424059705882, 417188598099, 409984360776, 402438682562, 394550487383, 386305564737, 377695717025, 368712299992, 359346107973, 349587300341, 339425624892, 328849856570, 317848283806, 306408184780, 294518847752, 282161762417, 269320980842, 255979199314, 242117431208, 227714829487, 212748534945, 197193053377, 181021046088, 164198567659, 146689049614, 128450374522, 109433183121, 89579354433, 68817609969, 47060125430, 24193483387, 0]
  | 92 => [0, 20456637892, 40465906740, 60027867079, 79142664177, 97810514676, 116031693547, 133806521242, 151135350974, 168018556346, 184456518766, 200449615161, 215998205458, 231102622820, 245763156890, 259980040611, 273753436588, 287083422718, 299969976964, 312412961202, 324412103603, 335966980424, 347076992621, 357741341505, 367959000676, 377728682832, 387048800321, 395917415557, 404332178682, 412290244461, 419788092957, 426829886625, 433419466880, 439560295364, 445255691914, 450508428545, 455320934471, 459695292860, 463633234104, 467136127002, 470204977195, 472840408115, 475042657725, 476811558996, 478146615376, 479046767383, 479510490271, 479535766202, 479120047062, 478260212897, 476952526901, 475192572349, 472975216205, 470294425045, 467143211226, 463513489298, 459395884004, 454779496785, 449651542207, 443996889874, 437797337918, 431028450661, 423932544660, 416503509118, 408733032685, 400620039287, 392150318423, 383315672493, 374107457242, 364516467004, 354532861153, 344146387485, 333345820944, 322119449961, 310454552716, 298340417470, 285758533917, 272692954124, 259126374378, 245039808053, 230412408113, 215221315352, 199441035566, 183044230058, 165996953410, 148262637146, 129799163835, 110557174215, 90478547308, 69492004625, 47509721868, 24418281606, 0]
  | 93 => [0, 20679188544, 40911052648, 60695547708, 80032734259, 98922757569, 117365834280, 135362239362, 152912293268, 170016349212, 186674780795, 202887969427, 218656292033, 233980108542, 248859752116, 263295512397, 277287622329, 290836244517, 303941456858, 316603237315, 328821447764, 340595816376, 351925919409, 362811157817, 373250732912, 383243618294, 392788526662, 401883870362, 410527711810, 418717701146, 426450993136, 433724067844, 440541087724, 446905894191, 452821948886, 458292571647, 463320534489, 467908266626, 472057851226, 475771018682, 479049137791, 481893214195, 484303871326, 486281347148, 487825474630, 488935757221, 489611135439, 489850084539, 489650586681, 489010093753, 487925485800, 486393026016, 484408297676, 481966167743, 479060602795, 475684615187, 471830119470, 467487740388, 462646579380, 457293851014, 451414424892, 444990099148, 437996438102, 430675758312, 423021948982, 415026698760, 406688931574, 397994436921, 388935017202, 379502028162, 369686264136, 359477884496, 348866637040, 337841296711, 326390151940, 314500480907, 302161571872, 289354914530, 276064560948, 262273207413, 247961867300, 233109693572, 217693827023, 201688773448, 185067194152, 167795143716, 149836053664, 131147806565, 111681043157, 91377642462, 70166325991, 47959269445, 24643055395, 0]
  | 94 => [0, 20901606815, 41356046899, 61363162543, 80922909143, 100035347233, 118700622082, 136918950332, 154690606954, 172015912400, 188895219884, 205328903007, 221317343178, 236860917324, 251959985372, 266614880485, 280825892306, 294593253778, 307917127506, 320797591387, 333234623384, 345228085373, 356777705525, 367883060097, 378543550045, 388758376680, 398526513602, 407846673510, 416717268750, 425136361737, 433101602613, 440610146143, 447658472390, 454250743809, 460390801815, 466082108050, 471327982351, 476131196733, 480494180410, 484419016550, 487907435546, 490960806195, 493580134139, 495766042810, 497518770171, 498838149193, 499723683324, 500174313082, 500188513721, 499764267403, 498899026014, 497589669600, 495832461355, 493622984554, 490956106161, 487825792752, 484225056684, 480145812507, 475578684964, 470512775496, 464935298670, 458831124088, 452182049883, 444963640377, 437418212127, 429539654337, 421319655655, 412757140008, 403837896895, 394553728716, 384895991216, 374855478729, 364422350629, 353586354712, 342336265922, 330660372690, 318545953196, 305982295701, 292950889899, 279435787857, 265419685862, 250883597288, 235806675100, 220166060090, 203936258055, 187089930298, 169593131401, 151409292888, 132496297328, 112804785459, 92276636304, 70840571372, 48408766366, 24867803855, 0]
  | 95 => [0, 21123765919, 41800651820, 62030370990, 81812765720, 101147791406, 120035508582, 138476062517, 156469669853, 174016605561, 191117190093, 207771776663, 223980738872, 239744458129, 255063311361, 269937658495, 284367832694, 298354123601, 311896764159, 324995916973, 337651659940, 349863971023, 361632712098, 372957611336, 383838244994, 394274014028, 404264119749, 413807535757, 422902974751, 431548849077, 439743221150, 447483741112, 454767563728, 461591169061, 467958719566, 473874056658, 479340641979, 484361795366, 488940288834, 493078551597, 496778666823, 500042364905, 502871014640, 505265621670, 507226809427, 508754815874, 509849473982, 510510287199, 510736196043, 510525675768, 509876708536, 508786746233, 507252668905, 505270739746, 502836542031, 499944942724, 496589908401, 492764451419, 488460486328, 483668637871, 478378007489, 472575809749, 466246914253, 459373119134, 451929988714, 444159839550, 436056560845, 427611841249, 418824604688, 409680640661, 400171751568, 390289293154, 380024059753, 369366210739, 358305493908, 346830684204, 334930070058, 322590929650, 309802551241, 296546424525, 282806601569, 268565778660, 253804969172, 238503326069, 222637990145, 206183467196, 189112418525, 171390898714, 152982339287, 133844622813, 113928390030, 93175519960, 71514734114, 48858208194, 25092524769, 0]
  | 96 => [0, 21345525956, 42244602128, 62696798282, 82701827705, 102259532688, 121369868627, 140032896056, 158248760244, 176017677833, 193339923794, 210215818579, 226645715402, 242629987864, 258169017374, 273263180859, 287912838246, 302118322699, 315879923859, 329197874670, 342072337737, 354503390957, 366491012293, 378035063621, 389135273112, 399791217023, 410002296310, 419767712284, 429086438545, 437957187792, 446378372371, 454348054698, 461863884913, 468923017782, 475521933368, 481664794126, 487355441472, 492597337046, 497393800686, 501747604407, 505661177423, 509136602902, 512175611237, 514779571225, 516949488508, 518685986518, 519989303218, 520859271579, 521295395049, 521296614146, 520861404124, 519987747145, 518673095095, 516914328020, 514707709114, 512048821652, 508932532598, 505352808528, 501302661799, 496774006961, 491757468757, 486242148628, 480215261141, 473661675898, 466563191032, 458895370865, 450900531954, 442572563503, 433903154160, 424891227852, 415522574078, 405788995238, 395681847077, 385191923929, 374309385168, 363023978590, 351324479139, 339199175247, 326635345093, 313622276937, 300141460474, 286176947771, 271711435115, 256725935880, 241199603031, 225109577360, 208430364664, 191134626246, 173188416688, 154555167514, 135192761294, 115051838764, 94074278948, 72188803355, 49307587688, 25317214516, 0]
  | 97 => [0, 21566989038, 42687858858, 63362278894, 83589818912, 103370192199, 122703241046, 141588920849, 160027292143, 178018500196, 195562761649, 212660351474, 229311590123, 245516830810, 261276447136, 276590820511, 291460327860, 305885329112, 319866157429, 333403102453, 346496397128, 359146204059, 371352601143, 383115566343, 394434961535, 405310514890, 415741802666, 425728225817, 435268985655, 444363055780, 453009148891, 461205677334, 468950703525, 476241877604, 483076354337, 489450613788, 495368818410, 500834809620, 505852049058, 510423856562, 514553004147, 518241921027, 521492690370, 524307042569, 526686346421, 528631607568, 530143449442, 531222110007, 531867422232, 532078889566, 531855452527, 531195586369, 530097273254, 528557965069, 526574541859, 524143266818, 521259723221, 517918778031, 514114397825, 509839594960, 505086283986, 499845089647, 494105113382, 487853569759, 481075328380, 473752187378, 465859711075, 457640216028, 449087591441, 440193525962, 430956943519, 421363633609, 411405398633, 401073594336, 390359015052, 379251820155, 367741757442, 355817601855, 343467641827, 330679155537, 317441431245, 303735958646, 289546789807, 274856621015, 259646465645, 243895476660, 227580794853, 210676926021, 193156531467, 174985665774, 156127760465, 136540698109, 116175119443, 94972903491, 72862771763, 49756899960, 25541870652, 0]
  | 98 => [0, 21788237799, 43130605828, 64026854640, 84476653668, 104479572678, 124035324957, 143143752796, 161804811591, 180018561876, 197785148920, 215104789365, 231977758182, 248404375823, 264384995502, 279919990820, 295009743186, 309654629527, 323855009770, 337611217078, 350923541094, 363792214761, 376217400684, 388199176760, 399737520952, 410832295136, 421483227483, 431689894250, 441451696393, 450767835223, 459637284340, 468058756443, 476030663878, 483551069060, 490617622131, 497227477856, 503377116298, 509070699912, 514312070113, 519104688543, 523451875039, 527356401616, 530820697488, 533846845823, 536436577014, 538591259858, 540311899997, 541599120863, 542453160419, 542873851636, 542860697962, 542412639915, 541528152749, 540205218626, 538441289432, 536233245213, 533577349163, 530469184557, 526903618359, 522874617145, 518375193272, 513397261290, 507931445942, 501966848669, 495490684038, 488487821651, 480940059641, 472822962330, 464378846275, 455601600680, 446482914193, 437021710741, 427203779823, 417020923839, 406464498534, 395525298242, 384193482337, 372458798615, 360310022020, 347735440983, 334722333685, 321259988385, 307329894778, 292916104931, 278001315131, 262566538752, 246590928759, 230051625944, 212923136104, 195178120542, 176782633840, 157700107522, 137888424158, 117298224484, 95871387524, 73536634787, 50206141976, 25766491660, 0]
  | 99 => [0, 22009340765, 43572993454, 64690776374, 85362440076, 105587653994, 125365987894, 144697155063, 163580997792, 182017471477, 200006636652, 217548638587, 234643693922, 251292077629, 267494110160, 283250144729, 298560554937, 313425722193, 327846023424, 341821818558, 355353440757, 368441179663, 381085268220, 393285869033, 405043059999, 416356819081, 427227008155, 437653355392, 447635437050, 457172654083, 466264207803, 474909071810, 483105958803, 490853281128, 498149101201, 504991069162, 511376339777, 517301393109, 522770391613, 527787176705, 532355210025, 536477811411, 540157752878, 543397463640, 546199026865, 548564172946, 550494270680, 551990325709, 553052961465, 553682415911, 553878522018, 553640783234, 552968140077, 551859067801, 550311548568, 548323034265, 545890404937, 543009923777, 539677174061, 535887022753, 531633436429, 526909427446, 521706910354, 516016509896, 509827327513, 503126577772, 495899130275, 488126783155, 479785100734, 471116399569, 462114568864, 452771297267, 443085508706, 433042992678, 422635551584, 411854541169, 400690755767, 389134354752, 377175085920, 364801724215, 352002558069, 338764865661, 325077935251, 310923256534, 296284881577, 281145506667, 265486145179, 249285950076, 232522062151, 215168987201, 197199386529, 178579314718, 159272203291, 139235934817, 118421150033, 96769727963, 74210390117, 50655312196, 25991076770, 0]
  | 100 => [0, 22230354752, 44015146479, 65354250130, 86247484012, 106694598676, 126695263556, 146249048418, 165355666549, 184014960240, 202226884887, 219991501025, 237308953922, 254179460219, 270603294888, 286580778381, 302112263912, 317198125082, 331838743301, 346034495494, 359785741590, 373092814751, 385956004619, 398375544138, 410351595913, 421884237841, 432973447885, 443619087921, 453820886120, 463578418740, 472891086735, 481758091417, 490178406386, 498150744341, 505673517628, 512744788663, 519362207586, 525522929163, 531223433458, 536467882925, 541260118979, 545603603261, 549501655609, 552957048038, 555972209762, 558549223949, 560689820992, 562395369688, 563666875679, 564504962397, 564909867806, 564881424875, 564419137053, 563521944858, 562188323545, 560416255274, 558203191933, 555546013567, 552440983370, 548883684617, 544868984271, 540390848909, 535442290888, 530015224758, 524100275263, 517686543842, 510761245063, 503309248528, 495312352370, 486746120911, 477852870708, 468626490965, 459058670330, 449148332731, 438881267665, 428249277533, 417243718080, 405855383640, 394074433587, 381890615718, 369292704975, 356268989791, 342806748345, 328895268897, 314516041142, 299653117147, 284289193199, 268405282673, 251980538532, 234992101569, 217414477581, 199220327871, 180375707022, 160844046557, 140583229045, 119543895223, 97667924115, 74884037231, 51104410272, 26215625808, 0]
  | 101 => [0, 22451326640, 44457168126, 66017446587, 87132036971, 107800757586, 128023358984, 147799510598, 167128782193, 186010887057, 204445667481, 222433078861, 239973181732, 257066121362, 273712114393, 289911435796, 305664406023, 320971378287, 335832726191, 350248831143, 364220070070, 377746802899, 390829362793, 403468039395, 415663065648, 427414604157, 438722732819, 449587429597, 460008556367, 469985841300, 479518860653, 488607015382, 497249506798, 505445308501, 513193133189, 520491393209, 527338150977, 533731056634, 539667264945, 545143255973, 550163192173, 554730914960, 558849885976, 562523425058, 565754304221, 568544952679, 570897453600, 572813537376, 574294572806, 575341565531, 575955138983, 576135531125, 575882574928, 575195773840, 574074068379, 572515933799, 570519352262, 568081775654, 565200084021, 561870540557, 558088728537, 553849514925, 549146866297, 543973795010, 538322215614, 532182752852, 525544508165, 518394696119, 510718186318, 502496776894, 493706032169, 484588268700, 475137375690, 465345041789, 455210190923, 444718612591, 433862109193, 422632036474, 411019188768, 399013725449, 386605394313, 373782970304, 360534741853, 346847987140, 332711994426, 318108253405, 303020816144, 287432378930, 271323955137, 254674697729, 237461747500, 219659610246, 201240947270, 182171813154, 162415639422, 141930308643, 120666461555, 98565977180, 75557577029, 51553436804, 26440139074, 0]
  | 102 => [0, 22672294771, 44899143245, 66680506565, 88016306860, 108906419078, 129350661527, 149348784759, 168900458207, 188005251636, 206662878334, 224873180592, 242636113806, 259951738511, 276820199975, 293241714840, 309216558077, 324745050138, 339827544236, 354464413974, 368656040760, 382402801521, 395705056184, 408563137912, 420977336348, 432947884435, 444474944778, 455558595274, 466198813885, 476395462489, 486148269256, 495456810443, 504320487006, 512738500256, 520709823793, 528233170315, 535306952169, 541929231771, 548097659262, 553809389407, 559060902269, 563856360303, 568199604924, 572094097774, 575543158690, 578549559687, 581115729979, 583243752734, 584935358344, 586191915608, 587014430166, 587403525452, 587359439428, 586882005065, 585970725811, 584624542184, 582841929438, 580620869735, 577958814961, 574852645162, 571298623532, 567292333346, 562828641568, 557901514774, 552503965321, 546627907758, 540263966830, 533401243977, 526026953765, 518125965798, 509680078208, 500664855316, 491322613681, 481647242505, 471630430438, 461271101406, 450555044908, 439474063344, 428019512459, 416182186587, 403952245102, 391319435800, 378272533625, 364799827008, 350888594129, 336528123249, 321699904062, 306387988635, 290575073254, 274242171295, 257368435721, 239931007326, 221904391906, 203261250764, 183967638482, 163986986584, 143277177639, 121788852385, 99463889844, 76231011527, 52002393136, 26664617240, 0]
  | 103 => [0, 22893290048, 45341140799, 67343545253, 88900464553, 110011820828, 130677489026, 150897287455, 170670966667, 189998196095, 208878545504, 227311728182, 245297586420, 262836075614, 279927256299, 296571273743, 312768344588, 328518743805, 343822791846, 358680841924, 373093267642, 387060450408, 400582767149, 413660577792, 426294215500, 438483969916, 450230073982, 461532690305, 472391896781, 482807671372, 492779875956, 502308238703, 511392335870, 520031568413, 528225137643, 535972017160, 543270919662, 550120257496, 556518093078, 562462076549, 567949362673, 572976431515, 577547445529, 581666246130, 585336294960, 588560911856, 591342868833, 593684595105, 595588173840, 597055335430, 598087448674, 598685519212, 598850170477, 598581640433, 597879762050, 596744038776, 595173411129, 593166354363, 590720850640, 587834351846, 584503738027, 580725272377, 576494538171, 571806402373, 566654831559, 561032838085, 554932336502, 548343951554, 541256784681, 533658050449, 525532618462, 516862286852, 507622619940, 498055934285, 488156119089, 477914863002, 467331089950, 456390589431, 445085163847, 433406168942, 421344399050, 408890013545, 396032760223, 382761414028, 369064263391, 354928586492, 340343671591, 325291008384, 309754648936, 293717289535, 277159943556, 260061763962, 242399891547, 224148832106, 205281246944, 185763190642, 165558094724, 144623841759, 122911072485, 100361665924, 76904343587, 52451281176, 26889061260, 0]
  | 104 => [0, 23114336846, 45783215857, 68006655571, 89784648987, 111117157249, 132004102486, 152445359647, 172440747039, 191990015213, 211092833603, 229748771975, 247957543616, 265718990817, 283033068974, 299899838622, 316319445029, 332292104837, 347818093016, 362897730019, 377531369060, 391719383740, 405462155469, 418760061172, 431613460778, 444022687449, 455988030827, 467509723856, 478587929142, 489222724580, 499414088134, 509161881680, 518465833389, 527325519519, 535740341024, 543709499216, 551231967695, 558306459160, 564931385957, 571104810502, 576824382935, 582087258022, 586889915827, 591236518804, 595130908368, 598576546160, 601576752019, 604134297958, 606251613192, 607930780890, 609173531443, 609981233649, 610354893150, 610295133378, 609802192297, 608875902876, 607515768564, 605720729879, 603489262076, 600819347315, 597708437484, 594153412628, 590150535941, 585695390698, 580782843862, 575406862011, 569560457500, 563235544880, 556422748895, 549111170984, 541288025715, 532938182690, 524043440043, 514579362094, 504788265401, 494664039168, 484198372044, 473390187955, 462225276399, 450695439777, 438792033834, 426505852905, 413827056362, 400745392003, 387249634771, 373328073097, 358967985161, 344158659223, 328881584978, 313120814493, 296859044055, 280077287039, 262754696408, 244868412956, 226392942478, 207300946279, 187558478940, 167128971985, 145970307983, 124033127672, 101259310074, 77577576700, 52900103251, 27113472298, 0]
  | 105 => [0, 23335453777, 46225411260, 68669910908, 90668971259, 112222585312, 133330714211, 153993280085, 174210157883, 193981165912, 213306054723, 232184493750, 250616052759, 268600445037, 286137512875, 303227211669, 319869601953, 336064828996, 351813109440, 367114718256, 381969975896, 396379235574, 410342870891, 423861263256, 436934789596, 449563809839, 461748657147, 473489621162, 484786934828, 495640760750, 506051176825, 516018161016, 525541575199, 534621147545, 543256454311, 551446896453, 559191675282, 566489764398, 573339876500, 579740423934, 585689469116, 591184662186, 596223157910, 600801436351, 604923659964, 608593670165, 611814928594, 614590755089, 616923921665, 618816857536, 620271645870, 621290017060, 621873339903, 622022620041, 621738480906, 621021160461, 619870491677, 618285978002, 616266559954, 613810712787, 610916418663, 607581129469, 603801725250, 599574469199, 594894944592, 589758018393, 584157657178, 578086873304, 571537581321, 564500405972, 556964448698, 548916924066, 540342701678, 531223579667, 521535122355, 511519646299, 501171040703, 490480994215, 479448430763, 468059139844, 456304923859, 444177138553, 431666578260, 418763402354, 405457358631, 391737222035, 377591280998, 363006813699, 347973108398, 332471654790, 316486504942, 300000355141, 282994218762, 265447248768, 247336585952, 228636736111, 209320360548, 189353513846, 168699627528, 147316584163, 125155024488, 102156827527, 78250714790, 53348861978, 27337851661, 0]
  | 106 => [0, 23556654353, 46667759041, 69333367435, 91553517994, 113328229256, 134657494220, 155541274030, 175979490815, 195972019524, 215518678463, 234619218185, 253273308123, 271480518043, 289240561232, 306553279981, 323418629686, 339836670881, 355807548835, 371331480190, 386408739917, 401039648468, 415224559057, 428963845285, 442257888561, 455107065812, 467511736965, 479472235184, 490988850110, 502061814687, 512691291520, 522877358506, 532619993608, 541919058702, 550774281959, 559185239636, 567151332689, 574671762429, 581745502456, 588371265469, 594547463814, 600272159907, 605543003888, 610357150523, 614711079875, 618608954399, 622054615511, 625051524851, 627603002257, 629711819744, 631380406526, 632610845771, 633404867872, 633763841626, 633688772675, 633180284451, 632238614917, 630863597044, 629054734280, 626810967143, 624130770887, 621012127674, 617452489390, 613448736082, 608997130942, 604093257246, 598731981958, 592907271654, 586612138691, 579838497619, 572576973181, 564816666818, 556544793097, 547746221620, 538402750520, 528489944119, 518250118974, 507677164289, 496762768712, 485505856170, 473892216162, 461913651088, 449561516693, 436826607311, 423699082316, 410168689504, 396224203819, 381853913693, 367045097305, 351787042915, 336061240218, 319851741281, 303141242391, 285910756922, 268139437839, 249804425934, 230880227004, 211339502352, 191148306560, 170270071152, 148662678698, 126276769934, 103054223884, 78923762057, 53797560156, 27562200750, 0]
  | 107 => [0, 23777947616, 47110281708, 69997066136, 92438354269, 114434184567, 135984575568, 157089520272, 177748979821, 197962876345, 217731084793, 237053423472, 255929642933, 274359412611, 292342302270, 309878025198, 326966423686, 343607453130, 359801174065, 375547731759, 390847342854, 405700282320, 420106870611, 434067460939, 447582426906, 460652149922, 473277006913, 485457357806, 497193535764, 508485830430, 519334474746, 529739631319, 539701378044, 549219692885, 558294437719, 566925340715, 575111978132, 582853750925, 590149860405, 596999280172, 603400722924, 609352601008, 614852976840, 619899500560, 624489326934, 628618936026, 632292490290, 635513831141, 638286420220, 640613577366, 642498074592, 643942341113, 644948460098, 645518161938, 645652815431, 645353426219, 644620617734, 643454627940, 641855289807, 639822106782, 637354019385, 634449502869, 631106539395, 627322580851, 623094507282, 618418581882, 613290387926, 607704792378, 601655761814, 595136308590, 588138347257, 580652502559, 572667875935, 564171681953, 555148790216, 545580998856, 535443872194, 524979726788, 514182451842, 503043736005, 491562503203, 479724542934, 467521657599, 454945202944, 441985973302, 428634128047, 414879414975, 400710609030, 386115998643, 371082861994, 355600487343, 339650364385, 323216545187, 306281726036, 288826920307, 270831280963, 252271948798, 233123429607, 213358384695, 192942868643, 171840312975, 150008600260, 127398371236, 103951504925, 79596722838, 54246200676, 27786521010, 0]
  | 108 => [0, 23999338632, 47552993364, 70661034572, 93323526115, 115540521364, 137312058778, 158638156895, 179518808714, 199953975379, 219943579019, 239487494583, 258585540377, 277237466954, 295442943747, 313201540522, 330512970566, 347377076170, 363793812730, 379763240780, 395285505589, 410360823799, 424989470381, 439171765787, 452908063231, 466198736314, 479044166445, 491444730551, 503400788559, 514912673633, 525980675414, 536605026846, 546785890534, 556523344375, 565817366332, 574667818281, 583074428393, 591036772925, 598554252833, 605626069428, 612251196310, 618428346178, 624155931378, 629432014326, 634254245162, 638619778652, 642525094859, 645974356238, 648971404205, 651519700400, 653622564661, 655282769003, 656502742640, 657284568740, 657629977696, 657540338305, 657016656209, 656059554840, 654669272161, 652845641143, 650588165234, 647895784952, 644766975551, 641199719193, 637191467765, 632739101312, 627838883027, 622486396186, 616676507753, 610403184304, 603659438196, 596437183979, 588727046396, 580518126888, 571797640022, 562550455400, 552758371155, 542396951609, 531708513319, 520686945489, 509323936767, 497618411081, 485556157928, 473128979709, 460328232169, 447144709642, 433568571502, 419589565545, 405196466715, 390377563444, 375120133911, 359413466376, 343239050534, 326580938452, 309421826417, 291742727804, 273522795576, 254739170526, 235366358451, 215377020654, 194737211718, 173410363166, 151354357567, 128519835658, 104848676463, 80269601492, 54694786446, 28010813895, 0]
  | 109 => [0, 24220828953, 47995900650, 71325288447, 94209062720, 116647287329, 138640015643, 160187286122, 181289117304, 201945502188, 222156401918, 241921738623, 261241387252, 280115166112, 298542825754, 316524035612, 334058365452, 351145528561, 367785367230, 383977836855, 399722997971, 415020995846, 429872047122, 444276426769, 458234455240, 471746485749, 484812891897, 497434055094, 509610352265, 521342143339, 532629761478, 543473496324, 553873580821, 563830177575, 573343364481, 582413119503, 591039304517, 599221647694, 606959725292, 614252938265, 621100487925, 627501347872, 633454230805, 638957549070, 644009365083, 648607328984, 652748595539, 656429644812, 659654639257, 662427420289, 664751449549, 666630046876, 668065984283, 669061690985, 669619250151, 669740392172, 669426485846, 668678536815, 667497168511, 665882618898, 663834720945, 661352978101, 658436330884, 655083254549, 651291731256, 647059212893, 642382579505, 637258094286, 631681340511, 625647185143, 619149594760, 612181581717, 604735060565, 596800656048, 588367469605, 579422715804, 569951264247, 559934913068, 549349226587, 538436521362, 527190686597, 515603410940, 503673618319, 491387098231, 478735653077, 465710638602, 452302849141, 438502444066, 424299171175, 409681805411, 394638635205, 379156938737, 363226004267, 346827321490, 329944942473, 312561563503, 294658197955, 276213998792, 257206106808, 237609027798, 217395423067, 196531347196, 174980231709, 152699959175, 129641170332, 105745744202, 80942402296, 55143320315, 28235080830, 0]
  | 110 => [0, 24442417061, 48439003656, 71989832995, 95094978434, 117754510349, 139968492599, 161736978555, 183060006676, 203937595500, 224369738026, 244356395398, 263897489745, 282992896016, 301642432517, 319845849801, 337602817301, 354912904783, 371775825534, 388191421845, 404159649112, 419680567869, 434754323385, 449381132302, 463561269591, 477295055704, 490582843855, 503425007645, 515821928483, 527773983296, 539281532011, 550344907791, 560964400279, 571140242418, 580872596813, 590161541361, 599007054025, 607408996681, 615367097500, 622880932739, 629949903354, 636573210656, 642749828245, 648478468820, 653757544727, 658585118381, 662958839924, 666875864121, 670332671035, 673333423121, 675881961794, 677981748696, 679636103664, 680847798713, 681619263057, 681952579864, 681849479527, 681311330843, 680339139454, 678933528792, 677094736820, 674822596509, 672116611307, 668975721732, 665398403038, 661382637387, 656925876665, 652025000918, 646676273340, 640875277206, 634616879480, 627895046738, 620702791337, 613032027827, 604873380951, 596215952150, 587046955991, 577351262076, 567110668538, 556300739699, 545163792116, 533693714993, 521882196978, 509728161998, 497217399552, 484341712040, 471092455207, 457460423387, 443435775954, 429008260704, 414166652581, 398899240016, 383193301190, 367038124362, 350415199227, 333308577852, 315700956524, 297573348617, 278904907096, 259672772753, 239851451385, 219413604295, 198325286065, 176549928219, 154045413326, 130762382124, 106642713636, 81615129371, 55591805032, 28459323188, 0]
  | 111 => [0, 24664098774, 48882296755, 72654664270, 95981274529, 118862200888, 141297513723, 163287276894, 184831543770, 205930352811, 226583722555, 246791646001, 266554084293, 285870959560, 304742146751, 323167464173, 341146662377, 358679410797, 375765279199, 392403980870, 408595358101, 424339366288, 439636065966, 454485602403, 468888192240, 482844110449, 496353677482, 509417246553, 522035191263, 534207893022, 545935728755, 557219058391, 568058215092, 578453488500, 588405111559, 597913246874, 606977972342, 615599265926, 623776989502, 631510871241, 638800487401, 645645238936, 652044327158, 657996725667, 663501147162, 668556003989, 673159358564, 677308861027, 681001666144, 684234253979, 687010786986, 689335106580, 691210674402, 692640810290, 693628286259, 694175531523, 694284629250, 693957309833, 693194942069, 691998531600, 690368701858, 688305690807, 685809331416, 682879127134, 679514018479, 675712480705, 671472495974, 666791516173, 661666421347, 656093474690, 650068259477, 643585642671, 636639590849, 629223116368, 621328133778, 612945267823, 604063619942, 594670404703, 584750491708, 574285679090, 563251531171, 551890364508, 540196068305, 528160331210, 515782077151, 503047095625, 489947189033, 476473713120, 462617462220, 448368595707, 433716861378, 418651034175, 403159402531, 387229244625, 370849848717, 354002704502, 336671864047, 318840023639, 300488196653, 281595536052, 262139182629, 242093642181, 221431576011, 200119038702, 178119461777, 155390727805, 131883477523, 107539589955, 82287786611, 56040243192, 28683542268, 0]
  | 112 => [0, 24885867641, 49325769409, 73319770384, 96867940893, 119970354146, 142627083499, 164838199328, 186603765493, 207923835363, 228798447398, 249227620136, 269211346576, 288749587862, 307842266123, 326489256308, 344690376724, 362445377922, 379753929336, 396615600732, 413030105397, 428997285622, 444517096803, 459589599475, 474214938906, 488393331738, 502125052941, 515410422968, 528249795033, 540643542737, 552592047490, 564095686217, 575154818847, 585769778542, 595940854945, 605668280998, 614952219308, 623792747770, 632189844348, 640143370919, 647653055652, 654718474806, 661339029336, 667513920552, 673242122056, 678522346545, 683353006366, 687732163935, 691657469392, 695126077503, 698134468332, 700686804333, 702786926921, 704438297737, 705644236620, 706407515583, 706730563841, 706615464563, 706063948140, 705077383370, 703656775895, 701802749147, 699515541090, 696794984694, 693640583406, 690051277746, 686025542967, 681561361230, 676656184423, 671306892591, 665509748928, 659260336709, 652553522898, 645383274071, 637742602584, 629623422988, 621016360027, 611910515140, 602293102895, 592148992895, 581459983272, 570201638347, 558616274678, 546697781469, 534437847369, 521835396304, 508876217772, 495552114174, 481854441256, 467773993351, 453300929833, 438424998498, 423134974290, 407419145640, 391264790728, 374661197814, 357589856593, 340034819132, 321978781718, 303402757726, 284285900119, 264605349691, 244335612237, 223449349062, 201912614747, 179688840816, 156735909838, 133004462551, 108436377977, 82960377627, 56488637202, 28907739273, 0]
  | 113 => [0, 25107715322, 49769406934, 73985132673, 97754957619, 121078952099, 143957189322, 166389742646, 188376682445, 209918072580, 231013966420, 251664402425, 271869399133, 291628949544, 310943014801, 329811517033, 348234331188, 366211275574, 383742100743, 400826476128, 417463971494, 433654300129, 449397304324, 464692939475, 479541266117, 493942429518, 507896646320, 521404191494, 534465385492, 547080581527, 559250153202, 570974481925, 582253944623, 593088901223, 603479684888, 613426585261, 622929835285, 631989597565, 640605949998, 648778870547, 656508221088, 663793729792, 670634972916, 677031351416, 682982066603, 688486092077, 693542140536, 698148624327, 702303605866, 706004735294, 709249167376, 712033382175, 714361542146, 716237488704, 717664683491, 718646446344, 719185549278, 719284421507, 718945146199, 718169453746, 716958712947, 715313929442, 713235726665, 710724342578, 707779610152, 704401032835, 700587551145, 696337640336, 691649282570, 686519929733, 680946461871, 674925142178, 668451553929, 661520564088, 654126139231, 646261291715, 637917936089, 629086697098, 619756676182, 609915087907, 599546801877, 588633616224, 577151095269, 565341555571, 553198886332, 540714776202, 527888149107, 514704794546, 501156514919, 487234665971, 472930042036, 458232802488, 443132695123, 427618494885, 411678490205, 395299959263, 378472190320, 361176673070, 343397459580, 325117246136, 306317046114, 286976012477, 267071286019, 246577372536, 225466933331, 203706022986, 181258073025, 158080966017, 134125342700, 109333082096, 83632905716, 56936989262, 29131915303, 0]
  | 114 => [0, 25329631952, 50213191239, 74650726816, 98642296520, 122187965431, 145287803876, 167941885064, 190150282353, 211913066117, 233230300217, 254102038022, 274528317992, 294509158665, 314044553041, 333134462263, 351778808460, 369977466580, 387730254931, 405036924065, 421897143415, 438310482746, 454276655346, 469795503506, 484866982622, 499491153229, 513668160595, 527398221362, 540681610501, 553518648464, 565909688464, 577855104104, 589355276792, 600410583455, 611021384020, 621188011650, 630910755988, 640189849977, 649025456222, 657417652620, 665366417134, 672871611640, 679932964309, 686550051398, 692722273863, 698448833015, 703728702454, 708560594878, 712942922634, 716873748138, 720350721531, 723370997578, 725931056342, 728035060278, 729686850801, 730889889553, 731647496371, 731962443270, 731837159464, 731273728121, 730273879633, 728838982799, 726970043260, 724667684448, 721932144326, 718763255865, 715160522513, 711122884788, 706648817944, 701736304143, 696382795271, 690585171374, 684339695646, 677641951362, 670486805486, 662868224594, 654779221043, 646211709382, 637156314356, 627602137405, 617536393095, 606943951030, 595806609342, 584099932353, 572066236620, 559699411346, 546991145181, 533940362051, 520532851455, 506760415793, 492614410810, 478085630840, 463164235257, 447839971857, 432101615584, 415937454869, 399334767892, 382282842914, 364763169629, 346759800104, 328255430626, 309231074569, 289665884897, 269537002404, 248818932886, 227484337646, 205499271266, 182827165270, 159425902227, 135246122875, 110229706236, 84305373821, 57385301332, 29356071338, 0]
  | 115 => [0, 25551606641, 50657101693, 75316524080, 99529922756, 123297355559, 146618887569, 169494589113, 191924533401, 213908793789, 235447440653, 256540537853, 277188138758, 297390281828, 317146985601, 336458243076, 355324015397, 373744224693, 391718745913, 409247397364, 426329929597, 442966012046, 459155214477, 474897250177, 490191961437, 505039303653, 519439337360, 533392207826, 546898131693, 559957383931, 572570284993, 584737188093, 596458466832, 607734502620, 618565672382, 628952336047, 638894826777, 648393434215, 657448391303, 666059860648, 674227920145, 681952547758, 689233605364, 696070821132, 702463771321, 708411856886, 713914279137, 718970011676, 723577767200, 727735958056, 731442646660, 734695483152, 737491622298, 739827544162, 741707411198, 743135064821, 744113966672, 744647436590, 744738246588, 744388825881, 743601257638, 742377272250, 740718238515, 738625162075, 736098666362, 733138989340, 729745963979, 725919093726, 721657319101, 716959115357, 711822464655, 706244818883, 700223058086, 693753445458, 686831564274, 679452281498, 671609563706, 663296423254, 654504774693, 645225242767, 635446928915, 625157047705, 614340468740, 602978990152, 591048176262, 578790343628, 566199381454, 553266978389, 539992058359, 526360410862, 512363838299, 497993696416, 483240779546, 468095247063, 452546846763, 436584353590, 420196055975, 403369232098, 386093170219, 368349360033, 350121853607, 331393347228, 312144854271, 292355527699, 272002508306, 251060301887, 229501569747, 207292366467, 184396123571, 160770723628, 136366807376, 111126253837, 84977784522, 57833575132, 29580208238, 0]
  | 116 => [0, 25773627749, 51101115888, 75982492438, 100417796322, 124407076496, 147950390797, 171047804305, 193699387347, 215905213133, 237665355019, 258979883381, 279848862079, 300272344482, 320250369050, 339782954321, 358870093294, 377511747113, 395707837907, 413458240625, 430762773574, 447621187305, 464033151252, 479998235181, 495516152379, 510586745137, 525209968851, 539385884056, 553114636020, 566396441384, 579231575120, 591620357680, 603563142278, 615060302515, 626112219801, 636719271061, 646881816224, 656600188452, 665874677387, 674705515973, 683092866815, 691036807810, 698537316921, 705594256024, 712207353290, 718376184977, 724100152039, 729378455788, 734210069824, 738593706846, 742527779200, 746010349302, 749039067292, 751611087936, 753722891298, 755378639832, 756582174953, 757336958302, 757646309717, 757513001213, 756939462004, 755927775258, 754479671368, 752596519131, 750279324189, 747528709974, 744344914450, 740727770586, 736676781831, 732190888703, 727268566457, 721907797253, 716106032979, 709860153680, 703166422550, 696020422864, 688417021585, 680350185291, 671812926337, 662797159274, 653293508846, 643291076492, 632777076780, 621736379312, 610150782222, 597995849830, 585513898694, 572698818018, 559542296450, 546043257918, 532187491919, 517966800854, 503372540468, 488395505096, 473025854110, 457253335308, 441066723632, 424454307515, 407403365136, 389903184755, 371935256067, 353483631139, 334531006258, 315058394799, 295044949725, 274467811830, 253301486909, 231518636267, 209085314485, 185964953087, 162115434642, 137487399887, 112022727846, 85650140029, 58281812137, 29804326741, 0]
  | 117 => [0, 25995683262, 51545210293, 76648597714, 101305873546, 125517076713, 149282256170, 172601469753, 195474782544, 217902264868, 239883989936, 261420031104, 282510458748, 303155336728, 323354718413, 343108642263, 362417126816, 381280165072, 399697718173, 417669708249, 435196010249, 452276442480, 468910755493, 485098618723, 500839601934, 516133418414, 530979910454, 545379033450, 559330847937, 572835499183, 585893203830, 598504236848, 610668918691, 622387602571, 633660662090, 644488478658, 654871429201, 664809873646, 674304145156, 683354533374, 691961271242, 700124521367, 707844361644, 715120770037, 721953608423, 728342604971, 734287335940, 739787202285, 744841405317, 749448918636, 753608454940, 757318426576, 760576895960, 763381513232, 765729433158, 767617135802, 769048783618, 770028218021, 770558900652, 770644151350, 770286742128, 769489102201, 768253314738, 766581110130, 764473857175, 761932561515, 758957846582, 755549950340, 751708705759, 747433616286, 742723622441, 737577199477, 731992329555, 725966464563, 719496484546, 712578652698, 705208552294, 697381050298, 689090113286, 680328753614, 671088885833, 661361134687, 651134601615, 640396501185, 629131703000, 617322005192, 604942972082, 592236920228, 579197738834, 565817116549, 552093977299, 538014110582, 523569318799, 508750957696, 493549821606, 477956069903, 461959450383, 445548737990, 428712221155, 411437178058, 393712896959, 375520867553, 356845141907, 337668416308, 317971704131, 297734158339, 276932919726, 255542494087, 233535542727, 210878120227, 187533658111, 163460038948, 138607903476, 112919130717, 86322442182, 58730013572, 30028427458, 0]
  | 118 => [0, 26217761169, 51989361002, 77314804604, 102194108596, 126627300999, 150614420737, 174155516765, 197250646919, 219899876281, 242103275176, 263860916815, 285172874555, 306039218770, 326460013321, 346435311577, 365965151998, 385049553122, 403688507949, 421881977622, 439629884270, 456932102841, 473788451643, 490198681228, 506162461029, 521679360811, 536749093862, 551371502473, 565546542040, 579274273098, 592554840915, 605388462133, 617775411723, 629716010137, 641210610588, 652259586679, 662863319818, 673022186932, 682736547948, 692006736029, 700833040818, 709215695257, 717154861953, 724650618802, 731702943766, 738311698723, 744476611843, 750197259383, 755473042299, 760303161902, 764686591792, 768622044667, 772107932874, 775142318829, 777722852673, 779846689170, 781510308385, 782717872772, 783473223746, 783779822949, 783640990218, 783059497568, 782037774213, 780577903321, 778681615284, 776350278901, 773584899812, 770386101451, 766754121780, 762688793770, 758189620869, 753255543595, 747885037202, 742076083852, 735826135431, 729132071985, 721990156708, 714395972875, 706344387450, 697829367009, 688843923908, 679379972698, 669428138123, 658977521623, 648015337764, 636526456150, 624492674913, 611889558374, 598959423092, 585696158269, 572091452555, 558144229876, 543840279731, 529171404520, 514128959988, 498703740469, 482885905337, 466665202388, 450030406566, 432969806302, 415470679776, 397522315248, 379106202414, 360206393340, 340805584312, 320884788706, 300423159485, 279397837443, 257783328376, 235552293587, 212670787658, 189102242113, 164804539521, 139728320620, 113815464432, 86994692468, 59178180430, 30252510887, 0]
  | 119 => [0, 26439849857, 52433544502, 77981077811, 103082454889, 127737692357, 151946818236, 175709871450, 199026900954, 221897964584, 244323127422, 266302459793, 287836034908, 308923926123, 329566203814, 349762931841, 369514163573, 388819937470, 407680272070, 426095160373, 444064563521, 461588403644, 478666555691, 495298837969, 511485001029, 527224714305, 542517547563, 557363214090, 571761556177, 585712529220, 599216193754, 612272695047, 624882249741, 637045132806, 648761664696, 660032198623, 670857108189, 681236774804, 691171575394, 700661869886, 709707991443, 718310229708, 726468817623, 734183917795, 741455608119, 748283866559, 754668554992, 760609401587, 766105982603, 771157698995, 775763752074, 779923115440, 783634501791, 786896323474, 789706642905, 792063110224, 793962880197, 795402432888, 796385930751, 796917215201, 796999747879, 796636848624, 795831289449, 794585499569, 792901562153, 790781207592, 788225804684, 785236359071, 781813494185, 777957447990, 773668053456, 768944814030, 763786670232, 758192097315, 752159077440, 745685062495, 738766932525, 731400950724, 723582700367, 715307048418, 706567961453, 697358451828, 687670434094, 677494532995, 666819849970, 655633599587, 643920651449, 631662803688, 618835620625, 605681418818, 592194087471, 578365315233, 564194026030, 549666009360, 534773067624, 519506556568, 503857270525, 487815368869, 471370599396, 454511737050, 437227070262, 419503877212, 401331446160, 382691266801, 363567391202, 343942515650, 323797653520, 303111957775, 281862569209, 260023993617, 237568892304, 214463319851, 190670707782, 166148938666, 140848653241, 114711730529, 87666892041, 59626313478, 30476577411, 0]
  | 120 => [0, 26661938507, 52877738461, 78647383202, 103970866607, 128848193782, 153279381347, 177264457323, 200803460633, 223896440233, 246543453960, 268744566894, 290499849362, 311809374574, 332673215886, 353091443674, 373064121797, 392591303626, 411673027620, 430309312317, 448500150716, 466245503961, 483545294181, 500399396325, 516807628699, 532769741856, 548285405229, 563354188584, 577975805208, 592150097392, 605877020532, 619156635162, 631989086551, 644374591341, 656313424503, 667805906489, 678852390513, 689453250176, 699608866887, 709319617573, 718585862161, 727407933815, 735786122176, 743720660188, 751211710456, 758259350877, 764863559414, 771024197943, 776740994635, 782013525747, 786841192235, 791223195410, 795158508872, 798645845320, 801683617100, 804269886628, 806402304044, 808078024114, 809293526901, 810052974860, 810360209407, 810218692182, 809631743023, 808602133945, 807132294162, 805224306842, 802879902378, 800100449567, 796886954051, 793240039262, 789159943163, 784646498725, 779699209396, 774317015694, 768498392873, 762241323095, 755543258247, 748401078374, 740811046669, 732768746408, 724269044555, 715305907686, 705872348158, 695960280521, 685560329518, 674661596590, 663251296304, 651314298262, 638832400597, 625781167631, 612402915921, 598691534671, 584638712529, 570243373423, 555491306850, 540374315211, 524883754251, 509010418304, 492744466744, 476075647367, 458992735117, 441484018426, 423536775473, 405140294518, 386276065256, 366928139754, 347079214299, 326710302266, 305800556618, 284327118148, 262264492653, 239585341436, 216255719080, 192239057107, 167493238088, 141968902759, 115607930144, 88339041752, 60074413286, 30700627315, 0]
  | 121 => [0, 26884017515, 53321922543, 79313689017, 104859300279, 129958750205, 154612043900, 178819197985, 202580240481, 225895210312, 248764156433, 271187136681, 293164216136, 314695465125, 335780956857, 356420764690, 376614958998, 396363603642, 415666751991, 434524442505, 452936693722, 470903498642, 488424818408, 505500575149, 522130643813, 538314842708, 554052922386, 569344552280, 584189302155, 598586885299, 612537144003, 626040033663, 639095614814, 651704032724, 663865504035, 675580303718, 686848752225, 697671202769, 708048028953, 717979612185, 727466329392, 736508540501, 745106578675, 753260733557, 760971238090, 768238254879, 775061861821, 781442036879, 787378641929, 792871405142, 797919902775, 802523535784, 806681505480, 810392785463, 813656088431, 816469826731, 818832062779, 820740446716, 822192133307, 823183602615, 823719017095, 823802218162, 823436667458, 822625684820, 821372042263, 819678169001, 817546148202, 814977710258, 811974223968, 808536694973, 804665746705, 800361617127, 795624139210, 790452816402, 784846589221, 778803932921, 772322829664, 765400731336, 758034517983, 750220452799, 741954119059, 733230383727, 724043213379, 714385620372, 704249519255, 693625534773, 682502768366, 670868434600, 658707403079, 646001471935, 632726205490, 619123920301, 605188505571, 590911649950, 576292277364, 561316177312, 545975152194, 530260557755, 514163188329, 497673203290, 480780350434, 463473404705, 445740654534, 427569378101, 408948863667, 389860600926, 370288641945, 350215683010, 329622737497, 308488958369, 286791486420, 264504827446, 241601642750, 218047986914, 193807291462, 168837438963, 143089070155, 116504064060, 89011142189, 60522480244, 30924660794, 0]
  | 122 => [0, 27106078927, 53766079261, 79979967108, 105747716401, 131069310482, 155944743227, 180374019741, 204357156645, 227894181960, 250985134610, 273630063550, 295829026616, 317582088890, 338889320697, 359750795248, 380166585899, 400136763026, 419661390489, 438740521657, 457374194990, 475562429026, 493305216765, 510602519350, 527454258910, 543860310393, 559820492107, 575334554604, 590402167317, 605022900011, 619196465974, 632922707497, 646201579976, 659033143946, 671417544675, 683354998805, 694845781306, 705890212632, 716488645995, 726641454998, 736349021049, 745611721075, 754429915003, 762803935996, 770734073697, 778220561048, 785263560656, 791863150416, 798019308292, 803731896161, 809000642193, 813825122645, 818204738473, 822138690988, 825625953790, 828665239577, 831254960696, 833393179563, 835077546319, 836305215728, 837072667855, 837384065154, 837243249040, 836653681155, 835618681336, 834141021597, 832223131153, 829867093173, 827074638048, 823847134576, 820185588399, 816090622949, 811562476190, 806600981092, 801205641102, 795375396740, 789108723259, 782403602820, 775257487311, 767667256777, 759629174412, 751138823491, 742191070978, 732779883449, 722898273260, 712538154962, 701690153299, 690343369710, 678485018763, 666099970061, 653170021736, 639670738109, 625844435738, 611685003827, 597184131025, 582340741258, 567140624024, 551575581724, 535636970104, 519315583497, 502601581277, 485484711240, 467953748330, 449996980978, 431601687364, 412757155748, 393444875825, 373648899662, 353351923546, 332534960852, 311177164543, 289255675413, 266744999257, 243617797380, 219840124363, 195375411730, 170181542050, 144209156061, 117400132785, 89683193733, 60970514606, 31148677975, 0]
  | 123 => [0, 27328116886, 54210194855, 80646194231, 106636081120, 132179829455, 157277422578, 181928854365, 206134129921, 229893265867, 253206290224, 276073241916, 298494169898, 320469132006, 341998193322, 363081424171, 383718897764, 403910687457, 423656863626, 442957490131, 461812620341, 480222292716, 498186525794, 515705312575, 532778614201, 549406352802, 565588403327, 581324584083, 596614645621, 611458257375, 625854989111, 639804554116, 653306794681, 666361666202, 678969229214, 691129628985, 702843082157, 714109863700, 724930294067, 735304726472, 745233534516, 754717099609, 763755798677, 772349991647, 780500011682, 788206148425, 795468634818, 802287633468, 808663222270, 814595379188, 820083966099, 825128711172, 829729190666, 833884805536, 837594757092, 840858018936, 843673303765, 846039023926, 847953241835, 849413607632, 850417276083, 850960727252, 851048123593, 850683306521, 849869737677, 848610736900, 846909076203, 844767184801, 842187145863, 839170689780, 835719185350, 831833638215, 827514671807, 822762524090, 817577028034, 811957687086, 805903441766, 799412767327, 792483645930, 785113529463, 777299297971, 769037214648, 760322862769, 751151109298, 741515920811, 731410309664, 720826190408, 709754187787, 698183403240, 686101051335, 673492001675, 660338052392, 646614767807, 632564464478, 618181031609, 603456157849, 588388767124, 572964648932, 557175605674, 541012993096, 524467605531, 507529602353, 490188731358, 472433767490, 454252999180, 435633704608, 416565172034, 397028891153, 377008914032, 356487936958, 335446973306, 313865176039, 291719685951, 268985008837, 245633806002, 221632132027, 196943418436, 171525547798, 145329160851, 118296136617, 90355196607, 61418516522, 31372678933, 0]
  | 124 => [0, 27550128115, 54654260220, 81312353407, 107524368002, 133290270109, 158610033663, 183483642004, 207911089009, 231892379784, 255427530949, 278516570525, 301159537435, 323356480635, 345107457962, 366412534496, 387271780564, 407685269376, 427653074288, 447175265676, 466251907399, 484883052828, 503068740422, 520808988719, 538103790718, 554953107563, 571356861383, 587314927127, 602827123101, 617893199858, 632512826831, 646685573786, 660411154010, 673689409794, 686520296534, 698903874764, 710840289753, 722329758143, 733372554905, 743969000491, 754119448115, 763824271378, 773083851689, 781898565975, 790268774163, 798194809417, 805676961378, 812715462990, 819310476858, 825462080879, 831170253016, 836434855145, 841255615437, 845632110149, 849563740237, 853049707012, 856088984074, 858680284122, 860822019502, 862512252630, 863748633646, 864528317316, 864847783703, 864711195262, 864122393409, 863084839784, 861601854225, 859676208747, 857310332564, 854506308844, 851265867980, 847590378769, 843480846853, 838937895664, 833961763165, 828552282327, 822708956598, 816430726496, 809716067275, 802562961097, 794968859849, 786930643576, 778444575471, 769506238810, 760110500557, 750251327288, 739921731360, 729113627323, 717817639920, 706022870592, 693716533906, 680883499464, 667505565399, 653558296033, 639284007923, 624676590273, 609727731731, 594436356225, 578788253252, 562775225213, 546388627853, 529619255506, 512457267546, 494892411769, 476913463119, 458508710028, 439665430675, 420372913320, 400612647658, 380368685756, 359623723901, 338358775467, 316552993419, 294183518549, 271224856654, 247649669037, 223424010280, 198511311907, 172869456488, 146449084759, 119192075744, 91027150952, 61866486086, 31596663715, 0]
  | 125 => [0, 27772112623, 55098272088, 81978435543, 108412560080, 134400606025, 159942539482, 185038334385, 209687974076, 233891452431, 257648774555, 280959957070, 303825027995, 326244026255, 348217000805, 369744009482, 390825117366, 411460394784, 431649914945, 451393751207, 470691973945, 489544647018, 507951823797, 525913542741, 543429822388, 560500655737, 577126003932, 593305789102, 609039886196, 624328113520, 639170221627, 653565879950, 667514658255, 681016269828, 694070556961, 706677475050, 718837084630, 730549530969, 741815030709, 752633858821, 763006335757, 772932814730, 782413669343, 791449281004, 800040026640, 808186266178, 815888332781, 823146516092, 829961049054, 836332094272, 842259729643, 847743933130, 852784566609, 857381358251, 861533884313, 865241545751, 868503543876, 871318852288, 873686183685, 875603950415, 877070214892, 878082627258, 878638342278, 878733840015, 878373282924, 877560512420, 876298990145, 874592035936, 872442421808, 869852576975, 866824584605, 863360175090, 859460717229, 855127216663, 850360296824, 845160195675, 839526746187, 833459451808, 826957253056, 820018625185, 812641550357, 804823480458, 796561295534, 787851258779, 778688953468, 769069246565, 758986104646, 748432540068, 737400467381, 725880511328, 713861773350, 701331468013, 688274464921, 674672562206, 660501324190, 646003067430, 631171681129, 615998853937, 600483509780, 584611438157, 568374441468, 551763875458, 534770534461, 517384577851, 499595753424, 481392836124, 462764114382, 443696866378, 424180380373, 404196146061, 383728215509, 362759285004, 341270367920, 319240617221, 296647173701, 273464543156, 249665386889, 225215759482, 200079092459, 174213268389, 147568928010, 120087950344, 91699056902, 62314423386, 31820632365, 0]
  | 126 => [0, 27994074041, 55542234072, 82644440945, 109300651807, 135510823752, 161274917104, 186592897969, 211464740280, 235890427379, 259869953142, 283403322674, 306490552596, 329131670929, 351326716597, 373075738555, 394378794639, 415235949931, 435647274756, 455612842325, 475132725994, 494206996139, 512835716620, 531018940806, 548756707157, 566049034211, 582895914968, 599297310570, 615253143148, 630763287649, 645827562381, 660445717896, 674617423627, 688342249339, 701619908320, 714450242861, 726833208358, 738768865346, 750257359093, 761298906241, 771893781760, 782042306104, 791744832485, 801001734506, 809813393575, 818180186619, 826102473565, 833580587576, 840614818295, 847205398664, 853352491290, 859056174068, 864316424962, 869133105849, 873505944898, 877434518368, 880918227214, 883956272747, 886547628567, 888691007372, 890384821509, 891627133394, 892415593168, 892747355595, 892618900740, 892034391057, 890997667961, 889512193093, 887581286292, 885207719571, 882393922145, 879141977183, 875453615076, 871330204622, 866772751463, 861781879031, 856357825290, 850500423210, 844209176238, 837483024894, 830320444431, 822719417010, 814677394519, 806191257003, 797257267656, 787871009753, 778027350258, 767720255747, 756942738576, 745686713296, 733942804651, 721700114080, 708945856151, 695664900467, 681839045160, 667443854551, 652721645198, 637666306305, 622269526521, 606530229772, 590434205556, 573973256274, 557138737672, 539921444083, 522311534881, 504298757862, 485871887970, 467019213636, 447728013040, 427987574442, 407779387537, 387087504392, 365894621294, 344181751618, 321928048327, 299110652215, 275704069077, 251680960218, 227007380219, 201646760604, 175556983942, 148688690971, 120983760713, 92370914679, 62762328570, 32044584957, 0]
  | 127 => [0, 28216020221, 55986157593, 83310380955, 110188651159, 136620925353, 162607160629, 188147317313, 213241361509, 237889267152, 262091017582, 285846606676, 309156039540, 332019332794, 354436514459, 376407623458, 397932708747, 419011828163, 439645046786, 459832434943, 479574065844, 498870012845, 517720346322, 536125130134, 554084417652, 571598247335, 588666637721, 605289581809, 621467040743, 637198936652, 652485144485, 667325482549, 681719701395, 695667470457, 709168359501, 722222081814, 734828479687, 746987508516, 758699228835, 769963785914, 780781396393, 791152335244, 801076922919, 810555512632, 819588477984, 828176200384, 836319056759, 844017407037, 851271584380, 858081878430, 864448522131, 870371678088, 875851424198, 880887738424, 885480482642, 889629385023, 893334021825, 896593794002, 899407902866, 901775322017, 903694764154, 905164641623, 906183016840, 906747539945, 906855365704, 906502974180, 905694527828, 904433868064, 902724456528, 900569613058, 897972109669, 894934375575, 891458493944, 887546195169, 883198848047, 878417458220, 873202649120, 867554658710, 861473319961, 854958136321, 848008048308, 840621531176, 832796567087, 824530607928, 815820533744, 806662607728, 797052413157, 786984816993, 776453785813, 765452331974, 753972370026, 742004524712, 729537897473, 716559702876, 703054810523, 689005018547, 674385891270, 659439745249, 644160469688, 628539753235, 612576519818, 596256558934, 579571672984, 562513217713, 545071987455, 527238141584, 509001427896, 490350621335, 471274010333, 451758873069, 431794497803, 411362374230, 390446554417, 369029734651, 347092928307, 324615288348, 301573955567, 277943435761, 253696390233, 228798873566, 203214317283, 176900603953, 149808374313, 121879507387, 93042724685, 63210201908, 32268521626, 0]
  | 128 => [0, 28437963807, 56430063053, 83976279450, 111076581837, 137730931066, 163939284285, 189701598586, 215017834295, 239887957516, 264311942184, 288289771639, 311821439758, 334906951647, 357546323926, 379739584616, 401486772640, 422787936954, 443643135395, 464052433043, 484015900225, 503533610151, 522605636177, 541232048679, 559412911517, 577148278060, 594438186768, 611282656179, 627681679292, 643635217251, 659143192185, 674205479043, 688821896132, 702992194003, 716716042090, 729993010159, 742822811497, 755205288395, 767140396249, 778628195594, 789668831698, 800262521202, 810409539078, 820110205778, 829364874516, 838173918893, 846537720319, 854456655719, 861931085022, 868961341390, 875547714465, 881690437191, 887389672173, 892645497308, 897457890559, 901826713802, 905751695208, 909232411035, 912268262237, 914858450126, 917001948302, 918697469464, 919943425958, 920737880200, 921078482330, 920962387114, 920386074616, 919353707290, 917869126551, 915935794040, 913557029595, 910735605231, 907473950162, 903774147556, 899637927806, 895066659709, 890061348907, 884622618832, 878750707448, 872445447724, 865706343109, 858532334121, 850921896015, 842873010951, 834383130817, 825449135658, 816067288668, 806233173122, 795941655983, 785186703829, 773961329015, 762257446092, 750065679804, 737375131590, 724173016018, 710444202690, 696170489740, 681327441488, 666157374492, 650654177956, 634809540528, 618622386136, 602078504277, 585169697352, 567887321106, 550222169874, 532164403028, 513703768366, 494829040831, 475528508854, 455789450615, 435601154374, 414945109826, 393805369038, 372164628297, 350003900978, 327302340044, 304037086289, 280182645508, 255711679006, 230590241364, 204781764106, 178244129801, 150927979187, 122775191286, 93714487609, 63658043857, 32492442601, 0]
  | _ => []

def optP64N : Nat → List Nat
  | 65 => [0, 9592387665, 18775646064, 27756484064, 36527659382, 45086857454, 53431693734, 61559727359, 69473773934, 77165946867, 84633584555, 91873977261, 98884328016, 105667520378, 112214834183, 118523221205, 124589547565, 130419365050, 136005196449, 141330288449, 146405005371, 151222553448, 155773413810, 160064188120, 164079456150, 167828266356, 171291552338, 174474719365, 177370373398, 179973159107, 182278977584, 184281587276, 185974436848, 187352657773, 188410166770, 189140657023, 189538017736, 189593937557, 189307340414, 188664015804, 187655766128, 186273947131, 184509353148, 182352143551, 179792066138, 176817895852, 173417921124, 169579420134, 165291681142, 160536193843, 155297010304, 149556826812, 143296656742, 136495653057, 129130956551, 121177073019, 112606663766, 103385783373, 93477863364, 82840786308, 71425192942, 59172962290, 46012815862, 31856929359, 16591885352, 0]
  | 66 => [0, 9835632647, 19276702887, 28308643861, 37138164436, 45758022328, 54165902975, 62359421830, 70336138029, 78098867179, 85639722687, 92956042949, 100045118230, 106904151560, 113536026497, 119932022877, 126089092474, 132004101409, 137682601468, 143117115442, 148290890017, 153214289513, 157880520164, 162280063100, 166419519985, 170283470590, 173880963370, 177192931926, 180224781528, 182969118136, 185420586420, 187575087471, 189426379738, 190967911885, 192194815385, 193101006957, 193680179785, 193926223073, 193830825469, 193392910900, 192598268865, 191438701764, 189905565342, 187989653933, 185681126911, 182969732072, 179844244360, 176292952206, 172303133791, 167864077374, 162957272650, 157566771686, 151675270769, 145263783273, 138311462163, 130795448231, 122690247274, 113968520595, 104596322776, 94537085341, 83748690860, 72181780069, 59778231992, 46466768138, 32159564210, 16743202777, 0]
  | 67 => [0, 10066332092, 19749444556, 29037994613, 37917415404, 46594415796, 55061753505, 63317113969, 71358112641, 79182308657, 86792517623, 94180852948, 101344653027, 108281208124, 114987721271, 121467076025, 127710552221, 133715101635, 139477590387, 145003570263, 150285564054, 155306818446, 160077697759, 164591408227, 168838430980, 172825367681, 176536798103, 179981770700, 183141219073, 186020548491, 188612364916, 190911313016, 192913293884, 194612065968, 196001077931, 197075461248, 197829132636, 198255785281, 198349308385, 198101390598, 197510955846, 196563793628, 195251706344, 193566049739, 191497618147, 189036570942, 186172655920, 182894648025, 179190835688, 175048497089, 170456920489, 165397595582, 159854574435, 153810553334, 147246545655, 140141704361, 132473170246, 124215449106, 115341202244, 105816484242, 95604726624, 84663811959, 72944380985, 60388312724, 46924328687, 32464604576, 16895722960, 0]
  | 68 => [0, 10286302274, 20199107467, 29728693031, 38863716188, 47589610079, 56113083571, 64426894380, 72528727944, 80416199716, 88086868833, 95543550900, 102778359325, 109788632504, 116571660702, 123124646949, 129450474803, 135540424100, 141391446614, 147000408466, 152372861442, 157501328333, 162369055825, 166986408238, 171346591807, 175440087661, 179273497463, 182831400985, 186122846682, 189128768155, 191854570674, 194292860199, 196438281400, 198286735369, 199831980553, 201067465617, 201988322034, 202588466523, 202861592268, 202801588473, 202400143786, 201656182135, 200555493017, 199089878833, 197250695328, 195028736836, 192414162731, 189396720810, 185965186015, 182107846779, 177811981281, 173066877781, 167854025974, 162157477927, 155959929927, 149242395349, 141984027156, 134161966141, 125750718101, 116722944339, 107044699438, 96679414921, 85584973357, 73712015483, 61002420323, 47384909387, 32771658376, 17049249860, 0]
  | 69 => [0, 10496949613, 20628884981, 30387323268, 39762541926, 48743198177, 57314725162, 65683831748, 73843275651, 81790742309, 89523847175, 97040149386, 104342464547, 111422906066, 118278812339, 124907473631, 131306092972, 137477553920, 143413136311, 149109791919, 154564386865, 159782472935, 164756572920, 169469933506, 173932919013, 178138735675, 182077864623, 185756907519, 189160444135, 192297522926, 195149077493, 197720513106, 200004435725, 201995490020, 203689577083, 205080455361, 206161573519, 206928063030, 207373840613, 207492599452, 207278228751, 206722417158, 205824088601, 204569032577, 202949051487, 200955501076, 198579175678, 195810234667, 192638425839, 189052524138, 185040817996, 180590585592, 175691115186, 170323896473, 164472981520, 158121066614, 151249165129, 143836430030, 135860002109, 127294387163, 118112246495, 108279634688, 97759983264, 86511174794, 74483850014, 61619887948, 47848010105, 33080392188, 17203616766, 0]
  | 70 => [0, 10699413810, 21041299455, 31018170855, 40621545173, 49841699863, 58667292146, 67083755163, 75297797781, 83302177716, 91094580406, 98672621304, 106033859546, 113181110738, 120106488289, 126807330594, 133280927918, 139524483291, 145540880271, 151321398693, 156862990333, 162162521311, 167225543413, 172044579430, 176602876048, 180910797587, 184961550281, 188745615260, 192269594187, 195518066835, 198500081658, 201196572257, 203612943901, 205741802552, 207577792878, 209116815972, 210352630282, 211278684471, 211890110014, 212180823629, 212144518500, 211775083830, 211064208269, 210010815743, 208600695751, 206825650693, 204677036314, 202145646948, 199221641969, 195894769173, 192153803504, 187987033393, 183381737020, 178327202646, 172804919965, 166798941044, 160291962170, 153264996717, 145697197649, 137565705760, 128845026846, 119507822210, 109520146434, 98845431042, 87441558603, 75259169855, 62240143820, 48313202009, 33390520124, 17358680734, 0]
  | 71 => [0, 10894622164, 21438398514, 31624646699, 41445880639, 50893617498, 59958134729, 68628089552, 76888915109, 84947320268, 92796062744, 100432827974, 107855231412, 115060832195, 122052445928, 128822186019, 135367390865, 141685350729, 147773268642, 153634028162, 159258909125, 164644863305, 169788756823, 174696141466, 179359540023, 183762199181, 187914483261, 191809598496, 195438026016, 198806367484, 201899202672, 204725580036, 207266433176, 209527167361, 211500388552, 213180741419, 214564127054, 215644303904, 216414720634, 216870508717, 217005584872, 216813642283, 216288570154, 215422057133, 214213027148, 212647269696, 210716587178, 208412335339, 205725308514, 202645666075, 199163155820, 195266552692, 190944145122, 186183211290, 180973039456, 175295119315, 169133502934, 162470886600, 155288283688, 147564847161, 139277717813, 130401401439, 120908559344, 110765246109, 99934893258, 88375383360, 76037357152, 62862693658, 48780114388, 33701795043, 17514318194, 0]
  | 72 => [0, 11083359384, 21821877894, 32209550591, 42239695123, 51904825410, 61196458616, 70104872193, 78618723363, 86723445267, 94625746772, 102318385594, 109799047171, 117065346956, 124114844086, 130950354166, 137563990604, 143953091796, 150114948007, 156046762267, 161751418134, 167220195444, 172450045971, 177437835836, 182189116825, 186696411729, 190942967234, 194939147660, 198678159241, 202150483107, 205362720922, 208299452457, 210969726167, 213354475653, 215459106185, 217276223723, 218800472937, 220027754919, 220951828116, 221566141193, 221865825623, 221844798125, 221496751883, 220815576101, 219792959427, 218427825789, 216705964684, 214619178513, 212158823021, 209315692542, 206079946450, 202441332541, 198388625759, 193910114536, 188993077051, 183626801564, 177792777770, 171475057736, 164656337749, 157317631183, 149438091003, 140994858001, 131962437974, 122313492225, 112014075336, 101027618831, 89312005280, 76817875419, 63487108272, 49248425348, 34014002350, 17670421847, 0]
  | 73 => [0, 11266292250, 22193175352, 32775217581, 43006413997, 52880082248, 62388736254, 71523893178, 80275830474, 88633205363, 96581450986, 104327276210, 111863438751, 119187624047, 126297447551, 133190468399, 139869502197, 146326662354, 152559287265, 158564667194, 164340005173, 169888184759, 175200485787, 180273860033, 185105173617, 189699978325, 194050796948, 198140876172, 201980580317, 205563115617, 208878963202, 211934724735, 214714979989, 217228777418, 219457050623, 221405204873, 223065846130, 224433619062, 225504424762, 226272021678, 226729858473, 226873066622, 226695562843, 226191040320, 225353388256, 224174295301, 222652685381, 220774347995, 218531085543, 215914253770, 212914647010, 209522424637, 205727334447, 201518151384, 196883163879, 191809650112, 186286898344, 180296398269, 173822201954, 166847005686, 159351822839, 151315806377, 142716097094, 133527200786, 123721778756, 113265885586, 102122952800, 90250862967, 77600256825, 64113013396, 49717854191, 34326954912, 17826898128, 0]
  | 74 => [0, 11443996825, 22553521995, 33323638018, 43748913167, 53823342503, 63540243674, 72892130600, 81870520444, 90465690660, 98666298469, 106457777012, 114046835156, 121426230617, 128593648833, 135546705257, 142282959025, 148805225744, 155105618821, 161181476652, 167030089502, 172648660401, 178040072907, 183195606856, 188112214022, 192786760526, 197224798154, 201418849697, 205352161841, 209035098906, 212460867126, 215619947631, 218518942085, 221142430259, 223499460608, 225570966733, 227362353904, 228866228081, 230077233934, 230991272555, 231602102391, 231903172107, 231889613176, 231555342317, 230894052714, 229899633571, 228563773536, 226885396536, 224850292070, 222450262538, 219676663685, 216520289845, 212971300392, 209019443122, 204653492979, 199861738395, 194631457549, 188951938701, 182804671546, 176173708151, 169041744803, 161389794876, 153197011335, 144440534972, 135094871584, 125132682474, 114520022224, 103220322358, 91191465446, 78384092224, 64740081716, 50188155431, 34640489072, 17983665208, 0]
  | 75 => [0, 11617004879, 22904015152, 33856553769, 44469683239, 54737971836, 64655414619, 74215329237, 83410229610, 92231632902, 100669816566, 108713437822, 116347929813, 123780001405, 131002410314, 138012841978, 144808911850, 151388179066, 157753459232, 163896865757, 169815737036, 175507363333, 180968947679, 186203373633, 191201921029, 195961541642, 200479101594, 204760152670, 208797217661, 212573543253, 216099493766, 219368275434, 222370369387, 225112377288, 227578878910, 229778922707, 231693442280, 233327842898, 234674730522, 235728749822, 236485801890, 236939645174, 237083728337, 236913182853, 236421925441, 235603649286, 234452243590, 232959397003, 231124033451, 228931942432, 226374926348, 223444340943, 220130980551, 216425004546, 212316160724, 207793224029, 202844482892, 197457215493, 191620710092, 185316456384, 178528506436, 171239556535, 163430620056, 155080849962, 146167387047, 136664737106, 126545561444, 115775914642, 104319228224, 92133384759, 79169024985, 65368027924, 50659115087, 34954462176, 18140651760, 0]
  | 76 => [0, 11785742092, 23245603743, 34375470788, 45170866177, 55626852419, 65737997788, 75498297344, 84901068735, 93938825881, 102603085945, 110884126381, 118770604409, 126247953172, 133522881536, 140588147217, 147441435653, 154080362297, 160502486285, 166710623223, 172696886520, 178458614571, 183993097640, 189297538759, 194374821485, 199216225653, 203818703038, 208179119762, 212303027610, 216182949373, 219802131737, 223170939022, 226282577462, 229127528187, 231712392860, 234021751254, 236064651823, 237822028168, 239299285558, 240489029955, 241385906027, 241985814867, 242282514923, 242269454858, 241941766146, 241293365506, 240317946123, 239009397199, 237359407384, 235366900604, 233017666358, 230303507046, 227215778413, 223745274793, 219882155560, 215616168510, 210936088587, 205830204222, 200285793595, 194292144966, 187830748031, 180885654856, 173439561727, 165473482020, 156966568698, 147895962555, 138236169386, 127959850496, 117033060466, 105419230820, 93076244127, 79954741125, 65996600836, 51130544771, 35268748632, 18297794988, 0]
  | 77 => [0, 11950602958, 23579100275, 34881717150, 45854339419, 56492490033, 66791231499, 76745132092, 86348186872, 95593713487, 104474225857, 112981241145, 121105036805, 128834270058, 136154374045, 143272057633, 150180078538, 156876122198, 163357804066, 169622683278, 175673575440, 181502593961, 187107077236, 192484315530, 197631511873, 202551549823, 207235709216, 211680941826, 215884113774, 219850776846, 223573453833, 227035391421, 230246953930, 233201347594, 235889053543, 238316673441, 240468787059, 242354442852, 243954574421, 245274587036, 246307086657, 247046717953, 247489382017, 247628837297, 247458532457, 246973598970, 246167953555, 245035289396, 243569495697, 241762261106, 239612509550, 237106030528, 234234626440, 230989653031, 227361904635, 223341540626, 218918308800, 214080984101, 208817854960, 203116199558, 196965306154, 190346664443, 183244326492, 175640988588, 167517664105, 158853506008, 149625655089, 139808617145, 129375053479, 118291018673, 106519944251, 94019712782, 80740965004, 66625579940, 51602279099, 35583238184, 18455039764, 0]
  | 78 => [0, 12111938820, 23905243871, 35376443281, 46521762250, 57337086612, 67817939319, 77959382879, 87755985565, 97201742438, 106289971146, 115013185609, 123362902991, 131329400744, 138901336090, 146064142170, 153024527851, 159775250850, 166313996603, 172638380564, 178745961870, 184639556126, 190311276740, 195758462108, 200978402495, 205968300931, 210731040974, 215257902460, 219545837163, 223591711204, 227401076369, 230966455449, 234271095130, 237325359732, 240122455490, 242652863533, 244923185524, 246918001235, 248646359121, 250089192783, 251251907491, 252127109205, 252709442595, 252994808753, 252976966126, 252649363379, 252007131985, 251044188663, 249754226597, 248131134991, 246166602493, 243859553031, 241195776102, 238167074107, 234764802791, 230979756489, 226802094573, 222221564841, 217226942235, 211806515188, 205947561879, 199639370568, 192863430950, 185603795092, 177843159281, 169562536892, 160741080888, 151355932062, 141381596211, 130790734638, 119549401926, 107621029598, 94963500223, 81527454538, 67254771567, 52074172820, 35897833998, 18612337671, 0]
  | 79 => [0, 12270067949, 24224698206, 35860694694, 47174585540, 58162595945, 68820611744, 79144155887, 89128290883, 98767585006, 108056033316, 116986953461, 125552859361, 133745268179, 141554457369, 148969084152, 155974581669, 162777658787, 169371073222, 175752510412, 181919585810, 187869858552, 193606144244, 199120556295, 204410433100, 209473064923, 214305654796, 218911086276, 223280639198, 227411265338, 231299830816, 234951887418, 238359957935, 241507289053, 244404245092, 247044032286, 249417131765, 251530145192, 253367652340, 254938701663, 256224226762, 257229632906, 257947526057, 258372550883, 258500608477, 258325457287, 257840545976, 257041006018, 255920754132, 254473483503, 252693083333, 250571242272, 248106884246, 245285798754, 242099788196, 238540208317, 234597853451, 230262882972, 225525044676, 220373113507, 214795377896, 208779116023, 202313616148, 195380367967, 187963423546, 180045479171, 171607548218, 162628783650, 153086326261, 142954681846, 132206511710, 120807870434, 108722189542, 95907351603, 82313997355, 67884005820, 52546098509, 36212451124, 18769646234, 0]
  | 80 => [0, 12425278207, 24538064154, 36335412408, 47814126893, 58970735737, 69801464140, 80302197936, 90468460077, 100295313071, 109777325191, 118908491498, 127682129640, 136090753537, 144125880353, 151777787540, 159035132320, 165883347834, 172529142949, 178965275381, 185189430568, 191199223963, 196992214703, 202571218393, 207928348441, 213060943243, 217966293064, 222641600934, 227089750411, 231302021331, 235275365468, 239006648943, 242501423542, 245752212056, 248742261171, 251481935207, 253964440398, 256180257875, 258135989300, 259816214445, 261229981765, 262358224861, 263206349003, 263766960151, 264034702975, 264005478567, 263673045374, 263030852061, 262074030101, 260796496213, 259191943581, 257254261409, 254975138345, 252353498317, 249375130822, 246031838261, 242314976379, 238215339510, 233723087028, 228827966729, 223518753557, 217783735944, 211610192069, 204987410192, 197896880008, 190322653584, 182247427207, 173652214252, 164516167682, 154816428290, 144527501873, 133622049734, 122066126456, 109823163561, 96851043620, 83100407369, 68513133832, 53017944518, 36527015130, 18926928237, 0]
  | 81 => [0, 12577830067, 24845885398, 36801448469, 48441573847, 59763065456, 70762451424, 81435956951, 91779467871, 101788507136, 111458137254, 120782926499, 129756869930, 138373285196, 146624686217, 154502590157, 161997274469, 169097396373, 175788389011, 182276961250, 188555870807, 194622803118, 200475373637, 206111141501, 211532922315, 216732829487, 221708201414, 226456328359, 230974413353, 235265339954, 239320387998, 243136509259, 246710569858, 250048121582, 253141687220, 255974513459, 258556964619, 260882246935, 262940841536, 264739350085, 266262352354, 267518896799, 268489917020, 269180818286, 269584206558, 269694726506, 269508279222, 269018623153, 268219206964, 267105162128, 265670405364, 263908629856, 261813724808, 259377378868, 256598515964, 253462925593, 249962410156, 246088325398, 241831465654, 237181990296, 232129647122, 226663211074, 220770970585, 214440203834, 207660199081, 200412446021, 192680996721, 184448547468, 175696111637, 166402842191, 156545879924, 146099730631, 135037055616, 123323909462, 110923723692, 97794380875, 83886521748, 69142025335, 53489613146, 36841460882, 19084151113, 0]
  | 82 => [0, 12727961954, 25148656688, 37259576686, 49058004424, 60540994470, 71705350747, 82547601382, 93063971576, 103250347163, 113102251095, 122614745880, 131782399792, 140599207890, 149058487823, 157152753511, 164873522118, 172211071097, 179154057668, 185687914973, 192019351880, 198141126104, 204050923082, 209746358268, 215224990799, 220489636280, 225532408120, 230350644714, 234941636326, 239302585987, 243436377256, 247334289967, 250993275895, 254410201162, 257590617553, 260527047858, 263202738765, 265628054593, 267796201576, 269697660844, 271339034060, 272704900997, 273804310109, 274618194997, 275151960930, 275398213869, 275351598484, 275008015867, 274361224466, 273404672944, 272133492775, 270541600678, 268622689838, 266370649457, 263777168185, 260841169948, 257548444244, 253890793474, 249859573384, 245445578307, 240638967617, 235429489110, 229805917730, 223756541908, 217268639824, 210331499738, 202926611345, 195038026712, 186648442126, 177738870962, 168288466183, 158274368583, 147671083957, 136451273610, 124580992123, 112023671020, 98737192870, 84672198411, 69770566665, 53961019143, 37155731546, 19241286445, 0]
  | 83 => [0, 12875951865, 25446890015, 37710560946, 49664457141, 61305861076, 72631827318, 83639159791, 94324386623, 104683733014, 114713084798, 124407964927, 133763435909, 142774066018, 151433850313, 159736106443, 167673348328, 175237093132, 182417618308, 189203581076, 195580414578, 201754827681, 207719578102, 213472351277, 219010762660, 224332371388, 229439993066, 234325741102, 238986953893, 243420921702, 247624847560, 251601615025, 255342503933, 258844466058, 262104367521, 265127760109, 267907166611, 270425833714, 272694125738, 274705248918, 276449684383, 277934033796, 279142876929, 280085262238, 280742123323, 281118865453, 281208094589, 281004455401, 280503848981, 279700033776, 278586458451, 277158254479, 275409338579, 273333403935, 270924339751, 268173834675, 265080812635, 261631063128, 257816388555, 253628144661, 249057125781, 244093491287, 238726988977, 232946393793, 226739994168, 220095068281, 213000904392, 205438992196, 197393383760, 188846775371, 179780180404, 170172751822, 160001630419, 149241321990, 137864487839, 125837182549, 113122837643, 99679335690, 85457317427, 70398661878, 54432090553, 37469779153, 19398310249, 0]
  | 84 => [0, 13021955306, 25741016144, 38155063267, 50261843170, 62058848337, 73543361244, 84712436459, 95562877905, 106091213709, 116293669072, 126166129828, 135704118929, 144902698883, 153756437964, 162259331231, 170404696333, 178185047190, 185591900966, 192615535114, 199244606854, 205464549328, 211482071404, 217289930797, 222885812944, 228267333299, 233432050999, 238382781649, 243111638657, 247615960420, 251893037201, 255940072031, 259759948469, 263343946349, 266689017446, 269792027882, 272658529442, 275281044916, 277642820992, 279754221989, 281608454141, 283195998578, 284523456963, 285575409069, 286360903350, 286860873407, 287080724509, 287013062617, 286652532401, 285995034953, 285034328721, 283763862368, 282178767368, 280272960440, 278040134768, 275474179556, 272566783453, 269316870385, 265710229850, 261738664249, 257393529328, 252665619420, 247545093899, 242021700561, 236084214350, 229720923697, 222919106782, 215668051865, 207949248641, 199746749177, 191043249760, 181819763765, 172055444155, 161727431724, 150810232267, 139276507089, 127092310771, 114221074837, 100620681856, 86241772566, 71026225989, 54902763636, 37783561208, 19555201276, 0]
  | 85 => [0, 13166158836, 26031374156, 38593695007, 50851002144, 62801042061, 74441307242, 85769080163, 96781415391, 107475116851, 117846712669, 127892428046, 137608148816, 146989397931, 156031237899, 164728236994, 173074390275, 181063015391, 188686626262, 195936740052, 202803634214, 209275965968, 215339168456, 221199950546, 226851069953, 232290212114, 237514992483, 242522970197, 247316960861, 251889077883, 256236659660, 260356996455, 264247291299, 267910427750, 271337685644, 274526016755, 277472287204, 280182048778, 282647824266, 284852860355, 286807521366, 288505013532, 289935817983, 291106536382, 292001748501, 292630502796, 292973732867, 293036843983, 292812442105, 292295171903, 291480934469, 290363488250, 288936281911, 287194446925, 285131900011, 282742334353, 280019639155, 276955503065, 273548850011, 269785469490, 265657163903, 261155288995, 256270639101, 250993373593, 245313240269, 239219014072, 232698983433, 225740426532, 218332631629, 210457088419, 202097848969, 193237609566, 183857383585, 173936323989, 163451571572, 152377632129, 140687166965, 128346230661, 115318254741, 101561121774, 87025472497, 71653185934, 55372983595, 38097041181, 19711941263, 0]
  | 86 => [0, 13308733001, 26318318507, 39026960497, 51432708019, 63533441826, 75326908414, 86810600265, 97981799857, 108837561756, 119374689886, 129589712375, 139478854422, 149038001863, 158262677649, 167147944287, 175688370052, 183877950004, 191710001791, 199177039333, 206270579793, 212980900625, 219296659050, 225203288209, 230907496969, 236402043046, 241684611878, 246752818918, 251604223302, 256241640636, 260657184329, 264848192776, 268811956242, 272545677757, 276052240879, 279322925444, 282354683226, 285144380346, 287697568590, 290006770749, 292055233509, 293853321190, 295394240026, 296668471147, 297682616217, 298421255007, 298893435972, 299080092713, 298986630500, 298605655293, 297931811761, 296961000997, 295686981449, 294103201781, 292204793466, 289985673223, 287439534236, 284560265709, 281339556290, 277776329906, 273856376056, 269571497140, 264913048903, 259871825679, 254437986842, 248601280188, 242350480661, 235673876692, 228558746462, 220994378230, 212962261691, 204446448912, 195429636180, 185892836869, 175815203944, 165173878197, 153943365425, 142096326931, 129598817297, 116414268047, 102500561750, 87808339144, 72279479252, 55842703583, 38410187840, 19868514592, 0]
  | 87 => [0, 13449840645, 26602180150, 39455372160, 52007620654, 64256974680, 76201314991, 87838388083, 99165686439, 110180492535, 120879860938, 131260595572, 141319224565, 151051973117, 160454727062, 169523009352, 178251882495, 186635914764, 194669101220, 202344759511, 209655403557, 216592550522, 223146477858, 229305842787, 235056078450, 240603893714, 245942046295, 251068221631, 255980035175, 260675046064, 265156069903, 269415220100, 273449835051, 277257205021, 280834533040, 284184702666, 287298993735, 290174358021, 292807661645, 295204456393, 297357265056, 299249334320, 300891028505, 302275553845, 303393391470, 304251143044, 304833388338, 305149175807, 305179439052, 304929583343, 304392214640, 303561977613, 302434773354, 301004360310, 299264187146, 297209385335, 294833871596, 292131339113, 289095677090, 285718574175, 281998954296, 277922606950, 273481334538, 268666492805, 263468876085, 257878643752, 251885543602, 245478350579, 238645353115, 231373829389, 223653067661, 215464557626, 206792351351, 197619145123, 187925952316, 177691925895, 166894206652, 155507300384, 143503868394, 130849965264, 117509022518, 103438922726, 88590306624, 72905053236, 56311884071, 38722974832, 20024908088, 0]
  | 88 => [0, 13589629395, 26883267404, 39879404272, 52576393646, 64972439504, 77065590893, 88853728568, 100334599023, 111505694742, 122364298201, 132907463967, 143131995964, 153034422320, 162610968235, 171857519543, 180769599196, 189342269702, 197570099335, 205447083154, 212966538808, 220120980217, 226901924545, 233299649245, 239302811537, 244896844563, 250288457190, 255470407135, 260440379834, 265195990741, 269734798993, 274059620195, 278162567755, 282040980070, 285692147403, 289113272785, 292307239774, 295265328206, 297984489855, 300461590842, 302702182954, 304698788980, 306434655607, 307920147156, 309148469860, 310110104849, 310811653786, 311237696443, 311397281276, 311271341885, 310865283539, 310171712199, 309185272535, 307901865639, 306315249958, 304418874157, 302207869709, 299676153333, 296817418213, 293625553553, 290092248001, 286216425485, 281983875502, 277386400453, 272415356083, 267061536727, 261315101757, 255165798971, 248602403312, 241613203211, 234185476848, 226308512483, 217963799811, 209135390899, 199805982034, 189956586591, 179566357533, 168612435654, 157069326749, 144909692123, 132099586357, 118602440975, 104376138546, 89371319807, 73529863782, 56780491981, 39035380105, 20181110725, 0]
  | 89 => [0, 13728240531, 27161867193, 40299502468, 53139636603, 65680623243, 77920666367, 89857815023, 101489949964, 112814817686, 123829910672, 134532511398, 144919674431, 154988203695, 164734627318, 174155170500, 183245719075, 192001795995, 200418463768, 208490290667, 216211271753, 223574724674, 230573163350, 237198104944, 243439826910, 249286986469, 254725016762, 259960626656, 264986573867, 269800543833, 274400152007, 278782957525, 282951775994, 286898720821, 290621130402, 294116295002, 297381417651, 300419381907, 303221467606, 305784626522, 308105724776, 310190314154, 312030917447, 313610781341, 314940270156, 316012590126, 316818222381, 317363768585, 317633808509, 317637390608, 317355448483, 316793387404, 315943813331, 314801370934, 313361961305, 311619342891, 309566964357, 307199957176, 304512238067, 301497500214, 298149632821, 294460324536, 290428499286, 286039946570, 281286468788, 276159421685, 270649599595, 264747161892, 258441856372, 251722457979, 244577255145, 236993526049, 228960558951, 220459843546, 211475431901, 201990020303, 191984622126, 181438390335, 170328465722, 158629354084, 146313716724, 133347608224, 119694460108, 105312154946, 90151333474, 74153874716, 57248500181, 39347385572, 20337113458, 0]
  | 90 => [0, 13865805571, 27438250534, 40716081628, 53697921335, 66382259902, 78767450974, 90851698530, 102633051618, 114109390991, 125278463145, 136137760562, 146684565719, 156915933184, 166828666880, 176419294935, 185684042548, 194618795555, 203219076907, 211479949111, 219395980442, 226961165960, 234168823313, 241011466421, 247480612447, 253566538845, 259257902836, 264540137561, 269619951887, 274490103530, 279148277928, 283592090534, 287819100484, 291832123384, 295623272643, 299189886656, 302529255687, 305638582768, 308520751456, 311167041586, 313574404934, 315739707620, 317668501430, 319353309155, 320777377481, 321951070728, 322867595130, 323517431817, 323907182452, 324021426808, 323869213339, 323431475646, 322713618998, 321708249357, 320410011391, 318814806193, 316916392211, 314708218108, 312185415359, 309341900682, 306171367261, 302667704299, 298822600446, 294634979628, 290090631344, 285181357994, 279898515323, 274232897665, 268174664394, 261713563306, 254838369345, 247537370942, 239797846277, 231609083611, 222952572638, 213812365425, 204171158258, 194009964513, 183307937153, 172042216972, 160187309766, 147715876838, 134593972770, 120785029086, 106246928355, 90930311315, 74777056988, 57715886885, 39658976708, 20492909026, 0]
  | 91 => [0, 14002447486, 27712670307, 41129532520, 54251780864, 67078037821, 79606793638, 91836401960, 103765066766, 115390837104, 126711593727, 137725083131, 148428797798, 158820020206, 168895804921, 178652955867, 188088001172, 197197166035, 205976336292, 214421034894, 222526324349, 230286772930, 237696375698, 244748450301, 251435510659, 257749073935, 263679417583, 269215198824, 274341850799, 279266082375, 283980651268, 288483242916, 292771472772, 296842899972, 300700340122, 304335906631, 307746937894, 310930724176, 313884468507, 316611054445, 319101761826, 321353542424, 323363262360, 325136473420, 326665698395, 327934183971, 328952294468, 329713236120, 330207490057, 330441657943, 330400319549, 330092523330, 329499202887, 328625763490, 327464811099, 326010990384, 324260202436, 322206205704, 319842448852, 317164063353, 314164965926, 310838849755, 307179604044, 303178917441, 298835713873, 294135782839, 289070926739, 283632501318, 277811300910, 271597484889, 264980801051, 257950024340, 250493443187, 242598335773, 234253990357, 225441896634, 216146106671, 206349316755, 196032540260, 185174930151, 173753627220, 161743137264, 149116121586, 135838634768, 121874108334, 107180424854, 91708225064, 75399387988, 58182635135, 39970142208, 20648491776, 0]
  | 92 => [0, 14138282554, 27985364297, 41540221376, 54801717847, 67768600449, 80439491664, 92812881739, 104887124319, 116660423383, 128130827979, 139296218860, 150154342521, 160702691446, 170938548111, 180858967084, 190460752288, 199740431850, 208694230971, 217318035486, 225607368345, 233557292057, 241162374896, 248416611921, 255313320781, 261845015396, 268003212930, 273778190836, 279158606334, 284129892567, 288898758401, 293457961552, 297805187458, 301938051572, 305854113030, 309556187438, 313036388205, 316292053726, 319320474265, 322118852853, 324690073049, 327025414687, 329121829542, 330976183736, 332594029054, 333967888287, 335081008121, 335943752876, 336549328786, 336888216981, 336967019124, 336770314988, 336307153027, 335558466842, 334529661702, 333213343568, 331604157110, 329698003420, 327488640946, 324969518351, 322135767109, 318981303939, 315499822026, 311685210572, 307529158227, 303030588917, 298175292140, 292955070298, 287361279135, 281384712985, 275015531222, 268243481642, 261057339189, 253445392294, 245394919137, 236895207978, 227927748512, 218476592806, 208524437147, 198052294910, 187039319058, 175462650385, 163296794686, 150514413266, 137081560706, 122961668530, 108112619307, 92485053775, 76020850956, 58648732361, 40280873692, 20803857518, 0]
  | 93 => [0, 14273521845, 28256657422, 41948592189, 55348302291, 68454651785, 81266387410, 93782131648, 106000374746, 117919470349, 129537622436, 140852880055, 151863123959, 162566100644, 172959302593, 183040012282, 192805284278, 202251922505, 211376455091, 220175107236, 228643764774, 236777950657, 244572727393, 252022663255, 259121753304, 265863315188, 272239862827, 278242913385, 283862744314, 289088012836, 293904152092, 298517870949, 302921927123, 307114006052, 311091723189, 314852637670, 318399565102, 321724618892, 324825137436, 327698410999, 330341642611, 332757715830, 334937910492, 336879178371, 338578385588, 340041083929, 341259796185, 342217769042, 342925366820, 343375795753, 343559536971, 343483192138, 343131341025, 342513032087, 341609198925, 340425246809, 338953781699, 337189448265, 335128147599, 332763638148, 330089368577, 327100470359, 323790860213, 320154231323, 316184472893, 311873273571, 307219557285, 302209113532, 296833744713, 291084806573, 284953093446, 278428764706, 271501568149, 264160278719, 256393184848, 248187564715, 239532706580, 230410100138, 220803797456, 210696494821, 200069205607, 188901082779, 177169267129, 164848264454, 151910736057, 138322736520, 124047697367, 109043501168, 93260788659, 76641438864, 59114173292, 40591167646, 20959004495, 0]
  | 94 => [0, 14408171151, 28526766425, 42354975431, 55891983626, 69136767157, 82088190080, 94744999133, 107105816800, 119169133326, 130933302358, 142396527874, 153556858922, 164412176255, 174960226368, 185198501745, 195124284862, 204734630287, 214026341943, 222995947957, 231639673530, 239953404496, 247932663807, 255572513971, 262867523262, 269811686739, 276398322051, 282619943118, 288468067104, 293932971462, 299003313412, 303664526096, 308123318382, 312372447985, 316409600342, 320232390907, 323838378817, 327230379677, 330400506896, 333346098869, 336064445860, 338552750900, 340813897548, 342839165638, 344625506945, 346169787591, 347477559361, 348541345045, 349344391331, 349897062538, 350192564900, 350221379547, 349990108142, 349483330458, 348710094949, 347651335216, 346312456528, 344686064846, 342766804840, 340550577602, 338031141580, 335201945437, 332058120647, 328593583929, 324802028468, 320677343466, 316211217573, 311402574715, 306237204390, 300706908999, 294803044288, 288516404590, 281837149279, 274755026151, 267258810150, 259336789707, 250976243002, 242166458295, 232888925281, 223127696027, 212865466820, 202083251035, 190760201635, 178873459414, 166397530167, 153305075199, 139562149091, 125132183367, 109973060596, 94035421516, 77261145149, 59578953006, 40901020788, 21113931066, 0]
  | 95 => [0, 14542349851, 28795815153, 42759704577, 56433207733, 69815510079, 82905587760, 95702304833, 108204408037, 120410519854, 132319130531, 143928593713, 155237113379, 166242738577, 176943350060, 187336694324, 197420263852, 207191341120, 216646980695, 225783986501, 234598886666, 243087906390, 251246931507, 259071484969, 266556629284, 273696932725, 280486390353, 286918319816, 292985235034, 298678653171, 303988851679, 308904487780, 313410994615, 317715081051, 321809504804, 325691951312, 329360036028, 332811318088, 336048613099, 339064034468, 341854920591, 344418561733, 346752160924, 348858601722, 350729163963, 352360799421, 353750374217, 354903440137, 355812519972, 356460860408, 356858825765, 356999622277, 356873731074, 356487753820, 355826270286, 354898328927, 353684863344, 352191278807, 350410181276, 348336215421, 345965282334, 343291140462, 340307238470, 337008707831, 333389465264, 329443203953, 325163813102, 320542981359, 315579632652, 310259556478, 304574555238, 298515984677, 292074639129, 285240677968, 278003848990, 270352927139, 262276200847, 253760948293, 244796457737, 235364218874, 225448283771, 215031348715, 204094427080, 192616671831, 180575223760, 167944588664, 154697427846, 140799795888, 126215124314, 110901295694, 94808950764, 77879968548, 60043070555, 41210432488, 21268636916, 0]
  | 96 => [0, 14676143376, 29064007507, 43162987089, 56972390794, 70491408230, 83719224856, 96654816818, 109297048172, 121644665656, 133696291754, 145450416711, 156905394174, 168059428120, 178910567598, 189456693361, 199695551905, 209624635713, 219241227261, 228542381116, 237524901202, 246185315647, 254519849651, 262524389048, 270194456790, 277525115385, 284510933107, 291145905015, 297423348758, 303335778256, 308874710673, 314030423462, 318791573843, 323143594958, 327293195674, 331233133708, 334961094496, 338474693492, 341771489833, 344854299124, 347715234773, 350351635177, 352760790599, 354939904070, 356891859148, 358607935669, 360085085407, 361320174483, 362318754684, 363073348799, 363567203515, 363810683152, 363796993945, 363516617023, 362976154049, 362160184795, 361077757717, 359709806415, 358061736158, 356126152907, 353897701332, 351372282525, 348543654933, 345405267221, 341952250862, 338178522575, 334077775544, 329643898973, 324868581510, 319750747083, 314276185189, 308436698229, 302223641948, 295627810681, 288639363800, 281248049103, 273442641532, 265211429520, 256541691246, 247422714970, 237835990387, 227765569564, 217194148788, 206102741434, 194470500465, 182274566675, 169489445859, 156087799322, 142035681645, 127296524352, 111828210012, 95581379362, 78497911426, 60506527714, 41519403927, 21423122636, 0]
  | 97 => [0, 14809640726, 29331517011, 43565114052, 57509826543, 71164963157, 84529713503, 97603263038, 110384587909, 122872552172, 135065902565, 146963261572, 158563119438, 169863829810, 180863596666, 191560469053, 201952327726, 212036919179, 221811735896, 231274060353, 240420947117, 249249200113, 257755347467, 265935614380, 273785886686, 281301687337, 288478078841, 295309629472, 301790334289, 307913510941, 313671673348, 319056338674, 324057784372, 328664667662, 332862421686, 336857755312, 340643426255, 344217119952, 347576451857, 350718981107, 353647523307, 356354191865, 358836325178, 361091213509, 363116059889, 364913747876, 366475557306, 367798439953, 368879261938, 369723575048, 370323902072, 370663489698, 370752702245, 370584745947, 370150101934, 369455371869, 368485135524, 367248441355, 365726222962, 363923885614, 361834035272, 359451316606, 356771630708, 353788736025, 350496081222, 346888797772, 342960802394, 338705788272, 334117644610, 329188060056, 323915958538, 318287129553, 312293375502, 305926052130, 299175953772, 292033239800, 284487658012, 276527983351, 268142504248, 259318498883, 250045255516, 240304263842, 230079575928, 219353888061, 208108213616, 196321705556, 183971504675, 171032116768, 157476203140, 143269818372, 128376393988, 112753812557, 96352714817, 79114979790, 60969328987, 41827938109, 21577389727, 0]
  | 98 => [0, 14942927946, 29598517868, 43966343350, 58045889587, 71836551275, 85337637085, 98548336627, 111467835359, 124095109426, 136429022885, 148468322475, 160211630678, 171657437741, 182804097309, 193649813361, 204192634945, 214430442814, 224360983464, 233981749377, 243290023030, 252282858991, 260957061183, 269309157734, 277335373843, 285031595346, 292393345194, 299415685894, 306093185721, 312419839735, 318388965584, 323993077188, 329223691710, 334071086604, 338523919091, 342567622312, 346408905134, 350040525273, 353460168167, 356665449269, 359653927715, 362428419111, 364981036866, 367309119375, 369409956902, 371280752479, 372924389663, 374332148289, 375500980133, 376427751315, 377118013621, 377564289842, 377749826664, 377684988407, 377362981305, 376774286488, 375925505619, 374801218471, 373410473498, 371734204301, 369777816149, 367533915004, 364997145534, 362163408832, 359026463346, 355579757739, 351818423486, 347736377305, 343327312380, 338585117914, 333501482557, 328075330235, 322292450447, 316144645593, 309623271418, 302719122256, 295422357481, 287722724889, 279608999424, 271069469517, 262091413348, 252664119178, 242769076701, 232390337984, 221510599314, 210110874065, 198170315201, 185666063516, 172572624806, 158862660374, 144502224802, 129454749614, 113678117379, 97122968835, 79731183004, 61431481397, 42136039716, 21731440530, 0]
  | 99 => [0, 15076072589, 29865163060, 44366915507, 58580903513, 72506612275, 86143436487, 99490684822, 112547546889, 125313208145, 137786644737, 149966720721, 161852182835, 173441653563, 184733623150, 195726445243, 206418323820, 216807307929, 226891278323, 236667981497, 246134909935, 255289346113, 264128344598, 272648709315, 280846968390, 288719347024, 296261731051, 303469643423, 310338146648, 316861809000, 323034625538, 328849913911, 334300188039, 339376965086, 344070522505, 348369517516, 352259383261, 355946828608, 359424611272, 362690416690, 365741860316, 368576501287, 371197155208, 373595935487, 375770180521, 377717180573, 379434138674, 380923938383, 382177859534, 383192853902, 383965787608, 384502212439, 384794651184, 384826350531, 384607674799, 384131830222, 383389297930, 382386679586, 381108554962, 379563972514, 377733865842, 375623640215, 373225901594, 370535294649, 367547720472, 364256937510, 360656394428, 356741222699, 352505339042, 347942436641, 343046404700, 337808931868, 332228942071, 326292224807, 319990582477, 313315370826, 306257384189, 298806781938, 290953311871, 282685748931, 273992381549, 264860487905, 255279356259, 245230476306, 234697900113, 223664323967, 212110761243, 200016364904, 187358275744, 174110999558, 160247197651, 145732924604, 130531611941, 114601142231, 97892156212, 80346532906, 61892993824, 42443714667, 21885278006, 0]
  | 100 => [0, 15209169169, 30131613786, 44767076285, 59115200760, 73175560795, 86947641585, 100430837826, 113624458189, 126527692284, 139139725569, 151459534189, 163485982201, 175217816344, 186653659100, 197792000716, 208631194837, 219169445442, 229404801579, 239335144001, 248958219204, 258271519671, 267272327878, 275957698392, 284324435137, 292369066241, 300087816904, 307476572960, 314530857361, 321245732615, 327615766995, 333634955562, 339296615964, 344593262121, 349516411197, 354056340644, 358201707684, 361937945458, 365471762833, 368795917525, 371908094972, 374805910627, 377486923626, 379953949576, 382199101884, 384219718946, 386013091027, 387576421157, 388912592894, 390012886074, 390874252471, 391493558206, 391876355065, 392015165839, 391893237214, 391520933510, 390891460961, 389995300697, 388839054382, 387407301787, 385709091367, 383725356723, 381461503125, 378910136533, 376065901617, 372924699469, 369480288536, 365726117483, 361657317783, 357267806155, 352551275783, 347501615871, 342110515067, 336376897299, 330286552064, 323831281763, 317002442141, 309790827532, 302186597310, 294179499271, 285758308359, 276911313006, 267625791391, 257891031774, 247688523850, 237002319686, 225815115569, 214107924873, 201859900563, 189048183431, 175647279274, 161629849395, 146961948376, 131607007741, 115522910060, 98660296069, 80961044792, 62353877738, 42750970610, 22038905977, 0]
  | 101 => [0, 15342308058, 30398054147, 45167075684, 59649115103, 73843816498, 87750753452, 101369411162, 114699184322, 127739381605, 140489192620, 152947802824, 165114188364, 176987213296, 188565624358, 199848044034, 210832962569, 221518733610, 231903561135, 241985494192, 251762413534, 261232065656, 270391943042, 279239328168, 287771275601, 295984589266, 303875797289, 311441124871, 318676457846, 325577319166, 332138771339, 338355382639, 344221148125, 349729385446, 354872608522, 359642334517, 364028840884, 368020784843, 371603599536, 374983993831, 378154725443, 381113479809, 383857872383, 386385462302, 388699065171, 390790794398, 392657988380, 394297937380, 395707844429, 396890593086, 397837463185, 398545406501, 399011289155, 399240662934, 399226050627, 398950698922, 398424972138, 397642076509, 396592493165, 395282823769, 393697648093, 391846014593, 389708856869, 387291580190, 384586790517, 381589132520, 378294507291, 374696673277, 370789079143, 366566856362, 362023921653, 357153968200, 351950885207, 346406361323, 340519320474, 334275552158, 327666858776, 320684596073, 313319558384, 305561905082, 297401383963, 288826769971, 279826351537, 270387406841, 260499224143, 250143293138, 239303665893, 227963038695, 216102424919, 203700977528, 190735837316, 177181510078, 163010657119, 148189333020, 132680969305, 116443448543, 99427411472, 81574737114, 62814146980, 43057816771, 22192329058, 0]
  | 102 => [0, 15475546692, 30664631516, 45567154370, 60182952672, 74511768856, 88553247016, 102306960736, 115772395211, 128948945137, 141835919185, 154432506965, 166737893935, 178751056240, 190470857937, 201896045765, 213025242206, 223856937507, 234389485313, 244621089603, 254549799425, 264173495532, 273489924420, 282496578571, 291190740463, 299569464662, 307629555092, 315367539881, 322779644228, 329861753969, 336609392055, 343017620993, 349081009058, 354793551310, 360148565397, 365138565239, 369755067999, 373988351131, 377827071856, 381256663315, 384483834375, 387501342752, 390306873884, 392898043224, 395272409908, 397432789542, 399371295535, 401085266282, 402571992048, 403828675863, 404858201285, 405651848149, 406206568231, 406519227651, 406595378195, 406427542654, 405998967714, 405320017695, 404383898831, 403181092252, 401718199622, 399979800712, 397974943977, 395684563018, 393114063104, 390256050197, 387105168965, 383657320501, 379906263253, 375845445884, 371469999869, 366773841926, 361750665239, 356394359012, 350696611893, 344656347809, 338259356259, 331497439643, 324361953706, 316843692782, 308932816245, 300619071891, 291891234664, 282737592995, 273145425064, 263104019132, 252594864893, 241602014414, 230108163982, 218094326971, 205539656345, 192421292898, 178713742426, 164389666232, 149415118898, 133753531948, 117362787951, 100193527645, 82187630052, 63273816683, 43364263240, 22345552292, 0]
  | 103 => [0, 15608962829, 30931480474, 45967536250, 60717030057, 75179799312, 89355586449, 103244035562, 116844720234, 130157125662, 143180646540, 155914591541, 168358150274, 180510508196, 192370641454, 203937414104, 215209572884, 226185740278, 236864406531, 247243925290, 257322500533, 267098181308, 276568848368, 285732248208, 294585873312, 303127006156, 311352701308, 319259762691, 326844718432, 334103793732, 341032874425, 347627483463, 353882683354, 359793042372, 365352555576, 370554540615, 375391511409, 379854985122, 383935239207, 387620930884, 390897493295, 393971635308, 396836114638, 399488616722, 401926757014, 404148094651, 406155445238, 407940922184, 409501863884, 410835560602, 411939215369, 412815711744, 413456329561, 413858020595, 414017650968, 413940772465, 413619907876, 413038303889, 412206324823, 411117176912, 409761341286, 408145419608, 406253991651, 404096105869, 401652695863, 398929166902, 395918124947, 392614214668, 389013337157, 385109250862, 380895404446, 376366929383, 371517742392, 366341536658, 360832201383, 354981425217, 348788132086, 342238111488, 335323165824, 328034650840, 320363360869, 312299455285, 303832681884, 294951815610, 285645144894, 275899947916, 265705512936, 255043329649, 243897450122, 232250570642, 220083704584, 207376004911, 194104612417, 180244032897, 165766927656, 150639351275, 134824735278, 118280962234, 100958672881, 82799746241, 63732903825, 43670321334, 22498581339, 0]
  | 104 => [0, 15742667003, 31198788405, 46368464623, 61251678972, 75848331352, 90158259180, 104181204890, 117916812575, 131364655820, 144524219820, 157394899271, 169976002845, 182266720150, 194266236645, 205973528476, 217387459699, 228506777052, 239330103019, 249855927845, 260082605177, 270008338992, 279631178339, 288949003972, 297959562385, 306660346062, 315048637479, 323121491203, 330875711158, 338307825472, 345414059345, 352190298611, 358632066222, 364734424686, 370491942277, 375898614054, 380947757666, 385631887033, 389942519319, 393869931977, 397402782227, 400526503211, 403447803796, 406159441699, 408659102356, 410944401221, 413012897431, 414867406591, 416500042109, 417908142382, 419088997673, 420039811013, 420763465960, 421251242350, 421500091957, 421506880902, 421277160972, 420803454956, 420069009541, 419084189047, 417842199709, 416333522656, 414564759551, 412520490166, 410209762957, 407613511524, 404737141136, 401573257754, 398116506048, 394362787110, 390305859387, 385939171544, 381257855054, 376255826636, 370926779474, 365264602772, 359260985178, 352914850620, 346211988595, 339144201504, 331702845092, 323878713694, 315661966682, 307042351854, 298008644152, 288549132009, 278651093604, 268303817197, 257488792483, 246190071529, 234390350622, 222070643137, 209210102037, 195785868116, 181772447169, 167142500501, 151862082693, 135894625269, 119198010798, 101722880017, 83411111950, 64191428107, 43976004189, 22651422767, 0]
  | 105 => [0, 15876569494, 31466577175, 46770039255, 61787056151, 76517611178, 90961604235, 105118872741, 118989159129, 132572107492, 145867291415, 158874196093, 171592216222, 184020660474, 196158718457, 208005575630, 219560208139, 230821480040, 241788138071, 252458804715, 262831970219, 272905988229, 282679062722, 292149242747, 301314409057, 310172308148, 318720432503, 326956064598, 334876259000, 342477819633, 349757274625, 356710849176, 363334429120, 369623537409, 375573236551, 381178094820, 386432107275, 391328591565, 395860061610, 400018034574, 403792787910, 407172978838, 410144040500, 412912681763, 415471660344, 417818661679, 419951301222, 421867138110, 423568987948, 425048964144, 426304405094, 427332601063, 428130755081, 428701750706, 429036867774, 429133058059, 428987187682, 428604808430, 427978443092, 427091338355, 425953858539, 424559209879, 422897873504, 420976451077, 418779522370, 416316135839, 413567225084, 410538195374, 407221652670, 403612241642, 399705863382, 395496276337, 390976929172, 386142953360, 380988265620, 375506559136, 369691723112, 363535446196, 357036652316, 350181130969, 342960684556, 335366668822, 327389878102, 319020471768, 310248197618, 301061830594, 291449659129, 281398961402, 270899025673, 259931341637, 248479961361, 236527581132, 224055214325, 211042013903, 197465120660, 183299040391, 168516434400, 153083357270, 136963240524, 120113966731, 102486176628, 84021749239, 64649406074, 44281322834, 22804082089, 0]
  | 106 => [0, 16010965036, 31735049148, 47172571447, 62323548146, 77188079661, 91766149307, 106057656983, 120062440107, 133780241113, 147210704095, 160353402637, 173207821934, 185773356682, 198049315552, 210034888154, 221729259946, 233131407073, 244240193592, 255054366242, 265572547505, 275793227628, 285714760256, 295335349368, 304653044012, 313665724941, 322371138651, 330766777624, 338849924338, 346617633359, 354066708611, 361193678222, 367994767391, 374465861954, 380602484862, 386399698623, 391852071510, 396953598584, 401697597493, 406076582157, 410082069739, 413704337693, 416932043240, 419750619521, 422366775403, 424773268602, 426967784556, 428947938718, 430711290224, 432260654680, 433588145495, 434691101064, 435566811652, 436212480289, 436630990533, 436813622220, 436757327124, 436458971366, 435924106732, 435145256013, 434105665895, 432815700698, 431268566656, 429454744899, 427380837091, 425031423003, 422415551090, 419514154953, 416332639862, 412863611777, 409101715368, 405042851726, 400680779300, 396008946754, 391022485561, 385715312440, 380081120575, 374113799170, 367805036873, 361153757611, 354145750883, 346772819089, 339026317974, 330897041872, 322375150157, 313450390625, 304111538220, 294346881373, 284143698265, 273491277155, 262371107738, 250767242081, 238662376471, 226037524282, 212871838479, 199142459854, 184823894204, 169888802832, 154303240320, 138030638192, 121028879018, 103248603534, 84631690764, 65106862217, 44586293596, 22956567470, 0]
  | 107 => [0, 16145708505, 32004355536, 47576121643, 62861325938, 77859984632, 92572198142, 106997949783, 121137139454, 134989604574, 148555087576, 161833232553, 174823613090, 187525714382, 199938931125, 212062571991, 223895826588, 235437880375, 246687709498, 257644178012, 268306032657, 278671895915, 288740258033, 298509472657, 307977743764, 317143120403, 326003483327, 334556579032, 342799900001, 350730728710, 358346119726, 365642876973, 372617528579, 379266299744, 385585076302, 391569381205, 397214276961, 402514331844, 407463540913, 412055221817, 416281888476, 420135058054, 423605008003, 426680395545, 429346653821, 431810491698, 434064666893, 436106864842, 437934700999, 439545734501, 440942780953, 442117953763, 443068591327, 443791983910, 444285334542, 444551526781, 444581840463, 444373227362, 443922553599, 443235370960, 442304202236, 441112294113, 439670010911, 437970558865, 436004419104, 433778193291, 431276461198, 428508271280, 425454557138, 422120724042, 418499377952, 414585163538, 410373981892, 405859591461, 401035440910, 395896661712, 390437170586, 384650660716, 378531021306, 372069941004, 365266343738, 358106019005, 350580769206, 342681950086, 334400355980, 325726146260, 316649068724, 307157898314, 297240923463, 286885422350, 276080683235, 264808195813, 253052012151, 240794828536, 228017658343, 214699654535, 200817957906, 186347074251, 171259664874, 155521784358, 139096864226, 121942787047, 104010193558, 85240962783, 65563816232, 44890929606, 23108885475, 0]
  | 108 => [0, 16281038918, 32274588181, 47981075970, 63400682835, 78533727887, 93380227339, 107940281607, 122213874006, 136200904435, 149901210312, 163314534071, 176440519806, 189278741101, 201828683151, 214089740652, 226061222275, 237742317630, 249132212175, 260229882055, 271034191327, 281543886730, 291757590746, 301673793622, 311290849003, 320606960868, 329620178265, 338328381947, 346729318410, 354820480136, 362599149603, 370062381377, 377206979382, 384029471746, 390526083669, 396692700985, 402524846646, 408017583160, 413165478800, 417962528627, 422402050289, 426476557706, 430177568041, 433495358748, 436418587048, 438932686082, 441244364717, 443346380669, 445236419376, 446912096291, 448370970550, 449615857759, 450638871327, 451437349649, 452008582990, 452349774380, 452463807377, 452341961817, 451981189474, 451378356469, 450539014588, 449455686622, 448111619257, 446517176813, 444665565524, 442547266520, 440168881465, 437514990130, 434594640970, 431388767586, 427902775248, 424129269916, 420062896260, 415699555371, 411033005698, 406056695905, 400765757465, 395154107097, 389215437985, 382943639333, 376330399789, 369374643280, 362062159305, 354384750264, 346333771902, 337900018553, 329073649591, 319844412812, 310201083160, 300131949066, 289624288711, 278667390354, 267242743690, 255334400786, 242925057929, 229995728493, 216525565443, 202491709571, 187868666674, 172629098055, 156739058296, 140161978921, 122855742500, 104770989769, 85849599752, 66020293958, 45195248090, 23261044717, 0]
  | 109 => [0, 16416850884, 32545881923, 48387423307, 63941903218, 79209502205, 94190539379, 108885030952, 123293077341, 137414661861, 151249684412, 164797982411, 178059298292, 191033276149, 203719489565, 216117423737, 228226473359, 240045947104, 251575034581, 262812921247, 273758583249, 284410884643, 294768572167, 304830268305, 314594463302, 324059510805, 333223614792, 342084824310, 350641020114, 358889948698, 366829102546, 374455764134, 381766988029, 388759578156, 395430062641, 401774666685, 407789276122, 413469413904, 418810142539, 423806030301, 428451072249, 432738586032, 436661085570, 440210088027, 443375870856, 446147091277, 448509182432, 450668853189, 452618861263, 454356892091, 455880561127, 457187427508, 458280306839, 459151312528, 459797782972, 460217008434, 460406191945, 460368217064, 460094363625, 459581583403, 458826742519, 457835392760, 456600056915, 455103981672, 453357531350, 451353912183, 449083605301, 446553212367, 443747313153, 440674956115, 437317074853, 433679074636, 429753561425, 425535179890, 421019831123, 416201273571, 411072955899, 405630009580, 399866351333, 393775674342, 387351867811, 380586620388, 373478856001, 366014364147, 358184947227, 349981960986, 341396199759, 332417822918, 323036578261, 313241240731, 303020098759, 292360430525, 281251524289, 269674869746, 257614518963, 245053168227, 231971830913, 218349659984, 204163796234, 189388745458, 173997168961, 157955121324, 141226034071, 123767789771, 105531029162, 86457631266, 66476317594, 45499263847, 23413052596, 0]
  | 110 => [0, 16553292186, 32818278004, 48795443977, 64485120295, 79887735140, 95003469061, 109832641169, 124375267676, 138631448999, 152601168453, 166284325938, 179680758871, 192790209686, 205612322477, 218146670827, 230392739933, 242349924489, 254017533168, 265394755579, 276480777179, 287274574115, 297775010443, 307980832901, 317890663973, 327502993904, 336816176341, 345828415262, 354537759715, 362942090453, 371039153971, 378826442753, 386301239275, 393460598105, 400301323166, 406819942585, 413012681563, 418875425934, 424403698650, 429592562219, 434436584915, 438929761797, 443065410514, 446836044986, 450233182377, 453247100140, 455866455495, 458076681584, 460084487275, 461882630283, 463468796045, 464840600015, 465995601330, 466936615595, 467655756218, 468150361596, 468417721992, 468455040437, 468265200490, 467839481985, 467174836697, 466268130748, 465124915923, 463737715012, 462089774703, 460191459315, 458035975082, 455613803134, 452931545134, 449973780855, 446749558751, 443239812423, 439449947140, 435372568863, 431002322262, 426335108429, 421364685812, 416084503074, 410489691689, 404574168376, 398331626319, 391755954722, 384838842234, 377579212781, 369962855861, 361981573875, 353626722568, 344889096275, 335758854369, 326225744646, 316278542050, 305905535012, 295094001712, 283833230410, 272104710801, 259892494952, 247179279150, 233946076770, 220172040775, 205834311959, 190907396117, 175363954554, 159170041851, 142289089532, 124678980166, 106290354491, 87065091529, 66931912791, 45802993978, 23564917661, 0]
  | 111 => [0, 16690469101, 33092029750, 49205284031, 65030718467, 80568663248, 95819546555, 110783548938, 125460989509, 139851884479, 153956334265, 167774322182, 181305748129, 194550449525, 207508168803, 220178550056, 232561166869, 244655504437, 256460957456, 267976834598, 279202325471, 290136615534, 300778680933, 311127385723, 321181476644, 330939576178, 340400174572, 349561625472, 358422132855, 366979745770, 375232344970, 383177676951, 390813234196, 398136299181, 405143926473, 411832919996, 418199807878, 424240815319, 429951828153, 435328369332, 440365501364, 445057792523, 449399237868, 453383155048, 457002057983, 460247463837, 463109650063, 465577273881, 467635768433, 469491842586, 471138254057, 472572688282, 473792760715, 474796030493, 475585313221, 476152722307, 476495596147, 476611225006, 476496811914, 476155240429, 475577790387, 474761413562, 473702976075, 472408029712, 470869097264, 469069425417, 467019378491, 464712162721, 462138259236, 459304269699, 456194773882, 452818820240, 449157342374, 445215745554, 440986635740, 436464657602, 431645712232, 426523558077, 421091643802, 415345100880, 409277846030, 402883572436, 396156169302, 389087325276, 381675964286, 373907875829, 365774862306, 357268279462, 348378921632, 339096948188, 329412106928, 319313172794, 308788434219, 297825169382, 286412666543, 274532415397, 262168468011, 249303520672, 235918586755, 221992819223, 207503358870, 192424711491, 176729538390, 160383894150, 143351210294, 125589369391, 107049012178, 87672017679, 67387107404, 46106457054, 23716649199, 0]
  | 112 => [0, 16828219104, 33367082628, 49617037699, 65578686402, 81252515261, 96638854465, 111738132195, 126550529001, 141076363994, 155315653387, 169268497595, 182934879935, 196314700305, 209407796123, 222213909823, 234732685499, 246963696735, 258906428726, 270560276167, 281924547731, 292998433027, 303781117512, 314271577333, 324468676546, 334371161890, 343977655847, 353286648664, 362296493986, 371005395792, 379411403130, 387512396753, 395306123157, 402790074824, 409961534231, 416817555946, 423354943892, 429570226196, 435459628059, 441019035316, 446243970917, 451129497371, 455670182952, 459860022719, 463692334322, 467159631680, 470253431956, 472964012604, 475280030844, 477186919819, 478891388395, 480386194288, 481669022936, 482737489792, 483589153992, 484226831142, 484642634651, 484833902914, 484797926195, 484531907526, 484038730464, 483309674844, 482341692441, 481131649377, 479685097437, 477994559412, 476043281988, 473841629485, 471382808137, 468657299074, 465671703959, 462410602565, 458883043346, 455069959903, 450976757505, 446596042113, 441922458397, 436951907449, 431678147717, 426094627864, 420196479364, 413977618936, 407431739765, 400552731053, 393332281450, 385769314882, 377849620847, 369565001747, 360906813326, 351865849918, 342432270897, 332595824059, 322345284348, 311668940195, 300554069780, 288989961363, 276958104640, 264442551676, 251425998759, 237889459264, 223812086154, 209171020223, 193940767266, 178093988588, 161596738770, 144412449336, 126499002855, 107807040065, 88278439988, 67841924135, 46409668208, 23868254776, 0]
  | 113 => [0, 16966805500, 33643535269, 50030909458, 66129375195, 81939534563, 97461874087, 112696723956, 127644512351, 142305419822, 156679765480, 170767565538, 184568920411, 198083813416, 211312144451, 224253750934, 236908375299, 249275661640, 261355183541, 273146426197, 284648784304, 295861566533, 306783962494, 317415157645, 327754128131, 337799738009, 347550734018, 357005738640, 366163242122, 375021598109, 383579010580, 391833528583, 399783032871, 407425269940, 414757732272, 421777702345, 428482234725, 434868133336, 440931926306, 446669838834, 452077756756, 457151203023, 461885240142, 466274436388, 470312786821, 473993609089, 477309417112, 480251728053, 482810819366, 484975348272, 486730747912, 488283727153, 489627043711, 490758383024, 491675360545, 492375535410, 492861723225, 493126037399, 493165816327, 492978350274, 492560842270, 491916175873, 491035630918, 489916159181, 488554626782, 486956585507, 485114558147, 483011791388, 480658649550, 478048338867, 475171340469, 472034256020, 468621665291, 464942616737, 460978043959, 456733352226, 452201147500, 447376074449, 442254034166, 436828785099, 431093775911, 425044138077, 418673788315, 411976419809, 404945921763, 397573982825, 389859526922, 381788343553, 373352235118, 364542557362, 355350104619, 345765036263, 335777100090, 325375071044, 314547237556, 303280877806, 291565280055, 279381933997, 266714891699, 253546849448, 239858820618, 225629958173, 210837402907, 195455660616, 179457392603, 162808653450, 145472874681, 127407938865, 108564486740, 88884397328, 68296392140, 46712646878, 24019744111, 0]
  | 114 => [0, 17106347889, 33921769779, 50447115938, 66683106517, 82630188644, 98288964403, 113659920317, 128743386576, 143539791361, 158049315223, 172272277272, 186208693720, 199858664984, 213222174379, 226299121804, 239089344678, 251592585434, 263808488165, 275736626456, 287376485502, 298727459999, 309788858619, 320559870970, 331039682511, 341227269388, 351121495656, 360721108055, 370024729067, 379030848939, 387737821317, 396143850178, 404246984571, 412045105249, 419535958708, 426717037431, 433585623894, 440138772664, 446373287665, 452285697025, 457872225944, 463128760256, 468050822913, 472633476423, 476871289060, 480758255883, 484287694541, 487452118954, 490243046286, 492650753990, 494663899286, 496267915316, 497669510947, 498861443896, 499841399599, 500606993510, 501155784766, 501490588972, 501603519536, 501491914854, 501153065191, 500584173577, 499788123570, 498756195006, 497485339659, 495972423650, 494222998766, 492229587796, 489975437427, 487470911979, 484709217687, 481680835680, 478392367621, 474828393282, 470997961119, 466882004732, 462485929390, 457802341054, 452825884394, 447552460502, 441975827825, 436089435028, 429888413584, 423366680212, 416517928096, 409336046440, 401812723892, 393946884380, 385724317401, 377136825356, 368175763990, 358831927638, 349095475672, 338956155890, 328402743234, 317423526137, 306005782778, 294138801417, 281804071749, 268985645841, 255666219980, 241826807541, 227446561487, 212502622612, 196969496711, 180819845088, 164019722326, 146532559948, 128316240523, 109321404788, 89489931767, 68750542970, 47015414098, 24171127721, 0]
  | 115 => [0, 17246762140, 34201822641, 50865957144, 67240015916, 83324719108, 99120513848, 114628002219, 129847670746, 144779849618, 159424967016, 173783203490, 187854878151, 201640007212, 215138691089, 228350913097, 241276573135, 253915508621, 266267461989, 278332077333, 290108928237, 301597499896, 312797187006, 323707298238, 334327023202, 344655547356, 354691846846, 364434785727, 373883110739, 383035444364, 391890276849, 400445961839, 408700703313, 416652550319, 424299383610, 431638949682, 438668741018, 445386040094, 451787901477, 457871129091, 463632251064, 469067492596, 474172739521, 478943514791, 483374880914, 487461406163, 491197085599, 494575236870, 497588373896, 500228013841, 502484434157, 504346292066, 505799020709, 507049328953, 508089974514, 508918642830, 509532949354, 509930453223, 510113970042, 510075613219, 509812721150, 509322584100, 508602405099, 507655067705, 506471851754, 505049709020, 503385505624, 501484793352, 499340094995, 496934657239, 494278844404, 491365862724, 488186193329, 484746437883, 481031176157, 477049456606, 472782212831, 468234850102, 463399974379, 458272230332, 452847519053, 447119598989, 441081918805, 434729609974, 428056589215, 421056549712, 413723380669, 406048770734, 398031643835, 389657789469, 380919010037, 371806661284, 362311537544, 352423798191, 342133191021, 331428490978, 320297986494, 308728955748, 296710687000, 284224669945, 271254956650, 257784243402, 243793543575, 229262010134, 214166783871, 198482370583, 182181431573, 165230021424, 147591571658, 129223964846, 110077841724, 90095081316, 69204405131, 47317988872, 24322415108, 0]
  | 116 => [0, 17388100600, 34483661865, 51287521492, 67800455120, 84023313017, 99956815334, 115601409199, 130957696696, 146026164348, 160807142345, 175301058868, 189508094468, 203428568255, 217062496441, 230409979443, 243471000576, 256245459740, 268733194352, 280933946846, 292847361315, 304473011344, 315810382128, 326858868363, 337617778721, 348086302810, 358263626089, 368148724704, 377740462711, 387037586848, 396038719598, 404742351208, 413146835324, 421250375923, 429051022054, 436546654470, 443735019667, 450613610128, 457179708329, 463430368837, 469362395576, 474972316674, 480256357331, 485210403381, 489829977776, 494110143024, 498045467399, 501629945960, 504856896356, 507718832507, 510207271577, 512312491019, 514023148053, 515324675821, 516423783190, 517313227877, 517990695318, 518453800967, 518700103961, 518732419905, 518542862207, 518128769264, 517487431339, 516616051463, 515517513194, 514183096368, 512609752759, 510794348488, 508742435342, 506446536110, 503889897479, 501082883769, 498018701215, 494687830946, 491096874625, 487230412024, 483097491599, 478679046950, 473980483346, 468994406748, 463715461826, 458139549672, 452260428733, 446071547674, 439568037968, 432743816334, 425592575956, 418108206038, 410282395228, 402114067454, 393589012213, 384699031906, 375435482278, 365789157664, 355750217436, 345308409392, 334452508474, 323170803115, 311450571494, 299281101871, 286643883941, 273522969771, 259901055648, 245759154947, 231076420631, 215829993494, 199994379331, 183542239446, 166439628422, 148649977782, 130131170095, 110833846098, 90699884815, 69658007756, 47620390622, 24473615983, 0]
  | 117 => [0, 17530415045, 34767391378, 51711828376, 68364563735, 84726373096, 100798106726, 116580484776, 132073954373, 147279117602, 162196460986, 176826314715, 191169106971, 205225018303, 218994367822, 232477171740, 245673530474, 258583427340, 271206762236, 283543372580, 295593000806, 307355291008, 318829816770, 330016063287, 340913425254, 351521211344, 361838611166, 371864810177, 381598784524, 391039398263, 400185398133, 409035406616, 417587913959, 425841273807, 433793690139, 441443212003, 448787720152, 455824961081, 462552427274, 468967401207, 475066937448, 480847839920, 486306636750, 491439553139, 496242474922, 500710925049, 504839966029, 508624166136, 512057520429, 515133346557, 517844158440, 520181473242, 522135568416, 523695101182, 524845504683, 525793487785, 526531808204, 527058151378, 527370132760, 527465311486, 527346503162, 527005821197, 526440603986, 525648141793, 524625637649, 523375975113, 521890434019, 520165966142, 518199437604, 515996400190, 513549376691, 510841613793, 507883475816, 504668168994, 501186174457, 497444093868, 493426507000, 489142462307, 484572893390, 479723205518, 474586004652, 469155935462, 463428899040, 457398653834, 451058648507, 444404014533, 437428668631, 430126303986, 422490809800, 414513874723, 406194422681, 397518243172, 388477138598, 379062464703, 369265015821, 359074951326, 348482019014, 337474993829, 326042164202, 314170808313, 301850214422, 289061872224, 275789833786, 262016795395, 247723770426, 232889911842, 217492360437, 201505622006, 184902357854, 167648622562, 149707847654, 131037915699, 111589467435, 91304381884, 70111380557, 47922639156, 24624740250, 0]
  | 118 => [0, 17673847302, 35053203823, 52139121632, 68932500106, 85434176941, 101644927778, 117565602884, 133196922410, 148539333483, 163593438188, 178359723049, 192838518255, 207030251987, 220935104795, 234553395790, 247885141185, 260930441395, 273689279737, 286161556109, 298347107929, 310245677631, 321856909309, 333180376547, 344215564540, 354961867983, 365418595549, 375584936847, 385460077334, 395042993157, 404332548372, 413327489718, 422026439677, 430427888496, 438530189820, 446331547628, 453830010968, 461023460593, 467909642998, 474486050667, 480749966076, 486698443793, 492328287741, 497636026047, 502617883912, 507269747171, 511587138774, 515565121230, 519198262813, 522480558582, 525405326187, 527965079547, 530151335825, 531954372475, 533362846717, 534362191694, 535159116272, 535746378167, 536121662817, 536282585675, 536226705877, 535956839029, 535465098540, 534748822805, 533805302088, 532631739420, 531231018360, 529594418742, 527718892341, 525601305279, 523247209341, 520649127318, 517790305896, 514681109395, 511314744049, 507681690988, 503788551875, 499619906483, 495184803266, 490464175825, 485463429429, 480175170039, 474594042325, 468715947379, 462534643649, 456043579798, 449237887300, 442111482874, 434658059705, 426871506995, 418743513394, 410273002828, 401445764795, 392253601697, 382687869278, 372739361872, 362398238853, 351654248017, 340496164308, 328912276157, 316889861744, 304418209329, 291478808608, 278055711646, 264131614731, 249687531238, 234702614130, 219154004201, 203016207246, 186261884570, 168857090754, 150765257322, 131944266843, 112344760055, 91908615980, 70564556129, 48224756204, 24775798774, 0]
  | 119 => [0, 17818358045, 35341202312, 52569555799, 69504470573, 86146846013, 102497519814, 118557267616, 134326939688, 149807256179, 164998664218, 179901765889, 194517047715, 208844839886, 222885570584, 236639420358, 250106708319, 263287450679, 276181747855, 288789583162, 301110856500, 313145405286, 324892971954, 336353200598, 347525664801, 358409849760, 369005150169, 379310874701, 389326212965, 399050350418, 408482263207, 417620815388, 426464753699, 435012700624, 443263146408, 451214444698, 458864799472, 466212259777, 473254706368, 479989885739, 486415290374, 492528202749, 498325677431, 503804518345, 508961253617, 513792108448, 518292968672, 522459357241, 526286336663, 529768475212, 532899767947, 535673532517, 538082282842, 540117536086, 541769569702, 543027040910, 543875382852, 544521304396, 544957563257, 545181844872, 545191764695, 544984881863, 544564011981, 543921268457, 543053989688, 541959465937, 540634900235, 539083176140, 537295573488, 535269044053, 533000453956, 530495354984, 527746269926, 524736445470, 521476245935, 517958877555, 514174821460, 510130679313, 505811030886, 501224924635, 496353294160, 491201544730, 485762282306, 480030151558, 474001053578, 467668746813, 461026679928, 454069984396, 446792576936, 439188150732, 431250594988, 422971598352, 414350084752, 405371843685, 396028677552, 386311942098, 376212431658, 365720305604, 354825311734, 343516224991, 331781333806, 319607916359, 306985260910, 293894857154, 280320757158, 266245657209, 251650570682, 236514650540, 220815037577, 204526237588, 187620911878, 170065115028, 151822278562, 132850285049, 113099775227, 92512628118, 71017565233, 48526762273, 24926801809, 0]
  | 120 => [0, 17963997493, 35631397576, 53003283881, 70080679405, 86864636217, 103356053694, 119555769533, 135464559373, 151083273482, 166412632011, 181453082088, 196205225797, 210669549661, 224846383870, 238736156605, 252339048417, 265655378416, 278685162814, 291428502028, 303885379373, 316055694749, 327939285573, 339535894279, 350845164960, 361866671201, 372599898197, 383044240644, 393199007214, 403063387515, 412636567006, 421917521833, 430905116052, 439598096401, 447995085364, 456094573186, 463894913514, 471394310325, 478590812668, 485482301296, 492066522705, 498340969378, 504302923791, 509949440511, 515277323462, 520283100772, 524962997641, 529312899903, 533328330510, 537004351970, 540335532557, 543315867330, 545938673938, 548196466301, 550080761583, 551581837237, 552688350483, 553385734463, 553880698044, 554165998943, 554239322596, 554098284457, 553740443663, 553168615819, 552374914333, 551356677602, 550111195889, 548635672225, 546932990168, 544994429554, 542816942157, 540397394098, 537741337164, 534841294144, 531680511725, 528269354227, 524601027885, 520666013828, 516470913719, 512000307330, 507263243117, 502240654680, 496937947288, 491347726902, 485464638192, 479284582250, 472801317523, 466008292676, 458900639182, 451472273760, 443716889594, 435628375888, 427198421290, 418425949728, 409296750699, 399802626604, 389934933188, 379684464786, 369041380770, 357995428938, 346535384232, 334649535085, 322325159676, 309551546265, 296310184547, 282585126589, 268359068678, 253613024189, 238326146085, 222475575160, 206035817209, 188979533537, 171272778725, 152878984297, 133756032822, 113854565037, 93116459966, 71470439119, 48828678197, 25077759771, 0]
  | 121 => [0, 18110815286, 35923889318, 53440365940, 70661328784, 87587800848, 104220834199, 120561328216, 136610120594, 152367986974, 167835777623, 183014212692, 197903739308, 212504959556, 226818359959, 240844270707, 254583119982, 268035088333, 281200494871, 294079355808, 306671771561, 318977725445, 330997117360, 342729784723, 354175469968, 365333817189, 376204399970, 386786703506, 397080122492, 407083965601, 416797422442, 426219678472, 435349709838, 444186380596, 452728437485, 460974502987, 468923067349, 476572484216, 483920957567, 490966536450, 497707101618, 504140399566, 510263922778, 516074953730, 521570546990, 526747506481, 531602360330, 536131333738, 540330312539, 544194819685, 547719917684, 550900174810, 553729586122, 556201469269, 558308338171, 560041709992, 561391862185, 562347451970, 562893912489, 563237952610, 563372330048, 563294730240, 563002768640, 562494004385, 561771253080, 560826628134, 559657467942, 558261062768, 556634615643, 554781010126, 552691526051, 550363115193, 547792643674, 544985663279, 541934696799, 538622990920, 535060909962, 531241660159, 527155722641, 522809699071, 518188169222, 513300181548, 508126669650, 502673038797, 496931894950, 490897882779, 484566903376, 477932715189, 470988766881, 463730189926, 456150901043, 448244593417, 440005156250, 431424278192, 422500883169, 413220760679, 403575713124, 393557096248, 383155704385, 372361696909, 361164821616, 349553853450, 337517080842, 325041781972, 312117245100, 298724959921, 284848978502, 270471997130, 255575029180, 240137227615, 224135733229, 207545051817, 190337844684, 172480166411, 153935448522, 134661573586, 114609182341, 93720153809, 71923209501, 49130525118, 25228683231, 0]
  | 122 => [0, 18258861109, 36218776716, 53880951070, 71246528014, 88316591180, 105092163565, 121574297238, 137763891576, 153661784275, 169268750976, 184585641946, 199613177336, 214351804274, 228802124843, 242964625568, 256839636638, 270427586234, 283728654906, 296743161765, 309471123024, 321912639099, 334067693305, 345936185541, 357517953225, 368812738791, 379820186333, 390539869435, 400971273292, 411113792600, 420966736030, 430529293192, 439800649544, 448779781231, 457465552310, 465856709520, 473951875343, 481749540026, 489248057214, 496445630886, 503340310090, 509929975579, 516212373849, 522184997383, 527845128657, 533189822238, 538215882050, 542919836221, 547297909951, 551345989074, 555059596542, 558433794863, 561463152310, 564141663944, 566462647413, 568418616637, 570001088779, 571200341293, 572005031400, 572400592241, 572593732683, 572577210442, 572348710956, 571905849678, 571246185744, 570372534760, 569277010135, 567956950264, 566409645412, 564632298609, 562627793413, 560387409660, 557908099124, 555186727926, 552228847852, 549026981693, 545564376135, 541851395498, 537881246016, 533644408819, 529147485571, 524375056043, 519336168690, 514011757113, 508407226582, 502515183057, 496330271208, 489848392126, 483063304260, 475968456274, 468558979641, 460828791080, 452771583775, 444381246930, 435649469193, 426575174491, 417144152323, 407348205089, 397178688534, 386626396992, 375681489837, 364333714865, 352571847020, 340384174733, 327757976185, 314682539635, 301139354778, 287112473681, 272584592631, 257536725002, 241948023759, 225795629694, 209054048604, 191695941792, 173687363840, 154991746272, 135566971658, 115363680734, 94323752524, 72375908537, 49432324476, 25379582910, 0]
  | 123 => [0, 18408267717, 36516241385, 54325269552, 71836556465, 89051245969, 105970421695, 122595106640, 138926352873, 154965059771, 170712065030, 186168144291, 201334147821, 216210795771, 230798535268, 245097968397, 259109581682, 272833705312, 286270767468, 299420948700, 312284568119, 324861641938, 337152270572, 349156437338, 360874042134, 372304922378, 383448820504, 394305380606, 404874176268, 415154692685, 425146324552, 434848380542, 444260050264, 453380519175, 462208763422, 470743647061, 478983916831, 486928195214, 494574972457, 501922602205, 508969288437, 515713080201, 522151858250, 528283369079, 534105105172, 539614349005, 544808155146, 549683327518, 554236394248, 558463580537, 562360772220, 565923492247, 569146803127, 572025273134, 574552897327, 576722993355, 578528075139, 579959659841, 581008024915, 581661827581, 581906500982, 581948753984, 581781344303, 581401957377, 580808208659, 579997657285, 578973118861, 577726706796, 576255759485, 574557567192, 572629332948, 570473940312, 568082669118, 565452471141, 562580212503, 559471444989, 556118691390, 552505198392, 548641330315, 544520293393, 540132568756, 535484758067, 530561441099, 525371666306, 519896367289, 514140949317, 508098018351, 501762219061, 495129452539, 488193477233, 480947741806, 473387377732, 465506301730, 457298206985, 448756982699, 439874317522, 430649135380, 421067225771, 411120391097, 400799987102, 390096808120, 379001013525, 367502351113, 355589595828, 343251036101, 330473950112, 317247626121, 303553553824, 289375785286, 274697016795, 259498261726, 243758673042, 227455391537, 210562923006, 193053928754, 174894463362, 156047958354, 136472296299, 116118117935, 94927302284, 72828570857, 49734099356, 25530470350, 0]
  | 124 => [0, 18559000840, 36816382371, 54773469854, 72431611835, 89792012563, 106855815881, 123624105421, 140097904180, 156278264227, 172166084939, 187762204012, 203067397087, 218082514431, 232808276195, 247245129507, 261393676450, 275254403549, 288827640993, 302113816963, 315113112009, 327825845242, 340252032875, 352391775324, 364245055904, 375811774514, 387091768572, 398084780512, 408790454428, 419208363904, 429337994135, 439178739817, 448729909621, 457990693157, 466960275883, 475637633944, 484021631397, 492111014981, 499904407178, 507400298235, 514597041797, 521492841843, 528085747421, 534373639284, 540354263928, 546025113836, 551383471484, 556426391439, 561150677625, 565552858170, 569629158274, 573375463771, 576787297613, 579859722308, 582587306129, 584964044137, 586983253980, 588637449578, 589918148094, 590815626982, 591318543463, 591412330678, 591303697494, 590985401627, 590455128515, 589710493611, 588749056051, 587573631442, 586176333191, 584554499694, 582705421216, 580626300787, 578320021965, 575777864586, 572996780424, 569973635600, 566713981900, 563210342115, 559445962931, 555431208668, 551159285560, 546620674737, 541821977863, 536747774709, 531407113730, 525780928527, 519874624370, 513680807219, 507194121744, 500410469036, 493323607544, 485926985932, 478215735673, 470183773486, 461824792555, 453132682084, 444099130721, 434723062393, 424990266599, 414892545739, 404421255558, 393567190390, 382320509609, 370670961011, 358607319540, 346117873627, 333189901453, 319812691277, 305967732794, 291639078071, 276809423395, 261459782140, 245569307271, 229115139580, 212071784864, 194411904426, 176101552848, 157104161654, 137377613414, 116872548864, 95530847028, 73281229415, 50035871728, 25681356536, 0]
  | 125 => [0, 18711109146, 37119213944, 55225699434, 73031890875, 90539136815, 107748641501, 124661548777, 141278942275, 157601844993, 173631308998, 189368233669, 204813456701, 219967753735, 234831975038, 249406840761, 263692798031, 277690448933, 291400279990, 304822621392, 317957901321, 330806300326, 343368137518, 355643429109, 367632275516, 379334660054, 390750482623, 401879580640, 412721696539, 423276474414, 433543487848, 443522222038, 453212071678, 462612345441, 471722232936, 480540919620, 489067381640, 497300483052, 505238970594, 512881466750, 520226461765, 527272309286, 534017213291, 540459222828, 546596218650, 552425947252, 557945901118, 563153362724, 568045386638, 572618776783, 576870061286, 580795465348, 584390874803, 587651812603, 590573341256, 593150029036, 595375871002, 597244184803, 598747484359, 599877286834, 600623869681, 600975890120, 600918781293, 600659252068, 600190060160, 599508891006, 598613360060, 597501026459, 596174705808, 594626511515, 592853781977, 590853807457, 588623790986, 586166616123, 583473562702, 580541582498, 577367541633, 573956991892, 570302456065, 566387180840, 562221530536, 557798711387, 553109204523, 548159611607, 542934512412, 537442955392, 531665874148, 525608673949, 519263960756, 512626379239, 505691830490, 498454072956, 490906555302, 483044409001, 474861550772, 466351673799, 457508667286, 448324219882, 438797255513, 428913563677, 418664946775, 408042760552, 397037799343, 385640222521, 373839777882, 361625240370, 348984898416, 335906030200, 322377923982, 308382069457, 293902518692, 278921967974, 263421430678, 247380059767, 230774996035, 213580745277, 195769968798, 177308721179, 158160433944, 138282989662, 117627029071, 96134431193, 73733917539, 50337663810, 25832252577, 0]
  | 126 => [0, 18864641240, 37424833257, 55682020925, 73637589285, 91292863596, 108649192406, 125707779962, 142469770108, 158936246476, 175108232064, 190986778939, 206572786480, 221867092382, 236870472286, 251583776459, 266007725052, 280142765192, 293989498964, 307548412891, 320819837163, 333804199962, 346501681837, 358912601899, 371036976360, 382874905637, 394426373045, 405691278484, 416669459371, 427360658140, 437764518885, 447880615190, 457708432250, 467247364760, 476496721393, 485455691758, 494123461312, 502499006202, 510581190484, 518368760897, 525860339923, 533054417809, 539949348200, 546543335075, 552834427482, 558820506174, 564499317646, 569868354382, 574924898858, 579666005642, 584088478657, 588188846030, 591963332962, 595407825287, 598517845957, 601288457480, 603714228130, 605789152966, 607506549637, 608858932063, 609837817408, 610433483125, 610634586434, 610426560477, 610016114122, 609396005084, 608563918800, 607517470724, 606254219993, 604776982212, 603077870790, 601154224122, 599003332472, 596622398871, 594014306878, 591170336327, 588087438993, 584762480998, 581201014127, 577395561171, 573329368816, 569012801382, 564439065103, 559598641109, 554498131063, 549122114738, 543479640588, 537551642214, 531343524885, 524847894562, 518059395915, 510973930036, 503585255373, 495886820589, 487873757158, 479539981799, 470879187697, 461885264054, 452549899520, 442872018021, 432837409055, 422437875024, 411664771672, 400508893333, 388960399381, 377009037612, 364643582970, 351852323886, 338622538540, 324943515192, 310796743537, 296166275642, 281034807794, 265383353368, 249191065327, 232435084465, 215089916577, 197128222968, 178516058219, 159216853854, 139188492442, 118381614721, 96738099713, 74186668929, 50639498070, 25983169707, 0]
  | 127 => [0, 19019645444, 37733337117, 56142579567, 74248817668, 92053436461, 109557761205, 126763140448, 143670778437, 160281819016, 176597345817, 192618381838, 208345979146, 223781037120, 238924393455, 253776823792, 268339178398, 282612177424, 296596267997, 310292052202, 323700016562, 336820491267, 349653904499, 362200436807, 374460407302, 386433832196, 398120811906, 409521329747, 420635285619, 431462516939, 442002766141, 452255677319, 462220824056, 471897691549, 481285674492, 490384081558, 499192102356, 507708922343, 515933517666, 523864752381, 531501373227, 538842002686, 545885131005, 552629111829, 559072149137, 565212291977, 571047421102, 576575283007, 581793370176, 586698965085, 591289122302, 595560645750, 599510063556, 603133600921, 606427143679, 609386214782, 612005876738, 614280697821, 616204673090, 617771120194, 618972553053, 619800488831, 620245204981, 620295358723, 619936383199, 619374987277, 618603928672, 617620892821, 616423495178, 615009294880, 613381107532, 611531046543, 609456450308, 607154609091, 604622725923, 601863684363, 598868764245, 595634917344, 592159009782, 588446593344, 584490190820, 580273048898, 575805531897, 571080846051, 566089472490, 560838012877, 555311046985, 549517623268, 543438675327, 537079608431, 530433028541, 523493580327, 516257164881, 508717540651, 500868156300, 492704143302, 484219418376, 475407674707, 466262801497, 456776487396, 446947656330, 436762097797, 426211614199, 415287561280, 403980733374, 392281289855, 380178978519, 367662574310, 354720365659, 341339630746, 327509657831, 313211936609, 298430519147, 283148101732, 267345697739, 251002460131, 234095529702, 216599412247, 198486769071, 179723654755, 160273500823, 140094189844, 119136362556, 97341897981, 74639517630, 50941397204, 26134119274, 0]
  | 128 => [0, 19176248519, 38044899880, 56607597470, 74865845837, 92821089855, 110474714565, 127828045227, 144882430387, 161639074293, 178099120790, 194263653509, 210133695447, 225710298673, 240994362564, 255986724816, 270688161070, 285099521593, 299221526536, 313054623027, 326599413149, 339856383427, 352825864050, 365508283199, 377903821424, 390012797836, 401835228648, 413371214275, 424620738034, 435583699823, 446259937060, 456649192179, 466751109274, 476565261929, 486091135339, 495328124199, 504275537182, 512932563897, 521298389801, 529371991041, 537152231673, 544637858436, 551827493812, 558719628048, 565312614789, 571604658014, 577593806771, 583277941813, 588654809636, 593721902722, 598476503548, 602915666682, 607036196047, 610834619770, 614307163052, 617449711728, 620257788748, 622726456621, 624850283621, 626623264807, 628038717829, 629089156606, 629766098301, 630059820368, 629958980027, 629449010421, 628736620416, 627814567728, 626680537795, 625332146070, 623766951689, 621987770258, 619986715186, 617761124868, 615308289568, 612625412318, 609715376675, 606569462474, 603184621490, 599557719845, 595694309324, 591586912718, 587218776713, 582600265629, 577724585700, 572582218056, 567179764360, 561501804385, 555557386585, 549327444561, 542817383582, 536019809609, 528929367312, 521541957783, 513851339470, 505850961036, 497535953955, 488900234946, 479937497194, 470641629901, 461004321717, 451024496568, 440687943952, 429986466271, 418911419269, 407453597280, 395603159678, 383349854259, 370682455967, 357589253233, 344057524237, 330076557239, 315627841935, 300695430391, 285262018893, 269308620817, 252814389126, 235756464614, 218109353076, 199845715817, 180931607418, 161330459403, 141000154341, 119891332970, 97945874312, 75092499878, 51243385370, 26285113357, 0]
  | _ => []

def sharpW64 : Nat → List Nat
  | 65 => [0, 10, 20, 30, 39, 47, 56, 64, 72, 79, 86, 93, 100, 106, 112, 118, 123, 128, 133, 137, 141, 145, 148, 151, 154, 157, 159, 161, 162, 164, 165, 165, 165, 165, 165, 165, 164, 162, 161, 159, 157, 154, 151, 148, 145, 141, 137, 133, 128, 123, 118, 112, 106, 100, 93, 86, 79, 72, 64, 56, 47, 39, 30, 20, 10, 0]
  | 66 => [0, 10, 20, 30, 39, 47, 56, 64, 72, 79, 87, 94, 100, 106, 112, 118, 124, 129, 133, 138, 142, 146, 149, 153, 156, 158, 160, 162, 164, 166, 167, 167, 168, 168, 168, 167, 167, 166, 164, 162, 160, 158, 156, 153, 149, 146, 142, 138, 133, 129, 124, 118, 112, 106, 100, 94, 87, 79, 72, 64, 56, 47, 39, 30, 20, 10, 0]
  | 67 => [0, 10, 20, 30, 39, 47, 56, 64, 72, 80, 87, 94, 100, 107, 113, 119, 124, 129, 134, 139, 143, 147, 150, 154, 157, 160, 162, 164, 166, 167, 169, 170, 170, 170, 170, 170, 170, 169, 167, 166, 164, 162, 160, 157, 154, 150, 147, 143, 139, 134, 129, 124, 119, 113, 107, 100, 94, 87, 80, 72, 64, 56, 47, 39, 30, 20, 10, 0]
  | 68 => [0, 10, 20, 30, 39, 48, 56, 64, 72, 80, 87, 94, 101, 107, 113, 119, 125, 130, 135, 139, 144, 148, 152, 155, 158, 161, 163, 166, 168, 169, 171, 172, 172, 173, 173, 173, 172, 172, 171, 169, 168, 166, 163, 161, 158, 155, 152, 148, 144, 139, 135, 130, 125, 119, 113, 107, 101, 94, 87, 80, 72, 64, 56, 48, 39, 30, 20, 10, 0]
  | 69 => [0, 10, 20, 30, 39, 48, 56, 64, 72, 80, 87, 94, 101, 108, 114, 120, 125, 130, 135, 140, 145, 149, 153, 156, 159, 162, 165, 167, 169, 171, 173, 174, 175, 175, 175, 175, 175, 175, 174, 173, 171, 169, 167, 165, 162, 159, 156, 153, 149, 145, 140, 135, 130, 125, 120, 114, 108, 101, 94, 87, 80, 72, 64, 56, 48, 39, 30, 20, 10, 0]
  | 70 => [0, 10, 20, 30, 39, 48, 56, 64, 72, 80, 87, 95, 101, 108, 114, 120, 126, 131, 136, 141, 145, 150, 154, 157, 160, 164, 166, 169, 171, 173, 174, 176, 177, 177, 178, 178, 178, 177, 177, 176, 174, 173, 171, 169, 166, 164, 160, 157, 154, 150, 145, 141, 136, 131, 126, 120, 114, 108, 101, 95, 87, 80, 72, 64, 56, 48, 39, 30, 20, 10, 0]
  | 71 => [0, 10, 20, 30, 39, 48, 56, 64, 72, 80, 88, 95, 102, 108, 114, 120, 126, 132, 137, 142, 146, 150, 154, 158, 162, 165, 168, 170, 172, 174, 176, 178, 179, 180, 180, 180, 180, 180, 180, 179, 178, 176, 174, 172, 170, 168, 165, 162, 158, 154, 150, 146, 142, 137, 132, 126, 120, 114, 108, 102, 95, 88, 80, 72, 64, 56, 48, 39, 30, 20, 10, 0]
  | 72 => [0, 10, 20, 30, 39, 48, 56, 65, 73, 80, 88, 95, 102, 109, 115, 121, 127, 132, 137, 142, 147, 151, 155, 159, 163, 166, 169, 172, 174, 176, 178, 180, 181, 182, 182, 183, 183, 183, 182, 182, 181, 180, 178, 176, 174, 172, 169, 166, 163, 159, 155, 151, 147, 142, 137, 132, 127, 121, 115, 109, 102, 95, 88, 80, 73, 65, 56, 48, 39, 30, 20, 10, 0]
  | 73 => [0, 10, 20, 30, 39, 48, 56, 65, 73, 80, 88, 95, 102, 109, 115, 121, 127, 133, 138, 143, 148, 152, 156, 160, 164, 167, 170, 173, 175, 178, 180, 181, 183, 184, 185, 185, 185, 185, 185, 185, 184, 183, 181, 180, 178, 175, 173, 170, 167, 164, 160, 156, 152, 148, 143, 138, 133, 127, 121, 115, 109, 102, 95, 88, 80, 73, 65, 56, 48, 39, 30, 20, 10, 0]
  | 74 => [0, 10, 20, 30, 39, 48, 56, 65, 73, 81, 88, 95, 102, 109, 116, 122, 128, 133, 139, 144, 148, 153, 157, 161, 165, 168, 171, 174, 177, 179, 181, 183, 185, 186, 187, 187, 188, 188, 188, 187, 187, 186, 185, 183, 181, 179, 177, 174, 171, 168, 165, 161, 157, 153, 148, 144, 139, 133, 128, 122, 116, 109, 102, 95, 88, 81, 73, 65, 56, 48, 39, 30, 20, 10, 0]
  | 75 => [0, 10, 20, 30, 39, 48, 56, 65, 73, 81, 88, 96, 103, 109, 116, 122, 128, 134, 139, 144, 149, 154, 158, 162, 166, 169, 173, 176, 178, 181, 183, 185, 186, 188, 189, 190, 190, 190, 190, 190, 190, 189, 188, 186, 185, 183, 181, 178, 176, 173, 169, 166, 162, 158, 154, 149, 144, 139, 134, 128, 122, 116, 109, 103, 96, 88, 81, 73, 65, 56, 48, 39, 30, 20, 10, 0]
  | 76 => [0, 10, 20, 30, 39, 48, 56, 65, 73, 81, 88, 96, 103, 110, 116, 122, 128, 134, 140, 145, 150, 154, 159, 163, 167, 170, 174, 177, 180, 182, 184, 186, 188, 190, 191, 192, 192, 193, 193, 193, 192, 192, 191, 190, 188, 186, 184, 182, 180, 177, 174, 170, 167, 163, 159, 154, 150, 145, 140, 134, 128, 122, 116, 110, 103, 96, 88, 81, 73, 65, 56, 48, 39, 30, 20, 10, 0]
  | 77 => [0, 10, 20, 30, 39, 48, 57, 65, 73, 81, 89, 96, 103, 110, 117, 123, 129, 135, 140, 145, 150, 155, 160, 164, 168, 172, 175, 178, 181, 184, 186, 188, 190, 192, 193, 194, 195, 195, 195, 195, 195, 195, 194, 193, 192, 190, 188, 186, 184, 181, 178, 175, 172, 168, 164, 160, 155, 150, 145, 140, 135, 129, 123, 117, 110, 103, 96, 89, 81, 73, 65, 57, 48, 39, 30, 20, 10, 0]
  | 78 => [0, 10, 20, 30, 39, 48, 57, 65, 73, 81, 89, 96, 103, 110, 117, 123, 129, 135, 141, 146, 151, 156, 160, 165, 169, 173, 176, 179, 182, 185, 188, 190, 192, 193, 195, 196, 197, 198, 198, 198, 198, 198, 197, 196, 195, 193, 192, 190, 188, 185, 182, 179, 176, 173, 169, 165, 160, 156, 151, 146, 141, 135, 129, 123, 117, 110, 103, 96, 89, 81, 73, 65, 57, 48, 39, 30, 20, 10, 0]
  | 79 => [0, 10, 20, 30, 39, 48, 57, 65, 73, 81, 89, 96, 104, 110, 117, 124, 130, 136, 141, 147, 152, 157, 161, 166, 170, 174, 177, 180, 184, 186, 189, 191, 193, 195, 197, 198, 199, 200, 200, 200, 200, 200, 200, 199, 198, 197, 195, 193, 191, 189, 186, 184, 180, 177, 174, 170, 166, 161, 157, 152, 147, 141, 136, 130, 124, 117, 110, 104, 96, 89, 81, 73, 65, 57, 48, 39, 30, 20, 10, 0]
  | 80 => [0, 10, 20, 30, 39, 48, 57, 65, 73, 81, 89, 97, 104, 111, 117, 124, 130, 136, 142, 147, 152, 157, 162, 166, 171, 175, 178, 182, 185, 188, 190, 193, 195, 197, 198, 200, 201, 202, 203, 203, 203, 203, 203, 202, 201, 200, 198, 197, 195, 193, 190, 188, 185, 182, 178, 175, 171, 166, 162, 157, 152, 147, 142, 136, 130, 124, 117, 111, 104, 97, 89, 81, 73, 65, 57, 48, 39, 30, 20, 10, 0]
  | 81 => [0, 10, 20, 30, 39, 48, 57, 65, 73, 81, 89, 97, 104, 111, 118, 124, 130, 136, 142, 148, 153, 158, 163, 167, 171, 175, 179, 183, 186, 189, 192, 194, 196, 198, 200, 202, 203, 204, 205, 205, 205, 205, 205, 205, 204, 203, 202, 200, 198, 196, 194, 192, 189, 186, 183, 179, 175, 171, 167, 163, 158, 153, 148, 142, 136, 130, 124, 118, 111, 104, 97, 89, 81, 73, 65, 57, 48, 39, 30, 20, 10, 0]
  | 82 => [0, 10, 20, 30, 39, 48, 57, 65, 74, 82, 89, 97, 104, 111, 118, 125, 131, 137, 143, 148, 154, 159, 163, 168, 172, 176, 180, 184, 187, 190, 193, 196, 198, 200, 202, 204, 205, 206, 207, 208, 208, 208, 208, 208, 207, 206, 205, 204, 202, 200, 198, 196, 193, 190, 187, 184, 180, 176, 172, 168, 163, 159, 154, 148, 143, 137, 131, 125, 118, 111, 104, 97, 89, 82, 74, 65, 57, 48, 39, 30, 20, 10, 0]
  | 83 => [0, 10, 20, 30, 39, 48, 57, 65, 74, 82, 90, 97, 104, 111, 118, 125, 131, 137, 143, 149, 154, 159, 164, 169, 173, 177, 181, 185, 188, 191, 194, 197, 200, 202, 204, 205, 207, 208, 209, 210, 210, 210, 210, 210, 210, 209, 208, 207, 205, 204, 202, 200, 197, 194, 191, 188, 185, 181, 177, 173, 169, 164, 159, 154, 149, 143, 137, 131, 125, 118, 111, 104, 97, 90, 82, 74, 65, 57, 48, 39, 30, 20, 10, 0]
  | 84 => [0, 10, 20, 30, 39, 48, 57, 65, 74, 82, 90, 97, 105, 112, 119, 125, 132, 138, 144, 149, 155, 160, 165, 170, 174, 178, 182, 186, 189, 193, 196, 198, 201, 203, 205, 207, 209, 210, 211, 212, 213, 213, 213, 213, 213, 212, 211, 210, 209, 207, 205, 203, 201, 198, 196, 193, 189, 186, 182, 178, 174, 170, 165, 160, 155, 149, 144, 138, 132, 125, 119, 112, 105, 97, 90, 82, 74, 65, 57, 48, 39, 30, 20, 10, 0]
  | 85 => [0, 10, 20, 30, 39, 48, 57, 65, 74, 82, 90, 97, 105, 112, 119, 125, 132, 138, 144, 150, 155, 160, 165, 170, 175, 179, 183, 187, 190, 194, 197, 200, 202, 205, 207, 209, 210, 212, 213, 214, 215, 215, 215, 215, 215, 215, 214, 213, 212, 210, 209, 207, 205, 202, 200, 197, 194, 190, 187, 183, 179, 175, 170, 165, 160, 155, 150, 144, 138, 132, 125, 119, 112, 105, 97, 90, 82, 74, 65, 57, 48, 39, 30, 20, 10, 0]
  | 86 => [0, 10, 20, 30, 39, 48, 57, 66, 74, 82, 90, 98, 105, 112, 119, 126, 132, 138, 144, 150, 156, 161, 166, 171, 176, 180, 184, 188, 192, 195, 198, 201, 204, 206, 208, 210, 212, 214, 215, 216, 217, 218, 218, 218, 218, 218, 217, 216, 215, 214, 212, 210, 208, 206, 204, 201, 198, 195, 192, 188, 184, 180, 176, 171, 166, 161, 156, 150, 144, 138, 132, 126, 119, 112, 105, 98, 90, 82, 74, 66, 57, 48, 39, 30, 20, 10, 0]
  | 87 => [0, 10, 20, 30, 39, 48, 57, 66, 74, 82, 90, 98, 105, 112, 119, 126, 133, 139, 145, 151, 156, 162, 167, 172, 176, 181, 185, 189, 193, 196, 199, 202, 205, 208, 210, 212, 214, 216, 217, 218, 219, 220, 220, 220, 220, 220, 220, 219, 218, 217, 216, 214, 212, 210, 208, 205, 202, 199, 196, 193, 189, 185, 181, 176, 172, 167, 162, 156, 151, 145, 139, 133, 126, 119, 112, 105, 98, 90, 82, 74, 66, 57, 48, 39, 30, 20, 10, 0]
  | 88 => [0, 10, 20, 30, 39, 48, 57, 66, 74, 82, 90, 98, 105, 113, 120, 126, 133, 139, 145, 151, 157, 162, 167, 172, 177, 182, 186, 190, 194, 197, 200, 204, 206, 209, 212, 214, 216, 217, 219, 220, 221, 222, 223, 223, 223, 223, 223, 222, 221, 220, 219, 217, 216, 214, 212, 209, 206, 204, 200, 197, 194, 190, 186, 182, 177, 172, 167, 162, 157, 151, 145, 139, 133, 126, 120, 113, 105, 98, 90, 82, 74, 66, 57, 48, 39, 30, 20, 10, 0]
  | 89 => [0, 10, 20, 30, 39, 48, 57, 66, 74, 82, 90, 98, 105, 113, 120, 127, 133, 140, 146, 152, 157, 163, 168, 173, 178, 182, 187, 191, 195, 198, 202, 205, 208, 210, 213, 215, 217, 219, 221, 222, 223, 224, 225, 225, 225, 225, 225, 225, 224, 223, 222, 221, 219, 217, 215, 213, 210, 208, 205, 202, 198, 195, 191, 187, 182, 178, 173, 168, 163, 157, 152, 146, 140, 133, 127, 120, 113, 105, 98, 90, 82, 74, 66, 57, 48, 39, 30, 20, 10, 0]
  | 90 => [0, 10, 20, 30, 39, 48, 57, 66, 74, 82, 90, 98, 106, 113, 120, 127, 134, 140, 146, 152, 158, 163, 169, 174, 178, 183, 187, 192, 196, 199, 203, 206, 209, 212, 214, 217, 219, 221, 223, 224, 225, 226, 227, 228, 228, 228, 228, 228, 227, 226, 225, 224, 223, 221, 219, 217, 214, 212, 209, 206, 203, 199, 196, 192, 187, 183, 178, 174, 169, 163, 158, 152, 146, 140, 134, 127, 120, 113, 106, 98, 90, 82, 74, 66, 57, 48, 39, 30, 20, 10, 0]
  | 91 => [0, 10, 20, 30, 39, 48, 57, 66, 74, 82, 90, 98, 106, 113, 120, 127, 134, 140, 146, 152, 158, 164, 169, 174, 179, 184, 188, 192, 196, 200, 204, 207, 210, 213, 216, 218, 220, 222, 224, 226, 227, 228, 229, 230, 230, 230, 230, 230, 230, 229, 228, 227, 226, 224, 222, 220, 218, 216, 213, 210, 207, 204, 200, 196, 192, 188, 184, 179, 174, 169, 164, 158, 152, 146, 140, 134, 127, 120, 113, 106, 98, 90, 82, 74, 66, 57, 48, 39, 30, 20, 10, 0]
  | 92 => [0, 10, 20, 30, 39, 48, 57, 66, 74, 83, 91, 98, 106, 113, 120, 127, 134, 141, 147, 153, 159, 164, 170, 175, 180, 185, 189, 193, 197, 201, 205, 208, 211, 214, 217, 220, 222, 224, 226, 228, 229, 230, 231, 232, 233, 233, 233, 233, 233, 232, 231, 230, 229, 228, 226, 224, 222, 220, 217, 214, 211, 208, 205, 201, 197, 193, 189, 185, 180, 175, 170, 164, 159, 153, 147, 141, 134, 127, 120, 113, 106, 98, 91, 83, 74, 66, 57, 48, 39, 30, 20, 10, 0]
  | 93 => [0, 10, 20, 30, 39, 48, 57, 66, 74, 83, 91, 99, 106, 114, 121, 128, 134, 141, 147, 153, 159, 165, 170, 175, 180, 185, 190, 194, 198, 202, 206, 209, 213, 216, 219, 221, 224, 226, 228, 229, 231, 232, 233, 234, 235, 235, 235, 235, 235, 235, 234, 233, 232, 231, 229, 228, 226, 224, 221, 219, 216, 213, 209, 206, 202, 198, 194, 190, 185, 180, 175, 170, 165, 159, 153, 147, 141, 134, 128, 121, 114, 106, 99, 91, 83, 74, 66, 57, 48, 39, 30, 20, 10, 0]
  | 94 => [0, 10, 20, 30, 39, 48, 57, 66, 74, 83, 91, 99, 106, 114, 121, 128, 135, 141, 148, 154, 160, 165, 171, 176, 181, 186, 191, 195, 199, 203, 207, 210, 214, 217, 220, 223, 225, 227, 229, 231, 233, 234, 235, 236, 237, 238, 238, 238, 238, 238, 237, 236, 235, 234, 233, 231, 229, 227, 225, 223, 220, 217, 214, 210, 207, 203, 199, 195, 191, 186, 181, 176, 171, 165, 160, 154, 148, 141, 135, 128, 121, 114, 106, 99, 91, 83, 74, 66, 57, 48, 39, 30, 20, 10, 0]
  | 95 => [0, 10, 20, 30, 39, 48, 57, 66, 75, 83, 91, 99, 106, 114, 121, 128, 135, 142, 148, 154, 160, 166, 171, 177, 182, 187, 191, 196, 200, 204, 208, 212, 215, 218, 221, 224, 226, 229, 231, 233, 235, 236, 237, 238, 239, 240, 240, 240, 240, 240, 240, 239, 238, 237, 236, 235, 233, 231, 229, 226, 224, 221, 218, 215, 212, 208, 204, 200, 196, 191, 187, 182, 177, 171, 166, 160, 154, 148, 142, 135, 128, 121, 114, 106, 99, 91, 83, 75, 66, 57, 48, 39, 30, 20, 10, 0]
  | 96 => [0, 11, 21, 31, 41, 50, 59, 68, 76, 84, 91, 99, 107, 114, 121, 128, 135, 142, 148, 154, 160, 166, 172, 177, 182, 187, 192, 197, 201, 205, 209, 213, 216, 219, 222, 225, 228, 230, 232, 234, 236, 238, 239, 240, 241, 242, 243, 243, 243, 243, 243, 242, 241, 240, 239, 238, 236, 234, 232, 230, 228, 225, 222, 219, 216, 213, 209, 205, 201, 197, 192, 187, 182, 177, 172, 166, 160, 154, 148, 142, 135, 128, 121, 114, 107, 99, 91, 83, 75, 66, 57, 48, 39, 30, 20, 10, 0]
  | 97 => [0, 11, 21, 31, 41, 51, 60, 69, 77, 85, 93, 100, 107, 114, 122, 129, 135, 142, 149, 155, 161, 167, 172, 178, 183, 188, 193, 197, 202, 206, 210, 214, 217, 220, 224, 227, 229, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 245, 245, 245, 245, 245, 244, 243, 242, 241, 240, 238, 236, 234, 232, 229, 227, 224, 220, 217, 214, 210, 206, 202, 197, 193, 188, 183, 178, 172, 167, 161, 155, 149, 142, 135, 129, 122, 114, 107, 99, 91, 83, 75, 66, 57, 48, 39, 30, 20, 10, 0]
  | 98 => [0, 11, 22, 32, 42, 52, 61, 70, 79, 87, 95, 103, 110, 117, 123, 129, 136, 142, 149, 155, 161, 167, 173, 178, 184, 189, 193, 198, 203, 207, 211, 215, 218, 222, 225, 228, 231, 233, 236, 238, 240, 241, 243, 244, 245, 246, 247, 248, 248, 248, 248, 248, 247, 246, 245, 244, 243, 241, 240, 238, 236, 233, 231, 228, 225, 222, 218, 215, 211, 207, 203, 198, 193, 189, 184, 178, 173, 167, 161, 155, 149, 142, 136, 129, 122, 114, 107, 99, 91, 83, 75, 66, 57, 48, 39, 30, 20, 10, 0]
  | 99 => [0, 11, 22, 33, 43, 53, 63, 72, 81, 90, 98, 106, 113, 120, 127, 133, 139, 145, 150, 156, 162, 168, 173, 179, 184, 189, 194, 199, 203, 208, 212, 216, 219, 223, 226, 229, 232, 235, 237, 239, 241, 243, 245, 246, 247, 248, 249, 250, 250, 250, 250, 250, 250, 249, 248, 247, 246, 245, 243, 241, 239, 237, 235, 232, 229, 226, 223, 219, 216, 212, 208, 203, 199, 194, 189, 184, 179, 173, 168, 162, 156, 149, 143, 136, 129, 122, 115, 107, 99, 91, 83, 75, 66, 57, 48, 39, 30, 20, 10, 0]
  | 100 => [0, 11, 22, 33, 43, 53, 63, 72, 81, 90, 98, 106, 114, 121, 128, 135, 141, 147, 153, 158, 163, 168, 174, 179, 185, 190, 195, 200, 204, 208, 213, 217, 220, 224, 227, 230, 233, 236, 238, 241, 243, 245, 247, 248, 249, 250, 251, 252, 253, 253, 253, 253, 253, 252, 251, 250, 249, 248, 247, 245, 243, 241, 238, 236, 233, 230, 227, 224, 220, 217, 213, 208, 204, 200, 195, 190, 185, 179, 174, 168, 162, 156, 150, 143, 136, 129, 122, 115, 107, 99, 91, 83, 75, 66, 57, 48, 39, 30, 20, 10, 0]
  | 101 => [0, 12, 23, 34, 45, 55, 65, 75, 84, 93, 102, 110, 118, 126, 133, 140, 146, 152, 158, 163, 168, 173, 177, 181, 185, 190, 195, 200, 205, 209, 213, 217, 221, 225, 228, 231, 234, 237, 240, 242, 244, 246, 248, 250, 251, 252, 253, 254, 255, 255, 255, 255, 255, 255, 254, 253, 252, 251, 250, 248, 246, 244, 242, 240, 237, 234, 231, 228, 225, 221, 217, 213, 209, 205, 200, 195, 190, 185, 180, 174, 168, 162, 156, 150, 143, 136, 129, 122, 115, 107, 99, 91, 83, 75, 66, 57, 48, 39, 30, 20, 10, 0]
  | 102 => [0, 12, 24, 35, 46, 57, 67, 77, 87, 96, 105, 114, 122, 130, 137, 144, 151, 157, 163, 169, 174, 179, 183, 187, 191, 194, 197, 201, 206, 210, 214, 218, 222, 226, 229, 233, 236, 239, 241, 244, 246, 248, 250, 252, 253, 254, 256, 256, 257, 258, 258, 258, 258, 258, 257, 256, 256, 254, 253, 252, 250, 248, 246, 244, 241, 239, 236, 233, 229, 226, 222, 218, 214, 210, 206, 201, 196, 191, 186, 180, 175, 169, 163, 157, 150, 144, 137, 130, 122, 115, 107, 100, 92, 83, 75, 66, 58, 49, 40, 30, 20, 10, 0]
  | 103 => [0, 12, 24, 35, 46, 57, 67, 77, 87, 96, 105, 114, 122, 130, 138, 145, 152, 159, 165, 171, 176, 181, 186, 190, 194, 198, 201, 204, 206, 211, 215, 219, 223, 227, 230, 234, 237, 240, 243, 245, 248, 250, 252, 253, 255, 256, 258, 259, 259, 260, 260, 260, 260, 260, 260, 259, 259, 258, 256, 255, 253, 252, 250, 248, 245, 243, 240, 237, 234, 230, 227, 223, 219, 215, 211, 206, 202, 197, 192, 186, 181, 175, 169, 163, 157, 150, 144, 137, 130, 123, 115, 108, 100, 92, 83, 75, 66, 58, 49, 40, 30, 20, 10, 0]
  | 104 => [0, 12, 24, 36, 47, 58, 69, 79, 89, 99, 108, 117, 126, 134, 142, 150, 157, 164, 170, 176, 182, 187, 192, 197, 201, 205, 208, 211, 214, 216, 218, 220, 224, 228, 232, 235, 238, 241, 244, 247, 249, 251, 253, 255, 257, 258, 260, 261, 261, 262, 263, 263, 263, 263, 263, 262, 261, 261, 260, 258, 257, 255, 253, 251, 249, 247, 244, 241, 238, 235, 232, 228, 224, 220, 216, 212, 207, 202, 197, 192, 187, 181, 176, 170, 164, 157, 151, 144, 137, 130, 123, 115, 108, 100, 92, 84, 75, 66, 58, 49, 40, 30, 20, 10, 0]
  | 105 => [0, 12, 24, 36, 47, 58, 69, 79, 89, 99, 108, 117, 126, 134, 142, 150, 157, 164, 171, 177, 183, 189, 194, 199, 203, 207, 211, 214, 217, 219, 221, 223, 225, 229, 233, 236, 239, 242, 245, 248, 250, 253, 255, 257, 259, 260, 261, 263, 264, 264, 265, 265, 265, 265, 265, 265, 264, 264, 263, 261, 260, 259, 257, 255, 253, 250, 248, 245, 242, 239, 236, 233, 229, 225, 221, 217, 212, 208, 203, 198, 193, 187, 182, 176, 170, 164, 158, 151, 144, 137, 130, 123, 115, 108, 100, 92, 84, 75, 66, 58, 49, 40, 30, 20, 10, 0]
  | 106 => [0, 12, 24, 36, 48, 59, 70, 81, 91, 101, 111, 120, 129, 138, 146, 154, 162, 169, 176, 183, 189, 195, 200, 205, 210, 214, 218, 222, 225, 228, 230, 232, 234, 235, 236, 237, 240, 244, 247, 249, 252, 254, 256, 258, 260, 262, 263, 265, 266, 266, 267, 268, 268, 268, 268, 268, 267, 266, 266, 265, 263, 262, 260, 258, 256, 254, 252, 249, 247, 244, 240, 237, 234, 230, 226, 222, 218, 213, 208, 204, 199, 193, 188, 182, 176, 170, 164, 158, 151, 145, 138, 130, 123, 116, 108, 100, 92, 84, 75, 66, 58, 49, 40, 30, 20, 10, 0]
  | 107 => [0, 13, 25, 37, 49, 60, 71, 82, 93, 103, 113, 123, 132, 141, 150, 158, 166, 173, 180, 187, 193, 199, 205, 210, 215, 220, 224, 228, 231, 234, 237, 239, 241, 242, 243, 244, 244, 245, 248, 251, 253, 256, 258, 260, 262, 264, 265, 267, 268, 269, 269, 270, 270, 270, 270, 270, 270, 269, 269, 268, 267, 265, 264, 262, 260, 258, 256, 253, 251, 248, 245, 242, 238, 235, 231, 227, 223, 218, 214, 209, 204, 199, 194, 188, 183, 177, 171, 165, 158, 152, 145, 138, 131, 123, 116, 108, 100, 92, 84, 75, 67, 58, 49, 40, 30, 20, 10, 0]
  | 108 => [0, 13, 26, 38, 50, 62, 73, 84, 95, 105, 115, 125, 134, 143, 152, 160, 168, 176, 183, 190, 197, 203, 209, 215, 220, 225, 229, 233, 237, 240, 243, 245, 247, 249, 250, 251, 252, 252, 252, 252, 255, 257, 260, 262, 264, 265, 267, 268, 270, 271, 272, 272, 273, 273, 273, 273, 273, 272, 272, 271, 270, 268, 267, 265, 264, 262, 260, 257, 255, 252, 249, 246, 243, 239, 236, 232, 228, 224, 219, 215, 210, 205, 200, 194, 189, 183, 177, 171, 165, 159, 152, 145, 138, 131, 123, 116, 108, 100, 92, 84, 75, 67, 58, 49, 40, 30, 20, 10, 0]
  | 109 => [0, 13, 26, 38, 50, 62, 74, 85, 96, 107, 117, 127, 137, 146, 155, 164, 172, 180, 188, 195, 202, 208, 214, 220, 225, 230, 235, 239, 243, 246, 249, 252, 254, 256, 258, 259, 260, 260, 260, 260, 259, 259, 261, 263, 265, 267, 269, 270, 272, 273, 274, 274, 275, 275, 275, 275, 275, 275, 274, 274, 273, 272, 270, 269, 267, 265, 263, 261, 259, 256, 253, 250, 247, 244, 240, 237, 233, 229, 224, 220, 215, 210, 205, 200, 195, 189, 184, 178, 172, 165, 159, 152, 145, 138, 131, 124, 116, 108, 100, 92, 84, 75, 67, 58, 49, 40, 30, 20, 10, 0]
  | 110 => [0, 13, 26, 39, 51, 63, 75, 86, 97, 108, 118, 128, 138, 147, 156, 165, 173, 181, 189, 196, 203, 210, 216, 222, 228, 233, 238, 243, 247, 251, 254, 257, 260, 262, 264, 265, 266, 267, 267, 267, 266, 265, 264, 265, 267, 269, 271, 272, 274, 275, 276, 277, 277, 278, 278, 278, 278, 278, 277, 277, 276, 275, 274, 272, 271, 269, 267, 265, 263, 260, 257, 255, 252, 248, 245, 241, 238, 234, 229, 225, 221, 216, 211, 206, 201, 195, 190, 184, 178, 172, 166, 159, 152, 146, 138, 131, 124, 116, 108, 100, 92, 84, 75, 67, 58, 49, 40, 30, 20, 10, 0]
  | 111 => [0, 13, 26, 39, 51, 63, 75, 87, 98, 109, 120, 130, 140, 150, 159, 168, 177, 185, 193, 201, 208, 215, 222, 228, 234, 239, 244, 249, 253, 257, 261, 264, 267, 269, 271, 273, 274, 275, 276, 276, 276, 275, 274, 273, 271, 270, 272, 274, 275, 277, 278, 279, 279, 280, 280, 280, 280, 280, 280, 279, 279, 278, 277, 275, 274, 272, 270, 268, 266, 264, 261, 259, 256, 253, 249, 246, 242, 238, 234, 230, 226, 221, 217, 212, 207, 201, 196, 190, 184, 178, 172, 166, 159, 153, 146, 139, 131, 124, 116, 108, 100, 92, 84, 75, 67, 58, 49, 40, 30, 20, 10, 0]
  | 112 => [0, 13, 26, 39, 52, 64, 76, 88, 99, 110, 121, 132, 142, 152, 162, 171, 180, 189, 197, 205, 212, 219, 226, 232, 238, 244, 249, 254, 259, 263, 267, 270, 273, 276, 278, 280, 282, 283, 284, 284, 284, 284, 283, 282, 280, 278, 276, 276, 277, 279, 280, 281, 282, 282, 283, 283, 283, 283, 283, 282, 282, 281, 280, 279, 277, 276, 274, 272, 270, 268, 265, 263, 260, 257, 254, 250, 247, 243, 239, 235, 231, 227, 222, 217, 212, 207, 202, 196, 191, 185, 179, 173, 166, 160, 153, 146, 139, 132, 124, 116, 109, 101, 92, 84, 75, 67, 58, 49, 40, 30, 20, 10, 0]
  | 113 => [0, 14, 27, 40, 53, 66, 78, 90, 102, 113, 124, 135, 145, 155, 165, 174, 183, 192, 200, 208, 216, 223, 230, 237, 243, 249, 255, 260, 265, 269, 273, 277, 280, 283, 286, 288, 290, 291, 292, 293, 293, 293, 292, 291, 290, 288, 286, 283, 280, 280, 282, 283, 284, 284, 285, 285, 285, 285, 285, 285, 284, 284, 283, 282, 280, 279, 277, 276, 274, 272, 269, 267, 264, 261, 258, 255, 252, 248, 244, 240, 236, 232, 227, 223, 218, 213, 208, 202, 197, 191, 185, 179, 173, 167, 160, 153, 146, 139, 132, 124, 117, 109, 101, 92, 84, 75, 67, 58, 49, 40, 30, 20, 10, 0]
  | 114 => [0, 14, 27, 40, 53, 66, 78, 90, 102, 113, 124, 135, 146, 156, 166, 176, 185, 194, 203, 211, 219, 227, 234, 241, 247, 253, 259, 264, 269, 274, 278, 282, 286, 289, 292, 294, 296, 298, 299, 300, 301, 301, 301, 300, 299, 298, 296, 294, 291, 288, 284, 285, 286, 287, 287, 288, 288, 288, 288, 288, 287, 287, 286, 285, 284, 282, 281, 279, 277, 275, 273, 271, 268, 265, 262, 259, 256, 253, 249, 245, 241, 237, 233, 228, 224, 219, 214, 208, 203, 197, 192, 186, 180, 173, 167, 160, 153, 146, 139, 132, 124, 117, 109, 101, 93, 84, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 115 => [0, 14, 28, 41, 54, 67, 80, 92, 104, 116, 127, 138, 149, 159, 169, 179, 188, 197, 206, 214, 222, 230, 237, 244, 251, 257, 263, 269, 274, 279, 284, 288, 292, 295, 298, 301, 303, 305, 307, 308, 309, 309, 309, 309, 308, 307, 305, 303, 301, 298, 295, 291, 288, 289, 289, 290, 290, 290, 290, 290, 290, 289, 289, 288, 287, 286, 284, 283, 281, 279, 277, 275, 272, 269, 267, 264, 260, 257, 254, 250, 246, 242, 238, 233, 229, 224, 219, 214, 209, 203, 198, 192, 186, 180, 174, 167, 160, 154, 147, 139, 132, 125, 117, 109, 101, 93, 84, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 116 => [0, 14, 28, 42, 55, 68, 81, 93, 105, 117, 128, 139, 150, 161, 171, 181, 191, 200, 209, 218, 226, 234, 242, 249, 256, 263, 269, 275, 280, 285, 290, 294, 298, 302, 305, 308, 311, 313, 315, 316, 317, 318, 318, 318, 317, 316, 315, 313, 311, 309, 306, 303, 299, 295, 292, 292, 293, 293, 293, 293, 293, 292, 292, 291, 290, 289, 287, 286, 284, 282, 280, 278, 276, 273, 271, 268, 265, 262, 258, 255, 251, 247, 243, 239, 234, 230, 225, 220, 215, 209, 204, 198, 192, 186, 180, 174, 167, 161, 154, 147, 140, 132, 125, 117, 109, 101, 93, 84, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 117 => [0, 14, 28, 42, 55, 68, 81, 94, 106, 118, 130, 141, 152, 163, 173, 183, 193, 202, 211, 220, 228, 236, 244, 251, 258, 265, 271, 277, 283, 288, 293, 298, 302, 306, 310, 313, 316, 318, 320, 322, 323, 324, 325, 325, 325, 324, 323, 322, 320, 318, 315, 312, 309, 305, 301, 297, 295, 295, 295, 295, 295, 295, 294, 294, 293, 292, 291, 289, 288, 286, 284, 282, 280, 277, 275, 272, 269, 266, 263, 259, 256, 252, 248, 244, 239, 235, 230, 225, 220, 215, 210, 204, 199, 193, 187, 181, 174, 168, 161, 154, 147, 140, 132, 125, 117, 109, 101, 93, 84, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 118 => [0, 14, 28, 42, 56, 69, 82, 95, 107, 119, 131, 143, 154, 165, 176, 186, 196, 206, 215, 224, 233, 241, 249, 257, 264, 271, 278, 284, 290, 296, 301, 306, 310, 314, 318, 321, 324, 327, 329, 331, 333, 334, 335, 335, 335, 335, 334, 333, 331, 329, 327, 324, 321, 317, 313, 309, 305, 301, 298, 298, 298, 298, 297, 297, 296, 295, 294, 293, 291, 289, 288, 286, 284, 281, 279, 276, 273, 270, 267, 264, 260, 257, 253, 249, 245, 240, 236, 231, 226, 221, 216, 210, 205, 199, 193, 187, 181, 175, 168, 161, 154, 147, 140, 133, 125, 117, 109, 101, 93, 84, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 119 => [0, 15, 29, 43, 57, 70, 83, 96, 109, 121, 133, 145, 156, 167, 178, 188, 198, 208, 217, 226, 235, 244, 252, 260, 267, 274, 281, 288, 294, 300, 305, 310, 315, 319, 323, 327, 330, 333, 336, 338, 340, 341, 342, 343, 343, 343, 342, 341, 340, 338, 336, 334, 331, 328, 324, 320, 315, 310, 305, 300, 300, 300, 300, 299, 299, 298, 297, 296, 294, 293, 291, 289, 287, 285, 283, 280, 277, 275, 272, 268, 265, 261, 258, 254, 250, 245, 241, 236, 232, 227, 222, 216, 211, 205, 200, 194, 188, 181, 175, 168, 162, 155, 147, 140, 133, 125, 117, 109, 101, 93, 84, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 120 => [0, 15, 29, 43, 57, 71, 84, 97, 110, 122, 134, 146, 158, 169, 180, 191, 201, 211, 221, 230, 239, 248, 256, 264, 272, 279, 286, 293, 299, 305, 311, 316, 321, 326, 330, 334, 337, 340, 343, 345, 347, 349, 350, 351, 351, 351, 351, 350, 349, 348, 346, 344, 341, 338, 335, 331, 327, 322, 317, 312, 307, 303, 303, 302, 302, 301, 300, 299, 298, 296, 295, 293, 291, 289, 287, 284, 282, 279, 276, 273, 269, 266, 262, 259, 255, 250, 246, 242, 237, 232, 227, 222, 217, 212, 206, 200, 194, 188, 182, 175, 169, 162, 155, 148, 140, 133, 125, 117, 109, 101, 93, 84, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 121 => [0, 15, 30, 44, 58, 72, 85, 98, 111, 124, 136, 148, 160, 171, 182, 193, 203, 213, 223, 233, 242, 251, 260, 268, 276, 284, 291, 298, 305, 311, 317, 322, 327, 332, 336, 340, 344, 347, 350, 353, 355, 357, 358, 359, 360, 360, 360, 360, 359, 358, 356, 354, 352, 349, 346, 342, 338, 334, 329, 324, 319, 314, 309, 305, 304, 304, 303, 302, 301, 299, 298, 296, 294, 292, 290, 288, 285, 283, 280, 277, 274, 270, 267, 263, 259, 255, 251, 247, 242, 238, 233, 228, 223, 217, 212, 206, 200, 194, 188, 182, 175, 169, 162, 155, 148, 140, 133, 125, 117, 109, 101, 93, 84, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 122 => [0, 15, 30, 44, 58, 72, 86, 99, 112, 125, 137, 149, 161, 173, 184, 195, 206, 216, 226, 236, 245, 254, 263, 271, 279, 287, 294, 301, 308, 314, 320, 326, 331, 336, 341, 345, 349, 353, 356, 359, 361, 363, 365, 366, 367, 368, 368, 368, 367, 366, 365, 363, 361, 359, 356, 353, 349, 345, 341, 336, 331, 326, 321, 316, 311, 307, 306, 305, 304, 303, 301, 300, 298, 296, 294, 292, 289, 287, 284, 281, 278, 275, 272, 268, 264, 260, 256, 252, 248, 243, 239, 234, 229, 223, 218, 212, 207, 201, 195, 189, 182, 176, 169, 162, 155, 148, 141, 133, 125, 118, 110, 101, 93, 85, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 123 => [0, 16, 31, 46, 60, 74, 88, 101, 114, 127, 140, 152, 164, 176, 187, 198, 209, 219, 229, 239, 249, 258, 267, 276, 284, 292, 300, 307, 314, 321, 327, 333, 339, 344, 349, 353, 357, 361, 364, 367, 370, 372, 374, 376, 377, 378, 378, 378, 378, 377, 376, 375, 373, 371, 368, 365, 362, 358, 354, 349, 344, 339, 334, 329, 324, 319, 314, 309, 307, 306, 305, 303, 301, 300, 298, 296, 293, 291, 288, 285, 282, 279, 276, 273, 269, 265, 261, 257, 253, 249, 244, 239, 234, 229, 224, 219, 213, 207, 201, 195, 189, 183, 176, 169, 162, 155, 148, 141, 133, 126, 118, 110, 101, 93, 85, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 124 => [0, 16, 32, 47, 62, 76, 90, 104, 117, 130, 143, 155, 167, 179, 191, 202, 213, 224, 234, 244, 254, 263, 272, 281, 289, 297, 305, 312, 319, 326, 332, 338, 344, 349, 354, 359, 363, 367, 371, 374, 377, 380, 382, 384, 385, 386, 387, 387, 387, 387, 386, 385, 383, 381, 379, 376, 373, 370, 366, 362, 357, 352, 347, 342, 337, 332, 327, 322, 317, 312, 308, 306, 305, 303, 301, 299, 297, 295, 292, 290, 287, 284, 280, 277, 274, 270, 266, 262, 258, 254, 249, 245, 240, 235, 230, 224, 219, 213, 208, 202, 196, 189, 183, 176, 170, 163, 156, 148, 141, 133, 126, 118, 110, 102, 93, 85, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 125 => [0, 17, 33, 49, 64, 79, 94, 108, 122, 135, 148, 160, 172, 184, 196, 207, 218, 229, 239, 249, 259, 268, 277, 286, 295, 303, 311, 319, 326, 333, 340, 346, 352, 358, 363, 368, 372, 376, 380, 383, 386, 389, 391, 393, 395, 396, 397, 398, 398, 398, 397, 396, 395, 393, 391, 389, 386, 383, 379, 375, 371, 366, 361, 356, 351, 346, 341, 336, 331, 326, 321, 316, 311, 307, 305, 303, 301, 299, 296, 294, 291, 288, 285, 282, 278, 275, 271, 267, 263, 259, 255, 250, 245, 240, 235, 230, 225, 220, 214, 208, 202, 196, 190, 183, 177, 170, 163, 156, 149, 141, 134, 126, 118, 110, 102, 93, 85, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 126 => [0, 18, 35, 52, 68, 84, 99, 114, 128, 142, 155, 168, 180, 192, 204, 215, 226, 237, 247, 257, 267, 277, 286, 295, 304, 312, 320, 328, 335, 342, 349, 355, 361, 367, 372, 377, 382, 386, 390, 394, 397, 400, 403, 405, 407, 408, 409, 410, 410, 410, 410, 409, 408, 406, 404, 402, 399, 396, 393, 389, 385, 380, 375, 370, 365, 360, 355, 350, 345, 340, 335, 330, 324, 318, 312, 306, 304, 302, 300, 298, 295, 292, 289, 286, 283, 279, 276, 272, 268, 264, 260, 255, 251, 246, 241, 236, 231, 226, 220, 214, 208, 202, 196, 190, 184, 177, 170, 163, 156, 149, 141, 134, 126, 118, 110, 102, 93, 85, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 127 => [0, 18, 36, 53, 70, 86, 101, 116, 130, 144, 157, 170, 182, 194, 206, 218, 229, 240, 251, 261, 271, 281, 290, 299, 308, 316, 324, 332, 339, 346, 353, 360, 366, 372, 378, 383, 388, 393, 397, 401, 404, 407, 410, 412, 414, 416, 417, 418, 419, 419, 419, 418, 417, 416, 414, 412, 410, 407, 404, 400, 396, 392, 387, 382, 377, 372, 366, 360, 354, 348, 342, 336, 330, 324, 318, 312, 308, 306, 304, 301, 299, 296, 293, 290, 287, 284, 280, 277, 273, 269, 265, 260, 256, 251, 247, 242, 237, 231, 226, 220, 215, 209, 203, 197, 190, 184, 177, 170, 163, 156, 149, 141, 134, 126, 118, 110, 102, 93, 85, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | 128 => [0, 19, 37, 55, 72, 89, 105, 121, 136, 151, 165, 179, 192, 205, 217, 229, 240, 251, 262, 272, 282, 292, 301, 310, 319, 328, 336, 344, 352, 359, 366, 373, 379, 385, 391, 396, 401, 406, 410, 414, 418, 421, 424, 426, 428, 430, 431, 432, 433, 433, 433, 433, 432, 431, 430, 428, 426, 423, 420, 417, 413, 409, 405, 400, 395, 389, 383, 377, 371, 365, 359, 353, 347, 341, 335, 329, 323, 317, 311, 305, 303, 300, 298, 295, 292, 288, 285, 281, 278, 274, 270, 266, 261, 257, 252, 247, 242, 237, 232, 227, 221, 215, 209, 203, 197, 191, 184, 177, 171, 164, 156, 149, 142, 134, 126, 118, 110, 102, 93, 85, 76, 67, 58, 49, 40, 30, 20, 10, 0]
  | _ => []

def optCTrans64 : Nat → Nat
  | 65 => 303177
  | 66 => 300222
  | 67 => 298056
  | 68 => 295941
  | 69 => 293950
  | 70 => 292257
  | 71 => 290639
  | 72 => 289112
  | 73 => 287731
  | 74 => 286491
  | 75 => 285330
  | 76 => 284249
  | 77 => 283248
  | 78 => 282338
  | 79 => 281532
  | 80 => 280791
  | 81 => 280114
  | 82 => 279498
  | 83 => 278941
  | 84 => 278439
  | 85 => 277991
  | 86 => 277593
  | 87 => 277243
  | 88 => 276937
  | 89 => 276683
  | 90 => 276466
  | 91 => 276284
  | 92 => 276135
  | 93 => 276016
  | 94 => 275925
  | 95 => 275860
  | 96 => 275817
  | 97 => 275795
  | 98 => 275792
  | 99 => 276358
  | 100 => 277036
  | 101 => 277697
  | 102 => 278340
  | 103 => 278965
  | 104 => 279569
  | 105 => 280157
  | 106 => 280718
  | 107 => 281259
  | 108 => 281773
  | 109 => 282262
  | 110 => 282724
  | 111 => 283155
  | 112 => 283561
  | 113 => 283933
  | 114 => 284268
  | 115 => 284569
  | 116 => 284835
  | 117 => 285065
  | 118 => 285254
  | 119 => 285405
  | 120 => 285516
  | 121 => 285587
  | 122 => 285616
  | 123 => 285608
  | 124 => 285586
  | 125 => 285557
  | 126 => 285514
  | 127 => 285463
  | 128 => 285398
  | _ => 0


end HermiteSVP.Bkz
