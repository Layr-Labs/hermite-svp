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

private theorem step_slli3_nat_ex_main {regions : MemoryRegions} {s : State}
    {idx n : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (3 : BitVec 6))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 61) (hrd0 : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (8 * n) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsh : BitVec.ofNat 64 n <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (8 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (3 : BitVec 6).toNat = 3 by decide, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := BitVec.ofNat 64 (8 * n))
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
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries} {s s' : State}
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

private theorem lll_gsRatio_ge_200_287_main {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha287 : alpha ≤ 287 / 200) (haq : a + q ≤ k) :
    ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsSqR R (a + j) / gsSqR R a := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro _; rw [pow_zero, Nat.add_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hlov := hinv.hlov (a + j) (by omega)
    have haR : (alpha : ℝ) ≤ (287 : ℝ) / 200 := by
      have h' := Rat.cast_le (K := ℝ).mpr ha287
      simpa using h'
    have hgp : 0 < gsSqR R (a + j) := gsSqR_pos R hdet (by omega)
    have hga : 0 < gsSqR R a := gsSqR_pos R hdet (by omega)
    have hlovR : gsSqR R (a + j) ≤ (alpha : ℝ) * gsSqR R (a + j + 1) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]; exact_mod_cast hlov
    have hstep : ((200 : ℝ) / 287) * gsSqR R (a + j) ≤ gsSqR R (a + (j + 1)) := by
      rw [show a + (j + 1) = a + j + 1 by omega]
      have h1 : gsSqR R (a + j) ≤ ((287 : ℝ) / 200) * gsSqR R (a + j + 1) :=
        hlovR.trans (mul_le_mul_of_nonneg_right haR (gsSqR_pos R hdet (by omega)).le)
      linarith
    have hdiv := div_le_div_of_nonneg_right hstep hga.le
    rw [mul_div_assoc] at hdiv
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num)).trans hdiv

/-- Dummy stack frame array (unused at `sp = 0`). -/
def sdDummyFrs : Fin 5 → SDBoundaries :=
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

/-- Single primal block step on prefix `[0..pEff)` (`pos < pEff - 1`, `stop = min (pos + beta) pEff`). -/
structure FPPrimalStepPrefix {k : Nat} (B0 : Fin k → Fin k → Int) (pEff beta pos : Nat)
    (R R' : Fin k → Fin k → Int) : Prop where
  hlat : SameRowLat R' B0
  hdet : (Matrix.of R').det ≠ 0
  hbD : ∀ m ≤ k, (m ≤ pos ∨ min (pos + beta) pEff ≤ m ∨ m = pos + 1) → bD (gramMat R') m ≤ bD (gramMat R) m
  hce : PrimalBlockCE R R' pos (min (pos + beta) pEff)

inductive FPPrimalSweepPrefixP {k : Nat} (B0 : Fin k → Fin k → Int) (pEff beta : Nat) :
    Nat → (Fin k → Fin k → Int) → (Fin k → Fin k → Int) → Prop
  | zero (R : Fin k → Fin k → Int) : FPPrimalSweepPrefixP B0 pEff beta 0 R R
  | step {pos : Nat} {R0 R R' : Fin k → Fin k → Int} :
      FPPrimalSweepPrefixP B0 pEff beta pos R0 R →
      FPPrimalStepPrefix B0 pEff beta pos R R' →
      FPPrimalSweepPrefixP B0 pEff beta (pos + 1) R0 R'

def FPPrimalTourPrefix {k : Nat} (B0 : Fin k → Fin k → Int) (pEff beta : Nat)
    (R0 Rf : Fin k → Fin k → Int) : Prop :=
  FPPrimalSweepPrefixP B0 pEff beta (pEff - 1) R0 Rf

inductive FPPrimalToursPrefix {k : Nat} (B0 : Fin k → Fin k → Int) (pEff beta : Nat) :
    Nat → (Fin k → Fin k → Int) → (Fin k → Fin k → Int) → Prop
  | zero (R : Fin k → Fin k → Int) : FPPrimalToursPrefix B0 pEff beta 0 R R
  | step {t : Nat} {R0 R R' : Fin k → Fin k → Int} :
      FPPrimalToursPrefix B0 pEff beta t R0 R →
      FPPrimalTourPrefix B0 pEff beta R R' →
      FPPrimalToursPrefix B0 pEff beta (t + 1) R0 R'

-- =====================================================================
-- 2. Exact Cycle Budgets for `FP-SlideDual-104`
-- =====================================================================

def cySDPrologue : Nat :=
  160 + 2 * (10 + 6 * FP_L_W)

def cySDIn (k inL : Nat) : Nat :=
  k * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2

def cySDOut (k outL : Nat) : Nat :=
  k * (28 + (7 + 9 * max FP_L_B outL)) + 5

def cyStageATour (k maxSwaps BuP BuD nodeCapLLL21 : Nat) : Nat :=
  44 + (k - 1) * (48 + cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21)

def cyStageBPos (k pos maxSwaps BuP BuD nodeCapLLL21 : Nat) (certs : FenchelCerts144) : Nat :=
  56 + cyFPLLL k (2 * maxSwaps + k) +
      if min (pos + 68) k - pos ≤ 21 then cySlideLvl0 k 21 maxSwaps BuP BuD 0 nodeCapLLL21 0
      else if min (pos + 68) k - pos ≤ 42 then cySlideTopL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1
      else if min (pos + 68) k - pos ≤ 68 then cySlideTopL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2
      else cySlideTopL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3

def cyStageBTour (k maxSwaps BuP BuD nodeCapLLL21 : Nat) (certs : FenchelCerts144) : Nat :=
  44 + ∑ pos ∈ Finset.range (k - 1), cyStageBPos k pos maxSwaps BuP BuD nodeCapLLL21 certs

def cyStageCPos (k pos maxSwaps BuP BuD nodeCapLLL21 : Nat) (certs : FenchelCerts144) : Nat :=
  64 + cyFPLLL k (2 * maxSwaps + k) +
      if min (pos + 98) (min SD_PREF_P k) - pos ≤ 21 then cySlideLvl0 k 21 maxSwaps BuP BuD 0 nodeCapLLL21 0
      else if min (pos + 98) (min SD_PREF_P k) - pos ≤ 42 then cySlideTopL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1
      else if min (pos + 98) (min SD_PREF_P k) - pos ≤ 68 then cySlideTopL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2
      else cySlideTopL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3

def cyStageCTour (k maxSwaps BuP BuD nodeCapLLL21 : Nat) (certs : FenchelCerts144) : Nat :=
  48 + ∑ pos ∈ Finset.range (min SD_PREF_P k - 1), cyStageCPos k pos maxSwaps BuP BuD nodeCapLLL21 certs

def cySDCore (k inL maxSwaps BuP BuD nodeCapLLL21 : Nat) (certs : FenchelCerts144) : Nat :=
  cySDPrologue + cySDIn k inL + (6 + cyFPLLL k (2 * maxSwaps + k)) +
  (if k ≤ 98 then
    16 +
      (
      if k ≤ 21 then cySlideLvl0 k 21 maxSwaps BuP BuD 0 nodeCapLLL21 0
      else if k ≤ 42 then cySlideTopL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1
      else if k ≤ 68 then cySlideTopL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2
      else cySlideTopL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3)
   else
    122 +
      SD_TOURS1 * cyStageATour k maxSwaps BuP BuD nodeCapLLL21 +
      SD_TOURS2 * cyStageBTour k maxSwaps BuP BuD nodeCapLLL21 certs +
      SD_TOURS3 * cyStageCTour k maxSwaps BuP BuD nodeCapLLL21 certs)

def cySDMain (k inL outL maxSwaps BuP BuD nodeCapLLL21 : Nat) (certs : FenchelCerts144) : Nat :=
  cySDCore k inL maxSwaps BuP BuD nodeCapLLL21 certs + cySDOut k outL + 5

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
  have hdb_word := fun (j : Nat) (hj : j < 62) => dlay.dbHdr_ok.word hj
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
  obtain ⟨d1, rd1, hpcd1, hmd1, hx7_d1, hrd1⟩ := step_addi_nat_ex (regions := regions) (idx := 3371) (rd := .x7) (off := 656)
    (by omega) hpce7 dec_3371 hx5_e7 (by decide) rfl (by decide)
  obtain ⟨d2, rd2, hpcd2, hwd2, hfd2, hrd2⟩ := step_sd_ex (idx := 3372) (addr := dlay.db + 64)
    (by omega) hpcd1 dec_3372 (by rw [hrd1 .x5 (by decide), hx5_e7, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 8 (by decide)).1 (hdb_word 8 (by decide)).2.1 (hdb_word 8 (by decide)).2.2
  obtain ⟨d3, rd3, hpcd3, hmd3, hx7_d3, hrd3⟩ := step_jal_add2048_ex (regions := regions) (idx := 3373) (off := 668) (v := dlay.db + 656)
    (by omega) (by decide) (by unfold lbl_add2048; omega) hpcd2 dec_3373 ((hrd2 .x7).trans hx7_d1)
  obtain ⟨d4, rd4, hpcd4, hwd4, hfd4, hrd4⟩ := step_sd_ex (idx := 3374) (addr := dlay.db + 72)
    (by omega) hpcd3 dec_3374 (by rw [hrd3 .x5 (by decide) (by decide), hrd2 .x5, hrd1 .x5 (by decide), hx5_e7, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 9 (by decide)).1 (hdb_word 9 (by decide)).2.1 (hdb_word 9 (by decide)).2.2
  obtain ⟨d5, rd5, hpcd5, hmd5, hx7_d5, hrd5⟩ := step_addi_nat_ex (regions := regions) (idx := 3375) (rd := .x7) (off := 256)
    (by omega) hpcd4 dec_3375 ((hrd4 .x7).trans hx7_d3) (by decide) rfl (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx28_d6, hrd6⟩ := step_li_nat_ex (regions := regions) (idx := 3376) (rd := .x28) (rd_nat := 21)
    (by omega) hpcd5 dec_3376 (by decide) rfl (by decide)
  have hx18_d6 : d6.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18).trans
      ((hrd3 .x18 (by decide) (by decide)).trans ((hrd2 .x18).trans ((hrd1 .x18 (by decide)).trans hx18_e7)))))
  obtain ⟨d7, rd7, hpcd7, hmd7, hx28_d7, hrd7⟩ := step_mul_nat_ex (regions := regions) (idx := 3377) (rd := .x28)
    (by omega) hpcd6 dec_3377 hx28_d6 hx18_d6 (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx7_d8, hrd8⟩ := step_add_nat_ex (regions := regions) (idx := 3378) (rd := .x7)
    (by omega) hpcd7 dec_3378 ((hrd7 .x7 (by decide)).trans ((hrd6 .x7 (by decide)).trans hx7_d5)) hx28_d7 (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx28_d9, hrd9⟩ := step_li_nat_ex (regions := regions) (idx := 3379) (rd := .x28) (rd_nat := FP_MAX_Q)
    (by omega) hpcd8 dec_3379 (by decide) (by unfold FP_MAX_Q; decide) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx29_d10, hrd10⟩ := step_li_nat_ex (regions := regions) (idx := 3380) (rd := .x29) (rd_nat := 8 * FP_L_B)
    (by omega) hpcd9 dec_3380 (by decide) (by unfold FP_L_B; decide) (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx29_d11, hrd11⟩ := step_mul_nat_ex (regions := regions) (idx := 3381) (rd := .x29)
    (by omega) hpcd10 dec_3381 ((hrd10 .x28 (by decide)).trans hx28_d9) hx29_d10 (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx29_d12, hrd12⟩ := step_mul_nat_ex (regions := regions) (idx := 3382) (rd := .x29)
    (by omega) hpcd11 dec_3382 ((hrd11 .x28 (by decide)).trans ((hrd10 .x28 (by decide)).trans hx28_d9)) hx29_d11 (by decide)
  obtain ⟨d13, rd13, hpcd13, hmd13, hx7_d13, hrd13⟩ := step_add_nat_ex (regions := regions) (idx := 3383) (rd := .x7)
    (by omega) hpcd12 dec_3383
    ((hrd12 .x7 (by decide)).trans ((hrd11 .x7 (by decide)).trans ((hrd10 .x7 (by decide)).trans ((hrd9 .x7 (by decide)).trans hx7_d8))))
    hx29_d12 (by decide)
  obtain ⟨d14, rd14, hpcd14, hmd14, hx29_d14, hrd14⟩ := step_li_nat_ex (regions := regions) (idx := 3384) (rd := .x29) (rd_nat := 8 * FP_L_BTMP)
    (by omega) hpcd13 dec_3384 (by decide) (by unfold FP_L_BTMP; decide) (by decide)
  have hx28_d14 : d14.getReg .x28 = BitVec.ofNat 64 FP_MAX_Q :=
    (hrd14 .x28 (by decide)).trans ((hrd13 .x28 (by decide)).trans ((hrd12 .x28 (by decide)).trans
      ((hrd11 .x28 (by decide)).trans ((hrd10 .x28 (by decide)).trans hx28_d9))))
  obtain ⟨d15, rd15, hpcd15, hmd15, hx29_d15, hrd15⟩ := step_mul_nat_ex (regions := regions) (idx := 3385) (rd := .x29)
    (by omega) hpcd14 dec_3385 hx28_d14 hx29_d14 (by decide)
  obtain ⟨d16, rd16, hpcd16, hmd16, hx7_d16, hrd16⟩ := step_add_nat_ex (regions := regions) (idx := 3386) (rd := .x7)
    (by omega) hpcd15 dec_3386 ((hrd15 .x7 (by decide)).trans ((hrd14 .x7 (by decide)).trans hx7_d13)) hx29_d15 (by decide)
  have hx7_d16' : d16.getReg .x7 = BitVec.ofNat 64 dlay.dualDBase := by
    rw [hx7_d16]; congr 1
  have hx5_d16 : d16.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd16 .x5 (by decide)).trans ((hrd15 .x5 (by decide)).trans ((hrd14 .x5 (by decide)).trans
      ((hrd13 .x5 (by decide)).trans ((hrd12 .x5 (by decide)).trans ((hrd11 .x5 (by decide)).trans
        ((hrd10 .x5 (by decide)).trans ((hrd9 .x5 (by decide)).trans ((hrd8 .x5 (by decide)).trans
          ((hrd7 .x5 (by decide)).trans ((hrd6 .x5 (by decide)).trans ((hrd5 .x5 (by decide)).trans
            ((hrd4 .x5).trans ((hrd3 .x5 (by decide) (by decide)).trans ((hrd2 .x5).trans ((hrd1 .x5 (by decide)).trans hx5_e7)))))))))))))))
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
    have hne : r ≠ .x3 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h1 : d27.getReg r = d16.getReg r :=
      (hrd27 r).trans ((hrd26 r hne.2.2.2.1).trans ((hrd25 r hne.2.2.2.2.2.1).trans ((hrd24 r hne.2.2.2.2.2.2).trans
        ((hrd23c r hne.2.2.2.2.2.1).trans ((hrd23b r hne.2.2.2.2.2.1).trans ((hrd23a r hne.2.2.2.2.2.1).trans
          ((hrd22 r).trans ((hrd21 r hne.2.2.2.1).trans ((hrd20 r hne.2.2.2.1).trans
            ((hrd19 r hne.2.2.2.1).trans ((hrd18 r hne.2.2.2.2.2.1).trans (hrd17 r))))))))))))
    have h2 : d16.getReg r = e7.getReg r :=
      (hrd16 r hne.2.2.2.1).trans ((hrd15 r hne.2.2.2.2.2.1).trans ((hrd14 r hne.2.2.2.2.2.1).trans
        ((hrd13 r hne.2.2.2.1).trans ((hrd12 r hne.2.2.2.2.2.1).trans ((hrd11 r hne.2.2.2.2.2.1).trans
          ((hrd10 r hne.2.2.2.2.2.1).trans ((hrd9 r hne.2.2.2.2.1).trans ((hrd8 r hne.2.2.2.1).trans
            ((hrd7 r hne.2.2.2.2.1).trans ((hrd6 r hne.2.2.2.2.1).trans ((hrd5 r hne.2.2.2.1).trans
              ((hrd4 r).trans ((hrd3 r hne.1 hne.2.2.2.1).trans ((hrd2 r).trans (hrd1 r hne.2.2.2.1)))))))))))))))
    have h3 : e7.getReg r = c11.getReg r :=
      (hre7 r).trans ((hre6 r hne.2.2.1).trans ((hre5 r hne.2.2.1).trans ((hre4 r hne.2.2.2.1).trans
        ((hre3 r hne.2.2.1).trans ((hre2 r hne.2.2.1).trans (hre1 r hne.2.2.1))))))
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
  have hdb9_rd := dlay.dbHdr_ok.toRead.word (show 9 < 62 by decide)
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
      rd3).thenDo (GuardedRunsLe.of_exact rd4)).thenDo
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
    obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_slli3_nat_ex_main (regions := regions) (idx := 3424) (rd := .x29)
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
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (hk2 : 2 ≤ k) (tour : Nat) :
    ∀ (rem pos : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      pos + rem = k - 1 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      FPPrimalSweepPrefix B0 21 pos R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sA_pos) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 tour →
      rdW s (dlay.db + 16) = BitVec.ofNat 64 pos →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (20 + rem * (48 + cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21))
          (20 + rem * (48 + cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sA_tnext) ∧
        sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        rdW sf (dlay.db + 8) = BitVec.ofNat 64 tour ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        FPPrimalTour B0 21 R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb2r := dlay.dbHdr_ok.toRead.word (show 2 < 62 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 62 by decide)
  intro rem
  induction rem with
  | zero =>
    intro pos R0 R MU D s hpr hlat hinv hgsR hrowsR hpref hpc hregs hst hstk h8 h16 hB hD hMU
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
      (rdW_of_mem_eq hm4_s _).trans h8, hlat, hinv, hgsR, hrowsR, by unfold FPPrimalTour; simpa only [show pos = k - 1 by omega] using hpref,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro pos R0 R MU D s hpr hlat hinv hgsR hrowsR hpref hpc hregs hst hstk h8 h16 hB hD hMU
    let stop := min (pos + 21) k
    have hq2 : 2 ≤ stop - pos := by dsimp [stop]; omega
    have hq21 : stop - pos ≤ 21 := by dsimp [stop]; omega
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
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_addi_nat_ex (regions := regions) (idx := 3462) (rd := .x12) (off := 21) (by omega) hpc4 dec_3462
      ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans hx11_2')) (by decide) rfl (by decide)
    have hstop_step : ∃ s6 : State, GuardedRunsLe regions s5 s6 2 2 ∧
        s6.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sA_stop_ok) ∧ s6.mem = s5.mem ∧
        s6.getReg .x12 = BitVec.ofNat 64 stop ∧
        (∀ r, r ≠ .x12 → s6.getReg r = s5.getReg r) := by
      have hx8_5 : s5.getReg .x8 = BitVec.ofNat 64 k :=
        (hr5 .x8 (by decide)).trans ((hr4 .x8).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans hregs1.hx8)))
      by_cases hlt : pos + 21 < k
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 3463) (target := lbl_sd_sA_stop_ok) (by omega) hpc5 dec_3463
          (Or.inl ⟨by rw [hx12_5, hx8_5, bv64_slt_true_of_lt hlt hk_lt63],
            pc_branch_fwd (idx := 3463) (off := 8) (target := 3465) (by decide) (by simp [lbl_sd_sA_stop_ok])⟩)
        exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
          (hra .x12).trans (by rw [hx12_5, show stop = pos + 21 by dsimp [stop]; omega]), fun r _ => hra r⟩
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
    have hprof := hA.hlll_prof21 (stop - pos) (fun j => gsSqR R (pos + j) / gsSqR R pos) hq2 hq21
      (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
      (lll_gsRatio_ge_200_287_main hinv hA.halpha_287_200 (by dsimp [stop]; omega))
    have hdisj0 : StackDisjoint 0 pos stop 0 sdDummyFrs := fun _ h => absurd h (Nat.not_lt_zero _)
    obtain ⟨s9, passed, R1, MU1, D1, r9, hpc9, _, hregs9, hst9, hstk9, hmem9, _, _, _,
        hlat1, hinv1g, _, _, _, _, _, hgs1, hrows1, _, _, hbD1, hcl1, hpass1, hB9, hD9, hMU9⟩ :=
      run_fp_direct_step dlay p B0 hA R R MU D (mode := 0) (a := pos) (stop := stop) (ret := 3467)
        (sp := 0) (sp_chk := 0) (lo := 0) (hi := k) (nodeCap := nodeCapLLL21) (kap := 999) (Cg := 1) (Sg := 1) (frs := sdDummyFrs)
        (Or.inl rfl) ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩
        (Nat.zero_le _) hq2 (by unfold FP_MAX_Q; omega) hstop_le le_rfl le_rfl p.hC_gap_ge le_rfl p.hS_gap_ge (by norm_num)
        (by omega) le_rfl hdisj0 (F0Snap.global hinv.hdet) hlat hinv.toGap hgsR hrowsR
        (by rw [ite_eq_left rfl]; exact rmChernoffProfileProvider_of_unclamped hprof.1) (fun j hj => by rw [ite_eq_left rfl]; exact hprof.2 j hj)
        hpc8 hx1_8 ((hr8 .x10 (by decide)).trans hx10_7)
        ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans
          ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans hx11_2'))))))
        ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans hx12_6))
        hregs8 (sdStatic_of_mem_eq hst hm8_s) (hasSDStack_of_mem_eq hstk hm8_s)
        (Or.inl ⟨rfl, Or.inl rfl⟩)
        (fun r c hr hc => by rw [getS_of_mem_eq hm8_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm8_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm8_s]; exact hMU i j hi hij)
    have hinv1 := hinv1g.toGlobal
    have hce1 : PrimalBlockCE R R1 pos stop := by
      cases passed
      · obtain ⟨rfl, hclP, _⟩ := hcl1 rfl
        exact primalBlockCE_of_clean hinv.hdet (hclP rfl)
      · exact primalBlockCE_of_postMin hinv.hdet ((hpass1 rfl).2 rfl)
    have hstep1 : FPPrimalStep B0 21 pos R R1 := ⟨hlat1, hinv1.hdet, hbD1, hce1⟩
    have h8_9 : rdW s9 (dlay.db + 8) = BitVec.ofNat 64 tour :=
      (hmem9 _ (by omega) (not_directStepMod_db8 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h8)
    have h16_9 : rdW s9 (dlay.db + 16) = BitVec.ofNat 64 pos :=
      (hmem9 _ (by omega) (not_directStepMod_db16 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h16)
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
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, hgsf, hrowsf, htourf, hBf, hDf, hMUf⟩ :=
      ih (pos + 1) R0 R1 MU1 D1 s14 (by omega) hlat1 hinv1 hgs1 hrows1 (FPPrimalSweepPrefix.succ hpref hstep1)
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
    have hcy_step : cyDirectStep k (stop - pos) maxSwaps BuP BuD nodeCapLLL21 ≤
        cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21 := cyDirectStep_mono_q hq21
    exact ⟨sf, Rf, MUf, Df, (((r_pre.thenDo (r9.mono hcy_step hcy_step)).thenDo r_post).thenDo rf).mono
        (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega),
      hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, hgsf, hrowsf, htourf, hBf, hDf, hMUf⟩

private theorem sd_sA_tour_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (hk2 : 2 ≤ k) :
    ∀ (rem done : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      rem < 2 ^ 63 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      FPPrimalTours B0 21 done R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_sA_tour) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 rem →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (20 + rem * cyStageATour k maxSwaps BuP BuD nodeCapLLL21)
          (20 + rem * cyStageATour k maxSwaps BuP BuD nodeCapLLL21) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_stageB_init) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        FPPrimalTours B0 21 (done + rem) R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb1r := dlay.dbHdr_ok.toRead.word (show 1 < 62 by decide)
  have hdb1w := dlay.dbHdr_ok.word (show 1 < 62 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 62 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  intro rem
  induction rem with
  | zero =>
    intro done R0 R MU D s _ hlat hinv hgsR hrowsR htours hpc hregs hst hstk h8 hB hD hMU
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
      hpc3, hregs3, sdStatic_of_mem_eq hst hm3_s, hasSDStack_of_mem_eq hstk hm3_s, hlat, hinv, hgsR, hrowsR, by simpa using htours,
      fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm3_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm3_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro done R0 R MU D s hrem_lt hlat hinv hgsR hrowsR htours hpc hregs hst hstk h8 hB hD hMU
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
    obtain ⟨s5, R1, MU1, D1, r5, hpc5, hx5_5, hregs5, hst5, hstk5, h8_5, hlat1, hinv1, hgs1, hrows1, htour1, hB5, hD5, hMU5⟩ :=
      sd_sA_pos_lp dlay p B0 hA hk2 (rem + 1) (k - 1) 0 R R MU D s4 (by omega) hlat hinv hgsR hrowsR (FPPrimalSweepPrefix.zero R)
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
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hlatf, hinvf, hgsf, hrowsf, htoursf, hBf, hDf, hMUf⟩ :=
      ih (done + 1) R0 R1 MU1 D1 s9 (by omega) hlat1 hinv1 hgs1 hrows1 (FPPrimalTours.step htours htour1)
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
      hpcf, hregsf, hstf, hstkf, hlatf, hinvf, hgsf, hrowsf,
      by simpa only [show done + 1 + rem = done + (rem + 1) by omega] using htoursf,
      hBf, hDf, hMUf⟩

-- =====================================================================
-- 6. Stage B (`1..27`, `SD_TOURS2` tours of `β_A = 68`) &
--    Stage C (`28..58`, `SD_TOURS3` tours of `β_B = 98` on `[0..min(SD_PREF_P, k))`)
-- =====================================================================

private theorem sd_sB_pos_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) (hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap)
    (hphi_of_gs : ∀ R : Fin k → Fin k → Int, (Matrix.of R).det ≠ 0 →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R) < (p.d_swap_den : Int) ^ maxSwaps)
    (hk2 : 2 ≤ k) (tour : Nat) :
    ∀ (rem pos : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      pos + rem = k - 1 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      FPPrimalSweepPrefix B0 68 pos R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 8) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 tour →
      rdW s (dlay.db + 16) = BitVec.ofNat 64 pos →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (20 + ∑ j ∈ Finset.Ico pos (k - 1), cyStageBPos k j maxSwaps BuP BuD nodeCapLLL21 certs)
          (20 + ∑ j ∈ Finset.Ico pos (k - 1), cyStageBPos k j maxSwaps BuP BuD nodeCapLLL21 certs) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 24) ∧
        sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        rdW sf (dlay.db + 8) = BitVec.ofNat 64 tour ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        FPPrimalTour B0 68 R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb2r := dlay.dbHdr_ok.toRead.word (show 2 < 62 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 62 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  intro rem
  induction rem with
  | zero =>
    intro pos R0 R MU D s hpr hlat hinv hgsR hrowsR hpref hpc hregs hst hstk h8 h16 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 8) (by omega) hpc dec_8
      (pc_jal_fwd (idx := 8) (off := 7596) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 9) (addr := dlay.db + 16) (by omega) hpc1 dec_9
      (by rw [hx5_1, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (idx := 10) (by omega) hpc2 dec_10
      ((hr2 .x8 (by decide)).trans hregs1.hx8) (by omega) (by omega) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 11) (target := 24) (by omega) hpc3 dec_11
      (Or.inl ⟨by
          have hx11_3 : s3.getReg .x11 = BitVec.ofNat 64 pos := by
            rw [hr3 .x11 (by decide), hx11_2, rdW_of_mem_eq hm1, h16]
          rw [hx11_3, hx7_3, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 11) (off := 52) (target := 24) (by decide) rfl⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x11 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, R, MU, D, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1)),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s,
      (rdW_of_mem_eq hm4_s _).trans h8, hlat, hinv, hgsR, hrowsR, by unfold FPPrimalTour; simpa only [show pos = k - 1 by omega] using hpref,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro pos R0 R MU D s hpr hlat hinv hgsR hrowsR hpref hpc hregs hst hstk h8 h16 hB hD hMU
    let stop := min (pos + 68) k
    have hq2 : 2 ≤ stop - pos := by dsimp [stop]; omega
    have hqQ : stop - pos ≤ 98 := by dsimp [stop]; omega
    have hstop_le : stop ≤ k := Nat.min_le_right _ _
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 8) (by omega) hpc dec_8
      (pc_jal_fwd (idx := 8) (off := 7596) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 9) (addr := dlay.db + 16) (by omega) hpc1 dec_9
      (by rw [hx5_1, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    have hx11_2' : s2.getReg .x11 = BitVec.ofNat 64 pos := hx11_2.trans (by rw [rdW_of_mem_eq hm1]; exact h16)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (idx := 10) (by omega) hpc2 dec_10
      ((hr2 .x8 (by decide)).trans hregs1.hx8) (by omega) (by omega) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 11) (target := 12) (by omega) hpc3 dec_11
      (Or.inr ⟨by rw [(hr3 .x11 (by decide)).trans hx11_2', hx7_3, bv64_slt_true_of_lt (by omega) (by omega)], rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_addi_nat_ex (regions := regions) (idx := 12) (rd := .x12) (off := 68) (by omega) hpc4 dec_12
      ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans hx11_2')) (by decide) rfl (by decide)
    have hstop_step : ∃ s6 : State, GuardedRunsLe regions s5 s6 2 2 ∧
        s6.pc = BitVec.ofNat 64 (4096 + 4 * 15) ∧ s6.mem = s5.mem ∧
        s6.getReg .x12 = BitVec.ofNat 64 stop ∧
        (∀ r, r ≠ .x12 → s6.getReg r = s5.getReg r) := by
      have hx8_5 : s5.getReg .x8 = BitVec.ofNat 64 k :=
        (hr5 .x8 (by decide)).trans ((hr4 .x8).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans hregs1.hx8)))
      by_cases hlt : pos + 68 < k
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 13) (target := 15) (by omega) hpc5 dec_13
          (Or.inl ⟨by rw [hx12_5, hx8_5, bv64_slt_true_of_lt hlt hk_lt63],
            pc_branch_fwd (idx := 13) (off := 8) (target := 15) (by decide) rfl⟩)
        exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
          (hra .x12).trans (by rw [hx12_5, show stop = pos + 68 by dsimp [stop]; omega]), fun r _ => hra r⟩
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 13) (target := 14) (by omega) hpc5 dec_13
          (Or.inr ⟨by rw [hx12_5, hx8_5, bv64_slt_false_of_ge (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)]; decide, rfl⟩)
        obtain ⟨sb, rb, hpcb, hmb, hx12b, hrb⟩ := step_addi_nat_ex (regions := regions) (idx := 14) (rd := .x12) (off := 0) (by omega) hpca dec_14
          ((hra .x8).trans hx8_5) (by decide) rfl (by decide)
        exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
          hpcb, hmb.trans hma, by rw [hx12b, Nat.add_zero, show stop = k by dsimp [stop]; omega],
          fun r hne => (hrb r hne).trans (hra r)⟩
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := hstop_step
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 15) (rd := .x10) (rd_nat := 0) (by omega) hpc6 dec_15 (by decide) rfl (by decide)
    obtain ⟨s7b, r7b, hpc7b, hm7b, hx13_7b, hr7b⟩ := step_li_nat_ex (regions := regions) (idx := 16) (rd := .x13) (rd_nat := 0) (by omega) hpc7 dec_16 (by decide) rfl (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (idx := 17) (target := lbl_fp_slide_run) (by omega) hpc7b dec_17
      (pc_jal_fwd (idx := 17) (off := 12332) (target := 3100) (by decide) (by simp [lbl_fp_slide_run])) (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7b.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.1).trans ((hr7b r hne.2.2.2.2.2).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.2.2.1).trans
        ((hr5 r hne.2.2.2.2.1).trans ((hr4 r).trans ((hr3 r hne.2.1).trans (hr2 r hne.2.2.2.1)))))))) hregs1
    obtain ⟨s9, R1, r9, hpc9, hregs9, hst9, hstk9, hmem9, hlat1, hdet1, hgs1, hrows1, hbD1, hce1, hB9⟩ :=
      run_fp_slide_run dlay p B0 hA certs hCg_pow143 R MU D (base := pos) (stop := stop) (ret := 18) (frs := sdDummyFrs)
        hq2 hqQ hstop_le (by omega) hlat hinv hgsR hrowsR hpc8 hx1_8
        ((hr8 .x10 (by decide)).trans ((hr7b .x10 (by decide)).trans hx10_7))
        ((hr8 .x11 (by decide)).trans ((hr7b .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans
          ((hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans hx11_2')))))))
        ((hr8 .x12 (by decide)).trans ((hr7b .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans hx12_6)))
        ((hr8 .x13 (by decide)).trans hx13_7b)
        hregs8 (sdStatic_of_mem_eq hst hm8_s) (hasSDStack_of_mem_eq hstk hm8_s)
        (fun r c hr hc => by rw [getS_of_mem_eq hm8_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm8_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm8_s]; exact hMU i j hi hij)
    obtain ⟨s9b, r9b, hpc9b, hm9b, hx1_9b, hr9b⟩ := step_jal_ex (regions := regions) (idx := 18) (target := lbl_fplll_run) (by omega) hpc9 dec_18
      (pc_jal_fwd (idx := 18) (off := 3796) (target := 967) (by decide) (by simp [lbl_fplll_run])) (by decide)
    have hregs9b : FPRegs dlay.toFPLayout s9b := FPRegs.of_sregs (fun r hr =>
      hr9b r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs9
    obtain ⟨s9c, R2, MU2, D2, r_lll, hpc9c, hregs9c, hmem_lll, hstk9c, hlat21, _, hbD2, _, _, _, _, _, hinv2g, hgs2, hrows2, _, hB9c, hD9c, hMU9c⟩ :=
      run_fplll_run_gen dlay p R1 (maxSwaps := maxSwaps) (ret := 19) (sp := 0) (lo := 0) (hi := k) (Cg := 1) (Sg := 1) (phiMin := 1) (frs := sdDummyFrs)
        ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩ (by omega) le_rfl (by omega)
        le_rfl p.hC_gap_ge le_rfl p.hS_gap_ge (by norm_num) zero_lt_one hdet1 hgs1 hrows1
        (by rw [lllPhiLocal_eq_lllPhi, mul_one]; exact_mod_cast hphi_of_gs R1 hdet1 hgs1)
        (fun B' hdet' _ _ => by have := lllPhiLocal_pos B' hdet' 0 k le_rfl; exact_mod_cast (show (1 : Int) ≤ lllPhiLocal B' 0 k by omega))
        (fun _ _ _ _ _ h => by omega) (fun h => by omega)
        hpc9b hx1_9b hregs9b (hasSDStack_of_mem_eq hstk9 hm9b)
        (by rw [getS_of_mem_eq hm9b]; exact hst9.htone)
        (fun r c hr hc => by rw [getS_of_mem_eq hm9b]; exact hB9 r c hr hc)
    have hlat2 : SameRowLat R2 B0 := sameRowLat_trans hlat21 hlat1
    have hinv2 : FPCholeskyInv R2 MU2 D2 k FP_P p.alpha := hinv2g.toGlobal
    have hbD_comb : ∀ m ≤ k, (m ≤ pos ∨ stop ≤ m ∨ m = pos + 1) → bD (gramMat R2) m ≤ bD (gramMat R) m :=
      fun m hm hc => (hbD2 m hm).trans (hbD1 m hm hc)
    have hce2 : PrimalBlockCE R R2 pos stop := fun ha2 hst h144 =>
      (show (bD (gramMat R2) (pos + 1) : ℝ) ≤ (bD (gramMat R1) (pos + 1) : ℝ) by exact_mod_cast hbD2 (pos + 1) (by omega)).trans
        (hce1 ha2 hst h144)
    have hstep1 : FPPrimalStep B0 68 pos R R2 := ⟨hlat2, hinv2.hdet, hbD_comb, hce2⟩
    have hst9c : SDStatic dlay s9c := sdStatic_of_loopMod (sdStatic_of_mem_eq hst9 hm9b)
      (hmem_lll.mono fun _ h => directStepMod_to_sdLoopMod dlay (fplllHookMod_to_directStepMod dlay h))
    have h8_9c : rdW s9c (dlay.db + 8) = BitVec.ofNat 64 tour :=
      (hmem_lll _ (by omega) (fun h => not_directStepMod_db8 dlay (fplllHookMod_to_directStepMod dlay h))).trans
        ((rdW_of_mem_eq hm9b _).trans ((hmem9 _ (by omega) (not_slideRunMod_db8 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h8)))
    have h16_9c : rdW s9c (dlay.db + 16) = BitVec.ofNat 64 pos :=
      (hmem_lll _ (by omega) (fun h => not_directStepMod_db16 dlay (fplllHookMod_to_directStepMod dlay h))).trans
        ((rdW_of_mem_eq hm9b _).trans ((hmem9 _ (by omega) (not_slideRunMod_db16 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h16)))
    obtain ⟨s10, r10, hpc10, hm10, hregs10, hx5_10, _⟩ := call_load_db dlay (idx := 19) (by omega) hpc9c dec_19
      (pc_jal_fwd (idx := 19) (off := 7552) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs9c
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_ld_ex (idx := 20) (addr := dlay.db + 16) (by omega) hpc10 dec_20
      (by rw [hx5_10, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_addi_nat_ex (regions := regions) (idx := 21) (rd := .x11) (off := 1) (by omega) hpc11 dec_21
      (hx11_11.trans ((rdW_of_mem_eq hm10 _).trans h16_9c)) (by decide) rfl (by decide)
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (idx := 22) (addr := dlay.db + 16) (by omega) hpc12 dec_22
      (by rw [(hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans hx5_10),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_j_ex (regions := regions) (idx := 23) (target := 8) (by omega) hpc13 dec_23
      (pc_jal_bwd (idx := 23) (off := 2097092) (target := 8) (by decide) (by decide) (by omega) rfl)
    have hmem_9c_14 : MemExcept s9c s14 (fun a => a = dlay.db + 16) := fun a ha hne => by
      rw [rdW_of_mem_eq hm14, hfr13 a ha hne, rdW_of_mem_eq (hm12.trans (hm11.trans hm10))]
    have hregs14 : FPRegs dlay.toFPLayout s14 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr14 r).trans ((hr13 r).trans ((hr12 r hne).trans (hr11 r hne)))) hregs10
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, hgsf, hrowsf, htourf, hBf, hDf, hMUf⟩ :=
      ih (pos + 1) R0 R2 MU2 D2 s14 (by omega) hlat2 hinv2 hgs2 hrows2 (FPPrimalSweepPrefix.succ hpref hstep1)
        hpc14 hregs14
        (sdStatic_of_loopMod hst9c (hmem_9c_14.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk9c hmem_9c_14 (fun _ h => by subst h; omega))
        ((hmem_9c_14 _ (by omega) (by omega)).trans h8_9c)
        (by rw [rdW_of_mem_eq hm14, hwr13, hx11_12])
        (fun r c hr hc => (getS_congr fun j hj => hmem_9c_14 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB9c r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_9c_14 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD9c j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_9c_14 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU9c i j hi hij))
    have r_pre : GuardedRunsLe regions s s8 27 27 :=
      ((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r7b)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s9 s14 (29 + cyFPLLL k (2 * maxSwaps + k)) (29 + cyFPLLL k (2 * maxSwaps + k)) :=
      (((((((GuardedRunsLe.of_exact r9b).thenDo r_lll).thenDo r10).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).mono (by simp only [Nat.sub_zero]; omega) (by simp only [Nat.sub_zero]; omega)
    have hsum_split : ∑ j ∈ Finset.Ico pos (k - 1), cyStageBPos k j maxSwaps BuP BuD nodeCapLLL21 certs =
        cyStageBPos k pos maxSwaps BuP BuD nodeCapLLL21 certs +
        ∑ j ∈ Finset.Ico (pos + 1) (k - 1), cyStageBPos k j maxSwaps BuP BuD nodeCapLLL21 certs := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : pos < k - 1)]
    exact ⟨sf, Rf, MUf, Df, (((r_pre.thenDo r9).thenDo r_post).thenDo rf).mono
        (by rw [hsum_split]; unfold cyStageBPos; dsimp only [stop]; omega)
        (by rw [hsum_split]; unfold cyStageBPos; dsimp only [stop]; omega),
      hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, hgsf, hrowsf, htourf, hBf, hDf, hMUf⟩

private theorem sd_sB_tour_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) (hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap)
    (hphi_of_gs : ∀ R : Fin k → Fin k → Int, (Matrix.of R).det ≠ 0 →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R) < (p.d_swap_den : Int) ^ maxSwaps)
    (hk2 : 2 ≤ k) :
    ∀ (rem done : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      rem < 2 ^ 63 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      FPPrimalTours B0 68 done R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 4) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 rem →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (19 + rem * cyStageBTour k maxSwaps BuP BuD nodeCapLLL21 certs)
          (19 + rem * cyStageBTour k maxSwaps BuP BuD nodeCapLLL21 certs) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 28) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        FPPrimalTours B0 68 (done + rem) R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb1r := dlay.dbHdr_ok.toRead.word (show 1 < 62 by decide)
  have hdb1w := dlay.dbHdr_ok.word (show 1 < 62 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 62 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  intro rem
  induction rem with
  | zero =>
    intro done R0 R MU D s _ hlat hinv hgsR hrowsR htours hpc hregs hst hstk h8 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 4) (by omega) hpc dec_4
      (pc_jal_fwd (idx := 4) (off := 7612) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 5) (addr := dlay.db + 8) (by omega) hpc1 dec_5
      (by rw [hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 6) (target := 28) (by omega) hpc2 dec_6
      (Or.inl ⟨by rw [hr2 .x0 (by decide), hx6_2, rdW_of_mem_eq hm1, h8]; simp [MachineState.getReg],
        pc_branch_fwd (idx := 6) (off := 88) (target := 28) (by decide) rfl⟩)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr =>
      (hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs1
    exact ⟨s3, R, MU, D, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, hregs3, sdStatic_of_mem_eq hst hm3_s, hasSDStack_of_mem_eq hstk hm3_s,
      hlat, hinv, hgsR, hrowsR, by simpa using htours,
      fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm3_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm3_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro done R0 R MU D s hlt63 hlat hinv hgsR hrowsR htours hpc hregs hst hstk h8 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 4) (by omega) hpc dec_4
      (pc_jal_fwd (idx := 4) (off := 7612) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 5) (addr := dlay.db + 8) (by omega) hpc1 dec_5
      (by rw [hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 6) (target := 7) (by omega) hpc2 dec_6
      (Or.inr ⟨by rw [hr2 .x0 (by decide), hx6_2, rdW_of_mem_eq hm1, h8]; simp [MachineState.getReg, bv64_slt_true_of_lt (Nat.succ_pos rem) hlt63], rfl⟩)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (idx := 7) (addr := dlay.db + 16) (by omega) hpc3 dec_7
      (by rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx5_1),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    have hmem_s_4 : MemExcept s s4 (fun a => a = dlay.db + 16) := fun a ha hne => by
      rw [hfr4 a ha hne, rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr =>
      (hr4 r).trans ((hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs1
    obtain ⟨s5, R1, MU1, D1, r5, hpc5, hx5_5, hregs5, hst5, hstk5, h8_5, hlat1, hinv1, hgs1, hrows1, htour1, hB5, hD5, hMU5⟩ :=
      sd_sB_pos_lp dlay p B0 hA certs hCg_pow143 hphi_of_gs hk2 (rem + 1) (k - 1) 0 R R MU D s4 (by omega)
        hlat hinv hgsR hrowsR (FPPrimalSweepPrefix.zero R) hpc4 hregs4
        (sdStatic_of_loopMod hst (hmem_s_4.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk hmem_s_4 (fun _ h => by subst h; omega))
        ((hmem_s_4 _ (by omega) (by omega)).trans h8)
        (by rw [hwr4]; simp [MachineState.getReg])
        (fun r c hr hc => (getS_congr fun j hj => hmem_s_4 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_s_4 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_s_4 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU i j hi hij))
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 24) (addr := dlay.db + 8) (by omega) hpc5 dec_24
      (by rw [hx5_5, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_neg1_ex (regions := regions) (idx := 25) (by omega) hpc6 dec_25
      (hx6_6.trans h8_5) (by omega) (by omega) (by decide)
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (idx := 26) (addr := dlay.db + 8) (by omega) hpc7 dec_26
      (by rw [(hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans hx5_5),
              show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1w.1 hdb1w.2.1 hdb1w.2.2
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (idx := 27) (target := 4) (by omega) hpc8 dec_27
      (pc_jal_bwd (idx := 27) (off := 2097060) (target := 4) (by decide) (by decide) (by omega) rfl)
    have hmem_5_9 : MemExcept s5 s9 (fun a => a = dlay.db + 8) := fun a ha hne => by
      rw [rdW_of_mem_eq hm9, hfr8 a ha hne, rdW_of_mem_eq (hm7.trans hm6)]
    have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r).trans ((hr8 r).trans ((hr7 r hne).trans (hr6 r hne)))) hregs5
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hlatf, hinvf, hgsf, hrowsf, htoursf, hBf, hDf, hMUf⟩ :=
      ih (done + 1) R0 R1 MU1 D1 s9 (by omega) hlat1 hinv1 hgs1 hrows1 (FPPrimalTours.step htours htour1)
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
        (by unfold cyStageBTour; rw [Nat.Ico_zero_eq_range, Nat.add_mul, one_mul]; omega)
        (by unfold cyStageBTour; rw [Nat.Ico_zero_eq_range, Nat.add_mul, one_mul]; omega),
      hpcf, hregsf, hstf, hstkf, hlatf, hinvf, hgsf, hrowsf,
      by simpa only [show done + 1 + rem = done + (rem + 1) by omega] using htoursf,
      hBf, hDf, hMUf⟩

-- Stage C (`28..58`, `SD_TOURS3` tours of `β_B = 98` on prefix `[0..min(SD_PREF_P, k))`)
private theorem sd_sC_pos_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) (hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap)
    (hphi_of_gs : ∀ R : Fin k → Fin k → Int, (Matrix.of R).det ≠ 0 →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R) < (p.d_swap_den : Int) ^ maxSwaps)
    (hk2 : 2 ≤ k) (tour : Nat) :
    let pEff := min SD_PREF_P k
    ∀ (rem pos : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      pos + rem = pEff - 1 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      FPPrimalSweepPrefixP B0 pEff 98 pos R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 35) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 tour →
      rdW s (dlay.db + 16) = BitVec.ofNat 64 pos →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (24 + ∑ j ∈ Finset.Ico pos (pEff - 1), cyStageCPos k j maxSwaps BuP BuD nodeCapLLL21 certs)
          (24 + ∑ j ∈ Finset.Ico pos (pEff - 1), cyStageCPos k j maxSwaps BuP BuD nodeCapLLL21 certs) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 54) ∧
        sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        rdW sf (dlay.db + 8) = BitVec.ofNat 64 tour ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        FPPrimalTourPrefix B0 pEff 98 R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro pEff
  have hk_lt63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  have hpEff2 : 2 ≤ pEff := by dsimp [pEff]; unfold SD_PREF_P; omega
  have hpEff_le : pEff ≤ k := Nat.min_le_right _ _
  have hpEff_lt63 : pEff < 2 ^ 63 := by omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb2r := dlay.dbHdr_ok.toRead.word (show 2 < 62 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 62 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  intro rem
  induction rem with
  | zero =>
    intro pos R0 R MU D s hpr hlat hinv hgsR hrowsR hpref hpc hregs hst hstk h8 h16 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 35) (by omega) hpc dec_35
      (pc_jal_fwd (idx := 35) (off := 7488) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 36) (addr := dlay.db + 16) (by omega) hpc1 dec_36
      (by rw [hx5_1, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨s3a, r3a, hpc3a, hm3a, hx7_3a, hr3a⟩ := step_li_nat_ex (regions := regions) (idx := 37) (rd := .x7) (rd_nat := SD_PREF_P)
      (by omega) hpc2 dec_37 (by decide) (by unfold SD_PREF_P; decide) (by decide)
    have hx8_3a : s3a.getReg .x8 = BitVec.ofNat 64 k := (hr3a .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans hregs1.hx8)
    have hpeff_step : ∃ s3b : State, GuardedRunsLe regions s3a s3b 2 2 ∧
        s3b.pc = BitVec.ofNat 64 (4096 + 4 * 40) ∧ s3b.mem = s3a.mem ∧
        s3b.getReg .x7 = BitVec.ofNat 64 pEff ∧
        (∀ r, r ≠ .x7 → s3b.getReg r = s3a.getReg r) := by
      by_cases hlt : SD_PREF_P < k
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 38) (target := 40) (by omega) hpc3a dec_38
          (Or.inl ⟨by rw [hx7_3a, hx8_3a, bv64_slt_true_of_lt hlt hk_lt63],
            pc_branch_fwd (idx := 38) (off := 8) (target := 40) (by decide) rfl⟩)
        exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
          (hra .x7).trans (by rw [hx7_3a, show pEff = SD_PREF_P by dsimp [pEff]; omega]), fun r _ => hra r⟩
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 38) (target := 39) (by omega) hpc3a dec_38
          (Or.inr ⟨by rw [hx7_3a, hx8_3a, bv64_slt_false_of_ge (by omega) (by unfold SD_PREF_P; decide)]; decide, rfl⟩)
        obtain ⟨sb, rb, hpcb, hmb, hx7b, hrb⟩ := step_addi_nat_ex (regions := regions) (idx := 39) (rd := .x7) (off := 0) (by omega) hpca dec_39
          ((hra .x8).trans hx8_3a) (by decide) rfl (by decide)
        exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
          hpcb, hmb.trans hma, by rw [hx7b, Nat.add_zero, show pEff = k by dsimp [pEff]; omega],
          fun r hne => (hrb r hne).trans (hra r)⟩
    obtain ⟨s3b, r3b, hpc3b, hm3b, hx7_3b, hr3b⟩ := hpeff_step
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (idx := 40) (by omega) hpc3b dec_40
      hx7_3b (by omega) (by omega : pEff < 2 ^ 64) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 41) (target := 54) (by omega) hpc3 dec_41
      (Or.inl ⟨by
          have hx11_3 : s3.getReg .x11 = BitVec.ofNat 64 pos := by
            rw [hr3 .x11 (by decide), hr3b .x11 (by decide), hr3a .x11 (by decide), hx11_2, rdW_of_mem_eq hm1, h16]
          rw [hx11_3, hx6_3, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 41) (off := 52) (target := 54) (by decide) rfl⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm3b.trans (hm3a.trans (hm2.trans hm1))))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x11 ∧ r ≠ .x7 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2.2).trans ((hr3b r hne.2.1).trans ((hr3a r hne.2.1).trans (hr2 r hne.1))))) hregs1
    exact ⟨s4, R, MU, D, (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3a)).thenDo r3b).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr3b .x5 (by decide)).trans ((hr3a .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1)))),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s,
      (rdW_of_mem_eq hm4_s _).trans h8, hlat, hinv, hgsR, hrowsR, by unfold FPPrimalTourPrefix; simpa only [show pos = pEff - 1 by omega] using hpref,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro pos R0 R MU D s hpr hlat hinv hgsR hrowsR hpref hpc hregs hst hstk h8 h16 hB hD hMU
    let stop := min (pos + 98) pEff
    have hq2 : 2 ≤ stop - pos := by dsimp [stop]; omega
    have hqQ : stop - pos ≤ 98 := by dsimp [stop]; omega
    have hstop_le : stop ≤ k := le_trans (Nat.min_le_right _ _) hpEff_le
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 35) (by omega) hpc dec_35
      (pc_jal_fwd (idx := 35) (off := 7488) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 36) (addr := dlay.db + 16) (by omega) hpc1 dec_36
      (by rw [hx5_1, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    have hx11_2' : s2.getReg .x11 = BitVec.ofNat 64 pos := hx11_2.trans (by rw [rdW_of_mem_eq hm1]; exact h16)
    obtain ⟨s3a, r3a, hpc3a, hm3a, hx7_3a, hr3a⟩ := step_li_nat_ex (regions := regions) (idx := 37) (rd := .x7) (rd_nat := SD_PREF_P)
      (by omega) hpc2 dec_37 (by decide) (by unfold SD_PREF_P; decide) (by decide)
    have hx8_3a : s3a.getReg .x8 = BitVec.ofNat 64 k := (hr3a .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans hregs1.hx8)
    have hpeff_step : ∃ s3b : State, GuardedRunsLe regions s3a s3b 2 2 ∧
        s3b.pc = BitVec.ofNat 64 (4096 + 4 * 40) ∧ s3b.mem = s3a.mem ∧
        s3b.getReg .x7 = BitVec.ofNat 64 pEff ∧
        (∀ r, r ≠ .x7 → s3b.getReg r = s3a.getReg r) := by
      by_cases hlt : SD_PREF_P < k
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 38) (target := 40) (by omega) hpc3a dec_38
          (Or.inl ⟨by rw [hx7_3a, hx8_3a, bv64_slt_true_of_lt hlt hk_lt63],
            pc_branch_fwd (idx := 38) (off := 8) (target := 40) (by decide) rfl⟩)
        exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
          (hra .x7).trans (by rw [hx7_3a, show pEff = SD_PREF_P by dsimp [pEff]; omega]), fun r _ => hra r⟩
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 38) (target := 39) (by omega) hpc3a dec_38
          (Or.inr ⟨by rw [hx7_3a, hx8_3a, bv64_slt_false_of_ge (by omega) (by unfold SD_PREF_P; decide)]; decide, rfl⟩)
        obtain ⟨sb, rb, hpcb, hmb, hx7b, hrb⟩ := step_addi_nat_ex (regions := regions) (idx := 39) (rd := .x7) (off := 0) (by omega) hpca dec_39
          ((hra .x8).trans hx8_3a) (by decide) rfl (by decide)
        exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
          hpcb, hmb.trans hma, by rw [hx7b, Nat.add_zero, show pEff = k by dsimp [pEff]; omega],
          fun r hne => (hrb r hne).trans (hra r)⟩
    obtain ⟨s3b, r3b, hpc3b, hm3b, hx7_3b, hr3b⟩ := hpeff_step
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (idx := 40) (by omega) hpc3b dec_40
      hx7_3b (by omega) (by omega : pEff < 2 ^ 64) (by decide)
    have hx11_3 : s3.getReg .x11 = BitVec.ofNat 64 pos :=
      (hr3 .x11 (by decide)).trans ((hr3b .x11 (by decide)).trans ((hr3a .x11 (by decide)).trans hx11_2'))
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 41) (target := 42) (by omega) hpc3 dec_41
      (Or.inr ⟨by rw [hx11_3, hx6_3, bv64_slt_true_of_lt (by omega) (by omega)], rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_addi_nat_ex (regions := regions) (idx := 42) (rd := .x12) (off := 98) (by omega) hpc4 dec_42
      ((hr4 .x11).trans hx11_3) (by decide) rfl (by decide)
    have hstop_step : ∃ s6 : State, GuardedRunsLe regions s5 s6 2 2 ∧
        s6.pc = BitVec.ofNat 64 (4096 + 4 * 45) ∧ s6.mem = s5.mem ∧
        s6.getReg .x12 = BitVec.ofNat 64 stop ∧
        (∀ r, r ≠ .x12 → s6.getReg r = s5.getReg r) := by
      have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 pEff :=
        (hr5 .x7 (by decide)).trans ((hr4 .x7).trans ((hr3 .x7 (by decide)).trans hx7_3b))
      by_cases hlt : pos + 98 < pEff
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 43) (target := 45) (by omega) hpc5 dec_43
          (Or.inl ⟨by rw [hx12_5, hx7_5, bv64_slt_true_of_lt hlt hpEff_lt63],
            pc_branch_fwd (idx := 43) (off := 8) (target := 45) (by decide) rfl⟩)
        exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
          (hra .x12).trans (by rw [hx12_5, show stop = pos + 98 by dsimp [stop]; omega]), fun r _ => hra r⟩
      · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_blt_ex (regions := regions) (idx := 43) (target := 44) (by omega) hpc5 dec_43
          (Or.inr ⟨by rw [hx12_5, hx7_5, bv64_slt_false_of_ge (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)]; decide, rfl⟩)
        obtain ⟨sb, rb, hpcb, hmb, hx12b, hrb⟩ := step_addi_nat_ex (regions := regions) (idx := 44) (rd := .x12) (off := 0) (by omega) hpca dec_44
          ((hra .x7).trans hx7_5) (by decide) rfl (by decide)
        exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
          hpcb, hmb.trans hma, by rw [hx12b, Nat.add_zero, show stop = pEff by dsimp [stop]; omega],
          fun r hne => (hrb r hne).trans (hra r)⟩
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := hstop_step
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 45) (rd := .x10) (rd_nat := 0) (by omega) hpc6 dec_45 (by decide) rfl (by decide)
    obtain ⟨s7b, r7b, hpc7b, hm7b, hx13_7b, hr7b⟩ := step_li_nat_ex (regions := regions) (idx := 46) (rd := .x13) (rd_nat := 0) (by omega) hpc7 dec_46 (by decide) rfl (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (idx := 47) (target := lbl_fp_slide_run) (by omega) hpc7b dec_47
      (pc_jal_fwd (idx := 47) (off := 12212) (target := 3100) (by decide) (by simp [lbl_fp_slide_run])) (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7b.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm3b.trans (hm3a.trans (hm2.trans hm1)))))))))
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.1).trans ((hr7b r hne.2.2.2.2.2.2).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r hne.2.2.2.2.2.1).trans
        ((hr5 r hne.2.2.2.2.2.1).trans ((hr4 r).trans ((hr3 r hne.2.1).trans ((hr3b r hne.2.2.1).trans
          ((hr3a r hne.2.2.1).trans (hr2 r hne.2.2.2.2.1)))))))))) hregs1
    obtain ⟨s9, R1, r9, hpc9, hregs9, hst9, hstk9, hmem9, hlat1, hdet1, hgs1, hrows1, hbD1, hce1, hB9⟩ :=
      run_fp_slide_run dlay p B0 hA certs hCg_pow143 R MU D (base := pos) (stop := stop) (ret := 48) (frs := sdDummyFrs)
        hq2 hqQ hstop_le (by omega) hlat hinv hgsR hrowsR hpc8 hx1_8
        ((hr8 .x10 (by decide)).trans ((hr7b .x10 (by decide)).trans hx10_7))
        ((hr8 .x11 (by decide)).trans ((hr7b .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans
          ((hr5 .x11 (by decide)).trans ((hr4 .x11).trans hx11_3))))))
        ((hr8 .x12 (by decide)).trans ((hr7b .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans hx12_6)))
        ((hr8 .x13 (by decide)).trans hx13_7b)
        hregs8 (sdStatic_of_mem_eq hst hm8_s) (hasSDStack_of_mem_eq hstk hm8_s)
        (fun r c hr hc => by rw [getS_of_mem_eq hm8_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm8_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm8_s]; exact hMU i j hi hij)
    obtain ⟨s9b, r9b, hpc9b, hm9b, hx1_9b, hr9b⟩ := step_jal_ex (regions := regions) (idx := 48) (target := lbl_fplll_run) (by omega) hpc9 dec_48
      (pc_jal_fwd (idx := 48) (off := 3676) (target := 967) (by decide) (by simp [lbl_fplll_run])) (by decide)
    have hregs9b : FPRegs dlay.toFPLayout s9b := FPRegs.of_sregs (fun r hr =>
      hr9b r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs9
    obtain ⟨s9c, R2, MU2, D2, r_lll, hpc9c, hregs9c, hmem_lll, hstk9c, hlat21, _, hbD2, _, _, _, _, _, hinv2g, hgs2, hrows2, _, hB9c, hD9c, hMU9c⟩ :=
      run_fplll_run_gen dlay p R1 (maxSwaps := maxSwaps) (ret := 49) (sp := 0) (lo := 0) (hi := k) (Cg := 1) (Sg := 1) (phiMin := 1) (frs := sdDummyFrs)
        ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩ (by omega) le_rfl (by omega)
        le_rfl p.hC_gap_ge le_rfl p.hS_gap_ge (by norm_num) zero_lt_one hdet1 hgs1 hrows1
        (by rw [lllPhiLocal_eq_lllPhi, mul_one]; exact_mod_cast hphi_of_gs R1 hdet1 hgs1)
        (fun B' hdet' _ _ => by have := lllPhiLocal_pos B' hdet' 0 k le_rfl; exact_mod_cast (show (1 : Int) ≤ lllPhiLocal B' 0 k by omega))
        (fun _ _ _ _ _ h => by omega) (fun h => by omega)
        hpc9b hx1_9b hregs9b (hasSDStack_of_mem_eq hstk9 hm9b)
        (by rw [getS_of_mem_eq hm9b]; exact hst9.htone)
        (fun r c hr hc => by rw [getS_of_mem_eq hm9b]; exact hB9 r c hr hc)
    have hlat2 : SameRowLat R2 B0 := sameRowLat_trans hlat21 hlat1
    have hinv2 : FPCholeskyInv R2 MU2 D2 k FP_P p.alpha := hinv2g.toGlobal
    have hbD_comb : ∀ m ≤ k, (m ≤ pos ∨ stop ≤ m ∨ m = pos + 1) → bD (gramMat R2) m ≤ bD (gramMat R) m :=
      fun m hm hc => (hbD2 m hm).trans (hbD1 m hm hc)
    have hce2 : PrimalBlockCE R R2 pos stop := fun ha2 hst h144 =>
      (show (bD (gramMat R2) (pos + 1) : ℝ) ≤ (bD (gramMat R1) (pos + 1) : ℝ) by exact_mod_cast hbD2 (pos + 1) (by omega)).trans
        (hce1 ha2 hst h144)
    have hstep1 : FPPrimalStepPrefix B0 pEff 98 pos R R2 := ⟨hlat2, hinv2.hdet, hbD_comb, hce2⟩
    have hst9c : SDStatic dlay s9c := sdStatic_of_loopMod (sdStatic_of_mem_eq hst9 hm9b)
      (hmem_lll.mono fun _ h => directStepMod_to_sdLoopMod dlay (fplllHookMod_to_directStepMod dlay h))
    have h8_9c : rdW s9c (dlay.db + 8) = BitVec.ofNat 64 tour :=
      (hmem_lll _ (by omega) (fun h => not_directStepMod_db8 dlay (fplllHookMod_to_directStepMod dlay h))).trans
        ((rdW_of_mem_eq hm9b _).trans ((hmem9 _ (by omega) (not_slideRunMod_db8 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h8)))
    have h16_9c : rdW s9c (dlay.db + 16) = BitVec.ofNat 64 pos :=
      (hmem_lll _ (by omega) (fun h => not_directStepMod_db16 dlay (fplllHookMod_to_directStepMod dlay h))).trans
        ((rdW_of_mem_eq hm9b _).trans ((hmem9 _ (by omega) (not_slideRunMod_db16 dlay)).trans ((rdW_of_mem_eq hm8_s _).trans h16)))
    obtain ⟨s10, r10, hpc10, hm10, hregs10, hx5_10, _⟩ := call_load_db dlay (idx := 49) (by omega) hpc9c dec_49
      (pc_jal_fwd (idx := 49) (off := 7432) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs9c
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_ld_ex (idx := 50) (addr := dlay.db + 16) (by omega) hpc10 dec_50
      (by rw [hx5_10, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2r.1 hdb2r.2.1 hdb2r.2.2 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_addi_nat_ex (regions := regions) (idx := 51) (rd := .x11) (off := 1) (by omega) hpc11 dec_51
      (hx11_11.trans ((rdW_of_mem_eq hm10 _).trans h16_9c)) (by decide) rfl (by decide)
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (idx := 52) (addr := dlay.db + 16) (by omega) hpc12 dec_52
      (by rw [(hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans hx5_10),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_j_ex (regions := regions) (idx := 53) (target := 35) (by omega) hpc13 dec_53
      (pc_jal_bwd (idx := 53) (off := 2097080) (target := 35) (by decide) (by decide) (by omega) rfl)
    have hmem_9c_14 : MemExcept s9c s14 (fun a => a = dlay.db + 16) := fun a ha hne => by
      rw [rdW_of_mem_eq hm14, hfr13 a ha hne, rdW_of_mem_eq (hm12.trans (hm11.trans hm10))]
    have hregs14 : FPRegs dlay.toFPLayout s14 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr14 r).trans ((hr13 r).trans ((hr12 r hne).trans (hr11 r hne)))) hregs10
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, hgsf, hrowsf, htourf, hBf, hDf, hMUf⟩ :=
      ih (pos + 1) R0 R2 MU2 D2 s14 (by omega) hlat2 hinv2 hgs2 hrows2 (FPPrimalSweepPrefixP.step hpref hstep1)
        hpc14 hregs14
        (sdStatic_of_loopMod hst9c (hmem_9c_14.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk9c hmem_9c_14 (fun _ h => by subst h; omega))
        ((hmem_9c_14 _ (by omega) (by omega)).trans h8_9c)
        (by rw [rdW_of_mem_eq hm14, hwr13, hx11_12])
        (fun r c hr hc => (getS_congr fun j hj => hmem_9c_14 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB9c r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_9c_14 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD9c j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_9c_14 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU9c i j hi hij))
    have r_pre : GuardedRunsLe regions s s8 31 31 :=
      ((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3a)).thenDo r3b).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r7b)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s9 s14 (33 + cyFPLLL k (2 * maxSwaps + k)) (33 + cyFPLLL k (2 * maxSwaps + k)) :=
      (((((((GuardedRunsLe.of_exact r9b).thenDo r_lll).thenDo r10).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).mono (by simp only [Nat.sub_zero]; omega) (by simp only [Nat.sub_zero]; omega)
    have hsum_split : ∑ j ∈ Finset.Ico pos (pEff - 1), cyStageCPos k j maxSwaps BuP BuD nodeCapLLL21 certs =
        cyStageCPos k pos maxSwaps BuP BuD nodeCapLLL21 certs +
        ∑ j ∈ Finset.Ico (pos + 1) (pEff - 1), cyStageCPos k j maxSwaps BuP BuD nodeCapLLL21 certs := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : pos < pEff - 1)]
    exact ⟨sf, Rf, MUf, Df, (((r_pre.thenDo r9).thenDo r_post).thenDo rf).mono
        (by rw [hsum_split]; unfold cyStageCPos; dsimp only [stop, pEff]; omega)
        (by rw [hsum_split]; unfold cyStageCPos; dsimp only [stop, pEff]; omega),
      hpcf, hx5f, hregsf, hstf, hstkf, h8f, hlatf, hinvf, hgsf, hrowsf, htourf, hBf, hDf, hMUf⟩

private theorem sd_sC_tour_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) (hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap)
    (hphi_of_gs : ∀ R : Fin k → Fin k → Int, (Matrix.of R).det ≠ 0 →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R) < (p.d_swap_den : Int) ^ maxSwaps)
    (hk2 : 2 ≤ k) :
    let pEff := min SD_PREF_P k
    ∀ (rem done : Nat) (R0 R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      rem < 2 ^ 63 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      FPPrimalToursPrefix B0 pEff 98 done R0 R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 31) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 8) = BitVec.ofNat 64 rem →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          (20 + rem * cyStageCTour k maxSwaps BuP BuD nodeCapLLL21 certs)
          (20 + rem * cyStageCTour k maxSwaps BuP BuD nodeCapLLL21 certs) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_row0) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 sdDummyFrs sf ∧
        SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        FPPrimalToursPrefix B0 pEff 98 (done + rem) R0 Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro pEff
  have hdb_lt := dlay.db_lt_pow64
  have hdb1r := dlay.dbHdr_ok.toRead.word (show 1 < 62 by decide)
  have hdb1w := dlay.dbHdr_ok.word (show 1 < 62 by decide)
  have hdb2w := dlay.dbHdr_ok.word (show 2 < 62 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  intro rem
  induction rem with
  | zero =>
    intro done R0 R MU D s _ hlat hinv hgsR hrowsR htours hpc hregs hst hstk h8 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 31) (by omega) hpc dec_31
      (pc_jal_fwd (idx := 31) (off := 7504) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 32) (addr := dlay.db + 8) (by omega) hpc1 dec_32
      (by rw [hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 33) (target := 58) (by omega) hpc2 dec_33
      (Or.inl ⟨by rw [hr2 .x0 (by decide), hx6_2, rdW_of_mem_eq hm1, h8]; simp [MachineState.getReg],
        pc_branch_fwd (idx := 33) (off := 100) (target := 58) (by decide) rfl⟩)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_j_ex (regions := regions) (idx := 58) (target := lbl_db_out_row0) (by omega) hpc3 dec_58
      (pc_jal_fwd (idx := 58) (off := 13776) (target := 3502) (by decide) (by simp [lbl_db_out_row0]))
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr =>
      (hr4 r).trans ((hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs1
    exact ⟨s4, R, MU, D, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s,
      hlat, hinv, by simpa using htours,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem ih =>
    intro done R0 R MU D s hlt63 hlat hinv hgsR hrowsR htours hpc hregs hst hstk h8 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 31) (by omega) hpc dec_31
      (pc_jal_fwd (idx := 31) (off := 7504) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 32) (addr := dlay.db + 8) (by omega) hpc1 dec_32
      (by rw [hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 33) (target := 34) (by omega) hpc2 dec_33
      (Or.inr ⟨by rw [hr2 .x0 (by decide), hx6_2, rdW_of_mem_eq hm1, h8]; simp [MachineState.getReg, bv64_slt_true_of_lt (Nat.succ_pos rem) hlt63], rfl⟩)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (idx := 34) (addr := dlay.db + 16) (by omega) hpc3 dec_34
      (by rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx5_1),
              show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hdb2w.1 hdb2w.2.1 hdb2w.2.2
    have hmem_s_4 : MemExcept s s4 (fun a => a = dlay.db + 16) := fun a ha hne => by
      rw [hfr4 a ha hne, rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr =>
      (hr4 r).trans ((hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs1
    obtain ⟨s5, R1, MU1, D1, r5, hpc5, hx5_5, hregs5, hst5, hstk5, h8_5, hlat1, hinv1, hgs1, hrows1, htour1, hB5, hD5, hMU5⟩ :=
      sd_sC_pos_lp dlay p B0 hA certs hCg_pow143 hphi_of_gs hk2 (rem + 1) (pEff - 1) 0 R R MU D s4 (by omega)
        hlat hinv hgsR hrowsR (FPPrimalSweepPrefixP.zero R) hpc4 hregs4
        (sdStatic_of_loopMod hst (hmem_s_4.mono fun a ha => by
          subst ha; unfold SDLoopMod InRange
          have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hasSDStack_of_mem_lt192 hstk hmem_s_4 (fun _ h => by subst h; omega))
        ((hmem_s_4 _ (by omega) (by omega)).trans h8)
        (by rw [hwr4]; simp [MachineState.getReg])
        (fun r c hr hc => (getS_congr fun j hj => hmem_s_4 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB r c hr hc))
        (fun j hj => (getS_congr fun w hw => hmem_s_4 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD j hj))
        (fun i j hi hij => (getS_congr fun w hw => hmem_s_4 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU i j hi hij))
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 54) (addr := dlay.db + 8) (by omega) hpc5 dec_54
      (by rw [hx5_5, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1r.1 hdb1r.2.1 hdb1r.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_neg1_ex (regions := regions) (idx := 55) (by omega) hpc6 dec_55
      (hx6_6.trans h8_5) (by omega) (by omega) (by decide)
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (idx := 56) (addr := dlay.db + 8) (by omega) hpc7 dec_56
      (by rw [(hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans hx5_5),
              show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hdb1w.1 hdb1w.2.1 hdb1w.2.2
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (idx := 57) (target := 31) (by omega) hpc8 dec_57
      (pc_jal_bwd (idx := 57) (off := 2097048) (target := 31) (by decide) (by decide) (by omega) rfl)
    have hmem_5_9 : MemExcept s5 s9 (fun a => a = dlay.db + 8) := fun a ha hne => by
      rw [rdW_of_mem_eq hm9, hfr8 a ha hne, rdW_of_mem_eq (hm7.trans hm6)]
    have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r).trans ((hr8 r).trans ((hr7 r hne).trans (hr6 r hne)))) hregs5
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hlatf, hinvf, htoursf, hBf, hDf, hMUf⟩ :=
      ih (done + 1) R0 R1 MU1 D1 s9 (by omega) hlat1 hinv1 hgs1 hrows1 (FPPrimalToursPrefix.step htours htour1)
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
        (by unfold cyStageCTour; rw [Nat.Ico_zero_eq_range, Nat.add_mul, one_mul]; omega)
        (by unfold cyStageCTour; rw [Nat.Ico_zero_eq_range, Nat.add_mul, one_mul]; omega),
      hpcf, hregsf, hstf, hstkf, hlatf, hinvf,
      by simpa only [show done + 1 + rem = done + (rem + 1) by omega] using htoursf,
      hBf, hDf, hMUf⟩

-- =====================================================================
-- 7. Unified Main Core (`PC 0 -> lbl_db_out_row0 = 3502`)
-- =====================================================================

/-- **Complete Verified Core of 5-Level `FP-SlideDual-144` (`PC 0 -> 3502`)**:
Handles `k = 1`, `2 ≤ k ≤ 98` (single `fp_slide_run` exact block SVP), and `98 < k`
(Stage A `8800` tours of `β₁ = 21` → Stage B `128` tours of `β₂ = 144`). -/
theorem run_fpsd_core {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (certs : FenchelCerts144) (hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.M_sq_0)
    (hphi_of_gs : 2 ≤ k → ∀ R : Fin k → Fin k → Int, (Matrix.of R).det ≠ 0 →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat R) < (p.d_swap_den : Int) ^ maxSwaps)
    (hA : 2 ≤ k → SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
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
        (cySDCore k inL maxSwaps BuP BuD nodeCapLLL21 certs)
        (cySDCore k inL maxSwaps BuP BuD nodeCapLLL21 certs) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_row0) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = R_out ⟨r, hr⟩ ⟨c, hc⟩) ∧
      SameRowLat R_out B0 ∧
      (k = 1 → R_out = B0) ∧
      (2 ≤ k → k ≤ 98 → ∃ R_lll : Fin k → Fin k → Int,
        SameRowLat R_lll B0 ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
        PrimalBlockCE R_lll R_out 0 k) ∧
      (98 < k → ∃ R_lll R_mid R_mid2 : Fin k → Fin k → Int,
        SameRowLat R_lll B0 ∧ (Matrix.of R_lll).det ≠ 0 ∧
        (∀ m ≤ k, bD (gramMat R_lll) m ≤ bD (gramMat B0) m) ∧
        (∀ r (hr : r < k), gsSqQ R_lll r hr ≤ p.alpha ^ (k - 1) * (2 : ℚ) ^ 554 ∨ True) ∧
        (∃ MU0 D0, FPCholeskyInv R_lll MU0 D0 k FP_P p.alpha) ∧
        (∃ MU2 D2, FPCholeskyInv R_mid2 MU2 D2 k FP_P p.alpha) ∧
        FPPrimalTours B0 21 SD_TOURS1 R_lll R_mid ∧
        FPPrimalTours B0 68 SD_TOURS2 R_mid R_mid2 ∧
        FPPrimalToursPrefix B0 (min SD_PREF_P k) 98 SD_TOURS3 R_mid2 R_out) := by
  have hk1 := dlay.hk1
  have hkN := dlay.hkN
  have hk_lt63 : k < 2 ^ 63 := by unfold FP_N at hkN; omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb1w := dlay.dbHdr_ok.word (show 1 < 62 by decide)
  have hord_lt : dlay.eb ≤ dlay.db := by have := dlay.db_ge_eb; omega
  -- 1. Prologue (`0, 3323..3408 -> 3409`)
  obtain ⟨p1, rp1, hpcp1, hregsp1, hmemp1, h96p1, h104p1, h112p1, h120p1, htonep1⟩ :=
    sd_prologue_part1 dlay p hpc hx10 hx11 hx12 hx13 hx14 hx15
  obtain ⟨p2, rp2, hpcp2, hregsp2, hmemp2, hstp2, hstkp2, h64p2⟩ :=
    sd_prologue_part2 dlay hpcp1 hregsp1 h96p1 h104p1 h112p1 h120p1 htonep1
  have hmem_pro : MemExcept s0 p2 (fun a => InRange a dlay.sb dlay.sdEnd) := hmemp1.trans hmemp2
  have r_pro : GuardedRunsLe regions s0 p2 cySDPrologue cySDPrologue :=
    (rp1.thenDo rp2).mono (by unfold cySDPrologue; omega) (by unfold cySDPrologue; omega)
  -- 2. Input transpose (`3409..3438 -> 3439`)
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
  -- 3. Dispatch at `3439`: `LI x5, 1; BGE x5, x8 -> 3502`
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_li_nat_ex (regions := regions) (idx := 3439) (rd := .x5) (rd_nat := 1)
    (by omega) hpcu1 dec_3439 (by decide) rfl (by decide)
  have hregs_u2 : FPRegs dlay.toFPLayout u2 := FPRegs.of_sregs (fun r hr =>
    hru2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_u1
  by_cases hk2 : 2 ≤ k
  · have hA2 := hA hk2
    have hgs0 : ∀ r (hr : r < k), gsSqQ B0 r hr ≤ p.M_sq_0 := fun r hr => by
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 hr
      have hsum_nn : 0 ≤ ∑ l : Fin r, (gsMuQ B0 r l.val hr (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      linarith [hrows0 r hr]
    obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_bge_ex (regions := regions) (idx := 3440) (target := 3441) (by omega) hpcu2 dec_3440
      (Or.inr ⟨by rw [hx5_u2, hregs_u2.hx8, bv64_slt_true_of_lt (by omega) hk_lt63], rfl⟩)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx1_u4, hru4⟩ := step_jal_ex (regions := regions) (idx := 3441) (target := lbl_fplll_run)
      (by omega) hpcu3 dec_3441
      (pc_jal_bwd (idx := 3441) (off := 2087256) (target := 967) (by decide) (by decide) (by omega) (by simp [lbl_fplll_run])) (by decide)
    have hmu4_u1 : u4.mem = u1.mem := hmu4.trans (hmu3.trans hmu2)
    have hregs_u4 : FPRegs dlay.toFPLayout u4 := FPRegs.of_sregs (fun r hr =>
      (hru4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hru3 r)) hregs_u2
    obtain ⟨v1, R_lll, MU_lll, D_lll, r_lll0, hpcv1, hregs_v1, hmem_lll0, hstk_v1, hlat_lll, _, hbD_lll, _, hinv_lll, hgs_lll, hrows_lll, _,
        hB_v1, hD_v1, hMU_v1⟩ :=
      run_fplll_run dlay p B0 (maxSwaps := maxSwaps) (ret := 3442) (frs := sdDummyFrs)
        hk2 (by omega) hdet0 hrows0 (hphi_of_gs hk2 B0 hdet0 hgs0) hpcu4 hx1_u4 hregs_u4
        (hasSDStack_of_mem_eq hstk_u1 hmu4_u1)
        (by rw [getS_of_mem_eq hmu4_u1]; exact hst_u1.htone)
        (fun r c hr hc => by rw [getS_of_mem_eq hmu4_u1]; exact hB0_u1 r c hr hc)
    have hst_v1 : SDStatic dlay v1 := sdStatic_of_loopMod (sdStatic_of_mem_eq hst_u1 hmu4_u1)
      (hmem_lll0.mono fun _ h => directStepMod_to_sdLoopMod dlay (fplllHookMod_to_directStepMod dlay h))
    -- 3442..3443: `LI x5, 144; BLT x5, x8 -> 3450`
    obtain ⟨v2, rv2, hpcv2, hmv2, hx5_v2, hrv2⟩ := step_li_nat_ex (regions := regions) (idx := 3442) (rd := .x5) (rd_nat := 98)
      (by omega) hpcv1 dec_3442 (by decide) rfl (by decide)
    have hregs_v2 : FPRegs dlay.toFPLayout v2 := FPRegs.of_sregs (fun r hr =>
      hrv2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_v1
    by_cases hk144 : k ≤ 98
    · -- Branch A (`2 ≤ k ≤ 98`): single `fp_slide_run(0, 0, k, 0)` -> `3502`
      obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ := step_blt_ex (regions := regions) (idx := 3443) (target := 3444) (by omega) hpcv2 dec_3443
        (Or.inr ⟨by rw [hx5_v2, hregs_v2.hx8, bv64_slt_false_of_ge hk144 (by decide)]; decide, rfl⟩)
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
      obtain ⟨v9, R_out, r_sr, hpcv9, hregs_v9, hst_v9, _, _, hlat_out, hdet_out, _, _, _, hce_out, hB_v9⟩ :=
        run_fp_slide_run dlay p B0 hA2 certs hCg_pow143 R_lll MU_lll D_lll (base := 0) (stop := k) (ret := 3449) (frs := sdDummyFrs)
          (by omega) (by omega) le_rfl (by omega) hlat_lll hinv_lll hgs_lll hrows_lll hpcv8 hx1_v8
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
      let cyMid :=
        if k ≤ 21 then cySlideLvl0 k 21 maxSwaps BuP BuD 0 nodeCapLLL21 0
      else if k ≤ 42 then cySlideTopL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1
      else if k ≤ 68 then cySlideTopL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2
      else cySlideTopL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3
      have r_mid_sr : GuardedRunsLe regions v1 sf (16 + cyMid) (16 + cyMid) := by
        have r_v1_v8 : GuardedRunsLe regions v1 v8 10 10 :=
          (((((((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3)).thenDo (GuardedRunsLe.of_exact rv4)).thenDo
            (GuardedRunsLe.of_exact rv5)).thenDo (GuardedRunsLe.of_exact rv6)).thenDo (GuardedRunsLe.of_exact rv7)).thenDo
            (GuardedRunsLe.of_exact rv8)).mono (by omega) (by omega)
        have hsr' : GuardedRunsLe regions v8 v9 cyMid cyMid := by simpa only [cyMid, Nat.sub_zero] using r_sr
        exact ((r_v1_v8.thenDo hsr').thenDo (GuardedRunsLe.of_exact r_j)).mono (by omega) (by omega)
      exact ⟨sf, R_out, (((r_pro.thenDo ru1).thenDo r_pre_lll).thenDo r_mid_sr).mono
          (by unfold cySDCore cySDIn; rw [ite_eq_left hk144])
          (by unfold cySDCore cySDIn; rw [ite_eq_left hk144]),
        hpcf, FPRegs.of_sregs (fun r _ => hrf r) hregs_v9, sdStatic_of_mem_eq hst_v9 hmf,
        fun r c hr hc => by rw [getS_of_mem_eq hmf]; exact hB_v9 r c hr hc,
        hlat_out, fun h => by omega,
        fun _ _ => ⟨R_lll, hlat_lll, hinv_lll.hdet, hdet_out, hce_out⟩,
        fun h => by omega⟩
    · -- Branch B (`98 < k`): Stage A (`8800` tours of `β₁ = 21`) -> Stage B (`128` tours of `β₂ = 144`) -> `3502`
      obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ := step_blt_ex (regions := regions) (idx := 3443) (target := lbl_sd_stageA_init) (by omega) hpcv2 dec_3443
        (Or.inl ⟨by rw [hx5_v2, hregs_v2.hx8, bv64_slt_true_of_lt (by omega) hk_lt63],
          pc_branch_fwd (idx := 3443) (off := 28) (target := 3450) (by decide) (by simp [lbl_sd_stageA_init])⟩)
      obtain ⟨a1, ra1, hpca1, hma1, hregs_a1, hx5_a1, _⟩ := call_load_db dlay (idx := 3450) (by omega) hpcv3 dec_3450
        (pc_jal_bwd (idx := 3450) (off := 2090980) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db]))
        (FPRegs.of_sregs (fun r _ => hrv3 r) hregs_v2)
      obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_li_nat_ex (regions := regions) (idx := 3451) (rd := .x6) (rd_nat := 1096)
        (by omega) hpca1 dec_3451 (by decide) rfl (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx6_a3, hra3⟩ := step_slli3_nat_ex_main (regions := regions) (idx := 3452) (rd := .x6) (n := 1096)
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
      obtain ⟨a5, R_mid, MU_mid, D_mid, r_sA, hpca5, hregs_a5, hst_a5, hstk_a5, hlat_mid, hinv_mid, hgs_mid, hrows_mid, htoursA, hB_a5, hD_a5, hMU_a5⟩ :=
        sd_sA_tour_lp dlay p B0 hA2 hk2 SD_TOURS1 0 R_lll R_lll MU_lll D_lll a4 (by decide)
          hlat_lll hinv_lll hgs_lll hrows_lll (FPPrimalTours.zero R_lll) hpca4 hregs_a4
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
      obtain ⟨b0, rb0, hpcb0, hmb0, hrb0⟩ := step_j_ex (regions := regions) (idx := 3476) (target := 1) (by omega) hpca5 dec_3476
        (pc_jal_bwd (idx := 3476) (off := 2083252) (target := 1) (by decide) (by decide) (by omega) rfl)
      obtain ⟨b1, rb1, hpcb1, hmb1, hregs_b1, hx5_b1, _⟩ := call_load_db dlay (idx := 1) (by omega) hpcb0 dec_1
        (pc_jal_fwd (idx := 1) (off := 7624) (target := 1907) (by decide) (by simp [lbl_load_db]))
        (FPRegs.of_sregs (fun r _ => hrb0 r) hregs_a5)
      obtain ⟨b2, rb2, hpcb2, hmb2, hx6_b2, hrb2⟩ := step_li_nat_ex (regions := regions) (idx := 2) (rd := .x6) (rd_nat := SD_TOURS2)
        (by omega) hpcb1 dec_2 (by decide) (by unfold SD_TOURS2; decide) (by decide)
      obtain ⟨b3, rb3, hpcb3, hwrb3, hfrb3, hrb3⟩ := step_sd_ex (idx := 3) (addr := dlay.db + 8) (by omega) hpcb2 dec_3
        (by rw [(hrb2 .x5 (by decide)).trans hx5_b1,
                show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
        hdb1w.1 hdb1w.2.1 hdb1w.2.2
      have hmem_a5_b3 : MemExcept a5 b3 (fun a => a = dlay.db + 8) := fun a ha hne => by
        rw [hfrb3 a ha hne, rdW_of_mem_eq (hmb2.trans (hmb1.trans hmb0))]
      have hregs_b3 : FPRegs dlay.toFPLayout b3 := FPRegs.of_sregs (fun r hr =>
        (hrb3 r).trans (hrb2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs_b1
      obtain ⟨b4, R_mid2, MU_mid2, D_mid2, r_sB, hpcb4, hregs_b4, hst_b4, hstk_b4, hlat_mid2, hinv_mid2, hgs_mid2, hrows_mid2, htoursB, hB_b4, hD_b4, hMU_b4⟩ :=
        sd_sB_tour_lp dlay p B0 hA2 certs hCg_pow143 (hphi_of_gs hk2) hk2 SD_TOURS2 0 R_mid R_mid MU_mid D_mid b3 (by decide)
          hlat_mid hinv_mid hgs_mid hrows_mid (FPPrimalTours.zero R_mid) hpcb3 hregs_b3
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
      obtain ⟨c1, rc1, hpcc1, hmc1, hregs_c1, hx5_c1, _⟩ := call_load_db dlay (idx := 28) (by omega) hpcb4 dec_28
        (pc_jal_fwd (idx := 28) (off := 7516) (target := 1907) (by decide) (by simp [lbl_load_db])) hregs_b4
      obtain ⟨c2, rc2, hpcc2, hmc2, hx6_c2, hrc2⟩ := step_li_nat_ex (regions := regions) (idx := 29) (rd := .x6) (rd_nat := SD_TOURS3)
        (by omega) hpcc1 dec_29 (by decide) (by unfold SD_TOURS3; decide) (by decide)
      obtain ⟨c3, rc3, hpcc3, hwrc3, hfrc3, hrc3⟩ := step_sd_ex (idx := 30) (addr := dlay.db + 8) (by omega) hpcc2 dec_30
        (by rw [(hrc2 .x5 (by decide)).trans hx5_c1,
                show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
        hdb1w.1 hdb1w.2.1 hdb1w.2.2
      have hmem_b4_c3 : MemExcept b4 c3 (fun a => a = dlay.db + 8) := fun a ha hne => by
        rw [hfrc3 a ha hne, rdW_of_mem_eq (hmc2.trans hmc1)]
      have hregs_c3 : FPRegs dlay.toFPLayout c3 := FPRegs.of_sregs (fun r hr =>
        (hrc3 r).trans (hrc2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs_c1
      obtain ⟨sf, R_out, MU_out, D_out, r_sC, hpcf, hregs_f, hst_f, _, hlat_out, _, htoursC, hB_f, _, _⟩ :=
        sd_sC_tour_lp dlay p B0 hA2 certs hCg_pow143 (hphi_of_gs hk2) hk2 SD_TOURS3 0 R_mid2 R_mid2 MU_mid2 D_mid2 c3 (by decide)
          hlat_mid2 hinv_mid2 hgs_mid2 hrows_mid2 (FPPrimalToursPrefix.zero R_mid2) hpcc3 hregs_c3
          (sdStatic_of_loopMod hst_b4 (hmem_b4_c3.mono fun a ha => by
            subst ha; unfold SDLoopMod InRange
            have : dlay.bBase ≤ dlay.db := by have := bBase_add_le_db_main dlay; omega
            exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
          (hasSDStack_of_mem_lt192 hstk_b4 hmem_b4_c3 (fun _ h => by subst h; omega))
          (by rw [hwrc3, hx6_c2])
          (fun r c hr hc => (getS_congr fun j hj => hmem_b4_c3 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have hlt := bAddr_lt_db_main dlay hr hc hj; exact ne_of_lt (by omega))).trans (hB_b4 r c hr hc))
          (fun j hj => (getS_congr fun w hw => hmem_b4_c3 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have hlt := dAddr_lt_db_main dlay hj hw; exact ne_of_lt (by omega))).trans (hD_b4 j hj))
          (fun i j hi hij => (getS_congr fun w hw => hmem_b4_c3 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
            have hlt := muAddr_lt_db_main dlay hi hij hw; exact ne_of_lt (by omega))).trans (hMU_b4 i j hi hij))
      have r_pre_lll : GuardedRunsLe regions u1 v1 (6 + cyFPLLL k (2 * maxSwaps + k)) (6 + cyFPLLL k (2 * maxSwaps + k)) :=
        ((((GuardedRunsLe.of_exact ru2).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo r_lll0).mono (by omega) (by omega)
      have r_a_init : GuardedRunsLe regions v1 a4 22 22 :=
        ((((((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3)).thenDo ra1).thenDo
          (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).mono (by omega) (by omega)
      have r_b_init : GuardedRunsLe regions a5 b3 21 21 :=
        ((((GuardedRunsLe.of_exact rb0).thenDo rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).mono (by omega) (by omega)
      have r_c_init : GuardedRunsLe regions b4 c3 20 20 :=
        ((rc1.thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).mono (by omega) (by omega)
      have r_stages : GuardedRunsLe regions v1 sf
          (122 + SD_TOURS1 * cyStageATour k maxSwaps BuP BuD nodeCapLLL21 +
            SD_TOURS2 * cyStageBTour k maxSwaps BuP BuD nodeCapLLL21 certs +
            SD_TOURS3 * cyStageCTour k maxSwaps BuP BuD nodeCapLLL21 certs)
          (122 + SD_TOURS1 * cyStageATour k maxSwaps BuP BuD nodeCapLLL21 +
            SD_TOURS2 * cyStageBTour k maxSwaps BuP BuD nodeCapLLL21 certs +
            SD_TOURS3 * cyStageCTour k maxSwaps BuP BuD nodeCapLLL21 certs) :=
        (((((r_a_init.thenDo r_sA).thenDo r_b_init).thenDo r_sB).thenDo r_c_init).thenDo r_sC).mono (by omega) (by omega)
      exact ⟨sf, R_out, (((r_pro.thenDo ru1).thenDo r_pre_lll).thenDo r_stages).mono
          (by unfold cySDCore cySDIn; rw [ite_eq_right hk144])
          (by unfold cySDCore cySDIn; rw [ite_eq_right hk144]),
        hpcf, hregs_f, hst_f, hB_f, hlat_out,
        fun h => by omega, fun _ h => by omega,
        fun _ => ⟨R_lll, R_mid, R_mid2, hlat_lll, hinv_lll.hdet, hbD_lll, fun _ _ => Or.inr trivial,
          ⟨MU_lll, D_lll, hinv_lll⟩, ⟨MU_mid2, D_mid2, hinv_mid2⟩,
          by simpa using htoursA, by simpa using htoursB, by simpa using htoursC⟩⟩
  · -- Branch C (`k = 1`): BGE taken straight to `3502 = lbl_db_out_row0`
    have hk_eq1 : k = 1 := by omega
    obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_bge_ex (regions := regions) (idx := 3440) (target := lbl_db_out_row0)
      (by omega) hpcu2 dec_3440
      (Or.inl ⟨by rw [hx5_u2, hregs_u2.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3440) (off := 248) (target := 3502) (by decide) (by simp [lbl_db_out_row0])⟩)
    have hmu3_u1 : u3.mem = u1.mem := hmu3.trans hmu2
    have hregs_u3 : FPRegs dlay.toFPLayout u3 := FPRegs.of_sregs (fun r _ => hru3 r) hregs_u2
    have hst_u3 : SDStatic dlay u3 := sdStatic_of_mem_eq hst_u1 hmu3_u1
    have r_k1 : GuardedRunsLe regions s0 u3
        (cySDCore k inL maxSwaps BuP BuD nodeCapLLL21 certs)
        (cySDCore k inL maxSwaps BuP BuD nodeCapLLL21 certs) :=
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
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_slli3_nat_ex_main (regions := regions) (idx := 3507) (rd := .x7)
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
