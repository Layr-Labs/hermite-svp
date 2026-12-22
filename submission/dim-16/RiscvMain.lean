import DeterministicCertificate
import RiscvArtifact
import Submission.GenLLL
import Submission.GenEnum
import Submission.ProgressiveLLLMath
import Submission.CohnElkiesCerts

/-!
# Certified RV64IM Exact Hermite-SVP Solver (`dim-16`, `n ≤ 16`)

Combines:
1. In-place basis transpose (`entry` 33..52),
2. Two-stage progressive exact Bareiss LLL (`85/100 → 99/100`),
3. Exact Bareiss Gram-Schmidt minor table (`run_bareiss_gs`, 773..1001),
4. Exact ceiling-recurrence Fincke-Pohst enumeration (`run_enum_run`, 1200..1895),
5. Cohn–Elkies (2003) Hermite constant upper bound `1761/1000` at `k = 16`
   (`CohnElkiesCerts.exists_short_vector_dim16_1761_1000`) and Blichfeldt (1914) for `k ≤ 15`.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 16

def cycleBound : Nat := 183000000000000000

def spaceBound : Nat := 285984

def gammaNumerator : Nat := 1761

def gammaDenominator : Nat := 1000

-- =====================================================================
-- 1. Layout, encoding, and arithmetic helpers
-- =====================================================================

private theorem inputLimbs_eq_one {p : Nat} (hp1 : 1 ≤ p) (hp16 : p ≤ 16) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_eq_one {p : Nat} (hp1 : 1 ≤ p) (hp16 : p ≤ 16) :
    outputLimbs p gammaNumerator gammaDenominator = 1 := by
  unfold outputLimbs gammaNumerator gammaDenominator; interval_cases p <;> decide

private theorem entryBits_le_20 {p : Nat} (hp1 : 1 ≤ p) (hp16 : p ≤ 16) :
    riscvDimensionEntryBits p ≤ 20 := by
  interval_cases p <;> decide

private theorem image_byteSize_eq : Gen.image.byteSize = 7604 := by
  simp [Riscv.Image.byteSize, Gen.image_code_len, Gen.codeLen, Gen.image_data_empty]

private theorem bv64_slli3_m {a : Nat} (ha : a < 2 ^ 61) :
    BitVec.ofNat 64 a <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (8 * a) := by
  rw [show (3 : BitVec 6).toNat = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * a < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : a * 2 ^ 3 < 2 ^ 64)]
  ring

private theorem regionContains_of_bounds {base len addr : Nat}
    (h1 : base ≤ addr) (h2 : addr + 8 ≤ base + len) :
    regionContains (base, len) addr 8 = true := by
  unfold regionContains
  simp only [decide_eq_true_eq]
  exact ⟨h1, h2⟩

private theorem permits_input {regions : MemoryRegions} {addr : Nat}
    (h1 : regions.input.1 ≤ addr) (h2 : addr + 8 ≤ regions.input.1 + regions.input.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits
  rw [regionContains_of_bounds h1 h2]; simp

private theorem permits_output {regions : MemoryRegions} {addr : Nat}
    (h1 : regions.output.1 ≤ addr) (h2 : addr + 8 ≤ regions.output.1 + regions.output.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits
  rw [regionContains_of_bounds h1 h2]; simp

private theorem permits_scratch {regions : MemoryRegions} {addr : Nat}
    (h1 : regions.scratch.1 ≤ addr) (h2 : addr + 8 ≤ regions.scratch.1 + regions.scratch.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits
  rw [regionContains_of_bounds h1 h2]; simp

private theorem layout_bufs {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp16 : p ≤ 16) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let bBase := DIMENSION_INPUT_BASE + 8
    let outBase := riscvDimensionOutputBase p k
    let sb := outBase + 8 * k
    regions.output.1 = outBase ∧
    regions.scratch.1 = sb ∧
    25696 ≤ regions.scratch.2 ∧
    BufOk regions bBase (k * k) true ∧
    BufOk regions outBase k true ∧
    BufOk regions sb 3212 true := by
  have hp1 : 1 ≤ p := by omega
  have iw := inputLimbs_eq_one hp1 hp16
  have ow := outputLimbs_eq_one hp1 hp16
  have hk_sq : k * k ≤ 256 := Nat.mul_le_mul (show k ≤ 16 by omega) (show k ≤ 16 by omega)
  have hbyte := image_byteSize_eq
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤ 80416 := by
    unfold fixedSpaceBits inputBytes outputBytes WORD_BITS
    rw [iw, ow, hbyte]; omega
  have hscr_len : 25696 ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    unfold spaceBound; omega
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * k := by
    unfold outputBytes; rw [ow]; ring
  have hin_eq : inputBytes p k = 8 * (1 + k * k) := by
    unfold inputBytes; rw [iw]; ring
  refine ⟨rfl, by simp [dimensionRegions, hout_eq], hscr_len, ?_, ?_, ?_⟩
  · refine ⟨by unfold DIMENSION_INPUT_BASE; decide,
      by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega, fun i hi => ?_⟩
    exact permits_input
      (by simp [dimensionRegions, DIMENSION_INPUT_BASE]; omega)
      (by simp [dimensionRegions, hin_eq]; omega) true
  · refine ⟨by unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE; rw [hin_eq]; omega,
      by unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE MEMORY_BYTES; rw [hin_eq]; omega,
      fun i hi => ?_⟩
    exact permits_output
      (by simp [dimensionRegions])
      (by simp [dimensionRegions, hout_eq]; omega) true
  · refine ⟨by unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE; rw [hin_eq]; omega,
      by unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE MEMORY_BYTES; rw [hin_eq]; omega,
      fun i hi => ?_⟩
    exact permits_scratch
      (by simp [dimensionRegions, hout_eq])
      (by simp [dimensionRegions, hout_eq]; omega) true

private theorem readB_initial {p k : Nat} (basis : Basis k)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp16 : p ≤ 16)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) :
    readB (riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator)
      (DIMENSION_INPUT_BASE + 8) k = fun i j => basis i j := by
  have hp1 : 1 ≤ p := by omega
  have iw := inputLimbs_eq_one hp1 hp16
  have hbits := entryBits_le_20 hp1 hp16
  funext i j
  have hlimb := dimensionInitial_limb (by omega : p ≤ 1024) hkp Gen.image basis spaceBound
    gammaNumerator gammaDenominator i j 0 (by omega)
  simp only [iw, Nat.mul_one, Nat.add_zero] at hlimb
  have haddr : bAddr (DIMENSION_INPUT_BASE + 8) k i.val j.val =
      DIMENSION_INPUT_BASE + 8 * (k * i.val + j.val + 1) := by
    unfold bAddr; ring
  have hword : rdW (riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator)
      (bAddr (DIMENSION_INPUT_BASE + 8) k i.val j.val) = BitVec.ofInt 64 (basis i j) := by
    unfold rdW; rw [haddr]; exact hlimb
  unfold readB; rw [hword]
  have hmag : (basis i j).natAbs < 2 ^ 20 :=
    (hfit i j).trans_le (Nat.pow_le_pow_right (by omega) hbits)
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

private theorem bufOk_of_eq {regions : MemoryRegions} {p1 p2 L : Nat} {w : Bool}
    (h : BufOk regions p1 L w) (heq : p1 = p2) : BufOk regions p2 L w := heq ▸ h

private theorem getS_zero_of_getU_zero {s : State} {ptr L : Nat} (hu : getU s ptr L = 0) :
    getS s ptr L = 0 := by
  unfold getS; dsimp only; rw [hu]; split_ifs with h
  · rfl
  · exact (h (Nat.two_pow_pos _)).elim

private theorem getS_one_of_getU_one {s : State} {ptr L : Nat} (hL : 0 < L) (hu : getU s ptr L = 1) :
    getS s ptr L = 1 := by
  unfold getS; dsimp only; rw [hu]; split_ifs with h
  · rfl
  · exact (h (Nat.one_lt_two_pow (by omega))).elim

-- =====================================================================
-- 2. Entry initialization (0..32 -> 33)
-- =====================================================================

private theorem entry_init {regions : MemoryRegions} {s : State} {outBase k sb : Nat}
    (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (hscr : BufOk regions sb 3212 true)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 sb) :
    let bBase := DIMENSION_INPUT_BASE + 8
    let tb := sb + 256
    let eBase := tb + 48 * 96
    let mBase := eBase + (5 * k + 1) * 96
    ∃ sf : State,
      GuardedRunsLe regions s sf 400 400 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 33) ∧
      sf.getReg .x8 = BitVec.ofNat 64 k ∧
      sf.getReg .x9 = BitVec.ofNat 64 12 ∧
      sf.getReg .x18 = BitVec.ofNat 64 96 ∧
      sf.getReg .x19 = BitVec.ofNat 64 bBase ∧
      sf.getReg .x20 = BitVec.ofNat 64 outBase ∧
      sf.getReg .x21 = BitVec.ofNat 64 sb ∧
      sf.getReg .x22 = BitVec.ofNat 64 tb ∧
      sf.getReg .x23 = BitVec.ofNat 64 eBase ∧
      sf.getReg .x24 = BitVec.ofNat 64 mBase ∧
      sf.getReg .x25 = BitVec.ofNat 64 99 ∧
      sf.getReg .x26 = BitVec.ofNat 64 100 ∧
      sf.getReg .x27 = BitVec.ofNat 64 (8 * k) ∧
      MemOnlyIn s sf (tb + 28 * 96) (tb + 31 * 96) ∧
      getS sf (tb + 28 * 96) 24 = 0 ∧
      getS sf (tb + 28 * 96) 12 = 0 ∧
      getS sf (tb + 30 * 96) 12 = 1 := by
  let bBase := DIMENSION_INPUT_BASE + 8
  let tb := sb + 256
  let eBase := tb + 48 * 96
  let mBase := eBase + (5 * k + 1) * 96
  have hscr_lt := hscr.lt_pow64
  have h_tz : BufOk regions (tb + 28 * 96) 24 true :=
    bufOk_of_eq (hscr.sub (off := 368) (n := 24) (by omega)) (by omega)
  have h_to : BufOk regions (tb + 30 * 96) 12 true :=
    bufOk_of_eq (hscr.sub (off := 392) (n := 12) (by omega)) (by omega)
  have h_to0 := h_to.word (show 0 < 12 by decide)
  -- 0..17: register setup
  obtain ⟨a1, ra1, hpca1, hma1, hx8_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 0) (rd := .x8) (val := BitVec.ofNat 64 k) (by omega) hpc dec_0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx9_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1) (rd := .x9) (val := 12#64) (by omega) hpca1 dec_1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx18_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 2) (rd := .x18) (val := 96#64) (by omega) hpca2 dec_2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx9_a2]; congr 2) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx19_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 3) (rd := .x19) (val := BitVec.ofNat 64 bBase) (by omega) hpca3 dec_3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans ((hra1 .x10 (by decide)).trans hx10)), show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (off := 8) (by decide)]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx20_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 4) (rd := .x20) (val := BitVec.ofNat 64 outBase) (by omega) hpca4 dec_4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans ((hra2 .x11 (by decide)).trans ((hra1 .x11 (by decide)).trans hx11))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx21_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 5) (rd := .x21) (val := BitVec.ofNat 64 sb) (by omega) hpca5 dec_5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x15 (by decide)).trans ((hra4 .x15 (by decide)).trans ((hra3 .x15 (by decide)).trans ((hra2 .x15 (by decide)).trans ((hra1 .x15 (by decide)).trans hx15)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx22_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 6) (rd := .x22) (val := BitVec.ofNat 64 tb) (by omega) hpca6 dec_6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx21_a6, show (256 : BitVec 12) = BitVec.ofNat 12 256 from rfl, bv64_add_sext12_nat (off := 256) (by decide)]) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx5_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 7) (rd := .x5) (val := 48#64) (by omega) hpca7 dec_7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx5_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 8) (rd := .x5) (val := BitVec.ofNat 64 (48 * 96)) (by omega) hpca8 dec_8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a8, (hra8 .x18 (by decide)).trans ((hra7 .x18 (by decide)).trans ((hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans hx18_a3))))]; congr 2) (by decide)
  obtain ⟨a10, ra10, hpca10, hma10, hx23_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 9) (rd := .x23) (val := BitVec.ofNat 64 eBase) (by omega) hpca9 dec_9 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra9 .x22 (by decide)).trans ((hra8 .x22 (by decide)).trans hx22_a7), hx5_a9, bv64_add]) (by decide)
  obtain ⟨a11, ra11, hpca11, hma11, hx5_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 10) (rd := .x5) (val := 5#64) (by omega) hpca10 dec_10 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  have hx8_a11 : a11.getReg .x8 = BitVec.ofNat 64 k :=
    (hra11 .x8 (by decide)).trans ((hra10 .x8 (by decide)).trans ((hra9 .x8 (by decide)).trans ((hra8 .x8 (by decide)).trans ((hra7 .x8 (by decide)).trans ((hra6 .x8 (by decide)).trans ((hra5 .x8 (by decide)).trans ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans hx8_a1)))))))))
  obtain ⟨a12, ra12, hpca12, hma12, hx5_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := 11) (rd := .x5) (val := BitVec.ofNat 64 (5 * k)) (by omega) hpca11 dec_11 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a11, hx8_a11, show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨a13, ra13, hpca13, hma13, hx5_a13, hra13⟩ := step_alu_ex (regions := regions) (s := a12) (idx := 12) (rd := .x5) (val := BitVec.ofNat 64 (5 * k + 1)) (by omega) hpca12 dec_12 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a12, sext12_one, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add]) (by decide)
  have hx18_a13 : a13.getReg .x18 = 96#64 :=
    (hra13 .x18 (by decide)).trans ((hra12 .x18 (by decide)).trans ((hra11 .x18 (by decide)).trans ((hra10 .x18 (by decide)).trans ((hra9 .x18 (by decide)).trans ((hra8 .x18 (by decide)).trans ((hra7 .x18 (by decide)).trans ((hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans hx18_a3)))))))))
  obtain ⟨a14, ra14, hpca14, hma14, hx5_a14, hra14⟩ := step_alu_ex (regions := regions) (s := a13) (idx := 13) (rd := .x5) (val := BitVec.ofNat 64 ((5 * k + 1) * 96)) (by omega) hpca13 dec_13 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a13, hx18_a13, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨a15, ra15, hpca15, hma15, hx24_a15, hra15⟩ := step_alu_ex (regions := regions) (s := a14) (idx := 14) (rd := .x24) (val := BitVec.ofNat 64 mBase) (by omega) hpca14 dec_14 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra14 .x23 (by decide)).trans ((hra13 .x23 (by decide)).trans ((hra12 .x23 (by decide)).trans ((hra11 .x23 (by decide)).trans hx23_a10))), hx5_a14, bv64_add]) (by decide)
  obtain ⟨a16, ra16, hpca16, hma16, hx25_a16, hra16⟩ := step_alu_ex (regions := regions) (s := a15) (idx := 15) (rd := .x25) (val := 99#64) (by omega) hpca15 dec_15 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a17, ra17, hpca17, hma17, hx26_a17, hra17⟩ := step_alu_ex (regions := regions) (s := a16) (idx := 16) (rd := .x26) (val := 100#64) (by omega) hpca16 dec_16 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  have hx8_a17 : a17.getReg .x8 = BitVec.ofNat 64 k :=
    (hra17 .x8 (by decide)).trans ((hra16 .x8 (by decide)).trans ((hra15 .x8 (by decide)).trans ((hra14 .x8 (by decide)).trans ((hra13 .x8 (by decide)).trans ((hra12 .x8 (by decide)).trans hx8_a11)))))
  obtain ⟨a18, ra18, hpca18, hma18, hx27_a18, hra18⟩ := step_alu_ex (regions := regions) (s := a17) (idx := 17) (rd := .x27) (val := BitVec.ofNat 64 (8 * k)) (by omega) hpca17 dec_17 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx8_a17, bv64_slli3_m (by omega)]) (by decide)
  have hma18_s : a18.mem = s.mem :=
    hma18.trans (hma17.trans (hma16.trans (hma15.trans (hma14.trans (hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))))))))))))
  have hregs_a18 :
      a18.getReg .x8 = BitVec.ofNat 64 k ∧ a18.getReg .x9 = BitVec.ofNat 64 12 ∧
      a18.getReg .x18 = BitVec.ofNat 64 96 ∧ a18.getReg .x19 = BitVec.ofNat 64 bBase ∧
      a18.getReg .x20 = BitVec.ofNat 64 outBase ∧ a18.getReg .x21 = BitVec.ofNat 64 sb ∧
      a18.getReg .x22 = BitVec.ofNat 64 tb ∧ a18.getReg .x23 = BitVec.ofNat 64 eBase ∧
      a18.getReg .x24 = BitVec.ofNat 64 mBase ∧ a18.getReg .x25 = BitVec.ofNat 64 99 ∧
      a18.getReg .x26 = BitVec.ofNat 64 100 ∧ a18.getReg .x27 = BitVec.ofNat 64 (8 * k) := by
    refine ⟨(hra18 .x8 (by decide)).trans hx8_a17, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hx27_a18⟩
    · exact (hra18 .x9 (by decide)).trans ((hra17 .x9 (by decide)).trans ((hra16 .x9 (by decide)).trans ((hra15 .x9 (by decide)).trans ((hra14 .x9 (by decide)).trans ((hra13 .x9 (by decide)).trans ((hra12 .x9 (by decide)).trans ((hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hra9 .x9 (by decide)).trans ((hra8 .x9 (by decide)).trans ((hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans hx9_a2)))))))))))))))
    · exact (hra18 .x18 (by decide)).trans ((hra17 .x18 (by decide)).trans ((hra16 .x18 (by decide)).trans ((hra15 .x18 (by decide)).trans ((hra14 .x18 (by decide)).trans hx18_a13))))
    · exact (hra18 .x19 (by decide)).trans ((hra17 .x19 (by decide)).trans ((hra16 .x19 (by decide)).trans ((hra15 .x19 (by decide)).trans ((hra14 .x19 (by decide)).trans ((hra13 .x19 (by decide)).trans ((hra12 .x19 (by decide)).trans ((hra11 .x19 (by decide)).trans ((hra10 .x19 (by decide)).trans ((hra9 .x19 (by decide)).trans ((hra8 .x19 (by decide)).trans ((hra7 .x19 (by decide)).trans ((hra6 .x19 (by decide)).trans ((hra5 .x19 (by decide)).trans hx19_a4)))))))))))))
    · exact (hra18 .x20 (by decide)).trans ((hra17 .x20 (by decide)).trans ((hra16 .x20 (by decide)).trans ((hra15 .x20 (by decide)).trans ((hra14 .x20 (by decide)).trans ((hra13 .x20 (by decide)).trans ((hra12 .x20 (by decide)).trans ((hra11 .x20 (by decide)).trans ((hra10 .x20 (by decide)).trans ((hra9 .x20 (by decide)).trans ((hra8 .x20 (by decide)).trans ((hra7 .x20 (by decide)).trans ((hra6 .x20 (by decide)).trans hx20_a5))))))))))))
    · exact (hra18 .x21 (by decide)).trans ((hra17 .x21 (by decide)).trans ((hra16 .x21 (by decide)).trans ((hra15 .x21 (by decide)).trans ((hra14 .x21 (by decide)).trans ((hra13 .x21 (by decide)).trans ((hra12 .x21 (by decide)).trans ((hra11 .x21 (by decide)).trans ((hra10 .x21 (by decide)).trans ((hra9 .x21 (by decide)).trans ((hra8 .x21 (by decide)).trans ((hra7 .x21 (by decide)).trans hx21_a6)))))))))))
    · exact (hra18 .x22 (by decide)).trans ((hra17 .x22 (by decide)).trans ((hra16 .x22 (by decide)).trans ((hra15 .x22 (by decide)).trans ((hra14 .x22 (by decide)).trans ((hra13 .x22 (by decide)).trans ((hra12 .x22 (by decide)).trans ((hra11 .x22 (by decide)).trans ((hra10 .x22 (by decide)).trans ((hra9 .x22 (by decide)).trans ((hra8 .x22 (by decide)).trans hx22_a7))))))))))
    · exact (hra18 .x23 (by decide)).trans ((hra17 .x23 (by decide)).trans ((hra16 .x23 (by decide)).trans ((hra15 .x23 (by decide)).trans ((hra14 .x23 (by decide)).trans ((hra13 .x23 (by decide)).trans ((hra12 .x23 (by decide)).trans ((hra11 .x23 (by decide)).trans hx23_a10)))))))
    · exact (hra18 .x24 (by decide)).trans ((hra17 .x24 (by decide)).trans ((hra16 .x24 (by decide)).trans hx24_a15))
    · exact (hra18 .x25 (by decide)).trans ((hra17 .x25 (by decide)).trans hx25_a16)
    · exact (hra18 .x26 (by decide)).trans hx26_a17
  -- 18..22: bi_zero(T_ZERO = tb + 28*96, 24)
  obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := a18) (idx := 18) (rd := .x10) (val := 28#64) (by omega) hpca18 dec_18 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 19) (rd := .x10) (val := BitVec.ofNat 64 (28 * 96)) (by omega) hpcz1 dec_19 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans hregs_a18.2.2.1]; congr 2) (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 20) (rd := .x10) (val := BitVec.ofNat 64 (tb + 28 * 96)) (by omega) hpcz2 dec_20 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans hregs_a18.2.2.2.2.2.2.1), hx10_z2, bv64_add]) (by decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 21) (rd := .x11) (val := 24#64) (by omega) hpcz3 dec_21 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans hregs_a18.2.1))]; congr 2) (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 22) (target := lbl_bi_zero) (by omega) hpcz4 dec_22 (pc_jal_fwd (off := 276) (by decide) (by simp [lbl_bi_zero])) (by decide)
  have hmz5_s : z5.mem = s.mem := (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))).trans hma18_s
  obtain ⟨tzSt, rtz, hpctz, hregtz, hmemtz, hUtz⟩ :=
    run_bi_zero h_tz (by omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans hx11_z4)
  have hcs_tz : ∀ r, IsCalleeSaved r → r ≠ .x1 → tzSt.getReg r = a18.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregtz r hn.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans (hrz1 r hn.2.1)))))
  -- 23..27: bi_zero(T_ONE = tb + 30*96, 12)
  obtain ⟨o1, ro1, hpco1, hmo1, hx10_o1, hro1⟩ := step_alu_ex (regions := regions) (s := tzSt) (idx := 23) (rd := .x10) (val := 30#64) (by omega) hpctz dec_23 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨o2, ro2, hpco2, hmo2, hx10_o2, hro2⟩ := step_alu_ex (regions := regions) (s := o1) (idx := 24) (rd := .x10) (val := BitVec.ofNat 64 (30 * 96)) (by omega) hpco1 dec_24 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_o1, (hro1 .x18 (by decide)).trans ((hcs_tz .x18 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.1)]; congr 2) (by decide)
  obtain ⟨o3, ro3, hpco3, hmo3, hx10_o3, hro3⟩ := step_alu_ex (regions := regions) (s := o2) (idx := 25) (rd := .x10) (val := BitVec.ofNat 64 (tb + 30 * 96)) (by omega) hpco2 dec_25 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hro2 .x22 (by decide)).trans ((hro1 .x22 (by decide)).trans ((hcs_tz .x22 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.2.2.1)), hx10_o2, bv64_add]) (by decide)
  obtain ⟨o4, ro4, hpco4, hmo4, hx11_o4, hro4⟩ := step_alu_ex (regions := regions) (s := o3) (idx := 26) (rd := .x11) (val := 12#64) (by omega) hpco3 dec_26 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hro3 .x9 (by decide)).trans ((hro2 .x9 (by decide)).trans ((hro1 .x9 (by decide)).trans ((hcs_tz .x9 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨o5, ro5, hpco5, hmo5, hx1_o5, hro5⟩ := step_jal_ex (regions := regions) (s := o4) (idx := 27) (target := lbl_bi_zero) (by omega) hpco4 dec_27 (pc_jal_fwd (off := 256) (by decide) (by simp [lbl_bi_zero])) (by decide)
  have hmo5_tz : o5.mem = tzSt.mem := hmo5.trans (hmo4.trans (hmo3.trans (hmo2.trans hmo1)))
  obtain ⟨toSt, rto, hpcto, hregto, hmemto, hUto⟩ :=
    run_bi_zero h_to (by omega) (by omega) hpco5 hx1_o5
      ((hro5 .x10 (by decide)).trans ((hro4 .x10 (by decide)).trans hx10_o3))
      ((hro5 .x11 (by decide)).trans hx11_o4)
  have hcs_to : ∀ r, IsCalleeSaved r → r ≠ .x1 → toSt.getReg r = a18.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregto r hn.1).trans ((hro5 r h1).trans ((hro4 r hn.2.2).trans ((hro3 r hn.2.1).trans ((hro2 r hn.2.1).trans ((hro1 r hn.2.1).trans (hcs_tz r hr h1))))))
  -- 28..32: T_ONE[0] := 1
  obtain ⟨w1, rw1, hpcw1, hmw1, hx5_w1, hrw1⟩ := step_alu_ex (regions := regions) (s := toSt) (idx := 28) (rd := .x5) (val := 30#64) (by omega) hpcto dec_28 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨w2, rw2, hpcw2, hmw2, hx5_w2, hrw2⟩ := step_alu_ex (regions := regions) (s := w1) (idx := 29) (rd := .x5) (val := BitVec.ofNat 64 (30 * 96)) (by omega) hpcw1 dec_29 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_w1, (hrw1 .x18 (by decide)).trans ((hcs_to .x18 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.1)]; congr 2) (by decide)
  obtain ⟨w3, rw3, hpcw3, hmw3, hx5_w3, hrw3⟩ := step_alu_ex (regions := regions) (s := w2) (idx := 30) (rd := .x5) (val := BitVec.ofNat 64 (tb + 30 * 96)) (by omega) hpcw2 dec_30 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans ((hcs_to .x22 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.2.2.1)), hx5_w2, bv64_add]) (by decide)
  obtain ⟨w4, rw4, hpcw4, hmw4, hx6_w4, hrw4⟩ := step_alu_ex (regions := regions) (s := w3) (idx := 31) (rd := .x6) (val := 1#64) (by omega) hpcw3 dec_31 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨sf, rw5, hpcf, hwrf, hfrf, hrf⟩ := step_sd_ex (regions := regions) (s := w4) (idx := 32) (addr := tb + 30 * 96) (by omega) hpcw4 dec_32
    (by rw [(hrw4 .x5 (by decide)).trans hx5_w3, sext12_zero, BitVec.add_zero]) (by simpa using h_to0.1) (by simpa using h_to0.2.1) (by simpa using h_to0.2.2)
  have hmw4_to : w4.mem = toSt.mem := hmw4.trans (hmw3.trans (hmw2.trans hmw1))
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = a18.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrf r).trans ((hrw4 r hn.2).trans ((hrw3 r hn.1).trans ((hrw2 r hn.1).trans ((hrw1 r hn.1).trans (hcs_to r hr h1)))))
  have hmem_sf : MemOnlyIn s sf (tb + 28 * 96) (tb + 31 * 96) := by
    have h1 : MemOnlyIn s tzSt (tb + 28 * 96) (tb + 31 * 96) :=
      (MemOnlyIn.of_mem_eq hmz5_s _ _).trans (hmemtz.mono le_rfl (by omega))
    have h2 : MemOnlyIn tzSt toSt (tb + 28 * 96) (tb + 31 * 96) :=
      (MemOnlyIn.of_mem_eq hmo5_tz _ _).trans (hmemto.mono (by omega) (by omega))
    have h3 : MemOnlyIn toSt sf (tb + 28 * 96) (tb + 31 * 96) := fun a ha hd => by
      rw [hfrf a ha (by omega)]; simp [rdW, MachineState.getMem, hmw4_to]
    exact h1.trans (h2.trans h3)
  have htz_words : ∀ l, l < 24 → rdW sf (tb + 28 * 96 + 8 * l) = 0#64 := fun l hl => by
    have hlt_a : tb + 28 * 96 + 8 * l < 2 ^ 64 := by omega
    rw [hfrf _ hlt_a (by omega),
        show rdW w4 (tb + 28 * 96 + 8 * l) = rdW toSt (tb + 28 * 96 + 8 * l) by simp [rdW, MachineState.getMem, hmw4_to],
        hmemto.rdW_eq hlt_a (Or.inl (by omega)),
        show rdW o5 (tb + 28 * 96 + 8 * l) = rdW tzSt (tb + 28 * 96 + 8 * l) by simp [rdW, MachineState.getMem, hmo5_tz]]
    exact (getU_eq_zero_iff _ _ _).mp hUtz l hl
  have htz24 : getS sf (tb + 28 * 96) 24 = 0 :=
    getS_zero_of_getU_zero ((getU_eq_zero_iff _ _ _).mpr htz_words)
  have htz12 : getS sf (tb + 28 * 96) 12 = 0 :=
    getS_zero_of_getU_zero ((getU_eq_zero_iff _ _ _).mpr fun l hl => htz_words l (by omega))
  have hto12 : getS sf (tb + 30 * 96) 12 = 1 := by
    have hto_z := (getU_eq_zero_iff _ _ _).mp hUto
    have hu : getU sf (tb + 30 * 96) 12 = 1 := by
      have hw0 : rdW sf (tb + 30 * 96 + 8 * 0) = 1#64 := by
        simpa using hwrf.trans hx6_w4
      have hw_gt : ∀ l, 1 ≤ l → l < 12 → rdW sf (tb + 30 * 96 + 8 * l) = 0#64 := fun l hl1 hl12 => by
        rw [hfrf _ (by omega) (by omega),
            show rdW w4 (tb + 30 * 96 + 8 * l) = rdW toSt (tb + 30 * 96 + 8 * l) by simp [rdW, MachineState.getMem, hmw4_to]]
        exact hto_z l hl12
      unfold getU
      rw [Finset.sum_eq_single 0]
      · rw [hw0]; simp
      · intro l hl hne
        rw [hw_gt l (by omega) (Finset.mem_range.mp hl)]
        simp
      · intro h; exact (h (Finset.mem_range.mpr (by decide))).elim
    exact getS_one_of_getU_one (by decide) hu
  have r_a := GuardedRunsLe.of_exact (((((((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14).thenDo ra15).thenDo ra16).thenDo ra17).thenDo ra18)
  have r_z := (GuardedRunsLe.of_exact ((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5)).thenDo rtz
  have r_o := (GuardedRunsLe.of_exact ((((ro1.thenDo ro2).thenDo ro3).thenDo ro4).thenDo ro5)).thenDo rto
  have r_w := GuardedRunsLe.of_exact ((((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5)
  refine ⟨sf, (((r_a.thenDo r_z).thenDo r_o).thenDo r_w).mono (by omega) (by simp only [instructionCycles]; omega),
    hpcf,
    (hcs_sf .x8 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.1,
    (hcs_sf .x9 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.1,
    (hcs_sf .x18 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.1,
    (hcs_sf .x19 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.1,
    (hcs_sf .x20 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.1,
    (hcs_sf .x21 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.2.1,
    (hcs_sf .x22 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.2.2.1,
    (hcs_sf .x23 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.2.2.2.1,
    (hcs_sf .x24 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.2.2.2.2.1,
    (hcs_sf .x25 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.2.2.2.2.2.1,
    (hcs_sf .x26 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.2.2.2.2.2.2.1,
    (hcs_sf .x27 (by simp [IsCalleeSaved]) (by decide)).trans hregs_a18.2.2.2.2.2.2.2.2.2.2.2,
    hmem_sf, htz24, htz12, hto12⟩

-- =====================================================================
-- 3. In-place basis transpose (33..52 -> 53)
-- =====================================================================

private theorem bAddr_idx_lt {k r c : Nat} (hr : r < k) (hc : c < k) : r * k + c < k * k := by
  have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
  omega

private theorem bAddr_eq_base_add {bBase k r c : Nat} :
    bAddr bBase k r c = bBase + 8 * (r * k + c) := by
  unfold bAddr; ring

private theorem bAddr_ne_of_ne {bBase k r1 c1 r2 c2 : Nat}
    (hc1 : c1 < k) (hc2 : c2 < k) (hne : r1 ≠ r2 ∨ c1 ≠ c2) :
    bAddr bBase k r1 c1 ≠ bAddr bBase k r2 c2 := by
  rw [bAddr_eq_base_add, bAddr_eq_base_add]
  intro h
  have heq : r1 * k + c1 = r2 * k + c2 := by omega
  have h1 : (r1 * k + c1) / k = (r2 * k + c2) / k := congrArg (· / k) heq
  have h2 : (r1 * k + c1) % k = (r2 * k + c2) % k := congrArg (· % k) heq
  rw [Nat.mul_comm r1 k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc1, Nat.add_zero,
      Nat.mul_comm r2 k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc2, Nat.add_zero] at h1
  rw [Nat.mul_comm r1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1,
      Nat.mul_comm r2 k, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2] at h2
  rcases hne with hne | hne <;> exact hne (by assumption)

private theorem entry_tr_inner {regions : MemoryRegions} {bBase k i : Nat}
    (hb : BufOk regions bBase (k * k) true) (hk16 : k ≤ 16) (hik : i < k) :
    ∀ (rem j : Nat) (s : State) (Bcur : Fin k → Fin k → Int),
      j + rem = k → i < j →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 36) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x6 = BitVec.ofNat 64 j →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      readB s bBase k = Bcur →
      ∃ sf : State,
        GuardedRunsLe regions s sf (1 + rem * 24) (1 + rem * 24) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 51) ∧
        sf.getReg .x5 = BitVec.ofNat 64 i ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf bBase (bBase + 8 * (k * k)) ∧
        readB sf bBase k = fun r c =>
          if r.val = i ∧ j ≤ c.val then Bcur c r
          else if c.val = i ∧ j ≤ r.val then Bcur c r
          else Bcur r c := by
  have hb_lt := hb.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro j s Bcur hjrem hij hpc hx5 hx6 hx8 hx19 hx27 hB
    obtain ⟨sf, r1, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := s) (idx := 36) (target := 51) (by omega) hpc dec_36 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6, hx8, bv64_bge_true_of_ge (by omega : k ≤ j) (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (60 : BitVec 13) = BitVec.ofNat 13 60 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 36) (target := 51) (off := 60) (by decide) (by decide)))
    refine ⟨sf, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpcf,
      (hrf .x5).trans hx5, fun r _ => hrf r, MemOnlyIn.of_mem_eq hmf _ _, ?_⟩
    funext r c
    simp only [show ¬(j ≤ c.val) by omega, show ¬(j ≤ r.val) by omega, and_false, ite_false]
    rw [← hB]; unfold readB; simp [rdW, MachineState.getMem, hmf]
  | succ rem' ih =>
    intro j s Bcur hjrem hij hpc hx5 hx6 hx8 hx19 hx27 hB
    have hjk : j < k := by omega
    have hwij := hb.word (bAddr_idx_lt hik hjk)
    have hwji := hb.word (bAddr_idx_lt hjk hik)
    have hrij := hb.toRead.word (bAddr_idx_lt hik hjk)
    have hrji := hb.toRead.word (bAddr_idx_lt hjk hik)
    rw [← bAddr_eq_base_add] at hwij hwji hrij hrji
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s) (idx := 36) (target := 37) (by omega) hpc dec_36 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6, hx8, bv64_bge_false_of_lt hjk (by omega)]; simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 36))
    obtain ⟨a2, ra2, hpca2, hma2, hx7_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 37) (rd := .x7) (val := BitVec.ofNat 64 (i * (8 * k))) (by omega) hpca1 dec_37 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra1 .x5).trans hx5, (hra1 .x27).trans hx27, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 38) (rd := .x28) (val := BitVec.ofNat 64 (8 * j)) (by omega) hpca2 dec_38 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x6 (by decide)).trans ((hra1 .x6).trans hx6), bv64_slli3_m (by omega)]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx7_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 39) (rd := .x7) (val := BitVec.ofNat 64 (i * (8 * k) + 8 * j)) (by omega) hpca3 dec_39 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x7 (by decide)).trans hx7_a2, hx28_a3, bv64_add]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx7_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 40) (rd := .x7) (val := BitVec.ofNat 64 (bAddr bBase k i j)) (by omega) hpca4 dec_40 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x19 (by decide)).trans ((hra3 .x19 (by decide)).trans ((hra2 .x19 (by decide)).trans ((hra1 .x19).trans hx19))), hx7_a4, bv64_add]; rfl) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 41) (rd := .x28) (val := BitVec.ofNat 64 (j * (8 * k))) (by omega) hpca5 dec_41 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x6 (by decide)).trans ((hra4 .x6 (by decide)).trans ((hra3 .x6 (by decide)).trans ((hra2 .x6 (by decide)).trans ((hra1 .x6).trans hx6)))), (hra5 .x27 (by decide)).trans ((hra4 .x27 (by decide)).trans ((hra3 .x27 (by decide)).trans ((hra2 .x27 (by decide)).trans ((hra1 .x27).trans hx27)))), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx29_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 42) (rd := .x29) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpca6 dec_42 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x5 (by decide)).trans ((hra5 .x5 (by decide)).trans ((hra4 .x5 (by decide)).trans ((hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans ((hra1 .x5).trans hx5))))), bv64_slli3_m (by omega)]) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx28_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 43) (rd := .x28) (val := BitVec.ofNat 64 (j * (8 * k) + 8 * i)) (by omega) hpca7 dec_43 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x28 (by decide)).trans hx28_a6, hx29_a7, bv64_add]) (by decide)
    obtain ⟨a9, ra9, hpca9, hma9, hx28_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 44) (rd := .x28) (val := BitVec.ofNat 64 (bAddr bBase k j i)) (by omega) hpca8 dec_44 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra8 .x19 (by decide)).trans ((hra7 .x19 (by decide)).trans ((hra6 .x19 (by decide)).trans ((hra5 .x19 (by decide)).trans ((hra4 .x19 (by decide)).trans ((hra3 .x19 (by decide)).trans ((hra2 .x19 (by decide)).trans ((hra1 .x19).trans hx19))))))), hx28_a8, bv64_add]; rfl) (by decide)
    have hx7_a9 : a9.getReg .x7 = BitVec.ofNat 64 (bAddr bBase k i j) :=
      (hra9 .x7 (by decide)).trans ((hra8 .x7 (by decide)).trans ((hra7 .x7 (by decide)).trans ((hra6 .x7 (by decide)).trans hx7_a5)))
    obtain ⟨a10, ra10, hpca10, hma10, hx29_a10, hra10⟩ := step_ld_ex (regions := regions) (s := a9) (idx := 45) (addr := bAddr bBase k i j) (by omega) hpca9 dec_45 (by rw [hx7_a9, sext12_zero, BitVec.add_zero]) hrij.1 hrij.2.1 hrij.2.2 (by decide)
    obtain ⟨a11, ra11, hpca11, hma11, hx30_a11, hra11⟩ := step_ld_ex (regions := regions) (s := a10) (idx := 46) (addr := bAddr bBase k j i) (by omega) hpca10 dec_46 (by rw [(hra10 .x28 (by decide)).trans hx28_a9, sext12_zero, BitVec.add_zero]) hrji.1 hrji.2.1 hrji.2.2 (by decide)
    obtain ⟨a12, ra12, hpca12, hwra12, hfra12, hra12⟩ := step_sd_ex (regions := regions) (s := a11) (idx := 47) (addr := bAddr bBase k i j) (by omega) hpca11 dec_47 (by rw [(hra11 .x7 (by decide)).trans ((hra10 .x7 (by decide)).trans hx7_a9), sext12_zero, BitVec.add_zero]) hwij.1 hwij.2.1 hwij.2.2
    obtain ⟨a13, ra13, hpca13, hwra13, hfra13, hra13⟩ := step_sd_ex (regions := regions) (s := a12) (idx := 48) (addr := bAddr bBase k j i) (by omega) hpca12 dec_48 (by rw [(hra12 .x28).trans ((hra11 .x28 (by decide)).trans ((hra10 .x28 (by decide)).trans hx28_a9)), sext12_zero, BitVec.add_zero]) hwji.1 hwji.2.1 hwji.2.2
    have hma11_s : a11.mem = s.mem := hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))
    have hcs_a13 : ∀ r, (IsCalleeSaved r ∨ r = .x5 ∨ r = .x6) → a13.getReg r = s.getReg r := fun r hr => by
      have hn : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by
        rcases hr with hr | rfl | rfl
        · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · decide
        · decide
      exact (hra13 r).trans ((hra12 r).trans ((hra11 r hn.2.2.2).trans ((hra10 r hn.2.2.1).trans ((hra9 r hn.2.1).trans ((hra8 r hn.2.1).trans ((hra7 r hn.2.2.1).trans ((hra6 r hn.2.1).trans ((hra5 r hn.1).trans ((hra4 r hn.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.1).trans (hra1 r))))))))))))
    obtain ⟨a14, ra14, hpca14, hma14, hx6_a14, hra14⟩ := step_alu_ex (regions := regions) (s := a13) (idx := 49) (rd := .x6) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpca13 dec_49 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_a13 .x6 (Or.inr (Or.inr rfl))).trans hx6, bv64_add_one (by omega)]) (by decide)
    obtain ⟨a15, ra15, hpca15, hma15, hra15⟩ := step_j_ex (regions := regions) (s := a14) (idx := 50) (target := 36) (by omega) hpca14 dec_50 (pc_jal_bwd (off := 2097096) (by decide) (by decide) (by omega) (by decide))
    have hma15_a13 : a15.mem = a13.mem := hma15.trans hma14
    have hmem_a15 : MemOnlyIn s a15 bBase (bBase + 8 * (k * k)) := fun a ha hd => by
      have h1 := bAddr_idx_lt hik hjk; have h2 := bAddr_idx_lt hjk hik
      have hne1 : a ≠ bAddr bBase k i j := by rw [bAddr_eq_base_add]; omega
      have hne2 : a ≠ bAddr bBase k j i := by rw [bAddr_eq_base_add]; omega
      rw [show rdW a15 a = rdW a13 a by simp [rdW, MachineState.getMem, hma15_a13],
          hfra13 a ha hne2, hfra12 a ha hne1]
      simp [rdW, MachineState.getMem, hma11_s]
    let Bnext : Fin k → Fin k → Int := fun r c =>
      if r.val = i ∧ c.val = j then Bcur ⟨j, hjk⟩ ⟨i, hik⟩
      else if r.val = j ∧ c.val = i then Bcur ⟨i, hik⟩ ⟨j, hjk⟩
      else Bcur r c
    have hB_a15 : readB a15 bBase k = Bnext := by
      funext r c
      have hlt_rc : bAddr bBase k r.val c.val < 2 ^ 64 := by
        have := bAddr_idx_lt r.isLt c.isLt; rw [bAddr_eq_base_add]; omega
      have hne_ij_ji : bAddr bBase k i j ≠ bAddr bBase k j i :=
        bAddr_ne_of_ne hjk hik (Or.inl (by omega))
      unfold readB; dsimp only [Bnext]
      rw [show rdW a15 (bAddr bBase k r.val c.val) = rdW a13 (bAddr bBase k r.val c.val) by
            simp [rdW, MachineState.getMem, hma15_a13]]
      by_cases h1 : r.val = i ∧ c.val = j
      · have hlt_ij : bAddr bBase k i j < 2 ^ 64 := by
          have := bAddr_idx_lt hik hjk; rw [bAddr_eq_base_add]; omega
        rw [ite_eq_left h1, h1.1, h1.2, hfra13 (bAddr bBase k i j) hlt_ij hne_ij_ji, hwra12, hx30_a11]
        have hma10_s : a10.mem = s.mem := hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))))
        rw [show rdW a10 (bAddr bBase k j i) = rdW s (bAddr bBase k j i) by simp [rdW, MachineState.getMem, hma10_s]]
        exact congrFun (congrFun hB ⟨j, hjk⟩) ⟨i, hik⟩
      · rw [ite_eq_right h1]
        by_cases h2 : r.val = j ∧ c.val = i
        · rw [ite_eq_left h2, h2.1, h2.2, hwra13, (hra12 .x29).trans ((hra11 .x29 (by decide)).trans hx29_a10)]
          have hma9_s : a9.mem = s.mem := hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))
          rw [show rdW a9 (bAddr bBase k i j) = rdW s (bAddr bBase k i j) by simp [rdW, MachineState.getMem, hma9_s]]
          exact congrFun (congrFun hB ⟨i, hik⟩) ⟨j, hjk⟩
        · rw [ite_eq_right h2]
          have hne1 : bAddr bBase k r.val c.val ≠ bAddr bBase k i j :=
            bAddr_ne_of_ne c.isLt hjk (by by_cases hr : r.val = i; exact Or.inr (by omega); exact Or.inl hr)
          have hne2 : bAddr bBase k r.val c.val ≠ bAddr bBase k j i :=
            bAddr_ne_of_ne c.isLt hik (by by_cases hr : r.val = j; exact Or.inr (by omega); exact Or.inl hr)
          rw [hfra13 (bAddr bBase k r.val c.val) hlt_rc hne2, hfra12 (bAddr bBase k r.val c.val) hlt_rc hne1,
              show rdW a11 (bAddr bBase k r.val c.val) = rdW s (bAddr bBase k r.val c.val) by simp [rdW, MachineState.getMem, hma11_s]]
          exact congrFun (congrFun hB r) c
    have hcs_a15 : ∀ r, IsCalleeSaved r → a15.getReg r = s.getReg r := fun r hr =>
      (hra15 r).trans ((hra14 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hcs_a13 r (Or.inl hr)))
    obtain ⟨sf, rrem, hpcf, hx5_f, hregf, hmemf, hBf⟩ :=
      ih (j + 1) a15 Bnext (by omega) (by omega) hpca15
        ((hra15 .x5).trans ((hra14 .x5 (by decide)).trans ((hcs_a13 .x5 (Or.inr (Or.inl rfl))).trans hx5)))
        ((hra15 .x6).trans hx6_a14)
        ((hcs_a15 .x8 (by simp [IsCalleeSaved])).trans hx8)
        ((hcs_a15 .x19 (by simp [IsCalleeSaved])).trans hx19)
        ((hcs_a15 .x27 (by simp [IsCalleeSaved])).trans hx27)
        hB_a15
    have r_step := GuardedRunsLe.of_exact ((((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14).thenDo ra15)
    refine ⟨sf, (r_step.thenDo rrem).mono (by rw [Nat.add_mul, one_mul]; omega)
      (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul]; omega),
      hpcf, hx5_f, fun r hr => (hregf r hr).trans (hcs_a15 r hr), hmem_a15.trans hmemf, ?_⟩
    rw [hBf]; funext r c
    dsimp only [Bnext]
    by_cases h1 : r.val = i ∧ j + 1 ≤ c.val
    · rw [ite_eq_left h1, ite_eq_left (show r.val = i ∧ j ≤ c.val by omega)]
      rw [ite_eq_right (show ¬(c.val = i ∧ r.val = j) by omega),
          ite_eq_right (show ¬(c.val = j ∧ r.val = i) by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : c.val = i ∧ j + 1 ≤ r.val
      · rw [ite_eq_left h2, ite_eq_right (show ¬(r.val = i ∧ j ≤ c.val) by omega),
            ite_eq_left (show c.val = i ∧ j ≤ r.val by omega)]
        rw [ite_eq_right (show ¬(c.val = i ∧ r.val = j) by omega),
            ite_eq_right (show ¬(c.val = j ∧ r.val = i) by omega)]
      · rw [ite_eq_right h2]
        by_cases h3 : r.val = i ∧ c.val = j
        · rw [ite_eq_left h3, ite_eq_left (show r.val = i ∧ j ≤ c.val by omega)]
          have hc : c = ⟨j, hjk⟩ := Fin.ext h3.2
          have hr : r = ⟨i, hik⟩ := Fin.ext h3.1
          rw [hc, hr]
        · rw [ite_eq_right h3]
          by_cases h4 : r.val = j ∧ c.val = i
          · rw [ite_eq_left h4, ite_eq_right (show ¬(r.val = i ∧ j ≤ c.val) by omega),
                ite_eq_left (show c.val = i ∧ j ≤ r.val by omega)]
            have hc : c = ⟨i, hik⟩ := Fin.ext h4.2
            have hr : r = ⟨j, hjk⟩ := Fin.ext h4.1
            rw [hc, hr]
          · rw [ite_eq_right h4, ite_eq_right (show ¬(r.val = i ∧ j ≤ c.val) by omega),
                ite_eq_right (show ¬(c.val = i ∧ j ≤ r.val) by omega)]

private theorem entry_tr_outer {regions : MemoryRegions} {bBase k : Nat}
    (hb : BufOk regions bBase (k * k) true) (hk16 : k ≤ 16) (Binit : Fin k → Fin k → Int) :
    ∀ (rem i : Nat) (s : State),
      i + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 34) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      readB s bBase k = (fun r c => if min r.val c.val < i then Binit c r else Binit r c) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (1 + rem * (8 + k * 24)) (1 + rem * (8 + k * 24)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 53) ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf bBase (bBase + 8 * (k * k)) ∧
        readB sf bBase k = fun r c => Binit c r := by
  intro rem
  induction rem with
  | zero =>
    intro i s hirem hpc hx5 hx8 hx19 hx27 hB
    obtain ⟨sf, r1, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := s) (idx := 34) (target := 53) (by omega) hpc dec_34 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx8, bv64_bge_true_of_ge (by omega : k ≤ i) (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (76 : BitVec 13) = BitVec.ofNat 13 76 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 34) (target := 53) (off := 76) (by decide) (by decide)))
    refine ⟨sf, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpcf,
      fun r _ => hrf r, MemOnlyIn.of_mem_eq hmf _ _, ?_⟩
    have hBeq : readB sf bBase k = readB s bBase k := by funext r c; unfold readB; simp [rdW, MachineState.getMem, hmf]
    rw [hBeq, hB]; funext r c
    rw [ite_eq_left (by have := r.isLt; have := c.isLt; omega)]
  | succ rem' ih =>
    intro i s hirem hpc hx5 hx8 hx19 hx27 hB
    have hik : i < k := by omega
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s) (idx := 34) (target := 35) (by omega) hpc dec_34 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx8, bv64_bge_false_of_lt hik (by omega)]; simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 34))
    obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 35) (rd := .x6) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpca1 dec_35 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra1 .x5).trans hx5, bv64_add_one (by omega)]) (by decide)
    have hma2_s : a2.mem = s.mem := hma2.trans hma1
    have hcs_a2 : ∀ r, IsCalleeSaved r → a2.getReg r = s.getReg r := fun r hr =>
      (hra2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hra1 r)
    obtain ⟨mid, rmid, hpcmid, hx5_mid, hregmid, hmemmid, hBmid⟩ :=
      entry_tr_inner hb hk16 hik (k - (i + 1)) (i + 1) a2 (fun r c => if min r.val c.val < i then Binit c r else Binit r c)
        (by omega) (by omega) hpca2 ((hra2 .x5 (by decide)).trans ((hra1 .x5).trans hx5)) hx6_a2
        ((hcs_a2 .x8 (by simp [IsCalleeSaved])).trans hx8)
        ((hcs_a2 .x19 (by simp [IsCalleeSaved])).trans hx19)
        ((hcs_a2 .x27 (by simp [IsCalleeSaved])).trans hx27)
        (by rw [← hB]; funext r c; unfold readB; simp [rdW, MachineState.getMem, hma2_s])
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := mid) (idx := 51) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpcmid dec_51 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_mid, bv64_add_one (by omega)]) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ := step_j_ex (regions := regions) (s := b1) (idx := 52) (target := 34) (by omega) hpcb1 dec_52 (pc_jal_bwd (off := 2097080) (by decide) (by decide) (by omega) (by decide))
    have hcs_b2 : ∀ r, IsCalleeSaved r → b2.getReg r = s.getReg r := fun r hr =>
      (hrb2 r).trans ((hrb1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hregmid r hr).trans (hcs_a2 r hr)))
    have hmb2_mid : b2.mem = mid.mem := hmb2.trans hmb1
    have hB_b2 : readB b2 bBase k = (fun r c => if min r.val c.val < i + 1 then Binit c r else Binit r c) := by
      have heq : readB b2 bBase k = readB mid bBase k := by funext r c; unfold readB; simp [rdW, MachineState.getMem, hmb2_mid]
      rw [heq, hBmid]; funext r c
      by_cases h1 : r.val = i ∧ i + 1 ≤ c.val
      · rw [ite_eq_left h1, ite_eq_left (by omega : min r.val c.val < i + 1),
            ite_eq_right (by omega : ¬(min c.val r.val < i))]
      · rw [ite_eq_right h1]
        by_cases h2 : c.val = i ∧ i + 1 ≤ r.val
        · rw [ite_eq_left h2, ite_eq_left (by omega : min r.val c.val < i + 1),
              ite_eq_right (by omega : ¬(min c.val r.val < i))]
        · rw [ite_eq_right h2]
          by_cases hlt : min r.val c.val < i
          · rw [ite_eq_left hlt, ite_eq_left (by omega : min r.val c.val < i + 1)]
          · rw [ite_eq_right hlt]
            by_cases heq_i : min r.val c.val = i
            · have hrc : r = c := Fin.ext (by omega)
              rw [hrc, ite_eq_left (by omega : min c.val c.val < i + 1)]
            · rw [ite_eq_right (by omega : ¬(min r.val c.val < i + 1))]
    obtain ⟨sf, rrem, hpcf, hregf, hmemf, hBf⟩ :=
      ih (i + 1) b2 (by omega) hpcb2 ((hrb2 .x5).trans hx5_b1)
        ((hcs_b2 .x8 (by simp [IsCalleeSaved])).trans hx8)
        ((hcs_b2 .x19 (by simp [IsCalleeSaved])).trans hx19)
        ((hcs_b2 .x27 (by simp [IsCalleeSaved])).trans hx27) hB_b2
    have r_all := (((GuardedRunsLe.of_exact (ra1.thenDo ra2)).thenDo rmid).thenDo (GuardedRunsLe.of_exact (rb1.thenDo rb2))).thenDo rrem
    have hmul_le : (k - (i + 1)) * 24 ≤ k * 24 := Nat.mul_le_mul_right 24 (by omega)
    exact ⟨sf, r_all.mono (by rw [Nat.add_mul, one_mul]; omega) (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul]; omega),
      hpcf, fun r hr => (hregf r hr).trans (hcs_b2 r hr),
      ((MemOnlyIn.of_mem_eq hma2_s _ _).trans (hmemmid.trans (MemOnlyIn.of_mem_eq hmb2_mid _ _))).trans hmemf, hBf⟩

private theorem entry_transpose {regions : MemoryRegions} {bBase k : Nat}
    (hb : BufOk regions bBase (k * k) true) (hk16 : k ≤ 16) (s : State) (Binit : Fin k → Fin k → Int)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 33))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (hB : readB s bBase k = Binit) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (2 + k * (8 + k * 24)) (2 + k * (8 + k * 24)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 53) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf bBase (bBase + 8 * (k * k)) ∧
      readB sf bBase k = fun r c => Binit c r := by
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 33) (rd := .x5) (val := 0#64) (by omega) hpc dec_33 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hcs_a1 : ∀ r, IsCalleeSaved r → a1.getReg r = s.getReg r := fun r hr =>
    hra1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  obtain ⟨sf, ro, hpcf, hrego, hmemo, hBf⟩ :=
    entry_tr_outer hb hk16 Binit k 0 a1 (by omega) hpca1 hx5_a1
      ((hcs_a1 .x8 (by simp [IsCalleeSaved])).trans hx8)
      ((hcs_a1 .x19 (by simp [IsCalleeSaved])).trans hx19)
      ((hcs_a1 .x27 (by simp [IsCalleeSaved])).trans hx27)
      (by funext r c; simp only [Nat.not_lt_zero, ite_false]; rw [← hB]; unfold readB; simp [rdW, MachineState.getMem, hma1])
  exact ⟨sf, ((GuardedRunsLe.of_exact ra1).thenDo ro).mono (by omega) (by simp only [instructionCycles]; omega),
    hpcf, fun r hr => (hrego r hr).trans (hcs_a1 r hr), (MemOnlyIn.of_mem_eq hma1 _ _).trans hmemo, hBf⟩

-- =====================================================================
-- 4. k = 1 fast path (53..59) and output matvec + halt (63..90)
-- =====================================================================

private theorem entry_k1_fast {regions : MemoryRegions} {bBase outBase : Nat}
    (hb : BufOk regions bBase 1 true) (hout : BufOk regions outBase 1 true)
    (s : State) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 53))
    (hx8 : s.getReg .x8 = 1#64) (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 outBase) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 6 6 ∧
      fetch Gen.image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧ sf.getReg .x10 = 0#64 ∧
      rdW sf outBase = rdW s bBase := by
  have hb0 := hb.toRead.word (show 0 < 1 by decide)
  have ho0 := hout.word (show 0 < 1 by decide)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 53) (rd := .x5) (val := 1#64) (by omega) hpc dec_53 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hra2⟩ := step_br_ex (regions := regions) (s := a1) (idx := 54) (target := 55) (by omega) hpca1 dec_54 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [(hra1 .x8 (by decide)).trans hx8, hx5_a1]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hpca1]; exact congrArg a1.setPC (pc_add4 54))
  obtain ⟨a3, ra3, hpca3, hma3, hx6_a3, hra3⟩ := step_ld_ex (regions := regions) (s := a2) (idx := 55) (addr := bBase) (by omega) hpca2 dec_55 (by rw [(hra2 .x19).trans ((hra1 .x19 (by decide)).trans hx19), sext12_zero, BitVec.add_zero]) (by simpa using hb0.1) (by simpa using hb0.2.1) (by simpa using hb0.2.2) (by decide)
  obtain ⟨a4, ra4, hpca4, hwra4, _, hra4⟩ := step_sd_ex (regions := regions) (s := a3) (idx := 56) (addr := outBase) (by omega) hpca3 dec_56 (by rw [(hra3 .x20 (by decide)).trans ((hra2 .x20).trans ((hra1 .x20 (by decide)).trans hx20)), sext12_zero, BitVec.add_zero]) (by simpa using ho0.1) (by simpa using ho0.2.1) (by simpa using ho0.2.2)
  obtain ⟨a5, ra5, hpca5, hma5, hx5_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 57) (rd := .x5) (val := 1#64) (by omega) hpca4 dec_57 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨sf, ra6, hpcf, hmf, hx10_f, hrf⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 58) (rd := .x10) (val := 0#64) (by omega) hpca5 dec_58 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have r_all := GuardedRunsLe.of_exact (((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6)
  refine ⟨sf, r_all.mono le_rfl (by simp only [instructionCycles]; omega),
    fetch_of_code Gen.image sf 59 (.base .ECALL) (by omega) hpcf dec_59,
    (hrf .x5 (by decide)).trans hx5_a5, hx10_f, ?_⟩
  rw [show rdW sf outBase = rdW a4 outBase by simp [rdW, MachineState.getMem, hmf, hma5],
      hwra4, hx6_a3]
  simp [rdW, MachineState.getMem, hma2, hma1]

private theorem entry_out_inner {regions : MemoryRegions} {bBase eBase k L r : Nat}
    {B : Fin k → Fin k → Int} {bx : Fin k → Int}
    (hb : BufOk regions bBase (k * k) false)
    (he : BufOk regions eBase ((5 * k + 1) * L) false)
    (hL12 : L = 12) (hk16 : k ≤ 16) (hrk : r < k)
    (hbx_bnd : ∀ t : Fin k, |bx t| ≤ 2 ^ 42) :
    ∀ (rem t : Nat) (acc : Int) (s : State),
      t + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 67) →
      s.getReg .x5 = BitVec.ofNat 64 r →
      s.getReg .x6 = BitVec.ofInt 64 acc →
      s.getReg .x7 = BitVec.ofNat 64 t →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x23 = BitVec.ofNat 64 eBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      readB s bBase k = B →
      readBestVec s eBase k L = bx →
      ∃ sf : State,
        GuardedRunsLe regions s sf (1 + rem * 28) (1 + rem * 28) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 83) ∧
        sf.mem = s.mem ∧
        sf.getReg .x5 = BitVec.ofNat 64 r ∧
        sf.getReg .x6 = BitVec.ofInt 64 (acc + ∑ u : Fin k, if t ≤ u.val then bx u * B u ⟨r, hrk⟩ else 0) ∧
        (∀ reg, IsCalleeSaved reg → sf.getReg reg = s.getReg reg) := by
  have hb_lt := hb.lt_pow64
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  intro rem
  induction rem with
  | zero =>
    intro t acc s htrem hpc hx5 hx6 hx7 hx8 hx18 hx19 hx23 hx27 hB hbx
    obtain ⟨sf, r1, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := s) (idx := 67) (target := 83) (by omega) hpc dec_67 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx8, bv64_bge_true_of_ge (by omega : k ≤ t) (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (64 : BitVec 13) = BitVec.ofNat 13 64 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 67) (target := 83) (off := 64) (by decide) (by decide)))
    refine ⟨sf, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpcf, hmf,
      (hrf .x5).trans hx5, ?_, fun reg _ => hrf reg⟩
    have hz : ∑ u : Fin k, (if t ≤ u.val then bx u * B u ⟨r, hrk⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => by rw [ite_eq_right (by omega)]
    rw [hz, add_zero]; exact (hrf .x6).trans hx6
  | succ rem' ih =>
    intro t acc s htrem hpc hx5 hx6 hx7 hx8 hx18 hx19 hx23 hx27 hB hbx
    have htk : t < k := by omega
    have hbe := (eAddr_buf he (show 1 * k + t < 5 * k + 1 by omega)).word (show 0 < L by omega)
    have hbb := hb.word (bAddr_idx_lt htk hrk)
    rw [← bAddr_eq_base_add] at hbb
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s) (idx := 67) (target := 68) (by omega) hpc dec_67 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx8, bv64_bge_false_of_lt htk (by omega)]; simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 67))
    obtain ⟨a2, ra2, hpca2, hma2, hx29_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 68) (rd := .x29) (val := 1#64) (by omega) hpca1 dec_68 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx29_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 69) (rd := .x29) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k) (by omega) hpca2 dec_69 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_a2, (hra2 .x8 (by decide)).trans ((hra1 .x8).trans hx8)]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx29_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 70) (rd := .x29) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpca3 dec_70 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_a3, (hra3 .x7 (by decide)).trans ((hra2 .x7 (by decide)).trans ((hra1 .x7).trans hx7))]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx29_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 71) (rd := .x29) (val := (BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpca4 dec_71 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_a4, (hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18).trans hx18)))]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 72) (rd := .x28) (val := BitVec.ofNat 64 (eAddr eBase k L 1 t)) (by omega) hpca5 dec_72 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x23 (by decide)).trans ((hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23).trans hx23)))), hx29_a5, bv64_eAddr_eq]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx28_a7, hra7⟩ := step_ld_ex (regions := regions) (s := a6) (idx := 73) (addr := eAddr eBase k L 1 t) (by omega) hpca6 dec_73 (by rw [hx28_a6, sext12_zero, BitVec.add_zero]) (by simpa using hbe.1) (by simpa using hbe.2.1) (by simpa using hbe.2.2) (by decide)
    have hpres7 : ∀ reg, (IsCalleeSaved reg ∨ reg = .x5 ∨ reg = .x6 ∨ reg = .x7) → a7.getReg reg = s.getReg reg := fun reg hreg => by
      have hn : reg ≠ .x28 ∧ reg ≠ .x29 := by
        rcases hreg with hr | rfl | rfl | rfl
        · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · decide
        · decide
        · decide
      exact (hra7 reg hn.1).trans ((hra6 reg hn.1).trans ((hra5 reg hn.2).trans ((hra4 reg hn.2).trans ((hra3 reg hn.2).trans ((hra2 reg hn.2).trans (hra1 reg))))))
    obtain ⟨a8, ra8, hpca8, hma8, hx29_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 74) (rd := .x29) (val := BitVec.ofNat 64 (t * (8 * k))) (by omega) hpca7 dec_74 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hpres7 .x7 (Or.inr (Or.inr (Or.inr rfl)))).trans hx7, (hpres7 .x27 (Or.inl (by simp [IsCalleeSaved]))).trans hx27, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨a9, ra9, hpca9, hma9, hx30_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 75) (rd := .x30) (val := BitVec.ofNat 64 (8 * r)) (by omega) hpca8 dec_75 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra8 .x5 (by decide)).trans ((hpres7 .x5 (Or.inr (Or.inl rfl))).trans hx5), bv64_slli3_m (by omega)]) (by decide)
    obtain ⟨a10, ra10, hpca10, hma10, hx29_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 76) (rd := .x29) (val := BitVec.ofNat 64 (t * (8 * k) + 8 * r)) (by omega) hpca9 dec_76 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra9 .x29 (by decide)).trans hx29_a8, hx30_a9, bv64_add]) (by decide)
    obtain ⟨a11, ra11, hpca11, hma11, hx29_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 77) (rd := .x29) (val := BitVec.ofNat 64 (bAddr bBase k t r)) (by omega) hpca10 dec_77 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra10 .x19 (by decide)).trans ((hra9 .x19 (by decide)).trans ((hra8 .x19 (by decide)).trans ((hpres7 .x19 (Or.inl (by simp [IsCalleeSaved]))).trans hx19))), hx29_a10, bv64_add]; rfl) (by decide)
    obtain ⟨a12, ra12, hpca12, hma12, hx29_a12, hra12⟩ := step_ld_ex (regions := regions) (s := a11) (idx := 78) (addr := bAddr bBase k t r) (by omega) hpca11 dec_78 (by rw [hx29_a11, sext12_zero, BitVec.add_zero]) hbb.1 hbb.2.1 hbb.2.2 (by decide)
    have hma11_s : a11.mem = s.mem := hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))
    have hma6_s : a6.mem = s.mem := hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))
    have hbx_w : a12.getReg .x28 = BitVec.ofInt 64 (bx ⟨t, htk⟩) := by
      rw [(hra12 .x28 (by decide)).trans ((hra11 .x28 (by decide)).trans ((hra10 .x28 (by decide)).trans ((hra9 .x28 (by decide)).trans ((hra8 .x28 (by decide)).trans hx28_a7)))),
          show rdW a6 (eAddr eBase k L 1 t) = rdW s (eAddr eBase k L 1 t) by simp [rdW, MachineState.getMem, hma6_s]]
      have hval : getS s (eAddr eBase k L 1 t) L = bx ⟨t, htk⟩ := congrFun hbx ⟨t, htk⟩
      have hbnd := hbx_bnd ⟨t, htk⟩
      exact rdW_toInt_of_getS (by omega) hval (by have : (2 : Int) ^ 30 < 2 ^ 63 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num); omega)
    have hB_w : a12.getReg .x29 = BitVec.ofInt 64 (B ⟨t, htk⟩ ⟨r, hrk⟩) := by
      rw [hx29_a12, show rdW a11 (bAddr bBase k t r) = rdW s (bAddr bBase k t r) by simp [rdW, MachineState.getMem, hma11_s]]
      have hval : (rdW s (bAddr bBase k t r)).toInt = B ⟨t, htk⟩ ⟨r, hrk⟩ := congrFun (congrFun hB ⟨t, htk⟩) ⟨r, hrk⟩
      rw [← hval, BitVec.ofInt_toInt]
    obtain ⟨a13, ra13, hpca13, hma13, hx28_a13, hra13⟩ := step_alu_ex (regions := regions) (s := a12) (idx := 79) (rd := .x28) (val := BitVec.ofInt 64 (bx ⟨t, htk⟩ * B ⟨t, htk⟩ ⟨r, hrk⟩)) (by omega) hpca12 dec_79 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hbx_w, hB_w, ← BitVec.ofInt_mul]) (by decide)
    have hpres13 : ∀ reg, (IsCalleeSaved reg ∨ reg = .x5 ∨ reg = .x6 ∨ reg = .x7) → a13.getReg reg = s.getReg reg := fun reg hreg => by
      have hn : reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
        rcases hreg with hr | rfl | rfl | rfl
        · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · decide
        · decide
        · decide
      exact (hra13 reg hn.1).trans ((hra12 reg hn.2.1).trans ((hra11 reg hn.2.1).trans ((hra10 reg hn.2.1).trans ((hra9 reg hn.2.2).trans ((hra8 reg hn.2.1).trans (hpres7 reg hreg))))))
    obtain ⟨a14, ra14, hpca14, hma14, hx6_a14, hra14⟩ := step_alu_ex (regions := regions) (s := a13) (idx := 80) (rd := .x6) (val := BitVec.ofInt 64 (acc + bx ⟨t, htk⟩ * B ⟨t, htk⟩ ⟨r, hrk⟩)) (by omega) hpca13 dec_80 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hpres13 .x6 (Or.inr (Or.inr (Or.inl rfl)))).trans hx6, hx28_a13, ← BitVec.ofInt_add]) (by decide)
    obtain ⟨a15, ra15, hpca15, hma15, hx7_a15, hra15⟩ := step_alu_ex (regions := regions) (s := a14) (idx := 81) (rd := .x7) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpca14 dec_81 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra14 .x7 (by decide)).trans ((hpres13 .x7 (Or.inr (Or.inr (Or.inr rfl)))).trans hx7), bv64_add_one (by omega)]) (by decide)
    obtain ⟨a16, ra16, hpca16, hma16, hra16⟩ := step_j_ex (regions := regions) (s := a15) (idx := 82) (target := 67) (by omega) hpca15 dec_82 (pc_jal_bwd (off := 2097092) (by decide) (by decide) (by omega) (by decide))
    have hma16_s : a16.mem = s.mem := hma16.trans (hma15.trans (hma14.trans (hma13.trans (hma12.trans hma11_s))))
    have hcs_a16 : ∀ reg, IsCalleeSaved reg → a16.getReg reg = s.getReg reg := fun reg hreg => by
      have hn : reg ≠ .x6 ∧ reg ≠ .x7 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hra16 reg).trans ((hra15 reg hn.2).trans ((hra14 reg hn.1).trans (hpres13 reg (Or.inl hreg))))
    obtain ⟨sf, rrem, hpcf, hmf, hx5_f, hx6_f, hregf⟩ :=
      ih (t + 1) (acc + bx ⟨t, htk⟩ * B ⟨t, htk⟩ ⟨r, hrk⟩) a16 (by omega) hpca16
        ((hra16 .x5).trans ((hra15 .x5 (by decide)).trans ((hra14 .x5 (by decide)).trans ((hpres13 .x5 (Or.inr (Or.inl rfl))).trans hx5))))
        ((hra16 .x6).trans ((hra15 .x6 (by decide)).trans hx6_a14))
        ((hra16 .x7).trans hx7_a15)
        ((hcs_a16 .x8 (by simp [IsCalleeSaved])).trans hx8)
        ((hcs_a16 .x18 (by simp [IsCalleeSaved])).trans hx18)
        ((hcs_a16 .x19 (by simp [IsCalleeSaved])).trans hx19)
        ((hcs_a16 .x23 (by simp [IsCalleeSaved])).trans hx23)
        ((hcs_a16 .x27 (by simp [IsCalleeSaved])).trans hx27)
        (by rw [← hB]; funext u v; unfold readB; simp [rdW, MachineState.getMem, hma16_s])
        (by rw [← hbx]; funext u; exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma16_s])
    have r_step := GuardedRunsLe.of_exact (((((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14).thenDo ra15).thenDo ra16)
    refine ⟨sf, (r_step.thenDo rrem).mono (by rw [Nat.add_mul, one_mul]; omega)
      (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul]; omega),
      hpcf, hmf.trans hma16_s, hx5_f, ?_, fun reg hreg => (hregf reg hreg).trans (hcs_a16 reg hreg)⟩
    rw [hx6_f]; congr 1
    have hsplit : ∑ u : Fin k, (if t ≤ u.val then bx u * B u ⟨r, hrk⟩ else 0) =
        bx ⟨t, htk⟩ * B ⟨t, htk⟩ ⟨r, hrk⟩ +
        ∑ u : Fin k, (if t + 1 ≤ u.val then bx u * B u ⟨r, hrk⟩ else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨t, htk⟩ : Fin k))]
      simp only [le_refl, ite_true]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨t, htk⟩ : Fin k))]
      simp only [show ¬(t + 1 ≤ t) by omega, ite_false, zero_add]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : u.val ≠ t := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
      by_cases h1 : t ≤ u.val
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    rw [hsplit]; ring

private theorem entry_out_outer {regions : MemoryRegions} {bBase outBase eBase k L : Nat}
    {B : Fin k → Fin k → Int} {bx : Fin k → Int}
    (hb : BufOk regions bBase (k * k) false)
    (hout : BufOk regions outBase k true)
    (he : BufOk regions eBase ((5 * k + 1) * L) false)
    (hL12 : L = 12) (hk16 : k ≤ 16)
    (hb_out : bBase + 8 * (k * k) ≤ outBase)
    (hout_e : outBase + 8 * k ≤ eBase)
    (hbx_bnd : ∀ t : Fin k, |bx t| ≤ 2 ^ 42) :
    ∀ (rem r : Nat) (s : State),
      r + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 64) →
      s.getReg .x5 = BitVec.ofNat 64 r →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x20 = BitVec.ofNat 64 outBase →
      s.getReg .x23 = BitVec.ofNat 64 eBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      readB s bBase k = B →
      readBestVec s eBase k L = bx →
      (∀ r' : Fin k, r'.val < r → rdW s (outBase + 8 * r'.val) = BitVec.ofInt 64 (∑ u : Fin k, bx u * B u r')) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (1 + rem * (12 + k * 28)) (1 + rem * (12 + k * 28)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 88) ∧
        (∀ r' : Fin k, rdW sf (outBase + 8 * r'.val) = BitVec.ofInt 64 (∑ u : Fin k, bx u * B u r')) := by
  have hout_lt := hout.lt_pow64
  have hb_lt := hb.lt_pow64
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  intro rem
  induction rem with
  | zero =>
    intro r s hrrem hpc hx5 hx8 hx18 hx19 hx20 hx23 hx27 _ _ hprev
    obtain ⟨sf, r1, hpcf, hmf, _⟩ := step_br_ex (regions := regions) (s := s) (idx := 64) (target := 88) (by omega) hpc dec_64 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx8, bv64_bge_true_of_ge (by omega : k ≤ r) (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (96 : BitVec 13) = BitVec.ofNat 13 96 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 64) (target := 88) (off := 96) (by decide) (by decide)))
    exact ⟨sf, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpcf, fun r' => by
      rw [show rdW sf (outBase + 8 * r'.val) = rdW s (outBase + 8 * r'.val) by simp [rdW, MachineState.getMem, hmf]]; exact hprev r' (by omega)⟩
  | succ rem' ih =>
    intro r s hrrem hpc hx5 hx8 hx18 hx19 hx20 hx23 hx27 hB hbx hprev
    have hrk : r < k := by omega
    have hwo := hout.word hrk
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s) (idx := 64) (target := 65) (by omega) hpc dec_64 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx8, bv64_bge_false_of_lt hrk (by omega)]; simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 64))
    obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 65) (rd := .x6) (val := BitVec.ofInt 64 0) (by omega) hpca1 dec_65 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; rfl) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx7_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 66) (rd := .x7) (val := 0#64) (by omega) hpca2 dec_66 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    have hma3_s : a3.mem = s.mem := hma3.trans (hma2.trans hma1)
    have hcs_a3 : ∀ reg, IsCalleeSaved reg → a3.getReg reg = s.getReg reg := fun reg hreg => by
      have hn : reg ≠ .x6 ∧ reg ≠ .x7 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hra3 reg hn.2).trans ((hra2 reg hn.1).trans (hra1 reg))
    obtain ⟨mid, rmid, hpcmid, hmmid, hx5_mid, hx6_mid, hregmid⟩ :=
      entry_out_inner (B := B) (bx := bx) hb he hL12 hk16 hrk hbx_bnd k 0 0 a3 (by omega) hpca3
        ((hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans ((hra1 .x5).trans hx5)))
        ((hra3 .x6 (by decide)).trans hx6_a2) hx7_a3
        ((hcs_a3 .x8 (by simp [IsCalleeSaved])).trans hx8)
        ((hcs_a3 .x18 (by simp [IsCalleeSaved])).trans hx18)
        ((hcs_a3 .x19 (by simp [IsCalleeSaved])).trans hx19)
        ((hcs_a3 .x23 (by simp [IsCalleeSaved])).trans hx23)
        ((hcs_a3 .x27 (by simp [IsCalleeSaved])).trans hx27)
        (by rw [← hB]; funext u v; unfold readB; simp [rdW, MachineState.getMem, hma3_s])
        (by rw [← hbx]; funext u; exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma3_s])
    have hx6_mid' : mid.getReg .x6 = BitVec.ofInt 64 (∑ u : Fin k, bx u * B u ⟨r, hrk⟩) := by
      simpa using hx6_mid
    have hmmid_s : mid.mem = s.mem := hmmid.trans hma3_s
    obtain ⟨b1, rb1, hpcb1, hmb1, hx28_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := mid) (idx := 83) (rd := .x28) (val := BitVec.ofNat 64 (8 * r)) (by omega) hpcmid dec_83 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_mid, bv64_slli3_m (by omega)]) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx28_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 84) (rd := .x28) (val := BitVec.ofNat 64 (outBase + 8 * r)) (by omega) hpcb1 dec_84 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb1 .x20 (by decide)).trans ((hregmid .x20 (by simp [IsCalleeSaved])).trans ((hcs_a3 .x20 (by simp [IsCalleeSaved])).trans hx20)), hx28_b1, bv64_add]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hwrb3, hfrb3, hrb3⟩ := step_sd_ex (regions := regions) (s := b2) (idx := 85) (addr := outBase + 8 * r) (by omega) hpcb2 dec_85 (by rw [hx28_b2, sext12_zero, BitVec.add_zero]) hwo.1 hwo.2.1 hwo.2.2
    obtain ⟨b4, rb4, hpcb4, hmb4, hx5_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 86) (rd := .x5) (val := BitVec.ofNat 64 (r + 1)) (by omega) hpcb3 dec_86 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb3 .x5).trans ((hrb2 .x5 (by decide)).trans ((hrb1 .x5 (by decide)).trans hx5_mid)), bv64_add_one (by omega)]) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hrb5⟩ := step_j_ex (regions := regions) (s := b4) (idx := 87) (target := 64) (by omega) hpcb4 dec_87 (pc_jal_bwd (off := 2097060) (by decide) (by decide) (by omega) (by decide))
    have hcs_b5 : ∀ reg, IsCalleeSaved reg → b5.getReg reg = s.getReg reg := fun reg hreg => by
      have hn : reg ≠ .x5 ∧ reg ≠ .x28 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrb5 reg).trans ((hrb4 reg hn.1).trans ((hrb3 reg).trans ((hrb2 reg hn.2).trans ((hrb1 reg hn.2).trans ((hregmid reg hreg).trans (hcs_a3 reg hreg))))))
    have hmb2_s : b2.mem = s.mem := hmb2.trans (hmb1.trans hmmid_s)
    have hmb5_b3 : b5.mem = b3.mem := hmb5.trans hmb4
    have hB_b5 : readB b5 bBase k = B := by
      rw [← hB]; funext u v; unfold readB
      have hidx := bAddr_idx_lt u.isLt v.isLt
      let a := bAddr bBase k u.val v.val
      change (rdW b5 a).toInt = (rdW s a).toInt
      rw [show rdW b5 a = rdW b3 a by simp [rdW, MachineState.getMem, hmb5_b3],
          hfrb3 a (by dsimp only [a]; rw [bAddr_eq_base_add]; omega) (by dsimp only [a]; rw [bAddr_eq_base_add]; omega)]
      simp [rdW, MachineState.getMem, hmb2_s]
    have hbx_b5 : readBestVec b5 eBase k L = bx := by
      rw [← hbx]; funext u; refine getS_congr fun l hl => ?_
      have hle := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + u.val < 5 * k + 1 by omega)
      have hge := eAddr_ge eBase k L 1 u.val
      let a := eAddr eBase k L 1 u.val + 8 * l
      change rdW b5 a = rdW s a
      rw [show rdW b5 a = rdW b3 a by simp [rdW, MachineState.getMem, hmb5_b3],
          hfrb3 a (by dsimp only [a]; omega) (by dsimp only [a]; omega)]
      simp [rdW, MachineState.getMem, hmb2_s]
    have hprev_b5 : ∀ r' : Fin k, r'.val < r + 1 → rdW b5 (outBase + 8 * r'.val) = BitVec.ofInt 64 (∑ u : Fin k, bx u * B u r') := fun r' hr' => by
      let a := outBase + 8 * r'.val
      change rdW b5 a = _
      rw [show rdW b5 a = rdW b3 a by simp [rdW, MachineState.getMem, hmb5_b3]]
      by_cases heq : r'.val = r
      · have hrf : r' = ⟨r, hrk⟩ := Fin.ext heq
        have ha : a = outBase + 8 * r := by dsimp only [a]; rw [heq]
        rw [ha, hrf, hwrb3, (hrb2 .x6 (by decide)).trans ((hrb1 .x6 (by decide)).trans hx6_mid')]
      · rw [hfrb3 a (by dsimp only [a]; omega) (by dsimp only [a]; omega),
            show rdW b2 a = rdW s a by simp [rdW, MachineState.getMem, hmb2_s]]
        exact hprev r' (by omega)
    obtain ⟨sf, rrem, hpcf, houtf⟩ :=
      ih (r + 1) b5 (by omega) hpcb5 ((hrb5 .x5).trans hx5_b4)
        ((hcs_b5 .x8 (by simp [IsCalleeSaved])).trans hx8)
        ((hcs_b5 .x18 (by simp [IsCalleeSaved])).trans hx18)
        ((hcs_b5 .x19 (by simp [IsCalleeSaved])).trans hx19)
        ((hcs_b5 .x20 (by simp [IsCalleeSaved])).trans hx20)
        ((hcs_b5 .x23 (by simp [IsCalleeSaved])).trans hx23)
        ((hcs_b5 .x27 (by simp [IsCalleeSaved])).trans hx27)
        hB_b5 hbx_b5 hprev_b5
    have r_all := (((GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3)).thenDo rmid).thenDo
      (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5))).thenDo rrem
    exact ⟨sf, r_all.mono (by rw [Nat.add_mul, one_mul]; omega)
      (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul]; omega), hpcf, houtf⟩

private theorem entry_output_and_halt {regions : MemoryRegions} {bBase outBase eBase k L : Nat}
    {B : Fin k → Fin k → Int} {bx : Fin k → Int}
    (hb : BufOk regions bBase (k * k) false)
    (hout : BufOk regions outBase k true)
    (he : BufOk regions eBase ((5 * k + 1) * L) false)
    (hL12 : L = 12) (hk16 : k ≤ 16)
    (hb_out : bBase + 8 * (k * k) ≤ outBase)
    (hout_e : outBase + 8 * k ≤ eBase)
    (hbx_bnd : ∀ t : Fin k, |bx t| ≤ 2 ^ 42) (s : State)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 63))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 outBase)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (hB : readB s bBase k = B)
    (hbx : readBestVec s eBase k L = bx) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (4 + k * (12 + k * 28)) (4 + k * (12 + k * 28)) ∧
      fetch Gen.image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧ sf.getReg .x10 = 0#64 ∧
      (∀ r' : Fin k, rdW sf (outBase + 8 * r'.val) = BitVec.ofInt 64 (∑ u : Fin k, bx u * B u r')) := by
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 63) (rd := .x5) (val := 0#64) (by omega) hpc dec_63 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hcs_a1 : ∀ reg, IsCalleeSaved reg → a1.getReg reg = s.getReg reg := fun reg hreg =>
    hra1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  obtain ⟨oSt, ro, hpco, houto⟩ :=
    entry_out_outer (B := B) (bx := bx) hb hout he hL12 hk16 hb_out hout_e hbx_bnd k 0 a1 (by omega) hpca1 hx5_a1
      ((hcs_a1 .x8 (by simp [IsCalleeSaved])).trans hx8)
      ((hcs_a1 .x18 (by simp [IsCalleeSaved])).trans hx18)
      ((hcs_a1 .x19 (by simp [IsCalleeSaved])).trans hx19)
      ((hcs_a1 .x20 (by simp [IsCalleeSaved])).trans hx20)
      ((hcs_a1 .x23 (by simp [IsCalleeSaved])).trans hx23)
      ((hcs_a1 .x27 (by simp [IsCalleeSaved])).trans hx27)
      (by rw [← hB]; funext u v; unfold readB; simp [rdW, MachineState.getMem, hma1])
      (by rw [← hbx]; funext u; exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma1])
      (fun r' hr' => by omega)
  obtain ⟨h1, rh1, hpch1, hmh1, hx5_h1, hrh1⟩ := step_alu_ex (regions := regions) (s := oSt) (idx := 88) (rd := .x5) (val := 1#64) (by omega) hpco dec_88 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨sf, rh2, hpcf, hmf, hx10_f, hrf⟩ := step_alu_ex (regions := regions) (s := h1) (idx := 89) (rd := .x10) (val := 0#64) (by omega) hpch1 dec_89 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have r_all := ((GuardedRunsLe.of_exact ra1).thenDo ro).thenDo (GuardedRunsLe.of_exact (rh1.thenDo rh2))
  exact ⟨sf, r_all.mono (by omega) (by simp only [instructionCycles]; omega),
    fetch_of_code Gen.image sf 90 (.base .ECALL) (by omega) hpcf dec_90,
    (hrf .x5 (by decide)).trans hx5_h1, hx10_f,
    fun r' => by rw [show rdW sf (outBase + 8 * r'.val) = rdW oSt (outBase + 8 * r'.val) by simp [rdW, MachineState.getMem, hmf, hmh1]]; exact houto r'⟩

-- =====================================================================
-- 5. Lattice membership and Blichfeldt Hermite-factor bridge
-- =====================================================================

private theorem inLattice_of_sameRowLat {k : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    {bx : Fin k → Int} (hlat : SameRowLat (fun i j => basis j i) B) :
    InLattice basis (fun r => ∑ j : Fin k, bx j * B j r) := by
  have hrow : ∀ j : Fin k, ∃ c : Fin k → Int, ∀ r : Fin k, B j r = ∑ t : Fin k, basis r t * c t := by
    intro j
    obtain ⟨c, hc⟩ := hlat.1 j
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩
  choose C hC using hrow
  refine ⟨fun t => ∑ j : Fin k, bx j * C j t, fun r => ?_⟩
  calc ∑ j : Fin k, bx j * B j r
      = ∑ j : Fin k, bx j * ∑ t : Fin k, basis r t * C j t :=
        Finset.sum_congr rfl fun j _ => by rw [hC j r]
    _ = ∑ j : Fin k, ∑ t : Fin k, basis r t * (bx j * C j t) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t : Fin k, ∑ j : Fin k, basis r t * (bx j * C j t) := Finset.sum_comm
    _ = ∑ t : Fin k, basis r t * ∑ j : Fin k, bx j * C j t :=
        Finset.sum_congr rfl fun t _ => (Finset.mul_sum ..).symm

private theorem qform_gramMat_eq_sqNorm {k : Nat} (B : Fin k → Fin k → Int) (bx : Fin k → Int) :
    qform (gramMat B) bx = squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) := by
  unfold qform squaredNorm gramMat
  simp only [Matrix.of_apply]
  have hL : (∑ i : Fin k, ∑ j : Fin k, bx i * (∑ r : Fin k, B i r * B j r) * bx j) =
      ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (bx i * B i r) * (bx j * B j r) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, bx i * (B i r * B j r) * bx j
        = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, bx i * (B i r * B j r) * bx j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, bx i * (B i r * B j r) * bx j :=
          Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (bx i * B i r) * (bx j * B j r) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- Blichfeldt (1914) squared Hermite bound for all `1 ≤ k ≤ 15`:
`(2 / π) * Γ(k/2 + 2)^(2/k) ≤ (1761 / 1000)^2`. -/
private theorem blichfeldt_dim15_bound {k : Nat} (hk1 : 1 ≤ k) (hk15 : k ≤ 15) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((1761 : ℝ) / 1000) ^ 2 := by
  by_cases hk8 : k ≤ 8
  · exact (blichfeldt_dim8_bound hk1 hk8).trans (by norm_num)
  have hpi6 : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hd : (2 / Real.pi) ≤ 2 / 3.141592 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi6.le
  have hsqrt_pi_le : Real.sqrt Real.pi ≤ 1.77246 := by
    have : Real.pi ≤ 1.77246 ^ 2 := by
      have := Real.pi_lt_d6; norm_num at this ⊢; linarith
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, this⟩
  have hG_half : ∀ m : Nat, Real.Gamma ((m : ℝ) + 1 / 2) =
      (∏ i ∈ Finset.range m, ((i : ℝ) + 1 / 2)) * Real.sqrt Real.pi := by
    intro m; induction m with
    | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Nat.cast_succ,
          show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
          Real.Gamma_add_one (by positivity), ih]
      ring
  have hG_nat : ∀ m : Nat, Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial
  have hrpow_odd : ∀ (g C : ℝ), 0 ≤ g → 0 ≤ C → g ≤ C ^ k →
      g ^ ((2 : ℝ) / (k : ℝ)) ≤ C ^ 2 := by
    intro g C hg hC hle
    have hpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have h1 : g ^ ((2 : ℝ) / (k : ℝ)) ≤ (C ^ k) ^ ((2 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow hg hle (by positivity)
    rw [← Real.rpow_natCast C k, ← Real.rpow_mul hC,
        show (k : ℝ) * ((2 : ℝ) / (k : ℝ)) = (2 : Nat) by field_simp; norm_num,
        Real.rpow_natCast] at h1
    exact h1
  have hrpow_even : ∀ (q : Nat) (hq : 2 * q = k) (g C : ℝ), 0 ≤ g → 0 ≤ C → g ≤ C ^ q →
      g ^ ((2 : ℝ) / (k : ℝ)) ≤ C := by
    intro q hq g C hg hC hle
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have h1 : g ^ ((2 : ℝ) / (k : ℝ)) ≤ (C ^ q) ^ ((2 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow hg hle (by positivity)
    have hk_eq : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq.symm
    rw [← Real.rpow_natCast C q, ← Real.rpow_mul hC,
        show (q : ℝ) * ((2 : ℝ) / (k : ℝ)) = 1 by rw [hk_eq]; field_simp,
        Real.rpow_one] at h1
    exact h1
  have hk9 : 9 ≤ k := by omega
  interval_cases k
  · -- k = 9
    have hG : Real.Gamma (((9 : Nat) : ℝ) / 2 + 2) = (10395 / 64 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((9 : Nat) : ℝ) / 2 + 2 = (6 : Nat) + 1 / 2 by norm_num, hG_half 6]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((10395 / 64 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((9 : Nat) : ℝ)) ≤ (1.877 : ℝ) ^ 2 :=
      hrpow_odd _ 1.877 (by positivity) (by norm_num) (by
        have : (10395 / 64 : ℝ) * Real.sqrt Real.pi ≤ (10395 / 64 : ℝ) * 1.77246 := by nlinarith [hsqrt_pi_le]
        have : (10395 / 64 : ℝ) * 1.77246 ≤ (1.877 : ℝ) ^ 9 := by norm_num
        linarith)
    calc (2 / Real.pi) * ((10395 / 64 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((9 : Nat) : ℝ))
        ≤ (2 / 3.141592) * (1.877 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1761 : ℝ) / 1000) ^ 2 := by norm_num
  · -- k = 10
    have hG : Real.Gamma (((10 : Nat) : ℝ) / 2 + 2) = 720 := by
      rw [show ((10 : Nat) : ℝ) / 2 + 2 = (6 : Nat) + 1 by norm_num, hG_nat 6]; norm_num [Nat.factorial]
    rw [hG]
    have h1 : (720 : ℝ) ^ ((2 : ℝ) / ((10 : Nat) : ℝ)) ≤ 3.727920 :=
      hrpow_even 5 rfl 720 3.727920 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * (720 : ℝ) ^ ((2 : ℝ) / ((10 : Nat) : ℝ))
        ≤ (2 / 3.141592) * 3.727920 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1761 : ℝ) / 1000) ^ 2 := by norm_num
  · -- k = 11
    have hG : Real.Gamma (((11 : Nat) : ℝ) / 2 + 2) = (135135 / 128 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((11 : Nat) : ℝ) / 2 + 2 = (7 : Nat) + 1 / 2 by norm_num, hG_half 7]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((135135 / 128 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((11 : Nat) : ℝ)) ≤ (1.984 : ℝ) ^ 2 :=
      hrpow_odd _ 1.984 (by positivity) (by norm_num) (by
        have : (135135 / 128 : ℝ) * Real.sqrt Real.pi ≤ (135135 / 128 : ℝ) * 1.77246 := by nlinarith [hsqrt_pi_le]
        have : (135135 / 128 : ℝ) * 1.77246 ≤ (1.984 : ℝ) ^ 11 := by norm_num
        linarith)
    calc (2 / Real.pi) * ((135135 / 128 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((11 : Nat) : ℝ))
        ≤ (2 / 3.141592) * (1.984 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1761 : ℝ) / 1000) ^ 2 := by norm_num
  · -- k = 12
    have hG : Real.Gamma (((12 : Nat) : ℝ) / 2 + 2) = 5040 := by
      rw [show ((12 : Nat) : ℝ) / 2 + 2 = (7 : Nat) + 1 by norm_num, hG_nat 7]; norm_num [Nat.factorial]
    rw [hG]
    have h1 : (5040 : ℝ) ^ ((2 : ℝ) / ((12 : Nat) : ℝ)) ≤ 4.140681 :=
      hrpow_even 6 rfl 5040 4.140681 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * (5040 : ℝ) ^ ((2 : ℝ) / ((12 : Nat) : ℝ))
        ≤ (2 / 3.141592) * 4.140681 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1761 : ℝ) / 1000) ^ 2 := by norm_num
  · -- k = 13
    have hG : Real.Gamma (((13 : Nat) : ℝ) / 2 + 2) = (2027025 / 256 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((13 : Nat) : ℝ) / 2 + 2 = (8 : Nat) + 1 / 2 by norm_num, hG_half 8]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((2027025 / 256 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((13 : Nat) : ℝ)) ≤ (2.085 : ℝ) ^ 2 :=
      hrpow_odd _ 2.085 (by positivity) (by norm_num) (by
        have : (2027025 / 256 : ℝ) * Real.sqrt Real.pi ≤ (2027025 / 256 : ℝ) * 1.77246 := by nlinarith [hsqrt_pi_le]
        have : (2027025 / 256 : ℝ) * 1.77246 ≤ (2.085 : ℝ) ^ 13 := by norm_num
        linarith)
    calc (2 / Real.pi) * ((2027025 / 256 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((13 : Nat) : ℝ))
        ≤ (2 / 3.141592) * (2.085 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1761 : ℝ) / 1000) ^ 2 := by norm_num
  · -- k = 14
    have hG : Real.Gamma (((14 : Nat) : ℝ) / 2 + 2) = 40320 := by
      rw [show ((14 : Nat) : ℝ) / 2 + 2 = (8 : Nat) + 1 by norm_num, hG_nat 8]; norm_num [Nat.factorial]
    rw [hG]
    have h1 : (40320 : ℝ) ^ ((2 : ℝ) / ((14 : Nat) : ℝ)) ≤ 4.549164 :=
      hrpow_even 7 rfl 40320 4.549164 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * (40320 : ℝ) ^ ((2 : ℝ) / ((14 : Nat) : ℝ))
        ≤ (2 / 3.141592) * 4.549164 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1761 : ℝ) / 1000) ^ 2 := by norm_num
  · -- k = 15
    have hG : Real.Gamma (((15 : Nat) : ℝ) / 2 + 2) = (34459425 / 512 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((15 : Nat) : ℝ) / 2 + 2 = (9 : Nat) + 1 / 2 by norm_num, hG_half 9]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have h1 : ((34459425 / 512 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((15 : Nat) : ℝ)) ≤ (2.180 : ℝ) ^ 2 :=
      hrpow_odd _ 2.180 (by positivity) (by norm_num) (by
        have : (34459425 / 512 : ℝ) * Real.sqrt Real.pi ≤ (34459425 / 512 : ℝ) * 1.77246 := by nlinarith [hsqrt_pi_le]
        have : (34459425 / 512 : ℝ) * 1.77246 ≤ (2.180 : ℝ) ^ 15 := by norm_num
        linarith)
    calc (2 / Real.pi) * ((34459425 / 512 : ℝ) * Real.sqrt Real.pi) ^ ((2 : ℝ) / ((15 : Nat) : ℝ))
        ≤ (2 / 3.141592) * (2.180 : ℝ) ^ 2 := mul_le_mul hd h1 (by positivity) (by norm_num)
      _ ≤ ((1761 : ℝ) / 1000) ^ 2 := by norm_num

private theorem hermite_bound_dim16 {k : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    {bx : Fin k → Int} (hk1 : 1 ≤ k) (hk16 : k ≤ 16) (hdet : basis.det ≠ 0)
    (hlat : SameRowLat (fun i j => basis j i) B)
    (hmin : ∀ y : Fin k → Int, y ≠ 0 → qform (gramMat B) bx ≤ qform (gramMat B) y) :
    HermiteLengthBound gammaNumerator gammaDenominator basis (fun r => ∑ j : Fin k, bx j * B j r) := by
  let A : Matrix (Fin k) (Fin k) ℝ := basis.map (Int.cast : Int → ℝ)
  have hmap : A.det = (basis.det : ℝ) := ((Int.castRingHom ℝ).map_det basis).symm
  have hdetA : A.det ≠ 0 := by rw [hmap]; exact Int.cast_ne_zero.mpr hdet
  have hex : ∃ c : Fin k → Int, c ≠ 0 ∧
      ∑ i : Fin k, (A.mulVec (fun j => (c j : ℝ)) i) ^ 2 ≤
        ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 * |A.det| ^ ((2 : ℝ) / (k : ℝ)) := by
    by_cases hk16_eq : k = 16
    · subst hk16_eq
      obtain ⟨c, hc_ne, hc_le⟩ :=
        HermiteSVP.CohnElkies.Certs.exists_short_vector_dim16_1761_1000 A hdetA
      refine ⟨c, hc_ne, ?_⟩
      simpa only [HermiteSVP.CohnElkies.vecSqNorm, gammaNumerator, gammaDenominator,
        Nat.cast_ofNat] using hc_le
    · have hk15 : k ≤ 15 := by omega
      obtain ⟨c, hc_ne, hblich⟩ := HermiteSVP.Blichfeldt.blichfeldt_svp_sq hk1 A hdetA
      have hgam : (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
          ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 := by
        unfold gammaNumerator gammaDenominator; exact blichfeldt_dim15_bound hk1 hk15
      refine ⟨c, hc_ne, hblich.trans (mul_le_mul_of_nonneg_right hgam (by positivity))⟩
  obtain ⟨c, hc_ne, hshort⟩ := hex
  -- Express w = basis * c as an integer row-combination of B via hlat.2
  choose D hD using hlat.2
  let y : Fin k → Int := fun t => ∑ j : Fin k, c j * D j t
  have hw_eq : ∀ r : Fin k, ∑ j : Fin k, basis r j * c j = ∑ t : Fin k, y t * B t r := fun r => by
    calc ∑ j : Fin k, basis r j * c j
        = ∑ j : Fin k, c j * (∑ t : Fin k, D j t * B t r) :=
          Finset.sum_congr rfl fun j _ => by rw [mul_comm, ← hD j r]
      _ = ∑ j : Fin k, ∑ t : Fin k, (c j * D j t) * B t r :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin k, ∑ j : Fin k, (c j * D j t) * B t r := Finset.sum_comm
      _ = ∑ t : Fin k, y t * B t r :=
          Finset.sum_congr rfl fun t _ => (Finset.sum_mul ..).symm
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hmul0 : A.mulVec (fun j => (c j : ℝ)) = 0 := by
      funext r
      have hr : ∑ j : Fin k, basis r j * c j = 0 := by
        rw [hw_eq r, hy0]; simp
      simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have : (∑ j : Fin k, (basis r j : ℝ) * (c j : ℝ)) = ((∑ j : Fin k, basis r j * c j : Int) : ℝ) := by
        push_cast; rfl
      rw [this, hr, Int.cast_zero]
    let A_lin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
      Matrix.toLin' A |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
    have hc0 : (fun j : Fin k => (c j : ℝ)) = 0 := A_lin.injective (by change A.mulVec _ = A_lin 0; rw [hmul0, map_zero])
    exact hc_ne (funext fun j => Int.cast_eq_zero.mp (congrFun hc0 j))
  have hsq_le_int : squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) ≤
      squaredNorm (fun r => ∑ j : Fin k, basis r j * c j) := by
    rw [← qform_gramMat_eq_sqNorm B bx]
    have hwy : squaredNorm (fun r => ∑ j : Fin k, basis r j * c j) = qform (gramMat B) y := by
      rw [qform_gramMat_eq_sqNorm B y]; unfold squaredNorm
      exact Finset.sum_congr rfl fun r _ => by dsimp only; rw [hw_eq r]
    rw [hwy]; exact hmin y hy_ne
  have hsq_cast : (squaredNorm (fun r => ∑ j : Fin k, basis r j * c j) : ℝ) =
      ∑ i : Fin k, (A.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
    unfold squaredNorm
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [A, Matrix.mulVec, dotProduct]
  have hdet_eq : |A.det| = (|basis.det| : ℝ) := by rw [hmap, ← Int.cast_abs]
  have hsq_real : (squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) : ℝ) ≤
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    have h1 : (squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) : ℝ) ≤
        (squaredNorm (fun r => ∑ j : Fin k, basis r j * c j) : ℝ) := by exact_mod_cast hsq_le_int
    have hrhs_sq : ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 =
        ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (|basis.det| : ℝ))]
      congr 2; push_cast; ring
    rw [hrhs_sq]
    rw [hdet_eq] at hshort
    exact h1.trans (hsq_cast.le.trans hshort)
  unfold HermiteLengthBound
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_real⟩

-- =====================================================================
-- 6. Memoized ellipsoid row + cycle bound check for all 1 ≤ k ≤ 16
-- =====================================================================

private def ellipRowStep (fresh tryLeaf tryInt tailUp j : Nat) (prev : List Nat) : List Nat :=
  List.ofFn fun (m : Fin (j + 3)) =>
    let base := if m.val = 0 then fresh + tailUp else 0
    let cPrev (t : Nat) : Nat := prev.getD t 0 + if t = 0 then tryInt else 0
    let term0 := if m.val < j + 2 then cPrev m.val else 0
    let term1 := if 1 ≤ m.val ∧ m.val - 1 < j + 2 then
      natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum (m.val - 1) * cPrev (m.val - 1))
        (1000 * wallisDen (m.val - 1))
    else 0
    base + term0 + term1

private def ellipRow (fresh tryLeaf tryInt tailUp : Nat) : Nat → List Nat
  | 0 => [fresh + tailUp + tryLeaf, 2 * tryLeaf]
  | j + 1 => ellipRowStep fresh tryLeaf tryInt tailUp j (ellipRow fresh tryLeaf tryInt tailUp j)

private theorem getD_ofFn {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (m : Nat) (hm : m < n) (d : α) :
    (List.ofFn f).getD m d = f ⟨m, hm⟩ := by
  simp [List.getD, List.getElem?_ofFn, hm]

private theorem ellipCoeff_eq_ellipRow (fresh tryLeaf tryInt tailUp : Nat) :
    ∀ (j m : Nat), m < j + 2 →
      ellipCoeff fresh tryLeaf tryInt tailUp j m = (ellipRow fresh tryLeaf tryInt tailUp j).getD m 0 := by
  intro j
  induction j with
  | zero =>
    intro m hm
    interval_cases m <;> rfl
  | succ j ih =>
    intro m hm
    rw [ellipRow, ellipRowStep, getD_ofFn _ m hm]
    simp only [ellipCoeff]
    congr 1
    · congr 1
      by_cases hlt : m < j + 2
      · simp only [hlt, ite_true, ih m hlt]
      · simp only [hlt, ite_false]
    · by_cases h1 : 1 ≤ m ∧ m - 1 < j + 2
      · simp only [h1, ite_true, ih (m - 1) h1.2]
      · simp only [h1, ite_false]

private theorem sum_range_getD_eq_list_sum (l : List Nat) :
    ∑ m ∈ Finset.range l.length, l.getD m 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    congr 1

private theorem cEnEllip_eq_ellipRow (k L j : Nat) :
    cEnEllip k L j =
      (ellipRow (cEnFresh k L) (cEnTry1 k L + cEnTry2 L + cEnLeaf k L + cEnStep L)
        (cEnTry1 k L + cEnTry2 L + 8 + cEnStep L) ((24 + 14 + 10 * L) + cEnUp L) j).sum := by
  unfold cEnEllip
  let r := ellipRow (cEnFresh k L) (cEnTry1 k L + cEnTry2 L + cEnLeaf k L + cEnStep L)
    (cEnTry1 k L + cEnTry2 L + 8 + cEnStep L) ((24 + 14 + 10 * L) + cEnUp L) j
  have hlen : r.length = j + 2 := by
    cases j with
    | zero => rfl
    | succ j' => simp [r, ellipRow, ellipRowStep]
  have hcongr : ∑ m ∈ Finset.range (j + 2),
      ellipCoeff (cEnFresh k L) (cEnTry1 k L + cEnTry2 L + cEnLeaf k L + cEnStep L)
        (cEnTry1 k L + cEnTry2 L + 8 + cEnStep L) ((24 + 14 + 10 * L) + cEnUp L) j m =
      ∑ m ∈ Finset.range r.length, r.getD m 0 := by
    rw [hlen]
    exact Finset.sum_congr rfl fun m hm => ellipCoeff_eq_ellipRow _ _ _ _ j m (Finset.mem_range.mp hm)
  rw [hcongr]
  exact sum_range_getD_eq_list_sum r

set_option maxRecDepth 100000 in
private theorem total_cycles_le_bound {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16) :
    400 + (2 + k * (8 + k * 24)) + 2 + 1 + 1 +
      (7 + (2 * 26400 + 15) * cLllIter k 12) +
      (7 + (2 * 35000 + 15) * cLllIter k 12) +
      1 + cBareiss k 12 + 1 + cEnum k 12 + (4 + k * (12 + k * 28)) + 1 + 6 ≤ cycleBound := by
  unfold cEnum
  rw [cEnEllip_eq_ellipRow]
  unfold cLllIter cBareiss cSrStep cLov cLov1 cLov2 cRdiv
  interval_cases k <;> decide

-- =====================================================================
-- 7. Top-level RiscvPrefixCertificate for dim-16
-- =====================================================================

set_option maxHeartbeats 0 in
/-- One image and one budget cover every admitted dimension `1 ≤ k ≤ p ≤ 16`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide,
    by rw [show image = Gen.image from rfl]; simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; omega, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hk16 : k ≤ 16 := by omega
  have hp1 : 1 ≤ p := by omega
  have hp16 : p ≤ 16 := hpn
  have iw := inputLimbs_eq_one hp1 hp16
  have ow := outputLimbs_eq_one hp1 hp16
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 256 := Nat.mul_le_mul hk16 hk16
  constructor
  · unfold DimensionLayoutValid
    refine ⟨?_, ?_, ?_⟩
    · rw [show image = Gen.image from rfl, hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · unfold fixedSpaceBits inputBytes outputBytes WORD_BITS spaceBound
      rw [show image = Gen.image from rfl, iw, ow, hbyte]; omega
    · unfold dimensionRegions riscvDimensionOutputBase inputBytes outputBytes fixedSpaceBits
        DIMENSION_INPUT_BASE WORD_BITS spaceBound Riscv.dataBase MEMORY_BYTES
      rw [show image = Gen.image from rfl, iw, ow, hbyte, Gen.image_data_empty]
      simp only [List.length_nil, Nat.sub_zero]; omega
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    obtain ⟨hdet, hfit⟩ := input
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let bBase := DIMENSION_INPUT_BASE + 8
    let outBase := riscvDimensionOutputBase p k
    let sb := outBase + 8 * k
    let tb := sb + 256
    let eBase := tb + 48 * 96
    let mBase := eBase + (5 * k + 1) * 96
    let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
    have hlay := layout_bufs hk hkp hp16
    obtain ⟨hout_reg, hsb_reg, hscr_len, hb, hout, hscr⟩ := hlay
    have hscr_lt := hscr.lt_pow64
    have hB_init : readB s0 bBase k = fun i j => basis i j := readB_initial basis hk hkp hp16 hfit
    have hpc0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0) := rfl
    have ha0 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by
      simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
    have ha1 : s0.getReg .x11 = BitVec.ofNat 64 outBase := by
      simp [s0, riscvDimensionInitial, outBase, dimensionRegions, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
    have ha2 : s0.getReg .x12 = BitVec.ofNat 64 k := by
      simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
    have ha5 : s0.getReg .x15 = BitVec.ofNat 64 sb := by
      have : (dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator).scratch.1 = sb := hsb_reg
      simp [s0, riscvDimensionInitial, this, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
    -- Step 1: entry_init (0..32 -> 33)
    obtain ⟨s1, r1, hpcs1, hx8_1, hx9_1, hx18_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hx26_1, hx27_1, hmem1, htz24_1, htz12_1, hto12_1⟩ :=
      entry_init hk hk16 hscr hpc0 ha0 ha1 ha2 ha5
    have hb_out : bBase + 8 * (k * k) ≤ outBase := by
      unfold outBase riscvDimensionOutputBase inputBytes bBase; rw [iw]; omega
    have hB1 : readB s1 bBase k = fun i j => basis i j := by
      rw [← hB_init]; funext i j; unfold readB
      have := bAddr_idx_lt i.isLt j.isLt
      exact congrArg BitVec.toInt (hmem1.rdW_eq (by rw [bAddr_eq_base_add]; unfold bBase DIMENSION_INPUT_BASE; omega)
        (Or.inl (by rw [bAddr_eq_base_add]; omega)))
    -- Step 2: entry_transpose (33..52 -> 53)
    obtain ⟨s2, r2, hpcs2, hcs2, hmem2, hB2⟩ :=
      entry_transpose hb hk16 s1 (fun i j => basis i j) hpcs1 hx8_1 hx19_1 hx27_1 hB1
    let B0 : Fin k → Fin k → Int := fun i j => basis j i
    have hdecode : ∀ (sf : State) (r : Fin k),
        riscvDimensionOutput p k gammaNumerator gammaDenominator sf r = (rdW sf (outBase + 8 * r.val)).toInt := by
      intro sf r
      simp [riscvDimensionOutput, ow, decodeSigned, rdW, outBase]
    -- Step 3: k = 1 fast path vs k ≥ 2 full solver
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨sf, r_k1, hfetch, hx5, hx10, hout_f⟩ :=
        entry_k1_fast hb hout s2 hpcs2
          ((hcs2 .x8 (by simp [IsCalleeSaved])).trans hx8_1)
          ((hcs2 .x19 (by simp [IsCalleeSaved])).trans hx19_1)
          ((hcs2 .x20 (by simp [IsCalleeSaved])).trans hx20_1)
      have hhalt := (r1.thenDo (r2.thenDo r_k1)).halt_success (W := cycleBound)
        (by unfold cycleBound; omega) (by unfold cycleBound; omega) hfetch hx5 hx10
      refine ⟨hhalt.1, ?_, hhalt.2.2.trans (by omega)⟩
      change HermiteShortVector gammaNumerator gammaDenominator basis
        (riscvDimensionOutput p 1 gammaNumerator gammaDenominator (Riscv.execute Gen.image cycleBound s0 (some regions)).state)
      rw [hhalt.2.1]
      have hv0 : riscvDimensionOutput p 1 gammaNumerator gammaDenominator sf 0 = basis 0 0 := by
        rw [hdecode sf 0]
        simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
        rw [hout_f]
        have h0 := congrFun (congrFun hB2 0) 0
        simpa [readB, bAddr] using h0
      have hdet1 : basis.det = basis 0 0 := Matrix.det_fin_one basis
      refine ⟨?_, ?_, ?_⟩
      · intro hz; have := congrFun hz 0; rw [hv0] at this; exact hdet (hdet1.trans this)
      · refine ⟨fun _ => 1, fun i => ?_⟩
        have hi : i = 0 := Fin.eq_zero i; subst hi; rw [hv0]; simp
      · unfold HermiteLengthBound squaredNorm
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hv0, hdet1]
        have hsq : Real.sqrt (((basis 0 0) ^ 2 : Int) : ℝ) = |(basis 0 0 : ℝ)| := by
          push_cast; exact Real.sqrt_sq_eq_abs _
        rw [hsq, show ((1 : Nat) : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one]
        have h1 : (1 : ℝ) ≤ (gammaNumerator : ℝ) / (gammaDenominator : ℝ) := by
          unfold gammaNumerator gammaDenominator; norm_num
        have h2 : 0 ≤ |(basis 0 0 : ℝ)| := abs_nonneg _
        calc |(basis 0 0 : ℝ)| = 1 * |(basis 0 0 : ℝ)| := (one_mul _).symm
          _ ≤ (gammaNumerator : ℝ) / (gammaDenominator : ℝ) * |(basis 0 0 : ℝ)| :=
              mul_le_mul_of_nonneg_right h1 h2
    · have hk2 : 2 ≤ k := by omega
      -- Step 3a: branch 53..54 -> 60
      obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 53) (rd := .x5) (val := 1#64) (by omega) hpcs2 dec_53 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
      have hx8_b1 : b1.getReg .x8 = BitVec.ofNat 64 k := (hrb1 .x8 (by decide)).trans ((hcs2 .x8 (by simp [IsCalleeSaved])).trans hx8_1)
      have hne_k1 : BitVec.ofNat 64 k ≠ 1#64 := fun he => by
        have := congrArg BitVec.toNat he; rw [bv64_toNat_eq (by omega)] at this; simp at this; omega
      obtain ⟨s3, rb2, hpcs3, hmb2, hrb2⟩ := step_br_ex (regions := regions) (s := b1) (idx := 54) (target := 60) (by omega) hpcb1 dec_54 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx8_b1, hx5_b1, bne_iff_ne.mpr hne_k1]; simp only [ite_true, hpcb1]
            rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
            exact congrArg b1.setPC (pc_branch_fwd (idx := 54) (target := 60) (off := 24) (by decide) (by decide)))
      have hcs3 : ∀ r, IsCalleeSaved r → s3.getReg r = s1.getReg r := fun r hr =>
        (hrb2 r).trans ((hrb1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hcs2 r hr))
      have hms3_s2 : s3.mem = s2.mem := hmb2.trans hmb1
      have hB3 : readB s3 bBase k = B0 := by
        dsimp only [B0, bBase]; rw [← hB2]; funext i j; unfold readB; simp [rdW, MachineState.getMem, hms3_s2]
      have htz24_3 : getS s3 (tb + 28 * 96) 24 = 0 :=
        (getS_congr fun l hl => by
          rw [show rdW s3 (tb + 28 * 96 + 8 * l) = rdW s2 (tb + 28 * 96 + 8 * l) by simp [rdW, MachineState.getMem, hms3_s2]]
          exact hmem2.rdW_eq (by omega) (Or.inr (by omega))).trans htz24_1
      have htz12_3 : getS s3 (tb + 28 * 96) 12 = 0 :=
        (getS_congr fun l hl => by
          rw [show rdW s3 (tb + 28 * 96 + 8 * l) = rdW s2 (tb + 28 * 96 + 8 * l) by simp [rdW, MachineState.getMem, hms3_s2]]
          exact hmem2.rdW_eq (by omega) (Or.inr (by omega))).trans htz12_1
      have hto12_3 : getS s3 (tb + 30 * 96) 12 = 1 :=
        (getS_congr fun l hl => by
          rw [show rdW s3 (tb + 30 * 96 + 8 * l) = rdW s2 (tb + 30 * 96 + 8 * l) by simp [rdW, MachineState.getMem, hms3_s2]]
          exact hmem2.rdW_eq (by omega) (Or.inr (by omega))).trans hto12_1
      -- Sub-buffers from hscr (sb + 8 * off), L = 12 limbs (96 B per slot)
      have hhdr : HdrOk regions sb := bufOk_of_eq (hscr.sub (off := 0) (n := 32) (by omega)) (by ring)
      have h_ta : BufOk regions tb (2 * 12) true := bufOk_of_eq (hscr.sub (off := 32) (n := 24) (by omega)) (by omega)
      have h_tb : BufOk regions (tb + 2 * (8 * 12)) (2 * 12) true := bufOk_of_eq (hscr.sub (off := 56) (n := 24) (by omega)) (by omega)
      have h_tq : BufOk regions (tb + 4 * (8 * 12)) (2 * 12) true := bufOk_of_eq (hscr.sub (off := 80) (n := 24) (by omega)) (by omega)
      have h_tr : BufOk regions (tb + 6 * (8 * 12)) (3 * 12) true := bufOk_of_eq (hscr.sub (off := 104) (n := 36) (by omega)) (by omega)
      have h_sa : BufOk regions (tb + 9 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 140) (n := 12) (by omega)) (by omega)
      have h_sb_b : BufOk regions (tb + 10 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 152) (n := 12) (by omega)) (by omega)
      have h_tsc : BufOk regions (tb + 11 * (8 * 12)) (2 * 12) true := bufOk_of_eq (hscr.sub (off := 164) (n := 24) (by omega)) (by omega)
      have h_tsd : BufOk regions (tb + 13 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 188) (n := 12) (by omega)) (by omega)
      have h_tse : BufOk regions (tb + 14 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 200) (n := 12) (by omega)) (by omega)
      have h_tsf : BufOk regions (tb + 15 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 212) (n := 12) (by omega)) (by omega)
      have h_best : BufOk regions (tb + 16 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 224) (n := 12) (by omega)) (by omega)
      have h_num : BufOk regions (tb + 17 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 236) (n := 12) (by omega)) (by omega)
      have h_rad : BufOk regions (tb + 18 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 248) (n := 12) (by omega)) (by omega)
      have h_sj : BufOk regions (tb + 19 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 260) (n := 12) (by omega)) (by omega)
      have h_rhs : BufOk regions (tb + 20 * (8 * 12)) (2 * 12) true := bufOk_of_eq (hscr.sub (off := 272) (n := 24) (by omega)) (by omega)
      have h_qf : BufOk regions (tb + 22 * (8 * 12)) (2 * 12) true := bufOk_of_eq (hscr.sub (off := 296) (n := 24) (by omega)) (by omega)
      have h_cand : BufOk regions (tb + 25 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 332) (n := 12) (by omega)) (by omega)
      have h_c2 : BufOk regions (tb + 26 * (8 * 12)) (2 * 12) true := bufOk_of_eq (hscr.sub (off := 344) (n := 24) (by omega)) (by omega)
      have h_tzero : BufOk regions (tb + 28 * (8 * 12)) (2 * 12) false :=
        (bufOk_of_eq (hscr.sub (off := 368) (n := 24) (by omega)) (by omega)).toRead
      have h_tone : BufOk regions (tb + 30 * (8 * 12)) 12 false :=
        (bufOk_of_eq (hscr.sub (off := 392) (n := 12) (by omega)) (by omega)).toRead
      have h_tdm : BufOk regions (tb + 31 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 404) (n := 12) (by omega)) (by omega)
      have h_dm1 : BufOk regions (tb + 32 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 416) (n := 12) (by omega)) (by omega)
      have h_mim : BufOk regions (tb + 33 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 428) (n := 12) (by omega)) (by omega)
      have h_mjm : BufOk regions (tb + 34 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 440) (n := 12) (by omega)) (by omega)
      have h_llld : BufOk regions (tb + 36 * (8 * 12)) (2 * 12) true := bufOk_of_eq (hscr.sub (off := 464) (n := 24) (by omega)) (by omega)
      have h_lllr : BufOk regions (tb + 38 * (8 * 12)) (2 * 12) true := bufOk_of_eq (hscr.sub (off := 488) (n := 24) (by omega)) (by omega)
      have h_bars : BufOk regions (tb + 40 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 512) (n := 12) (by omega)) (by omega)
      have h_tdent : BufOk regions (tb + 42 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 536) (n := 12) (by omega)) (by omega)
      have h_t2num : BufOk regions (tb + 43 * (8 * 12)) (2 * 12) true := bufOk_of_eq (hscr.sub (off := 548) (n := 24) (by omega)) (by omega)
      have h_lo : BufOk regions (tb + 45 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 572) (n := 12) (by omega)) (by omega)
      have h_hi : BufOk regions (tb + 46 * (8 * 12)) 12 true := bufOk_of_eq (hscr.sub (off := 584) (n := 12) (by omega)) (by omega)
      have he_buf : BufOk regions eBase ((5 * k + 1) * 12) true :=
        bufOk_of_eq (hscr.sub (off := 608) (n := (5 * k + 1) * 12) (by omega)) (by omega)
      have hm_buf : BufOk regions mBase (k * (k + 1) / 2 * 12) true := by
        have hk_tri : k * (k + 1) / 2 ≤ 136 := by
          have : k * (k + 1) ≤ 272 := Nat.mul_le_mul hk16 (show k + 1 ≤ 17 by omega); omega
        exact bufOk_of_eq (hscr.sub (off := 608 + (5 * k + 1) * 12) (n := k * (k + 1) / 2 * 12) (by omega))
          (by dsimp only [mBase, eBase, tb]; ring)
      -- Input row norm bound: rowSqQ B0 r ≤ 2^44
      have hdet0 : (Matrix.of B0).det ≠ 0 := by
        have ht : Matrix.of B0 = basis.transpose := rfl
        rw [ht, Matrix.det_transpose]; exact hdet
      have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 44 := fun r hr => by
        rw [rowSqQ_eq_sum]
        have hbits := entryBits_le_20 hp1 hp16
        have hterm : ∀ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ (2 : ℚ) ^ 40 := fun c => by
          have hm : (basis c ⟨r, hr⟩).natAbs < 2 ^ 20 :=
            (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by omega) hbits)
          have hq : |(basis c ⟨r, hr⟩ : ℚ)| ≤ (2 : ℚ) ^ 20 := by
            have : |basis c ⟨r, hr⟩| ≤ (2 : Int) ^ 20 := by
              rw [Int.abs_eq_natAbs]; exact_mod_cast hm.le
            exact_mod_cast this
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hq 2
          rw [sq_abs] at hsq
          exact hsq.trans (by norm_num)
        calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
            ≤ ∑ _c : Fin k, (2 : ℚ) ^ 40 := Finset.sum_le_sum fun c _ => hterm c
          _ = (k : ℚ) * (2 : ℚ) ^ 40 := by simp
          _ ≤ 16 * (2 : ℚ) ^ 40 := mul_le_mul_of_nonneg_right (by exact_mod_cast hk16) (by positivity)
          _ = (2 : ℚ) ^ 44 := by norm_num
      -- Step 3b: trampoline, then the 85/100 first pass and 99/100 second pass.
      obtain ⟨tr0, rt0, hpctr0, hmtr0, hrtr0⟩ := step_j_ex (regions := regions) (s := s3) (idx := 60) (target := lbl_tramp_stage1) (by omega) hpcs3 dec_60 (pc_jal_fwd (off := 7344) (by decide) (by simp [lbl_tramp_stage1]))
      obtain ⟨tr1, rt1, hpctr1, hmtr1, hx25_tr1, hrtr1⟩ := step_alu_ex (regions := regions) (s := tr0) (idx := 1896) (rd := .x25) (val := 85#64) (by omega) hpctr0 dec_1896 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨call85, rc85, hpcc85, hmcc85, hx1_c85, hrc85⟩ := step_jal_ex (regions := regions) (s := tr1) (idx := 1897) (target := lbl_lll_run) (by omega) hpctr1 dec_1897 (pc_jal_bwd (off := 2093572) (by decide) (by decide) (by omega) (by decide)) (by decide)
      have hmj1 : call85.mem = s3.mem := hmcc85.trans (hmtr1.trans (hmtr0.trans rfl))
      have hcs_call85 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → call85.getReg r = s1.getReg r := by
        intro r hr hx1 hx25
        exact (hrc85 r hx1).trans ((hrtr1 r hx25).trans ((hrtr0 r).trans (hcs3 r hr)))
      have hx25_call85 : call85.getReg .x25 = BitVec.ofNat 64 85 := by
        exact (hrc85 .x25 (by decide)).trans hx25_tr1
      have hx26_call85 : call85.getReg .x26 = BitVec.ofNat 64 100 :=
        (hcs_call85 .x26 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx26_1
      have hB_j1 : readB call85 bBase k = B0 := by rw [← hB3]; funext i j; unfold readB; simp [rdW, MachineState.getMem, hmj1]
      have hgs0 : ∀ t (ht : t < k), gsSqQ B0 t ht ≤ (2 : ℚ) ^ 44 := fun t ht => by
        have h1 := rowSqQ_eq_bStar_sum B0 hdet0 ht
        have hnn : 0 ≤ ∑ l : Fin t, gsMuQ B0 t l.val ht (by omega) ^ 2 * gsSqQ B0 l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
        linarith [hrows0 t ht]
      have hphi0 : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ 5280 := by
        exact_mod_cast (lllPhi_le_2p5280 B0 hdet0 hk16 hgs0)
      have hcap85Q : (2 : ℚ) ^ 5280 * (85 : ℚ) ^ 26400 < (100 : ℚ) ^ 26400 := by
        exact_mod_cast pow85_cap_26400
      have hbudget85 : ((85 : ℚ) / 100) ^ 26400 * (lllPhi (gramMat B0) : ℚ) < 1 := by
        have hfac : 0 ≤ ((85 : ℚ) / 100) ^ 26400 := by positivity
        calc
          ((85 : ℚ) / 100) ^ 26400 * (lllPhi (gramMat B0) : ℚ)
              ≤ ((85 : ℚ) / 100) ^ 26400 * (2 : ℚ) ^ 5280 :=
                mul_le_mul_of_nonneg_left hphi0 hfac
          _ = ((85 : ℚ) ^ 26400 * (2 : ℚ) ^ 5280) / (100 : ℚ) ^ 26400 := by rw [div_pow]; ring
          _ < 1 := (div_lt_one (by positivity)).2 (by rw [mul_comm]; exact hcap85Q)
      obtain ⟨sL1, rL1, hpcsL1, hcsL1, hmemL1, hlatL1, hdetSqL1, hdetL1, hgsL1, hredL1, hlovL1, hrowsL1⟩ :=
        run_lll_run_generic (dn := 85) (maxSwaps := 26400) hb hm_buf h_ta h_tb h_tq h_tr h_sa h_sb_b h_tsc h_tsd h_tse h_tsf h_tone
          h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars h_tdent h_t2num hhdr rfl hk hk16 (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inr (by dsimp only [mBase, eBase, tb]; omega))
          (Or.inr (by dsimp only [mBase, eBase, tb]; omega))
          (Or.inr (by dsimp only [tb]; omega))
          (by rw [hB_j1]; exact hdet0) (by rw [hB_j1]; exact hgs0)
          (by rw [hB_j1]; intro r hr; exact (hrows0 r hr).trans (by norm_num))
          (by norm_num : 85 ≤ 85) (by norm_num : 85 < 100)
          (1 : ℚ)
          (by intro Bcur _ hdet; exact_mod_cast (show (1 : Int) ≤ lllPhi (gramMat Bcur) from by have := lllPhi_pos Bcur hdet; omega))
          (by rw [hB_j1]; exact hbudget85)
          ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmj1]).trans hto12_3)
          hpcc85 hx1_c85
          ((hcs_call85 .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx8_1)
          ((hcs_call85 .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx9_1)
          ((hcs_call85 .x18 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx18_1)
          ((hcs_call85 .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx19_1)
          ((hcs_call85 .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx21_1)
          ((hcs_call85 .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx22_1)
          ((hcs_call85 .x24 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx24_1)
          hx25_call85 hx26_call85
          ((hcs_call85 .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx27_1)
      have hnot_lll_to_L1 : ∀ l, l < 12 → ¬(tb + 30 * 96 + 8 * l = sb ∨ LLLMod bBase mBase k 12 sb tb (tb + 30 * 96 + 8 * l)) := by
        intro l hl; simp only [LLLMod, LLLHdr, BareissHdr, InRange]
        rintro (h|h|h|h|h|h|h|h) <;> (dsimp only [mBase, eBase, tb] at *; omega)
      have hto12_L1 : getS sL1 (tb + 30 * 96) 12 = 1 :=
        (getS_congr fun l hl => (hmemL1 _ (by omega) (hnot_lll_to_L1 l hl)).trans (by simp [rdW, MachineState.getMem, hmj1])).trans hto12_3
      obtain ⟨tr2, rt2, hpctr2, hmtr2, hx25_tr2, hrtr2⟩ := step_alu_ex (regions := regions) (s := sL1) (idx := 1898) (rd := .x25) (val := 99#64) (by omega) hpcsL1 dec_1898 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨call99, rc99, hpcc99, hmcc99, hx1_c99, hrc99⟩ := step_jal_ex (regions := regions) (s := tr2) (idx := 1899) (target := lbl_lll_run) (by omega) hpctr2 dec_1899 (pc_jal_bwd (off := 2093564) (by decide) (by decide) (by omega) (by decide)) (by decide)
      have hcs_call99 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → call99.getReg r = s1.getReg r := by
        intro r hr hx1 hx25
        exact (hrc99 r hx1).trans ((hrtr2 r hx25).trans ((hcsL1 r hr).trans (hcs_call85 r hr hx1 hx25)))
      have hx25_call99 : call99.getReg .x25 = BitVec.ofNat 64 99 := by
        exact (hrc99 .x25 (by decide)).trans hx25_tr2
      have hx26_call99 : call99.getReg .x26 = BitVec.ofNat 64 100 :=
        (hcs_call99 .x26 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx26_1
      have hgsL1_rows : ∀ t (ht : t < k), gsSqQ (readB sL1 bBase k) t ht ≤ (2 : ℚ) ^ 44 := hgsL1
      have hrowsL1_rows : ∀ r (hr : r < k), rowSqQ (readB sL1 bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44 := hrowsL1
      let B1 : Fin k → Fin k → Int := readB sL1 bBase k
      have hlat_stage1 : SameRowLat B0 B1 := by
         dsimp only [B1]
         rw [hB_j1] at hlatL1
         exact hlatL1
      have hdet_stage1 : (Matrix.of B1).det ≠ 0 := by simpa [B1] using hdetL1
      have hrowL1 : HermiteSVP.Compose.LLLRedRow 85 100 B1 := {
        hden := by norm_num
        hdel := by norm_num
        hred := by intro i hi hik; simpa only [Nat.sub_add_cancel hi] using hredL1 i (i - 1) hi hik (by omega)
        hlov := hlovL1
      }
      have hL1 : HermiteSVP.Compose.IsLLLReduced ((85 : ℚ) / 100) (Matrix.of B1).transpose :=
        HermiteSVP.Compose.isLLLReduced_of_LLLRedRow B1 hdet_stage1 hrowL1
          (by intro i j hji hik; exact hredL1 i j (by omega) hik hji)
      have hmemL_total : MemExcept s3 sL1 (fun a => a = sb ∨ LLLMod bBase mBase k 12 sb tb a) := by
        exact (MemExcept.of_mem_eq hmj1 _).trans hmemL1
      have hto12_call99 : getS call99 (tb + 30 * 96) 12 = 1 := by
        exact (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmcc99, hmtr2]).trans hto12_L1
      have hB_call_eq : readB call99 bBase k = B1 := by
        dsimp only [B1]
        funext i j; unfold readB; simp [rdW, MachineState.getMem, hmcc99, hmtr2]
      let phiMin : ℚ := (((5 : ℚ) / 3) ^ 680)⁻¹ * (lllPhi (gramMat B1) : ℚ)
      have hphiMin : ∀ Bcur, SameRowLat (readB call99 bBase k) Bcur →
          (Matrix.of Bcur).det ≠ 0 → phiMin ≤ (lllPhi (gramMat Bcur) : ℚ) := by
        intro Bcur hlat hdet
        dsimp [phiMin]
        rw [hB_call_eq] at hlat
        exact HermiteSVP.ProgressiveLLL.dim16_lllPhi_sameRowLat_lower hk16 B1 Bcur
          hdet_stage1 hdet hlat hL1
      have hbudget99 : ((99 : ℚ) / 100) ^ 35000 *
          (lllPhi (gramMat (readB call99 bBase k)) : ℚ) < phiMin := by
        rw [hB_call_eq]
        dsimp [phiMin]
        exact mul_lt_mul_of_pos_right HermiteSVP.Gen.pow99_35000_lt_inv_pow53_680
          (by exact_mod_cast lllPhi_pos B1 hdet_stage1)
      obtain ⟨sL_call, rL, hpcsL_call, hcsL_call, hmemL_call, hlatL_call, hdetSqL_call, hdetL_call, hgsL_call, hredL, hlovL, hrowsL_call⟩ :=
        run_lll_run_generic (dn := 99) (maxSwaps := 35000) hb hm_buf h_ta h_tb h_tq h_tr h_sa h_sb_b h_tsc h_tsd h_tse h_tsf h_tone
          h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars h_tdent h_t2num hhdr rfl hk hk16 (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inr (by dsimp only [mBase, eBase, tb]; omega))
          (Or.inr (by dsimp only [mBase, eBase, tb]; omega))
          (Or.inr (by dsimp only [tb]; omega))
          (by rw [hB_call_eq]; exact hdet_stage1)
          (by rw [hB_call_eq]; exact hgsL1_rows)
          (by rw [hB_call_eq]; exact hrowsL1_rows)
          (by norm_num : 85 ≤ 99) (by norm_num : 99 < 100)
          phiMin hphiMin hbudget99
          hto12_call99 hpcc99 hx1_c99
          ((hcs_call99 .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx8_1)
          ((hcs_call99 .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx9_1)
          ((hcs_call99 .x18 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx18_1)
          ((hcs_call99 .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx19_1)
          ((hcs_call99 .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx21_1)
          ((hcs_call99 .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx22_1)
          ((hcs_call99 .x24 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx24_1)
          hx25_call99 hx26_call99
          ((hcs_call99 .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx27_1)
      have hmemL_pre : MemExcept s3 sL_call (fun a => a = sb ∨ LLLMod bBase mBase k 12 sb tb a) := by
        exact hmemL_total.trans ((MemExcept.of_mem_eq (hmcc99.trans hmtr2) _).trans hmemL_call)
      obtain ⟨sL, rBack, hpcsL, hmemBack, hrBack⟩ :=
        step_j_ex (regions := regions) (s := sL_call) (idx := 1900) (target := 61) (by omega) hpcsL_call dec_1900
          (pc_jal_bwd (off := 2089796) (by decide) (by decide) (by omega) (by decide))
      have hcs_sL : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sL.getReg r = s1.getReg r := fun r hr hx1 hx25 =>
        (hrBack r).trans ((hcsL_call r hr).trans (hcs_call99 r hr hx1 hx25))
      have hmemL : MemExcept s3 sL (fun a => a = sb ∨ LLLMod bBase mBase k 12 sb tb a) :=
        hmemL_pre.trans (MemExcept.of_mem_eq hmemBack _)
      have hB_back : readB sL bBase k = readB sL_call bBase k := by
        funext i j; unfold readB; simp [rdW, MachineState.getMem, hmemBack]
      have hlat : SameRowLat B0 (readB sL bBase k) := by
        rw [hB_back]
        exact sameRowLat_trans hlat_stage1 (by rw [← hB_call_eq]; exact hlatL_call)
      have hdetL : (Matrix.of (readB sL bBase k)).det ≠ 0 := by rw [hB_back]; exact hdetL_call
      have hgsL : ∀ t (ht : t < k), gsSqQ (readB sL bBase k) t ht ≤ (2 : ℚ) ^ 44 := by
        intro t ht; rw [hB_back]; exact hgsL_call t ht
      have hrowsL : ∀ r (hr : r < k), rowSqQ (readB sL bBase k) r hr ≤ 5 * (2 : ℚ) ^ 44 := by
        intro r hr; rw [hB_back]; exact hrowsL_call r hr
      have hnot_lll_tz : ∀ l, l < 24 → ¬(tb + 28 * 96 + 8 * l = sb ∨ LLLMod bBase mBase k 12 sb tb (tb + 28 * 96 + 8 * l)) := by
        intro l hl; simp only [LLLMod, LLLHdr, BareissHdr, InRange]
        rintro (h|h|h|h|h|h|h|h) <;> (dsimp only [mBase, eBase, tb] at *; omega)
      have hnot_lll_to : ∀ l, l < 12 → ¬(tb + 30 * 96 + 8 * l = sb ∨ LLLMod bBase mBase k 12 sb tb (tb + 30 * 96 + 8 * l)) := by
        intro l hl; simp only [LLLMod, LLLHdr, BareissHdr, InRange]
        rintro (h|h|h|h|h|h|h|h) <;> (dsimp only [mBase, eBase, tb] at *; omega)
      have htz24_L : getS sL (tb + 28 * 96) 24 = 0 :=
        (getS_congr fun l hl => (hmemL _ (by omega) (hnot_lll_tz l hl)).trans (by simp [rdW, MachineState.getMem, hmj1])).trans htz24_3
      have htz12_L : getS sL (tb + 28 * 96) 12 = 0 :=
        (getS_congr fun l hl => (hmemL _ (by omega) (hnot_lll_tz l (by omega))).trans (by simp [rdW, MachineState.getMem, hmj1])).trans htz12_3
      have hto12_L : getS sL (tb + 30 * 96) 12 = 1 :=
        (getS_congr fun l hl => (hmemL _ (by omega) (hnot_lll_to l hl)).trans (by simp [rdW, MachineState.getMem, hmj1])).trans hto12_3
      -- Step 3c: JAL lbl_bareiss_gs (61) + run_bareiss_gs
      obtain ⟨j2, rj2, hpcj2, hmj2, hx1_j2, hrj2⟩ := step_jal_ex (regions := regions) (s := sL) (idx := 61) (target := lbl_bareiss_gs) (by omega) hpcsL dec_61 (pc_jal_fwd (off := 2848) (by decide) (by simp [lbl_bareiss_gs])) (by decide)
      have hcs_j2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → j2.getReg r = s1.getReg r := fun r hr h1 h25 =>
        (hrj2 r h1).trans (hcs_sL r hr h1 h25)
      let B : Fin k → Fin k → Int := readB sL bBase k
      have hB_j2 : readB j2 bBase k = B := by
        dsimp only [B]; funext i j; unfold readB; simp [rdW, MachineState.getMem, hmj2]
      have hrowsL81 : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 81 := fun r hr =>
        (hrowsL r hr).trans (by norm_num)
      have hbnds := lll_bareiss_bounds B hdetL hk16 hgsL hrowsL81
      obtain ⟨sBar, rBar, hpcsBar, hcsBar, hmemBar, hMBar⟩ :=
        run_bareiss_gs hb.toRead hm_buf h_ta h_tb h_tq
          (bufOk_of_eq (h_tr.sub (off := 0) (n := 13) (by omega)) (by ring))
          h_sa h_sb_b h_tsc h_tsd h_tse h_tone h_tdm h_dm1 h_mim h_mjm h_bars hhdr
          (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inr (by dsimp only [mBase, eBase, tb]; omega))
          (Or.inr (by dsimp only [mBase, eBase, tb]; omega))
          (Or.inr (by dsimp only [tb]; omega))
          (by rw [hB_j2]; exact hdetL)
          ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmj2]).trans hto12_L)
          (by rw [hB_j2]; exact hbnds.1) (by rw [hB_j2]; exact hbnds.2)
          hpcj2 hx1_j2
          ((hcs_j2 .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx8_1)
          ((hcs_j2 .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx9_1)
          ((hcs_j2 .x18 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx18_1)
          ((hcs_j2 .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx19_1)
          ((hcs_j2 .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx21_1)
          ((hcs_j2 .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx22_1)
          ((hcs_j2 .x24 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx24_1)
          ((hcs_j2 .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx27_1)
      have hcs_sBar : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sBar.getReg r = s1.getReg r := fun r hr h1 h25 =>
        (hcsBar r hr).trans (hcs_j2 r hr h1 h25)
      have hnot_bar_tz : ∀ l, l < 24 → ¬BareissMod mBase k 12 sb tb (tb + 28 * 96 + 8 * l) := by
        intro l hl; simp only [BareissMod, BareissHdr, InRange]
        rintro (h|h|h|h|h) <;> (dsimp only [mBase, eBase, tb] at *; omega)
      have hnot_bar_to : ∀ l, l < 12 → ¬BareissMod mBase k 12 sb tb (tb + 30 * 96 + 8 * l) := by
        intro l hl; simp only [BareissMod, BareissHdr, InRange]
        rintro (h|h|h|h|h) <;> (dsimp only [mBase, eBase, tb] at *; omega)
      have hnot_bar_b : ∀ r c, r < k → c < k → ¬BareissMod mBase k 12 sb tb (bAddr bBase k r c) := by
        intro r c hr hc; have hidx := bAddr_idx_lt hr hc
        simp only [BareissMod, BareissHdr, InRange, bAddr_eq_base_add]
        rintro (h|h|h|h|h) <;> (dsimp only [mBase, eBase, tb] at *; omega)
      have hB_sBar : readB sBar bBase k = B := by
        rw [← hB_j2]; funext r c; unfold readB
        have := bAddr_idx_lt r.isLt c.isLt
        exact congrArg BitVec.toInt (hmemBar _ (by rw [bAddr_eq_base_add]; unfold bBase DIMENSION_INPUT_BASE; omega) (hnot_bar_b r.val c.val r.isLt c.isLt))
      -- Step 3d: JAL lbl_enum_run (62) + run_enum_run
      obtain ⟨j3, rj3, hpcj3, hmj3, hx1_j3, hrj3⟩ := step_jal_ex (regions := regions) (s := sBar) (idx := 62) (target := lbl_enum_run) (by omega) hpcsBar dec_62 (pc_jal_fwd (off := 4552) (by decide) (by simp [lbl_enum_run])) (by decide)
      have hcs_j3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → j3.getReg r = s1.getReg r := fun r hr h1 h25 =>
        (hrj3 r h1).trans (hcs_sBar r hr h1 h25)
      have ctx : EnumCtx regions bBase mBase eBase k 12 sb tb B :=
        { hb := hb.toRead, hm := hm_buf.toRead, he := he_buf,
          h_ta := h_ta, h_tb := h_tb, h_tq := h_tq,
          h_tr := bufOk_of_eq (h_tr.sub (off := 0) (n := 13) (by omega)) (by ring),
          h_sa := h_sa, h_sb := h_sb_b, h_tsc := h_tsc, h_sd := h_tsd,
          h_best := h_best, h_num := h_num, h_rad := h_rad, h_sj := h_sj,
          h_rhs := h_rhs, h_qf := h_qf, h_cand := h_cand, h_c2 := h_c2,
          h_tzero := h_tzero, h_tone := h_tone, h_tdm := h_tdm, h_dm1 := h_dm1,
          h_bars := h_bars, h_lo := h_lo, h_hi := h_hi, hhdr := hhdr,
          hL12 := rfl, hk1 := hk, hk16 := hk16,
          hb_tb := Or.inl (by omega), hb_hdr := Or.inl (by omega),
          hb_e := Or.inl (by dsimp only [eBase, tb]; omega),
          hm_tb := Or.inr (by dsimp only [mBase, eBase, tb]; omega),
          hm_hdr := Or.inr (by dsimp only [mBase, eBase, tb]; omega),
          hm_e := Or.inr (by dsimp only [mBase, eBase, tb]; omega),
          he_tb := Or.inr (by dsimp only [eBase, tb]; omega),
          he_hdr := Or.inr (by dsimp only [eBase, tb]; omega),
          htb_hdr := Or.inr (by dsimp only [tb]; omega),
          hdet := hdetL, hgs := hgsL, hrows := hrowsL,
          hred := by
            have h := hredL
            rw [← hB_back] at h
            exact h,
          hlov := by
            have h := hlovL
            rw [← hB_back] at h
            exact h }
      have hinv_j3 : EnumInv ctx j3 :=
        ⟨(hcs_j3 .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx8_1,
         (hcs_j3 .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx9_1,
         (hcs_j3 .x18 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx18_1,
         (hcs_j3 .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx19_1,
         (hcs_j3 .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx21_1,
         (hcs_j3 .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx22_1,
         (hcs_j3 .x23 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx23_1,
         (hcs_j3 .x24 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx24_1,
         (hcs_j3 .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx27_1,
         (getS_congr fun l hl => by
           rw [show rdW j3 (tb + 28 * 96 + 8 * l) = rdW sBar (tb + 28 * 96 + 8 * l) by simp [rdW, MachineState.getMem, hmj3]]
           exact (hmemBar _ (by omega) (hnot_bar_tz l hl)).trans (by simp [rdW, MachineState.getMem, hmj2])).trans htz24_L,
         (getS_congr fun l hl => by
           rw [show rdW j3 (tb + 28 * 96 + 8 * l) = rdW sBar (tb + 28 * 96 + 8 * l) by simp [rdW, MachineState.getMem, hmj3]]
           exact (hmemBar _ (by omega) (hnot_bar_tz l (by omega))).trans (by simp [rdW, MachineState.getMem, hmj2])).trans htz12_L,
         (getS_congr fun l hl => by
           rw [show rdW j3 (tb + 30 * 96 + 8 * l) = rdW sBar (tb + 30 * 96 + 8 * l) by simp [rdW, MachineState.getMem, hmj3]]
           exact (hmemBar _ (by omega) (hnot_bar_to l hl)).trans (by simp [rdW, MachineState.getMem, hmj2])).trans hto12_L,
         by rw [← hB_sBar]; funext r c; unfold readB; simp [rdW, MachineState.getMem, hmj3],
         fun r c hr hc => by
           rw [show getS j3 (triAddr mBase 12 r c) 12 = getS sBar (triAddr mBase 12 r c) 12 from
                 getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmj3],
               hMBar r c hr hc, hB_j2]⟩
      obtain ⟨sEn, rEn, hpcsEn, hcsEn, hmemEn, hbx_ne, hbx_min, hbx_bnd⟩ :=
        run_enum_run ctx (by omega) hpcj3 hx1_j3 hinv_j3
      let bx := readBestVec sEn eBase k 12
      have hcs_sEn : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sEn.getReg r = s1.getReg r := fun r hr h1 h25 =>
        (hcsEn r hr h1).trans (hcs_j3 r hr h1 h25)
      have hB_sEn : readB sEn bBase k = B := by
        rw [← hB_sBar]; funext r c; unfold readB
        have hidx := bAddr_idx_lt r.isLt c.isLt
        have hnot_en : ¬(EnumMod eBase k 12 sb tb (bAddr bBase k r.val c.val) ∨ bAddr bBase k r.val c.val = sb) := by
          simp only [EnumMod, EnumTmp, EnumHdr, InRange, bAddr_eq_base_add]
          rintro ((h|h|h)|h) <;> (dsimp only [eBase, tb] at *; omega)
        rw [hmemEn _ (by rw [bAddr_eq_base_add]; unfold bBase DIMENSION_INPUT_BASE; omega) hnot_en]
        simp [rdW, MachineState.getMem, hmj3]
      -- Step 3e: entry_output_and_halt (63..90)
      obtain ⟨sf, rOut, hfetch, hx5, hx10, hout_f⟩ :=
        entry_output_and_halt (B := B) (bx := bx) hb.toRead hout he_buf.toRead rfl hk16 hb_out
          (by dsimp only [eBase, tb, sb]; omega) hbx_bnd sEn hpcsEn
          ((hcs_sEn .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx8_1)
          ((hcs_sEn .x18 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx18_1)
          ((hcs_sEn .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx19_1)
          ((hcs_sEn .x20 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx20_1)
          ((hcs_sEn .x23 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx23_1)
          ((hcs_sEn .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hx27_1)
          hB_sEn rfl
      have r_pre := (r1.thenDo r2).thenDo (GuardedRunsLe.of_exact (rb1.thenDo rb2))
      have r_after_stage1 :=
        ((((r_pre.thenDo (GuardedRunsLe.of_exact rt0)).thenDo (GuardedRunsLe.of_exact rt1)).thenDo
          (GuardedRunsLe.of_exact rc85)).thenDo rL1).thenDo (GuardedRunsLe.of_exact rt2)
      have r_before_stage2 := r_after_stage1.thenDo (GuardedRunsLe.of_exact rc99)
      have r_mid := (((r_before_stage2.thenDo rL).thenDo (GuardedRunsLe.of_exact rBack)).thenDo
        (GuardedRunsLe.of_exact rj2)).thenDo rBar
      have r_after_enum_call := (r_mid.thenDo (GuardedRunsLe.of_exact rj3)).thenDo rEn
      have r_all := r_after_enum_call.thenDo rOut
      have hbar_def : 20 + k * (76 + 16 * 12 + k * (42 + 14 * 12 + k * (230 + 120 * 12 + 12 * (13 + 21 * 12)))) +
          bmISum k 0 k * (32 + 8 * 12) +
          bmLSum k 0 k * (490 + 320 * 12 + 2 * 12 * (13 + 21 * 12) + 128 * 12 * (76 + 40 * 12)) = cBareiss k 12 := rfl
      have htot := total_cycles_le_bound hk hk16
      have hhalt := r_all.halt_success (W := cycleBound)
        (by rw [hbar_def]; omega) (by simp only [instructionCycles]; rw [hbar_def]; omega)
        hfetch hx5 hx10
      refine ⟨hhalt.1, ?_, hhalt.2.2.trans (by omega)⟩
      change HermiteShortVector gammaNumerator gammaDenominator basis
        (riscvDimensionOutput p k gammaNumerator gammaDenominator (Riscv.execute Gen.image cycleBound s0 (some regions)).state)
      rw [hhalt.2.1]
      let v : Vector k := fun r => ∑ u : Fin k, bx u * B u r
      have hv_eq : riscvDimensionOutput p k gammaNumerator gammaDenominator sf = v := by
        funext r
        rw [hdecode sf r, hout_f r]
        have hvbnd : |v r| < 2 ^ 63 := by
          have hsq_le : (v r) ^ 2 ≤ squaredNorm v := by
            unfold squaredNorm
            exact Finset.single_le_sum (f := fun i : Fin k => (v i) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
          have hqf_le : squaredNorm v ≤ bD (gramMat B) 1 := by
            rw [← qform_gramMat_eq_sqNorm B bx]
            let e0 : Fin k → Int := fun t => if t.val = 0 then 1 else 0
            have he0_ne : e0 ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [e0] at this
            have he0_qf : qform (gramMat B) e0 = bD (gramMat B) 1 := by
              unfold qform
              rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
              · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
                · simp [e0, ← minorB_zero (gramMat B) (by omega) (by omega), minorB_diag (gramMat B) (by omega)]
                · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [e0, this]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
                have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [e0, this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            exact (hbx_min e0 he0_ne).trans_eq he0_qf
          have hd1_le : bD (gramMat B) 1 ≤ 2 ^ 44 := by simpa using enum_bD_le B hdetL hgsL (by omega : 1 ≤ k)
          have hvr_sq : (v r) ^ 2 < (2 ^ 63 : Int) ^ 2 := by
            have : (2 : Int) ^ 44 < (2 ^ 63 : Int) ^ 2 := by norm_num
            omega
          by_contra hge; push Not at hge
          have hsq := pow_le_pow_left₀ (by norm_num : (0 : Int) ≤ 2 ^ 63) hge 2
          rw [sq_abs] at hsq; omega
        have hvbnd' := abs_lt.mp (show |∑ u : Fin k, bx u * B u r| < 2 ^ 63 from hvbnd)
        exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
      rw [hv_eq]
      refine ⟨?_, inLattice_of_sameRowLat hlat, hermite_bound_dim16 hk hk16 hdet hlat hbx_min⟩
      intro hv0
      have hqz : qform (gramMat B) bx = 0 := by
        rw [qform_gramMat_eq_sqNorm B bx]; change squaredNorm v = 0; rw [hv0]; simp [squaredNorm]
      have hpos := qform_gram_pos B hdetL bx hbx_ne
      omega

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
