import DeterministicCertificate
import RiscvArtifact
import Submission.AepsExec
import Submission.Dim33Schedules
import Submission.ScheduleSoundness
import Submission.Blichfeldt1914
import Submission.CohnElkiesCerts

/-!
# Certified RV64IM DP-Tree AEPS Hermite-SVP Solver (`dim-33`, `γ = 459/100`)

Combines:
1. Full 3-opcode DP-tree AEPS schedule engine (`Submission.AepsExec`, `2873` instructions +
   `1024`-byte packed schedule table in `Submission.Data`, `L = 30`-limb Bareiss slots),
2. Primal projected-block enumeration (`d ≤ 16`) with exact-division `exact_rhs` pruning
   and Euclidean row insertion (`Submission.PrimalBlockEnum`, `Submission.EuclidAsm`),
3. Verified DP-tree schedule soundness and Hermite-constant composition
   (`Submission.ScheduleSoundness`, `Submission.Dim33Schedules`, `Submission.Blichfeldt1914`,
   `Submission.CohnElkiesCerts`).
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators Matrix
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.ScheduleSoundness HermiteSVP.Dim33Schedules

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 32

def cycleBound : Nat := 99000000000000000000

def spaceBound : Nat := 1852192

def gammaNumerator : Nat := 4571

def gammaDenominator : Nat := 1000

-- =====================================================================
-- 1. Layout, encoding, and data-segment helpers
-- =====================================================================

private theorem inputLimbs_eq_one {p : Nat} (hp1 : 1 ≤ p) (hp33 : p ≤ 33) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_eq_one {p : Nat} (hp1 : 1 ≤ p) (hp33 : p ≤ 33) :
    outputLimbs p gammaNumerator gammaDenominator = 1 := by
  unfold outputLimbs gammaNumerator gammaDenominator
  interval_cases p <;> decide

private theorem entryBits_le_25 {p : Nat} (hp1 : 1 ≤ p) (hp33 : p ≤ 33) :
    riscvDimensionEntryBits p ≤ 25 := by
  interval_cases p <;> decide

private theorem image_byteSize_eq : Gen.image.byteSize = 12516 := by
  simp [Riscv.Image.byteSize, Gen.image_code_len, Gen.codeLen, Gen.image_data_len, Gen.dataLen]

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

private theorem permits_data_read {regions : MemoryRegions} {addr : Nat}
    (h1 : Riscv.dataBase Gen.image ≤ addr) (h2 : addr + 8 ≤ Riscv.dataBase Gen.image + Gen.image.data.length) :
    regions.permits Gen.image addr 8 false = true := by
  unfold MemoryRegions.permits
  rw [regionContains_of_bounds h1 h2]; simp

private theorem bufOk_of_eq {regions : MemoryRegions} {p1 p2 L : Nat} {w : Bool}
    (h : BufOk regions p1 L w) (heq : p1 = p2) : BufOk regions p2 L w :=
  heq ▸ h

/-- Every admitted `(p, k)` with `1 ≤ k ≤ p ≤ 32` satisfies `DimensionLayoutValid`. -/
theorem layout_valid_dim33 {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp32 : p ≤ 32) :
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator := by
  have hp1 : 1 ≤ p := by omega
  have hp33 : p ≤ 33 := by omega
  have iw := inputLimbs_eq_one hp1 hp33
  have ow := outputLimbs_eq_one hp1 hp33
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 1024 := Nat.mul_le_mul (show k ≤ 32 by omega) (show k ≤ 32 by omega)
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
  · unfold fixedSpaceBits inputBytes outputBytes WORD_BITS spaceBound
    rw [iw, ow, hbyte]; omega
  · unfold dimensionRegions riscvDimensionOutputBase inputBytes outputBytes fixedSpaceBits
      DIMENSION_INPUT_BASE WORD_BITS spaceBound
    dsimp only
    rw [iw, ow, hbyte, Gen.dataBase_eq]; omega

/-- Buffer layout and peak-scratch bound (`26286` 8-byte words = `210288` bytes) for `dim-32`. -/
private theorem layout_bufs {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp32 : p ≤ 32) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let bBase := DIMENSION_INPUT_BASE + 8
    let outBase := riscvDimensionOutputBase p k
    let sb := outBase + 8 * k
    let dBase := Riscv.dataBase Gen.image
    regions.output.1 = outBase ∧
    regions.scratch.1 = sb ∧
    26286 ≤ regions.scratch.2 ∧
    BufOk regions bBase (k * k) true ∧
    BufOk regions outBase k true ∧
    BufOk regions sb 26286 true ∧
    BufOk regions dBase (Gen.dataLen / 8) false := by
  have hp1 : 1 ≤ p := by omega
  have hp33 : p ≤ 33 := by omega
  have iw := inputLimbs_eq_one hp1 hp33
  have ow := outputLimbs_eq_one hp1 hp33
  have hk_sq : k * k ≤ 1024 := Nat.mul_le_mul (show k ≤ 32 by omega) (show k ≤ 32 by omega)
  have hbyte := image_byteSize_eq
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤ 169888 := by
    unfold fixedSpaceBits inputBytes outputBytes WORD_BITS
    rw [iw, ow, hbyte]; omega
  have hscr_len : 210288 ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    unfold spaceBound; omega
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * k := by
    unfold outputBytes; rw [ow]; ring
  have hin_eq : inputBytes p k = 8 * (1 + k * k) := by
    unfold inputBytes; rw [iw]; ring
  refine ⟨rfl, by simp [dimensionRegions, hout_eq], by dsimp only [dimensionRegions]; omega, ?_, ?_, ?_, ?_⟩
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
  · refine ⟨by rw [Gen.dataBase_eq]; decide,
      by rw [Gen.dataBase_eq]; unfold Gen.dataLen MEMORY_BYTES; omega, fun i hi => ?_⟩
    exact permits_data_read
      (by omega)
      (by rw [Gen.image_data_len]; unfold Gen.dataLen at *; omega)

private theorem readB_initial {p k : Nat} (basis : Basis k)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp33 : p ≤ 33)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) :
    readB (riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator)
      (DIMENSION_INPUT_BASE + 8) k = fun i j => basis i j := by
  have hp1 : 1 ≤ p := by omega
  have iw := inputLimbs_eq_one hp1 hp33
  have hbits := entryBits_le_25 hp1 hp33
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
  have hmag : (basis i j).natAbs < 2 ^ 25 :=
    (hfit i j).trans_le (Nat.pow_le_pow_right (by omega) hbits)
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

private theorem data_initial {p k : Nat} (basis : Basis k)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp33 : p ≤ 33) :
    ∀ off, off + 7 < Gen.dataLen →
      rdW (riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator)
        (Riscv.dataBase Gen.image + off) = Gen.image.dataWord off := by
  intro off ho
  have hp1 : 1 ≤ p := by omega
  have iw := inputLimbs_eq_one hp1 hp33
  have hk_sq : k * k ≤ 1089 := Nat.mul_le_mul (show k ≤ 33 by omega) (show k ≤ 33 by omega)
  have hlt_addr : Riscv.dataBase Gen.image + off < 2 ^ 64 := by
    rw [Gen.dataBase_eq]; unfold Gen.dataLen at ho; omega
  have hnot_in : ¬(DIMENSION_INPUT_BASE ≤ Riscv.dataBase Gen.image + off ∧
      Riscv.dataBase Gen.image + off < riscvDimensionOutputBase p k) := by
    rw [Gen.dataBase_eq]; unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
    rw [iw]; omega
  unfold rdW riscvDimensionInitial
  simp only [MachineState.getMem, MachineState.setReg,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_addr,
    hnot_in, ↓reduceIte, Nat.le_add_right, Nat.add_sub_cancel_left]

/-- Construct the static `AepsExecCtx` for `dim-32` (`L = 30`, `sb = outBase + 8 * k`). -/
def mk_aepsExecCtx {p k : Nat} (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp32 : p ≤ 32) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let bBase := DIMENSION_INPUT_BASE + 8
    let outBase := riscvDimensionOutputBase p k
    let sb := outBase + 8 * k
    let tb := sb + 512
    let eBase := tb + 48 * 240
    let mBase := eBase + (5 * k + 1) * 240
    let nBase := mBase + k * (k + 1) / 2 * 240
    let euBuf := nBase + 136 * 240
    AepsExecCtx regions bBase mBase nBase eBase euBuf k 30 sb tb (Riscv.dataBase Gen.image) := by
  have hk1 : 1 ≤ k := by omega
  have hk32 : k ≤ 32 := by omega
  have hk33 : k ≤ 33 := by omega
  have hp1 : 1 ≤ p := by omega
  have hp33 : p ≤ 33 := by omega
  have iw := inputLimbs_eq_one hp1 hp33
  have hlay := layout_bufs hk1 hkp hp32
  obtain ⟨_, _, _, hb, _, hscr, hdok⟩ := hlay
  have htri_le : k * (k + 1) / 2 ≤ 528 := by
    have : k * (k + 1) ≤ 1056 := Nat.mul_le_mul hk32 (show k + 1 ≤ 33 by omega)
    omega
  have hwords_le : 64 + 48 * 30 + (5 * k + 1) * 30 + k * (k + 1) / 2 * 30 + 136 * 30 + k ≤ 26286 := by
    omega
  have hk_sq : k * k ≤ 1024 := Nat.mul_le_mul hk32 hk32
  have hb_sb : DIMENSION_INPUT_BASE + 8 + 8 * (k * k) ≤ riscvDimensionOutputBase p k + 8 * k := by
    unfold riscvDimensionOutputBase inputBytes; rw [iw]; omega
  have hsb_le : riscvDimensionOutputBase p k + 8 * k ≤ 2110000 := by
    unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE; rw [iw]; omega
  refine
    { hb := hb
      hm := bufOk_of_eq (hscr.sub (off := 64 + 48 * 30 + (5 * k + 1) * 30) (n := k * (k + 1) / 2 * 30) (by omega)) (by ring)
      hn := bufOk_of_eq (hscr.sub (off := 64 + 48 * 30 + (5 * k + 1) * 30 + k * (k + 1) / 2 * 30) (n := 136 * 30) (by omega)) (by ring)
      he := bufOk_of_eq (hscr.sub (off := 64 + 48 * 30) (n := (5 * k + 1) * 30) (by omega)) (by ring)
      heu := bufOk_of_eq (hscr.sub (off := 64 + 48 * 30 + (5 * k + 1) * 30 + k * (k + 1) / 2 * 30 + 136 * 30) (n := k) (by omega)) (by ring)
      htb := bufOk_of_eq (hscr.sub (off := 64) (n := 48 * 30) (by omega)) (by ring)
      h_tone := (bufOk_of_eq (hscr.sub (off := 64 + 30 * 30) (n := 30) (by omega)) (by ring)).toRead
      hhdr := bufOk_of_eq (hscr.sub (off := 0) (n := 64) (by omega)) (by ring)
      hdata_ok := hdok
      hdataBase_eq := Gen.dataBase_eq
      hnBase_eq := rfl
      heuBuf_eq := rfl
      hL30 := rfl
      hk2 := hk2
      hk33 := hk33
      hb_tb := Or.inl (by omega)
      hb_hdr := Or.inl hb_sb
      hb_m := Or.inl (by omega)
      hb_n := Or.inl (by omega)
      hb_e := Or.inl (by omega)
      hb_eu := Or.inl (by omega)
      hm_tb := Or.inr (by omega)
      hm_hdr := Or.inr (by omega)
      hm_e := Or.inr (by omega)
      hn_tb := Or.inr (by omega)
      hn_hdr := Or.inr (by omega)
      hn_e := Or.inr (by omega)
      he_tb := Or.inr (by omega)
      he_hdr := Or.inr (by omega)
      htb_hdr := Or.inr (by omega)
      heu_hdr := Or.inr (by omega)
      heu_tb := Or.inr (by omega)
      heu_e := Or.inr (by omega)
      hdata_disj := by
        intro a ha
        rw [Gen.dataBase_eq]
        rcases ha with h | h | h | h | h | h | h <;>
          simp only [InRange] at h <;>
          omega }

-- =====================================================================
-- 2. Dimension 1 fast path (0..59)
-- =====================================================================

/-- Complete verified proof for `k = 1` across all `1 ≤ p ≤ 33`. -/
theorem solves_dim1 {p : Nat} (hkp : 1 ≤ p) (hp32 : p ≤ 32) :
    RiscvDimensionSolvesWithin p 1 Gen.image cycleBound spaceBound gammaNumerator gammaDenominator := by
  have hp33 : p ≤ 33 := by omega
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  obtain ⟨hdet, hfit⟩ := input
  let regions := dimensionRegions p 1 Gen.image spaceBound gammaNumerator gammaDenominator
  let bBase := DIMENSION_INPUT_BASE + 8
  let outBase := riscvDimensionOutputBase p 1
  let sb := outBase + 8
  let tb := sb + 512
  let eBase := tb + 48 * 240
  let mBase := eBase + 6 * 240
  let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
  have ow := outputLimbs_eq_one hkp hp33
  have hlay := layout_bufs (by decide : 1 ≤ 1) hkp hp32
  obtain ⟨_, hsb_reg, _, hb, hout, hscr, _⟩ := hlay
  have hB_init : readB s0 bBase 1 = fun i j => basis i j := readB_initial basis (by decide) hkp hp33 hfit
  have htb : BufOk regions tb (48 * 30) true :=
    bufOk_of_eq (hscr.sub (off := 64) (n := 48 * 30) (by omega)) (by dsimp only [tb, sb])
  have hm_lt : mBase < 2 ^ 64 := by
    have := hscr.lt_pow64; dsimp only [mBase, eBase, tb, sb]; omega
  have ha0 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by
    simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have ha1 : s0.getReg .x11 = BitVec.ofNat 64 outBase := by
    simp [s0, riscvDimensionInitial, outBase, dimensionRegions, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have ha2 : s0.getReg .x12 = BitVec.ofNat 64 1 := by
    simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have ha5 : s0.getReg .x15 = BitVec.ofNat 64 sb := by
    have : (dimensionRegions p 1 Gen.image spaceBound gammaNumerator gammaDenominator).scratch.1 = sb := by
      simpa [sb, outBase] using hsb_reg
    simp [s0, riscvDimensionInitial, this, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  obtain ⟨s1, r1, hpc1, hmem1, h8, _, _, h19, h20, _, _, _, _, _, _, h27, _, _, _⟩ :=
    aeps_entry_init (regions := regions) (inPtr := DIMENSION_INPUT_BASE) (outBase := outBase)
      (sb := sb) (bBase := bBase) (tb := tb) (eBase := eBase) (mBase := mBase) (k := 1) (L := 30)
      rfl (by decide) rfl rfl rfl rfl htb hm_lt rfl ha0 ha1 ha2 ha5
  -- For k = 1, the transpose loop (33..52) does 0 swaps and exits at 53:
  -- 33 (x5:=0) -> 34 (0<1) -> 35 (x6:=1) -> 36 (1>=1 -> 51) -> 51 (x5:=1) -> 52 (j 34) -> 34 (1>=1 -> 53)
  obtain ⟨t1, rt1, hpct1, hmt1, hx5_t1, hrt1⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 33) (rd := .x5) (val := 0#64) (by omega) hpc1 dec_33 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  have hx8_t1 : t1.getReg .x8 = 1#64 := (hrt1 .x8 (by decide)).trans h8
  obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ := step_br_ex (regions := regions) (s := t1) (idx := 34) (target := 35) (by omega) hpct1 dec_34 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx5_t1, hx8_t1]; simp only [show (0#64).slt 1#64 = true by decide, Bool.true_eq_false, ↓reduceIte, hpct1]; rfl)
  obtain ⟨t3, rt3, hpct3, hmt3, hx6_t3, hrt3⟩ := step_alu_ex (regions := regions) (s := t2) (idx := 35) (rd := .x6) (val := 1#64) (by omega) hpct2 dec_35 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hrt2 .x5).trans hx5_t1]; rfl) (by decide)
  have hx8_t3 : t3.getReg .x8 = 1#64 := (hrt3 .x8 (by decide)).trans ((hrt2 .x8).trans hx8_t1)
  obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_br_ex (regions := regions) (s := t3) (idx := 36) (target := 51) (by omega) hpct3 dec_36 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx6_t3, hx8_t3]; simp only [show ¬(1#64).slt 1#64 by decide, not_false_eq_true, ite_true, hpct3]
        rw [show (60 : BitVec 13) = BitVec.ofNat 13 60 from rfl]
        exact congrArg t3.setPC (pc_branch_fwd (idx := 36) (target := 51) (off := 60) (by decide) (by decide)))
  obtain ⟨t5, rt5, hpct5, hmt5, hx5_t5, hrt5⟩ := step_alu_ex (regions := regions) (s := t4) (idx := 51) (rd := .x5) (val := 1#64) (by omega) hpct4 dec_51 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hrt4 .x5).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5).trans hx5_t1))]; rfl) (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_j_ex (regions := regions) (s := t5) (idx := 52) (target := 34) (by omega) hpct5 dec_52
    (pc_jal_bwd (idx := 52) (target := 34) (off := 2097080) (by decide) (by decide) (by omega) (by decide))
  have hx8_t6 : t6.getReg .x8 = 1#64 := (hrt6 .x8).trans ((hrt5 .x8 (by decide)).trans ((hrt4 .x8).trans hx8_t3))
  obtain ⟨s2, rt7, hpc2, hmt7, hrt7⟩ := step_br_ex (regions := regions) (s := t6) (idx := 34) (target := 53) (by omega) hpct6 dec_34 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [(hrt6 .x5).trans hx5_t5, hx8_t6]; simp only [show ¬(1#64).slt 1#64 by decide, not_false_eq_true, ite_true, hpct6]
        rw [show (76 : BitVec 13) = BitVec.ofNat 13 76 from rfl]
        exact congrArg t6.setPC (pc_branch_fwd (idx := 34) (target := 53) (off := 76) (by decide) (by decide)))
  have hms2_s1 : s2.mem = s1.mem := hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))
  have hreg_s2 : ∀ r, r ≠ .x5 → r ≠ .x6 → s2.getReg r = s1.getReg r := fun r h5 h6 =>
    (hrt7 r).trans ((hrt6 r).trans ((hrt5 r h5).trans ((hrt4 r).trans ((hrt3 r h6).trans ((hrt2 r).trans (hrt1 r h5))))))
  -- 53..58: copy B[0][0] -> outBase[0], set x5 := 1, x10 := 0, stop before ECALL (59)
  have hbr := hb.toRead.word (show 0 < 1 by decide)
  have how := hout.word (show 0 < 1 by decide)
  obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 53) (rd := .x5) (val := 1#64) (by omega) hpc2 dec_53 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hru2⟩ := step_br_ex (regions := regions) (s := u1) (idx := 54) (target := 55) (by omega) hpcu1 dec_54 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [(hru1 .x8 (by decide)).trans ((hreg_s2 .x8 (by decide) (by decide)).trans h8), hx5_u1]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hpcu1]; rfl)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx6_u3, hru3⟩ := step_ld_ex (regions := regions) (s := u2) (idx := 55) (addr := bBase) (by omega) hpcu2 dec_55
    (by rw [(hru2 .x19).trans ((hru1 .x19 (by decide)).trans ((hreg_s2 .x19 (by decide) (by decide)).trans h19)), sext12_zero, BitVec.add_zero]) hbr.1 hbr.2.1 hbr.2.2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hwru4, _, hru4⟩ := step_sd_ex (regions := regions) (s := u3) (idx := 56) (addr := outBase) (by omega) hpcu3 dec_56
    (by rw [(hru3 .x20 (by decide)).trans ((hru2 .x20).trans ((hru1 .x20 (by decide)).trans ((hreg_s2 .x20 (by decide) (by decide)).trans h20))), sext12_zero, BitVec.add_zero]) how.1 how.2.1 how.2.2
  obtain ⟨u5, ru5, hpcu5, hmu5, hx5_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 57) (rd := .x5) (val := 1#64) (by omega) hpcu4 dec_57 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨sf, ru6, hpcf, hmf, hx10_f, hrf⟩ := step_alu_ex (regions := regions) (s := u5) (idx := 58) (rd := .x10) (val := 0#64) (by omega) hpcu5 dec_58 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  have hfetch59 : fetch Gen.image sf = some (.base .ECALL) :=
    fetch_of_pc hpcf (by omega) dec_59
  have hx5_f : sf.getReg .x5 = 1#64 := (hrf .x5 (by decide)).trans hx5_u5
  have r_tr := GuardedRunsLe.of_exact (rt1.thenDo (rt2.thenDo (rt3.thenDo (rt4.thenDo (rt5.thenDo (rt6.thenDo rt7))))))
  have r_exit := GuardedRunsLe.of_exact (ru1.thenDo (ru2.thenDo (ru3.thenDo (ru4.thenDo (ru5.thenDo ru6)))))
  have r_all := (r1.thenDo r_tr).thenDo r_exit
  have hmem_s1_b : rdW s1 bBase = rdW s0 bBase := by
    have iw := inputLimbs_eq_one hkp hp33
    apply hmem1
    · have := hb.lt_pow64; omega
    · simp only [InRange, tb, sb, outBase, riscvDimensionOutputBase, inputBytes, bBase]
      rw [iw]; omega
  have hout_f : rdW sf outBase = rdW s0 bBase := by
    rw [show rdW sf outBase = rdW u4 outBase by simp only [rdW, MachineState.getMem, hmf, hmu5],
        hwru4, hx6_u3,
        show rdW u2 bBase = rdW s1 bBase by simp only [rdW, MachineState.getMem, hmu2, hmu1, hms2_s1],
        hmem_s1_b]
  have hB_s2 : (rdW s0 bBase).toInt = basis 0 0 := by
    have h1 := congrFun (congrFun hB_init 0) 0
    simpa [readB, bAddr] using h1
  have hres := r_all.halt_success (W := cycleBound)
    (by unfold cycleBound; omega) (by unfold cycleBound; simp only [instructionCycles]; omega)
    hfetch59 hx5_f hx10_f
  refine ⟨hres.1, ?_, hres.2.2.trans (by omega)⟩
  change HermiteShortVector gammaNumerator gammaDenominator basis
    (riscvDimensionOutput p 1 gammaNumerator gammaDenominator
      (Riscv.execute Gen.image cycleBound s0 (some regions)).state)
  rw [hres.2.1]
  have hv0 : riscvDimensionOutput p 1 gammaNumerator gammaDenominator sf 0 = basis 0 0 := by
    simp [riscvDimensionOutput, ow, decodeSigned, rdW, outBase, hout_f, hB_s2]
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
    calc |(basis 0 0 : ℝ)| = 1 * |(basis 0 0 : ℝ)| := (one_mul _).symm
      _ ≤ (gammaNumerator : ℝ) / (gammaDenominator : ℝ) * |(basis 0 0 : ℝ)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

-- =====================================================================
-- 3. Schedule soundness bridge (`2 ≤ k ≤ 33`)
-- =====================================================================

/-- Executing either `compile false 0 k (treeSmall k)` (`2 ≤ k ≤ 28`) or `schedOps k`
(`29 ≤ k ≤ 33`) yields `HermiteShortVector 459 100 basis (fun j => Bf ⟨0, _⟩ j)`. -/
theorem hermiteShortVector_of_dim33_exec {k bout : Nat} (hk2 : 2 ≤ k) (hk32 : k ≤ 32)
    {basis Bf : Fin k → Fin k → Int}
    (hdet : (Matrix.of basis).det ≠ 0)
    (hfit : EntriesFit bout (fun i j => Bf j i))
    (hexec : ExecOps k hermiteR
      (if k < 29 then compile false 0 k (treeSmall k) else schedOps k)
      basis (fun i j => Bf j i)) :
    HermiteShortVector gammaNumerator gammaDenominator basis (fun j => Bf ⟨0, by omega⟩ j) := by
  have hfr : Compose.FullRank basis := by
    unfold Compose.FullRank
    change 0 < ((Matrix.of basis)ᵀ * Matrix.of basis).det
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.mpr hdet
  by_cases hlt : k < 29
  · simp only [hlt, ↓reduceIte] at hexec
    obtain ⟨hdim, hrank, hwf⟩ := treeSmall_meta (by omega : 1 ≤ k)
    exact hermiteShortVector_of_compile hermiteR_pos (treeSmall k) hdim hrank hwf hfr hfit hexec
      (gamma_treeSmall_le_4571 (by omega) (by omega))
  · simp only [hlt, ↓reduceIte] at hexec
    have hcases : k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact dim32_dedup_ops_bound (by decide) (by decide) ops29 ops29_matches_compile hfr hfit hexec
    · exact dim32_dedup_ops_bound (by decide) (by decide) ops30 ops30_matches_compile hfr hfit hexec
    · exact dim32_dedup_ops_bound (by decide) (by decide) ops31 ops31_matches_compile hfr hfit hexec
    · exact dim32_dedup_ops_bound (by decide) (by decide) ops32 ops32_matches_compile hfr hfit hexec

-- =====================================================================
-- 4. Top-level RiscvPrefixCertificate (`dim-32`)
-- =====================================================================

private theorem aeps_total_cycles_le_dim32 {k : Nat} (hk2 : 2 ≤ k) (hk32 : k ≤ 32)
    (hblll : cBlockLLL k 30 ≤ 45 * 10 ^ 17)
    (hbar : cBlllBareiss k 30 ≤ 31 * 10 ^ 9)
    (hsr : cSrRow k 30 ≤ 11 * 10 ^ 11)
    (hpe : ∀ d ≤ 16, cPrimalBlockEnum d 30 ≤ 22 * 10 ^ 17) :
    (39 + (3 + 6 * (2 * 30)) + (3 + 6 * 30)) + (2 + k * (5 + 17 * k)) + 3 +
      cAepsExec k 30 + (2 + 8 * k + 1) + 2 + 1 ≤ 99000000000000000000 := by
  have heu_cap : ∀ d ≤ 16, EuclidAsm.cPrimalEuclid k d ≤ 4 * 10 ^ 6 := by
    intro d hd; unfold EuclidAsm.cPrimalEuclid EuclidAsm.cEuclidGcd; nlinarith
  have hlll_cap : ∀ a c, a < c → c ≤ k → cAepsOp k 30 (.lll a c) ≤ 46 * 10 ^ 17 := by
    intro a c _ _; simp only [cAepsOp]; omega
  have hpr_cap : ∀ a c, a < c → c ≤ k → c - a ≤ 16 →
      cAepsOp k 30 (.primalSvp a c) ≤ 23 * 10 ^ 17 := by
    intro a c _ _ hd
    have hpe' := hpe (c - a) hd
    have heu' := heu_cap (c - a) hd
    simp only [cAepsOp]; omega
  have hdu_cap : ∀ a c, a < c → c ≤ k → c - a ≤ 16 →
      cAepsOp k 30 (.dualSvp a c) ≤ 0 := by
    intro a c _ _ _; simp only [cAepsOp]; omega
  have htr_le : 2 + k * (5 + 17 * k) ≤ 19000 := by
    have : k * (5 + 17 * k) ≤ 32 * (5 + 17 * 32) := Nat.mul_le_mul hk32 (by omega)
    omega
  by_cases hlt29 : k < 29
  · have hpe' := hpe (min k 16) (Nat.min_le_right k 16)
    have heu' := heu_cap (min k 16) (Nat.min_le_right k 16)
    have hsmall : cAepsExec k 30 ≤ 7 * 10 ^ 18 := by
      simp only [cAepsExec, ite_eq_left hlt29, cAepsSmall]
      omega
    omega
  · have hk29 : 29 ≤ k := by omega
    have hwf := schedOps_wf k hk29 (by omega)
    have hops := cAepsOps_le_of_caps k 30 (46 * 10 ^ 17) (23 * 10 ^ 17) 0
      (schedOps k) hlll_cap hpr_cap hdu_cap hwf
    have hops_le : cAepsOps k 30 (schedOps k) ≤ 989 * 10 ^ 17 + 10 ^ 5 := by
      have hcases : k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact hops.trans (by decide)
      · exact hops.trans (by decide)
      · exact hops.trans (by decide)
      · exact hops.trans (by decide)
    have hex : cAepsExec k 30 ≤ 989 * 10 ^ 17 + 10 ^ 6 := by
      simp only [cAepsExec, ite_eq_right hlt29]
      omega
    omega

/-- Top-level `dim-32` certificate parameterized on the single remaining `AepsExec`
execution/cycle-bound theorem (`run_dim33_program` + `AepsStepContract` + `cy ≤ cycleBound`). -/
theorem certificate_of_aeps_exec
    (hrun_ge2 : ∀ (p k : Nat) (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp32 : p ≤ 32),
      let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
      let bBase := DIMENSION_INPUT_BASE + 8
      let outBase := riscvDimensionOutputBase p k
      let sb := outBase + 8 * k
      let tb := sb + 512
      let eBase := tb + 48 * 240
      let mBase := eBase + (5 * k + 1) * 240
      let nBase := mBase + k * (k + 1) / 2 * 240
      let euBuf := nBase + 136 * 240
      ∀ (basis : Basis k), RiscvDimensionInput p basis →
        let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
        ∃ (sf : State) (cy : Nat) (Bf : Fin k → Fin k → Int),
          GuardedRunsLe regions s0 sf cy cy ∧
          cy + 1 ≤ cycleBound ∧
          fetch Gen.image sf = some (.base .ECALL) ∧
          sf.getReg .x5 = 1#64 ∧
          sf.getReg .x10 = 0#64 ∧
          (Matrix.of Bf).det ≠ 0 ∧
          EntriesFit 63 (fun i j => Bf j i) ∧
          ExecOps k hermiteR
            (if k < 29 then compile false 0 k (treeSmall k) else schedOps k)
            basis (fun i j => Bf j i) ∧
          (∀ j : Nat, (hj : j < k) → (rdW sf (outBase + 8 * j)).toInt = Bf ⟨0, by omega⟩ ⟨j, hj⟩)) :
    RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide,
    by rw [show image = Gen.image from rfl]; simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; omega,
    by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  refine ⟨layout_valid_dim33 hk hkp hpn, ?_⟩
  by_cases hk1 : k = 1
  · subst hk1; exact solves_dim1 hkp hpn
  · have hk2 : 2 ≤ k := by omega
    apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have hdet := input.1
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let outBase := riscvDimensionOutputBase p k
    let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
    obtain ⟨sf, cy, Bf, hrun, hcy, hfetch, hx5, hx10, _, hfit_bf, hexec, hout⟩ :=
      hrun_ge2 p k hk2 hkp hpn basis input
    have hres := hrun.halt_success (W := cycleBound) hcy hcy hfetch hx5 hx10
    refine ⟨hres.1, ?_, hres.2.2.trans (by omega)⟩
    change HermiteShortVector gammaNumerator gammaDenominator basis
      (riscvDimensionOutput p k gammaNumerator gammaDenominator
        (Riscv.execute Gen.image cycleBound s0 (some regions)).state)
    rw [hres.2.1]
    have ow := outputLimbs_eq_one (by omega : 1 ≤ p) (by omega)
    have hv_eq : riscvDimensionOutput p k gammaNumerator gammaDenominator sf =
        fun j : Fin k => Bf ⟨0, by omega⟩ j := by
      funext j
      simp [riscvDimensionOutput, ow, decodeSigned, rdW, outBase, hout j.val j.isLt]
    rw [hv_eq]
    exact hermiteShortVector_of_dim33_exec hk2 (by omega) hdet hfit_bf hexec

private theorem prod_le_prod_q {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem rowSqQ_initial {p k : Nat} {basis : Basis k}
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp33 : p ≤ 33) (hfit : EntriesFit (riscvDimensionEntryBits p) basis) :
    ∀ r (hr : r < k), rowSqQ (fun r c : Fin k => basis c r) r hr ≤ (33 : ℚ) * (2 : ℚ) ^ 50 := by
  intro r hr
  have hbits := entryBits_le_25 (by omega : 1 ≤ p) hp33
  have hsum : ∑ c : Fin k, ((basis c ⟨r, hr⟩ : Int) : ℚ) ^ 2 ≤ (k : ℚ) * ((2 : ℚ) ^ 25) ^ 2 := by
    calc ∑ c : Fin k, ((basis c ⟨r, hr⟩ : Int) : ℚ) ^ 2
        ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 25) ^ 2 := Finset.sum_le_sum fun c _ => by
          have hmag : (basis c ⟨r, hr⟩).natAbs ≤ 2 ^ 25 :=
            (hfit c ⟨r, hr⟩).le.trans (Nat.pow_le_pow_right (by omega) hbits)
          have hsq_nat : (basis c ⟨r, hr⟩).natAbs ^ 2 ≤ (2 ^ 25) ^ 2 :=
            Nat.pow_le_pow_left hmag 2
          have hsq_q : ((basis c ⟨r, hr⟩).natAbs : ℚ) ^ 2 ≤ ((2 : ℚ) ^ 25) ^ 2 := by exact_mod_cast hsq_nat
          have habs : ((basis c ⟨r, hr⟩ : Int) : ℚ) ^ 2 = ((basis c ⟨r, hr⟩).natAbs : ℚ) ^ 2 := by
            generalize basis c ⟨r, hr⟩ = x
            rcases Int.natAbs_eq x with h | h
            · have hq : (x : ℚ) = (x.natAbs : ℚ) := by
                simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) h
              rw [hq]
            · have hq : (x : ℚ) = -(x.natAbs : ℚ) := by
                simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) h
              rw [hq]; ring
          rwa [habs]
      _ = (k : ℚ) * ((2 : ℚ) ^ 25) ^ 2 := by simp
  have hk33q : (k : ℚ) ≤ 33 := by exact_mod_cast (by omega : k ≤ 33)
  rw [rowSqQ_eq_sum]
  calc ∑ c : Fin k, ((basis c ⟨r, hr⟩ : Int) : ℚ) ^ 2
      ≤ (k : ℚ) * ((2 : ℚ) ^ 25) ^ 2 := hsum
    _ ≤ (33 : ℚ) * ((2 : ℚ) ^ 25) ^ 2 := mul_le_mul_of_nonneg_right hk33q (by positivity)
    _ = (33 : ℚ) * (2 : ℚ) ^ 50 := by norm_num

/-- Initial `AepsBasisInv` (`#532`) for any valid `dim-33` input basis `basis` (`|B[i][j]| < 2^25`):
`gsSqQ ≤ 33 * 2^50 ≤ 2^59`, `bD m ≤ 2^1723` (`m ≤ 31`), `bD 32 ≤ 2^1770`, `bD 33 ≤ 2^1817`,
and `rowSqQ ≤ 2^108`. -/
private theorem aepsBasisInv_initial {p k : Nat} {basis : Basis k}
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp33 : p ≤ 33) (input : RiscvDimensionInput p basis) :
    AepsBasisInv (fun r c : Fin k => basis c r) := by
  obtain ⟨hdet, hfit⟩ := input
  have hdet_tr : (Matrix.of (fun r c : Fin k => basis c r)).det ≠ 0 := by
    change basisᵀ.det ≠ 0
    rwa [Matrix.det_transpose]
  have hrow_m0 := rowSqQ_initial hk2 hkp hp33 hfit
  have hgs_m0 : ∀ t (ht : t < k), gsSqQ (fun r c : Fin k => basis c r) t ht ≤ (33 : ℚ) * (2 : ℚ) ^ 50 := by
    intro t ht
    have heq := rowSqQ_eq_bStar_sum (fun r c : Fin k => basis c r) hdet_tr ht
    have hnn : 0 ≤ ∑ l : Fin t,
        gsMuQ (fun r c : Fin k => basis c r) t l.val ht (by omega) ^ 2 *
          gsSqQ (fun r c : Fin k => basis c r) l.val (by omega) :=
      Finset.sum_nonneg fun l _ =>
        mul_nonneg (sq_nonneg _) (bStar_props (fun r c : Fin k => basis c r) hdet_tr l.val (by omega)).2.1.le
    linarith [hrow_m0 t ht]
  have hbD_pow : ∀ m (hm : m ≤ k),
      (bD (gramMat (fun r c : Fin k => basis c r)) m : ℚ) ≤ ((33 : ℚ) * (2 : ℚ) ^ 50) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ (fun r c : Fin k => basis c r) hdet_tr hm]
    calc ∏ l : Fin m, gsSqQ (fun r c : Fin k => basis c r) l.val (by omega)
        ≤ ∏ _l : Fin m, ((33 : ℚ) * (2 : ℚ) ^ 50) :=
          prod_le_prod_q Finset.univ
            (fun l : Fin m => gsSqQ (fun r c : Fin k => basis c r) l.val (by omega))
            (fun _ => (33 : ℚ) * (2 : ℚ) ^ 50)
            (fun l _ => (bStar_props (fun r c : Fin k => basis c r) hdet_tr l.val (by omega)).2.1.le)
            (fun l _ => hgs_m0 l.val (by omega))
      _ = ((33 : ℚ) * (2 : ℚ) ^ 50) ^ m := by simp
  refine ⟨hdet_tr,
    fun t ht => (hgs_m0 t ht).trans (by norm_num),
    fun m hm hm31 => ?_,
    fun hk32 => ?_,
    fun hk33 => ?_,
    fun r hr => (hrow_m0 r hr).trans (by norm_num)⟩
  · have hq : (bD (gramMat (fun r c : Fin k => basis c r)) m : ℚ) ≤ (2 : ℚ) ^ 1723 := by
      calc (bD (gramMat (fun r c : Fin k => basis c r)) m : ℚ)
          ≤ ((33 : ℚ) * (2 : ℚ) ^ 50) ^ m := hbD_pow m hm
        _ ≤ ((33 : ℚ) * (2 : ℚ) ^ 50) ^ 31 := pow_le_pow_right₀ (by norm_num) hm31
        _ = (33 : ℚ) ^ 31 * (2 : ℚ) ^ 1550 := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 : ℚ) ^ 173 * (2 : ℚ) ^ 1550 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℚ) ^ 1723 := by rw [← pow_add]
    exact_mod_cast hq
  · have hq : (bD (gramMat (fun r c : Fin k => basis c r)) 32 : ℚ) ≤ (2 : ℚ) ^ 1770 := by
      calc (bD (gramMat (fun r c : Fin k => basis c r)) 32 : ℚ)
          ≤ ((33 : ℚ) * (2 : ℚ) ^ 50) ^ 32 := hbD_pow 32 hk32
        _ = (33 : ℚ) ^ 32 * (2 : ℚ) ^ 1600 := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 : ℚ) ^ 170 * (2 : ℚ) ^ 1600 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℚ) ^ 1770 := by rw [← pow_add]
    exact_mod_cast hq
  · have hq : (bD (gramMat (fun r c : Fin k => basis c r)) 33 : ℚ) ≤ (2 : ℚ) ^ 1817 := by
      calc (bD (gramMat (fun r c : Fin k => basis c r)) 33 : ℚ)
          ≤ ((33 : ℚ) * (2 : ℚ) ^ 50) ^ 33 := hbD_pow 33 hk33
        _ = (33 : ℚ) ^ 33 * (2 : ℚ) ^ 1650 := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 : ℚ) ^ 167 * (2 : ℚ) ^ 1650 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℚ) ^ 1817 := by rw [← pow_add]
    exact_mod_cast hq

/-- Wire `AepsExec.run_dim33_of_init` and `AepsExec.aeps_total_cycles_le_2e20` directly into
`certificate_of_aeps_exec`, isolating only `hstep` and `hpe` (`hsmall` and all other cycle
caps are discharged unconditionally!). -/
theorem certificate_of_aeps_step
    (hstep : ∀ (p k : Nat) (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp32 : p ≤ 32),
      AepsStepContract (mk_aepsExecCtx hk2 hkp hp32))
    (hpe : ∀ d ≤ 16, cPrimalBlockEnum d 30 ≤ 22 * 10 ^ 17) :
    RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator := by
  apply certificate_of_aeps_exec
  intro p k hk2 hkp hp32
  have hp33 : p ≤ 33 := by omega
  dsimp only
  intro basis input
  obtain ⟨hdet, hfit⟩ := input
  have hlay := layout_bufs (by omega : 1 ≤ k) hkp hp32
  obtain ⟨_, hsb_reg, _, _, hout, _, _⟩ := hlay
  let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
  have hB_init : readB s0 (DIMENSION_INPUT_BASE + 8) k = fun i j => basis i j :=
    readB_initial basis (by omega) hkp hp33 hfit
  have ha0 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by
    simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have ha1 : s0.getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase p k) := by
    simp [s0, riscvDimensionInitial, dimensionRegions, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have ha2 : s0.getReg .x12 = BitVec.ofNat 64 k := by
    simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have ha5 : s0.getReg .x15 = BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * k) := by
    simp [s0, riscvDimensionInitial, hsb_reg, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have hdisj_b_out : (DIMENSION_INPUT_BASE + 8) + 8 * k ≤ riscvDimensionOutputBase p k ∨
      riscvDimensionOutputBase p k + 8 * k ≤ DIMENSION_INPUT_BASE + 8 := by
    left
    have iw := inputLimbs_eq_one (by omega : 1 ≤ p) hp33
    unfold riscvDimensionOutputBase inputBytes
    rw [iw]
    have : k ≤ k * k := Nat.le_mul_self k
    omega
  have hinit_inv := aepsBasisInv_initial hk2 hkp hp33 ⟨hdet, hfit⟩
  obtain ⟨hdet_tr_b, hgs_init, hbD31, hbD32, hbD33, hrows_init⟩ := hinit_inv
  have hdet_tr : (Matrix.of (fun r c : Fin k => readB s0 (DIMENSION_INPUT_BASE + 8) k c r)).det ≠ 0 := by
    rwa [hB_init]
  have hbd_init : BlllBdBounds (fun r c : Fin k => basis c r) :=
    ⟨fun t ht ht31 => (show (bD (gramMat (fun r c : Fin k => basis c r)) t : ℚ) ≤ (2 : ℚ) ^ 1723 by exact_mod_cast hbD31 t ht ht31).trans (pow_le_pow_right₀ (by norm_num) (by decide)),
     fun hk32 => (show (bD (gramMat (fun r c : Fin k => basis c r)) 32 : ℚ) ≤ (2 : ℚ) ^ 1770 by exact_mod_cast hbD32 hk32).trans (pow_le_pow_right₀ (by norm_num) (by decide)),
     fun hk33 => (show (bD (gramMat (fun r c : Fin k => basis c r)) 33 : ℚ) ≤ (2 : ℚ) ^ 1817 by exact_mod_cast hbD33 hk33).trans (pow_le_pow_right₀ (by norm_num) (by decide))⟩
  have hrows_65 : ∀ r (hr : r < k), rowSqQ (fun r c : Fin k => basis c r) r hr ≤ (2 : ℚ) ^ 65 :=
    fun r hr => (rowSqQ_initial hk2 hkp hp33 hfit r hr).trans (by norm_num)
  obtain ⟨sf, cy, Bf, hrun, hcy_le, hfetch, hx5, hx10, hdet_bf, hfit_bf, hexec, hout_f⟩ :=
    run_dim33_of_init (mk_aepsExecCtx hk2 hkp hp32)
      rfl rfl rfl rfl hout hdisj_b_out
      (hstep p k hk2 hkp hp32)
      rfl ha0 ha1 ha2 ha5
      (data_initial basis (by omega) hkp hp33)
      hdet_tr
      (by rw [hB_init]; exact hgs_init)
      (by rw [hB_init]; exact hbd_init)
      (by rw [hB_init]; exact hrows_65)
  have hcy_bound : cy + 1 ≤ cycleBound := by
    have htot := aeps_total_cycles_le_dim32 hk2 (by omega : k ≤ 32)
      (HermiteSVP.AepsScheduleBounds.cBlockLLL_le_45e17 (by omega))
      (HermiteSVP.AepsScheduleBounds.cBlllBareiss_le_31e9 (by omega))
      (HermiteSVP.AepsScheduleBounds.cSrRow_le_11e11 (by omega))
      hpe
    unfold cycleBound
    omega
  have htr_eq : (Matrix.of (fun r c : Fin k => readB s0 (DIMENSION_INPUT_BASE + 8) k c r))ᵀ = basis := by
    ext i j
    rw [hB_init]
    rfl
  have hbf_eq : (Matrix.of Bf)ᵀ = fun i j => Bf j i := rfl
  exact ⟨sf, cy, Bf, hrun, hcy_bound, hfetch, hx5, hx10, hdet_bf, hfit_bf,
    by simpa only [htr_eq, hbf_eq] using hexec, hout_f⟩

/-- Phased top-level `dim-32` certificate wired directly to `AepsExec.run_dim33_of_init_phased`
and `aeps_total_cycles_le_dim32`. -/
theorem certificate_of_aeps_phased
    (PhaseInv : ∀ (p k : Nat) (_hk2 : 2 ≤ k) (_hkp : k ≤ p) (_hp32 : p ≤ 32),
      List AepsOp → State → Prop)
    (hinit : ∀ (p k : Nat) (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp32 : p ≤ 32) (s0 : State),
      29 ≤ k → AepsInv (mk_aepsExecCtx hk2 hkp hp32) s0 →
      (∀ r (hr : r < k), rowSqQ (readB s0 (DIMENSION_INPUT_BASE + 8) k) r hr ≤ (33 : ℚ) * (2 : ℚ) ^ 50) →
      PhaseInv p k hk2 hkp hp32 (schedOps k) s0)
    (hstep : ∀ (p k : Nat) (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp32 : p ≤ 32),
      AepsPhasedStepContract (mk_aepsExecCtx hk2 hkp hp32) (PhaseInv p k hk2 hkp hp32))
    (hpe : ∀ d ≤ 16, cPrimalBlockEnum d 30 ≤ 22 * 10 ^ 17) :
    RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator := by
  apply certificate_of_aeps_exec
  intro p k hk2 hkp hp32
  have hp33 : p ≤ 33 := by omega
  dsimp only
  intro basis input
  obtain ⟨hdet, hfit⟩ := input
  have hlay := layout_bufs (by omega : 1 ≤ k) hkp hp32
  obtain ⟨_, hsb_reg, _, _, hout, _, _⟩ := hlay
  let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
  have hB_init : readB s0 (DIMENSION_INPUT_BASE + 8) k = fun i j => basis i j :=
    readB_initial basis (by omega) hkp hp33 hfit
  have ha0 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by
    simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have ha1 : s0.getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase p k) := by
    simp [s0, riscvDimensionInitial, dimensionRegions, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have ha2 : s0.getReg .x12 = BitVec.ofNat 64 k := by
    simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have ha5 : s0.getReg .x15 = BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * k) := by
    simp [s0, riscvDimensionInitial, hsb_reg, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
  have hdisj_b_out : (DIMENSION_INPUT_BASE + 8) + 8 * k ≤ riscvDimensionOutputBase p k ∨
      riscvDimensionOutputBase p k + 8 * k ≤ DIMENSION_INPUT_BASE + 8 := by
    left
    have iw := inputLimbs_eq_one (by omega : 1 ≤ p) hp33
    unfold riscvDimensionOutputBase inputBytes
    rw [iw]
    have : k ≤ k * k := Nat.le_mul_self k
    omega
  have hinit_inv := aepsBasisInv_initial hk2 hkp hp33 ⟨hdet, hfit⟩
  obtain ⟨_, hgs_init, hbD31, hbD32, hbD33, _⟩ := hinit_inv
  have hdet_tr : (Matrix.of (fun r c : Fin k => readB s0 (DIMENSION_INPUT_BASE + 8) k c r)).det ≠ 0 := by
    rw [hB_init]
    change basisᵀ.det ≠ 0
    rwa [Matrix.det_transpose]
  have hbd_init : BlllBdBounds (fun r c : Fin k => basis c r) :=
    ⟨fun t ht ht31 => (show (bD (gramMat (fun r c : Fin k => basis c r)) t : ℚ) ≤ (2 : ℚ) ^ 1723 by exact_mod_cast hbD31 t ht ht31).trans (pow_le_pow_right₀ (by norm_num) (by decide)),
     fun hk32 => (show (bD (gramMat (fun r c : Fin k => basis c r)) 32 : ℚ) ≤ (2 : ℚ) ^ 1770 by exact_mod_cast hbD32 hk32).trans (pow_le_pow_right₀ (by norm_num) (by decide)),
     fun hk33 => (show (bD (gramMat (fun r c : Fin k => basis c r)) 33 : ℚ) ≤ (2 : ℚ) ^ 1817 by exact_mod_cast hbD33 hk33).trans (pow_le_pow_right₀ (by norm_num) (by decide))⟩
  have hrows_m0 := rowSqQ_initial hk2 hkp hp33 hfit
  obtain ⟨sf, cy, Bf, hrun, hcy_le, hfetch, hx5, hx10, hdet_bf, hfit_bf, hexec, hout_f⟩ :=
    run_dim33_of_init_phased (mk_aepsExecCtx hk2 hkp hp32)
      rfl rfl rfl rfl hout hdisj_b_out
      (PhaseInv p k hk2 hkp hp32)
      (hinit p k hk2 hkp hp32)
      (hstep p k hk2 hkp hp32)
      rfl ha0 ha1 ha2 ha5
      (data_initial basis (by omega) hkp hp33)
      hdet_tr
      (by rw [hB_init]; exact hgs_init)
      (by rw [hB_init]; exact hbd_init)
      (by rw [hB_init]; exact hrows_m0)
  have hcy_bound : cy + 1 ≤ cycleBound := by
    have htot := aeps_total_cycles_le_dim32 hk2 (by omega : k ≤ 32)
      (HermiteSVP.AepsScheduleBounds.cBlockLLL_le_45e17 (by omega))
      (HermiteSVP.AepsScheduleBounds.cBlllBareiss_le_31e9 (by omega))
      (HermiteSVP.AepsScheduleBounds.cSrRow_le_11e11 (by omega))
      hpe
    unfold cycleBound
    omega
  have htr_eq : (Matrix.of (fun r c : Fin k => readB s0 (DIMENSION_INPUT_BASE + 8) k c r))ᵀ = basis := by
    ext i j
    rw [hB_init]
    rfl
  have hbf_eq : (Matrix.of Bf)ᵀ = fun i j => Bf j i := rfl
  exact ⟨sf, cy, Bf, hrun, hcy_bound, hfetch, hx5, hx10, hdet_bf, hfit_bf,
    by simpa only [htr_eq, hbf_eq] using hexec, hout_f⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
