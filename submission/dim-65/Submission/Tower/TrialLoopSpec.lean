import Submission.Tower.TrialLoopPhaseSpec

/-!
# Outer Prime-Sweep Driver — Complete `trialEntryCode` & `RiscvDimensionSolvesWithin` (`TrialLoopSpec`)

Proves the complete end-to-end RV64IM `RandCps` + `ProbEq` specification of `trialEntryCode`
(`[0..83]`, `TrialLoopCode.lean`) chaining:
- Step 0 (`Step0Run` → early solve OR active `(m, detSqFp32)`),
- `qcnt256 := T_cap(m)` initialization & `dpPtr` caching,
- Phase 1 (Scale-A Light for `m ∈ {64, 65}`),
- Phase 2 (Scale-B Light, `18` primes),
- Phase 3 (Scale-B Heavy, `jMax - 18` primes),
- Unconditional `ECALL` halt (`HALT .success` on `fullSweepModel = true` with certified
  `HermiteShortVector GAMMA_NUM GAMMA_DEN basis (riscvDimensionOutput ...)`, `HALT .failure` otherwise),
strictly within `W_CLAIM` cycles on **100% of random tapes**!

Exports **`riscvDimensionSolvesWithin_of_contract`**, reducing `RiscvDimensionSolvesWithin` directly
to `REQUIRED_SUCCESS_PROBABILITY ≤ Pr{let b ← fullSweepModel C}[b = true]`!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 65536

namespace Submission.Tower

open scoped BigOperators ENNReal
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Rand Submission.Math.ProthPrimes
open OracleComp

-- =====================================================================
-- Section 1: Initial State & Halt Helpers
-- =====================================================================

/-- Exact `riscvDimensionOutput` equals `readOutVec` whenever `outputLimbs = 1` (`1 ≤ k ≤ p ≤ 65`). -/
theorem riscvDimensionOutput_eq_readOutVec {p k : Nat} {image : Image} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    (s : State) :
    riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN s =
      readOutVec s (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 k := by
  funext i
  unfold riscvDimensionOutput readOutVec rdW dimensionRegions
  dsimp only
  rw [outputLimbs_eq_one (by omega) hp]
  simp only [decodeSigned, Nat.mul_one, Nat.add_zero]

/-- Initial scratch memory in `riscvDimensionInitial` is all zeros on `[sb, sb + scratch.2)`. -/
theorem initial_scratch_zero {p k : Nat} {image : Image} {basis : Basis k}
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data.length ≤ MAX_DATA_BYTES)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let s0 := riscvDimensionInitial p image basis S_CLAIM GAMMA_NUM GAMMA_DEN
    ∀ a, regs.scratch.1 ≤ a → a < regs.scratch.1 + regs.scratch.2 → rdW s0 a = 0#64 := by
  dsimp only
  intro a ha1 ha2
  have hval := dimensionLayoutValid_all himg hdata hk hkp hp
  have hdb : a < Riscv.dataBase image := by
    have h1 := hval.2.2
    unfold dimensionRegions at h1 ha1 ha2; dsimp only at h1 ha1 ha2; omega
  have hout : riscvDimensionOutputBase p k ≤ a := by
    have h1 := output_end_le_scratch (image := image) hk hkp hp
    unfold dimensionRegions at h1 ha1; dsimp only at h1 ha1; omega
  have hdb64 : Riscv.dataBase image ≤ 2 ^ 64 := by
    unfold Riscv.dataBase MEMORY_BYTES; omega
  have haLt : a < 2 ^ 64 := lt_of_lt_of_le hdb hdb64
  unfold rdW MachineState.getMem riscvDimensionInitial
  dsimp only [MachineState.setReg]
  rw [bv64_toNat_eq haLt]
  have hnotIn : ¬(DIMENSION_INPUT_BASE ≤ a ∧ a < riscvDimensionOutputBase p k) := by omega
  have hnotRo : ¬(Riscv.dataBase image ≤ a) := by omega
  simp only [hnotIn, hnotRo, ↓reduceIte]; rfl

/-- Initial input buffer in `riscvDimensionInitial` decodes to `basis i j` for every eligible basis. -/
theorem initial_input_basis {p k : Nat} {image : Image} {basis : Basis k}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) (hIn : RiscvDimensionInput p basis) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let s0 := riscvDimensionInitial p image basis S_CLAIM GAMMA_NUM GAMMA_DEN
    ∀ i j : Fin k, (rdW s0 (regs.input.1 + 8 * (1 + i.val * k + j.val))).toInt = basis i j := by
  dsimp only
  intro i j
  have hlim := inputLimbs_eq_one (by omega) hp
  have hinEq := (inputBytes_le hk hkp hp).1
  have hidx : 1 + i.val * k + j.val < 1 + k * k := by
    have h1 : (i.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hj := j.isLt
    omega
  set addr := DIMENSION_INPUT_BASE + 8 * (1 + i.val * k + j.val)
  have haddrLt : addr < riscvDimensionOutputBase p k := by
    unfold riscvDimensionOutputBase addr; rw [hinEq]; omega
  have haddr64 : addr < 2 ^ 64 := by
    have hle := (inputBytes_le hk hkp hp).2
    unfold riscvDimensionOutputBase DIMENSION_INPUT_BASE at haddrLt; omega
  unfold rdW MachineState.getMem riscvDimensionInitial dimensionRegions
  dsimp only [MachineState.setReg]
  change BitVec.toInt (if DIMENSION_INPUT_BASE ≤ (BitVec.ofNat 64 addr).toNat ∧
             (BitVec.ofNat 64 addr).toNat < riscvDimensionOutputBase p k then _ else _) = basis i j
  rw [bv64_toNat_eq haddr64]
  have hcond : DIMENSION_INPUT_BASE ≤ addr ∧ addr < riscvDimensionOutputBase p k := ⟨by unfold addr; omega, haddrLt⟩
  simp only [hcond]
  have hdiv : (addr - DIMENSION_INPUT_BASE) / 8 = (i.val * k + j.val) + 1 := by unfold addr; omega
  rw [hdiv]
  unfold dimensionInputWord
  have hq : (i.val * k + j.val) / k = i.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hr : (i.val * k + j.val) % k = j.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [hlim, Nat.div_one, Nat.mod_one, hq, hr, i.isLt, j.isLt, and_self, ↓reduceDIte, signedLimb]
  have hfit := hIn.2 i j
  have hbits := (entryBits_bounds (by omega) hp).2
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 33 := Nat.pow_le_pow_right (by decide) hbits
  have hna : (basis i j).natAbs < 2 ^ 33 := lt_of_lt_of_le hfit hpow
  have hbd : -(2 ^ 63 : Int) ≤ basis i j ∧ basis i j < 2 ^ 63 := by
    have h1 : (basis i j).natAbs < 2 ^ 63 := lt_trans hna (by decide)
    cases h : basis i j with
    | ofNat n =>
      rw [h] at h1; change n < 2 ^ 63 at h1
      exact ⟨by omega, by omega⟩
    | negSucc n =>
      rw [h] at h1; simp only [Int.natAbs_negSucc] at h1
      exact ⟨by omega, by omega⟩
  exact BitVec.toInt_ofInt_eq_self (w := 64) (by decide) hbd.1 hbd.2

/-- `[78..79]`: `halt_ok` setup (`2` steps): sets `x5 = 1#64`, `x10 = 0#64`, lands at `myBase + 80` (`ECALL`). -/
private theorem trialEntry_haltOk {regions : MemoryRegions} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    (hS : TrialLoopAllSlices image myBase B) {s : State}
    (hpc : s.pc = pcAt (myBase + 78)) :
    ∃ sf : State, GuardedRuns regions image s sf 2 2 ∧
      sf.pc = pcAt (myBase + 80) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = 1#64 ∧ sf.getReg .x10 = 0#64 := by
  have hE : SliceAt image myBase (trialEntryCode myBase B) := by
    simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using hS.hTrial.entry
  obtain ⟨u0, ru0, hpc0, hm0, hx5_0, hr0⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hE (k := 78) (by rw [trialEntryCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨u1, ru1, hpc1, hm1, hx10_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hE (k := 79) (by rw [trialEntryCode_length]; decide) hpc0) hpc0 (by decide)
  exact ⟨u1, ru0.thenDo ru1, hpc1, hm1.trans hm0,
    (hr1 .x5 (by decide)).trans (hx5_0.trans (sext12_ofNat (by decide))),
    hx10_1.trans sext12_zero⟩

/-- `[81..82]`: `halt_fail` setup (`2` steps): sets `x5 = 1#64`, `x10 = 1#64`, lands at `myBase + 83` (`ECALL`). -/
private theorem trialEntry_haltFail {regions : MemoryRegions} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    (hS : TrialLoopAllSlices image myBase B) {s : State}
    (hpc : s.pc = pcAt (myBase + 81)) :
    ∃ sf : State, GuardedRuns regions image s sf 2 2 ∧
      sf.pc = pcAt (myBase + 83) ∧ sf.mem = s.mem ∧
      sf.getReg .x5 = 1#64 ∧ sf.getReg .x10 = 1#64 := by
  have hE : SliceAt image myBase (trialEntryCode myBase B) := by
    simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using hS.hTrial.entry
  obtain ⟨u0, ru0, hpc0, hm0, hx5_0, hr0⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hE (k := 81) (by rw [trialEntryCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨u1, ru1, hpc1, hm1, hx10_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hE (k := 82) (by rw [trialEntryCode_length]; decide) hpc0) hpc0 (by decide)
  exact ⟨u1, ru0.thenDo ru1, hpc1, hm1.trans hm0,
    (hr1 .x5 (by decide)).trans (hx5_0.trans (sext12_ofNat (by decide))),
    hx10_1.trans (sext12_ofNat (by decide))⟩

/-- Uniform postcondition at `ECALL` (`myBase + 80` for `ok = true`, `myBase + 83` for `ok = false`). -/
def TrialHaltPost {p k : Nat} {image : Image} (myBase : Nat) (basis : Basis k) (st : State) (ok : Bool) : Prop :=
  st.getReg .x5 = 1#64 ∧
  (if ok then
     st.pc = pcAt (myBase + 80) ∧ st.getReg .x10 = 0#64 ∧
     HermiteShortVector GAMMA_NUM GAMMA_DEN basis
       (readOutVec st (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 k)
   else
     st.pc = pcAt (myBase + 83) ∧ st.getReg .x10 = 1#64)

-- =====================================================================
-- Section 2: Phase 3 (`[64..77]`), Phase 2 (`[44..63]`), Phase 1 (`[25..43]`)
-- =====================================================================

/-- Clean post-phase dispatch helper for Phase 1 (`k0 = 41`) and Phase 2 (`k0 = 61`). -/
private theorem entry_postPhase_branch {regions : MemoryRegions} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    (hS : TrialLoopAllSlices image myBase B) {k0 : Nat} (hk0 : k0 = 41 ∨ k0 = 61)
    {s : State} {code : Nat} (hcd : code = 0 ∨ code = 1 ∨ code = 2)
    (hpc : s.pc = pcAt (myBase + k0)) (hx10 : s.getReg .x10 = BitVec.ofNat 64 code) :
    ∃ sf : State, GuardedRunsLe regions image s sf 5 5 ∧ sf.mem = s.mem ∧
      (code = 0 → sf.pc = pcAt (myBase + (k0 + 3)) ∧ ∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (code = 1 → sf.pc = pcAt (myBase + 80) ∧ sf.getReg .x5 = 1#64 ∧ sf.getReg .x10 = 0#64) ∧
      (code = 2 → sf.pc = pcAt (myBase + 83) ∧ sf.getReg .x5 = 1#64 ∧ sf.getReg .x10 = 1#64) := by
  have hE : SliceAt image myBase (trialEntryCode myBase B) := by
    simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using hS.hTrial.entry
  rcases hk0 with rfl | rfl
  · obtain ⟨u0, ru0, hpc0, hm0, hx5_0, hr0⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hE (k := 41) (by rw [trialEntryCode_length]; decide) hpc) hpc (by decide)
    rcases hcd with rfl | rfl | rfl
    · obtain ⟨u1, ru1, hpc1, hm1, hr1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hE (k := 42) (by rw [trialEntryCode_length]; decide) hpc0) hpc0
          (by rw [hr0 .x10 (by decide), hx10, hx5_0]; decide)
      obtain ⟨u2, ru2, hpc2, hm2, hr2⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hE (k := 43) (by rw [trialEntryCode_length]; decide) hpc1) hpc1
          (by rw [hr1 .x10, hr0 .x10 (by decide), hx10, getReg_x0])
      exact ⟨u2, (GuardedRunsLe.of_exact ((ru0.thenDo ru1).thenDo ru2)).mono (by decide) (by decide),
        hm2.trans (hm1.trans hm0),
        fun _ => ⟨hpc2, fun r hr => (hr2 r).trans ((hr1 r).trans (hr0 r (isBabaiSaved_ne_tl hr).1))⟩,
        (fun h => by cases h), (fun h => by cases h)⟩
    · obtain ⟨u1, ru1, hpc1, hm1, hr1⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hE (k := 42) (by rw [trialEntryCode_length]; decide) hpc0) hpc0
          (by rw [hr0 .x10 (by decide), hx10, hx5_0]; decide) (pcAt_br_tl myBase rfl (by decide) (by decide))
      obtain ⟨u2, ru2, hpc2, hm2, hx5_2, hx10_2⟩ := trialEntry_haltOk hS hpc1
      exact ⟨u2, (GuardedRunsLe.of_exact ((ru0.thenDo ru1).thenDo ru2)).mono (by decide) (by decide),
        hm2.trans (hm1.trans hm0),
        (fun h => by cases h), fun _ => ⟨hpc2, hx5_2, hx10_2⟩, (fun h => by cases h)⟩
    · obtain ⟨u1, ru1, hpc1, hm1, hr1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hE (k := 42) (by rw [trialEntryCode_length]; decide) hpc0) hpc0
          (by rw [hr0 .x10 (by decide), hx10, hx5_0]; decide)
      obtain ⟨u2, ru2, hpc2, hm2, hr2⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hE (k := 43) (by rw [trialEntryCode_length]; decide) hpc1) hpc1
          (by rw [hr1 .x10, hr0 .x10 (by decide), hx10, getReg_x0]; decide) (pcAt_br_tl myBase rfl (by decide) (by decide))
      obtain ⟨u3, ru3, hpc3, hm3, hx5_3, hx10_3⟩ := trialEntry_haltFail hS hpc2
      exact ⟨u3, (GuardedRunsLe.of_exact (((ru0.thenDo ru1).thenDo ru2).thenDo ru3)).mono (by decide) (by decide),
        hm3.trans (hm2.trans (hm1.trans hm0)),
        (fun h => by cases h), (fun h => by cases h), fun _ => ⟨hpc3, hx5_3, hx10_3⟩⟩
  · obtain ⟨u0, ru0, hpc0, hm0, hx5_0, hr0⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hE (k := 61) (by rw [trialEntryCode_length]; decide) hpc) hpc (by decide)
    rcases hcd with rfl | rfl | rfl
    · obtain ⟨u1, ru1, hpc1, hm1, hr1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hE (k := 62) (by rw [trialEntryCode_length]; decide) hpc0) hpc0
          (by rw [hr0 .x10 (by decide), hx10, hx5_0]; decide)
      obtain ⟨u2, ru2, hpc2, hm2, hr2⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hE (k := 63) (by rw [trialEntryCode_length]; decide) hpc1) hpc1
          (by rw [hr1 .x10, hr0 .x10 (by decide), hx10, getReg_x0])
      exact ⟨u2, (GuardedRunsLe.of_exact ((ru0.thenDo ru1).thenDo ru2)).mono (by decide) (by decide),
        hm2.trans (hm1.trans hm0),
        fun _ => ⟨hpc2, fun r hr => (hr2 r).trans ((hr1 r).trans (hr0 r (isBabaiSaved_ne_tl hr).1))⟩,
        (fun h => by cases h), (fun h => by cases h)⟩
    · obtain ⟨u1, ru1, hpc1, hm1, hr1⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hE (k := 62) (by rw [trialEntryCode_length]; decide) hpc0) hpc0
          (by rw [hr0 .x10 (by decide), hx10, hx5_0]; decide) (pcAt_br_tl myBase rfl (by decide) (by decide))
      obtain ⟨u2, ru2, hpc2, hm2, hx5_2, hx10_2⟩ := trialEntry_haltOk hS hpc1
      exact ⟨u2, (GuardedRunsLe.of_exact ((ru0.thenDo ru1).thenDo ru2)).mono (by decide) (by decide),
        hm2.trans (hm1.trans hm0),
        (fun h => by cases h), fun _ => ⟨hpc2, hx5_2, hx10_2⟩, (fun h => by cases h)⟩
    · obtain ⟨u1, ru1, hpc1, hm1, hr1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hE (k := 62) (by rw [trialEntryCode_length]; decide) hpc0) hpc0
          (by rw [hr0 .x10 (by decide), hx10, hx5_0]; decide)
      obtain ⟨u2, ru2, hpc2, hm2, hr2⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hE (k := 63) (by rw [trialEntryCode_length]; decide) hpc1) hpc1
          (by rw [hr1 .x10, hr0 .x10 (by decide), hx10, getReg_x0]; decide) (pcAt_br_tl myBase rfl (by decide) (by decide))
      obtain ⟨u3, ru3, hpc3, hm3, hx5_3, hx10_3⟩ := trialEntry_haltFail hS hpc2
      exact ⟨u3, (GuardedRunsLe.of_exact (((ru0.thenDo ru1).thenDo ru2).thenDo ru3)).mono (by decide) (by decide),
        hm3.trans (hm2.trans (hm1.trans hm0)),
        (fun h => by cases h), (fun h => by cases h), fun _ => ⟨hpc3, hx5_3, hx10_3⟩⟩

/-- Shared register & `dpPtr` invariant between phases in `trialEntryCode`. -/
def EntryBetweenRegs (curEpoch m k outPtr dataBase sb : Nat) (s : State) : Prop :=
  s.getReg .x22 = BitVec.ofNat 64 curEpoch ∧
  s.getReg .x23 = BitVec.ofNat 64 m ∧
  s.getReg .x24 = BitVec.ofNat 64 k ∧
  s.getReg .x25 = BitVec.ofNat 64 outPtr ∧
  s.getReg .x26 = BitVec.ofNat 64 dataBase ∧
  s.getReg .x27 = BitVec.ofNat 64 sb ∧
  rdW s (sb + OFF_TRIAL_DPPTR) = BitVec.ofNat 64 (dataBase + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40))

/-- Helper: `s >>> sh &&& 255#64 = unpackByte s (sh / 8)` for `sh ∈ {0, 8, 16, 24}`. -/
private theorem srli_andi255_eq_unpackByte (w : BitVec 64) {b : Nat} (_hb : b < 4) :
    (w >>> (8 * b)) &&& signExtend12 (BitVec.ofNat 12 255) = unpackByte w b := by
  have h255 : signExtend12 (BitVec.ofNat 12 255) = 255#64 := by decide
  rw [h255]; rfl

private theorem bv64_mul_nat (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod])

/-- Phase 3 (`[64..77]` → `ECALL` at `80`/`83`): Scale-B Heavy sweep (`[nLightPrimes, jMax)`). -/
private theorem trialEntry_phase3_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    {m detSqFp32 curEpoch q : Nat} (hm40 : 40 ≤ m) (hmk : m ≤ k) (hm1 : 1 ≤ m)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hEpLe : curEpoch ≤ 500) {s : State}
    (hInv : PhaseMemInv C m detSqFp32 curEpoch q s)
    (hpc : s.pc = pcAt (myBase + 64))
    (hR : EntryBetweenRegs curEpoch m k
            (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 (Riscv.dataBase image)
            (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 s) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let dp := dimParams m
    let p3Det := maxPhaseDetCyc m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes)
    ∃ joint : ProbComp ((State × Nat × Nat) × Bool),
      RandCps image (some regs) s (Prod.fst <$> joint) (p3Det + 20 + 28 * q) (p3Det + 20 + 28 * q) ∧
      ProbEq (Prod.snd <$> joint)
        (do let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) q
            pure (r3.1 == 1)) ∧
      ∀ res ∈ support joint, TrialHaltPost (p := p) (image := image) myBase basis res.1.1 res.2 ∧
        res.1.2.1 ≤ p3Det + 20 + 28 * q ∧ res.1.2.2 ≤ p3Det + 20 + 28 * q := by
  classical
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1; set outPtr := regs.output.1; set db := Riscv.dataBase image
  set dp := dimParams m
  have hdataLen : image.data.length ≤ MAX_DATA_BYTES := by rw [hdata]; exact fullRodata_length_le
  have hE : SliceAt image myBase (trialEntryCode myBase B) := by
    simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using hS.hTrial.entry
  have hv := dimParams_all_valid ⟨m - 40, by omega⟩; rw [show 40 + (m - 40) = m by omega] at hv
  have hs0 := dimParams_s0_bounds ⟨m - 40, by omega⟩; rw [show 40 + (m - 40) = m by omega] at hs0
  have hDpPtrBuf : BufOk regs image (sb + OFF_TRIAL_DPPTR) 1 false :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_TRIAL_DPPTR OFF_TRIAL_SCALARS; decide)
      (by unfold OFF_TRIAL_DPPTR OFF_TRIAL_SCALARS REGION_C_OFF; omega)
  have hRoBuf : BufOk regs image db RODATA_TOTAL_WORDS false := by
    have := bufOk_fullRodata (image := image) (p := p) (k := k) hdata (off := 0) (L := RODATA_TOTAL_WORDS) (by decide) (by decide)
    simpa only [Nat.add_zero] using this
  -- `[64..75]`: reload dpPtr, load flags & s0Heavy, set phase regs, call `runPhaseCode`
  obtain ⟨u0, ru0, hpc0, hm0, hx5_0, hr0⟩ := step_lui_ex (regions := regs) (fetch_of_slice hE (k := 64) (by rw [trialEntryCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨u1, ru1, hpc1, hm1', hx5_1, hr1⟩ := step_add_ex (regions := regs) (fetch_of_slice hE (k := 65) (by rw [trialEntryCode_length]; decide) hpc0) hpc0 (by decide)
  have hx5_1eq : u1.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_1, hr0 .x27 (by decide), hR.2.2.2.2.2.1, hx5_0, trial_lui_465, bv64_add]
  obtain ⟨u2, ru2, hpc2, hm2, hx14_2, hr2⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 66) (by rw [trialEntryCode_length]; decide) hpc1) hpc1 hDpPtrBuf
      (i := 0) (by decide) (by rw [hx5_1eq, ← bv64_add, BitVec.add_assoc, trial_add_465_dpptr, Nat.mul_zero, Nat.add_zero, bv64_add]) (by decide)
  have hx14_2eq : u2.getReg .x14 = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) := by
    rw [hx14_2, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [hm1', hm0]; exact hR.2.2.2.2.2.2
  obtain ⟨u3, ru3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 67) (by rw [trialEntryCode_length]; decide) hpc2) hpc2 hRoBuf
      (i := RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 2) (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega)
      (by rw [hx14_2eq, Common.bv64_add_sext12_nat (by decide)]; congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega) (by decide)
  have hx6_3eq : u3.getReg .x6 = packDimFlags dp := by
    rw [hx6_3]; unfold rdW MachineState.getMem; rw [hm2, hm1', hm0]
    rw [show db + 8 * (RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 2) =
          Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40) + 8 * 2 by
          unfold db RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega]
    exact rodata_dimParams_read hInv.hRo hm40 (by omega) (wIdx := 2) (by decide)
  obtain ⟨u4, ru4, hpc4, hm4, hx8_4, hr4⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 68) (by rw [trialEntryCode_length]; decide) hpc3) hpc3 (by decide)
  obtain ⟨u5, ru5, hpc5, hm5, hx19_5, hr5⟩ := step_srli_ex (regions := regs) (fetch_of_slice hE (k := 69) (by rw [trialEntryCode_length]; decide) hpc4) hpc4 (by decide)
  obtain ⟨u6, ru6, hpc6, hm6, hx19_6, hr6⟩ := step_andi_ex (regions := regs) (fetch_of_slice hE (k := 70) (by rw [trialEntryCode_length]; decide) hpc5) hpc5 (by decide)
  obtain ⟨u7, ru7, hpc7, hm7, hx18_7, hr7⟩ := step_srli_ex (regions := regs) (fetch_of_slice hE (k := 71) (by rw [trialEntryCode_length]; decide) hpc6) hpc6 (by decide)
  obtain ⟨u8, ru8, hpc8, hm8, hx18_8, hr8⟩ := step_andi_ex (regions := regs) (fetch_of_slice hE (k := 72) (by rw [trialEntryCode_length]; decide) hpc7) hpc7 (by decide)
  have hx14_8eq : u8.getReg .x14 = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) :=
    (hr8 .x14 (by decide)).trans ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans hx14_2eq)))))
  obtain ⟨u9, ru9, hpc9, hm9, hx20_9, hr9⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 73) (by rw [trialEntryCode_length]; decide) hpc8) hpc8 hRoBuf
      (i := RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 6) (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega)
      (by rw [hx14_8eq, Common.bv64_add_sext12_nat (by decide)]; congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega) (by decide)
  obtain ⟨u10, ru10, hpc10, hm10, hx21_10, hr10⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 74) (by rw [trialEntryCode_length]; decide) hpc9) hpc9 (by decide)
  obtain ⟨u11, ru11, hpc11, hm11, hx1_11, hr11⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hE (k := 75) (by rw [trialEntryCode_length]; decide) hpc10) hpc10
      (pcAt_add_signExtend21_rel (base := myBase) (fromIdx := 75) (toIdx := TRIAL_OFF_PHASE) (by decide) (by decide)) (by decide)
  have r011 := (((ru0.thenDo ru1).thenDo (ru2.thenDo ru3)).thenDo ((ru4.thenDo ru5).thenDo (ru6.thenDo ru7))).thenDo
    ((ru8.thenDo ru9).thenDo (ru10.thenDo ru11))
  have hm11_s : u11.mem = s.mem :=
    hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1'.trans hm0))))))))))
  have hkeep : ∀ r, r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → u11.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x8 ∧ r ≠ .x14 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2.2.2.2.2.2).trans ((hr9 r hne.2.2.2.2.2.2.2.1).trans
      ((hr8 r hne.2.2.2.2.2.1).trans ((hr7 r hne.2.2.2.2.2.1).trans ((hr6 r hne.2.2.2.2.2.2.1).trans
        ((hr5 r hne.2.2.2.2.2.2.1).trans ((hr4 r hne.2.2.2.1).trans ((hr3 r hne.2.2.1).trans
          ((hr2 r hne.2.2.2.2.1).trans ((hr1 r hne.2.1).trans (hr0 r hne.2.1)))))))))))
  have hFl := unpackDimFlags_exact hm40 (by omega)
  have hInv11 : PhaseMemInv C m detSqFp32 curEpoch q u11 :=
    phaseMemInv_update hInv (fun _ _ => by unfold rdW MachineState.getMem; rw [hm11_s])
      (by unfold rdW MachineState.getMem; rw [hm11_s]; exact hInv.hQcnt)
      (regionCEpochsLe_of_nonArena hm40 (by omega) hInv.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hm11_s])
  have hPhR : PhaseRegs true dp.jMax dp.nLightPrimes dp.s0HeavyFp32 (phaseN1TablePtr db m true false) curEpoch m k outPtr db sb u11 :=
    ⟨by rw [hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide),
            hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hx8_4]; decide,
     by rw [hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide), hx18_8, hx18_7,
            hr6 .x6 (by decide), hr5 .x6 (by decide), hr4 .x6 (by decide), hx6_3eq]
        exact (srli_andi255_eq_unpackByte _ (b := 1) (by decide)).trans hFl.2.1,
     by rw [hr11 .x19 (by decide), hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide),
            hr7 .x19 (by decide), hx19_6, hx19_5, hr4 .x6 (by decide), hx6_3eq]
        exact (srli_andi255_eq_unpackByte _ (b := 2) (by decide)).trans hFl.2.2.1,
     by rw [hr11 .x20 (by decide), hr10 .x20 (by decide), hx20_9]; unfold rdW MachineState.getMem
        rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1', hm0]
        rw [show db + 8 * (RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 6) =
              Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40) + 8 * 6 by
              unfold db RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega]
        exact rodata_dimParams_read hInv.hRo hm40 (by omega) (wIdx := 6) (by decide),
     by rw [hr11 .x21 (by decide), hx21_10]; simp only [phaseN1TablePtr, ↓reduceIte]; decide,
     (hkeep .x22 (by decide)).trans hR.1, (hkeep .x23 (by decide)).trans hR.2.1,
     (hkeep .x24 (by decide)).trans hR.2.2.1, (hkeep .x25 (by decide)).trans hR.2.2.2.1,
     (hkeep .x26 (by decide)).trans hR.2.2.2.2.1, (hkeep .x27 (by decide)).trans hR.2.2.2.2.2.1⟩
  obtain ⟨jP3, hrcP3, hpeqP3, hsuppP3⟩ :=
    runPhase_randCps_spec hS C himg hdata hk hkp hp hm40 hmk hm1 (ret := myBase + 76) hv.2.2.2.2.2.2.1 hv.2.2.2.2.1 (by have := hv.2.2.2.2.1; have := hv.2.2.2.2.2.1; omega)
      (fun h => by cases h) hs0.2.2.1 hs0.2.2.2.1 hdetLo hdetHi (by have := hS.hSmall.1; dsimp only [TRIAL_TOTAL_LEN] at *; omega)
      hInv11 (by rw [hpc11]) (by rw [hx1_11]) hPhR
  -- `[76..77]` + `halt_ok`/`halt_fail`:
  have hPost : ∀ r3 ∈ support jP3,
      ∃ sf : State, GuardedRunsLe regs image r3.1.1 sf 5 5 ∧ sf.mem = r3.1.1.mem ∧
        TrialHaltPost (p := p) myBase basis sf (r3.2.1 == 1) := fun r3 hr3 => by
    obtain ⟨hpc76, hx10_3, _, _, _, _, _, _, hc1, hcd⟩ := hsuppP3 r3 hr3
    obtain ⟨w0, rw0, hpcw0, hmw0, hx5_w0, hrw0⟩ :=
      step_li12_ex (regions := regs) (fetch_of_slice hE (k := 76) (by rw [trialEntryCode_length]; decide) hpc76) hpc76 (by decide)
    by_cases h1 : r3.2.1 = 1
    · rw [h1] at hx10_3 ⊢
      obtain ⟨w1, rw1, hpcw1, hmw1, hrw1⟩ :=
        step_bne_nt_ex (regions := regs) (fetch_of_slice hE (k := 77) (by rw [trialEntryCode_length]; decide) hpcw0) hpcw0
          (by rw [hrw0 .x10 (by decide), hx10_3, hx5_w0]; decide)
      obtain ⟨sf, rsf, hpcsf, hmsf, hx5f, hx10f⟩ := trialEntry_haltOk hS hpcw1
      have hmf : sf.mem = r3.1.1.mem := hmsf.trans (hmw1.trans hmw0)
      refine ⟨sf, (GuardedRunsLe.of_exact ((rw0.thenDo rw1).thenDo rsf)).mono (by decide) (by decide), hmf, hx5f, ?_⟩
      simp only [beq_self_eq_true, ↓reduceIte]
      have hSame : readOutVec sf outPtr k = readOutVec r3.1.1 outPtr k :=
        funext fun i => by unfold readOutVec rdW MachineState.getMem; rw [hmf]
      exact ⟨hpcsf, hx10f, by rw [hSame]; exact hc1 h1⟩
    · have hbeqF : (r3.2.1 == 1) = false := beq_false_of_ne h1
      obtain ⟨w1, rw1, hpcw1, hmw1, hrw1⟩ :=
        step_bne_taken_ex (regions := regs) (fetch_of_slice hE (k := 77) (by rw [trialEntryCode_length]; decide) hpcw0) hpcw0
          (by rw [hrw0 .x10 (by decide), hx10_3, hx5_w0]; rcases hcd with h0 | h1' | h2 <;> [rw [h0]; exact absurd h1' h1; rw [h2]] <;> decide)
          (pcAt_br_tl myBase rfl (by decide) (by decide))
      obtain ⟨sf, rsf, hpcsf, hmsf, hx5f, hx10f⟩ := trialEntry_haltFail hS hpcw1
      refine ⟨sf, (GuardedRunsLe.of_exact ((rw0.thenDo rw1).thenDo rsf)).mono (by decide) (by decide),
        hmsf.trans (hmw1.trans hmw0), hx5f, ?_⟩
      simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]; exact ⟨hpcsf, hx10f⟩
  let pick3 (st3 : State) (r3 : Nat × Nat) : ProbComp ((State × Nat × Nat) × Bool) :=
    if h : ∃ p3 ∈ support jP3, p3.1.1 = st3 ∧ p3.2 = r3 then
      let sp := (hPost h.choose h.choose_spec.1).choose_spec.1
      pure (((hPost h.choose h.choose_spec.1).choose, sp.choose, sp.choose_spec.choose), r3.1 == 1)
    else pure ((st3, 0, 0), r3.1 == 1)
  set p3Det := maxPhaseDetCyc m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes)
  have hB3 := joint_bind_tight (regions := regs) (image := image)
    (stTot := p3Det + 5 + 28 * q) (cyTot := p3Det + 5 + 28 * q)
    (st2 := fun _ _ => 5) (cy2 := fun _ _ => 5)
    (joint2 := pick3) (mdl2 := fun r3 => pure (r3.1 == 1))
    hrcP3 (by omega) hpeqP3
    (fun r3 hr3 => by
      have hex : ∃ p0 ∈ support jP3, p0.1.1 = r3.1.1 ∧ p0.2 = r3.2 := ⟨r3, hr3, rfl, rfl⟩
      dsimp only [pick3]; simp only [hex, ↓reduceDIte, map_pure]
      have hgl := (hPost hex.choose hex.choose_spec.1).choose_spec.1
      have hrun := Eq.mp (congrArg (fun x => GuardedRuns regs image x _ _ _) hex.choose_spec.2.1) hgl.choose_spec.choose_spec.2.2
      exact (RandCps.of_guardedRuns hrun).mono hgl.choose_spec.choose_spec.1 hgl.choose_spec.choose_spec.2.1)
    (fun _ _ => by dsimp only [pick3]; split <;> rw [map_pure] <;> exact ProbEq.refl _)
    (fun r3 hr3 => by
      have hb := hrcP3.1 r3.1 (by simp only [support_map, Set.mem_image]; exact ⟨r3, hr3, rfl⟩)
      exact ⟨by omega, by omega⟩)
  have hPre := joint_det_pre_ex r011 hB3.1 hB3.2.1
  refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun res hres => ?_⟩
  obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
  obtain ⟨r3, hr3, rF, hrF, rfl⟩ := hB3.2.2 q0 hq0
  have hex : ∃ p0 ∈ support jP3, p0.1.1 = r3.1.1 ∧ p0.2 = r3.2 := ⟨r3, hr3, rfl, rfl⟩
  dsimp only [pick3] at hrF; simp only [hex, ↓reduceDIte] at hrF
  simp only [support_pure, Set.mem_singleton_iff] at hrF; subst hrF
  have hsp3 := (hPost hex.choose hex.choose_spec.1).choose_spec
  have hb3 := hrcP3.1 r3.1 (by simp only [support_map, Set.mem_image]; exact ⟨r3, hr3, rfl⟩)
  have hle3 := hsp3.1.choose_spec.choose_spec
  rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
  exact ⟨Eq.mp (congrArg (fun m => TrialHaltPost (p := p) (image := image) myBase basis _ (m.1 == 1)) hex.choose_spec.2.2) hsp3.2.2, by omega, by omega⟩

/-- Phase 2 (`[44..63]` → Phase 3 → `ECALL`): Scale-B Light (`18` primes) + Scale-B Heavy. -/
private theorem trialEntry_phase2_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    {m detSqFp32 curEpoch q : Nat} (hm40 : 40 ≤ m) (hmk : m ≤ k) (hm1 : 1 ≤ m)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hEpLe : curEpoch ≤ 100) {s : State}
    (hInv : PhaseMemInv C m detSqFp32 curEpoch q s)
    (hpc : s.pc = pcAt (myBase + 44))
    (hR : EntryBetweenRegs curEpoch m k
            (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 (Riscv.dataBase image)
            (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 s) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let dp := dimParams m
    let p23Det := maxPhaseDetCyc m false false 0 dp.nLightPrimes +
                  maxPhaseDetCyc m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes)
    ∃ joint : ProbComp ((State × Nat × Nat) × Bool),
      RandCps image (some regs) s (Prod.fst <$> joint) (p23Det + 50 + 28 * q) (p23Det + 50 + 28 * q) ∧
      ProbEq (Prod.snd <$> joint)
        (do let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes q
            if r2.1 = 1 then pure true
            else if r2.1 ≠ 0 then pure false
            else do
              let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2
              pure (r3.1 == 1)) ∧
      ∀ res ∈ support joint, TrialHaltPost (p := p) (image := image) myBase basis res.1.1 res.2 ∧
        res.1.2.1 ≤ p23Det + 50 + 28 * q ∧ res.1.2.2 ≤ p23Det + 50 + 28 * q := by
  classical
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1; set outPtr := regs.output.1; set db := Riscv.dataBase image
  set dp := dimParams m
  have hdataLen : image.data.length ≤ MAX_DATA_BYTES := by rw [hdata]; exact fullRodata_length_le
  have hval := dimensionLayoutValid_all himg hdataLen hk hkp hp
  have hE : SliceAt image myBase (trialEntryCode myBase B) := by
    simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using hS.hTrial.entry
  have hv := dimParams_all_valid ⟨m - 40, by omega⟩; rw [show 40 + (m - 40) = m by omega] at hv
  have hs0 := dimParams_s0_bounds ⟨m - 40, by omega⟩; rw [show 40 + (m - 40) = m by omega] at hs0
  have hDpPtrBuf : BufOk regs image (sb + OFF_TRIAL_DPPTR) 1 false :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_TRIAL_DPPTR OFF_TRIAL_SCALARS; decide)
      (by unfold OFF_TRIAL_DPPTR OFF_TRIAL_SCALARS REGION_C_OFF; omega)
  have hRoBuf : BufOk regs image db RODATA_TOTAL_WORDS false := by
    have := bufOk_fullRodata (image := image) (p := p) (k := k) hdata (off := 0) (L := RODATA_TOTAL_WORDS) (by decide) (by decide)
    simpa only [Nat.add_zero] using this
  -- `[44..60]`: setup Scale-B Light & call `runPhaseCode`
  obtain ⟨u0, ru0, hpc0, hm0, hx5_0, hr0⟩ := step_lui_ex (regions := regs) (fetch_of_slice hE (k := 44) (by rw [trialEntryCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨u1, ru1, hpc1, hm1', hx5_1, hr1⟩ := step_add_ex (regions := regs) (fetch_of_slice hE (k := 45) (by rw [trialEntryCode_length]; decide) hpc0) hpc0 (by decide)
  have hx5_1eq : u1.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_1, hr0 .x27 (by decide), hR.2.2.2.2.2.1, hx5_0, trial_lui_465, bv64_add]
  obtain ⟨u2, ru2, hpc2, hm2, hx14_2, hr2⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 46) (by rw [trialEntryCode_length]; decide) hpc1) hpc1 hDpPtrBuf
      (i := 0) (by decide) (by rw [hx5_1eq, ← bv64_add, BitVec.add_assoc, trial_add_465_dpptr, Nat.mul_zero, Nat.add_zero, bv64_add]) (by decide)
  have hx14_2eq : u2.getReg .x14 = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) := by
    rw [hx14_2, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [hm1', hm0]; exact hR.2.2.2.2.2.2
  obtain ⟨u3, ru3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 47) (by rw [trialEntryCode_length]; decide) hpc2) hpc2 hRoBuf
      (i := RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 2) (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega)
      (by rw [hx14_2eq, Common.bv64_add_sext12_nat (by decide)]; congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega) (by decide)
  have hx6_3eq : u3.getReg .x6 = packDimFlags dp := by
    rw [hx6_3]; unfold rdW MachineState.getMem; rw [hm2, hm1', hm0]
    rw [show db + 8 * (RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 2) =
          Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40) + 8 * 2 by
          unfold db RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega]
    exact rodata_dimParams_read hInv.hRo hm40 (by omega) (wIdx := 2) (by decide)
  obtain ⟨u4, ru4, hpc4, hm4, hx8_4, hr4⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 48) (by rw [trialEntryCode_length]; decide) hpc3) hpc3 (by decide)
  obtain ⟨u5, ru5, hpc5, hm5, hx19_5, hr5⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 49) (by rw [trialEntryCode_length]; decide) hpc4) hpc4 (by decide)
  obtain ⟨u6, ru6, hpc6, hm6, hx18_6, hr6⟩ := step_srli_ex (regions := regs) (fetch_of_slice hE (k := 50) (by rw [trialEntryCode_length]; decide) hpc5) hpc5 (by decide)
  obtain ⟨u7, ru7, hpc7, hm7, hx18_7, hr7⟩ := step_andi_ex (regions := regs) (fetch_of_slice hE (k := 51) (by rw [trialEntryCode_length]; decide) hpc6) hpc6 (by decide)
  have hx14_7eq : u7.getReg .x14 = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) :=
    (hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans
      ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans hx14_2eq))))
  obtain ⟨u8, ru8, hpc8, hm8, hx20_8, hr8⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 52) (by rw [trialEntryCode_length]; decide) hpc7) hpc7 hRoBuf
      (i := RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 5) (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega)
      (by rw [hx14_7eq, Common.bv64_add_sext12_nat (by decide)]; congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega) (by decide)
  obtain ⟨u9, ru9, hpc9, hm9, hx21_9, hr9⟩ := step_addi_ex (regions := regs) (fetch_of_slice hE (k := 53) (by rw [trialEntryCode_length]; decide) hpc8) hpc8 (by decide)
  obtain ⟨u10, ru10, hpc10, hm10, hx5_10, hr10⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 54) (by rw [trialEntryCode_length]; decide) hpc9) hpc9 (by decide)
  obtain ⟨u11, ru11, hpc11, hm11, hx21_11, hr11⟩ := step_mul_ex (regions := regs) (fetch_of_slice hE (k := 55) (by rw [trialEntryCode_length]; decide) hpc10) hpc10 (by decide)
  obtain ⟨u12, ru12, hpc12, hm12, hx21_12, hr12⟩ := step_add_ex (regions := regs) (fetch_of_slice hE (k := 56) (by rw [trialEntryCode_length]; decide) hpc11) hpc11 (by decide)
  obtain ⟨u13, ru13, hpc13, hm13, hx5_13, hr13⟩ := step_lui_ex (regions := regs) (fetch_of_slice hE (k := 57) (by rw [trialEntryCode_length]; decide) hpc12) hpc12 (by decide)
  obtain ⟨u14, ru14, hpc14, hm14, hx21_14, hr14⟩ := step_add_ex (regions := regs) (fetch_of_slice hE (k := 58) (by rw [trialEntryCode_length]; decide) hpc13) hpc13 (by decide)
  obtain ⟨u15, ru15, hpc15, hm15, hx21_15, hr15⟩ := step_addi_ex (regions := regs) (fetch_of_slice hE (k := 59) (by rw [trialEntryCode_length]; decide) hpc14) hpc14 (by decide)
  obtain ⟨u16, ru16, hpc16, hm16, hx1_16, hr16⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hE (k := 60) (by rw [trialEntryCode_length]; decide) hpc15) hpc15
      (pcAt_add_signExtend21_rel (base := myBase) (fromIdx := 60) (toIdx := TRIAL_OFF_PHASE) (by decide) (by decide)) (by decide)
  have r016 := ((((ru0.thenDo ru1).thenDo (ru2.thenDo ru3)).thenDo ((ru4.thenDo ru5).thenDo (ru6.thenDo ru7))).thenDo
    (((ru8.thenDo ru9).thenDo (ru10.thenDo ru11)).thenDo ((ru12.thenDo ru13).thenDo (ru14.thenDo ru15)))).thenDo ru16
  have hm16_s : u16.mem = s.mem :=
    hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans
      (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1'.trans hm0)))))))))))))))
  have hkeep : ∀ r, r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → u16.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x8 ∧ r ≠ .x14 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr16 r hne.1).trans ((hr15 r hne.2.2.2.2.2.2.2.2).trans ((hr14 r hne.2.2.2.2.2.2.2.2).trans
      ((hr13 r hne.2.1).trans ((hr12 r hne.2.2.2.2.2.2.2.2).trans ((hr11 r hne.2.2.2.2.2.2.2.2).trans
        ((hr10 r hne.2.1).trans ((hr9 r hne.2.2.2.2.2.2.2.2).trans ((hr8 r hne.2.2.2.2.2.2.2.1).trans
          ((hr7 r hne.2.2.2.2.2.1).trans ((hr6 r hne.2.2.2.2.2.1).trans ((hr5 r hne.2.2.2.2.2.2.1).trans
            ((hr4 r hne.2.2.2.1).trans ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.2.2.2.1).trans
              ((hr1 r hne.2.1).trans (hr0 r hne.2.1))))))))))))))))
  have hFl := unpackDimFlags_exact hm40 (by omega)
  have hInv16 : PhaseMemInv C m detSqFp32 curEpoch q u16 :=
    phaseMemInv_update hInv (fun _ _ => by unfold rdW MachineState.getMem; rw [hm16_s])
      (by unfold rdW MachineState.getMem; rw [hm16_s]; exact hInv.hQcnt)
      (regionCEpochsLe_of_nonArena hm40 (by omega) hInv.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hm16_s])
  have hx21_16 : u16.getReg .x21 = BitVec.ofNat 64 (phaseN1TablePtr db m false false) := by
    have hm40bv : BitVec.ofNat 64 m + signExtend12 (BitVec.ofInt 12 (-40)) = BitVec.ofNat 64 (m - 40) := by
      have h1' : signExtend12 (BitVec.ofInt 12 (-40)) = BitVec.ofNat 64 (2 ^ 64 - 40) := by decide
      rw [h1', bv64_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      rw [show m + (2 ^ 64 - 40) = (m - 40) + 2 ^ 64 by omega, Nat.add_mod_right]
    have hx23_8 : u8.getReg .x23 = BitVec.ofNat 64 m :=
      (hr8 .x23 (by decide)).trans ((hr7 .x23 (by decide)).trans ((hr6 .x23 (by decide)).trans
        ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans ((hr3 .x23 (by decide)).trans
          ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans ((hr0 .x23 (by decide)).trans hR.2.1))))))))
    have hx26_11 : u11.getReg .x26 = BitVec.ofNat 64 db :=
      (hr11 .x26 (by decide)).trans ((hr10 .x26 (by decide)).trans ((hr9 .x26 (by decide)).trans
        ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans
          ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
            ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans ((hr0 .x26 (by decide)).trans hR.2.2.2.2.1)))))))))))
    rw [hr16 .x21 (by decide), hx21_15, hx21_14, hx5_13, hr13 .x21 (by decide), hx21_12, hx26_11,
        hx21_11, hr10 .x21 (by decide), hx21_9, hx23_8, hm40bv, hx5_10, sext12_ofNat (by decide),
        bv64_mul_nat, Nat.mul_comm (m - 40) 144, bv64_add, BitVec.add_assoc, trial_add_rodata_lightn1, bv64_add]
    congr 1; unfold phaseN1TablePtr; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hPhR : PhaseRegs false dp.nLightPrimes 0 dp.s0LightFp32 (phaseN1TablePtr db m false false) curEpoch m k outPtr db sb u16 :=
    ⟨by rw [hr16 .x8 (by decide), hr15 .x8 (by decide), hr14 .x8 (by decide), hr13 .x8 (by decide),
            hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide),
            hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hx8_4]; decide,
     by rw [hr16 .x18 (by decide), hr15 .x18 (by decide), hr14 .x18 (by decide), hr13 .x18 (by decide),
            hr12 .x18 (by decide), hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide),
            hr8 .x18 (by decide), hx18_7, hx18_6, hr5 .x6 (by decide), hr4 .x6 (by decide), hx6_3eq]
        exact (srli_andi255_eq_unpackByte _ (b := 2) (by decide)).trans hFl.2.2.1,
     by rw [hr16 .x19 (by decide), hr15 .x19 (by decide), hr14 .x19 (by decide), hr13 .x19 (by decide),
            hr12 .x19 (by decide), hr11 .x19 (by decide), hr10 .x19 (by decide), hr9 .x19 (by decide),
            hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hx19_5]; decide,
     by rw [hr16 .x20 (by decide), hr15 .x20 (by decide), hr14 .x20 (by decide), hr13 .x20 (by decide),
            hr12 .x20 (by decide), hr11 .x20 (by decide), hr10 .x20 (by decide), hr9 .x20 (by decide), hx20_8]
        unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1', hm0]
        rw [show db + 8 * (RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 5) =
              Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40) + 8 * 5 by
              unfold db RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega]
        exact rodata_dimParams_read hInv.hRo hm40 (by omega) (wIdx := 5) (by decide),
     hx21_16, (hkeep .x22 (by decide)).trans hR.1, (hkeep .x23 (by decide)).trans hR.2.1,
     (hkeep .x24 (by decide)).trans hR.2.2.1, (hkeep .x25 (by decide)).trans hR.2.2.2.1,
     (hkeep .x26 (by decide)).trans hR.2.2.2.2.1, (hkeep .x27 (by decide)).trans hR.2.2.2.2.2.1⟩
  obtain ⟨jP2, hrcP2, hpeqP2, hsuppP2⟩ :=
    runPhase_randCps_spec hS C himg hdata hk hkp hp hm40 hmk hm1 (ret := myBase + 61) (Nat.zero_le _)
      (by show (dimParams m).nLightPrimes ≤ 144; rw [hv.2.2.2.2.2.1]; decide)
      (by show curEpoch + 18 * ((dimParams m).nLightPrimes - 0) < 2 ^ 15; rw [hv.2.2.2.2.2.1]; omega)
      (fun _ => ⟨(fun h => by cases h), fun _ => by show (dimParams m).nLightPrimes ≤ 18; rw [hv.2.2.2.2.2.1]⟩) hs0.1 hs0.2.1 hdetLo hdetHi
      (by have := hS.hSmall.1; dsimp only [TRIAL_TOTAL_LEN] at *; omega)
      hInv16 (by rw [hpc16]) (by rw [hx1_16]) hPhR
  rw [Nat.sub_zero] at hrcP2 hpeqP2 hsuppP2
  set p2Det := maxPhaseDetCyc m false false 0 dp.nLightPrimes
  set p3Det := maxPhaseDetCyc m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes)
  let contMdl2 (r2 : Nat × Nat) : ProbComp Bool :=
    if r2.1 = 1 then pure true
    else if r2.1 ≠ 0 then pure false
    else do
      let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2
      pure (r3.1 == 1)
  have hAfter2 : ∀ p2 ∈ support jP2,
      ∃ jC : ProbComp ((State × Nat × Nat) × Bool),
        RandCps image (some regs) p2.1.1 (Prod.fst <$> jC) (p3Det + 25 + 28 * p2.2.2) (p3Det + 25 + 28 * p2.2.2) ∧
        ProbEq (Prod.snd <$> jC) (contMdl2 p2.2) ∧
        ∀ res ∈ support jC, TrialHaltPost (p := p) (image := image) myBase basis res.1.1 res.2 ∧
          res.1.2.1 ≤ p3Det + 25 + 28 * p2.2.2 ∧ res.1.2.2 ≤ p3Det + 25 + 28 * p2.2.2 := by
    intro p2 hp2
    obtain ⟨hpc61, hx10_2, hme2, hsav2, hq2, _, _, hc0_2, hc1_2, hcd2⟩ := hsuppP2 p2 hp2
    obtain ⟨w, rw_, hmw, h0w, h1w, h2w⟩ := entry_postPhase_branch hS (Or.inr rfl) hcd2 hpc61 hx10_2
    rcases hcd2 with h0 | h1 | h2
    · obtain ⟨hpc64, hsavw⟩ := h0w h0
      obtain ⟨hInv2, hx22_2⟩ := hc0_2 h0
      dsimp only [contMdl2]; rw [h0]; simp only [show (0 : Nat) ≠ 1 by decide, ne_eq, not_true_eq_false, ↓reduceIte]
      have hDpEq : rdW w (sb + OFF_TRIAL_DPPTR) = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) := by
        have h0w_m : rdW w (sb + OFF_TRIAL_DPPTR) = rdW p2.1.1 (sb + OFF_TRIAL_DPPTR) := by unfold rdW MachineState.getMem; rw [hmw]
        have hfit := arena_fits_scratch himg hk hkp hp hm40 (by omega)
        have hdb64 : db ≤ 2 ^ 64 := by unfold db Riscv.dataBase MEMORY_BYTES; omega
        have hltDp : sb + OFF_TRIAL_DPPTR < 2 ^ 64 :=
          lt_of_lt_of_le (show sb + OFF_TRIAL_DPPTR < sb + REGION_C_OFF by dsimp only [OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS, REGION_C_OFF]; omega)
            (le_trans (by have := Nat.add_le_add_left hfit sb; dsimp only [sb, regs] at this ⊢; omega) (hval.2.2.trans hdb64))
        rw [h0w_m, hme2.rdW_eq hltDp
            (phaseWritten_not_step0Core (by omega) (by omega) (Or.inl (output_end_le_scratch hk hkp hp)) (Or.inr (Or.inr (Or.inr rfl))))]
        unfold rdW MachineState.getMem; rw [hm16_s]; exact hR.2.2.2.2.2.2
      have hInvW : PhaseMemInv C m detSqFp32 (curEpoch + 18 * dp.nLightPrimes) p2.2.2 w :=
        phaseMemInv_update hInv2 (fun _ _ => by unfold rdW MachineState.getMem; rw [hmw])
          (by unfold rdW MachineState.getMem; rw [hmw]; exact hInv2.hQcnt)
          (regionCEpochsLe_of_nonArena hm40 (by omega) hInv2.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmw])
      have hRW : EntryBetweenRegs (curEpoch + 18 * dp.nLightPrimes) m k outPtr db sb w :=
        ⟨(hsavw .x22 (by decide)).trans hx22_2,
         (hsavw .x23 (by decide)).trans ((hsav2 .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhR.2.2.2.2.2.2.1),
         (hsavw .x24 (by decide)).trans ((hsav2 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhR.2.2.2.2.2.2.2.1),
         (hsavw .x25 (by decide)).trans ((hsav2 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhR.2.2.2.2.2.2.2.2.1),
         (hsavw .x26 (by decide)).trans ((hsav2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhR.2.2.2.2.2.2.2.2.2.1),
         (hsavw .x27 (by decide)).trans ((hsav2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhR.2.2.2.2.2.2.2.2.2.2),
         hDpEq⟩
      obtain ⟨j3, hrc3, hpeq3, hsupp3⟩ :=
        trialEntry_phase3_spec hS C himg hdata hk hkp hp hm40 hmk hm1 hdetLo hdetHi (by have := hv.2.2.2.2.2.1; dsimp only [dp] at *; omega) hInvW hpc64 hRW
      obtain ⟨jPre, hrcPre, hpeqPre, hsuppPre⟩ := joint_det_pre_le rw_ hrc3 hpeq3
      refine ⟨jPre, hrcPre.mono (by dsimp only [dp, p3Det]; omega) (by dsimp only [dp, p3Det]; omega), hpeqPre, fun res hres => ?_⟩
      obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq, _⟩ := hsuppPre res hres
      have hsp := hsupp3 q0 hq0
      have hsp1 := hsp.2.1; have hsp2 := hsp.2.2
      rw [h1eq, h2eq]; exact ⟨hsp.1, by dsimp only [dp, p3Det] at hsp1 hsteq ⊢; omega, by dsimp only [dp, p3Det] at hsp2 hcyeq ⊢; omega⟩
    · obtain ⟨hpc80, hx5, hx10⟩ := h1w h1
      dsimp only [contMdl2]; rw [h1]; simp only [↓reduceIte]
      rcases rw_ with ⟨stW, cyW, hstW, hcyW, runW⟩
      have hJ := joint_of_guardedRuns true runW
      refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
      have hSame : readOutVec w outPtr k = readOutVec p2.1.1 outPtr k :=
        funext fun i => by unfold readOutVec rdW MachineState.getMem; rw [hmw]
      exact ⟨⟨hx5, by simp only [↓reduceIte]; exact ⟨hpc80, hx10, by rw [hSame]; exact hc1_2 h1⟩⟩, by omega, by omega⟩
    · obtain ⟨hpc83, hx5, hx10⟩ := h2w h2
      dsimp only [contMdl2]; rw [h2]; simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      rcases rw_ with ⟨stW, cyW, hstW, hcyW, runW⟩
      have hJ := joint_of_guardedRuns false runW
      refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
      exact ⟨⟨hx5, by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hpc83, hx10⟩⟩, by omega, by omega⟩
  let pick2 (st2 : State) (r2 : Nat × Nat) : ProbComp ((State × Nat × Nat) × Bool) :=
    if h : ∃ p2 ∈ support jP2, p2.1.1 = st2 ∧ p2.2 = r2 then (hAfter2 h.choose h.choose_spec.1).choose
    else pure ((st2, 0, 0), false)
  have hB2 := joint_bind_tight (regions := regs) (image := image)
    (stTot := p2Det + p3Det + 25 + 28 * q) (cyTot := p2Det + p3Det + 25 + 28 * q)
    (st2 := fun _ r2 => p3Det + 25 + 28 * r2.2) (cy2 := fun _ r2 => p3Det + 25 + 28 * r2.2)
    (joint2 := pick2) (mdl2 := contMdl2) hrcP2 (by omega) hpeqP2
    (fun p2 hp2 => by
      have hex : ∃ p0 ∈ support jP2, p0.1.1 = p2.1.1 ∧ p0.2 = p2.2 := ⟨p2, hp2, rfl, rfl⟩
      dsimp only [pick2]; simp only [hex, ↓reduceDIte]
      have hsp := (hAfter2 hex.choose hex.choose_spec.1).choose_spec.1
      have h1 := Eq.mp (congrArg (fun x => RandCps image (some regs) x _ (p3Det + 25 + 28 * hex.choose.2.2) (p3Det + 25 + 28 * hex.choose.2.2)) hex.choose_spec.2.1) hsp
      exact Eq.mp (congrArg (fun m => RandCps image (some regs) p2.1.1 _ (p3Det + 25 + 28 * m.2) (p3Det + 25 + 28 * m.2)) hex.choose_spec.2.2) h1)
    (fun p2 hp2 => by
      have hex : ∃ p0 ∈ support jP2, p0.1.1 = p2.1.1 ∧ p0.2 = p2.2 := ⟨p2, hp2, rfl, rfl⟩
      dsimp only [pick2]; simp only [hex, ↓reduceDIte]
      have hpe := (hAfter2 hex.choose hex.choose_spec.1).choose_spec.2.1
      exact Eq.mp (congrArg (fun m => ProbEq _ (contMdl2 m)) hex.choose_spec.2.2) hpe)
    (fun p2 hp2 => by
      obtain ⟨_, _, _, _, hq2, hst2, hcy2, _⟩ := hsuppP2 p2 hp2
      exact ⟨by omega, by omega⟩)
  have hPre := joint_det_pre_ex r016 hB2.1 hB2.2.1
  refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun res hres => ?_⟩
  obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
  obtain ⟨p2, hp2, rC, hrC, rfl⟩ := hB2.2.2 q0 hq0
  have hex : ∃ p0 ∈ support jP2, p0.1.1 = p2.1.1 ∧ p0.2 = p2.2 := ⟨p2, hp2, rfl, rfl⟩
  dsimp only [pick2] at hrC; simp only [hex, ↓reduceDIte] at hrC
  have hsp2 := hsuppP2 p2 hp2
  have hspC := (hAfter2 hex.choose hex.choose_spec.1).choose_spec.2.2 rC hrC
  have hC1 : rC.1.2.1 ≤ p3Det + 25 + 28 * p2.2.2 := by rw [← hex.choose_spec.2.2]; exact hspC.2.1
  have hC2 : rC.1.2.2 ≤ p3Det + 25 + 28 * p2.2.2 := by rw [← hex.choose_spec.2.2]; exact hspC.2.2
  rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
  exact ⟨hspC.1, by omega, by omega⟩

-- =====================================================================
-- Section 3: Master `trialEntry_randCps_spec` & `riscvDimensionSolvesWithin_of_contract`
-- =====================================================================

/-- Phase 1 (`[27..43]` → Phase 2 → Phase 3 → `ECALL`): Scale-A Light for `m ∈ {64, 65}`. -/
private theorem trialEntry_phase1_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    {m detSqFp32 : Nat} (hm40 : 40 ≤ m) (hmk : m ≤ k) (hm1 : 1 ≤ m)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (h2s : (dimParams m).isTwoScale = true) {s : State}
    (hInv : PhaseMemInv C m detSqFp32 0 (dimParams m).tCap s)
    (hpc : s.pc = pcAt (myBase + 27))
    (hR : EntryBetweenRegs 0 m k
            (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 (Riscv.dataBase image)
            (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 s)
    (hx6 : s.getReg .x6 = packDimFlags (dimParams m))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (if (dimParams m).isTwoScale then 1 else 0))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40))) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let dp := dimParams m
    let p1Det := maxPhaseDetCyc m false true 7 (dp.nScaleAPrimes - 7)
    let p23Det := maxPhaseDetCyc m false false 0 dp.nLightPrimes +
                  maxPhaseDetCyc m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes)
    ∃ joint : ProbComp ((State × Nat × Nat) × Bool),
      RandCps image (some regs) s (Prod.fst <$> joint) (p1Det + p23Det + 75 + 28 * dp.tCap) (p1Det + p23Det + 75 + 28 * dp.tCap) ∧
      ProbEq (Prod.snd <$> joint)
        (do let r1 ← runPhaseModel C m hm1 false true dp.s0ScaleAFp32 detSqFp32 7 (dp.nScaleAPrimes - 7) dp.tCap
            if r1.1 = 1 then pure true
            else if r1.1 ≠ 0 then pure false
            else do
              let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes r1.2
              if r2.1 = 1 then pure true
              else if r2.1 ≠ 0 then pure false
              else do
                let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2
                pure (r3.1 == 1)) ∧
      ∀ res ∈ support joint, TrialHaltPost (p := p) (image := image) myBase basis res.1.1 res.2 := by
  classical
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1; set outPtr := regs.output.1; set db := Riscv.dataBase image
  set dp := dimParams m
  have hdataLen : image.data.length ≤ MAX_DATA_BYTES := by rw [hdata]; exact fullRodata_length_le
  have hval := dimensionLayoutValid_all himg hdataLen hk hkp hp
  have hE : SliceAt image myBase (trialEntryCode myBase B) := by
    simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using hS.hTrial.entry
  have hv := dimParams_all_valid ⟨m - 40, by omega⟩; rw [show 40 + (m - 40) = m by omega] at hv
  have hs0 := dimParams_s0_bounds ⟨m - 40, by omega⟩; rw [show 40 + (m - 40) = m by omega] at hs0
  have hFl := unpackDimFlags_exact hm40 (by omega)
  have hRoBuf : BufOk regs image db RODATA_TOTAL_WORDS false := by
    have := bufOk_fullRodata (image := image) (p := p) (k := k) hdata (off := 0) (L := RODATA_TOTAL_WORDS) (by decide) (by decide)
    simpa only [Nat.add_zero] using this
  have hSbArenaDb : sb + REGION_C_OFF + arenaTotalBytes m ≤ db := by
    have hfit := arena_fits_scratch himg hk hkp hp hm40 (by omega)
    have h1 : sb + REGION_C_OFF + arenaTotalBytes m ≤ sb + regs.scratch.2 := by
      have := Nat.add_le_add_left hfit sb; dsimp only [sb, regs] at this ⊢; omega
    exact le_trans h1 hval.2.2
  have hSbDb : sb + REGION_C_OFF ≤ db := le_trans (Nat.le_add_right _ _) hSbArenaDb
  have hDb64 : db ≤ 2 ^ 64 := by unfold db Riscv.dataBase MEMORY_BYTES; omega
  have hm64 : 64 ≤ m := by
    have h := hv.2.2.2.1; rw [h2s] at h
    cases h1 : (m == 64)
    · cases h2 : (m == 65)
      · rw [h1, h2] at h; cases h
      · exact Nat.le_of_succ_le (Nat.eq_of_beq_eq_true h2 ▸ le_refl 65)
    · exact (Nat.eq_of_beq_eq_true h1) ▸ le_refl _
  obtain ⟨p2, rp2, hpcp2, hmp2, hrp2⟩ :=
    step_beq_nt_ex (regions := regs) (fetch_of_slice hE (k := 27) (by rw [trialEntryCode_length]; decide) hpc) hpc
      (by rw [hx7, h2s, getReg_x0]; decide)
  obtain ⟨q0, rq0, hpcq0, hmq0, hx8_q0, hrq0⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 28) (by rw [trialEntryCode_length]; decide) hpcp2) hpcp2 (by decide)
  obtain ⟨q1, rq1, hpcq1, hmq1, hx19_q1, hrq1⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 29) (by rw [trialEntryCode_length]; decide) hpcq0) hpcq0 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx18_q2, hrq2⟩ := step_srli_ex (regions := regs) (fetch_of_slice hE (k := 30) (by rw [trialEntryCode_length]; decide) hpcq1) hpcq1 (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx18_q3, hrq3⟩ := step_andi_ex (regions := regs) (fetch_of_slice hE (k := 31) (by rw [trialEntryCode_length]; decide) hpcq2) hpcq2 (by decide)
  have hx14_q3 : q3.getReg .x14 = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) :=
    (hrq3 .x14 (by decide)).trans ((hrq2 .x14 (by decide)).trans ((hrq1 .x14 (by decide)).trans
      ((hrq0 .x14 (by decide)).trans ((hrp2 .x14).trans hx14))))
  obtain ⟨q4, rq4, hpcq4, hmq4, hx20_q4, hrq4⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 32) (by rw [trialEntryCode_length]; decide) hpcq3) hpcq3 hRoBuf
      (i := RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 7) (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega)
      (by rw [hx14_q3, Common.bv64_add_sext12_nat (by decide)]; congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega) (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx21_q5, hrq5⟩ := step_addi_ex (regions := regs) (fetch_of_slice hE (k := 33) (by rw [trialEntryCode_length]; decide) hpcq4) hpcq4 (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx5_q6, hrq6⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 34) (by rw [trialEntryCode_length]; decide) hpcq5) hpcq5 (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx21_q7, hrq7⟩ := step_mul_ex (regions := regs) (fetch_of_slice hE (k := 35) (by rw [trialEntryCode_length]; decide) hpcq6) hpcq6 (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx21_q8, hrq8⟩ := step_add_ex (regions := regs) (fetch_of_slice hE (k := 36) (by rw [trialEntryCode_length]; decide) hpcq7) hpcq7 (by decide)
  obtain ⟨q9, rq9, hpcq9, hmq9, hx5_q9, hrq9⟩ := step_lui_ex (regions := regs) (fetch_of_slice hE (k := 37) (by rw [trialEntryCode_length]; decide) hpcq8) hpcq8 (by decide)
  obtain ⟨q10, rq10, hpcq10, hmq10, hx21_q10, hrq10⟩ := step_add_ex (regions := regs) (fetch_of_slice hE (k := 38) (by rw [trialEntryCode_length]; decide) hpcq9) hpcq9 (by decide)
  obtain ⟨q11, rq11, hpcq11, hmq11, hx21_q11, hrq11⟩ := step_addi_ex (regions := regs) (fetch_of_slice hE (k := 39) (by rw [trialEntryCode_length]; decide) hpcq10) hpcq10 (by decide)
  obtain ⟨q12, rq12, hpcq12, hmq12, hx1_q12, hrq12⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hE (k := 40) (by rw [trialEntryCode_length]; decide) hpcq11) hpcq11
      (pcAt_add_signExtend21_rel (base := myBase) (fromIdx := 40) (toIdx := TRIAL_OFF_PHASE) (by decide) (by decide)) (by decide)
  have rP1Setup := ((rp2.thenDo rq0).thenDo ((rq1.thenDo rq2).thenDo (rq3.thenDo rq4))).thenDo
    (((rq5.thenDo rq6).thenDo (rq7.thenDo rq8)).thenDo ((rq9.thenDo rq10).thenDo (rq11.thenDo rq12)))
  have hmq12_s : q12.mem = s.mem :=
    hmq12.trans (hmq11.trans (hmq10.trans (hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans
      (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans (hmq0.trans hmp2))))))))))))
  have hkeepQ : ∀ r, r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → q12.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x8 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrq12 r hne.1).trans ((hrq11 r hne.2.2.2.2.2.2.2.2).trans ((hrq10 r hne.2.2.2.2.2.2.2.2).trans
      ((hrq9 r hne.2.1).trans ((hrq8 r hne.2.2.2.2.2.2.2.2).trans ((hrq7 r hne.2.2.2.2.2.2.2.2).trans
        ((hrq6 r hne.2.1).trans ((hrq5 r hne.2.2.2.2.2.2.2.2).trans ((hrq4 r hne.2.2.2.2.2.2.2.1).trans
          ((hrq3 r hne.2.2.2.2.2.1).trans ((hrq2 r hne.2.2.2.2.2.1).trans ((hrq1 r hne.2.2.2.2.2.2.1).trans
            ((hrq0 r hne.2.2.2.2.1).trans (hrp2 r)))))))))))))
  have hInvQ : PhaseMemInv C m detSqFp32 0 dp.tCap q12 :=
    phaseMemInv_update hInv (fun _ _ => by unfold rdW MachineState.getMem; rw [hmq12_s])
      (by unfold rdW MachineState.getMem; rw [hmq12_s]; exact hInv.hQcnt)
      (regionCEpochsLe_of_nonArena hm40 (by omega) hInv.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmq12_s])
  have hx21_q12 : q12.getReg .x21 = BitVec.ofNat 64 (phaseN1TablePtr db m false true) := by
    have hm64bv : BitVec.ofNat 64 m + signExtend12 (BitVec.ofInt 12 (-64)) = BitVec.ofNat 64 (m - 64) := by
      have h1' : signExtend12 (BitVec.ofInt 12 (-64)) = BitVec.ofNat 64 (2 ^ 64 - 64) := by decide
      rw [h1', bv64_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      rw [show m + (2 ^ 64 - 64) = (m - 64) + 2 ^ 64 by omega, Nat.add_mod_right]
    have hx23_q4 : q4.getReg .x23 = BitVec.ofNat 64 m :=
      (hrq4 .x23 (by decide)).trans ((hrq3 .x23 (by decide)).trans ((hrq2 .x23 (by decide)).trans
        ((hrq1 .x23 (by decide)).trans ((hrq0 .x23 (by decide)).trans ((hrp2 .x23).trans hR.2.1)))))
    have hx26_q7 : q7.getReg .x26 = BitVec.ofNat 64 db :=
      (hrq7 .x26 (by decide)).trans ((hrq6 .x26 (by decide)).trans ((hrq5 .x26 (by decide)).trans
        ((hrq4 .x26 (by decide)).trans ((hrq3 .x26 (by decide)).trans ((hrq2 .x26 (by decide)).trans
          ((hrq1 .x26 (by decide)).trans ((hrq0 .x26 (by decide)).trans ((hrp2 .x26).trans hR.2.2.2.2.1))))))))
    rw [hrq12 .x21 (by decide), hx21_q11, hx21_q10, hx5_q9, hrq9 .x21 (by decide), hx21_q8, hx26_q7,
        hx21_q7, hrq6 .x21 (by decide), hx21_q5, hx23_q4, hm64bv, hx5_q6, sext12_ofNat (by decide),
        bv64_mul_nat, Nat.mul_comm (m - 64) 72, bv64_add, BitVec.add_assoc, trial_add_rodata_scalean1, bv64_add]
    congr 1; unfold phaseN1TablePtr; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hPhRQ : PhaseRegs false dp.nScaleAPrimes 7 dp.s0ScaleAFp32 (phaseN1TablePtr db m false true) 0 m k outPtr db sb q12 :=
    ⟨by rw [hrq12 .x8 (by decide), hrq11 .x8 (by decide), hrq10 .x8 (by decide), hrq9 .x8 (by decide),
            hrq8 .x8 (by decide), hrq7 .x8 (by decide), hrq6 .x8 (by decide), hrq5 .x8 (by decide),
            hrq4 .x8 (by decide), hrq3 .x8 (by decide), hrq2 .x8 (by decide), hrq1 .x8 (by decide), hx8_q0]; decide,
     by rw [hrq12 .x18 (by decide), hrq11 .x18 (by decide), hrq10 .x18 (by decide), hrq9 .x18 (by decide),
            hrq8 .x18 (by decide), hrq7 .x18 (by decide), hrq6 .x18 (by decide), hrq5 .x18 (by decide),
            hrq4 .x18 (by decide), hx18_q3, hx18_q2, hrq1 .x6 (by decide), hrq0 .x6 (by decide), hrp2 .x6, hx6]
        exact (srli_andi255_eq_unpackByte _ (b := 3) (by decide)).trans hFl.2.2.2.1,
     by rw [hrq12 .x19 (by decide), hrq11 .x19 (by decide), hrq10 .x19 (by decide), hrq9 .x19 (by decide),
            hrq8 .x19 (by decide), hrq7 .x19 (by decide), hrq6 .x19 (by decide), hrq5 .x19 (by decide),
            hrq4 .x19 (by decide), hrq3 .x19 (by decide), hrq2 .x19 (by decide), hx19_q1]; decide,
     by rw [hrq12 .x20 (by decide), hrq11 .x20 (by decide), hrq10 .x20 (by decide), hrq9 .x20 (by decide),
            hrq8 .x20 (by decide), hrq7 .x20 (by decide), hrq6 .x20 (by decide), hrq5 .x20 (by decide), hx20_q4]
        unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1, hmq0, hmp2]
        rw [show db + 8 * (RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 7) =
              Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40) + 8 * 7 by
              unfold db RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega]
        exact rodata_dimParams_read hInv.hRo hm40 (by omega) (wIdx := 7) (by decide),
     hx21_q12, (hkeepQ .x22 (by decide)).trans hR.1, (hkeepQ .x23 (by decide)).trans hR.2.1,
     (hkeepQ .x24 (by decide)).trans hR.2.2.1, (hkeepQ .x25 (by decide)).trans hR.2.2.2.1,
     (hkeepQ .x26 (by decide)).trans hR.2.2.2.2.1, (hkeepQ .x27 (by decide)).trans hR.2.2.2.2.2.1⟩
  have hs0A := hs0.2.2.2.2 h2s
  have hnA8 : dp.nScaleAPrimes = 8 := by
    have hm6465 : m = 64 ∨ m = 65 := by omega
    rcases hm6465 with rfl | rfl <;> decide
  obtain ⟨jP1, hrcP1, hpeqP1, hsuppP1⟩ :=
    runPhase_randCps_spec hS C himg hdata hk hkp hp hm40 hmk hm1 (ret := myBase + 41) (by dsimp only [dp] at hnA8; omega)
      (by have := hv.2.2.2.2.2.2.2.1; have := hv.2.2.2.2.1; omega) (by have := hv.2.2.2.2.2.2.2.1; omega)
      (fun _ => ⟨fun _ => ⟨hm64, le_refl _, le_refl _⟩, fun h => by cases h⟩) hs0A.1 hs0A.2 hdetLo hdetHi
      (by have := hS.hSmall.1; dsimp only [TRIAL_TOTAL_LEN] at *; omega)
      hInvQ (by rw [hpcq12]) (by rw [hx1_q12]) hPhRQ
  set p1Det := maxPhaseDetCyc m false true 7 (dp.nScaleAPrimes - 7)
  set p23Det := maxPhaseDetCyc m false false 0 dp.nLightPrimes +
                maxPhaseDetCyc m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes)
  let contMdl1 (r1 : Nat × Nat) : ProbComp Bool :=
    if r1.1 = 1 then pure true
    else if r1.1 ≠ 0 then pure false
    else do
      let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes r1.2
      if r2.1 = 1 then pure true
      else if r2.1 ≠ 0 then pure false
      else do
        let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2
        pure (r3.1 == 1)
  have hAfter1 : ∀ p1 ∈ support jP1,
      ∃ jC : ProbComp ((State × Nat × Nat) × Bool),
        RandCps image (some regs) p1.1.1 (Prod.fst <$> jC) (p23Det + 55 + 28 * p1.2.2) (p23Det + 55 + 28 * p1.2.2) ∧
        ProbEq (Prod.snd <$> jC) (contMdl1 p1.2) ∧
        ∀ res ∈ support jC, TrialHaltPost (p := p) (image := image) myBase basis res.1.1 res.2 := by
    intro p1 hp1
    obtain ⟨hpc41, hx10_1, hme1, hsav1, hq1, _, _, hc0_1, hc1_1, hcd1⟩ := hsuppP1 p1 hp1
    obtain ⟨w, rw_, hmw, h0w, h1w, h2w⟩ := entry_postPhase_branch hS (Or.inl rfl) hcd1 hpc41 hx10_1
    rcases hcd1 with h0 | h1 | h2
    · obtain ⟨hpc44, hsavw⟩ := h0w h0
      obtain ⟨hInv1, hx22_1⟩ := hc0_1 h0
      dsimp only [contMdl1]; rw [h0]; simp only [show (0 : Nat) ≠ 1 by decide, ne_eq, not_true_eq_false, ↓reduceIte]
      have hDpEq : rdW w (sb + OFF_TRIAL_DPPTR) = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) := by
        have h0w_m : rdW w (sb + OFF_TRIAL_DPPTR) = rdW p1.1.1 (sb + OFF_TRIAL_DPPTR) := by unfold rdW MachineState.getMem; rw [hmw]
        have hltDp : sb + OFF_TRIAL_DPPTR < 2 ^ 64 :=
          lt_of_lt_of_le (show sb + OFF_TRIAL_DPPTR < sb + REGION_C_OFF by dsimp only [OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS, REGION_C_OFF]; omega) (hSbDb.trans hDb64)
        rw [h0w_m, hme1.rdW_eq hltDp
            (phaseWritten_not_step0Core (by omega) (by omega) (Or.inl (output_end_le_scratch hk hkp hp)) (Or.inr (Or.inr (Or.inr rfl))))]
        unfold rdW MachineState.getMem; rw [hmq12_s]; exact hR.2.2.2.2.2.2
      have hInvW : PhaseMemInv C m detSqFp32 (0 + 18 * (dp.nScaleAPrimes - 7)) p1.2.2 w :=
        phaseMemInv_update hInv1 (fun _ _ => by unfold rdW MachineState.getMem; rw [hmw])
          (by unfold rdW MachineState.getMem; rw [hmw]; exact hInv1.hQcnt)
          (regionCEpochsLe_of_nonArena hm40 (by omega) hInv1.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmw])
      have hRW : EntryBetweenRegs (0 + 18 * (dp.nScaleAPrimes - 7)) m k outPtr db sb w :=
        ⟨(hsavw .x22 (by decide)).trans hx22_1,
         (hsavw .x23 (by decide)).trans ((hsav1 .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhRQ.2.2.2.2.2.2.1),
         (hsavw .x24 (by decide)).trans ((hsav1 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhRQ.2.2.2.2.2.2.2.1),
         (hsavw .x25 (by decide)).trans ((hsav1 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhRQ.2.2.2.2.2.2.2.2.1),
         (hsavw .x26 (by decide)).trans ((hsav1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhRQ.2.2.2.2.2.2.2.2.2.1),
         (hsavw .x27 (by decide)).trans ((hsav1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPhRQ.2.2.2.2.2.2.2.2.2.2),
         hDpEq⟩
      obtain ⟨j23, hrc23, hpeq23, hsupp23⟩ :=
        trialEntry_phase2_spec hS C himg hdata hk hkp hp hm40 hmk hm1 hdetLo hdetHi (by have := hv.2.2.2.2.2.2.2.1; dsimp only [dp] at *; omega) hInvW hpc44 hRW
      obtain ⟨jPre, hrcPre, hpeqPre, hsuppPre⟩ := joint_det_pre_le rw_ hrc23 hpeq23
      refine ⟨jPre, hrcPre.mono (by dsimp only [dp, p23Det]; omega) (by dsimp only [dp, p23Det]; omega), hpeqPre, fun res hres => ?_⟩
      obtain ⟨q0, hq0, h2eq, h1eq, _⟩ := hsuppPre res hres
      rw [h1eq, h2eq]; exact (hsupp23 q0 hq0).1
    · obtain ⟨hpc80, hx5, hx10⟩ := h1w h1
      dsimp only [contMdl1]; rw [h1]; simp only [↓reduceIte]
      rcases rw_ with ⟨stW, cyW, hstW, hcyW, runW⟩
      have hJ := joint_of_guardedRuns true runW
      refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
      have hSame : readOutVec w outPtr k = readOutVec p1.1.1 outPtr k :=
        funext fun i => by unfold readOutVec rdW MachineState.getMem; rw [hmw]
      exact ⟨hx5, by simp only [↓reduceIte]; exact ⟨hpc80, hx10, by rw [hSame]; exact hc1_1 h1⟩⟩
    · obtain ⟨hpc83, hx5, hx10⟩ := h2w h2
      dsimp only [contMdl1]; rw [h2]; simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      rcases rw_ with ⟨stW, cyW, hstW, hcyW, runW⟩
      have hJ := joint_of_guardedRuns false runW
      refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
      exact ⟨hx5, by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hpc83, hx10⟩⟩
  let pick1 (st1 : State) (r1 : Nat × Nat) : ProbComp ((State × Nat × Nat) × Bool) :=
    if h : ∃ p1 ∈ support jP1, p1.1.1 = st1 ∧ p1.2 = r1 then (hAfter1 h.choose h.choose_spec.1).choose
    else pure ((st1, 0, 0), false)
  have hB1 := joint_bind_tight (regions := regs) (image := image)
    (stTot := p1Det + p23Det + 55 + 28 * dp.tCap) (cyTot := p1Det + p23Det + 55 + 28 * dp.tCap)
    (st2 := fun _ r1 => p23Det + 55 + 28 * r1.2) (cy2 := fun _ r1 => p23Det + 55 + 28 * r1.2)
    (joint2 := pick1) (mdl2 := contMdl1) hrcP1 (by omega) hpeqP1
    (fun p1 hp1 => by
      have hex : ∃ p0 ∈ support jP1, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
      dsimp only [pick1]; simp only [hex, ↓reduceDIte]
      have hsp := (hAfter1 hex.choose hex.choose_spec.1).choose_spec.1
      have h1 := Eq.mp (congrArg (fun x => RandCps image (some regs) x _ (p23Det + 55 + 28 * hex.choose.2.2) (p23Det + 55 + 28 * hex.choose.2.2)) hex.choose_spec.2.1) hsp
      exact Eq.mp (congrArg (fun m => RandCps image (some regs) p1.1.1 _ (p23Det + 55 + 28 * m.2) (p23Det + 55 + 28 * m.2)) hex.choose_spec.2.2) h1)
    (fun p1 hp1 => by
      have hex : ∃ p0 ∈ support jP1, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
      dsimp only [pick1]; simp only [hex, ↓reduceDIte]
      have hpe := (hAfter1 hex.choose hex.choose_spec.1).choose_spec.2.1
      exact Eq.mp (congrArg (fun m => ProbEq _ (contMdl1 m)) hex.choose_spec.2.2) hpe)
    (fun p1 hp1 => by
      obtain ⟨_, _, _, _, hq1, hst1, hcy1, _⟩ := hsuppP1 p1 hp1
      exact ⟨by omega, by omega⟩)
  have hPre := joint_det_pre_ex rP1Setup hB1.1 hB1.2.1
  refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun res hres => ?_⟩
  obtain ⟨q0, hq0, h2eq, h1eq, _⟩ := hPre.2.2 res hres
  obtain ⟨p1, hp1, rC, hrC, rfl⟩ := hB1.2.2 q0 hq0
  have hex : ∃ p0 ∈ support jP1, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
  dsimp only [pick1] at hrC; simp only [hex, ↓reduceDIte] at hrC
  have hspC := (hAfter1 hex.choose hex.choose_spec.1).choose_spec.2.2 rC hrC
  rw [h1eq, h2eq]; exact hspC

private theorem qcnt256Val_u128 (t : Nat) (ht : t < 2 ^ 100) :
    qcnt256Val (BitVec.ofNat 64 (t % 2 ^ 64)) (BitVec.ofNat 64 (t / 2 ^ 64)) 0#64 0#64 = t := by
  unfold qcnt256Val
  have h1 : (BitVec.ofNat 64 (t % 2 ^ 64)).toNat = t % 2 ^ 64 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt t (Nat.two_pow_pos 64))
  have h2 : (BitVec.ofNat 64 (t / 2 ^ 64)).toNat = t / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h0 : (0#64).toNat = 0 := BitVec.toNat_zero
  rw [h1, h2, h0]; omega

/-- **Master Specification of `trialEntryCode` (`[0..83]`):**
From `riscvDimensionInitial`, executes Step 0 + Phase 1 (Scale-A Light if `m ∈ {64, 65}`) + Phase 2
(Scale-B Light) + Phase 3 (Scale-B Heavy), reaching `ECALL` (`myBase + 80` or `myBase + 83`) strictly
within `W_CLAIM - 1` cycles on **100% of random tapes**, matching `fullSweepModel C` bit-for-bit in `ProbEq`,
with `HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st outPtr k)` on every `.success` outcome! -/
theorem trialEntry_randCps_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) (hIn : RiscvDimensionInput p basis)
    (hmy0 : myBase = 0)
    {s0 : State}
    (hs0Init : s0 = riscvDimensionInitial p image basis S_CLAIM GAMMA_NUM GAMMA_DEN)
    (hRo0 : RodataLoaded image s0)
    (hZero0 : ∀ a, (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 ≤ a →
      a < (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
          (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.2 →
      rdW s0 a = 0#64)
    (hBasis0 : ∀ i j : Fin k,
      (rdW s0 ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).input.1 + 8 * (1 + i.val * k + j.val))).toInt = basis i j)
    (hpc0 : s0.pc = pcAt myBase)
    (hx2 : s0.getReg .x2 = BitVec.ofNat 64 (Riscv.dataBase image))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).input.1)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    ∃ joint : ProbComp ((State × Nat × Nat) × Bool),
      RandCps image (some regs) s0 (Prod.fst <$> joint) (W_CLAIM - 1) (W_CLAIM - 1) ∧
      ProbEq (Prod.snd <$> joint) (fullSweepModel C) ∧
      ∀ res ∈ support joint, TrialHaltPost (p := p) (image := image) myBase basis res.1.1 res.2 := by
  classical
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1; set inPtr := regs.input.1; set outPtr := regs.output.1; set db := Riscv.dataBase image
  have hdataLen : image.data.length ≤ MAX_DATA_BYTES := by rw [hdata]; exact fullRodata_length_le
  have hval := dimensionLayoutValid_all himg hdataLen hk hkp hp
  have hE : SliceAt image myBase (trialEntryCode myBase B) := by
    simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using hS.hTrial.entry
  -- `[0..5]`: save challenge regs and call `Step0Run`
  obtain ⟨a0, ra0, hpca0, hma0, hx26_a0, hra0⟩ := step_mv_ex (regions := regs) (fetch_of_slice hE (k := 0) (by rw [trialEntryCode_length]; decide) (by simpa only [Nat.add_zero] using hpc0)) (by simpa only [Nat.add_zero] using hpc0) (by decide)
  obtain ⟨a1, ra1, hpca1, hma1, hx25_a1, hra1⟩ := step_mv_ex (regions := regs) (fetch_of_slice hE (k := 1) (by rw [trialEntryCode_length]; decide) hpca0) hpca0 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx24_a2, hra2⟩ := step_mv_ex (regions := regs) (fetch_of_slice hE (k := 2) (by rw [trialEntryCode_length]; decide) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx27_a3, hra3⟩ := step_mv_ex (regions := regs) (fetch_of_slice hE (k := 3) (by rw [trialEntryCode_length]; decide) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_mv_ex (regions := regs) (fetch_of_slice hE (k := 4) (by rw [trialEntryCode_length]; decide) hpca3) hpca3 (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx1_a5, hra5⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hE (k := 5) (by rw [trialEntryCode_length]; decide) hpca4) hpca4
      (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.1) (by decide)
  have ra05 := ((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5
  have hma5 : a5.mem = s0.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))
  obtain ⟨sSt0, rSt0, hpc6', hmeSt0, hsavSt0, hOutSt0⟩ :=
    C.step0_spec (by rw [← hs0Init]; exact ra05) (rodataLoaded_of_mem_eq hRo0 hma5)
      (fun a h1 h2 => by
        unfold rdW MachineState.getMem; rw [hma5]
        have hfitK : REGION_C_OFF + arenaTotalBytes k ≤
            (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.2 := by
          by_cases hk40 : 40 ≤ k
          · exact arena_fits_scratch himg hk hkp hp hk40 (by omega)
          · have hsz := scratch_size_ge himg hk hkp hp
            have htot : ∀ d, d < 40 → REGION_C_OFF + arenaTotalBytes d ≤ MIN_SCRATCH_BYTES := by decide
            exact le_trans (htot k (by omega)) hsz
        exact hZero0 a h1 (by rw [Nat.add_assoc] at h2; exact lt_of_lt_of_le h2 (Nat.add_le_add_left hfitK _)))
      (fun i j => by unfold rdW MachineState.getMem; rw [hma5]; exact hBasis0 i j)
      (by decide) hpca5 (by rw [hx1_a5, hmy0])
      ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans ((hra1 .x10 (by decide)).trans ((hra0 .x10 (by decide)).trans hx10))))))
      ((hra5 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans ((hra2 .x11 (by decide)).trans ((hra1 .x11 (by decide)).trans ((hra0 .x11 (by decide)).trans hx11))))))
      ((hra5 .x12 (by decide)).trans ((hra4 .x12 (by decide)).trans ((hra3 .x12 (by decide)).trans ((hra2 .x12 (by decide)).trans ((hra1 .x12 (by decide)).trans ((hra0 .x12 (by decide)).trans hx12))))))
      ((hra5 .x13 (by decide)).trans (hx13_a4.trans ((hra3 .x15 (by decide)).trans ((hra2 .x15 (by decide)).trans ((hra1 .x15 (by decide)).trans ((hra0 .x15 (by decide)).trans hx15))))))
  have hpc6 : sSt0.pc = pcAt (myBase + 6) := by rw [hmy0]; exact hpc6'
  cases hSt0 : C.step0Outcome with
  | solved =>
    rw [hSt0] at hOutSt0
    obtain ⟨b0, rb0, hpcb0, hmb0, hrb0⟩ :=
      step_bne_taken_ex (regions := regs) (fetch_of_slice hE (k := 6) (by rw [trialEntryCode_length]; decide) hpc6) hpc6
        (by rw [hOutSt0.1, getReg_x0]; decide) (pcAt_br_tl myBase rfl (by decide) (by decide))
    obtain ⟨sf, rsf, hpcsf, hmsf, hx5f, hx10f⟩ := trialEntry_haltOk hS hpcb0
    have rAll := ((GuardedRunsLe.of_exact ra05).thenDo rSt0).thenDo (GuardedRunsLe.of_exact (rb0.thenDo rsf))
    rcases rAll with ⟨stN, cyN, hstN, hcyN, runAll⟩
    have hJ := joint_of_guardedRuns true runAll
    have hWbig : STEP0_MAX_CYC + 100 ≤ W_CLAIM - 1 := by unfold STEP0_MAX_CYC W_CLAIM; omega
    refine ⟨_, hJ.1.mono (by omega) (by omega),
      hJ.2.trans (ProbEq.of_eq (by unfold fullSweepModel; rw [hSt0])), fun res hres => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
    have hmf : sf.mem = sSt0.mem := hmsf.trans hmb0
    have hSame : readOutVec sf outPtr k = readOutVec sSt0 outPtr k :=
      funext fun i => by unfold readOutVec rdW MachineState.getMem; rw [hmf]
    exact ⟨hx5f, by simp only [↓reduceIte]; exact ⟨hpcsf, hx10f, by rw [hSame]; exact hOutSt0.2⟩⟩
  | active m detSqFp32 =>
    rw [hSt0] at hOutSt0
    rcases hOutSt0 with ⟨hx10_0, hx11_0, hm40, hmk, hdetLo, hdetHi, hDetLo, hDetHi, hPost0⟩
    have hm1 : 1 ≤ m := by omega
    have hv := dimParams_all_valid ⟨m - 40, by omega⟩; rw [show 40 + (m - 40) = m by omega] at hv
    have hs0 := dimParams_s0_bounds ⟨m - 40, by omega⟩; rw [show 40 + (m - 40) = m by omega] at hs0
    have hWbud : fullSweepMaxCyc m ≤ W_CLAIM := by
      have h := fullSweepMaxCyc_le_W_CLAIM ⟨m - 40, by omega⟩; rwa [show 40 + (m - 40) = m by omega] at h
    set dp := dimParams m
    have hRoBuf : BufOk regs image db RODATA_TOTAL_WORDS false := by
      have := bufOk_fullRodata (image := image) (p := p) (k := k) hdata (off := 0) (L := RODATA_TOTAL_WORDS) (by decide) (by decide)
      simpa only [Nat.add_zero] using this
    have hQcntBuf : BufOk regs image (sb + OFF_QCNT256) 4 true :=
      scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_QCNT256; decide)
        (by unfold OFF_QCNT256 REGION_C_OFF; omega)
    have hDpBuf : BufOk regs image (sb + OFF_TRIAL_DPPTR) 1 true :=
      scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_TRIAL_DPPTR OFF_TRIAL_SCALARS; decide)
        (by unfold OFF_TRIAL_DPPTR OFF_TRIAL_SCALARS REGION_C_OFF; omega)
    have hRoSt0 : RodataLoaded image sSt0 :=
      rodataLoaded_of_memExcept (rodataLoaded_of_mem_eq hRo0 hma5) hmeSt0 fun a ha => by
        have h1 := hval.2.2; have h2 := output_end_le_scratch (image := image) hk hkp hp
        have hfit := arena_fits_scratch himg hk hkp hp hm40 (by omega)
        unfold Step0Written InRange REGION_C_OFF at *
        unfold regs sb outPtr dimensionRegions at *; dsimp only at *; omega
    -- `[6..24]`: BNE nt, save `m`, `curEpoch=0`, compute `dpPtr`, init `qcnt256 := T_cap`, store `dpPtr`
    obtain ⟨c0, rc0, hpcc0, hmc0, hrc0⟩ := step_bne_nt_ex (regions := regs) (fetch_of_slice hE (k := 6) (by rw [trialEntryCode_length]; decide) hpc6) hpc6 (by rw [hx10_0, getReg_x0])
    obtain ⟨c1, rc1, hpcc1, hmc1, hx23_c1, hrc1⟩ := step_mv_ex (regions := regs) (fetch_of_slice hE (k := 7) (by rw [trialEntryCode_length]; decide) hpcc0) hpcc0 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx22_c2, hrc2⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 8) (by rw [trialEntryCode_length]; decide) hpcc1) hpcc1 (by decide)
    obtain ⟨c3, rc3, hpcc3, hmc3, hx14_c3, hrc3⟩ := step_addi_ex (regions := regs) (fetch_of_slice hE (k := 9) (by rw [trialEntryCode_length]; decide) hpcc2) hpcc2 (by decide)
    obtain ⟨c4, rc4, hpcc4, hmc4, hx5_c4, hrc4⟩ := step_li12_ex (regions := regs) (fetch_of_slice hE (k := 10) (by rw [trialEntryCode_length]; decide) hpcc3) hpcc3 (by decide)
    obtain ⟨c5, rc5, hpcc5, hmc5, hx14_c5, hrc5⟩ := step_mul_ex (regions := regs) (fetch_of_slice hE (k := 11) (by rw [trialEntryCode_length]; decide) hpcc4) hpcc4 (by decide)
    obtain ⟨c6, rc6, hpcc6, hmc6, hx14_c6, hrc6⟩ := step_add_ex (regions := regs) (fetch_of_slice hE (k := 12) (by rw [trialEntryCode_length]; decide) hpcc5) hpcc5 (by decide)
    obtain ⟨c7, rc7, hpcc7, hmc7, hx5_c7, hrc7⟩ := step_lui_ex (regions := regs) (fetch_of_slice hE (k := 13) (by rw [trialEntryCode_length]; decide) hpcc6) hpcc6 (by decide)
    obtain ⟨c8, rc8, hpcc8, hmc8, hx14_c8, hrc8⟩ := step_add_ex (regions := regs) (fetch_of_slice hE (k := 14) (by rw [trialEntryCode_length]; decide) hpcc7) hpcc7 (by decide)
    obtain ⟨c9, rc9, hpcc9, hmc9, hx14_c9, hrc9⟩ := step_addi_ex (regions := regs) (fetch_of_slice hE (k := 15) (by rw [trialEntryCode_length]; decide) hpcc8) hpcc8 (by decide)
    obtain ⟨c10, rc10, hpcc10, hmc10, hx5_c10, hrc10⟩ := step_lui_ex (regions := regs) (fetch_of_slice hE (k := 16) (by rw [trialEntryCode_length]; decide) hpcc9) hpcc9 (by decide)
    obtain ⟨c11, rc11, hpcc11, hmc11, hx5_c11, hrc11⟩ := step_add_ex (regions := regs) (fetch_of_slice hE (k := 17) (by rw [trialEntryCode_length]; decide) hpcc10) hpcc10 (by decide)
    have hmc11 : c11.mem = sSt0.mem :=
      hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmc0))))))))))
    have hsSt0_regs : sSt0.getReg .x24 = BitVec.ofNat 64 k ∧ sSt0.getReg .x25 = BitVec.ofNat 64 outPtr ∧
        sSt0.getReg .x26 = BitVec.ofNat 64 db ∧ sSt0.getReg .x27 = BitVec.ofNat 64 sb :=
      ⟨(hsavSt0 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans (hx24_a2.trans ((hra1 .x12 (by decide)).trans ((hra0 .x12 (by decide)).trans hx12)))))),
       (hsavSt0 .x25 (by decide)).trans ((hra5 .x25 (by decide)).trans ((hra4 .x25 (by decide)).trans ((hra3 .x25 (by decide)).trans ((hra2 .x25 (by decide)).trans (hx25_a1.trans ((hra0 .x11 (by decide)).trans hx11)))))),
       (hsavSt0 .x26 (by decide)).trans ((hra5 .x26 (by decide)).trans ((hra4 .x26 (by decide)).trans ((hra3 .x26 (by decide)).trans ((hra2 .x26 (by decide)).trans ((hra1 .x26 (by decide)).trans (hx26_a0.trans hx2)))))),
       (hsavSt0 .x27 (by decide)).trans ((hra5 .x27 (by decide)).trans ((hra4 .x27 (by decide)).trans (hx27_a3.trans ((hra2 .x15 (by decide)).trans ((hra1 .x15 (by decide)).trans ((hra0 .x15 (by decide)).trans hx15))))))⟩
    have hx14_c9eq : c9.getReg .x14 = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) := by
      have hm40bv : BitVec.ofNat 64 m + signExtend12 (BitVec.ofInt 12 (-40)) = BitVec.ofNat 64 (m - 40) := by
        have h1' : signExtend12 (BitVec.ofInt 12 (-40)) = BitVec.ofNat 64 (2 ^ 64 - 40) := by decide
        rw [h1', bv64_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
        rw [show m + (2 ^ 64 - 40) = (m - 40) + 2 ^ 64 by omega, Nat.add_mod_right]
      rw [hx14_c9, hx14_c8, hx5_c7, hrc7 .x14 (by decide), hx14_c6, hrc5 .x26 (by decide), hrc4 .x26 (by decide),
          hrc3 .x26 (by decide), hrc2 .x26 (by decide), hrc1 .x26 (by decide), hrc0 .x26, hsSt0_regs.2.2.1,
          hx14_c5, hrc4 .x14 (by decide), hx14_c3, hrc2 .x23 (by decide), hx23_c1, hrc0 .x11, hx11_0, hm40bv,
          hx5_c4, sext12_ofNat (by decide), bv64_mul_nat, Nat.mul_comm (m - 40) 80, bv64_add, BitVec.add_assoc,
          trial_add_rodata_dp, bv64_add]
      congr 1; unfold DIM_PARAM_BYTES; omega
    have hx14_c11 : c11.getReg .x14 = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) :=
      (hrc11 .x14 (by decide)).trans ((hrc10 .x14 (by decide)).trans hx14_c9eq)
    have hx5_c11eq : c11.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
      rw [hx5_c11, hrc10 .x27 (by decide), hrc9 .x27 (by decide), hrc8 .x27 (by decide), hrc7 .x27 (by decide),
          hrc6 .x27 (by decide), hrc5 .x27 (by decide), hrc4 .x27 (by decide), hrc3 .x27 (by decide),
          hrc2 .x27 (by decide), hrc1 .x27 (by decide), hrc0 .x27, hsSt0_regs.2.2.2, hx5_c10, trial_lui_465, bv64_add]
    obtain ⟨c12, rc12, hpcc12, hmc12, hx6_c12, hrc12⟩ :=
      step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 18) (by rw [trialEntryCode_length]; decide) hpcc11) hpcc11 hRoBuf
        (i := RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 3) (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega)
        (by rw [hx14_c11, Common.bv64_add_sext12_nat (by decide)]; congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega) (by decide)
    obtain ⟨c13, rc13, hpcc13, hmc13, hx7_c13, hrc13⟩ :=
      step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 19) (by rw [trialEntryCode_length]; decide) hpcc12) hpcc12 hRoBuf
        (i := RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 4) (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega)
        (by rw [hrc12 .x14 (by decide), hx14_c11, Common.bv64_add_sext12_nat (by decide)]; congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega) (by decide)
    have hx5_c13 : c13.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := (hrc13 .x5 (by decide)).trans ((hrc12 .x5 (by decide)).trans hx5_c11eq)
    obtain ⟨c14, rc14, hpcc14, hq0W, hoth14, hrc14⟩ :=
      step_sd_buf_ex (regions := regs) (fetch_of_slice hE (k := 20) (by rw [trialEntryCode_length]; decide) hpcc13) hpcc13 hQcntBuf
        (i := 0) (by decide) (by rw [hx5_c13, ← bv64_add, BitVec.add_assoc, trial_add_465_qcnt, Nat.mul_zero, Nat.add_zero, bv64_add])
    have hSbArenaDb : sb + REGION_C_OFF + arenaTotalBytes m ≤ db := by
      have hfit := arena_fits_scratch himg hk hkp hp hm40 (by omega)
      have h1 : sb + REGION_C_OFF + arenaTotalBytes m ≤ sb + regs.scratch.2 := by
        have := Nat.add_le_add_left hfit sb; dsimp only [sb, regs] at this ⊢; omega
      exact le_trans h1 hval.2.2
    have hSbDb : sb + REGION_C_OFF ≤ db := le_trans (Nat.le_add_right _ _) hSbArenaDb
    have hDb64 : db ≤ 2 ^ 64 := by
      have h1 : db + image.data.length ≤ 2 ^ 64 := by
        have := hdataLen; unfold db Riscv.dataBase MEMORY_BYTES MAX_DATA_BYTES at *; omega
      exact Nat.le_of_add_right_le h1
    have hmk32 : 32 * m * k ≤ 135200 := by
      calc 32 * m * k ≤ 32 * 65 * 65 := Nat.mul_le_mul (Nat.mul_le_mul_left 32 (by omega)) (by omega)
        _ = 135200 := by decide
    obtain ⟨c15, rc15, hpcc15, hq1W, hoth15, hrc15⟩ :=
      step_sd_buf_ex (regions := regs) (fetch_of_slice hE (k := 21) (by rw [trialEntryCode_length]; decide) hpcc14) hpcc14 hQcntBuf
        (i := 1) (by decide) (by rw [hrc14 .x5, hx5_c13, ← bv64_add, BitVec.add_assoc, show BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1960)) = BitVec.ofNat 64 (OFF_QCNT256 + 8) by decide, bv64_add]; exact congrArg (BitVec.ofNat 64) (by omega))
    obtain ⟨c16, rc16, hpcc16, hq2W, hoth16, hrc16⟩ :=
      step_sd_buf_ex (regions := regs) (fetch_of_slice hE (k := 22) (by rw [trialEntryCode_length]; decide) hpcc15) hpcc15 hQcntBuf
        (i := 2) (by decide) (by rw [hrc15 .x5, hrc14 .x5, hx5_c13, ← bv64_add, BitVec.add_assoc, show BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1952)) = BitVec.ofNat 64 (OFF_QCNT256 + 16) by decide, bv64_add]; exact congrArg (BitVec.ofNat 64) (by omega))
    obtain ⟨c17, rc17, hpcc17, hq3W, hoth17, hrc17⟩ :=
      step_sd_buf_ex (regions := regs) (fetch_of_slice hE (k := 23) (by rw [trialEntryCode_length]; decide) hpcc16) hpcc16 hQcntBuf
        (i := 3) (by decide) (by rw [hrc16 .x5, hrc15 .x5, hrc14 .x5, hx5_c13, ← bv64_add, BitVec.add_assoc, show BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1944)) = BitVec.ofNat 64 (OFF_QCNT256 + 24) by decide, bv64_add]; exact congrArg (BitVec.ofNat 64) (by omega))
    obtain ⟨c18, rc18, hpcc18, hdpW, hoth18, hrc18⟩ :=
      step_sd_buf_ex (regions := regs) (fetch_of_slice hE (k := 24) (by rw [trialEntryCode_length]; decide) hpcc17) hpcc17 hDpBuf
        (i := 0) (by decide) (by rw [hrc17 .x5, hrc16 .x5, hrc15 .x5, hrc14 .x5, hx5_c13, ← bv64_add, BitVec.add_assoc, trial_add_465_dpptr, Nat.mul_zero, Nat.add_zero, bv64_add])
    have rc018 := (((((rc0.thenDo rc1).thenDo (rc2.thenDo rc3)).thenDo ((rc4.thenDo rc5).thenDo (rc6.thenDo rc7))).thenDo
      (((rc8.thenDo rc9).thenDo (rc10.thenDo rc11)).thenDo ((rc12.thenDo rc13).thenDo (rc14.thenDo rc15)))).thenDo
      ((rc16.thenDo rc17).thenDo rc18))
    have hc18_pres : ∀ a, a < 2 ^ 64 →
        (a < sb + OFF_QCNT256 ∨ sb + OFF_QCNT256 + 32 ≤ a) →
        (a < sb + OFF_TRIAL_DPPTR ∨ sb + OFF_TRIAL_DPPTR + 8 ≤ a) →
        rdW c18 a = rdW sSt0 a := fun a ha h1 h2 => by
      rw [hoth18 a ha (by rcases h2 with h2 | h2 <;> omega), hoth17 a ha (by rcases h1 with h1 | h1 <;> omega),
          hoth16 a ha (by rcases h1 with h1 | h1 <;> omega), hoth15 a ha (by rcases h1 with h1 | h1 <;> omega),
          hoth14 a ha (by rcases h1 with h1 | h1 <;> omega)]
      unfold rdW MachineState.getMem; rw [hmc13, hmc12, hmc11]
    have hQcnt18 : qcnt256Val (rdW c18 (sb + OFF_QCNT256 + 0)) (rdW c18 (sb + OFF_QCNT256 + 8))
        (rdW c18 (sb + OFF_QCNT256 + 16)) (rdW c18 (sb + OFF_QCNT256 + 24)) = dp.tCap := by
      have hqLt : ∀ off, off < 32 → sb + OFF_QCNT256 + off < 2 ^ 64 := fun off ho =>
        lt_of_lt_of_le (by dsimp only [OFF_QCNT256, REGION_C_OFF]; omega : sb + OFF_QCNT256 + off < sb + REGION_C_OFF) (hSbDb.trans hDb64)
      have hw0 : rdW c18 (sb + OFF_QCNT256 + 0) = BitVec.ofNat 64 (dp.tCap % 2 ^ 64) := by
        rw [hoth18 _ (hqLt 0 (by decide)) (by dsimp only [OFF_QCNT256, OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega),
            hoth17 _ (hqLt 0 (by decide)) (by omega), hoth16 _ (hqLt 0 (by decide)) (by omega), hoth15 _ (hqLt 0 (by decide)) (by omega),
            show sb + OFF_QCNT256 + 0 = sb + OFF_QCNT256 + 8 * 0 by omega, hq0W, hrc13 .x6 (by decide), hx6_c12]
        unfold rdW MachineState.getMem; rw [hmc11]
        rw [show db + 8 * (RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 3) =
              Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40) + 8 * 3 by
              unfold db RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega]
        exact rodata_dimParams_read hRoSt0 hm40 (by omega) (wIdx := 3) (by decide)
      have hw1 : rdW c18 (sb + OFF_QCNT256 + 8) = BitVec.ofNat 64 (dp.tCap / 2 ^ 64) := by
        rw [hoth18 _ (hqLt 8 (by decide)) (by dsimp only [OFF_QCNT256, OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega),
            hoth17 _ (hqLt 8 (by decide)) (by omega), hoth16 _ (hqLt 8 (by decide)) (by omega),
            show sb + OFF_QCNT256 + 8 = sb + OFF_QCNT256 + 8 * 1 by omega, hq1W, hrc14 .x7, hx7_c13]
        unfold rdW MachineState.getMem; rw [hmc12, hmc11]
        rw [show db + 8 * (RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 4) =
              Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40) + 8 * 4 by
              unfold db RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega]
        exact rodata_dimParams_read hRoSt0 hm40 (by omega) (wIdx := 4) (by decide)
      have hw2 : rdW c18 (sb + OFF_QCNT256 + 16) = 0#64 := by
        rw [hoth18 _ (hqLt 16 (by decide)) (by dsimp only [OFF_QCNT256, OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega),
            hoth17 _ (hqLt 16 (by decide)) (by omega), show sb + OFF_QCNT256 + 16 = sb + OFF_QCNT256 + 8 * 2 by omega, hq2W, getReg_x0]
      have hw3 : rdW c18 (sb + OFF_QCNT256 + 24) = 0#64 := by
        rw [hoth18 _ (hqLt 24 (by decide)) (by dsimp only [OFF_QCNT256, OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega),
            show sb + OFF_QCNT256 + 24 = sb + OFF_QCNT256 + 8 * 3 by omega, hq3W, getReg_x0]
      rw [hw0, hw1, hw2, hw3]
      exact qcnt256Val_u128 dp.tCap hv.2.2.2.2.2.2.2.2.1
    have hEp18 : RegionCEpochsLe c18 sb m 0 := by
      refine regionCEpochsLe_zero_of_all_zero (fun a h1 h2 => ?_) hm40 (by omega)
      have haLt : a < 2 ^ 64 := lt_of_lt_of_le h2 (hSbArenaDb.trans hDb64)
      rw [hc18_pres a haLt (Or.inr (le_trans (show sb + OFF_QCNT256 + 32 ≤ sb + REGION_C_OFF by dsimp only [OFF_QCNT256, REGION_C_OFF]; omega) h1))
          (Or.inr (le_trans (show sb + OFF_TRIAL_DPPTR + 8 ≤ sb + REGION_C_OFF by dsimp only [OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS, REGION_C_OFF]; omega) h1))]
      rw [hmeSt0.rdW_eq haLt (by
        have hOut := output_end_le_scratch (image := image) hk hkp hp
        dsimp only [Step0Written, InRange]
        rintro (⟨_, hr⟩ | ⟨_, hr⟩)
        · exact absurd hr (not_lt_of_ge h1)
        · exact absurd (lt_of_lt_of_le hr hOut) (not_lt_of_ge (le_trans (Nat.le_add_right sb REGION_C_OFF) h1)))]
      unfold rdW MachineState.getMem; rw [hma5]
      exact hZero0 a (le_trans (Nat.le_add_right _ _) h1) (by
        have hfitM := arena_fits_scratch himg hk hkp hp hm40 (by omega)
        dsimp only [regs] at *; omega)
    have hInv18 : PhaseMemInv C m detSqFp32 0 dp.tCap c18 := by
      refine { hRo := ⟨hRoSt0.1, fun idx hidx => by
                 have hdb := fullRodata_dataBase_eq hRoSt0.1; rw [fullRodataWords_length] at hidx
                 have hge : db ≤ Riscv.dataBase image + 8 * idx := Nat.le_add_right _ _
                 exact (hc18_pres _ (by rw [hdb]; unfold RODATA_TOTAL_BYTES RODATA_TOTAL_WORDS at *; omega)
                   (Or.inr (le_trans (show sb + OFF_QCNT256 + 32 ≤ sb + REGION_C_OFF by dsimp only [OFF_QCNT256, REGION_C_OFF]; omega) (hSbDb.trans hge)))
                   (Or.inr (le_trans (show sb + OFF_TRIAL_DPPTR + 8 ≤ sb + REGION_C_OFF by dsimp only [OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS, REGION_C_OFF]; omega) (hSbDb.trans hge)))).trans
                   (hRoSt0.2 idx (by rw [fullRodataWords_length]; exact hidx))⟩
               hStep0 := C.step0Post_congr (fun a ha => by
                 change InRange a sb (sb + 16) ∨ InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * m * k) ∨
                        InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) at ha
                 exact hc18_pres a
                   (by rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                       · exact lt_of_lt_of_le h2 (le_trans (show sb + 16 ≤ sb + REGION_C_OFF by dsimp only [REGION_C_OFF]; omega) (hSbDb.trans hDb64))
                       · exact lt_of_lt_of_le h2 (le_trans (show sb + OFF_B_ORIG + 32 * m * k ≤ sb + REGION_C_OFF by have := hmk32; dsimp only [OFF_B_ORIG, REGION_C_OFF]; omega) (hSbDb.trans hDb64))
                       · exact lt_of_lt_of_le h2 (le_trans (show sb + OFF_T_SQ + 16 ≤ sb + REGION_C_OFF by dsimp only [OFF_T_SQ, REGION_C_OFF]; omega) (hSbDb.trans hDb64)))
                   (by rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                       · exact Or.inl (lt_of_lt_of_le h2 (show sb + 16 ≤ sb + OFF_QCNT256 by dsimp only [OFF_QCNT256]; omega))
                       · exact Or.inl (lt_of_lt_of_le h2 (show sb + OFF_B_ORIG + 32 * m * k ≤ sb + OFF_QCNT256 by have := hmk32; dsimp only [OFF_B_ORIG, OFF_QCNT256]; omega))
                       · exact Or.inl (lt_of_lt_of_le h2 (show sb + OFF_T_SQ + 16 ≤ sb + OFF_QCNT256 by dsimp only [OFF_T_SQ, OFF_QCNT256]; omega)))
                   (by rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                       · exact Or.inl (lt_of_lt_of_le h2 (show sb + 16 ≤ sb + OFF_TRIAL_DPPTR by dsimp only [OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega))
                       · exact Or.inl (lt_of_lt_of_le h2 (show sb + OFF_B_ORIG + 32 * m * k ≤ sb + OFF_TRIAL_DPPTR by have := hmk32; dsimp only [OFF_B_ORIG, OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega))
                       · exact Or.inl (lt_of_lt_of_le h2 (show sb + OFF_T_SQ + 16 ≤ sb + OFF_TRIAL_DPPTR by dsimp only [OFF_T_SQ, OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega)))) hPost0
               hDetLo := (hc18_pres _ (lt_of_lt_of_le (show sb + 0 < sb + REGION_C_OFF by dsimp only [REGION_C_OFF]; omega) (hSbDb.trans hDb64))
                 (Or.inl (show sb + 0 < sb + OFF_QCNT256 by dsimp only [OFF_QCNT256]; omega))
                 (Or.inl (show sb + 0 < sb + OFF_TRIAL_DPPTR by dsimp only [OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega))).trans hDetLo
               hDetHi := (hc18_pres _ (lt_of_lt_of_le (show sb + 8 < sb + REGION_C_OFF by dsimp only [REGION_C_OFF]; omega) (hSbDb.trans hDb64))
                 (Or.inl (show sb + 8 < sb + OFF_QCNT256 by dsimp only [OFF_QCNT256]; omega))
                 (Or.inl (show sb + 8 < sb + OFF_TRIAL_DPPTR by dsimp only [OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS]; omega))).trans hDetHi
               hQcnt := hQcnt18, hEpochs := hEp18 }
    have hR18 : EntryBetweenRegs 0 m k outPtr db sb c18 := by
      have hkeep18 : ∀ r, r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → c18.getReg r = sSt0.getReg r := fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x14 ∧ r ≠ .x22 ∧ r ≠ .x23 := by rcases hr with rfl | rfl | rfl | rfl <;> decide
        exact (hrc18 r).trans ((hrc17 r).trans ((hrc16 r).trans ((hrc15 r).trans ((hrc14 r).trans
          ((hrc13 r hne.2.2.1).trans ((hrc12 r hne.2.1).trans ((hrc11 r hne.1).trans ((hrc10 r hne.1).trans
            ((hrc9 r hne.2.2.2.1).trans ((hrc8 r hne.2.2.2.1).trans ((hrc7 r hne.1).trans
              ((hrc6 r hne.2.2.2.1).trans ((hrc5 r hne.2.2.2.1).trans ((hrc4 r hne.1).trans
                ((hrc3 r hne.2.2.2.1).trans ((hrc2 r hne.2.2.2.2.1).trans ((hrc1 r hne.2.2.2.2.2).trans (hrc0 r))))))))))))))))))
      refine ⟨by rw [hrc18 .x22, hrc17 .x22, hrc16 .x22, hrc15 .x22, hrc14 .x22, hrc13 .x22 (by decide),
                     hrc12 .x22 (by decide), hrc11 .x22 (by decide), hrc10 .x22 (by decide), hrc9 .x22 (by decide),
                     hrc8 .x22 (by decide), hrc7 .x22 (by decide), hrc6 .x22 (by decide), hrc5 .x22 (by decide),
                     hrc4 .x22 (by decide), hrc3 .x22 (by decide), hx22_c2]; decide,
        by rw [hrc18 .x23, hrc17 .x23, hrc16 .x23, hrc15 .x23, hrc14 .x23, hrc13 .x23 (by decide),
               hrc12 .x23 (by decide), hrc11 .x23 (by decide), hrc10 .x23 (by decide), hrc9 .x23 (by decide),
               hrc8 .x23 (by decide), hrc7 .x23 (by decide), hrc6 .x23 (by decide), hrc5 .x23 (by decide),
               hrc4 .x23 (by decide), hrc3 .x23 (by decide), hrc2 .x23 (by decide), hx23_c1, hrc0 .x11, hx11_0],
        (hkeep18 .x24 (by decide)).trans hsSt0_regs.1, (hkeep18 .x25 (by decide)).trans hsSt0_regs.2.1,
        (hkeep18 .x26 (by decide)).trans hsSt0_regs.2.2.1, (hkeep18 .x27 (by decide)).trans hsSt0_regs.2.2.2,
        by rw [show sb + OFF_TRIAL_DPPTR = sb + OFF_TRIAL_DPPTR + 8 * 0 by omega, hdpW,
               hrc17 .x14, hrc16 .x14, hrc15 .x14, hrc14 .x14, hrc13 .x14 (by decide), hrc12 .x14 (by decide), hx14_c11]⟩
    have hx14_c18 : c18.getReg .x14 = BitVec.ofNat 64 (db + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40)) :=
      (hrc18 .x14).trans ((hrc17 .x14).trans ((hrc16 .x14).trans ((hrc15 .x14).trans ((hrc14 .x14).trans
        ((hrc13 .x14 (by decide)).trans ((hrc12 .x14 (by decide)).trans hx14_c11))))))
    -- `[25..27]`: check `dp.isTwoScale` → either Phase 1 (`[28..43]`) + Phase 2 or skip straight to Phase 2 (`44`)!
    obtain ⟨p0, rp0, hpcp0, hmp0, hx6_p0, hrp0⟩ :=
      step_ld_buf_ex (regions := regs) (fetch_of_slice hE (k := 25) (by rw [trialEntryCode_length]; decide) hpcc18) hpcc18 hRoBuf
        (i := RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 2) (by unfold RODATA_WORD_DIM_PARAMS RODATA_TOTAL_WORDS; omega)
        (by rw [hx14_c18, Common.bv64_add_sext12_nat (by decide)]; congr 1; unfold RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega) (by decide)
    have hx6_p0eq : p0.getReg .x6 = packDimFlags dp := by
      rw [hx6_p0]
      rw [show db + 8 * (RODATA_WORD_DIM_PARAMS + (m - 40) * 10 + 2) =
            Riscv.dataBase image + RODATA_OFF_DIM_PARAMS + DIM_PARAM_BYTES * (m - 40) + 8 * 2 by
            unfold db RODATA_OFF_DIM_PARAMS RODATA_WORD_DIM_PARAMS DIM_PARAM_BYTES; omega]
      exact rodata_dimParams_read hInv18.hRo hm40 (by omega) (wIdx := 2) (by decide)
    obtain ⟨p1, rp1, hpcp1, hmp1, hx7_p1, hrp1⟩ :=
      step_andi_ex (regions := regs) (fetch_of_slice hE (k := 26) (by rw [trialEntryCode_length]; decide) hpcp0) hpcp0 (by decide)
    have hFl := unpackDimFlags_exact hm40 (by omega)
    have hx7_p1eq : p1.getReg .x7 = BitVec.ofNat 64 (if dp.isTwoScale then 1 else 0) := by
      rw [hx7_p1, hx6_p0eq]
      have h0 := srli_andi255_eq_unpackByte (packDimFlags dp) (b := 0) (by decide)
      simpa only [Nat.mul_zero, BitVec.ushiftRight_zero] using h0.trans hFl.1
    cases h2s : dp.isTwoScale with
    | false =>
      obtain ⟨p2, rp2, hpcp2, hmp2, hrp2⟩ :=
        step_beq_taken_ex (regions := regs) (fetch_of_slice hE (k := 27) (by rw [trialEntryCode_length]; decide) hpcp1) hpcp1
          (by rw [hx7_p1eq, h2s, getReg_x0]; rfl) (pcAt_br_tl myBase rfl (by decide) (by decide))
      have hmp2_c18 : p2.mem = c18.mem := hmp2.trans (hmp1.trans hmp0)
      have hInvP2 : PhaseMemInv C m detSqFp32 0 dp.tCap p2 :=
        phaseMemInv_update hInv18 (fun _ _ => by unfold rdW MachineState.getMem; rw [hmp2_c18])
          (by unfold rdW MachineState.getMem; rw [hmp2_c18]; exact hInv18.hQcnt)
          (regionCEpochsLe_of_nonArena hm40 (by omega) hInv18.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmp2_c18])
      have hRP2 : EntryBetweenRegs 0 m k outPtr db sb p2 :=
        ⟨(hrp2 .x22).trans ((hrp1 .x22 (by decide)).trans ((hrp0 .x22 (by decide)).trans hR18.1)),
         (hrp2 .x23).trans ((hrp1 .x23 (by decide)).trans ((hrp0 .x23 (by decide)).trans hR18.2.1)),
         (hrp2 .x24).trans ((hrp1 .x24 (by decide)).trans ((hrp0 .x24 (by decide)).trans hR18.2.2.1)),
         (hrp2 .x25).trans ((hrp1 .x25 (by decide)).trans ((hrp0 .x25 (by decide)).trans hR18.2.2.2.1)),
         (hrp2 .x26).trans ((hrp1 .x26 (by decide)).trans ((hrp0 .x26 (by decide)).trans hR18.2.2.2.2.1)),
         (hrp2 .x27).trans ((hrp1 .x27 (by decide)).trans ((hrp0 .x27 (by decide)).trans hR18.2.2.2.2.2.1)),
         by unfold rdW MachineState.getMem; rw [hmp2_c18]; exact hR18.2.2.2.2.2.2⟩
      obtain ⟨j23, hrc23, hpeq23, hsupp23⟩ :=
        trialEntry_phase2_spec hS C himg hdata hk hkp hp hm40 hmk hm1 hdetLo hdetHi (by decide) hInvP2 hpcp2 hRP2
      have hDetPre : GuardedRunsLe regs image s0 p2 (STEP0_MAX_CYC + 30) (STEP0_MAX_CYC + 30) :=
        (((GuardedRunsLe.of_exact ra05).thenDo rSt0).thenDo
          (GuardedRunsLe.of_exact (rc018.thenDo ((rp0.thenDo rp1).thenDo rp2)))).mono (by omega) (by omega)
      obtain ⟨jPre, hrcPre, hpeqPre, hsuppPre⟩ := joint_det_pre_le hDetPre hrc23 hpeq23
      have hMdl : fullSweepModel C =
          (do let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes dp.tCap
              if r2.1 = 1 then pure true
              else if r2.1 ≠ 0 then pure false
              else do
                let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2
                pure (r3.1 == 1)) := by
        unfold fullSweepModel; rw [hSt0]; dsimp only; rw [dite_eq_left hm1]; dsimp only [dp] at h2s ⊢; rw [h2s]; simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, show (0 : Nat) ≠ 1 by decide, ne_eq, not_true_eq_false]
      refine ⟨jPre, hrcPre.mono (by unfold fullSweepMaxCyc at hWbud; dsimp only [dp] at h2s ⊢; dsimp only at hWbud; rw [h2s] at hWbud; simp only [Bool.false_eq_true, ↓reduceIte] at hWbud; omega)
          (by unfold fullSweepMaxCyc at hWbud; dsimp only [dp] at h2s ⊢; dsimp only at hWbud; rw [h2s] at hWbud; simp only [Bool.false_eq_true, ↓reduceIte] at hWbud; omega),
        hpeqPre.trans (ProbEq.of_eq hMdl.symm), fun res hres => ?_⟩
      obtain ⟨q0, hq0, h2eq, h1eq, _⟩ := hsuppPre res hres
      rw [h1eq, h2eq]; exact (hsupp23 q0 hq0).1
    | true =>
      have hmp1_c18 : p1.mem = c18.mem := hmp1.trans hmp0
      have hInvP1 : PhaseMemInv C m detSqFp32 0 dp.tCap p1 :=
        phaseMemInv_update hInv18 (fun _ _ => by unfold rdW MachineState.getMem; rw [hmp1_c18])
          (by unfold rdW MachineState.getMem; rw [hmp1_c18]; exact hInv18.hQcnt)
          (regionCEpochsLe_of_nonArena hm40 (by omega) hInv18.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmp1_c18])
      have hRP1 : EntryBetweenRegs 0 m k outPtr db sb p1 :=
        ⟨(hrp1 .x22 (by decide)).trans ((hrp0 .x22 (by decide)).trans hR18.1),
         (hrp1 .x23 (by decide)).trans ((hrp0 .x23 (by decide)).trans hR18.2.1),
         (hrp1 .x24 (by decide)).trans ((hrp0 .x24 (by decide)).trans hR18.2.2.1),
         (hrp1 .x25 (by decide)).trans ((hrp0 .x25 (by decide)).trans hR18.2.2.2.1),
         (hrp1 .x26 (by decide)).trans ((hrp0 .x26 (by decide)).trans hR18.2.2.2.2.1),
         (hrp1 .x27 (by decide)).trans ((hrp0 .x27 (by decide)).trans hR18.2.2.2.2.2.1),
         by unfold rdW MachineState.getMem; rw [hmp1_c18]; exact hR18.2.2.2.2.2.2⟩
      obtain ⟨j123, hrc123, hpeq123, hsupp123⟩ :=
        trialEntry_phase1_spec hS C himg hdata hk hkp hp hm40 hmk hm1 hdetLo hdetHi h2s hInvP1 hpcp1 hRP1
          ((hrp1 .x6 (by decide)).trans hx6_p0eq) hx7_p1eq
          ((hrp1 .x14 (by decide)).trans ((hrp0 .x14 (by decide)).trans hx14_c18))
      have hDetPre : GuardedRunsLe regs image s0 p1 (STEP0_MAX_CYC + 30) (STEP0_MAX_CYC + 30) :=
        (((GuardedRunsLe.of_exact ra05).thenDo rSt0).thenDo
          (GuardedRunsLe.of_exact (rc018.thenDo (rp0.thenDo rp1)))).mono (by omega) (by omega)
      obtain ⟨jPre, hrcPre, hpeqPre, hsuppPre⟩ := joint_det_pre_le hDetPre hrc123 hpeq123
      have hMdl : fullSweepModel C =
          (do let r1 ← runPhaseModel C m hm1 false true dp.s0ScaleAFp32 detSqFp32 7 (dp.nScaleAPrimes - 7) dp.tCap
              if r1.1 = 1 then pure true
              else if r1.1 ≠ 0 then pure false
              else do
                let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes r1.2
                if r2.1 = 1 then pure true
                else if r2.1 ≠ 0 then pure false
                else do
                  let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2
                  pure (r3.1 == 1)) := by
        unfold fullSweepModel; rw [hSt0]; dsimp only; rw [dite_eq_left hm1]; dsimp only [dp] at h2s ⊢; rw [h2s]; simp only [↓reduceIte]
      have hBd : STEP0_MAX_CYC + 30 + (maxPhaseDetCyc m false true 7 (dp.nScaleAPrimes - 7) +
            (maxPhaseDetCyc m false false 0 dp.nLightPrimes +
              maxPhaseDetCyc m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes)) + 75 + 28 * dp.tCap) ≤ W_CLAIM - 1 := by
        unfold fullSweepMaxCyc at hWbud; dsimp only [dp] at h2s ⊢; dsimp only at hWbud; rw [h2s] at hWbud; simp only [↓reduceIte] at hWbud; omega
      refine ⟨jPre, hrcPre.mono hBd hBd, hpeqPre.trans (ProbEq.of_eq hMdl.symm), fun res hres => ?_⟩
      obtain ⟨q0, hq0, h2eq, h1eq, _⟩ := hsuppPre res hres
      rw [h1eq, h2eq]; exact hsupp123 q0 hq0

/-- **End-to-End Bridge to `HermiteSVP.RiscvDimensionSolvesWithin`:**
Any image embedding `trialLoopCode` at base `0` with a valid `Step0Step1Contract` whose pure model
`fullSweepModel C` succeeds with probability `≥ 99/100` immediately certifies `RiscvDimensionSolvesWithin`! -/
theorem riscvDimensionSolvesWithin_of_contract {p k : Nat} {image : Image} {B : TrialLoopBases}
    (hS : TrialLoopAllSlices image 0 B)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    (hContract : ∀ (basis : Basis k), RiscvDimensionInput p basis →
      ∃ C : Step0Step1Contract p k image B basis,
        REQUIRED_SUCCESS_PROBABILITY ≤ Pr{let b ← fullSweepModel C}[b = true]) :
    RiscvDimensionSolvesWithin p k image W_CLAIM S_CLAIM GAMMA_NUM GAMMA_DEN := by
  intro basis hIn
  obtain ⟨C, hProb⟩ := hContract basis hIn
  have hdataLen : image.data.length ≤ MAX_DATA_BYTES := by rw [hdata]; exact fullRodata_length_le
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set s0 := riscvDimensionInitial p image basis S_CLAIM GAMMA_NUM GAMMA_DEN
  have hpc0 : s0.pc = pcAt 0 := rfl
  have hx2 : s0.getReg .x2 = BitVec.ofNat 64 (Riscv.dataBase image) := rfl
  have hx10 : s0.getReg .x10 = BitVec.ofNat 64 regs.input.1 := rfl
  have hx11 : s0.getReg .x11 = BitVec.ofNat 64 regs.output.1 := rfl
  have hx12 : s0.getReg .x12 = BitVec.ofNat 64 k := rfl
  have hx15 : s0.getReg .x15 = BitVec.ofNat 64 regs.scratch.1 := rfl
  obtain ⟨joint, hrc, hpeq, hsupp⟩ :=
    trialEntry_randCps_spec hS C himg hdata hk hkp hp hIn rfl rfl
      (rodataLoaded_initial hdata hk hkp hp)
      (initial_scratch_zero himg hdataLen hk hkp hp)
      (initial_input_basis hk hkp hp hIn)
      hpc0 hx2 hx10 hx11 hx12 hx15
  have hE : SliceAt image 0 (trialEntryCode 0 B) := by
    simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using hS.hTrial.entry
  have hHalt : ∀ r ∈ support (Prod.fst <$> joint),
      ∃ idx : Nat, idx < 2 ^ 40 ∧ r.1.pc = pcAt idx ∧
        (image.code[idx]?).bind decodeInstruction = some (.base .ECALL) ∧ r.1.getReg .x5 = 1#64 := by
    intro r hr
    simp only [support_map, Set.mem_image] at hr
    rcases hr with ⟨res, hres, rfl⟩
    obtain ⟨hx5, hcond⟩ := hsupp res hres
    cases hok : res.2
    · rw [hok] at hcond; simp only [Bool.false_eq_true, ↓reduceIte] at hcond
      have hec := hE.decoded_at (k := 83) (by rw [trialEntryCode_length]; decide)
      exact ⟨83, by decide, hcond.1, by simpa only [Nat.zero_add] using (show image.code[0 + 83]?.bind decodeInstruction = some (.base .ECALL) from hec), hx5⟩
    · rw [hok] at hcond; simp only [↓reduceIte] at hcond
      have hec := hE.decoded_at (k := 80) (by rw [trialEntryCode_length]; decide)
      exact ⟨80, by decide, hcond.1, by simpa only [Nat.zero_add] using (show image.code[0 + 80]?.bind decodeInstruction = some (.base .ECALL) from hec), hx5⟩
  have hbud : (W_CLAIM - 1) + 1 ≤ W_CLAIM ∧ (W_CLAIM - 1) + 1 ≤ W_CLAIM := by unfold W_CLAIM; decide
  refine ⟨hrc.withinResources_of_finish_halt hHalt hbud, ?_⟩
  have hExecEq := hrc.finish_det_halt hHalt hbud
  have hPrEq : Pr{let r ← Riscv.executeRandomized image W_CLAIM s0 (some regs)}[r.exit = .success ∧
        HermiteShortVector GAMMA_NUM GAMMA_DEN basis (riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN r.state)] =
      Pr{let res ← joint}[
        (if res.1.1.getReg .x10 = 0#64 then Riscv.Exit.success else Riscv.Exit.failure) = .success ∧
        HermiteShortVector GAMMA_NUM GAMMA_DEN basis (riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN res.1.1)] := by
    rw [hExecEq.2 _]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rw [hPrEq]
  have hGe : Pr{let res ← joint}[res.2 = true] ≤
      Pr{let res ← joint}[
        (if res.1.1.getReg .x10 = 0#64 then Riscv.Exit.success else Riscv.Exit.failure) = .success ∧
        HermiteShortVector GAMMA_NUM GAMMA_DEN basis (riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN res.1.1)] := by
    let _ : MeasurableSpace ((State × Nat × Nat) × Bool) := ⊤
    have : DiscreteMeasurableSpace ((State × Nat × Nat) × Bool) := ⟨fun _ => trivial⟩
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
    refine MeasureTheory.measure_mono_ae ?_
    refine evalDist.ae_of_forall_mem_support joint _ MeasurableSet.of_discrete fun res hres htrue => ?_
    change res.2 = true at htrue
    obtain ⟨_, hcond⟩ := hsupp res hres
    rw [htrue] at hcond; simp only [↓reduceIte] at hcond
    change (if res.1.1.getReg .x10 = 0#64 then Riscv.Exit.success else Riscv.Exit.failure) = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN basis (riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN res.1.1)
    rw [hcond.2.1, riscvDimensionOutput_eq_readOutVec hk hkp hp]
    exact ⟨by simp only [↓reduceIte], hcond.2.2⟩
  have hModPr : Pr{let b ← fullSweepModel C}[b = true] = Pr{let res ← joint}[res.2 = true] := by
    rw [← hpeq.2 _]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rw [← hModPr] at hGe
  exact hProb.trans hGe

end Submission.Tower
