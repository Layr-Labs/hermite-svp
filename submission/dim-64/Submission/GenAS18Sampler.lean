import Submission.RandSpec
import Submission.AS18OracleProb

/-!
# Certified RV64IM `as18_sample_1d` (`2036..2144`) and `as18_klein_sample` (`2145..2284`)

Certifies both randomized Gaussian sampling subroutines using `RandSpec`:
1. **`run_as18_sample_1d` (`2036..2144`)**: Exact `RandSpec` equivalence to
   `rv64Sample1D B R c0.toInt (2^(B-1)) (s1dThresh B f pi_over_sig2)`, with
   all-paths cycle bound `cyS1d R` and memory frame `S1dMod al` (`expBuf[0..61] ∪ sb[0..31]`).
2. **`run_as18_klein_sample` (`2145..2284`)**: Exact `RandSpec` equivalence to Klein's
   back-substitution sampler writing `cur_vec[0..m-1]`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.FPBkz HermiteSVP.AS18

-- =====================================================================
-- 0. Single-Instruction Helpers
-- =====================================================================

private theorem step_sll_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} {v1 v2 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLL rd rs1 rs2)))
    (hrd : rd ≠ .x0) (h1 : s.getReg rs1 = v1) (h2 : s.getReg rs2 = v2) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v1 <<< (v2.toNat % 64) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by simp [execInstrBr, h1, h2]) hrd

private theorem step_and_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} {v1 v2 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.AND rd rs1 rs2)))
    (hrd : rd ≠ .x0) (h1 : s.getReg rs1 = v1) (h2 : s.getReg rs2 = v2) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v1 &&& v2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by simp [execInstrBr, h1, h2]) hrd

private theorem step_sub_bv_s1d {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} {v1 v2 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (hrd : rd ≠ .x0) (h1 : s.getReg rs1 = v1) (h2 : s.getReg rs2 = v2) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v1 - v2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by simp [execInstrBr, h1, h2]) hrd

private theorem step_add_bv_s1d {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} {v1 v2 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)))
    (hrd : rd ≠ .x0) (h1 : s.getReg rs1 = v1) (h2 : s.getReg rs2 = v2) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v1 + v2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by simp [execInstrBr, h1, h2]) hrd

private theorem step_addi_bv_s1d {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12} {v1 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (hrd : rd ≠ .x0) (h1 : s.getReg rs1 = v1) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v1 + signExtend12 imm ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by simp [execInstrBr, h1]) hrd

private theorem step_blt_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)))
    (hbr : execInstrBr s (.BLT rs1 rs2 off) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl hbr

private theorem step_bne_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 off)))
    (hbr : execInstrBr s (.BNE rs1 rs2 off) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl hbr

private theorem step_bltu_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 off)))
    (hbr : execInstrBr s (.BLTU rs1 rs2 off) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl hbr

-- =====================================================================
-- 1. Pure Threshold Function & Memory Frame for `as18_sample_1d`
-- =====================================================================

/-- Exact Q192 acceptance threshold computed by `as18_sample_1d` for candidate index `k`:
`dx_q64 = |(k - 2^(B-1)) * 2^64 - f|`, `x_q192 = (dx_q64^2 * pi_over_sig2) / 2^128`,
`thresh = exp192Raw x_q192 ≤ 2^192`. -/
def s1dThresh (B f pi_over_sig2 k : Nat) : Nat :=
  let dx := (((k : Int) - (2 ^ (B - 1) : Int)) * (2 : Int) ^ 64 - (f : Int)).natAbs
  exp192Raw ((dx * dx * pi_over_sig2) / 2 ^ 128)

theorem s1dThresh_le (B f pi_over_sig2 k : Nat) : s1dThresh B f pi_over_sig2 k ≤ 2 ^ 192 :=
  exp192Raw_le_pow2_192 _

/-- Memory footprint modified by `as18_sample_1d`: `expBuf[0..61]` and `sb` scratch. -/
def S1dMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) : Nat → Prop :=
  fun a => InRange a (al.expBufAddr 0) (al.expBufAddr 62) ∨
           (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120)

/-- Memory footprint modified inside a single trial of `s1d_lp`:
`expBuf[0..29] ∪ expBuf[40..61] ∪ sb scratch` — preserves `expBuf[30..39]`! -/
def S1dTrialMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) : Nat → Prop :=
  fun a => InRange a (al.expBufAddr 0) (al.expBufAddr 30) ∨
           InRange a (al.expBufAddr 40) (al.expBufAddr 62) ∨
           (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120)

/-- Memory footprint modified inside the mid-trial segment `2055..2107`:
`expBuf[0..29] ∪ expBuf[43..61] ∪ sb scratch` — preserves `expBuf[30..42]`! -/
def S1dMidMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) : Nat → Prop :=
  fun a => InRange a (al.expBufAddr 0) (al.expBufAddr 30) ∨
           InRange a (al.expBufAddr 43) (al.expBufAddr 62) ∨
           (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120)

private theorem s1dTrialMod_subset {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) :
    ∀ a, S1dTrialMod al a → S1dMod al a := by
  intro a h
  rcases h with h1 | h2 | h3
  · left; unfold InRange AS18Layout.expBufAddr at h1 ⊢; omega
  · left; unfold InRange AS18Layout.expBufAddr at h2 ⊢; omega
  · right; exact h3

private theorem s1dMidMod_subset_trial {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) :
    ∀ a, S1dMidMod al a → S1dTrialMod al a := by
  intro a h
  rcases h with h1 | h2 | h3
  · left; exact h1
  · right; left; unfold InRange AS18Layout.expBufAddr at h2 ⊢; omega
  · right; right; exact h3

private theorem exp192Mod_subset_s1dMid {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) :
    ∀ a, Exp192Mod al a → S1dMidMod al a := by
  intro a h
  rcases h with h1 | h2
  · left; unfold InRange AS18Layout.expBufAddr at h1 ⊢; omega
  · right; right; exact h2

private theorem as18_sb_le_base {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) : al.bl.lay.sb + 256 ≤ al.as18Base := by
  have h1 : al.bl.lay.sb + 256 = al.bl.lay.tb := rfl
  have h2 : al.bl.lay.tb ≤ al.bl.lay.bBase := by unfold FPLayout.bBase FPLayout.tb; omega
  have h3 : al.bl.lay.bBase ≤ al.bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase; omega
  unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase BKZ_EXTRA_WORDS; omega

private theorem bitvec64_and_mask_eq_mod {u : BitVec 64} {B : Nat} (hB : 1 ≤ B) (hB30 : B ≤ 30) :
    (u &&& BitVec.ofNat 64 (2 ^ B - 1)) = BitVec.ofNat 64 (u.toNat % 2 ^ B) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ B < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h1 : (BitVec.ofNat 64 (2 ^ B - 1)).toNat = 2 ^ B - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmod_lt : u.toNat % 2 ^ B < 2 ^ 64 := lt_trans (Nat.mod_lt _ (Nat.two_pow_pos B)) hpow
  rw [BitVec.toNat_and, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt, Nat.and_two_pow_sub_one_eq_mod]

private theorem getU_2_eq (s : State) (addr : Nat) :
    getU s addr 2 = (rdW s addr).toNat + 2 ^ 64 * (rdW s (addr + 8)).toNat := by
  unfold getU
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.mul_zero, Nat.add_zero, pow_zero, one_mul, Nat.mul_one, pow_one]
  ring

private theorem getU_split_s1d (s : State) (addr a b : Nat) :
    getU s addr (a + b) = getU s addr a + 2 ^ (64 * a) * getU s (addr + 8 * a) b := by
  induction b with
  | zero => simp [getU]
  | succ b ih =>
    have hL : getU s addr (a + (b + 1)) = getU s addr (a + b) + (rdW s (addr + 8 * (a + b))).toNat * 2 ^ (64 * (a + b)) := by
      rw [← Nat.add_assoc, getU, Finset.sum_range_succ, ← getU]
    have hR : getU s (addr + 8 * a) (b + 1) = getU s (addr + 8 * a) b + (rdW s (addr + 8 * a + 8 * b)).toNat * 2 ^ (64 * b) := by
      rw [getU, Finset.sum_range_succ, ← getU]
    rw [hL, hR, ih, show addr + 8 * (a + b) = addr + 8 * a + 8 * b by omega,
        show 2 ^ (64 * (a + b)) = 2 ^ (64 * a) * 2 ^ (64 * b) by rw [Nat.mul_add, pow_add]]
    ring

private theorem two_pow_mul_two_pow_nat {a b c : Nat} (h : a + b = c) :
    2 ^ a * 2 ^ b = 2 ^ c := by rw [← pow_add, h]

private theorem getU_4_eq_s1d (s : State) (addr : Nat) :
    getU s addr 4 = (rdW s addr).toNat + 2 ^ 64 * ((rdW s (addr + 8)).toNat +
      2 ^ 64 * ((rdW s (addr + 16)).toNat + 2 ^ 64 * (rdW s (addr + 24)).toNat)) := by
  have h1 := getU_split_s1d s addr 2 2
  rw [show 2 + 2 = 4 from rfl, show 8 * 2 = 16 from rfl, show 64 * 2 = 128 from rfl,
      getU_2_eq, getU_2_eq, show addr + 16 + 8 = addr + 24 by omega,
      ← two_pow_mul_two_pow_nat (a := 64) (b := 64) (c := 128) rfl] at h1
  rw [h1]
  have hring : ∀ a b c d P : Nat, a + P * b + P * P * (c + P * d) = a + P * (b + P * (c + P * d)) :=
    fun _ _ _ _ _ => by ring
  exact hring _ _ _ _ (2 ^ 64)

private theorem getU_8_mid4_of_hi2_zero {s : State} {addr : Nat}
    (h6 : rdW s (addr + 48) = 0) (h7 : rdW s (addr + 56) = 0) :
    getU s (addr + 16) 4 = getU s addr 8 / 2 ^ 128 := by
  have h1 := getU_split_s1d s addr 2 6
  have h2 := getU_split_s1d s (addr + 16) 4 2
  have hhi0 : getU s (addr + 48) 2 = 0 := by
    rw [getU_2_eq, show addr + 48 + 8 = addr + 56 by omega, h6, h7]; simp
  rw [show 4 + 2 = 6 from rfl, show 8 * 4 = 32 from rfl, show addr + 16 + 32 = addr + 48 by omega,
      hhi0, Nat.mul_zero, Nat.add_zero] at h2
  rw [show 2 + 6 = 8 from rfl, show 8 * 2 = 16 from rfl, show 64 * 2 = 128 from rfl, h2] at h1
  have hlo : getU s addr 2 < 2 ^ 128 := by
    have hlt := getU_lt s addr 2
    have hpow : (2 ^ 64) ^ 2 = 2 ^ 128 := by
      rw [pow_two]; exact two_pow_mul_two_pow_nat (a := 64) (b := 64) (c := 128) rfl
    exact hpow ▸ hlt
  rw [h1, Nat.mul_comm (2 ^ 128), Nat.add_mul_div_right _ _ (Nat.two_pow_pos 128),
      Nat.div_eq_of_lt hlo, zero_add]
  exact (Nat.add_zero _).symm

private theorem getU_8_hi2_ne_zero_ge {s : State} {addr : Nat}
    (hne : (rdW s (addr + 48) ||| rdW s (addr + 56)) ≠ 0) :
    2 ^ 384 ≤ getU s addr 8 := by
  have h1 := getU_split_s1d s addr 6 2
  rw [show 6 + 2 = 8 from rfl, show 8 * 6 = 48 from rfl, show 64 * 6 = 384 from rfl,
      getU_2_eq, show addr + 48 + 8 = addr + 56 by omega] at h1
  have hpos : 1 ≤ (rdW s (addr + 48)).toNat + 2 ^ 64 * (rdW s (addr + 56)).toNat := by
    by_contra h0
    have ha : (rdW s (addr + 48)).toNat = 0 := by omega
    have hb : (rdW s (addr + 56)).toNat = 0 := by
      have : 0 < 2 ^ 64 := Nat.two_pow_pos 64
      have : 2 ^ 64 * (rdW s (addr + 56)).toNat = 0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
    have h1' : rdW s (addr + 48) = 0 := BitVec.eq_of_toNat_eq ha
    have h2' : rdW s (addr + 56) = 0 := BitVec.eq_of_toNat_eq hb
    rw [h1', h2'] at hne; exact hne rfl
  have hle : 2 ^ 384 ≤ 2 ^ 384 * ((rdW s (addr + 48)).toNat + 2 ^ 64 * (rdW s (addr + 56)).toNat) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ 384) hpos
  rw [h1]
  exact le_trans hle (Nat.le_add_left _ _)

/-- Step/cycle budget for the deterministic mid-trial segment `2055..2107`. -/
def cyS1dMid : Nat := 120 + (18 + 12 * 2 + 2 * (13 + 21 * 2)) + (18 + 12 * 4 + 4 * (13 + 21 * 4)) + (3 + 8 * 4) + cyExp192

/-- Step/cycle budget for one complete trial of `s1d_lp` (`2049..2049`). -/
def cyS1dTrial : Nat := 20 + 1 + cyS1dMid + 10 + 30

/-- Step/cycle budget for `as18_sample_1d` with `R` trials (`2036..2144`). -/
def cyS1d (R : Nat) : Nat := 30 + R * cyS1dTrial + 35

-- =====================================================================
-- 2. Deterministic Mid-Trial Segment (`2055..2107`)
-- =====================================================================

private theorem s1d_dx_det {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State}
    {B f : Nat} {u1 : BitVec 64}
    (hB1 : 1 ≤ B) (hB30 : B ≤ 30) (hf : f < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2055))
    (hregs : FPRegs al.bl.lay s)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 al.as18Base)
    (hx10 : s.getReg .x10 = u1)
    (hmask : rdW s (al.expBufAddr 37) = BitVec.ofNat 64 (2 ^ B - 1))
    (hhalf : rdW s (al.expBufAddr 38) = BitVec.ofNat 64 (2 ^ (B - 1)))
    (hf_w : rdW s (al.expBufAddr 31) = BitVec.ofNat 64 f) :
    ∃ s9 : State, GuardedRunsLe regions s s9 20 20 ∧
      s9.pc = BitVec.ofNat 64 (4096 + 4 * 2076) ∧
      FPRegs al.bl.lay s9 ∧
      s9.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
      MemExcept s s9 (S1dMidMod al) ∧
      rdW s9 (al.expBufAddr 43) = BitVec.ofNat 64 (u1.toNat % 2 ^ B) ∧
      getU s9 (al.expBufAddr 44) 2 =
        ((((u1.toNat % 2 ^ B : Nat) : Int) - (2 ^ (B - 1) : Int)) * (2 : Int) ^ 64 - (f : Int)).natAbs := by
  have hlt64 := al.has18_lt
  have hsb_lt := as18_sb_le_base al
  have hw := fun (i : Nat) (hi : i < 62) =>
    show WordOk regions (al.expBufAddr i) true by
      have h := (al.expBuf_ok (off := 0) (n := 62) (by omega)).word hi
      simpa only [AS18Layout.expBufAddr, Nat.mul_zero, Nat.add_zero] using h
  have h2B_lt : 2 ^ B < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hhalf_lt : 2 ^ (B - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  set kv := u1.toNat % 2 ^ B
  have hkv_lt : kv < 2 ^ B := Nat.mod_lt _ (Nat.two_pow_pos B)
  have hkv_lt64 : kv < 2 ^ 64 := lt_trans hkv_lt h2B_lt
  -- 2055..2060: k = u1 & mask; store k at expBuf[43]; x5 = k - half; x7 = f_q64
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 2055) (addr := al.expBufAddr 37) (by omega) hpc dec_2055
    (by rw [hx28, show (1704 : BitVec 12) = BitVec.ofNat 12 1704 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 37 (by decide)).toRead.1 (hw 37 (by decide)).toRead.2.1 (hw 37 (by decide)).toRead.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_and_bv_ex (regions := regions) (s := s1)
    (idx := 2056) (rd := .x10) (rs1 := .x10) (rs2 := .x6) (v1 := u1) (v2 := BitVec.ofNat 64 (2 ^ B - 1))
    (by omega) hpc1 dec_2056 (by decide) ((hr1 .x10 (by decide)).trans hx10) (hx6_1.trans hmask)
  have hx10_2' : s2.getReg .x10 = BitVec.ofNat 64 kv := hx10_2.trans (bitvec64_and_mask_eq_mod hB1 hB30)
  have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
    (idx := 2057) (addr := al.expBufAddr 43) (by omega) hpc2 dec_2057
    (by rw [hx28_2, show (1752 : BitVec 12) = BitVec.ofNat 12 1752 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 43 (by decide)).1 (hw 43 (by decide)).2.1 (hw 43 (by decide)).2.2
  have hk_s3 : rdW s3 (al.expBufAddr 43) = BitVec.ofNat 64 kv := by rw [hwr3, hx10_2']
  have hmem3_s : MemExcept s s3 (S1dMidMod al) := fun a ha hnot => by
    rw [hfr3 a ha (fun heq => hnot (Or.inr (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)))),
        rdW_of_mem_eq (hm2.trans hm1)]
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 2058) (addr := al.expBufAddr 38) (by omega) hpc3 dec_2058
    (by rw [hr3 .x28, hx28_2, show (1712 : BitVec 12) = BitVec.ofNat 12 1712 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 38 (by decide)).toRead.1 (hw 38 (by decide)).toRead.2.1 (hw 38 (by decide)).toRead.2.2 (by decide)
  have hx6_4' : s4.getReg .x6 = BitVec.ofNat 64 (2 ^ (B - 1)) := by
    rw [hx6_4, hmem3_s _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
      (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega), hhalf]
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_sub_bv_s1d (regions := regions) (s := s4)
    (idx := 2059) (rd := .x5) (rs1 := .x10) (rs2 := .x6)
    (v1 := BitVec.ofNat 64 kv) (v2 := BitVec.ofNat 64 (2 ^ (B - 1)))
    (by omega) hpc4 dec_2059 (by decide) ((hr4 .x10 (by decide)).trans ((hr3 .x10).trans hx10_2')) hx6_4'
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28).trans hx28_2))
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 2060) (addr := al.expBufAddr 31) (by omega) hpc5 dec_2060
    (by rw [hx28_5, show (1656 : BitVec 12) = BitVec.ofNat 12 1656 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 31 (by decide)).toRead.1 (hw 31 (by decide)).toRead.2.1 (hw 31 (by decide)).toRead.2.2 (by decide)
  have hm6_3 : s6.mem = s3.mem := hm6.trans (hm5.trans hm4)
  have hx7_6' : s6.getReg .x7 = BitVec.ofNat 64 f := by
    rw [hx7_6, rdW_of_mem_eq (hm5.trans hm4),
        hmem3_s _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
          (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega), hf_w]
  have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 kv - BitVec.ofNat 64 (2 ^ (B - 1)) :=
    (hr6 .x5 (by decide)).trans hx5_5
  have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 al.as18Base := (hr6 .x28 (by decide)).trans hx28_5
  have hregs6 : FPRegs al.bl.lay s6 :=
    FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr6 r hnr.2.2.1).trans ((hr5 r hnr.1).trans ((hr4 r hnr.2.1).trans
        ((hr3 r).trans ((hr2 r hnr.2.2.2).trans (hr1 r hnr.2.1)))))) hregs
  -- Signed value of x5 = (kv : Int) - 2^(B-1)
  set d_bv : BitVec 64 := BitVec.ofNat 64 kv - BitVec.ofNat 64 (2 ^ (B - 1))
  have h2b : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, Nat.mul_comm]
  have h63 : 2 ^ B < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hkv63 : kv < 2 ^ 63 := lt_trans hkv_lt h63
  have hhf63 : 2 ^ (B - 1) < 2 ^ 63 := by omega
  have hkv63_i : (kv : Int) < (2 : Int) ^ 63 := by exact_mod_cast hkv63
  have hhf63_i : (2 ^ (B - 1) : Int) < (2 : Int) ^ 63 := by exact_mod_cast hhf63
  have hhf_nn : (0 : Int) ≤ (2 ^ (B - 1) : Int) := by positivity
  have h2_63_pos : (0 : Int) < (2 : Int) ^ 63 := by positivity
  have h2_64_eq : (2 : Int) ^ 64 = 2 * (2 : Int) ^ 63 := by decide
  have hd_toInt : d_bv.toInt = (kv : Int) - (2 ^ (B - 1) : Int) := by
    rw [BitVec.toInt_sub, bv64_toInt_ofNat_lt hkv63, bv64_toInt_ofNat_lt hhf63]
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  -- 2061..2073: 4-way branch computing (x5, x6) = (dx_hi, dx_lo) so dx_lo + 2^64*dx_hi = |d * 2^64 - f|
  set dx_nat := (((kv : Int) - (2 ^ (B - 1) : Int)) * (2 : Int) ^ 64 - (f : Int)).natAbs
  have hbranch : ∃ s7 : State, GuardedRunsLe regions s6 s7 8 8 ∧
      s7.pc = BitVec.ofNat 64 (4096 + 4 * 2074) ∧
      s7.mem = s6.mem ∧
      FPRegs al.bl.lay s7 ∧
      s7.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
      (s7.getReg .x6).toNat + 2 ^ 64 * (s7.getReg .x5).toNat = dx_nat := by
    by_cases hneg : kv < 2 ^ (B - 1)
    · -- Case 1: d < 0 -> branch at 2061 to 2072 (SUB x5, x0, x5; ADDI x6, x7, 0)
      have hslt : d_bv.slt 0#64 = true := by
        rw [BitVec.slt_eq_decide, hd_toInt, BitVec.toInt_zero]
        have : (kv : Int) < (2 ^ (B - 1) : Int) := by exact_mod_cast hneg
        exact decide_eq_true (by omega)
      obtain ⟨sb1, rb1, hpcb1, hmb1, hrb1⟩ := step_blt_ex (regions := regions) (s := s6)
        (idx := 2061) (target := 2072) (by omega) hpc6 dec_2061
        (by dsimp only [execInstrBr]; rw [hx5_6, getReg_x0, hslt, hpc6]; simp [pc_branch_fwd (idx := 2061) (off := 44) (target := 2072) (by decide) (by omega)])
      obtain ⟨sb2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ := step_sub_bv_s1d (regions := regions) (s := sb1)
        (idx := 2072) (rd := .x5) (rs1 := .x0) (rs2 := .x5) (v1 := 0#64) (v2 := d_bv)
        (by omega) hpcb1 dec_2072 (by decide) rfl ((hrb1 .x5).trans hx5_6)
      obtain ⟨sb3, rb3, hpcb3, hmb3, hx6_b3, hrb3⟩ := step_addi_bv_s1d (regions := regions) (s := sb2)
        (idx := 2073) (rd := .x6) (rs1 := .x7) (imm := 0) (v1 := BitVec.ofNat 64 f)
        (by omega) hpcb2 dec_2073 (by decide) ((hrb2 .x7 (by decide)).trans ((hrb1 .x7).trans hx7_6'))
      refine ⟨sb3, (((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).mono (by omega) (by omega),
        hpcb3, hmb3.trans (hmb2.trans hmb1),
        FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hrb3 r hnr.2).trans ((hrb2 r hnr.1).trans (hrb1 r))) hregs6,
        (hrb3 .x28 (by decide)).trans ((hrb2 .x28 (by decide)).trans ((hrb1 .x28).trans hx28_6)), ?_⟩
      have hx5_eq : (sb3.getReg .x5).toNat = 2 ^ (B - 1) - kv := by
        rw [hrb3 .x5 (by decide), hx5_b2]
        have hsub_eq : 0#64 - d_bv = BitVec.ofNat 64 (2 ^ (B - 1) - kv) := by
          apply BitVec.eq_of_toInt_eq
          have h1 : (0#64 - d_bv).toInt = -d_bv.toInt := by
            rw [BitVec.toInt_sub, BitVec.toInt_zero, zero_sub, hd_toInt]
            exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
          rw [h1, hd_toInt, bv64_toInt_ofNat_lt (by omega)]
          have hle : kv ≤ 2 ^ (B - 1) := Nat.le_of_lt hneg
          have hcast : ((2 ^ (B - 1) - kv : Nat) : Int) = (2 ^ (B - 1) : Int) - (kv : Int) := by
            rw [Nat.cast_sub hle]; push_cast; rfl
          omega
        rw [hsub_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hx6_eq : (sb3.getReg .x6).toNat = f := by
        rw [hx6_b3, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
      rw [hx5_eq, hx6_eq]
      unfold dx_nat
      have hneg_i : (kv : Int) < (2 ^ (B - 1) : Int) := by exact_mod_cast hneg
      zify [Nat.le_of_lt hneg]
      have hnonpos : ((kv : Int) - (2 ^ (B - 1) : Int)) * (2 : Int) ^ 64 - (f : Int) ≤ 0 := by
        have h1 : (kv : Int) - (2 ^ (B - 1) : Int) ≤ -1 := by omega
        have h2 : ((kv : Int) - (2 ^ (B - 1) : Int)) * (2 : Int) ^ 64 ≤ -(2 : Int) ^ 64 := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : Int) ≤ (2 : Int) ^ 64); linarith
        omega
      rw [abs_of_nonpos hnonpos]; ring
    · -- d ≥ 0: fall through 2061 to 2062
      have hge_i : (2 ^ (B - 1) : Int) ≤ (kv : Int) := by exact_mod_cast (show 2 ^ (B - 1) ≤ kv by omega)
      have hslt : d_bv.slt 0#64 = false := by
        rw [BitVec.slt_eq_decide, hd_toInt, BitVec.toInt_zero]; exact decide_eq_false (by omega)
      obtain ⟨sb1, rb1, hpcb1, hmb1, hrb1⟩ := step_blt_ex (regions := regions) (s := s6)
        (idx := 2061) (target := 2062) (by omega) hpc6 dec_2061
        (by dsimp only [execInstrBr]; rw [hx5_6, getReg_x0, hslt, hpc6]; simp)
      by_cases hzero : kv = 2 ^ (B - 1)
      · -- Case 2: d = 0 -> branch at 2062 to 2069 (ADDI x6, x7, 0; ADDI x5, x0, 0; JAL x0, 2074)
        have hd0 : d_bv = 0#64 := by simp [d_bv, hzero]
        obtain ⟨sb2, rb2, hpcb2, hmb2, hrb2⟩ := step_beq_ex (regions := regions) (s := sb1)
          (idx := 2062) (target := 2069) (by omega) hpcb1 dec_2062
          (by dsimp only [execInstrBr]; rw [hrb1 .x5, hx5_6, getReg_x0, hd0, hpcb1]; simp [pc_branch_fwd (idx := 2062) (off := 28) (target := 2069) (by decide) (by omega)])
        obtain ⟨sb3, rb3, hpcb3, hmb3, hx6_b3, hrb3⟩ := step_addi_bv_s1d (regions := regions) (s := sb2)
          (idx := 2069) (rd := .x6) (rs1 := .x7) (imm := 0) (v1 := BitVec.ofNat 64 f)
          (by omega) hpcb2 dec_2069 (by decide) ((hrb2 .x7).trans ((hrb1 .x7).trans hx7_6'))
        obtain ⟨sb4, rb4, hpcb4, hmb4, hx5_b4, hrb4⟩ := step_li_nat_ex (regions := regions) (s := sb3)
          (idx := 2070) (rd := .x5) (rd_nat := 0) (by omega) hpcb3 dec_2070 (by decide) (by decide) (by decide)
        obtain ⟨sb5, rb5, hpcb5, hmb5, hrb5⟩ := step_j_ex (regions := regions) (s := sb4)
          (idx := 2071) (target := 2074) (off := (12 : BitVec 21)) (by omega) hpcb4 dec_2071
          (pc_jal_fwd (idx := 2071) (off := 12) (target := 2074) (by decide) (by omega))
        refine ⟨sb5, (((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).thenDo (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).mono (by omega) (by omega),
          hpcb5, hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))),
          FPRegs.of_sregs (fun r hr =>
            have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            (hrb5 r).trans ((hrb4 r hnr.1).trans ((hrb3 r hnr.2).trans ((hrb2 r).trans (hrb1 r))))) hregs6,
          (hrb5 .x28).trans ((hrb4 .x28 (by decide)).trans ((hrb3 .x28 (by decide)).trans ((hrb2 .x28).trans ((hrb1 .x28).trans hx28_6)))), ?_⟩
        rw [hrb5 .x6, hrb4 .x6 (by decide), hx6_b3, hrb5 .x5, hx5_b4,
            show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero, dx_nat, hzero]
        simp
      · -- d > 0: fall through 2062 to 2063
        have hd_pos : 2 ^ (B - 1) < kv := by omega
        have hd_pos_i : (2 ^ (B - 1) : Int) < (kv : Int) := by exact_mod_cast hd_pos
        have hd_ne0 : (d_bv == 0#64) = false := by
          apply beq_false_of_ne; intro h; have := congrArg BitVec.toInt h
          rw [hd_toInt, BitVec.toInt_zero] at this; omega
        obtain ⟨sb2, rb2, hpcb2, hmb2, hrb2⟩ := step_beq_ex (regions := regions) (s := sb1)
          (idx := 2062) (target := 2063) (by omega) hpcb1 dec_2062
          (by dsimp only [execInstrBr]; rw [hrb1 .x5, hx5_6, getReg_x0, hd_ne0, hpcb1]; simp)
        have hd_toNat : d_bv.toNat = kv - 2 ^ (B - 1) := by
          have hsub : d_bv = BitVec.ofNat 64 (kv - 2 ^ (B - 1)) := by
            apply BitVec.eq_of_toInt_eq
            rw [hd_toInt, bv64_toInt_ofNat_lt (by omega)]
            have hcast : ((kv - 2 ^ (B - 1) : Nat) : Int) = (kv : Int) - (2 ^ (B - 1) : Int) := by
              exact_mod_cast Nat.cast_sub (Nat.le_of_lt hd_pos)
            omega
          rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hf0 : f = 0
        · -- Case 3: d > 0, f = 0 -> branch at 2063 to 2067 (ADDI x6, x0, 0; JAL x0, 2074)
          have hfv0 : BitVec.ofNat 64 f = 0#64 := by subst hf0; rfl
          obtain ⟨sb3, rb3, hpcb3, hmb3, hrb3⟩ := step_beq_ex (regions := regions) (s := sb2)
            (idx := 2063) (target := 2067) (by omega) hpcb2 dec_2063
            (by dsimp only [execInstrBr]; rw [hrb2 .x7, hrb1 .x7, hx7_6', getReg_x0, hfv0, hpcb2]; simp [pc_branch_fwd (idx := 2063) (off := 16) (target := 2067) (by decide) (by omega)])
          obtain ⟨sb4, rb4, hpcb4, hmb4, hx6_b4, hrb4⟩ := step_li_nat_ex (regions := regions) (s := sb3)
            (idx := 2067) (rd := .x6) (rd_nat := 0) (by omega) hpcb3 dec_2067 (by decide) (by decide) (by decide)
          obtain ⟨sb5, rb5, hpcb5, hmb5, hrb5⟩ := step_j_ex (regions := regions) (s := sb4)
            (idx := 2068) (target := 2074) (off := (24 : BitVec 21)) (by omega) hpcb4 dec_2068
            (pc_jal_fwd (idx := 2068) (off := 24) (target := 2074) (by decide) (by omega))
          refine ⟨sb5, (((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).thenDo (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).mono (by omega) (by omega),
            hpcb5, hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))),
            FPRegs.of_sregs (fun r hr =>
              have hnr : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              (hrb5 r).trans ((hrb4 r hnr).trans ((hrb3 r).trans ((hrb2 r).trans (hrb1 r))))) hregs6,
            (hrb5 .x28).trans ((hrb4 .x28 (by decide)).trans ((hrb3 .x28).trans ((hrb2 .x28).trans ((hrb1 .x28).trans hx28_6)))), ?_⟩
          rw [hrb5 .x6, hx6_b4, hrb5 .x5, hrb4 .x5 (by decide), hrb3 .x5, hrb2 .x5, hrb1 .x5, hx5_6, hd_toNat]
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, zero_add, dx_nat, hf0]
          zify [Nat.le_of_lt hd_pos]
          have hnn : 0 ≤ ((kv : Int) - (2 ^ (B - 1) : Int)) * (2 : Int) ^ 64 - 0 := by
            have : (0 : Int) ≤ (kv : Int) - (2 ^ (B - 1) : Int) := by omega
            have := mul_nonneg this (by positivity : (0 : Int) ≤ (2 : Int) ^ 64); linarith
          rw [abs_of_nonneg hnn]; ring
        · -- Case 4: d > 0, f > 0 -> fall through 2063 to 2064..2066 (SUB x6, x0, x7; ADDI x5, x5, -1; JAL x0, 2074)
          have hfv_ne0 : (BitVec.ofNat 64 f == 0#64) = false := by
            apply beq_false_of_ne; intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at this; exact hf0 this
          obtain ⟨sb3, rb3, hpcb3, hmb3, hrb3⟩ := step_beq_ex (regions := regions) (s := sb2)
            (idx := 2063) (target := 2064) (by omega) hpcb2 dec_2063
            (by dsimp only [execInstrBr]; rw [hrb2 .x7, hrb1 .x7, hx7_6', getReg_x0, hfv_ne0, hpcb2]; simp)
          obtain ⟨sb4, rb4, hpcb4, hmb4, hx6_b4, hrb4⟩ := step_sub_bv_s1d (regions := regions) (s := sb3)
            (idx := 2064) (rd := .x6) (rs1 := .x0) (rs2 := .x7) (v1 := 0#64) (v2 := BitVec.ofNat 64 f)
            (by omega) hpcb3 dec_2064 (by decide) rfl ((hrb3 .x7).trans ((hrb2 .x7).trans ((hrb1 .x7).trans hx7_6')))
          obtain ⟨sb5, rb5, hpcb5, hmb5, hx5_b5, hrb5⟩ := step_addi_bv_s1d (regions := regions) (s := sb4)
            (idx := 2065) (rd := .x5) (rs1 := .x5) (imm := 4095) (v1 := d_bv)
            (by omega) hpcb4 dec_2065 (by decide) ((hrb4 .x5 (by decide)).trans ((hrb3 .x5).trans ((hrb2 .x5).trans ((hrb1 .x5).trans hx5_6))))
          obtain ⟨sb6, rb6, hpcb6, hmb6, hrb6⟩ := step_j_ex (regions := regions) (s := sb5)
            (idx := 2066) (target := 2074) (off := (32 : BitVec 21)) (by omega) hpcb5 dec_2066
            (pc_jal_fwd (idx := 2066) (off := 32) (target := 2074) (by decide) (by omega))
          refine ⟨sb6, ((((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).thenDo (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).thenDo (GuardedRunsLe.of_exact rb6)).mono (by omega) (by omega),
            hpcb6, hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))),
            FPRegs.of_sregs (fun r hr =>
              have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              (hrb6 r).trans ((hrb5 r hnr.1).trans ((hrb4 r hnr.2).trans ((hrb3 r).trans ((hrb2 r).trans (hrb1 r)))))) hregs6,
            (hrb6 .x28).trans ((hrb5 .x28 (by decide)).trans ((hrb4 .x28 (by decide)).trans ((hrb3 .x28).trans ((hrb2 .x28).trans ((hrb1 .x28).trans hx28_6))))), ?_⟩
          have hx6_eq : (sb6.getReg .x6).toNat = 2 ^ 64 - f := by
            rw [hrb6 .x6, hrb5 .x6 (by decide), hx6_b4, BitVec.toNat_sub]
            have h0 : (0#64).toNat = 0 := rfl
            have hf' : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
            rw [h0, hf', Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          have hx5_eq : (sb6.getReg .x5).toNat = kv - 2 ^ (B - 1) - 1 := by
            rw [hrb6 .x5, hx5_b5]
            have hse : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
            have hsub : d_bv + BitVec.ofInt 64 (-1) = BitVec.ofNat 64 (kv - 2 ^ (B - 1) - 1) := by
              apply BitVec.eq_of_toInt_eq
              rw [BitVec.toInt_add, hd_toInt, show (BitVec.ofInt 64 (-1)).toInt = -1 by decide,
                  Int.bmod_eq_of_le_mul_two (by omega) (by omega), bv64_toInt_ofNat_lt (by omega)]
              have hcast1 : ((kv - 2 ^ (B - 1) - 1 : Nat) : Int) = ((kv - 2 ^ (B - 1) : Nat) : Int) - 1 := by
                rw [Nat.cast_sub (show 1 ≤ kv - 2 ^ (B - 1) by omega)]; push_cast; rfl
              have hcast2 : ((kv - 2 ^ (B - 1) : Nat) : Int) = (kv : Int) - (2 ^ (B - 1) : Int) := by
                rw [Nat.cast_sub (Nat.le_of_lt hd_pos)]; push_cast; rfl
              omega
            rw [hse, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hx6_eq, hx5_eq]
          unfold dx_nat
          zify [Nat.le_of_lt hf, Nat.le_of_lt hd_pos, show 1 ≤ kv - 2 ^ (B - 1) by omega]
          have hnn : 0 ≤ ((kv : Int) - (2 ^ (B - 1) : Int)) * (2 : Int) ^ 64 - (f : Int) := by
            have h1 : (1 : Int) ≤ (kv : Int) - (2 ^ (B - 1) : Int) := by omega
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : Int) ≤ (2 : Int) ^ 64)
            omega
          rw [abs_of_nonneg hnn]; ring
  obtain ⟨s7, r7, hpc7, hm7_6, hregs7, hx28_7, hdx7⟩ := hbranch
  -- 2074..2075: store x6 -> expBuf[44], x5 -> expBuf[45]
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
    (idx := 2074) (addr := al.expBufAddr 44) (by omega) hpc7 dec_2074
    (by rw [hx28_7, show (1760 : BitVec 12) = BitVec.ofNat 12 1760 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 44 (by decide)).1 (hw 44 (by decide)).2.1 (hw 44 (by decide)).2.2
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8)
    (idx := 2075) (addr := al.expBufAddr 45) (by omega) hpc8 dec_2075
    (by rw [hr8 .x28, hx28_7, show (1768 : BitVec 12) = BitVec.ofNat 12 1768 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 45 (by decide)).1 (hw 45 (by decide)).2.1 (hw 45 (by decide)).2.2
  have hdx_s9 : getU s9 (al.expBufAddr 44) 2 = dx_nat := by
    rw [getU_2_eq, show al.expBufAddr 44 + 8 = al.expBufAddr 45 by unfold AS18Layout.expBufAddr; omega,
        hwr9, hr8 .x5,
        hfr9 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
        hwr8]
    exact hdx7
  have hmem9_s : MemExcept s s9 (S1dMidMod al) := by
    have h8 : MemExcept s7 s8 (S1dMidMod al) := fun a ha hnot =>
      hfr8 a ha (fun heq => hnot (Or.inr (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))))
    have h9 : MemExcept s8 s9 (S1dMidMod al) := fun a ha hnot =>
      hfr9 a ha (fun heq => hnot (Or.inr (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))))
    exact ((hmem3_s.trans (MemExcept.of_mem_eq (hm7_6.trans hm6_3) _)).trans h8).trans h9
  have hx28_9 : s9.getReg .x28 = BitVec.ofNat 64 al.as18Base := (hr9 .x28).trans ((hr8 .x28).trans hx28_7)
  have hregs9 : FPRegs al.bl.lay s9 := FPRegs.of_sregs (fun r _ => (hr9 r).trans (hr8 r)) hregs7
  have hr_1_9 := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo (GuardedRunsLe.of_exact r8) |>.thenDo (GuardedRunsLe.of_exact r9)
  have hk_s9 : rdW s9 (al.expBufAddr 43) = BitVec.ofNat 64 kv := by
    have h43_ok : al.expBufAddr 43 < 2 ^ 64 := by
      unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega
    rw [hfr9 _ h43_ok (by unfold AS18Layout.expBufAddr; omega),
        hfr8 _ h43_ok (by unfold AS18Layout.expBufAddr; omega),
        rdW_of_mem_eq (hm7_6.trans hm6_3), hk_s3]
  exact ⟨s9, hr_1_9.mono (by omega) (by omega), hpc9, hregs9, hx28_9, hmem9_s, hk_s9, hdx_s9⟩

private theorem s1d_mid_det {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State}
    {B f pi_over_sig2 : Nat} {u1 : BitVec 64}
    (hk1 : 1 ≤ k) (hB1 : 1 ≤ B) (hB30 : B ≤ 30)
    (hf : f < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2055))
    (hregs : FPRegs al.bl.lay s)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 al.as18Base)
    (hx10 : s.getReg .x10 = u1)
    (hmask : rdW s (al.expBufAddr 37) = BitVec.ofNat 64 (2 ^ B - 1))
    (hhalf : rdW s (al.expBufAddr 38) = BitVec.ofNat 64 (2 ^ (B - 1)))
    (hf_w : rdW s (al.expBufAddr 31) = BitVec.ofNat 64 f)
    (hpi : getU s (al.expBufAddr 32) 4 = pi_over_sig2) :
    ∃ sf : State, GuardedRunsLe regions s sf cyS1dMid cyS1dMid ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2108) ∧
      FPRegs al.bl.lay sf ∧
      sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
      sf.getReg .x5 = 2 ∧
      MemExcept s sf (S1dMidMod al) ∧
      rdW sf (al.expBufAddr 43) = BitVec.ofNat 64 (u1.toNat % 2 ^ B) ∧
      (rdW sf (al.expBufAddr 58)).toNat + 2 ^ 64 * ((rdW sf (al.expBufAddr 59)).toNat +
        2 ^ 64 * ((rdW sf (al.expBufAddr 60)).toNat + 2 ^ 64 * (rdW sf (al.expBufAddr 61)).toNat)) =
          s1dThresh B f pi_over_sig2 (u1.toNat % 2 ^ B) := by
  have hlt64 := al.has18_lt
  have hsb_lt := as18_sb_le_base al
  have hw := fun (i : Nat) (hi : i < 62) =>
    show WordOk regions (al.expBufAddr i) true by
      have h := (al.expBuf_ok (off := 0) (n := 62) (by omega)).word hi
      simpa only [AS18Layout.expBufAddr, Nat.mul_zero, Nat.add_zero] using h
  have hhhdr : HdrOk regions al.bl.lay.sb := al.bl.lay.hdr_ok
  set kv := u1.toNat % 2 ^ B
  set dx_nat := (((kv : Int) - (2 ^ (B - 1) : Int)) * (2 : Int) ^ 64 - (f : Int)).natAbs
  obtain ⟨s9, r1_9, hpc9, hregs9, hx28_9, hmem9_s, hk_s9, hdx_s9⟩ :=
    s1d_dx_det al hB1 hB30 hf hpc hregs hx28 hx10 hmask hhalf hf_w
  -- 2076..2081: bi_mul_u(expBuf[46..49], expBuf[44..45], expBuf[44..45], L=2, sb=x9)
  obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_addi_nat_ex (regions := regions) (s := s9)
    (idx := 2076) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 1776) (by omega) hpc9 dec_2076 hx28_9 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_addi_nat_ex (regions := regions) (s := s10)
    (idx := 2077) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 1760) (by omega) hpc10 dec_2077 ((hr10 .x28 (by decide)).trans hx28_9) (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11)
    (idx := 2078) (rd := .x12) (rs1 := .x28) (a := al.as18Base) (off := 1760) (by omega) hpc11 dec_2078 ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans hx28_9)) (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_li_nat_ex (regions := regions) (s := s12)
    (idx := 2079) (rd := .x13) (rd_nat := 2) (by omega) hpc12 dec_2079 (by decide) (by decide) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx14_14, hr14⟩ := step_addi_nat_ex (regions := regions) (s := s13)
    (idx := 2080) (rd := .x14) (rs1 := .x9) (a := FP_L_W) (off := 0) (by omega) hpc13 dec_2080
    ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans hregs9.hx9)))) (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (regions := regions) (s := s14)
    (idx := 2081) (rd := .x1) (target := lbl_bi_mul_u) (off := (2089724 : BitVec 21))
    (by omega) hpc14 dec_2081 (pc_jal_bwd (idx := 2081) (off := 2089724) (target := 224) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm15_9 : s15.mem = s9.mem := hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10))))
  have hregs15 : FPRegs al.bl.lay s15 :=
    FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr15 r hnr.1).trans ((hr14 r hnr.2.2.2.2.2).trans ((hr13 r hnr.2.2.2.2.1).trans
        ((hr12 r hnr.2.2.2.1).trans ((hr11 r hnr.2.2.1).trans (hr10 r hnr.2.1)))))) hregs9
  obtain ⟨s16, r16, hpc16, hr16, hmem16, hmul16, _, _⟩ := run_bi_mul_u
    (regions := regions) (s := s15) (dst := al.expBufAddr 46) (pa := al.expBufAddr 44)
    (pb := al.expBufAddr 44) (L := 2) (sb := al.bl.lay.sb) (ret := 2082)
    (al.expBuf_ok (off := 46) (n := 4) (by omega))
    (al.expBuf_ok (off := 44) (n := 2) (by omega)).toRead
    (al.expBuf_ok (off := 44) (n := 2) (by omega)).toRead hhhdr
    (Or.inr (by unfold AS18Layout.expBufAddr; omega))
    (Or.inr (by unfold AS18Layout.expBufAddr; omega))
    (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
    (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
    (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
    (by decide) (by omega) hpc15 hx1_15
    (by rw [(hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans hx10_10))))]; congr 1)
    (by rw [(hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)))]; congr 1)
    (by rw [(hr15 .x12 (by decide)).trans ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))]; congr 1)
    (by rw [(hr15 .x13 (by decide)).trans ((hr14 .x13 (by decide)).trans hx13_13)])
    hregs15.hx21
  have hregs16 : FPRegs al.bl.lay s16 := FPRegs.of_sregs (fun r hr => hr16 r (isCalleeSaved_of_isSReg hr)) hregs15
  have hdx2_16 : getU s16 (al.expBufAddr 46) 4 = dx_nat * dx_nat := by
    show getU s16 (al.expBufAddr 46) (2 * 2) = _
    rw [hmul16, getU_of_mem_eq hm15_9, hdx_s9]
  have hmem16_s : MemExcept s s16 (S1dMidMod al) :=
    (hmem9_s.trans (MemExcept.of_mem_eq hm15_9 _)).trans (hmem16.mono fun a ha => by
      rcases ha with h1 | h2
      · right; left; unfold InRange AS18Layout.expBufAddr at h1 ⊢; omega
      · right; right; unfold MulHdr at h2; rcases h2 with h2 | h2 <;> (unfold InRange at *; omega))
  -- 2082..2088: bi_mul_u(expBuf[50..57], expBuf[46..49], expBuf[32..35], L=4, sb=x9)
  obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := call_as18_get_base al hk1 (idx := 2082) (by omega) hpc16 dec_2082
    (pc_jal_bwd (idx := 2082) (off := 2096524) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs16
  have hregs17 := fpRegs_of_as18_get_base hr17 hregs16
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_addi_nat_ex (regions := regions) (s := s17)
    (idx := 2083) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 1808) (by omega) hpc17 dec_2083 hx28_17 (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx11_19, hr19⟩ := step_addi_nat_ex (regions := regions) (s := s18)
    (idx := 2084) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 1776) (by omega) hpc18 dec_2084 ((hr18 .x28 (by decide)).trans hx28_17) (by decide) (by decide) (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx12_20, hr20⟩ := step_addi_nat_ex (regions := regions) (s := s19)
    (idx := 2085) (rd := .x12) (rs1 := .x28) (a := al.as18Base) (off := 1664) (by omega) hpc19 dec_2085 ((hr19 .x28 (by decide)).trans ((hr18 .x28 (by decide)).trans hx28_17)) (by decide) (by decide) (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx13_21, hr21⟩ := step_li_nat_ex (regions := regions) (s := s20)
    (idx := 2086) (rd := .x13) (rd_nat := 4) (by omega) hpc20 dec_2086 (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx14_22, hr22⟩ := step_addi_nat_ex (regions := regions) (s := s21)
    (idx := 2087) (rd := .x14) (rs1 := .x9) (a := FP_L_W) (off := 0) (by omega) hpc21 dec_2087
    ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans hregs17.hx9)))) (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (regions := regions) (s := s22)
    (idx := 2088) (rd := .x1) (target := lbl_bi_mul_u) (off := (2089696 : BitVec 21))
    (by omega) hpc22 dec_2088 (pc_jal_bwd (idx := 2088) (off := 2089696) (target := 224) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm23_16 : s23.mem = s16.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))))
  have hregs23 : FPRegs al.bl.lay s23 :=
    FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr23 r hnr.1).trans ((hr22 r hnr.2.2.2.2.2).trans ((hr21 r hnr.2.2.2.2.1).trans
        ((hr20 r hnr.2.2.2.1).trans ((hr19 r hnr.2.2.1).trans (hr18 r hnr.2.1)))))) hregs17
  obtain ⟨s24, r24, hpc24, hr24, hmem24, hmul24, _, _⟩ := run_bi_mul_u
    (regions := regions) (s := s23) (dst := al.expBufAddr 50) (pa := al.expBufAddr 46)
    (pb := al.expBufAddr 32) (L := 4) (sb := al.bl.lay.sb) (ret := 2089)
    (al.expBuf_ok (off := 50) (n := 8) (by omega))
    (al.expBuf_ok (off := 46) (n := 4) (by omega)).toRead
    (al.expBuf_ok (off := 32) (n := 4) (by omega)).toRead hhhdr
    (Or.inr (by unfold AS18Layout.expBufAddr; omega))
    (Or.inr (by unfold AS18Layout.expBufAddr; omega))
    (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
    (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
    (Or.inr (by unfold AS18Layout.expBufAddr OFF_AS18_EXP_BUF; omega))
    (by decide) (by omega) hpc23 hx1_23
    (by rw [(hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans hx10_18))))]; congr 1)
    (by rw [(hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans ((hr20 .x11 (by decide)).trans hx11_19)))]; congr 1)
    (by rw [(hr23 .x12 (by decide)).trans ((hr22 .x12 (by decide)).trans ((hr21 .x12 (by decide)).trans hx12_20))]; congr 1)
    (by rw [(hr23 .x13 (by decide)).trans ((hr22 .x13 (by decide)).trans hx13_21)])
    hregs23.hx21
  have hregs24 : FPRegs al.bl.lay s24 := FPRegs.of_sregs (fun r hr => hr24 r (isCalleeSaved_of_isSReg hr)) hregs23
  have hpi_s16 : getU s16 (al.expBufAddr 32) 4 = pi_over_sig2 := by
    rw [getU_of_rdW_eq fun i hi =>
      hmem16_s _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
        (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega), hpi]
  have hprod_24 : getU s24 (al.expBufAddr 50) 8 = dx_nat * dx_nat * pi_over_sig2 := by
    show getU s24 (al.expBufAddr 50) (2 * 4) = _
    rw [hmul24, getU_of_mem_eq hm23_16, hdx2_16, getU_of_mem_eq hm23_16, hpi_s16]
  have hmem24_s : MemExcept s s24 (S1dMidMod al) :=
    (hmem16_s.trans (MemExcept.of_mem_eq hm23_16 _)).trans (hmem24.mono fun a ha => by
      rcases ha with h1 | h2
      · right; left; unfold InRange AS18Layout.expBufAddr at h1 ⊢; omega
      · right; right; unfold MulHdr at h2; rcases h2 with h2 | h2 <;> (unfold InRange at *; omega))
  -- 2089..2100: check expBuf[56] | expBuf[57] != 0; copy expBuf[52..55] -> expBuf[0..3] or clamp expBuf[3] = 120
  obtain ⟨s25, r25, hpc25, hm25, hx28_25, hr25⟩ := call_as18_get_base al hk1 (idx := 2089) (by omega) hpc24 dec_2089
    (pc_jal_bwd (idx := 2089) (off := 2096496) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs24
  have hregs25 := fpRegs_of_as18_get_base hr25 hregs24
  obtain ⟨s26, r26, hpc26, hm26, hx5_26, hr26⟩ := step_ld_ex (regions := regions) (s := s25)
    (idx := 2090) (addr := al.expBufAddr 56) (by omega) hpc25 dec_2090
    (by rw [hx28_25, show (1856 : BitVec 12) = BitVec.ofNat 12 1856 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 56 (by decide)).toRead.1 (hw 56 (by decide)).toRead.2.1 (hw 56 (by decide)).toRead.2.2 (by decide)
  obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_ld_ex (regions := regions) (s := s26)
    (idx := 2091) (addr := al.expBufAddr 57) (by omega) hpc26 dec_2091
    (by rw [hr26 .x28 (by decide), hx28_25, show (1864 : BitVec 12) = BitVec.ofNat 12 1864 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 57 (by decide)).toRead.1 (hw 57 (by decide)).toRead.2.1 (hw 57 (by decide)).toRead.2.2 (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx5_28, hr28⟩ := step_or_bv_ex (regions := regions) (s := s27)
    (idx := 2092) (rd := .x5) (rs1 := .x5) (rs2 := .x6)
    (v1 := rdW s24 (al.expBufAddr 56)) (v2 := rdW s24 (al.expBufAddr 57))
    (by omega) hpc27 dec_2092 (by decide)
    (by rw [hr27 .x5 (by decide), hx5_26, rdW_of_mem_eq hm25])
    (by rw [hx6_27, rdW_of_mem_eq (hm26.trans hm25)])
  have hm28_24 : s28.mem = s24.mem := hm28.trans (hm27.trans (hm26.trans hm25))
  have hx28_28 : s28.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr28 .x28 (by decide)).trans ((hr27 .x28 (by decide)).trans ((hr26 .x28 (by decide)).trans hx28_25))
  have hregs28 : FPRegs al.bl.lay s28 :=
    FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr28 r hnr.1).trans ((hr27 r hnr.2).trans (hr26 r hnr.1))) hregs25
  -- Branch at 2093: BNE x5, x0, 2099
  have hprep_exp : ∃ s29 : State, GuardedRunsLe regions s28 s29 (3 + 8 * 4 + 10) (3 + 8 * 4 + 10) ∧
      s29.pc = BitVec.ofNat 64 (4096 + 4 * 2101) ∧
      FPRegs al.bl.lay s29 ∧
      MemExcept s28 s29 (fun a => InRange a (al.expBufAddr 0) (al.expBufAddr 4)) ∧
      exp192Raw (getU s29 (al.expBufAddr 0) 4) = s1dThresh B f pi_over_sig2 kv := by
    by_cases hhi0 : (rdW s24 (al.expBufAddr 56) ||| rdW s24 (al.expBufAddr 57)) = 0
    · -- No overflow: copy expBuf[52..55] -> expBuf[0..3]
      obtain ⟨sc1, rc1, hpcc1, hmc1, hrc1⟩ := step_bne_ex (regions := regions) (s := s28)
        (idx := 2093) (target := 2094) (by omega) hpc28 dec_2093
        (by dsimp only [execInstrBr]; rw [hx5_28, getReg_x0, hhi0, hpc28, pc_add4]; rfl)
      obtain ⟨sc2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_addi_nat_ex (regions := regions) (s := sc1)
        (idx := 2094) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 1408) (by omega) hpcc1 dec_2094 ((hrc1 .x28).trans hx28_28) (by decide) (by decide) (by decide)
      obtain ⟨sc3, rc3, hpcc3, hmc3, hx11_c3, hrc3⟩ := step_addi_nat_ex (regions := regions) (s := sc2)
        (idx := 2095) (rd := .x11) (rs1 := .x28) (a := al.as18Base) (off := 1824) (by omega) hpcc2 dec_2095 ((hrc2 .x28 (by decide)).trans ((hrc1 .x28).trans hx28_28)) (by decide) (by decide) (by decide)
      obtain ⟨sc4, rc4, hpcc4, hmc4, hx12_c4, hrc4⟩ := step_li_nat_ex (regions := regions) (s := sc3)
        (idx := 2096) (rd := .x12) (rd_nat := 4) (by omega) hpcc3 dec_2096 (by decide) (by decide) (by decide)
      obtain ⟨sc5, rc5, hpcc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (s := sc4)
        (idx := 2097) (rd := .x1) (target := lbl_bi_copy) (off := (2089160 : BitVec 21))
        (by omega) hpcc4 dec_2097 (pc_jal_bwd (idx := 2097) (off := 2089160) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
      have hmc5_28 : sc5.mem = s28.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
      have hregsc5 : FPRegs al.bl.lay sc5 :=
        FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hrc5 r hnr.1).trans ((hrc4 r hnr.2.2.2).trans ((hrc3 r hnr.2.2.1).trans ((hrc2 r hnr.2.1).trans (hrc1 r))))) hregs28
      obtain ⟨sc6, rc6, hpcc6, hrc6, hmemc6, hcpyc6, _⟩ := run_bi_copy
        (regions := regions) (s := sc5) (dst := al.expBufAddr 0) (src := al.expBufAddr 52) (L := 4) (ret := 2098)
        (al.expBuf_ok (off := 0) (n := 4) (by omega))
        (al.expBuf_ok (off := 52) (n := 4) (by omega)).toRead
        (Or.inr (Or.inl (by unfold AS18Layout.expBufAddr; omega))) (by decide) (by omega) hpcc5 hx1_c5
        (by rw [(hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans hx10_c2))]; congr 1)
        (by rw [(hrc5 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans hx11_c3)]; congr 1)
        ((hrc5 .x12 (by decide)).trans hx12_c4)
      obtain ⟨sc7, rc7, hpcc7, hmc7, hrc7⟩ := step_j_ex (regions := regions) (s := sc6)
        (idx := 2098) (target := 2101) (off := (12 : BitVec 21)) (by omega) hpcc6 dec_2098
        (pc_jal_fwd (idx := 2098) (off := 12) (target := 2101) (by decide) (by omega))
      refine ⟨sc7, ((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo rc6).thenDo (GuardedRunsLe.of_exact rc7) |>.mono (by omega) (by omega),
        hpcc7,
        FPRegs.of_sregs (fun r hr => (hrc7 r).trans (hrc6 r (isNotLeafTemp_of_isSReg hr))) hregsc5,
        ((MemExcept.of_mem_eq hmc5_28 _).trans (fun a ha hnot => hmemc6.rdW_eq ha (by unfold InRange AS18Layout.expBufAddr at hnot; unfold AS18Layout.expBufAddr; omega))).trans (MemExcept.of_mem_eq hmc7 _), ?_⟩
      have h56 : rdW s24 (al.expBufAddr 56) = 0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        have h := congrArg (fun bv : BitVec 64 => bv.getLsbD i) hhi0
        rw [BitVec.getLsbD_or, show (0 : BitVec 64).getLsbD i = false from BitVec.getLsbD_zero] at h
        rw [Bool.or_eq_false_iff] at h
        rw [show (0 : BitVec 64).getLsbD i = false from BitVec.getLsbD_zero]
        exact h.1
      have h57 : rdW s24 (al.expBufAddr 57) = 0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        have h := congrArg (fun bv : BitVec 64 => bv.getLsbD i) hhi0
        rw [BitVec.getLsbD_or, show (0 : BitVec 64).getLsbD i = false from BitVec.getLsbD_zero] at h
        rw [Bool.or_eq_false_iff] at h
        rw [show (0 : BitVec 64).getLsbD i = false from BitVec.getLsbD_zero]
        exact h.2
      have hu_eq : getU sc7 (al.expBufAddr 0) 4 = dx_nat * dx_nat * pi_over_sig2 / 2 ^ 128 := by
        have hmid := getU_8_mid4_of_hi2_zero (s := s24) (addr := al.expBufAddr 50)
          (by rw [show al.expBufAddr 50 + 48 = al.expBufAddr 56 by unfold AS18Layout.expBufAddr; omega]; exact h56)
          (by rw [show al.expBufAddr 50 + 56 = al.expBufAddr 57 by unfold AS18Layout.expBufAddr; omega]; exact h57)
        have h52 : al.expBufAddr 50 + 16 = al.expBufAddr 52 := by unfold AS18Layout.expBufAddr; omega
        rw [h52, hprod_24] at hmid
        calc getU sc7 (al.expBufAddr 0) 4
            = getU sc6 (al.expBufAddr 0) 4 := getU_of_mem_eq hmc7
          _ = getU sc5 (al.expBufAddr 52) 4 := hcpyc6
          _ = getU s24 (al.expBufAddr 52) 4 := getU_of_mem_eq (hmc5_28.trans hm28_24)
          _ = dx_nat * dx_nat * pi_over_sig2 / 2 ^ 128 := hmid
      unfold s1dThresh
      exact congrArg exp192Raw hu_eq
    · -- Overflow: branch to 2099, set expBuf[3] = 120
      have hne_bv : ((rdW s24 (al.expBufAddr 56) ||| rdW s24 (al.expBufAddr 57)) != 0#64) = true := by
        rw [bne, beq_false_of_ne (show rdW s24 (al.expBufAddr 56) ||| rdW s24 (al.expBufAddr 57) ≠ 0#64 from hhi0)]; rfl
      obtain ⟨sc1, rc1, hpcc1, hmc1, hrc1⟩ := step_bne_ex (regions := regions) (s := s28)
        (idx := 2093) (target := 2099) (by omega) hpc28 dec_2093
        (by dsimp only [execInstrBr]; rw [hx5_28, getReg_x0, hne_bv, hpc28]; simp [pc_branch_fwd (idx := 2093) (off := 24) (target := 2099) (by decide) (by omega)])
      obtain ⟨sc2, rc2, hpcc2, hmc2, hx5_c2, hrc2⟩ := step_li_nat_ex (regions := regions) (s := sc1)
        (idx := 2099) (rd := .x5) (rd_nat := 120) (by omega) hpcc1 dec_2099 (by decide) (by decide) (by decide)
      obtain ⟨sc3, rc3, hpcc3, hwrc3, hfrc3, hrc3⟩ := step_sd_ex (regions := regions) (s := sc2)
        (idx := 2100) (addr := al.expBufAddr 3) (by omega) hpcc2 dec_2100
        (by rw [hrc2 .x28 (by decide), hrc1 .x28, hx28_28, show (1432 : BitVec 12) = BitVec.ofNat 12 1432 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        (hw 3 (by decide)).1 (hw 3 (by decide)).2.1 (hw 3 (by decide)).2.2
      refine ⟨sc3, (((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).mono (by omega) (by omega),
        hpcc3,
        FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hrc3 r).trans ((hrc2 r hnr).trans (hrc1 r))) hregs28,
        (MemExcept.of_mem_eq (hmc2.trans hmc1) _).trans
          (fun a ha hnot => hfrc3 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))), ?_⟩
      have hge1 : 120 * 2 ^ 192 ≤ getU sc3 (al.expBufAddr 0) 4 := by
        rw [getU_4_eq_s1d, show al.expBufAddr 0 + 24 = al.expBufAddr 3 by unfold AS18Layout.expBufAddr; omega,
            hwrc3, hx5_c2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 120 < 2 ^ 64)]
        have h192 : 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 120)) = 120 * 2 ^ 192 := by
          have h1 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := two_pow_mul_two_pow_nat (a := 64) (b := 64) (c := 128) rfl
          have h2 : 2 ^ 64 * 2 ^ 128 = 2 ^ 192 := two_pow_mul_two_pow_nat (a := 64) (b := 128) (c := 192) rfl
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, h1, Nat.mul_comm (2 ^ 128), h2, Nat.mul_comm]
        rw [← h192]
        refine le_trans ?_ (Nat.le_add_left _ _)
        refine Nat.mul_le_mul_left (2 ^ 64) (le_trans ?_ (Nat.le_add_left _ _))
        refine Nat.mul_le_mul_left (2 ^ 64) (le_trans ?_ (Nat.le_add_left _ _))
        exact le_rfl
      have hge2 : 120 * 2 ^ 192 ≤ dx_nat * dx_nat * pi_over_sig2 / 2 ^ 128 := by
        have h384 := getU_8_hi2_ne_zero_ge (s := s24) (addr := al.expBufAddr 50)
          (by rwa [show al.expBufAddr 50 + 48 = al.expBufAddr 56 by unfold AS18Layout.expBufAddr; omega,
                   show al.expBufAddr 50 + 56 = al.expBufAddr 57 by unfold AS18Layout.expBufAddr; omega])
        rw [hprod_24] at h384
        have hdiv : 2 ^ 256 ≤ dx_nat * dx_nat * pi_over_sig2 / 2 ^ 128 := by
          have hpow : 2 ^ 256 * 2 ^ 128 = 2 ^ 384 := two_pow_mul_two_pow_nat (a := 256) (b := 128) (c := 384) rfl
          exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos 128)).mpr (hpow.symm ▸ h384)
        have h120 : 120 * 2 ^ 192 ≤ 2 ^ 256 := by
          have h1 : 120 ≤ 2 ^ 64 := by decide
          have h2 : 2 ^ 64 * 2 ^ 192 = 2 ^ 256 := two_pow_mul_two_pow_nat (a := 64) (b := 192) (c := 256) rfl
          exact (Nat.mul_le_mul_right (2 ^ 192) h1).trans_eq h2
        exact le_trans h120 hdiv
      unfold s1dThresh exp192Raw
      rw [if_pos hge1, if_pos hge2]
  obtain ⟨s29, r29, hpc29, hregs29, hmem29, hexp29⟩ := hprep_exp
  -- 2101: JAL x1, as18_exp192
  obtain ⟨s30, r30, hpc30, hm30, hx1_30, hr30⟩ := step_jal_ex (regions := regions) (s := s29)
    (idx := 2101) (rd := .x1) (target := lbl_as18_exp192) (off := (2096488 : BitVec 21))
    (by omega) hpc29 dec_2101 (pc_jal_bwd (idx := 2101) (off := 2096488) (target := 1935) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs30 : FPRegs al.bl.lay s30 :=
    FPRegs.of_sregs (fun r hr => hr30 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs29
  obtain ⟨s31, r31, hpc31, hregs31, hmem31, hval31⟩ := run_as18_exp192 al hk1 (ret := 2102)
    (by omega) hpc30 hx1_30 hregs30 (getU_of_mem_eq hm30)
  -- 2102..2107: as18_get_base; store x10..x13 -> expBuf[58..61]; x5 = 2
  obtain ⟨s32, r32, hpc32, hm32, hx28_32, hr32⟩ := call_as18_get_base al hk1 (idx := 2102) (by omega) hpc31 dec_2102
    (pc_jal_bwd (idx := 2102) (off := 2096444) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs31
  have hregs32 := fpRegs_of_as18_get_base hr32 hregs31
  obtain ⟨s33, r33, hpc33, hwr33, hfr33, hr33⟩ := step_sd_ex (regions := regions) (s := s32)
    (idx := 2103) (addr := al.expBufAddr 58) (by omega) hpc32 dec_2103
    (by rw [hx28_32, show (1872 : BitVec 12) = BitVec.ofNat 12 1872 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 58 (by decide)).1 (hw 58 (by decide)).2.1 (hw 58 (by decide)).2.2
  obtain ⟨s34, r34, hpc34, hwr34, hfr34, hr34⟩ := step_sd_ex (regions := regions) (s := s33)
    (idx := 2104) (addr := al.expBufAddr 59) (by omega) hpc33 dec_2104
    (by rw [hr33 .x28, hx28_32, show (1880 : BitVec 12) = BitVec.ofNat 12 1880 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 59 (by decide)).1 (hw 59 (by decide)).2.1 (hw 59 (by decide)).2.2
  obtain ⟨s35, r35, hpc35, hwr35, hfr35, hr35⟩ := step_sd_ex (regions := regions) (s := s34)
    (idx := 2105) (addr := al.expBufAddr 60) (by omega) hpc34 dec_2105
    (by rw [hr34 .x28, hr33 .x28, hx28_32, show (1888 : BitVec 12) = BitVec.ofNat 12 1888 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 60 (by decide)).1 (hw 60 (by decide)).2.1 (hw 60 (by decide)).2.2
  obtain ⟨s36, r36, hpc36, hwr36, hfr36, hr36⟩ := step_sd_ex (regions := regions) (s := s35)
    (idx := 2106) (addr := al.expBufAddr 61) (by omega) hpc35 dec_2106
    (by rw [hr35 .x28, hr34 .x28, hr33 .x28, hx28_32, show (1896 : BitVec 12) = BitVec.ofNat 12 1896 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 61 (by decide)).1 (hw 61 (by decide)).2.1 (hw 61 (by decide)).2.2
  obtain ⟨s37, r37, hpc37, hm37, hx5_37, hr37⟩ := step_li_nat_ex (regions := regions) (s := s36)
    (idx := 2107) (rd := .x5) (rd_nat := 2) (by omega) hpc36 dec_2107 (by decide) (by decide) (by decide)
  have hregs37 : FPRegs al.bl.lay s37 :=
    FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr37 r hnr).trans ((hr36 r).trans ((hr35 r).trans ((hr34 r).trans (hr33 r))))) hregs32
  have hmem37_29 : MemExcept s29 s37 (S1dMidMod al) := by
    have h32_29 : MemExcept s29 s32 (S1dMidMod al) :=
      ((MemExcept.of_mem_eq hm30 _).trans (hmem31.mono (exp192Mod_subset_s1dMid al))).trans (MemExcept.of_mem_eq hm32 _)
    have h33 : MemExcept s32 s33 (S1dMidMod al) := fun a ha hnot => hfr33 a ha (fun heq => hnot (Or.inr (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))))
    have h34 : MemExcept s33 s34 (S1dMidMod al) := fun a ha hnot => hfr34 a ha (fun heq => hnot (Or.inr (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))))
    have h35 : MemExcept s34 s35 (S1dMidMod al) := fun a ha hnot => hfr35 a ha (fun heq => hnot (Or.inr (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))))
    have h36 : MemExcept s35 s36 (S1dMidMod al) := fun a ha hnot => hfr36 a ha (fun heq => hnot (Or.inr (Or.inl (by subst heq; unfold InRange AS18Layout.expBufAddr; omega))))
    exact ((((h32_29.trans h33).trans h34).trans h35).trans h36).trans (MemExcept.of_mem_eq hm37 _)
  have hmem37_s : MemExcept s s37 (S1dMidMod al) :=
    ((hmem24_s.trans (MemExcept.of_mem_eq hm28_24 _)).trans
      (hmem29.mono fun a ha => Or.inl (by unfold InRange AS18Layout.expBufAddr at ha ⊢; omega))).trans hmem37_29
  -- Show expBuf[43] still holds kv!
  have hk_37 : rdW s37 (al.expBufAddr 43) = BitVec.ofNat 64 kv := by
    have h43_ok : al.expBufAddr 43 < 2 ^ 64 := by
      unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega
    rw [rdW_of_mem_eq hm37,
        hfr36 _ h43_ok (by unfold AS18Layout.expBufAddr; omega),
        hfr35 _ h43_ok (by unfold AS18Layout.expBufAddr; omega),
        hfr34 _ h43_ok (by unfold AS18Layout.expBufAddr; omega),
        hfr33 _ h43_ok (by unfold AS18Layout.expBufAddr; omega),
        rdW_of_mem_eq hm32,
        hmem31 _ h43_ok (by rintro (h1 | h2) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega),
        rdW_of_mem_eq hm30,
        hmem29 _ h43_ok (by unfold InRange AS18Layout.expBufAddr; omega),
        rdW_of_mem_eq hm28_24,
        hmem24 _ h43_ok (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega),
        rdW_of_mem_eq hm23_16,
        hmem16 _ h43_ok (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega),
        rdW_of_mem_eq hm15_9, hk_s9]
  have hr_b := (((r1_9.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12))
  have hr_c := (((((hr_b.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo r16).thenDo r17).thenDo (GuardedRunsLe.of_exact r18)
  have hr_d := (((((hr_c.thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo r24
  have hr_e := (((((hr_d.thenDo r25).thenDo (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo r29).thenDo (GuardedRunsLe.of_exact r30)
  have hr_f := ((((((hr_e.thenDo r31).thenDo r32).thenDo (GuardedRunsLe.of_exact r33)).thenDo (GuardedRunsLe.of_exact r34)).thenDo (GuardedRunsLe.of_exact r35)).thenDo (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)
  refine ⟨s37, hr_f.mono (by unfold cyS1dMid; omega) (by unfold cyS1dMid; omega),
    hpc37, hregs37,
    (hr37 .x28 (by decide)).trans ((hr36 .x28).trans ((hr35 .x28).trans ((hr34 .x28).trans ((hr33 .x28).trans hx28_32)))),
    hx5_37, hmem37_s, hk_37, ?_⟩
  have h58 : rdW s37 (al.expBufAddr 58) = s31.getReg .x10 := by
    rw [rdW_of_mem_eq hm37,
        hfr36 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
        hfr35 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
        hfr34 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
        hwr33, hr32 .x10 (by decide) (by decide) (by decide)]
  have h59 : rdW s37 (al.expBufAddr 59) = s31.getReg .x11 := by
    rw [rdW_of_mem_eq hm37,
        hfr36 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
        hfr35 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
        hwr34, hr33 .x11, hr32 .x11 (by decide) (by decide) (by decide)]
  have h60 : rdW s37 (al.expBufAddr 60) = s31.getReg .x12 := by
    rw [rdW_of_mem_eq hm37,
        hfr36 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
        hwr35, hr34 .x12, hr33 .x12, hr32 .x12 (by decide) (by decide) (by decide)]
  have h61 : rdW s37 (al.expBufAddr 61) = s31.getReg .x13 := by
    rw [rdW_of_mem_eq hm37, hwr36, hr35 .x13, hr34 .x13, hr33 .x13, hr32 .x13 (by decide) (by decide) (by decide)]
  rw [h58, h59, h60, h61, hval31, hexp29]

-- =====================================================================
-- 3. Deterministic Post-Trial Segment (`2115..2135`)
-- =====================================================================

/-- Lexicographic 192-bit comparison equivalence: for `t0 + 2^64*(t1 + 2^64*(t2 + 2^64*t3)) = t ≤ 2^192`
and 64-bit words `u2_2, u2_1, u2_0`, the hardware branch condition
`t3 ≠ 0 ∨ u2_2 < t2 ∨ (u2_2 = t2 ∧ (u2_1 < t1 ∨ (u2_1 = t1 ∧ u2_0 < t0)))`
is equivalent to `u2_2 * 2^128 + u2_1 * 2^64 + u2_0 < t`! -/
private theorem u192_lt_iff {u2_2 u2_1 u2_0 t0 t1 t2 t3 : BitVec 64} {t : Nat}
    (ht : t0.toNat + 2 ^ 64 * (t1.toNat + 2 ^ 64 * (t2.toNat + 2 ^ 64 * t3.toNat)) = t)
    (ht_le : t ≤ 2 ^ 192) :
    (u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < t) ↔
      (t3 ≠ 0#64 ∨ u2_2.toNat < t2.toNat ∨
        (u2_2.toNat = t2.toNat ∧ (u2_1.toNat < t1.toNat ∨
          (u2_1.toNat = t1.toNat ∧ u2_0.toNat < t0.toNat)))) := by
  have h64_128 : 2 ^ 64 * 2 ^ 128 = 2 ^ 192 := two_pow_mul_two_pow_nat (a := 64) (b := 128) (c := 192) rfl
  have h64_64 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := two_pow_mul_two_pow_nat (a := 64) (b := 64) (c := 128) rfl
  have hdecomp : t = t3.toNat * 2 ^ 192 + t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat := by
    rw [← ht]
    have hr : ∀ a b c d P Q R : Nat, Q = P * P → R = P * Q →
        a + P * (b + P * (c + P * d)) = d * R + c * Q + b * P + a := by
      intro a b c d P Q R hQ hR; subst hQ; subst hR; ring
    exact hr _ _ _ _ (2 ^ 64) (2 ^ 128) (2 ^ 192) h64_64.symm h64_128.symm
  have hu_lt192 : u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < 2 ^ 192 := by
    have h1 : u2_1.toNat * 2 ^ 64 + u2_0.toNat < 2 ^ 128 := by
      have ha : u2_1.toNat + 1 ≤ 2 ^ 64 := u2_1.isLt
      have hb : u2_1.toNat * 2 ^ 64 + u2_0.toNat < (u2_1.toNat + 1) * 2 ^ 64 := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left u2_0.isLt _
      exact lt_of_lt_of_le hb (h64_64 ▸ Nat.mul_le_mul_right (2 ^ 64) ha)
    have ha : u2_2.toNat + 1 ≤ 2 ^ 64 := u2_2.isLt
    have hb : u2_2.toNat * 2 ^ 128 + (u2_1.toNat * 2 ^ 64 + u2_0.toNat) < (u2_2.toNat + 1) * 2 ^ 128 := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left h1 _
    rw [Nat.add_assoc]
    exact lt_of_lt_of_le hb (h64_128 ▸ Nat.mul_le_mul_right (2 ^ 128) ha)
  by_cases ht3 : t3 = 0#64
  · have ht3_0 : t3.toNat = 0 := by rw [ht3]; rfl
    rw [hdecomp, ht3_0, Nat.zero_mul, zero_add]
    have hne_f : ¬(t3 ≠ 0#64) := fun h => h ht3
    simp only [hne_f, false_or]
    have hlo_u : u2_1.toNat * 2 ^ 64 + u2_0.toNat < 2 ^ 128 := by
      have ha : u2_1.toNat + 1 ≤ 2 ^ 64 := u2_1.isLt
      have hb : u2_1.toNat * 2 ^ 64 + u2_0.toNat < (u2_1.toNat + 1) * 2 ^ 64 := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left u2_0.isLt _
      exact lt_of_lt_of_le hb (h64_64 ▸ Nat.mul_le_mul_right (2 ^ 64) ha)
    have hlo_t : t1.toNat * 2 ^ 64 + t0.toNat < 2 ^ 128 := by
      have ha : t1.toNat + 1 ≤ 2 ^ 64 := t1.isLt
      have hb : t1.toNat * 2 ^ 64 + t0.toNat < (t1.toNat + 1) * 2 ^ 64 := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left t0.isLt _
      exact lt_of_lt_of_le hb (h64_64 ▸ Nat.mul_le_mul_right (2 ^ 64) ha)
    have h2_128_pos : 0 < 2 ^ 128 := Nat.two_pow_pos 128
    have h2_64_pos : 0 < 2 ^ 64 := Nat.two_pow_pos 64
    constructor
    · intro hlt
      by_cases h2 : u2_2.toNat < t2.toNat
      · exact Or.inl h2
      · right
        have h2eq : u2_2.toNat = t2.toNat := by
          by_contra hne
          have hgt : t2.toNat + 1 ≤ u2_2.toNat := by omega
          have hmul : (t2.toNat + 1) * 2 ^ 128 ≤ u2_2.toNat * 2 ^ 128 := Nat.mul_le_mul_right (2 ^ 128) hgt
          rw [Nat.add_mul, one_mul] at hmul
          have hge : t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat < u2_2.toNat * 2 ^ 128 := by
            rw [Nat.add_assoc]; exact lt_of_lt_of_le (Nat.add_lt_add_left hlo_t _) hmul
          have hle_u : u2_2.toNat * 2 ^ 128 ≤ u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat := by
            rw [Nat.add_assoc]; exact Nat.le_add_right _ _
          exact absurd (lt_of_lt_of_le hge hle_u) (Nat.not_lt.mpr (Nat.le_of_lt hlt))
        refine ⟨h2eq, ?_⟩
        rw [h2eq] at hlt
        have hlt1 : u2_1.toNat * 2 ^ 64 + u2_0.toNat < t1.toNat * 2 ^ 64 + t0.toNat := by
          rw [Nat.add_assoc, Nat.add_assoc] at hlt
          exact Nat.lt_of_add_lt_add_left hlt
        by_cases h1 : u2_1.toNat < t1.toNat
        · exact Or.inl h1
        · right
          have h1eq : u2_1.toNat = t1.toNat := by
            by_contra hne
            have hgt : t1.toNat + 1 ≤ u2_1.toNat := by omega
            have hmul : (t1.toNat + 1) * 2 ^ 64 ≤ u2_1.toNat * 2 ^ 64 := Nat.mul_le_mul_right (2 ^ 64) hgt
            rw [Nat.add_mul, one_mul] at hmul
            have hge : t1.toNat * 2 ^ 64 + t0.toNat < u2_1.toNat * 2 ^ 64 :=
              lt_of_lt_of_le (Nat.add_lt_add_left t0.isLt _) hmul
            have hle_u : u2_1.toNat * 2 ^ 64 ≤ u2_1.toNat * 2 ^ 64 + u2_0.toNat := Nat.le_add_right _ _
            exact absurd (lt_of_lt_of_le hge hle_u) (Nat.not_lt.mpr (Nat.le_of_lt hlt1))
          rw [h1eq] at hlt1
          exact ⟨h1eq, Nat.lt_of_add_lt_add_left hlt1⟩
    · rintro (h2 | ⟨h2eq, h1 | ⟨h1eq, h0⟩⟩)
      · have hle : u2_2.toNat + 1 ≤ t2.toNat := h2
        have hmul : (u2_2.toNat + 1) * 2 ^ 128 ≤ t2.toNat * 2 ^ 128 := Nat.mul_le_mul_right (2 ^ 128) hle
        rw [Nat.add_mul, one_mul] at hmul
        rw [Nat.add_assoc, Nat.add_assoc]
        exact lt_of_lt_of_le (Nat.add_lt_add_left hlo_u _) (le_trans hmul (Nat.le_add_right _ _))
      · rw [h2eq, Nat.add_assoc, Nat.add_assoc]
        refine Nat.add_lt_add_left ?_ _
        have hle : u2_1.toNat + 1 ≤ t1.toNat := h1
        have hmul : (u2_1.toNat + 1) * 2 ^ 64 ≤ t1.toNat * 2 ^ 64 := Nat.mul_le_mul_right (2 ^ 64) hle
        rw [Nat.add_mul, one_mul] at hmul
        exact lt_of_lt_of_le (Nat.add_lt_add_left u2_0.isLt _) (le_trans hmul (Nat.le_add_right _ _))
      · rw [h2eq, h1eq, Nat.add_assoc, Nat.add_assoc]
        exact Nat.add_lt_add_left (Nat.add_lt_add_left h0 _) _
  · have ht3_pos : 1 ≤ t3.toNat := by
      by_contra h0; exact ht3 (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
    have ht_ge : 2 ^ 192 ≤ t := by
      rw [hdecomp]
      have hmul : 2 ^ 192 ≤ t3.toNat * 2 ^ 192 := by simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ 192) ht3_pos
      exact le_trans hmul (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    exact ⟨fun _ => Or.inl ht3, fun _ => lt_of_lt_of_le hu_lt192 ht_ge⟩

/-- Encoding of `Option Nat` accumulator into `(expBuf[41], expBuf[42])`:
`none` ↔ `expBuf[41] = 0`; `some k` ↔ `expBuf[41] = 1 ∧ expBuf[42] = k`. -/
def S1dAccState {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (s : State) (acc : Option Nat) : Prop :=
  match acc with
  | none => rdW s (al.expBufAddr 41) = 0#64
  | some kv => rdW s (al.expBufAddr 41) = 1#64 ∧ rdW s (al.expBufAddr 42) = BitVec.ofNat 64 kv

/-- Deterministic post-trial segment `2115..2135`: compares `(u2_2, u2_1, u2_0)` against
`(t3, t2, t1, t0)` at `expBuf[58..61]`, updates `S1dAccState` if accepted and `acc = none`,
increments `expBuf[40]` (`i += 1`), and jumps back to `2049`. -/
private theorem s1d_post_det {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State}
    {i kv t : Nat} {u2_2 u2_1 u2_0 : BitVec 64} {acc : Option Nat}
    (hi64 : i + 1 < 2 ^ 64) (ht_le : t ≤ 2 ^ 192)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2115))
    (hregs : FPRegs al.bl.lay s)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 al.as18Base)
    (hx6 : s.getReg .x6 = u2_2)
    (hx7 : s.getReg .x7 = u2_1)
    (hx10 : s.getReg .x10 = u2_0)
    (hi_w : rdW s (al.expBufAddr 40) = BitVec.ofNat 64 i)
    (hacc : S1dAccState al s acc)
    (hkv_w : rdW s (al.expBufAddr 43) = BitVec.ofNat 64 kv)
    (ht_w : (rdW s (al.expBufAddr 58)).toNat + 2 ^ 64 * ((rdW s (al.expBufAddr 59)).toNat +
      2 ^ 64 * ((rdW s (al.expBufAddr 60)).toNat + 2 ^ 64 * (rdW s (al.expBufAddr 61)).toNat)) = t) :
    let accept : Bool := decide (u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < t)
    let acc' : Option Nat := match acc with | some k0 => some k0 | none => if accept then some kv else none
    ∃ sf : State, GuardedRunsLe regions s sf 25 25 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2049) ∧
      FPRegs al.bl.lay sf ∧
      MemExcept s sf (fun a => InRange a (al.expBufAddr 40) (al.expBufAddr 43)) ∧
      rdW sf (al.expBufAddr 40) = BitVec.ofNat 64 (i + 1) ∧
      S1dAccState al sf acc' := by
  intro accept acc'
  have hlt64 := al.has18_lt
  have hw := fun (j : Nat) (hj : j < 62) =>
    show WordOk regions (al.expBufAddr j) true by
      have h := (al.expBuf_ok (off := 0) (n := 62) (by omega)).word hj
      simpa only [AS18Layout.expBufAddr, Nat.mul_zero, Nat.add_zero] using h
  -- Helper for `s1d_next` (2132..2135): i += 1, jump to 2049
  have hnext : ∀ (sn : State) (acc_n : Option Nat),
      sn.pc = BitVec.ofNat 64 (4096 + 4 * 2132) →
      FPRegs al.bl.lay sn →
      sn.getReg .x28 = BitVec.ofNat 64 al.as18Base →
      rdW sn (al.expBufAddr 40) = BitVec.ofNat 64 i →
      S1dAccState al sn acc_n →
      ∃ sf : State, GuardedRunsLe regions sn sf 4 4 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2049) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept sn sf (fun a => InRange a (al.expBufAddr 40) (al.expBufAddr 43)) ∧
        rdW sf (al.expBufAddr 40) = BitVec.ofNat 64 (i + 1) ∧
        S1dAccState al sf acc_n := by
    intro sn acc_n hpcn hregsn hx28n hin haccn
    obtain ⟨sn1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := sn)
      (idx := 2132) (addr := al.expBufAddr 40) (by omega) hpcn dec_2132
      (by rw [hx28n, show (1728 : BitVec 12) = BitVec.ofNat 12 1728 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      (hw 40 (by decide)).toRead.1 (hw 40 (by decide)).toRead.2.1 (hw 40 (by decide)).toRead.2.2 (by decide)
    obtain ⟨sn2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_addi_nat_ex (regions := regions) (s := sn1)
      (idx := 2133) (rd := .x5) (rs1 := .x5) (a := i) (off := 1) (by omega) hpcn1 dec_2133 (hx5_n1.trans hin) (by decide) (by decide) (by decide)
    obtain ⟨sn3, rn3, hpcn3, hwrn3, hfrn3, hrn3⟩ := step_sd_ex (regions := regions) (s := sn2)
      (idx := 2134) (addr := al.expBufAddr 40) (by omega) hpcn2 dec_2134
      (by rw [hrn2 .x28 (by decide), hrn1 .x28 (by decide), hx28n, show (1728 : BitVec 12) = BitVec.ofNat 12 1728 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      (hw 40 (by decide)).1 (hw 40 (by decide)).2.1 (hw 40 (by decide)).2.2
    obtain ⟨sn4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := sn3)
      (idx := 2135) (target := 2049) (off := (2096808 : BitVec 21)) (by omega) hpcn3 dec_2135
      (pc_jal_bwd (idx := 2135) (off := 2096808) (target := 2049) (by decide) (by decide) (by omega) (by omega))
    have hmemn4 : MemExcept sn sn4 (fun a => InRange a (al.expBufAddr 40) (al.expBufAddr 43)) := fun a ha hnot => by
      rw [rdW_of_mem_eq hmn4, hfrn3 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
          rdW_of_mem_eq (hmn2.trans hmn1)]
    refine ⟨sn4, ((((GuardedRunsLe.of_exact rn1).thenDo (GuardedRunsLe.of_exact rn2)).thenDo (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)).mono (by omega) (by omega),
      hpcn4,
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hnr).trans (hrn1 r hnr)))) hregsn,
      hmemn4, by rw [rdW_of_mem_eq hmn4, hwrn3, hx5_n2], ?_⟩
    cases acc_n with
    | none =>
      show rdW sn4 (al.expBufAddr 41) = 0#64
      rw [rdW_of_mem_eq hmn4, hfrn3 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
          rdW_of_mem_eq (hmn2.trans hmn1)]; exact haccn
    | some k0 =>
      refine ⟨?_, ?_⟩
      · rw [rdW_of_mem_eq hmn4, hfrn3 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
            rdW_of_mem_eq (hmn2.trans hmn1)]; exact haccn.1
      · rw [rdW_of_mem_eq hmn4, hfrn3 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
            rdW_of_mem_eq (hmn2.trans hmn1)]; exact haccn.2
  -- Helper for `s1d_accept` (2126..2135): update (accepted, best_k) if acc = none, then hnext
  have haccept_run : ∀ (sa : State),
      sa.pc = BitVec.ofNat 64 (4096 + 4 * 2126) →
      sa.mem = s.mem →
      FPRegs al.bl.lay sa →
      sa.getReg .x28 = BitVec.ofNat 64 al.as18Base →
      ∃ sf : State, GuardedRunsLe regions sa sf 10 10 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2049) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept sa sf (fun a => InRange a (al.expBufAddr 40) (al.expBufAddr 43)) ∧
        rdW sf (al.expBufAddr 40) = BitVec.ofNat 64 (i + 1) ∧
        S1dAccState al sf (match acc with | some k0 => some k0 | none => some kv) := by
    intro sa hpca hma hregsa hx28a
    obtain ⟨sa1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := sa)
      (idx := 2126) (addr := al.expBufAddr 41) (by omega) hpca dec_2126
      (by rw [hx28a, show (1736 : BitVec 12) = BitVec.ofNat 12 1736 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      (hw 41 (by decide)).toRead.1 (hw 41 (by decide)).toRead.2.1 (hw 41 (by decide)).toRead.2.2 (by decide)
    cases acc with
    | some k0 =>
      have hx5_1 : sa1.getReg .x5 = 1#64 := by rw [hx5_a1, rdW_of_mem_eq hma]; exact hacc.1
      obtain ⟨sa2, ra2, hpca2, hma2, hra2⟩ := step_bne_ex (regions := regions) (s := sa1)
        (idx := 2127) (target := 2132) (by omega) hpca1 dec_2127
        (by dsimp only [execInstrBr]; rw [hx5_1, getReg_x0, hpca1]; simp [pc_branch_fwd (idx := 2127) (off := 20) (target := 2132) (by decide) (by omega)])
      have hma2_a : sa2.mem = sa.mem := hma2.trans hma1
      obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := hnext sa2 (some k0) hpca2
        (FPRegs.of_sregs (fun r hr => (hra2 r).trans (hra1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregsa)
        ((hra2 .x28).trans ((hra1 .x28 (by decide)).trans hx28a))
        (by rw [rdW_of_mem_eq (hma2_a.trans hma)]; exact hi_w)
        ⟨by rw [rdW_of_mem_eq (hma2_a.trans hma)]; exact hacc.1,
         by rw [rdW_of_mem_eq (hma2_a.trans hma)]; exact hacc.2⟩
      exact ⟨sf, (((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo rf).mono (by omega) (by omega),
        hpcf, hregsf, (MemExcept.of_mem_eq hma2_a _).trans hmemf, hif, haccf⟩
    | none =>
      have hx5_0 : sa1.getReg .x5 = 0#64 := by rw [hx5_a1, rdW_of_mem_eq hma]; exact hacc
      obtain ⟨sa2, ra2, hpca2, hma2, hra2⟩ := step_bne_ex (regions := regions) (s := sa1)
        (idx := 2127) (target := 2128) (by omega) hpca1 dec_2127
        (by dsimp only [execInstrBr]; rw [hx5_0, getReg_x0, hpca1]; simp)
      obtain ⟨sa3, ra3, hpca3, hma3, hx5_a3, hra3⟩ := step_li_nat_ex (regions := regions) (s := sa2)
        (idx := 2128) (rd := .x5) (rd_nat := 1) (by omega) hpca2 dec_2128 (by decide) (by decide) (by decide)
      have hx28_a3 : sa3.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
        (hra3 .x28 (by decide)).trans ((hra2 .x28).trans ((hra1 .x28 (by decide)).trans hx28a))
      obtain ⟨sa4, ra4, hpca4, hwra4, hfra4, hra4⟩ := step_sd_ex (regions := regions) (s := sa3)
        (idx := 2129) (addr := al.expBufAddr 41) (by omega) hpca3 dec_2129
        (by rw [hx28_a3, show (1736 : BitVec 12) = BitVec.ofNat 12 1736 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        (hw 41 (by decide)).1 (hw 41 (by decide)).2.1 (hw 41 (by decide)).2.2
      obtain ⟨sa5, ra5, hpca5, hma5, hx6_a5, hra5⟩ := step_ld_ex (regions := regions) (s := sa4)
        (idx := 2130) (addr := al.expBufAddr 43) (by omega) hpca4 dec_2130
        (by rw [hra4 .x28, hx28_a3, show (1752 : BitVec 12) = BitVec.ofNat 12 1752 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        (hw 43 (by decide)).toRead.1 (hw 43 (by decide)).toRead.2.1 (hw 43 (by decide)).toRead.2.2 (by decide)
      obtain ⟨sa6, ra6, hpca6, hwra6, hfra6, hra6⟩ := step_sd_ex (regions := regions) (s := sa5)
        (idx := 2131) (addr := al.expBufAddr 42) (by omega) hpca5 dec_2131
        (by rw [hra5 .x28 (by decide), hra4 .x28, hx28_a3, show (1744 : BitVec 12) = BitVec.ofNat 12 1744 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        (hw 42 (by decide)).1 (hw 42 (by decide)).2.1 (hw 42 (by decide)).2.2
      have hma3_a : sa3.mem = sa.mem := hma3.trans (hma2.trans hma1)
      have hmema6 : MemExcept sa sa6 (fun a => InRange a (al.expBufAddr 40) (al.expBufAddr 43)) := fun a ha hnot => by
        rw [hfra6 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
            rdW_of_mem_eq hma5,
            hfra4 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
            rdW_of_mem_eq hma3_a]
      have hregsa6 : FPRegs al.bl.lay sa6 :=
        FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hra6 r).trans ((hra5 r hnr.2).trans ((hra4 r).trans ((hra3 r hnr.1).trans ((hra2 r).trans (hra1 r hnr.1)))))) hregsa
      have hacc_a6 : S1dAccState al sa6 (some kv) := by
        refine ⟨?_, ?_⟩
        · rw [hfra6 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
              rdW_of_mem_eq hma5, hwra4, hx5_a3]
        · rw [hwra6, hx6_a5,
              hfra4 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
              rdW_of_mem_eq (hma3_a.trans hma), hkv_w]
      have hi_a6 : rdW sa6 (al.expBufAddr 40) = BitVec.ofNat 64 i := by
        rw [hfra6 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
            rdW_of_mem_eq hma5,
            hfra4 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by unfold AS18Layout.expBufAddr; omega),
            rdW_of_mem_eq (hma3_a.trans hma), hi_w]
      obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := hnext sa6 (some kv) hpca6 hregsa6
        ((hra6 .x28).trans ((hra5 .x28 (by decide)).trans ((hra4 .x28).trans hx28_a3))) hi_a6 hacc_a6
      exact ⟨sf, (((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo rf).mono (by omega) (by omega),
        hpcf, hregsf, hmema6.trans hmemf, hif, haccf⟩
  -- Now trace 2115..2125 comparison!
  have hiff := u192_lt_iff (u2_2 := u2_2) (u2_1 := u2_1) (u2_0 := u2_0) ht_w ht_le
  set t0 := rdW s (al.expBufAddr 58)
  set t1 := rdW s (al.expBufAddr 59)
  set t2 := rdW s (al.expBufAddr 60)
  set t3 := rdW s (al.expBufAddr 61)
  obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_addi_bv_s1d (regions := regions) (s := s)
    (idx := 2115) (rd := .x29) (rs1 := .x10) (imm := 0) (v1 := u2_0) (by omega) hpc dec_2115 (by decide) hx10
  have hx29_1' : s1.getReg .x29 = u2_0 := by rw [hx29_1, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨s2, r2, hpc2, hm2, hx13_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 2116) (addr := al.expBufAddr 61) (by omega) hpc1 dec_2116
    (by rw [hr1 .x28 (by decide), hx28, show (1896 : BitVec 12) = BitVec.ofNat 12 1896 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 61 (by decide)).toRead.1 (hw 61 (by decide)).toRead.2.1 (hw 61 (by decide)).toRead.2.2 (by decide)
  have hx13_2' : s2.getReg .x13 = t3 := hx13_2.trans (rdW_of_mem_eq hm1 (al.expBufAddr 61))
  have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 al.as18Base := (hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28)
  have hregs2 : FPRegs al.bl.lay s2 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x29 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr2 r hnr.2).trans (hr1 r hnr.1)) hregs
  have hm2_s : s2.mem = s.mem := hm2.trans hm1
  by_cases ht3 : t3 ≠ 0#64
  · -- Branch 2117 taken -> accept!
    have hacc_true : accept = true := decide_eq_true (hiff.mpr (Or.inl ht3))
    have hne_bv : (t3 != 0#64) = true := by rw [bne, beq_false_of_ne ht3]; rfl
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (s := s2)
      (idx := 2117) (target := 2126) (by omega) hpc2 dec_2117
      (by dsimp only [execInstrBr]; rw [hx13_2', getReg_x0, hne_bv, hpc2]; simp [pc_branch_fwd (idx := 2117) (off := 36) (target := 2126) (by decide) (by omega)])
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := haccept_run s3 hpc3 (hm3.trans hm2_s)
      (FPRegs.of_sregs (fun r _ => hr3 r) hregs2) ((hr3 .x28).trans hx28_2)
    refine ⟨sf, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo rf).mono (by omega) (by omega),
      hpcf, hregsf, (MemExcept.of_mem_eq (hm3.trans hm2_s) _).trans hmemf, hif, ?_⟩
    cases acc <;> simpa only [acc', hacc_true, ↓reduceIte] using haccf
  · -- t3 = 0: fall through 2117 to 2118
    have ht3_eq : t3 = 0#64 := Classical.not_not.mp ht3
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (s := s2)
      (idx := 2117) (target := 2118) (by omega) hpc2 dec_2117
      (by dsimp only [execInstrBr]; rw [hx13_2', ht3_eq, getReg_x0, hpc2]; simp)
    obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 2118) (addr := al.expBufAddr 60) (by omega) hpc3 dec_2118
      (by rw [hr3 .x28, hx28_2, show (1888 : BitVec 12) = BitVec.ofNat 12 1888 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      (hw 60 (by decide)).toRead.1 (hw 60 (by decide)).toRead.2.1 (hw 60 (by decide)).toRead.2.2 (by decide)
    have hx12_4' : s4.getReg .x12 = t2 := hx12_4.trans (rdW_of_mem_eq (hm3.trans hm2_s) (al.expBufAddr 60))
    have hx6_4 : s4.getReg .x6 = u2_2 := (hr4 .x6 (by decide)).trans ((hr3 .x6).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans hx6)))
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base := (hr4 .x28 (by decide)).trans ((hr3 .x28).trans hx28_2)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans hm2_s)
    have hregs4 : FPRegs al.bl.lay s4 := FPRegs.of_sregs (fun r hr =>
      (hr4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr3 r)) hregs2
    by_cases hu2_lt : u2_2.toNat < t2.toNat
    · have hacc_true : accept = true := decide_eq_true (hiff.mpr (Or.inr (Or.inl hu2_lt)))
      have hult : u2_2.ult t2 = true := by rw [BitVec.ult_eq_decide]; exact decide_eq_true hu2_lt
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bltu_ex (regions := regions) (s := s4)
        (idx := 2119) (target := 2126) (by omega) hpc4 dec_2119
        (by dsimp only [execInstrBr]; rw [hx6_4, hx12_4', hult, hpc4]; simp [pc_branch_fwd (idx := 2119) (off := 28) (target := 2126) (by decide) (by omega)])
      obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := haccept_run s5 hpc5 (hm5.trans hm4_s)
        (FPRegs.of_sregs (fun r _ => hr5 r) hregs4) ((hr5 .x28).trans hx28_4)
      refine ⟨sf, ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo rf).mono (by omega) (by omega),
        hpcf, hregsf, (MemExcept.of_mem_eq (hm5.trans hm4_s) _).trans hmemf, hif, ?_⟩
      cases acc <;> simpa only [acc', hacc_true, ↓reduceIte] using haccf
    · have hult : u2_2.ult t2 = false := by rw [BitVec.ult_eq_decide]; exact decide_eq_false hu2_lt
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bltu_ex (regions := regions) (s := s4)
        (idx := 2119) (target := 2120) (by omega) hpc4 dec_2119
        (by dsimp only [execInstrBr]; rw [hx6_4, hx12_4', hult, hpc4]; simp)
      by_cases hu2_ne : u2_2 ≠ t2
      · have hacc_false : accept = false := decide_eq_false (fun h => by
          rcases hiff.mp h with h3 | h2 | ⟨h2eq, _⟩
          · exact ht3 h3
          · exact hu2_lt h2
          · exact hu2_ne (BitVec.eq_of_toNat_eq h2eq))
        have hne_bv : (u2_2 != t2) = true := by rw [bne, beq_false_of_ne hu2_ne]; rfl
        obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (regions := regions) (s := s5)
          (idx := 2120) (target := 2132) (by omega) hpc5 dec_2120
          (by dsimp only [execInstrBr]; rw [hr5 .x6, hr5 .x12, hx6_4, hx12_4', hne_bv, hpc5]; simp [pc_branch_fwd (idx := 2120) (off := 48) (target := 2132) (by decide) (by omega)])
        have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans hm4_s)
        obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := hnext s6 acc hpc6
          (FPRegs.of_sregs (fun r _ => (hr6 r).trans (hr5 r)) hregs4)
          ((hr6 .x28).trans ((hr5 .x28).trans hx28_4))
          (by rw [rdW_of_mem_eq hm6_s]; exact hi_w)
          (by cases acc <;> simp only [S1dAccState, rdW_of_mem_eq hm6_s] at hacc ⊢ <;> exact hacc)
        refine ⟨sf, (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo rf).mono (by omega) (by omega),
          hpcf, hregsf, (MemExcept.of_mem_eq hm6_s _).trans hmemf, hif, ?_⟩
        cases acc <;> simpa only [acc', hacc_false, Bool.false_eq_true, ↓reduceIte] using haccf
      · -- u2_2 = t2: fall through 2120 to 2121
        have hu2_eq : u2_2 = t2 := Classical.not_not.mp hu2_ne
        have hu2_eq_nat : u2_2.toNat = t2.toNat := congrArg BitVec.toNat hu2_eq
        obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (regions := regions) (s := s5)
          (idx := 2120) (target := 2121) (by omega) hpc5 dec_2120
          (by dsimp only [execInstrBr]; rw [hr5 .x6, hr5 .x12, hx6_4, hx12_4', hu2_eq, hpc5]; simp)
        obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
          (idx := 2121) (addr := al.expBufAddr 59) (by omega) hpc6 dec_2121
          (by rw [hr6 .x28, hr5 .x28, hx28_4, show (1880 : BitVec 12) = BitVec.ofNat 12 1880 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
          (hw 59 (by decide)).toRead.1 (hw 59 (by decide)).toRead.2.1 (hw 59 (by decide)).toRead.2.2 (by decide)
        have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans hm4_s))
        have hx11_7' : s7.getReg .x11 = t1 := hx11_7.trans (rdW_of_mem_eq (hm6.trans (hm5.trans hm4_s)) (al.expBufAddr 59))
        have hx7_7 : s7.getReg .x7 = u2_1 := (hr7 .x7 (by decide)).trans ((hr6 .x7).trans ((hr5 .x7).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7 (by decide)).trans hx7))))))
        have hx28_7 : s7.getReg .x28 = BitVec.ofNat 64 al.as18Base := (hr7 .x28 (by decide)).trans ((hr6 .x28).trans ((hr5 .x28).trans hx28_4))
        have hregs7 : FPRegs al.bl.lay s7 := FPRegs.of_sregs (fun r hr =>
          (hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hr6 r).trans (hr5 r))) hregs4
        have hr_1_7 := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)
        by_cases hu1_lt : u2_1.toNat < t1.toNat
        · have hacc_true : accept = true := decide_eq_true (hiff.mpr (Or.inr (Or.inr ⟨hu2_eq_nat, Or.inl hu1_lt⟩)))
          have hult1 : u2_1.ult t1 = true := by rw [BitVec.ult_eq_decide]; exact decide_eq_true hu1_lt
          obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_bltu_ex (regions := regions) (s := s7)
            (idx := 2122) (target := 2126) (by omega) hpc7 dec_2122
            (by dsimp only [execInstrBr]; rw [hx7_7, hx11_7', hult1, hpc7]; simp [pc_branch_fwd (idx := 2122) (off := 16) (target := 2126) (by decide) (by omega)])
          obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := haccept_run s8 hpc8 (hm8.trans hm7_s)
            (FPRegs.of_sregs (fun r _ => hr8 r) hregs7) ((hr8 .x28).trans hx28_7)
          refine ⟨sf, ((hr_1_7.thenDo (GuardedRunsLe.of_exact r8)).thenDo rf).mono (by omega) (by omega),
            hpcf, hregsf, (MemExcept.of_mem_eq (hm8.trans hm7_s) _).trans hmemf, hif, ?_⟩
          cases acc <;> simpa only [acc', hacc_true, ↓reduceIte] using haccf
        · have hult1 : u2_1.ult t1 = false := by rw [BitVec.ult_eq_decide]; exact decide_eq_false hu1_lt
          obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_bltu_ex (regions := regions) (s := s7)
            (idx := 2122) (target := 2123) (by omega) hpc7 dec_2122
            (by dsimp only [execInstrBr]; rw [hx7_7, hx11_7', hult1, hpc7]; simp)
          by_cases hu1_ne : u2_1 ≠ t1
          · have hacc_false : accept = false := decide_eq_false (fun h => by
              rcases hiff.mp h with h3 | h2 | ⟨_, h1 | ⟨h1eq, _⟩⟩
              · exact ht3 h3
              · exact hu2_lt h2
              · exact hu1_lt h1
              · exact hu1_ne (BitVec.eq_of_toNat_eq h1eq))
            have hne_bv : (u2_1 != t1) = true := by rw [bne, beq_false_of_ne hu1_ne]; rfl
            obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bne_ex (regions := regions) (s := s8)
              (idx := 2123) (target := 2132) (by omega) hpc8 dec_2123
              (by dsimp only [execInstrBr]; rw [hr8 .x7, hr8 .x11, hx7_7, hx11_7', hne_bv, hpc8]; simp [pc_branch_fwd (idx := 2123) (off := 36) (target := 2132) (by decide) (by omega)])
            have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans hm7_s)
            obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := hnext s9 acc hpc9
              (FPRegs.of_sregs (fun r _ => (hr9 r).trans (hr8 r)) hregs7)
              ((hr9 .x28).trans ((hr8 .x28).trans hx28_7))
              (by rw [rdW_of_mem_eq hm9_s]; exact hi_w)
              (by cases acc <;> simp only [S1dAccState, rdW_of_mem_eq hm9_s] at hacc ⊢ <;> exact hacc)
            refine ⟨sf, (((hr_1_7.thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo rf).mono (by omega) (by omega),
              hpcf, hregsf, (MemExcept.of_mem_eq hm9_s _).trans hmemf, hif, ?_⟩
            cases acc <;> simpa only [acc', hacc_false, Bool.false_eq_true, ↓reduceIte] using haccf
          · -- u2_1 = t1: fall through 2123 to 2124..2125
            have hu1_eq : u2_1 = t1 := Classical.not_not.mp hu1_ne
            have hu1_eq_nat : u2_1.toNat = t1.toNat := congrArg BitVec.toNat hu1_eq
            obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bne_ex (regions := regions) (s := s8)
              (idx := 2123) (target := 2124) (by omega) hpc8 dec_2123
              (by dsimp only [execInstrBr]; rw [hr8 .x7, hr8 .x11, hx7_7, hx11_7', hu1_eq, hpc8]; simp)
            obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
              (idx := 2124) (addr := al.expBufAddr 58) (by omega) hpc9 dec_2124
              (by rw [hr9 .x28, hr8 .x28, hx28_7, show (1872 : BitVec 12) = BitVec.ofNat 12 1872 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
              (hw 58 (by decide)).toRead.1 (hw 58 (by decide)).toRead.2.1 (hw 58 (by decide)).toRead.2.2 (by decide)
            have hm10_s : s10.mem = s.mem := hm10.trans (hm9.trans (hm8.trans hm7_s))
            have hx10_10' : s10.getReg .x10 = t0 := hx10_10.trans (rdW_of_mem_eq (hm9.trans (hm8.trans hm7_s)) (al.expBufAddr 58))
            have hx29_10 : s10.getReg .x29 = u2_0 := (hr10 .x29 (by decide)).trans ((hr9 .x29).trans ((hr8 .x29).trans ((hr7 .x29 (by decide)).trans ((hr6 .x29).trans ((hr5 .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans hx29_1'))))))))
            have hx28_10 : s10.getReg .x28 = BitVec.ofNat 64 al.as18Base := (hr10 .x28 (by decide)).trans ((hr9 .x28).trans ((hr8 .x28).trans hx28_7))
            have hregs10 : FPRegs al.bl.lay s10 := FPRegs.of_sregs (fun r hr =>
              (hr10 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hr9 r).trans (hr8 r))) hregs7
            have hr_1_10 := (((hr_1_7.thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10))
            by_cases hu0_lt : u2_0.toNat < t0.toNat
            · have hacc_true : accept = true := decide_eq_true (hiff.mpr (Or.inr (Or.inr ⟨hu2_eq_nat, Or.inr ⟨hu1_eq_nat, hu0_lt⟩⟩)))
              have hult0 : u2_0.ult t0 = true := by rw [BitVec.ult_eq_decide]; exact decide_eq_true hu0_lt
              obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_bgeu_ex (regions := regions) (s := s10)
                (idx := 2125) (target := 2126) (by omega) hpc10 dec_2125
                (by dsimp only [execInstrBr]; rw [hx29_10, hx10_10', hult0, hpc10]; simp)
              obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := haccept_run s11 hpc11 (hm11.trans hm10_s)
                (FPRegs.of_sregs (fun r _ => hr11 r) hregs10) ((hr11 .x28).trans hx28_10)
              refine ⟨sf, ((hr_1_10.thenDo (GuardedRunsLe.of_exact r11)).thenDo rf).mono (by omega) (by omega),
                hpcf, hregsf, (MemExcept.of_mem_eq (hm11.trans hm10_s) _).trans hmemf, hif, ?_⟩
              cases acc <;> simpa only [acc', hacc_true, ↓reduceIte] using haccf
            · have hacc_false : accept = false := decide_eq_false (fun h => by
                rcases hiff.mp h with h3 | h2 | ⟨_, h1 | ⟨_, h0⟩⟩
                · exact ht3 h3
                · exact hu2_lt h2
                · exact hu1_lt h1
                · exact hu0_lt h0)
              have hult0 : u2_0.ult t0 = false := by rw [BitVec.ult_eq_decide]; exact decide_eq_false hu0_lt
              obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_bgeu_ex (regions := regions) (s := s10)
                (idx := 2125) (target := 2132) (by omega) hpc10 dec_2125
                (by dsimp only [execInstrBr]; rw [hx29_10, hx10_10', hult0, hpc10]; simp [pc_branch_fwd (idx := 2125) (off := 28) (target := 2132) (by decide) (by omega)])
              have hm11_s : s11.mem = s.mem := hm11.trans hm10_s
              obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := hnext s11 acc hpc11
                (FPRegs.of_sregs (fun r _ => hr11 r) hregs10)
                ((hr11 .x28).trans hx28_10)
                (by rw [rdW_of_mem_eq hm11_s]; exact hi_w)
                (by cases acc <;> simp only [S1dAccState, rdW_of_mem_eq hm11_s] at hacc ⊢ <;> exact hacc)
              refine ⟨sf, ((hr_1_10.thenDo (GuardedRunsLe.of_exact r11)).thenDo rf).mono (by omega) (by omega),
                hpcf, hregsf, (MemExcept.of_mem_eq hm11_s _).trans hmemf, hif, ?_⟩
              cases acc <;> simpa only [acc', hacc_false, Bool.false_eq_true, ↓reduceIte] using haccf

-- =====================================================================
-- 4. Single Trial & `R`-Trial Loop (`RandSpec` = `rv64Loop1D`)
-- =====================================================================

private theorem map_ite_opt {α : Type} (c : ProbComp α) (P : α → Prop) [∀ x, Decidable (P x)] (k : Nat) :
    ((fun x => if P x then some k else none) <$> c) =
    (do let x ← c; if P x then pure (some k) else pure none) := by
  rw [map_eq_bind_pure_comp]; congr 1; funext x; dsimp only [Function.comp_apply]; split_ifs <;> rfl

private theorem acc_or_decide_eq (acc : Option Nat) (p : Prop) [Decidable p] (k : Nat) :
    acc.or (if p then some k else none) =
      match acc with | some k0 => some k0 | none => if decide p then some k else none := by
  cases acc with
  | some k0 => rfl
  | none => by_cases hp : p <;> simp [hp, Option.or]

private theorem ite_some_eq_some {p : Prop} [Decidable p] {k kv : Nat}
    (h : (if p then some k else none) = some kv) : kv = k := by
  split_ifs at h; injection h with h; exact h.symm

private theorem s1d_trial_rand {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State}
    {B R i f pi_over_sig2 : Nat} {acc : Option Nat}
    (hk1 : 1 ≤ k) (hB1 : 1 ≤ B) (hB30 : B ≤ 30)
    (hiR : i < R) (hR64 : R < 2 ^ 64) (hf : f < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2049))
    (hregs : FPRegs al.bl.lay s)
    (hmask : rdW s (al.expBufAddr 37) = BitVec.ofNat 64 (2 ^ B - 1))
    (hhalf : rdW s (al.expBufAddr 38) = BitVec.ofNat 64 (2 ^ (B - 1)))
    (hR_w : rdW s (al.expBufAddr 39) = BitVec.ofNat 64 R)
    (hi_w : rdW s (al.expBufAddr 40) = BitVec.ofNat 64 i)
    (hacc : S1dAccState al s acc)
    (hf_w : rdW s (al.expBufAddr 31) = BitVec.ofNat 64 f)
    (hpi : getU s (al.expBufAddr 32) 4 = pi_over_sig2) :
    RandSpec regions s cyS1dTrial cyS1dTrial
      (rv64Trial1D B (s1dThresh B f pi_over_sig2))
      (fun res sf =>
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2049) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (S1dTrialMod al) ∧
        rdW sf (al.expBufAddr 40) = BitVec.ofNat 64 (i + 1) ∧
        S1dAccState al sf (acc.or res) ∧
        (∀ kv, res = some kv → kv < 2 ^ B)) := by
  have hlt64 := al.has18_lt
  have hsb_lt := as18_sb_le_base al
  have hw := fun (j : Nat) (hj : j < 62) =>
    show WordOk regions (al.expBufAddr j) true by
      have h := (al.expBuf_ok (off := 0) (n := 62) (by omega)).word hj
      simpa only [AS18Layout.expBufAddr, Nat.mul_zero, Nat.add_zero] using h
  -- 2049..2053: as18_get_base; load i, R; bgeu (not taken); x5 = 2
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2049) (by omega) hpc dec_2049
    (pc_jal_bwd (idx := 2049) (off := 2096656) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_as18_get_base hr1 hregs
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 2050) (addr := al.expBufAddr 40) (by omega) hpc1 dec_2050
    (by rw [hx28_1, show (1728 : BitVec 12) = BitVec.ofNat 12 1728 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 40 (by decide)).toRead.1 (hw 40 (by decide)).toRead.2.1 (hw 40 (by decide)).toRead.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 2051) (addr := al.expBufAddr 39) (by omega) hpc2 dec_2051
    (by rw [hr2 .x28 (by decide), hx28_1, show (1720 : BitVec 12) = BitVec.ofNat 12 1720 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 39 (by decide)).toRead.1 (hw 39 (by decide)).toRead.2.1 (hw 39 (by decide)).toRead.2.2 (by decide)
  have hult : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 R) = true := by
    rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hR64]
    exact decide_eq_true hiR
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bgeu_ex (regions := regions) (s := s3)
    (idx := 2052) (target := 2053) (by omega) hpc3 dec_2052
    (by dsimp only [execInstrBr]
        rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, hi_w, hx6_3, rdW_of_mem_eq (hm2.trans hm1), hR_w, hult, hpc3]; simp)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_li_nat_ex (regions := regions) (s := s4)
    (idx := 2053) (rd := .x5) (rd_nat := 2) (by omega) hpc4 dec_2053 (by decide) (by decide) (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr5 .x28 (by decide)).trans ((hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)))
  have hregs5 : FPRegs al.bl.lay s5 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr5 r hnr.1).trans ((hr4 r).trans ((hr3 r hnr.2).trans (hr2 r hnr.1)))) hregs1
  have hr_pre : GuardedRunsLe regions s s5 17 17 :=
    ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega)
  -- 2054: RAND64 -> u1, then s1d_mid_det (2055..2107)
  have h1 : RandSpec regions s5 (1 + cyS1dMid) (1 + cyS1dMid) ($ᵗ BitVec 64)
      (fun u1 sm =>
        sm.pc = BitVec.ofNat 64 (4096 + 4 * 2108) ∧
        FPRegs al.bl.lay sm ∧
        sm.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
        sm.getReg .x5 = 2 ∧
        MemExcept s sm (S1dMidMod al) ∧
        rdW sm (al.expBufAddr 43) = BitVec.ofNat 64 (u1.toNat % 2 ^ B) ∧
        (rdW sm (al.expBufAddr 58)).toNat + 2 ^ 64 * ((rdW sm (al.expBufAddr 59)).toNat +
          2 ^ 64 * ((rdW sm (al.expBufAddr 60)).toNat + 2 ^ 64 * (rdW sm (al.expBufAddr 61)).toNat)) =
            s1dThresh B f pi_over_sig2 (u1.toNat % 2 ^ B)) := by
    refine (rand64_toRandSpec (regions := regions) (s := s5) (idx := 2054) (by omega) hpc5 dec_2054 hx5_5).thenDet fun u1 s6 hs6 => ?_
    subst hs6
    have hm6_s : ((s5.setReg .x10 u1).setPC (BitVec.ofNat 64 (4096 + 4 * 2055))).mem = s.mem := hm5_s
    obtain ⟨sm, rm, hpcm, hregsm, hx28m, hx5m, hmemm, hkm, hthm⟩ := s1d_mid_det al
      (s := (s5.setReg .x10 u1).setPC (BitVec.ofNat 64 (4096 + 4 * 2055))) (pi_over_sig2 := pi_over_sig2)
      hk1 hB1 hB30 hf rfl
      (FPRegs.of_sregs (fun r hr => by rw [getReg_setPC, getReg_setReg_other (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]) hregs5)
      (by rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hx28_5)
      (by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)])
      (by rw [rdW_of_mem_eq hm6_s]; exact hmask)
      (by rw [rdW_of_mem_eq hm6_s]; exact hhalf)
      (by rw [rdW_of_mem_eq hm6_s]; exact hf_w)
      (by rw [getU_of_mem_eq hm6_s]; exact hpi)
    exact ⟨sm, rm, hpcm, hregsm, hx28m, hx5m, (MemExcept.of_mem_eq hm6_s _).trans hmemm, hkm, hthm⟩
  -- 2108..2114: draw u2_2, u2_1, u2_0, then s1d_post_det (2115..2135)
  have h2 : ∀ (u1 : BitVec 64) (sm : State),
      (sm.pc = BitVec.ofNat 64 (4096 + 4 * 2108) ∧
       FPRegs al.bl.lay sm ∧
       sm.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
       sm.getReg .x5 = 2 ∧
       MemExcept s sm (S1dMidMod al) ∧
       rdW sm (al.expBufAddr 43) = BitVec.ofNat 64 (u1.toNat % 2 ^ B) ∧
       (rdW sm (al.expBufAddr 58)).toNat + 2 ^ 64 * ((rdW sm (al.expBufAddr 59)).toNat +
         2 ^ 64 * ((rdW sm (al.expBufAddr 60)).toNat + 2 ^ 64 * (rdW sm (al.expBufAddr 61)).toNat)) =
           s1dThresh B f pi_over_sig2 (u1.toNat % 2 ^ B)) →
      RandSpec regions sm (7 + 25) (7 + 25)
        (do
          let u2_2 ← $ᵗ BitVec 64
          let u2_1 ← $ᵗ BitVec 64
          let u2_0 ← $ᵗ BitVec 64
          let k := u1.toNat % 2 ^ B
          let u2 := u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat
          if u2 < s1dThresh B f pi_over_sig2 k then return some k else return none)
        (fun res sf =>
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 2049) ∧
          FPRegs al.bl.lay sf ∧
          MemExcept s sf (S1dTrialMod al) ∧
          rdW sf (al.expBufAddr 40) = BitVec.ofNat 64 (i + 1) ∧
          S1dAccState al sf (acc.or res) ∧
          (∀ kv, res = some kv → kv < 2 ^ B)) := by
    intro u1 sm ⟨hpcm, hregsm, hx28m, hx5m, hmemm, hkm, hthm⟩
    -- 2108 (ECALL) + 2109 (ADDI x6, x10, 0) + 2110 (ADDI x5, x0, 2)
    have hdraw2 : RandSpec regions sm (1 + 2) (1 + 2) ($ᵗ BitVec 64)
        (fun u2_2 sa =>
          sa.pc = BitVec.ofNat 64 (4096 + 4 * 2111) ∧ sa.mem = sm.mem ∧
          FPRegs al.bl.lay sa ∧ sa.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
          sa.getReg .x6 = u2_2 ∧ sa.getReg .x5 = 2) := by
      refine (rand64_toRandSpec (regions := regions) (s := sm) (idx := 2108) (by omega) hpcm dec_2108 hx5m).thenDet fun u2_2 sA hsA => ?_
      subst hsA
      obtain ⟨sA1, rA1, hpcA1, hmA1, hx6_A1, hrA1⟩ := step_addi_bv_s1d (regions := regions)
        (s := (sm.setReg .x10 u2_2).setPC (BitVec.ofNat 64 (4096 + 4 * 2109))) (idx := 2109)
        (rd := .x6) (rs1 := .x10) (imm := 0) (v1 := u2_2) (by omega) rfl dec_2109 (by decide)
        (by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)])
      obtain ⟨sA2, rA2, hpcA2, hmA2, hx5_A2, hrA2⟩ := step_li_nat_ex (regions := regions) (s := sA1)
        (idx := 2110) (rd := .x5) (rd_nat := 2) (by omega) hpcA1 dec_2110 (by decide) (by decide) (by decide)
      refine ⟨sA2, (GuardedRunsLe.of_exact rA1).thenDo (GuardedRunsLe.of_exact rA2),
        hpcA2, hmA2.trans hmA1,
        FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hrA2 r hnr.1).trans ((hrA1 r hnr.2.1).trans (by rw [getReg_setPC, getReg_setReg_other hnr.2.2]))) hregsm,
        (hrA2 .x28 (by decide)).trans ((hrA1 .x28 (by decide)).trans (by rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hx28m)),
        by rw [hrA2 .x6 (by decide), hx6_A1, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero],
        hx5_A2⟩
    -- 2111 (ECALL) + 2112 (ADDI x7, x10, 0) + 2113 (ADDI x5, x0, 2)
    have hdraw1 : ∀ u2_2 sa,
        (sa.pc = BitVec.ofNat 64 (4096 + 4 * 2111) ∧ sa.mem = sm.mem ∧
         FPRegs al.bl.lay sa ∧ sa.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
         sa.getReg .x6 = u2_2 ∧ sa.getReg .x5 = 2) →
        RandSpec regions sa (1 + 2) (1 + 2) ($ᵗ BitVec 64)
          (fun u2_1 sb =>
            sb.pc = BitVec.ofNat 64 (4096 + 4 * 2114) ∧ sb.mem = sm.mem ∧
            FPRegs al.bl.lay sb ∧ sb.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
            sb.getReg .x6 = u2_2 ∧ sb.getReg .x7 = u2_1 ∧ sb.getReg .x5 = 2) := by
      intro u2_2 sa ⟨hpca, hma, hregsa, hx28a, hx6a, hx5a⟩
      refine (rand64_toRandSpec (regions := regions) (s := sa) (idx := 2111) (by omega) hpca dec_2111 hx5a).thenDet fun u2_1 sB hsB => ?_
      subst hsB
      obtain ⟨sB1, rB1, hpcB1, hmB1, hx7_B1, hrB1⟩ := step_addi_bv_s1d (regions := regions)
        (s := (sa.setReg .x10 u2_1).setPC (BitVec.ofNat 64 (4096 + 4 * 2112))) (idx := 2112)
        (rd := .x7) (rs1 := .x10) (imm := 0) (v1 := u2_1) (by omega) rfl dec_2112 (by decide)
        (by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)])
      obtain ⟨sB2, rB2, hpcB2, hmB2, hx5_B2, hrB2⟩ := step_li_nat_ex (regions := regions) (s := sB1)
        (idx := 2113) (rd := .x5) (rd_nat := 2) (by omega) hpcB1 dec_2113 (by decide) (by decide) (by decide)
      refine ⟨sB2, (GuardedRunsLe.of_exact rB1).thenDo (GuardedRunsLe.of_exact rB2),
        hpcB2, hmB2.trans (hmB1.trans hma),
        FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hrB2 r hnr.1).trans ((hrB1 r hnr.2.1).trans (by rw [getReg_setPC, getReg_setReg_other hnr.2.2]))) hregsa,
        (hrB2 .x28 (by decide)).trans ((hrB1 .x28 (by decide)).trans (by rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hx28a)),
        (hrB2 .x6 (by decide)).trans ((hrB1 .x6 (by decide)).trans (by rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hx6a)),
        by rw [hrB2 .x7 (by decide), hx7_B1, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero],
        hx5_B2⟩
    -- 2114 (ECALL) + s1d_post_det (2115..2135)
    have hdraw0 : ∀ u2_2 u2_1 sb,
        (sb.pc = BitVec.ofNat 64 (4096 + 4 * 2114) ∧ sb.mem = sm.mem ∧
         FPRegs al.bl.lay sb ∧ sb.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
         sb.getReg .x6 = u2_2 ∧ sb.getReg .x7 = u2_1 ∧ sb.getReg .x5 = 2) →
        RandSpec regions sb (1 + 25) (1 + 25)
          (do
            let u2_0 ← $ᵗ BitVec 64
            let k := u1.toNat % 2 ^ B
            let u2 := u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat
            if u2 < s1dThresh B f pi_over_sig2 k then return some k else return none)
          (fun res sf =>
            sf.pc = BitVec.ofNat 64 (4096 + 4 * 2049) ∧
            FPRegs al.bl.lay sf ∧
            MemExcept s sf (S1dTrialMod al) ∧
            rdW sf (al.expBufAddr 40) = BitVec.ofNat 64 (i + 1) ∧
            S1dAccState al sf (acc.or res) ∧
            (∀ kv, res = some kv → kv < 2 ^ B)) := by
      intro u2_2 u2_1 sb ⟨hpcb, hmb, hregsb, hx28b, hx6b, hx7b, hx5b⟩
      have hrand0 := (rand64_toRandSpec (regions := regions) (s := sb) (idx := 2114) (by omega) hpcb dec_2114 hx5b).thenDet
        (S2 := 25) (C2 := 25)
        (Post2 := fun u2_0 sf =>
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 2049) ∧
          FPRegs al.bl.lay sf ∧
          MemExcept s sf (S1dTrialMod al) ∧
          rdW sf (al.expBufAddr 40) = BitVec.ofNat 64 (i + 1) ∧
          S1dAccState al sf (match acc with
            | some k0 => some k0
            | none => if decide (u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < s1dThresh B f pi_over_sig2 (u1.toNat % 2 ^ B))
              then some (u1.toNat % 2 ^ B) else none)) fun u2_0 sC hsC => by
        subst hsC
        have hmC_m : ((sb.setReg .x10 u2_0).setPC (BitVec.ofNat 64 (4096 + 4 * 2115))).mem = sm.mem := hmb
        have hi_m : rdW sm (al.expBufAddr 40) = BitVec.ofNat 64 i := by
          rw [hmemm _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega), hi_w]
        have hacc_m : S1dAccState al sm acc := by
          cases acc with
          | none =>
            show rdW sm (al.expBufAddr 41) = 0#64
            rw [hmemm _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
              (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega)]; exact hacc
          | some k0 =>
            refine ⟨?_, ?_⟩
            · rw [hmemm _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
                (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega)]; exact hacc.1
            · rw [hmemm _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
                (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega)]; exact hacc.2
        obtain ⟨sf, rf, hpcf, hregsf, hmemf, hif, haccf⟩ := s1d_post_det al
          (s := (sb.setReg .x10 u2_0).setPC (BitVec.ofNat 64 (4096 + 4 * 2115)))
          (i := i) (u2_2 := u2_2) (u2_1 := u2_1) (u2_0 := u2_0) (acc := acc) (by omega) (s1dThresh_le B f pi_over_sig2 (u1.toNat % 2 ^ B))
          rfl
          (FPRegs.of_sregs (fun r hr => by rw [getReg_setPC, getReg_setReg_other (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]) hregsb)
          (by rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hx28b)
          (by rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hx6b)
          (by rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hx7b)
          (by rw [getReg_setPC, getReg_setReg_eq_ne (by decide)])
          (by rw [rdW_of_mem_eq hmC_m]; exact hi_m)
          (by cases acc with
            | none => unfold S1dAccState at hacc_m ⊢; rw [rdW_of_mem_eq hmC_m]; exact hacc_m
            | some k0 => unfold S1dAccState at hacc_m ⊢; exact ⟨by rw [rdW_of_mem_eq hmC_m]; exact hacc_m.1, by rw [rdW_of_mem_eq hmC_m]; exact hacc_m.2⟩)
          (by rw [rdW_of_mem_eq hmC_m]; exact hkm)
          (by simp only [rdW_of_mem_eq hmC_m]; exact hthm)
        have hmem_sf : MemExcept s sf (S1dTrialMod al) :=
          ((hmemm.mono (s1dMidMod_subset_trial al)).trans (MemExcept.of_mem_eq hmC_m _)).trans
            (hmemf.mono fun a ha => Or.inr (Or.inl (by unfold InRange AS18Layout.expBufAddr at ha ⊢; omega)))
        exact ⟨sf, rf, hpcf, hregsf, hmem_sf, hif, haccf⟩
      have hmapped := hrand0.map (fun u2_0 : BitVec 64 =>
        if u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < s1dThresh B f pi_over_sig2 (u1.toNat % 2 ^ B)
        then some (u1.toNat % 2 ^ B) else none)
      rw [map_ite_opt ($ᵗ BitVec 64)
        (fun u2_0 : BitVec 64 => u2_2.toNat * 2 ^ 128 + u2_1.toNat * 2 ^ 64 + u2_0.toNat < s1dThresh B f pi_over_sig2 (u1.toNat % 2 ^ B))
        (u1.toNat % 2 ^ B)] at hmapped
      exact hmapped.weaken le_rfl le_rfl (fun res sf ⟨u2_0, hres, hpcf, hregsf, hmem_sf, hif, haccf⟩ =>
        ⟨hpcf, hregsf, hmem_sf, hif,
          by rw [← hres, acc_or_decide_eq]; exact haccf,
          fun kv hkv => by rw [ite_some_eq_some (hres.trans hkv)]; exact Nat.mod_lt _ (Nat.two_pow_pos B)⟩)
    have hcomp2 := hdraw2.bind fun u2_2 sa hsa => (hdraw1 u2_2 sa hsa).bind fun u2_1 sb hsb => hdraw0 u2_2 u2_1 sb hsb
    exact hcomp2.weaken (by omega) (by omega) (fun res sf ⟨_, _, h⟩ => h)
  have hfull := hr_pre.thenRand (h1.bind h2)
  exact hfull.weaken (by unfold cyS1dTrial; omega) (by unfold cyS1dTrial; omega) (fun res sf ⟨_, h⟩ => h)

private theorem s1d_loop_rand {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {B R f pi_over_sig2 : Nat}
    (hk1 : 1 ≤ k) (hB1 : 1 ≤ B) (hB30 : B ≤ 30)
    (hR64 : R < 2 ^ 64) (hf : f < 2 ^ 64) :
    ∀ (rem i : Nat) (s : State) (acc : Option Nat),
      i + rem = R →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2049) →
      FPRegs al.bl.lay s →
      rdW s (al.expBufAddr 37) = BitVec.ofNat 64 (2 ^ B - 1) →
      rdW s (al.expBufAddr 38) = BitVec.ofNat 64 (2 ^ (B - 1)) →
      rdW s (al.expBufAddr 39) = BitVec.ofNat 64 R →
      rdW s (al.expBufAddr 40) = BitVec.ofNat 64 i →
      S1dAccState al s acc →
      (∀ kv, acc = some kv → kv < 2 ^ B) →
      rdW s (al.expBufAddr 31) = BitVec.ofNat 64 f →
      getU s (al.expBufAddr 32) 4 = pi_over_sig2 →
      RandSpec regions s (rem * cyS1dTrial) (rem * cyS1dTrial)
        (rv64Loop1D B (s1dThresh B f pi_over_sig2) rem acc)
        (fun res sf =>
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 2049) ∧
          FPRegs al.bl.lay sf ∧
          MemExcept s sf (S1dTrialMod al) ∧
          rdW sf (al.expBufAddr 40) = BitVec.ofNat 64 R ∧
          S1dAccState al sf res ∧
          (∀ kv, res = some kv → kv < 2 ^ B)) := by
  have hlt64 := al.has18_lt
  have hsb_lt := as18_sb_le_base al
  intro rem
  induction rem with
  | zero =>
    intro i s acc hiR hpc hregs _ _ _ hi_w hacc hacc_lt _ _
    have hi_eq : i = R := by omega
    subst hi_eq
    have h0 : GuardedRunsLe regions s s 0 0 := ⟨0, 0, le_rfl, le_rfl, fun _ => by simp⟩
    exact (h0.toRandSpec.map (fun _ => acc)).weaken (by simp) (by simp) (fun res sf ⟨_, hres, hst⟩ => by
      subst hres; subst hst
      exact ⟨hpc, hregs, fun _ _ _ => rfl, hi_w, hacc, hacc_lt⟩)
  | succ rem ih =>
    intro i s acc hiR hpc hregs hmask hhalf hR_w hi_w hacc hacc_lt hf_w hpi
    have hstep := s1d_trial_rand al hk1 hB1 hB30 (by omega) hR64 hf hpc hregs hmask hhalf hR_w hi_w hacc hf_w hpi
    have hbind := hstep.bind (Post2 := fun _ res sf =>
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2049) ∧
      FPRegs al.bl.lay sf ∧
      MemExcept s sf (S1dTrialMod al) ∧
      rdW sf (al.expBufAddr 40) = BitVec.ofNat 64 R ∧
      S1dAccState al sf res ∧
      (∀ kv, res = some kv → kv < 2 ^ B)) fun res s1 ⟨hpc1, hregs1, hmem1, hi1, hacc1, hres_lt⟩ => by
      have hacc1_lt : ∀ kv, acc.or res = some kv → kv < 2 ^ B := fun kv hkv => by
        cases acc with
        | some k0 => exact hacc_lt kv hkv
        | none => exact hres_lt kv hkv
      have hih := ih (i + 1) s1 (acc.or res) (by omega) hpc1 hregs1
        (by rw [hmem1 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
              (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega)]; exact hmask)
        (by rw [hmem1 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
              (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega)]; exact hhalf)
        (by rw [hmem1 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
              (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega)]; exact hR_w)
        hi1 hacc1 hacc1_lt
        (by rw [hmem1 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
              (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega)]; exact hf_w)
        (by rw [getU_of_rdW_eq fun j hj =>
              hmem1 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
                (by rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega)]; exact hpi)
      exact hih.weaken le_rfl le_rfl (fun r sf ⟨hpcf, hregsf, hmemf, hif, haccf, hrf_lt⟩ => ⟨hpcf, hregsf, hmem1.trans hmemf, hif, haccf, hrf_lt⟩)
    have hcomp_eq : (do let res ← rv64Trial1D B (s1dThresh B f pi_over_sig2); rv64Loop1D B (s1dThresh B f pi_over_sig2) rem (acc.or res)) =
        rv64Loop1D B (s1dThresh B f pi_over_sig2) (rem + 1) acc := by
      conv_rhs => unfold rv64Loop1D
      congr 1; funext res; cases acc <;> rfl
    rw [hcomp_eq] at hbind
    exact hbind.weaken (by rw [Nat.succ_mul, Nat.add_comm]) (by rw [Nat.succ_mul, Nat.add_comm]) (fun _ _ ⟨_, h⟩ => h)

/-- **Certified RV64IM `as18_sample_1d` (`2036..2144`)**:
Exact `RandSpec` equivalence to `rv64Sample1D B R c0.toInt (2^(B-1)) (s1dThresh B f pi_over_sig2)`,
returning `x10 = BitVec.ofInt 64 z` (when `|c0.toInt| ≤ 2^40`, no 64-bit overflow!), preserving
`FPRegs`, modifying ONLY `S1dMod al` (`expBuf[0..61] ∪ sb[0..31]`), and bounded by `cyS1d R` cycles
on ALL execution paths! -/
theorem run_as18_sample_1d {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State}
    {B R f pi_over_sig2 ret : Nat} {c0 : BitVec 64}
    (hk1 : 1 ≤ k) (hB1 : 1 ≤ B) (hB30 : B ≤ 30)
    (hR64 : R < 2 ^ 64) (hf : f < 2 ^ 64)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_as18_sample_1d))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs al.bl.lay s)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 B)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 R)
    (hc0_w : rdW s (al.expBufAddr 30) = c0)
    (hf_w : rdW s (al.expBufAddr 31) = BitVec.ofNat 64 f)
    (hpi : getU s (al.expBufAddr 32) 4 = pi_over_sig2) :
    RandSpec regions s (cyS1d R) (cyS1d R)
      (rv64Sample1D B R c0.toInt (2 ^ (B - 1)) (s1dThresh B f pi_over_sig2))
      (fun z sf =>
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (S1dMod al) ∧
        sf.getReg .x10 = BitVec.ofInt 64 z ∧
        |z - c0.toInt| ≤ (2 : Int) ^ (B - 1)) := by
  have hlt64 := al.has18_lt
  have hsb_lt := as18_sb_le_base al
  have hw := fun (j : Nat) (hj : j < 62) =>
    show WordOk regions (al.expBufAddr j) true by
      have h := (al.expBuf_ok (off := 0) (n := 62) (by omega)).word hj
      simpa only [AS18Layout.expBufAddr, Nat.mul_zero, Nat.add_zero] using h
  -- 2036..2048: setup ra, mask = 2^B - 1, half = 2^(B-1), R, i=0, acc=0, best_k=0
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2036) (by omega) hpc dec_2036
    (pc_jal_bwd (idx := 2036) (off := 2096708) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_as18_get_base hr1 hregs
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2037) (addr := al.expBufAddr 36) (by omega) hpc1 dec_2037
    (by rw [hx28_1, show (1696 : BitVec 12) = BitVec.ofNat 12 1696 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 36 (by decide)).1 (hw 36 (by decide)).2.1 (hw 36 (by decide)).2.2
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := s2)
    (idx := 2038) (rd := .x5) (rd_nat := 1) (by omega) hpc2 dec_2038 (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_sll_bv_ex (regions := regions) (s := s3)
    (idx := 2039) (rd := .x6) (rs1 := .x5) (rs2 := .x10) (v1 := 1#64) (v2 := BitVec.ofNat 64 B)
    (by omega) hpc3 dec_2039 (by decide) hx5_3
    ((hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((hr1 .x10 (by decide) (by decide) (by decide)).trans hx10)))
  have h2B_eq : (1#64 <<< ((BitVec.ofNat 64 B).toNat % 64)) = BitVec.ofNat 64 (2 ^ B) := by
    apply BitVec.eq_of_toNat_eq
    have hB64 : B < 64 := by omega
    have hB_mod : (BitVec.ofNat 64 B).toNat % 64 = B := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : B < 2 ^ 64), Nat.mod_eq_of_lt hB64]
    have hpow : 2 ^ B < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hB64
    rw [hB_mod, BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, one_mul,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_addi_bv_s1d (regions := regions) (s := s4)
    (idx := 2040) (rd := .x6) (rs1 := .x6) (imm := 4095) (v1 := BitVec.ofNat 64 (2 ^ B))
    (by omega) hpc4 dec_2040 (by decide) (hx6_4.trans h2B_eq)
  have hmask_eq : BitVec.ofNat 64 (2 ^ B) + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (2 ^ B - 1) := by
    have hse : signExtend12 (4095 : BitVec 12) = -1#64 := by decide
    rw [hse]
    apply BitVec.eq_of_toNat_eq
    have hpow : 2 ^ B < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have hsub : BitVec.ofNat 64 (2 ^ B) + -1#64 = BitVec.ofNat 64 (2 ^ B) - 1#64 := by bv_omega
    rw [hsub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (by omega : 2 ^ B - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    omega
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28).trans hx28_1)))
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5)
    (idx := 2041) (addr := al.expBufAddr 37) (by omega) hpc5 dec_2041
    (by rw [hx28_5, show (1704 : BitVec 12) = BitVec.ofNat 12 1704 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 37 (by decide)).1 (hw 37 (by decide)).2.1 (hw 37 (by decide)).2.2
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_addi_bv_s1d (regions := regions) (s := s6)
    (idx := 2042) (rd := .x7) (rs1 := .x10) (imm := 4095) (v1 := BitVec.ofNat 64 B)
    (by omega) hpc6 dec_2042 (by decide)
    ((hr6 .x10).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((hr1 .x10 (by decide) (by decide) (by decide)).trans hx10))))))
  have hBm1_eq : BitVec.ofNat 64 B + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (B - 1) := by
    have hse : signExtend12 (4095 : BitVec 12) = -1#64 := by decide
    rw [hse]
    apply BitVec.eq_of_toNat_eq
    have hsub : BitVec.ofNat 64 B + -1#64 = BitVec.ofNat 64 B - 1#64 := by bv_omega
    rw [hsub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : B < 2 ^ 64), Nat.mod_eq_of_lt (by omega : B - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    omega
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_sll_bv_ex (regions := regions) (s := s7)
    (idx := 2043) (rd := .x6) (rs1 := .x5) (rs2 := .x7) (v1 := 1#64) (v2 := BitVec.ofNat 64 (B - 1))
    (by omega) hpc7 dec_2043 (by decide)
    ((hr7 .x5 (by decide)).trans ((hr6 .x5).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3))))
    (hx7_7.trans hBm1_eq)
  have hhalf_eq : (1#64 <<< ((BitVec.ofNat 64 (B - 1)).toNat % 64)) = BitVec.ofNat 64 (2 ^ (B - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hB64 : B - 1 < 64 := by omega
    have hB_mod : (BitVec.ofNat 64 (B - 1)).toNat % 64 = B - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : B - 1 < 2 ^ 64), Nat.mod_eq_of_lt hB64]
    have hpow : 2 ^ (B - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hB64
    rw [hB_mod, BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, one_mul,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
  have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28).trans hx28_5))
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8)
    (idx := 2044) (addr := al.expBufAddr 38) (by omega) hpc8 dec_2044
    (by rw [hx28_8, show (1712 : BitVec 12) = BitVec.ofNat 12 1712 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 38 (by decide)).1 (hw 38 (by decide)).2.1 (hw 38 (by decide)).2.2
  obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (regions := regions) (s := s9)
    (idx := 2045) (addr := al.expBufAddr 39) (by omega) hpc9 dec_2045
    (by rw [hr9 .x28, hx28_8, show (1720 : BitVec 12) = BitVec.ofNat 12 1720 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 39 (by decide)).1 (hw 39 (by decide)).2.1 (hw 39 (by decide)).2.2
  obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (regions := regions) (s := s10)
    (idx := 2046) (addr := al.expBufAddr 40) (by omega) hpc10 dec_2046
    (by rw [hr10 .x28, hr9 .x28, hx28_8, show (1728 : BitVec 12) = BitVec.ofNat 12 1728 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 40 (by decide)).1 (hw 40 (by decide)).2.1 (hw 40 (by decide)).2.2
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11)
    (idx := 2047) (addr := al.expBufAddr 41) (by omega) hpc11 dec_2047
    (by rw [hr11 .x28, hr10 .x28, hr9 .x28, hx28_8, show (1736 : BitVec 12) = BitVec.ofNat 12 1736 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 41 (by decide)).1 (hw 41 (by decide)).2.1 (hw 41 (by decide)).2.2
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
    (idx := 2048) (addr := al.expBufAddr 42) (by omega) hpc12 dec_2048
    (by rw [hr12 .x28, hr11 .x28, hr10 .x28, hr9 .x28, hx28_8, show (1744 : BitVec 12) = BitVec.ofNat 12 1744 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw 42 (by decide)).1 (hw 42 (by decide)).2.1 (hw 42 (by decide)).2.2
  have hregs13 : FPRegs al.bl.lay s13 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans ((hr9 r).trans
      ((hr8 r hnr.2.1).trans ((hr7 r hnr.2.2).trans ((hr6 r).trans ((hr5 r hnr.2.1).trans
        ((hr4 r hnr.2.1).trans ((hr3 r hnr.1).trans (hr2 r)))))))))))) hregs1
  have hmem13_s : MemExcept s s13 (fun a => InRange a (al.expBufAddr 36) (al.expBufAddr 43)) := fun a ha hnot => by
    rw [hfr13 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
        hfr12 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
        hfr11 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
        hfr10 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
        hfr9 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
        rdW_of_mem_eq (hm8.trans hm7),
        hfr6 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
        rdW_of_mem_eq (hm5.trans (hm4.trans hm3)),
        hfr2 a ha (fun heq => hnot (by subst heq; unfold InRange AS18Layout.expBufAddr; omega)),
        rdW_of_mem_eq hm1]
  have hok_j : ∀ j < 62, al.expBufAddr j < 2 ^ 64 := fun j hj => by
    unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega
  have hra_13 : rdW s13 (al.expBufAddr 36) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr13 _ (hok_j 36 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr12 _ (hok_j 36 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr11 _ (hok_j 36 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr10 _ (hok_j 36 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr9 _ (hok_j 36 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        rdW_of_mem_eq (hm8.trans hm7),
        hfr6 _ (hok_j 36 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        rdW_of_mem_eq (hm5.trans (hm4.trans hm3)),
        hwr2, hr1 .x1 (by decide) (by decide) (by decide), hra]
  have hmask_13 : rdW s13 (al.expBufAddr 37) = BitVec.ofNat 64 (2 ^ B - 1) := by
    rw [hfr13 _ (hok_j 37 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr12 _ (hok_j 37 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr11 _ (hok_j 37 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr10 _ (hok_j 37 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr9 _ (hok_j 37 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        rdW_of_mem_eq (hm8.trans hm7), hwr6, hx6_5, hmask_eq]
  have hhalf_13 : rdW s13 (al.expBufAddr 38) = BitVec.ofNat 64 (2 ^ (B - 1)) := by
    rw [hfr13 _ (hok_j 38 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr12 _ (hok_j 38 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr11 _ (hok_j 38 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr10 _ (hok_j 38 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hwr9, hx6_8, hhalf_eq]
  have hR_13 : rdW s13 (al.expBufAddr 39) = BitVec.ofNat 64 R := by
    rw [hfr13 _ (hok_j 39 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr12 _ (hok_j 39 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr11 _ (hok_j 39 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hwr10, hr9 .x11, hr8 .x11 (by decide), hr7 .x11 (by decide), hr6 .x11, hr5 .x11 (by decide),
        hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11, hr1 .x11 (by decide) (by decide) (by decide), hx11]
  have hi_13 : rdW s13 (al.expBufAddr 40) = BitVec.ofNat 64 0 := by
    rw [hfr13 _ (hok_j 40 (by decide)) (by unfold AS18Layout.expBufAddr; omega),
        hfr12 _ (hok_j 40 (by decide)) (by unfold AS18Layout.expBufAddr; omega), hwr11]; rfl
  have hacc_13 : S1dAccState al s13 none := by
    show rdW s13 (al.expBufAddr 41) = 0#64
    rw [hfr13 _ (hok_j 41 (by decide)) (by unfold AS18Layout.expBufAddr; omega), hwr12]; rfl
  have hr_setup : GuardedRunsLe regions s s13 28 28 :=
    ((((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)
  -- Run R-trial loop
  have hpi_13 : getU s13 (al.expBufAddr 32) 4 = pi_over_sig2 := by
    have h1 : getU s13 (al.expBufAddr 32) 4 = getU s (al.expBufAddr 32) 4 :=
      getU_of_rdW_eq fun j hj =>
        hmem13_s _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
          (by unfold InRange AS18Layout.expBufAddr; omega)
    exact h1.trans hpi
  have hloop := s1d_loop_rand al (pi_over_sig2 := pi_over_sig2) hk1 hB1 hB30 hR64 hf R 0 s13 none (Nat.zero_add R) hpc13 hregs13
    hmask_13 hhalf_13 hR_13 hi_13 hacc_13 (fun _ h => by cases h)
    (by rw [hmem13_s _ (hok_j 31 (by decide)) (by unfold InRange AS18Layout.expBufAddr; omega)]; exact hf_w)
    hpi_13
  -- Exit (2049..2052 -> 2136..2144)
  have hwith_exit := (hr_setup.thenRand hloop).thenDet (S2 := 35) (C2 := 35)
    (Post2 := fun res sf =>
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs al.bl.lay sf ∧
      MemExcept s sf (S1dMod al) ∧
      sf.getReg .x10 = BitVec.ofInt 64 (match res with | some kv => c0.toInt + (kv : Int) - (2 ^ (B - 1) : Int) | none => c0.toInt) ∧
      (∀ kv, res = some kv → kv < 2 ^ B)) fun res sL ⟨hpcL, hregsL, hmemL, hiL, haccL, hres_lt⟩ => by
    have hmemL_s : MemExcept s sL (S1dMod al) :=
      (hmem13_s.mono fun a ha => Or.inl (by unfold InRange AS18Layout.expBufAddr at ha ⊢; omega)).trans
        (hmemL.mono (s1dTrialMod_subset al))
    have hnot_trial : ∀ j, 30 ≤ j → j ≤ 39 → ¬ S1dTrialMod al (al.expBufAddr j) := fun j hj1 hj2 => by
      rintro (h1 | h2 | h3) <;> unfold InRange AS18Layout.expBufAddr OFF_AS18_EXP_BUF at * <;> omega
    have hR_L : rdW sL (al.expBufAddr 39) = BitVec.ofNat 64 R :=
      (hmemL _ (hok_j 39 (by decide)) (hnot_trial 39 (by decide) (by decide))).trans hR_13
    have hc0_L : rdW sL (al.expBufAddr 30) = c0 :=
      (hmemL _ (hok_j 30 (by decide)) (hnot_trial 30 (by decide) (by decide))).trans
        ((hmem13_s _ (hok_j 30 (by decide)) (by unfold InRange AS18Layout.expBufAddr; omega)).trans hc0_w)
    have hhalf_L : rdW sL (al.expBufAddr 38) = BitVec.ofNat 64 (2 ^ (B - 1)) :=
      (hmemL _ (hok_j 38 (by decide)) (hnot_trial 38 (by decide) (by decide))).trans hhalf_13
    have hra_L : rdW sL (al.expBufAddr 36) = BitVec.ofNat 64 (4096 + 4 * ret) :=
      (hmemL _ (hok_j 36 (by decide)) (hnot_trial 36 (by decide) (by decide))).trans hra_13
    obtain ⟨se1, re1, hpce1, hme1, hx28_e1, hre1⟩ := call_as18_get_base al hk1 (idx := 2049) (by omega) hpcL dec_2049
      (pc_jal_bwd (idx := 2049) (off := 2096656) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregsL
    have hregse1 := fpRegs_of_as18_get_base hre1 hregsL
    obtain ⟨se2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_ld_ex (regions := regions) (s := se1)
      (idx := 2050) (addr := al.expBufAddr 40) (by omega) hpce1 dec_2050
      (by rw [hx28_e1, show (1728 : BitVec 12) = BitVec.ofNat 12 1728 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      (hw 40 (by decide)).toRead.1 (hw 40 (by decide)).toRead.2.1 (hw 40 (by decide)).toRead.2.2 (by decide)
    obtain ⟨se3, re3, hpce3, hme3, hx6_e3, hre3⟩ := step_ld_ex (regions := regions) (s := se2)
      (idx := 2051) (addr := al.expBufAddr 39) (by omega) hpce2 dec_2051
      (by rw [hre2 .x28 (by decide), hx28_e1, show (1720 : BitVec 12) = BitVec.ofNat 12 1720 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      (hw 39 (by decide)).toRead.1 (hw 39 (by decide)).toRead.2.1 (hw 39 (by decide)).toRead.2.2 (by decide)
    have hult_f : (BitVec.ofNat 64 R).ult (BitVec.ofNat 64 R) = false := by simp [BitVec.ult_eq_decide]
    obtain ⟨se4, re4, hpce4, hme4, hre4⟩ := step_bgeu_ex (regions := regions) (s := se3)
      (idx := 2052) (target := 2136) (by omega) hpce3 dec_2052
      (by dsimp only [execInstrBr]; rw [hre3 .x5 (by decide), hx5_e2, rdW_of_mem_eq hme1, hiL, hx6_e3, rdW_of_mem_eq (hme2.trans hme1), hR_L, hult_f, hpce3]; simp [pc_branch_fwd (idx := 2052) (off := 336) (target := 2136) (by decide) (by omega)])
    have hx28_e4 : se4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hre4 .x28).trans ((hre3 .x28 (by decide)).trans ((hre2 .x28 (by decide)).trans hx28_e1))
    have hme4_L : se4.mem = sL.mem := hme4.trans (hme3.trans (hme2.trans hme1))
    obtain ⟨se5, re5, hpce5, hme5, hx10_e5, hre5⟩ := step_ld_ex (regions := regions) (s := se4)
      (idx := 2136) (addr := al.expBufAddr 30) (by omega) hpce4 dec_2136
      (by rw [hx28_e4, show (1648 : BitVec 12) = BitVec.ofNat 12 1648 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      (hw 30 (by decide)).toRead.1 (hw 30 (by decide)).toRead.2.1 (hw 30 (by decide)).toRead.2.2 (by decide)
    obtain ⟨se6, re6, hpce6, hme6, hx5_e6, hre6⟩ := step_ld_ex (regions := regions) (s := se5)
      (idx := 2137) (addr := al.expBufAddr 41) (by omega) hpce5 dec_2137
      (by rw [hre5 .x28 (by decide), hx28_e4, show (1736 : BitVec 12) = BitVec.ofNat 12 1736 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      (hw 41 (by decide)).toRead.1 (hw 41 (by decide)).toRead.2.1 (hw 41 (by decide)).toRead.2.2 (by decide)
    have hme6_L : se6.mem = sL.mem := hme6.trans (hme5.trans hme4_L)
    have hx10_e6 : se6.getReg .x10 = c0 := by rw [hre6 .x10 (by decide), hx10_e5, rdW_of_mem_eq hme4_L, hc0_L]
    have hx28_e6 : se6.getReg .x28 = BitVec.ofNat 64 al.as18Base := (hre6 .x28 (by decide)).trans ((hre5 .x28 (by decide)).trans hx28_e4)
    have hregse6 : FPRegs al.bl.lay se6 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hre6 r hnr.1).trans ((hre5 r hnr.2.2).trans ((hre4 r).trans ((hre3 r hnr.2.1).trans (hre2 r hnr.1))))) hregse1
    have hr_e1_6 := (((((re1.thenDo (GuardedRunsLe.of_exact re2)).thenDo (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).thenDo (GuardedRunsLe.of_exact re5)).thenDo (GuardedRunsLe.of_exact re6))
    cases res with
    | none =>
      have hx5_0 : se6.getReg .x5 = 0#64 := by rw [hx5_e6, rdW_of_mem_eq (hme5.trans hme4_L)]; exact haccL
      obtain ⟨se7, re7, hpce7, hme7, hre7⟩ := step_beq_ex (regions := regions) (s := se6)
        (idx := 2138) (target := 2143) (by omega) hpce6 dec_2138
        (by dsimp only [execInstrBr]; rw [hx5_0, getReg_x0, hpce6]; simp [pc_branch_fwd (idx := 2138) (off := 20) (target := 2143) (by decide) (by omega)])
      obtain ⟨se8, re8, hpce8, hme8, hx1_e8, hre8⟩ := step_ld_ex (regions := regions) (s := se7)
        (idx := 2143) (addr := al.expBufAddr 36) (by omega) hpce7 dec_2143
        (by rw [hre7 .x28, hx28_e6, show (1696 : BitVec 12) = BitVec.ofNat 12 1696 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        (hw 36 (by decide)).toRead.1 (hw 36 (by decide)).toRead.2.1 (hw 36 (by decide)).toRead.2.2 (by decide)
      obtain ⟨se9, re9, hpce9, hme9, hre9⟩ := step_ret_ex (regions := regions) (s := se8)
        (idx := 2144) (target := ret) (by omega) hpce8 dec_2144
        (by rw [hx1_e8, rdW_of_mem_eq (hme7.trans hme6_L), hra_L]) hret
      refine ⟨se9, (((hr_e1_6.thenDo (GuardedRunsLe.of_exact re7)).thenDo (GuardedRunsLe.of_exact re8)).thenDo (GuardedRunsLe.of_exact re9)).mono (by omega) (by omega),
        hpce9,
        FPRegs.of_sregs (fun r hr => (hre9 r).trans ((hre8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hre7 r))) hregse6,
        hmemL_s.trans (MemExcept.of_mem_eq (hme9.trans (hme8.trans (hme7.trans hme6_L))) _),
        by rw [hre9 .x10, hre8 .x10 (by decide), hre7 .x10, hx10_e6, BitVec.ofInt_toInt],
        hres_lt⟩
    | some kv =>
      have hx5_1 : se6.getReg .x5 = 1#64 := by rw [hx5_e6, rdW_of_mem_eq (hme5.trans hme4_L)]; exact haccL.1
      obtain ⟨se7, re7, hpce7, hme7, hre7⟩ := step_beq_ex (regions := regions) (s := se6)
        (idx := 2138) (target := 2139) (by omega) hpce6 dec_2138
        (by dsimp only [execInstrBr]; rw [hx5_1, getReg_x0, hpce6]; simp)
      obtain ⟨se8, re8, hpce8, hme8, hx6_e8, hre8⟩ := step_ld_ex (regions := regions) (s := se7)
        (idx := 2139) (addr := al.expBufAddr 42) (by omega) hpce7 dec_2139
        (by rw [hre7 .x28, hx28_e6, show (1744 : BitVec 12) = BitVec.ofNat 12 1744 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        (hw 42 (by decide)).toRead.1 (hw 42 (by decide)).toRead.2.1 (hw 42 (by decide)).toRead.2.2 (by decide)
      obtain ⟨se9, re9, hpce9, hme9, hx7_e9, hre9⟩ := step_ld_ex (regions := regions) (s := se8)
        (idx := 2140) (addr := al.expBufAddr 38) (by omega) hpce8 dec_2140
        (by rw [hre8 .x28 (by decide), hre7 .x28, hx28_e6, show (1712 : BitVec 12) = BitVec.ofNat 12 1712 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        (hw 38 (by decide)).toRead.1 (hw 38 (by decide)).toRead.2.1 (hw 38 (by decide)).toRead.2.2 (by decide)
      obtain ⟨se10, re10, hpce10, hme10, hx10_e10, hre10⟩ := step_add_bv_s1d (regions := regions) (s := se9)
        (idx := 2141) (rd := .x10) (rs1 := .x10) (rs2 := .x6) (v1 := c0) (v2 := BitVec.ofNat 64 kv)
        (by omega) hpce9 dec_2141 (by decide)
        ((hre9 .x10 (by decide)).trans ((hre8 .x10 (by decide)).trans ((hre7 .x10).trans hx10_e6)))
        (by rw [hre9 .x6 (by decide), hx6_e8, rdW_of_mem_eq (hme7.trans hme6_L)]; exact haccL.2)
      obtain ⟨se11, re11, hpce11, hme11, hx10_e11, hre11⟩ := step_sub_bv_s1d (regions := regions) (s := se10)
        (idx := 2142) (rd := .x10) (rs1 := .x10) (rs2 := .x7) (v1 := c0 + BitVec.ofNat 64 kv) (v2 := BitVec.ofNat 64 (2 ^ (B - 1)))
        (by omega) hpce10 dec_2142 (by decide) hx10_e10
        (by rw [hre10 .x7 (by decide), hx7_e9, rdW_of_mem_eq (hme8.trans (hme7.trans hme6_L)), hhalf_L])
      obtain ⟨se12, re12, hpce12, hme12, hx1_e12, hre12⟩ := step_ld_ex (regions := regions) (s := se11)
        (idx := 2143) (addr := al.expBufAddr 36) (by omega) hpce11 dec_2143
        (by rw [hre11 .x28 (by decide), hre10 .x28 (by decide), hre9 .x28 (by decide), hre8 .x28 (by decide), hre7 .x28, hx28_e6, show (1696 : BitVec 12) = BitVec.ofNat 12 1696 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
        (hw 36 (by decide)).toRead.1 (hw 36 (by decide)).toRead.2.1 (hw 36 (by decide)).toRead.2.2 (by decide)
      obtain ⟨se13, re13, hpce13, hme13, hre13⟩ := step_ret_ex (regions := regions) (s := se12)
        (idx := 2144) (target := ret) (by omega) hpce12 dec_2144
        (by rw [hx1_e12, rdW_of_mem_eq (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans hme6_L))))), hra_L]) hret
      refine ⟨se13, (((((((hr_e1_6.thenDo (GuardedRunsLe.of_exact re7)).thenDo (GuardedRunsLe.of_exact re8)).thenDo (GuardedRunsLe.of_exact re9)).thenDo (GuardedRunsLe.of_exact re10)).thenDo (GuardedRunsLe.of_exact re11)).thenDo (GuardedRunsLe.of_exact re12)).thenDo (GuardedRunsLe.of_exact re13)).mono (by omega) (by omega),
        hpce13,
        FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x1 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hre13 r).trans ((hre12 r hnr.1).trans ((hre11 r hnr.2.2.2).trans ((hre10 r hnr.2.2.2).trans
            ((hre9 r hnr.2.2.1).trans ((hre8 r hnr.2.1).trans (hre7 r))))))) hregse6,
        hmemL_s.trans (MemExcept.of_mem_eq (hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans hme6_L))))))) _),
        ?_, hres_lt⟩
      rw [hre13 .x10, hre12 .x10 (by decide), hx10_e11]
      have h1 : BitVec.ofInt 64 (c0.toInt + (kv : Int) - (2 ^ (B - 1) : Int)) =
          c0 + BitVec.ofNat 64 kv - BitVec.ofNat 64 (2 ^ (B - 1)) := by
        rw [show (2 ^ (B - 1) : Int) = ((2 ^ (B - 1) : Nat) : Int) by push_cast; rfl,
            sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_neg,
            BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
        exact (BitVec.sub_eq_add_neg _ _).symm
      exact h1.symm
  -- Map `Option Nat` -> `Int` to match `rv64Sample1D`!
  have hmapped := hwith_exit.map (fun res : Option Nat => match res with
    | some kv => c0.toInt + (kv : Int) - (2 ^ (B - 1) : Int)
    | none => c0.toInt)
  have hcomp_eq : ((fun res : Option Nat => match res with
      | some kv => c0.toInt + (kv : Int) - (2 ^ (B - 1) : Int)
      | none => c0.toInt) <$> rv64Loop1D B (s1dThresh B f pi_over_sig2) R none) =
      rv64Sample1D B R c0.toInt (2 ^ (B - 1)) (s1dThresh B f pi_over_sig2) := by
    unfold rv64Sample1D
    rw [map_eq_bind_pure_comp]; congr 1; funext res; cases res <;> rfl
  rw [hcomp_eq] at hmapped
  refine hmapped.weaken (by unfold cyS1d; omega) (by unfold cyS1d; omega) ?_
  intro z sf ⟨res, hz, hpcf, hregsf, hmemf, hx10f, hres_lt⟩
  refine ⟨hpcf, hregsf, hmemf, ?_, ?_⟩
  · cases res with
    | none => subst hz; exact hx10f
    | some kv => subst hz; exact hx10f
  · cases res with
    | none =>
      subst hz; simp [(by positivity : (0 : Int) ≤ (2 : Int) ^ (B - 1))]
    | some kv =>
      subst hz
      have hkv : kv < 2 ^ B := hres_lt kv rfl
      have h2b : 2 ^ B = 2 * 2 ^ (B - 1) := by
        have : B = (B - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, Nat.mul_comm]
      have hkv_i : (kv : Int) < 2 * (2 ^ (B - 1) : Int) := by exact_mod_cast (h2b ▸ hkv)
      rw [show c0.toInt + (kv : Int) - (2 ^ (B - 1) : Int) - c0.toInt = (kv : Int) - (2 ^ (B - 1) : Int) by ring]
      rw [abs_le]; omega

end HermiteSVP.Gen
