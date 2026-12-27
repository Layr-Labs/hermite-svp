import Submission.CommonDefs
import Submission.BigIntMul
import Submission.Fetch2
import Submission.Fetch3
import Submission.Fetch4
import Submission.Labels
import Submission.EnumBounds
import Submission.EllipsoidBound

/-!
# Shared Infrastructure for Windowed Primal & Dual Block Enumeration

Provides:
1. `AepsHdrOk` (`sb + 0..511`, covering `HdrOk` and `aepsHdr`) with `.toHdrOk` and `.slot`.
2. `EnumHdr`, `EnumTmp`, and `EnumMod` footprints matching `primal_block_enum` (`1209..1798`)
   and `dual_block_enum` (`2038..2626`).
3. `run_sext_ta` (`1799..1812`, `14` instrs): sign-extends `L`-limb `T_TA` (`tb`) to `2 * L` limbs.
4. Small shared helpers for `eBase` bank addressing, `tb` slot addressing, and `getS` sign-extension.
-/

set_option autoImplicit false

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## 1. Extended Header and Shared Enumeration Footprint -/

/-- Extended header region covering `HdrOk` (`sb + 0..255`) and `aepsHdr` (`sb + 256..511`). -/
def AepsHdrOk (regions : MemoryRegions) (sb : Nat) : Prop :=
  BufOk regions sb 64 true

theorem AepsHdrOk.toHdrOk {regions : MemoryRegions} {sb : Nat} (h : AepsHdrOk regions sb) :
    HdrOk regions sb := by
  simpa [HdrOk, AepsHdrOk] using h.sub (off := 0) (n := 32) (by omega)

theorem AepsHdrOk.slot {regions : MemoryRegions} {sb off : Nat} (h : AepsHdrOk regions sb)
    (hoff : off < 64) :
    sb + 8 * off + 8 ≤ MEMORY_BYTES ∧
    (sb + 8 * off) % 8 = 0 ∧
    regions.permits image (sb + 8 * off) 8 true = true ∧
    regions.permits image (sb + 8 * off) 8 false = true :=
  let hw := h.word hoff
  ⟨hw.1, hw.2.1, hw.2.2, (h.toRead.word hoff).2.2⟩

/-- Header slots modified by `primal_block_enum` (`1209..1798`) and `dual_block_enum` (`2038..2626`).
Excludes `H_AEPS_RA(256)`, `H_CUR_A(264)`, `H_CUR_C(272)`, `H_NBASE(280)`, `H_SCHED_PTR(288)`,
`H_SCHED_REM(296)`, `H_EUBUF(368)`, `H_SR_RA(376)`, `H_SR_I(384)`. -/
def EnumHdr (sb a : Nat) : Prop :=
  a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨ a = sb + 48 ∨ a = sb + 56 ∨
  InRange a (sb + 128) (sb + 236) ∨ a = sb + 248 ∨
  a = sb + 312 ∨ a = sb + 400 ∨ a = sb + 408 ∨ a = sb + 416 ∨ a = sb + 424 ∨
  a = sb + 432 ∨ a = sb + 440 ∨ a = sb + 448

/-- Scratch `tb` slots modified by `primal_block_enum` and `dual_block_enum`
(`0..27`, `33..35`, `44..46`; preserves `T_ZERO(28..29)` and `T_ONE(30)`). -/
def EnumTmp (tb L a : Nat) : Prop :=
  InRange a tb (tb + 28 * (8 * L)) ∨
  InRange a (tb + 33 * (8 * L)) (tb + 36 * (8 * L)) ∨
  InRange a (tb + 44 * (8 * L)) (tb + 47 * (8 * L))

/-- Complete memory footprint modified by `primal_block_enum` and `dual_block_enum`.
Preserves `bBase`, `mBase`, `nBase`, `euBuf`, `T_ZERO(28..29)`, `T_ONE(30)`, and all
control/caller header slots. -/
def EnumMod (eBase k L sb tb a : Nat) : Prop :=
  InRange a eBase (eBase + (5 * k + 1) * (8 * L)) ∨
  EnumTmp tb L a ∨
  EnumHdr sb a

theorem enumHdr_disj_ctrl {sb a : Nat}
    (ha : a = sb + 256 ∨ a = sb + 264 ∨ a = sb + 272 ∨ a = sb + 280 ∨
          a = sb + 288 ∨ a = sb + 296 ∨ a = sb + 368 ∨ a = sb + 376 ∨ a = sb + 384) :
    ¬EnumHdr sb a := by
  simp only [EnumHdr, InRange]; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem enumTmp_disj_zero_one {tb L a : Nat}
    (ha : InRange a (tb + 28 * (8 * L)) (tb + 31 * (8 * L))) :
    ¬EnumTmp tb L a := by
  simp only [EnumTmp, InRange] at ha ⊢; omega

theorem not_enumMod_of_disj {eBase k L sb tb a : Nat}
    (he : a + 8 ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ a)
    (ht : a + 8 ≤ tb ∨ tb + 47 * (8 * L) ≤ a)
    (hs : a + 8 ≤ sb ∨ sb + 512 ≤ a) :
    ¬EnumMod eBase k L sb tb a := by
  simp only [EnumMod, EnumTmp, EnumHdr, InRange]
  rcases he with h1|h1 <;> rcases ht with h2|h2 <;> rcases hs with h3|h3 <;> omega

theorem not_enumMod_zero_one {eBase k L sb tb a : Nat}
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 47 * (8 * L) ≤ eBase)
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (ha : InRange a (tb + 28 * (8 * L)) (tb + 31 * (8 * L))) :
    ¬EnumMod eBase k L sb tb a := by
  simp only [EnumMod, EnumTmp, EnumHdr, InRange] at ha ⊢
  rcases he_tb with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega

/-! ## 2. Addressing and `eBase` Helpers -/

/-- Address of `eBase` slot `(bank, idx)` (`L` limbs). -/
def eAddr (eBase k L bank idx : Nat) : Nat :=
  eBase + (bank * k + idx) * (8 * L)

theorem eAddr_ge (eBase k L bank idx : Nat) : eBase ≤ eAddr eBase k L bank idx :=
  Nat.le_add_right _ _

theorem eAddr_le_end {eBase k L bank idx : Nat}
    (h : (bank < 5 ∧ idx < k) ∨ (bank = 4 ∧ idx = k)) :
    eAddr eBase k L bank idx + 8 * L ≤ eBase + (5 * k + 1) * (8 * L) := by
  have h1 : bank * k + idx + 1 ≤ 5 * k + 1 := by
    rcases h with ⟨hb, hi⟩ | ⟨rfl, rfl⟩
    · have : bank * k + k ≤ 5 * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hb
      omega
    · omega
  have h2 := Nat.mul_le_mul_right (8 * L) h1
  unfold eAddr; nlinarith

theorem eAddr_buf {regions : MemoryRegions} {eBase k L bank idx : Nat} {w : Bool}
    (he : BufOk regions eBase ((5 * k + 1) * L) w)
    (h : (bank < 5 ∧ idx < k) ∨ (bank = 4 ∧ idx = k)) :
    BufOk regions (eAddr eBase k L bank idx) L w := by
  have hidx : bank * k + idx < 5 * k + 1 := by
    rcases h with ⟨hb, hi⟩ | ⟨rfl, rfl⟩ <;> nlinarith
  have hmul : (bank * k + idx) * L + L ≤ (5 * k + 1) * L := by
    have : (bank * k + idx + 1) * L ≤ (5 * k + 1) * L := Nat.mul_le_mul_right L hidx
    linarith
  have hsub := he.sub (off := (bank * k + idx) * L) (n := L) hmul
  have heq : eBase + 8 * ((bank * k + idx) * L) = eAddr eBase k L bank idx := by
    unfold eAddr; ring
  rwa [heq] at hsub

theorem eAddr_disj {eBase k L b1 i1 b2 i2 : Nat}
    (hi1 : (b1 < 5 ∧ i1 < k) ∨ (b1 = 4 ∧ i1 = k))
    (hi2 : (b2 < 5 ∧ i2 < k) ∨ (b2 = 4 ∧ i2 = k))
    (hne : b1 ≠ b2 ∨ i1 ≠ i2) :
    eAddr eBase k L b1 i1 + 8 * L ≤ eAddr eBase k L b2 i2 ∨
    eAddr eBase k L b2 i2 + 8 * L ≤ eAddr eBase k L b1 i1 := by
  have hne' : b1 * k + i1 ≠ b2 * k + i2 := by
    intro h
    rcases hi1 with ⟨hb1, hi1'⟩ | ⟨rfl, rfl⟩ <;> rcases hi2 with ⟨hb2, hi2'⟩ | ⟨rfl, rfl⟩
    · have hi_eq : i1 = i2 := by
        have hm := congrArg (· % k) h
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi1',
            Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi2'] at hm
        exact hm
      have hb_eq : b1 = b2 := by nlinarith
      exact hne.elim (fun h' => h' hb_eq) (fun h' => h' hi_eq)
    · nlinarith
    · nlinarith
    · exact hne.elim (fun h' => h' rfl) (fun h' => h' rfl)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
  · left; unfold eAddr
    have : (b1 * k + i1 + 1) * (8 * L) ≤ (b2 * k + i2) * (8 * L) :=
      Nat.mul_le_mul_right (8 * L) hlt
    linarith
  · right; unfold eAddr
    have : (b2 * k + i2 + 1) * (8 * L) ≤ (b1 * k + i1) * (8 * L) :=
      Nat.mul_le_mul_right (8 * L) hgt
    linarith

theorem eAddr_in_enumMod {eBase k L sb tb bank idx l : Nat}
    (h : (bank < 5 ∧ idx < k) ∨ (bank = 4 ∧ idx = k)) (hl : l < L) :
    EnumMod eBase k L sb tb (eAddr eBase k L bank idx + 8 * l) := by
  left; simp only [InRange]
  have hge := eAddr_ge eBase k L bank idx
  have hle := eAddr_le_end (eBase := eBase) (L := L) h
  omega

/-- Arithmetic helpers for `-1` (`4095`) `ADDI` and signed comparisons. -/
theorem enum_bv64_add_neg1 {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  have hse : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
  rw [hse]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq h2, bv64_toNat_eq (by omega),
      show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 by decide]
  omega

theorem enum_bv64_slt_true {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.slt, BitVec.toInt, decide_eq_true_eq, bv64_toNat_eq (by omega : a < 2 ^ 64),
    bv64_toNat_eq (by omega : b < 2 ^ 64)]
  split_ifs <;> omega

theorem enum_bv64_slt_false {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.slt, BitVec.toInt, decide_eq_false_iff_not, not_lt, bv64_toNat_eq (by omega : a < 2 ^ 64),
    bv64_toNat_eq (by omega : b < 2 ^ 64)]
  split_ifs <;> omega

theorem enum_srai63_eq (w : BitVec 64) :
    w.sshiftRight (63 : BitVec 6).toNat =
      if w.toNat < 2 ^ 63 then 0#64 else BitVec.allOnes 64 := by
  apply BitVec.eq_of_toInt_eq
  have hsh : (63 : BitVec 6).toNat = 63 := by decide
  rw [hsh, BitVec.toInt_sshiftRight]
  have hlt := w.isLt
  split_ifs with h
  · have hi : w.toInt = (w.toNat : Int) := by rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
    rw [hi, show (0#64 : BitVec 64).toInt = 0 by decide, Int.shiftRight_eq_div_pow]
    omega
  · have hge : 2 ^ 63 ≤ w.toNat := Nat.le_of_not_lt h
    have hi : w.toInt = (w.toNat : Int) - (2 ^ 64 : Int) := by
      rw [BitVec.toInt]; rw [if_neg (by omega)]; norm_cast
    rw [hi, show (BitVec.allOnes 64).toInt = -1 by decide, Int.shiftRight_eq_div_pow]
    omega

/-! ## 3. Verified `sext_ta` (`1799..1812`, `14` instructions) -/

/-- Inner sign-extension fill loop (`1806..1811`): writes `fill` to `tb + 8 * L + 8 * i` for
`i = t..L-1`. -/
private theorem sext_ta_fill_loop {regions : MemoryRegions} {tb L : Nat} {fill : BitVec 64}
    (h_hi : BufOk regions (tb + 8 * L) L true) (hL : L < 2 ^ 60) :
    ∀ (rem t : Nat) (s : State),
      t + rem = L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1806) →
      s.getReg .x6 = fill →
      s.getReg .x7 = BitVec.ofNat 64 (tb + 8 * L) →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x28 = BitVec.ofNat 64 t →
      ∃ sf : State, GuardedRunsLe regions s sf (1 + 6 * rem) (1 + 6 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1812) ∧
        (∀ r, r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf (tb + 8 * L + 8 * t) (tb + 16 * L) ∧
        (∀ i, t ≤ i → i < L → rdW sf (tb + 8 * L + 8 * i) = fill) := by
  have hlt_mem := h_hi.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro t s hsum hpc hx6 hx7 hx9 hx28
    have ht_eq : t = L := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1806) (target := 1812)
      (by omega) hpc dec_1806 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hx9, enum_bv64_slt_false le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 1806) (target := 1812) (off := 24) (by decide) (by decide)))
    exact ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _, fun i h1 h2 => by omega⟩
  | succ rem ih =>
    intro t s hsum hpc hx6 hx7 hx9 hx28
    have ht_lt : t < L := by omega
    have hw := h_hi.word ht_lt
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1806) (target := 1807)
      (by omega) hpc dec_1806 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hx9, enum_bv64_slt_true ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 1806))
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1807)
      (rd := .x29) (val := BitVec.ofNat 64 (8 * t)) (by omega) hpc1 dec_1807 rfl (by simp) (by simp)
      ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr1 .x28).trans hx28, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1808)
      (rd := .x30) (val := BitVec.ofNat 64 (tb + 8 * L + 8 * t)) (by omega) hpc2 dec_1808 rfl (by simp) (by simp)
      ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7), hx29_2, bv64_add]) (by decide)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 1809)
      (addr := tb + 8 * L + 8 * t) (by omega) hpc3 dec_1809
      (by rw [hx30_3, sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 1810)
      (rd := .x28) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpc4 dec_1810 rfl (by simp) (by simp)
      ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))),
              bv64_add_one (by omega)]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (regions := regions) (s := s5) (idx := 1811)
      (target := 1806) (by omega) hpc5 dec_1811
      (pc_jal_bwd (idx := 1811) (target := 1806) (off := 2097132) (by decide) (by decide) (by omega) (by decide))
    have hkeep : ∀ r, r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 → s6.getReg r = s.getReg r := fun r hn =>
      (hr6 r).trans ((hr5 r hn.1).trans ((hr4 r).trans ((hr3 r hn.2.2).trans ((hr2 r hn.2.1).trans (hr1 r)))))
    have hmem_s6 : MemOnlyIn s s6 (tb + 8 * L + 8 * t) (tb + 16 * L) := fun a ha hn => by
      rw [show rdW s6 a = rdW s4 a by simp [rdW, MachineState.getMem, hm6, hm5],
          hfr4 a ha (by rcases hn with hn|hn <;> omega)]
      simp [rdW, MachineState.getMem, hm3, hm2, hm1]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hfillf⟩ :=
      ih (t + 1) s6 (by omega) hpc6
        ((hkeep .x6 (by decide)).trans hx6)
        ((hkeep .x7 (by decide)).trans hx7)
        ((hkeep .x9 (by decide)).trans hx9)
        ((hr6 .x28).trans hx28_5)
    have hmemf' : MemOnlyIn s6 sf (tb + 8 * L + 8 * t) (tb + 16 * L) := fun a ha hn =>
      hmemf a ha (by rcases hn with hn|hn <;> [exact Or.inl (by omega); exact Or.inr hn])
    have r_step := GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)
    refine ⟨sf, (r_step.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, fun r hn => (hregf r hn).trans (hkeep r hn), hmem_s6.trans hmemf', fun i h1 h2 => ?_⟩
    by_cases heq : i = t
    · subst i
      rw [hmemf (tb + 8 * L + 8 * t) (by omega) (Or.inl (by omega))]
      change rdW s6 (tb + 8 * L + 8 * t) = fill
      simp only [rdW, MachineState.getMem, hm6, hm5]
      rw [show s4.mem (BitVec.ofNat 64 (tb + 8 * L + 8 * t)) = rdW s4 (tb + 8 * L + 8 * t) from rfl, hwr4]
      exact (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6))
    · exact hfillf i (by omega) h2

/-- Verified `sext_ta` (`1799..1812`, `14` instructions):
sign-extends `L`-limb signed integer in `T_TA` (`tb`) into `2 * L` limbs (`tb..tb+16*L`).
Touches no `sb` headers, makes no subroutine calls, preserves all callee-saved registers. -/
theorem run_sext_ta {regions : MemoryRegions} {s : State} {tb L ret : Nat}
    (h_ta : BufOk regions tb (2 * L) true)
    (hLpos : 0 < L) (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sext_ta))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ sf : State, GuardedRunsLe regions s sf (9 + 6 * L) (9 + 6 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (tb + 8 * L) (tb + 16 * L) ∧
      getS sf tb (2 * L) = getS s tb L := by
  have htb_lt := h_ta.lt_pow64
  have h_hi : BufOk regions (tb + 8 * L) L true := by
    have hsub := h_ta.sub (off := L) (n := L) (by omega)
    exact hsub
  have htop := h_ta.toRead.word (show L - 1 < 2 * L by omega)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 1799)
    (rd := .x5) (val := BitVec.ofNat 64 (L - 1)) (by omega) hpc dec_1799 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx9, enum_bv64_add_neg1 hLpos (by omega)]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1800)
    (rd := .x5) (val := BitVec.ofNat 64 (8 * (L - 1))) (by omega) hpc1 dec_1800 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_1, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1801)
    (rd := .x5) (val := BitVec.ofNat 64 (tb + 8 * (L - 1))) (by omega) hpc2 dec_1801 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hx22), hx5_2, bv64_add]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 1802)
    (addr := tb + 8 * (L - 1)) (by omega) hpc3 dec_1802
    (by rw [hx5_3, sext12_zero, BitVec.add_zero]) htop.1 htop.2.1 htop.2.2 (by decide)
  let topW := rdW s (tb + 8 * (L - 1))
  let fill := if topW.toNat < 2 ^ 63 then 0#64 else BitVec.allOnes 64
  have hms3 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx6_4' : s4.getReg .x6 = topW := by
    rw [hx6_4]; simp [topW, rdW, MachineState.getMem, hms3]
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 1803)
    (rd := .x6) (val := fill) (by omega) hpc4 dec_1803 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx6_4', enum_srai63_eq]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 1804)
    (rd := .x7) (val := BitVec.ofNat 64 (tb + 8 * L)) (by omega) hpc5 dec_1804 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hx22)))),
            (hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hx18)))),
            bv64_add]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 1805)
    (rd := .x28) (val := 0#64) (by omega) hpc6 dec_1805 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hms7 : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans hms3)))
  have hkeep7 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 → s7.getReg r = s.getReg r := fun r hn =>
    (hr7 r hn.2.2.2).trans ((hr6 r hn.2.2.1).trans ((hr5 r hn.2.1).trans ((hr4 r hn.2.1).trans ((hr3 r hn.1).trans ((hr2 r hn.1).trans (hr1 r hn.1))))))
  obtain ⟨lp, rlp, hpclp, hreglp, hmemlp, hfilllp⟩ :=
    sext_ta_fill_loop h_hi hL L 0 s7 (by omega) hpc7
      ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5))
      ((hr7 .x7 (by decide)).trans hx7_6)
      ((hkeep7 .x9 (by decide)).trans hx9)
      hx28_7
  have hra_lp : lp.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hreglp .x1 (by decide)).trans ((hkeep7 .x1 (by decide)).trans hra)
  obtain ⟨sf, rsf, hpcsf, hmsf, hrsf⟩ := step_ret_ex (regions := regions) (s := lp) (idx := 1812)
    (target := ret) (by omega) hpclp dec_1812 hra_lp hret
  simp only [Nat.mul_zero, Nat.add_zero] at hmemlp
  have hmem_sf : MemOnlyIn s sf (tb + 8 * L) (tb + 16 * L) :=
    (MemOnlyIn.of_mem_eq hms7 _ _).trans (hmemlp.trans (MemOnlyIn.of_mem_eq hmsf _ _))
  have hS_sf : getS sf tb (2 * L) = getS s tb L := by
    have hlo : getU sf tb L = getU s tb L := getU_congr fun i hi =>
      hmem_sf (tb + 8 * i) (by omega) (Or.inl (by omega))
    have hhi_val : getU sf (tb + 8 * L) L =
        if topW.toNat < 2 ^ 63 then 0 else 2 ^ (64 * L) - 1 := by
      have hsum : ∀ m, m ≤ L → getU sf (tb + 8 * L) m =
          if topW.toNat < 2 ^ 63 then 0 else 2 ^ (64 * m) - 1 := by
        intro m; induction m with
        | zero => intro _; simp [getU_zero]
        | succ m' ih =>
          intro hm'
          rw [getU_succ, ih (by omega)]
          have hw := hfilllp m' (Nat.zero_le _) (by omega)
          rw [show rdW sf (tb + 8 * L + 8 * m') = rdW lp (tb + 8 * L + 8 * m') by
            simp [rdW, MachineState.getMem, hmsf], hw]
          dsimp only [fill]
          split_ifs
          · simp
          · rw [show (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 by decide]
            rw [show 64 * (m' + 1) = 64 * m' + 64 by omega, Nat.pow_add]
            have hp : 1 ≤ 2 ^ (64 * m') := Nat.one_le_pow _ _ (by decide)
            have h64 : 1 ≤ 2 ^ 64 := Nat.one_le_pow _ _ (by decide)
            omega
      exact hsum L le_rfl
    have hsplit : getU sf tb (2 * L) = getU sf tb L + getU sf (tb + 8 * L) L * 2 ^ (64 * L) := by
      have haux : ∀ m, getU sf tb (L + m) = getU sf tb L + getU sf (tb + 8 * L) m * 2 ^ (64 * L) := by
        intro m; induction m with
        | zero => simp [getU_zero]
        | succ m' ih =>
          rw [show L + (m' + 1) = (L + m') + 1 by omega, getU_succ, ih, getU_succ,
              show 64 * (L + m') = 64 * L + 64 * m' by ring, Nat.pow_add,
              show tb + 8 * (L + m') = tb + 8 * L + 8 * m' by ring]
          ring
      simpa [two_mul] using haux L
    have htop_lt : getU s tb L < 2 ^ (64 * L - 1) ↔ topW.toNat < 2 ^ 63 := by
      have hsplitL : getU s tb L = getU s tb (L - 1) + topW.toNat * 2 ^ (64 * (L - 1)) := by
        have := getU_succ s tb (L - 1)
        simpa [show L - 1 + 1 = L by omega, topW] using this
      have hlo_lt : getU s tb (L - 1) < 2 ^ (64 * (L - 1)) := getU_lt s tb (L - 1)
      have hpow : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hsplitL, hpow]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    have hpow2 : 2 ^ (64 * (2 * L)) = 2 ^ (64 * L) * 2 ^ (64 * L) := by
      rw [← Nat.pow_add]; congr 1; ring
    have hpow2h : 2 ^ (64 * (2 * L) - 1) = 2 ^ (64 * L - 1) * 2 ^ (64 * L) := by
      rw [← Nat.pow_add]; congr 1; omega
    unfold getS; dsimp only
    rw [hsplit, hlo, hhi_val]
    by_cases ht : topW.toNat < 2 ^ 63
    · have htU : getU s tb L < 2 ^ (64 * L - 1) := htop_lt.mpr ht
      have hhi0 : (if topW.toNat < 2 ^ 63 then 0 else 2 ^ (64 * L) - 1) = 0 := by rw [if_pos ht]
      rw [hhi0]; simp only [Nat.zero_mul, Nat.add_zero]
      have htU2 : getU s tb L < 2 ^ (64 * (2 * L) - 1) := by
        calc getU s tb L < 2 ^ (64 * L - 1) := htU
          _ ≤ 2 ^ (64 * (2 * L) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [if_pos htU2, if_pos htU]
    · have htU : ¬(getU s tb L < 2 ^ (64 * L - 1)) := fun h => ht (htop_lt.mp h)
      have hhi1 : (if topW.toNat < 2 ^ 63 then 0 else 2 ^ (64 * L) - 1) = 2 ^ (64 * L) - 1 := by rw [if_neg ht]
      rw [hhi1]
      have hp : 1 ≤ 2 ^ (64 * L) := Nat.one_le_pow _ _ (by decide)
      have hp2 : 2 ^ (64 * L) = 2 * 2 ^ (64 * L - 1) := by
        have hm : 64 * L = (64 * L - 1) + 1 := by omega
        conv_lhs => rw [hm, pow_succ]
        ring
      have htU2 : ¬(getU s tb L + (2 ^ (64 * L) - 1) * 2 ^ (64 * L) < 2 ^ (64 * (2 * L) - 1)) := by
        rw [hpow2h]
        have h1 : 2 ^ (64 * L - 1) * 2 ^ (64 * L) ≤ (2 ^ (64 * L) - 1) * 2 ^ (64 * L) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [if_neg htU2, if_neg htU]
      have hpZ : (2 ^ (64 * (2 * L)) : Int) = (2 ^ (64 * L) : Int) * (2 ^ (64 * L) : Int) := by
        exact_mod_cast hpow2
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hpZ' : (2 ^ (64 * (2 * L)) : Int) = (2 ^ (64 * L) : Int) ^ 2 := by rw [hpZ, sq]
      push_cast at hpZ' ⊢
      nlinarith [hpZ']
  refine ⟨sf, ((GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).thenDo (rlp.thenDo (GuardedRunsLe.of_exact rsf))).mono
      (by omega) (by simp only [instructionCycles]; omega),
    hpcsf, fun r hr => (hrsf r).trans ((hreglp r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hkeep7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))),
    hmem_sf, hS_sf⟩

/-! ## 4. Shared `exact_rhs` Helper (`2790..2872`, `83` instrs) -/

/-- Exact integer identity behind `exact_rhs`:
`(q - P) * dmul + cdiv(r * dmul, dref) = cdiv((N - P * dref) * dmul, dref)`
where `q = N / dref` and `r = N % dref` (`0 < dref`). -/
theorem exact_rhs_id {N dref P dmul : Int} (hdref : 0 < dref) :
    (N / dref - P) * dmul + (N % dref * dmul + dref - 1) / dref =
      ((N - P * dref) * dmul + dref - 1) / dref := by
  have hdiv : dref * (N / dref) + N % dref = N := Int.mul_ediv_add_emod N dref
  have heq : (N - P * dref) * dmul + dref - 1 =
      (N % dref * dmul + dref - 1) + ((N / dref - P) * dmul) * dref := by
    have hmul : (N - P * dref) * dmul = (dref * (N / dref) + N % dref - P * dref) * dmul := by rw [hdiv]
    rw [hmul]; ring
  rw [heq, Int.add_mul_ediv_right _ _ hdref.ne']
  ring

/-- Upper cycle bound for `exact_rhs` (`2790..2872`). -/
def cExactRhs (L : Nat) : Nat :=
  120 + (180 + 180 * (2 * L) + 128 * (2 * L) * (76 + 40 * (2 * L))) +
    (4 + 15 * L) + 2 * (120 + 64 * L + L * (13 + 21 * L)) +
    (180 + 180 * L + 128 * L * (76 + 40 * L)) + (4 + 15 * (2 * L))


end HermiteSVP.Gen
