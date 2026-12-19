import Submission.Dim4Mem
import Submission.Dim4SignedDiv
import Submission.Dim4Bounds

/-! Complete RV64IM execution proof of `bareiss_gs` (`idx = 500..655`).

Given an integer basis `B` (`1 ≤ k ≤ 4`) with `det(B) ≠ 0`, `∀ l < k, gsNorm G l ≤ 2^36`,
and `∀ i, G i i ≤ 2^37`, `bareiss_gs` computes in scratch memory:
- `G[i][j]` at `gAddr sb i j` (`i, j < k`),
- `D[m] = bD G m` at `dAddr sb m 0` (`m ≤ k`),
- `LAM[i][j] = bLam G i j` at `lamAddr sb i j 0` (`j < i < k`),
preserving `B`, `out`, `X`, `BESTX`, `SAVE[1..3]`, and registers `s7, s8, s9, s10, s11`.
-/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Signed 64-bit matrix view of the `k × k` basis at `bAddr k i j`. -/
def HasB (s : State) (k : Nat) (B : Fin k → Fin k → Int) : Prop :=
  ∀ i : Fin k, ∀ j : Fin k, (rdW s (bAddr k i.val j.val)).toInt = B i j

/-- Signed 64-bit matrix view of the `k × k` Gram matrix at `gAddr sb i j`. -/
def HasG (s : State) (sb k : Nat) (G : Matrix (Fin k) (Fin k) Int) : Prop :=
  ∀ i : Fin k, ∀ j : Fin k, (rdW s (gAddr sb i.val j.val)).toInt = G i j

/-- Signed 256-bit leading principal minor view `D[0..upTo]` at `dAddr sb m 0`. -/
def HasD (s : State) (sb : Nat) {k : Nat} (upTo : Nat) (G : Matrix (Fin k) (Fin k) Int) : Prop :=
  ∀ m, m ≤ upTo → readI256 s (dAddr sb m 0) = bD G m

/-- Signed 256-bit `bLam` view for all `(i', j')` with `j' < i' < k` and `(i', j') < (i, j)`. -/
def HasLamBefore (s : State) (sb : Nat) {k : Nat} (i j : Nat) (G : Matrix (Fin k) (Fin k) Int) : Prop :=
  ∀ i' j', j' < i' → i' < k → (i' < i ∨ (i' = i ∧ j' < j)) →
    readI256 s (lamAddr sb i' j' 0) = bLam G i' j'

/-- Full signed 256-bit `bLam` view for all `j < i < k`. -/
def HasLam (s : State) (sb k : Nat) (G : Matrix (Fin k) (Fin k) Int) : Prop :=
  HasLamBefore s sb k 0 G

/-- Memory preservation outside an excluded interval `[lo, hi)` (for valid 64-bit addresses). -/
def MemOutside (s' s : State) (lo hi : Nat) : Prop :=
  ∀ a, a < 2 ^ 64 → (a < lo ∨ hi ≤ a) → rdW s' a = rdW s a

/-- Clean scratch layout invariants (satisfied by `dimensionRegions` for `1 ≤ k ≤ p ≤ 4`). -/
structure SbOk (p k sb : Nat) : Prop where
  sb_eq : sb = scratchBase p k
  align : sb % 8 = 0
  lo : outAddr p k k ≤ sb
  hi : sb + SCRATCH_BYTES < 2 ^ 64

/-- Reusable `readI256` preservation helper. -/
theorem readI256_eq_of_words {s1 s2 : State} {base : Nat}
    (h0 : rdW s1 base = rdW s2 base)
    (h1 : rdW s1 (base + 8) = rdW s2 (base + 8))
    (h2 : rdW s1 (base + 16) = rdW s2 (base + 16))
    (h3 : rdW s1 (base + 24) = rdW s2 (base + 24)) :
    readI256 s1 base = readI256 s2 base := by
  simp [readI256, h0, h1, h2, h3]

/-- Reusable pure-step wrapper with minimal boilerplate. -/
theorem b_pure {regions : MemoryRegions} (st : State) (idx : Nat) (instr : Instr)
    (hidx : idx < 2 ^ 40) (hpc : st.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base instr))
    (hnomem : memAccess st instr = none := by rfl)
    (hnb : ¬∃ c r, instr = .CSRS c r := by simp)
    (hnc : instr ≠ .ECALL ∧ instr ≠ .EBREAK := by simp)
    (hnp : (∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP := by simp) :
    GuardedRuns regions image st (execInstrBr st instr) 1 (instructionCycles (.base instr)) :=
  GuardedRuns.step_pure hidx hpc hdec hnomem hnb hnc hnp

theorem b_pc_adv (st : State) (idx : Nat) (hpc : st.pc = BitVec.ofNat 64 (4096 + 4 * idx)) :
    st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) := by
  rw [hpc]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]; congr 1

theorem gr_cast {regions : MemoryRegions} {s s' : State} {a b a' b' : Nat}
    (h : GuardedRuns regions image s s' a b) (ha : a = a') (hb : b = b') :
    GuardedRuns regions image s s' a' b' := by
  subst ha; subst hb; exact h

theorem gr_pc_ne {s : State} {rd r : Reg} {v p : Word} (h : rd ≠ r) :
    ((s.setReg rd v).setPC p).getReg r = s.getReg r :=
  MachineState.getReg_setReg_ne s rd r v h

theorem gr_pc_eq {s : State} {rd : Reg} {v p : Word} (h : rd ≠ .x0) :
    ((s.setReg rd v).setPC p).getReg rd = v :=
  MachineState.getReg_setReg_eq h

theorem bmod_64_eq_self {x : Int} (h1 : -(2 ^ 63 : Int) ≤ x) (h2 : x < (2 ^ 63 : Int)) :
    x.bmod (2 ^ 64 : Nat) = x := by
  unfold Int.bmod
  by_cases hx : 0 ≤ x
  · have hm : x % ((2 ^ 64 : Nat) : Int) = x := Int.emod_eq_of_lt hx (by norm_num at *; omega)
    dsimp only; rw [hm, ite_eq_left (by norm_num at *; omega)]
  · have hm : x % ((2 ^ 64 : Nat) : Int) = x + (2 ^ 64 : Int) := by
      have : x = (x + (2 ^ 64 : Int)) - (2 ^ 64 : Int) := by ring
      conv_lhs => rw [this, show (x + (2 ^ 64 : Int)) - (2 ^ 64 : Int) = (x + (2 ^ 64 : Int)) + (-1) * ((2 ^ 64 : Nat) : Int) by push_cast; ring]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by norm_num at *; omega) (by norm_num at *; omega)]
    dsimp only; rw [hm, ite_eq_right (by norm_num at *; omega)]; push_cast; ring

theorem b_slt_of_nat_lt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : a < b) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)]
  exact decide_eq_true (by exact_mod_cast h)

theorem pc_jal_519_511 :
    BitVec.ofNat 64 (4096 + 4 * 519) + signExtend21 (2097120 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 511) := rfl

theorem pc_jal_526_504 :
    BitVec.ofNat 64 (4096 + 4 * 526) + signExtend21 (2097064 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 504) := rfl

theorem pc_jal_528_502 :
    BitVec.ofNat 64 (4096 + 4 * 528) + signExtend21 (2097048 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 502) := rfl

/-- Helper: `signExtend12` for small non-negative offsets. -/
theorem b_ld_val (st : State) (rd rs1 : Reg) (off : BitVec 12) (addr : Nat)
    (haddr : st.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr) (hrd : rd ≠ .x0) :
    (execInstrBr st (.LD rd rs1 off)).getReg rd = rdW st addr := by
  simp [execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC, hrd, haddr, rdW]

/-- Helper: `load256` into `a0..a3` from `rs1 + off` (4 consecutive aligned `LD` instructions). -/
theorem run_ld256_a {regions : MemoryRegions} {p k sb : Nat} {s : State}
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    {idx : Nat} {rs1 : Reg} {off0 off1 off2 off3 : BitVec 12} {base soff : Nat}
    (hidx : idx + 4 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hbase : s.getReg rs1 = BitVec.ofNat 64 (sb + soff))
    (hsoff : soff + 32 ≤ SCRATCH_BYTES) (hal : soff % 8 = 0)
    (hrs1 : rs1 ≠ .x10 ∧ rs1 ≠ .x11 ∧ rs1 ≠ .x12 ∧ rs1 ≠ .x13)
    (ho0 : off0 = BitVec.ofNat 12 base) (ho1 : off1 = BitVec.ofNat 12 (base + 8))
    (ho2 : off2 = BitVec.ofNat 12 (base + 16)) (ho3 : off3 = BitVec.ofNat 12 (base + 24))
    (hbo : base + soff + 32 ≤ SCRATCH_BYTES) (hba : base % 8 = 0) (hbhi : base + 24 < 2048)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x10 rs1 off0)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.LD .x11 rs1 off1)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.LD .x12 rs1 off2)))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.LD .x13 rs1 off3))) :
    ∃ s', GuardedRuns regions image s s' 4 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x10 = rdW s (sb + soff + base) ∧
      s'.getReg .x11 = rdW s (sb + soff + base + 8) ∧
      s'.getReg .x12 = rdW s (sb + soff + base + 16) ∧
      s'.getReg .x13 = rdW s (sb + soff + base + 24) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s'.getReg r = s.getReg r) := by
  let _ := hsoff
  let s1 := execInstrBr s (.LD .x10 rs1 off0)
  let s2 := execInstrBr s1 (.LD .x11 rs1 off1)
  let s3 := execInstrBr s2 (.LD .x12 rs1 off2)
  let s4 := execInstrBr s3 (.LD .x13 rs1 off3)
  have p1 := b_pc_adv s idx hpc; have p2 := b_pc_adv s1 (idx+1) p1
  have p3 := b_pc_adv s2 (idx+2) p2; have p4 := b_pc_adv s3 (idx+3) p3
  have ha0 : s.getReg rs1 + signExtend12 off0 = BitVec.ofNat 64 (sb + soff + base) := by
    rw [hbase, ho0, bv64_add_off _ _ (by have := hsb.hi; omega) (by omega)]
  have ha1 : s1.getReg rs1 + signExtend12 off1 = BitVec.ofNat 64 (sb + soff + base + 8) := by
    have : s1.getReg rs1 = s.getReg rs1 := by simp [s1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hrs1.1.symm]
    rw [this, hbase, ho1]
    exact (bv64_add_off (sb + soff) (base + 8) (by have := hsb.hi; omega) (by omega)).trans (by congr 1)
  have ha2 : s2.getReg rs1 + signExtend12 off2 = BitVec.ofNat 64 (sb + soff + base + 16) := by
    have : s2.getReg rs1 = s.getReg rs1 := by simp [s2, s1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hrs1.1.symm, hrs1.2.1.symm]
    rw [this, hbase, ho2]
    exact (bv64_add_off (sb + soff) (base + 16) (by have := hsb.hi; omega) (by omega)).trans (by congr 1)
  have ha3 : s3.getReg rs1 + signExtend12 off3 = BitVec.ofNat 64 (sb + soff + base + 24) := by
    have : s3.getReg rs1 = s.getReg rs1 := by simp [s3, s2, s1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hrs1.1.symm, hrs1.2.1.symm, hrs1.2.2.1.symm]
    rw [this, hbase, ho3]
    exact (bv64_add_off (sb + soff) (base + 24) (by have := hsb.hi; omega) (by omega)).trans (by congr 1)
  have r0 := GuardedRuns.step_ld (regions := regions) (by omega) hpc d0 ha0
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base = sb + (soff + base) by omega, hsb.sb_eq]; exact hperm.scr_r _ (by omega) (by omega))
  have r1 := GuardedRuns.step_ld (regions := regions) (by omega) p1 d1 ha1
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base + 8 = sb + (soff + base + 8) by omega, hsb.sb_eq]; exact hperm.scr_r _ (by omega) (by omega))
  have r2 := GuardedRuns.step_ld (regions := regions) (by omega) p2 d2 ha2
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base + 16 = sb + (soff + base + 16) by omega, hsb.sb_eq]; exact hperm.scr_r _ (by omega) (by omega))
  have r3 := GuardedRuns.step_ld (regions := regions) (by omega) p3 d3 ha3
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base + 24 = sb + (soff + base + 24) by omega, hsb.sb_eq]; exact hperm.scr_r _ (by omega) (by omega))
  have hm : s4.mem = s.mem := by simp [s4, s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC]
  have hg0 : s1.getReg .x10 = rdW s (sb + soff + base) := b_ld_val s .x10 rs1 off0 _ ha0 (by decide)
  have hg1 : s2.getReg .x11 = rdW s (sb + soff + base + 8) := by
    have := b_ld_val s1 .x11 rs1 off1 _ ha1 (by decide)
    have hmem1 : s1.mem = s.mem := rfl
    exact this.trans (by simp only [rdW, MachineState.getMem, hmem1])
  have hg2 : s3.getReg .x12 = rdW s (sb + soff + base + 16) := by
    have := b_ld_val s2 .x12 rs1 off2 _ ha2 (by decide)
    have hmem2 : s2.mem = s.mem := rfl
    exact this.trans (by simp only [rdW, MachineState.getMem, hmem2])
  have hg3 : s4.getReg .x13 = rdW s (sb + soff + base + 24) := by
    have := b_ld_val s3 .x13 rs1 off3 _ ha3 (by decide)
    have hmem3 : s3.mem = s.mem := rfl
    exact this.trans (by simp only [rdW, MachineState.getMem, hmem3])
  refine ⟨s4, by simpa only [Nat.reduceAdd] using ((r0.thenDo r1).thenDo r2).thenDo r3, p4, hm, ?_, ?_, ?_, hg3, ?_⟩
  · simp only [s4, s3, s2, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
      ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hg0]
  · simp only [s4, s3, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
      ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hg1]
  · simp only [s4, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
      ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hg2]
  · intro r h10 h11 h12 h13
    simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h10.symm, h11.symm, h12.symm, h13.symm]

/-- Helper: `store256` from `r0..r3` to `rs1 + base..base+24` (4 consecutive aligned `SD` instructions). -/
theorem run_sd256 {regions : MemoryRegions} {p k sb : Nat} {s : State}
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    {idx : Nat} {rs1 r0 r1 r2 r3 : Reg} {off0 off1 off2 off3 : BitVec 12} {base soff : Nat}
    (hidx : idx + 4 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hbase : s.getReg rs1 = BitVec.ofNat 64 (sb + soff))
    (ho0 : off0 = BitVec.ofNat 12 base) (ho1 : off1 = BitVec.ofNat 12 (base + 8))
    (ho2 : off2 = BitVec.ofNat 12 (base + 16)) (ho3 : off3 = BitVec.ofNat 12 (base + 24))
    (hbo : base + soff + 32 ≤ SCRATCH_BYTES) (hal : soff % 8 = 0) (hba : base % 8 = 0) (hbhi : base + 24 < 2048)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 r0 off0)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.SD rs1 r1 off1)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.SD rs1 r2 off2)))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.SD rs1 r3 off3))) :
    ∃ s', GuardedRuns regions image s s' 4 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧
      (∀ r : Reg, s'.getReg r = s.getReg r) ∧
      (∀ a, a < 2 ^ 64 →
        rdW s' a =
          if a = sb + soff + base then s.getReg r0
          else if a = sb + soff + base + 8 then s.getReg r1
          else if a = sb + soff + base + 16 then s.getReg r2
          else if a = sb + soff + base + 24 then s.getReg r3
          else rdW s a) := by
  let s1 := execInstrBr s (.SD rs1 r0 off0)
  let s2 := execInstrBr s1 (.SD rs1 r1 off1)
  let s3 := execInstrBr s2 (.SD rs1 r2 off2)
  let s4 := execInstrBr s3 (.SD rs1 r3 off3)
  have p1 := b_pc_adv s idx hpc; have p2 := b_pc_adv s1 (idx+1) p1
  have p3 := b_pc_adv s2 (idx+2) p2; have p4 := b_pc_adv s3 (idx+3) p3
  have ha0 : s.getReg rs1 + signExtend12 off0 = BitVec.ofNat 64 (sb + soff + base) := by
    rw [hbase, ho0, bv64_add_off _ _ (by have := hsb.hi; omega) (by omega)]
  have ha1 : s1.getReg rs1 + signExtend12 off1 = BitVec.ofNat 64 (sb + soff + base + 8) := by
    have : s1.getReg rs1 = s.getReg rs1 := rfl
    rw [this, hbase, ho1]
    exact (bv64_add_off (sb + soff) (base + 8) (by have := hsb.hi; omega) (by omega)).trans (by congr 1)
  have ha2 : s2.getReg rs1 + signExtend12 off2 = BitVec.ofNat 64 (sb + soff + base + 16) := by
    have : s2.getReg rs1 = s.getReg rs1 := rfl
    rw [this, hbase, ho2]
    exact (bv64_add_off (sb + soff) (base + 16) (by have := hsb.hi; omega) (by omega)).trans (by congr 1)
  have ha3 : s3.getReg rs1 + signExtend12 off3 = BitVec.ofNat 64 (sb + soff + base + 24) := by
    have : s3.getReg rs1 = s.getReg rs1 := rfl
    rw [this, hbase, ho3]
    exact (bv64_add_off (sb + soff) (base + 24) (by have := hsb.hi; omega) (by omega)).trans (by congr 1)
  have sr0 := GuardedRuns.step_sd (regions := regions) (by omega) hpc d0 ha0
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base = sb + (soff + base) by omega, hsb.sb_eq]; exact hperm.scr_w _ (by omega) (by omega))
  have sr1 := GuardedRuns.step_sd (regions := regions) (by omega) p1 d1 ha1
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base + 8 = sb + (soff + base + 8) by omega, hsb.sb_eq]; exact hperm.scr_w _ (by omega) (by omega))
  have sr2 := GuardedRuns.step_sd (regions := regions) (by omega) p2 d2 ha2
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base + 16 = sb + (soff + base + 16) by omega, hsb.sb_eq]; exact hperm.scr_w _ (by omega) (by omega))
  have sr3 := GuardedRuns.step_sd (regions := regions) (by omega) p3 d3 ha3
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base + 24 = sb + (soff + base + 24) by omega, hsb.sb_eq]; exact hperm.scr_w _ (by omega) (by omega))
  refine ⟨s4, by simpa only [Nat.reduceAdd] using ((sr0.thenDo sr1).thenDo sr2).thenDo sr3, p4,
    fun r => rfl, fun a ha => ?_⟩
  have w3 := rdW_exec_sd s3 rs1 r3 off3 (sb + soff + base + 24) a ha3 (by have := hsb.hi; omega) ha
  have w2 := rdW_exec_sd s2 rs1 r2 off2 (sb + soff + base + 16) a ha2 (by have := hsb.hi; omega) ha
  have w1 := rdW_exec_sd s1 rs1 r1 off1 (sb + soff + base + 8) a ha1 (by have := hsb.hi; omega) ha
  have w0 := rdW_exec_sd s rs1 r0 off0 (sb + soff + base) a ha0 (by have := hsb.hi; omega) ha
  rw [w3, w2, w1, w0]
  have g3 : s3.getReg r3 = s.getReg r3 := rfl
  have g2 : s2.getReg r2 = s.getReg r2 := rfl
  have g1 : s1.getReg r1 = s.getReg r1 := rfl
  rw [g3, g2, g1]
  split_ifs <;> first | rfl | omega

/-- Exactness of `lamIdx` address calculation in RV64IM for `0 ≤ j < i < 4`. -/
theorem bv64_lam_off (i j : Nat) (hj : j < i) (hi : i < 4) :
    ((BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 4095)) >>> 1 + BitVec.ofNat 64 j) <<< 5 =
      BitVec.ofNat 64 (32 * lamIdx i j) := by
  interval_cases i <;> interval_cases j <;> decide

/-- Helper: signed `i64` product of two values with `|x|, |y| < 2^19` is exact modulo `2^64`
and `|x * y| < 2^38`. -/
theorem i64_mul_exact {a b : Limb} (ha : |a.toInt| < 2 ^ 19) (hb : |b.toInt| < 2 ^ 19) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul]
  have h1 : -(2 ^ 63 : Int) ≤ a.toInt * b.toInt := by nlinarith [abs_le.mp ha.le, abs_le.mp hb.le]
  have h2 : a.toInt * b.toInt < (2 ^ 63 : Int) := by nlinarith [abs_le.mp ha.le, abs_le.mp hb.le]
  exact bmod_64_eq_self h1 h2

/-- Helper: signed `i64` addition of `acc + prod` when `|acc| < 2^40` and `|prod| < 2^38`. -/
theorem i64_add_exact {a b : Limb} (ha : |a.toInt| < 2 ^ 40) (hb : |b.toInt| < 2 ^ 38) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  have h1 : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt := by linarith [abs_le.mp ha.le, abs_le.mp hb.le]
  have h2 : a.toInt + b.toInt < (2 ^ 63 : Int) := by linarith [abs_le.mp ha.le, abs_le.mp hb.le]
  exact bmod_64_eq_self h1 h2

/-- Helper: `sign-extend` a 64-bit signed word to `i256` (`srai t2, t1, 63`). -/
theorem toI256_sext64 (w : Limb) :
    toI256 w (w.sshiftRight 63) (w.sshiftRight 63) (w.sshiftRight 63) = w.toInt := by
  have hw := w.isLt
  by_cases hn : w.toNat < 2 ^ 63
  · have hmsb : w.msb = false := by rw [BitVec.msb_eq_toNat]; exact decide_eq_false (by omega)
    have hs : w.sshiftRight 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sshiftRight, hmsb, Bool.false_eq_true, ↓reduceIte]
      change w.toNat >>> 63 = 0
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hn
    rw [hs]; unfold toI256 toU256 HALF256 B64
    simp only [show (0#64 : Limb).toNat = 0 from rfl, mul_zero, add_zero]
    rw [ite_eq_left (by omega), BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  · have hmsb : w.msb = true := by rw [BitVec.msb_eq_toNat]; exact decide_eq_true (by omega)
    have hs : w.sshiftRight 63 = BitVec.ofInt 64 (-1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sshiftRight, hmsb, ↓reduceIte]
      have hdiv : (18446744073709551615 - w.toNat) >>> 63 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
      rw [hdiv]; rfl
    rw [hs]; unfold toI256 toU256 HALF256 B64 B256
    have hm : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := rfl
    rw [hm, ite_eq_right (by omega), BitVec.toInt_eq_toNat_cond, ite_eq_right (by omega)]
    omega

/-- Signed 256-bit multiplication from unsigned modular `run_mul256` output. -/
theorem toI256_mul_of_bounds {r0 r1 r2 r3 a0 a1 a2 a3 b0 b1 b2 b3 : Limb}
    (hmul : toU256 r0 r1 r2 r3 = (toU256 a0 a1 a2 a3 * toU256 b0 b1 b2 b3) % B256)
    (hbd : |toI256 a0 a1 a2 a3 * toI256 b0 b1 b2 b3| < HALF256) :
    toI256 r0 r1 r2 r3 = toI256 a0 a1 a2 a3 * toI256 b0 b1 b2 b3 := by
  have ha := toI256_mod_eq a0 a1 a2 a3
  have hb := toI256_mod_eq b0 b1 b2 b3
  apply toI256_eq_of_mod_eq (abs_lt.mp hbd).1.le (abs_lt.mp hbd).2
  change (toU256 r0 r1 r2 r3 : Int) % (B256 : Int) = (toI256 a0 a1 a2 a3 * toI256 b0 b1 b2 b3) % (B256 : Int)
  rw [hmul, Int.natCast_emod, Int.natCast_mul, Int.emod_emod, Int.mul_emod, ha, hb, ← Int.mul_emod]

/-- Modular unsigned 256-bit subtraction (works even when `a < b`!). -/
theorem sub256_mod_spec (a0 a1 a2 a3 b0 b1 b2 b3 : Limb) :
    let br0 : Limb := if BitVec.ult a0 b0 then 1#64 else 0#64
    let r0 := a0 - b0
    let br1a : Limb := if BitVec.ult a1 b1 then 1#64 else 0#64
    let t1 := a1 - b1
    let br1b : Limb := if BitVec.ult t1 br0 then 1#64 else 0#64
    let r1 := t1 - br0
    let br1 := br1a ||| br1b
    let br2a : Limb := if BitVec.ult a2 b2 then 1#64 else 0#64
    let t2 := a2 - b2
    let br2b : Limb := if BitVec.ult t2 br1 then 1#64 else 0#64
    let r2 := t2 - br1
    let br2 := br2a ||| br2b
    let r3 := a3 - b3 - br2
    toU256 r0 r1 r2 r3 = (toU256 a0 a1 a2 a3 + B256 - toU256 b0 b1 b2 b3) % B256 := by
  intro br0 r0 br1a t1 br1b r1 br1 br2a t2 br2b r2 br2 r3
  have hb0 := (limb_sub_borrow a0 b0).2
  have hbr0 : br0.toNat = if BitVec.ult a0 b0 then 1 else 0 := by dsimp [br0]; split_ifs <;> decide
  have hb1 := limb_sub_borrow3 a1 b1 br0 (by rw [hbr0]; split_ifs <;> omega)
  have hbr1_eq : br1.toNat = (if BitVec.ult a1 b1 then 1 else 0) + (if BitVec.ult t1 br0 then 1 else 0) := by
    have hle1 := hb1.2; dsimp [br1, br1a, br1b]
    by_cases h1 : BitVec.ult a1 b1 = true <;> by_cases h2 : BitVec.ult t1 br0 = true
    · simp [t1, h1, h2] at hle1
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_false]; decide
  have hb2 := limb_sub_borrow3 a2 b2 br1 (by rw [hbr1_eq]; exact hb1.2)
  have hbr2_eq : br2.toNat = (if BitVec.ult a2 b2 then 1 else 0) + (if BitVec.ult t2 br1 then 1 else 0) := by
    have hle2 := hb2.2; dsimp [br2, br2a, br2b]
    by_cases h1 : BitVec.ult a2 b2 = true <;> by_cases h2 : BitVec.ult t2 br1 = true
    · simp [t2, h1, h2] at hle2
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_false]; decide
  have hb3 := limb_sub_borrow3 a3 b3 br2 (by rw [hbr2_eq]; exact hb2.2)
  have h1e := hb1.1; have h2e := hb2.1; have h3e := hb3.1
  rw [← hbr1_eq] at h1e; rw [← hbr2_eq] at h2e; rw [← hbr0] at hb0
  have hB : B256 = B64 ^ 4 := by unfold B256 B64; norm_num
  have hZ : (toU256 r0 r1 r2 r3 : Int) + (toU256 b0 b1 b2 b3 : Int) =
      (toU256 a0 a1 a2 a3 : Int) + (B256 : Int) * ((if BitVec.ult a3 b3 then 1 else 0) + (if BitVec.ult (a3 - b3) br2 then 1 else 0) : Int) := by
    have z0 : (r0.toNat : Int) + b0.toNat = a0.toNat + B64 * br0.toNat := by
      have h0e : r0.toNat = a0.toNat + B64 * br0.toNat - b0.toNat := hb0
      have hle : b0.toNat ≤ a0.toNat + B64 * br0.toNat := by
        have := a0.isLt; have := b0.isLt
        dsimp [br0]; rw [hbr0]; unfold B64; split_ifs with hu
        · simp [BitVec.ult] at hu; omega
        · simp [BitVec.ult] at hu; omega
      exact_mod_cast (show r0.toNat + b0.toNat = a0.toNat + B64 * br0.toNat by omega)
    have z1 : (r1.toNat : Int) + b1.toNat + br0.toNat = a1.toNat + B64 * br1.toNat := by exact_mod_cast h1e
    have z2 : (r2.toNat : Int) + b2.toNat + br1.toNat = a2.toNat + B64 * br2.toNat := by exact_mod_cast h2e
    have z3 : (r3.toNat : Int) + b3.toNat + br2.toNat = a3.toNat + B64 * ((if BitVec.ult a3 b3 then 1 else 0) + (if BitVec.ult (a3 - b3) br2 then 1 else 0)) := by exact_mod_cast h3e
    unfold toU256; rw [hB]; push_cast
    linear_combination z0 + (B64 : Int) * z1 + (B64 : Int) ^ 2 * z2 + (B64 : Int) ^ 3 * z3
  have hrlt := toU256_lt r0 r1 r2 r3
  have halt := toU256_lt a0 a1 a2 a3
  have hblt := toU256_lt b0 b1 b2 b3
  have hbr3 := hb3.2
  have hBpos : 0 < B256 := by unfold B256; positivity
  set br3 : Nat := (if BitVec.ult a3 b3 then 1 else 0) + (if BitVec.ult (a3 - b3) br2 then 1 else 0)
  have hZ' : (toU256 r0 r1 r2 r3 : Int) + (toU256 b0 b1 b2 b3 : Int) =
      (toU256 a0 a1 a2 a3 : Int) + (B256 : Int) * (br3 : Int) := by
    simpa [br3] using hZ
  have : ((toU256 r0 r1 r2 r3 : Int)) = ((toU256 a0 a1 a2 a3 + B256 - toU256 b0 b1 b2 b3 : Nat) : Int) % (B256 : Int) := by
    rw [show ((toU256 a0 a1 a2 a3 + B256 - toU256 b0 b1 b2 b3 : Nat) : Int) = (toU256 a0 a1 a2 a3 : Int) + B256 - toU256 b0 b1 b2 b3 by omega]
    by_cases h0 : br3 = 0
    · rw [h0] at hZ'; simp at hZ'
      rw [show (toU256 a0 a1 a2 a3 : Int) + B256 - toU256 b0 b1 b2 b3 = (toU256 r0 r1 r2 r3 : Int) + B256 by linarith,
          Int.add_emod_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hrlt)]
    · have h1 : br3 = 1 := by omega
      rw [h1] at hZ'; simp at hZ'
      rw [show (toU256 a0 a1 a2 a3 : Int) + B256 - toU256 b0 b1 b2 b3 = (toU256 r0 r1 r2 r3 : Int) by linarith,
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hrlt)]
  exact_mod_cast this

/-- Signed 256-bit subtraction from modular `sub256_mod_spec` output. -/
theorem toI256_of_sub_mod {r0 r1 r2 r3 a0 a1 a2 a3 b0 b1 b2 b3 : Limb}
    (hsub : toU256 r0 r1 r2 r3 = (toU256 a0 a1 a2 a3 + B256 - toU256 b0 b1 b2 b3) % B256)
    (hlo : -(HALF256 : Int) < toI256 a0 a1 a2 a3 - toI256 b0 b1 b2 b3)
    (hhi : toI256 a0 a1 a2 a3 - toI256 b0 b1 b2 b3 < HALF256) :
    toI256 r0 r1 r2 r3 = toI256 a0 a1 a2 a3 - toI256 b0 b1 b2 b3 := by
  have ha := toI256_mod_eq a0 a1 a2 a3
  have hb := toI256_mod_eq b0 b1 b2 b3
  have hblt := toU256_lt b0 b1 b2 b3
  apply toI256_eq_of_mod_eq hlo.le hhi
  change (toU256 r0 r1 r2 r3 : Int) % (B256 : Int) = (toI256 a0 a1 a2 a3 - toI256 b0 b1 b2 b3) % (B256 : Int)
  rw [hsub, Int.natCast_emod, Int.emod_emod,
      show ((toU256 a0 a1 a2 a3 + B256 - toU256 b0 b1 b2 b3 : Nat) : Int) =
        (toU256 a0 a1 a2 a3 : Int) - (toU256 b0 b1 b2 b3 : Int) + B256 by omega,
      Int.add_emod_right, Int.sub_emod, ha, hb, ← Int.sub_emod]

/-- Modular unsigned 256-bit addition + signed 256-bit corollary (reused by `Dim4LLL`/`Dim4Enum`). -/
theorem add256_mod_spec (a0 a1 a2 a3 b0 b1 b2 b3 : Limb) :
    let r0 := a0 + b0
    let c0 : Limb := if BitVec.ult r0 b0 then 1#64 else 0#64
    let t1 := a1 + b1
    let c1a : Limb := if BitVec.ult t1 b1 then 1#64 else 0#64
    let r1 := t1 + c0
    let c1b : Limb := if BitVec.ult r1 c0 then 1#64 else 0#64
    let c1 := c1a ||| c1b
    let t2 := a2 + b2
    let c2a : Limb := if BitVec.ult t2 b2 then 1#64 else 0#64
    let r2 := t2 + c1
    let c2b : Limb := if BitVec.ult r2 c1 then 1#64 else 0#64
    let c2 := c2a ||| c2b
    let r3 := a3 + b3 + c2
    toU256 r0 r1 r2 r3 = (toU256 a0 a1 a2 a3 + toU256 b0 b1 b2 b3) % B256 := by
  intro r0 c0 t1 c1a r1 c1b c1 t2 c2a r2 c2b c2 r3
  have ha0 := limb_add_carry a0 b0
  have hc0 : c0.toNat = if BitVec.ult r0 b0 then 1 else 0 := by dsimp [c0]; split_ifs <;> decide
  have ha1 := limb_add_carry3 a1 b1 c0 (by rw [hc0]; split_ifs <;> omega)
  have hc1_eq : c1.toNat = (if BitVec.ult t1 b1 then 1 else 0) + (if BitVec.ult r1 c0 then 1 else 0) := by
    have hle1 := ha1.2; dsimp [c1, c1a, c1b]
    by_cases h1 : BitVec.ult t1 b1 = true <;> by_cases h2 : BitVec.ult r1 c0 = true
    · simp [t1, r1, h1, h2] at hle1
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_false]; decide
  have ha2 := limb_add_carry3 a2 b2 c1 (by rw [hc1_eq]; exact ha1.2)
  have hc2_eq : c2.toNat = (if BitVec.ult t2 b2 then 1 else 0) + (if BitVec.ult r2 c1 then 1 else 0) := by
    have hle2 := ha2.2; dsimp [c2, c2a, c2b]
    by_cases h1 : BitVec.ult t2 b2 = true <;> by_cases h2 : BitVec.ult r2 c1 = true
    · simp [t2, r2, h1, h2] at hle2
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_false]; decide
  have ha3 := limb_add_carry3 a3 b3 c2 (by rw [hc2_eq]; exact ha2.2)
  have h1e := ha1.1; have h2e := ha2.1; have h3e := ha3.1
  rw [← hc1_eq] at h1e; rw [← hc2_eq] at h2e; rw [← hc0] at ha0
  have hB : B256 = B64 ^ 4 := by unfold B256 B64; norm_num
  have htot : toU256 r0 r1 r2 r3 + B256 * ((if BitVec.ult (a3 + b3) b3 then 1 else 0) + (if BitVec.ult (a3 + b3 + c2) c2 then 1 else 0)) =
      toU256 a0 a1 a2 a3 + toU256 b0 b1 b2 b3 := by
    unfold toU256; rw [hB]
    linear_combination ha0 + B64 * h1e + B64 ^ 2 * h2e + B64 ^ 3 * h3e
  have hrlt := toU256_lt r0 r1 r2 r3
  have halt := toU256_lt a0 a1 a2 a3
  have hblt := toU256_lt b0 b1 b2 b3
  have hc3 := ha3.2
  set c3 : Nat := (if BitVec.ult (a3 + b3) b3 then 1 else 0) + (if BitVec.ult (a3 + b3 + c2) c2 then 1 else 0)
  have htot' : toU256 r0 r1 r2 r3 + B256 * c3 = toU256 a0 a1 a2 a3 + toU256 b0 b1 b2 b3 := htot
  by_cases h0 : c3 = 0
  · rw [h0] at htot'; simp at htot'
    have hlt_s : toU256 a0 a1 a2 a3 + toU256 b0 b1 b2 b3 < B256 := by omega
    rw [Nat.mod_eq_of_lt hlt_s]; omega
  · have h1 : c3 = 1 := by omega
    rw [h1, mul_one] at htot'
    rw [← htot', Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]

theorem toI256_of_add_mod {r0 r1 r2 r3 a0 a1 a2 a3 b0 b1 b2 b3 : Limb}
    (hadd : toU256 r0 r1 r2 r3 = (toU256 a0 a1 a2 a3 + toU256 b0 b1 b2 b3) % B256)
    (hlo : -(HALF256 : Int) ≤ toI256 a0 a1 a2 a3 + toI256 b0 b1 b2 b3)
    (hhi : toI256 a0 a1 a2 a3 + toI256 b0 b1 b2 b3 < HALF256) :
    toI256 r0 r1 r2 r3 = toI256 a0 a1 a2 a3 + toI256 b0 b1 b2 b3 := by
  have ha := toI256_mod_eq a0 a1 a2 a3
  have hb := toI256_mod_eq b0 b1 b2 b3
  apply toI256_eq_of_mod_eq hlo hhi
  change (toU256 r0 r1 r2 r3 : Int) % (B256 : Int) = (toI256 a0 a1 a2 a3 + toI256 b0 b1 b2 b3) % (B256 : Int)
  rw [hadd, Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.add_emod, ha, hb, ← Int.add_emod]


/-- Precomputed arithmetic bounds on `B`, `G = gramMat B`, `bD`, and `bminor` for `bareiss_gs`. -/
structure BareissBounds {k : Nat} (B : Fin k → Fin k → Int) : Prop where
  symm : ∀ a b : Fin k, gramMat B a b = gramMat B b a
  B_abs : ∀ i r : Fin k, |B i r| < 2 ^ 19
  G_abs : ∀ i j : Fin k, |gramMat B i j| ≤ 2 ^ 37
  D_pos : ∀ m ≤ k, 0 < bD (gramMat B) m
  D_le : ∀ m ≤ k, bD (gramMat B) m ≤ 2 ^ (36 * m)
  b_le : ∀ {m i j : Nat}, m ≤ 2 → i < k → j < k → m ≤ i → m ≤ j →
    |bminor (gramMat B) i j m| ≤ 2 ^ (36 * m + 37)
  D_lt_half : ∀ m ≤ k, bD (gramMat B) m < HALF256

theorem bareissBounds_of_hyp {k : Nat} (B : Fin k → Fin k → Int)
    (hk : 1 ≤ k ∧ k ≤ 4)
    (hdet : (Matrix.of B).det ≠ 0)
    (hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ))
    (hdiag : ∀ i : Fin k, gramMat B i i ≤ 2 ^ 37) :
    BareissBounds B := by
  let G := gramMat B
  have hS : ∀ a b : Fin k, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
  have hB_abs : ∀ i r : Fin k, |B i r| < 2 ^ 19 := fun i r => abs_entry_lt_2p19 B i r (hdiag i)
  have hG_abs : ∀ i j : Fin k, |G i j| ≤ 2 ^ 37 := fun i j => by
    have hcs := gramMat_cs B i j
    have hi := hdiag i; have hj := hdiag j
    have hnn_i : 0 ≤ G i i := by
      simp only [G, gramMat, Matrix.of_apply, vdot]
      exact Finset.sum_nonneg fun r _ => mul_self_nonneg (B i r)
    have hnn_j : 0 ≤ G j j := by
      simp only [G, gramMat, Matrix.of_apply, vdot]
      exact Finset.sum_nonneg fun r _ => mul_self_nonneg (B j r)
    have hsq : G i j ^ 2 ≤ (2 ^ 37 : Int) ^ 2 := by
      have h1 : G i j * G i j ≤ G i i * G j j := by simpa [G, sq] using hcs
      nlinarith
    nlinarith [sq_abs (G i j), abs_nonneg (G i j)]
  have hD_pos : ∀ m ≤ k, 0 < bD G m := fun m hm => bD_pos B hdet hk hm
  have hD_le : ∀ m ≤ k, bD G m ≤ 2 ^ (36 * m) := fun m hm => bD_le_pow G hD_pos hgs hm
  have hb_le : ∀ {m i j : Nat}, m ≤ 2 → i < k → j < k → m ≤ i → m ≤ j →
      |bminor G i j m| ≤ 2 ^ (36 * m + 37) := by
    intro m i j hm hi hj hmi hmj
    have h1 := abs_bminor_le B hdet hk hm hi hj hmi hmj (by norm_num) (hdiag ⟨i, hi⟩) (hdiag ⟨j, hj⟩)
    have h2 := hD_le m (by omega)
    calc |bminor G i j m| ≤ bD G m * 2 ^ 37 := h1
      _ ≤ 2 ^ (36 * m) * 2 ^ 37 := mul_le_mul_of_nonneg_right h2 (by norm_num)
      _ = 2 ^ (36 * m + 37) := by rw [← pow_add]
  have hD_lt_half : ∀ m ≤ k, bD G m < HALF256 := fun m hm => by
    have h1 := hD_le m hm
    have h2 : (2 : Int) ^ (36 * m) ≤ 2 ^ 144 := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold HALF256; norm_num at h2 ⊢; linarith
  exact ⟨hS, hB_abs, hG_abs, hD_pos, hD_le, hb_le, hD_lt_half⟩

end HermiteSVP.Dim4
