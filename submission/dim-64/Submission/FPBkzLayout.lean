import Submission.GenFPLLL
import Submission.FPBkzBounds26

/-!
# BKZ Scratch Layout, `get_bkz_base` Subroutine, and Arithmetic/Step Helpers

Provides:
1. `BkzLayout`: extends `FPLayout` with the `BKZ_EXTRA_WORDS = 2820`-word BKZ scratch region
   starting at `bkzBase := lay.sbEnd` (100% disjoint from `FPLLLMod lay`).
2. `run_get_bkz_base` & `call_get_bkz_base`: certifies the 7-instruction `get_bkz_base`
   helper (`1445..1451`) in one reusable 8-cycle step.
3. `step_lui_nat_ex`, `step_div_nonneg_ex`, `getS_mul_small_of_mod`, and `getS_shift_P_word`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

-- =====================================================================
-- 1. BKZ Scratch Region Layout (`bkzBase = lay.sbEnd`)
-- =====================================================================

def OFF_RA_RUN  : Nat := 0
def OFF_RA_SUB  : Nat := 8
def OFF_TOUR    : Nat := 16
def OFF_POS     : Nat := 24
def OFF_M       : Nat := 32
def OFF_FOUND   : Nat := 40
def OFF_U       : Nat := 48
def OFF_J       : Nat := 56
def OFF_COL     : Nat := 64
def OFF_RAD     : Nat := 72
def OFF_QDIV    : Nat := 80
def OFF_C       : Nat := 128
def OFF_BEST_C  : Nat := 336
def OFF_LO      : Nat := 544
def OFF_HI      : Nat := 752
def OFF_R_CUR   : Nat := 960
def OFF_RHO     : Nat := 1072
def OFF_CENTER  : Nat := 1072 + (BKZ_BETA + 1) * (8 * FP_L_W)

/-- Readable/writable aligned 8-byte word predicate matching `BufOk.word`. -/
abbrev WordOk (regions : MemoryRegions) (addr : Nat) (w : Bool) : Prop :=
  addr + 8 ≤ MEMORY_BYTES ∧ addr % 8 = 0 ∧ regions.permits image addr 8 w = true

theorem WordOk.toRead {regions : MemoryRegions} {addr : Nat}
    (h : WordOk regions addr true) : WordOk regions addr false :=
  ⟨h.1, h.2.1, by
    have hp := h.2.2
    simp only [MemoryRegions.permits, Bool.or_eq_true, Bool.not_true, Bool.false_and,
      Bool.or_false, Bool.not_false, Bool.true_and] at hp ⊢
    exact Or.inl hp⟩

structure BkzLayout (regions : MemoryRegions) (k inL outL : Nat) where
  lay : FPLayout regions k inL outL
  hbkz_ok : BufOk regions lay.sbEnd BKZ_EXTRA_WORDS true
  hbkz_lt : lay.sbEnd + 8 * BKZ_EXTRA_WORDS < 2 ^ 64

namespace BkzLayout

variable {regions : MemoryRegions} {k inL outL : Nat} (bl : BkzLayout regions k inL outL)

def bkzBase : Nat := bl.lay.sbEnd
def bkzEnd : Nat := bl.bkzBase + 8 * BKZ_EXTRA_WORDS

def hdrAddr (off : Nat) : Nat := bl.bkzBase + off
def cAddr (u : Nat) : Nat := bl.bkzBase + OFF_C + 8 * u
def bestCAddr (u : Nat) : Nat := bl.bkzBase + OFF_BEST_C + 8 * u
def loAddr (u : Nat) : Nat := bl.bkzBase + OFF_LO + 8 * u
def hiAddr (u : Nat) : Nat := bl.bkzBase + OFF_HI + 8 * u
def rCurAddr : Nat := bl.bkzBase + OFF_R_CUR
def rhoAddr (u : Nat) : Nat := bl.bkzBase + OFF_RHO + u * (8 * FP_L_W)
def centerAddr (u : Nat) : Nat := bl.bkzBase + OFF_CENTER + u * (8 * FP_L_W)

theorem hdr_word_ok {w : Nat} (hw : w < 16) :
    WordOk regions (bl.bkzBase + 8 * w) true :=
  bl.hbkz_ok.word (by unfold BKZ_EXTRA_WORDS; omega)

theorem c_word_ok {u : Nat} (hu : u < BKZ_BETA) :
    WordOk regions (bl.cAddr u) true := by
  have h := bl.hbkz_ok.word (i := 16 + u) (by unfold BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * (16 + u) = bl.cAddr u := by
    unfold cAddr bkzBase OFF_C; ring
  rwa [heq] at h

theorem bestC_word_ok {u : Nat} (hu : u < BKZ_BETA) :
    WordOk regions (bl.bestCAddr u) true := by
  have h := bl.hbkz_ok.word (i := 42 + u) (by unfold BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * (42 + u) = bl.bestCAddr u := by
    unfold bestCAddr bkzBase OFF_BEST_C; ring
  rwa [heq] at h

theorem bestC_word_ok_64 {u : Nat} (hu : u < 64) :
    WordOk regions (bl.bestCAddr u) true := by
  have h := bl.hbkz_ok.word (i := 42 + u) (by unfold BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * (42 + u) = bl.bestCAddr u := by
    unfold bestCAddr bkzBase OFF_BEST_C; ring
  rwa [heq] at h

theorem bestC_buf_ok_64 {m : Nat} (hm : m ≤ 64) :
    BufOk regions (bl.bestCAddr 0) m true := by
  have h := bl.hbkz_ok.sub (off := 42) (n := m) (by unfold BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * 42 = bl.bestCAddr 0 := by
    unfold bestCAddr bkzBase OFF_BEST_C; ring
  rwa [heq] at h

theorem lo_word_ok {u : Nat} (hu : u < BKZ_BETA) :
    WordOk regions (bl.loAddr u) true := by
  have h := bl.hbkz_ok.word (i := 68 + u) (by unfold BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * (68 + u) = bl.loAddr u := by
    unfold loAddr bkzBase OFF_LO; ring
  rwa [heq] at h

theorem hi_word_ok {u : Nat} (hu : u < BKZ_BETA) :
    WordOk regions (bl.hiAddr u) true := by
  have h := bl.hbkz_ok.word (i := 94 + u) (by unfold BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * (94 + u) = bl.hiAddr u := by
    unfold hiAddr bkzBase OFF_HI; ring
  rwa [heq] at h

theorem c_buf_ok {m : Nat} (hm : m ≤ BKZ_BETA) :
    BufOk regions (bl.bkzBase + OFF_C) m true := by
  have h := bl.hbkz_ok.sub (off := 16) (n := m) (by unfold BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * 16 = bl.bkzBase + OFF_C := by unfold bkzBase OFF_C; ring
  rwa [heq] at h

theorem bestC_buf_ok {m : Nat} (hm : m ≤ BKZ_BETA) :
    BufOk regions (bl.bkzBase + OFF_BEST_C) m true := by
  have h := bl.hbkz_ok.sub (off := 42) (n := m) (by unfold BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * 42 = bl.bkzBase + OFF_BEST_C := by unfold bkzBase OFF_BEST_C; ring
  rwa [heq] at h

theorem rCur_ok : BufOk regions bl.rCurAddr FP_L_W true := by
  have h := bl.hbkz_ok.sub (off := 120) (n := FP_L_W) (by decide)
  have heq : bl.lay.sbEnd + 8 * 120 = bl.rCurAddr := by unfold rCurAddr bkzBase OFF_R_CUR; ring
  rwa [heq] at h

theorem rho_ok {u : Nat} (hu : u ≤ BKZ_BETA) : BufOk regions (bl.rhoAddr u) FP_L_W true := by
  have h := bl.hbkz_ok.sub (off := 134 + u * FP_L_W) (n := FP_L_W)
    (by unfold BKZ_BETA FP_L_W BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * (134 + u * FP_L_W) = bl.rhoAddr u := by
    unfold rhoAddr bkzBase OFF_RHO; ring
  rwa [heq] at h

theorem center_ok {u : Nat} (hu : u < BKZ_BETA) : BufOk regions (bl.centerAddr u) FP_L_W true := by
  have h := bl.hbkz_ok.sub (off := 512 + u * FP_L_W) (n := FP_L_W)
    (by unfold BKZ_BETA FP_L_W BKZ_EXTRA_WORDS at *; omega)
  have heq : bl.lay.sbEnd + 8 * (512 + u * FP_L_W) = bl.centerAddr u := by
    unfold centerAddr bkzBase OFF_CENTER BKZ_BETA FP_L_W; ring
  rwa [heq] at h

theorem sb_le_bkzBase : bl.lay.sb ≤ bl.bkzBase := by
  unfold bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
    FPLayout.btmpBase FPLayout.bBase FPLayout.tb
  omega

/-- Predicate for addresses strictly inside `[bl.lay.sb, bl.bkzEnd)`. -/
def BkzMod : Nat → Prop := fun a => bl.lay.sb ≤ a ∧ a < bl.bkzEnd

theorem fplllMod_lt_bkzBase {a : Nat} (ha : FPLLLMod bl.lay a) : bl.lay.sb ≤ a ∧ a < bl.bkzBase := by
  simp only [FPLLLMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, SdivHdr, MulsHdr,
    InRange, bkzBase, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb, FPLayout.slot] at ha ⊢
  omega

theorem not_fplllMod_hdr104 : ¬ FPLLLMod bl.lay (bl.lay.sb + 104) := by
  intro ha
  simp only [FPLLLMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, SdivHdr, MulsHdr,
    InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb, FPLayout.slot] at ha
  omega

theorem not_fplllMod_hdr120 : ¬ FPLLLMod bl.lay (bl.lay.sb + 120) := by
  intro ha
  simp only [FPLLLMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, SdivHdr, MulsHdr,
    InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb, FPLayout.slot] at ha
  omega

theorem fplllMod_subset_bkzMod {a : Nat} (ha : FPLLLMod bl.lay a) : bl.BkzMod a := by
  have ⟨h1, h2⟩ := bl.fplllMod_lt_bkzBase ha
  refine ⟨h1, ?_⟩
  unfold bkzEnd
  omega

theorem bkzRange_subset_bkzMod {a : Nat} (h1 : bl.bkzBase ≤ a) (h2 : a < bl.bkzEnd) : bl.BkzMod a :=
  ⟨le_trans bl.sb_le_bkzBase h1, h2⟩

theorem fplllMod_disjoint_bkz {a : Nat} (ha : bl.bkzBase ≤ a) : ¬ FPLLLMod bl.lay a := by
  intro h
  have ⟨_, hlt⟩ := bl.fplllMod_lt_bkzBase h
  omega

end BkzLayout

-- =====================================================================
-- 2. Additional Step Helpers (`JALR rs1`, `SUB`, `DIV`, `LUI`, `ADDI`, branches)
-- =====================================================================

/-- Generic `JALR x0, rs1, 0` (return via arbitrary link register `rs1`). -/
theorem step_ret_reg_ex {regions : MemoryRegions} {s : State} {idx target : Nat} {rs1 : Reg}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JALR .x0 rs1 (0 : BitVec 12))))
    (hra : s.getReg rs1 = BitVec.ofNat 64 (4096 + 4 * target))
    (ht : 4096 + 4 * target < 2 ^ 64) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨execInstrBr s (.JALR .x0 rs1 (0 : BitVec 12)),
    step_pure hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩,
    ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hra, pc_ret_val ht]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · intro r; dsimp only [execInstrBr]; rw [getReg_setPC]; cases r <;> rfl

/-- Negative 13-bit branch offset (`4096 ≤ off < 8192`). -/
theorem pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
    (hidx : 4096 + 4 * idx < 2 ^ 64)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse]
  omega

theorem sext12_neg8 : signExtend12 (4088 : BitVec 12) = BitVec.ofInt 64 (-8) := by
  decide

theorem bv64_add_sext12_neg8 {a : Nat} (h8 : 8 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (4088 : BitVec 12) = BitVec.ofNat 64 (a - 8) := by
  rw [sext12_neg8]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.ofInt 64 (-8)).toNat = 2 ^ 64 - 8 by decide]
  omega

theorem step_sub_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} {v1 v2 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (hrd : rd ≠ .x0)
    (h1 : s.getReg rs1 = v1) (h2 : s.getReg rs2 = v2) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v1 - v2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  exact step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h1, h2]) hrd

theorem step_addi_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {off : BitVec 12} {v1 : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 off)))
    (hrd : rd ≠ .x0)
    (h1 : s.getReg rs1 = v1) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v1 + signExtend12 off ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  exact step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h1]) hrd

theorem step_lui_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd : Reg} {imm : BitVec 20} {val : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.LUI rd imm)))
    (hrd : rd ≠ .x0)
    (hval : ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) = val) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = val ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  exact step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hval]) hrd

theorem step_div_nonneg_ex {regions : MemoryRegions} {s : State} {idx a b : Nat}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.DIV rd rs1 rs2)))
    (hrd : rd ≠ .x0)
    (h1 : s.getReg rs1 = BitVec.ofNat 64 a)
    (h2 : s.getReg rs2 = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 63) (hb0 : 0 < b) (hb : b < 2 ^ 63) :
    ∃ s' : State, GuardedRuns regions image s s' 1 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a / b) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hdiv : rv64_div (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
    unfold rv64_div
    have hne : (BitVec.ofNat 64 b == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hmsb_a : (BitVec.ofNat 64 a).msb = false := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    have hmsb_b : (BitVec.ofNat 64 b).msb = false := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [BitVec.sdiv_eq, hmsb_a, hmsb_b]
    dsimp only
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 a / BitVec.ofNat 64 b).toNat = (BitVec.ofNat 64 (a / b)).toNat
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by have := Nat.div_le_self a b; omega)]
  exact step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [h1, h2, hdiv]) hrd

theorem bv64_toInt_ofInt {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv64_slt_ofInt {x y : Int}
    (hxlo : -(2 ^ 63 : Int) ≤ x) (hxhi : x < 2 ^ 63)
    (hylo : -(2 ^ 63 : Int) ≤ y) (hyhi : y < 2 ^ 63) :
    (BitVec.ofInt 64 x).slt (BitVec.ofInt 64 y) = decide (x < y) := by
  rw [BitVec.slt_eq_decide, bv64_toInt_ofInt hxlo hxhi, bv64_toInt_ofInt hylo hyhi]

-- =====================================================================
-- 3. Reusable `get_bkz_base` Subroutine (`1445..1451`)
-- =====================================================================

/-- Certifies `get_bkz_base` (`1445..1451`): sets `x28 = lay.sbEnd`, preserves `mem` and
all registers except `x28` and `x31`, and returns to `x30` in `7` steps / `9` cycles. -/
theorem run_get_bkz_base {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {s : State} {ret : Nat}
    (hk1 : 1 ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_get_bkz_base))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs lay s) :
    ∃ sf : State, GuardedRunsLe regions s sf 7 9 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.mem = s.mem ∧
      sf.getReg .x28 = BitVec.ofNat 64 lay.sbEnd ∧
      (∀ r, r ≠ .x28 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  have hkN := lay.hkN
  -- 1445: ADDI x31, x8, -1 -> k - 1
  obtain ⟨s1, r1, hpc1, hm1, hx31_1, hr1⟩ := step_addi_neg1_ex (regions := regions) (s := s)
    (idx := 1445) (rd := .x31) (rs1 := .x8) (a := k)
    (by omega) hpc dec_1445 hregs.hx8 hk1 (by unfold FP_N at hkN; omega) (by decide)
  -- 1446: MUL x28, x8, x31 -> k * (k - 1)
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_mul_nat_ex (regions := regions) (s := s1)
    (idx := 1446) (rd := .x28) (rs1 := .x8) (rs2 := .x31) (a := k) (b := k - 1)
    (by omega) hpc1 dec_1446 ((hr1 .x8 (by decide)).trans hregs.hx8) hx31_1 (by decide)
  -- 1447: SRLI x28, x28, 1 -> k * (k - 1) / 2
  have hkk1_lt : k * (k - 1) < 2 ^ 64 := by
    have hle : k ≤ 64 := hkN
    have hmul : k * (k - 1) ≤ 64 * 64 := Nat.mul_le_mul hle (by omega)
    omega
  obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_srli1_nat_ex (regions := regions) (s := s2)
    (idx := 1447) (rd := .x28) (rs1 := .x28) (a := k * (k - 1))
    (by omega) hpc2 dec_1447 hx28_2 hkk1_lt (by decide)
  -- 1448: ADDI x31, x0, 8 * FP_L_MU (272)
  obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_li_nat_ex (regions := regions) (s := s3)
    (idx := 1448) (rd := .x31) (rd_nat := 8 * FP_L_MU)
    (by omega) hpc3 dec_1448 (by decide) (by decide) (by decide)
  -- 1449: MUL x28, x28, x31 -> (k * (k - 1) / 2) * (8 * FP_L_MU)
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4)
    (idx := 1449) (rd := .x28) (rs1 := .x28) (rs2 := .x31)
    (a := k * (k - 1) / 2) (b := 8 * FP_L_MU)
    (by omega) hpc4 dec_1449 ((hr4 .x28 (by decide)).trans hx28_3) hx31_4 (by decide)
  -- 1450: ADD x28, x26, x28 -> lay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) = lay.sbEnd
  have hx26_5 : s5.getReg .x26 = BitVec.ofNat 64 lay.muBase :=
    (hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
      ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26))))
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
    (idx := 1450) (rd := .x28) (rs1 := .x26) (rs2 := .x28)
    (a := lay.muBase) (b := k * (k - 1) / 2 * (8 * FP_L_MU))
    (by omega) hpc5 dec_1450 hx26_5 hx28_5 (by decide)
  -- 1451: JALR x0, x30, 0
  have hx30_6 : s6.getReg .x30 = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans
      ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans hx30)))))
  obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_ret_reg_ex (regions := regions) (s := s6)
    (idx := 1451) (rs1 := .x30) (target := ret)
    (by omega) hpc6 dec_1451 hx30_6 hret
  have hrun := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
    (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)
  refine ⟨s7, hrun.mono (by omega) (by omega), hpc7,
    hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
    (hr7 .x28).trans hx28_6, fun r h28 h31 => ?_⟩
  exact (hr7 r).trans ((hr6 r h28).trans ((hr5 r h28).trans ((hr4 r h31).trans
    ((hr3 r h28).trans ((hr2 r h28).trans (hr1 r h31))))))

/-- Single-call wrapper for `JAL x30, lbl_get_bkz_base` at `idx` (`8` steps / `10` cycles total). -/
theorem call_get_bkz_base {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {s : State} {idx : Nat} {off : BitVec 21}
    (hk1 : 1 ≤ k) (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL .x30 off)))
    (htgt : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * lbl_get_bkz_base))
    (hregs : FPRegs lay s) :
    ∃ sf : State, GuardedRunsLe regions s sf 8 10 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      sf.mem = s.mem ∧
      sf.getReg .x28 = BitVec.ofNat 64 lay.sbEnd ∧
      (∀ r, r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx30_1, hr1⟩ := step_jal_ex (regions := regions) (s := s)
    (idx := idx) (rd := .x30) (target := lbl_get_bkz_base) (off := off)
    hidx hpc hdec htgt (by decide)
  have hregs1 : FPRegs lay s1 := FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hregs
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := run_get_bkz_base lay hk1 (by omega) hpc1 hx30_1 hregs1
  exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo r2).mono (by omega) (by omega),
    hpc2, hm2.trans hm1, hx28_2, fun r h28 h30 h31 => (hr2 r h28 h31).trans (hr1 r h30)⟩

-- =====================================================================
-- 4. Additional Arithmetic Helpers (`bi_mul_small`, shift-P word)
-- =====================================================================

/-- Exact signed `getS` result after `bi_mul_small` for nonnegative `m < 2^64` when product fits. -/
theorem getS_mul_small_of_mod {s s' : State} {dst pa L : Nat} {m : BitVec 64}
    (hL : 0 < L)
    (hmod : getU s' dst L = (getU s pa L * m.toNat) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L * (m.toNat : Int))
    (hhi : getS s pa L * (m.toNat : Int) < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L * (m.toNat : Int) := by
  have h1 := getS_sub_getU_mod s' dst L
  have h2 := getS_sub_getU_mod s pa L
  have h3 : ((getU s' dst L : Int) - (getU s pa L : Int) * (m.toNat : Int)) % (2 ^ (64 * L) : Int) = 0 := by
    rw [hmod]
    push_cast
    rw [Int.emod_def ((getU s pa L : Int) * (m.toNat : Int)) (2 ^ (64 * L) : Int)]
    have : (getU s pa L : Int) * (m.toNat : Int) -
        (2 ^ (64 * L) : Int) * ((getU s pa L : Int) * (m.toNat : Int) / (2 ^ (64 * L) : Int)) -
        (getU s pa L : Int) * (m.toNat : Int) =
        (2 ^ (64 * L) : Int) * (-((getU s pa L : Int) * (m.toNat : Int) / (2 ^ (64 * L) : Int))) := by ring
    rw [this]; exact Int.mul_emod_right _ _
  have hd : (getS s' dst L - getS s pa L * (m.toNat : Int)) % (2 ^ (64 * L) : Int) = 0 := by
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero h1
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero h2
    obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero h3
    have heq : getS s' dst L - getS s pa L * (m.toNat : Int) =
        (getS s' dst L - (getU s' dst L : Int)) -
        (getS s pa L - (getU s pa L : Int)) * (m.toNat : Int) +
        ((getU s' dst L : Int) - (getU s pa L : Int) * (m.toNat : Int)) := by ring
    rw [heq, hq1, hq2, hq3]
    have : (2 ^ (64 * L) : Int) * q1 - (2 ^ (64 * L) : Int) * q2 * (m.toNat : Int) +
        (2 ^ (64 * L) : Int) * q3 = (2 ^ (64 * L) : Int) * (q1 - q2 * (m.toNat : Int) + q3) := by ring
    rw [this]; exact Int.mul_emod_right _ _
  have hb := getS_bounds s' dst L hL
  exact eq_of_mod_pow64 hL hd hb.1 hb.2 hlo hhi

/-- Reading word `FP_P_WORDS` of an `FP_L_W`-limb signed integer whose `ediv 2^FP_P` fits in
`[-2^63, 2^63)` returns `BitVec.ofInt 64 (getS s ptr FP_L_W / 2 ^ FP_P)`! -/
theorem rdW_shift_P_eq {s : State} {ptr : Nat}
    (hlo : -(2 ^ 63 : Int) ≤ getS s ptr FP_L_W / (2 ^ FP_P : Int))
    (hhi : getS s ptr FP_L_W / (2 ^ FP_P : Int) < 2 ^ 63) :
    (rdW s (ptr + 8 * FP_P_WORDS)).toInt = getS s ptr FP_L_W / (2 ^ FP_P : Int) := by
  have hdiv : getS s (ptr + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) =
      getS s ptr FP_L_W / (2 ^ FP_P : Int) := by
    have h := getS_floor_div_pow2_eq (s := s) (ptr := ptr) (P_words := FP_P_WORDS) (M := FP_L_W) (by decide)
    have hPeq : 64 * FP_P_WORDS = FP_P := rfl
    rwa [hPeq] at h
  set q := ptr + 8 * FP_P_WORDS
  set M := FP_L_W - FP_P_WORDS
  have hM : 1 ≤ M := by decide
  have hmod1 : (getS s q M - (getU s q M : Int)) % (2 ^ (64 * M) : Int) = 0 := getS_sub_getU_mod s q M
  have hsplit : getU s q M = (rdW s q).toNat + 2 ^ 64 * getU s (q + 8) (M - 1) := by
    have h1 := getU_split s q 1 (M - 1)
    rw [show 1 + (M - 1) = M by omega] at h1
    rw [h1, getU_succ, getU_zero]; simp
  have hmod64 : (getS s q M - ((rdW s q).toNat : Int)) % (2 ^ 64 : Int) = 0 := by
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod1
    have hpow : (2 ^ (64 * M) : Int) = (2 ^ 64 : Int) * (2 ^ (64 * (M - 1)) : Int) := by
      rw [← pow_add]; congr 1
    have heq : getS s q M - ((rdW s q).toNat : Int) =
        (getS s q M - (getU s q M : Int)) + ((getU s q M : Int) - ((rdW s q).toNat : Int)) := by ring
    rw [heq, ht, hpow, hsplit]
    have hfac : (2 ^ 64 : Int) * (2 ^ (64 * (M - 1)) : Int) * t +
        ((((rdW s q).toNat + 2 ^ 64 * getU s (q + 8) (M - 1) : Nat) : Int) - ((rdW s q).toNat : Int)) =
        (2 ^ 64 : Int) * ((2 ^ (64 * (M - 1)) : Int) * t + (getU s (q + 8) (M - 1) : Int)) := by
      push_cast; ring
    rw [hfac]; exact Int.mul_emod_right _ _
  have htoInt_mod : ((rdW s q).toInt - ((rdW s q).toNat : Int)) % (2 ^ 64 : Int) = 0 := by
    rw [BitVec.toInt_eq_toNat_cond]
    split_ifs
    · simp
    · have hsub : (((rdW s q).toNat : Int) - ((2 ^ 64 : Nat) : Int)) - ((rdW s q).toNat : Int) =
          (2 ^ 64 : Int) * (-1) := by push_cast; ring
      rw [hsub]; exact Int.mul_emod_right _ _
  have hd : ((rdW s q).toInt - getS s q M) % (2 ^ 64 : Int) = 0 := by
    obtain ⟨t1, ht1⟩ := Int.dvd_of_emod_eq_zero htoInt_mod
    obtain ⟨t2, ht2⟩ := Int.dvd_of_emod_eq_zero hmod64
    have heq : (rdW s q).toInt - getS s q M =
        ((rdW s q).toInt - ((rdW s q).toNat : Int)) - (getS s q M - ((rdW s q).toNat : Int)) := by ring
    rw [heq, ht1, ht2, ← mul_sub]
    exact Int.mul_emod_right _ _
  have hbi_lo : -(2 ^ 63 : Int) ≤ (rdW s q).toInt := by
    have := BitVec.le_toInt (x := rdW s q); simpa using this
  have hbi_hi : (rdW s q).toInt < 2 ^ 63 := by
    have := BitVec.toInt_lt (x := rdW s q); simpa using this
  rw [← hdiv]
  exact eq_of_mod_pow64 (M := 1) (by decide) hd hbi_lo hbi_hi (by rw [hdiv]; exact hlo) (by rw [hdiv]; exact hhi)

end HermiteSVP.Gen
