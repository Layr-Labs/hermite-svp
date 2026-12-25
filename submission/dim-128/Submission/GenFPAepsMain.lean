import Submission.FPSlideDualArith64
import Submission.AepsDim128Schedules

/-!
# Verified End-to-End RV64IM `FP-AEPS25` Driver (`GenFPAepsMain`)

Complete end-to-end execution proof from `PC = 0` through `ECALL` (`PC = 3269`) for the
Compact 384-bit Fixed-Point Cholesky + Primal/Dual AEPS25 Recursive Schedule Engine (`dim-48`,
`Qmax = 16`, `γ = 560/100`):
1. `sd_prologue_part1` / `sd_prologue_part2` (`0, 3085..3170`): saves ABI header, initializes all
   12 `FPRegs`, `T_ONE := 1`, `SDPtrs`, `sd_sp := 0` (`HasSDStack dlay 0`), `dual_T_ONE := 1`.
2. `sd_in_c_loop` / `sd_in_i_loop` (`3171..3200`): transposes column-major `inBase` (`inL` limbs)
   into row-major `B` (`FP_L_B = 2` limbs).
3. `run_aeps_lp` (`3228..3248`): 4-ops-per-word flat-table primal+dual AEPS25 interpreter over the
   read-only data segment (`dataBase image = 2^64 - 2624`, `328` words), dispatching each op to
   `run_fp_direct_step` (`mode ∈ {0, 1}`, `2 ≤ c - a ≤ 16`) with per-`q` `nodeCapLLL (c - a)` and
   assembling `MonotoneExecOps (schedOps k) R_lll R_out`.
4. `run_fpaeps_core` (`0 -> 3249`): unified theorem covering `k = 1`, `2 ≤ k ≤ 31` (single
   primal `[0, min k 16)` block step), and `32 ≤ k ≤ 48` (certified DP-tree `schedTree k`).
5. `run_sd_out_and_halt` (`3249..3269 -> ECALL`): writes `R_out[0][0..k-1]` via `bi_sext` into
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
open HermiteSVP.MonotoneAeps HermiteSVP.AepsDim128Schedules

-- =====================================================================
-- 1. BitVec, Shift, Data-Segment & Packing Helpers
-- =====================================================================

private theorem bv64_slt_true_of_lt {a b : Nat} (hab : a < b) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true :=
  (bv64_slt_of_nat_lt63 (by omega) hb).mpr hab

private theorem bv64_slt_false_of_ge {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = false := by
  cases h : (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b)
  · rfl
  · exact absurd ((bv64_slt_of_nat_lt63 ha (by omega)).mp h) (by omega)

private theorem step_slli_bv_ex {regions : MemoryRegions} {s : State}
    {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6} {v : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 sh)))
    (hrs1 : s.getReg rs1 = v) (hrd0 : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v <<< sh.toNat ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := v <<< sh.toNat)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1]) hrd0
  simpa only [instructionCycles] using h

private theorem step_srli_bv_ex {regions : MemoryRegions} {s : State}
    {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6} {v : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 sh)))
    (hrs1 : s.getReg rs1 = v) (hrd0 : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v >>> sh.toNat ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := v >>> sh.toNat)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1]) hrd0
  simpa only [instructionCycles] using h

private theorem step_addi_bv_ex {regions : MemoryRegions} {s : State}
    {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12} {v : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (hrs1 : s.getReg rs1 = v) (hrd0 : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v + BitVec.signExtend 64 imm ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := v + BitVec.signExtend 64 imm)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr, signExtend12]; rw [hrs1]) hrd0
  simpa only [instructionCycles] using h

private theorem bv64_add_m69_eq {k : Nat} (hk69 : 69 ≤ k) (hk64 : k < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 (4027 : BitVec 12) = BitVec.ofNat 64 (k - 69) := by
  apply BitVec.eq_of_toNat_eq
  have hsext : (BitVec.signExtend 64 (4027 : BitVec 12)).toNat = 2 ^ 64 - 69 := by decide
  have hksub : k - 69 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hsext,
      Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hksub,
      show k + (2 ^ 64 - 69) = (k - 69) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hksub]

private theorem bv64_dataBase_two_steps :
    ((0 : BitVec 64) + BitVec.signExtend 64 (2356 : BitVec 12)) <<< (5 : BitVec 6).toNat =
      BitVec.ofNat 64 (dataBase image) := by
  rw [dataBase_eq]; decide

private theorem bv64_hdr_hi {st nops : Nat} (hst : st < 6960) (hn : nops < 65536) :
    BitVec.ofNat 64 (st * 65536 + nops) >>> (16 : BitVec 6).toNat = BitVec.ofNat 64 st := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (16 : BitVec 6).toNat = 16 by decide, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_hdr_lo {st nops : Nat} (hst : st < 6960) (hn : nops < 65536) :
    (BitVec.ofNat 64 (st * 65536 + nops) <<< (48 : BitVec 6).toNat) >>> (48 : BitVec 6).toNat =
      BitVec.ofNat 64 nops := by
  apply BitVec.eq_of_toNat_eq
  have hlt1 : st * 65536 + nops < 2 ^ 64 := by omega
  have hlt2 : nops < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (48 : BitVec 6).toNat = 48 by decide, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hmod : (st * 65536 + nops) * 2 ^ 48 % 2 ^ 64 = nops * 2 ^ 48 := by
    have h1 : (st * 65536 + nops) * 2 ^ 48 = nops * 2 ^ 48 + st * 2 ^ 64 := by ring
    have hlt48 : nops * 2 ^ 48 < 2 ^ 64 :=
      (Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos 48)).trans_eq (by norm_num)
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt48]
  rw [hmod, Nat.mul_div_cancel _ (Nat.two_pow_pos 48)]

private theorem schedHdr_st_lt_all :
    (List.range 60).all (fun i => decide ((schedHdr (69 + i)).1 < 6960)) = true := by decide

private theorem schedHdr_st_lt {k : Nat} (hk69 : 69 ≤ k) (hk128 : k ≤ 128) : (schedHdr k).1 < 6960 := by
  have h := List.all_eq_true.mp schedHdr_st_lt_all (k - 69) (List.mem_range.mpr (by omega))
  rw [show 69 + (k - 69) = k by omega] at h
  exact of_decide_eq_true h

/-- Valid packed SVP op for dimension `k`. -/
def OpValid (k : Nat) (op : SvpOp) : Prop :=
  2 ≤ op.c - op.a ∧ op.c - op.a ≤ 28 ∧ op.c ≤ k ∧ op.a < 128 ∧ op.c ≤ 128

private theorem packLane_pos_lt {k : Nat} {op : SvpOp} (hv : OpValid k op) :
    1 ≤ packLane op ∧ packLane op < 65536 := by
  rcases hv with ⟨h1, h2, h3, h4, h5⟩
  unfold packLane; split_ifs <;> omega

private theorem packChunk_lt {k : Nat} : ∀ (ls : List SvpOp),
    (∀ op ∈ ls, OpValid k op) → ls.length ≤ 4 → packChunk ls < 2 ^ (16 * ls.length) := by
  intro ls
  induction ls with
  | nil => intro _ _; simp [packChunk]
  | cons op rest ih =>
    intro hall hlen
    have hop := packLane_pos_lt (hall op (by simp))
    have hrest := ih (fun x hx => hall x (by simp [hx])) (by simp at hlen; omega)
    simp only [packChunk, List.length_cons]
    have hpow : 2 ^ (16 * (rest.length + 1)) = 65536 * 2 ^ (16 * rest.length) := by
      rw [show 16 * (rest.length + 1) = 16 + 16 * rest.length by omega, pow_add]; rfl
    rw [hpow]; omega

private theorem packChunk_cons_lt64 {k : Nat} {op : SvpOp} {tail : List SvpOp}
    (hop : OpValid k op) (htail : ∀ t ∈ tail, OpValid k t) (hlen : tail.length ≤ 3) :
    packChunk (op :: tail) < 2 ^ 64 := by
  have h := packChunk_lt (op :: tail) (fun x hx => by
    simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hop; exact htail x hx) (by simp; omega)
  have hpow : 2 ^ (16 * (op :: tail).length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by simp; omega)
  exact lt_of_lt_of_le h hpow

private theorem packChunk_cons_ne_zero {k : Nat} {op : SvpOp} {tail : List SvpOp}
    (hop : OpValid k op) (htail : ∀ t ∈ tail, OpValid k t) (hlen : tail.length ≤ 3) :
    BitVec.ofNat 64 (packChunk (op :: tail)) ≠ (0 : BitVec 64) := by
  intro h
  have h1 := congrArg BitVec.toNat h
  have hlt := packChunk_cons_lt64 hop htail hlen
  have hpl := (packLane_pos_lt hop).1
  have hpc : packChunk (op :: tail) = packLane op + 65536 * packChunk tail := rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (0 : BitVec 64).toNat = 0 by decide, hpc] at h1
  omega

private theorem packChunk_shift_tail {k : Nat} {op : SvpOp} {tail : List SvpOp}
    (hop : OpValid k op) (htail : ∀ t ∈ tail, OpValid k t) (hlen : tail.length ≤ 3) :
    BitVec.ofNat 64 (packChunk (op :: tail)) >>> (16 : BitVec 6).toNat = BitVec.ofNat 64 (packChunk tail) := by
  have hlt := packChunk_cons_lt64 hop htail hlen
  have hpl := (packLane_pos_lt hop).2
  have hlt_t : packChunk tail < 2 ^ 64 := lt_of_lt_of_le (packChunk_lt tail htail (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (16 : BitVec 6).toNat = 16 by decide, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt_t]
  have hpc : packChunk (op :: tail) = packLane op + 65536 * packChunk tail := rfl
  rw [hpc, show (2 : Nat) ^ 16 = 65536 by decide]
  omega

private theorem packChunk_extract_mode {k : Nat} {op : SvpOp} {tail : List SvpOp}
    (hop : OpValid k op) (htail : ∀ t ∈ tail, OpValid k t) (hlen : tail.length ≤ 3) :
    (BitVec.ofNat 64 (packChunk (op :: tail)) <<< (48 : BitVec 6).toNat) >>> (62 : BitVec 6).toNat =
      BitVec.ofNat 64 (if op.isDual then 1 else 0) := by
  have hlt := packChunk_cons_lt64 hop htail hlen
  have hpl := (packLane_pos_lt hop).2
  rcases hop with ⟨h2, _, _, ha, hc⟩
  have hlt_m : (if op.isDual then 1 else 0) < 2 ^ 64 := by split_ifs <;> decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (48 : BitVec 6).toNat = 48 by decide, show (62 : BitVec 6).toNat = 62 by decide,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt_m]
  have hpc : packChunk (op :: tail) = packLane op + 65536 * packChunk tail := rfl
  have hmod : packChunk (op :: tail) * 2 ^ 48 % 2 ^ 64 = packLane op * 2 ^ 48 := by
    have h1 : packChunk (op :: tail) * 2 ^ 48 = packLane op * 2 ^ 48 + packChunk tail * 2 ^ 64 := by
      rw [hpc]; ring
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hpl_eq : packLane op = (if op.isDual then 1 else 0) * 16384 + op.a * 128 + (op.c - 1) := by
    unfold packLane; split_ifs <;> omega
  rw [hmod, show (2 : Nat) ^ 62 = 2 ^ 48 * 16384 by decide, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by decide), hpl_eq]
  split_ifs <;> omega

private theorem packChunk_extract_a {k : Nat} {op : SvpOp} {tail : List SvpOp}
    (hop : OpValid k op) (htail : ∀ t ∈ tail, OpValid k t) (hlen : tail.length ≤ 3) :
    (BitVec.ofNat 64 (packChunk (op :: tail)) <<< (50 : BitVec 6).toNat) >>> (57 : BitVec 6).toNat =
      BitVec.ofNat 64 op.a := by
  have hlt := packChunk_cons_lt64 hop htail hlen
  rcases hop with ⟨h2, _, _, ha, hc⟩
  have hlt_a : op.a < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (50 : BitVec 6).toNat = 50 by decide, show (57 : BitVec 6).toNat = 57 by decide,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt_a]
  have hpc : packChunk (op :: tail) =
      (if op.isDual then 1 else 0) * 16384 + op.a * 128 + (op.c - 1) + 65536 * packChunk tail := by
    simp only [packChunk, packLane]; split_ifs <;> omega
  have hmod : packChunk (op :: tail) * 2 ^ 50 % 2 ^ 64 = (op.a * 128 + (op.c - 1)) * 2 ^ 50 := by
    have h1 : packChunk (op :: tail) * 2 ^ 50 =
        (op.a * 128 + (op.c - 1)) * 2 ^ 50 + ((if op.isDual then 1 else 0) + 4 * packChunk tail) * 2 ^ 64 := by
      rw [hpc]; ring
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, show (2 : Nat) ^ 57 = 2 ^ 50 * 128 by decide, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by decide)]
  omega

private theorem packChunk_extract_c_sub1 {k : Nat} {op : SvpOp} {tail : List SvpOp}
    (hop : OpValid k op) (htail : ∀ t ∈ tail, OpValid k t) (hlen : tail.length ≤ 3) :
    (BitVec.ofNat 64 (packChunk (op :: tail)) <<< (57 : BitVec 6).toNat) >>> (57 : BitVec 6).toNat =
      BitVec.ofNat 64 (op.c - 1) := by
  have hlt := packChunk_cons_lt64 hop htail hlen
  rcases hop with ⟨h2, _, _, ha, hc⟩
  have hlt_c : op.c - 1 < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (57 : BitVec 6).toNat = 57 by decide, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt_c]
  have hpc : packChunk (op :: tail) =
      (if op.isDual then 1 else 0) * 16384 + op.a * 128 + (op.c - 1) + 65536 * packChunk tail := by
    simp only [packChunk, packLane]; split_ifs <;> omega
  have hmod : packChunk (op :: tail) * 2 ^ 57 % 2 ^ 64 = (op.c - 1) * 2 ^ 57 := by
    have h1 : packChunk (op :: tail) * 2 ^ 57 =
        (op.c - 1) * 2 ^ 57 + ((if op.isDual then 1 else 0) * 128 + op.a + 512 * packChunk tail) * 2 ^ 64 := by
      rw [hpc]; ring
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, Nat.mul_div_cancel _ (by decide)]

private theorem bBase_add_le_db_main {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : dlay.bBase + k * dlay.bStride ≤ dlay.db := by
  have he := dlay.enumEnd_eq
  simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega

private theorem directStepMod_lt_sdEnd {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat} (h : DirectStepMod dlay a) :
    a < dlay.sdEnd := by
  have h1 := dlay.sdEnd_eq; have h2 := dlay.dualEb_eq; have h3 := dlay.enumEnd_eq; have h4 := dlay.sbEnd_eq
  have hord : dlay.sb + 96 ≤ dlay.slot 20 ∧ dlay.slot 20 ≤ dlay.db ∧
      dlay.db + 416 = dlay.uBase ∧ dlay.uBase ≤ dlay.dualSlot 20 ∧ dlay.dualSlot 20 ≤ dlay.sdEnd := by
    have hdu : 32 + 21 * FP_L_W ≤ sdDualFPWords := by unfold sdDualFPWords; omega
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPSlideDualLayout.db, h3, EnumLayout.eb, h4, FPLayout.slot, FPLayout.tb]; omega,
            rfl,
            by simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb]; omega,
            by simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb,
              FPSlideDualLayout.uBase] at h1 h2 ⊢; omega⟩
  unfold DirectStepMod DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr InRange at h
  rcases h with h | h | h | h | (h | h) | h | h <;> omega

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

/-- Dummy stack frame array (unused at `sp = 0`). -/
def sdDummyFrs : Fin 2 → SDBoundaries :=
  fun _ => ⟨0, 0, 0, by decide, by decide, by decide⟩

-- =====================================================================
-- 2. Exact Cycle Budgets for `FP-AEPS25` (`dim-48`, `Qmax = 16`)
-- =====================================================================

def cySDPrologue : Nat :=
  160 + 2 * (10 + 6 * FP_L_W)

def cySDIn (k inL : Nat) : Nat :=
  k * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) + 2

def cySDOut (k outL : Nat) : Nat :=
  k * (28 + (7 + 9 * max FP_L_B outL)) + 5

def cyAepsStep (k maxSwaps BuP BuD : Nat) (nodeCap : Nat → Nat) (op : SvpOp) : Nat :=
  46 + cyDirectStep k (op.c - op.a) maxSwaps BuP BuD (nodeCap (op.c - op.a))

def cyAepsOps (k maxSwaps BuP BuD : Nat) (nodeCap : Nat → Nat) : List SvpOp → Nat
  | [] => 25
  | op :: ops => cyAepsStep k maxSwaps BuP BuD nodeCap op + cyAepsOps k maxSwaps BuP BuD nodeCap ops

def cyFPAepsCore (k inL maxSwaps BuP BuD : Nat) (nodeCap : Nat → Nat) : Nat :=
  cySDPrologue + cySDIn k inL + (6 + cyFPLLL k (2 * maxSwaps + k)) +
  (if k < 69 then
    25 + cyDirectStep k (min k 28) maxSwaps BuP BuD (nodeCap (min k 28))
  else
    40 + cyAepsOps k maxSwaps BuP BuD nodeCap (schedOps k))

def cyFPAepsMain (k inL outL maxSwaps BuP BuD : Nat) (nodeCap : Nat → Nat) : Nat :=
  cyFPAepsCore k inL maxSwaps BuP BuD nodeCap + cySDOut k outL + 5

-- =====================================================================
-- 3. Prologue (`PC 0`, `3085..3170` -> `lbl_db_in_i = 3171`)
-- =====================================================================

private theorem sd_prologue_part1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s0 : State}
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dlay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dlay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 dlay.sb) :
    ∃ s1 : State, GuardedRunsLe regions s0 s1 (48 + 6 * FP_L_W) (48 + 6 * FP_L_W) ∧
      s1.pc = BitVec.ofNat 64 (4096 + 4 * 3114) ∧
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
  obtain ⟨m0, rm0, hpcm0, hmm0, hrm0⟩ := step_j_ex (regions := regions) (idx := 0) (target := 3085)
    (by omega) hpc dec_0 (pc_jal_fwd (idx := 0) (off := 12340) (target := 3085) (by decide) (by omega))
  obtain ⟨m1, rm1, hpcm1, hmm1, hx21_1, hrm1⟩ := step_addi_nat_ex (regions := regions) (idx := 3085) (rd := .x21) (off := 0)
    (by omega) hpcm0 dec_3085 ((hrm0 .x15).trans hx15) (by decide) rfl (by decide)
  have hx21_1' : m1.getReg .x21 = BitVec.ofNat 64 dlay.sb := by simpa using hx21_1
  obtain ⟨m2, rm2, hpcm2, hwr2, hfr2, hrm2⟩ := step_sd_ex (idx := 3086) (addr := dlay.sb + 112)
    (by omega) hpcm1 dec_3086
    (by rw [hx21_1', show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    hs112w.1 hs112w.2.1 hs112w.2.2
  obtain ⟨m3, rm3, hpcm3, hwr3, hfr3, hrm3⟩ := step_sd_ex (idx := 3087) (addr := dlay.sb + 120)
    (by omega) hpcm2 dec_3087
    (by rw [hrm2 .x21, hx21_1', show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    hs120w.1 hs120w.2.1 hs120w.2.2
  obtain ⟨m4, rm4, hpcm4, hwr4, hfr4, hrm4⟩ := step_sd_ex (idx := 3088) (addr := dlay.sb + 96)
    (by omega) hpcm3 dec_3088
    (by rw [hrm3 .x21, hrm2 .x21, hx21_1', show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hs96w.1 hs96w.2.1 hs96w.2.2
  obtain ⟨m5, rm5, hpcm5, hwr5, hfr5, hrm5⟩ := step_sd_ex (idx := 3089) (addr := dlay.sb + 104)
    (by omega) hpcm4 dec_3089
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
  obtain ⟨n1, rn1, hpcn1, hmn1, hx8_n1, hrn1⟩ := step_addi_nat_ex (regions := regions) (idx := 3090) (rd := .x8) (off := 0)
    (by omega) hpcm5 dec_3090 hx12_5 (by decide) rfl (by decide)
  have hx8_n1' : n1.getReg .x8 = BitVec.ofNat 64 k := by simpa using hx8_n1
  obtain ⟨n2, rn2, hpcn2, hmn2, hx9_n2, hrn2⟩ := step_li_nat_ex (regions := regions) (idx := 3091) (rd := .x9) (rd_nat := FP_L_W)
    (by omega) hpcn1 dec_3091 (by decide) (by unfold FP_L_W; decide) (by decide)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx18_n3, hrn3⟩ := step_li_nat_ex (regions := regions) (idx := 3092) (rd := .x18) (rd_nat := 8 * FP_L_W)
    (by omega) hpcn2 dec_3092 (by decide) (by unfold FP_L_W; decide) (by decide)
  obtain ⟨n4, rn4, hpcn4, hmn4, hx22_n4, hrn4⟩ := step_addi_nat_ex (regions := regions) (idx := 3093) (rd := .x22) (off := 256)
    (by omega) hpcn3 dec_3093 ((hrn3 .x21 (by decide)).trans ((hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans hx21_5)))
    (by decide) rfl (by decide)
  obtain ⟨n5, rn5, hpcn5, hmn5, hx5_n5, hrn5⟩ := step_li_nat_ex (regions := regions) (idx := 3094) (rd := .x5) (rd_nat := 21)
    (by omega) hpcn4 dec_3094 (by decide) rfl (by decide)
  obtain ⟨n6, rn6, hpcn6, hmn6, hx5_n6, hrn6⟩ := step_mul_nat_ex (regions := regions) (idx := 3095) (rd := .x5)
    (by omega) hpcn5 dec_3095 hx5_n5
    ((hrn5 .x18 (by decide)).trans ((hrn4 .x18 (by decide)).trans hx18_n3)) (by decide)
  obtain ⟨n7, rn7, hpcn7, hmn7, hx19_n7, hrn7⟩ := step_add_nat_ex (regions := regions) (idx := 3096) (rd := .x19)
    (by omega) hpcn6 dec_3096
    ((hrn6 .x22 (by decide)).trans ((hrn5 .x22 (by decide)).trans hx22_n4)) hx5_n6 (by decide)
  obtain ⟨n8, rn8, hpcn8, hmn8, hx6_n8, hrn8⟩ := step_li_nat_ex (regions := regions) (idx := 3097) (rd := .x6) (rd_nat := 8 * FP_L_B)
    (by omega) hpcn7 dec_3097 (by decide) (by unfold FP_L_B; decide) (by decide)
  have hx8_n8 : n8.getReg .x8 = BitVec.ofNat 64 k :=
    (hrn8 .x8 (by decide)).trans ((hrn7 .x8 (by decide)).trans ((hrn6 .x8 (by decide)).trans
      ((hrn5 .x8 (by decide)).trans ((hrn4 .x8 (by decide)).trans ((hrn3 .x8 (by decide)).trans
        ((hrn2 .x8 (by decide)).trans hx8_n1'))))))
  obtain ⟨n9, rn9, hpcn9, hmn9, hx27_n9, hrn9⟩ := step_mul_nat_ex (regions := regions) (idx := 3098) (rd := .x27)
    (by omega) hpcn8 dec_3098 hx8_n8 hx6_n8 (by decide)
  have hx27_n9' : n9.getReg .x27 = BitVec.ofNat 64 dlay.bStride := by
    rw [hx27_n9]; congr 1; simp only [FPLayout.bStride]; ring
  obtain ⟨n10, rn10, hpcn10, hmn10, hx7_n10, hrn10⟩ := step_mul_nat_ex (regions := regions) (idx := 3099) (rd := .x7)
    (by omega) hpcn9 dec_3099 ((hrn9 .x8 (by decide)).trans hx8_n8) hx27_n9' (by decide)
  obtain ⟨n11, rn11, hpcn11, hmn11, hx20_n11, hrn11⟩ := step_add_nat_ex (regions := regions) (idx := 3100) (rd := .x20)
    (by omega) hpcn10 dec_3100
    ((hrn10 .x19 (by decide)).trans ((hrn9 .x19 (by decide)).trans ((hrn8 .x19 (by decide)).trans hx19_n7)))
    hx7_n10 (by decide)
  obtain ⟨n12, rn12, hpcn12, hmn12, hx28_n12, hrn12⟩ := step_li_nat_ex (regions := regions) (idx := 3101) (rd := .x28) (rd_nat := 8 * FP_L_BTMP)
    (by omega) hpcn11 dec_3101 (by decide) (by unfold FP_L_BTMP; decide) (by decide)
  have hx8_n12 : n12.getReg .x8 = BitVec.ofNat 64 k :=
    (hrn12 .x8 (by decide)).trans ((hrn11 .x8 (by decide)).trans ((hrn10 .x8 (by decide)).trans
      ((hrn9 .x8 (by decide)).trans hx8_n8)))
  obtain ⟨n13, rn13, hpcn13, hmn13, hx28_n13, hrn13⟩ := step_mul_nat_ex (regions := regions) (idx := 3102) (rd := .x28)
    (by omega) hpcn12 dec_3102 hx8_n12 hx28_n12 (by decide)
  obtain ⟨n14, rn14, hpcn14, hmn14, hx23_n14, hrn14⟩ := step_add_nat_ex (regions := regions) (idx := 3103) (rd := .x23)
    (by omega) hpcn13 dec_3103 ((hrn13 .x20 (by decide)).trans ((hrn12 .x20 (by decide)).trans hx20_n11)) hx28_n13 (by decide)
  have hx18_n14 : n14.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrn14 .x18 (by decide)).trans ((hrn13 .x18 (by decide)).trans ((hrn12 .x18 (by decide)).trans
      ((hrn11 .x18 (by decide)).trans ((hrn10 .x18 (by decide)).trans ((hrn9 .x18 (by decide)).trans
        ((hrn8 .x18 (by decide)).trans ((hrn7 .x18 (by decide)).trans ((hrn6 .x18 (by decide)).trans
          ((hrn5 .x18 (by decide)).trans ((hrn4 .x18 (by decide)).trans hx18_n3))))))))))
  obtain ⟨n15, rn15, hpcn15, hmn15, hx29_n15, hrn15⟩ := step_mul_nat_ex (regions := regions) (idx := 3104) (rd := .x29)
    (by omega) hpcn14 dec_3104
    ((hrn14 .x8 (by decide)).trans ((hrn13 .x8 (by decide)).trans hx8_n12)) hx18_n14 (by decide)
  obtain ⟨n16, rn16, hpcn16, hmn16, hx24_n16, hrn16⟩ := step_add_nat_ex (regions := regions) (idx := 3105) (rd := .x24)
    (by omega) hpcn15 dec_3105 ((hrn15 .x23 (by decide)).trans hx23_n14) hx29_n15 (by decide)
  obtain ⟨n17, rn17, hpcn17, hmn17, hx25_n17, hrn17⟩ := step_add_nat_ex (regions := regions) (idx := 3106) (rd := .x25)
    (by omega) hpcn16 dec_3106 hx24_n16 ((hrn16 .x29 (by decide)).trans hx29_n15) (by decide)
  obtain ⟨n18, rn18, hpcn18, hmn18, hx26_n18, hrn18⟩ := step_add_nat_ex (regions := regions) (idx := 3107) (rd := .x26)
    (by omega) hpcn17 dec_3107 hx25_n17 ((hrn17 .x29 (by decide)).trans ((hrn16 .x29 (by decide)).trans hx29_n15)) (by decide)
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
  obtain ⟨t0, rt0, hpct0, hmt0, hx10_t0, hrt0⟩ := step_li_nat_ex (regions := regions) (idx := 3108) (rd := .x10) (rd_nat := 20)
    (by omega) hpcn18 dec_3108 (by decide) rfl (by decide)
  obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ := step_mul_nat_ex (regions := regions) (idx := 3109) (rd := .x10)
    (by omega) hpct0 dec_3109 hx10_t0 ((hrt0 .x18 (by decide)).trans hregs_n18.hx18) (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx10_t2, hrt2⟩ := step_add_nat_ex (regions := regions) (idx := 3110) (rd := .x10)
    (by omega) hpct1 dec_3110 ((hrt1 .x22 (by decide)).trans ((hrt0 .x22 (by decide)).trans hregs_n18.hx22)) hx10_t1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx11_t3, hrt3⟩ := step_li_nat_ex (regions := regions) (idx := 3111) (rd := .x11) (rd_nat := 1)
    (by omega) hpct2 dec_3111 (by decide) rfl (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx12_t4, hrt4⟩ := step_addi_nat_ex (regions := regions) (idx := 3112) (rd := .x12) (off := 0)
    (by omega) hpct3 dec_3112
    ((hrt3 .x9 (by decide)).trans ((hrt2 .x9 (by decide)).trans ((hrt1 .x9 (by decide)).trans ((hrt0 .x9 (by decide)).trans hregs_n18.hx9))))
    (by decide) rfl (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx1_t5, hrt5⟩ := step_jal_ex (regions := regions) (idx := 3113) (target := lbl_bi_set_i64)
    (by omega) hpct4 dec_3113
    (pc_jal_bwd (idx := 3113) (off := 2085136) (target := 109) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64]))
    (by decide)
  have hm_t5_m5 : t5.mem = m5.mem :=
    hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans (hmt0.trans hm_n18_m5)))))
  have hregs_t5 : FPRegs dlay.toFPLayout t5 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrt5 r hne.2.2.2).trans ((hrt4 r hne.2.2.1).trans ((hrt3 r hne.2.1).trans
      ((hrt2 r hne.1).trans ((hrt1 r hne.1).trans (hrt0 r hne.1)))))) hregs_n18
  obtain ⟨sf, rsf, hpcsf, hreg_sf, hmem_sf, hval_sf⟩ := run_bi_set_i64 (regions := regions) (s := t5)
    (dst := dlay.slot 20) (L := FP_L_W) (ret := 3114) (val := BitVec.ofNat 64 1)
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
    (hpc : s1.pc = BitVec.ofNat 64 (4096 + 4 * 3114))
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
  obtain ⟨c0, rc0, hpcc0, hmc0, hregs_c0, hx5_c0, _⟩ := call_load_db dlay (idx := 3114) (by omega) hpc dec_3114
    (pc_jal_bwd (idx := 3114) (off := 2092324) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
  obtain ⟨c1, rc1, hpcc1, hwc1, hfc1, hrc1⟩ := step_sd_ex (idx := 3115) (addr := dlay.db + 112)
    (by omega) hpcc0 dec_3115 (by rw [hx5_c0, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 14 (by decide)).1 (hdb_word 14 (by decide)).2.1 (hdb_word 14 (by decide)).2.2
  obtain ⟨c2, rc2, hpcc2, hwc2, hfc2, hrc2⟩ := step_sd_ex (idx := 3116) (addr := dlay.db + 120)
    (by omega) hpcc1 dec_3116 (by rw [hrc1 .x5, hx5_c0, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 15 (by decide)).1 (hdb_word 15 (by decide)).2.1 (hdb_word 15 (by decide)).2.2
  obtain ⟨c3, rc3, hpcc3, hwc3, hfc3, hrc3⟩ := step_sd_ex (idx := 3117) (addr := dlay.db + 128)
    (by omega) hpcc2 dec_3117 (by rw [hrc2 .x5, hrc1 .x5, hx5_c0, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 16 (by decide)).1 (hdb_word 16 (by decide)).2.1 (hdb_word 16 (by decide)).2.2
  obtain ⟨c4, rc4, hpcc4, hwc4, hfc4, hrc4⟩ := step_sd_ex (idx := 3118) (addr := dlay.db + 136)
    (by omega) hpcc3 dec_3118 (by rw [hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 17 (by decide)).1 (hdb_word 17 (by decide)).2.1 (hdb_word 17 (by decide)).2.2
  obtain ⟨c5, rc5, hpcc5, hwc5, hfc5, hrc5⟩ := step_sd_ex (idx := 3119) (addr := dlay.db + 144)
    (by omega) hpcc4 dec_3119 (by rw [hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 18 (by decide)).1 (hdb_word 18 (by decide)).2.1 (hdb_word 18 (by decide)).2.2
  obtain ⟨c6, rc6, hpcc6, hwc6, hfc6, hrc6⟩ := step_sd_ex (idx := 3120) (addr := dlay.db + 152)
    (by omega) hpcc5 dec_3120 (by rw [hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 19 (by decide)).1 (hdb_word 19 (by decide)).2.1 (hdb_word 19 (by decide)).2.2
  obtain ⟨c7, rc7, hpcc7, hwc7, hfc7, hrc7⟩ := step_sd_ex (idx := 3121) (addr := dlay.db + 160)
    (by omega) hpcc6 dec_3121 (by rw [hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (160 : BitVec 12) = BitVec.ofNat 12 160 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 20 (by decide)).1 (hdb_word 20 (by decide)).2.1 (hdb_word 20 (by decide)).2.2
  obtain ⟨c8, rc8, hpcc8, hwc8, hfc8, hrc8⟩ := step_sd_ex (idx := 3122) (addr := dlay.db + 168)
    (by omega) hpcc7 dec_3122 (by rw [hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (168 : BitVec 12) = BitVec.ofNat 12 168 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 21 (by decide)).1 (hdb_word 21 (by decide)).2.1 (hdb_word 21 (by decide)).2.2
  obtain ⟨c9, rc9, hpcc9, hwc9, hfc9, hrc9⟩ := step_sd_ex (idx := 3123) (addr := dlay.db + 176)
    (by omega) hpcc8 dec_3123 (by rw [hrc8 .x5, hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (176 : BitVec 12) = BitVec.ofNat 12 176 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 22 (by decide)).1 (hdb_word 22 (by decide)).2.1 (hdb_word 22 (by decide)).2.2
  obtain ⟨c10, rc10, hpcc10, hwc10, hfc10, hrc10⟩ := step_sd_ex (idx := 3124) (addr := dlay.db + 184)
    (by omega) hpcc9 dec_3124 (by rw [hrc9 .x5, hrc8 .x5, hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (184 : BitVec 12) = BitVec.ofNat 12 184 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 23 (by decide)).1 (hdb_word 23 (by decide)).2.1 (hdb_word 23 (by decide)).2.2
  obtain ⟨c11, rc11, hpcc11, hwc11, hfc11, hrc11⟩ := step_sd_ex (idx := 3125) (addr := dlay.db + 192)
    (by omega) hpcc10 dec_3125 (by rw [hrc10 .x5, hrc9 .x5, hrc8 .x5, hrc7 .x5, hrc6 .x5, hrc5 .x5, hrc4 .x5, hrc3 .x5, hrc2 .x5, hrc1 .x5, hx5_c0, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)])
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
  obtain ⟨e1, re1, hpce1, hme1, hx6_e1, hre1⟩ := step_addi_neg1_ex (regions := regions) (idx := 3126)
    (by omega) hpcc11 dec_3126 hregs_c11.hx8 hk1 (by unfold FP_N at hkN; omega) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx6_e2, hre2⟩ := step_mul_nat_ex (regions := regions) (idx := 3127) (rd := .x6)
    (by omega) hpce1 dec_3127 ((hre1 .x8 (by decide)).trans hregs_c11.hx8) hx6_e1 (by decide)
  have hkk1_lt : k * (k - 1) < 2 ^ 64 := by
    have : k * (k - 1) ≤ FP_N * FP_N := Nat.mul_le_mul hkN (by omega)
    unfold FP_N at this; omega
  obtain ⟨e3, re3, hpce3, hme3, hx6_e3, hre3⟩ := step_srli1_nat_ex (regions := regions) (idx := 3128) (rd := .x6)
    (by omega) hpce2 dec_3128 hx6_e2 hkk1_lt (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx7_e4, hre4⟩ := step_li_nat_ex (regions := regions) (idx := 3129) (rd := .x7) (rd_nat := 8 * FP_L_MU)
    (by omega) hpce3 dec_3129 (by decide) (by unfold FP_L_MU; decide) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx6_e5, hre5⟩ := step_mul_nat_ex (regions := regions) (idx := 3130) (rd := .x6)
    (by omega) hpce4 dec_3130 ((hre4 .x6 (by decide)).trans hx6_e3) hx7_e4 (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx6_e6, hre6⟩ := step_add_nat_ex (regions := regions) (idx := 3131) (rd := .x6)
    (by omega) hpce5 dec_3131
    ((hre5 .x26 (by decide)).trans ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans
      ((hre2 .x26 (by decide)).trans ((hre1 .x26 (by decide)).trans hregs_c11.hx26))))) hx6_e5 (by decide)
  have hx5_e6 : e6.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hre6 .x5 (by decide)).trans ((hre5 .x5 (by decide)).trans ((hre4 .x5 (by decide)).trans
      ((hre3 .x5 (by decide)).trans ((hre2 .x5 (by decide)).trans ((hre1 .x5 (by decide)).trans
        ((hrc11_0 .x5).trans hx5_c0))))))
  obtain ⟨e7, re7, hpce7, hwe7, hfe7, hre7⟩ := step_sd_ex (idx := 3132) (addr := dlay.db + 104)
    (by omega) hpce6 dec_3132 (by rw [hx5_e6, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 13 (by decide)).1 (hdb_word 13 (by decide)).2.1 (hdb_word 13 (by decide)).2.2
  have hwe7' : rdW e7 (dlay.db + 104) = BitVec.ofNat 64 dlay.eb := by
    rw [hwe7, hx6_e6]; rfl
  have hx5_e7 : e7.getReg .x5 = BitVec.ofNat 64 dlay.db := (hre7 .x5).trans hx5_e6
  have hx18_e7 : e7.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hre7 .x18).trans ((hre6 .x18 (by decide)).trans ((hre5 .x18 (by decide)).trans ((hre4 .x18 (by decide)).trans
      ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_c11.hx18))))))
  obtain ⟨d1, rd1, hpcd1, hmd1, hx7_d1, hrd1⟩ := step_addi_nat_ex (regions := regions) (idx := 3133) (rd := .x7) (off := 416)
    (by omega) hpce7 dec_3133 hx5_e7 (by decide) rfl (by decide)
  obtain ⟨d2, rd2, hpcd2, hwd2, hfd2, hrd2⟩ := step_sd_ex (idx := 3134) (addr := dlay.db + 64)
    (by omega) hpcd1 dec_3134 (by rw [hrd1 .x5 (by decide), hx5_e7, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 8 (by decide)).1 (hdb_word 8 (by decide)).2.1 (hdb_word 8 (by decide)).2.2
  obtain ⟨d3, rd3, hpcd3, hmd3, hx7_d3, hrd3⟩ := step_addi_nat_ex (regions := regions) (idx := 3135) (rd := .x7) (off := 16 * FP_MAX_Q)
    (by omega) hpcd2 dec_3135 ((hrd2 .x7).trans hx7_d1) (by decide) (by unfold FP_MAX_Q; decide) (by decide)
  obtain ⟨d4, rd4, hpcd4, hwd4, hfd4, hrd4⟩ := step_sd_ex (idx := 3136) (addr := dlay.db + 72)
    (by omega) hpcd3 dec_3136 (by rw [hrd3 .x5 (by decide), hrd2 .x5, hrd1 .x5 (by decide), hx5_e7, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 9 (by decide)).1 (hdb_word 9 (by decide)).2.1 (hdb_word 9 (by decide)).2.2
  obtain ⟨d5, rd5, hpcd5, hmd5, hx7_d5, hrd5⟩ := step_addi_nat_ex (regions := regions) (idx := 3137) (rd := .x7) (off := 256)
    (by omega) hpcd4 dec_3137 ((hrd4 .x7).trans hx7_d3) (by decide) rfl (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx28_d6, hrd6⟩ := step_li_nat_ex (regions := regions) (idx := 3138) (rd := .x28) (rd_nat := 21)
    (by omega) hpcd5 dec_3138 (by decide) rfl (by decide)
  have hx18_d6 : d6.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18).trans
      ((hrd3 .x18 (by decide)).trans ((hrd2 .x18).trans ((hrd1 .x18 (by decide)).trans hx18_e7)))))
  obtain ⟨d7, rd7, hpcd7, hmd7, hx28_d7, hrd7⟩ := step_mul_nat_ex (regions := regions) (idx := 3139) (rd := .x28)
    (by omega) hpcd6 dec_3139 hx28_d6 hx18_d6 (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx7_d8, hrd8⟩ := step_add_nat_ex (regions := regions) (idx := 3140) (rd := .x7)
    (by omega) hpcd7 dec_3140 ((hrd7 .x7 (by decide)).trans ((hrd6 .x7 (by decide)).trans hx7_d5)) hx28_d7 (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx28_d9, hrd9⟩ := step_li_nat_ex (regions := regions) (idx := 3141) (rd := .x28) (rd_nat := FP_MAX_Q)
    (by omega) hpcd8 dec_3141 (by decide) (by unfold FP_MAX_Q; decide) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx29_d10, hrd10⟩ := step_li_nat_ex (regions := regions) (idx := 3142) (rd := .x29) (rd_nat := 8 * FP_L_B)
    (by omega) hpcd9 dec_3142 (by decide) (by unfold FP_L_B; decide) (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx29_d11, hrd11⟩ := step_mul_nat_ex (regions := regions) (idx := 3143) (rd := .x29)
    (by omega) hpcd10 dec_3143 ((hrd10 .x28 (by decide)).trans hx28_d9) hx29_d10 (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx29_d12, hrd12⟩ := step_mul_nat_ex (regions := regions) (idx := 3144) (rd := .x29)
    (by omega) hpcd11 dec_3144 ((hrd11 .x28 (by decide)).trans ((hrd10 .x28 (by decide)).trans hx28_d9)) hx29_d11 (by decide)
  obtain ⟨d13, rd13, hpcd13, hmd13, hx7_d13, hrd13⟩ := step_add_nat_ex (regions := regions) (idx := 3145) (rd := .x7)
    (by omega) hpcd12 dec_3145
    ((hrd12 .x7 (by decide)).trans ((hrd11 .x7 (by decide)).trans ((hrd10 .x7 (by decide)).trans ((hrd9 .x7 (by decide)).trans hx7_d8))))
    hx29_d12 (by decide)
  obtain ⟨d14, rd14, hpcd14, hmd14, hx29_d14, hrd14⟩ := step_li_nat_ex (regions := regions) (idx := 3146) (rd := .x29) (rd_nat := 8 * FP_L_BTMP)
    (by omega) hpcd13 dec_3146 (by decide) (by unfold FP_L_BTMP; decide) (by decide)
  have hx28_d14 : d14.getReg .x28 = BitVec.ofNat 64 FP_MAX_Q :=
    (hrd14 .x28 (by decide)).trans ((hrd13 .x28 (by decide)).trans ((hrd12 .x28 (by decide)).trans
      ((hrd11 .x28 (by decide)).trans ((hrd10 .x28 (by decide)).trans hx28_d9))))
  obtain ⟨d15, rd15, hpcd15, hmd15, hx29_d15, hrd15⟩ := step_mul_nat_ex (regions := regions) (idx := 3147) (rd := .x29)
    (by omega) hpcd14 dec_3147 hx28_d14 hx29_d14 (by decide)
  obtain ⟨d16, rd16, hpcd16, hmd16, hx7_d16, hrd16⟩ := step_add_nat_ex (regions := regions) (idx := 3148) (rd := .x7)
    (by omega) hpcd15 dec_3148 ((hrd15 .x7 (by decide)).trans ((hrd14 .x7 (by decide)).trans hx7_d13)) hx29_d15 (by decide)
  have hx7_d16' : d16.getReg .x7 = BitVec.ofNat 64 dlay.dualDBase := by
    rw [hx7_d16]; congr 1
  have hx5_d16 : d16.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd16 .x5 (by decide)).trans ((hrd15 .x5 (by decide)).trans ((hrd14 .x5 (by decide)).trans
      ((hrd13 .x5 (by decide)).trans ((hrd12 .x5 (by decide)).trans ((hrd11 .x5 (by decide)).trans
        ((hrd10 .x5 (by decide)).trans ((hrd9 .x5 (by decide)).trans ((hrd8 .x5 (by decide)).trans
          ((hrd7 .x5 (by decide)).trans ((hrd6 .x5 (by decide)).trans ((hrd5 .x5 (by decide)).trans
            ((hrd4 .x5).trans ((hrd3 .x5 (by decide)).trans ((hrd2 .x5).trans ((hrd1 .x5 (by decide)).trans hx5_e7)))))))))))))))
  obtain ⟨d17, rd17, hpcd17, hwd17, hfd17, hrd17⟩ := step_sd_ex (idx := 3149) (addr := dlay.db + 80)
    (by omega) hpcd16 dec_3149 (by rw [hx5_d16, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 10 (by decide)).1 (hdb_word 10 (by decide)).2.1 (hdb_word 10 (by decide)).2.2
  have hx18_d17 : d17.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrd17 .x18).trans ((hrd16 .x18 (by decide)).trans ((hrd15 .x18 (by decide)).trans ((hrd14 .x18 (by decide)).trans
      ((hrd13 .x18 (by decide)).trans ((hrd12 .x18 (by decide)).trans ((hrd11 .x18 (by decide)).trans
        ((hrd10 .x18 (by decide)).trans ((hrd9 .x18 (by decide)).trans ((hrd8 .x18 (by decide)).trans
          ((hrd7 .x18 (by decide)).trans hx18_d6))))))))))
  have hx28_d17 : d17.getReg .x28 = BitVec.ofNat 64 FP_MAX_Q :=
    (hrd17 .x28).trans ((hrd16 .x28 (by decide)).trans ((hrd15 .x28 (by decide)).trans hx28_d14))
  obtain ⟨d18, rd18, hpcd18, hmd18, hx29_d18, hrd18⟩ := step_mul_nat_ex (regions := regions) (idx := 3150) (rd := .x29)
    (by omega) hpcd17 dec_3150 hx28_d17 hx18_d17 (by decide)
  obtain ⟨d19, rd19, hpcd19, hmd19, hx7_d19, hrd19⟩ := step_add_nat_ex (regions := regions) (idx := 3151) (rd := .x7)
    (by omega) hpcd18 dec_3151 ((hrd18 .x7 (by decide)).trans ((hrd17 .x7).trans hx7_d16')) hx29_d18 (by decide)
  obtain ⟨d20, rd20, hpcd20, hmd20, hx7_d20, hrd20⟩ := step_add_nat_ex (regions := regions) (idx := 3152) (rd := .x7)
    (by omega) hpcd19 dec_3152 hx7_d19 ((hrd19 .x29 (by decide)).trans hx29_d18) (by decide)
  obtain ⟨d21, rd21, hpcd21, hmd21, hx7_d21, hrd21⟩ := step_add_nat_ex (regions := regions) (idx := 3153) (rd := .x7)
    (by omega) hpcd20 dec_3153 hx7_d20 ((hrd20 .x29 (by decide)).trans ((hrd19 .x29 (by decide)).trans hx29_d18)) (by decide)
  have hx7_d21' : d21.getReg .x7 = BitVec.ofNat 64 dlay.dualMuBase := by
    rw [hx7_d21]; rfl
  have hx5_d21 : d21.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd21 .x5 (by decide)).trans ((hrd20 .x5 (by decide)).trans ((hrd19 .x5 (by decide)).trans
      ((hrd18 .x5 (by decide)).trans ((hrd17 .x5).trans hx5_d16))))
  have hx28_d21 : d21.getReg .x28 = BitVec.ofNat 64 FP_MAX_Q :=
    (hrd21 .x28 (by decide)).trans ((hrd20 .x28 (by decide)).trans ((hrd19 .x28 (by decide)).trans
      ((hrd18 .x28 (by decide)).trans hx28_d17)))
  obtain ⟨d22, rd22, hpcd22, hwd22, hfd22, hrd22⟩ := step_sd_ex (idx := 3154) (addr := dlay.db + 88)
    (by omega) hpcd21 dec_3154 (by rw [hx5_d21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    (hdb_word 11 (by decide)).1 (hdb_word 11 (by decide)).2.1 (hdb_word 11 (by decide)).2.2
  obtain ⟨d23a, rd23a, hpcd23a, hmd23a, hx29_d23a, hrd23a⟩ := step_addi_neg1_ex (regions := regions) (idx := 3155)
    (by omega) hpcd22 dec_3155 ((hrd22 .x28).trans hx28_d21) (by decide) (by decide) (by decide)
  obtain ⟨d23b, rd23b, hpcd23b, hmd23b, hx29_d23b, hrd23b⟩ := step_mul_nat_ex (regions := regions) (idx := 3156) (rd := .x29)
    (by omega) hpcd23a dec_3156 ((hrd23a .x28 (by decide)).trans ((hrd22 .x28).trans hx28_d21)) hx29_d23a (by decide)
  obtain ⟨d23c, rd23c, hpcd23c, hmd23c, hx29_d23c, hrd23c⟩ := step_srli1_nat_ex (regions := regions) (idx := 3157) (rd := .x29)
    (by omega) hpcd23b dec_3157 hx29_d23b (by decide) (by decide)
  obtain ⟨d24, rd24, hpcd24, hmd24, hx30_d24, hrd24⟩ := step_li_nat_ex (regions := regions) (idx := 3158) (rd := .x30) (rd_nat := 8 * FP_L_MU)
    (by omega) hpcd23c dec_3158 (by decide) (by unfold FP_L_MU; decide) (by decide)
  obtain ⟨d25, rd25, hpcd25, hmd25, hx29_d25, hrd25⟩ := step_mul_nat_ex (regions := regions) (idx := 3159) (rd := .x29)
    (by omega) hpcd24 dec_3159 ((hrd24 .x29 (by decide)).trans hx29_d23c) hx30_d24 (by decide)
  obtain ⟨d26, rd26, hpcd26, hmd26, hx7_d26, hrd26⟩ := step_add_nat_ex (regions := regions) (idx := 3160) (rd := .x7)
    (by omega) hpcd25 dec_3160
    ((hrd25 .x7 (by decide)).trans ((hrd24 .x7 (by decide)).trans ((hrd23c .x7 (by decide)).trans
      ((hrd23b .x7 (by decide)).trans ((hrd23a .x7 (by decide)).trans ((hrd22 .x7).trans hx7_d21'))))))
    hx29_d25 (by decide)
  have hx5_d26 : d26.getReg .x5 = BitVec.ofNat 64 dlay.db :=
    (hrd26 .x5 (by decide)).trans ((hrd25 .x5 (by decide)).trans ((hrd24 .x5 (by decide)).trans
      ((hrd23c .x5 (by decide)).trans ((hrd23b .x5 (by decide)).trans ((hrd23a .x5 (by decide)).trans
        ((hrd22 .x5).trans hx5_d21))))))
  obtain ⟨d27, rd27, hpcd27, hwd27, hfd27, hrd27⟩ := step_sd_ex (idx := 3161) (addr := dlay.db + 96)
    (by omega) hpcd26 dec_3161 (by rw [hx5_d26, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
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
  have hdb9_rd := dlay.dbHdr_ok.toRead.word (show 9 < 52 by decide)
  obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ := step_ld_ex (idx := 3162) (addr := dlay.db + 72)
    (by omega) hpcd27 dec_3162
    (by rw [hrd27 .x5, hx5_d26, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hdb9_rd.1 hdb9_rd.2.1 hdb9_rd.2.2 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx10_u2, hru2⟩ := step_addi_nat_ex (regions := regions) (idx := 3163) (rd := .x10) (off := 256)
    (by omega) hpcu1 dec_3163 (hx10_u1.trans hptrs_d27.hpdsb) (by decide) rfl (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx28_u3, hru3⟩ := step_li_nat_ex (regions := regions) (idx := 3164) (rd := .x28) (rd_nat := 20)
    (by omega) hpcu2 dec_3164 (by decide) rfl (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx28_u4, hru4⟩ := step_mul_nat_ex (regions := regions) (idx := 3165) (rd := .x28)
    (by omega) hpcu3 dec_3165 hx28_u3
    ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hregs_d27.hx18))) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx10_u5, hru5⟩ := step_add_nat_ex (regions := regions) (idx := 3166) (rd := .x10)
    (by omega) hpcu4 dec_3166
    ((hru4 .x10 (by decide)).trans ((hru3 .x10 (by decide)).trans hx10_u2)) hx28_u4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx11_u6, hru6⟩ := step_li_nat_ex (regions := regions) (idx := 3167) (rd := .x11) (rd_nat := 1)
    (by omega) hpcu5 dec_3167 (by decide) rfl (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_addi_nat_ex (regions := regions) (idx := 3168) (rd := .x12) (off := 0)
    (by omega) hpcu6 dec_3168
    ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans
      ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hregs_d27.hx9))))))
    (by decide) rfl (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx1_u8, hru8⟩ := step_jal_ex (regions := regions) (idx := 3169) (target := lbl_bi_set_i64)
    (by omega) hpcu7 dec_3169
    (pc_jal_bwd (idx := 3169) (off := 2084912) (target := 109) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64]))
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
    (dst := dlay.dualSlot 20) (L := FP_L_W) (ret := 3170) (val := BitVec.ofNat 64 1)
    hdslot20_ok (by decide) (by decide) (by omega) hpcu8 hx1_u8
    (by rw [(hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans hx10_u5))]; rfl)
    ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans hx11_u6))
    (by rw [(hru8 .x12 (by decide)).trans hx12_u7, Nat.add_zero])
  have hregs_u9 : FPRegs dlay.toFPLayout u9 :=
    FPRegs.of_sregs (fun r hr => hreg_u9 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_u8
  obtain ⟨sf, rsf, hpcsf, hwr_sf, hfr_sf, hrsf⟩ := step_sd_ex (idx := 3170) (addr := dlay.sb + 64)
    (by omega) hpcu9 dec_3170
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
-- 4. Input Transpose Loops `db_in_c` (`3174..3196`) & `db_in_i` (`3171..3200`)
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
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (idx := 3174) (addr := dlay.sb + 72)
      (by omega) hpc dec_3174
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3175) (target := 3197)
      (by omega) hpc1 dec_3175
      (Or.inl ⟨by rw [hx6_1, h72, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3175) (off := 88) (target := 3197) (by decide) (by omega)⟩)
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
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (idx := 3174) (addr := dlay.sb + 72)
      (by omega) hpc dec_3174
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have hx6_1' : s1.getReg .x6 = BitVec.ofNat 64 c := hx6_1.trans h72
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3175) (target := 3176)
      (by omega) hpc1 dec_3175
      (Or.inr ⟨by rw [hx6_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_true_of_lt hck hk_lt63], rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_ld_ex (idx := 3176) (addr := dlay.sb + 64)
      (by omega) hpc2 dec_3176
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_3' : s3.getReg .x5 = BitVec.ofNat 64 i := hx5_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1)]; exact h64)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (regions := regions) (idx := 3177) (rd := .x7)
      (by omega) hpc3 dec_3177 hx5_3'
      ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_li_nat_ex (regions := regions) (idx := 3178) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc4 dec_3178 (by decide) (by unfold FP_L_B; decide) (by decide)
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 c :=
      (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6).trans hx6_1')))
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_mul_nat_ex (regions := regions) (idx := 3179) (rd := .x28)
      (by omega) hpc5 dec_3179 hx6_5 hx28_5 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3180) (rd := .x10)
      (by omega) hpc6 dec_3180
      ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))))
      ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans hx7_4)) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (regions := regions) (idx := 3181) (rd := .x10)
      (by omega) hpc7 dec_3181 hx10_7 ((hr7 .x28 (by decide)).trans hx28_6) (by decide)
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r hne.2.2.2.2).trans
        ((hr5 r hne.2.2.2.2).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.1).trans ((hr2 r).trans (hr1 r hne.2.1)))))))) hregs
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_mul_nat_ex (regions := regions) (idx := 3182) (rd := .x29)
      (by omega) hpc8 dec_3182
      ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5))) hregs8.hx8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_add_nat_ex (regions := regions) (idx := 3183) (rd := .x29)
      (by omega) hpc9 dec_3183 hx29_9
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3')))))) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx30_11, hr11⟩ := step_ld_ex (idx := 3184) (addr := dlay.sb + 96)
      (by omega) hpc10 dec_3184
      (by rw [(hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans hregs8.hx21),
              show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hs96r.1 hs96r.2.1 hs96r.2.2 (by decide)
    have hx30_11' : s11.getReg .x30 = BitVec.ofNat 64 inL := hx30_11.trans (by rw [rdW_of_mem_eq (hm10.trans (hm9.trans hm8_s))]; exact h96)
    obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_mul_nat_ex (regions := regions) (idx := 3185) (rd := .x29)
      (by omega) hpc11 dec_3185 ((hr11 .x29 (by decide)).trans hx29_10) hx30_11' (by decide)
    have hprod_lt : (c * k + i) * inL < 2 ^ 61 := by have := dlay.hin_ok.lt_pow64; omega
    obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_slli3_nat_ex (regions := regions) (idx := 3186) (rd := .x29)
      (by omega) hpc12 dec_3186 hx29_12 hprod_lt (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx31_14, hr14⟩ := step_ld_ex (idx := 3187) (addr := dlay.sb + 112)
      (by omega) hpc13 dec_3187
      (by rw [(hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans hregs8.hx21)))),
              show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
      hs112r.1 hs112r.2.1 hs112r.2.2 (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8_s))))
    have hx31_14' : s14.getReg .x31 = BitVec.ofNat 64 dlay.inBase := hx31_14.trans (by rw [rdW_of_mem_eq hm13_s]; exact h112)
    obtain ⟨s15, r15, hpc15, hm15, hx31_15, hr15⟩ := step_addi_nat_ex (regions := regions) (idx := 3188) (rd := .x31) (off := 8)
      (by omega) hpc14 dec_3188 hx31_14' (by decide) rfl (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 3189) (rd := .x11)
      (by omega) hpc15 dec_3189 hx31_15 ((hr15 .x29 (by decide)).trans ((hr14 .x29 (by decide)).trans hx29_13)) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_addi_nat_ex (regions := regions) (idx := 3190) (rd := .x12) (off := 0)
      (by omega) hpc16 dec_3190
      ((hr16 .x30 (by decide)).trans ((hr15 .x30 (by decide)).trans ((hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans hx30_11')))))
      (by decide) rfl (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_li_nat_ex (regions := regions) (idx := 3191) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc17 dec_3191 (by decide) (by unfold FP_L_B; decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (regions := regions) (idx := 3192) (target := lbl_bi_sext)
      (by omega) hpc18 dec_3192
      (pc_jal_bwd (idx := 3192) (off := 2087476) (target := 773) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext]))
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
      (dst := dlay.bAddr i c) (src := dlay.inBase + 8 + 8 * ((c * k + i) * inL)) (Ls := inL) (Ld := FP_L_B) (ret := 3193)
      hdst_ok hsrc_ok (Or.inr (Or.inr hsrc_lt_dst)) dlay.hinL1 (by decide) hinL_lt60 hLB_lt60 (by omega) hpc19 hx1_19
      hx10_19 ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans hx11_16)))
      (by rw [(hr19 .x12 (by decide)).trans ((hr18 .x12 (by decide)).trans hx12_17), Nat.add_zero])
      ((hr19 .x13 (by decide)).trans hx13_18)
    have hregs20 : FPRegs dlay.toFPLayout s20 :=
      FPRegs.of_sregs (fun r hr => hreg20 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs19
    obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_ld_ex (idx := 3193) (addr := dlay.sb + 72)
      (by omega) hpc20 dec_3193
      (by rw [hregs20.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_20 : rdW s20 (dlay.sb + 72) = BitVec.ofNat 64 c := by
      rw [hmem20 _ (by omega) (Or.inl (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)),
          rdW_of_mem_eq hm19_s, h72]
    obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_addi_nat_ex (regions := regions) (idx := 3194) (rd := .x6) (off := 1)
      (by omega) hpc21 dec_3194 (hx6_21.trans h72_20) (by decide) rfl (by decide)
    obtain ⟨s23, r23, hpc23, hwr23, hfr23, hr23⟩ := step_sd_ex (idx := 3195) (addr := dlay.sb + 72)
      (by omega) hpc22 dec_3195
      (by rw [(hr22 .x21 (by decide)).trans ((hr21 .x21 (by decide)).trans hregs20.hx21),
              show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨s24, r24, hpc24, hm24, hr24⟩ := step_j_ex (regions := regions) (idx := 3196) (target := lbl_db_in_c)
      (by omega) hpc23 dec_3196
      (pc_jal_bwd (idx := 3196) (off := 2097064) (target := 3174) (by decide) (by decide) (by omega) (by simp [lbl_db_in_c]))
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
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 3171) (addr := dlay.sb + 64)
      (by omega) hpc dec_3171
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3172) (target := lbl_db_in_done)
      (by omega) hpc1 dec_3172
      (Or.inl ⟨by rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3172) (off := 116) (target := 3201) (by decide) (by simp [lbl_db_in_done])⟩)
    exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      fun r c hr hc => by rw [getS_of_mem_eq (hm2.trans hm1)]; exact hdone r c (by omega) hc⟩
  | succ rem ih =>
    intro i s hir hpc hregs h64 h96 h112 hin_mem hdone
    have hik : i < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 3171) (addr := dlay.sb + 64)
      (by omega) hpc dec_3171
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3172) (target := 3173)
      (by omega) hpc1 dec_3172
      (Or.inr ⟨by rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_true_of_lt hik hk_lt63], rfl⟩)
    obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (idx := 3173) (addr := dlay.sb + 72)
      (by omega) hpc2 dec_3173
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
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (idx := 3197) (addr := dlay.sb + 64)
      (by omega) hpc4 dec_3197
      (by rw [hregs4.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_4 : rdW s4 (dlay.sb + 64) = BitVec.ofNat 64 i := by
      rw [hmem4 _ (by omega) (by unfold InRange; simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
          hmem_s_3 _ (by omega) (by omega), h64]
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_addi_nat_ex (regions := regions) (idx := 3198) (rd := .x5) (off := 1)
      (by omega) hpc5 dec_3198 (hx5_5.trans h64_4) (by decide) rfl (by decide)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (idx := 3199) (addr := dlay.sb + 64)
      (by omega) hpc6 dec_3199
      (by rw [(hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans hregs4.hx21),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (regions := regions) (idx := 3200) (target := lbl_db_in_i)
      (by omega) hpc7 dec_3200
      (pc_jal_bwd (idx := 3200) (off := 2097036) (target := 3171) (by decide) (by decide) (by omega) (by simp [lbl_db_in_i]))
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
-- 5. 4-Ops-Per-Word Schedule Interpreter `run_aeps_lp` (`3228..3249`)
-- =====================================================================

private theorem run_aeps_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD : Nat} {nodeCapLLL : Nat → Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD nodeCapLLL)
    (hdata_ok : BufOk regions (dataBase image) 6960 false) :
    ∀ (n : Nat) (wIdx : Nat) (curLanes : List SvpOp) (restWords : List (List SvpOp))
      (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      curLanes.length + restWords.flatten.length = n →
      n < 2 ^ 63 →
      curLanes.length ≤ 4 →
      wIdx + restWords.length ≤ 6960 →
      (∀ ch ∈ restWords, ch ≠ [] ∧ ch.length ≤ 4) →
      (∀ op ∈ curLanes ++ restWords.flatten, OpValid k op) →
      (∀ i < restWords.length, dataTableWords.getD (wIdx + i) 0 = packChunk (restWords.getD i [])) →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay 0 sdDummyFrs s →
      rdW s (dlay.db + 232) = BitVec.ofNat 64 (dataBase image + 8 * wIdx) →
      rdW s (dlay.db + 240) = BitVec.ofNat 64 n →
      rdW s (dlay.db + 248) = BitVec.ofNat 64 (packChunk curLanes) →
      (∀ idx < 6960, rdW s (dataBase image + 8 * idx) = image.dataWord (8 * idx)) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int),
        GuardedRunsLe regions s sf
          (cyAepsOps k maxSwaps BuP BuD nodeCapLLL (curLanes ++ restWords.flatten))
          (cyAepsOps k maxSwaps BuP BuD nodeCapLLL (curLanes ++ restWords.flatten)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_row0) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        SameRowLat Rf B0 ∧
        MonotoneExecOps (curLanes ++ restWords.flatten) R Rf ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hdb_lt := dlay.db_lt_pow64
  have hsd_lt63 := dlay.sdEnd_lt_pow63
  have hsd_lt := dlay.sdEnd_lt_pow64
  have hdb29r := dlay.dbHdr_ok.toRead.word (show 29 < 52 by decide)
  have hdb29w := dlay.dbHdr_ok.word (show 29 < 52 by decide)
  have hdb30r := dlay.dbHdr_ok.toRead.word (show 30 < 52 by decide)
  have hdb30w := dlay.dbHdr_ok.word (show 30 < 52 by decide)
  have hdb31r := dlay.dbHdr_ok.toRead.word (show 31 < 52 by decide)
  have hdb31w := dlay.dbHdr_ok.word (show 31 < 52 by decide)
  have hnot_ds_232 : ¬ DirectStepMod dlay (dlay.db + 232) :=
    not_directStepMod_ctrl dlay (by omega) (by omega) (by unfold InRange; omega)
      (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
  have hnot_ds_240 : ¬ DirectStepMod dlay (dlay.db + 240) :=
    not_directStepMod_ctrl dlay (by omega) (by omega) (by unfold InRange; omega)
      (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
  have hnot_ds_248 : ¬ DirectStepMod dlay (dlay.db + 248) :=
    not_directStepMod_ctrl dlay (by omega) (by omega) (by unfold InRange; omega)
      (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
  have hdb_lt_sdEnd : dlay.db + 256 ≤ dlay.sdEnd := by
    have h1 := dlay.sdEnd_eq; have h2 := dlay.dualEb_eq; have h3 := dlay.dualSb_eq; omega
  have hsd_lt_dataBase : dlay.sdEnd < dataBase image := by rw [dataBase_eq]; omega
  intro n
  induction n with
  | zero =>
    intro wIdx curLanes restWords R MU D s hlen _ _ _ _ _ _ hlat _ hpc hregs hst _ _ h240 _ _ hB _ _
    have hcl_nil : curLanes = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hrf_nil : restWords.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hall_nil : curLanes ++ restWords.flatten = [] := by rw [hcl_nil, hrf_nil]; rfl
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3228) (by omega) hpc dec_3228
      (pc_jal_bwd (idx := 3228) (off := 2091868) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 3229) (addr := dlay.db + 240)
      (by omega) hpc1 dec_3229
      (by rw [hx5_1, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hdb30r.1 hdb30r.2.1 hdb30r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (regions := regions) (idx := 3230) (target := lbl_db_out_row0)
      (by omega) hpc2 dec_3230
      (Or.inl ⟨by rw [hx6_2, rdW_of_mem_eq hm1, h240, getReg_x0],
        pc_branch_fwd (idx := 3230) (off := 80) (target := 3250) (by decide) (by simp [lbl_db_out_row0])⟩)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr =>
      (hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs1
    rw [hall_nil]
    exact ⟨s3, R, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono
        (by unfold cyAepsOps; omega) (by unfold cyAepsOps; omega),
      hpc3, hregs3, sdStatic_of_mem_eq hst hm3_s, hlat, MonotoneExecOps.nil R,
      fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc⟩
  | succ n' ih =>
    intro wIdx curLanes restWords R MU D s hlen hn_lt hcl_le hw_le hch_ne hop_val htab hlat hinv hpc hregs hst hstk
      h232 h240 h248 hdata hB hD hMU
    -- 3228..3233: load db, check remOps != 0, decrement db+240, load curWord (db+248) into x7
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, _⟩ := call_load_db dlay (idx := 3228) (by omega) hpc dec_3228
      (pc_jal_bwd (idx := 3228) (off := 2091868) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 3229) (addr := dlay.db + 240)
      (by omega) hpc1 dec_3229
      (by rw [hx5_1, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hdb30r.1 hdb30r.2.1 hdb30r.2.2 (by decide)
    have hx6_2' : s2.getReg .x6 = BitVec.ofNat 64 (n' + 1) := hx6_2.trans ((rdW_of_mem_eq hm1 _).trans h240)
    have hx6_ne0 : s2.getReg .x6 ≠ s2.getReg .x0 := by
      rw [hx6_2', getReg_x0]; intro h; have h1 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n' + 1 < 2 ^ 64), BitVec.toNat_zero] at h1; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (regions := regions) (idx := 3230) (target := 3231)
      (by omega) hpc2 dec_3230 (Or.inr ⟨hx6_ne0, rfl⟩)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_addi_neg1_ex (regions := regions) (idx := 3231)
      (by omega) hpc3 dec_3231 ((hr3 .x6).trans hx6_2') (by omega) (by omega) (by decide)
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 dlay.db :=
      (hr4 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx5_1))
    obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (idx := 3232) (addr := dlay.db + 240)
      (by omega) hpc4 dec_3232
      (by rw [hx5_4, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hdb30w.1 hdb30w.2.1 hdb30w.2.2
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_ld_ex (idx := 3233) (addr := dlay.db + 248)
      (by omega) hpc5 dec_3233
      (by rw [hr5 .x5, hx5_4, show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (by decide)])
      hdb31r.1 hdb31r.2.1 hdb31r.2.2 (by decide)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hmem_s_6 : MemExcept s s6 (fun a => a = dlay.db + 240) := fun a ha hne => by
      rw [rdW_of_mem_eq hm6, hfr5 a ha hne, rdW_of_mem_eq hm4_s]
    have hregs6 : FPRegs dlay.toFPLayout s6 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 r hne.2).trans ((hr5 r).trans ((hr4 r hne.1).trans ((hr3 r).trans (hr2 r hne.1))))) hregs1
    have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 dlay.db := (hr6 .x5 (by decide)).trans ((hr5 .x5).trans hx5_4)
    have hx7_6' : s6.getReg .x7 = BitVec.ofNat 64 (packChunk curLanes) :=
      hx7_6.trans ((hfr5 _ (by omega) (by omega)).trans ((rdW_of_mem_eq hm4_s _).trans h248))
    have h240_6 : rdW s6 (dlay.db + 240) = BitVec.ofNat 64 n' := by
      rw [rdW_of_mem_eq hm6, hwr5, hx6_4]; simp
    have h232_6 : rdW s6 (dlay.db + 232) = BitVec.ofNat 64 (dataBase image + 8 * wIdx) :=
      (hmem_s_6 _ (by omega) (by omega)).trans h232
    have r_pre6 : GuardedRunsLe regions s s6 24 24 :=
      ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6))).mono (by omega) (by omega)
    -- Converge both cases (`curLanes = op :: tail` vs `curLanes = []` refill) at `lbl_aeps_have = 3239`!
    have hconv : ∃ (s_hv : State) (op : SvpOp) (tail : List SvpOp) (rest' : List (List SvpOp)) (wIdx' : Nat),
        GuardedRunsLe regions s6 s_hv 6 6 ∧
        s_hv.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_have) ∧
        FPRegs dlay.toFPLayout s_hv ∧
        MemExcept s6 s_hv (fun a => a = dlay.db + 232) ∧
        s_hv.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        s_hv.getReg .x7 = BitVec.ofNat 64 (packChunk (op :: tail)) ∧
        rdW s_hv (dlay.db + 232) = BitVec.ofNat 64 (dataBase image + 8 * wIdx') ∧
        curLanes ++ restWords.flatten = op :: (tail ++ rest'.flatten) ∧
        tail.length ≤ 3 ∧
        wIdx' + rest'.length ≤ 6960 ∧
        (∀ ch ∈ rest', ch ≠ [] ∧ ch.length ≤ 4) ∧
        (∀ i < rest'.length, dataTableWords.getD (wIdx' + i) 0 = packChunk (rest'.getD i [])) := by
      cases curLanes with
      | cons op tail =>
        have hop_v : OpValid k op := hop_val op (by simp)
        have htail_v : ∀ t ∈ tail, OpValid k t := fun t ht => hop_val t (by simp [ht])
        have htail_le : tail.length ≤ 3 := by simp at hcl_le; omega
        have hne0 : s6.getReg .x7 ≠ s6.getReg .x0 := by
          rw [hx7_6', getReg_x0]; exact packChunk_cons_ne_zero hop_v htail_v htail_le
        obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (regions := regions) (idx := 3234) (target := lbl_aeps_have)
          (by omega) hpc6 dec_3234
          (Or.inl ⟨hne0, pc_branch_fwd (idx := 3234) (off := 20) (target := 3239) (by decide) (by simp [lbl_aeps_have])⟩)
        exact ⟨s7, op, tail, restWords, wIdx,
          (GuardedRunsLe.of_exact r7).mono (by omega) (by omega),
          hpc7, FPRegs.of_sregs (fun r _ => hr7 r) hregs6, MemExcept.of_mem_eq hm7 _,
          (hr7 .x5).trans hx5_6, (hr7 .x7).trans hx7_6', (rdW_of_mem_eq hm7 _).trans h232_6,
          rfl, htail_le, hw_le, hch_ne, htab⟩
      | nil =>
        cases restWords with
        | nil => simp at hlen
        | cons ch rest' =>
          have hch_props := hch_ne ch (by simp)
          cases ch with
          | nil => exact absurd rfl hch_props.1
          | cons op tail =>
            have htail_le : tail.length ≤ 3 := by simp at hch_props; omega
            have hpc_eq : packChunk ([] : List SvpOp) = 0 := rfl
            obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (regions := regions) (idx := 3234) (target := 3235)
              (by omega) hpc6 dec_3234 (Or.inr ⟨by rw [hx7_6', hpc_eq, getReg_x0], rfl⟩)
            have hx5_7 : s7.getReg .x5 = BitVec.ofNat 64 dlay.db := (hr7 .x5).trans hx5_6
            obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_ld_ex (idx := 3235) (addr := dlay.db + 232)
              (by omega) hpc7 dec_3235
              (by rw [hx5_7, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
              hdb29r.1 hdb29r.2.1 hdb29r.2.2 (by decide)
            have hx28_8' : s8.getReg .x28 = BitVec.ofNat 64 (dataBase image + 8 * wIdx) :=
              hx28_8.trans ((rdW_of_mem_eq hm7 _).trans h232_6)
            have hw_lt : wIdx < 6960 := by simp at hw_le; omega
            have hdw := hdata_ok.word hw_lt
            obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_ld_ex (idx := 3236) (addr := dataBase image + 8 * wIdx)
              (by omega) hpc8 dec_3236
              (by rw [hx28_8', show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), Nat.add_zero])
              hdw.1 hdw.2.1 hdw.2.2 (by decide)
            have hx7_9' : s9.getReg .x7 = BitVec.ofNat 64 (packChunk (op :: tail)) := by
              have hdt_pres : rdW s8 (dataBase image + 8 * wIdx) = image.dataWord (8 * wIdx) := by
                have hlt64 : dataBase image + 8 * wIdx < 2 ^ 64 := by rw [dataBase_eq]; omega
                rw [rdW_of_mem_eq (hm8.trans hm7), hmem_s_6 _ hlt64 (by omega)]
                exact hdata wIdx hw_lt
              rw [hx7_9, hdt_pres, dataWord_eq_table wIdx hw_lt]
              have ht0 := htab 0 (by simp)
              simp only [Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at ht0
              rw [ht0]
            obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_addi_nat_ex (regions := regions) (idx := 3237) (rd := .x28) (off := 8)
              (by omega) hpc9 dec_3237 ((hr9 .x28 (by decide)).trans hx28_8') (by decide) rfl (by decide)
            have hx28_10' : s10.getReg .x28 = BitVec.ofNat 64 (dataBase image + 8 * (wIdx + 1)) :=
              hx28_10.trans (congrArg (BitVec.ofNat 64) (by ring))
            have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 dlay.db :=
              (hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans hx5_7))
            obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (idx := 3238) (addr := dlay.db + 232)
              (by omega) hpc10 dec_3238
              (by rw [hx5_10, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
              hdb29w.1 hdb29w.2.1 hdb29w.2.2
            have hm10_6 : s10.mem = s6.mem := hm10.trans (hm9.trans (hm8.trans hm7))
            have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x7 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hr11 r).trans ((hr10 r hne.2).trans ((hr9 r hne.1).trans ((hr8 r hne.2).trans (hr7 r))))) hregs6
            have r_refill : GuardedRunsLe regions s6 s11 6 6 :=
              (((((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo
                (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
                (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega)
            refine ⟨s11, op, tail, rest', wIdx + 1, r_refill, hpc11, hregs11,
              fun a ha hne => by rw [hfr11 a ha hne, rdW_of_mem_eq hm10_6],
              (hr11 .x5).trans hx5_10, (hr11 .x7).trans ((hr10 .x7 (by decide)).trans hx7_9'),
              hwr11.trans hx28_10', by simp, htail_le, by simp at hw_le; omega,
              fun c hc => hch_ne c (by simp [hc]), fun i hi => ?_⟩
            have hti := htab (i + 1) (by simp; omega)
            simp only [show wIdx + (i + 1) = wIdx + 1 + i by omega, List.getD_eq_getElem?_getD,
              List.getElem?_cons_succ] at hti ⊢
            exact hti
    obtain ⟨s_hv, op, tail, rest', wIdx', r_hv, hpc_hv, hregs_hv, hmem_6_hv, hx5_hv, hx7_hv, h232_hv,
        hlist_eq, htail_le, hw'_le, hch'_ne, htab'⟩ := hconv
    have hop_v : OpValid k op := hop_val op (by rw [hlist_eq]; simp)
    have hrest_v : ∀ t ∈ tail ++ rest'.flatten, OpValid k t := fun t ht => hop_val t (by rw [hlist_eq]; simp [ht])
    have htail_v : ∀ t ∈ tail, OpValid k t := fun t ht => hrest_v t (List.mem_append_left _ ht)
    have hlen' : tail.length + rest'.flatten.length = n' := by
      have h1 := congrArg List.length hlist_eq
      simp only [List.length_append, List.length_cons] at h1
      omega
    -- 3239..3247: unpack op (`mode, a, c`), save `packChunk tail` to `db+248`, call `fp_direct_step`
    obtain ⟨a1, ra1, hpca1, hma1, hx29_a1, hra1⟩ := step_srli_bv_ex (regions := regions) (idx := 3239)
      (by omega) hpc_hv dec_3239 hx7_hv (by decide)
    have hx29_a1' : a1.getReg .x29 = BitVec.ofNat 64 (packChunk tail) :=
      hx29_a1.trans (packChunk_shift_tail hop_v htail_v htail_le)
    obtain ⟨a2, ra2, hpca2, hwr_a2, hfr_a2, hra2⟩ := step_sd_ex (idx := 3240) (addr := dlay.db + 248)
      (by omega) hpca1 dec_3240
      (by rw [hra1 .x5 (by decide), hx5_hv, show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (by decide)])
      hdb31w.1 hdb31w.2.1 hdb31w.2.2
    have hx7_a2 : a2.getReg .x7 = BitVec.ofNat 64 (packChunk (op :: tail)) :=
      (hra2 .x7).trans ((hra1 .x7 (by decide)).trans hx7_hv)
    obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_slli_bv_ex (regions := regions) (idx := 3241)
      (by omega) hpca2 dec_3241 hx7_a2 (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx10_a4, hra4⟩ := step_srli_bv_ex (regions := regions) (idx := 3242)
      (by omega) hpca3 dec_3242 hx10_a3 (by decide)
    have hx10_a4' : a4.getReg .x10 = BitVec.ofNat 64 (if op.isDual then 1 else 0) :=
      hx10_a4.trans (packChunk_extract_mode hop_v htail_v htail_le)
    have hx7_a4 : a4.getReg .x7 = BitVec.ofNat 64 (packChunk (op :: tail)) :=
      (hra4 .x7 (by decide)).trans ((hra3 .x7 (by decide)).trans hx7_a2)
    obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_slli_bv_ex (regions := regions) (idx := 3243)
      (by omega) hpca4 dec_3243 hx7_a4 (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_srli_bv_ex (regions := regions) (idx := 3244)
      (by omega) hpca5 dec_3244 hx11_a5 (by decide)
    have hx11_a6' : a6.getReg .x11 = BitVec.ofNat 64 op.a :=
      hx11_a6.trans (packChunk_extract_a hop_v htail_v htail_le)
    have hx7_a6 : a6.getReg .x7 = BitVec.ofNat 64 (packChunk (op :: tail)) :=
      (hra6 .x7 (by decide)).trans ((hra5 .x7 (by decide)).trans hx7_a4)
    obtain ⟨a7, ra7, hpca7, hma7, hx12_a7, hra7⟩ := step_slli_bv_ex (regions := regions) (idx := 3245)
      (by omega) hpca6 dec_3245 hx7_a6 (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx12_a8, hra8⟩ := step_srli_bv_ex (regions := regions) (idx := 3246)
      (by omega) hpca7 dec_3246 hx12_a7 (by decide)
    have hx12_a8' : a8.getReg .x12 = BitVec.ofNat 64 (op.c - 1) :=
      hx12_a8.trans (packChunk_extract_c_sub1 hop_v htail_v htail_le)
    obtain ⟨a8b, ra8b, hpca8b, hma8b, hx12_a8b, hra8b⟩ := step_addi_nat_ex (regions := regions) (idx := 3247) (rd := .x12) (off := 1)
      (by omega) hpca8 dec_3247 hx12_a8' (by decide) rfl (by decide)
    have hx12_a8b' : a8b.getReg .x12 = BitVec.ofNat 64 op.c := by
      rw [hx12_a8b, show op.c - 1 + 1 = op.c by have := hop_v.1; omega]
    obtain ⟨a9, ra9, hpca9, hma9, hx1_a9, hra9⟩ := step_jal_ex (regions := regions) (idx := 3248) (target := lbl_fp_direct_step)
      (by omega) hpca8b dec_3248
      (pc_jal_bwd (idx := 3248) (off := 2095948) (target := 2947) (by decide) (by decide) (by omega) (by simp [lbl_fp_direct_step]))
      (by decide)
    have hma9_a2 : a9.mem = a2.mem := hma9.trans (hma8b.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans hma3))))))
    have hmem_hv_a9 : MemExcept s_hv a9 (fun a => a = dlay.db + 248) := fun a ha hne => by
      rw [rdW_of_mem_eq hma9_a2, hfr_a2 a ha hne, rdW_of_mem_eq hma1]
    have hmem_s_a9 : MemExcept s a9 (fun a => a = dlay.db + 232 ∨ a = dlay.db + 240 ∨ a = dlay.db + 248) :=
      ((hmem_s_6.mono fun _ h => Or.inr (Or.inl h)).trans
        (hmem_6_hv.mono fun _ h => Or.inl h)).trans (hmem_hv_a9.mono fun _ h => Or.inr (Or.inr h))
    have hregs_a9 : FPRegs dlay.toFPLayout a9 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x29 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hra9 r hne.1).trans ((hra8b r hne.2.2.2.1).trans ((hra8 r hne.2.2.2.1).trans ((hra7 r hne.2.2.2.1).trans
        ((hra6 r hne.2.2.1).trans ((hra5 r hne.2.2.1).trans ((hra4 r hne.2.1).trans
          ((hra3 r hne.2.1).trans ((hra2 r).trans (hra1 r hne.2.2.2.2)))))))))) hregs_hv
    have hst_a9 : SDStatic dlay a9 := sdStatic_of_loopMod hst (hmem_s_a9.mono fun a ha => by
      have h1 : dlay.db + 416 ≤ dlay.dualSlot 20 := by
        simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase]; omega
      unfold SDLoopMod InRange
      rcases ha with rfl | rfl | rfl <;> exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    have hstk_a9 : HasSDStack dlay 0 sdDummyFrs a9 :=
      ⟨by decide, (hmem_s_a9 _ (by omega) (by omega)).trans hstk.hsp_w,
        fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    have hlt_db_not : ∀ a < dlay.db, ¬ (a = dlay.db + 232 ∨ a = dlay.db + 240 ∨ a = dlay.db + 248) := fun _ hlt h => by
      rcases h with h | h | h <;> omega
    have hhe := dlay.enumEnd_eq
    have hB_a9 : ∀ r c (hr : r < k) (hc : c < k), getS a9 (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
      (getS_congr fun l hl => hmem_s_a9 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db_not _ (by
        have hc1 : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
          have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
          have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
          have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          omega
        have hr1 : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
        simp only [FPLayout.bAddr, FPSlideDualLayout.db, hhe, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans (hB r c hr hc)
    have hD_a9 : ∀ j < k, getS a9 (dlay.dAddr j) FP_L_W = D j := fun j hj =>
      (getS_congr fun l hl => hmem_s_a9 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db_not _ (by
        have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
        have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
        simp only [FPLayout.dAddr, FPSlideDualLayout.db, hhe, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD j hj)
    have hMU_a9 : ∀ i j, i < k → j < i → getS a9 (dlay.muAddr i j) FP_L_MU = MU i j := fun i j hi hij =>
      (getS_congr fun l hl => hmem_s_a9 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db_not _ (by
        have htri := dlay.muTriIdx_lt hi hij
        have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
        have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
        simp only [FPLayout.muAddr, FPSlideDualLayout.db, hhe, EnumLayout.eb, FPLayout.sbEnd]; omega))).trans (hMU i j hi hij)
    -- Pure-LLL Chernoff profile for `op.c - op.a ∈ [2, 16]`
    let mode : Nat := if op.isDual then 1 else 0
    have hmode : mode = 0 ∨ mode = 1 := by dsimp [mode]; split_ifs <;> simp
    have hprof : (∃ ch : ChernoffProfile (op.c - op.a)
          (if mode = 0 then (fun j => gsSqR R (op.a + j) / gsSqR R op.a)
           else (fun j => gsSqR R (op.a + (op.c - op.a - 1)) / gsSqR R (op.a + (op.c - op.a - 1 - j)))),
        ch.nodeUB ≤ nodeCapLLL (op.c - op.a) ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < op.c - op.a, gsLoBound (op.c - op.a) ≤
        if mode = 0 then gsSqR R (op.a + j) / gsSqR R op.a
        else gsSqR R (op.a + (op.c - op.a - 1)) / gsSqR R (op.a + (op.c - op.a - 1 - j))) := by
      rcases hop_v with ⟨hq2, hq16, hc_le, _, _⟩
      cases hdu : op.isDual
      · have hfn : (if mode = 0 then (fun j => gsSqR R (op.a + j) / gsSqR R op.a)
            else (fun j => gsSqR R (op.a + (op.c - op.a - 1)) / gsSqR R (op.a + (op.c - op.a - 1 - j)))) =
            (fun j => gsSqR R (op.a + j) / gsSqR R op.a) := by simp [mode, hdu]
        have hlo : ∀ j, (if mode = 0 then gsSqR R (op.a + j) / gsSqR R op.a
            else gsSqR R (op.a + (op.c - op.a - 1)) / gsSqR R (op.a + (op.c - op.a - 1 - j))) =
            gsSqR R (op.a + j) / gsSqR R op.a := fun j => by simp [mode, hdu]
        rw [hfn]; simp only [hlo]
        exact hA.hlll_prof16 (op.c - op.a) _ hq2 hq16
          (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
          (lll_gsRatio_ge_37_50 (a := op.a) (q := op.c - op.a) hinv hA.halpha_50_37 (by omega))
      · have hfn : (if mode = 0 then (fun j => gsSqR R (op.a + j) / gsSqR R op.a)
            else (fun j => gsSqR R (op.a + (op.c - op.a - 1)) / gsSqR R (op.a + (op.c - op.a - 1 - j)))) =
            (fun j => gsSqR R (op.a + (op.c - op.a - 1)) / gsSqR R (op.a + (op.c - op.a - 1 - j))) := by
          simp [mode, hdu]
        have hlo : ∀ j, (if mode = 0 then gsSqR R (op.a + j) / gsSqR R op.a
            else gsSqR R (op.a + (op.c - op.a - 1)) / gsSqR R (op.a + (op.c - op.a - 1 - j))) =
            gsSqR R (op.a + (op.c - op.a - 1)) / gsSqR R (op.a + (op.c - op.a - 1 - j)) := fun j => by
          simp [mode, hdu]
        rw [hfn]; simp only [hlo]
        exact hA.hlll_prof16 (op.c - op.a) _ hq2 hq16
          (fun j hj => div_pos (gsSqR_pos R hinv.hdet (by omega)) (gsSqR_pos R hinv.hdet (by omega)))
          (lll_dualGsRatio_ge_37_50 (a := op.a) (q := op.c - op.a) hinv hA.halpha_50_37 (by omega))
    -- Execute `fp_direct_step(mode, op.a, op.c)` -> ret 3249
    obtain ⟨b1, _, R1, MU1, D1, r_ds, hpcb1, _, hregs_b1, hst_b1, hstk_b1, hmem_ds, _, _, _,
        hlat1, hinv1, _, _, hbD1, hblk1, hB_b1, hD_b1, hMU_b1⟩ :=
      run_fp_direct_step dlay p B0 hA R MU D (mode := mode) (a := op.a) (stop := op.c) (ret := 3249)
        (sp := 0) (sp_chk := 0) (nodeCap := nodeCapLLL (op.c - op.a)) (frs := sdDummyFrs)
        hmode hop_v.1 (by unfold FP_MAX_Q; exact hop_v.2.1) hop_v.2.2.1 (by decide) le_rfl rfl
        (fun _ h => by omega) hlat hinv hprof.1 hprof.2 hpca9 hx1_a9
        ((hra9 .x10 (by decide)).trans ((hra8b .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans
          ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans hx10_a4'))))))
        ((hra9 .x11 (by decide)).trans ((hra8b .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans
          ((hra7 .x11 (by decide)).trans hx11_a6'))))
        ((hra9 .x12 (by decide)).trans hx12_a8b')
        hregs_a9 hst_a9 hstk_a9 hB_a9 hD_a9 hMU_a9
    -- 3249: J lbl_aeps_lp (3228)
    obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ := step_j_ex (regions := regions) (idx := 3249) (target := lbl_aeps_lp)
      (by omega) hpcb1 dec_3249
      (pc_jal_bwd (idx := 3249) (off := 2097068) (target := 3228) (by decide) (by decide) (by omega) (by simp [lbl_aeps_lp]))
    have hregs_b2 : FPRegs dlay.toFPLayout b2 := FPRegs.of_sregs (fun r _ => hrb2 r) hregs_b1
    have hst_b2 : SDStatic dlay b2 := sdStatic_of_mem_eq hst_b1 hmb2
    have hstk_b2 : HasSDStack dlay 0 sdDummyFrs b2 := hasSDStack_of_mem_eq hstk_b1 hmb2
    have h232_b2 : rdW b2 (dlay.db + 232) = BitVec.ofNat 64 (dataBase image + 8 * wIdx') := by
      rw [rdW_of_mem_eq hmb2, hmem_ds _ (by omega) hnot_ds_232, hmem_hv_a9 _ (by omega) (by omega), h232_hv]
    have h240_b2 : rdW b2 (dlay.db + 240) = BitVec.ofNat 64 n' := by
      rw [rdW_of_mem_eq hmb2, hmem_ds _ (by omega) hnot_ds_240, hmem_hv_a9 _ (by omega) (by omega),
          hmem_6_hv _ (by omega) (by omega), h240_6]
    have h248_b2 : rdW b2 (dlay.db + 248) = BitVec.ofNat 64 (packChunk tail) := by
      rw [rdW_of_mem_eq hmb2, hmem_ds _ (by omega) hnot_ds_248, rdW_of_mem_eq hma9_a2, hwr_a2, hx29_a1']
    have hdata_b2 : ∀ idx < 6960, rdW b2 (dataBase image + 8 * idx) = image.dataWord (8 * idx) := fun idx hidx => by
      have hlt64 : dataBase image + 8 * idx < 2 ^ 64 := by rw [dataBase_eq]; omega
      rw [rdW_of_mem_eq hmb2, hmem_ds _ hlt64 (fun hm => by have := directStepMod_lt_sdEnd dlay hm; omega),
          hmem_s_a9 _ hlt64 (by omega)]
      exact hdata idx hidx
    -- Recurse via `ih` on `n'`!
    obtain ⟨sf, Rf, r_rest, hpcf, hregsf, hstf, hlatf, hexec_rest, hBf⟩ :=
      ih wIdx' tail rest' R1 MU1 D1 b2 hlen' (by omega) (by omega) hw'_le hch'_ne hrest_v htab'
        hlat1 hinv1 hpcb2 hregs_b2 hst_b2 hstk_b2 h232_b2 h240_b2 h248_b2 hdata_b2
        (fun r c hr hc => by rw [getS_of_mem_eq hmb2]; exact hB_b1 r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hmb2]; exact hD_b1 j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hmb2]; exact hMU_b1 i j hi hij)
    have hstep1 : MonotoneSvpStep op R R1 := by
      refine ⟨sameRowLat_trans hlat1 (sameRowLat_symm hlat), isLLL5037_of_fpCholeskyInv hinv1 hA.halpha_50_37,
        fun m hm hm' => hbD1 m hm (by rcases hm' with h | h; exact Or.inl h; exact Or.inr (Or.inl h)), ?_⟩
      cases hdu : op.isDual
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa only [mode, hdu, Bool.false_eq_true, ↓reduceIte] using hblk1
      · simp only [↓reduceIte]
        simpa only [mode, hdu, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] using hblk1
    have r_unpack : GuardedRunsLe regions s_hv a9 13 13 :=
      ((((((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo
        (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo
        (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo
        (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo
        (GuardedRunsLe.of_exact ra8b)).thenDo (GuardedRunsLe.of_exact ra9)).mono (by omega) (by omega)
    have r_iter : GuardedRunsLe regions s b2 (cyAepsStep k maxSwaps BuP BuD nodeCapLLL op)
        (cyAepsStep k maxSwaps BuP BuD nodeCapLLL op) :=
      ((((r_pre6.thenDo r_hv).thenDo r_unpack).thenDo r_ds).thenDo (GuardedRunsLe.of_exact rb2)).mono
        (by unfold cyAepsStep; omega) (by unfold cyAepsStep; omega)
    rw [hlist_eq]
    exact ⟨sf, Rf, r_iter.thenDo r_rest,
      hpcf, hregsf, hstf, hlatf, MonotoneExecOps.cons hstep1 hexec_rest, hBf⟩

-- =====================================================================
-- 6. Unified Main Core (`PC 0 -> lbl_db_out_row0 = 3250`)
-- =====================================================================

/-- **Complete Verified Core of `FP-AEPS25` (`PC 0 -> 3250`)**:
Handles `k = 1`, `2 ≤ k ≤ 68` (initial LLL + single primal `[0, min k 28)` step), and
`69 ≤ k ≤ 128` (initial LLL + certified Primal+Dual AEPS25 schedule from `dataBase`), directly
delivering `bD (gramMat R_out) 1 ≤ (4500/100)^2 * bD (gramMat R_out) k^(1/k)`. -/
theorem run_fpaeps_core {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD : Nat} {nodeCapLLL : Nat → Nat}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.M_sq_0)
    (hk128 : k ≤ 128)
    (hphi0 : 2 ≤ k → (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat B0) < (p.d_swap_den : Int) ^ maxSwaps)
    (hA : 2 ≤ k → SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD nodeCapLLL)
    (hdata_ok : BufOk regions (dataBase image) 6960 false)
    {s0 : State}
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 dlay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dlay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 dlay.sb)
    (hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (dlay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩)
    (hdata_init : ∀ idx < 6960, rdW s0 (dataBase image + 8 * idx) = image.dataWord (8 * idx)) :
    ∃ (sf : State) (R_out : Fin k → Fin k → Int),
      GuardedRunsLe regions s0 sf
        (cyFPAepsCore k inL maxSwaps BuP BuD nodeCapLLL)
        (cyFPAepsCore k inL maxSwaps BuP BuD nodeCapLLL) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_out_row0) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = R_out ⟨r, hr⟩ ⟨c, hc⟩) ∧
      SameRowLat R_out B0 ∧
      (bD (gramMat R_out) 1 : ℝ) ≤ ((4500 : ℝ) / 100) ^ 2 * (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk1 := dlay.hk1
  have hkN := dlay.hkN
  have hk_lt63 : k < 2 ^ 63 := by unfold FP_N at hkN; omega
  have hdb_lt := dlay.db_lt_pow64
  have hsd_lt63 := dlay.sdEnd_lt_pow63
  have hsd_lt := dlay.sdEnd_lt_pow64
  have hsd_lt_dataBase : dlay.sdEnd < dataBase image := by rw [dataBase_eq]; omega
  -- 1. Prologue (`0, 3085..3170 -> 3171`)
  obtain ⟨p1, rp1, hpcp1, hregsp1, hmemp1, h96p1, h104p1, h112p1, h120p1, htonep1⟩ :=
    sd_prologue_part1 dlay hpc hx10 hx11 hx12 hx13 hx14 hx15
  obtain ⟨p2, rp2, hpcp2, hregsp2, hmemp2, hstp2, hstkp2, h64p2⟩ :=
    sd_prologue_part2 dlay hpcp1 hregsp1 h96p1 h104p1 h112p1 h120p1 htonep1
  have hmem_pro : MemExcept s0 p2 (fun a => InRange a dlay.sb dlay.sdEnd) := hmemp1.trans hmemp2
  have r_pro : GuardedRunsLe regions s0 p2 cySDPrologue cySDPrologue :=
    (rp1.thenDo rp2).mono (by unfold cySDPrologue; omega) (by unfold cySDPrologue; omega)
  -- 2. Input transpose (`3171..3200 -> 3201`)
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
  have hdb_le_sd : dlay.db ≤ dlay.sdEnd := by
    have h1 := dlay.sdEnd_eq; have h2 := dlay.dualEb_eq; have h3 := dlay.dualSb_eq; omega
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
  have hdata_u1 : ∀ idx < 6960, rdW u1 (dataBase image + 8 * idx) = image.dataWord (8 * idx) := fun idx hidx => by
    have hlt64 : dataBase image + 8 * idx < 2 ^ 64 := by rw [dataBase_eq]; omega
    rw [hmem_u1 _ hlt64 (by rintro (h | h | h); omega; omega; unfold InRange at h; omega),
        hmem_pro _ hlt64 (by unfold InRange; omega)]
    exact hdata_init idx hidx
  -- 3. Dispatch at `3201`: `LI x5, 1; BGE x5, x8 -> 3250`
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_li_nat_ex (regions := regions) (idx := 3201) (rd := .x5) (rd_nat := 1)
    (by omega) hpcu1 dec_3201 (by decide) rfl (by decide)
  have hregs_u2 : FPRegs dlay.toFPLayout u2 := FPRegs.of_sregs (fun r hr =>
    hru2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_u1
  by_cases hk2 : 2 ≤ k
  · have hA2 := hA hk2
    obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_bge_ex (regions := regions) (idx := 3202) (target := 3203) (by omega) hpcu2 dec_3202
      (Or.inr ⟨by rw [hx5_u2, hregs_u2.hx8, bv64_slt_true_of_lt (by omega) hk_lt63], rfl⟩)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx1_u4, hru4⟩ := step_jal_ex (regions := regions) (idx := 3203) (target := lbl_fplll_run)
      (by omega) hpcu3 dec_3203
      (pc_jal_bwd (idx := 3203) (off := 2088208) (target := 967) (by decide) (by decide) (by omega) (by simp [lbl_fplll_run])) (by decide)
    have hmu4_u1 : u4.mem = u1.mem := hmu4.trans (hmu3.trans hmu2)
    have hregs_u4 : FPRegs dlay.toFPLayout u4 := FPRegs.of_sregs (fun r hr =>
      (hru4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hru3 r)) hregs_u2
    -- Initial `fplll_run` (`967 -> ret 3204`)
    obtain ⟨v1, R_lll, MU_lll, D_lll, r_lll0, hpcv1, hregs_v1, hmem_lll0, hstk_v1, hlat_lll, _, _, _, hinv_lll, _, _, _,
        hB_v1, hD_v1, hMU_v1⟩ :=
      run_fplll_run dlay p B0 (maxSwaps := maxSwaps) (ret := 3204) (sp := 0) (frs := sdDummyFrs)
        hk2 (by omega) hdet0 hrows0 (hphi0 hk2) hpcu4 hx1_u4 hregs_u4
        (hasSDStack_of_mem_eq hstk_u1 hmu4_u1)
        (by rw [getS_of_mem_eq hmu4_u1]; exact hst_u1.htone)
        (fun r c hr hc => by rw [getS_of_mem_eq hmu4_u1]; exact hB0_u1 r c hr hc)
    have hst_v1 : SDStatic dlay v1 := sdStatic_of_loopMod (sdStatic_of_mem_eq hst_u1 hmu4_u1)
      (hmem_lll0.mono fun _ h => directStepMod_to_sdLoopMod dlay (fplllHookMod_to_directStepMod dlay h))
    have hdata_v1 : ∀ idx < 6960, rdW v1 (dataBase image + 8 * idx) = image.dataWord (8 * idx) := fun idx hidx => by
      have hlt64 : dataBase image + 8 * idx < 2 ^ 64 := by rw [dataBase_eq]; omega
      rw [hmem_lll0 _ hlt64 (fun hm => by have := directStepMod_lt_sdEnd dlay (fplllHookMod_to_directStepMod dlay hm); omega),
          rdW_of_mem_eq hmu4_u1]
      exact hdata_u1 idx hidx
    have r_pre_lll : GuardedRunsLe regions u1 v1 (6 + cyFPLLL k (2 * maxSwaps + k)) (6 + cyFPLLL k (2 * maxSwaps + k)) :=
      ((((GuardedRunsLe.of_exact ru2).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo r_lll0).mono (by omega) (by omega)
    -- 3204..3205: `LI x5, 69; BGE x8, x5 -> lbl_aeps_sched (3213)`
    obtain ⟨v2, rv2, hpcv2, hmv2, hx5_v2, hrv2⟩ := step_li_nat_ex (regions := regions) (idx := 3204) (rd := .x5) (rd_nat := 69)
      (by omega) hpcv1 dec_3204 (by decide) rfl (by decide)
    have hregs_v2 : FPRegs dlay.toFPLayout v2 := FPRegs.of_sregs (fun r hr =>
      hrv2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_v1
    by_cases hk69 : k < 69
    · -- Branch A (`2 ≤ k ≤ 68`): single primal `fp_direct_step(0, 0, min k 28)` -> `3250`
      obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ := step_bge_ex (regions := regions) (idx := 3205) (target := 3206) (by omega) hpcv2 dec_3205
        (Or.inr ⟨by rw [hregs_v2.hx8, hx5_v2, bv64_slt_true_of_lt hk69 (by decide)], rfl⟩)
      obtain ⟨v4, rv4, hpcv4, hmv4, hx10_v4, hrv4⟩ := step_li_nat_ex (regions := regions) (idx := 3206) (rd := .x10) (rd_nat := 0) (by omega) hpcv3 dec_3206 (by decide) rfl (by decide)
      obtain ⟨v5, rv5, hpcv5, hmv5, hx11_v5, hrv5⟩ := step_li_nat_ex (regions := regions) (idx := 3207) (rd := .x11) (rd_nat := 0) (by omega) hpcv4 dec_3207 (by decide) rfl (by decide)
      obtain ⟨v6, rv6, hpcv6, hmv6, hx12_v6, hrv6⟩ := step_li_nat_ex (regions := regions) (idx := 3208) (rd := .x12) (rd_nat := 28) (by omega) hpcv5 dec_3208 (by decide) rfl (by decide)
      have hx8_v6 : v6.getReg .x8 = BitVec.ofNat 64 k :=
        (hrv6 .x8 (by decide)).trans ((hrv5 .x8 (by decide)).trans ((hrv4 .x8 (by decide)).trans ((hrv3 .x8).trans hregs_v2.hx8)))
      have hmin_step : ∃ v7 : State, GuardedRunsLe regions v6 v7 3 3 ∧
          v7.pc = BitVec.ofNat 64 (4096 + 4 * lbl_small_go) ∧
          v7.mem = v6.mem ∧
          FPRegs dlay.toFPLayout v7 ∧
          v7.getReg .x10 = BitVec.ofNat 64 0 ∧
          v7.getReg .x11 = BitVec.ofNat 64 0 ∧
          v7.getReg .x12 = BitVec.ofNat 64 (min k 28) := by
        have hregs_v6 : FPRegs dlay.toFPLayout v6 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrv6 r hne.2.2).trans ((hrv5 r hne.2.1).trans ((hrv4 r hne.1).trans (hrv3 r)))) hregs_v2
        by_cases hk28 : 28 ≤ k
        · obtain ⟨w1, rw1, hpcw1, hmw1, hrw1⟩ := step_bge_ex (regions := regions) (idx := 3209) (target := lbl_small_go)
            (by omega) hpcv6 dec_3209
            (Or.inl ⟨by rw [hx8_v6, hx12_v6, bv64_slt_false_of_ge hk28 hk_lt63]; decide,
              pc_branch_fwd (idx := 3209) (off := 8) (target := 3211) (by decide) (by simp [lbl_small_go])⟩)
          exact ⟨w1, (GuardedRunsLe.of_exact rw1).mono (by omega) (by omega), hpcw1, hmw1,
            FPRegs.of_sregs (fun r _ => hrw1 r) hregs_v6,
            (hrw1 .x10).trans ((hrv6 .x10 (by decide)).trans ((hrv5 .x10 (by decide)).trans hx10_v4)),
            (hrw1 .x11).trans ((hrv6 .x11 (by decide)).trans hx11_v5),
            by rw [hrw1 .x12, hx12_v6, Nat.min_eq_right hk28]⟩
        · obtain ⟨w1, rw1, hpcw1, hmw1, hrw1⟩ := step_bge_ex (regions := regions) (idx := 3209) (target := 3210)
            (by omega) hpcv6 dec_3209
            (Or.inr ⟨by rw [hx8_v6, hx12_v6, bv64_slt_true_of_lt (by omega) (by decide)], rfl⟩)
          obtain ⟨w2, rw2, hpcw2, hmw2, hx12_w2, hrw2⟩ := step_addi_nat_ex (regions := regions) (idx := 3210) (rd := .x12) (off := 0)
            (by omega) hpcw1 dec_3210 ((hrw1 .x8).trans hx8_v6) (by decide) rfl (by decide)
          exact ⟨w2, ((GuardedRunsLe.of_exact rw1).thenDo (GuardedRunsLe.of_exact rw2)).mono (by omega) (by omega),
            hpcw2, hmw2.trans hmw1,
            FPRegs.of_sregs (fun r hr => (hrw2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hrw1 r)) hregs_v6,
            (hrw2 .x10 (by decide)).trans ((hrw1 .x10).trans ((hrv6 .x10 (by decide)).trans ((hrv5 .x10 (by decide)).trans hx10_v4))),
            (hrw2 .x11 (by decide)).trans ((hrw1 .x11).trans ((hrv6 .x11 (by decide)).trans hx11_v5)),
            by rw [hx12_w2, Nat.add_zero, Nat.min_eq_left (by omega)]⟩
      obtain ⟨v7, rv7, hpcv7, hmv7_6, hregs_v7, hx10_v7, hx11_v7, hx12_v7⟩ := hmin_step
      obtain ⟨v8, rv8, hpcv8, hmv8, hx1_v8, hrv8⟩ := step_jal_ex (regions := regions) (idx := 3211) (target := lbl_fp_direct_step)
        (by omega) hpcv7 dec_3211
        (pc_jal_bwd (idx := 3211) (off := 2096096) (target := 2947) (by decide) (by decide) (by omega) (by simp [lbl_fp_direct_step]))
        (by decide)
      have hmv8_v1 : v8.mem = v1.mem := hmv8.trans (hmv7_6.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans hmv2)))))
      have hregs_v8 : FPRegs dlay.toFPLayout v8 :=
        FPRegs.of_sregs (fun r hr => hrv8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs_v7
      have hprof_sm : (∃ ch : ChernoffProfile (min k 28 - 0)
            (if (0 : Nat) = 0 then (fun j => gsSqR R_lll (0 + j) / gsSqR R_lll 0)
             else (fun j => gsSqR R_lll (0 + (min k 28 - 0 - 1)) / gsSqR R_lll (0 + (min k 28 - 0 - 1 - j)))),
          ch.nodeUB ≤ nodeCapLLL (min k 28) ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
        (∀ j < min k 28 - 0, gsLoBound (min k 28 - 0) ≤
          if (0 : Nat) = 0 then gsSqR R_lll (0 + j) / gsSqR R_lll 0
          else gsSqR R_lll (0 + (min k 28 - 0 - 1)) / gsSqR R_lll (0 + (min k 28 - 0 - 1 - j))) := by
        simp only [Nat.sub_zero, ↓reduceIte]
        exact hA2.hlll_prof16 (min k 28) (fun j => gsSqR R_lll (0 + j) / gsSqR R_lll 0)
          (by omega) (by omega)
          (fun j hj => div_pos (gsSqR_pos R_lll hinv_lll.hdet (by omega)) (gsSqR_pos R_lll hinv_lll.hdet (by omega)))
          (lll_gsRatio_ge_37_50 (a := 0) (q := min k 28) hinv_lll hA2.halpha_50_37 (by omega))
      obtain ⟨v9, _, R_out, MU_out, D_out, r_ds, hpcv9, _, hregs_v9, hst_v9, _, _, _, _, _,
          hlat_out, hinv_out, _, _, hbD_out, hblk_out, hB_v9, _, _⟩ :=
        run_fp_direct_step dlay p B0 hA2 R_lll MU_lll D_lll (mode := 0) (a := 0) (stop := min k 28) (ret := 3212)
          (sp := 0) (sp_chk := 0) (nodeCap := nodeCapLLL (min k 28)) (frs := sdDummyFrs)
          (Or.inl rfl) (by omega) (by unfold FP_MAX_Q; omega) (by omega) (by decide) le_rfl rfl
          (fun _ h => by omega) hlat_lll hinv_lll
          hprof_sm.1
          hprof_sm.2
          hpcv8 hx1_v8 ((hrv8 .x10 (by decide)).trans hx10_v7) ((hrv8 .x11 (by decide)).trans hx11_v7)
          ((hrv8 .x12 (by decide)).trans hx12_v7)
          hregs_v8 (sdStatic_of_mem_eq hst_v1 hmv8_v1) (hasSDStack_of_mem_eq hstk_v1 hmv8_v1)
          (fun r c hr hc => by rw [getS_of_mem_eq hmv8_v1]; exact hB_v1 r c hr hc)
          (fun j hj => by rw [getS_of_mem_eq hmv8_v1]; exact hD_v1 j hj)
          (fun i j hi hij => by rw [getS_of_mem_eq hmv8_v1]; exact hMU_v1 i j hi hij)
      obtain ⟨sf, r_j, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (idx := 3212) (target := lbl_db_out_row0)
        (by omega) hpcv9 dec_3212
        (pc_jal_fwd (idx := 3212) (off := 152) (target := 3250) (by decide) (by simp [lbl_db_out_row0]))
      have hstep_sm : MonotoneSvpStep ⟨false, 0, min k 28⟩ R_lll R_out := by
        refine ⟨sameRowLat_trans hlat_out (sameRowLat_symm hlat_lll), isLLL5037_of_fpCholeskyInv hinv_out hA2.halpha_50_37,
          fun m hm hm' => hbD_out m hm (by rcases hm' with h | h; exact Or.inl h; exact Or.inr (Or.inl h)), ?_⟩
        simpa only [Bool.false_eq_true, ↓reduceIte, ite_true] using hblk_out
      have hbd_sm := (bD_one_le_of_small_step hk2 (by omega) (isLLL5037_of_fpCholeskyInv hinv_lll hA2.halpha_50_37) hstep_sm).2
      have r_v1_v8 : GuardedRunsLe regions v1 v8 12 12 :=
        (((((((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3)).thenDo (GuardedRunsLe.of_exact rv4)).thenDo
          (GuardedRunsLe.of_exact rv5)).thenDo (GuardedRunsLe.of_exact rv6)).thenDo rv7).thenDo
          (GuardedRunsLe.of_exact rv8)).mono (by omega) (by omega)
      have r_mid : GuardedRunsLe regions v1 sf (25 + cyDirectStep k (min k 28) maxSwaps BuP BuD (nodeCapLLL (min k 28)))
          (25 + cyDirectStep k (min k 28) maxSwaps BuP BuD (nodeCapLLL (min k 28))) := by
        have hds' : GuardedRunsLe regions v8 v9 (cyDirectStep k (min k 28) maxSwaps BuP BuD (nodeCapLLL (min k 28)))
            (cyDirectStep k (min k 28) maxSwaps BuP BuD (nodeCapLLL (min k 28))) := by
          simpa only [Nat.sub_zero] using r_ds
        exact ((r_v1_v8.thenDo hds').thenDo (GuardedRunsLe.of_exact r_j)).mono (by omega) (by omega)
      exact ⟨sf, R_out, (((r_pro.thenDo ru1).thenDo r_pre_lll).thenDo r_mid).mono
          (by unfold cyFPAepsCore cySDIn; simp only [hk69, ↓reduceIte]; omega)
          (by unfold cyFPAepsCore cySDIn; simp only [hk69, ↓reduceIte]; omega),
        hpcf, FPRegs.of_sregs (fun r _ => hrf r) hregs_v9, sdStatic_of_mem_eq hst_v9 hmf,
        fun r c hr hc => by rw [getS_of_mem_eq hmf]; exact hB_v9 r c hr hc,
        hlat_out, hbd_sm⟩
    · -- Branch B (`69 ≤ k ≤ 128`): read schedule header from `dataBase + 8*(k-69)` and run `run_aeps_lp`!
      have hk69_ge : 69 ≤ k := by omega
      have hchk := checkSchedK_true hk69_ge hk128
      unfold checkSchedK checkTreeAt at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hwf_b, hdim_t⟩, hrank_t⟩, hcert_t⟩, hlen_ops⟩, hst_chs⟩, hhdr_eq⟩, hall_ops⟩, hall_chs⟩ := hchk
      have hwf_t : (schedTree k).WF := AepsTree.wf_of_wfBool hwf_b
      let st : Nat := (schedHdr k).1
      let nops : Nat := (schedHdr k).2
      have hst_lt : st < 6960 := schedHdr_st_lt hk69_ge hk128
      have hnops_lt : nops < 65536 := by
        have h1 : (schedOps k).length = nops := hlen_ops
        have h2 : (schedOps k).length ≤ 4 * (schedChunks k).length := by
          have hfl := splitChunks4_flatten (schedOps k)
          have hle : ∀ l : List (List SvpOp), (∀ ch ∈ l, ch.length ≤ 4) → l.flatten.length ≤ 4 * l.length := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons c cs ihc =>
              intro hall; simp only [List.flatten_cons, List.length_append, List.length_cons]
              have h1' := hall c (by simp)
              have h2' := ihc (fun x hx => hall x (by simp [hx]))
              omega
          have h3 := hle (schedChunks k) (fun ch hch => (splitChunks4_nonempty _ ch hch).2)
          unfold schedChunks at h3; rwa [hfl] at h3
        change (schedOps k).length ≤ 4 * (splitChunks4 (stripLLL (compile false 0 k (schedTree k)))).length at h2
        omega
      -- 3205: BGE x8, x5 -> 3213 (lbl_aeps_sched)
      obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ := step_bge_ex (regions := regions) (idx := 3205) (target := lbl_aeps_sched)
        (by omega) hpcv2 dec_3205
        (Or.inl ⟨by rw [hregs_v2.hx8, hx5_v2, bv64_slt_false_of_ge hk69_ge hk_lt63]; decide,
          pc_branch_fwd (idx := 3205) (off := 32) (target := 3213) (by decide) (by simp [lbl_aeps_sched])⟩)
      have hregs_v3 : FPRegs dlay.toFPLayout v3 := FPRegs.of_sregs (fun r _ => hrv3 r) hregs_v2
      -- 3213..3227: load db, load dataBase (`-1740 << 5`), load hdr[k-69], store wordPtr/remOps/curWord=0
      obtain ⟨q0, rq0, hpcq0, hmq0, hregs_q0, hx5_q0, _⟩ := call_load_db dlay (idx := 3213) (by omega) hpcv3 dec_3213
        (pc_jal_bwd (idx := 3213) (off := 2091928) (target := 1907) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs_v3
      obtain ⟨q1, rq1, hpcq1, hmq1, hx6_q1, hrq1⟩ := step_addi_bv_ex (regions := regions) (idx := 3214)
        (by omega) hpcq0 dec_3214 (getReg_x0 q0) (by decide)
      obtain ⟨q2, rq2, hpcq2, hmq2, hx6_q2, hrq2⟩ := step_slli_bv_ex (regions := regions) (idx := 3215)
        (by omega) hpcq1 dec_3215 hx6_q1 (by decide)
      have hx6_q2' : q2.getReg .x6 = BitVec.ofNat 64 (dataBase image) := hx6_q2.trans bv64_dataBase_two_steps
      have hx8_q2 : q2.getReg .x8 = BitVec.ofNat 64 k :=
        (hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hregs_q0.hx8)
      obtain ⟨q3, rq3, hpcq3, hmq3, hx7_q3, hrq3⟩ := step_addi_bv_ex (regions := regions) (idx := 3216)
        (by omega) hpcq2 dec_3216 hx8_q2 (by decide)
      have hx7_q3' : q3.getReg .x7 = BitVec.ofNat 64 (k - 69) := hx7_q3.trans (bv64_add_m69_eq hk69_ge (by omega))
      obtain ⟨q4, rq4, hpcq4, hmq4, hx7_q4, hrq4⟩ := step_slli3_nat_ex (regions := regions) (idx := 3217) (rd := .x7)
        (by omega) hpcq3 dec_3217 hx7_q3' (by omega) (by decide)
      obtain ⟨q5, rq5, hpcq5, hmq5, hx7_q5, hrq5⟩ := step_add_nat_ex (regions := regions) (idx := 3218) (rd := .x7)
        (by omega) hpcq4 dec_3218 ((hrq4 .x6 (by decide)).trans ((hrq3 .x6 (by decide)).trans hx6_q2')) hx7_q4 (by decide)
      have hhdr_idx_lt : k - 69 < 6960 := by omega
      have hdw_hdr := hdata_ok.word hhdr_idx_lt
      obtain ⟨q6, rq6, hpcq6, hmq6, hx7_q6, hrq6⟩ := step_ld_ex (idx := 3219) (addr := dataBase image + 8 * (k - 69))
        (by omega) hpcq5 dec_3219
        (by rw [hx7_q5, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), Nat.add_zero])
        hdw_hdr.1 hdw_hdr.2.1 hdw_hdr.2.2 (by decide)
      have hmq5_v1 : q5.mem = v1.mem := hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans (hmq0.trans (hmv3.trans hmv2))))))
      have hx7_q6' : q6.getReg .x7 = BitVec.ofNat 64 (st * 65536 + nops) := by
        rw [hx7_q6, rdW_of_mem_eq hmq5_v1, hdata_v1 (k - 69) hhdr_idx_lt, dataWord_eq_table (k - 69) hhdr_idx_lt, hhdr_eq]
      obtain ⟨q7, rq7, hpcq7, hmq7, hx28_q7, hrq7⟩ := step_srli_bv_ex (regions := regions) (idx := 3220)
        (by omega) hpcq6 dec_3220 hx7_q6' (by decide)
      have hx28_q7' : q7.getReg .x28 = BitVec.ofNat 64 st := hx28_q7.trans (bv64_hdr_hi hst_lt hnops_lt)
      obtain ⟨q8, rq8, hpcq8, hmq8, hx28_q8, hrq8⟩ := step_slli3_nat_ex (regions := regions) (idx := 3221) (rd := .x28)
        (by omega) hpcq7 dec_3221 hx28_q7' (by omega) (by decide)
      have hx6_q8 : q8.getReg .x6 = BitVec.ofNat 64 (dataBase image) :=
        (hrq8 .x6 (by decide)).trans ((hrq7 .x6 (by decide)).trans ((hrq6 .x6 (by decide)).trans
          ((hrq5 .x6 (by decide)).trans ((hrq4 .x6 (by decide)).trans ((hrq3 .x6 (by decide)).trans hx6_q2')))))
      obtain ⟨q9, rq9, hpcq9, hmq9, hx28_q9, hrq9⟩ := step_add_nat_ex (regions := regions) (idx := 3222) (rd := .x28)
        (by omega) hpcq8 dec_3222 hx6_q8 hx28_q8 (by decide)
      have hx5_q9 : q9.getReg .x5 = BitVec.ofNat 64 dlay.db :=
        (hrq9 .x5 (by decide)).trans ((hrq8 .x5 (by decide)).trans ((hrq7 .x5 (by decide)).trans
          ((hrq6 .x5 (by decide)).trans ((hrq5 .x5 (by decide)).trans ((hrq4 .x5 (by decide)).trans
            ((hrq3 .x5 (by decide)).trans ((hrq2 .x5 (by decide)).trans ((hrq1 .x5 (by decide)).trans hx5_q0))))))))
      have hdb29w := dlay.dbHdr_ok.word (show 29 < 52 by decide)
      have hdb30w := dlay.dbHdr_ok.word (show 30 < 52 by decide)
      have hdb31w := dlay.dbHdr_ok.word (show 31 < 52 by decide)
      obtain ⟨q10, rq10, hpcq10, hwr_q10, hfr_q10, hrq10⟩ := step_sd_ex (idx := 3223) (addr := dlay.db + 232)
        (by omega) hpcq9 dec_3223
        (by rw [hx5_q9, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
        hdb29w.1 hdb29w.2.1 hdb29w.2.2
      have hx7_q10 : q10.getReg .x7 = BitVec.ofNat 64 (st * 65536 + nops) :=
        (hrq10 .x7).trans ((hrq9 .x7 (by decide)).trans ((hrq8 .x7 (by decide)).trans ((hrq7 .x7 (by decide)).trans hx7_q6')))
      obtain ⟨q11, rq11, hpcq11, hmq11, hx7_q11, hrq11⟩ := step_slli_bv_ex (regions := regions) (idx := 3224)
        (by omega) hpcq10 dec_3224 hx7_q10 (by decide)
      obtain ⟨q12, rq12, hpcq12, hmq12, hx7_q12, hrq12⟩ := step_srli_bv_ex (regions := regions) (idx := 3225)
        (by omega) hpcq11 dec_3225 hx7_q11 (by decide)
      have hx7_q12' : q12.getReg .x7 = BitVec.ofNat 64 nops := hx7_q12.trans (bv64_hdr_lo hst_lt hnops_lt)
      have hx5_q12 : q12.getReg .x5 = BitVec.ofNat 64 dlay.db :=
        (hrq12 .x5 (by decide)).trans ((hrq11 .x5 (by decide)).trans ((hrq10 .x5).trans hx5_q9))
      obtain ⟨q13, rq13, hpcq13, hwr_q13, hfr_q13, hrq13⟩ := step_sd_ex (idx := 3226) (addr := dlay.db + 240)
        (by omega) hpcq12 dec_3226
        (by rw [hx5_q12, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
        hdb30w.1 hdb30w.2.1 hdb30w.2.2
      obtain ⟨q14, rq14, hpcq14, hwr_q14, hfr_q14, hrq14⟩ := step_sd_ex (idx := 3227) (addr := dlay.db + 248)
        (by omega) hpcq13 dec_3227
        (by rw [hrq13 .x5, hx5_q12, show (248 : BitVec 12) = BitVec.ofNat 12 248 from rfl, bv64_add_sext12_nat (by decide)])
        hdb31w.1 hdb31w.2.1 hdb31w.2.2
      have hmq9_v1 : q9.mem = v1.mem := hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans hmq5_v1)))
      have hmem_v1_q14 : MemExcept v1 q14 (fun a => a = dlay.db + 232 ∨ a = dlay.db + 240 ∨ a = dlay.db + 248) :=
        fun a ha hnot => by
          rw [hfr_q14 a ha (fun h => hnot (Or.inr (Or.inr h))),
              hfr_q13 a ha (fun h => hnot (Or.inr (Or.inl h))),
              rdW_of_mem_eq (hmq12.trans hmq11),
              hfr_q10 a ha (fun h => hnot (Or.inl h)),
              rdW_of_mem_eq hmq9_v1]
      have hregs_q14 : FPRegs dlay.toFPLayout q14 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrq14 r).trans ((hrq13 r).trans ((hrq12 r hne.2.1).trans ((hrq11 r hne.2.1).trans
          ((hrq10 r).trans ((hrq9 r hne.2.2).trans ((hrq8 r hne.2.2).trans ((hrq7 r hne.2.2).trans
            ((hrq6 r hne.2.1).trans ((hrq5 r hne.2.1).trans ((hrq4 r hne.2.1).trans
              ((hrq3 r hne.2.1).trans ((hrq2 r hne.1).trans (hrq1 r hne.1)))))))))))))) hregs_q0
      have hst_q14 : SDStatic dlay q14 := sdStatic_of_loopMod hst_v1 (hmem_v1_q14.mono fun a ha => by
        have h1 : dlay.db + 416 ≤ dlay.dualSlot 20 := by
          simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase]; omega
        unfold SDLoopMod InRange
        rcases ha with rfl | rfl | rfl <;> exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      have hstk_q14 : HasSDStack dlay 0 sdDummyFrs q14 :=
        ⟨by decide, (hmem_v1_q14 _ (by omega) (by omega)).trans hstk_v1.hsp_w,
          fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
      have h232_q14 : rdW q14 (dlay.db + 232) = BitVec.ofNat 64 (dataBase image + 8 * st) := by
        rw [hfr_q14 _ (by omega) (by omega), hfr_q13 _ (by omega) (by omega),
            rdW_of_mem_eq (hmq12.trans hmq11), hwr_q10, hx28_q9]
      have h240_q14 : rdW q14 (dlay.db + 240) = BitVec.ofNat 64 nops := by
        rw [hfr_q14 _ (by omega) (by omega), hwr_q13, hx7_q12']
      have h248_q14 : rdW q14 (dlay.db + 248) = BitVec.ofNat 64 (packChunk []) := by
        rw [hwr_q14, getReg_x0]; rfl
      have hdata_q14 : ∀ idx < 6960, rdW q14 (dataBase image + 8 * idx) = image.dataWord (8 * idx) := fun idx hidx => by
        have hlt64 : dataBase image + 8 * idx < 2 ^ 64 := by rw [dataBase_eq]; omega
        have hdb_le_sd' : dlay.db + 256 ≤ dlay.sdEnd := by
          have h1 := dlay.sdEnd_eq; have h2 := dlay.dualEb_eq; have h3 := dlay.dualSb_eq; omega
        rw [hmem_v1_q14 _ hlt64 (by omega)]
        exact hdata_v1 idx hidx
      have hlt_db_not : ∀ a < dlay.db, ¬ (a = dlay.db + 232 ∨ a = dlay.db + 240 ∨ a = dlay.db + 248) := fun _ hlt h => by
        rcases h with h | h | h <;> omega
      have hhe := dlay.enumEnd_eq
      have hflat_eq : ([] : List SvpOp) ++ (schedChunks k).flatten = schedOps k := by
        simp [schedChunks, splitChunks4_flatten]
      obtain ⟨sf, R_out, r_lp, hpcf, hregsf, hstf, hlat_out, hexec_out, hBf⟩ :=
        run_aeps_lp dlay p B0 hA2 hdata_ok nops st [] (schedChunks k) R_lll MU_lll D_lll q14
          (by rw [List.length_nil, Nat.zero_add]; unfold schedChunks; rw [splitChunks4_flatten]; exact hlen_ops)
          (by omega) (by decide) hst_chs
          (fun ch hch => splitChunks4_nonempty _ ch hch)
          (by
            rw [hflat_eq]
            intro op hop
            have h := List.all_eq_true.mp hall_ops op hop
            simp only [decide_eq_true_eq] at h
            exact h)
          (checkChunksEq_arr_drop_getD hall_chs)
          hlat_lll hinv_lll hpcq14 hregs_q14 hst_q14 hstk_q14 h232_q14 h240_q14 h248_q14 hdata_q14
          (fun r c hr hc => (getS_congr fun l hl => hmem_v1_q14 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db_not _ (by
            have hc1 : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
              have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
              have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
              have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
              omega
            have hr1 : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
            simp only [FPLayout.bAddr, FPSlideDualLayout.db, hhe, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
              FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans (hB_v1 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_v1_q14 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db_not _ (by
            have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
            have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
            simp only [FPLayout.dAddr, FPSlideDualLayout.db, hhe, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
              FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD_v1 j hj))
          (fun i j hi hij => (getS_congr fun l hl => hmem_v1_q14 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db_not _ (by
            have htri := dlay.muTriIdx_lt hi hij
            have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
            have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
            simp only [FPLayout.muAddr, FPSlideDualLayout.db, hhe, EnumLayout.eb, FPLayout.sbEnd]; omega))).trans (hMU_v1 i j hi hij))
      rw [hflat_eq] at r_lp hexec_out
      have hbd_tree := (bD_one_le_of_monotone_tree hk1 hwf_t hdim_t hrank_t hcert_t
        (isLLL5037_of_fpCholeskyInv hinv_lll hA2.halpha_50_37) hexec_out).2
      have r_hdr1 : GuardedRunsLe regions v1 q6 26 26 :=
        ((((((((((GuardedRunsLe.of_exact rv2).thenDo (GuardedRunsLe.of_exact rv3)).thenDo rq0).thenDo
          (GuardedRunsLe.of_exact rq1)).thenDo (GuardedRunsLe.of_exact rq2)).thenDo (GuardedRunsLe.of_exact rq3)).thenDo
          (GuardedRunsLe.of_exact rq4)).thenDo (GuardedRunsLe.of_exact rq5)).thenDo
          (GuardedRunsLe.of_exact rq6))).mono (by omega) (by omega)
      have r_hdr2 : GuardedRunsLe regions q6 q14 10 10 :=
        ((((((((GuardedRunsLe.of_exact rq7).thenDo (GuardedRunsLe.of_exact rq8)).thenDo (GuardedRunsLe.of_exact rq9)).thenDo
          (GuardedRunsLe.of_exact rq10)).thenDo (GuardedRunsLe.of_exact rq11)).thenDo (GuardedRunsLe.of_exact rq12)).thenDo
          (GuardedRunsLe.of_exact rq13)).thenDo (GuardedRunsLe.of_exact rq14)).mono (by omega) (by omega)
      have r_mid : GuardedRunsLe regions v1 sf (40 + cyAepsOps k maxSwaps BuP BuD nodeCapLLL (schedOps k))
          (40 + cyAepsOps k maxSwaps BuP BuD nodeCapLLL (schedOps k)) :=
        ((r_hdr1.thenDo r_hdr2).thenDo r_lp).mono (by omega) (by omega)
      exact ⟨sf, R_out, (((r_pro.thenDo ru1).thenDo r_pre_lll).thenDo r_mid).mono
          (by unfold cyFPAepsCore cySDIn; simp only [hk69, ↓reduceIte]; omega)
          (by unfold cyFPAepsCore cySDIn; simp only [hk69, ↓reduceIte]; omega),
        hpcf, hregsf, hstf, hBf, hlat_out, hbd_tree⟩
  · -- Branch C (`k = 1`): BGE taken straight to `3250 = lbl_db_out_row0`
    have hk_eq1 : k = 1 := by omega
    obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_bge_ex (regions := regions) (idx := 3202) (target := lbl_db_out_row0)
      (by omega) hpcu2 dec_3202
      (Or.inl ⟨by rw [hx5_u2, hregs_u2.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3202) (off := 192) (target := 3250) (by decide) (by simp [lbl_db_out_row0])⟩)
    have hmu3_u1 : u3.mem = u1.mem := hmu3.trans hmu2
    have hregs_u3 : FPRegs dlay.toFPLayout u3 := FPRegs.of_sregs (fun r _ => hru3 r) hregs_u2
    have hst_u3 : SDStatic dlay u3 := sdStatic_of_mem_eq hst_u1 hmu3_u1
    have r_k1 : GuardedRunsLe regions s0 u3
        (cyFPAepsCore k inL maxSwaps BuP BuD nodeCapLLL)
        (cyFPAepsCore k inL maxSwaps BuP BuD nodeCapLLL) :=
      ((r_pro.thenDo ru1).thenDo ((GuardedRunsLe.of_exact ru2).thenDo (GuardedRunsLe.of_exact ru3))).mono
        (by unfold cyFPAepsCore cySDIn; omega)
        (by unfold cyFPAepsCore cySDIn; omega)
    have hbd_1 : (bD (gramMat B0) 1 : ℝ) ≤ ((4500 : ℝ) / 100) ^ 2 * (bD (gramMat B0) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      have hb1 : bD (gramMat B0) k = bD (gramMat B0) 1 := congrArg (bD (gramMat B0)) hk_eq1
      have hkR : (k : ℝ) = 1 := by exact_mod_cast hk_eq1
      rw [hb1, hkR, div_one, Real.rpow_one]
      have hpos : (0 : ℝ) < (bD (gramMat B0) 1 : ℝ) := by exact_mod_cast bD_gram_pos B0 hdet0 hk1
      calc (bD (gramMat B0) 1 : ℝ) = 1 * (bD (gramMat B0) 1 : ℝ) := (one_mul _).symm
        _ ≤ ((4500 : ℝ) / 100) ^ 2 * (bD (gramMat B0) 1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos.le
    exact ⟨u3, B0, r_k1, hpcu3, hregs_u3, hst_u3,
      fun r c hr hc => by rw [getS_of_mem_eq hmu3_u1]; exact hB0_u1 r c hr hc,
      sameRowLat_refl B0, hbd_1⟩

-- =====================================================================
-- 7. Output Copy `db_out_lp` (`3251..3267`) & Halt (`3268..3270 -> ECALL`)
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
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 3251) (addr := dlay.sb + 64)
      (by omega) hpc dec_3251
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3252) (target := lbl_db_halt)
      (by omega) hpc1 dec_3252
      (Or.inl ⟨by rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_false_of_ge (by omega) (by omega)]; decide,
        pc_branch_fwd (idx := 3252) (off := 64) (target := 3268) (by decide) (by simp [lbl_db_halt])⟩)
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
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 3251) (addr := dlay.sb + 64)
      (by omega) hpc dec_3251
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_1' : s1.getReg .x5 = BitVec.ofNat 64 c := hx5_1.trans h64
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3252) (target := 3253)
      (by omega) hpc1 dec_3252
      (Or.inr ⟨by rw [hx5_1', (hr1 .x8 (by decide)).trans hregs.hx8, bv64_slt_true_of_lt hck hk_lt63], rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 3253) (addr := dlay.sb + 104)
      (by omega) hpc2 dec_3253
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hs104r.1 hs104r.2.1 hs104r.2.2 (by decide)
    have hx6_3' : s3.getReg .x6 = BitVec.ofNat 64 outL := hx6_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1)]; exact h104)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (regions := regions) (idx := 3254) (rd := .x7)
      (by omega) hpc3 dec_3254 ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1')) hx6_3' (by decide)
    have hprod_lt : c * outL < 2 ^ 61 := by have := dlay.hout_ok.lt_pow64; omega
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_slli3_nat_ex (regions := regions) (idx := 3255) (rd := .x7)
      (by omega) hpc4 dec_3255 hx7_4 hprod_lt (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (idx := 3256) (addr := dlay.sb + 120)
      (by omega) hpc5 dec_3256
      (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)))),
              show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
      hs120r.1 hs120r.2.1 hs120r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx28_6' : s6.getReg .x28 = BitVec.ofNat 64 dlay.outBase := hx28_6.trans (by rw [rdW_of_mem_eq hm5_s]; exact h120)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3257) (rd := .x10)
      (by omega) hpc6 dec_3257 hx28_6' ((hr6 .x7 (by decide)).trans hx7_5) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3258) (rd := .x29) (rd_nat := 8 * FP_L_B)
      (by omega) hpc7 dec_3258 (by decide) (by unfold FP_L_B; decide) (by decide)
    have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 c :=
      (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
        ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1'))))))
    obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_mul_nat_ex (regions := regions) (idx := 3259) (rd := .x29)
      (by omega) hpc8 dec_3259 hx5_8 hx29_8 (by decide)
    have hx19_9 : s9.getReg .x19 = BitVec.ofNat 64 dlay.bBase :=
      (hr9 .x19 (by decide)).trans ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans
        ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans
          ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))))))
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (regions := regions) (idx := 3260) (rd := .x11)
      (by omega) hpc9 dec_3260 hx19_9 hx29_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_li_nat_ex (regions := regions) (idx := 3261) (rd := .x12) (rd_nat := FP_L_B)
      (by omega) hpc10 dec_3261 (by decide) (by unfold FP_L_B; decide) (by decide)
    have hx6_11 : s11.getReg .x6 = BitVec.ofNat 64 outL :=
      (hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans
        ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans
          ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3')))))))
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_addi_nat_ex (regions := regions) (idx := 3262) (rd := .x13) (off := 0)
      (by omega) hpc11 dec_3262 hx6_11 (by decide) rfl (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 3263) (target := lbl_bi_sext)
      (by omega) hpc12 dec_3263
      (pc_jal_bwd (idx := 3263) (off := 2087192) (target := 773) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext]))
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
      (dst := dlay.outBase + 8 * (c * outL)) (src := dlay.bAddr 0 c) (Ls := FP_L_B) (Ld := outL) (ret := 3264)
      hdst_ok hsrc_ok (Or.inr (Or.inl hdst_lt_src)) (by decide) dlay.houtL1 hLB_lt60 houtL_lt60 (by omega) hpc13 hx1_13
      ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans
        ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7))))))
      hx11_13
      ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
      (by rw [(hr13 .x13 (by decide)).trans hx13_12, Nat.add_zero])
    have hregs14 : FPRegs dlay.toFPLayout s14 :=
      FPRegs.of_sregs (fun r hr => hreg14 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs13
    obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_ld_ex (idx := 3264) (addr := dlay.sb + 64)
      (by omega) hpc14 dec_3264
      (by rw [hregs14.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_14 : rdW s14 (dlay.sb + 64) = BitVec.ofNat 64 c := by
      rw [hmem14 _ (by omega) (Or.inr (by omega)), rdW_of_mem_eq hm13_s, h64]
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_addi_nat_ex (regions := regions) (idx := 3265) (rd := .x5) (off := 1)
      (by omega) hpc15 dec_3265 (hx5_15.trans h64_14) (by decide) rfl (by decide)
    obtain ⟨s17, r17, hpc17, hwr17, hfr17, hr17⟩ := step_sd_ex (idx := 3266) (addr := dlay.sb + 64)
      (by omega) hpc16 dec_3266
      (by rw [(hr16 .x21 (by decide)).trans ((hr15 .x21 (by decide)).trans hregs14.hx21),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨s18, r18, hpc18, hm18, hr18⟩ := step_j_ex (regions := regions) (idx := 3267) (target := lbl_db_out_lp)
      (by omega) hpc17 dec_3267
      (pc_jal_bwd (idx := 3267) (off := 2097088) (target := 3251) (by decide) (by decide) (by omega) (by simp [lbl_db_out_lp]))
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

/-- **Verified Output & Clean Halt (`lbl_db_out_row0 = 3250 -> 3270 = ECALL`)**:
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
  obtain ⟨s0, r0, hpc0, hwr0, hfr0, hr0⟩ := step_sd_ex (idx := 3250) (addr := dlay.sb + 64)
    (by omega) hpc dec_3250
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
  obtain ⟨z1, rz1, hpcz1, hmz1, hx5_z1, hrz1⟩ := step_li_nat_ex (regions := regions) (idx := 3268) (rd := .x5) (rd_nat := 1)
    (by omega) hpc1 dec_3268 (by decide) rfl (by decide)
  obtain ⟨sf, rz2, hpcsf, hmsf, hx10_sf, hrz2⟩ := step_li_nat_ex (regions := regions) (idx := 3269) (rd := .x10) (rd_nat := 0)
    (by omega) hpcz1 dec_3269 (by decide) rfl (by decide)
  have hfetch : fetch image sf = some (.base .ECALL) :=
    fetch_of_code image sf 3270 (.base .ECALL) (by omega) hpcsf dec_3270
  exact ⟨sf, (((GuardedRunsLe.of_exact r0).thenDo r1).thenDo ((GuardedRunsLe.of_exact rz1).thenDo (GuardedRunsLe.of_exact rz2))).mono
      (by unfold cySDOut; omega) (by unfold cySDOut; omega),
    hfetch, (hrz2 .x5 (by decide)).trans hx5_z1, hx10_sf,
    fun c hc => by rw [getS_of_mem_eq (hmsf.trans hmz1)]; exact hout1 c hc⟩

end HermiteSVP.Gen
