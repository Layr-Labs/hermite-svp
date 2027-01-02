import Submission.Compressor.Common.StepLib

/-!
# Relocatable `JALR x0, ra, 0` Calling Convention & `sp`-Preservation Foundation

Provides the uniform drop-in calling convention shared across all `Compressor.Adapters.*`
modules, preserving **`sp` (`x2`) + all 13 `IsCalleeSaved` registers (`ra, s0..s11`)** with
zero stack usage and strict `MemOnlyIn`/`MemExcept` framing:

1. **`IsFullCalleeSaved`**: `r = .x2 ∨ IsCalleeSaved r` (`sp, ra, s0..s11`), with bridge
   lemmas from `IsNotTemp` (covering all `Compressor.Common.BigIntLeaf` routines) and
   `(IsCalleeSaved + sp)` (covering all `Compressor.Primal`, `Dual`, and `Babai` routines).
2. **`jalrWrapCode` & `jalrWrap_spec` / `jalrCall_spec`**:
   - Appends `.base (.JALR .x0 .x1 0)` to any fall-through `code : List Instruction`.
   - Proves `jalrWrap_spec` (`MemExcept`), `jalrWrap_spec_memOnlyIn` (`MemOnlyIn`),
     `jalrWrapCode_encodable`, and `jalrCall_spec` / `jalrCall_rel_spec` (invoking any
     `JALR`-returning subroutine via `JAL ra, offset`) for ANY 4-byte-aligned `retPC : BitVec 64`.
3. **Zero-Overhead `sp` Preservation for Core Subroutines (`maskImage` Lifter):**
   - Verified static check `codePreservesSp code` (`code.all (instrPreservesReg .x2)`) +
     code-masking image `maskImage image base len` (identical `.data` / `BufOk` by `rfl`!).
   - Proves `guardedRunsLe_maskImage_fullCalleeSaved`: any existing `Compressor.Common` /
     `Primal` / `Dual` / `Babai` subroutine whose `code` never writes `.x2` automatically
     upgrades from `IsCalleeSaved` to `IsFullCalleeSaved` with **0 extra instructions,
     0 extra cycles, and 0 scratch words**.
4. **Optional Explicit `sp` Save/Restore Wrapper (`spSaveJalrWrapCode`):**
   - For any hypothetical third-party subroutine that DOES modify `sp`, provides a 3-instruction
     `SD`/`LD`/`JALR` wrapper saving `sp` into a designated callee-saved scratch slot.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: `IsFullCalleeSaved` (`sp` + all 13 `IsCalleeSaved`)
-- =====================================================================

/-- Full RISC-V ABI callee-saved set: `sp` (`x2`) plus all 13 `IsCalleeSaved`
(`ra = x1`, `s0..s11 = x8, x9, x18..x27`). -/
def IsFullCalleeSaved (r : Reg) : Prop :=
  r = .x2 ∨ IsCalleeSaved r

instance instDecIsFullCalleeSaved (r : Reg) : Decidable (IsFullCalleeSaved r) := by
  unfold IsFullCalleeSaved; infer_instance

theorem isFullCalleeSaved_sp : IsFullCalleeSaved .x2 :=
  Or.inl rfl

theorem isFullCalleeSaved_of_isCalleeSaved {r : Reg} (h : IsCalleeSaved r) :
    IsFullCalleeSaved r :=
  Or.inr h

theorem isNotTemp_of_isFullCalleeSaved {r : Reg} (h : IsFullCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | hcs
  · decide
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

/-- Any leaf routine preserving `IsNotTemp` (e.g. `biZero`, `biCopy`, `biAdd`, `biSub`, `biNeg`,
`biSignExt`) automatically preserves `IsFullCalleeSaved` (including `sp`). -/
theorem fullCalleeSaved_of_isNotTemp {s s' : State}
    (h : ∀ r, IsNotTemp r → s'.getReg r = s.getReg r) :
    ∀ r, IsFullCalleeSaved r → s'.getReg r = s.getReg r :=
  fun r hr => h r (isNotTemp_of_isFullCalleeSaved hr)

/-- Upgrade `IsCalleeSaved` + explicit `sp` preservation to `IsFullCalleeSaved`. -/
theorem fullCalleeSaved_of_callee_and_sp {s s' : State}
    (hcs : ∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r)
    (hsp : s'.getReg .x2 = s.getReg .x2) :
    ∀ r, IsFullCalleeSaved r → s'.getReg r = s.getReg r := by
  intro r hr
  rcases hr with rfl | h
  · exact hsp
  · exact hcs r h

theorem isCalleeSaved_of_full {s s' : State}
    (h : ∀ r, IsFullCalleeSaved r → s'.getReg r = s.getReg r) :
    ∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r :=
  fun r hr => h r (Or.inr hr)

theorem sp_of_full {s s' : State}
    (h : ∀ r, IsFullCalleeSaved r → s'.getReg r = s.getReg r) :
    s'.getReg .x2 = s.getReg .x2 :=
  h .x2 (Or.inl rfl)

theorem fullCalleeSaved_refl (s : State) :
    ∀ r, IsFullCalleeSaved r → s.getReg r = s.getReg r :=
  fun _ _ => rfl

theorem fullCalleeSaved_trans {s0 s1 s2 : State}
    (h1 : ∀ r, IsFullCalleeSaved r → s1.getReg r = s0.getReg r)
    (h2 : ∀ r, IsFullCalleeSaved r → s2.getReg r = s1.getReg r) :
    ∀ r, IsFullCalleeSaved r → s2.getReg r = s0.getReg r :=
  fun r hr => (h2 r hr).trans (h1 r hr)

-- =====================================================================
-- Section 2: General `JALR` Return, `jalrWrapCode`, & `jalrCall_spec`
-- =====================================================================

/-- Clearing bit 0 in `JALR` is a no-op for any even 64-bit return PC. -/
theorem bv64_clear_bit0_of_even {retPC : BitVec 64} (heven : retPC.toNat % 2 = 0) :
    (retPC + signExtend12 (0 : BitVec 12)) &&& (~~~(1#64)) = retPC := by
  rw [sext12_zero, BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases i with
  | zero =>
    have h0 : retPC.getLsbD 0 = false := by
      change retPC.toNat.testBit 0 = false
      rw [Nat.testBit_zero, heven]
      rfl
    rw [h0, Bool.false_and]
  | succ j =>
    have h1 : (1#64).getLsbD (j + 1) = false := by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
        show 1 / 2 ^ (j + 1) = 0 from Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
          (Nat.le_self_pow (Nat.succ_ne_zero j) 2)),
        Nat.zero_mod]
      exact Bool.and_false _
    rw [h1, Bool.not_false, Bool.and_true, decide_eq_true _hi, Bool.and_true]

theorem bv64_clear_bit0_of_aligned4 {retPC : BitVec 64} (halign : retPC.toNat % 4 = 0) :
    (retPC + signExtend12 (0 : BitVec 12)) &&& (~~~(1#64)) = retPC :=
  bv64_clear_bit0_of_even (by omega)

/-- Every `pcAt target` is 4-byte aligned (unconditionally, since `4 ∣ 2^64`). -/
theorem pcAt_aligned4 (target : Nat) : (pcAt target).toNat % 4 = 0 := by
  rw [pcAt, BitVec.toNat_ofNat]
  omega

/-- Single-step `JALR x0, x1, 0` returning to an arbitrary 4-byte-aligned `retPC : BitVec 64`. -/
theorem step_ret_pc_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {retPC : BitVec 64}
    (hfetch : fetch image s = some (.base (.JALR .x0 .x1 (0 : BitVec 12))))
    (hpc : s.pc = pcAt idx)
    (hra : s.getReg .x1 = retPC)
    (halign : retPC.toNat % 4 = 0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = retPC ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) :=
  step_jalr_x0_ex hfetch hpc (by rw [hra]; exact bv64_clear_bit0_of_aligned4 halign)

/-- Wrap any fall-through RV64IM subroutine `code` with a trailing `JALR x0, ra, 0` return. -/
def jalrWrapCode (code : List Instruction) : List Instruction :=
  code ++ [.base (.JALR .x0 .x1 (0 : BitVec 12))]

theorem jalrWrapCode_length (code : List Instruction) :
    (jalrWrapCode code).length = code.length + 1 := by
  unfold jalrWrapCode; exact List.length_append

theorem jalrWrapCode_encodable {code : List Instruction}
    (h : code.all isEncodable = true) :
    (jalrWrapCode code).all isEncodable = true := by
  unfold jalrWrapCode
  rw [List.all_append, h, Bool.true_and]
  decide

theorem jalrWrap_body {image : Image} {base : Nat} {code : List Instruction}
    (h : SliceAt image base (jalrWrapCode code)) :
    SliceAt image base code :=
  h.left

theorem jalrWrap_ret {image : Image} {base : Nat} {code : List Instruction}
    (h : SliceAt image base (jalrWrapCode code)) :
    SliceAt image (base + code.length) [.base (.JALR .x0 .x1 (0 : BitVec 12))] :=
  h.right

/-- **Master `jalrWrapCode` Specification (`MemExcept` framing):**
Given `SliceAt image base (jalrWrapCode code)` and a `GuardedRunsLe` run of `code` landing
at `pcAt (base + code.length)` with `ra = retPC` (`retPC.toNat % 4 = 0`), execution returns
cleanly to `retPC` in `+1` step and `+1` cycle, preserving `s1`'s memory, all registers of `s1`,
`IsFullCalleeSaved` relative to `s0`, and `MemExcept s0 sf P`. -/
theorem jalrWrap_spec {regions : MemoryRegions} {image : Image}
    {base st cy : Nat} {code : List Instruction} {s0 s1 : State} {retPC : BitVec 64}
    {P : Nat → Prop}
    (hslice : SliceAt image base (jalrWrapCode code))
    (hrun : GuardedRunsLe regions image s0 s1 st cy)
    (hpc1 : s1.pc = pcAt (base + code.length))
    (hra1 : s1.getReg .x1 = retPC)
    (halign : retPC.toNat % 4 = 0)
    (hfull : ∀ r, IsFullCalleeSaved r → s1.getReg r = s0.getReg r)
    (hmem : MemExcept s0 s1 P) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (st + 1) (cy + 1) ∧
      sf.pc = retPC ∧
      sf.mem = s1.mem ∧
      (∀ r, sf.getReg r = s1.getReg r) ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf P := by
  have hfetch : fetch image s1 = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) :=
    (jalrWrap_ret hslice).fetch_eq (k := 0) (by decide) rfl (by rw [Nat.add_zero]; exact hpc1)
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ :=
    step_ret_pc_ex (regions := regions) hfetch hpc1 hra1 halign
  exact ⟨sf, hrun.thenDo (GuardedRunsLe.of_exact rret), hpcf, hmf, hrf,
    fun r hr => (hrf r).trans (hfull r hr),
    hmem.trans (MemExcept.of_mem_eq hmf P)⟩

/-- `MemOnlyIn` variant of `jalrWrap_spec`. -/
theorem jalrWrap_spec_memOnlyIn {regions : MemoryRegions} {image : Image}
    {base st cy lo hi : Nat} {code : List Instruction} {s0 s1 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base (jalrWrapCode code))
    (hrun : GuardedRunsLe regions image s0 s1 st cy)
    (hpc1 : s1.pc = pcAt (base + code.length))
    (hra1 : s1.getReg .x1 = retPC)
    (halign : retPC.toNat % 4 = 0)
    (hfull : ∀ r, IsFullCalleeSaved r → s1.getReg r = s0.getReg r)
    (hmem : MemOnlyIn s0 s1 lo hi) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (st + 1) (cy + 1) ∧
      sf.pc = retPC ∧
      sf.mem = s1.mem ∧
      (∀ r, sf.getReg r = s1.getReg r) ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sf lo hi := by
  have hfetch : fetch image s1 = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) :=
    (jalrWrap_ret hslice).fetch_eq (k := 0) (by decide) rfl (by rw [Nat.add_zero]; exact hpc1)
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ :=
    step_ret_pc_ex (regions := regions) hfetch hpc1 hra1 halign
  exact ⟨sf, hrun.thenDo (GuardedRunsLe.of_exact rret), hpcf, hmf, hrf,
    fun r hr => (hrf r).trans (hfull r hr),
    hmem.trans (MemOnlyIn.of_mem_eq hmf lo hi)⟩

/-- **Caller-Side `JAL ra, offset` Invocation Spec (`jalrCall_spec`):**
Executes `JAL x1, off` at `pcAt callPC` targeting `pcAt subPC`, runs a callee specification
from the post-`JAL` entry state `s_entry` (with `ra = pcAt (callPC + 1)`, all non-`ra`
registers and memory unchanged) returning to `pcAt (callPC + 1)`, and produces the combined
caller-level `GuardedRunsLe` run in `st + 1` steps and `cy + 1` cycles! -/
theorem jalrCall_spec {regions : MemoryRegions} {image : Image}
    {callPC subPC st cy : Nat} {off : BitVec 21} {s0 : State}
    {P : Nat → Prop} {Post : State → Prop}
    (hfetch : fetch image s0 = some (.base (.JAL .x1 off)))
    (hpc0 : s0.pc = pcAt callPC)
    (htarget : pcAt callPC + signExtend21 off = pcAt subPC)
    (hcallee : ∀ s1 : State,
      s1.pc = pcAt subPC →
      s1.mem = s0.mem →
      s1.getReg .x1 = pcAt (callPC + 1) →
      (∀ r, r ≠ .x1 → s1.getReg r = s0.getReg r) →
      ∃ sf : State,
        GuardedRunsLe regions image s1 sf st cy ∧
        sf.pc = pcAt (callPC + 1) ∧
        (∀ r, IsFullCalleeSaved r → sf.getReg r = s1.getReg r) ∧
        MemExcept s1 sf P ∧
        Post sf) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (st + 1) (cy + 1) ∧
      sf.pc = pcAt (callPC + 1) ∧
      sf.getReg .x1 = pcAt (callPC + 1) ∧
      (∀ r, IsFullCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf P ∧
      Post sf := by
  obtain ⟨s1, rjal, hpc1, hm1, hra1, hoth1⟩ :=
    step_jal_ex (regions := regions) hfetch hpc0 htarget (by decide)
  obtain ⟨sf, rsub, hpcf, hfull, hmem, hpost⟩ := hcallee s1 hpc1 hm1 hra1 hoth1
  refine ⟨sf, ((GuardedRunsLe.of_exact rjal).thenDo rsub).mono (by omega) (by omega),
    hpcf, (hfull .x1 (Or.inr (Or.inl rfl))).trans hra1,
    fun r hr hne => (hfull r hr).trans (hoth1 r hne),
    (MemExcept.of_mem_eq hm1 P).trans hmem, hpost⟩

/-- Convenience `jalrCall_spec` directly calling a `jalrWrapCode` body via `JAL x1, off`. -/
theorem jalrCall_wrap_spec {regions : MemoryRegions} {image : Image}
    {callPC subBase st cy : Nat} {off : BitVec 21} {code : List Instruction} {s0 : State}
    {P : Nat → Prop} {Post : State → Prop}
    (hfetch : fetch image s0 = some (.base (.JAL .x1 off)))
    (hpc0 : s0.pc = pcAt callPC)
    (htarget : pcAt callPC + signExtend21 off = pcAt subBase)
    (hslice : SliceAt image subBase (jalrWrapCode code))
    (hbody : ∀ s1 : State,
      s1.pc = pcAt subBase →
      s1.mem = s0.mem →
      s1.getReg .x1 = pcAt (callPC + 1) →
      (∀ r, r ≠ .x1 → s1.getReg r = s0.getReg r) →
      ∃ s2 : State,
        GuardedRunsLe regions image s1 s2 st cy ∧
        s2.pc = pcAt (subBase + code.length) ∧
        (∀ r, IsFullCalleeSaved r → s2.getReg r = s1.getReg r) ∧
        MemExcept s1 s2 P ∧
        (∀ sf : State, sf.mem = s2.mem → (∀ r, sf.getReg r = s2.getReg r) → Post sf)) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (st + 2) (cy + 2) ∧
      sf.pc = pcAt (callPC + 1) ∧
      sf.getReg .x1 = pcAt (callPC + 1) ∧
      (∀ r, IsFullCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf P ∧
      Post sf := by
  refine jalrCall_spec hfetch hpc0 htarget fun s1 hpc1 hm1 hra1 hoth1 => ?_
  obtain ⟨s2, r2, hpc2, hfull2, hmem2, hpost2⟩ := hbody s1 hpc1 hm1 hra1 hoth1
  obtain ⟨sf, rwrap, hpcf, hmf, hrf, hfullf, hmemf⟩ :=
    jalrWrap_spec hslice r2 hpc2 ((hfull2 .x1 (Or.inr (Or.inl rfl))).trans hra1)
      (pcAt_aligned4 (callPC + 1)) hfull2 hmem2
  exact ⟨sf, rwrap, hpcf, hfullf, hmemf, hpost2 sf hmf hrf⟩

-- =====================================================================
-- Section 3: Zero-Overhead `sp` Preservation via `maskImage` Lifter
-- =====================================================================

/-- Decidable check that executing `instr` never alters register `r`.
Covers the full encodable RV64IM base instruction set plus `.word` / `.sraiw`. -/
def instrPreservesReg (r : Reg) : Instruction → Bool
  | .base (.ADD rd _ _) | .base (.SUB rd _ _) | .base (.SLL rd _ _)
  | .base (.SLT rd _ _) | .base (.SLTU rd _ _) | .base (.XOR rd _ _)
  | .base (.SRL rd _ _) | .base (.SRA rd _ _) | .base (.OR rd _ _)
  | .base (.AND rd _ _) | .base (.MUL rd _ _) | .base (.MULH rd _ _)
  | .base (.MULHSU rd _ _) | .base (.MULHU rd _ _) | .base (.DIV rd _ _)
  | .base (.DIVU rd _ _) | .base (.REM rd _ _) | .base (.REMU rd _ _)
  | .base (.ADDI rd _ _) | .base (.SLTI rd _ _) | .base (.SLTIU rd _ _)
  | .base (.XORI rd _ _) | .base (.ORI rd _ _) | .base (.ANDI rd _ _)
  | .base (.SLLI rd _ _) | .base (.SRLI rd _ _) | .base (.SRAI rd _ _)
  | .base (.LUI rd _) | .base (.AUIPC rd _)
  | .base (.LB rd _ _) | .base (.LH rd _ _) | .base (.LW rd _ _) | .base (.LD rd _ _)
  | .base (.LBU rd _ _) | .base (.LHU rd _ _) | .base (.LWU rd _ _)
  | .base (.JAL rd _) | .base (.JALR rd _ _)
  | .word _ rd _ _ | .sraiw rd _ _ =>
      decide (rd = .x0 ∨ rd ≠ r)
  | .base (.SB _ _ _) | .base (.SH _ _ _) | .base (.SW _ _ _) | .base (.SD _ _ _)
  | .base (.BEQ _ _ _) | .base (.BNE _ _ _) | .base (.BLT _ _ _)
  | .base (.BGE _ _ _) | .base (.BLTU _ _ _) | .base (.BGEU _ _ _) =>
      true
  | _ => false

/-- Static check that every instruction in `code` preserves register `r`. -/
def codePreservesReg (r : Reg) (code : List Instruction) : Bool :=
  code.all (instrPreservesReg r)

/-- Static check that every instruction in `code` preserves `sp` (`x2`). -/
abbrev codePreservesSp (code : List Instruction) : Bool :=
  codePreservesReg .x2 code

theorem codePreservesReg_append {r : Reg} {xs ys : List Instruction}
    (hx : codePreservesReg r xs = true) (hy : codePreservesReg r ys = true) :
    codePreservesReg r (xs ++ ys) = true := by
  unfold codePreservesReg at hx hy ⊢
  rw [List.all_append, hx, hy]
  rfl

theorem codePreservesSp_append {xs ys : List Instruction}
    (hx : codePreservesSp xs = true) (hy : codePreservesSp ys = true) :
    codePreservesSp (xs ++ ys) = true :=
  codePreservesReg_append hx hy

theorem jalrWrapCode_preservesReg {r : Reg} {code : List Instruction}
    (h : codePreservesReg r code = true) :
    codePreservesReg r (jalrWrapCode code) = true := by
  apply codePreservesReg_append h
  unfold codePreservesReg instrPreservesReg
  simp only [List.all_cons, List.all_nil, Bool.and_true, true_or, decide_true]

theorem jalrWrapCode_preservesSp {code : List Instruction}
    (h : codePreservesSp code = true) :
    codePreservesSp (jalrWrapCode code) = true :=
  jalrWrapCode_preservesReg h

private theorem getReg_setReg_pres {s : State} {rd r : Reg} {v : BitVec 64}
    (h : decide (rd = .x0 ∨ rd ≠ r) = true) :
    (s.setReg rd v).getReg r = s.getReg r := by
  rcases of_decide_eq_true h with rfl | hne
  · cases r <;> rfl
  · exact getReg_setReg_other (Ne.symm hne)

private theorem ite_some_eq_some {p : Prop} [Decidable p] {a b : State}
    (h : (if p then some a else none) = some b) : a = b := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact Option.some.inj h
  · rw [ite_eq_right hp] at h; cases h

/-- Single-step register preservation from `instrPreservesReg`. -/
theorem ordinaryStep_preservesReg {s s' : State} {r : Reg} {instr : Instruction}
    (hpres : instrPreservesReg r instr = true)
    (hstep : ordinaryStep s instr = some s') :
    s'.getReg r = s.getReg r := by
  cases instr with
  | word op rd rs1 rs2 =>
    dsimp only [ordinaryStep] at hstep
    cases hstep
    rw [getReg_setPC]
    exact getReg_setReg_pres hpres
  | sraiw rd rs1 sh =>
    dsimp only [ordinaryStep] at hstep
    cases hstep
    rw [getReg_setPC]
    exact getReg_setReg_pres hpres
  | base i =>
    cases i with
    | ECALL | EBREAK | CSRS _ _ | LI _ _ | MV _ _ | NOP =>
      cases hstep
    | ADDIW _ _ _ | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _
    | SLLIW _ _ _ | SRLIW _ _ _ | SRAIW _ _ _ | FENCE
    | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ =>
      cases hpres
    | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
    | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
    | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
    | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _
    | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
    | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _ | LUI _ _ | AUIPC _ _
    | LB _ _ _ | LH _ _ _ | LW _ _ _ | LD _ _ _ | LBU _ _ _ | LHU _ _ _ | LWU _ _ _
    | JAL _ _ | JALR _ _ _ =>
      obtain rfl := ite_some_eq_some hstep
      dsimp only [execInstrBr]
      rw [getReg_setPC]
      exact getReg_setReg_pres hpres
    | SB _ _ _ | SH _ _ _ | SW _ _ _ | SD _ _ _ =>
      obtain rfl := ite_some_eq_some hstep
      dsimp only [execInstrBr, MachineState.setPC, MachineState.setByte,
        MachineState.setHalfword, MachineState.setWord32, MachineState.setMem]
      cases r <;> rfl
    | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
      obtain rfl := ite_some_eq_some hstep
      dsimp only [execInstrBr]
      split_ifs <;> rfl

/-- Zero out every code word outside `[base, hi)` while keeping `image.data` identical. -/
def maskCodeAux (base hi : Nat) : Nat → List (BitVec 32) → List (BitVec 32)
  | _, [] => []
  | idx, w :: ws =>
      (if base ≤ idx ∧ idx < hi then w else 0#32) :: maskCodeAux base hi (idx + 1) ws

/-- Masked copy of `image` retaining only code indices `[base, base + len)` and exact `image.data`.
Because `.data` is unchanged, `regions.permits` and `BufOk` are definitionally equal (`rfl`)! -/
def maskImage (image : Image) (base len : Nat) : Image :=
  { code := maskCodeAux base (base + len) 0 image.code
    data := image.data }

theorem maskImage_data (image : Image) (base len : Nat) :
    (maskImage image base len).data = image.data := rfl

theorem permits_maskImage (regions : MemoryRegions) (image : Image) (base len addr w : Nat)
    (st : Bool) :
    regions.permits (maskImage image base len) addr w st = regions.permits image addr w st := rfl

theorem bufOk_maskImage (regions : MemoryRegions) (image : Image) (base len ptr L : Nat)
    (w : Bool) :
    BufOk regions (maskImage image base len) ptr L w ↔ BufOk regions image ptr L w := Iff.rfl

private theorem maskCodeAux_getElem? (base hi : Nat) :
    ∀ (start : Nat) (xs : List (BitVec 32)) (i : Nat),
      (maskCodeAux base hi start xs)[i]? =
        (xs[i]?).map (fun w => if base ≤ start + i ∧ start + i < hi then w else 0#32)
  | _, [], _ => rfl
  | start, _ :: _, 0 => by
      simp only [maskCodeAux, List.getElem?_cons_zero, Option.map_some, Nat.add_zero]
  | start, _ :: ws, i + 1 => by
      simp only [maskCodeAux, List.getElem?_cons_succ]
      rw [maskCodeAux_getElem? base hi (start + 1) ws i,
          show start + 1 + i = start + (i + 1) by omega]

private theorem decodeInstruction_zero : decodeInstruction 0#32 = none := rfl

/-- `SliceAt` transfers cleanly from `image` to `maskImage image base code.length`. -/
theorem sliceAt_maskImage {image : Image} {base : Nat} {code : List Instruction}
    (hslice : SliceAt image base code) :
    SliceAt (maskImage image base code.length) base code := by
  refine ⟨hslice.1, fun k hk => ?_⟩
  have hget := maskCodeAux_getElem? base (base + code.length) 0 image.code (base + k)
  rw [Nat.zero_add] at hget
  have hin : base ≤ base + k ∧ base + k < base + code.length := ⟨Nat.le_add_right _ _, by omega⟩
  change ((maskCodeAux base (base + code.length) 0 image.code)[base + k]?).bind decodeInstruction = _
  rw [hget]
  have hd := hslice.2 k hk
  cases hw : image.code[base + k]? with
  | none => rw [hw] at hd; cases hd
  | some w =>
    rw [hw] at hd
    simp only [Option.map_some, hin, and_self, ↓reduceIte, Option.bind_some] at hd ⊢
    exact hd

private theorem fetch_maskImage_some {image : Image} {base : Nat} {code : List Instruction}
    {s : State} {instr : Instruction}
    (hslice : SliceAt image base code)
    (hf : fetch (maskImage image base code.length) s = some instr) :
    fetch image s = some instr ∧ ∃ k, ∃ (_hk : k < code.length), instr = code[k] := by
  unfold fetch at hf ⊢
  by_cases hpc : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0
  · rw [ite_eq_left hpc] at hf ⊢
    set idx := (s.pc.toNat - 0x1000) / 4
    have hget := maskCodeAux_getElem? base (base + code.length) 0 image.code idx
    rw [Nat.zero_add] at hget
    change (match (maskCodeAux base (base + code.length) 0 image.code)[idx]? with
      | some word => decodeInstruction word | none => none) = some instr at hf
    rw [hget] at hf
    cases hw : image.code[idx]? with
    | none => rw [hw] at hf; cases hf
    | some w =>
      rw [hw] at hf
      simp only [Option.map_some] at hf
      by_cases hin : base ≤ idx ∧ idx < base + code.length
      · rw [ite_eq_left hin] at hf
        have hlt_k : idx - base < code.length := by omega
        refine ⟨hf, idx - base, hlt_k, ?_⟩
        have hd := hslice.2 (idx - base) hlt_k
        rw [show base + (idx - base) = idx by omega, hw] at hd
        simp only [Option.bind_some, hf, Option.some.injEq] at hd
        exact hd
      · rw [ite_eq_right hin, decodeInstruction_zero] at hf
        cases hf
  · rw [ite_eq_right hpc] at hf; cases hf

private theorem charge_cancel_left {e1 e2 : Execution} {k : Nat}
    (h : e1.charge k = e2.charge k) : e1 = e2 := by
  cases e1 with
  | mk ex1 st1 cy1 =>
    cases e2 with
    | mk ex2 st2 cy2 =>
      dsimp only [Execution.charge] at h
      injection h with hex hst hcy
      subst hex; subst hst
      have : cy1 = cy2 := by omega
      subst this; rfl

private theorem execute_succ_none (img : Image) (n : Nat) (s : State) (reg : Option MemoryRegions)
    (hf : fetch img s = none) :
    execute img (n + 1) s reg = { exit := fetchFault reg img s, state := s, cycles := 0 } := by
  dsimp only [execute]; rw [hf]; rfl

private theorem execute_succ_ecall (img : Image) (n : Nat) (s : State) (reg : Option MemoryRegions)
    (hf : fetch img s = some (.base .ECALL)) :
    execute img (n + 1) s reg = haltResult s := by
  dsimp only [execute]; rw [hf]

private theorem execute_succ_ne_ecall (img : Image) (n : Nat) (s : State) (reg : Option MemoryRegions)
    (instr : Instruction) (hf : fetch img s = some instr) (hne : instr ≠ .base .ECALL) :
    execute img (n + 1) s reg =
      match instructionMemoryAllowed reg img s instr with
      | true => match ordinaryStep s instr with
        | none => { exit := .failure, state := s, cycles := 1 }
        | some next => (execute img n next reg).charge (instructionCycles instr)
      | false => { exit := .spaceViolation, state := s, cycles := 1 } := by
  cases instr with
  | base i =>
    cases i with
    | ECALL => exact absurd rfl hne
    | _ => dsimp only [execute]; rw [hf]; rfl
  | word _ _ _ _ => dsimp only [execute]; rw [hf]; rfl
  | sraiw _ _ _ => dsimp only [execute]; rw [hf]; rfl

/-- **Core Zero-Overhead Register-Preservation Lifter (`GuardedRuns`):**
Any execution verified inside `maskImage image base code.length` where `code` satisfies
`codePreservesReg r code = true` lifts identically to the full host `image` AND guarantees
`sf.getReg r = s0.getReg r`! -/
theorem guardedRuns_maskImage_lift {regions : MemoryRegions} {image : Image}
    {base : Nat} {code : List Instruction} {r : Reg}
    (hslice : SliceAt image base code)
    (hpres : codePreservesReg r code = true) :
    ∀ (steps : Nat) {s0 sf : State} {cycles : Nat},
      GuardedRuns regions (maskImage image base code.length) s0 sf steps cycles →
      GuardedRuns regions image s0 sf steps cycles ∧ sf.getReg r = s0.getReg r := by
  intro steps
  induction steps with
  | zero =>
    intro s0 sf cycles hrun
    have h0 := hrun 0
    dsimp only [execute, Execution.charge] at h0
    injection h0 with _ hst hcy
    have hcy0 : cycles = 0 := by omega
    subst hst; subst hcy0
    exact ⟨GuardedRuns.zero regions image s0, rfl⟩
  | succ n ih =>
    intro s0 sf cycles hrun
    set img' := maskImage image base code.length
    have h0 : execute img' (n + 1) s0 (some regions) =
        { exit := .unfinished, state := sf, cycles := cycles } := by
      have h := hrun 0
      rw [Nat.add_zero] at h
      exact h.trans (by dsimp only [execute, Execution.charge]; rw [Nat.add_zero])
    cases hf : fetch img' s0 with
    | none =>
      rw [execute_succ_none img' n s0 (some regions) hf] at h0
      injection h0 with hex _ _
      unfold fetchFault at hex
      split_ifs at hex
    | some instr =>
      by_cases hec : instr = .base .ECALL
      · subst hec
        rw [execute_succ_ecall img' n s0 (some regions) hf] at h0
        dsimp only [haltResult] at h0
        injection h0 with hex _ _
        split_ifs at hex
      · rw [execute_succ_ne_ecall img' n s0 (some regions) instr hf hec] at h0
        cases hall : instructionMemoryAllowed (some regions) img' s0 instr with
        | false =>
          rw [hall] at h0
          injection h0 with hex _ _
          cases hex
        | true =>
          rw [hall] at h0
          cases hord : ordinaryStep s0 instr with
          | none =>
            rw [hord] at h0
            injection h0 with hex _ _
            cases hex
          | some s1 =>
            rw [hord] at h0
            set c1 := (execute img' n s1 (some regions)).cycles
            have hcyc : cycles = instructionCycles instr + c1 := by
              have hcy := congrArg Execution.cycles h0
              dsimp only [Execution.charge] at hcy
              omega
            have hrun1 : GuardedRuns regions img' s1 sf n c1 := fun fuel => by
              have hf' := hrun fuel
              have hstep_eq : execute img' (n + 1 + fuel) s0 (some regions) =
                  (execute img' (n + fuel) s1 (some regions)).charge (instructionCycles instr) := by
                rw [show n + 1 + fuel = (n + fuel) + 1 by omega]
                exact execute_allowed_step regions img' instr s0 s1 (n + fuel) hf hall hord
              rw [hstep_eq, hcyc, ← charge_add] at hf'
              exact charge_cancel_left hf'
            obtain ⟨hrun1_orig, hreg1⟩ := ih hrun1
            obtain ⟨hf_orig, k, hk, hinstr_eq⟩ := fetch_maskImage_some hslice hf
            have hpres_i : instrPreservesReg r instr = true := by
              rw [hinstr_eq]
              exact List.all_eq_true.mp hpres code[k] (List.getElem_mem hk)
            have hreg_step : s1.getReg r = s0.getReg r :=
              ordinaryStep_preservesReg hpres_i hord
            have hall_orig : instructionMemoryAllowed (some regions) image s0 instr = true := hall
            have hstep_orig : GuardedRuns regions image s0 s1 1 (instructionCycles instr) :=
              GuardedRuns.ordinary hf_orig hall_orig hord
            have hcomb := hstep_orig.thenDo hrun1_orig
            rw [Nat.add_comm 1 n, ← hcyc] at hcomb
            exact ⟨hcomb, hreg1.trans hreg_step⟩

/-- `GuardedRunsLe` version of `guardedRuns_maskImage_lift`. -/
theorem guardedRunsLe_maskImage_lift {regions : MemoryRegions} {image : Image}
    {base st cy : Nat} {code : List Instruction} {s0 sf : State} {r : Reg}
    (hslice : SliceAt image base code)
    (hpres : codePreservesReg r code = true)
    (hrun : GuardedRunsLe regions (maskImage image base code.length) s0 sf st cy) :
    GuardedRunsLe regions image s0 sf st cy ∧ sf.getReg r = s0.getReg r := by
  obtain ⟨steps, cycles, hst, hcy, r_exact⟩ := hrun
  obtain ⟨r_orig, hreg⟩ := guardedRuns_maskImage_lift hslice hpres steps r_exact
  exact ⟨⟨steps, cycles, hst, hcy, r_orig⟩, hreg⟩

/-- **Zero-Overhead `IsFullCalleeSaved` Upgrade for Core Subroutines:**
Instantiate any existing `Compressor.Common` / `Primal` / `Dual` / `Babai` spec at
`sliceAt_maskImage hslice`, then call this theorem once to lift execution back to `image`
and upgrade `IsCalleeSaved` to `IsFullCalleeSaved` (`sp + ra, s0..s11`) with 0 extra cycles! -/
theorem guardedRunsLe_maskImage_fullCalleeSaved {regions : MemoryRegions} {image : Image}
    {base st cy : Nat} {code : List Instruction} {s0 sf : State}
    (hslice : SliceAt image base code)
    (hsp : codePreservesSp code = true)
    (hrun : GuardedRunsLe regions (maskImage image base code.length) s0 sf st cy)
    (hcs : ∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) :
    GuardedRunsLe regions image s0 sf st cy ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) := by
  obtain ⟨hrun_orig, hsp_eq⟩ := guardedRunsLe_maskImage_lift hslice hsp hrun
  exact ⟨hrun_orig, fullCalleeSaved_of_callee_and_sp hcs hsp_eq⟩

-- =====================================================================
-- Section 4: Optional Explicit 2-Instruction `sp` Save/Restore Wrapper
-- =====================================================================

/-- Explicit `sp`-saving `JALR` wrapper for any callee that DOES clobber `x2`:
saves `sp` to `off(baseReg)` before `code`, restores `sp` from `off(baseReg)` after `code`,
and returns via `JALR x0, ra, 0` (`code.length + 3` instructions total). -/
def spSaveJalrWrapCode (baseReg : Reg) (off : BitVec 12) (code : List Instruction) :
    List Instruction :=
  [.base (.SD baseReg .x2 off)] ++ code ++
    [.base (.LD .x2 baseReg off), .base (.JALR .x0 .x1 (0 : BitVec 12))]

theorem spSaveJalrWrapCode_length (baseReg : Reg) (off : BitVec 12) (code : List Instruction) :
    (spSaveJalrWrapCode baseReg off code).length = code.length + 3 := by
  unfold spSaveJalrWrapCode
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem spSaveJalrWrapCode_encodable {baseReg : Reg} {off : BitVec 12} {code : List Instruction}
    (h : code.all isEncodable = true) :
    (spSaveJalrWrapCode baseReg off code).all isEncodable = true := by
  unfold spSaveJalrWrapCode
  simp only [List.all_append, h, Bool.and_true, List.all_cons, List.all_nil]
  have h1 : isEncodable (.base (.SD baseReg .x2 off)) = true := rfl
  have h2 : isEncodable (.base (.LD .x2 baseReg off)) = true := rfl
  have h3 : isEncodable (.base (.JALR .x0 .x1 (0 : BitVec 12))) = true := rfl
  rw [h1, h2, h3]; rfl

/-- Specification for `spSaveJalrWrapCode`: wraps a `code` block that only guarantees
`IsCalleeSaved` (and may freely clobber `sp`) into a `JALR`-returning routine guaranteeing
`IsFullCalleeSaved` (`sp + all 13 IsCalleeSaved`) using one designated scratch word `slot`. -/
theorem spSaveJalrWrap_spec {regions : MemoryRegions} {image : Image}
    {base slot st cy : Nat} {baseReg : Reg} {off : BitVec 12}
    {code : List Instruction} {s0 : State} {retPC : BitVec 64} {P : Nat → Prop}
    (hslice : SliceAt image base (spSaveJalrWrapCode baseReg off code))
    (hbaseReg_cs : IsCalleeSaved baseReg)
    (hslot_buf : BufOk regions image slot 1 true)
    (haddr : s0.getReg baseReg + signExtend12 off = BitVec.ofNat 64 slot)
    (hslot_in_P : P slot)
    (halign : retPC.toNat % 4 = 0)
    (hpc0 : s0.pc = pcAt base)
    (hra0 : s0.getReg .x1 = retPC)
    (hbody : ∀ s1 : State,
      s1.pc = pcAt (base + 1) →
      rdW s1 slot = s0.getReg .x2 →
      (∀ a, a < 2 ^ 64 → a ≠ slot → rdW s1 a = rdW s0 a) →
      (∀ r, s1.getReg r = s0.getReg r) →
      ∃ s2 : State,
        GuardedRunsLe regions image s1 s2 st cy ∧
        s2.pc = pcAt (base + 1 + code.length) ∧
        (∀ r, IsCalleeSaved r → s2.getReg r = s1.getReg r) ∧
        MemExcept s1 s2 P ∧
        rdW s2 slot = rdW s1 slot) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (st + 3) (cy + 3) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf P := by
  have hsl_pre : SliceAt image base [.base (.SD baseReg .x2 off)] := hslice.left.left
  have hsl_suf : SliceAt image (base + (1 + code.length))
      [.base (.LD .x2 baseReg off), .base (.JALR .x0 .x1 (0 : BitVec 12))] := by
    have hr := hslice.right
    rwa [List.length_append, show ([.base (.SD baseReg .x2 off)] : List Instruction).length = 1 from rfl] at hr
  have hslot_lt64 : slot < 2 ^ 64 := by have := hslot_buf.lt_pow64; omega
  have hfetch0 : fetch image s0 = some (.base (.SD baseReg .x2 off)) :=
    hsl_pre.fetch_eq (k := 0) (by simp only [List.length_cons, List.length_nil]; decide) rfl
      (by rw [Nat.add_zero]; exact hpc0)
  obtain ⟨s1, r1, hpc1, hwr1, hne1, hreg1⟩ :=
    step_sd_buf_ex (regions := regions) hfetch0 hpc0 hslot_buf (i := 0) (by decide)
      (by rw [Nat.mul_zero, Nat.add_zero]; exact haddr)
  rw [Nat.mul_zero, Nat.add_zero] at hwr1 hne1
  obtain ⟨s2, r2, hpc2, hcs2, hmem2, hslot2⟩ := hbody s1 hpc1 hwr1 hne1 hreg1
  have hpc2' : s2.pc = pcAt (base + (1 + code.length) + 0) := by
    rw [Nat.add_zero, ← Nat.add_assoc]; exact hpc2
  have hfetch_ld : fetch image s2 = some (.base (.LD .x2 baseReg off)) :=
    hsl_suf.fetch_eq (k := 0) (by simp only [List.length_cons, List.length_nil]; decide) rfl hpc2'
  have haddr2 : s2.getReg baseReg + signExtend12 off = BitVec.ofNat 64 (slot + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero, hcs2 baseReg hbaseReg_cs, hreg1 baseReg]; exact haddr
  obtain ⟨s3, r3, hpc3, hm3, hsp3, hoth3⟩ :=
    step_ld_buf_ex (regions := regions) hfetch_ld hpc2' hslot_buf.toRead (i := 0) (by decide)
      haddr2 (by decide)
  rw [Nat.mul_zero, Nat.add_zero] at hsp3
  have hpc3' : s3.pc = pcAt (base + (1 + code.length) + 1) := by
    simpa only [Nat.add_zero] using hpc3
  have hfetch_ret : fetch image s3 = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) :=
    hsl_suf.fetch_eq (k := 1) (by simp only [List.length_cons, List.length_nil]; decide) rfl hpc3'
  have hra3 : s3.getReg .x1 = retPC := by
    rw [hoth3 .x1 (by decide), hcs2 .x1 (Or.inl rfl), hreg1 .x1, hra0]
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ :=
    step_ret_pc_ex (regions := regions) hfetch_ret hpc3' hra3 halign
  have hmem01 : MemExcept s0 s1 P := fun a ha hnotP =>
    hne1 a ha (fun heq => hnotP (heq ▸ hslot_in_P))
  have hrun_tot := (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo
    (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact rret)
  refine ⟨sf, hrun_tot.mono (by omega) (by omega), hpcf, ?_,
    ((hmem01.trans hmem2).trans (MemExcept.of_mem_eq hm3 P)).trans (MemExcept.of_mem_eq hmf P)⟩
  refine fullCalleeSaved_of_callee_and_sp ?_ ?_
  · intro r hcs
    have hne_sp : r ≠ .x2 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    rw [hrf r, hoth3 r hne_sp, hcs2 r hcs, hreg1 r]
  · rw [hrf .x2, hsp3, hslot2, hwr1]

end Compressor.Adapters
