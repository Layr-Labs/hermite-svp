import Submission.W4.W4Program
import Submission.W4.W4Primitives
import Submission.Bkz.BkzW3Macros

/-!
# Wave-4 Opaque Execution Macros (`Submission/W4/W4Macros.lean`)

Fast, opaque (`∃ t, ...`) execution combinators for all Wave-4 instruction idioms:
1. `ex_loadConst7`, `ex_loadConst11` (full 64-bit unsigned constants in 11 cycles).
2. Single-step opaque ALU & shift combinators (`ex_add`, `ex_sub`, `ex_and`, `ex_xor`,
   `ex_sltu`, `ex_srli`, `ex_sll`, `ex_srl`) and branch/jump combinators (`ex_jal_x0`,
   `ex_sltu_beq_jal`).
3. Opaque `W4Realizes` memory combinators matching `W4Program.lean` exactly:
   - `ex_w4_ld_const` / `ex_w4_sd_const` (`ld_w4_const` / `sd_w4_const`, 9 cycles)
   - `ex_w4_ld_w3p` / `ex_w4_sd_w3p` (`ld_w3p` / `sd_w3p`, 9 cycles)
   - `ex_w4_ld_arr` / `ex_w4_sd_arr` (`ld_arr` / `sd_arr`, 11 cycles)
   - `ex_w4_load_tbl_ptr`, `ex_w4_ld_tbl_word`, `ex_w4_sd_tbl_word` (`w4Table` 128-byte entries!)
   - `ex_w4_loadCellPtrConst` / `ex_w4_loadCellPtrReg`

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.Macros

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.W3LiveState
open HermiteSVP.Bkz.W3Macros
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
open HermiteSVP.W4.Primitives HermiteSVP.W4.Program

/-! ## Section 1: 64-Bit Constant Loader `loadConst11` & `ex_loadConst7` -/

theorem signExtend12_ofNat_lt2048 (v : Nat) (hv : v < 2048) :
    signExtend12 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  unfold signExtend12
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  split_ifs <;> omega

theorem loadConst11_value (v : Nat) (hv : v < 2 ^ 64) :
    ((((((((((BitVec.ofNat 64 (v / 36028797018963968) <<< (11 : Nat)) +
      BitVec.ofNat 64 ((v / 17592186044416) % 2048)) <<< (11 : Nat)) +
      BitVec.ofNat 64 ((v / 8589934592) % 2048)) <<< (11 : Nat)) +
      BitVec.ofNat 64 ((v / 4194304) % 2048)) <<< (11 : Nat)) +
      BitVec.ofNat 64 ((v / 2048) % 2048)) <<< (11 : Nat)) +
      BitVec.ofNat 64 (v % 2048)) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

theorem ex_loadConst7 {whole : Image} {regions : Option MemoryRegions} {start : Nat}
    (hb : start + 7 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (v : Nat) (hv : v < 2 ^ 44)
    (hcode : CodeSlice whole start (loadConst7 rd v))
    (s : State) (hpc : s.pc = pcAt start) :
    ∃ t, Cps whole regions s t 7 7 ∧ t.pc = pcAt (start + 7) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 v ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := loadConst7_at (regions := regions) hb rd hrd v hv hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem ex_loadConst11 {whole : Image} {regions : Option MemoryRegions} {start : Nat}
    (hb : start + 11 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (v : Nat) (hv : v < 2 ^ 64)
    (hcode : CodeSlice whole start (loadConst11 rd v))
    (s : State) (hpc : s.pc = pcAt start) :
    ∃ t, Cps whole regions s t 11 11 ∧ t.pc = pcAt (start + 11) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 v ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hsafe : Safe whole regions (loadConst11 rd v) s :=
    FixedMemorySafety.pure_safe whole regions s (loadConst11 rd v) rfl
  have hadv : ∀ i ∈ loadConst11 rd v, StraightExecution.Advances i :=
    SignedControl.advances_of_all _ rfl
  have hcps : Cps whole regions s (runBlock (loadConst11 rd v) s) 11 11 := by
    intro fuel
    have h := block_at (loadConst11 rd v) hadv whole start hb hcode s hpc fuel regions hsafe
    have hcyc : ((loadConst11 rd v).map fun i => instructionCycles (.base i)).sum = 11 := rfl
    rw [len_loadConst11, hcyc] at h
    exact h
  have hpc_t : (runBlock (loadConst11 rd v) s).pc = pcAt (start + 11) := by
    rw [block_pc (loadConst11 rd v) hadv s, hpc, len_loadConst11]; exact pc_add start 11
  have h5 := signExtend12_ofNat_lt2048 (v / 36028797018963968) (by omega)
  have h4 := signExtend12_ofNat_lt2048 ((v / 17592186044416) % 2048) (Nat.mod_lt _ (by decide))
  have h3 := signExtend12_ofNat_lt2048 ((v / 8589934592) % 2048) (Nat.mod_lt _ (by decide))
  have h2 := signExtend12_ofNat_lt2048 ((v / 4194304) % 2048) (Nat.mod_lt _ (by decide))
  have h1 := signExtend12_ofNat_lt2048 ((v / 2048) % 2048) (Nat.mod_lt _ (by decide))
  have h0 := signExtend12_ofNat_lt2048 (v % 2048) (Nat.mod_lt _ (by decide))
  have hreg_rd : (runBlock (loadConst11 rd v) s).getReg rd = BitVec.ofNat 64 v := by
    have hx0 : s.getReg .x0 = 0#64 := rfl
    simp only [loadConst11, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq hrd, hx0, BitVec.zero_add,
      h5, h4, h3, h2, h1, h0, BitVec.toNat_ofNat]
    exact loadConst11_value v hv
  have hreg_other : ∀ r, r ≠ rd → (runBlock (loadConst11 rd v) s).getReg r = s.getReg r := by
    intro r hne
    simp only [loadConst11, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hne.symm]
  have hmem : (runBlock (loadConst11 rd v) s).mem = s.mem := by
    simp only [loadConst11, runBlock, List.foldl, execInstrBr, MachineState.setPC, MachineState.setReg]
  exact ⟨_, hcps, hpc_t, hmem, hreg_rd, hreg_other⟩

/-! ## Section 2: Opaque Single-Step ALU, Shift, & Branch/Jump Combinators -/

theorem ex_addi {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 : Reg) (hrd : rd ≠ .x0) (imm : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 + signExtend12 imm ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.ADDI rd rs1 imm) rfl hcode s hpc
  refine ⟨_, h.1, h.2.1, h.2.2, ?_, fun r hne => by
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]

theorem ex_add {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 + s.getReg rs2 ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.ADD rd rs1 rs2) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

theorem ex_sub {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 - s.getReg rs2 ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.SUB rd rs1 rs2) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

theorem ex_and {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.AND rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 &&& s.getReg rs2 ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.AND rd rs1 rs2) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

theorem ex_xor {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.XOR rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 ^^^ s.getReg rs2 ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.XOR rd rs1 rs2) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

theorem ex_sltu {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SLTU rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (if (s.getReg rs1).toNat < (s.getReg rs2).toNat then 1#64 else 0#64) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.SLTU rd rs1 rs2) rfl hcode s hpc
  refine ⟨_, h.1, h.2.1, h.2.2, ?_,
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]
  by_cases hlt : (s.getReg rs1).toNat < (s.getReg rs2).toNat
  · have hu : (s.getReg rs1).ult (s.getReg rs2) = true := by simp [BitVec.ult, hlt]
    simp [hu, hlt]
  · have hu : (s.getReg rs1).ult (s.getReg rs2) = false := by simp [BitVec.ult, hlt]
    simp [hu, hlt]

theorem ex_srli {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 : Reg) (hrd : rd ≠ .x0) (sh : BitVec 6)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 sh)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 >>> sh.toNat ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.SRLI rd rs1 sh) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

theorem ex_sll {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SLL rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 <<< ((s.getReg rs2).toNat % 64) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hc := w4_sll_step_at (regions := regions) hb rd rs1 rs2 hcode s hpc
  refine ⟨_, hc, ?_, by simp [execInstrBr], ?_,
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd,
      BitVec.toNat_and, Nat.and_two_pow_sub_one_eq_mod]

theorem ex_srl {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SRL rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 >>> ((s.getReg rs2).toNat % 64) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hc := w4_srl_step_at (regions := regions) hb rd rs1 rs2 hcode s hpc
  refine ⟨_, hc, ?_, by simp [execInstrBr], ?_,
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd,
      BitVec.toNat_and, Nat.and_two_pow_sub_one_eq_mod]

theorem ex_jal_x0 {whole : Image} {regions : Option MemoryRegions} {idx tgt : Nat}
    (hb : idx < 2 ^ 18) (ht : tgt < 2 ^ 18)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.JAL .x0 (jalOff idx tgt))))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt tgt ∧ t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) := by
  have hc := step_at (whole := whole) (regions := regions) (by omega) (.JAL .x0 (jalOff idx tgt))
    hcode s hpc (by cases regions <;> rfl) (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])
  refine ⟨_, hc, ?_, by simp [execInstrBr], fun r => by
    simp only [execInstrBr, MachineState.getReg_setPC]
    cases r <;> simp [MachineState.setReg, MachineState.getReg]⟩
  change s.pc + signExtend21 (jalOff idx tgt) = pcAt tgt
  rw [hpc]; exact pcAt_add_jalOff hb ht

/-- 3-instruction `bltu`: `[.SLTU .x31 r1 r2, .BEQ .x31 .x0 8, .JAL .x0 (jalOff (idx+2) tgt)]`.
Jumps to `tgt` iff `r1.toNat < r2.toNat`, else falls through to `idx + 3`. Clobbers `x31`. -/
theorem ex_sltu_beq_jal {whole : Image} {regions : Option MemoryRegions} {idx tgt : Nat}
    (hb : idx + 3 < 2 ^ 18) (ht : tgt < 2 ^ 18) (r1 r2 : Reg)
    (h0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.SLTU .x31 r1 r2)))
    (h1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 8)))
    (h2 : (whole.code[idx + 2]?).bind decodeInstruction = some (.base (.JAL .x0 (jalOff (idx + 2) tgt))))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t bs, Cps whole regions s t bs bs ∧ bs ≤ 3 ∧
      t.pc = pcAt (if (s.getReg r1).toNat < (s.getReg r2).toNat then tgt else idx + 3) ∧
      t.mem = s.mem ∧ (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_sltu (by omega) .x31 r1 r2 (by decide) h0 s hpc
  obtain ⟨s2, bs2, c2, hbs2, pc2, m2, r2_oth⟩ := ex_beq_jal (by omega) ht .x31 .x0 h1 h2 s1 pc1
  have hcond : (s1.getReg .x31 ≠ s1.getReg .x0) ↔ (s.getReg r1).toNat < (s.getReg r2).toNat := by
    rw [r1_31]; change (if (s.getReg r1).toNat < (s.getReg r2).toNat then 1#64 else 0#64) ≠ 0#64 ↔ _
    by_cases hlt : (s.getReg r1).toNat < (s.getReg r2).toNat
    · simp [hlt]
    · simp [hlt]
  refine ⟨s2, 1 + bs2, c1.trans c2, by omega, ?_, m2.trans m1, fun r hne => (r2_oth r).trans (r1_oth r hne)⟩
  rw [pc2]
  by_cases hlt : (s.getReg r1).toNat < (s.getReg r2).toNat
  · rw [ite_eq_right (hcond.mpr hlt), ite_eq_left hlt]
  · have heq0 : s1.getReg .x31 = s1.getReg .x0 := Classical.byContradiction (fun hne => hlt (hcond.mp hne))
    rw [ite_eq_left heq0, ite_eq_right hlt]

theorem codeSlice_append {img : Image} {start : Nat} {xs ys : List Instr}
    (h : CodeSlice img start (xs ++ ys)) :
    CodeSlice img start xs ∧ CodeSlice img (start + xs.length) ys := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h1 := h j (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at h1
  · have h1 := h (xs.length + j) (by rw [List.length_append]; omega)
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
    rwa [← Nat.add_assoc] at h1

theorem codeSlice_head {img : Image} {start : Nat} {i : Instr} {rest : List Instr}
    (h : CodeSlice img start (i :: rest)) :
    (img.code[start]?).bind decodeInstruction = some (.base i) := by
  have h0 := h 0 (by simp)
  simpa only [Nat.add_zero, List.getElem_cons_zero] using h0

theorem codeSlice_tail {img : Image} {start : Nat} {i : Instr} {rest : List Instr}
    (h : CodeSlice img start (i :: rest)) :
    CodeSlice img (start + 1) rest := by
  intro j hj
  have h1 := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1

theorem ex_w4_ld_const_slice {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 9 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0)
    (wk : W4WordKind) (idx : Nat) (hwp : (⟨wk, idx⟩ : W4Word).placed w4)
    (hv : wk.toRegion.base w4 + 8 * idx < 2 ^ 44)
    (hcode : CodeSlice ext start (w4LdConst rd (wk.toRegion.base w4 + 8 * idx)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 9 9 ∧ t.pc = pcAt (start + 9) ∧ t.mem = s.mem ∧
      t.getReg rd = w4Words ⟨wk, idx⟩ ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨h0, hrest⟩ := codeSlice_append hcode
  rw [len_loadConst7] at hrest
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) (codeSlice_head hrest) s1 pc1
  have hptr : s2.getReg .x31 = (⟨wk, idx⟩ : W4Word).address w4 heap := by
    rw [r2_31, r1_oth .x29 (by decide), h29, r1_31, ← BitVec.ofNat_add]; rfl
  have h3 := w4_load_word (by omega) rd .x31 hrd (codeSlice_head (codeSlice_tail hrest)) s2 pc2
    (realizes.of_mem_eq (m2.trans m1)) acc ⟨wk, idx⟩ hwp hptr
  refine ⟨_, (c1.trans c2).trans h3.1, ?_, h3.2.2.1.trans (m2.trans m1), h3.2.2.2.1, fun r hr1 hr2 =>
    (h3.2.2.2.2 r hr1).trans ((r2_oth r hr2).trans (r1_oth r hr2))⟩
  have hp := h3.2.1; rw [show start + 7 + 1 + 1 = start + 9 by omega] at hp; exact hp

theorem ex_w4_sd_const_slice {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 9 < 2 ^ 40) (rs : Reg) (hrs : rs ≠ .x31)
    (wk : W4WordKind) (idx : Nat) (hwp : (⟨wk, idx⟩ : W4Word).placed w4)
    (hv : wk.toRegion.base w4 + 8 * idx < 2 ^ 44)
    (hcode : CodeSlice ext start (w4SdConst rs (wk.toRegion.base w4 + 8 * idx)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 9 9 ∧ t.pc = pcAt (start + 9) ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
        (fun x => if x = ⟨wk, idx⟩ then s.getReg rs else w4Words x) ∧
      ControlFrame s t heap ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨h0, hrest⟩ := codeSlice_append hcode
  rw [len_loadConst7] at hrest
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) (codeSlice_head hrest) s1 pc1
  have hptr : s2.getReg .x31 = (⟨wk, idx⟩ : W4Word).address w4 heap := by
    rw [r2_31, r1_oth .x29 (by decide), h29, r1_31, ← BitVec.ofNat_add]; rfl
  have hrs_eq : s2.getReg rs = s.getReg rs := (r2_oth rs hrs).trans (r1_oth rs hrs)
  have h3 := w4_store_word (by omega) .x31 rs (codeSlice_head (codeSlice_tail hrest)) s2 pc2
    (realizes.of_mem_eq (m2.trans m1)) acc ⟨wk, idx⟩ hwp hptr
  rw [hrs_eq] at h3
  refine ⟨_, (c1.trans c2).trans h3.1, ?_, h3.2.2.1, fun slot hslot => (h3.2.2.2.1 slot hslot).trans (congrFun (m2.trans m1) _),
    fun r hr => (h3.2.2.2.2 r).trans ((r2_oth r hr).trans (r1_oth r hr))⟩
  have hp := h3.2.1; rw [show start + 7 + 1 + 1 = start + 9 by omega] at hp; exact hp

theorem ex_w4_ld_w3p_slice {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 9 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0)
    (idx : Nat) (hwp : (⟨.w3Persist, idx⟩ : W3Word).placed w4.bkzCfg)
    (hv : W3Region.w3Persist.base w4.bkzCfg + 8 * idx < 2 ^ 44)
    (hcode : CodeSlice ext start (w4LdConst rd (W3Region.w3Persist.base w4.bkzCfg + 8 * idx)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 9 9 ∧ t.pc = pcAt (start + 9) ∧ t.mem = s.mem ∧
      t.getReg rd = w3Words ⟨.w3Persist, idx⟩ ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨h0, hrest⟩ := codeSlice_append hcode
  rw [len_loadConst7] at hrest
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) (codeSlice_head hrest) s1 pc1
  have hptr : s2.getReg .x31 = (⟨.w3Persist, idx⟩ : W3Word).address w4.bkzCfg heap := by
    rw [r2_31, r1_oth .x29 (by decide), h29, r1_31, ← BitVec.ofNat_add]; rfl
  have h3 := w4_load_w3Word (by omega) rd .x31 hrd (codeSlice_head (codeSlice_tail hrest)) s2 pc2
    (realizes.of_mem_eq (m2.trans m1)) acc ⟨.w3Persist, idx⟩ hwp hptr
  refine ⟨_, (c1.trans c2).trans h3.1, ?_, h3.2.2.1.trans (m2.trans m1), h3.2.2.2.1, fun r hr1 hr2 =>
    (h3.2.2.2.2 r hr1).trans ((r2_oth r hr2).trans (r1_oth r hr2))⟩
  have hp := h3.2.1; rw [show start + 7 + 1 + 1 = start + 9 by omega] at hp; exact hp

theorem ex_w4_sd_w3p_slice {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 9 < 2 ^ 40) (rs : Reg) (hrs : rs ≠ .x31)
    (idx : Nat) (hwp : (⟨.w3Persist, idx⟩ : W3Word).placed w4.bkzCfg)
    (hv : W3Region.w3Persist.base w4.bkzCfg + 8 * idx < 2 ^ 44)
    (hcode : CodeSlice ext start (w4SdConst rs (W3Region.w3Persist.base w4.bkzCfg + 8 * idx)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 9 9 ∧ t.pc = pcAt (start + 9) ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words
        (fun x => if x = ⟨.w3Persist, idx⟩ then s.getReg rs else w3Words x) w4Words ∧
      ControlFrame s t heap ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨h0, hrest⟩ := codeSlice_append hcode
  rw [len_loadConst7] at hrest
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) (codeSlice_head hrest) s1 pc1
  have hptr : s2.getReg .x31 = (⟨.w3Persist, idx⟩ : W3Word).address w4.bkzCfg heap := by
    rw [r2_31, r1_oth .x29 (by decide), h29, r1_31, ← BitVec.ofNat_add]; rfl
  have hrs_eq : s2.getReg rs = s.getReg rs := (r2_oth rs hrs).trans (r1_oth rs hrs)
  have h3 := w4_store_w3Word (by omega) .x31 rs (codeSlice_head (codeSlice_tail hrest)) s2 pc2
    (realizes.of_mem_eq (m2.trans m1)) acc ⟨.w3Persist, idx⟩ hwp hptr
  rw [hrs_eq] at h3
  refine ⟨_, (c1.trans c2).trans h3.1, ?_, h3.2.2.1, fun slot hslot => (h3.2.2.2.1 slot hslot).trans (congrFun (m2.trans m1) _),
    fun r hr => (h3.2.2.2.2 r).trans ((r2_oth r hr).trans (r1_oth r hr))⟩
  have hp := h3.2.1; rw [show start + 7 + 1 + 1 = start + 9 by omega] at hp; exact hp

theorem ex_w4_ld_arr_slice {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 11 < 2 ^ 40) (rd idxReg : Reg) (hrd : rd ≠ .x0) (hidx_ne : idxReg ≠ .x31)
    (wk : W4WordKind) (hwp : (⟨wk, idx⟩ : W4Word).placed w4)
    (hv : wk.toRegion.base w4 < 2 ^ 44) (hidx_lt : idx < 2 ^ 60)
    (hcode : CodeSlice ext start (w4LdArr rd idxReg (wk.toRegion.base w4)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx_reg : s.getReg idxReg = BitVec.ofNat 64 idx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 11 11 ∧ t.pc = pcAt (start + 11) ∧ t.mem = s.mem ∧
      t.getReg rd = w4Words ⟨wk, idx⟩ ∧
      (∀ r, r ≠ rd → r ≠ .x16 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨h0, hrest⟩ := codeSlice_append hcode
  rw [len_loadConst7] at hrest
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) (codeSlice_head hrest) s1 pc1
  have hr2 := codeSlice_tail hrest
  obtain ⟨s3, c3, pc3, m3, r3_16, r3_oth⟩ := ex_slli (by omega) .x16 idxReg (by decide) 3#6 (codeSlice_head hr2) s2 pc2
  have hr3 := codeSlice_tail hr2
  obtain ⟨s4, c4, pc4, m4, r4_31, r4_oth⟩ := ex_add (by omega) .x31 .x31 .x16 (by decide) (codeSlice_head hr3) s3 pc3
  have h16_val : s3.getReg .x16 = BitVec.ofNat 64 (8 * idx) := by
    rw [r3_16, r2_oth idxReg hidx_ne, r1_oth idxReg hidx_ne, hidx_reg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h8 : 2 ^ (3 % 2 ^ 6) = 8 := by decide
    rw [h8]; omega
  have hptr : s4.getReg .x31 = (⟨wk, idx⟩ : W4Word).address w4 heap := by
    rw [r4_31, r3_oth .x31 (by decide), r2_31, r1_oth .x29 (by decide), h29, r1_31, h16_val,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold W4Word.offset W4WordKind.base; dsimp only; omega)
  have hm41 : s4.mem = s.mem := m4.trans (m3.trans (m2.trans m1))
  have h5 := w4_load_word (by omega) rd .x31 hrd (codeSlice_head (codeSlice_tail hr3)) s4 pc4
    (realizes.of_mem_eq hm41) acc ⟨wk, idx⟩ hwp hptr
  refine ⟨_, (((c1.trans c2).trans c3).trans c4).trans h5.1, ?_, h5.2.2.1.trans hm41, h5.2.2.2.1,
    fun r hr1 hr2 hr3 => (h5.2.2.2.2 r hr1).trans ((r4_oth r hr3).trans ((r3_oth r hr2).trans ((r2_oth r hr3).trans (r1_oth r hr3))))⟩
  have hp := h5.2.1; rw [show start + 7 + 1 + 1 + 1 + 1 = start + 11 by omega] at hp; exact hp

theorem ex_w4_sd_arr_slice {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 11 < 2 ^ 40) (rs idxReg : Reg) (hrs16 : rs ≠ .x16) (hrs31 : rs ≠ .x31)
    (hidx_ne : idxReg ≠ .x31)
    (wk : W4WordKind) (hwp : (⟨wk, idx⟩ : W4Word).placed w4)
    (hv : wk.toRegion.base w4 < 2 ^ 44) (hidx_lt : idx < 2 ^ 60)
    (hcode : CodeSlice ext start (w4SdArr rs idxReg (wk.toRegion.base w4)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx_reg : s.getReg idxReg = BitVec.ofNat 64 idx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 11 11 ∧ t.pc = pcAt (start + 11) ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
        (fun x => if x = ⟨wk, idx⟩ then s.getReg rs else w4Words x) ∧
      ControlFrame s t heap ∧
      (∀ r, r ≠ .x16 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨h0, hrest⟩ := codeSlice_append hcode
  rw [len_loadConst7] at hrest
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) (codeSlice_head hrest) s1 pc1
  have hr2 := codeSlice_tail hrest
  obtain ⟨s3, c3, pc3, m3, r3_16, r3_oth⟩ := ex_slli (by omega) .x16 idxReg (by decide) 3#6 (codeSlice_head hr2) s2 pc2
  have hr3 := codeSlice_tail hr2
  obtain ⟨s4, c4, pc4, m4, r4_31, r4_oth⟩ := ex_add (by omega) .x31 .x31 .x16 (by decide) (codeSlice_head hr3) s3 pc3
  have h16_val : s3.getReg .x16 = BitVec.ofNat 64 (8 * idx) := by
    rw [r3_16, r2_oth idxReg hidx_ne, r1_oth idxReg hidx_ne, hidx_reg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h8 : 2 ^ (3 % 2 ^ 6) = 8 := by decide
    rw [h8]; omega
  have hptr : s4.getReg .x31 = (⟨wk, idx⟩ : W4Word).address w4 heap := by
    rw [r4_31, r3_oth .x31 (by decide), r2_31, r1_oth .x29 (by decide), h29, r1_31, h16_val,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold W4Word.offset W4WordKind.base; dsimp only; omega)
  have hm41 : s4.mem = s.mem := m4.trans (m3.trans (m2.trans m1))
  have hrs_eq : s4.getReg rs = s.getReg rs :=
    (r4_oth rs hrs31).trans ((r3_oth rs hrs16).trans ((r2_oth rs hrs31).trans (r1_oth rs hrs31)))
  have h5 := w4_store_word (by omega) .x31 rs (codeSlice_head (codeSlice_tail hr3)) s4 pc4
    (realizes.of_mem_eq hm41) acc ⟨wk, idx⟩ hwp hptr
  rw [hrs_eq] at h5
  refine ⟨_, (((c1.trans c2).trans c3).trans c4).trans h5.1, ?_, h5.2.2.1,
    fun slot hslot => (h5.2.2.2.1 slot hslot).trans (congrFun hm41 _),
    fun r hr1 hr2 => (h5.2.2.2.2 r).trans ((r4_oth r hr2).trans ((r3_oth r hr1).trans ((r2_oth r hr2).trans (r1_oth r hr2))))⟩
  have hp := h5.2.1; rw [show start + 7 + 1 + 1 + 1 + 1 = start + 11 by omega] at hp; exact hp

theorem ex_w4_load_tbl_ptr_slice {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    (hb : start + 10 < 2 ^ 40) (rd idxReg : Reg)
    (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hidx_ne_rd : idxReg ≠ rd)
    (hv : W4Region.w4Table.base w4 < 2 ^ 44) (hidx_lt : idx < 2 ^ 57)
    (hcode : CodeSlice ext start (w4LoadTblPtr rd idxReg (W4Region.w4Table.base w4)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx_reg : s.getReg idxReg = BitVec.ofNat 64 idx) :
    ∃ t, Cps ext regions s t 10 10 ∧ t.pc = pcAt (start + 10) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * idx) ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨h0, hrest⟩ := codeSlice_append hcode
  rw [len_loadConst7] at hrest
  obtain ⟨s1, c1, pc1, m1, r1_rd, r1_oth⟩ := ex_loadConst7 (by omega) rd hrd0 _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_rd, r2_oth⟩ := ex_add (by omega) rd .x29 rd hrd0 (codeSlice_head hrest) s1 pc1
  have hr2 := codeSlice_tail hrest
  obtain ⟨s3, c3, pc3, m3, r3_31, r3_oth⟩ := ex_slli (by omega) .x31 idxReg (by decide) 7#6 (codeSlice_head hr2) s2 pc2
  obtain ⟨s4, c4, pc4, m4, r4_rd, r4_oth⟩ := ex_add (by omega) rd rd .x31 hrd0 (codeSlice_head (codeSlice_tail hr2)) s3 pc3
  have h31_val : s3.getReg .x31 = BitVec.ofNat 64 (128 * idx) := by
    rw [r3_31, r2_oth idxReg hidx_ne_rd, r1_oth idxReg hidx_ne_rd, hidx_reg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h128 : 2 ^ (7 % 2 ^ 6) = 128 := by decide
    rw [h128]; omega
  refine ⟨s4, ((c1.trans c2).trans c3).trans c4, ?_, m4.trans (m3.trans (m2.trans m1)), ?_,
    fun r hr1 hr2 => (r4_oth r hr1).trans ((r3_oth r hr2).trans ((r2_oth r hr1).trans (r1_oth r hr1)))⟩
  · simpa [Nat.add_assoc] using pc4
  · rw [r4_rd, r3_oth rd hrd31, r2_rd, r1_oth .x29 hrd29.symm, h29, r1_rd, h31_val,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]

/-! ## Section 3: Opaque `W4Realizes` Memory Combinators (`ld_w4_const`, `ld_arr`, `w4Table`, etc.) -/

theorem ex_w4_ld_const {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 9 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0)
    (wk : W4WordKind) (idx : Nat) (hwp : (⟨wk, idx⟩ : W4Word).placed w4)
    (hv : wk.toRegion.base w4 + 8 * idx < 2 ^ 44)
    (h0 : CodeSlice ext start (loadConst7 .x31 (wk.toRegion.base w4 + 8 * idx)))
    (h7 : (ext.code[start + 7]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x31)))
    (h8 : (ext.code[start + 8]?).bind decodeInstruction = some (.base (.LD rd .x31 0)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 9 9 ∧ t.pc = pcAt (start + 9) ∧ t.mem = s.mem ∧
      t.getReg rd = w4Words ⟨wk, idx⟩ ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) h7 s1 pc1
  have hptr : s2.getReg .x31 = (⟨wk, idx⟩ : W4Word).address w4 heap := by
    rw [r2_31, r1_oth .x29 (by decide), h29, r1_31, ← BitVec.ofNat_add]; rfl
  have h3 := w4_load_word (by omega) rd .x31 hrd h8 s2 pc2 (realizes.of_mem_eq (m2.trans m1)) acc ⟨wk, idx⟩ hwp hptr
  refine ⟨_, (c1.trans c2).trans h3.1, ?_, h3.2.2.1.trans (m2.trans m1), h3.2.2.2.1, fun r hr1 hr2 =>
    (h3.2.2.2.2 r hr1).trans ((r2_oth r hr2).trans (r1_oth r hr2))⟩
  have hp := h3.2.1; rw [show start + 7 + 1 + 1 = start + 9 by omega] at hp; exact hp

theorem ex_w4_sd_const {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 9 < 2 ^ 40) (rs : Reg) (hrs : rs ≠ .x31)
    (wk : W4WordKind) (idx : Nat) (hwp : (⟨wk, idx⟩ : W4Word).placed w4)
    (hv : wk.toRegion.base w4 + 8 * idx < 2 ^ 44)
    (h0 : CodeSlice ext start (loadConst7 .x31 (wk.toRegion.base w4 + 8 * idx)))
    (h7 : (ext.code[start + 7]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x31)))
    (h8 : (ext.code[start + 8]?).bind decodeInstruction = some (.base (.SD .x31 rs 0)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 9 9 ∧ t.pc = pcAt (start + 9) ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
        (fun x => if x = ⟨wk, idx⟩ then s.getReg rs else w4Words x) ∧
      ControlFrame s t heap ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) h7 s1 pc1
  have hptr : s2.getReg .x31 = (⟨wk, idx⟩ : W4Word).address w4 heap := by
    rw [r2_31, r1_oth .x29 (by decide), h29, r1_31, ← BitVec.ofNat_add]; rfl
  have hrs_eq : s2.getReg rs = s.getReg rs := (r2_oth rs hrs).trans (r1_oth rs hrs)
  have h3 := w4_store_word (by omega) .x31 rs h8 s2 pc2 (realizes.of_mem_eq (m2.trans m1)) acc ⟨wk, idx⟩ hwp hptr
  rw [hrs_eq] at h3
  refine ⟨_, (c1.trans c2).trans h3.1, ?_, h3.2.2.1, fun slot hslot => (h3.2.2.2.1 slot hslot).trans (congrFun (m2.trans m1) _),
    fun r hr => (h3.2.2.2.2 r).trans ((r2_oth r hr).trans (r1_oth r hr))⟩
  have hp := h3.2.1; rw [show start + 7 + 1 + 1 = start + 9 by omega] at hp; exact hp

theorem ex_w4_ld_w3p {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 9 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0)
    (idx : Nat) (hwp : (⟨.w3Persist, idx⟩ : W3Word).placed w4.bkzCfg)
    (hv : W3Region.w3Persist.base w4.bkzCfg + 8 * idx < 2 ^ 44)
    (h0 : CodeSlice ext start (loadConst7 .x31 (W3Region.w3Persist.base w4.bkzCfg + 8 * idx)))
    (h7 : (ext.code[start + 7]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x31)))
    (h8 : (ext.code[start + 8]?).bind decodeInstruction = some (.base (.LD rd .x31 0)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 9 9 ∧ t.pc = pcAt (start + 9) ∧ t.mem = s.mem ∧
      t.getReg rd = w3Words ⟨.w3Persist, idx⟩ ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) h7 s1 pc1
  have hptr : s2.getReg .x31 = (⟨.w3Persist, idx⟩ : W3Word).address w4.bkzCfg heap := by
    rw [r2_31, r1_oth .x29 (by decide), h29, r1_31, ← BitVec.ofNat_add]; rfl
  have h3 := w4_load_w3Word (by omega) rd .x31 hrd h8 s2 pc2 (realizes.of_mem_eq (m2.trans m1)) acc ⟨.w3Persist, idx⟩ hwp hptr
  refine ⟨_, (c1.trans c2).trans h3.1, ?_, h3.2.2.1.trans (m2.trans m1), h3.2.2.2.1, fun r hr1 hr2 =>
    (h3.2.2.2.2 r hr1).trans ((r2_oth r hr2).trans (r1_oth r hr2))⟩
  have hp := h3.2.1; rw [show start + 7 + 1 + 1 = start + 9 by omega] at hp; exact hp

theorem ex_w4_sd_w3p {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 9 < 2 ^ 40) (rs : Reg) (hrs : rs ≠ .x31)
    (idx : Nat) (hwp : (⟨.w3Persist, idx⟩ : W3Word).placed w4.bkzCfg)
    (hv : W3Region.w3Persist.base w4.bkzCfg + 8 * idx < 2 ^ 44)
    (h0 : CodeSlice ext start (loadConst7 .x31 (W3Region.w3Persist.base w4.bkzCfg + 8 * idx)))
    (h7 : (ext.code[start + 7]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x31)))
    (h8 : (ext.code[start + 8]?).bind decodeInstruction = some (.base (.SD .x31 rs 0)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 9 9 ∧ t.pc = pcAt (start + 9) ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words
        (fun x => if x = ⟨.w3Persist, idx⟩ then s.getReg rs else w3Words x) w4Words ∧
      ControlFrame s t heap ∧
      (∀ r, r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) h7 s1 pc1
  have hptr : s2.getReg .x31 = (⟨.w3Persist, idx⟩ : W3Word).address w4.bkzCfg heap := by
    rw [r2_31, r1_oth .x29 (by decide), h29, r1_31, ← BitVec.ofNat_add]; rfl
  have hrs_eq : s2.getReg rs = s.getReg rs := (r2_oth rs hrs).trans (r1_oth rs hrs)
  have h3 := w4_store_w3Word (by omega) .x31 rs h8 s2 pc2 (realizes.of_mem_eq (m2.trans m1)) acc ⟨.w3Persist, idx⟩ hwp hptr
  rw [hrs_eq] at h3
  refine ⟨_, (c1.trans c2).trans h3.1, ?_, h3.2.2.1, fun slot hslot => (h3.2.2.2.1 slot hslot).trans (congrFun (m2.trans m1) _),
    fun r hr => (h3.2.2.2.2 r).trans ((r2_oth r hr).trans (r1_oth r hr))⟩
  have hp := h3.2.1; rw [show start + 7 + 1 + 1 = start + 9 by omega] at hp; exact hp

theorem ex_w4_ld_arr {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 11 < 2 ^ 40) (rd idxReg : Reg) (hrd : rd ≠ .x0) (hidx_ne : idxReg ≠ .x31)
    (wk : W4WordKind) (hwp : (⟨wk, idx⟩ : W4Word).placed w4)
    (hv : wk.toRegion.base w4 < 2 ^ 44) (hidx_lt : idx < 2 ^ 60)
    (h0 : CodeSlice ext start (loadConst7 .x31 (wk.toRegion.base w4)))
    (h7 : (ext.code[start + 7]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x31)))
    (h8 : (ext.code[start + 8]?).bind decodeInstruction = some (.base (.SLLI .x16 idxReg 3#6)))
    (h9 : (ext.code[start + 9]?).bind decodeInstruction = some (.base (.ADD .x31 .x31 .x16)))
    (h10 : (ext.code[start + 10]?).bind decodeInstruction = some (.base (.LD rd .x31 0)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx_reg : s.getReg idxReg = BitVec.ofNat 64 idx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 11 11 ∧ t.pc = pcAt (start + 11) ∧ t.mem = s.mem ∧
      t.getReg rd = w4Words ⟨wk, idx⟩ ∧
      (∀ r, r ≠ rd → r ≠ .x16 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) h7 s1 pc1
  obtain ⟨s3, c3, pc3, m3, r3_16, r3_oth⟩ := ex_slli (by omega) .x16 idxReg (by decide) 3#6 h8 s2 pc2
  obtain ⟨s4, c4, pc4, m4, r4_31, r4_oth⟩ := ex_add (by omega) .x31 .x31 .x16 (by decide) h9 s3 pc3
  have h16_val : s3.getReg .x16 = BitVec.ofNat 64 (8 * idx) := by
    rw [r3_16, r2_oth idxReg hidx_ne, r1_oth idxReg hidx_ne, hidx_reg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h8 : 2 ^ (3 % 2 ^ 6) = 8 := by decide
    rw [h8]; omega
  have hptr : s4.getReg .x31 = (⟨wk, idx⟩ : W4Word).address w4 heap := by
    rw [r4_31, r3_oth .x31 (by decide), r2_31, r1_oth .x29 (by decide), h29, r1_31, h16_val,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold W4Word.offset W4WordKind.base; dsimp only; omega)
  have hm41 : s4.mem = s.mem := m4.trans (m3.trans (m2.trans m1))
  have h5 := w4_load_word (by omega) rd .x31 hrd h10 s4 pc4 (realizes.of_mem_eq hm41) acc ⟨wk, idx⟩ hwp hptr
  refine ⟨_, (((c1.trans c2).trans c3).trans c4).trans h5.1, ?_, h5.2.2.1.trans hm41, h5.2.2.2.1,
    fun r hr1 hr2 hr3 => (h5.2.2.2.2 r hr1).trans ((r4_oth r hr3).trans ((r3_oth r hr2).trans ((r2_oth r hr3).trans (r1_oth r hr3))))⟩
  have hp := h5.2.1; rw [show start + 7 + 1 + 1 + 1 + 1 = start + 11 by omega] at hp; exact hp

theorem ex_w4_sd_arr {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 11 < 2 ^ 40) (rs idxReg : Reg) (hrs16 : rs ≠ .x16) (hrs31 : rs ≠ .x31)
    (hidx_ne : idxReg ≠ .x31)
    (wk : W4WordKind) (hwp : (⟨wk, idx⟩ : W4Word).placed w4)
    (hv : wk.toRegion.base w4 < 2 ^ 44) (hidx_lt : idx < 2 ^ 60)
    (h0 : CodeSlice ext start (loadConst7 .x31 (wk.toRegion.base w4)))
    (h7 : (ext.code[start + 7]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x31)))
    (h8 : (ext.code[start + 8]?).bind decodeInstruction = some (.base (.SLLI .x16 idxReg 3#6)))
    (h9 : (ext.code[start + 9]?).bind decodeInstruction = some (.base (.ADD .x31 .x31 .x16)))
    (h10 : (ext.code[start + 10]?).bind decodeInstruction = some (.base (.SD .x31 rs 0)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx_reg : s.getReg idxReg = BitVec.ofNat 64 idx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 11 11 ∧ t.pc = pcAt (start + 11) ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
        (fun x => if x = ⟨wk, idx⟩ then s.getReg rs else w4Words x) ∧
      ControlFrame s t heap ∧
      (∀ r, r ≠ .x16 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨s1, c1, pc1, m1, r1_31, r1_oth⟩ := ex_loadConst7 (by omega) .x31 (by decide) _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_31, r2_oth⟩ := ex_add (by omega) .x31 .x29 .x31 (by decide) h7 s1 pc1
  obtain ⟨s3, c3, pc3, m3, r3_16, r3_oth⟩ := ex_slli (by omega) .x16 idxReg (by decide) 3#6 h8 s2 pc2
  obtain ⟨s4, c4, pc4, m4, r4_31, r4_oth⟩ := ex_add (by omega) .x31 .x31 .x16 (by decide) h9 s3 pc3
  have h16_val : s3.getReg .x16 = BitVec.ofNat 64 (8 * idx) := by
    rw [r3_16, r2_oth idxReg hidx_ne, r1_oth idxReg hidx_ne, hidx_reg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h8 : 2 ^ (3 % 2 ^ 6) = 8 := by decide
    rw [h8]; omega
  have hptr : s4.getReg .x31 = (⟨wk, idx⟩ : W4Word).address w4 heap := by
    rw [r4_31, r3_oth .x31 (by decide), r2_31, r1_oth .x29 (by decide), h29, r1_31, h16_val,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold W4Word.offset W4WordKind.base; dsimp only; omega)
  have hm41 : s4.mem = s.mem := m4.trans (m3.trans (m2.trans m1))
  have hrs_eq : s4.getReg rs = s.getReg rs :=
    (r4_oth rs hrs31).trans ((r3_oth rs hrs16).trans ((r2_oth rs hrs31).trans (r1_oth rs hrs31)))
  have h5 := w4_store_word (by omega) .x31 rs h10 s4 pc4 (realizes.of_mem_eq hm41) acc ⟨wk, idx⟩ hwp hptr
  rw [hrs_eq] at h5
  refine ⟨_, (((c1.trans c2).trans c3).trans c4).trans h5.1, ?_, h5.2.2.1,
    fun slot hslot => (h5.2.2.2.1 slot hslot).trans (congrFun hm41 _),
    fun r hr1 hr2 => (h5.2.2.2.2 r).trans ((r4_oth r hr2).trans ((r3_oth r hr1).trans ((r2_oth r hr2).trans (r1_oth r hr2))))⟩
  have hp := h5.2.1; rw [show start + 7 + 1 + 1 + 1 + 1 = start + 11 by omega] at hp; exact hp

/-- Exact 10-instruction `load_tbl_ptr rd idxReg`: `rd := heap + w4Table.base + 128 * idx`. -/
theorem ex_w4_load_tbl_ptr {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    (hb : start + 10 < 2 ^ 40) (rd idxReg : Reg)
    (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hidx_ne_rd : idxReg ≠ rd)
    (hv : W4Region.w4Table.base w4 < 2 ^ 44) (hidx_lt : idx < 2 ^ 57)
    (h0 : CodeSlice ext start (loadConst7 rd (W4Region.w4Table.base w4)))
    (h7 : (ext.code[start + 7]?).bind decodeInstruction = some (.base (.ADD rd .x29 rd)))
    (h8 : (ext.code[start + 8]?).bind decodeInstruction = some (.base (.SLLI .x31 idxReg 7#6)))
    (h9 : (ext.code[start + 9]?).bind decodeInstruction = some (.base (.ADD rd rd .x31)))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx_reg : s.getReg idxReg = BitVec.ofNat 64 idx) :
    ∃ t, Cps ext regions s t 10 10 ∧ t.pc = pcAt (start + 10) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * idx) ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨s1, c1, pc1, m1, r1_rd, r1_oth⟩ := ex_loadConst7 (by omega) rd hrd0 _ hv h0 s hpc
  obtain ⟨s2, c2, pc2, m2, r2_rd, r2_oth⟩ := ex_add (by omega) rd .x29 rd hrd0 h7 s1 pc1
  obtain ⟨s3, c3, pc3, m3, r3_31, r3_oth⟩ := ex_slli (by omega) .x31 idxReg (by decide) 7#6 h8 s2 pc2
  obtain ⟨s4, c4, pc4, m4, r4_rd, r4_oth⟩ := ex_add (by omega) rd rd .x31 hrd0 h9 s3 pc3
  have h31_val : s3.getReg .x31 = BitVec.ofNat 64 (128 * idx) := by
    rw [r3_31, r2_oth idxReg hidx_ne_rd, r1_oth idxReg hidx_ne_rd, hidx_reg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h128 : 2 ^ (7 % 2 ^ 6) = 128 := by decide
    rw [h128]; omega
  refine ⟨s4, ((c1.trans c2).trans c3).trans c4, ?_, m4.trans (m3.trans (m2.trans m1)), ?_,
    fun r hr1 hr2 => (r4_oth r hr1).trans ((r3_oth r hr2).trans ((r2_oth r hr1).trans (r1_oth r hr1)))⟩
  · simpa [Nat.add_assoc] using pc4
  · rw [r4_rd, r3_oth rd hrd31, r2_rd, r1_oth .x29 hrd29.symm, h29, r1_rd, h31_val,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]

/-- 1-instruction `LD rd tblPtr (8 * w)` accessing `W4Word ⟨.w4Table, 16 * entryIdx + w⟩`. -/
theorem ex_w4_ld_tbl_word {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions}
    {idx heap entryIdx w : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : idx < 2 ^ 40) (rd tblPtr : Reg) (hrd : rd ≠ .x0)
    (he : entryIdx < 2 ^ w4.mLog2) (hw : w < 16)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.LD rd tblPtr (BitVec.ofNat 12 (8 * w)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (hptr : s.getReg tblPtr = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * entryIdx))
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = w4Words ⟨.w4Table, 16 * entryIdx + w⟩ ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  let ww : W4Word := ⟨.w4Table, 16 * entryIdx + w⟩
  have hwp : ww.placed w4 := by
    unfold W4Word.placed W4WordKind.wordCount W4_ENTRY_WORDS; dsimp only [ww]; omega
  have haddr : s.getReg tblPtr + signExtend12 (BitVec.ofNat 12 (8 * w)) = ww.address w4 heap := by
    rw [hptr, signExtend12_ofNat_lt2048 (8 * w) (by omega), ← BitVec.ofNat_add]
    change BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * entryIdx + 8 * w) =
      BitVec.ofNat 64 (heap + (W4Region.w4Table.base w4 + 8 * (16 * entryIdx + w)))
    congr 1; generalize W4Region.w4Table.base w4 = tb; omega
  have hc := load_step_at (whole := ext) (regions := regions) hb rd tblPtr (BitVec.ofNat 12 (8 * w))
    hcode s hpc (by rw [haddr]; exact acc.w4Word ww hwp)
  refine ⟨_, hc, ?_, by simp [execInstrBr], ?_, fun r hne => by
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, haddr]
    exact realizes.w4WordVal ww hwp

/-- 1-instruction `SD tblPtr rs (8 * w)` updating `W4Word ⟨.w4Table, 16 * entryIdx + w⟩`. -/
theorem ex_w4_sd_tbl_word {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions}
    {idx heap entryIdx w : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : idx < 2 ^ 40) (tblPtr rs : Reg)
    (he : entryIdx < 2 ^ w4.mLog2) (hw : w < 16)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.SD tblPtr rs (BitVec.ofNat 12 (8 * w)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (hptr : s.getReg tblPtr = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * entryIdx))
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
        (fun x => if x = ⟨.w4Table, 16 * entryIdx + w⟩ then s.getReg rs else w4Words x) ∧
      ControlFrame s t heap ∧
      (∀ r, t.getReg r = s.getReg r) := by
  let ww : W4Word := ⟨.w4Table, 16 * entryIdx + w⟩
  have hwp : ww.placed w4 := by
    unfold W4Word.placed W4WordKind.wordCount W4_ENTRY_WORDS; dsimp only [ww]; omega
  have haddr : s.getReg tblPtr + signExtend12 (BitVec.ofNat 12 (8 * w)) = ww.address w4 heap := by
    rw [hptr, signExtend12_ofNat_lt2048 (8 * w) (by omega), ← BitVec.ofNat_add]
    change BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * entryIdx + 8 * w) =
      BitVec.ofNat 64 (heap + (W4Region.w4Table.base w4 + 8 * (16 * entryIdx + w)))
    congr 1; generalize W4Region.w4Table.base w4 = tb; omega
  have hc := store_step_at (whole := ext) (regions := regions) hb tblPtr rs (BitVec.ofNat 12 (8 * w))
    hcode s hpc (by rw [haddr]; exact acc.w4Word ww hwp)
  have hframe : ∀ addr, addr ≠ ww.address w4 heap →
      (execInstrBr s (.SD tblPtr rs (BitVec.ofNat 12 (8 * w)))).getMem addr = s.getMem addr := by
    intro addr hne
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    rw [beq_false_of_ne hne]; rfl
  have hval : (execInstrBr s (.SD tblPtr rs (BitVec.ofNat 12 (8 * w)))).getMem (ww.address w4 heap) = s.getReg rs := by
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    rw [beq_self_eq_true]; rfl
  refine ⟨_, hc, ?_, realizes.of_outside_w4Word acc.space ww hwp (s.getReg rs) hval hframe,
    controlFrame_of_outside_w4Word acc.space ww hwp hframe, fun _ => rfl⟩
  change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1

theorem ex_w4_loadCellPtrConst {whole : Image} {regions : Option MemoryRegions} {start heap : Nat}
    (hb : start + 8 < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29)
    (base stride idx : Nat) (hv : base + 16 + stride * idx < 2 ^ 44)
    (hcode : CodeSlice whole start (loadCellPtrConst rd base stride idx))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap) :
    ∃ t, Cps whole regions s t 8 8 ∧ t.pc = pcAt (start + 8) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := loadCellPtrConst_at (regions := regions) hb rd hrd0 hrd29 base stride idx hv hcode s hpc h29
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem ex_w4_loadCellPtrReg {whole : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    (hb : start + 15 < 2 ^ 40) (rd idxReg : Reg)
    (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hidx_ne_31 : idxReg ≠ .x31)
    (hidx_ne_rd : idxReg ≠ rd)
    (base stride : Nat) (hbase : base + 16 < 2 ^ 44) (hstride : stride < 2 ^ 33)
    (hcode : CodeSlice whole start (loadCellPtrReg rd idxReg base stride))
    (s : State) (hpc : s.pc = pcAt start) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx : s.getReg idxReg = BitVec.ofNat 64 idx) :
    ∃ t, Cps whole regions s t 15 16 ∧ t.pc = pcAt (start + 15) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) := by
  have h := loadCellPtrReg_at (regions := regions) hb rd idxReg hrd0 hrd29 hrd31 hidx_ne_31 hidx_ne_rd
    base stride hbase hstride hcode s hpc h29 hidx
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end HermiteSVP.W4.Macros

#print axioms HermiteSVP.W4.Macros.ex_loadConst11
#print axioms HermiteSVP.W4.Macros.ex_sltu_beq_jal
#print axioms HermiteSVP.W4.Macros.ex_w4_ld_arr
#print axioms HermiteSVP.W4.Macros.ex_w4_sd_arr
#print axioms HermiteSVP.W4.Macros.ex_w4_load_tbl_ptr
#print axioms HermiteSVP.W4.Macros.ex_w4_ld_tbl_word
#print axioms HermiteSVP.W4.Macros.ex_w4_sd_tbl_word
