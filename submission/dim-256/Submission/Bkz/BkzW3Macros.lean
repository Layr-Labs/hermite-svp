import Submission.Bkz.BkzW3LiveState
import Submission.Bkz.BkzEnumWeights

/-!
# Opaque Wave-3 RV64IM Execution Combinators & Repeated Macro Idioms (`BkzW3Macros`)

Provides fast, opaque (`∃ t, ...`) single-step and composite macro theorems tailored to
`blk36_dualBackSub` .. `blk44_w3FrameStep`, preventing `execInstrBr` term expansion:
1. `CodeSlice.at_eq` & `CodeSlice.sub_slice` for O(1) indexed instruction extraction.
2. Opaque ALU (`ex_mul`, `ex_divu`, `ex_remu`, `ex_slli`, `ex_or`, `ex_loadConst5`) &
   branch/jump combinators (`ex_bltu_jal`, `ex_bne_jal`, `ex_beq_jal`, `ex_bltu_copy`,
   `ex_jal_x1`, `ex_jalr_x1`).
3. Opaque `W3Realizes` memory wrappers (`ex_w3_store_slot`, `ex_w3_load_word_off`,
   `ex_w3_store_word_off`, `ex_w3_load_word`, `ex_w3_store_word`, `ex_w3_store_bkzWord`,
   `ex_w3_isNeg_x20`).
4. High-frequency Wave-3 macro idioms:
   - `ex_w3_dualNu_ptr`: `loadConst5 (dualNuDim cfg); MUL; ADD; loadCellPtrReg w3DualNu`
   - `ex_w3_load_frame_ptr`: loads top-of-stack frame pointer `w3Persist[10 + 8 * (sp - 1)]` into `x18`
     (used 14 times across `blk42..blk44`!)
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.W3Macros

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.EnumWeights
open HermiteSVP.Bkz.W3LiveState

/-! ## Section 1: O(1) Indexed `CodeSlice` Extraction -/

theorem codeSlice_at_eq {img : Image} {start idx : Nat} {ops : List Instr}
    (h : CodeSlice img start ops) (i : Nat) (hi : i < ops.length) (heq : start + i = idx) :
    (img.code[idx]?).bind decodeInstruction = some (.base ops[i]) :=
  heq ▸ h i hi

theorem codeSlice_sub_slice {img : Image} {start off : Nat} {ops sub : List Instr}
    (h : CodeSlice img start ops) (k : Nat) (heq : start + k = off)
    (hsub : ∀ j (hj : j < sub.length), ∃ hk : k + j < ops.length, ops[k + j] = sub[j]) :
    CodeSlice img off sub := by
  intro j hj
  obtain ⟨hk, hEq⟩ := hsub j hj
  have h1 := h (k + j) hk
  rw [hEq] at h1
  rwa [show start + (k + j) = off + j by omega] at h1

/-! ## Section 2: Opaque ALU, Constant, Jump, & Branch-or-Jump Combinators -/

theorem ex_mul {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 2 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 * s.getReg rs2 ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.MUL rd rs1 rs2) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

theorem ex_divu {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.DIVU rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) (hd : s.getReg rs2 ≠ 0) :
    ∃ t, Cps whole regions s t 1 4 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 ((s.getReg rs1).toNat / (s.getReg rs2).toNat) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.DIVU rd rs1 rs2) rfl hcode s hpc
  have hne0 : (s.getReg rs2 == 0#64) = false := beq_false_of_ne hd
  refine ⟨_, h.1, h.2.1, h.2.2, ?_,
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd,
    rv64_divu, hne0, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (s.getReg rs1).isLt)).symm

theorem ex_remu {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.REMU rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) (hd : s.getReg rs2 ≠ 0) :
    ∃ t, Cps whole regions s t 1 4 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 ((s.getReg rs1).toNat % (s.getReg rs2).toNat) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.REMU rd rs1 rs2) rfl hcode s hpc
  have hne0 : (s.getReg rs2 == 0#64) = false := beq_false_of_ne hd
  refine ⟨_, h.1, h.2.1, h.2.2, ?_,
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd,
    rv64_remu, hne0, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) (s.getReg rs1).isLt)).symm

theorem ex_slli {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 : Reg) (hrd : rd ≠ .x0) (shamt : BitVec 6)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 shamt)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs1 <<< shamt.toNat ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.SLLI rd rs1 shamt) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

theorem ex_or {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (s.getReg rs1 ||| s.getReg rs2) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.OR rd rs1 rs2) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

theorem ex_loadConst5 {whole : Image} {regions : Option MemoryRegions} {start : Nat}
    (hb : start + 5 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (val : Nat) (hv : val < 2 ^ 33)
    (hcode : CodeSlice whole start (loadConst5 rd val))
    (s : State) (hpc : s.pc = pcAt start) :
    ∃ t, Cps whole regions s t 5 5 ∧ t.pc = pcAt (start + 5) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 val ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, loadConst5_at hb rd hrd val hv hcode s hpc⟩

theorem ex_jal_x1 {whole : Image} {regions : Option MemoryRegions} {caller tgt : Nat}
    (h1 : caller < 2 ^ 18) (h2 : tgt < 2 ^ 18)
    (hcode : (whole.code[caller]?).bind decodeInstruction = some (.base (.JAL .x1 (jalOff caller tgt))))
    (s : State) (hpc : s.pc = pcAt caller) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt tgt ∧ t.mem = s.mem ∧
      t.getReg .x1 = pcAt (caller + 1) ∧
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) := by
  have hcps : Cps whole regions s (execInstrBr s (.JAL .x1 (jalOff caller tgt))) 1 1 :=
    step_at (by omega) (.JAL .x1 (jalOff caller tgt)) hcode s hpc (by cases regions <;> rfl) rfl
  refine ⟨execInstrBr s (.JAL .x1 (jalOff caller tgt)), hcps, ?_,
    by simp only [execInstrBr, setPC_mem, setReg_mem], ?_, ?_⟩
  · simp only [execInstrBr, MachineState.setPC, hpc]
    exact pcAt_add_jalOff h1 h2
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0), hpc]
    exact pc_add caller 1
  · intro r hr
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]

theorem ex_jalr_x1 {whole : Image} {regions : Option MemoryRegions} {idx retIdx : Nat}
    (hb : idx < 2 ^ 40) (hret : retIdx < 2 ^ 40)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)))
    (s : State) (hpc : s.pc = pcAt idx) (hx1 : s.getReg .x1 = pcAt retIdx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt retIdx ∧ t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) := by
  have hcps : Cps whole regions s (execInstrBr s (.JALR .x0 .x1 0)) 1 1 :=
    step_at hb (.JALR .x0 .x1 0) hcode s hpc (by cases regions <;> rfl) rfl
  refine ⟨execInstrBr s (.JALR .x0 .x1 0), hcps, ?_,
    by simp only [execInstrBr, setPC_mem, setReg_mem], fun r => by
      simp only [execInstrBr, MachineState.getReg_setPC]; exact setReg_x0_eq s _ r⟩
  simp only [execInstrBr, MachineState.setPC, hx1, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  have hlt : 4096 + 4 * retIdx < 2 ^ 64 := by omega
  have heven : ((pcAt retIdx).toNat) % 2 = 0 := by
    unfold pcAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  -- `x &&& ~~~1#64 = x` for even `x`
  have hmask : ∀ x : Word, x.toNat % 2 = 0 → (x &&& ~~~1#64) = x := by
    intro x hx; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [hx]
    | succ k =>
      have h1 : Nat.testBit 1 (k + 1) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1]
  exact congrArg BitVec.toNat (hmask (pcAt retIdx) heven)

private theorem bltu_exec_reg (s : State) (r1 r2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLTU r1 r2 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem bltu_exec_mem (s : State) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BLTU r1 r2 off)).mem = s.mem := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem bltu_exec_pc_true (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (hlt : (s.getReg r1).toNat < (s.getReg r2).toNat) :
    (execInstrBr s (.BLTU r1 r2 off)).pc = s.pc + signExtend13 off := by
  have hb : (s.getReg r1 < s.getReg r2) := by rwa [BitVec.lt_def]
  simp only [execInstrBr, BitVec.ult_iff_toNat_lt, hlt, decide_true, ↓reduceIte, MachineState.setPC]

private theorem bltu_exec_pc_false (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (hge : (s.getReg r2).toNat ≤ (s.getReg r1).toNat) :
    (execInstrBr s (.BLTU r1 r2 off)).pc = s.pc + 4 := by
  have hnot : ¬ (s.getReg r1).toNat < (s.getReg r2).toNat := by omega
  simp only [execInstrBr, BitVec.ult_iff_toNat_lt, hnot, decide_false, Bool.false_eq_true, ↓reduceIte, MachineState.setPC]

private theorem beq_exec_reg (s : State) (r1 r2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ r1 r2 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem beq_exec_mem (s : State) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BEQ r1 r2 off)).mem = s.mem := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem beq_exec_pc_true (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (heq : s.getReg r1 = s.getReg r2) :
    (execInstrBr s (.BEQ r1 r2 off)).pc = s.pc + signExtend13 off := by
  have hb : (s.getReg r1 == s.getReg r2) = true := beq_iff_eq.mpr heq
  simp only [execInstrBr, hb, ↓reduceIte, MachineState.setPC]

private theorem beq_exec_pc_false (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (hne : s.getReg r1 ≠ s.getReg r2) :
    (execInstrBr s (.BEQ r1 r2 off)).pc = s.pc + 4 := by
  have hb : (s.getReg r1 == s.getReg r2) = false := beq_false_of_ne hne
  simp only [execInstrBr, hb, Bool.false_eq_true, ↓reduceIte, MachineState.setPC]

private theorem bne_exec_reg' (s : State) (r1 r2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE r1 r2 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem bne_exec_mem' (s : State) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 off)).mem = s.mem := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem bne_exec_pc_true' (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (hne : s.getReg r1 ≠ s.getReg r2) :
    (execInstrBr s (.BNE r1 r2 off)).pc = s.pc + signExtend13 off := by
  have hb : (s.getReg r1 != s.getReg r2) = true := bne_iff_ne.mpr hne
  simp only [execInstrBr, hb, ↓reduceIte, MachineState.setPC]

private theorem bne_exec_pc_false' (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (heq : s.getReg r1 = s.getReg r2) :
    (execInstrBr s (.BNE r1 r2 off)).pc = s.pc + 4 := by
  have hb : (s.getReg r1 != s.getReg r2) = false := by rw [heq]; exact bne_self_eq_false _
  simp only [execInstrBr, hb, Bool.false_eq_true, ↓reduceIte, MachineState.setPC]

/-- `[.BLTU r1 r2 8, .JAL .x0 (jalOff (idx + 1) tgt)]`:
    falls through to `idx + 2` if `r1.toNat < r2.toNat`, else jumps to `tgt`! -/
theorem ex_bltu_jal {whole : Image} {regions : Option MemoryRegions} {idx tgt : Nat}
    (h1 : idx + 2 < 2 ^ 18) (h2 : tgt < 2 ^ 18) (r1 r2 : Reg)
    (hcode0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.BLTU r1 r2 8)))
    (hcode1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.JAL .x0 (jalOff (idx + 1) tgt))))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t bs, Cps whole regions s t bs bs ∧ bs ≤ 2 ∧
      t.pc = pcAt (if (s.getReg r1).toNat < (s.getReg r2).toNat then idx + 2 else tgt) ∧
      t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) := by
  have hc0 : Cps whole regions s (execInstrBr s (.BLTU r1 r2 8)) 1 1 :=
    step_at (by omega) (.BLTU r1 r2 8) hcode0 s hpc (by cases regions <;> rfl) rfl
  let s1 := execInstrBr s (.BLTU r1 r2 8)
  by_cases hlt : (s.getReg r1).toNat < (s.getReg r2).toNat
  · refine ⟨s1, 1, hc0, by omega, ?_, bltu_exec_mem s r1 r2 8, bltu_exec_reg s r1 r2 8⟩
    rw [if_pos hlt, bltu_exec_pc_true s r1 r2 8 hlt, hpc,
      show signExtend13 (8 : BitVec 13) = BitVec.ofNat 64 (4 * 2) from rfl]
    exact pc_add idx 2
  · have hpc1 : s1.pc = pcAt (idx + 1) := by
      rw [bltu_exec_pc_false s r1 r2 8 (by omega), hpc]; exact pc_add idx 1
    obtain ⟨s2, hc1, hpc2, hm2, hr2⟩ := ex_jal_x0 (by omega) h2 hcode1 s1 hpc1
    refine ⟨s2, 2, hc0.trans hc1, by omega, by rwa [if_neg hlt],
      hm2.trans (bltu_exec_mem s r1 r2 8), fun r => (hr2 r).trans (bltu_exec_reg s r1 r2 8 r)⟩

/-- `[.BNE r1 r2 8, .JAL .x0 (jalOff (idx + 1) tgt)]`:
    falls through to `idx + 2` if `r1 ≠ r2`, else jumps to `tgt`! -/
theorem ex_bne_jal {whole : Image} {regions : Option MemoryRegions} {idx tgt : Nat}
    (h1 : idx + 2 < 2 ^ 18) (h2 : tgt < 2 ^ 18) (r1 r2 : Reg)
    (hcode0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.BNE r1 r2 8)))
    (hcode1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.JAL .x0 (jalOff (idx + 1) tgt))))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t bs, Cps whole regions s t bs bs ∧ bs ≤ 2 ∧
      t.pc = pcAt (if s.getReg r1 ≠ s.getReg r2 then idx + 2 else tgt) ∧
      t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) := by
  have hc0 : Cps whole regions s (execInstrBr s (.BNE r1 r2 8)) 1 1 :=
    step_at (by omega) (.BNE r1 r2 8) hcode0 s hpc (by cases regions <;> rfl) rfl
  let s1 := execInstrBr s (.BNE r1 r2 8)
  by_cases hne : s.getReg r1 ≠ s.getReg r2
  · refine ⟨s1, 1, hc0, by omega, ?_, bne_exec_mem' s r1 r2 8, bne_exec_reg' s r1 r2 8⟩
    rw [if_pos hne, bne_exec_pc_true' s r1 r2 8 hne, hpc,
      show signExtend13 (8 : BitVec 13) = BitVec.ofNat 64 (4 * 2) from rfl]
    exact pc_add idx 2
  · push Not at hne
    have hpc1 : s1.pc = pcAt (idx + 1) := by
      rw [bne_exec_pc_false' s r1 r2 8 hne, hpc]; exact pc_add idx 1
    obtain ⟨s2, hc1, hpc2, hm2, hr2⟩ := ex_jal_x0 (by omega) h2 hcode1 s1 hpc1
    refine ⟨s2, 2, hc0.trans hc1, by omega, by rwa [if_neg (not_not.mpr hne)],
      hm2.trans (bne_exec_mem' s r1 r2 8), fun r => (hr2 r).trans (bne_exec_reg' s r1 r2 8 r)⟩

/-- `[.BEQ r1 r2 8, .JAL .x0 (jalOff (idx + 1) tgt)]`:
    falls through to `idx + 2` if `r1 = r2`, else jumps to `tgt`! -/
theorem ex_beq_jal {whole : Image} {regions : Option MemoryRegions} {idx tgt : Nat}
    (h1 : idx + 2 < 2 ^ 18) (h2 : tgt < 2 ^ 18) (r1 r2 : Reg)
    (hcode0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.BEQ r1 r2 8)))
    (hcode1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.JAL .x0 (jalOff (idx + 1) tgt))))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t bs, Cps whole regions s t bs bs ∧ bs ≤ 2 ∧
      t.pc = pcAt (if s.getReg r1 = s.getReg r2 then idx + 2 else tgt) ∧
      t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) := by
  have hc0 : Cps whole regions s (execInstrBr s (.BEQ r1 r2 8)) 1 1 :=
    step_at (by omega) (.BEQ r1 r2 8) hcode0 s hpc (by cases regions <;> rfl) rfl
  let s1 := execInstrBr s (.BEQ r1 r2 8)
  by_cases heq : s.getReg r1 = s.getReg r2
  · refine ⟨s1, 1, hc0, by omega, ?_, beq_exec_mem s r1 r2 8, beq_exec_reg s r1 r2 8⟩
    rw [if_pos heq, beq_exec_pc_true s r1 r2 8 heq, hpc,
      show signExtend13 (8 : BitVec 13) = BitVec.ofNat 64 (4 * 2) from rfl]
    exact pc_add idx 2
  · have hpc1 : s1.pc = pcAt (idx + 1) := by
      rw [beq_exec_pc_false s r1 r2 8 heq, hpc]; exact pc_add idx 1
    obtain ⟨s2, hc1, hpc2, hm2, hr2⟩ := ex_jal_x0 (by omega) h2 hcode1 s1 hpc1
    refine ⟨s2, 2, hc0.trans hc1, by omega, by rwa [if_neg heq],
      hm2.trans (beq_exec_mem s r1 r2 8), fun r => (hr2 r).trans (beq_exec_reg s r1 r2 8 r)⟩

/-- Min-clamp `[.BLTU r1 r2 8, .ADDI r1 r2 0]`: sets `r1 := min(r1, r2)` (unsigned)! -/
theorem ex_bltu_min {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx + 2 < 2 ^ 40) (r1 r2 : Reg) (hr1 : r1 ≠ .x0) (a b : Nat)
    (hcode0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.BLTU r1 r2 8)))
    (hcode1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI r1 r2 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (ha : s.getReg r1 = BitVec.ofNat 64 a) (hb' : s.getReg r2 = BitVec.ofNat 64 b)
    (ha64 : a < 2 ^ 64) (hb64 : b < 2 ^ 64) :
    ∃ t bs, Cps whole regions s t bs bs ∧ bs ≤ 2 ∧ t.pc = pcAt (idx + 2) ∧ t.mem = s.mem ∧
      t.getReg r1 = BitVec.ofNat 64 (min a b) ∧ (∀ r, r ≠ r1 → t.getReg r = s.getReg r) := by
  have hc0 : Cps whole regions s (execInstrBr s (.BLTU r1 r2 8)) 1 1 :=
    step_at (by omega) (.BLTU r1 r2 8) hcode0 s hpc (by cases regions <;> rfl) rfl
  let s1 := execInstrBr s (.BLTU r1 r2 8)
  have h1n : (s.getReg r1).toNat = a := by rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64]
  have h2n : (s.getReg r2).toNat = b := by rw [hb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
  by_cases hlt : a < b
  · refine ⟨s1, 1, hc0, by omega, ?_, bltu_exec_mem s r1 r2 8, ?_, fun r _ => bltu_exec_reg s r1 r2 8 r⟩
    · rw [bltu_exec_pc_true s r1 r2 8 (by omega), hpc,
        show signExtend13 (8 : BitVec 13) = BitVec.ofNat 64 (4 * 2) from rfl]; exact pc_add idx 2
    · rw [bltu_exec_reg s r1 r2 8 r1, ha, Nat.min_eq_left (by omega)]
  · have hpc1 : s1.pc = pcAt (idx + 1) := by
      rw [bltu_exec_pc_false s r1 r2 8 (by omega), hpc]; exact pc_add idx 1
    obtain ⟨s2, hc1, hpc2, hm2, hr2_1, hr2⟩ := ex_addi (by omega) r1 r2 hr1 0 hcode1 s1 hpc1
    refine ⟨s2, 2, hc0.trans hc1, by omega, hpc2,
      hm2.trans (bltu_exec_mem s r1 r2 8), ?_,
      fun r hne => (hr2 r hne).trans (bltu_exec_reg s r1 r2 8 r)⟩
    rw [hr2_1, bltu_exec_reg s r1 r2 8 r2, hb', show signExtend12 (0 : BitVec 12) = 0#64 from rfl,
        BitVec.add_zero, Nat.min_eq_right (by omega)]

/-! ## Section 3: Opaque `W3Realizes` Memory Wrappers -/

theorem ex_w3_store_slot {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap slot : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hslot : slot < 64)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD .x29 rs (immediate slot))))
    (s : State) (hpc : s.pc = pcAt idx) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words ∧
      t.getMem (slotAddress heap slot) = s.getReg rs ∧
      (∀ j < 64, j ≠ slot → t.getMem (slotAddress heap j) = s.getMem (slotAddress heap j)) ∧
      (∀ r, t.getReg r = s.getReg r) :=
  ⟨_, w3_store_slot hb rs hslot hcode s hpc hbase realizes acc⟩

theorem ex_w3_load_word_off {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap baseIdx k : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0) (hk : 8 * k < 2048)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.LD rd baseReg (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (kind : W3WordKind) (hwp : (W3Word.mk kind (baseIdx + k)).placed cfg)
    (hptr : s.getReg baseReg = (W3Word.mk kind baseIdx).address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = w3Words ⟨kind, baseIdx + k⟩ ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, w3_load_word_off hb rd baseReg hrd hk hcode s hpc realizes acc kind hwp hptr⟩

theorem ex_w3_store_word_off {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap baseIdx k : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg) (hk : 8 * k < 2048)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD baseReg rs (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (kind : W3WordKind) (hwp : (W3Word.mk kind (baseIdx + k)).placed cfg)
    (hptr : s.getReg baseReg = (W3Word.mk kind baseIdx).address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words
        (updateMap w3Words ⟨kind, baseIdx + k⟩ (s.getReg rs)) ∧
      ControlFrame s t heap ∧ (∀ r, t.getReg r = s.getReg r) :=
  ⟨_, w3_store_word_off hb baseReg rs hk hcode s hpc realizes acc kind hwp hptr⟩

theorem ex_w3_load_word {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.LD rd baseReg 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (w : W3Word) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = w3Words w ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, w3_load_word hb rd baseReg hrd hcode s hpc realizes acc w hwp hptr⟩

theorem ex_w3_store_word {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.SD baseReg rs 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (w : W3Word) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words (updateMap w3Words w (s.getReg rs)) ∧
      ControlFrame s t heap ∧ (∀ r, t.getReg r = s.getReg r) :=
  ⟨_, w3_store_word hb baseReg rs hcode s hpc realizes acc w hwp hptr⟩

theorem ex_w3_store_bkzWord {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.SD baseReg rs 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (w : BkzWord) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      W3Realizes cfg t heap live w3Live cells w3Cells (updateMap words w (s.getReg rs)) w3Words ∧
      ControlFrame s t heap ∧ (∀ r, t.getReg r = s.getReg r) :=
  ⟨_, w3_store_bkzWord hb baseReg rs hcode s hpc realizes acc w hwp hptr⟩

theorem ex_w3_isNeg_x20 {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : start + 7 < 2 ^ 40)
    (hcode : CodeSlice (bkzImage cfg) start isNegativeX20)
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hl : IsLive live ac)
    (hptr : s.getReg .x20 = ac.pointer cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 7 7 ∧ t.pc = pcAt (start + 7) ∧ t.mem = s.mem ∧
      t.getReg .x2 = (if cells ac < 0 then 1 else 0) ∧
      (∀ r, r ∉ [.x2, .x3, .x4] → t.getReg r = s.getReg r) :=
  ⟨_, isNegativeX20_live hb hcode s hpc realizes.bkz acc.toBkz ac hp hl hptr⟩

/-! ## Section 4: High-Frequency Wave-3 Macro Idioms (`ex_w3_dualNu_ptr`, `ex_w3_load_frame_ptr`) -/

/-- Computes `rd = (W3Cell.mk .w3DualNu (row * dualNuDim cfg + col)).pointer cfg heap` in 22 instructions
(`24` cycles: `loadConst5 (dualNuDim cfg); MUL .x31 rRow .x31; ADD .x24 .x31 rCol; loadCellPtrReg rd .x24 ...`). -/
theorem ex_w3_dualNu_ptr {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap row col : Nat}
    (hcfg : cfg.valid) (hb : start + 22 < 2 ^ 40)
    (rd rRow rCol : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hrd24 : rd ≠ .x24)
    (hrRow31 : rRow ≠ .x31) (hrCol31 : rCol ≠ .x31)
    (hrow : row < dualNuDim cfg) (hcol : col < dualNuDim cfg)
    (h0 : CodeSlice (bkzImage cfg) start (loadConst5 .x31 (dualNuDim cfg)))
    (h1 : ((bkzImage cfg).code[start + 5]?).bind decodeInstruction = some (.base (.MUL .x31 rRow .x31)))
    (h2 : ((bkzImage cfg).code[start + 6]?).bind decodeInstruction = some (.base (.ADD .x24 .x31 rCol)))
    (h3 : CodeSlice (bkzImage cfg) (start + 7)
      (loadCellPtrReg rd .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg)))
    (s : State) (hpc : s.pc = pcAt start)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hR : s.getReg rRow = BitVec.ofNat 64 row)
    (hC : s.getReg rCol = BitVec.ofNat 64 col) :
    ∃ t, Cps (bkzImage cfg) regions s t 22 24 ∧ t.pc = pcAt (start + 22) ∧ t.mem = s.mem ∧
      t.getReg rd = (W3Cell.mk .w3DualNu (row * dualNuDim cfg + col)).pointer cfg heap ∧
      (∀ r, r ≠ rd → r ≠ .x24 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  have hd96 : dualNuDim cfg ≤ 96 := Nat.min_le_right _ _
  obtain ⟨s1, hc1, hpc1, hm1, hr1_31, hr1⟩ := ex_loadConst5 (by omega) .x31 (by decide) (dualNuDim cfg) (by omega) h0 s hpc
  obtain ⟨s2, hc2, hpc2, hm2, hr2_31, hr2⟩ := ex_mul (by omega) .x31 rRow .x31 (by decide) h1 s1 hpc1
  have h2_31 : s2.getReg .x31 = BitVec.ofNat 64 (row * dualNuDim cfg) := by
    rw [hr2_31, hr1 rRow hrRow31, hR, hr1_31, ← BitVec.ofNat_mul]
  obtain ⟨s3, hc3, hpc3, hm3, hr3_24, hr3⟩ := ex_add (by omega) .x24 .x31 rCol (by decide) h2 s2 hpc2
  have h3_24 : s3.getReg .x24 = BitVec.ofNat 64 (row * dualNuDim cfg + col) := by
    rw [hr3_24, h2_31, hr2 rCol hrCol31, hr1 rCol hrCol31, hC, ← BitVec.ofNat_add]
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have hbase_lt : W3CellKind.w3DualNu.base cfg + 16 < 2 ^ 44 := w3Region_base_lt cfg hcfg .w3DualNu
  have hstr_lt : W3CellKind.w3DualNu.stride cfg < 2 ^ 33 := w3CellKind_stride_lt cfg hcfg .w3DualNu
  obtain ⟨s4, hc4, hpc4, hm4, hr4_rd, hr4⟩ := ex_loadCellPtrReg (by omega) rd .x24 hrd0 hrd29 hrd31 (by decide) hrd24.symm
    (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg) hbase_lt hstr_lt
    h3 s3 hpc3 h3_29 h3_24
  refine ⟨s4, ((hc1.trans hc2).trans hc3).trans hc4, hpc4,
    hm4.trans (hm3.trans (hm2.trans hm1)), ?_, fun r hne1 hne2 hne3 => ?_⟩
  · simpa only [W3Cell.pointer, W3Cell.offset] using hr4_rd
  · exact (hr4 r hne1 hne3).trans ((hr3 r hne2).trans ((hr2 r hne3).trans (hr1 r hne3)))

/-- Loads the top-of-stack Wave-3 frame base address `w3Persist[10 + 8 * (sp - 1)]` into `x18`
in 22 instructions (`23` cycles: `loadWordAddrConst .x22 w3Persist 4; LD .x22 .x22 0; ADDI .x22 .x22 (-1);
SLLI .x22 .x22 3; ADDI .x22 .x22 10; loadWordAddrReg .x18 .x22 w3Persist`) — used 14 times across `blk42..blk44`! -/
theorem ex_w3_load_frame_ptr {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap sp : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hb : start + 22 < 2 ^ 40)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (h0 : CodeSlice (bkzImage cfg) start (loadWordAddrConst .x22 (W3WordKind.w3Persist.base cfg) 4))
    (h1 : CodeSlice (bkzImage cfg) (start + 8)
      [.LD .x22 .x22 0, .ADDI .x22 .x22 (-1), .SLLI .x22 .x22 3#6, .ADDI .x22 .x22 10])
    (h2 : CodeSlice (bkzImage cfg) (start + 12) (loadWordAddrReg .x18 .x22 (W3WordKind.w3Persist.base cfg)))
    (s : State) (hpc : s.pc = pcAt start)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (hSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp) :
    ∃ t, Cps (bkzImage cfg) regions s t 22 22 ∧ t.pc = pcAt (start + 22) ∧ t.mem = s.mem ∧
      t.getReg .x18 = (W3Word.mk .w3Persist (W3P_FRAME_BASE + W3P_FRAME_STRIDE * (sp - 1))).address cfg heap ∧
      (∀ r, r ≠ .x18 → r ≠ .x22 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  have hsp_p : (W3Word.mk .w3Persist W3P_SP).placed cfg := by change 4 < 32; omega
  have h4_lt : W3WordKind.w3Persist.base cfg + 8 * 4 < 2 ^ 44 :=
    w3Word_const_lt cfg hcfg ⟨.w3Persist, 4⟩ hsp_p
  obtain ⟨s1, hc1, hpc1, hm1, hr1_22, hr1⟩ := ex_loadWordAddrConst (by omega) .x22 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) 4 h4_lt h0 s hpc h29
  obtain ⟨s2, hc2, hpc2, hm2, hr2_22, hr2⟩ := ex_w3_load_word (by omega) .x22 .x22 (by decide)
    (codeSlice_at_eq h1 0 (by decide) rfl) s1 hpc1 (realizes.of_mem_eq hm1) acc ⟨.w3Persist, W3P_SP⟩ hsp_p hr1_22
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 sp := hr2_22.trans hSp
  obtain ⟨s3, hc3, hpc3, hm3, hr3_22, hr3⟩ := ex_addi (by omega) .x22 .x22 (by decide) (-1)
    (codeSlice_at_eq h1 1 (by decide) (by omega)) s2 hpc2
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 (sp - 1) := by
    rw [hr3_22, h2_22]; exact bv_sub_one hsp1 (by omega)
  obtain ⟨s4, hc4, hpc4, hm4, hr4_22, hr4⟩ := ex_slli (by omega) .x22 .x22 (by decide) 3#6
    (codeSlice_at_eq h1 2 (by decide) (by omega)) s3 hpc3
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 (8 * (sp - 1)) := by
    rw [hr4_22, h3_22]
    apply BitVec.eq_of_toNat_eq
    have hlt : sp - 1 < 2 ^ 64 := by omega
    have hlt8 : 8 * (sp - 1) < 2 ^ 64 := by omega
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt8]
    rw [show 3 % 2 ^ 6 = 3 from rfl, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; ring
  obtain ⟨s5, hc5, hpc5, hm5, hr5_22, hr5⟩ := ex_addi (by omega) .x22 .x22 (by decide) 10
    (codeSlice_at_eq h1 3 (by decide) (by omega)) s4 hpc4
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 (W3P_FRAME_BASE + W3P_FRAME_STRIDE * (sp - 1)) := by
    rw [hr5_22, h4_22, show signExtend12 (10 : BitVec 12) = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold W3P_FRAME_BASE W3P_FRAME_STRIDE; omega)
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans
      ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))))
  have hbase_lt : W3WordKind.w3Persist.base cfg < 2 ^ 44 := by
    have := w3Region_base_lt cfg hcfg .w3Persist; omega
  obtain ⟨s6, hc6, hpc6, hm6, hr6_18, hr6⟩ := ex_loadWordAddrReg (by omega) .x18 .x22
    (by decide) (by decide) (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) hbase_lt (by unfold W3P_FRAME_BASE W3P_FRAME_STRIDE; omega)
    h2 s5 hpc5 h5_29 h5_22
  refine ⟨s6, ((((hc1.trans hc2).trans hc3).trans hc4).trans hc5).trans hc6,
    hpc6,
    hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), ?_,
    fun r hne18 hne22 hne31 => ?_⟩
  · simpa only [W3Word.address, W3Word.offset] using hr6_18
  · exact (hr6 r hne18 hne31).trans ((hr5 r hne22).trans ((hr4 r hne22).trans
      ((hr3 r hne22).trans ((hr2 r hne22).trans (hr1 r hne22)))))

end HermiteSVP.Bkz.W3Macros

#print axioms HermiteSVP.Bkz.W3Macros.ex_bltu_jal
#print axioms HermiteSVP.Bkz.W3Macros.ex_bne_jal
#print axioms HermiteSVP.Bkz.W3Macros.ex_beq_jal
#print axioms HermiteSVP.Bkz.W3Macros.ex_jalr_x1
#print axioms HermiteSVP.Bkz.W3Macros.ex_w3_dualNu_ptr
#print axioms HermiteSVP.Bkz.W3Macros.ex_w3_load_frame_ptr
