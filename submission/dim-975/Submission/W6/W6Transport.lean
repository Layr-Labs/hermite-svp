import Submission.W6.W6Layout

/-!
# Wave-6 Multi-Hook Transport for `CellImage64` (`W6Transport`)

Generalizes `BkzTransport.lean` to the 5 dead-`x21` hook sites `{988, 2077, 2081, 2978, 2989}`:
- `[988]`  (`ADDI x21, x0, 1`):  `Initializer64` exit / `HexLLL` entry
- `[2077]` (`LD x21, 24(x29)`):  `LovászTest` PASS
- `[2081]` (`LD x21, 88(x29)`):  `LovászTest` FAIL / `SwapRow` entry
- `[2978]` (`LD x21, 24(x29)`):  `SwapRow` exit
- `[2989]` (`ADDI x21, x0, 0`):  `HexLLL` exit / `Output` entry

When `CTRL_MODE = 0` (initial `HexLLL` and outer re-entry `HexLLL`), each of the 4 interior
hooks `{988, 2077, 2081, 2978}` executes a 7-instruction dead-`x21` check + original instruction
+ jump back to `idx + 1`, producing the **exact bit-for-bit identical machine state `next`** in
`8` steps / `8` cycles with ZERO clobbered registers and ZERO clobbered memory!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace HermiteSVP.W6.Transport

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64 CellLayout64
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout

/-- The 4 interior hook indices (excluding `2989`, which redirects to `W6_ENTRY`). -/
def isInteriorHook (i : Nat) : Bool :=
  i == 988 || i == 2077 || i == 2081 || i == 2978

/-- `ext` agrees with `CellImage64.image` on every base instruction except `{988, 2077, 2081, 2978, 2989}`,
and has empty embedded data. -/
structure W6PatchedImage (ext : Image) : Prop where
  data_empty : ext.data = []
  agree : ∀ i < 3562, i ≠ 988 → i ≠ 2077 → i ≠ 2081 → i ≠ 2978 → i ≠ 2989 →
    ext.code[i]? = CellImage64.image.code[i]?

/-- Pass-through specification for the 4 interior hooks when `CTRL_MODE = 0` and `x29 = heap`:
executing from `s` at `pcAt idx` (`idx ∈ {988, 2077, 2081, 2978}`) reaches the exact same
successor state `next` as `CellImage64.image` in `≤ 12` steps and `≤ 12` cycles! -/
def InteriorHooksPassThrough (ext : Image) (extRegs : MemoryRegions) (heap : Nat) : Prop :=
  ∀ (idx : Nat) (s next : State) (instr : Instruction),
    isInteriorHook idx = true →
    s.pc = pcAt idx →
    s.getReg .x29 = BitVec.ofNat 64 heap →
    s.getMem (w6CtrlAddr heap CTRL_MODE) = 0#64 →
    fetch CellImage64.image s = some instr →
    ordinaryStep s instr = some next →
    ∃ steps' cycles',
      Cps ext (some extRegs) s next steps' cycles' ∧ steps' ≤ 12 ∧ cycles' ≤ 12

/-- Check by decidable inspection that NO instruction in `CellImage64.image.code[1..3561]`
writes to register `x29` (opcode ∉ {STORE=0x23, BRANCH=0x63} and rd = 29). -/
private def instrDoesNotWriteX29 (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | none => true
  | some (.base i) =>
    match i with
    | .SB .. | .SH .. | .SW .. | .SD ..
    | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU ..
    | .FENCE | .ECALL | .EBREAK | .CSRS .. => true
    | .ADD rd .. | .SUB rd .. | .SLL rd .. | .SLT rd .. | .SLTU rd ..
    | .XOR rd .. | .SRL rd .. | .SRA rd .. | .OR rd .. | .AND rd ..
    | .MUL rd .. | .MULH rd .. | .MULHSU rd .. | .MULHU rd ..
    | .DIV rd .. | .DIVU rd .. | .REM rd .. | .REMU rd ..
    | .ADDI rd .. | .SLTI rd .. | .SLTIU rd .. | .XORI rd .. | .ORI rd .. | .ANDI rd ..
    | .SLLI rd .. | .SRLI rd .. | .SRAI rd ..
    | .ADDIW rd .. | .SLLIW rd .. | .SRLIW rd .. | .SRAIW rd ..
    | .ADDW rd .. | .SUBW rd .. | .SLLW rd .. | .SRLW rd .. | .SRAW rd ..
    | .MULW rd .. | .DIVW rd .. | .DIVUW rd .. | .REMW rd .. | .REMUW rd ..
    | .LUI rd .. | .AUIPC rd .. | .JAL rd .. | .JALR rd ..
    | .LB rd .. | .LH rd .. | .LW rd .. | .LD rd ..
    | .LBU rd .. | .LHU rd .. | .LWU rd .. => rd != .x29
    | _ => false
  | some (.word _ rd _ _) => rd != .x29
  | some (.sraiw rd _ _) => rd != .x29

private theorem cellImage_no_write_x29_all :
    (CellImage64.image.code.drop 1).all instrDoesNotWriteX29 = true := by decide

private theorem cellImage_instr_no_write_x29 {i : Nat} (h1 : 1 ≤ i) (hlt : i < 3562) :
    match CellImage64.image.code[i]? with
    | some w => instrDoesNotWriteX29 w = true
    | none => True := by
  have hlen : CellImage64.image.code.length = 3562 := CellImage64.code_length
  have hidx : i < CellImage64.image.code.length := by omega
  rw [List.getElem?_eq_getElem hidx]
  have hmem : CellImage64.image.code[i] ∈ CellImage64.image.code.drop 1 := by
    have hdrop : (CellImage64.image.code.drop 1)[i - 1]'(by simp [hlen]; omega) =
        CellImage64.image.code[i] := by
      simp only [List.getElem_drop]; congr 1; omega
    rw [← hdrop]
    exact List.getElem_mem _
  exact List.all_eq_true.mp cellImage_no_write_x29_all _ hmem

private theorem w6_execute_succ_of_ne_ecall {img : Image} {regs : Option MemoryRegions}
    {s : State} {instr : Instruction}
    (hfetch : fetch img s = some instr) (hne : instr ≠ .base .ECALL) (fuel : Nat) :
    execute img (fuel + 1) s regs =
      match instructionMemoryAllowed regs img s instr with
      | true =>
        match ordinaryStep s instr with
        | none => { exit := .failure, state := s, cycles := 1 }
        | some next => (execute img fuel next regs).charge (instructionCycles instr)
      | false => { exit := .spaceViolation, state := s, cycles := 1 } := by
  cases instr with
  | base op =>
    cases op with
    | ECALL => exact absurd rfl hne
    | _ => (conv_lhs => unfold execute); rw [hfetch]; rfl
  | word _ _ _ _ => (conv_lhs => unfold execute); rw [hfetch]; rfl
  | sraiw _ _ _ => (conv_lhs => unfold execute); rw [hfetch]; rfl

private theorem w6_execute_ordinary_step {img : Image} {regs : Option MemoryRegions}
    {s next : State} {instr : Instruction}
    (hfetch : fetch img s = some instr) (hne : instr ≠ .base .ECALL)
    (hallow : instructionMemoryAllowed regs img s instr = true)
    (hord : ordinaryStep s instr = some next) (fuel : Nat) :
    execute img (fuel + 1) s regs = (execute img fuel next regs).charge (instructionCycles instr) := by
  rw [w6_execute_succ_of_ne_ecall hfetch hne, hallow, hord]

private theorem w6_charge_inj {e1 e2 : Execution} {c : Nat}
    (h : e1.charge c = e2.charge c) : e1 = e2 := by
  cases e1; cases e2; simp only [Execution.charge, Execution.mk.injEq] at h
  obtain ⟨rfl, rfl, hc⟩ := h; congr 1; omega

private theorem w6_cps_zero_eq {img : Image} {regs : Option MemoryRegions} {s t : State} {cycles : Nat}
    (h : Cps img regs s t 0 cycles) : t = s ∧ cycles = 0 := by
  have h0 := h 0
  simp only [execute, Execution.charge] at h0
  cases h0; exact ⟨rfl, rfl⟩

private theorem w6_fetch_base_2989 (s : State) (hpc : s.pc = pcAt 2989) :
    fetch CellImage64.image s = some (.base (.ADDI .x21 .x0 0)) := by
  unfold fetch; rw [hpc]
  have h1 : 0x1000 ≤ (pcAt 2989).toNat ∧ (pcAt 2989).toNat % 4 = 0 := by decide
  have h2 : ((pcAt 2989).toNat - 0x1000) / 4 = 2989 := by decide
  simp only [h1, and_self, ↓reduceIte, h2]
  rfl

private theorem setReg_getReg_x29 (s : State) (rd : Reg) (v : Word) (hne : rd ≠ .x29) :
    (s.setReg rd v).getReg .x29 = s.getReg .x29 := by
  cases rd <;> simp [MachineState.setReg, MachineState.getReg] at hne ⊢

private theorem w6_instructionCycles_pos (instr : Instruction) : 1 ≤ instructionCycles instr := by
  cases instr with
  | base i => cases i <;> (dsimp [instructionCycles]; omega)
  | word op _ _ _ => cases op <;> (dsimp [instructionCycles]; omega)
  | sraiw _ _ _ => dsimp [instructionCycles]; omega

/-- `fetch` on `ext` equals `fetch` on `CellImage64.image` whenever `s.pc` is not one of the 5 hooks. -/
theorem fetch_ext_of_not_hook {ext : Image} (hpatch : W6PatchedImage ext)
    {s : State} {instr : Instruction}
    (hfetch : fetch CellImage64.image s = some instr)
    (h988 : s.pc ≠ pcAt 988) (h2077 : s.pc ≠ pcAt 2077)
    (h2081 : s.pc ≠ pcAt 2081) (h2978 : s.pc ≠ pcAt 2978) (h2989 : s.pc ≠ pcAt 2989) :
    fetch ext s = some instr := by
  unfold fetch at hfetch ⊢
  split at hfetch
  · rename_i hpc
    simp only [hpc]
    let idx := (s.pc.toNat - 0x1000) / 4
    have hlt : idx < 3562 := by
      by_contra hge
      have hge' : CellImage64.image.code.length ≤ idx := by
        rw [CellImage64.code_length]; omega
      simp [idx, List.getElem?_eq_none hge'] at hfetch
    have hne : ∀ j : Nat, j < 3562 → s.pc ≠ pcAt j → idx ≠ j := by
      intro j hj hnej heq
      apply hnej
      apply BitVec.eq_of_toNat_eq
      change s.pc.toNat = (BitVec.ofNat 64 (0x1000 + 4 * j)).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have : (s.pc.toNat - 0x1000) / 4 = j := heq
      omega
    have hagree := hpatch.agree idx hlt
      (hne 988 (by omega) h988) (hne 2077 (by omega) h2077)
      (hne 2081 (by omega) h2081) (hne 2978 (by omega) h2978)
      (hne 2989 (by omega) h2989)
    rw [hagree]; exact hfetch
  · cases hfetch

/-- Every unhooked `CellImage64` segment (such as `Initializer64` `337→988`, `SizeReduce+Lovász`
`1012→2077/2081`, or `SwapRow` `2082→2978`) lifts to `ext` with **ZERO** step or cycle overhead! -/
theorem transport_unhooked_segment {ext : Image} {base extRegs : MemoryRegions}
    {s t : State} {steps cycles : Nat}
    (hpatch : W6PatchedImage ext) (hsub : RegionsSub base extRegs)
    (hcps : Cps CellImage64.image (some base) s t steps cycles)
    (hno_hook : ∀ k' (u : State) (c' : Nat),
      Cps CellImage64.image (some base) s u k' c' → k' < steps →
      u.pc ≠ pcAt 988 ∧ u.pc ≠ pcAt 2077 ∧ u.pc ≠ pcAt 2081 ∧ u.pc ≠ pcAt 2978 ∧ u.pc ≠ pcAt 2989) :
    Cps ext (some extRegs) s t steps cycles ∧
    (∀ target, OutsideRegions base target → t.getMem target = s.getMem target) := by
  induction steps generalizing s cycles with
  | zero =>
    obtain ⟨rfl, rfl⟩ := w6_cps_zero_eq hcps
    exact ⟨fun fuel => by simp [Execution.charge], fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨instr, next, cycles', hfetch, hne, hallow, hord, rfl, hrest⟩ := cps_peel_step hcps
    have h0 := hno_hook 0 s 0 (fun _ => by simp [Execution.charge]) (Nat.zero_lt_succ k)
    have hfetch_ext := fetch_ext_of_not_hook hpatch hfetch h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2
    have hallow_ext := instructionMemoryAllowed_mono hsub CellImage64.data_empty hpatch.data_empty s instr hallow
    have hstep_base : Cps CellImage64.image (some base) s next 1 (instructionCycles instr) := by
      intro fuel
      rw [Nat.add_comm]
      exact w6_execute_ordinary_step hfetch hne hallow hord fuel
    have hno_rest : ∀ k' u c',
        Cps CellImage64.image (some base) next u k' c' → k' < k →
        u.pc ≠ pcAt 988 ∧ u.pc ≠ pcAt 2077 ∧ u.pc ≠ pcAt 2081 ∧ u.pc ≠ pcAt 2978 ∧ u.pc ≠ pcAt 2989 := by
      intro k' u c' hnu hk'
      exact hno_hook (1 + k') u (instructionCycles instr + c') (hstep_base.trans hnu) (by omega)
    obtain ⟨hrest_ext, hrest_frame⟩ := ih hrest hno_rest
    refine ⟨?_, ?_⟩
    · intro fuel
      rw [show k + 1 + fuel = (k + fuel) + 1 by omega]
      rw [w6_execute_ordinary_step hfetch_ext hne hallow_ext hord]
      rw [hrest_ext fuel]
      cases execute ext fuel t (some extRegs)
      simp only [Execution.charge, Execution.mk.injEq, true_and]; omega
    · intro target hout
      exact (hrest_frame target hout).trans
        (ordinaryStep_frame_outside CellImage64.data_empty hallow hord hout)

/-- `OutputTrap` states only ever fetch indices `≥ 2990`, where `W6PatchedImage` agrees with
`CellImage64.image` identically! -/
theorem w6_outputTrap_fetch_eq {ext : Image} (hpatch : W6PatchedImage ext) {s : State}
    (htrap : OutputTrap s) :
    fetch ext s = fetch CellImage64.image s := by
  have hge : ∀ j, 2990 ≤ j → j < 3562 → s.pc = pcAt j → fetch ext s = fetch CellImage64.image s := by
    intro j hj1 hj2 hpc
    unfold fetch
    have hpc_toNat : s.pc.toNat = 0x1000 + 4 * j := by
      rw [hpc]; change (BitVec.ofNat 64 (0x1000 + 4 * j)).toNat = 0x1000 + 4 * j
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcond : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0 := ⟨by omega, by omega⟩
    have hidx : (s.pc.toNat - 0x1000) / 4 = j := by omega
    simp only [hcond, and_self, ↓reduceIte, hidx]
    rw [hpatch.agree j hj2 (by omega) (by omega) (by omega) (by omega) (by omega)]
  rcases htrap with ⟨j, hj1, hj2, hpc⟩ | ⟨j, hj1, hj2, hpc⟩
  · exact hge j hj1 (by omega) hpc
  · exact hge j (by omega) (by omega) hpc.1

/-- Peel `OutputTrap` execution (`2990..HALT`) directly for `W6PatchedImage`. -/
theorem transport_w6_output_trap {ext : Image} {base extRegs : MemoryRegions}
    {s last : State} {steps cycles : Nat}
    (hpatch : W6PatchedImage ext) (hsub : RegionsSub base extRegs)
    (htrap : OutputTrap s)
    (hrun : ∀ extra, execute CellImage64.image (steps + extra) s (some base) =
      { exit := .success, state := last, cycles := cycles }) :
    ∀ extra, execute ext (steps + extra) s (some extRegs) =
      { exit := .success, state := last, cycles := cycles } := by
  induction steps generalizing s cycles with
  | zero =>
    have h0 := hrun 0
    simp only [execute] at h0
    exact Exit.noConfusion (congrArg Execution.exit h0)
  | succ k ih =>
    have h0 := hrun 0
    rw [Nat.add_zero] at h0
    have hfetch_eq := w6_outputTrap_fetch_eq hpatch htrap
    cases hfetch : fetch CellImage64.image s with
    | none =>
      unfold execute at h0
      rw [hfetch] at h0
      have hex := congrArg Execution.exit h0
      simp only [fetchFault] at hex
      split at hex <;> exact Exit.noConfusion hex
    | some instr =>
      by_cases hecall : instr = .base .ECALL
      · subst hecall
        unfold execute at h0
        rw [hfetch] at h0
        intro extra
        rw [show k + 1 + extra = (k + extra) + 1 by omega]
        unfold execute
        rw [hfetch_eq, hfetch]
        exact h0
      · rw [w6_execute_succ_of_ne_ecall hfetch hecall] at h0
        cases hallow : instructionMemoryAllowed (some base) CellImage64.image s instr with
        | false =>
          rw [hallow] at h0
          exact Exit.noConfusion (congrArg Execution.exit h0)
        | true =>
          rw [hallow] at h0
          cases hord : ordinaryStep s instr with
          | none =>
            rw [hord] at h0
            exact Exit.noConfusion (congrArg Execution.exit h0)
          | some next =>
            rw [hord] at h0
            have hcyc_ge : instructionCycles instr ≤ cycles := by
              have := congrArg Execution.cycles h0
              simp only [Execution.charge] at this; omega
            have hnext_trap := outputTrap_step htrap hfetch hecall hord
            have hnext_run : ∀ extra, execute CellImage64.image (k + extra) next (some base) =
                { exit := .success, state := last, cycles := cycles - instructionCycles instr } := by
              intro extra
              have he := hrun extra
              rw [show k + 1 + extra = (k + extra) + 1 by omega] at he
              rw [w6_execute_ordinary_step hfetch hecall hallow hord] at he
              have hch : ({ exit := .success, state := last, cycles := cycles } : Execution) =
                  ({ exit := .success, state := last, cycles := cycles - instructionCycles instr } : Execution).charge
                    (instructionCycles instr) := by
                simp only [Execution.charge, Execution.mk.injEq, true_and]; omega
              rw [hch] at he
              exact w6_charge_inj he
            have hih := ih hnext_trap hnext_run
            have hallow_ext := instructionMemoryAllowed_mono hsub CellImage64.data_empty hpatch.data_empty s instr hallow
            intro extra
            rw [show k + 1 + extra = (k + extra) + 1 by omega]
            rw [w6_execute_ordinary_step (hfetch_eq.trans hfetch) hecall hallow_ext hord]
            rw [hih extra]
            simp only [Execution.charge, Execution.mk.injEq, true_and]; omega

/-- Peel the displaced `ADDI x21, x0, 0` at `pcAt 2989` from `CellOuter64.output_success_at`
and transport the remaining `2990..HALT` execution directly to `ext` and `extRegs`. -/
theorem transport_w6_output {ext : Image} {base extRegs : MemoryRegions}
    {s last : State} {steps cycles : Nat}
    (hpatch : W6PatchedImage ext) (hsub : RegionsSub base extRegs)
    (hpc : s.pc = pcAt 2990) (hx21 : s.getReg .x21 = 0)
    (hrun : ∀ extra, execute CellImage64.image (steps + extra) (s.setPC (pcAt 2989)) (some base) =
      { exit := .success, state := last, cycles := cycles }) :
    1 ≤ steps ∧ 1 ≤ cycles ∧
    ∀ extra, execute ext ((steps - 1) + extra) s (some extRegs) =
      { exit := .success, state := last, cycles := cycles - 1 } := by
  cases steps with
  | zero =>
    have h0 := hrun 0; simp only [execute] at h0
    exact Exit.noConfusion (congrArg Execution.exit h0)
  | succ k =>
    have hstep1 : execInstrBr (s.setPC (pcAt 2989)) (.ADDI .x21 .x0 0) = s := by
      cases s with
      | mk regs mem code pc pub priv inp ib =>
        simp only [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg] at hx21 hpc ⊢
        have hregs : (fun r' => if (r' == Reg.x21) = true then 0#64 + signExtend12 0 else regs r') = regs := by
          funext r'
          by_cases hr : r' = .x21
          · subst hr; simp [signExtend12, hx21]
          · simp [beq_iff_eq, hr]
        have hpc' : pcAt 2989 + 4 = pc := by rw [hpc]; rfl
        simp only [hregs, hpc']
    have hf2989 : fetch CellImage64.image (s.setPC (pcAt 2989)) = some (.base (.ADDI .x21 .x0 0)) :=
      w6_fetch_base_2989 _ rfl
    have hord2989 : ordinaryStep (s.setPC (pcAt 2989)) (.base (.ADDI .x21 .x0 0)) = some s := by
      change some (execInstrBr (s.setPC (pcAt 2989)) (.ADDI .x21 .x0 0)) = some s
      rw [hstep1]
    have hcyc1 : 1 ≤ cycles := by
      have he := hrun 0; rw [Nat.add_zero] at he
      rw [w6_execute_ordinary_step hf2989 (by intro hh; cases hh) rfl hord2989] at he
      have hc := congrArg Execution.cycles he
      change 1 + (execute CellImage64.image k s (some base)).cycles = cycles at hc
      omega
    have hnext_run : ∀ extra, execute CellImage64.image (k + extra) s (some base) =
        { exit := .success, state := last, cycles := cycles - 1 } := by
      intro extra
      have he := hrun extra
      rw [show k + 1 + extra = (k + extra) + 1 by omega] at he
      rw [w6_execute_ordinary_step hf2989 (by intro hh; cases hh) rfl hord2989] at he
      have hch : ({ exit := .success, state := last, cycles := cycles } : Execution) =
          ({ exit := .success, state := last, cycles := cycles - 1 } : Execution).charge 1 := by
        simp only [Execution.charge, Execution.mk.injEq, true_and]; omega
      rw [hch] at he
      exact w6_charge_inj he
    have htrap : OutputTrap s := Or.inl ⟨2990, by omega, by omega, hpc⟩
    exact ⟨by omega, hcyc1, transport_w6_output_trap hpatch hsub htrap hnext_run⟩

/-- Hooked transport for `CellImage64` when `CTRL_MODE = 0` and `x29 = heap` stays invariant
(holds for ALL states after instruction `0`, including `Initializer64` and `HexLLL` `1..2989`!). -/
theorem transport_hooked_core {ext : Image} {base extRegs : MemoryRegions} {heap : Nat}
    {s t : State} {steps cycles : Nat}
    (hpatch : W6PatchedImage ext) (hsub : RegionsSub base extRegs)
    (hhooks : InteriorHooksPassThrough ext extRegs heap)
    (hmode_out : OutsideRegions base (w6CtrlAddr heap CTRL_MODE))
    (hx29_init : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hmode_init : s.getMem (w6CtrlAddr heap CTRL_MODE) = 0#64)
    (hno0 : ∀ k' (u : State) (c' : Nat),
      Cps CellImage64.image (some base) s u k' c' → k' < steps → u.pc ≠ pcAt 0)
    (hcps : Cps CellImage64.image (some base) s t steps cycles)
    (hnot_trap : ¬ OutputTrap t) :
    ∃ steps' cycles',
      Cps ext (some extRegs) s t steps' cycles' ∧
      steps' ≤ 12 * steps ∧ cycles' ≤ 12 * cycles ∧
      (∀ target, OutsideRegions base target → t.getMem target = s.getMem target) := by
  induction steps generalizing s cycles with
  | zero =>
    obtain ⟨rfl, rfl⟩ := w6_cps_zero_eq hcps
    exact ⟨0, 0, fun _ => by simp [Execution.charge], by omega, by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨instr, next, cycles', hfetch, hne, hallow, hord, rfl, hrest⟩ := cps_peel_step hcps
    have hpc_ne_2989 : s.pc ≠ pcAt 2989 := by
      intro heq
      have hf2989 := w6_fetch_base_2989 s heq
      rw [hf2989] at hfetch; injection hfetch with hi; subst hi
      have hnext : next = execInstrBr s (.ADDI .x21 .x0 0) := by
        simp [ordinaryStep] at hord; exact hord.2.symm
      have htrap_next : OutputTrap next := by
        left; refine ⟨2990, by omega, by omega, ?_⟩
        rw [hnext]; simp [execInstrBr, heq]; rfl
      exact hnot_trap (outputTrap_cps htrap_next hrest)
    -- Step preserves `CTRL_MODE = 0` and `x29 = heap`
    have hmode_next : next.getMem (w6CtrlAddr heap CTRL_MODE) = 0#64 :=
      (ordinaryStep_frame_outside CellImage64.data_empty hallow hord hmode_out).trans hmode_init
    have hne0 : s.pc ≠ pcAt 0 := hno0 0 s 0 (fun _ => by simp [Execution.charge]) (Nat.zero_lt_succ k)
    -- Show `next.getReg .x29 = s.getReg .x29` from `cellImage_instr_no_write_x29`!
    have hx29_next : next.getReg .x29 = BitVec.ofNat 64 heap := by
      have hidx_pos : 1 ≤ (s.pc.toNat - 0x1000) / 4 ∧ (s.pc.toNat - 0x1000) / 4 < 3562 := by
        unfold fetch at hfetch
        split at hfetch
        · rename_i hpc
          have hlt : (s.pc.toNat - 0x1000) / 4 < 3562 := by
            by_contra hge
            have hge' : CellImage64.image.code.length ≤ (s.pc.toNat - 0x1000) / 4 := by
              rw [CellImage64.code_length]; omega
            simp [List.getElem?_eq_none hge'] at hfetch
          have hne_z : (s.pc.toNat - 0x1000) / 4 ≠ 0 := by
            intro hz; apply hne0
            apply BitVec.eq_of_toNat_eq
            change s.pc.toNat = (BitVec.ofNat 64 (0x1000 + 4 * 0)).toNat
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          omega
        · cases hfetch
      have hno29 := cellImage_instr_no_write_x29 hidx_pos.1 hidx_pos.2
      unfold fetch at hfetch
      split at hfetch
      · cases hget : CellImage64.image.code[(s.pc.toNat - 0x1000) / 4]? with
        | none => simp [hget] at hfetch
        | some w =>
          rw [hget] at hfetch hno29
          dsimp only at hfetch hno29
          unfold instrDoesNotWriteX29 at hno29
          rw [hfetch] at hno29
          cases instr with
          | base i =>
            cases i <;>
              simp [ordinaryStep] at hno29 hord
            all_goals (
              rcases hord with ⟨_, rfl⟩
              simp only [execInstrBr]
              (try split) <;> (
                simp only [MachineState.setPC, MachineState.setMem, MachineState.setByte,
                  MachineState.setHalfword, MachineState.setWord32, MachineState.getReg]
                first
                | exact hx29_init
                | (rw [show ((s.setReg _ _).regs .x29) = (s.setReg _ _).getReg .x29 from rfl,
                       setReg_getReg_x29 _ _ _ hno29]; exact hx29_init)))
          | word op rd rs1 rs2 =>
            simp only [ordinaryStep, Option.some.injEq] at hord
            subst hord
            change (s.setReg rd _).getReg .x29 = _
            rw [setReg_getReg_x29 _ _ _ (bne_iff_ne.mp hno29)]; exact hx29_init
          | sraiw rd rs shift =>
            simp only [ordinaryStep, Option.some.injEq] at hord
            subst hord
            change (s.setReg rd _).getReg .x29 = _
            rw [setReg_getReg_x29 _ _ _ (bne_iff_ne.mp hno29)]; exact hx29_init
      · cases hfetch
    have hstep_base : Cps CellImage64.image (some base) s next 1 (instructionCycles instr) := by
      intro fuel
      rw [Nat.add_comm]
      exact w6_execute_ordinary_step hfetch hne hallow hord fuel
    have hno0_rest : ∀ k' u c',
        Cps CellImage64.image (some base) next u k' c' → k' < k → u.pc ≠ pcAt 0 := by
      intro k' u c' hnu hk'
      exact hno0 (1 + k') u (instructionCycles instr + c') (hstep_base.trans hnu) (by omega)
    obtain ⟨rs, rc, hrest_ext, hrs, hrc, hrest_frame⟩ :=
      ih hx29_next hmode_next hno0_rest hrest
    have hcyc_pos : 1 ≤ instructionCycles instr := w6_instructionCycles_pos instr
    -- Case split: is `s.pc` one of the 4 interior hooks?
    by_cases hh : s.pc = pcAt 988 ∨ s.pc = pcAt 2077 ∨ s.pc = pcAt 2081 ∨ s.pc = pcAt 2978
    · have ⟨idx, hih, hpc_idx⟩ : ∃ idx, isInteriorHook idx = true ∧ s.pc = pcAt idx := by
        rcases hh with h | h | h | h
        · exact ⟨988, rfl, h⟩
        · exact ⟨2077, rfl, h⟩
        · exact ⟨2081, rfl, h⟩
        · exact ⟨2978, rfl, h⟩
      obtain ⟨hs', hc', hcps_one, hhs, hhc⟩ :=
        hhooks idx s next instr hih hpc_idx hx29_init hmode_init hfetch hord
      refine ⟨hs' + rs, hc' + rc, hcps_one.trans hrest_ext, by omega, by omega, ?_⟩
      intro target hout
      exact (hrest_frame target hout).trans
        (ordinaryStep_frame_outside CellImage64.data_empty hallow hord hout)
    · push Not at hh
      obtain ⟨h988, h2077, h2081, h2978⟩ := hh
      have hfetch_ext := fetch_ext_of_not_hook hpatch hfetch h988 h2077 h2081 h2978 hpc_ne_2989
      have hallow_ext := instructionMemoryAllowed_mono hsub CellImage64.data_empty hpatch.data_empty s instr hallow
      have hcps_one : Cps ext (some extRegs) s next 1 (instructionCycles instr) := by
        intro fuel
        rw [Nat.add_comm]
        exact w6_execute_ordinary_step hfetch_ext hne hallow_ext hord fuel
      refine ⟨1 + rs, instructionCycles instr + rc, hcps_one.trans hrest_ext, by omega, by omega, ?_⟩
      intro target hout
      exact (hrest_frame target hout).trans
        (ordinaryStep_frame_outside CellImage64.data_empty hallow hord hout)

end HermiteSVP.W6.Transport
