import InputLayout
import RiscvCandidate.Execution

namespace HermiteSVP.Dim2Mod

open Riscv RiscvCandidate RiscvZkvm.Rv64

/-! ## Guarded execution combinator -/

def GuardedRuns (regions : MemoryRegions) (image : Image) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (image : Image) (state : State) :
    GuardedRuns regions image state state 0 0 := by
  intro fuel; simp [charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {image : Image} {start middle finish : State}
    {steps₁ cycles₁ steps₂ cycles₂ : Nat}
    (first : GuardedRuns regions image start middle steps₁ cycles₁)
    (second : GuardedRuns regions image middle finish steps₂ cycles₂) :
    GuardedRuns regions image start finish (steps₁ + steps₂) (cycles₁ + cycles₂) := by
  intro fuel; rw [Nat.add_assoc, first, second, charge_add]

theorem execute_allowed_step (regions : MemoryRegions) (image : Image) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction =>
      cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions image state next 1 (instructionCycles instruction) := by
  intro fuel; rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions image instruction state next fuel fetched allowed stepped

theorem execute_guarded_halt_success (regions : MemoryRegions) (image : Image) (state : State) (fuel : Nat)
    (fetched : fetch image state = some (.base .ECALL))
    (halt : state.getReg .x5 = 1) (status : state.getReg .x10 = 0) :
    execute image (fuel + 1) state (some regions) =
      { exit := .success, state := state, cycles := 1 } := by
  simp [execute, fetched, halt, status]

theorem GuardedRuns.halt_success {regions : MemoryRegions} {image : Image} {start finish : State}
    {steps cycles : Nat} (run : GuardedRuns regions image start finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute image (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run, execute_guarded_halt_success regions image finish extra fetched halt status]; rfl

/-! ## Flat register snapshot and Reaches predicate -/

structure RF where
  r1 : Word
  r2 : Word
  r3 : Word
  r4 : Word
  r5 : Word
  r6 : Word
  r7 : Word
  r8 : Word
  r9 : Word
  r10 : Word
  r11 : Word
  r12 : Word
  r13 : Word
  r14 : Word
  r15 : Word
  r16 : Word
  r17 : Word
  r18 : Word
  r19 : Word
  r20 : Word
  r21 : Word
  r22 : Word
  r23 : Word
  r24 : Word
  r25 : Word
  r26 : Word
  r27 : Word
  r28 : Word
  r29 : Word
  r30 : Word
  r31 : Word

def RF.get (rf : RF) : Reg → Word
  | .x0 => 0
  | .x1 => rf.r1   | .x2 => rf.r2   | .x3 => rf.r3   | .x4 => rf.r4
  | .x5 => rf.r5   | .x6 => rf.r6   | .x7 => rf.r7   | .x8 => rf.r8
  | .x9 => rf.r9   | .x10 => rf.r10 | .x11 => rf.r11 | .x12 => rf.r12
  | .x13 => rf.r13 | .x14 => rf.r14 | .x15 => rf.r15 | .x16 => rf.r16
  | .x17 => rf.r17 | .x18 => rf.r18 | .x19 => rf.r19 | .x20 => rf.r20
  | .x21 => rf.r21 | .x22 => rf.r22 | .x23 => rf.r23 | .x24 => rf.r24
  | .x25 => rf.r25 | .x26 => rf.r26 | .x27 => rf.r27 | .x28 => rf.r28
  | .x29 => rf.r29 | .x30 => rf.r30 | .x31 => rf.r31

def RF.ofFn (f : Reg → Word) : RF where
  r1 := f .x1;   r2 := f .x2;   r3 := f .x3;   r4 := f .x4
  r5 := f .x5;   r6 := f .x6;   r7 := f .x7;   r8 := f .x8
  r9 := f .x9;   r10 := f .x10; r11 := f .x11; r12 := f .x12
  r13 := f .x13; r14 := f .x14; r15 := f .x15; r16 := f .x16
  r17 := f .x17; r18 := f .x18; r19 := f .x19; r20 := f .x20
  r21 := f .x21; r22 := f .x22; r23 := f .x23; r24 := f .x24
  r25 := f .x25; r26 := f .x26; r27 := f .x27; r28 := f .x28
  r29 := f .x29; r30 := f .x30; r31 := f .x31

def RF.set (rf : RF) (rd : Reg) (v : Word) : RF :=
  RF.ofFn (fun r => if r = rd then v else rf.get r)

def RF.ofState (s : State) : RF := RF.ofFn s.getReg

theorem RF.get_ofFn (f : Reg → Word) (r : Reg) (hr : r ≠ .x0) :
    (RF.ofFn f).get r = f r := by
  cases r <;> first | exact absurd rfl hr | rfl

theorem RF.ofState_get (s : State) (r : Reg) : s.getReg r = (RF.ofState s).get r := by
  by_cases hr : r = .x0
  · subst hr; rfl
  · rw [RF.ofState, RF.get_ofFn _ r hr]

theorem RF.get_set_eq_setReg (rf : RF) (s : State) (h : ∀ r, s.getReg r = rf.get r)
    (rd : Reg) (v : Word) (r : Reg) :
    (s.setReg rd v).getReg r = (rf.set rd v).get r := by
  by_cases hr0 : r = .x0
  · subst hr0; simp [MachineState.getReg, MachineState.setReg, RF.get]
  · rw [RF.set, RF.get_ofFn _ r hr0]
    by_cases heq : r = rd
    · rw [heq] at hr0 ⊢; rw [MachineState.getReg_setReg_eq hr0, if_pos rfl]
    · rw [MachineState.getReg_setReg_ne s rd r v (Ne.symm heq), if_neg heq, h r]

structure Snap (idx : Nat) (rf : RF) (m : Word → Word) (s : State) : Prop where
  pc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx)
  regs : ∀ r, s.getReg r = rf.get r
  mem : ∀ a, s.getMem a = m a

def Reaches (regions : MemoryRegions) (image : Image) (s0 : State)
    (idx steps cyc : Nat) (rf : RF) (m : Word → Word) : Prop :=
  ∃ s, GuardedRuns regions image s0 s steps cyc ∧ Snap idx rf m s

theorem reaches_init (regions : MemoryRegions) (image : Image) (s0 : State)
    (hpc : s0.pc = BitVec.ofNat 64 4096) :
    Reaches regions image s0 0 0 0 (RF.ofState s0) s0.getMem :=
  ⟨s0, GuardedRuns.zero regions image s0, ⟨hpc, RF.ofState_get s0, fun _ => rfl⟩⟩

private theorem pc_add_four (idx : Nat) :
    BitVec.ofNat 64 (4096 + 4 * idx) + 4#64 = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) := by
  change BitVec.ofNat 64 (4096 + 4 * idx) + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]; congr 1

/-! ## Single-instruction step lemmas -/

theorem step_ADDI {regions image s0 idx steps cyc rf m rd rs1 imm} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (hv : rf.get rs1 + signExtend12 imm = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.ADDI rd rs1 imm), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (s.getReg rs1 + signExtend12 imm)).getReg r = _
    rw [hsnap.regs rs1, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_ADD {regions image s0 idx steps cyc rf m rd rs1 rs2} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)))
    (hv : rf.get rs1 + rf.get rs2 = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.ADD rd rs1 rs2), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (s.getReg rs1 + s.getReg rs2)).getReg r = _
    rw [hsnap.regs rs1, hsnap.regs rs2, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_SUB {regions image s0 idx steps cyc rf m rd rs1 rs2} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (hv : rf.get rs1 - rf.get rs2 = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.SUB rd rs1 rs2), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (s.getReg rs1 - s.getReg rs2)).getReg r = _
    rw [hsnap.regs rs1, hsnap.regs rs2, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_SLTU {regions image s0 idx steps cyc rf m rd rs1 rs2} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLTU rd rs1 rs2)))
    (hv : (if BitVec.ult (rf.get rs1) (rf.get rs2) then 1 else 0) = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.SLTU rd rs1 rs2), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1 else 0)).getReg r = _
    rw [hsnap.regs rs1, hsnap.regs rs2, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_MUL {regions image s0 idx steps cyc rf m rd rs1 rs2} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2)))
    (hv : rf.get rs1 * rf.get rs2 = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 2) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.MUL rd rs1 rs2), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (s.getReg rs1 * s.getReg rs2)).getReg r = _
    rw [hsnap.regs rs1, hsnap.regs rs2, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_MULH {regions image s0 idx steps cyc rf m rd rs1 rs2} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.MULH rd rs1 rs2)))
    (hv : rv64_mulh (rf.get rs1) (rf.get rs2) = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 2) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.MULH rd rs1 rs2), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (rv64_mulh (s.getReg rs1) (s.getReg rs2))).getReg r = _
    rw [hsnap.regs rs1, hsnap.regs rs2, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_SLLI {regions image s0 idx steps cyc rf m rd rs1 shamt} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 shamt)))
    (hv : rf.get rs1 <<< shamt.toNat = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.SLLI rd rs1 shamt), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (s.getReg rs1 <<< shamt.toNat)).getReg r = _
    rw [hsnap.regs rs1, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_SRAI {regions image s0 idx steps cyc rf m rd rs1 shamt} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRAI rd rs1 shamt)))
    (hv : BitVec.sshiftRight (rf.get rs1) shamt.toNat = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.SRAI rd rs1 shamt), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (BitVec.sshiftRight (s.getReg rs1) shamt.toNat)).getReg r = _
    rw [hsnap.regs rs1, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_LUI {regions image s0 idx steps cyc rf m rd imm} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.LUI rd imm)))
    (hv : ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.LUI rd imm), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)).getReg r = _
    rw [hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_LD {regions image s0 idx steps cyc rf m rd rs1 off} {addr v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs1 off)))
    (haddr : rf.get rs1 + signExtend12 off = addr)
    (hperm : regions.permits image addr.toNat 8 false = true)
    (hvalid : accessValid addr 8 = true)
    (hv : m addr = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have haddrS : s.getReg rs1 + signExtend12 off = addr := by rw [hsnap.regs rs1, haddr]
  have hallow : instructionMemoryAllowed (some regions) image s (.base (.LD rd rs1 off)) = true := by
    change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true
    rw [haddrS]; exact hperm
  have hstep : ordinaryStep s (.base (.LD rd rs1 off)) = some (execInstrBr s (.LD rd rs1 off)) := by
    change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
    rw [haddrS, hvalid]; rfl
  refine ⟨execInstrBr s (.LD rd rs1 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) hallow hstep), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).getReg r = _
    rw [haddrS, hsnap.mem addr, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_SD {regions image s0 idx steps cyc rf m rs1 rs2 off} {addr : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (haddr : rf.get rs1 + signExtend12 off = addr)
    (hperm : regions.permits image addr.toNat 8 true = true)
    (hvalid : accessValid addr 8 = true) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) rf
      (fun a => if a = addr then rf.get rs2 else m a) := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have haddrS : s.getReg rs1 + signExtend12 off = addr := by rw [hsnap.regs rs1, haddr]
  have hallow : instructionMemoryAllowed (some regions) image s (.base (.SD rs1 rs2 off)) = true := by
    change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true
    rw [haddrS]; exact hperm
  have hstep : ordinaryStep s (.base (.SD rs1 rs2 off)) = some (execInstrBr s (.SD rs1 rs2 off)) := by
    change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
    rw [haddrS, hvalid]; rfl
  refine ⟨execInstrBr s (.SD rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) hallow hstep), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; exact hsnap.regs r
  · intro a; change (s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).getMem a = _
    rw [haddrS, hsnap.regs rs2]
    by_cases ha : a = addr
    · rw [ha, if_pos rfl, MachineState.getMem_setMem_eq]
    · rw [if_neg ha, MachineState.getMem_setMem_ne ha, hsnap.mem a]

theorem step_BNE_taken {regions image s0 idx steps cyc rf m rs1 rs2 off target}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 off)))
    (hne : rf.get rs1 ≠ rf.get rs2)
    (htgt : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) :
    Reaches regions image s0 target (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hcond : (s.getReg rs1 != s.getReg rs2) = true := by
    rw [hsnap.regs rs1, hsnap.regs rs2]; simp [hne]
  refine ⟨execInstrBr s (.BNE rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [execInstrBr]; rw [if_pos hcond]; change s.pc + signExtend13 off = _; rw [hsnap.pc, htgt]
  · intro r; dsimp [execInstrBr]; rw [if_pos hcond]; exact hsnap.regs r
  · intro a; dsimp [execInstrBr]; rw [if_pos hcond]; exact hsnap.mem a

theorem step_BNE_not_taken {regions image s0 idx steps cyc rf m rs1 rs2 off}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 off)))
    (heq : rf.get rs1 = rf.get rs2) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hcond : (s.getReg rs1 != s.getReg rs2) = false := by
    rw [hsnap.regs rs1, hsnap.regs rs2, heq]; simp
  refine ⟨execInstrBr s (.BNE rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [execInstrBr]; rw [if_neg (by simp [hcond])]; change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; dsimp [execInstrBr]; rw [if_neg (by simp [hcond])]; exact hsnap.regs r
  · intro a; dsimp [execInstrBr]; rw [if_neg (by simp [hcond])]; exact hsnap.mem a

theorem step_BGEU_taken {regions image s0 idx steps cyc rf m rs1 rs2 off target}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGEU rs1 rs2 off)))
    (hge : ¬ BitVec.ult (rf.get rs1) (rf.get rs2))
    (htgt : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) :
    Reaches regions image s0 target (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hcond : ¬ BitVec.ult (s.getReg rs1) (s.getReg rs2) := by
    rw [hsnap.regs rs1, hsnap.regs rs2]; exact hge
  refine ⟨execInstrBr s (.BGEU rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [execInstrBr]; rw [if_pos hcond]; change s.pc + signExtend13 off = _; rw [hsnap.pc, htgt]
  · intro r; dsimp [execInstrBr]; rw [if_pos hcond]; exact hsnap.regs r
  · intro a; dsimp [execInstrBr]; rw [if_pos hcond]; exact hsnap.mem a

theorem step_BGEU_not_taken {regions image s0 idx steps cyc rf m rs1 rs2 off}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGEU rs1 rs2 off)))
    (hlt : BitVec.ult (rf.get rs1) (rf.get rs2)) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hcond : BitVec.ult (s.getReg rs1) (s.getReg rs2) := by
    rw [hsnap.regs rs1, hsnap.regs rs2]; exact hlt
  refine ⟨execInstrBr s (.BGEU rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [execInstrBr]; rw [if_neg (not_not.mpr hcond)]; change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; dsimp [execInstrBr]; rw [if_neg (not_not.mpr hcond)]; exact hsnap.regs r
  · intro a; dsimp [execInstrBr]; rw [if_neg (not_not.mpr hcond)]; exact hsnap.mem a

theorem step_JAL_x0 {regions image s0 idx steps cyc rf m off target}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL .x0 off)))
    (htgt : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * target)) :
    Reaches regions image s0 target (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.JAL .x0 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + signExtend21 off = _; rw [hsnap.pc, htgt]
  · intro r; change (s.setReg .x0 (s.pc + 4)).getReg r = rf.get r
    have h0 := RF.get_set_eq_setReg rf s hsnap.regs .x0 (s.pc + 4) r
    by_cases hr : r = .x0
    · subst hr; rfl
    · rw [h0, RF.set, RF.get_ofFn _ r hr, if_neg hr]
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem halt_ECALL {regions image s0 idx steps cyc rf m W}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (h5 : rf.get .x5 = 1#64) (h10 : rf.get .x10 = 0#64)
    (hfuel : steps + 1 ≤ W) :
    let res := execute image W s0 (some regions)
    res.exit = .success ∧ (∀ a, res.state.getMem a = m a) ∧ res.cycles = cyc + 1 := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have h5s : s.getReg .x5 = 1#64 := (hsnap.regs .x5).trans h5
  have h10s : s.getReg .x10 = 0#64 := (hsnap.regs .x10).trans h10
  have hhalt := hrun.halt_success (fetch_of_code image s idx _ hidx hsnap.pc hdec) h5s h10s (W - (steps + 1))
  dsimp only
  rw [show W = steps + (W - (steps + 1) + 1) by omega, hhalt]
  exact ⟨rfl, hsnap.mem, rfl⟩

/-! ## Ring homomorphisms for BitVec.ofInt 64 and 128-bit signed arithmetic -/

theorem ofInt_add (a b : Int) : BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add a b).symm

theorem ofInt_sub (a b : Int) : BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul a b).symm

/-- Exact signed 128-bit integer value represented by `(lo, hi)`. -/
def val128 (lo hi : Word) : Int :=
  hi.toInt * (2 : Int) ^ 64 + (lo.toNat : Int)

theorem val128_mul_mulh (a b : Word) :
    val128 (a * b) (rv64_mulh a b) = a.toInt * b.toInt := by
  have ha : a.toInt < (2 : Int) ^ 63 := a.toInt_lt
  have hal : -(2 : Int) ^ 63 ≤ a.toInt := a.le_toInt
  have hb : b.toInt < (2 : Int) ^ 63 := b.toInt_lt
  have hbl : -(2 : Int) ^ 63 ≤ b.toInt := b.le_toInt
  have hprod_lo : -(2 : Int) ^ 127 ≤ a.toInt * b.toInt := by nlinarith
  have hprod_hi : a.toInt * b.toInt < (2 : Int) ^ 127 := by nlinarith
  have hab_eq : a * b = BitVec.ofInt 64 (a.toInt * b.toInt) := by
    rw [← ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have hlo : ((a * b).toNat : Int) = (a.toInt * b.toInt) % (2 : Int) ^ 64 := by
    rw [hab_eq, BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have ha128 : a.signExtend 128 = BitVec.ofInt 128 a.toInt := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
        Nat.min_eq_right (by decide : 64 ≤ 128)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hb128 : b.signExtend 128 = BitVec.ofInt 128 b.toInt := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
        Nat.min_eq_right (by decide : 64 ≤ 128)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hx128 : a.signExtend 128 * b.signExtend 128 = BitVec.ofInt 128 (a.toInt * b.toInt) := by
    rw [ha128, hb128, ← BitVec.ofInt_mul]
  have hhi_eq : rv64_mulh a b = BitVec.ofInt 64 ((a.toInt * b.toInt) / (2 : Int) ^ 64) := by
    unfold rv64_mulh
    dsimp only
    rw [hx128]
    apply BitVec.eq_of_toNat_eq
    change (((BitVec.ofInt 128 (a.toInt * b.toInt)) >>> 64).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    generalize a.toInt * b.toInt = x at hprod_lo hprod_hi ⊢
    omega
  have hdiv_lo : -(2 : Int) ^ 63 ≤ (a.toInt * b.toInt) / (2 : Int) ^ 64 := by omega
  have hdiv_hi : (a.toInt * b.toInt) / (2 : Int) ^ 64 < (2 : Int) ^ 63 := by omega
  have hhi : (rv64_mulh a b).toInt = (a.toInt * b.toInt) / (2 : Int) ^ 64 := by
    rw [hhi_eq, BitVec.toInt_ofInt_eq_self (by decide) hdiv_lo hdiv_hi]
  unfold val128
  rw [hhi, hlo]
  generalize a.toInt * b.toInt = x
  omega

theorem val128_add (lo hi plo phi : Word)
    (hlo : -(2 : Int) ^ 127 ≤ val128 lo hi + val128 plo phi)
    (hhi : val128 lo hi + val128 plo phi < (2 : Int) ^ 127) :
    let lo' := lo + plo
    let c := if BitVec.ult lo' plo then 1#64 else 0#64
    let hi' := (hi + phi) + c
    val128 lo' hi' = val128 lo hi + val128 plo phi := by
  dsimp only
  unfold val128 at hlo hhi ⊢
  have hlo_lt := lo.isLt; have hplo_lt := plo.isLt
  have hhi_b : -(2 : Int) ^ 63 ≤ hi.toInt := hi.le_toInt
  have hhi_t : hi.toInt < (2 : Int) ^ 63 := hi.toInt_lt
  have hphi_b : -(2 : Int) ^ 63 ≤ phi.toInt := phi.le_toInt
  have hphi_t : phi.toInt < (2 : Int) ^ 63 := phi.toInt_lt
  have hadd_nat : (lo + plo).toNat = (lo.toNat + plo.toNat) % 2 ^ 64 := BitVec.toNat_add lo plo
  have hult : BitVec.ult (lo + plo) plo = decide (2 ^ 64 ≤ lo.toNat + plo.toNat) := by
    rw [BitVec.ult, hadd_nat]
    by_cases hwrap : 2 ^ 64 ≤ lo.toNat + plo.toNat
    · have : (lo.toNat + plo.toNat) % 2 ^ 64 = lo.toNat + plo.toNat - 2 ^ 64 := by omega
      simp [hwrap, this]; omega
    · have : (lo.toNat + plo.toNat) % 2 ^ 64 = lo.toNat + plo.toNat := by omega
      simp [hwrap, this]; omega
  rw [hult]
  by_cases hwrap : 2 ^ 64 ≤ lo.toNat + plo.toNat
  · simp only [hwrap, decide_true, ite_true]
    have hsum_hi_lo : -(2 : Int) ^ 63 ≤ hi.toInt + phi.toInt + 1 := by omega
    have hsum_hi_hi : hi.toInt + phi.toInt + 1 < (2 : Int) ^ 63 := by omega
    have hhi_eq : (hi + phi + 1#64).toInt = hi.toInt + phi.toInt + 1 := by
      have : hi + phi + 1#64 = BitVec.ofInt 64 (hi.toInt + phi.toInt + 1) := by
        rw [← ofInt_add, ← ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]; rfl
      rw [this, BitVec.toInt_ofInt_eq_self (by decide) hsum_hi_lo hsum_hi_hi]
    rw [hhi_eq, hadd_nat]; omega
  · simp only [hwrap, decide_false, Bool.false_eq_true, ite_false, BitVec.add_zero]
    have hsum_hi_lo : -(2 : Int) ^ 63 ≤ hi.toInt + phi.toInt := by omega
    have hsum_hi_hi : hi.toInt + phi.toInt < (2 : Int) ^ 63 := by omega
    have hhi_eq : (hi + phi).toInt = hi.toInt + phi.toInt := by
      have : hi + phi = BitVec.ofInt 64 (hi.toInt + phi.toInt) := by
        rw [← ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
      rw [this, BitVec.toInt_ofInt_eq_self (by decide) hsum_hi_lo hsum_hi_hi]
    rw [hhi_eq, hadd_nat]; omega

theorem val128_fits64 (lo hi : Word) :
    BitVec.sshiftRight lo 63 = hi ↔ val128 lo hi = lo.toInt := by
  have hlo_lt := lo.isLt
  have hlo_int := BitVec.toInt_eq_toNat_cond lo
  have hhi_b : -(2 : Int) ^ 63 ≤ hi.toInt := hi.le_toInt
  have hhi_t : hi.toInt < (2 : Int) ^ 63 := hi.toInt_lt
  have hsra : (BitVec.sshiftRight lo 63).toInt = if 2 * lo.toNat < 2 ^ 64 then 0 else -1 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    split_ifs at hlo_int with h
    · rw [hlo_int, if_pos h]; omega
    · rw [hlo_int, if_neg h]; omega
  constructor
  · intro heq
    unfold val128
    rw [← heq, hsra]
    split_ifs at hlo_int with h
    · rw [hlo_int, if_pos h]; ring
    · rw [hlo_int, if_neg h]; ring
  · intro hval
    unfold val128 at hval
    apply BitVec.eq_of_toInt_eq
    rw [hsra]
    split_ifs at hlo_int with h
    · rw [if_pos h]; rw [hlo_int] at hval; omega
    · rw [if_neg h]; rw [hlo_int] at hval; omega

theorem val128_not_fits64_abs_ge (lo hi : Word) (h : BitVec.sshiftRight lo 63 ≠ hi) :
    (2 : Int) ^ 63 ≤ |val128 lo hi| := by
  have hne : val128 lo hi ≠ lo.toInt := fun heq => h ((val128_fits64 lo hi).mpr heq)
  unfold val128 at hne ⊢
  have hlo_lt := lo.isLt
  have hlo_int := BitVec.toInt_eq_toNat_cond lo
  split_ifs at hlo_int with hs
  · have hhi_ne : hi.toInt ≠ 0 := by intro hz; apply hne; rw [hz, hlo_int]; ring
    by_cases hpos : hi.toInt ≥ 1
    · have : 0 ≤ hi.toInt * (2 : Int)^64 + lo.toNat := by omega
      rw [abs_of_nonneg this]; omega
    · have : hi.toInt * (2 : Int)^64 + lo.toNat < 0 := by omega
      rw [abs_of_neg this]; omega
  · have hhi_ne : hi.toInt ≠ -1 := by intro hz; apply hne; rw [hz, hlo_int]; ring
    by_cases hpos : hi.toInt ≥ 0
    · have : 0 ≤ hi.toInt * (2 : Int)^64 + lo.toNat := by omega
      rw [abs_of_nonneg this]; omega
    · have : hi.toInt * (2 : Int)^64 + lo.toNat < 0 := by omega
      rw [abs_of_neg this]; omega

/-- Threshold test `T = 585728`: `¬ BitVec.ult (2T) (w + T) ↔ |w.toInt| ≤ T`. -/
theorem threshold_bgeu_iff (w : Word) :
    (¬ BitVec.ult (1171456#64) (w + 585728#64)) ↔ |w.toInt| ≤ 585728 := by
  rw [BitVec.ult, decide_eq_true_eq, not_lt, abs_le]
  have hw := BitVec.toInt_eq_toNat_cond w
  have hlt := w.isLt
  have hadd : (w + 585728#64).toNat = (w.toNat + 585728) % 2 ^ 64 := BitVec.toNat_add w 585728#64
  rw [hadd]
  change (w.toNat + 585728) % 2 ^ 64 ≤ 1171456 ↔ -585728 ≤ w.toInt ∧ w.toInt ≤ 585728
  split_ifs at hw with hs
  · rw [hw]; omega
  · rw [hw]; omega


/-! ## Extra step lemmas for centered-mod selector (OR, REM, BEQ, BGE, BLT) -/

theorem step_OR {regions image s0 idx steps cyc rf m rd rs1 rs2} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)))
    (hv : (rf.get rs1 ||| rf.get rs2) = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.OR rd rs1 rs2), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).getReg r = _
    rw [hsnap.regs rs1, hsnap.regs rs2, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_REM {regions image s0 idx steps cyc rf m rd rs1 rs2} {v : Word}
    (h : Reaches regions image s0 idx steps cyc rf m)
    (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.REM rd rs1 rs2)))
    (hv : rv64_rem (rf.get rs1) (rf.get rs2) = v) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 4) (rf.set rd v) m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  refine ⟨execInstrBr s (.REM rd rs1 rs2), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four]
  · intro r; change (s.setReg rd (rv64_rem (s.getReg rs1) (s.getReg rs2))).getReg r = _
    rw [hsnap.regs rs1, hsnap.regs rs2, hv]; exact RF.get_set_eq_setReg rf s hsnap.regs rd v r
  · intro a; simpa [execInstrBr] using hsnap.mem a

theorem step_BEQ_taken {regions image s0 idx steps cyc rf m rs1 rs2 off target}
    (h : Reaches regions image s0 idx steps cyc rf m) (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)))
    (heq : rf.get rs1 = rf.get rs2)
    (htgt : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) :
    Reaches regions image s0 target (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hc : (s.getReg rs1 == s.getReg rs2) = true := by rw [hsnap.regs rs1, hsnap.regs rs2, heq]; simp
  refine ⟨execInstrBr s (.BEQ rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨by dsimp [execInstrBr]; rw [if_pos hc]; change s.pc + _ = _; rw [hsnap.pc, htgt],
    fun r => by dsimp [execInstrBr]; rw [if_pos hc]; exact hsnap.regs r,
    fun a => by dsimp [execInstrBr]; rw [if_pos hc]; exact hsnap.mem a⟩

theorem step_BEQ_not_taken {regions image s0 idx steps cyc rf m rs1 rs2 off}
    (h : Reaches regions image s0 idx steps cyc rf m) (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)))
    (hne : rf.get rs1 ≠ rf.get rs2) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hc : ¬ ((s.getReg rs1 == s.getReg rs2) = true) := by rw [hsnap.regs rs1, hsnap.regs rs2]; simp [hne]
  refine ⟨execInstrBr s (.BEQ rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨by dsimp [execInstrBr]; rw [if_neg hc]; change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four],
    fun r => by dsimp [execInstrBr]; rw [if_neg hc]; exact hsnap.regs r,
    fun a => by dsimp [execInstrBr]; rw [if_neg hc]; exact hsnap.mem a⟩

theorem step_BGE_taken {regions image s0 idx steps cyc rf m rs1 rs2 off target}
    (h : Reaches regions image s0 idx steps cyc rf m) (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 off)))
    (hge : ¬ (BitVec.slt (rf.get rs1) (rf.get rs2) = true))
    (htgt : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) :
    Reaches regions image s0 target (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hc : ¬ (BitVec.slt (s.getReg rs1) (s.getReg rs2) = true) := by rw [hsnap.regs rs1, hsnap.regs rs2]; exact hge
  refine ⟨execInstrBr s (.BGE rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨by dsimp [execInstrBr]; rw [if_pos (by simpa using hc)]; change s.pc + _ = _; rw [hsnap.pc, htgt],
    fun r => by dsimp [execInstrBr]; rw [if_pos (by simpa using hc)]; exact hsnap.regs r,
    fun a => by dsimp [execInstrBr]; rw [if_pos (by simpa using hc)]; exact hsnap.mem a⟩

theorem step_BGE_not_taken {regions image s0 idx steps cyc rf m rs1 rs2 off}
    (h : Reaches regions image s0 idx steps cyc rf m) (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 off)))
    (hlt : BitVec.slt (rf.get rs1) (rf.get rs2) = true) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hc : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true := by rw [hsnap.regs rs1, hsnap.regs rs2]; exact hlt
  refine ⟨execInstrBr s (.BGE rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨by dsimp [execInstrBr]; rw [if_neg (by simpa using hc)]; change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four],
    fun r => by dsimp [execInstrBr]; rw [if_neg (by simpa using hc)]; exact hsnap.regs r,
    fun a => by dsimp [execInstrBr]; rw [if_neg (by simpa using hc)]; exact hsnap.mem a⟩

theorem step_BLT_taken {regions image s0 idx steps cyc rf m rs1 rs2 off target}
    (h : Reaches regions image s0 idx steps cyc rf m) (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)))
    (hlt : BitVec.slt (rf.get rs1) (rf.get rs2) = true)
    (htgt : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) :
    Reaches regions image s0 target (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hc : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true := by rw [hsnap.regs rs1, hsnap.regs rs2]; exact hlt
  refine ⟨execInstrBr s (.BLT rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨by dsimp [execInstrBr]; rw [if_pos hc]; change s.pc + _ = _; rw [hsnap.pc, htgt],
    fun r => by dsimp [execInstrBr]; rw [if_pos hc]; exact hsnap.regs r,
    fun a => by dsimp [execInstrBr]; rw [if_pos hc]; exact hsnap.mem a⟩

theorem step_BLT_not_taken {regions image s0 idx steps cyc rf m rs1 rs2 off}
    (h : Reaches regions image s0 idx steps cyc rf m) (hidx : idx < 2^40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)))
    (hge : ¬ (BitVec.slt (rf.get rs1) (rf.get rs2) = true)) :
    Reaches regions image s0 (idx + 1) (steps + 1) (cyc + 1) rf m := by
  obtain ⟨s, hrun, hsnap⟩ := h
  have hc : ¬ (BitVec.slt (s.getReg rs1) (s.getReg rs2) = true) := by rw [hsnap.regs rs1, hsnap.regs rs2]; exact hge
  refine ⟨execInstrBr s (.BLT rs1 rs2 off), hrun.thenDo (GuardedRuns.ordinary
    (fetch_of_code image s idx _ hidx hsnap.pc hdec) rfl rfl), ?_⟩
  refine ⟨by dsimp [execInstrBr]; rw [if_neg hc]; change s.pc + 4#64 = _; rw [hsnap.pc, pc_add_four],
    fun r => by dsimp [execInstrBr]; rw [if_neg hc]; exact hsnap.regs r,
    fun a => by dsimp [execInstrBr]; rw [if_neg hc]; exact hsnap.mem a⟩

theorem tmod_bounds {x A : Int} (hA : 0 < A) : -A < x.tmod A ∧ x.tmod A < A := by
  refine ⟨?_, Int.tmod_lt_of_pos x hA⟩
  have h := Int.tmod_lt_of_pos (-x) hA
  rw [Int.neg_tmod] at h
  omega

theorem toInt_ofInt_small {x : Int} (hlo : -(2 ^ 62 : Int) ≤ x) (hhi : x ≤ 2 ^ 62) :
    (BitVec.ofInt 64 x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem ofInt_eq_zero_iff {x : Int} (hlo : -(2 ^ 62 : Int) ≤ x) (hhi : x ≤ 2 ^ 62) :
    BitVec.ofInt 64 x = 0#64 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toInt h; rw [toInt_ofInt_small hlo hhi] at this; exact this
  · intro h; subst h; rfl

theorem slt_ofInt_iff {x y : Int}
    (hx1 : -(2 ^ 62 : Int) ≤ x) (hx2 : x ≤ 2 ^ 62)
    (hy1 : -(2 ^ 62 : Int) ≤ y) (hy2 : y ≤ 2 ^ 62) :
    (BitVec.slt (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) = true) ↔ x < y := by
  rw [BitVec.slt_iff_toInt_lt, toInt_ofInt_small hx1 hx2, toInt_ofInt_small hy1 hy2]

theorem rv64_rem_ofInt {x A : Int}
    (hx1 : -(2 ^ 62 : Int) ≤ x) (hx2 : x ≤ 2 ^ 62)
    (hA1 : 0 < A) (hA2 : A ≤ 2 ^ 62) :
    rv64_rem (BitVec.ofInt 64 x) (BitVec.ofInt 64 A) = BitVec.ofInt 64 (x.tmod A) := by
  unfold rv64_rem
  have hne : BitVec.ofInt 64 A ≠ 0#64 := fun h => absurd ((ofInt_eq_zero_iff (by omega) hA2).mp h) (by omega)
  have hbeq : (BitVec.ofInt 64 A == 0#64) = false := beq_false_of_ne hne
  rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, toInt_ofInt_small hx1 hx2, toInt_ofInt_small (by omega) hA2]
  have ⟨h2, h1⟩ := tmod_bounds (x := x) hA1
  rw [toInt_ofInt_small (by omega) (by omega)]

theorem or_eq_zero_iff (a b : Word) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i; have := congrArg (fun w => w.getLsbD i) h; simp_all)
  · rintro ⟨rfl, rfl⟩; rfl

end HermiteSVP.Dim2Mod
