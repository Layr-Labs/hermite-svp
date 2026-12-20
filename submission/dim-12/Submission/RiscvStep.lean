import InputLayout
import RiscvCandidate.Execution
import RiscvArtifact

namespace HermiteSVP.LLL12

open Riscv RiscvCandidate RiscvZkvm.Rv64

abbrev word := BitVec.ofNat 64

def pcAt (idx : Nat) : Word := word (4096 + 4 * idx)

theorem pcAt_add_4 (idx : Nat) : pcAt idx + 4#64 = pcAt (idx + 1) := by
  unfold pcAt word
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]
  congr 1

def BoundedRuns (regions : MemoryRegions) (image : Image) (start finish : State)
    (maxSteps maxCycles : Nat) : Prop :=
  ∃ steps cycles, steps ≤ maxSteps ∧ cycles ≤ maxCycles ∧
    ∀ fuel, execute image (steps + fuel) start (some regions) =
      (execute image fuel finish (some regions)).charge cycles

theorem BoundedRuns.zero (regions : MemoryRegions) (image : Image) (s : State) :
    BoundedRuns regions image s s 0 0 :=
  ⟨0, 0, le_rfl, le_rfl, fun fuel => by simp [charge_zero]⟩

theorem BoundedRuns.mono {regions : MemoryRegions} {image : Image} {s1 s2 : State}
    {ms1 mc1 ms2 mc2 : Nat}
    (h : BoundedRuns regions image s1 s2 ms1 mc1) (hs : ms1 ≤ ms2) (hc : mc1 ≤ mc2) :
    BoundedRuns regions image s1 s2 ms2 mc2 := by
  obtain ⟨st, cy, hst, hcy, hrun⟩ := h
  exact ⟨st, cy, hst.trans hs, hcy.trans hc, hrun⟩

theorem BoundedRuns.thenDo {regions : MemoryRegions} {image : Image} {s1 s2 s3 : State}
    {ms1 mc1 ms2 mc2 : Nat}
    (h1 : BoundedRuns regions image s1 s2 ms1 mc1)
    (h2 : BoundedRuns regions image s2 s3 ms2 mc2) :
    BoundedRuns regions image s1 s3 (ms1 + ms2) (mc1 + mc2) := by
  obtain ⟨st1, cy1, hst1, hcy1, hr1⟩ := h1
  obtain ⟨st2, cy2, hst2, hcy2, hr2⟩ := h2
  refine ⟨st1 + st2, cy1 + cy2, Nat.add_le_add hst1 hst2, Nat.add_le_add hcy1 hcy2, fun fuel => ?_⟩
  rw [Nat.add_assoc, hr1, hr2, charge_add]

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

theorem BoundedRuns.ordinary {regions : MemoryRegions} {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    BoundedRuns regions image state next 1 (instructionCycles instruction) := by
  refine ⟨1, instructionCycles instruction, le_rfl, le_rfl, fun fuel => ?_⟩
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions image instruction state next fuel fetched allowed stepped

theorem BoundedRuns.halt_success {regions : MemoryRegions} {image : Image} {start finish : State}
    {maxSteps maxCycles fuel : Nat}
    (run : BoundedRuns regions image start finish maxSteps maxCycles)
    (hfuel : maxSteps + 1 ≤ fuel)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0) :
    let res := execute image fuel start (some regions)
    res.exit = .success ∧ res.state = finish ∧ res.cycles ≤ maxCycles + 1 := by
  obtain ⟨steps, cycles, hst, hcy, hrun⟩ := run
  have hsplit : fuel = steps + ((fuel - steps - 1) + 1) := by omega
  dsimp only
  rw [hsplit, hrun]
  have hec : execute image ((fuel - steps - 1) + 1) finish (some regions) =
      { exit := .success, state := finish, cycles := 1 } := by
    simp [execute, fetched, halt, status]
  rw [hec]
  exact ⟨rfl, rfl, by dsimp [Execution.charge]; omega⟩

/-- One step for an arbitrary `Instr` with no memory access. -/
theorem step_pure {regions : MemoryRegions} {image : Image} {s : State}
    {idx : Nat} {instr : Instr}
    (hbound : idx < 2 ^ 40)
    (hpc : s.pc = pcAt idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base instr))
    (hallow : instructionMemoryAllowed (some regions) image s (.base instr) = true)
    (hstep : ordinaryStep s (.base instr) = some (execInstrBr s instr)) :
    BoundedRuns regions image s (execInstrBr s instr) 1 (instructionCycles (.base instr)) :=
  BoundedRuns.ordinary (fetch_of_code image s idx (.base instr) hbound hpc hdec) hallow hstep

/-- Opaque register-updating step (avoids nested `execInstrBr` term blowup!). -/
def RegUpdate (s s' : State) (rd : Reg) (val : Word) : Prop :=
  (∀ r, s'.getReg r = if r = rd ∧ rd ≠ .x0 then val else s.getReg r) ∧
  (∀ a, s'.getMem a = s.getMem a)

theorem regUpdate_of_setReg_setPC (s : State) (rd : Reg) (val pc' : Word) :
    RegUpdate s ((s.setReg rd val).setPC pc') rd val := by
  constructor
  · intro r
    simp only [MachineState.getReg, MachineState.setPC, MachineState.setReg]
    by_cases h : r = rd ∧ rd ≠ .x0
    · rcases h with ⟨rfl, hne⟩
      simp [hne]
    · by_cases hr0 : r = .x0
      · subst hr0; simp; intro h1 h2; exact absurd h1.symm h2
      · by_cases hrd0 : rd = .x0
        · subst hrd0; simp [hr0]
        · have hne : r ≠ rd := fun heq => h ⟨heq, hrd0⟩
          simp [hrd0, hne]
  · intro a; simp [MachineState.getMem, MachineState.setPC, MachineState.setReg]; split <;> rfl

theorem RegUpdate.get_eq {s s' : State} {rd : Reg} {val : Word}
    (h : RegUpdate s s' rd val) (hne : rd ≠ .x0) : s'.getReg rd = val := by
  rw [h.1 rd, if_pos ⟨rfl, hne⟩]

theorem RegUpdate.get_ne {s s' : State} {rd r : Reg} {val : Word}
    (h : RegUpdate s s' rd val) (hne : r ≠ rd) : s'.getReg r = s.getReg r := by
  rw [h.1 r, if_neg (fun h' => hne h'.1)]

theorem RegUpdate.get_x0_dst {s s' : State} {val : Word}
    (h : RegUpdate s s' .x0 val) (r : Reg) : s'.getReg r = s.getReg r := by
  rw [h.1 r]; simp

/-- Opaque step for `ADDI`. -/
theorem exec_addi {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 + signExtend12 imm) :=
  ⟨execInstrBr s (.ADDI rd rs1 imm), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `ADD`. -/
theorem exec_add {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 + s.getReg rs2) :=
  ⟨execInstrBr s (.ADD rd rs1 rs2), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `SUB`. -/
theorem exec_sub {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 - s.getReg rs2) :=
  ⟨execInstrBr s (.SUB rd rs1 rs2), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `OR`. -/
theorem exec_or {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 ||| s.getReg rs2) :=
  ⟨execInstrBr s (.OR rd rs1 rs2), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `ORI`. -/
theorem exec_ori {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.ORI rd rs1 imm))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 ||| signExtend12 imm) :=
  ⟨execInstrBr s (.ORI rd rs1 imm), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `XORI`. -/
theorem exec_xori {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.XORI rd rs1 imm))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 ^^^ signExtend12 imm) :=
  ⟨execInstrBr s (.XORI rd rs1 imm), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `ANDI`. -/
theorem exec_andi {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.ANDI rd rs1 imm))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 &&& signExtend12 imm) :=
  ⟨execInstrBr s (.ANDI rd rs1 imm), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `SLLI`. -/
theorem exec_slli {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 sh))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 <<< sh.toNat) :=
  ⟨execInstrBr s (.SLLI rd rs1 sh), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `SRLI`. -/
theorem exec_srli {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 sh))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 >>> sh.toNat) :=
  ⟨execInstrBr s (.SRLI rd rs1 sh), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `SRAI`. -/
theorem exec_srai {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.SRAI rd rs1 sh))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (BitVec.sshiftRight (s.getReg rs1) sh.toNat) :=
  ⟨execInstrBr s (.SRAI rd rs1 sh), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `SRL`. -/
theorem exec_srl {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.SRL rd rs1 rs2))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 >>> ((s.getReg rs2).toNat % 64)) :=
  ⟨execInstrBr s (.SRL rd rs1 rs2), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `SLT`. -/
theorem exec_slt {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.SLT rd rs1 rs2))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then 1 else 0) :=
  ⟨execInstrBr s (.SLT rd rs1 rs2), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `SLTU`. -/
theorem exec_sltu {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.SLTU rd rs1 rs2))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1 else 0) :=
  ⟨execInstrBr s (.SLTU rd rs1 rs2), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `MUL` (costs 2 cycles). -/
theorem exec_mul {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 2 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getReg rs1 * s.getReg rs2) :=
  ⟨execInstrBr s (.MUL rd rs1 rs2), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `MULHU` (costs 2 cycles). -/
theorem exec_mulhu {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.MULHU rd rs1 rs2))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 2 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (rv64_mulhu (s.getReg rs1) (s.getReg rs2)) :=
  ⟨execInstrBr s (.MULHU rd rs1 rs2), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `DIVU` (costs 4 cycles). -/
theorem exec_divu {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.DIVU rd rs1 rs2))) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 4 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (rv64_divu (s.getReg rs1) (s.getReg rs2)) :=
  ⟨execInstrBr s (.DIVU rd rs1 rs2), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
   regUpdate_of_setReg_setPC s rd _ _⟩

theorem rv64_divu_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_divu (word a) (word b) = word (a / b) := by
  unfold rv64_divu
  have hne : (word b == 0#64) = false := by
    apply beq_false_of_ne
    intro h
    have := congrArg BitVec.toNat h
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at this
    omega
  rw [hne, if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_udiv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)]

/-- Opaque step for `LD`. -/
theorem exec_ld {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    {off : BitVec 12} {addr : Nat}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs1 off)))
    (haddr : s.getReg rs1 + signExtend12 off = word addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits RiscvArtifact.image addr 8 false = true) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ RegUpdate s s' rd (s.getMem (word addr)) := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have htoNat : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  have hvalid : accessValid (s.getReg rs1 + signExtend12 off) 8 = true := by
    rw [haddr]; simp [accessValid, rangeValid, htoNat, hmem, halign]
  refine ⟨execInstrBr s (.LD rd rs1 off), ?_,
    by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx, ?_⟩
  · apply BoundedRuns.ordinary (fetch_of_code RiscvArtifact.image s idx _ hbound hpc hdec)
    · change regions.permits RiscvArtifact.image (s.getReg rs1 + signExtend12 off).toNat 8 false = true
      rw [haddr, htoNat]; exact hperm
    · change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
      rw [hvalid]; rfl
  · change RegUpdate s ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC _) _ _
    rw [haddr]; exact regUpdate_of_setReg_setPC s rd _ _

/-- Opaque step for `SD`. -/
theorem exec_sd {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 12} {addr : Nat}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (haddr : s.getReg rs1 + signExtend12 off = word addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits RiscvArtifact.image addr 8 true = true) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ a, s'.getMem a = if a = word addr then s.getReg rs2 else s.getMem a) := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have htoNat : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  have hvalid : accessValid (s.getReg rs1 + signExtend12 off) 8 = true := by
    rw [haddr]; simp [accessValid, rangeValid, htoNat, hmem, halign]
  refine ⟨execInstrBr s (.SD rs1 rs2 off), ?_,
    by change s.pc + 4 = _; rw [hpc]; exact pcAt_add_4 idx,
    fun r => rfl, ?_⟩
  · apply BoundedRuns.ordinary (fetch_of_code RiscvArtifact.image s idx _ hbound hpc hdec)
    · change regions.permits RiscvArtifact.image (s.getReg rs1 + signExtend12 off).toNat 8 true = true
      rw [haddr, htoNat]; exact hperm
    · change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
      rw [hvalid]; rfl
  · intro a
    change (s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).getMem a = _
    rw [haddr]; simp [MachineState.getMem, MachineState.setMem]

/-- Opaque step for `JAL`. -/
theorem exec_jal {regions : MemoryRegions} {s : State} {idx tgtIdx : Nat} {rd : Reg} {off : BitVec 21}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.JAL rd off)))
    (htgt : pcAt idx + signExtend21 off = pcAt tgtIdx) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt tgtIdx ∧ RegUpdate s s' rd (pcAt (idx + 1)) :=
  ⟨execInstrBr s (.JAL rd off), step_pure hbound hpc hdec rfl rfl,
   by change s.pc + signExtend21 off = _; rw [hpc, htgt],
   by change RegUpdate s ((s.setReg rd (s.pc + 4#64)).setPC _) _ _
      rw [hpc, pcAt_add_4]; exact regUpdate_of_setReg_setPC s rd _ _⟩

/-- Opaque step for `JALR x0, 0(rs1)` return to `pcAt retIdx`. -/
theorem exec_jalr_ret {regions : MemoryRegions} {s : State} {idx retIdx : Nat} {rs1 : Reg}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40) (hret : retIdx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.JALR .x0 rs1 (0#12))))
    (hrs : s.getReg rs1 = pcAt retIdx) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = pcAt retIdx ∧ (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  have hretPc : (pcAt retIdx + signExtend12 (0#12)) &&& ~~~1#64 = pcAt retIdx := by
    have hzero : signExtend12 (0#12) = 0#64 := rfl
    rw [hzero, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    unfold pcAt word
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmask : (~~~1#64).toNat = 2 * (2 ^ 63 - 1) := by decide
    rw [hmask]
    apply Nat.eq_of_testBit_eq
    intro i; rw [Nat.testBit_and]
    cases i with
    | zero => simp [Nat.testBit_zero, show (4096 + 4 * retIdx) % 2 = 0 by omega]
    | succ k =>
      by_cases hk : k + 1 < 64
      · have hbit : (2 * (2 ^ 63 - 1)).testBit (k + 1) = true := by
          rw [Nat.testBit_succ, show 2 * (2 ^ 63 - 1) / 2 = 2 ^ 63 - 1 by omega]
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
        rw [hbit, Bool.and_true]
      · have hlt : 4096 + 4 * retIdx < 2 ^ (k + 1) := by
          calc 4096 + 4 * retIdx < 2 ^ 64 := by omega
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simp [Nat.testBit_lt_two_pow hlt]
  refine ⟨execInstrBr s (.JALR .x0 rs1 (0#12)), step_pure hbound hpc hdec rfl rfl,
    by change (s.getReg rs1 + signExtend12 (0#12)) &&& ~~~1#64 = _; rw [hrs, hretPc],
    fun r => (regUpdate_of_setReg_setPC s .x0 _ _).get_x0_dst r, fun _ => rfl⟩

/-- Opaque step for conditional branches (unified for BEQ/BNE/BLT/BGE/BLTU). -/
theorem exec_bne {regions : MemoryRegions} {s : State} {idx tgtIdx : Nat} {rs1 rs2 : Reg} {off : BitVec 13}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 off)))
    (htgt : pcAt idx + signExtend13 off = pcAt tgtIdx) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = (if s.getReg rs1 ≠ s.getReg rs2 then pcAt tgtIdx else pcAt (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.BNE rs1 rs2 off), step_pure hbound hpc hdec rfl rfl, ?_, ?_, ?_⟩
  · by_cases h : s.getReg rs1 = s.getReg rs2
    · simp [execInstrBr, h, MachineState.setPC, hpc, pcAt_add_4]
    · simp [execInstrBr, h, MachineState.setPC, hpc, htgt]
  · intro r; dsimp [execInstrBr]; split <;> rfl
  · intro a; dsimp [execInstrBr]; split <;> rfl

theorem exec_beq {regions : MemoryRegions} {s : State} {idx tgtIdx : Nat} {rs1 rs2 : Reg} {off : BitVec 13}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)))
    (htgt : pcAt idx + signExtend13 off = pcAt tgtIdx) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = (if s.getReg rs1 = s.getReg rs2 then pcAt tgtIdx else pcAt (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.BEQ rs1 rs2 off), step_pure hbound hpc hdec rfl rfl, ?_, ?_, ?_⟩
  · by_cases h : s.getReg rs1 = s.getReg rs2
    · simp [execInstrBr, h, MachineState.setPC, hpc, htgt]
    · simp [execInstrBr, h, MachineState.setPC, hpc, pcAt_add_4]
  · intro r; dsimp [execInstrBr]; split <;> rfl
  · intro a; dsimp [execInstrBr]; split <;> rfl

theorem exec_blt {regions : MemoryRegions} {s : State} {idx tgtIdx : Nat} {rs1 rs2 : Reg} {off : BitVec 13}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)))
    (htgt : pcAt idx + signExtend13 off = pcAt tgtIdx) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = (if BitVec.slt (s.getReg rs1) (s.getReg rs2) = true then pcAt tgtIdx else pcAt (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.BLT rs1 rs2 off), step_pure hbound hpc hdec rfl rfl, ?_, ?_, ?_⟩
  · by_cases h : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true
    · simp [execInstrBr, h, MachineState.setPC, hpc, htgt]
    · simp [execInstrBr, h, MachineState.setPC, hpc, pcAt_add_4]
  · intro r; dsimp [execInstrBr]; split <;> rfl
  · intro a; dsimp [execInstrBr]; split <;> rfl

theorem exec_bge {regions : MemoryRegions} {s : State} {idx tgtIdx : Nat} {rs1 rs2 : Reg} {off : BitVec 13}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 off)))
    (htgt : pcAt idx + signExtend13 off = pcAt tgtIdx) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = (if BitVec.slt (s.getReg rs1) (s.getReg rs2) = false then pcAt tgtIdx else pcAt (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.BGE rs1 rs2 off), step_pure hbound hpc hdec rfl rfl, ?_, ?_, ?_⟩
  · cases h : BitVec.slt (s.getReg rs1) (s.getReg rs2)
    · simp [execInstrBr, h, MachineState.setPC, hpc, htgt]
    · simp [execInstrBr, h, MachineState.setPC, hpc, pcAt_add_4]
  · intro r; dsimp [execInstrBr]; split <;> rfl
  · intro a; dsimp [execInstrBr]; split <;> rfl

theorem exec_bltu {regions : MemoryRegions} {s : State} {idx tgtIdx : Nat} {rs1 rs2 : Reg} {off : BitVec 13}
    (hpc : s.pc = pcAt idx) (hbound : idx < 2 ^ 40)
    (hdec : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 off)))
    (htgt : pcAt idx + signExtend13 off = pcAt tgtIdx) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 1 1 ∧
      s'.pc = (if BitVec.ult (s.getReg rs1) (s.getReg rs2) = true then pcAt tgtIdx else pcAt (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.BLTU rs1 rs2 off), step_pure hbound hpc hdec rfl rfl, ?_, ?_, ?_⟩
  · by_cases h : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true
    · simp [execInstrBr, h, MachineState.setPC, hpc, htgt]
    · simp [execInstrBr, h, MachineState.setPC, hpc, pcAt_add_4]
  · intro r; dsimp [execInstrBr]; split <;> rfl
  · intro a; dsimp [execInstrBr]; split <;> rfl

theorem inputLimbs_eq_one {p : Nat} (hp : p ≤ 12) : inputLimbs p = 1 := by
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
         p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem outputLimbs_eq_one {p a b : Nat} (hp : p ≤ 12) (hceil : a ⌈/⌉ b ≤ 100) :
    outputLimbs p a b = 1 := by
  unfold outputLimbs
  have hbits : riscvDimensionEntryBits p ≤ 19 := by
    have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
           p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlog : (a ⌈/⌉ b).log2 ≤ 6 := by
    by_cases hz : a ⌈/⌉ b = 0
    · simp [hz]
    · have hlt : (a ⌈/⌉ b).log2 < 7 := (Nat.log2_lt hz).mpr (by omega)
      omega
  apply Nat.le_antisymm
  · rw [ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)]
    unfold OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    omega
  · by_contra h0
    have hzero : (riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT) ⌈/⌉ WORD_BITS = 0 :=
      Nat.eq_zero_of_not_pos h0
    have hle := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mp (le_of_eq hzero)
    unfold OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS at hle
    omega

theorem entryBits_le_19 {p : Nat} (hp : p ≤ 12) : riscvDimensionEntryBits p ≤ 19 := by
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
         p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem initial_entry {p k a b : Nat} (image : Image) (basis : Basis k)
    (hkp : k ≤ p) (hp : p ≤ 12) (S : Nat) (row col : Fin k) :
    (riscvDimensionInitial p image basis S a b).getMem
      (word (DIMENSION_INPUT_BASE + 8 * (1 + k * row.val + col.val))) =
        BitVec.ofInt 64 (basis row col) := by
  have width : inputLimbs p = 1 := inputLimbs_eq_one hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hkp image basis S a b row col 0 (by omega)
  simpa only [width, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, Nat.add_assoc, signedLimb] using limb

end HermiteSVP.LLL12
