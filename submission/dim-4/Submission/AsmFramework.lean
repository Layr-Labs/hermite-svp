import Submission.Input
import Submission.Program

namespace HermiteSVP.Dim4

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.Starter

/-!
# Opaque-State RV64IM Symbolic Execution Framework

Provides `RunsWithin`, single-instruction opaque-state step lemmas for every RV64IM
instruction used in `Submission.Program`, memory-layout permission helpers, and
4-limb `int256` memory read/write specifications.
-/

/-- Instruction PC at index `idx` (code base `0x1000`). -/
def pcOf (idx : Nat) : Word := BitVec.ofNat 64 (0x1000 + 4 * idx)

/-- Execution from `start` to `finish` in some number of steps charging at most `maxCycles`. -/
def RunsWithin (regions : MemoryRegions) (image : Image) (start finish : State) (maxCycles : Nat) : Prop :=
  ∃ steps cycles, cycles ≤ maxCycles ∧ GuardedRuns regions image start finish steps cycles

theorem RunsWithin.zero {regions : MemoryRegions} {image : Image} (s : State) :
    RunsWithin regions image s s 0 :=
  ⟨0, 0, le_rfl, GuardedRuns.zero regions image s⟩

theorem RunsWithin.mono {regions : MemoryRegions} {image : Image} {s1 s2 : State} {c1 c2 : Nat}
    (h : RunsWithin regions image s1 s2 c1) (hle : c1 ≤ c2) :
    RunsWithin regions image s1 s2 c2 := by
  rcases h with ⟨st, c, hc, hr⟩
  exact ⟨st, c, le_trans hc hle, hr⟩

theorem RunsWithin.thenDo {regions : MemoryRegions} {image : Image} {s1 s2 s3 : State} {c1 c2 : Nat}
    (h1 : RunsWithin regions image s1 s2 c1) (h2 : RunsWithin regions image s2 s3 c2) :
    RunsWithin regions image s1 s3 (c1 + c2) := by
  rcases h1 with ⟨st1, cy1, hc1, hr1⟩
  rcases h2 with ⟨st2, cy2, hc2, hr2⟩
  exact ⟨st1 + st2, cy1 + cy2, Nat.add_le_add hc1 hc2, hr1.thenDo hr2⟩

theorem RunsWithin.ofGuarded {regions : MemoryRegions} {image : Image} {s1 s2 : State}
    {steps cycles : Nat} (h : GuardedRuns regions image s1 s2 steps cycles) :
    RunsWithin regions image s1 s2 cycles :=
  ⟨steps, cycles, le_rfl, h⟩

/-- Register frame predicate: all registers not in `changed` are preserved. -/
def RegsEqExcept (s s' : State) (changed : List Reg) : Prop :=
  ∀ r : Reg, r ∉ changed → s'.getReg r = s.getReg r

/-- Memory frame predicate: all addresses not in `addrs` are preserved. -/
def MemEqExcept (s s' : State) (addrs : List Word) : Prop :=
  ∀ a : Word, a ∉ addrs → s'.getMem a = s.getMem a

/-- Memory range frame predicate: addresses outside `[lo, hi)` (in `toNat`) are preserved. -/
def MemEqOutside (s s' : State) (lo hi : Nat) : Prop :=
  ∀ a : Word, (a.toNat < lo ∨ hi ≤ a.toNat) → s'.getMem a = s.getMem a

theorem RegsEqExcept.refl (s : State) (xs : List Reg) : RegsEqExcept s s xs :=
  fun _ _ => rfl

theorem RegsEqExcept.trans {s1 s2 s3 : State} {xs ys : List Reg}
    (h1 : RegsEqExcept s1 s2 xs) (h2 : RegsEqExcept s2 s3 ys) :
    RegsEqExcept s1 s3 (xs ++ ys) := by
  intro r hr
  have hr1 : r ∉ xs := fun h => hr (List.mem_append_left ys h)
  have hr2 : r ∉ ys := fun h => hr (List.mem_append_right xs h)
  rw [h2 r hr2, h1 r hr1]

theorem RegsEqExcept.subset {s1 s2 : State} {xs ys : List Reg}
    (h : RegsEqExcept s1 s2 xs) (hsub : ∀ r ∈ xs, r ∈ ys) :
    RegsEqExcept s1 s2 ys :=
  fun r hr => h r (fun hx => hr (hsub r hx))

theorem MemEqOutside.refl (s : State) (lo hi : Nat) : MemEqOutside s s lo hi :=
  fun _ _ => rfl

theorem MemEqOutside.trans {s1 s2 s3 : State} {lo hi : Nat}
    (h1 : MemEqOutside s1 s2 lo hi) (h2 : MemEqOutside s2 s3 lo hi) :
    MemEqOutside s1 s3 lo hi :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem MemEqOutside.of_eq {s1 s2 : State} (h : s2.mem = s1.mem) (lo hi : Nat) :
    MemEqOutside s1 s2 lo hi :=
  fun a _ => by simp [MachineState.getMem, h]

theorem MemEqOutside.widen {s1 s2 : State} {lo1 hi1 lo2 hi2 : Nat}
    (h : MemEqOutside s1 s2 lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    MemEqOutside s1 s2 lo2 hi2 :=
  fun a ha => h a (by omega)

/-! ## Helper Lemmas for `MachineState` & `pcOf` -/

theorem pcOf_add_four (idx : Nat) : pcOf idx + 4#64 = pcOf (idx + 1) := by
  unfold pcOf
  have h : 0x1000 + 4 * idx + 4 = 0x1000 + 4 * (idx + 1) := by omega
  rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, h]

theorem pcOf_and_not_one (idx : Nat) (hidx : 0x1000 + 4 * idx < 2 ^ 64) :
    (pcOf idx + signExtend12 0#12) &&& ~~~1#64 = pcOf idx := by
  have h0 : signExtend12 0#12 = 0#64 := rfl
  rw [h0, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [pcOf, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hidx]
  have hmask : (~~~1#64 : BitVec 64).toNat = 2 ^ 64 - 2 := by decide
  rw [hmask]
  have heven : (0x1000 + 4 * idx) % 2 = 0 := by omega
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 64
  · by_cases hi0 : i = 0
    · subst hi0
      have h0' : (0x1000 + 4 * idx).testBit 0 = false := by simp [Nat.testBit_zero, heven]
      simp [h0']
    · have hbit : Nat.testBit (2 ^ 64 - 2) i = true := by
        have h1 : 1 ≤ i := by omega
        have h64 : i < 64 := hi
        interval_cases i <;> decide
      rw [hbit]; simp
  · have h0' : (0x1000 + 4 * idx).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h0']

@[simp] theorem getReg_setPC (s : State) (pc : Word) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := by
  cases r <;> rfl

@[simp] theorem getMem_setPC (s : State) (pc a : Word) :
    (s.setPC pc).getMem a = s.getMem a := rfl

@[simp] theorem mem_setPC (s : State) (pc : Word) :
    (s.setPC pc).mem = s.mem := rfl

@[simp] theorem mem_setReg (s : State) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

@[simp] theorem getMem_setReg (s : State) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by
  cases r <;> rfl

@[simp] theorem getReg_setMem (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

@[simp] theorem getMem_setMem_eq (s : State) (a v : Word) :
    (s.setMem a v).getMem a = v := by
  simp [MachineState.getMem, MachineState.setMem]

theorem getMem_setMem_ne (s : State) (a a' v : Word) (hne : a' ≠ a) :
    (s.setMem a v).getMem a' = s.getMem a' := by
  simp [MachineState.getMem, MachineState.setMem, hne]

theorem getReg_setReg_self {s : State} {r : Reg} {v : Word} (hr : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by
  cases r with
  | x0 => exact absurd rfl hr
  | _ => simp [MachineState.getReg, MachineState.setReg]

theorem getReg_setReg_other (s : State) (r r' : Reg) (v : Word) (hne : r' ≠ r) :
    (s.setReg r v).getReg r' = s.getReg r' := by
  cases r <;> cases r' <;> simp_all [MachineState.getReg, MachineState.setReg]

/-! ## Opaque-State Step Lemmas -/

/-- Generic opaque-state step for any ALU instruction that updates `rd` and increments `pc` by 4. -/
private theorem step_alu_core {regions : MemoryRegions} {image : Image} {s : State}
    {instr : Instr} {rd : Reg} {val : Word} {idx : Nat}
    (hfetch : fetch image s = some (.base instr))
    (hpc : s.pc = pcOf idx)
    (hallow : instructionMemoryAllowed (some regions) image s (.base instr) = true)
    (hstep : ordinaryStep s (.base instr) = some ((s.setReg rd val).setPC (s.pc + 4#64))) :
    ∃ s' : State,
      RunsWithin regions image s s' (instructionCycles (.base instr)) ∧
      s'.pc = pcOf (idx + 1) ∧
      s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = val) ∧
      RegsEqExcept s s' [rd] := by
  let s' := (s.setReg rd val).setPC (s.pc + 4#64)
  refine ⟨s', RunsWithin.ofGuarded (GuardedRuns.ordinary hfetch hallow hstep), ?_, ?_, ?_, ?_⟩
  · simp [s', MachineState.setPC, hpc, pcOf_add_four]
  · simp [s']
  · intro hrd; simp [s', getReg_setReg_self hrd]
  · intro r hr
    have hne : r ≠ rd := by simpa using hr
    simp [s', getReg_setReg_other s rd r val hne]

theorem step_addi {regions image s} {rd rs1 : Reg} {imm : BitVec 12} {idx : Nat}
    (hf : fetch image s = some (.base (.ADDI rd rs1 imm))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 + signExtend12 imm) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_ori {regions image s} {rd rs1 : Reg} {imm : BitVec 12} {idx : Nat}
    (hf : fetch image s = some (.base (.ORI rd rs1 imm))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 ||| signExtend12 imm) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_xori {regions image s} {rd rs1 : Reg} {imm : BitVec 12} {idx : Nat}
    (hf : fetch image s = some (.base (.XORI rd rs1 imm))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 ^^^ signExtend12 imm) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_sltiu {regions image s} {rd rs1 : Reg} {imm : BitVec 12} {idx : Nat}
    (hf : fetch image s = some (.base (.SLTIU rd rs1 imm))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = if BitVec.ult (s.getReg rs1) (signExtend12 imm) then 1#64 else 0#64) ∧
      RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_sll {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.SLL rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 <<< ((s.getReg rs2).toNat % 64)) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_srl {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.SRL rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 >>> ((s.getReg rs2).toNat % 64)) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_add {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.ADD rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 + s.getReg rs2) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_sub {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.SUB rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 - s.getReg rs2) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_or {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.OR rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 ||| s.getReg rs2) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_slli {regions image s} {rd rs1 : Reg} {sh : BitVec 6} {idx : Nat}
    (hf : fetch image s = some (.base (.SLLI rd rs1 sh))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 <<< sh.toNat) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_srli {regions image s} {rd rs1 : Reg} {sh : BitVec 6} {idx : Nat}
    (hf : fetch image s = some (.base (.SRLI rd rs1 sh))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 >>> sh.toNat) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_srai {regions image s} {rd rs1 : Reg} {sh : BitVec 6} {idx : Nat}
    (hf : fetch image s = some (.base (.SRAI rd rs1 sh))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = BitVec.sshiftRight (s.getReg rs1) sh.toNat) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_slt {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.SLT rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = if BitVec.slt (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64) ∧
      RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_sltu {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.SLTU rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64) ∧
      RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_xor {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.XOR rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 ^^^ s.getReg rs2) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_mul {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.MUL rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 2 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getReg rs1 * s.getReg rs2) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_mulh {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.MULH rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 2 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = rv64_mulh (s.getReg rs1) (s.getReg rs2)) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_mulhu {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.MULHU rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 2 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = rv64_mulhu (s.getReg rs1) (s.getReg rs2)) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_div {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.DIV rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 4 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = rv64_div (s.getReg rs1) (s.getReg rs2)) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_divu {regions image s} {rd rs1 rs2 : Reg} {idx : Nat}
    (hf : fetch image s = some (.base (.DIVU rd rs1 rs2))) (hpc : s.pc = pcOf idx) :
    ∃ s', RunsWithin regions image s s' 4 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = rv64_divu (s.getReg rs1) (s.getReg rs2)) ∧ RegsEqExcept s s' [rd] :=
  step_alu_core hf hpc rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem step_ld {regions : MemoryRegions} {image : Image} {s : State}
    {rd rs1 : Reg} {off : BitVec 12} {idx : Nat}
    (hf : fetch image s = some (.base (.LD rd rs1 off)))
    (hpc : s.pc = pcOf idx)
    (hvalid : accessValid (s.getReg rs1 + signExtend12 off) 8 = true)
    (hperm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = s.getMem (s.getReg rs1 + signExtend12 off)) ∧
      RegsEqExcept s s' [rd] := by
  have hallow : instructionMemoryAllowed (some regions) image s (.base (.LD rd rs1 off)) = true := by
    simp only [instructionMemoryAllowed, memAccess]; exact hperm
  have hstep : ordinaryStep s (.base (.LD rd rs1 off)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4#64)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, hvalid, ↓reduceIte, execInstrBr]; rfl
  exact step_alu_core hf hpc hallow hstep

theorem step_sd {regions : MemoryRegions} {image : Image} {s : State}
    {rs1 rs2 : Reg} {off : BitVec 12} {idx : Nat}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hpc : s.pc = pcOf idx)
    (hvalid : accessValid (s.getReg rs1 + signExtend12 off) 8 = true)
    (hperm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getMem (s.getReg rs1 + signExtend12 off) = s.getReg rs2 ∧
      (∀ a, a ≠ s.getReg rs1 + signExtend12 off → s'.getMem a = s.getMem a) ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hallow : instructionMemoryAllowed (some regions) image s (.base (.SD rs1 rs2 off)) = true := by
    simp only [instructionMemoryAllowed, memAccess]; exact hperm
  let addr := s.getReg rs1 + signExtend12 off
  let s' := (s.setMem addr (s.getReg rs2)).setPC (s.pc + 4#64)
  have hstep : ordinaryStep s (.base (.SD rs1 rs2 off)) = some s' := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, hvalid, ↓reduceIte, execInstrBr, s', addr]; rfl
  refine ⟨s', RunsWithin.ofGuarded (GuardedRuns.ordinary hf hallow hstep), ?_, ?_, ?_, ?_⟩
  · simp [s', MachineState.setPC, hpc, pcOf_add_four]
  · simp [s', addr]
  · intro a hne; simp [s', getMem_setMem_ne s addr a (s.getReg rs2) hne]
  · intro r; simp [s']

/-! ## Branch and Jump Step Lemmas -/

private theorem step_branch_core {regions : MemoryRegions} {image : Image} {s : State}
    {instr : Instr} {nextPC : Word}
    (hf : fetch image s = some (.base instr))
    (hallow : instructionMemoryAllowed (some regions) image s (.base instr) = true)
    (hcyc : instructionCycles (.base instr) = 1)
    (hstep : ordinaryStep s (.base instr) = some (s.setPC nextPC)) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = nextPC ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨s.setPC nextPC, ?_, rfl, rfl, fun r => getReg_setPC s nextPC r⟩
  have hrun := GuardedRuns.ordinary hf hallow hstep
  rw [hcyc] at hrun
  exact RunsWithin.ofGuarded hrun

theorem step_beq_true {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx target : Nat}
    (hf : fetch image s = some (.base (.BEQ rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (heq : s.getReg rs1 = s.getReg rs2) (htgt : pcOf idx + signExtend13 off = pcOf target) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf target ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, heq, hpc, htgt])

theorem step_beq_false {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx : Nat}
    (hf : fetch image s = some (.base (.BEQ rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (hne : s.getReg rs1 ≠ s.getReg rs2) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hne, hpc, pcOf_add_four])

theorem step_bne_true {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx target : Nat}
    (hf : fetch image s = some (.base (.BNE rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (hne : s.getReg rs1 ≠ s.getReg rs2) (htgt : pcOf idx + signExtend13 off = pcOf target) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf target ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hne, hpc, htgt])

theorem step_bne_false {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx : Nat}
    (hf : fetch image s = some (.base (.BNE rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (heq : s.getReg rs1 = s.getReg rs2) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, heq, hpc, pcOf_add_four])

theorem step_blt_true {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx target : Nat}
    (hf : fetch image s = some (.base (.BLT rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (hlt : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true) (htgt : pcOf idx + signExtend13 off = pcOf target) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf target ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hlt, hpc, htgt])

theorem step_blt_false {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx : Nat}
    (hf : fetch image s = some (.base (.BLT rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (hge : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hge, hpc, pcOf_add_four])

theorem step_bge_true {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx target : Nat}
    (hf : fetch image s = some (.base (.BGE rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (hge : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false) (htgt : pcOf idx + signExtend13 off = pcOf target) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf target ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hge, hpc, htgt])

theorem step_bge_false {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx : Nat}
    (hf : fetch image s = some (.base (.BGE rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (hlt : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hlt, hpc, pcOf_add_four])

theorem step_bltu_true {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx target : Nat}
    (hf : fetch image s = some (.base (.BLTU rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (hlt : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true) (htgt : pcOf idx + signExtend13 off = pcOf target) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf target ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hlt, hpc, htgt])

theorem step_bltu_false {regions image s} {rs1 rs2 : Reg} {off : BitVec 13} {idx : Nat}
    (hf : fetch image s = some (.base (.BLTU rs1 rs2 off))) (hpc : s.pc = pcOf idx)
    (hge : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf (idx + 1) ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_branch_core hf rfl rfl (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hge, hpc, pcOf_add_four])

theorem step_jal {regions image s} {rd : Reg} {off : BitVec 21} {idx target : Nat}
    (hf : fetch image s = some (.base (.JAL rd off))) (hpc : s.pc = pcOf idx)
    (htgt : pcOf idx + signExtend21 off = pcOf target) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf target ∧ s'.mem = s.mem ∧
      (rd ≠ .x0 → s'.getReg rd = pcOf (idx + 1)) ∧ RegsEqExcept s s' [rd] := by
  let s' := (s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)
  have hstep : ordinaryStep s (.base (.JAL rd off)) = some s' := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s']
  refine ⟨s', RunsWithin.ofGuarded (GuardedRuns.ordinary hf rfl hstep), ?_, ?_, ?_, ?_⟩
  · simp [s', MachineState.setPC, hpc, htgt]
  · simp [s']
  · intro hrd; simp [s', getReg_setReg_self hrd, hpc, pcOf_add_four]
  · intro r hr; have hne : r ≠ rd := by simpa using hr
    simp [s', getReg_setReg_other s rd r _ hne]

theorem step_jalr_reg {regions image s} {rs1 : Reg} {idx retIdx : Nat}
    (hf : fetch image s = some (.base (.JALR .x0 rs1 0#12))) (hpc : s.pc = pcOf idx)
    (hra : s.getReg rs1 = pcOf retIdx) (hret : 0x1000 + 4 * retIdx < 2 ^ 64) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf retIdx ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  let s' := (s.setReg .x0 (s.pc + 4#64)).setPC ((s.getReg rs1 + signExtend12 0#12) &&& ~~~1#64)
  have hstep : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) = some s' := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s']
  refine ⟨s', RunsWithin.ofGuarded (GuardedRuns.ordinary hf rfl hstep), ?_, ?_, ?_⟩
  · simp only [s', MachineState.setPC, hra]
    exact pcOf_and_not_one retIdx hret
  · simp [s']
  · intro r; simp [s', MachineState.setReg]

theorem step_jalr_ret {regions image s} {idx retIdx : Nat}
    (hf : fetch image s = some (.base (.JALR .x0 .x1 0#12))) (hpc : s.pc = pcOf idx)
    (hra : s.getReg .x1 = pcOf retIdx) (hret : 0x1000 + 4 * retIdx < 2 ^ 64) :
    ∃ s', RunsWithin regions image s s' 1 ∧ s'.pc = pcOf retIdx ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_jalr_reg hf hpc hra hret

/-! ## Scratch Layout and 256-Bit Memory Helpers -/

/-- Valid scratch memory layout starting at `s0` with at least 1600 bytes aligned to 8 bytes. -/
def ValidScratch (regions : MemoryRegions) (s0 : Nat) : Prop :=
  regions.scratch.1 = s0 ∧ Prog.SCRATCH_BYTES ≤ regions.scratch.2 ∧
  s0 % 8 = 0 ∧ s0 + Prog.SCRATCH_BYTES < 2 ^ 63

theorem scratch_access_ok {regions : MemoryRegions} {image : Image} {s0 off : Nat}
    (hlay : ValidScratch regions s0) (halign : off % 8 = 0) (hoff : off + 8 ≤ Prog.SCRATCH_BYTES) :
    accessValid (BitVec.ofNat 64 (s0 + off)) 8 = true ∧
    ∀ store : Bool, regions.permits image (BitVec.ofNat 64 (s0 + off)).toNat 8 store = true := by
  rcases hlay with ⟨hbase, hsz, hal, hlt⟩
  have hsum : s0 + off < 2 ^ 64 := by unfold Prog.SCRATCH_BYTES at *; omega
  have htoNat : (BitVec.ofNat 64 (s0 + off)).toNat = s0 + off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsum
  constructor
  · simp only [accessValid, rangeValid, MEMORY_BYTES, htoNat, Bool.and_eq_true, decide_eq_true_eq]
    unfold Prog.SCRATCH_BYTES at *; omega
  · intro store
    simp only [MemoryRegions.permits, regionContains, hbase, htoNat, Bool.or_eq_true, decide_eq_true_eq]
    left; right; unfold Prog.SCRATCH_BYTES at *; omega

/-- Read a 256-bit unsigned integer from 4 consecutive little-endian 64-bit limbs at `addr`. -/
def read256Nat (s : State) (addr : Nat) : Nat :=
  (s.getMem (BitVec.ofNat 64 addr)).toNat +
  2 ^ 64 * (s.getMem (BitVec.ofNat 64 (addr + 8))).toNat +
  2 ^ 128 * (s.getMem (BitVec.ofNat 64 (addr + 16))).toNat +
  2 ^ 192 * (s.getMem (BitVec.ofNat 64 (addr + 24))).toNat

def read256Bv (s : State) (addr : Nat) : BitVec 256 :=
  BitVec.ofNat 256 (read256Nat s addr)

def read256Int (s : State) (addr : Nat) : Int :=
  (read256Bv s addr).toInt

theorem read256Nat_lt (s : State) (addr : Nat) : read256Nat s addr < 2 ^ 256 := by
  unfold read256Nat
  have h0 := (s.getMem (BitVec.ofNat 64 addr)).isLt
  have h1 := (s.getMem (BitVec.ofNat 64 (addr + 8))).isLt
  have h2 := (s.getMem (BitVec.ofNat 64 (addr + 16))).isLt
  have h3 := (s.getMem (BitVec.ofNat 64 (addr + 24))).isLt
  omega

theorem read256Bv_toNat (s : State) (addr : Nat) : (read256Bv s addr).toNat = read256Nat s addr := by
  unfold read256Bv
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (read256Nat_lt s addr)

theorem read256Nat_congr {s1 s2 : State} {addr : Nat}
    (h0 : s2.getMem (BitVec.ofNat 64 addr) = s1.getMem (BitVec.ofNat 64 addr))
    (h1 : s2.getMem (BitVec.ofNat 64 (addr + 8)) = s1.getMem (BitVec.ofNat 64 (addr + 8)))
    (h2 : s2.getMem (BitVec.ofNat 64 (addr + 16)) = s1.getMem (BitVec.ofNat 64 (addr + 16)))
    (h3 : s2.getMem (BitVec.ofNat 64 (addr + 24)) = s1.getMem (BitVec.ofNat 64 (addr + 24))) :
    read256Nat s2 addr = read256Nat s1 addr := by
  simp [read256Nat, h0, h1, h2, h3]

theorem read256Nat_of_memEqOutside {s1 s2 : State} {lo hi addr : Nat}
    (h : MemEqOutside s1 s2 lo hi) (hlt : addr + 32 < 2 ^ 64)
    (hdisj : addr + 24 < lo ∨ hi ≤ addr) :
    read256Nat s2 addr = read256Nat s1 addr := by
  have ht : ∀ d, d ≤ 24 → (BitVec.ofNat 64 (addr + d)).toNat = addr + d := fun d hd => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply read256Nat_congr
  · exact h _ (by rw [show (BitVec.ofNat 64 addr).toNat = addr by simpa using ht 0 (by omega)]; omega)
  · exact h _ (by rw [ht 8 (by omega)]; omega)
  · exact h _ (by rw [ht 16 (by omega)]; omega)
  · exact h _ (by rw [ht 24 (by omega)]; omega)

/-- BitVec 256 signed conversion when `|x| < 2^255`. -/
theorem read256Int_eq_of_ofInt {s : State} {addr : Nat} {x : Int}
    (hbv : read256Bv s addr = BitVec.ofInt 256 x)
    (hlo : -(2 ^ 255) ≤ x) (hhi : x < 2 ^ 255) :
    read256Int s addr = x := by
  unfold read256Int
  rw [hbv, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Sign-extended 64-bit word stored as 4 limbs `(w, w>>s63, w>>s63, w>>s63)` represents `w.toInt` in `int256`! -/
theorem read256Bv_signExtend64 {s : State} {addr : Nat} {w : Word}
    (h0 : s.getMem (BitVec.ofNat 64 addr) = w)
    (h1 : s.getMem (BitVec.ofNat 64 (addr + 8)) = BitVec.sshiftRight w 63)
    (h2 : s.getMem (BitVec.ofNat 64 (addr + 16)) = BitVec.sshiftRight w 63)
    (h3 : s.getMem (BitVec.ofNat 64 (addr + 24)) = BitVec.sshiftRight w 63) :
    read256Bv s addr = BitVec.ofInt 256 w.toInt := by
  apply BitVec.eq_of_toNat_eq
  rw [read256Bv_toNat, read256Nat, h0, h1, h2, h3]
  have hlt := w.isLt
  have hmsb : w.msb = decide (2 ^ 63 ≤ w.toNat) := by simpa using BitVec.msb_eq_decide (x := w)
  have hshift : (BitVec.sshiftRight w 63).toNat = if w.toNat < 2 ^ 63 then 0 else 2 ^ 64 - 1 := by
    rw [BitVec.toNat_sshiftRight, hmsb]
    by_cases h : w.toNat < 2 ^ 63
    · have hge : ¬(2 ^ 63 ≤ w.toNat) := by omega
      simp only [h, hge, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow]
      omega
    · have hge : 2 ^ 63 ≤ w.toNat := by omega
      simp only [h, hge, decide_true, ↓reduceIte, Nat.shiftRight_eq_div_pow]
      omega
  rw [hshift, BitVec.toNat_ofInt]
  by_cases h : w.toNat < 2 ^ 63
  · have hwint : w.toInt = (w.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
    rw [hwint]; simp only [h, ↓reduceIte]; omega
  · have hwint : w.toInt = (w.toNat : Int) - 2 ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
    rw [hwint]; simp only [h, ↓reduceIte]
    have hmod : (((w.toNat : Int) - 2 ^ 64) % (2 ^ 256 : Int)) = (w.toNat : Int) + (2 ^ 256 - 2 ^ 64) := by omega
    omega

end HermiteSVP.Dim4
