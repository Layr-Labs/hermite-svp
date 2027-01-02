import Submission.Compressor.Common.MemLib

/-!
# Specialized Fast Existential 1-Step Lemmas (All 38 Core RV64IM Ops)

Re-exports `Compressor.Common.MemLib` (`rdW`, `getU`, `getS`, `MemOnlyIn`, `MemExcept`,
`BufOk`, `GuardedRuns`, `GuardedRunsLe`, loops, and RV64M/shift arithmetic helpers) and
provides zero-`simp` existential 1-step lemmas for every core RV64IM instruction.
-/

namespace Compressor.Common

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

-- =====================================================================
-- Section 5: Specialized Fast 1-Step Lemmas (All 38 Core RV64IM Ops)
-- =====================================================================

-- 5a. RV64I Register-Immediate ALU & Upper Immediate (1 cycle each)

theorem step_addi_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hfetch : fetch image s = some (.base (.ADDI rd rs1 imm)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 + signExtend12 imm ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_li12_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd : Reg} {imm : BitVec 12}
    (hfetch : fetch image s = some (.base (.ADDI rd .x0 imm)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = signExtend12 imm ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  obtain ⟨s', hr, hpc', hm, hreg, hoth⟩ := step_addi_ex hfetch hpc hrd
  rw [getReg_x0, BitVec.zero_add] at hreg
  exact ⟨s', hr, hpc', hm, hreg, hoth⟩

theorem step_mv_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs : Reg}
    (hfetch : fetch image s = some (.base (.ADDI rd rs (0 : BitVec 12))))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  obtain ⟨s', hr, hpc', hm, hreg, hoth⟩ := step_addi_ex hfetch hpc hrd
  rw [sext12_zero, BitVec.add_zero] at hreg
  exact ⟨s', hr, hpc', hm, hreg, hoth⟩

theorem step_addi_nat_ex {regions : MemoryRegions} {image : Image} {s : State} {idx a off : Nat}
    {rd rs1 : Reg}
    (hfetch : fetch image s = some (.base (.ADDI rd rs1 (BitVec.ofNat 12 off))))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0)
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hoff : off < 2048) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a + off) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  obtain ⟨s', hr, hpc', hm, hreg, hoth⟩ := step_addi_ex hfetch hpc hrd
  rw [hrs1, bv64_add_sext12_nat hoff] at hreg
  exact ⟨s', hr, hpc', hm, hreg, hoth⟩

theorem step_andi_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hfetch : fetch image s = some (.base (.ANDI rd rs1 imm)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 &&& signExtend12 imm) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 &&& signExtend12 imm)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_ori_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hfetch : fetch image s = some (.base (.ORI rd rs1 imm)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 ||| signExtend12 imm) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 ||| signExtend12 imm)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_xori_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hfetch : fetch image s = some (.base (.XORI rd rs1 imm)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 ^^^ signExtend12 imm) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 ^^^ signExtend12 imm)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_slti_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hfetch : fetch image s = some (.base (.SLTI rd rs1 imm)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (if BitVec.slt (s.getReg rs1) (signExtend12 imm) then 1#64 else 0#64) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (if BitVec.slt (s.getReg rs1) (signExtend12 imm) then 1 else 0)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd]; rfl,
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_sltiu_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hfetch : fetch image s = some (.base (.SLTIU rd rs1 imm)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (if BitVec.ult (s.getReg rs1) (signExtend12 imm) then 1#64 else 0#64) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (if BitVec.ult (s.getReg rs1) (signExtend12 imm) then 1 else 0)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd]; rfl,
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_slli_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {shamt : BitVec 6}
    (hfetch : fetch image s = some (.base (.SLLI rd rs1 shamt)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 <<< shamt.toNat) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 <<< shamt.toNat)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_srli_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {shamt : BitVec 6}
    (hfetch : fetch image s = some (.base (.SRLI rd rs1 shamt)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 >>> shamt.toNat) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 >>> shamt.toNat)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_srai_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {shamt : BitVec 6}
    (hfetch : fetch image s = some (.base (.SRAI rd rs1 shamt)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.sshiftRight (s.getReg rs1) shamt.toNat ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (BitVec.sshiftRight (s.getReg rs1) shamt.toNat)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_lui_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd : Reg} {imm : BitVec 20}
    (hfetch : fetch image s = some (.base (.LUI rd imm)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = ((imm.zeroExtend 32 <<< 12).signExtend 64) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd ((imm.zeroExtend 32 <<< 12).signExtend 64)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

-- 5b. RV64I Register-Register ALU (1 cycle each)

theorem step_add_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.ADD rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 + s.getReg rs2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_sub_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.SUB rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 - s.getReg rs2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 - s.getReg rs2)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_sll_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.SLL rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 <<< ((s.getReg rs2).toNat % 64)) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 <<< ((s.getReg rs2).toNat % 64))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_srl_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.SRL rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 >>> ((s.getReg rs2).toNat % 64)) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 >>> ((s.getReg rs2).toNat % 64))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_sra_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.SRA rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.sshiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (BitVec.sshiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_and_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.AND rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 &&& s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 &&& s.getReg rs2)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_or_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.OR rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 ||| s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_xor_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.XOR rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (s.getReg rs1 ^^^ s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 ^^^ s.getReg rs2)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_slt_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.SLT rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then 1 else 0)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd]; rfl,
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_sltu_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.SLTU rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = (if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1 else 0)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd]; rfl,
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

-- 5c. RV64M Multiply (2 cycles each)

theorem step_mul_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.MUL rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 2 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 * s.getReg rs2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (s.getReg rs1 * s.getReg rs2)).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_mulh_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.MULH rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 2 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rv64_mulh (s.getReg rs1) (s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (rv64_mulh (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_mulhu_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.MULHU rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 2 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rv64_mulhu (s.getReg rs1) (s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (rv64_mulhu (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_mulhsu_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.MULHSU rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 2 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rv64_mulhsu (s.getReg rs1) (s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (rv64_mulhsu (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

-- 5d. RV64M Division & Remainder (4 cycles each)

theorem step_div_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.DIV rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 4 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rv64_div (s.getReg rs1) (s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (rv64_div (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_divu_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.DIVU rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 4 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rv64_divu (s.getReg rs1) (s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (rv64_divu (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_rem_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.REM rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 4 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rv64_rem (s.getReg rs1) (s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (rv64_rem (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_remu_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hfetch : fetch image s = some (.base (.REMU rd rs1 rs2)))
    (hpc : s.pc = pcAt idx) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 4 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rv64_remu (s.getReg rs1) (s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨(s.setReg rd (rv64_remu (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4),
    GuardedRuns.ordinary hfetch rfl rfl,
    by rw [pc_setPC, hpc, pcAt_succ],
    by rw [mem_setPC, mem_setReg],
    by rw [getReg_setPC, getReg_setReg_eq_ne hrd],
    fun r hr => by rw [getReg_setPC, getReg_setReg_other hr]⟩

-- 5e. Doubleword Memory Access (`LD`, `SD`, 1 cycle each)

theorem step_ld_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {off : BitVec 12} {addr : Nat}
    (hfetch : fetch image s = some (.base (.LD rd rs1 off)))
    (hpc : s.pc = pcAt idx)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 false = true)
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rdW s addr ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := bv64_toNat_eq h64
  have hrun : GuardedRuns regions image s (execInstrBr s (.LD rd rs1 off)) 1 1 := by
    apply GuardedRuns.ordinary hfetch
    · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true
      rw [haddr, hnat]; exact hperm
    · change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
      rw [haddr, access_word8 hmem halign]; rfl
  refine ⟨execInstrBr s (.LD rd rs1 off), hrun, ?_, ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hpc, pcAt_succ]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq_ne hrd, haddr]
  · intro r hr; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_other hr]

theorem step_sd_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (hfetch : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hpc : s.pc = pcAt idx)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 true = true) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧
      rdW s' addr = s.getReg rs2 ∧
      (∀ a, a < 2 ^ 64 → a ≠ addr → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := bv64_toNat_eq h64
  have hrun : GuardedRuns regions image s (execInstrBr s (.SD rs1 rs2 off)) 1 1 := by
    apply GuardedRuns.ordinary hfetch
    · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true
      rw [haddr, hnat]; exact hperm
    · change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
      rw [haddr, access_word8 hmem halign]; rfl
  refine ⟨execInstrBr s (.SD rs1 rs2 off), hrun, ?_, rdW_exec_sd_eq haddr, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hpc, pcAt_succ]
  · intro a ha hne; exact rdW_exec_sd_ne haddr h64 ha hne
  · intro r; dsimp only [execInstrBr]; rfl

theorem step_ld_buf_ex {regions : MemoryRegions} {image : Image} {s : State} {idx ptr L i : Nat}
    {rd rs1 : Reg} {off : BitVec 12}
    (hfetch : fetch image s = some (.base (.LD rd rs1 off)))
    (hpc : s.pc = pcAt idx)
    (hbuf : BufOk regions image ptr L false) (hi : i < L)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 (ptr + 8 * i))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧
      s'.getReg rd = rdW s (ptr + 8 * i) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  let hw := hbuf.word hi
  step_ld_ex hfetch hpc haddr hw.1 hw.2.1 hw.2.2 hrd

theorem step_sd_buf_ex {regions : MemoryRegions} {image : Image} {s : State} {idx ptr L i : Nat}
    {rs1 rs2 : Reg} {off : BitVec 12}
    (hfetch : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hpc : s.pc = pcAt idx)
    (hbuf : BufOk regions image ptr L true) (hi : i < L)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 (ptr + 8 * i)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧
      rdW s' (ptr + 8 * i) = s.getReg rs2 ∧
      (∀ a, a < 2 ^ 64 → a ≠ ptr + 8 * i → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  let hw := hbuf.word hi
  step_sd_ex hfetch hpc haddr hw.1 hw.2.1 hw.2.2

-- 5f. Conditional Branches (`BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`, 1 cycle each)

theorem step_beq_taken_ex {regions : MemoryRegions} {image : Image} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BEQ rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : s.getReg rs1 = s.getReg rs2)
    (ht : pcAt idx + signExtend13 off = pcAt target) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt target ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BEQ rs1 rs2 off) = s.setPC (pcAt target) := by
    dsimp only [execInstrBr]
    simp only [hcond, beq_self_eq_true, ↓reduceIte, hpc, ht]
  refine ⟨s.setPC (pcAt target), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_beq_nt_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BEQ rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : s.getReg rs1 ≠ s.getReg rs2) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BEQ rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    dsimp only [execInstrBr]
    simp only [beq_false_of_ne hcond, Bool.false_eq_true, ↓reduceIte, hpc, pcAt_succ]
  refine ⟨s.setPC (pcAt (idx + 1)), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_bne_taken_ex {regions : MemoryRegions} {image : Image} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BNE rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : s.getReg rs1 ≠ s.getReg rs2)
    (ht : pcAt idx + signExtend13 off = pcAt target) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt target ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BNE rs1 rs2 off) = s.setPC (pcAt target) := by
    dsimp only [execInstrBr]
    simp only [bne_iff_ne.mpr hcond, ↓reduceIte, hpc, ht]
  refine ⟨s.setPC (pcAt target), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_bne_nt_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BNE rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : s.getReg rs1 = s.getReg rs2) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BNE rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    dsimp only [execInstrBr]
    simp only [hcond, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hpc, pcAt_succ]
  refine ⟨s.setPC (pcAt (idx + 1)), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_blt_taken_ex {regions : MemoryRegions} {image : Image} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BLT rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : (s.getReg rs1).toInt < (s.getReg rs2).toInt)
    (ht : pcAt idx + signExtend13 off = pcAt target) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt target ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BLT rs1 rs2 off) = s.setPC (pcAt target) := by
    dsimp only [execInstrBr]
    simp only [BitVec.slt_iff_toInt_lt.mpr hcond, ↓reduceIte, hpc, ht]
  refine ⟨s.setPC (pcAt target), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_blt_nt_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BLT rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : (s.getReg rs2).toInt ≤ (s.getReg rs1).toInt) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BLT rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    dsimp only [execInstrBr]
    have hnf : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false :=
      Bool.eq_false_iff.mpr fun h => absurd (BitVec.slt_iff_toInt_lt.mp h) (Int.not_lt.mpr hcond)
    simp only [hnf, Bool.false_eq_true, ↓reduceIte, hpc, pcAt_succ]
  refine ⟨s.setPC (pcAt (idx + 1)), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_bge_taken_ex {regions : MemoryRegions} {image : Image} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BGE rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : (s.getReg rs2).toInt ≤ (s.getReg rs1).toInt)
    (ht : pcAt idx + signExtend13 off = pcAt target) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt target ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BGE rs1 rs2 off) = s.setPC (pcAt target) := by
    dsimp only [execInstrBr]
    have hnf : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false :=
      Bool.eq_false_iff.mpr fun h => absurd (BitVec.slt_iff_toInt_lt.mp h) (Int.not_lt.mpr hcond)
    simp only [hnf, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, hpc, ht]
  refine ⟨s.setPC (pcAt target), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_bge_nt_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BGE rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : (s.getReg rs1).toInt < (s.getReg rs2).toInt) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BGE rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    dsimp only [execInstrBr]
    simp only [BitVec.slt_iff_toInt_lt.mpr hcond, not_true_eq_false, ↓reduceIte, hpc, pcAt_succ]
  refine ⟨s.setPC (pcAt (idx + 1)), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_bltu_taken_ex {regions : MemoryRegions} {image : Image} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BLTU rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : (s.getReg rs1).toNat < (s.getReg rs2).toNat)
    (ht : pcAt idx + signExtend13 off = pcAt target) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt target ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BLTU rs1 rs2 off) = s.setPC (pcAt target) := by
    dsimp only [execInstrBr]
    simp only [BitVec.ult_iff_toNat_lt.mpr hcond, ↓reduceIte, hpc, ht]
  refine ⟨s.setPC (pcAt target), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_bltu_nt_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BLTU rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : (s.getReg rs2).toNat ≤ (s.getReg rs1).toNat) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BLTU rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    dsimp only [execInstrBr]
    have hnf : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false :=
      Bool.eq_false_iff.mpr fun h => absurd (BitVec.ult_iff_toNat_lt.mp h) (Nat.not_lt.mpr hcond)
    simp only [hnf, Bool.false_eq_true, ↓reduceIte, hpc, pcAt_succ]
  refine ⟨s.setPC (pcAt (idx + 1)), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_bgeu_taken_ex {regions : MemoryRegions} {image : Image} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BGEU rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : (s.getReg rs2).toNat ≤ (s.getReg rs1).toNat)
    (ht : pcAt idx + signExtend13 off = pcAt target) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt target ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BGEU rs1 rs2 off) = s.setPC (pcAt target) := by
    dsimp only [execInstrBr]
    have hnf : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false :=
      Bool.eq_false_iff.mpr fun h => absurd (BitVec.ult_iff_toNat_lt.mp h) (Nat.not_lt.mpr hcond)
    simp only [hnf, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, hpc, ht]
  refine ⟨s.setPC (pcAt target), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

theorem step_bgeu_nt_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hfetch : fetch image s = some (.base (.BGEU rs1 rs2 off)))
    (hpc : s.pc = pcAt idx) (hcond : (s.getReg rs1).toNat < (s.getReg rs2).toNat) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  have heq : execInstrBr s (.BGEU rs1 rs2 off) = s.setPC (pcAt (idx + 1)) := by
    dsimp only [execInstrBr]
    simp only [BitVec.ult_iff_toNat_lt.mpr hcond, not_true_eq_false, ↓reduceIte, hpc, pcAt_succ]
  refine ⟨s.setPC (pcAt (idx + 1)), heq ▸ GuardedRuns.ordinary hfetch rfl rfl, rfl, rfl, fun _ => rfl⟩

-- 5g. Jumps (`JAL`, `JALR`, `ret`, 1 cycle each)

theorem step_j_ex {regions : MemoryRegions} {image : Image} {s : State} {idx target : Nat}
    {off : BitVec 21}
    (hfetch : fetch image s = some (.base (.JAL .x0 off)))
    (hpc : s.pc = pcAt idx)
    (ht : pcAt idx + signExtend21 off = pcAt target) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt target ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨execInstrBr s (.JAL .x0 off),
    GuardedRuns.ordinary hfetch rfl rfl,
    by dsimp only [execInstrBr]; rw [pc_setPC, hpc, ht],
    by dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg],
    fun r => by dsimp only [execInstrBr]; rw [getReg_setPC]; cases r <;> rfl⟩

theorem step_jal_ex {regions : MemoryRegions} {image : Image} {s : State} {idx target : Nat}
    {rd : Reg} {off : BitVec 21}
    (hfetch : fetch image s = some (.base (.JAL rd off)))
    (hpc : s.pc = pcAt idx)
    (ht : pcAt idx + signExtend21 off = pcAt target) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt target ∧ s'.mem = s.mem ∧
      s'.getReg rd = pcAt (idx + 1) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨execInstrBr s (.JAL rd off),
    GuardedRuns.ordinary hfetch rfl rfl,
    by dsimp only [execInstrBr]; rw [pc_setPC, hpc, ht],
    by dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg],
    by dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq_ne hrd, hpc, pcAt_succ],
    fun r hr => by dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_jalr_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rd rs1 : Reg} {off : BitVec 12} {targetPc : BitVec 64}
    (hfetch : fetch image s = some (.base (.JALR rd rs1 off)))
    (hpc : s.pc = pcAt idx)
    (ht : (s.getReg rs1 + signExtend12 off) &&& ~~~1#64 = targetPc) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = targetPc ∧ s'.mem = s.mem ∧
      s'.getReg rd = pcAt (idx + 1) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  ⟨execInstrBr s (.JALR rd rs1 off),
    GuardedRuns.ordinary hfetch rfl rfl,
    by dsimp only [execInstrBr]; rw [pc_setPC, ht],
    by dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg],
    by dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq_ne hrd, hpc, pcAt_succ],
    fun r hr => by dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_other hr]⟩

theorem step_jalr_x0_ex {regions : MemoryRegions} {image : Image} {s : State} {idx : Nat}
    {rs1 : Reg} {off : BitVec 12} {targetPc : BitVec 64}
    (hfetch : fetch image s = some (.base (.JALR .x0 rs1 off)))
    (_hpc : s.pc = pcAt idx)
    (ht : (s.getReg rs1 + signExtend12 off) &&& ~~~1#64 = targetPc) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = targetPc ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨execInstrBr s (.JALR .x0 rs1 off),
    GuardedRuns.ordinary hfetch rfl rfl,
    by dsimp only [execInstrBr]; rw [pc_setPC, ht],
    by dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg],
    fun r => by dsimp only [execInstrBr]; rw [getReg_setPC]; cases r <;> rfl⟩

theorem step_ret_ex {regions : MemoryRegions} {image : Image} {s : State} {idx target : Nat}
    (hfetch : fetch image s = some (.base (.JALR .x0 .x1 (0 : BitVec 12))))
    (hpc : s.pc = pcAt idx)
    (hra : s.getReg .x1 = pcAt target)
    (ht : 0x1000 + 4 * target < 2 ^ 64) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt target ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) :=
  step_jalr_x0_ex hfetch hpc (by rw [hra, pc_ret_val ht])

end Compressor.Common
