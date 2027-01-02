import Submission.Layout

namespace HermiteSVP.Unrolled

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Machine-state projections -/

theorem getReg_eq (s : State) (r : Reg) (h : r ≠ .x0) : s.getReg r = s.regs r := by
  cases r <;> first | exact absurd rfl h | rfl

theorem regs_setReg (s : State) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).regs = fun r' => if r' == r then v else s.regs r' := by
  cases r <;> first | exact absurd rfl h | rfl

theorem getReg_setReg_same (s : State) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by
  rw [getReg_eq _ _ h, regs_setReg _ _ _ h]
  simp

theorem getReg_setReg_ne (s : State) (r r' : Reg) (v : Word) (h : r ≠ r') :
    (s.setReg r' v).getReg r = s.getReg r := by
  by_cases h0 : r' = .x0
  · subst h0; rfl
  · by_cases h1 : r = .x0
    · subst h1; rfl
    · rw [getReg_eq _ _ h1, getReg_eq _ _ h1, regs_setReg _ _ _ h0]
      simp [h]

@[simp] theorem getReg_setPC (s : State) (v : Word) (r : Reg) : (s.setPC v).getReg r = s.getReg r := rfl
@[simp] theorem getMem_setPC (s : State) (v a : Word) : (s.setPC v).getMem a = s.getMem a := rfl
@[simp] theorem pc_setPC (s : State) (v : Word) : (s.setPC v).pc = v := rfl
@[simp] theorem pc_setReg (s : State) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by
  cases r <;> rfl
@[simp] theorem getMem_setReg (s : State) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by
  cases r <;> rfl
@[simp] theorem getReg_setMem (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl
@[simp] theorem pc_setMem (s : State) (a v : Word) : (s.setMem a v).pc = s.pc := rfl
theorem getMem_setMem (s : State) (a v b : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

/-! ## One-instruction guarded runs -/

theorem step_addi {regions : MemoryRegions} {image : Image} {s : State} {rd rs : Reg} {imm : BitVec 12}
    (fetched : fetch image s = some (.base (.ADDI rd rs imm))) :
    GuardedRuns regions image s (execInstrBr s (.ADDI rd rs imm)) 1 1 :=
  GuardedRuns.ordinary fetched rfl rfl

theorem step_add {regions : MemoryRegions} {image : Image} {s : State} {rd a b : Reg}
    (fetched : fetch image s = some (.base (.ADD rd a b))) :
    GuardedRuns regions image s (execInstrBr s (.ADD rd a b)) 1 1 :=
  GuardedRuns.ordinary fetched rfl rfl

theorem step_mul {regions : MemoryRegions} {image : Image} {s : State} {rd a b : Reg}
    (fetched : fetch image s = some (.base (.MUL rd a b))) :
    GuardedRuns regions image s (execInstrBr s (.MUL rd a b)) 1 2 :=
  GuardedRuns.ordinary fetched rfl rfl

theorem step_slli {regions : MemoryRegions} {image : Image} {s : State} {rd rs : Reg} {sh : BitVec 6}
    (fetched : fetch image s = some (.base (.SLLI rd rs sh))) :
    GuardedRuns regions image s (execInstrBr s (.SLLI rd rs sh)) 1 1 :=
  GuardedRuns.ordinary fetched rfl rfl

theorem step_srli {regions : MemoryRegions} {image : Image} {s : State} {rd rs : Reg} {sh : BitVec 6}
    (fetched : fetch image s = some (.base (.SRLI rd rs sh))) :
    GuardedRuns regions image s (execInstrBr s (.SRLI rd rs sh)) 1 1 :=
  GuardedRuns.ordinary fetched rfl rfl

theorem step_srai {regions : MemoryRegions} {image : Image} {s : State} {rd rs : Reg} {sh : BitVec 6}
    (fetched : fetch image s = some (.base (.SRAI rd rs sh))) :
    GuardedRuns regions image s (execInstrBr s (.SRAI rd rs sh)) 1 1 :=
  GuardedRuns.ordinary fetched rfl rfl

theorem step_beq {regions : MemoryRegions} {image : Image} {s : State} {a b : Reg} {imm : BitVec 13}
    (fetched : fetch image s = some (.base (.BEQ a b imm))) :
    GuardedRuns regions image s (execInstrBr s (.BEQ a b imm)) 1 1 :=
  GuardedRuns.ordinary fetched rfl rfl

theorem step_bne {regions : MemoryRegions} {image : Image} {s : State} {a b : Reg} {imm : BitVec 13}
    (fetched : fetch image s = some (.base (.BNE a b imm))) :
    GuardedRuns regions image s (execInstrBr s (.BNE a b imm)) 1 1 :=
  GuardedRuns.ordinary fetched rfl rfl

theorem step_ld {regions : MemoryRegions} {image : Image} {s : State} {rd rs : Reg} {imm : BitVec 12}
    (fetched : fetch image s = some (.base (.LD rd rs imm)))
    (permitted : regions.permits image (s.getReg rs + signExtend12 imm).toNat 8 false = true)
    (valid : accessValid (s.getReg rs + signExtend12 imm) 8 = true) :
    GuardedRuns regions image s (execInstrBr s (.LD rd rs imm)) 1 1 := by
  apply GuardedRuns.ordinary fetched
  · exact permitted
  · change (if accessValid (s.getReg rs + signExtend12 imm) 8 then _ else none) = _
    rw [valid]; rfl

theorem step_sd {regions : MemoryRegions} {image : Image} {s : State} {rs1 rs2 : Reg} {imm : BitVec 12}
    (fetched : fetch image s = some (.base (.SD rs1 rs2 imm)))
    (permitted : regions.permits image (s.getReg rs1 + signExtend12 imm).toNat 8 true = true)
    (valid : accessValid (s.getReg rs1 + signExtend12 imm) 8 = true) :
    GuardedRuns regions image s (execInstrBr s (.SD rs1 rs2 imm)) 1 1 := by
  apply GuardedRuns.ordinary fetched
  · exact permitted
  · change (if accessValid (s.getReg rs1 + signExtend12 imm) 8 then _ else none) = _
    rw [valid]; rfl

end HermiteSVP.Unrolled
