import Submission.Math3D
import Submission.BitVec64
import Submission.Program
import Submission.Bridge

/-!
# Linear-Size RV64IM Symbolic Execution Combinators, `round_tz`, and `gauss2d`

Uses single-evaluation atomic step lemmas (`step_addi`, `step_add`, `step_sub`, `step_mul`,
`step_div`, `step_srli`, `step_srai`, `step_xor`, `step_jal`, `step_jalr`, `step_beq`,
`step_bne`, `step_blt`, `step_bge`, `step_ld`, `step_sd`) and reusable block macros
(`exec_dot3`, `exec_sub_mul3`, `exec_swap4`) so every state expression stays strictly linear
in size, compiles in seconds, and exports compact proof terms for Comparator.
-/

namespace HermiteSVP.Dim3

open Riscv RiscvZkvm.Rv64

/-! ## Basic PC / Register Simplification Lemmas -/

theorem pcAt_add_four (idx : Nat) (_h : idx < 182) :
    pcAt idx + 4 = pcAt (idx + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [pcAt]; omega

theorem jalr_pcAt (idx : Nat) (h : idx < 182) :
    (pcAt idx + signExtend12 0) &&& ~~~1#64 = pcAt idx := by
  interval_cases idx <;> decide

@[simp] theorem pc_setPC_eq (s : State) (p : Word) : (s.setPC p).pc = p := rfl

@[simp] theorem getReg_x0_eq (s : State) : s.getReg .x0 = 0#64 := rfl

@[simp] theorem setReg_x0_eq (s : State) (v : Word) : s.setReg .x0 v = s := rfl

@[simp] theorem getReg_setReg_ite (s : State) (r r' : Reg) (v : Word) :
    (s.setReg r v).getReg r' = if r' = r ∧ r ≠ .x0 then v else s.getReg r' := by
  by_cases h1 : r = .x0
  · subst h1; simp [MachineState.setReg, MachineState.getReg]
  · by_cases h2 : r' = r
    · subst h2
      rw [if_pos ⟨rfl, h1⟩]
      exact MachineState.getReg_setReg_eq h1
    · rw [if_neg (by tauto)]
      exact MachineState.getReg_setReg_ne s r r' v (Ne.symm h2)

theorem reg_write_spec {s : State} {rd : Reg} {v p : Word} (hrd : rd ≠ .x0) :
    let s' := (s.setReg rd v).setPC p
    s'.pc = p ∧ s'.getReg rd = v ∧
    (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
    (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [MachineState.getReg_setPC, getReg_setReg_ite, hrd]
  · intro r hne; simp [MachineState.getReg_setPC, getReg_setReg_ite, hne]
  · intro a; simp

/-! ## Atomic Single-Instruction Stepping Lemmas (Linear State Size) -/

theorem step_addi {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    {imm : BitVec 12} {v1 : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.ADDI rd rs1 imm)))
    (hv1 : s.getReg rs1 = v1) :
    GuardedRuns regions s ((s.setReg rd (v1 + signExtend12 imm)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4)) = _
  rw [hv1, hpc, pcAt_add_four idx hidx]

theorem step_mv {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {v1 : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.ADDI rd rs1 0)))
    (hv1 : s.getReg rs1 = v1) :
    GuardedRuns regions s ((s.setReg rd v1).setPC (pcAt (idx + 1))) 1 1 := by
  have h := step_addi (regions := regions) hidx hpc hexp hv1
  rwa [show signExtend12 0 = 0#64 by decide, BitVec.add_zero] at h

theorem step_add {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.ADD rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (v1 + v2)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_sub {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SUB rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (v1 - v2)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 - s.getReg rs2)).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_mul {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.MUL rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (v1 * v2)).setPC (pcAt (idx + 1))) 1 2 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 * s.getReg rs2)).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_div {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.DIV rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (rv64_div v1 v2)).setPC (pcAt (idx + 1))) 1 4 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (rv64_div (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_srli {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    {sh : BitVec 6} {v1 : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SRLI rd rs1 sh)))
    (hv1 : s.getReg rs1 = v1) :
    GuardedRuns regions s ((s.setReg rd (v1 >>> sh.toNat)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 >>> sh.toNat)).setPC (s.pc + 4)) = _
  rw [hv1, hpc, pcAt_add_four idx hidx]

theorem step_srai {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    {sh : BitVec 6} {v1 : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SRAI rd rs1 sh)))
    (hv1 : s.getReg rs1 = v1) :
    GuardedRuns regions s ((s.setReg rd (BitVec.sshiftRight v1 sh.toNat)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (BitVec.sshiftRight (s.getReg rs1) sh.toNat)).setPC (s.pc + 4)) = _
  rw [hv1, hpc, pcAt_add_four idx hidx]

theorem step_xor {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.XOR rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (v1 ^^^ v2)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 ^^^ s.getReg rs2)).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_jal {regions : MemoryRegions} {s : State} {idx : Nat} {rd : Reg}
    {off : BitVec 21} {target : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.JAL rd off)))
    (htgt : pcAt idx + signExtend21 off = target) :
    GuardedRuns regions s ((s.setReg rd (pcAt (idx + 1))).setPC target) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.pc + 4)).setPC (s.pc + signExtend21 off)) = _
  rw [hpc, pcAt_add_four idx hidx, htgt]

theorem step_j {regions : MemoryRegions} {s : State} {idx : Nat}
    {off : BitVec 21} {target : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.JAL .x0 off)))
    (htgt : pcAt idx + signExtend21 off = target) :
    GuardedRuns regions s (s.setPC target) 1 1 :=
  step_jal hidx hpc hexp htgt

theorem step_jalr_ret {regions : MemoryRegions} {s : State} {idx retIdx : Nat} {rs1 : Reg}
    (hidx : idx < 182) (hret : retIdx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.JALR .x0 rs1 0)))
    (hra : s.getReg rs1 = pcAt retIdx) :
    GuardedRuns regions s (s.setPC (pcAt retIdx)) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg .x0 (s.pc + 4)).setPC ((s.getReg rs1 + signExtend12 0) &&& ~~~1#64)) = _
  rw [setReg_x0_eq, hra, jalr_pcAt retIdx hret]

theorem step_beq_true {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13} {target : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BEQ rs1 rs2 off)))
    (hcond : (s.getReg rs1 == s.getReg rs2) = true)
    (htgt : pcAt idx + signExtend13 off = target) :
    GuardedRuns regions s (s.setPC target) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if (s.getReg rs1 == s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_pos rfl, hpc, htgt]

theorem step_beq_false {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BEQ rs1 rs2 off)))
    (hcond : (s.getReg rs1 == s.getReg rs2) = false) :
    GuardedRuns regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if (s.getReg rs1 == s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_neg (by decide), hpc, pcAt_add_four idx hidx]

theorem step_bne_true {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13} {target : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BNE rs1 rs2 off)))
    (hcond : (s.getReg rs1 != s.getReg rs2) = true)
    (htgt : pcAt idx + signExtend13 off = target) :
    GuardedRuns regions s (s.setPC target) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if (s.getReg rs1 != s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_pos rfl, hpc, htgt]

theorem step_bne_false {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BNE rs1 rs2 off)))
    (hcond : (s.getReg rs1 != s.getReg rs2) = false) :
    GuardedRuns regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if (s.getReg rs1 != s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_neg (by decide), hpc, pcAt_add_four idx hidx]

theorem step_blt_true {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13} {target : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BLT rs1 rs2 off)))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true)
    (htgt : pcAt idx + signExtend13 off = target) :
    GuardedRuns regions s (s.setPC target) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_pos rfl, hpc, htgt]

theorem step_blt_false {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BLT rs1 rs2 off)))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false) :
    GuardedRuns regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_neg (by decide), hpc, pcAt_add_four idx hidx]

theorem step_bge_true {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13} {target : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BGE rs1 rs2 off)))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false)
    (htgt : pcAt idx + signExtend13 off = target) :
    GuardedRuns regions s (s.setPC target) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if ¬ BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_pos (by decide), hpc, htgt]

theorem step_bge_false {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BGE rs1 rs2 off)))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true) :
    GuardedRuns regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if ¬ BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_neg (by decide), hpc, pcAt_add_four idx hidx]

theorem step_ld {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {off : BitVec 12}
    {addr : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.LD rd rs1 off)))
    (haddr : s.getReg rs1 + signExtend12 off = addr)
    (hperm : regions.permits image addr.toNat 8 false = true)
    (hacc : accessValid addr 8 = true) :
    GuardedRuns regions s ((s.setReg rd (s.getMem addr)).setPC (pcAt (idx + 1))) 1 1 := by
  have hfetch := fetch_at s idx hidx hpc (.base (.LD rd rs1 off)) hexp
  have hallow : instructionMemoryAllowed (some regions) image s (.base (.LD rd rs1 off)) = true := by
    change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true
    rw [haddr]; exact hperm
  have hstep : ordinaryStep s (.base (.LD rd rs1 off)) =
      some ((s.setReg rd (s.getMem addr)).setPC (pcAt (idx + 1))) := by
    change (if accessValid (s.getReg rs1 + signExtend12 off) 8
      then some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4))
      else none) = _
    rw [haddr, hacc, hpc, pcAt_add_four idx hidx]; rfl
  exact GuardedRuns.ordinary hfetch hallow hstep

theorem step_sd {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg} {off : BitVec 12}
    {addr : Word}
    (hidx : idx < 182) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SD rs1 rs2 off)))
    (haddr : s.getReg rs1 + signExtend12 off = addr)
    (hperm : regions.permits image addr.toNat 8 true = true)
    (hacc : accessValid addr 8 = true) :
    GuardedRuns regions s ((s.setMem addr (s.getReg rs2)).setPC (pcAt (idx + 1))) 1 1 := by
  have hfetch := fetch_at s idx hidx hpc (.base (.SD rs1 rs2 off)) hexp
  have hallow : instructionMemoryAllowed (some regions) image s (.base (.SD rs1 rs2 off)) = true := by
    change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true
    rw [haddr]; exact hperm
  have hstep : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem addr (s.getReg rs2)).setPC (pcAt (idx + 1))) := by
    change (if accessValid (s.getReg rs1 + signExtend12 off) 8
      then some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4))
      else none) = _
    rw [haddr, hacc, hpc, pcAt_add_four idx hidx]; rfl
  exact GuardedRuns.ordinary hfetch hallow hstep

/-! ## Reusable Block Combinators (`exec_dot3`, `exec_sub_mul3`, `exec_swap4`) -/

/-- Generic 5-instruction, 8-cycle dot-product block `dst = dot3 u v`. -/
theorem exec_dot3 {regions : MemoryRegions} {s : State} {idx : Nat}
    {dst u0 u1 u2 v0 v1 v2 : Reg} {u v : Vec3}
    (hidx : idx + 4 < 182) (hpc : s.pc = pcAt idx)
    (he0 : expectedInstr idx = some (.base (.MUL dst u0 v0)))
    (he1 : expectedInstr (idx + 1) = some (.base (.MUL .x30 u1 v1)))
    (he2 : expectedInstr (idx + 2) = some (.base (.ADD dst dst .x30)))
    (he3 : expectedInstr (idx + 3) = some (.base (.MUL .x31 u2 v2)))
    (he4 : expectedInstr (idx + 4) = some (.base (.ADD dst dst .x31)))
    (hdst : dst ≠ .x0 ∧ dst ≠ .x30 ∧ dst ≠ .x31)
    (hdisj : u1 ≠ dst ∧ v1 ≠ dst ∧ u2 ≠ dst ∧ v2 ≠ dst ∧ u2 ≠ .x30 ∧ v2 ≠ .x30)
    (hu0 : s.getReg u0 = W64 u.1) (hu1 : s.getReg u1 = W64 u.2.1) (hu2 : s.getReg u2 = W64 u.2.2)
    (hv0 : s.getReg v0 = W64 v.1) (hv1 : s.getReg v1 = W64 v.2.1) (hv2 : s.getReg v2 = W64 v.2.2) :
    ∃ s', GuardedRuns regions s s' 5 8 ∧
      s'.pc = pcAt (idx + 5) ∧
      s'.getReg dst = W64 (dot3 u v) ∧
      (∀ r, r ≠ dst → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      (∀ a, s'.getMem a = s.getMem a) := by
  have r1 := step_mul (regions := regions) (by omega) hpc he0 hu0 hv0
  set s1 := (s.setReg dst (W64 u.1 * W64 v.1)).setPC (pcAt (idx + 1))
  have hs1_u1 : s1.getReg u1 = W64 u.2.1 := by simp [s1, hdisj.1, hu1]
  have hs1_v1 : s1.getReg v1 = W64 v.2.1 := by simp [s1, hdisj.2.1, hv1]
  have r2 := step_mul (regions := regions) (by omega) rfl he1 hs1_u1 hs1_v1
  set s2 := (s1.setReg .x30 (W64 u.2.1 * W64 v.2.1)).setPC (pcAt (idx + 2))
  have hs2_dst : s2.getReg dst = W64 u.1 * W64 v.1 := by simp [s2, s1, hdst.1, hdst.2.1]
  have hs2_x30 : s2.getReg .x30 = W64 u.2.1 * W64 v.2.1 := by simp [s2]
  have r3 := step_add (regions := regions) (by omega) rfl he2 hs2_dst hs2_x30
  set s3 := (s2.setReg dst (W64 u.1 * W64 v.1 + W64 u.2.1 * W64 v.2.1)).setPC (pcAt (idx + 3))
  have hs3_u2 : s3.getReg u2 = W64 u.2.2 := by
    simp [s3, s2, s1, hdisj.2.2.1, hdisj.2.2.2.2.1, hu2]
  have hs3_v2 : s3.getReg v2 = W64 v.2.2 := by
    simp [s3, s2, s1, hdisj.2.2.2.1, hdisj.2.2.2.2.2, hv2]
  have r4 := step_mul (regions := regions) (by omega) rfl he3 hs3_u2 hs3_v2
  set s4 := (s3.setReg .x31 (W64 u.2.2 * W64 v.2.2)).setPC (pcAt (idx + 4))
  have hs4_dst : s4.getReg dst = W64 u.1 * W64 v.1 + W64 u.2.1 * W64 v.2.1 := by
    simp [s4, s3, hdst.1, hdst.2.2]
  have hs4_x31 : s4.getReg .x31 = W64 u.2.2 * W64 v.2.2 := by simp [s4]
  have r5 := step_add (regions := regions) (by omega) rfl he4 hs4_dst hs4_x31
  refine ⟨_, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, rfl, ?_, ?_, ?_⟩
  · simp [hdst.1]; exact W64_dot3 u v
  · intro r h1 h2 h3; simp [s4, s3, s2, s1, h1, h2, h3]
  · intro a; simp [s4, s3, s2, s1]

/-- Generic 6-instruction, 9-cycle vector update `d := subMul3 u q v`. -/
theorem exec_sub_mul3 {regions : MemoryRegions} {s : State} {idx : Nat}
    {d0 d1 d2 v0 v1 v2 : Reg} {u v : Vec3} {q : Int}
    (hidx : idx + 5 < 182) (hpc : s.pc = pcAt idx)
    (he0 : expectedInstr idx = some (.base (.MUL .x30 .x10 v0)))
    (he1 : expectedInstr (idx + 1) = some (.base (.SUB d0 d0 .x30)))
    (he2 : expectedInstr (idx + 2) = some (.base (.MUL .x30 .x10 v1)))
    (he3 : expectedInstr (idx + 3) = some (.base (.SUB d1 d1 .x30)))
    (he4 : expectedInstr (idx + 4) = some (.base (.MUL .x30 .x10 v2)))
    (he5 : expectedInstr (idx + 5) = some (.base (.SUB d2 d2 .x30)))
    (hd : d0 ≠ .x0 ∧ d1 ≠ .x0 ∧ d2 ≠ .x0 ∧ d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧
          d0 ≠ .x30 ∧ d1 ≠ .x30 ∧ d2 ≠ .x30 ∧ d0 ≠ .x10 ∧ d1 ≠ .x10)
    (hv : v1 ≠ d0 ∧ v2 ≠ d0 ∧ v2 ≠ d1 ∧ v1 ≠ .x30 ∧ v2 ≠ .x30)
    (hq : s.getReg .x10 = W64 q)
    (hu0 : s.getReg d0 = W64 u.1) (hu1 : s.getReg d1 = W64 u.2.1) (hu2 : s.getReg d2 = W64 u.2.2)
    (hv0 : s.getReg v0 = W64 v.1) (hv1 : s.getReg v1 = W64 v.2.1) (hv2 : s.getReg v2 = W64 v.2.2) :
    ∃ s', GuardedRuns regions s s' 6 9 ∧
      s'.pc = pcAt (idx + 6) ∧
      s'.getReg d0 = W64 (subMul3 u q v).1 ∧
      s'.getReg d1 = W64 (subMul3 u q v).2.1 ∧
      s'.getReg d2 = W64 (subMul3 u q v).2.2 ∧
      (∀ r, r ≠ d0 → r ≠ d1 → r ≠ d2 → r ≠ .x30 → s'.getReg r = s.getReg r) ∧
      (∀ a, s'.getMem a = s.getMem a) := by
  have r1 := step_mul (regions := regions) (by omega) hpc he0 hq hv0
  set s1 := (s.setReg .x30 (W64 q * W64 v.1)).setPC (pcAt (idx + 1))
  have hs1_d0 : s1.getReg d0 = W64 u.1 := by simp [s1, hd.2.2.2.2.2.2.1, hu0]
  have hs1_30 : s1.getReg .x30 = W64 q * W64 v.1 := by simp [s1]
  have r2 := step_sub (regions := regions) (s := s1) (by omega) rfl he1 hs1_d0 hs1_30
  set s2 := (s1.setReg d0 (W64 u.1 - W64 q * W64 v.1)).setPC (pcAt (idx + 2))
  have hs2_10 : s2.getReg .x10 = W64 q := by simp [s2, s1, Ne.symm hd.2.2.2.2.2.2.2.2.2.1, hq]
  have hs2_v1 : s2.getReg v1 = W64 v.2.1 := by simp [s2, s1, hv.1, hv.2.2.2.1, hv1]
  have r3 := step_mul (regions := regions) (s := s2) (by omega) rfl he2 hs2_10 hs2_v1
  set s3 := (s2.setReg .x30 (W64 q * W64 v.2.1)).setPC (pcAt (idx + 3))
  have hs3_d1 : s3.getReg d1 = W64 u.2.1 := by
    simp [s3, s2, s1, Ne.symm hd.2.2.2.1, hd.2.2.2.2.2.2.2.1, hu1]
  have hs3_30 : s3.getReg .x30 = W64 q * W64 v.2.1 := by simp [s3]
  have r4 := step_sub (regions := regions) (s := s3) (by omega) rfl he3 hs3_d1 hs3_30
  set s4 := (s3.setReg d1 (W64 u.2.1 - W64 q * W64 v.2.1)).setPC (pcAt (idx + 4))
  have hs4_10 : s4.getReg .x10 = W64 q := by
    simp [s4, s3, s2, s1, Ne.symm hd.2.2.2.2.2.2.2.2.2.1, Ne.symm hd.2.2.2.2.2.2.2.2.2.2, hq]
  have hs4_v2 : s4.getReg v2 = W64 v.2.2 := by
    simp [s4, s3, s2, s1, hv.2.1, hv.2.2.1, hv.2.2.2.2, hv2]
  have r5 := step_mul (regions := regions) (s := s4) (by omega) rfl he4 hs4_10 hs4_v2
  set s5 := (s4.setReg .x30 (W64 q * W64 v.2.2)).setPC (pcAt (idx + 5))
  have hs5_d2 : s5.getReg d2 = W64 u.2.2 := by
    simp [s5, s4, s3, s2, s1, Ne.symm hd.2.2.2.2.1, Ne.symm hd.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.2.2.1, hu2]
  have hs5_30 : s5.getReg .x30 = W64 q * W64 v.2.2 := by simp [s5]
  have r6 := step_sub (regions := regions) (s := s5) (by omega) rfl he5 hs5_d2 hs5_30
  refine ⟨_, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s5, s4, s3, s2, hd.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.2.1, W64_mul, W64_sub]
  · simp [s5, s4, hd.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, W64_mul, W64_sub]
  · simp [hd.2.2.1, W64_mul, W64_sub]
  · intro r h0 h1 h2 h30; simp [s5, s4, s3, s2, s1, h0, h1, h2, h30]
  · intro a; simp [s5, s4, s3, s2, s1]

/-- Generic 3-instruction swap of two distinct registers via `.x30`. -/
theorem exec_swap1 {regions : MemoryRegions} {s : State} {idx : Nat}
    {a b : Reg} {va vb : Word}
    (hidx : idx + 2 < 182) (hpc : s.pc = pcAt idx)
    (he0 : expectedInstr idx = some (.base (.ADDI .x30 a 0)))
    (he1 : expectedInstr (idx + 1) = some (.base (.ADDI a b 0)))
    (he2 : expectedInstr (idx + 2) = some (.base (.ADDI b .x30 0)))
    (hne : a ≠ .x0 ∧ b ≠ .x0 ∧ a ≠ b ∧ a ≠ .x30 ∧ b ≠ .x30)
    (ha : s.getReg a = va) (hb : s.getReg b = vb) :
    ∃ s', GuardedRuns regions s s' 3 3 ∧
      s'.pc = pcAt (idx + 3) ∧
      s'.getReg a = vb ∧ s'.getReg b = va ∧
      (∀ r, r ≠ a → r ≠ b → r ≠ .x30 → s'.getReg r = s.getReg r) ∧
      (∀ x, s'.getMem x = s.getMem x) := by
  have r1 := step_mv (regions := regions) (by omega) hpc he0 ha
  set s1 := (s.setReg .x30 va).setPC (pcAt (idx + 1))
  have hs1_b : s1.getReg b = vb := by simp [s1, hne.2.2.2.2, hb]
  have r2 := step_mv (regions := regions) (s := s1) (by omega) rfl he1 hs1_b
  set s2 := (s1.setReg a vb).setPC (pcAt (idx + 2))
  have hs2_30 : s2.getReg .x30 = va := by simp [s2, s1, Ne.symm hne.2.2.2.1]
  have r3 := step_mv (regions := regions) (s := s2) (by omega) rfl he2 hs2_30
  refine ⟨_, r1.thenDo r2 |>.thenDo r3, rfl, ?_, ?_, ?_, ?_⟩
  · simp [s2, hne.1, hne.2.2.1]
  · simp [hne.2.1]
  · intro r h1 h2 h3; simp [s2, s1, h1, h2, h3]
  · intro x; simp [s2, s1]

/-! ## Basis Frame Invariant -/

/-- Live basis registers `(v1, v2, v3)`, norms `(n1, n2, n3)`, preserved `a1`, and memory. -/
structure BasisFrame (s : State) (pc : Word) (a1 : Word)
    (v1 v2 v3 : Vec3) (n1 n2 n3 : Int) (mem : Word → Word) : Prop where
  pc_eq : s.pc = pc
  a1_eq : s.getReg .x11 = a1
  v1x : s.getReg .x18 = W64 v1.1
  v1y : s.getReg .x19 = W64 v1.2.1
  v1z : s.getReg .x20 = W64 v1.2.2
  v2x : s.getReg .x21 = W64 v2.1
  v2y : s.getReg .x22 = W64 v2.2.1
  v2z : s.getReg .x23 = W64 v2.2.2
  v3x : s.getReg .x24 = W64 v3.1
  v3y : s.getReg .x25 = W64 v3.2.1
  v3z : s.getReg .x26 = W64 v3.2.2
  n1_eq : s.getReg .x8 = W64 n1
  n2_eq : s.getReg .x9 = W64 n2
  n3_eq : s.getReg .x27 = W64 n3
  mem_eq : ∀ a, s.getMem a = mem a

theorem BasisFrame.of_pres {s s' : State} {pc pc' a1 : Word}
    {v1 v2 v3 : Vec3} {n1 n2 n3 : Int} {mem : Word → Word}
    (hf : BasisFrame s pc a1 v1 v2 v3 n1 n2 n3 mem)
    (hpc : s'.pc = pc')
    (hreg : ∀ r ∈ ([.x11, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x8, .x9, .x27] : List Reg),
      s'.getReg r = s.getReg r)
    (hmem : ∀ a, s'.getMem a = s.getMem a) :
    BasisFrame s' pc' a1 v1 v2 v3 n1 n2 n3 mem :=
  ⟨hpc,
   (hreg .x11 (by simp)).trans hf.a1_eq,
   (hreg .x18 (by simp)).trans hf.v1x,
   (hreg .x19 (by simp)).trans hf.v1y,
   (hreg .x20 (by simp)).trans hf.v1z,
   (hreg .x21 (by simp)).trans hf.v2x,
   (hreg .x22 (by simp)).trans hf.v2y,
   (hreg .x23 (by simp)).trans hf.v2z,
   (hreg .x24 (by simp)).trans hf.v3x,
   (hreg .x25 (by simp)).trans hf.v3y,
   (hreg .x26 (by simp)).trans hf.v3z,
   (hreg .x8 (by simp)).trans hf.n1_eq,
   (hreg .x9 (by simp)).trans hf.n2_eq,
   (hreg .x27 (by simp)).trans hf.n3_eq,
   fun a => (hmem a).trans (hf.mem_eq a)⟩

theorem lift_reg_step {regions : MemoryRegions} {s : State} {rd : Reg} {val p : Word} {c : Nat}
    (hrd : rd ≠ .x0) (hr : GuardedRuns regions s ((s.setReg rd val).setPC p) 1 c) :
    ∃ s', GuardedRuns regions s s' 1 c ∧ s'.pc = p ∧ s'.getReg rd = val ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) :=
  ⟨_, hr, rfl, by simp [hrd], fun r hne => by simp [hne], fun a => by simp⟩

/-! ## Subroutine `round_tz` (indices `174..181`, 8 steps, 11 cycles) -/

theorem round_tz_spec {regions : MemoryRegions} {s : State} {g den : Int} {retIdx : Nat}
    (hret : retIdx < 182)
    (hpc : s.pc = pcAt 174)
    (hra : s.getReg .x1 = pcAt retIdx)
    (hg_reg : s.getReg .x10 = W64 g)
    (hden_reg : s.getReg .x13 = W64 den)
    (hg : -(2 : Int) ^ 60 ≤ g ∧ g < 2 ^ 60)
    (hden : 0 < den ∧ den < 2 ^ 60) :
    ∃ s', GuardedRuns regions s s' 8 11 ∧
      s'.pc = pcAt retIdx ∧
      s'.getReg .x10 = W64 (roundTZ g den) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  set h := (W64 den + signExtend12 (-1)) >>> (1 : BitVec 6).toNat
  set mask := BitVec.sshiftRight (W64 g) (63 : BitVec 6).toNat
  obtain ⟨s1, r1, p1, h1_6, h1_r, h1_m⟩ :=
    lift_reg_step (by decide) (step_addi (regions := regions) (by decide) hpc rfl hden_reg)
  obtain ⟨s2, r2, p2, h2_6, h2_r, h2_m⟩ :=
    lift_reg_step (by decide) (step_srli (regions := regions) (s := s1) (idx := 175) (by decide) p1 rfl h1_6)
  obtain ⟨s3, r3, p3, h3_7, h3_r, h3_m⟩ :=
    lift_reg_step (by decide) (step_srai (regions := regions) (s := s2) (idx := 176) (by decide) p2 rfl
      ((h2_r .x10 (by decide)).trans ((h1_r .x10 (by decide)).trans hg_reg)))
  obtain ⟨s4, r4, p4, h4_6, h4_r, h4_m⟩ :=
    lift_reg_step (by decide) (step_xor (regions := regions) (s := s3) (idx := 177) (by decide) p3 rfl
      ((h3_r .x6 (by decide)).trans h2_6) h3_7)
  obtain ⟨s5, r5, p5, h5_6, h5_r, h5_m⟩ :=
    lift_reg_step (by decide) (step_sub (regions := regions) (s := s4) (idx := 178) (by decide) p4 rfl
      h4_6 ((h4_r .x7 (by decide)).trans h3_7))
  obtain ⟨s6, r6, p6, h6_10, h6_r, h6_m⟩ :=
    lift_reg_step (by decide) (step_add (regions := regions) (s := s5) (idx := 179) (by decide) p5 rfl
      ((h5_r .x10 (by decide)).trans ((h4_r .x10 (by decide)).trans
        ((h3_r .x10 (by decide)).trans ((h2_r .x10 (by decide)).trans
          ((h1_r .x10 (by decide)).trans hg_reg))))) h5_6)
  obtain ⟨s7, r7, p7, h7_10, h7_r, h7_m⟩ :=
    lift_reg_step (by decide) (step_div (regions := regions) (s := s6) (idx := 180) (by decide) p6 rfl
      h6_10 ((h6_r .x13 (by decide)).trans ((h5_r .x13 (by decide)).trans
        ((h4_r .x13 (by decide)).trans ((h3_r .x13 (by decide)).trans
          ((h2_r .x13 (by decide)).trans ((h1_r .x13 (by decide)).trans hden_reg)))))))
  have h7_1 : s7.getReg .x1 = pcAt retIdx :=
    (h7_r .x1 (by decide)).trans ((h6_r .x1 (by decide)).trans
      ((h5_r .x1 (by decide)).trans ((h4_r .x1 (by decide)).trans
        ((h3_r .x1 (by decide)).trans ((h2_r .x1 (by decide)).trans
          ((h1_r .x1 (by decide)).trans hra))))))
  have r8 := step_jalr_ret (regions := regions) (s := s7) (idx := 181) (by decide) hret p7 rfl h7_1
  refine ⟨_, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8,
    rfl, ?_, ?_, ?_⟩
  · simp only [MachineState.getReg_setPC, h7_10]
    exact W64_roundTZ hg hden
  · intro r h10 h6 h7
    simp only [MachineState.getReg_setPC]
    rw [h7_r r h10, h6_r r h10, h5_r r h6, h4_r r h6, h3_r r h7, h2_r r h6, h1_r r h6]
  · intro a
    simp only [MachineState.getMem_setPC]
    rw [h7_m, h6_m, h5_m, h4_m, h3_m, h2_m, h1_m]

/-! ## Unimodular 2D Span Preservation Predicate -/

def SameSpan2 (v1 v2 u1 u2 : Vec3) : Prop :=
  ∃ a b c d : Int, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    u1 = vadd (vsmul a v1) (vsmul b v2) ∧
    u2 = vadd (vsmul c v1) (vsmul d v2)

theorem SameSpan2.refl (v1 v2 : Vec3) : SameSpan2 v1 v2 v1 v2 :=
  ⟨1, 0, 0, 1, Or.inl (by norm_num), by simp, by simp⟩

theorem SameSpan2.swap {v1 v2 u1 u2 : Vec3} (h : SameSpan2 v1 v2 u1 u2) :
    SameSpan2 v1 v2 u2 u1 := by
  rcases h with ⟨a, b, c, d, hdet, h1, h2⟩
  refine ⟨c, d, a, b, ?_, h2, h1⟩
  rcases hdet with h | h <;> [right; left] <;> linarith

theorem SameSpan2.subMul21 {v1 v2 u1 u2 : Vec3} (q : Int) (h : SameSpan2 v1 v2 u1 u2) :
    SameSpan2 v1 v2 u1 (subMul3 u2 q u1) := by
  rcases h with ⟨a, b, c, d, hdet, h1, h2⟩
  refine ⟨a, b, c - q * a, d - q * b, ?_, h1, ?_⟩
  · have : a * (d - q * b) - b * (c - q * a) = a * d - b * c := by ring
    rw [this]; exact hdet
  · rw [h1, h2]; simp only [subMul3, vadd, vsmul]; ext <;> ring

theorem SameSpan2.det3_sq_eq {v1 v2 u1 u2 v3 : Vec3} (h : SameSpan2 v1 v2 u1 u2) :
    det3 u1 u2 v3 ^ 2 = det3 v1 v2 v3 ^ 2 := by
  rcases h with ⟨a, b, c, d, hdet, rfl, rfl⟩
  have hmul : det3 (vadd (vsmul a v1) (vsmul b v2)) (vadd (vsmul c v1) (vsmul d v2)) v3 =
      (a * d - b * c) * det3 v1 v2 v3 := by
    simp only [det3, vadd, vsmul]; ring
  rw [hmul]
  rcases hdet with h | h <;> rw [h] <;> ring

theorem SameSpan2.gram2_eq {v1 v2 u1 u2 : Vec3} (h : SameSpan2 v1 v2 u1 u2) :
    norm3 u1 * norm3 u2 - dot3 u1 u2 ^ 2 = norm3 v1 * norm3 v2 - dot3 v1 v2 ^ 2 := by
  rcases h with ⟨a, b, c, d, hdet, rfl, rfl⟩
  have hmul : norm3 (vadd (vsmul a v1) (vsmul b v2)) * norm3 (vadd (vsmul c v1) (vsmul d v2))
      - dot3 (vadd (vsmul a v1) (vsmul b v2)) (vadd (vsmul c v1) (vsmul d v2)) ^ 2 =
      (a * d - b * c) ^ 2 * (norm3 v1 * norm3 v2 - dot3 v1 v2 ^ 2) := by
    simp only [norm3, dot3, vadd, vsmul]; ring
  rw [hmul]
  rcases hdet with h | h <;> rw [h] <;> ring

theorem SameSpan2.inLat2 {B : Basis 2} {v1 v2 u1 u2 : Vec3}
    (h : SameSpan2 v1 v2 u1 u2) (h1 : InLat2 B v1) (h2 : InLat2 B v2) :
    InLat2 B u1 ∧ InLat2 B u2 := by
  rcases h with ⟨a, b, c, d, _, rfl, rfl⟩
  rcases h1 with ⟨hz1, p0, p1, hp0, hp1⟩
  rcases h2 with ⟨hz2, q0, q1, hq0, hq1⟩
  refine ⟨⟨by simp [hz1, hz2], a * p0 + b * q0, a * p1 + b * q1, ?_, ?_⟩,
          ⟨by simp [hz1, hz2], c * p0 + d * q0, c * p1 + d * q1, ?_, ?_⟩⟩ <;>
    simp only [vadd, vsmul, hp0, hp1, hq0, hq1] <;> ring

theorem SameSpan2.inLat3 {B : Basis 3} {v1 v2 u1 u2 : Vec3}
    (h : SameSpan2 v1 v2 u1 u2) (h1 : InLat3 B v1) (h2 : InLat3 B v2) :
    InLat3 B u1 ∧ InLat3 B u2 := by
  rcases h with ⟨a, b, c, d, _, rfl, rfl⟩
  rcases h1 with ⟨p0, p1, p2, hp0, hp1, hp2⟩
  rcases h2 with ⟨q0, q1, q2, hq0, hq1, hq2⟩
  refine ⟨⟨a * p0 + b * q0, a * p1 + b * q1, a * p2 + b * q2, ?_, ?_, ?_⟩,
          ⟨c * p0 + d * q0, c * p1 + d * q1, c * p2 + d * q2, ?_, ?_, ?_⟩⟩ <;>
    simp only [vadd, vsmul, hp0, hp1, hp2, hq0, hq1, hq2] <;> ring

theorem SameSpan2.comb_to_orig {v1 v2 u1 u2 : Vec3} (h : SameSpan2 v1 v2 u1 u2) (x1 x2 : Int) :
    ∃ y1 y2 : Int, vadd (vsmul x1 u1) (vsmul x2 u2) = vadd (vsmul y1 v1) (vsmul y2 v2) := by
  rcases h with ⟨a, b, c, d, _, rfl, rfl⟩
  refine ⟨x1 * a + x2 * c, x1 * b + x2 * d, ?_⟩
  simp only [vadd, vsmul]; ext <;> ring

theorem SameSpan2.trans {v1 v2 u1 u2 w1 w2 : Vec3}
    (h1 : SameSpan2 v1 v2 u1 u2) (h2 : SameSpan2 u1 u2 w1 w2) : SameSpan2 v1 v2 w1 w2 := by
  rcases h1 with ⟨a, b, c, d, hd1, rfl, rfl⟩
  rcases h2 with ⟨e, f, g, h, hd2, rfl, rfl⟩
  refine ⟨e * a + f * c, e * b + f * d, g * a + h * c, g * b + h * d, ?_, ?_, ?_⟩
  · have hmul : (e * a + f * c) * (g * b + h * d) - (e * b + f * d) * (g * a + h * c) =
        (e * h - f * g) * (a * d - b * c) := by ring
    rw [hmul]
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> simp [h1, h2]
  · simp only [vadd, vsmul]; ext <;> ring
  · simp only [vadd, vsmul]; ext <;> ring

/-! ## Subroutine `gauss2d` (indices `139..173`) -/

private theorem g2_ordered_step {regions : MemoryRegions} {s : State} {a1 : Word}
    {v1 v2 v3 : Vec3} {n3 : Int} {mem : Word → Word} {retIdx : Nat}
    (hret : retIdx < 182)
    (hframe : BasisFrame s (pcAt 153) a1 v1 v2 v3 (norm3 v1) (norm3 v2) n3 mem)
    (ha7 : s.getReg .x17 = pcAt retIdx)
    (hn1_pos : 0 < norm3 v1) (hn1_le : norm3 v1 ≤ M0_max) (hn2_le : norm3 v2 ≤ M0_max) :
    let q := roundTZ (dot3 v1 v2) (norm3 v1)
    if q = 0 then
      ∃ s', GuardedRuns regions s s' 17 23 ∧
        BasisFrame s' (pcAt retIdx) a1 v1 v2 v3 (norm3 v1) (norm3 v2) n3 mem
    else
      ∃ s', GuardedRuns regions s s' 28 40 ∧
        BasisFrame s' (pcAt 140) a1 v1 (subMul3 v2 q v1) v3 (norm3 v1) (norm3 (subMul3 v2 q v1)) n3 mem ∧
        s'.getReg .x17 = pcAt retIdx := by
  dsimp only
  set q := roundTZ (dot3 v1 v2) (norm3 v1)
  obtain ⟨s1, r_dot, hs1_pc, hs1_a0, hs1_pres, hs1_mem⟩ :=
    exec_dot3 (regions := regions) (idx := 153) (by decide) hframe.pc_eq
      rfl rfl rfl rfl rfl (by decide) (by decide)
      hframe.v1x hframe.v1y hframe.v1z hframe.v2x hframe.v2y hframe.v2z
  have r_mv := step_mv (regions := regions) (s := s1) (idx := 158) (by decide) hs1_pc rfl
    ((hs1_pres .x8 (by decide) (by decide) (by decide)).trans hframe.n1_eq)
  set s2 := (s1.setReg .x13 (W64 (norm3 v1))).setPC (pcAt 159)
  have r_jal := step_jal (regions := regions) (s := s2) (idx := 159) (by decide) rfl rfl (show pcAt 159 + signExtend21 60 = pcAt 174 by decide)
  set s3 := (s2.setReg .x1 (pcAt 160)).setPC (pcAt 174)
  have hm0 : M0_max = 51538821123 := by decide
  have hdot_bd := abs_le.mp (dot3_bound_of_norm hn1_le hn2_le)
  obtain ⟨s4, r_rtz, hs4_pc, hs4_a0, hs4_pres, hs4_mem⟩ :=
    round_tz_spec (regions := regions) (s := s3) (g := dot3 v1 v2) (den := norm3 v1) (retIdx := 160) (by decide) rfl
      (by simp [s3]) (by simp [s3, s2, hs1_a0]) (by simp [s3, s2])
      ⟨by omega, by omega⟩ ⟨hn1_pos, by omega⟩
  have hpre : GuardedRuns regions s s4 15 21 :=
    r_dot.thenDo r_mv |>.thenDo r_jal |>.thenDo r_rtz
  have hs4_pres_s (r : Reg) (hr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x6 ∧ r ≠ .x7) :
      s4.getReg r = s.getReg r := by
    rw [hs4_pres r hr.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2]
    simp only [s3, s2, MachineState.getReg_setPC, getReg_setReg_ite, hr.1, hr.2.2.1, false_and, ↓reduceIte]
    exact hs1_pres r hr.2.1 hr.2.2.2.1 hr.2.2.2.2.1
  have hs4_mem_s (a : Word) : s4.getMem a = mem a := by
    rw [hs4_mem]; simp only [s3, s2, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact (hs1_mem a).trans (hframe.mem_eq a)
  have hq_bd := abs_lt.mp (roundTZ_bound_of_norm hn2_le hn1_pos)
  rw [dot3_comm] at hq_bd
  have hbeq : (s4.getReg .x10 == s4.getReg .x0) = decide (q = 0) := by
    rw [hs4_a0, getReg_x0_eq, ← W64_zero, W64_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
  split_ifs with hq0
  · have r_beq := step_beq_true (regions := regions) (s := s4) (idx := 160) (by decide) hs4_pc rfl
      (by rw [hbeq, hq0]; rfl) (show pcAt 160 + signExtend13 52 = pcAt 173 by decide)
    set s5 := s4.setPC (pcAt 173)
    have r_ret := step_jalr_ret (regions := regions) (s := s5) (idx := 173) (by decide) hret rfl rfl
      (by simp only [s5, MachineState.getReg_setPC]; rw [hs4_pres_s .x17 (by decide), ha7])
    refine ⟨_, hpre.thenDo r_beq |>.thenDo r_ret, ?_⟩
    exact hframe.of_pres rfl (fun r hr => by
      simp only [s5, MachineState.getReg_setPC]
      fin_cases hr <;> exact hs4_pres_s _ (by decide)) (fun a => by
      simp only [s5, MachineState.getMem_setPC]; rw [hs4_mem_s, hframe.mem_eq])
  · have r_beq := step_beq_false (regions := regions) (s := s4) (idx := 160) (by decide) hs4_pc rfl
      (by rw [hbeq]; exact decide_eq_false hq0)
    set s5 := s4.setPC (pcAt 161)
    have hs5_reg (r : Reg) (hr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x6 ∧ r ≠ .x7) :
        s5.getReg r = s.getReg r := hs4_pres_s r hr
    have hs5_10 : s5.getReg .x10 = W64 q := hs4_a0
    obtain ⟨s6, r_sm, hs6_pc, hv2x, hv2y, hv2z, hs6_pres, hs6_mem⟩ :=
      exec_sub_mul3 (regions := regions) (s := s5) (idx := 161) (by decide) rfl
        rfl rfl rfl rfl rfl rfl (by decide) (by decide)
        hs5_10
        (by rw [hs5_reg .x21 (by decide), hframe.v2x])
        (by rw [hs5_reg .x22 (by decide), hframe.v2y])
        (by rw [hs5_reg .x23 (by decide), hframe.v2z])
        (by rw [hs5_reg .x18 (by decide), hframe.v1x])
        (by rw [hs5_reg .x19 (by decide), hframe.v1y])
        (by rw [hs5_reg .x20 (by decide), hframe.v1z])
    obtain ⟨s7, r_n2, hs7_pc, hn2', hs7_pres, hs7_mem⟩ :=
      exec_dot3 (regions := regions) (idx := 167) (by decide) hs6_pc
        rfl rfl rfl rfl rfl (by decide) (by decide)
        hv2x hv2y hv2z hv2x hv2y hv2z
    have r_j := step_j (regions := regions) (by decide) hs7_pc rfl
      (show pcAt 172 + signExtend21 (-128) = pcAt 140 by decide)
    have hs7_pres_s (r : Reg) (hr : r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x9 ∧
        r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x6 ∧ r ≠ .x7) :
        s7.getReg r = s.getReg r := by
      rw [hs7_pres r hr.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1]
      rw [hs6_pres r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.1]
      exact hs5_reg r ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2⟩
    refine ⟨_, hpre.thenDo r_beq |>.thenDo r_sm |>.thenDo r_n2 |>.thenDo r_j,
      ⟨rfl,
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x11 (by decide), hframe.a1_eq],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x18 (by decide), hframe.v1x],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x19 (by decide), hframe.v1y],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x20 (by decide), hframe.v1z],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres .x21 (by decide) (by decide) (by decide), hv2x],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres .x22 (by decide) (by decide) (by decide), hv2y],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres .x23 (by decide) (by decide) (by decide), hv2z],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x24 (by decide), hframe.v3x],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x25 (by decide), hframe.v3y],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x26 (by decide), hframe.v3z],
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x8 (by decide), hframe.n1_eq],
       by simp only [MachineState.getReg_setPC]; exact hn2',
       by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x27 (by decide), hframe.n3_eq],
       fun a => by simp only [MachineState.getMem_setPC]; rw [hs7_mem, hs6_mem]; exact hs4_mem_s a⟩,
      by simp only [MachineState.getReg_setPC]; rw [hs7_pres_s .x17 (by decide), ha7]⟩

private theorem g2_swap_step {regions : MemoryRegions} {s : State} {a1 : Word}
    {v1 v2 v3 : Vec3} {n3 : Int} {mem : Word → Word} {retIdx : Nat}
    (hframe : BasisFrame s (pcAt 140) a1 v1 v2 v3 (norm3 v1) (norm3 v2) n3 mem)
    (ha7 : s.getReg .x17 = pcAt retIdx)
    (hn1_le : norm3 v1 ≤ M0_max) (hn2_le : norm3 v2 ≤ M0_max) :
    if norm3 v2 < norm3 v1 then
      ∃ s', GuardedRuns regions s s' 13 13 ∧
        BasisFrame s' (pcAt 153) a1 v2 v1 v3 (norm3 v2) (norm3 v1) n3 mem ∧
        s'.getReg .x17 = pcAt retIdx
    else
      ∃ s', GuardedRuns regions s s' 1 1 ∧
        BasisFrame s' (pcAt 153) a1 v1 v2 v3 (norm3 v1) (norm3 v2) n3 mem ∧
        s'.getReg .x17 = pcAt retIdx := by
  have hm0 : M0_max = 51538821123 := by decide
  have hn1_0 := norm3_nonneg v1
  have hn2_0 := norm3_nonneg v2
  have hslt : BitVec.slt (s.getReg .x9) (s.getReg .x8) = decide (norm3 v2 < norm3 v1) := by
    rw [hframe.n2_eq, hframe.n1_eq, W64_slt_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  split_ifs with hlt
  · have r0 := step_bge_false (regions := regions) (s := s) (idx := 140) (by decide) hframe.pc_eq rfl
      (by rw [hslt]; exact decide_eq_true hlt)
    set s0 := s.setPC (pcAt 141)
    obtain ⟨s1, r1, hp1, hx18, hx21, hp1_r, hm1⟩ := exec_swap1 (regions := regions) (s := s0) (idx := 141)
      (by decide) rfl rfl rfl rfl (by decide) hframe.v1x hframe.v2x
    obtain ⟨s2, r2, hp2, hx19, hx22, hp2_r, hm2⟩ := exec_swap1 (regions := regions) (idx := 144)
      (by decide) hp1 rfl rfl rfl (by decide)
      ((hp1_r .x19 (by decide) (by decide) (by decide)).trans hframe.v1y)
      ((hp1_r .x22 (by decide) (by decide) (by decide)).trans hframe.v2y)
    obtain ⟨s3, r3, hp3, hx20, hx23, hp3_r, hm3⟩ := exec_swap1 (regions := regions) (idx := 147)
      (by decide) hp2 rfl rfl rfl (by decide)
      ((hp2_r .x20 (by decide) (by decide) (by decide)).trans
        ((hp1_r .x20 (by decide) (by decide) (by decide)).trans hframe.v1z))
      ((hp2_r .x23 (by decide) (by decide) (by decide)).trans
        ((hp1_r .x23 (by decide) (by decide) (by decide)).trans hframe.v2z))
    obtain ⟨s4, r4, hp4, hx8, hx9, hp4_r, hm4⟩ := exec_swap1 (regions := regions) (idx := 150)
      (by decide) hp3 rfl rfl rfl (by decide)
      ((hp3_r .x8 (by decide) (by decide) (by decide)).trans
        ((hp2_r .x8 (by decide) (by decide) (by decide)).trans
          ((hp1_r .x8 (by decide) (by decide) (by decide)).trans hframe.n1_eq)))
      ((hp3_r .x9 (by decide) (by decide) (by decide)).trans
        ((hp2_r .x9 (by decide) (by decide) (by decide)).trans
          ((hp1_r .x9 (by decide) (by decide) (by decide)).trans hframe.n2_eq)))
    have hother (r : Reg) (hr : r ≠ .x18 ∧ r ≠ .x21 ∧ r ≠ .x19 ∧ r ≠ .x22 ∧
        r ≠ .x20 ∧ r ≠ .x23 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x30) : s4.getReg r = s.getReg r := by
      rw [hp4_r r hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2]
      rw [hp3_r r hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2]
      rw [hp2_r r hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.2.2.2]
      exact hp1_r r hr.1 hr.2.1 hr.2.2.2.2.2.2.2.2
    refine ⟨s4, r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4,
      ⟨hp4,
       (hother .x11 (by decide)).trans hframe.a1_eq,
       (hp4_r .x18 (by decide) (by decide) (by decide)).trans
         ((hp3_r .x18 (by decide) (by decide) (by decide)).trans
           ((hp2_r .x18 (by decide) (by decide) (by decide)).trans hx18)),
       (hp4_r .x19 (by decide) (by decide) (by decide)).trans
         ((hp3_r .x19 (by decide) (by decide) (by decide)).trans hx19),
       (hp4_r .x20 (by decide) (by decide) (by decide)).trans hx20,
       (hp4_r .x21 (by decide) (by decide) (by decide)).trans
         ((hp3_r .x21 (by decide) (by decide) (by decide)).trans
           ((hp2_r .x21 (by decide) (by decide) (by decide)).trans hx21)),
       (hp4_r .x22 (by decide) (by decide) (by decide)).trans
         ((hp3_r .x22 (by decide) (by decide) (by decide)).trans hx22),
       (hp4_r .x23 (by decide) (by decide) (by decide)).trans hx23,
       (hother .x24 (by decide)).trans hframe.v3x,
       (hother .x25 (by decide)).trans hframe.v3y,
       (hother .x26 (by decide)).trans hframe.v3z,
       hx8, hx9,
       (hother .x27 (by decide)).trans hframe.n3_eq,
       fun a => by rw [hm4, hm3, hm2, hm1]; exact hframe.mem_eq a⟩,
      (hother .x17 (by decide)).trans ha7⟩
  · have r0 := step_bge_true (regions := regions) (s := s) (idx := 140) (by decide) hframe.pc_eq rfl
      (by rw [hslt]; exact decide_eq_false hlt) (show pcAt 140 + signExtend13 52 = pcAt 153 by decide)
    refine ⟨s.setPC (pcAt 153), r0,
      hframe.of_pres rfl (fun _ _ => rfl) (fun _ => rfl), ha7⟩

private theorem g2_loop_spec {regions : MemoryRegions} {a1 : Word} {v3 : Vec3} {n3 : Int}
    {mem : Word → Word} {retIdx : Nat} (hret : retIdx < 182)
    (bound : Nat) :
    ∀ (s : State) (v1 v2 : Vec3) (preRed : Bool),
      (norm3 v1 + norm3 v2).toNat ≤ bound →
      BasisFrame s (pcAt 140) a1 v1 v2 v3 (norm3 v1) (norm3 v2) n3 mem →
      s.getReg .x17 = pcAt retIdx →
      0 < norm3 v1 → 0 < norm3 v2 →
      norm3 v1 ≤ M0_max → norm3 v2 ≤ M0_max →
      (preRed = true → 2 * |dot3 v1 v2| ≤ max (norm3 v1) (norm3 v2)) →
      (∀ u1 u2, SameSpan2 v1 v2 u1 u2 → 0 < norm3 u1 ∧ 0 < norm3 u2) →
      ∃ s' v1' v2' G kShrink steps cycles,
        GuardedRuns regions s s' steps cycles ∧
        BasisFrame s' (pcAt retIdx) a1 v1' v2' v3 (norm3 v1') (norm3 v2') n3 mem ∧
        SameSpan2 v1 v2 v1' v2' ∧
        0 < norm3 v1' ∧ norm3 v1' ≤ norm3 v2' ∧
        norm3 v1' ≤ min (norm3 v1) (norm3 v2) ∧
        norm3 v2' ≤ max (norm3 v1) (norm3 v2) ∧
        2 * |dot3 v1' v2'| ≤ norm3 v1' ∧
        (3 : Int) ^ kShrink * norm3 v1' ≤ max (norm3 v1) (norm3 v2) ∧
        (norm3 v1 ≤ norm3 v2 → 2 * |dot3 v1 v2| ≤ norm3 v1 →
          v1' = v1 ∧ v2' = v2 ∧ G = 0 ∧ kShrink = 0) ∧
        G ≤ (if preRed then 1 else 2) + kShrink ∧
        steps ≤ cycles ∧
        cycles ≤ 36 + 53 * G := by
  induction bound with
  | zero =>
    intro s v1 v2 _ hle _ _ hn1 _ _ _ _ _
    omega
  | succ bound ih =>
    intro s v1 v2 preRed hle hframe ha7 hn1 hn2 hn1_le hn2_le hpre hpos_span
    have hsw := g2_swap_step (regions := regions) hframe ha7 hn1_le hn2_le
    have hord : ∃ s1 u1 u2 c_sw,
        GuardedRuns regions s s1 c_sw c_sw ∧
        BasisFrame s1 (pcAt 153) a1 u1 u2 v3 (norm3 u1) (norm3 u2) n3 mem ∧
        s1.getReg .x17 = pcAt retIdx ∧
        SameSpan2 v1 v2 u1 u2 ∧
        norm3 u1 = min (norm3 v1) (norm3 v2) ∧
        norm3 u2 = max (norm3 v1) (norm3 v2) ∧
        (norm3 v1 ≤ norm3 v2 → u1 = v1 ∧ u2 = v2) ∧
        (preRed = true → 2 * |dot3 u1 u2| ≤ norm3 u2) ∧
        c_sw ≤ 13 := by
      by_cases hlt : norm3 v2 < norm3 v1
      · simp only [hlt, ↓reduceIte] at hsw
        obtain ⟨s1, hr1, hf1, ha7_1⟩ := hsw
        refine ⟨s1, v2, v1, 13, hr1, hf1, ha7_1, (SameSpan2.refl v1 v2).swap,
          by omega, by omega, fun hle => absurd hlt (not_lt.mpr hle), ?_, le_rfl⟩
        intro hp; rw [dot3_comm]; have := hpre hp; omega
      · simp only [hlt, ↓reduceIte] at hsw
        obtain ⟨s1, hr1, hf1, ha7_1⟩ := hsw
        refine ⟨s1, v1, v2, 1, hr1, hf1, ha7_1, SameSpan2.refl v1 v2,
          by omega, by omega, fun _ => ⟨rfl, rfl⟩, ?_, by decide⟩
        intro hp; have := hpre hp; omega
    obtain ⟨s1, u1, u2, c_sw, hr_sw, hf1, ha7_1, hspan1, hu1_eq, hu2_eq, hno_sw, hpre_u, hcsw_le⟩ := hord
    have hu1_pos : 0 < norm3 u1 := by omega
    have hu2_pos : 0 < norm3 u2 := by omega
    have hu1_le : norm3 u1 ≤ M0_max := by omega
    have hu2_le : norm3 u2 ≤ M0_max := by omega
    have hbody := g2_ordered_step (regions := regions) hret hf1 ha7_1 hu1_pos hu1_le hu2_le
    set q := roundTZ (dot3 u1 u2) (norm3 u1)
    by_cases hq0 : q = 0
    · simp only [hq0, ↓reduceIte] at hbody
      obtain ⟨s', hr_b, hf'⟩ := hbody
      have hg12 : 2 * |dot3 u1 u2| ≤ norm3 u1 := (roundTZ_eq_zero_iff hu1_pos).mp hq0
      refine ⟨s', u1, u2, 0, 0, c_sw + 17, c_sw + 23, hr_sw.thenDo hr_b, hf', hspan1,
        hu1_pos, by omega, by omega, by omega, hg12, by rw [pow_zero, one_mul]; omega,
        fun h12 _ => ⟨(hno_sw h12).1, (hno_sw h12).2, rfl, rfl⟩,
        by cases preRed <;> simp, by omega, by omega⟩
    · simp only [hq0, ↓reduceIte] at hbody
      obtain ⟨s2, hr_b, hf2, ha7_2⟩ := hbody
      have hnot_red : ¬(norm3 v1 ≤ norm3 v2 ∧ 2 * |dot3 v1 v2| ≤ norm3 v1) := by
        rintro ⟨h12, hd12⟩
        obtain ⟨rfl, rfl⟩ := hno_sw h12
        exact hq0 ((roundTZ_eq_zero_iff hu1_pos).mpr hd12)
      set u2' := subMul3 u2 q u1
      have hspan2 : SameSpan2 v1 v2 u1 u2' := hspan1.subMul21 q
      have hu2'_pos : 0 < norm3 u2' := (hpos_span u1 u2' hspan2).2
      have hu2'_lt : norm3 u2' < norm3 u2 := by
        have hlt := norm3_subMul3_lt hu1_pos (by rw [dot3_comm]; exact hq0)
        rw [dot3_comm] at hlt; exact hlt
      have hu2'_le : norm3 u2' ≤ M0_max := by omega
      have hdot_u1_u2' : 2 * |dot3 u1 u2'| ≤ norm3 u1 := by
        have : dot3 u1 u2' = dot3 u1 u2 - q * norm3 u1 := by
          dsimp only [u2']; rw [dot3_subMul3_right]; rfl
        rw [this]; exact roundTZ_rem_bound hu1_pos
      have hpos_span2 : ∀ w1 w2, SameSpan2 u1 u2' w1 w2 → 0 < norm3 w1 ∧ 0 < norm3 w2 :=
        fun w1 w2 hw => hpos_span w1 w2 (hspan2.trans hw)
      by_cases hterm_next : norm3 u1 ≤ norm3 u2'
      · have hsw2 := g2_swap_step (regions := regions) hf2 ha7_2 hu1_le hu2'_le
        simp only [show ¬(norm3 u2' < norm3 u1) by omega, ↓reduceIte] at hsw2
        obtain ⟨s3, hr3, hf3, ha7_3⟩ := hsw2
        have hbody2 := g2_ordered_step (regions := regions) hret hf3 ha7_3 hu1_pos hu1_le hu2'_le
        have hq2_0 : roundTZ (dot3 u1 u2') (norm3 u1) = 0 :=
          (roundTZ_eq_zero_iff hu1_pos).mpr hdot_u1_u2'
        simp only [hq2_0, ↓reduceIte] at hbody2
        obtain ⟨s', hr4, hf'⟩ := hbody2
        refine ⟨s', u1, u2', 1, 0, c_sw + 28 + 1 + 17, c_sw + 40 + 1 + 23,
          hr_sw.thenDo hr_b |>.thenDo hr3 |>.thenDo hr4, hf', hspan2,
          hu1_pos, hterm_next, by omega, by omega, hdot_u1_u2', by rw [pow_zero, one_mul]; omega,
          fun h12 hd12 => absurd ⟨h12, hd12⟩ hnot_red,
          by cases preRed <;> simp, by omega, by omega⟩
      · have hu2'_lt_u1 : norm3 u2' < norm3 u1 := not_le.mp hterm_next
        have hle_next : (norm3 u1 + norm3 u2').toNat ≤ bound := by omega
        have hpre_next : true = true → 2 * |dot3 u1 u2'| ≤ max (norm3 u1) (norm3 u2') := by
          intro _; omega
        obtain ⟨s', v1', v2', G', kS', st', cyc', hrun', hf', hspan', hv1'_pos, hv12',
                hv1'_min, hv2'_max, hg12', h3pow', _, hG'_le, hst_le, hcyc_le⟩ :=
          ih s2 u1 u2' true hle_next hf2 ha7_2 hu1_pos hu2'_pos hu1_le hu2'_le hpre_next hpos_span2
        have hmax_next : max (norm3 u1) (norm3 u2') = norm3 u1 := by omega
        rw [hmax_next] at h3pow'
        cases preRed with
        | false =>
          refine ⟨s', v1', v2', G' + 1, kS', (c_sw + 28) + st', (c_sw + 40) + cyc',
            (hr_sw.thenDo hr_b).thenDo hrun', hf', hspan2.trans hspan',
            hv1'_pos, hv12', by omega, by omega, hg12', h3pow'.trans (by omega),
            fun h12 hd12 => absurd ⟨h12, hd12⟩ hnot_red,
            by simp only [Bool.false_eq_true, ↓reduceIte] at *; omega, by omega, by omega⟩
        | true =>
          have hpre_dot : 2 * |dot3 u1 u2| ≤ norm3 u2 := hpre_u rfl
          have hq_ge2 : 2 ≤ |q| := by
            by_contra hlt2
            have hq_unit : |q| = 1 := by
              have : 0 < |q| := abs_pos.mpr hq0
              omega
            have hnorm_u2' : norm3 u2' = norm3 u2 - 2 * q * dot3 u1 u2 + q ^ 2 * norm3 u1 := by
              dsimp only [u2']; rw [norm3_subMul3, dot3_comm]
            have hq2_eq : q ^ 2 = 1 := by rw [← sq_abs q, hq_unit]; norm_num
            have h2q : 2 * q * dot3 u1 u2 ≤ norm3 u2 := by
              have h1 := two_abs_le_iff.mp hpre_dot
              rcases abs_eq (by norm_num : (0 : Int) ≤ 1) |>.mp hq_unit with h | h <;>
                rw [h] <;> linarith
            rw [hq2_eq, one_mul] at hnorm_u2'
            linarith
          have h3_drop : 3 * norm3 u1 < norm3 u2 := by
            have := (roundTZ_ge_two_iff hu1_pos).mp hq_ge2
            linarith
          have h3pow_new : (3 : Int) ^ (kS' + 1) * norm3 v1' ≤ max (norm3 v1) (norm3 v2) := by
            calc (3 : Int) ^ (kS' + 1) * norm3 v1'
                = 3 * ((3 : Int) ^ kS' * norm3 v1') := by rw [pow_succ]; ring
              _ ≤ 3 * norm3 u1 := by linarith
              _ ≤ norm3 u2 := h3_drop.le
              _ = max (norm3 v1) (norm3 v2) := hu2_eq
          refine ⟨s', v1', v2', G' + 1, kS' + 1, (c_sw + 28) + st', (c_sw + 40) + cyc',
            (hr_sw.thenDo hr_b).thenDo hrun', hf', hspan2.trans hspan',
            hv1'_pos, hv12', by omega, by omega, hg12', h3pow_new,
            fun h12 hd12 => absurd ⟨h12, hd12⟩ hnot_red,
            by simp only [↓reduceIte] at *; omega, by omega, by omega⟩

/-- Full specification of `gauss2d` (starting at index `139`, returning to `retIdx`). -/
theorem gauss2d_spec {regions : MemoryRegions} {s : State} {a1 : Word}
    {v1 v2 v3 : Vec3} {n3 : Int} {mem : Word → Word} {retIdx : Nat}
    (hret : retIdx < 182)
    (hframe : BasisFrame s (pcAt 139) a1 v1 v2 v3 (norm3 v1) (norm3 v2) n3 mem)
    (hra : s.getReg .x1 = pcAt retIdx)
    (hn1 : 0 < norm3 v1) (hn2 : 0 < norm3 v2)
    (hn1_le : norm3 v1 ≤ M0_max) (hn2_le : norm3 v2 ≤ M0_max)
    (preRed : Bool)
    (hpre : preRed = true → 2 * |dot3 v1 v2| ≤ max (norm3 v1) (norm3 v2))
    (hpos_span : ∀ u1 u2, SameSpan2 v1 v2 u1 u2 → 0 < norm3 u1 ∧ 0 < norm3 u2) :
    ∃ s' v1' v2' G kShrink steps cycles,
      GuardedRuns regions s s' steps cycles ∧
      BasisFrame s' (pcAt retIdx) a1 v1' v2' v3 (norm3 v1') (norm3 v2') n3 mem ∧
      SameSpan2 v1 v2 v1' v2' ∧
      0 < norm3 v1' ∧ norm3 v1' ≤ norm3 v2' ∧
      norm3 v1' ≤ min (norm3 v1) (norm3 v2) ∧
      norm3 v2' ≤ max (norm3 v1) (norm3 v2) ∧
      2 * |dot3 v1' v2'| ≤ norm3 v1' ∧
      (3 : Int) ^ kShrink * norm3 v1' ≤ max (norm3 v1) (norm3 v2) ∧
      (norm3 v1 ≤ norm3 v2 → 2 * |dot3 v1 v2| ≤ norm3 v1 →
        v1' = v1 ∧ v2' = v2 ∧ G = 0 ∧ kShrink = 0) ∧
      G ≤ (if preRed then 1 else 2) + kShrink ∧
      steps ≤ cycles ∧
      cycles ≤ 37 + 53 * G := by
  have r1 := step_mv (regions := regions) (by decide) hframe.pc_eq rfl hra
  set s1 := (s.setReg .x17 (pcAt retIdx)).setPC (pcAt 140)
  have hf1 : BasisFrame s1 (pcAt 140) a1 v1 v2 v3 (norm3 v1) (norm3 v2) n3 mem :=
    hframe.of_pres rfl (fun r hr => by fin_cases hr <;> simp [s1]) (fun _ => by simp [s1])
  obtain ⟨s', v1', v2', G, kS, st, cyc, hrun, hf', hspan, h1p, h12, hmin, hmax, hg12, h3p,
          hshort, hG, hst, hcyc⟩ :=
    g2_loop_spec hret (norm3 v1 + norm3 v2).toNat s1 v1 v2 preRed le_rfl hf1 (by simp [s1])
      hn1 hn2 hn1_le hn2_le hpre hpos_span
  exact ⟨s', v1', v2', G, kS, 1 + st, 1 + cyc, r1.thenDo hrun, hf', hspan, h1p, h12,
    hmin, hmax, hg12, h3p, hshort, hG, by omega, by omega⟩

end HermiteSVP.Dim3
