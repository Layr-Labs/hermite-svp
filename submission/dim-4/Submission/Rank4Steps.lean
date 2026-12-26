import Submission.Rank4Image
import Submission.BitVec64

/-! Exact-image execution combinators for the rank-four candidate.
Adapted from the accepted dim-3 program and execution helpers.
Each fetch is checked against the actual candidate, not an instruction model. -/
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64 RiscvCandidate
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_add W64_neg W64_sub W64_mul W64_zero W64_slt_iff W64_srli_1 W64_rv64_div W64_signExtend12_neg1 roundTZ)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev pcAt (idx : Nat) : Word := BitVec.ofNat 64 (0x1000 + 4 * idx)
abbrev expectedInstr (idx : Nat) : Option Instruction := (image.code[idx]?).bind decodeInstruction
theorem fetch_at (state : State) (idx : Nat) (hidx : idx < 755)
    (hpc : state.pc = pcAt idx) (instr : Instruction) (heq : expectedInstr idx = some instr) :
    fetch image state = some instr :=
  fetch_of_code image state idx instr (by omega) hpc heq
/-- A block runs for `steps` ordinary instructions and charges `cycles` modeled cycles. -/
def GuardedRuns (regions : MemoryRegions) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (state : State) :
    GuardedRuns regions state state 0 0 := by
  intro fuel; simp [charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {start middle finish : State}
    {s1 c1 s2 c2 : Nat}
    (h1 : GuardedRuns regions start middle s1 c1)
    (h2 : GuardedRuns regions middle finish s2 c2) :
    GuardedRuns regions start finish (s1 + s2) (c1 + c2) := by
  intro fuel
  rw [Nat.add_assoc, h1, h2, charge_add]

theorem execute_allowed_step (regions : MemoryRegions) (instruction : Instruction)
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

theorem GuardedRuns.ordinary {regions : MemoryRegions} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions state next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions instruction state next fuel fetched allowed stepped

theorem GuardedRuns.halt_success {regions : MemoryRegions} {start finish : State}
    {steps cycles : Nat} (run : GuardedRuns regions start finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute image (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run]
  have hhalt : execute image (extra + 1) finish (some regions) =
      { exit := .success, state := finish, cycles := 1 } := by
    simp [execute, fetched, halt, status]
  rw [hhalt]; rfl

theorem pcAt_add_four (idx : Nat) (_h : idx < 755) :
    pcAt idx + 4 = pcAt (idx + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [pcAt]; omega

theorem jalr_pcAt (idx : Nat) (h : idx < 755) :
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
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.ADDI rd rs1 imm)))
    (hv1 : s.getReg rs1 = v1) :
    GuardedRuns regions s ((s.setReg rd (v1 + signExtend12 imm)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4)) = _
  rw [hv1, hpc, pcAt_add_four idx hidx]

theorem step_mv {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {v1 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.ADDI rd rs1 0)))
    (hv1 : s.getReg rs1 = v1) :
    GuardedRuns regions s ((s.setReg rd v1).setPC (pcAt (idx + 1))) 1 1 := by
  have h := step_addi (regions := regions) hidx hpc hexp hv1
  rwa [show signExtend12 0 = 0#64 by decide, BitVec.add_zero] at h

theorem step_add {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.ADD rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (v1 + v2)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_sub {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SUB rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (v1 - v2)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 - s.getReg rs2)).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_mul {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.MUL rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (v1 * v2)).setPC (pcAt (idx + 1))) 1 2 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 * s.getReg rs2)).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_div {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.DIV rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (rv64_div v1 v2)).setPC (pcAt (idx + 1))) 1 4 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (rv64_div (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_srli {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    {sh : BitVec 6} {v1 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SRLI rd rs1 sh)))
    (hv1 : s.getReg rs1 = v1) :
    GuardedRuns regions s ((s.setReg rd (v1 >>> sh.toNat)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 >>> sh.toNat)).setPC (s.pc + 4)) = _
  rw [hv1, hpc, pcAt_add_four idx hidx]

theorem step_srai {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    {sh : BitVec 6} {v1 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SRAI rd rs1 sh)))
    (hv1 : s.getReg rs1 = v1) :
    GuardedRuns regions s ((s.setReg rd (BitVec.sshiftRight v1 sh.toNat)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (BitVec.sshiftRight (s.getReg rs1) sh.toNat)).setPC (s.pc + 4)) = _
  rw [hv1, hpc, pcAt_add_four idx hidx]

theorem step_xor {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.XOR rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (v1 ^^^ v2)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 ^^^ s.getReg rs2)).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_jal {regions : MemoryRegions} {s : State} {idx : Nat} {rd : Reg}
    {off : BitVec 21} {target : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.JAL rd off)))
    (htgt : pcAt idx + signExtend21 off = target) :
    GuardedRuns regions s ((s.setReg rd (pcAt (idx + 1))).setPC target) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.pc + 4)).setPC (s.pc + signExtend21 off)) = _
  rw [hpc, pcAt_add_four idx hidx, htgt]

theorem step_j {regions : MemoryRegions} {s : State} {idx : Nat}
    {off : BitVec 21} {target : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.JAL .x0 off)))
    (htgt : pcAt idx + signExtend21 off = target) :
    GuardedRuns regions s (s.setPC target) 1 1 :=
  step_jal hidx hpc hexp htgt

theorem step_jalr_ret {regions : MemoryRegions} {s : State} {idx retIdx : Nat} {rs1 : Reg}
    (hidx : idx < 755) (hret : retIdx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.JALR .x0 rs1 0)))
    (hra : s.getReg rs1 = pcAt retIdx) :
    GuardedRuns regions s (s.setPC (pcAt retIdx)) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg .x0 (s.pc + 4)).setPC ((s.getReg rs1 + signExtend12 0) &&& ~~~1#64)) = _
  rw [setReg_x0_eq, hra, jalr_pcAt retIdx hret]

theorem step_beq_true {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13} {target : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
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
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BEQ rs1 rs2 off)))
    (hcond : (s.getReg rs1 == s.getReg rs2) = false) :
    GuardedRuns regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if (s.getReg rs1 == s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_neg (by decide), hpc, pcAt_add_four idx hidx]

theorem step_bne_true {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13} {target : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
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
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BNE rs1 rs2 off)))
    (hcond : (s.getReg rs1 != s.getReg rs2) = false) :
    GuardedRuns regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if (s.getReg rs1 != s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_neg (by decide), hpc, pcAt_add_four idx hidx]

theorem step_blt_true {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13} {target : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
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
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BLT rs1 rs2 off)))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false) :
    GuardedRuns regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_neg (by decide), hpc, pcAt_add_four idx hidx]

theorem step_bge_true {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg}
    {off : BitVec 13} {target : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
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
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.BGE rs1 rs2 off)))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true) :
    GuardedRuns regions s (s.setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some (if ¬ BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [hcond, if_neg (by decide), hpc, pcAt_add_four idx hidx]

theorem step_ld {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {off : BitVec 12}
    {addr : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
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
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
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


theorem step_or {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.OR rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (v1 ||| v2)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd ((s.getReg rs1) ||| (s.getReg rs2))).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_slt {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SLT rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd ((if v1.slt v2 then 1 else 0))).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd ((if (s.getReg rs1).slt (s.getReg rs2) then 1 else 0))).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_sltu {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SLTU rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd ((if v1.ult v2 then 1 else 0))).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd ((if (s.getReg rs1).ult (s.getReg rs2) then 1 else 0))).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_divu {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg} {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.DIVU rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (rv64_divu v1 v2)).setPC (pcAt (idx + 1))) 1 4 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (rv64_divu (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]
theorem step_slli {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    {sh : BitVec 6} {v1 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.SLLI rd rs1 sh)))
    (hv1 : s.getReg rs1 = v1) :
    GuardedRuns regions s ((s.setReg rd (v1 <<< sh.toNat)).setPC (pcAt (idx + 1))) 1 1 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (s.getReg rs1 <<< sh.toNat)).setPC (s.pc + 4)) = _
  rw [hv1, hpc, pcAt_add_four idx hidx]


end HermiteSVP.Rank4Research
