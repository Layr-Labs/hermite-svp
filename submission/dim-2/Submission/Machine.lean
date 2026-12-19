import Submission.Input
import Submission.Iterations

namespace HermiteSVP.Gauss37

open Riscv RiscvCandidate RiscvZkvm.Rv64

/-- 37-instruction unsorted-entry branchless-`q` RV64IM 2D Gauss reduction kernel.
`W = 502` cycles, `S = 3744` bits, `γ = 87967528 / 81863009 ≈ 1.074569931823542`. -/
def image : Image := ⟨[
  0x00853303, --  0: 0x1000 ld   x6, 8(x10)
  0x06d60e63, --  1: 0x1004 beq  x12, x13, 124  (-> 0x1080)
  0x01053903, --  2: 0x1008 ld   x18, 16(x10)
  0x01853383, --  3: 0x100c ld   x7, 24(x10)
  0x02053983, --  4: 0x1010 ld   x19, 32(x10)
  0x02630a33, --  5: 0x1014 mul  x20, x6, x6
  0x02738c33, --  6: 0x1018 mul  x24, x7, x7
  0x018a0a33, --  7: 0x101c add  x20, x20, x24
  0x03230b33, --  8: 0x1020 mul  x22, x6, x18
  0x03338c33, --  9: 0x1024 mul  x24, x7, x19
  0x018b0b33, -- 10: 0x1028 add  x22, x22, x24
  0x001b1c13, -- 11: 0x102c slli x24, x22, 1
  0x034c4bb3, -- 12: 0x1030 div  x23, x24, x20
  0x01702c33, -- 13: 0x1034 slt  x24, x0, x23
  0x018b8bb3, -- 14: 0x1038 add  x23, x23, x24
  0x401bdb93, -- 15: 0x103c srai x23, x23, 1
  0x026b8c33, -- 16: 0x1040 mul  x24, x23, x6
  0x41890933, -- 17: 0x1044 sub  x18, x18, x24
  0x027b8c33, -- 18: 0x1048 mul  x24, x23, x7
  0x418989b3, -- 19: 0x104c sub  x19, x19, x24
  0x03290ab3, -- 20: 0x1050 mul  x21, x18, x18
  0x03398c33, -- 21: 0x1054 mul  x24, x19, x19
  0x018a8ab3, -- 22: 0x1058 add  x21, x21, x24
  0x034af263, -- 23: 0x105c bgeu x21, x20, 36   (-> 0x1080)
  0x00030c13, -- 24: 0x1060 addi x24, x6, 0
  0x00090313, -- 25: 0x1064 addi x6, x18, 0
  0x000c0913, -- 26: 0x1068 addi x18, x24, 0
  0x00038c13, -- 27: 0x106c addi x24, x7, 0
  0x00098393, -- 28: 0x1070 addi x7, x19, 0
  0x000c0993, -- 29: 0x1074 addi x19, x24, 0
  0x000a8a13, -- 30: 0x1078 addi x20, x21, 0
  0xfa5ff06f, -- 31: 0x107c jal  x0, -92        (-> 0x1020)
  0x0065b023, -- 32: 0x1080 sd   x6, 0(x11)
  0x0075b423, -- 33: 0x1084 sd   x7, 8(x11)
  0x00100293, -- 34: 0x1088 addi x5, x0, 1
  0x00000513, -- 35: 0x108c addi x10, x0, 0
  0x00000073  -- 36: 0x1090 ecall
], []⟩

private abbrev word := BitVec.ofNat 64

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem step_plain {regions : MemoryRegions} {s : State} {idx : Nat} {instr : Instr}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hdec : (image.code[idx]?.bind decodeInstruction) = some (.base instr))
    (hmem : instructionMemoryAllowed (some regions) image s (.base instr) = true)
    (hord : ordinaryStep s (.base instr) = some (execInstrBr s instr)) :
    GuardedRuns regions image s (execInstrBr s instr) 1 (instructionCycles (.base instr)) :=
  GuardedRuns.ordinary (fetch_of_code image s idx (.base instr) hidx hpc hdec) hmem hord

-- Fast register-update helpers that avoid deep whnf expansion of chained execInstrBr
private theorem getReg_setPC (s : State) (p : Word) (r : Reg) :
    (s.setPC p).getReg r = s.getReg r := rfl

private theorem getReg_setReg_eq (s : State) {rd : Reg} (hne : rd ≠ .x0) (v : Word) :
    (s.setReg rd v).getReg rd = v := by
  simp [MachineState.getReg, MachineState.setReg, hne]

private theorem getReg_setReg_ne (s : State) {rd r : Reg} (hne : r ≠ rd) (v : Word) :
    (s.setReg rd v).getReg r = s.getReg r := by
  by_cases h0 : rd = .x0 <;> simp [MachineState.getReg, MachineState.setReg, h0, hne]

private theorem getReg_setReg_x0 (s : State) (v : Word) (r : Reg) :
    (s.setReg .x0 v).getReg r = s.getReg r := by
  simp [MachineState.getReg, MachineState.setReg]

private theorem getMem_setPC (s : State) (p a : Word) :
    (s.setPC p).getMem a = s.getMem a := rfl

private theorem getMem_setReg (s : State) (rd : Reg) (v a : Word) :
    (s.setReg rd v).getMem a = s.getMem a := by
  simp [MachineState.getMem, MachineState.setReg]; split <;> rfl

private theorem exec_bgeu_getReg (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BGEU rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> rfl

private theorem exec_bgeu_pc_taken (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false) :
    (execInstrBr s (.BGEU rs1 rs2 off)).pc = s.pc + signExtend13 off := by
  dsimp only [execInstrBr]; rw [h]; rfl

private theorem exec_bgeu_pc_not_taken (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true) :
    (execInstrBr s (.BGEU rs1 rs2 off)).pc = s.pc + 4 := by
  dsimp only [execInstrBr]; rw [h]; rfl

private theorem exec_beq_getReg (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> rfl

private theorem exec_beq_getMem (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ rs1 rs2 off)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split <;> rfl

private theorem exec_beq_pc_taken (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : (s.getReg rs1 == s.getReg rs2) = true) :
    (execInstrBr s (.BEQ rs1 rs2 off)).pc = s.pc + signExtend13 off := by
  dsimp only [execInstrBr]; rw [h]; rfl

private theorem exec_beq_pc_not_taken (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : (s.getReg rs1 == s.getReg rs2) = false) :
    (execInstrBr s (.BEQ rs1 rs2 off)).pc = s.pc + 4 := by
  dsimp only [execInstrBr]; rw [h]; rfl

private structure AtLoop (outBase : Word) (g : GState) (s : State) : Prop where
  pc : s.pc = 0x1020
  out : s.getReg .x11 = outBase
  ux : s.getReg .x6 = BitVec.ofInt 64 g.u.x
  uy : s.getReg .x7 = BitVec.ofInt 64 g.u.y
  vx : s.getReg .x18 = BitVec.ofInt 64 g.v.x
  vy : s.getReg .x19 = BitVec.ofInt 64 g.v.y
  nu : s.getReg .x20 = BitVec.ofInt 64 g.u.norm

/-- Shared 5-cycle exit block starting at `0x1080`. Stores `x6` to `0(x11)` and `x7` to `8(x11)`,
sets `x5 = 1`, `x10 = 0`, and halts with `.success`. -/
private theorem exit_block {regions : MemoryRegions} {s : State} {outBase : Word}
    (hpc : s.pc = 0x1080) (hout : s.getReg .x11 = outBase)
    (hperm0 : regions.permits image outBase.toNat 8 true = true)
    (hperm1 : regions.permits image (outBase + 8#64).toNat 8 true = true)
    (hacc0 : accessValid outBase 8 = true)
    (hacc1 : accessValid (outBase + 8#64) 8 = true)
    (extra : Nat) :
    let s1 := execInstrBr s (.SD .x11 .x6 0)
    let s2 := execInstrBr s1 (.SD .x11 .x7 8)
    let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
    let s4 := execInstrBr s3 (.ADDI .x10 .x0 0)
    execute image (4 + (extra + 1)) s (some regions) = { exit := .success, state := s4, cycles := 5 } := by
  intro s1 s2 s3 s4
  have pc1 : s1.pc = 0x1084 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1088 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x108c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1090 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have a0 : s.getReg .x11 + signExtend12 0 = outBase := by rw [hout]; exact BitVec.add_zero outBase
  have a1 : s1.getReg .x11 + signExtend12 8 = outBase + 8#64 := by
    change s.getReg .x11 + 8#64 = _; rw [hout]
  have st0 : GuardedRuns regions image s s1 1 1 := by
    apply step_plain (idx := 32) (by decide) hpc rfl
    · change regions.permits image (s.getReg .x11 + signExtend12 0).toNat 8 true = true
      rw [a0]; exact hperm0
    · change (if accessValid (s.getReg .x11 + signExtend12 0) 8 then some s1 else none) = some s1
      rw [a0, hacc0]; rfl
  have st1 : GuardedRuns regions image s1 s2 1 1 := by
    apply step_plain (idx := 33) (by decide) pc1 rfl
    · change regions.permits image (s1.getReg .x11 + signExtend12 8).toNat 8 true = true
      rw [a1]; exact hperm1
    · change (if accessValid (s1.getReg .x11 + signExtend12 8) 8 then some s2 else none) = some s2
      rw [a1, hacc1]; rfl
  have st2 : GuardedRuns regions image s2 s3 1 1 :=
    step_plain (idx := 34) (by decide) pc2 rfl rfl rfl
  have st3 : GuardedRuns regions image s3 s4 1 1 :=
    step_plain (idx := 35) (by decide) pc3 rfl rfl rfl
  have hx5 : s4.getReg .x5 = 1 := by
    dsimp only [s4, s3, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ (by decide), getReg_setPC, getReg_setReg_eq _ (by decide)]
    rfl
  have hx10 : s4.getReg .x10 = 0 := by
    dsimp only [s4, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ (by decide)]
    rfl
  have r4 := st0.thenDo st1 |>.thenDo st2 |>.thenDo st3
  exact r4.halt_success (fetch_of_code image s4 36 (.base .ECALL) (by decide) pc4 rfl)
    hx5 hx10 extra

/-- One iteration of the main Gauss loop (`0x1020..0x105c`, plus `0x1060..0x107c` if nonterminal). -/
private theorem loop_round {regions : MemoryRegions} {outBase : Word} {g : GState} {s : State}
    (hat : AtLoop outBase g s)
    (hupos : 0 < g.u.norm) (hu_lt : g.u.norm < 2 ^ 35) (hv_lt : g.v.norm < 2 ^ 35) :
    if g.done then
      ∃ finish, GuardedRuns regions image s finish 16 25 ∧
        finish.pc = 0x1080 ∧ finish.getReg .x11 = outBase ∧
        finish.getReg .x6 = BitVec.ofInt 64 g.u.x ∧
        finish.getReg .x7 = BitVec.ofInt 64 g.u.y
    else
      ∃ next, GuardedRuns regions image s next 24 33 ∧ AtLoop outBase g.step next := by
  -- Use `set` with opaque stepping lemmas to avoid expanding nested execInstrBr terms
  set s1  := execInstrBr s   (.MUL  .x22 .x6  .x18) with hs1
  set s2  := execInstrBr s1  (.MUL  .x24 .x7  .x19) with hs2
  set s3  := execInstrBr s2  (.ADD  .x22 .x22 .x24) with hs3
  set s4  := execInstrBr s3  (.SLLI .x24 .x22 1)    with hs4
  set s5  := execInstrBr s4  (.DIV  .x23 .x24 .x20) with hs5
  set s6  := execInstrBr s5  (.SLT  .x24 .x0  .x23) with hs6
  set s7  := execInstrBr s6  (.ADD  .x23 .x23 .x24) with hs7
  set s8  := execInstrBr s7  (.SRAI .x23 .x23 1)    with hs8
  set s9  := execInstrBr s8  (.MUL  .x24 .x23 .x6)  with hs9
  set s10 := execInstrBr s9  (.SUB  .x18 .x18 .x24) with hs10
  set s11 := execInstrBr s10 (.MUL  .x24 .x23 .x7)  with hs11
  set s12 := execInstrBr s11 (.SUB  .x19 .x19 .x24) with hs12
  set s13 := execInstrBr s12 (.MUL  .x21 .x18 .x18) with hs13
  set s14 := execInstrBr s13 (.MUL  .x24 .x19 .x19) with hs14
  set s15 := execInstrBr s14 (.ADD  .x21 .x21 .x24) with hs15
  set s16 := execInstrBr s15 (.BGEU .x21 .x20 36)   with hs16

  have pc0 : s.pc   = 0x1020 := hat.pc
  have pc1 : s1.pc  = 0x1024 := by rw [hs1]; change s.pc + 4 = _; rw [pc0]; rfl
  have pc2 : s2.pc  = 0x1028 := by rw [hs2]; change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc  = 0x102c := by rw [hs3]; change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc  = 0x1030 := by rw [hs4]; change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc  = 0x1034 := by rw [hs5]; change s4.pc + 4 = _; rw [pc4]; rfl
  have pc6 : s6.pc  = 0x1038 := by rw [hs6]; change s5.pc + 4 = _; rw [pc5]; rfl
  have pc7 : s7.pc  = 0x103c := by rw [hs7]; change s6.pc + 4 = _; rw [pc6]; rfl
  have pc8 : s8.pc  = 0x1040 := by rw [hs8]; change s7.pc + 4 = _; rw [pc7]; rfl
  have pc9 : s9.pc  = 0x1044 := by rw [hs9]; change s8.pc + 4 = _; rw [pc8]; rfl
  have pc10 : s10.pc = 0x1048 := by rw [hs10]; change s9.pc + 4 = _; rw [pc9]; rfl
  have pc11 : s11.pc = 0x104c := by rw [hs11]; change s10.pc + 4 = _; rw [pc10]; rfl
  have pc12 : s12.pc = 0x1050 := by rw [hs12]; change s11.pc + 4 = _; rw [pc11]; rfl
  have pc13 : s13.pc = 0x1054 := by rw [hs13]; change s12.pc + 4 = _; rw [pc12]; rfl
  have pc14 : s14.pc = 0x1058 := by rw [hs14]; change s13.pc + 4 = _; rw [pc13]; rfl
  have pc15 : s15.pc = 0x105c := by rw [hs15]; change s14.pc + 4 = _; rw [pc14]; rfl

  have r1  : GuardedRuns regions image s   s1  1 2 := step_plain (idx := 8)  (by decide) pc0  rfl rfl rfl
  have r2  : GuardedRuns regions image s1  s2  1 2 := step_plain (idx := 9)  (by decide) pc1  rfl rfl rfl
  have r3  : GuardedRuns regions image s2  s3  1 1 := step_plain (idx := 10) (by decide) pc2  rfl rfl rfl
  have r4  : GuardedRuns regions image s3  s4  1 1 := step_plain (idx := 11) (by decide) pc3  rfl rfl rfl
  have r5  : GuardedRuns regions image s4  s5  1 4 := step_plain (idx := 12) (by decide) pc4  rfl rfl rfl
  have r6  : GuardedRuns regions image s5  s6  1 1 := step_plain (idx := 13) (by decide) pc5  rfl rfl rfl
  have r7  : GuardedRuns regions image s6  s7  1 1 := step_plain (idx := 14) (by decide) pc6  rfl rfl rfl
  have r8  : GuardedRuns regions image s7  s8  1 1 := step_plain (idx := 15) (by decide) pc7  rfl rfl rfl
  have r9  : GuardedRuns regions image s8  s9  1 2 := step_plain (idx := 16) (by decide) pc8  rfl rfl rfl
  have r10 : GuardedRuns regions image s9  s10 1 1 := step_plain (idx := 17) (by decide) pc9  rfl rfl rfl
  have r11 : GuardedRuns regions image s10 s11 1 2 := step_plain (idx := 18) (by decide) pc10 rfl rfl rfl
  have r12 : GuardedRuns regions image s11 s12 1 1 := step_plain (idx := 19) (by decide) pc11 rfl rfl rfl
  have r13 : GuardedRuns regions image s12 s13 1 2 := step_plain (idx := 20) (by decide) pc12 rfl rfl rfl
  have r14 : GuardedRuns regions image s13 s14 1 2 := step_plain (idx := 21) (by decide) pc13 rfl rfl rfl
  have r15 : GuardedRuns regions image s14 s15 1 1 := step_plain (idx := 22) (by decide) pc14 rfl rfl rfl
  have r16 : GuardedRuns regions image s15 s16 1 1 := step_plain (idx := 23) (by decide) pc15 rfl rfl rfl

  have run16 : GuardedRuns regions image s s16 16 25 :=
    r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8
      |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13 |>.thenDo r14
      |>.thenDo r15 |>.thenDo r16

  -- Step-by-step register preservation lemmas (instant, O(1) each!)
  have keep_base (r : Reg) (hr : r ≠ .x22 ∧ r ≠ .x24 ∧ r ≠ .x23 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x21) :
      s15.getReg r = s.getReg r := by
    have h1 : s1.getReg r = s.getReg r := by rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1]
    have h2 : s2.getReg r = s1.getReg r := by rw [hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1]
    have h3 : s3.getReg r = s2.getReg r := by rw [hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1]
    have h4 : s4.getReg r = s3.getReg r := by rw [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1]
    have h5 : s5.getReg r = s4.getReg r := by rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1]
    have h6 : s6.getReg r = s5.getReg r := by rw [hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1]
    have h7 : s7.getReg r = s6.getReg r := by rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1]
    have h8 : s8.getReg r = s7.getReg r := by rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1]
    have h9 : s9.getReg r = s8.getReg r := by rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1]
    have h10 : s10.getReg r = s9.getReg r := by rw [hs10, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.1]
    have h11 : s11.getReg r = s10.getReg r := by rw [hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1]
    have h12 : s12.getReg r = s11.getReg r := by rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.2.1]
    have h13 : s13.getReg r = s12.getReg r := by rw [hs13, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.2.2]
    have h14 : s14.getReg r = s13.getReg r := by rw [hs14, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1]
    have h15 : s15.getReg r = s14.getReg r := by rw [hs15, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.2.2]
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]

  have hdot_bound : |g.u.dot g.v| < 2 ^ 35 := Vec2.abs_dot_lt (by decide) hu_lt hv_lt
  rw [abs_lt] at hdot_bound

  have v1_x22 : s1.getReg .x22 = BitVec.ofInt 64 (g.u.x * g.v.x) := by
    rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), hat.ux, hat.vx, ← BitVec.ofInt_mul]
  have v2_x22 : s2.getReg .x22 = BitVec.ofInt 64 (g.u.x * g.v.x) := by
    rw [hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v1_x22]
  have v2_x24 : s2.getReg .x24 = BitVec.ofInt 64 (g.u.y * g.v.y) := by
    have h1y : s1.getReg .x7 = s.getReg .x7 := by rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide)]
    have h1v : s1.getReg .x19 = s.getReg .x19 := by rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide)]
    rw [hs2, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), h1y, h1v, hat.uy, hat.vy, ← BitVec.ofInt_mul]
  have v3_x22 : s3.getReg .x22 = BitVec.ofInt 64 (g.u.dot g.v) := by
    rw [hs3, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v2_x22, v2_x24, ← BitVec.ofInt_add]
    rfl
  have v4_x24 : s4.getReg .x24 = BitVec.ofInt 64 (2 * g.u.dot g.v) := by
    rw [hs4, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v3_x22]
    exact ofInt_slli1 _
  have v4_x20 : s4.getReg .x20 = BitVec.ofInt 64 g.u.norm := by
    rw [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), hat.nu]

  set m := (2 * g.u.dot g.v).tdiv g.u.norm
  have hm_small : -(2 : Int) ^ 36 ≤ m ∧ m ≤ (2 : Int) ^ 36 := by
    constructor
    · by_cases h0 : 0 ≤ 2 * g.u.dot g.v
      · have : 0 ≤ m := Int.tdiv_nonneg h0 (by omega); omega
      · have : (-(2 * g.u.dot g.v)).tdiv g.u.norm ≤ -(2 * g.u.dot g.v) :=
          Int.tdiv_le_self g.u.norm (by omega)
        rw [Int.neg_tdiv] at this; omega
    · by_cases h0 : 0 ≤ 2 * g.u.dot g.v
      · have : m ≤ 2 * g.u.dot g.v := Int.tdiv_le_self g.u.norm h0; omega
      · have : 0 ≤ (-(2 * g.u.dot g.v)).tdiv g.u.norm := Int.tdiv_nonneg (by omega) (by omega)
        rw [Int.neg_tdiv] at this; omega

  have v5_x23 : s5.getReg .x23 = BitVec.ofInt 64 m := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v4_x24, v4_x20]
    exact ofInt_sdiv (by omega) (by omega) hupos (by omega)
  have v6_x23 : s6.getReg .x23 = BitVec.ofInt 64 m := by
    rw [hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v5_x23]
  have v6_x24 : s6.getReg .x24 = BitVec.ofInt 64 (if 0 < m then 1 else 0) := by
    rw [hs6, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide)]
    have hx0 : s5.getReg .x0 = 0#64 := rfl
    rw [hx0, v5_x23]
    exact ofInt_slt_zero (by omega) (by omega)
  have v7_x23 : s7.getReg .x23 = BitVec.ofInt 64 (m + if 0 < m then 1 else 0) := by
    rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v6_x23, v6_x24, ← BitVec.ofInt_add]
  have v8_x23 : s8.getReg .x23 = BitVec.ofInt 64 g.q := by
    rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v7_x23]
    exact ofInt_srai1 (by split <;> omega) (by split <;> omega)

  have keep_to_8 (r : Reg) (hr : r ≠ .x22 ∧ r ≠ .x24 ∧ r ≠ .x23) : s8.getReg r = s.getReg r := by
    rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2,
        hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2,
        hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2,
        hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1]

  have v9_x24 : s9.getReg .x24 = BitVec.ofInt 64 (g.q * g.u.x) := by
    rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v8_x23,
        keep_to_8 .x6 (by decide), hat.ux, ← BitVec.ofInt_mul]
  have v10_x18 : s10.getReg .x18 = BitVec.ofInt 64 g.v'.x := by
    rw [hs10, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v9_x24,
        hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        keep_to_8 .x18 (by decide), hat.vx, ofInt_sub]
    rfl
  have v10_x23 : s10.getReg .x23 = BitVec.ofInt 64 g.q := by
    rw [hs10, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v8_x23]
  have v11_x24 : s11.getReg .x24 = BitVec.ofInt 64 (g.q * g.u.y) := by
    rw [hs11, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v10_x23,
        hs10, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        keep_to_8 .x7 (by decide), hat.uy, ← BitVec.ofInt_mul]
  have v12_x19 : s12.getReg .x19 = BitVec.ofInt 64 g.v'.y := by
    rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v11_x24,
        hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs10, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        keep_to_8 .x19 (by decide), hat.vy, ofInt_sub]
    rfl
  have v12_x18 : s12.getReg .x18 = BitVec.ofInt 64 g.v'.x := by
    rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v10_x18]
  have v13_x21 : s13.getReg .x21 = BitVec.ofInt 64 (g.v'.x * g.v'.x) := by
    rw [hs13, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v12_x18, ← BitVec.ofInt_mul]
  have v14_x21 : s14.getReg .x21 = BitVec.ofInt 64 (g.v'.x * g.v'.x) := by
    rw [hs14, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v13_x21]
  have v14_x24 : s14.getReg .x24 = BitVec.ofInt 64 (g.v'.y * g.v'.y) := by
    rw [hs14, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
        hs13, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v12_x19, ← BitVec.ofInt_mul]
  have v15_x21 : s15.getReg .x21 = BitVec.ofInt 64 g.v'.norm := by
    rw [hs15, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v14_x21, v14_x24, ← BitVec.ofInt_add]
    congr 1; unfold Vec2.norm; ring
  have v15_x18 : s15.getReg .x18 = BitVec.ofInt 64 g.v'.x := by
    rw [hs15, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs14, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs13, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v12_x18]
  have v15_x19 : s15.getReg .x19 = BitVec.ofInt 64 g.v'.y := by
    rw [hs15, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs14, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs13, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v12_x19]

  have hnv'_le : g.v'.norm ≤ g.v.norm := roundAway_norm_le hupos
  have hnv'_nonneg : 0 ≤ g.v'.norm := g.v'.norm_nonneg

  have v15_x20 : s15.getReg .x20 = BitVec.ofInt 64 g.u.norm :=
    (keep_base .x20 (by decide)).trans hat.nu
  have hult : BitVec.ult (s15.getReg .x21) (s15.getReg .x20) = decide (g.v'.norm < g.u.norm) := by
    rw [v15_x21, v15_x20]
    exact ofInt_ult_iff hnv'_nonneg (by omega) (by omega) (by omega)

  have s16_regs (r : Reg) : s16.getReg r = s15.getReg r := by
    rw [hs16]; exact exec_bgeu_getReg s15 .x21 .x20 36 r

  split
  · rename_i hdone
    have hge : g.u.norm ≤ g.v'.norm := by
      unfold GState.done at hdone; exact of_decide_eq_true hdone
    have hult_f : BitVec.ult (s15.getReg .x21) (s15.getReg .x20) = false := by
      rw [hult]; exact decide_eq_false (by omega)
    have pc16 : s16.pc = 0x1080 := by
      rw [hs16, exec_bgeu_pc_taken s15 .x21 .x20 36 hult_f, pc15]; rfl
    refine ⟨s16, run16, pc16, ?_, ?_, ?_⟩
    · rw [s16_regs, keep_base .x11 (by decide)]; exact hat.out
    · rw [s16_regs, keep_base .x6 (by decide)]; exact hat.ux
    · rw [s16_regs, keep_base .x7 (by decide)]; exact hat.uy
  · rename_i hnd
    have hlt : g.v'.norm < g.u.norm := by
      unfold GState.done at hnd
      simp only [decide_eq_true_eq, not_le] at hnd
      exact hnd
    have hult_t : BitVec.ult (s15.getReg .x21) (s15.getReg .x20) = true := by
      rw [hult]; exact decide_eq_true hlt
    have pc16 : s16.pc = 0x1060 := by
      rw [hs16, exec_bgeu_pc_not_taken s15 .x21 .x20 36 hult_t, pc15]; rfl

    set s17 := execInstrBr s16 (.ADDI .x24 .x6  0) with hs17
    set s18 := execInstrBr s17 (.ADDI .x6  .x18 0) with hs18
    set s19 := execInstrBr s18 (.ADDI .x18 .x24 0) with hs19
    set s20 := execInstrBr s19 (.ADDI .x24 .x7  0) with hs20
    set s21 := execInstrBr s20 (.ADDI .x7  .x19 0) with hs21
    set s22 := execInstrBr s21 (.ADDI .x19 .x24 0) with hs22
    set s23 := execInstrBr s22 (.ADDI .x20 .x21 0) with hs23
    set s24 := execInstrBr s23 (.JAL  .x0  (-92))  with hs24

    have pc17 : s17.pc = 0x1064 := by rw [hs17]; change s16.pc + 4 = _; rw [pc16]; rfl
    have pc18 : s18.pc = 0x1068 := by rw [hs18]; change s17.pc + 4 = _; rw [pc17]; rfl
    have pc19 : s19.pc = 0x106c := by rw [hs19]; change s18.pc + 4 = _; rw [pc18]; rfl
    have pc20 : s20.pc = 0x1070 := by rw [hs20]; change s19.pc + 4 = _; rw [pc19]; rfl
    have pc21 : s21.pc = 0x1074 := by rw [hs21]; change s20.pc + 4 = _; rw [pc20]; rfl
    have pc22 : s22.pc = 0x1078 := by rw [hs22]; change s21.pc + 4 = _; rw [pc21]; rfl
    have pc23 : s23.pc = 0x107c := by rw [hs23]; change s22.pc + 4 = _; rw [pc22]; rfl
    have pc24 : s24.pc = 0x1020 := by
      rw [hs24]; change s23.pc + signExtend21 (-92) = _
      rw [pc23]; decide

    have r17 : GuardedRuns regions image s16 s17 1 1 := step_plain (idx := 24) (by decide) pc16 rfl rfl rfl
    have r18 : GuardedRuns regions image s17 s18 1 1 := step_plain (idx := 25) (by decide) pc17 rfl rfl rfl
    have r19 : GuardedRuns regions image s18 s19 1 1 := step_plain (idx := 26) (by decide) pc18 rfl rfl rfl
    have r20 : GuardedRuns regions image s19 s20 1 1 := step_plain (idx := 27) (by decide) pc19 rfl rfl rfl
    have r21 : GuardedRuns regions image s20 s21 1 1 := step_plain (idx := 28) (by decide) pc20 rfl rfl rfl
    have r22 : GuardedRuns regions image s21 s22 1 1 := step_plain (idx := 29) (by decide) pc21 rfl rfl rfl
    have r23 : GuardedRuns regions image s22 s23 1 1 := step_plain (idx := 30) (by decide) pc22 rfl rfl rfl
    have r24 : GuardedRuns regions image s23 s24 1 1 := step_plain (idx := 31) (by decide) pc23 rfl rfl rfl

    have run24 : GuardedRuns regions image s s24 24 33 :=
      run16.thenDo r17 |>.thenDo r18 |>.thenDo r19 |>.thenDo r20 |>.thenDo r21 |>.thenDo r22
        |>.thenDo r23 |>.thenDo r24

    have s24_regs (r : Reg) : s24.getReg r = s23.getReg r := by
      rw [hs24, execInstrBr, getReg_setPC, getReg_setReg_x0]
    have h_add0 (w : Word) : w + signExtend12 0 = w := BitVec.add_zero w

    have q17_x24 : s17.getReg .x24 = BitVec.ofInt 64 g.u.x := by
      rw [hs17, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), h_add0,
          s16_regs, keep_base .x6 (by decide), hat.ux]
    have q18_x6 : s18.getReg .x6 = BitVec.ofInt 64 g.v'.x := by
      rw [hs18, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), h_add0,
          hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s16_regs, v15_x18]
    have q19_x18 : s19.getReg .x18 = BitVec.ofInt 64 g.u.x := by
      rw [hs19, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), h_add0,
          hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), q17_x24]
    have q20_x24 : s20.getReg .x24 = BitVec.ofInt 64 g.u.y := by
      rw [hs20, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), h_add0,
          hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          s16_regs, keep_base .x7 (by decide), hat.uy]
    have q21_x7 : s21.getReg .x7 = BitVec.ofInt 64 g.v'.y := by
      rw [hs21, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), h_add0,
          hs20, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s16_regs, v15_x19]
    have q22_x19 : s22.getReg .x19 = BitVec.ofInt 64 g.u.y := by
      rw [hs22, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), h_add0,
          hs21, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), q20_x24]
    have q23_x20 : s23.getReg .x20 = BitVec.ofInt 64 g.v'.norm := by
      rw [hs23, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), h_add0,
          hs22, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs21, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs20, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s16_regs, v15_x21]

    refine ⟨s24, run24, ⟨pc24, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [s24_regs,
          hs23, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs22, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs21, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs20, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          s16_regs, keep_base .x11 (by decide), hat.out]
    · rw [s24_regs,
          hs23, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs22, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs21, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs20, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), q18_x6]; rfl
    · rw [s24_regs,
          hs23, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs22, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), q21_x7]; rfl
    · rw [s24_regs,
          hs23, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs22, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs21, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs20, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), q19_x18]; rfl
    · rw [s24_regs,
          hs23, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), q22_x19]; rfl
    · rw [s24_regs, q23_x20]; rfl

/-- Compose `r` nonterminal loop rounds starting from `g0`. -/
private theorem loop_rounds {regions : MemoryRegions} {outBase : Word} {g0 : GState} {s0 : State}
    (hat : AtLoop outBase g0 s0)
    (hdet : g0.u.det g0.v ≠ 0) (hu0 : g0.u.norm < 2 ^ 35) (hv0 : g0.v.norm < 2 ^ 35)
    (r : Nat) (hnd : ∀ j < r, (GState.iter j g0).done = false) :
    ∃ sr, GuardedRuns regions image s0 sr (24 * r) (33 * r) ∧
      AtLoop outBase (GState.iter r g0) sr := by
  induction r with
  | zero => exact ⟨s0, GuardedRuns.zero _ _ _, hat⟩
  | succ k ih =>
    obtain ⟨sk, runk, hatk⟩ := ih (fun j hj => hnd j (by omega))
    have hdetk := GState.det_ne_zero_iter (n := k) hdet
    have hposk := (Vec2.norm_pos_of_det_ne_zero hdetk).1
    have ⟨huk, hvk⟩ := GState.norms_lt_iter (n := k) hdet hu0 hv0
    have hstep := loop_round (regions := regions) hatk hposk huk hvk
    have hndk : (GState.iter k g0).done = false := hnd k (by omega)
    rw [hndk] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    obtain ⟨sk1, run1, hatk1⟩ := hstep
    rw [← GState.iter_succ] at hatk1
    refine ⟨sk1, ?_, hatk1⟩
    simpa only [Nat.mul_succ] using runk.thenDo run1

/-- Dimension-1 execution (`k = 1`, `p ∈ {1, 2}`): 7 cycles. -/
theorem run_k1 {p : Nat} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let result := execute image cycleVal
      (riscvDimensionInitial p image basis spaceVal gammaNum gammaDen)
      (some (dimensionRegions p 1 image spaceVal gammaNum gammaDen))
    result.exit = .success ∧
      HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p 1 gammaNum gammaDen result.state) ∧
      result.cycles ≤ cycleVal := by
  have hload : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image
      (word 0x200008).toNat 8 false = true := by interval_cases p <;> decide
  have hperm0 : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image
      (word 0x200010).toNat 8 true = true := by interval_cases p <;> decide
  have hperm1 : (dimensionRegions p 1 image spaceVal gammaNum gammaDen).permits image
      (word 0x200010 + 8#64).toNat 8 true = true := by interval_cases p <;> decide
  have obase : riscvDimensionOutputBase p 1 = 0x200010 := by interval_cases p <;> decide
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p gammaNum gammaDen = 1 := by interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  set regions := dimensionRegions p 1 image spaceVal gammaNum gammaDen
  set s0 := riscvDimensionInitial p image basis spaceVal gammaNum gammaDen
  set s1 := execInstrBr s0 (.LD .x6 .x10 8) with hs1
  set s2 := execInstrBr s1 (.BEQ .x12 .x13 124) with hs2
  have hout0 : s0.getReg .x11 = word 0x200010 := by
    change word (riscvDimensionOutputBase p 1) = _; rw [obase]
  have ha3 : s0.getReg .x13 = 1#64 := by
    change word (inputLimbs p) = _; rw [iw]
  have st0 : GuardedRuns regions image s0 s1 1 1 := by
    apply step_plain (idx := 0) (by decide) rfl rfl
    · change regions.permits image (word 0x200008).toNat 8 false = true; exact hload
    · change (if accessValid (word 0x200008) 8 then some s1 else none) = some s1
      rw [show accessValid (word 0x200008) 8 = true by decide]; rfl
  have pc1 : s1.pc = 0x1004 := by rw [hs1]; rfl
  have st1 : GuardedRuns regions image s1 s2 1 1 :=
    step_plain (idx := 1) (by decide) pc1 rfl rfl rfl
  have pc2 : s2.pc = 0x1080 := by
    have hx12 : s1.getReg .x12 = 1#64 := by
      rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide)]; rfl
    have hx13 : s1.getReg .x13 = 1#64 := by
      rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), ha3]
    have heq : (s1.getReg .x12 == s1.getReg .x13) = true := by rw [hx12, hx13]; rfl
    rw [hs2, exec_beq_pc_taken s1 .x12 .x13 124 heq, pc1]; rfl
  have hout2 : s2.getReg .x11 = word 0x200010 := by
    rw [hs2, exec_beq_getReg, hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), hout0]
  have hexit := exit_block (regions := regions) pc2 hout2 hperm0 hperm1 (by decide) (by decide) 495
  have hrun := (st0.thenDo st1) (4 + (495 + 1))
  rw [hexit] at hrun
  change (execute image 502 s0 (some regions)).exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis
      (riscvDimensionOutput p 1 gammaNum gammaDen (execute image 502 s0 (some regions)).state) ∧
    (execute image 502 s0 (some regions)).cycles ≤ 502
  rw [show (502 : Nat) = 1 + 1 + (4 + (495 + 1)) by decide, hrun]
  dsimp only [Execution.charge]
  refine ⟨rfl, ?_, by decide⟩
  have hval : s2.getReg .x6 = BitVec.ofInt 64 (basis 0 0) := by
    have hmem := initial_entry image basis (by omega) hp2 (0 : Fin 1) (0 : Fin 1)
    rw [hs2, exec_beq_getReg, hs1, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide)]
    change s0.getMem (word 0x200008) = _
    simpa [DIMENSION_INPUT_BASE] using hmem
  have hout_eq : riscvDimensionOutput p 1 gammaNum gammaDen
      (execInstrBr (execInstrBr (execInstrBr (execInstrBr s2 (.SD .x11 .x6 0)) (.SD .x11 .x7 8))
        (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 0)) = fun _ => basis 0 0 := by
    funext i
    have hi : i.val = 0 := by omega
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, obase, hi,
      Nat.mul_zero]
    have hm : (execInstrBr (execInstrBr (execInstrBr (execInstrBr s2 (.SD .x11 .x6 0)) (.SD .x11 .x7 8))
        (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 0)).getMem (word 0x200010) = BitVec.ofInt 64 (basis 0 0) := by
      dsimp only [execInstrBr]
      rw [getMem_setPC, getMem_setReg, getMem_setPC, getMem_setReg, getMem_setPC,
          readMem_writeMem]
      have ha1 : ((s2.setMem (s2.getReg .x11 + signExtend12 0) (s2.getReg .x6)).setPC (s2.pc + 4)).getReg .x11
          = word 0x200010 := hout2
      rw [ha1, show signExtend12 8 = 8#64 by decide,
          if_neg (by decide : word 0x200010 ≠ word 0x200010 + 8#64),
          getMem_setPC, readMem_writeMem, hout2, show signExtend12 0 = 0#64 by decide,
          BitVec.add_zero, if_pos rfl, hval]
    rw [hm]
    have hbound := input.2 0 0
    rw [hbits] at hbound
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hout_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    have hdet := input.1
    rw [Matrix.det_fin_one] at hdet
    exact hdet this
  · refine ⟨fun _ => 1, fun i => ?_⟩
    fin_cases i; simp
  · unfold HermiteLengthBound
    have hnorm : squaredNorm (fun _ : Fin 1 => basis 0 0) = (basis 0 0) ^ 2 := by simp [squaredNorm]
    rw [hnorm, Matrix.det_fin_one]
    simp only [Nat.cast_one, inv_one, Real.rpow_one, Int.cast_pow, Real.sqrt_sq_eq_abs]
    have hratio : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by norm_num [gammaNum, gammaDen]
    have hnn : (0 : ℝ) ≤ |(basis 0 0 : ℝ)| := abs_nonneg _
    nlinarith

/-- Dimension-2 execution (`k = 2`, `p = 2`): at most 502 cycles, exact Gauss-reduced output. -/
theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let result := execute image cycleVal
      (riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen)
      (some (dimensionRegions 2 2 image spaceVal gammaNum gammaDen))
    result.exit = .success ∧
      HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput 2 2 gammaNum gammaDen result.state) ∧
      result.cycles ≤ cycleVal := by
  have hload0 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      (word 0x200008).toNat 8 false = true := by decide
  have hload1 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      (word 0x200010).toNat 8 false = true := by decide
  have hload2 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      (word 0x200018).toNat 8 false = true := by decide
  have hload3 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      (word 0x200020).toNat 8 false = true := by decide
  have hperm0 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      (word 0x200028).toNat 8 true = true := by decide
  have hperm1 : (dimensionRegions 2 2 image spaceVal gammaNum gammaDen).permits image
      (word 0x200028 + 8#64).toNat 8 true = true := by decide
  set regions := dimensionRegions 2 2 image spaceVal gammaNum gammaDen
  set s0 := riscvDimensionInitial 2 image basis spaceVal gammaNum gammaDen
  let g0 : GState := ⟨basisCol0 basis, basisCol1 basis⟩

  set s1 := execInstrBr s0 (.LD  .x6  .x10 8)   with hs1
  set s2 := execInstrBr s1 (.BEQ .x12 .x13 124) with hs2
  set s3 := execInstrBr s2 (.LD  .x18 .x10 16)  with hs3
  set s4 := execInstrBr s3 (.LD  .x7  .x10 24)  with hs4
  set s5 := execInstrBr s4 (.LD  .x19 .x10 32)  with hs5
  set s6 := execInstrBr s5 (.MUL .x20 .x6  .x6) with hs6
  set s7 := execInstrBr s6 (.MUL .x24 .x7  .x7) with hs7
  set s8 := execInstrBr s7 (.ADD .x20 .x20 .x24) with hs8

  have pc1 : s1.pc = 0x1004 := by rw [hs1]; rfl
  have pc2 : s2.pc = 0x1008 := by
    have hx12 : s1.getReg .x12 = 2#64 := by
      rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide)]; rfl
    have hx13 : s1.getReg .x13 = 1#64 := by
      rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide)]; rfl
    have hne : (s1.getReg .x12 == s1.getReg .x13) = false := by rw [hx12, hx13]; rfl
    rw [hs2, exec_beq_pc_not_taken s1 .x12 .x13 124 hne, pc1]; rfl
  have pc3 : s3.pc = 0x100c := by rw [hs3]; change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1010 := by rw [hs4]; change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1014 := by rw [hs5]; change s4.pc + 4 = _; rw [pc4]; rfl
  have pc6 : s6.pc = 0x1018 := by rw [hs6]; change s5.pc + 4 = _; rw [pc5]; rfl
  have pc7 : s7.pc = 0x101c := by rw [hs7]; change s6.pc + 4 = _; rw [pc6]; rfl
  have pc8 : s8.pc = 0x1020 := by rw [hs8]; change s7.pc + 4 = _; rw [pc7]; rfl

  have s2_regs (r : Reg) : s2.getReg r = s1.getReg r := by
    rw [hs2]; exact exec_beq_getReg s1 .x12 .x13 124 r
  have s2_mem (a : Word) : s2.getMem a = s0.getMem a := by
    rw [hs2, exec_beq_getMem, hs1, execInstrBr, getMem_setPC, getMem_setReg]

  have x10_2 : s2.getReg .x10 = word 0x200000 := by
    rw [s2_regs, hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide)]; rfl
  have x10_3 : s3.getReg .x10 = word 0x200000 := by
    rw [hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), x10_2]
  have x10_4 : s4.getReg .x10 = word 0x200000 := by
    rw [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), x10_3]

  have st0 : GuardedRuns regions image s0 s1 1 1 := by
    apply step_plain (idx := 0) (by decide) rfl rfl
    · change regions.permits image (word 0x200008).toNat 8 false = true; exact hload0
    · change (if accessValid (word 0x200008) 8 then some s1 else none) = some s1
      rw [show accessValid (word 0x200008) 8 = true by decide]; rfl
  have st1 : GuardedRuns regions image s1 s2 1 1 :=
    step_plain (idx := 1) (by decide) pc1 rfl rfl rfl
  have st2 : GuardedRuns regions image s2 s3 1 1 := by
    apply step_plain (idx := 2) (by decide) pc2 rfl
    · change regions.permits image (s2.getReg .x10 + signExtend12 16).toNat 8 false = true
      rw [x10_2]; exact hload1
    · change (if accessValid (s2.getReg .x10 + signExtend12 16) 8 then some s3 else none) = some s3
      rw [x10_2, show accessValid (word 0x200000 + signExtend12 16) 8 = true by decide]; rfl
  have st3 : GuardedRuns regions image s3 s4 1 1 := by
    apply step_plain (idx := 3) (by decide) pc3 rfl
    · change regions.permits image (s3.getReg .x10 + signExtend12 24).toNat 8 false = true
      rw [x10_3]; exact hload2
    · change (if accessValid (s3.getReg .x10 + signExtend12 24) 8 then some s4 else none) = some s4
      rw [x10_3, show accessValid (word 0x200000 + signExtend12 24) 8 = true by decide]; rfl
  have st4 : GuardedRuns regions image s4 s5 1 1 := by
    apply step_plain (idx := 4) (by decide) pc4 rfl
    · change regions.permits image (s4.getReg .x10 + signExtend12 32).toNat 8 false = true
      rw [x10_4]; exact hload3
    · change (if accessValid (s4.getReg .x10 + signExtend12 32) 8 then some s5 else none) = some s5
      rw [x10_4, show accessValid (word 0x200000 + signExtend12 32) 8 = true by decide]; rfl
  have st5 : GuardedRuns regions image s5 s6 1 2 := step_plain (idx := 5) (by decide) pc5 rfl rfl rfl
  have st6 : GuardedRuns regions image s6 s7 1 2 := step_plain (idx := 6) (by decide) pc6 rfl rfl rfl
  have st7 : GuardedRuns regions image s7 s8 1 1 := step_plain (idx := 7) (by decide) pc7 rfl rfl rfl

  have run_entry : GuardedRuns regions image s0 s8 8 10 :=
    st0.thenDo st1 |>.thenDo st2 |>.thenDo st3 |>.thenDo st4 |>.thenDo st5 |>.thenDo st6 |>.thenDo st7

  have m00 : s0.getMem (word 0x200008) = BitVec.ofInt 64 (basis 0 0) := by
    simpa [DIMENSION_INPUT_BASE] using initial_entry image basis (le_refl 2) (le_refl 2) 0 0
  have m01 : s0.getMem (word 0x200010) = BitVec.ofInt 64 (basis 0 1) := by
    simpa [DIMENSION_INPUT_BASE] using initial_entry image basis (le_refl 2) (le_refl 2) 0 1
  have m10 : s0.getMem (word 0x200018) = BitVec.ofInt 64 (basis 1 0) := by
    simpa [DIMENSION_INPUT_BASE] using initial_entry image basis (le_refl 2) (le_refl 2) 1 0
  have m11 : s0.getMem (word 0x200020) = BitVec.ofInt 64 (basis 1 1) := by
    simpa [DIMENSION_INPUT_BASE] using initial_entry image basis (le_refl 2) (le_refl 2) 1 1

  have e1_x6 : s1.getReg .x6 = BitVec.ofInt 64 (basis 0 0) := by
    rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide)]
    exact m00
  have e3_x18 : s3.getReg .x18 = BitVec.ofInt 64 (basis 0 1) := by
    rw [hs3, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), x10_2, s2_mem]
    exact m01
  have e4_x7 : s4.getReg .x7 = BitVec.ofInt 64 (basis 1 0) := by
    rw [hs4, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), x10_3,
        hs3, execInstrBr, getMem_setPC, getMem_setReg, s2_mem]
    exact m10
  have e5_x19 : s5.getReg .x19 = BitVec.ofInt 64 (basis 1 1) := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), x10_4,
        hs4, execInstrBr, getMem_setPC, getMem_setReg,
        hs3, execInstrBr, getMem_setPC, getMem_setReg, s2_mem]
    exact m11
  have e5_x6 : s5.getReg .x6 = BitVec.ofInt 64 (basis 0 0) := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s2_regs, e1_x6]
  have e5_x7 : s5.getReg .x7 = BitVec.ofInt 64 (basis 1 0) := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e4_x7]
  have e5_x18 : s5.getReg .x18 = BitVec.ofInt 64 (basis 0 1) := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e3_x18]
  have e6_x20 : s6.getReg .x20 = BitVec.ofInt 64 (basis 0 0 * basis 0 0) := by
    rw [hs6, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), e5_x6, ← BitVec.ofInt_mul]
  have e7_x24 : s7.getReg .x24 = BitVec.ofInt 64 (basis 1 0 * basis 1 0) := by
    rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
        hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e5_x7, ← BitVec.ofInt_mul]
  have e8_x20 : s8.getReg .x20 = BitVec.ofInt 64 g0.u.norm := by
    rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), e7_x24,
        hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        e6_x20, ← BitVec.ofInt_add]
    apply congrArg (BitVec.ofInt 64)
    unfold g0 basisCol0 Vec2.norm; ring

  have hout0 : s0.getReg .x11 = word 0x200028 := by
    have obase : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
    rw [← obase]; rfl
  have hat0 : AtLoop (word 0x200028) g0 s8 := by
    refine ⟨pc8, ?_, ?_, ?_, ?_, ?_, e8_x20⟩
    · rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          s2_regs, hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), hout0]
    · rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e5_x6]
      rfl
    · rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e5_x7]
      rfl
    · rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e5_x18]
      rfl
    · rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e5_x19]
      rfl

  -- Initial norm bounds < 2^35 and det ≠ 0
  have hdet0 : g0.u.det g0.v ≠ 0 := by
    change (basisCol0 basis).det (basisCol1 basis) ≠ 0
    rw [basis_det_eq]; exact input.1
  have hentry (i j : Fin 2) : (basis i j) ^ 2 < 2 ^ 34 := by
    have h := input.2 i j
    change (basis i j).natAbs < 2 ^ 17 at h
    have hsq : (basis i j) ^ 2 = ((basis i j).natAbs : Int) ^ 2 := by
      rw [← sq_abs, ← Int.natCast_natAbs]
    rw [hsq]
    have h' : ((basis i j).natAbs : Int) < 2 ^ 17 := by exact_mod_cast h
    nlinarith
  have hu0 : g0.u.norm < 2 ^ 35 := by
    change (basis 0 0) ^ 2 + (basis 1 0) ^ 2 < 2 ^ 35
    have h1 := hentry 0 0; have h2 := hentry 1 0; omega
  have hv0 : g0.v.norm < 2 ^ 35 := by
    change (basis 0 1) ^ 2 + (basis 1 1) ^ 2 < 2 ^ 35
    have h1 := hentry 0 1; have h2 := hentry 1 1; omega

  obtain ⟨r, hr_lt, hnd, hdone⟩ := terminates_lt_15 hdet0 hu0
  obtain ⟨sr, run_r, hatr⟩ := loop_rounds (regions := regions) hat0 hdet0 hu0 hv0 r hnd

  have hdetr := GState.det_ne_zero_iter (n := r) hdet0
  have hposr := (Vec2.norm_pos_of_det_ne_zero hdetr).1
  have ⟨hur, hvr⟩ := GState.norms_lt_iter (n := r) hdet0 hu0 hv0
  have hterm := loop_round (regions := regions) hatr hposr hur hvr
  rw [hdone] at hterm
  simp only [↓reduceIte] at hterm
  obtain ⟨sfin, run_term, pc_fin, out_fin, ux_fin, uy_fin⟩ := hterm

  set extra := 502 - (8 + 24 * r + 16 + 5)
  have hexit := exit_block (regions := regions) pc_fin out_fin hperm0 hperm1 (by decide) (by decide) extra
  have run_all := run_entry.thenDo run_r |>.thenDo run_term
  have hfull := run_all (4 + (extra + 1))
  rw [hexit] at hfull

  have hfuel : 502 = (8 + 24 * r + 16) + (4 + (extra + 1)) := by omega
  change (execute image 502 s0 (some regions)).exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis
      (riscvDimensionOutput 2 2 gammaNum gammaDen (execute image 502 s0 (some regions)).state) ∧
    (execute image 502 s0 (some regions)).cycles ≤ 502
  rw [hfuel, hfull]
  dsimp only [Execution.charge]
  refine ⟨rfl, ?_, by omega⟩

  -- Prove output equals (GState.iter r g0).u.toVector
  set gr := GState.iter r g0
  have ⟨hux_abs, huy_abs⟩ := Vec2.abs_coords_le (B := 2 ^ 18) (by decide) (by omega : gr.u.norm < (2 ^ 18) ^ 2)
  rw [abs_lt] at hux_abs huy_abs
  have hout_eq : riscvDimensionOutput 2 2 gammaNum gammaDen
      (execInstrBr (execInstrBr (execInstrBr (execInstrBr sfin (.SD .x11 .x6 0)) (.SD .x11 .x7 8))
        (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 0)) = gr.u.toVector := by
    funext i
    have ow : outputLimbs 2 gammaNum gammaDen = 1 := by decide
    have obase : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, obase]
    have hm (addr : Word) :
        (execInstrBr (execInstrBr (execInstrBr (execInstrBr sfin (.SD .x11 .x6 0)) (.SD .x11 .x7 8))
          (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 0)).getMem addr =
        if addr = word 0x200028 + 8#64 then BitVec.ofInt 64 gr.u.y
        else if addr = word 0x200028 then BitVec.ofInt 64 gr.u.x
        else sfin.getMem addr := by
      dsimp only [execInstrBr]
      rw [getMem_setPC, getMem_setReg, getMem_setPC, getMem_setReg, getMem_setPC, readMem_writeMem]
      have ha1 : ((sfin.setMem (sfin.getReg .x11 + signExtend12 0) (sfin.getReg .x6)).setPC (sfin.pc + 4)).getReg .x11
          = word 0x200028 := out_fin
      have ha2 : ((sfin.setMem (sfin.getReg .x11 + signExtend12 0) (sfin.getReg .x6)).setPC (sfin.pc + 4)).getReg .x7
          = BitVec.ofInt 64 gr.u.y := uy_fin
      rw [ha1, ha2, show signExtend12 8 = 8#64 by decide]
      by_cases h1 : addr = word 0x200028 + 8#64
      · simp [h1]
      · simp only [h1, ↓reduceIte, getMem_setPC, readMem_writeMem, out_fin,
          show signExtend12 0 = 0#64 by decide, BitVec.add_zero, ux_fin]
    rw [hm]
    fin_cases i
    · simp only [Nat.mul_zero, Nat.add_zero, Vec2.toVector, ↓reduceIte]
      have hne : (BitVec.ofNat 64 0x200028 = word 0x200028 + 8#64) = False := by decide
      have heq : (BitVec.ofNat 64 0x200028 = word 0x200028) = True := by decide
      simp only [hne, heq, ↓reduceIte]
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    · simp only [Nat.mul_one, Vec2.toVector, one_ne_zero, ↓reduceIte]
      have heq : (BitVec.ofNat 64 (0x200028 + 8) = word 0x200028 + 8#64) = True := by decide
      simp only [heq, ↓reduceIte]
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hout_eq]

  have hdet_gr : |gr.u.det gr.v'| = |basis.det| := by
    rw [GState.v', Vec2.det_subMul, GState.det_iter, show g0.u.det g0.v = basis.det from basis_det_eq basis]
  have hlat_gr : InLattice basis gr.u.toVector :=
    (GState.inLattice_iter r g0 (inLattice_col0 basis) (inLattice_col1 basis)).1
  have hle_gr : gr.u.norm ≤ gr.v'.norm := of_decide_eq_true hdone
  have hdot_gr : |2 * gr.u.dot gr.v'| ≤ gr.u.norm := by
    rw [GState.v', Vec2.dot_subMul]
    exact roundAway_rem_bound hposr
  exact reduced_short hdet_gr input.1 hlat_gr hle_gr hdot_gr

end HermiteSVP.Gauss37
