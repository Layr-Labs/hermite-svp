import Submission.Input
import Submission.Iterations

namespace HermiteSVP.Gauss37

open Riscv RiscvCandidate RiscvZkvm.Rv64

/-- 54-instruction SWAR Ping-Pong Algebraic-`nv` RV64IM 2D Gauss reduction kernel.
Packs `(x, y)` into one 64-bit word `(x << 32) + y` so `v - q*u` updates both coordinates
in 2 instructions (3 cycles), maintains `2*<u, v>` and `‖v‖²` algebraically, and alternates
Phase A / Phase B with zero swaps.
`W = 290` cycles (sharp), `S = 4288` bits, `γ = 87967528 / 81863009 ≈ 1.074569931823542`. -/
def image : Image := ⟨[
  0x00853303, --  0: 0x1000 ld    x6, 8(x10)
  0x0cd60063, --  1: 0x1004 beq   x12, x13, 192  (-> 0x10c4)
  0x01053903, --  2: 0x1008 ld    x18, 16(x10)
  0x01853383, --  3: 0x100c ld    x7, 24(x10)
  0x02053983, --  4: 0x1010 ld    x19, 32(x10)
  0x02630a33, --  5: 0x1014 mul   x20, x6, x6
  0x02738c33, --  6: 0x1018 mul   x24, x7, x7
  0x018a0a33, --  7: 0x101c add   x20, x20, x24
  0x03290ab3, --  8: 0x1020 mul   x21, x18, x18
  0x03398c33, --  9: 0x1024 mul   x24, x19, x19
  0x018a8ab3, -- 10: 0x1028 add   x21, x21, x24
  0x03230b33, -- 11: 0x102c mul   x22, x6, x18
  0x03338c33, -- 12: 0x1030 mul   x24, x7, x19
  0x018b0b33, -- 13: 0x1034 add   x22, x22, x24
  0x001b1b13, -- 14: 0x1038 slli  x22, x22, 1
  0x02031d13, -- 15: 0x103c slli  x26, x6, 32
  0x007d0d33, -- 16: 0x1040 add   x26, x26, x7
  0x02091d93, -- 17: 0x1044 slli  x27, x18, 32
  0x013d8db3, -- 18: 0x1048 add   x27, x27, x19
  0x034aea63, -- 19: 0x104c bltu  x21, x20, 52   (-> 0x1080)
  -- phase_a (20 = 0x1050):
  0x034b4bb3, -- 20: 0x1050 div   x23, x22, x20
  0x01702c33, -- 21: 0x1054 slt   x24, x0, x23
  0x018b8bb3, -- 22: 0x1058 add   x23, x23, x24
  0x401bdb93, -- 23: 0x105c srai  x23, x23, 1
  0x034b8c33, -- 24: 0x1060 mul   x24, x23, x20
  0x418b0b33, -- 25: 0x1064 sub   x22, x22, x24
  0x036b8cb3, -- 26: 0x1068 mul   x25, x23, x22
  0x418b0b33, -- 27: 0x106c sub   x22, x22, x24
  0x419a8ab3, -- 28: 0x1070 sub   x21, x21, x25
  0x054af263, -- 29: 0x1074 bgeu  x21, x20, 68   (-> 0x10b8)
  0x03ab8c33, -- 30: 0x1078 mul   x24, x23, x26
  0x418d8db3, -- 31: 0x107c sub   x27, x27, x24
  -- phase_b (32 = 0x1080):
  0x035b4bb3, -- 32: 0x1080 div   x23, x22, x21
  0x01702c33, -- 33: 0x1084 slt   x24, x0, x23
  0x018b8bb3, -- 34: 0x1088 add   x23, x23, x24
  0x401bdb93, -- 35: 0x108c srai  x23, x23, 1
  0x035b8c33, -- 36: 0x1090 mul   x24, x23, x21
  0x418b0b33, -- 37: 0x1094 sub   x22, x22, x24
  0x036b8cb3, -- 38: 0x1098 mul   x25, x23, x22
  0x418b0b33, -- 39: 0x109c sub   x22, x22, x24
  0x419a0a33, -- 40: 0x10a0 sub   x20, x20, x25
  0x015a7863, -- 41: 0x10a4 bgeu  x20, x21, 16   (-> 0x10b4)
  0x03bb8c33, -- 42: 0x10a8 mul   x24, x23, x27
  0x418d0d33, -- 43: 0x10ac sub   x26, x26, x24
  0xfa1ff06f, -- 44: 0x10b0 jal   x0, -96        (-> 0x1050)
  -- exit_v (45 = 0x10b4):
  0x000d8d13, -- 45: 0x10b4 addi  x26, x27, 0
  -- exit_u (46 = 0x10b8):
  0x000d039b, -- 46: 0x10b8 addiw x7, x26, 0
  0x407d0333, -- 47: 0x10bc sub   x6, x26, x7
  0x42035313, -- 48: 0x10c0 srai  x6, x6, 32
  -- exit_store (49 = 0x10c4):
  0x0065b023, -- 49: 0x10c4 sd    x6, 0(x11)
  0x0075b423, -- 50: 0x10c8 sd    x7, 8(x11)
  0x00100293, -- 51: 0x10cc addi  x5, x0, 1
  0x00000513, -- 52: 0x10d0 addi  x10, x0, 0
  0x00000073  -- 53: 0x10d4 ecall
], []⟩

private abbrev word := BitVec.ofNat 64

/-- SWAR packing of a 2D vector into a single 64-bit word. -/
def Vec2.pack (v : Vec2) : Word := BitVec.ofInt 64 (v.x * 2 ^ 32 + v.y)

theorem Vec2.pack_subMul (v u : Vec2) (q : Int) :
    v.pack - BitVec.ofInt 64 q * u.pack = (v.subMul q u).pack := by
  unfold Vec2.pack
  rw [← BitVec.ofInt_mul, ofInt_sub]
  apply congrArg (BitVec.ofInt 64)
  unfold Vec2.subMul; ring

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

private theorem exec_bltu_getReg (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLTU rs1 rs2 off)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split <;> rfl

private theorem exec_bltu_pc_taken (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true) :
    (execInstrBr s (.BLTU rs1 rs2 off)).pc = s.pc + signExtend13 off := by
  dsimp only [execInstrBr]; rw [h]; rfl

private theorem exec_bltu_pc_not_taken (s : State) (rs1 rs2 : Reg) (off : BitVec 13)
    (h : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false) :
    (execInstrBr s (.BLTU rs1 rs2 off)).pc = s.pc + 4 := by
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

/-! ## Loop invariants for Phase A and Phase B -/

private structure AtPhaseA (outBase : Word) (g : GState) (s : State) : Prop where
  pc : s.pc = 0x1050
  out : s.getReg .x11 = outBase
  up : s.getReg .x26 = g.u.pack
  vp : s.getReg .x27 = g.v.pack
  nu : s.getReg .x20 = BitVec.ofInt 64 g.u.norm
  nv : s.getReg .x21 = BitVec.ofInt 64 g.v.norm
  d2 : s.getReg .x22 = BitVec.ofInt 64 (2 * g.u.dot g.v)

private structure AtPhaseB (outBase : Word) (g : GState) (s : State) : Prop where
  pc : s.pc = 0x1080
  out : s.getReg .x11 = outBase
  up : s.getReg .x26 = g.v.pack
  vp : s.getReg .x27 = g.u.pack
  nu : s.getReg .x20 = BitVec.ofInt 64 g.v.norm
  nv : s.getReg .x21 = BitVec.ofInt 64 g.u.norm
  d2 : s.getReg .x22 = BitVec.ofInt 64 (2 * g.u.dot g.v)

private def AtPhase (inA : Bool) (outBase : Word) (g : GState) (s : State) : Prop :=
  if inA then AtPhaseA outBase g s else AtPhaseB outBase g s

/-- Shared 5-cycle store-and-halt block at `0x10c4`. -/
private theorem exit_store_block {regions : MemoryRegions} {s : State} {outBase : Word}
    (hpc : s.pc = 0x10c4) (hout : s.getReg .x11 = outBase)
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
  have pc1 : s1.pc = 0x10c8 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x10cc := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x10d0 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x10d4 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have a0 : s.getReg .x11 + signExtend12 0 = outBase := by rw [hout]; exact BitVec.add_zero outBase
  have a1 : s1.getReg .x11 + signExtend12 8 = outBase + 8#64 := by
    change s.getReg .x11 + 8#64 = _; rw [hout]
  have st0 : GuardedRuns regions image s s1 1 1 := by
    apply step_plain (idx := 49) (by decide) hpc rfl
    · change regions.permits image (s.getReg .x11 + signExtend12 0).toNat 8 true = true
      rw [a0]; exact hperm0
    · change (if accessValid (s.getReg .x11 + signExtend12 0) 8 then some s1 else none) = some s1
      rw [a0, hacc0]; rfl
  have st1 : GuardedRuns regions image s1 s2 1 1 := by
    apply step_plain (idx := 50) (by decide) pc1 rfl
    · change regions.permits image (s1.getReg .x11 + signExtend12 8).toNat 8 true = true
      rw [a1]; exact hperm1
    · change (if accessValid (s1.getReg .x11 + signExtend12 8) 8 then some s2 else none) = some s2
      rw [a1, hacc1]; rfl
  have st2 : GuardedRuns regions image s2 s3 1 1 :=
    step_plain (idx := 51) (by decide) pc2 rfl rfl rfl
  have st3 : GuardedRuns regions image s3 s4 1 1 :=
    step_plain (idx := 52) (by decide) pc3 rfl rfl rfl
  have hx5 : s4.getReg .x5 = 1 := by
    dsimp only [s4, s3, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ (by decide), getReg_setPC, getReg_setReg_eq _ (by decide)]
    rfl
  have hx10 : s4.getReg .x10 = 0 := by
    dsimp only [s4, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ (by decide)]
    rfl
  have r4 := st0.thenDo st1 |>.thenDo st2 |>.thenDo st3
  exact r4.halt_success (fetch_of_code image s4 53 (.base .ECALL) (by decide) pc4 rfl)
    hx5 hx10 extra

/-- 3-cycle SWAR unpack block at `0x10b8..0x10c0` landing at `0x10c4`. -/
private theorem exit_unpack_u {regions : MemoryRegions} {s : State} {outBase : Word} {v : Vec2}
    (hpc : s.pc = 0x10b8) (hout : s.getReg .x11 = outBase)
    (hpack : s.getReg .x26 = v.pack)
    (hx : -(2 : Int) ^ 31 ≤ v.x ∧ v.x < (2 : Int) ^ 31)
    (hy : -(2 : Int) ^ 31 ≤ v.y ∧ v.y < (2 : Int) ^ 31) :
    ∃ finish, GuardedRuns regions image s finish 3 3 ∧
      finish.pc = 0x10c4 ∧ finish.getReg .x11 = outBase ∧
      finish.getReg .x6 = BitVec.ofInt 64 v.x ∧
      finish.getReg .x7 = BitVec.ofInt 64 v.y := by
  set s1 := execInstrBr s  (.ADDIW .x7 .x26 0) with hs1
  set s2 := execInstrBr s1 (.SUB   .x6 .x26 .x7) with hs2
  set s3 := execInstrBr s2 (.SRAI  .x6 .x6  32) with hs3
  have pc1 : s1.pc = 0x10bc := by rw [hs1]; change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x10c0 := by rw [hs2]; change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x10c4 := by rw [hs3]; change s2.pc + 4 = _; rw [pc2]; rfl
  have r1 : GuardedRuns regions image s  s1 1 1 := step_plain (idx := 46) (by decide) hpc rfl rfl rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := step_plain (idx := 47) (by decide) pc1 rfl rfl rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 := step_plain (idx := 48) (by decide) pc2 rfl rfl rfl
  have v1_x7 : s1.getReg .x7 = BitVec.ofInt 64 v.y := by
    rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), hpack]
    exact ofInt_addiw0_pack hy.1 hy.2
  have v1_x26 : s1.getReg .x26 = v.pack := by
    rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), hpack]
  have v2_x6 : s2.getReg .x6 = BitVec.ofInt 64 (v.x * 2 ^ 32) := by
    rw [hs2, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v1_x26, v1_x7]
    unfold Vec2.pack
    rw [ofInt_sub]
    apply congrArg (BitVec.ofInt 64); ring
  have v3_x6 : s3.getReg .x6 = BitVec.ofInt 64 v.x := by
    rw [hs3, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v2_x6]
    exact ofInt_srai32 hx.1 hx.2
  have v3_x7 : s3.getReg .x7 = BitVec.ofInt 64 v.y := by
    rw [hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v1_x7]
  have v3_x11 : s3.getReg .x11 = outBase := by
    rw [hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), hout]
  exact ⟨s3, r1.thenDo r2 |>.thenDo r3, pc3, v3_x11, v3_x6, v3_x7⟩

/-- 4-cycle SWAR unpack block starting at `exit_v` (`0x10b4`). -/
private theorem exit_unpack_v {regions : MemoryRegions} {s : State} {outBase : Word} {v : Vec2}
    (hpc : s.pc = 0x10b4) (hout : s.getReg .x11 = outBase)
    (hpack : s.getReg .x27 = v.pack)
    (hx : -(2 : Int) ^ 31 ≤ v.x ∧ v.x < (2 : Int) ^ 31)
    (hy : -(2 : Int) ^ 31 ≤ v.y ∧ v.y < (2 : Int) ^ 31) :
    ∃ finish, GuardedRuns regions image s finish 4 4 ∧
      finish.pc = 0x10c4 ∧ finish.getReg .x11 = outBase ∧
      finish.getReg .x6 = BitVec.ofInt 64 v.x ∧
      finish.getReg .x7 = BitVec.ofInt 64 v.y := by
  set s1 := execInstrBr s (.ADDI .x26 .x27 0) with hs1
  have pc1 : s1.pc = 0x10b8 := by rw [hs1]; change s.pc + 4 = _; rw [hpc]; rfl
  have r1 : GuardedRuns regions image s s1 1 1 := step_plain (idx := 45) (by decide) hpc rfl rfl rfl
  have v1_x26 : s1.getReg .x26 = v.pack := by
    rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), hpack,
        show signExtend12 0 = 0#64 by decide, BitVec.add_zero]
  have v1_x11 : s1.getReg .x11 = outBase := by
    rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), hout]
  obtain ⟨fin, run3, hpc3, hout3, hx3, hy3⟩ := exit_unpack_u (regions := regions) pc1 v1_x11 v1_x26 hx hy
  exact ⟨fin, r1.thenDo run3, hpc3, hout3, hx3, hy3⟩

/-- Phase A (`0x1050..0x107c`): reduces `v` (`x27`, norm `x21`) by `u` (`x26`, norm `x20`).
Takes `10` steps / `15` cycles if terminal (jumps to `exit_u = 0x10b8`), or `12` steps / `18` cycles
falling through into Phase B (`0x1080`). -/
private theorem phaseA_step {regions : MemoryRegions} {outBase : Word} {g : GState} {s : State}
    (hat : AtPhaseA outBase g s)
    (hupos : 0 < g.u.norm) (hu_lt : g.u.norm < 2 ^ 35) (hv_lt : g.v.norm < 2 ^ 35) :
    if g.done then
      ∃ finish, GuardedRuns regions image s finish 10 15 ∧
        finish.pc = 0x10b8 ∧ finish.getReg .x11 = outBase ∧ finish.getReg .x26 = g.u.pack
    else
      ∃ next, GuardedRuns regions image s next 12 18 ∧ AtPhaseB outBase g.step next := by
  set s1  := execInstrBr s  (.DIV  .x23 .x22 .x20) with hs1
  set s2  := execInstrBr s1 (.SLT  .x24 .x0  .x23) with hs2
  set s3  := execInstrBr s2 (.ADD  .x23 .x23 .x24) with hs3
  set s4  := execInstrBr s3 (.SRAI .x23 .x23 1)    with hs4
  set s5  := execInstrBr s4 (.MUL  .x24 .x23 .x20) with hs5
  set s6  := execInstrBr s5 (.SUB  .x22 .x22 .x24) with hs6
  set s7  := execInstrBr s6 (.MUL  .x25 .x23 .x22) with hs7
  set s8  := execInstrBr s7 (.SUB  .x22 .x22 .x24) with hs8
  set s9  := execInstrBr s8 (.SUB  .x21 .x21 .x25) with hs9
  set s10 := execInstrBr s9 (.BGEU .x21 .x20 68)   with hs10

  have pc0 : s.pc  = 0x1050 := hat.pc
  have pc1 : s1.pc = 0x1054 := by rw [hs1]; change s.pc + 4 = _; rw [pc0]; rfl
  have pc2 : s2.pc = 0x1058 := by rw [hs2]; change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x105c := by rw [hs3]; change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1060 := by rw [hs4]; change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1064 := by rw [hs5]; change s4.pc + 4 = _; rw [pc4]; rfl
  have pc6 : s6.pc = 0x1068 := by rw [hs6]; change s5.pc + 4 = _; rw [pc5]; rfl
  have pc7 : s7.pc = 0x106c := by rw [hs7]; change s6.pc + 4 = _; rw [pc6]; rfl
  have pc8 : s8.pc = 0x1070 := by rw [hs8]; change s7.pc + 4 = _; rw [pc7]; rfl
  have pc9 : s9.pc = 0x1074 := by rw [hs9]; change s8.pc + 4 = _; rw [pc8]; rfl

  have r1  : GuardedRuns regions image s  s1  1 4 := step_plain (idx := 20) (by decide) pc0 rfl rfl rfl
  have r2  : GuardedRuns regions image s1 s2  1 1 := step_plain (idx := 21) (by decide) pc1 rfl rfl rfl
  have r3  : GuardedRuns regions image s2 s3  1 1 := step_plain (idx := 22) (by decide) pc2 rfl rfl rfl
  have r4  : GuardedRuns regions image s3 s4  1 1 := step_plain (idx := 23) (by decide) pc3 rfl rfl rfl
  have r5  : GuardedRuns regions image s4 s5  1 2 := step_plain (idx := 24) (by decide) pc4 rfl rfl rfl
  have r6  : GuardedRuns regions image s5 s6  1 1 := step_plain (idx := 25) (by decide) pc5 rfl rfl rfl
  have r7  : GuardedRuns regions image s6 s7  1 2 := step_plain (idx := 26) (by decide) pc6 rfl rfl rfl
  have r8  : GuardedRuns regions image s7 s8  1 1 := step_plain (idx := 27) (by decide) pc7 rfl rfl rfl
  have r9  : GuardedRuns regions image s8 s9  1 1 := step_plain (idx := 28) (by decide) pc8 rfl rfl rfl
  have r10 : GuardedRuns regions image s9 s10 1 1 := step_plain (idx := 29) (by decide) pc9 rfl rfl rfl

  have run10 : GuardedRuns regions image s s10 10 15 :=
    r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
      |>.thenDo r8 |>.thenDo r9 |>.thenDo r10

  have keep9 (r : Reg) (hr : r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x22 ∧ r ≠ .x25 ∧ r ≠ .x21) :
      s9.getReg r = s.getReg r := by
    rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.2,
        hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.1,
        hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1]

  have hdot_bound : |g.u.dot g.v| < 2 ^ 35 := Vec2.abs_dot_lt (by decide) hu_lt hv_lt
  rw [abs_lt] at hdot_bound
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

  have v1_x23 : s1.getReg .x23 = BitVec.ofInt 64 m := by
    rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), hat.d2, hat.nu]
    exact ofInt_sdiv (by omega) (by omega) hupos (by omega)
  have v2_x23 : s2.getReg .x23 = BitVec.ofInt 64 m := by
    rw [hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v1_x23]
  have v2_x24 : s2.getReg .x24 = BitVec.ofInt 64 (if 0 < m then 1 else 0) := by
    rw [hs2, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide)]
    have hx0 : s1.getReg .x0 = 0#64 := rfl
    rw [hx0, v1_x23]; exact ofInt_slt_zero (by omega) (by omega)
  have v3_x23 : s3.getReg .x23 = BitVec.ofInt 64 (m + if 0 < m then 1 else 0) := by
    rw [hs3, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v2_x23, v2_x24, ← BitVec.ofInt_add]
  have v4_x23 : s4.getReg .x23 = BitVec.ofInt 64 g.q := by
    rw [hs4, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v3_x23]
    exact ofInt_srai1 (by split <;> omega) (by split <;> omega)
  have keep4 (r : Reg) (hr : r ≠ .x23 ∧ r ≠ .x24) : s4.getReg r = s.getReg r := by
    rw [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2,
        hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1]
  have v5_x24 : s5.getReg .x24 = BitVec.ofInt 64 (g.q * g.u.norm) := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v4_x23,
        keep4 .x20 (by decide), hat.nu, ← BitVec.ofInt_mul]
  have v6_x22 : s6.getReg .x22 = BitVec.ofInt 64 (2 * g.u.dot g.v - g.q * g.u.norm) := by
    rw [hs6, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v5_x24,
        hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        keep4 .x22 (by decide), hat.d2, ofInt_sub]
  have v6_x23 : s6.getReg .x23 = BitVec.ofInt 64 g.q := by
    rw [hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v4_x23]
  have v7_x25 : s7.getReg .x25 = BitVec.ofInt 64 (g.q * (2 * g.u.dot g.v - g.q * g.u.norm)) := by
    rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v6_x23, v6_x22, ← BitVec.ofInt_mul]
  have v8_x22 : s8.getReg .x22 = BitVec.ofInt 64 (2 * g.step.u.dot g.step.v) := by
    have v7_x22 : s7.getReg .x22 = BitVec.ofInt 64 (2 * g.u.dot g.v - g.q * g.u.norm) := by
      rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v6_x22]
    have v7_x24 : s7.getReg .x24 = BitVec.ofInt 64 (g.q * g.u.norm) := by
      rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v5_x24]
    rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v7_x22, v7_x24, ofInt_sub]
    apply congrArg (BitVec.ofInt 64)
    change 2 * g.u.dot g.v - g.q * g.u.norm - g.q * g.u.norm = 2 * g.v'.dot g.u
    rw [Vec2.dot_comm g.v' g.u, GState.v', Vec2.dot_subMul]; ring
  have v9_x21 : s9.getReg .x21 = BitVec.ofInt 64 g.v'.norm := by
    have v8_x21 : s8.getReg .x21 = BitVec.ofInt 64 g.v.norm := by
      rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          keep4 .x21 (by decide), hat.nv]
    have v8_x25 : s8.getReg .x25 = BitVec.ofInt 64 (g.q * (2 * g.u.dot g.v - g.q * g.u.norm)) := by
      rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v7_x25]
    rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v8_x21, v8_x25, ofInt_sub]
    apply congrArg (BitVec.ofInt 64)
    rw [GState.v', Vec2.norm_subMul]; ring
  have v9_x20 : s9.getReg .x20 = BitVec.ofInt 64 g.u.norm :=
    (keep9 .x20 (by decide)).trans hat.nu
  have v9_x22 : s9.getReg .x22 = BitVec.ofInt 64 (2 * g.step.u.dot g.step.v) := by
    rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v8_x22]
  have v9_x23 : s9.getReg .x23 = BitVec.ofInt 64 g.q := by
    rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v6_x23]

  have hnv'_le : g.v'.norm ≤ g.v.norm := roundAway_norm_le hupos
  have hnv'_nonneg : 0 ≤ g.v'.norm := g.v'.norm_nonneg
  have hult : BitVec.ult (s9.getReg .x21) (s9.getReg .x20) = decide (g.v'.norm < g.u.norm) := by
    rw [v9_x21, v9_x20]
    exact ofInt_ult_iff hnv'_nonneg (by omega) (by omega) (by omega)
  have s10_regs (r : Reg) : s10.getReg r = s9.getReg r := by
    rw [hs10]; exact exec_bgeu_getReg s9 .x21 .x20 68 r

  split
  · rename_i hdone
    have hge : g.u.norm ≤ g.v'.norm := of_decide_eq_true hdone
    have hult_f : BitVec.ult (s9.getReg .x21) (s9.getReg .x20) = false := by
      rw [hult]; exact decide_eq_false (by omega)
    have pc10 : s10.pc = 0x10b8 := by
      rw [hs10, exec_bgeu_pc_taken s9 .x21 .x20 68 hult_f, pc9]; rfl
    refine ⟨s10, run10, pc10, ?_, ?_⟩
    · rw [s10_regs, keep9 .x11 (by decide)]; exact hat.out
    · rw [s10_regs, keep9 .x26 (by decide)]; exact hat.up
  · rename_i hnd
    have hlt : g.v'.norm < g.u.norm := by
      unfold GState.done at hnd; simp only [decide_eq_true_eq, not_le] at hnd; exact hnd
    have hult_t : BitVec.ult (s9.getReg .x21) (s9.getReg .x20) = true := by
      rw [hult]; exact decide_eq_true hlt
    have pc10 : s10.pc = 0x1078 := by
      rw [hs10, exec_bgeu_pc_not_taken s9 .x21 .x20 68 hult_t, pc9]; rfl
    set s11 := execInstrBr s10 (.MUL .x24 .x23 .x26) with hs11
    set s12 := execInstrBr s11 (.SUB .x27 .x27 .x24) with hs12
    have pc11 : s11.pc = 0x107c := by rw [hs11]; change s10.pc + 4 = _; rw [pc10]; rfl
    have pc12 : s12.pc = 0x1080 := by rw [hs12]; change s11.pc + 4 = _; rw [pc11]; rfl
    have r11 : GuardedRuns regions image s10 s11 1 2 := step_plain (idx := 30) (by decide) pc10 rfl rfl rfl
    have r12 : GuardedRuns regions image s11 s12 1 1 := step_plain (idx := 31) (by decide) pc11 rfl rfl rfl
    have v11_x24 : s11.getReg .x24 = BitVec.ofInt 64 g.q * g.u.pack := by
      rw [hs11, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
          s10_regs, s10_regs, v9_x23, keep9 .x26 (by decide), hat.up]
    have v12_x27 : s12.getReg .x27 = g.v'.pack := by
      rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v11_x24,
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          s10_regs, keep9 .x27 (by decide), hat.vp]
      exact Vec2.pack_subMul g.v g.u g.q
    refine ⟨s12, run10.thenDo r11 |>.thenDo r12, ⟨pc12, ?_, ?_, v12_x27, ?_, ?_, ?_⟩⟩
    · rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          s10_regs, keep9 .x11 (by decide), hat.out]
    · rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          s10_regs, keep9 .x26 (by decide), hat.up]; rfl
    · rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s10_regs, v9_x20]; rfl
    · rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s10_regs, v9_x21]; rfl
    · rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s10_regs, v9_x22]

/-- Phase B (`0x1080..0x10b0`): reduces `u` (`x26`, norm `x20`) by `v` (`x27`, norm `x21`).
Takes `10` steps / `15` cycles if terminal (jumps to `exit_v = 0x10b4`), or `13` steps / `19` cycles
jumping back to Phase A (`0x1050`). -/
private theorem phaseB_step {regions : MemoryRegions} {outBase : Word} {g : GState} {s : State}
    (hat : AtPhaseB outBase g s)
    (hupos : 0 < g.u.norm) (hu_lt : g.u.norm < 2 ^ 35) (hv_lt : g.v.norm < 2 ^ 35) :
    if g.done then
      ∃ finish, GuardedRuns regions image s finish 10 15 ∧
        finish.pc = 0x10b4 ∧ finish.getReg .x11 = outBase ∧ finish.getReg .x27 = g.u.pack
    else
      ∃ next, GuardedRuns regions image s next 13 19 ∧ AtPhaseA outBase g.step next := by
  set s1  := execInstrBr s  (.DIV  .x23 .x22 .x21) with hs1
  set s2  := execInstrBr s1 (.SLT  .x24 .x0  .x23) with hs2
  set s3  := execInstrBr s2 (.ADD  .x23 .x23 .x24) with hs3
  set s4  := execInstrBr s3 (.SRAI .x23 .x23 1)    with hs4
  set s5  := execInstrBr s4 (.MUL  .x24 .x23 .x21) with hs5
  set s6  := execInstrBr s5 (.SUB  .x22 .x22 .x24) with hs6
  set s7  := execInstrBr s6 (.MUL  .x25 .x23 .x22) with hs7
  set s8  := execInstrBr s7 (.SUB  .x22 .x22 .x24) with hs8
  set s9  := execInstrBr s8 (.SUB  .x20 .x20 .x25) with hs9
  set s10 := execInstrBr s9 (.BGEU .x20 .x21 16)   with hs10

  have pc0 : s.pc  = 0x1080 := hat.pc
  have pc1 : s1.pc = 0x1084 := by rw [hs1]; change s.pc + 4 = _; rw [pc0]; rfl
  have pc2 : s2.pc = 0x1088 := by rw [hs2]; change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x108c := by rw [hs3]; change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1090 := by rw [hs4]; change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1094 := by rw [hs5]; change s4.pc + 4 = _; rw [pc4]; rfl
  have pc6 : s6.pc = 0x1098 := by rw [hs6]; change s5.pc + 4 = _; rw [pc5]; rfl
  have pc7 : s7.pc = 0x109c := by rw [hs7]; change s6.pc + 4 = _; rw [pc6]; rfl
  have pc8 : s8.pc = 0x10a0 := by rw [hs8]; change s7.pc + 4 = _; rw [pc7]; rfl
  have pc9 : s9.pc = 0x10a4 := by rw [hs9]; change s8.pc + 4 = _; rw [pc8]; rfl

  have r1  : GuardedRuns regions image s  s1  1 4 := step_plain (idx := 32) (by decide) pc0 rfl rfl rfl
  have r2  : GuardedRuns regions image s1 s2  1 1 := step_plain (idx := 33) (by decide) pc1 rfl rfl rfl
  have r3  : GuardedRuns regions image s2 s3  1 1 := step_plain (idx := 34) (by decide) pc2 rfl rfl rfl
  have r4  : GuardedRuns regions image s3 s4  1 1 := step_plain (idx := 35) (by decide) pc3 rfl rfl rfl
  have r5  : GuardedRuns regions image s4 s5  1 2 := step_plain (idx := 36) (by decide) pc4 rfl rfl rfl
  have r6  : GuardedRuns regions image s5 s6  1 1 := step_plain (idx := 37) (by decide) pc5 rfl rfl rfl
  have r7  : GuardedRuns regions image s6 s7  1 2 := step_plain (idx := 38) (by decide) pc6 rfl rfl rfl
  have r8  : GuardedRuns regions image s7 s8  1 1 := step_plain (idx := 39) (by decide) pc7 rfl rfl rfl
  have r9  : GuardedRuns regions image s8 s9  1 1 := step_plain (idx := 40) (by decide) pc8 rfl rfl rfl
  have r10 : GuardedRuns regions image s9 s10 1 1 := step_plain (idx := 41) (by decide) pc9 rfl rfl rfl

  have run10 : GuardedRuns regions image s s10 10 15 :=
    r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
      |>.thenDo r8 |>.thenDo r9 |>.thenDo r10

  have keep9 (r : Reg) (hr : r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x22 ∧ r ≠ .x25 ∧ r ≠ .x20) :
      s9.getReg r = s.getReg r := by
    rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.2,
        hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.1,
        hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1]

  have hdot_bound : |g.u.dot g.v| < 2 ^ 35 := Vec2.abs_dot_lt (by decide) hu_lt hv_lt
  rw [abs_lt] at hdot_bound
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

  have v1_x23 : s1.getReg .x23 = BitVec.ofInt 64 m := by
    rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), hat.d2, hat.nv]
    exact ofInt_sdiv (by omega) (by omega) hupos (by omega)
  have v2_x23 : s2.getReg .x23 = BitVec.ofInt 64 m := by
    rw [hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v1_x23]
  have v2_x24 : s2.getReg .x24 = BitVec.ofInt 64 (if 0 < m then 1 else 0) := by
    rw [hs2, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide)]
    have hx0 : s1.getReg .x0 = 0#64 := rfl
    rw [hx0, v1_x23]; exact ofInt_slt_zero (by omega) (by omega)
  have v3_x23 : s3.getReg .x23 = BitVec.ofInt 64 (m + if 0 < m then 1 else 0) := by
    rw [hs3, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v2_x23, v2_x24, ← BitVec.ofInt_add]
  have v4_x23 : s4.getReg .x23 = BitVec.ofInt 64 g.q := by
    rw [hs4, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v3_x23]
    exact ofInt_srai1 (by split <;> omega) (by split <;> omega)
  have keep4 (r : Reg) (hr : r ≠ .x23 ∧ r ≠ .x24) : s4.getReg r = s.getReg r := by
    rw [hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs2, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2,
        hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1]
  have v5_x24 : s5.getReg .x24 = BitVec.ofInt 64 (g.q * g.u.norm) := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v4_x23,
        keep4 .x21 (by decide), hat.nv, ← BitVec.ofInt_mul]
  have v6_x22 : s6.getReg .x22 = BitVec.ofInt 64 (2 * g.u.dot g.v - g.q * g.u.norm) := by
    rw [hs6, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v5_x24,
        hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        keep4 .x22 (by decide), hat.d2, ofInt_sub]
  have v6_x23 : s6.getReg .x23 = BitVec.ofInt 64 g.q := by
    rw [hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v4_x23]
  have v7_x25 : s7.getReg .x25 = BitVec.ofInt 64 (g.q * (2 * g.u.dot g.v - g.q * g.u.norm)) := by
    rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v6_x23, v6_x22, ← BitVec.ofInt_mul]
  have v8_x22 : s8.getReg .x22 = BitVec.ofInt 64 (2 * g.step.u.dot g.step.v) := by
    have v7_x22 : s7.getReg .x22 = BitVec.ofInt 64 (2 * g.u.dot g.v - g.q * g.u.norm) := by
      rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v6_x22]
    have v7_x24 : s7.getReg .x24 = BitVec.ofInt 64 (g.q * g.u.norm) := by
      rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v5_x24]
    rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v7_x22, v7_x24, ofInt_sub]
    apply congrArg (BitVec.ofInt 64)
    change 2 * g.u.dot g.v - g.q * g.u.norm - g.q * g.u.norm = 2 * g.v'.dot g.u
    rw [Vec2.dot_comm g.v' g.u, GState.v', Vec2.dot_subMul]; ring
  have v9_x20 : s9.getReg .x20 = BitVec.ofInt 64 g.v'.norm := by
    have v8_x20 : s8.getReg .x20 = BitVec.ofInt 64 g.v.norm := by
      rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          keep4 .x20 (by decide), hat.nu]
    have v8_x25 : s8.getReg .x25 = BitVec.ofInt 64 (g.q * (2 * g.u.dot g.v - g.q * g.u.norm)) := by
      rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v7_x25]
    rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v8_x20, v8_x25, ofInt_sub]
    apply congrArg (BitVec.ofInt 64)
    rw [GState.v', Vec2.norm_subMul]; ring
  have v9_x21 : s9.getReg .x21 = BitVec.ofInt 64 g.u.norm :=
    (keep9 .x21 (by decide)).trans hat.nv
  have v9_x22 : s9.getReg .x22 = BitVec.ofInt 64 (2 * g.step.u.dot g.step.v) := by
    rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v8_x22]
  have v9_x23 : s9.getReg .x23 = BitVec.ofInt 64 g.q := by
    rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), v6_x23]

  have hnv'_le : g.v'.norm ≤ g.v.norm := roundAway_norm_le hupos
  have hnv'_nonneg : 0 ≤ g.v'.norm := g.v'.norm_nonneg
  have hult : BitVec.ult (s9.getReg .x20) (s9.getReg .x21) = decide (g.v'.norm < g.u.norm) := by
    rw [v9_x20, v9_x21]
    exact ofInt_ult_iff hnv'_nonneg (by omega) (by omega) (by omega)
  have s10_regs (r : Reg) : s10.getReg r = s9.getReg r := by
    rw [hs10]; exact exec_bgeu_getReg s9 .x20 .x21 16 r

  split
  · rename_i hdone
    have hge : g.u.norm ≤ g.v'.norm := of_decide_eq_true hdone
    have hult_f : BitVec.ult (s9.getReg .x20) (s9.getReg .x21) = false := by
      rw [hult]; exact decide_eq_false (by omega)
    have pc10 : s10.pc = 0x10b4 := by
      rw [hs10, exec_bgeu_pc_taken s9 .x20 .x21 16 hult_f, pc9]; rfl
    refine ⟨s10, run10, pc10, ?_, ?_⟩
    · rw [s10_regs, keep9 .x11 (by decide)]; exact hat.out
    · rw [s10_regs, keep9 .x27 (by decide)]; exact hat.vp
  · rename_i hnd
    have hlt : g.v'.norm < g.u.norm := by
      unfold GState.done at hnd; simp only [decide_eq_true_eq, not_le] at hnd; exact hnd
    have hult_t : BitVec.ult (s9.getReg .x20) (s9.getReg .x21) = true := by
      rw [hult]; exact decide_eq_true hlt
    have pc10 : s10.pc = 0x10a8 := by
      rw [hs10, exec_bgeu_pc_not_taken s9 .x20 .x21 16 hult_t, pc9]; rfl
    set s11 := execInstrBr s10 (.MUL .x24 .x23 .x27) with hs11
    set s12 := execInstrBr s11 (.SUB .x26 .x26 .x24) with hs12
    set s13 := execInstrBr s12 (.JAL .x0  (-96))     with hs13
    have pc11 : s11.pc = 0x10ac := by rw [hs11]; change s10.pc + 4 = _; rw [pc10]; rfl
    have pc12 : s12.pc = 0x10b0 := by rw [hs12]; change s11.pc + 4 = _; rw [pc11]; rfl
    have pc13 : s13.pc = 0x1050 := by
      rw [hs13]; change s12.pc + signExtend21 (-96) = _; rw [pc12]; decide
    have r11 : GuardedRuns regions image s10 s11 1 2 := step_plain (idx := 42) (by decide) pc10 rfl rfl rfl
    have r12 : GuardedRuns regions image s11 s12 1 1 := step_plain (idx := 43) (by decide) pc11 rfl rfl rfl
    have r13 : GuardedRuns regions image s12 s13 1 1 := step_plain (idx := 44) (by decide) pc12 rfl rfl rfl
    have s13_regs (r : Reg) : s13.getReg r = s12.getReg r := by
      rw [hs13, execInstrBr, getReg_setPC, getReg_setReg_x0]
    have v11_x24 : s11.getReg .x24 = BitVec.ofInt 64 g.q * g.u.pack := by
      rw [hs11, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
          s10_regs, s10_regs, v9_x23, keep9 .x27 (by decide), hat.vp]
    have v12_x26 : s12.getReg .x26 = g.v'.pack := by
      rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), v11_x24,
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          s10_regs, keep9 .x26 (by decide), hat.up]
      exact Vec2.pack_subMul g.v g.u g.q
    refine ⟨s13, run10.thenDo r11 |>.thenDo r12 |>.thenDo r13, ⟨pc13, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [s13_regs, hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          s10_regs, keep9 .x11 (by decide), hat.out]
    · rw [s13_regs, v12_x26]; rfl
    · rw [s13_regs, hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          s10_regs, keep9 .x27 (by decide), hat.vp]; rfl
    · rw [s13_regs, hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s10_regs, v9_x20]; rfl
    · rw [s13_regs, hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s10_regs, v9_x21]; rfl
    · rw [s13_regs, hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), s10_regs, v9_x22]

/-! ## Alternating ping-pong composition and exact cycle bound -/

private def ppEndPhase (inA : Bool) : Nat → Bool
  | 0 => inA
  | r + 1 => !(ppEndPhase inA r)

private def ppSteps (inA : Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => ppSteps inA r + if ppEndPhase inA r then 12 else 13

private def ppCycles (inA : Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => ppCycles inA r + if ppEndPhase inA r then 18 else 19

private theorem pp_budget (inA : Bool) (r : Nat) (hr : r < 14) :
    let endA := ppEndPhase inA r
    let unpack := if endA then 3 else 4
    20 + ppSteps inA r + 10 + unpack + 5 ≤ 290 ∧
    26 + ppCycles inA r + 15 + unpack + 5 ≤ 290 := by
  cases inA <;> interval_cases r <;> decide

private theorem pingpong_rounds {regions : MemoryRegions} {outBase : Word} {g0 : GState} {s0 : State}
    (inA : Bool) (hat : AtPhase inA outBase g0 s0)
    (hdet : g0.u.det g0.v ≠ 0) (hu0 : g0.u.norm < 2 ^ 35) (hv0 : g0.v.norm < 2 ^ 35)
    (r : Nat) (hnd : ∀ j < r, (GState.iter j g0).done = false) :
    ∃ sr, GuardedRuns regions image s0 sr (ppSteps inA r) (ppCycles inA r) ∧
      AtPhase (ppEndPhase inA r) outBase (GState.iter r g0) sr := by
  induction r with
  | zero => exact ⟨s0, GuardedRuns.zero _ _ _, hat⟩
  | succ k ih =>
    obtain ⟨sk, runk, hatk⟩ := ih (fun j hj => hnd j (by omega))
    have hdetk := GState.det_ne_zero_iter (n := k) hdet
    have hposk := (Vec2.norm_pos_of_det_ne_zero hdetk).1
    have ⟨huk, hvk⟩ := GState.norms_lt_iter (n := k) hdet hu0 hv0
    have hndk : (GState.iter k g0).done = false := hnd k (by omega)
    cases hph : ppEndPhase inA k
    · rw [hph] at hatk
      have hstep := phaseB_step (regions := regions) hatk hposk huk hvk
      rw [hndk] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨sk1, run1, hatk1⟩ := hstep
      rw [← GState.iter_succ] at hatk1
      refine ⟨sk1, ?_, ?_⟩
      · simpa only [ppSteps, ppCycles, hph, Bool.false_eq_true, ↓reduceIte] using runk.thenDo run1
      · simpa only [AtPhase, ppEndPhase, hph, Bool.not_false, ↓reduceIte] using hatk1
    · rw [hph] at hatk
      have hstep := phaseA_step (regions := regions) hatk hposk huk hvk
      rw [hndk] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨sk1, run1, hatk1⟩ := hstep
      rw [← GState.iter_succ] at hatk1
      refine ⟨sk1, ?_, ?_⟩
      · simpa only [ppSteps, ppCycles, hph, ↓reduceIte] using runk.thenDo run1
      · simpa only [AtPhase, ppEndPhase, hph, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hatk1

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
  set s2 := execInstrBr s1 (.BEQ .x12 .x13 192) with hs2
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
  have pc2 : s2.pc = 0x10c4 := by
    have hx12 : s1.getReg .x12 = 1#64 := by
      rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide)]; rfl
    have hx13 : s1.getReg .x13 = 1#64 := by
      rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), ha3]
    have heq : (s1.getReg .x12 == s1.getReg .x13) = true := by rw [hx12, hx13]; rfl
    rw [hs2, exec_beq_pc_taken s1 .x12 .x13 192 heq, pc1]; rfl
  have hout2 : s2.getReg .x11 = word 0x200010 := by
    rw [hs2, exec_beq_getReg, hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), hout0]
  have hexit := exit_store_block (regions := regions) pc2 hout2 hperm0 hperm1 (by decide) (by decide) 283
  have hrun := (st0.thenDo st1) (4 + (283 + 1))
  rw [hexit] at hrun
  change (execute image 290 s0 (some regions)).exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis
      (riscvDimensionOutput p 1 gammaNum gammaDen (execute image 290 s0 (some regions)).state) ∧
    (execute image 290 s0 (some regions)).cycles ≤ 290
  rw [show (290 : Nat) = 1 + 1 + (4 + (283 + 1)) by decide, hrun]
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
      have hne : (word 0x200010 = word 0x200010 + 8#64) = False := by decide
      rw [ha1, show signExtend12 8 = 8#64 by decide]
      simp only [hne, ↓reduceIte, getMem_setPC, readMem_writeMem, hout2,
        show signExtend12 0 = 0#64 by decide, BitVec.add_zero, hval]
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

/-- Dimension-2 execution (`k = 2`, `p = 2`): at most 290 cycles, exact Gauss-reduced output. -/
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

  let col0 := basisCol0 basis
  let col1 := basisCol1 basis

  set s1  := execInstrBr s0  (.LD   .x6  .x10 8)   with hs1
  set s2  := execInstrBr s1  (.BEQ  .x12 .x13 192) with hs2
  set s3  := execInstrBr s2  (.LD   .x18 .x10 16)  with hs3
  set s4  := execInstrBr s3  (.LD   .x7  .x10 24)  with hs4
  set s5  := execInstrBr s4  (.LD   .x19 .x10 32)  with hs5
  set s6  := execInstrBr s5  (.MUL  .x20 .x6  .x6) with hs6
  set s7  := execInstrBr s6  (.MUL  .x24 .x7  .x7) with hs7
  set s8  := execInstrBr s7  (.ADD  .x20 .x20 .x24) with hs8
  set s9  := execInstrBr s8  (.MUL  .x21 .x18 .x18) with hs9
  set s10 := execInstrBr s9  (.MUL  .x24 .x19 .x19) with hs10
  set s11 := execInstrBr s10 (.ADD  .x21 .x21 .x24) with hs11
  set s12 := execInstrBr s11 (.MUL  .x22 .x6  .x18) with hs12
  set s13 := execInstrBr s12 (.MUL  .x24 .x7  .x19) with hs13
  set s14 := execInstrBr s13 (.ADD  .x22 .x22 .x24) with hs14
  set s15 := execInstrBr s14 (.SLLI .x22 .x22 1)    with hs15
  set s16 := execInstrBr s15 (.SLLI .x26 .x6  32)   with hs16
  set s17 := execInstrBr s16 (.ADD  .x26 .x26 .x7)  with hs17
  set s18 := execInstrBr s17 (.SLLI .x27 .x18 32)   with hs18
  set s19 := execInstrBr s18 (.ADD  .x27 .x27 .x19) with hs19
  set s20 := execInstrBr s19 (.BLTU .x21 .x20 52)   with hs20

  have pc1 : s1.pc = 0x1004 := by rw [hs1]; rfl
  have pc2 : s2.pc = 0x1008 := by
    have hx12 : s1.getReg .x12 = 2#64 := by
      rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide)]; rfl
    have hx13 : s1.getReg .x13 = 1#64 := by
      rw [hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide)]; rfl
    have hne : (s1.getReg .x12 == s1.getReg .x13) = false := by rw [hx12, hx13]; rfl
    rw [hs2, exec_beq_pc_not_taken s1 .x12 .x13 192 hne, pc1]; rfl
  have pc3  : s3.pc  = 0x100c := by rw [hs3];  change s2.pc  + 4 = _; rw [pc2];  rfl
  have pc4  : s4.pc  = 0x1010 := by rw [hs4];  change s3.pc  + 4 = _; rw [pc3];  rfl
  have pc5  : s5.pc  = 0x1014 := by rw [hs5];  change s4.pc  + 4 = _; rw [pc4];  rfl
  have pc6  : s6.pc  = 0x1018 := by rw [hs6];  change s5.pc  + 4 = _; rw [pc5];  rfl
  have pc7  : s7.pc  = 0x101c := by rw [hs7];  change s6.pc  + 4 = _; rw [pc6];  rfl
  have pc8  : s8.pc  = 0x1020 := by rw [hs8];  change s7.pc  + 4 = _; rw [pc7];  rfl
  have pc9  : s9.pc  = 0x1024 := by rw [hs9];  change s8.pc  + 4 = _; rw [pc8];  rfl
  have pc10 : s10.pc = 0x1028 := by rw [hs10]; change s9.pc  + 4 = _; rw [pc9];  rfl
  have pc11 : s11.pc = 0x102c := by rw [hs11]; change s10.pc + 4 = _; rw [pc10]; rfl
  have pc12 : s12.pc = 0x1030 := by rw [hs12]; change s11.pc + 4 = _; rw [pc11]; rfl
  have pc13 : s13.pc = 0x1034 := by rw [hs13]; change s12.pc + 4 = _; rw [pc12]; rfl
  have pc14 : s14.pc = 0x1038 := by rw [hs14]; change s13.pc + 4 = _; rw [pc13]; rfl
  have pc15 : s15.pc = 0x103c := by rw [hs15]; change s14.pc + 4 = _; rw [pc14]; rfl
  have pc16 : s16.pc = 0x1040 := by rw [hs16]; change s15.pc + 4 = _; rw [pc15]; rfl
  have pc17 : s17.pc = 0x1044 := by rw [hs17]; change s16.pc + 4 = _; rw [pc16]; rfl
  have pc18 : s18.pc = 0x1048 := by rw [hs18]; change s17.pc + 4 = _; rw [pc17]; rfl
  have pc19 : s19.pc = 0x104c := by rw [hs19]; change s18.pc + 4 = _; rw [pc18]; rfl

  have s2_regs (r : Reg) : s2.getReg r = s1.getReg r := by
    rw [hs2]; exact exec_beq_getReg s1 .x12 .x13 192 r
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
  have st5  : GuardedRuns regions image s5  s6  1 2 := step_plain (idx := 5)  (by decide) pc5  rfl rfl rfl
  have st6  : GuardedRuns regions image s6  s7  1 2 := step_plain (idx := 6)  (by decide) pc6  rfl rfl rfl
  have st7  : GuardedRuns regions image s7  s8  1 1 := step_plain (idx := 7)  (by decide) pc7  rfl rfl rfl
  have st8  : GuardedRuns regions image s8  s9  1 2 := step_plain (idx := 8)  (by decide) pc8  rfl rfl rfl
  have st9  : GuardedRuns regions image s9  s10 1 2 := step_plain (idx := 9)  (by decide) pc9  rfl rfl rfl
  have st10 : GuardedRuns regions image s10 s11 1 1 := step_plain (idx := 10) (by decide) pc10 rfl rfl rfl
  have st11 : GuardedRuns regions image s11 s12 1 2 := step_plain (idx := 11) (by decide) pc11 rfl rfl rfl
  have st12 : GuardedRuns regions image s12 s13 1 2 := step_plain (idx := 12) (by decide) pc12 rfl rfl rfl
  have st13 : GuardedRuns regions image s13 s14 1 1 := step_plain (idx := 13) (by decide) pc13 rfl rfl rfl
  have st14 : GuardedRuns regions image s14 s15 1 1 := step_plain (idx := 14) (by decide) pc14 rfl rfl rfl
  have st15 : GuardedRuns regions image s15 s16 1 1 := step_plain (idx := 15) (by decide) pc15 rfl rfl rfl
  have st16 : GuardedRuns regions image s16 s17 1 1 := step_plain (idx := 16) (by decide) pc16 rfl rfl rfl
  have st17 : GuardedRuns regions image s17 s18 1 1 := step_plain (idx := 17) (by decide) pc17 rfl rfl rfl
  have st18 : GuardedRuns regions image s18 s19 1 1 := step_plain (idx := 18) (by decide) pc18 rfl rfl rfl
  have st19 : GuardedRuns regions image s19 s20 1 1 := step_plain (idx := 19) (by decide) pc19 rfl rfl rfl

  have run_entry : GuardedRuns regions image s0 s20 20 26 :=
    st0.thenDo st1 |>.thenDo st2 |>.thenDo st3 |>.thenDo st4 |>.thenDo st5 |>.thenDo st6
      |>.thenDo st7 |>.thenDo st8 |>.thenDo st9 |>.thenDo st10 |>.thenDo st11 |>.thenDo st12
      |>.thenDo st13 |>.thenDo st14 |>.thenDo st15 |>.thenDo st16 |>.thenDo st17 |>.thenDo st18
      |>.thenDo st19

  have m00 : s0.getMem (word 0x200008) = BitVec.ofInt 64 col0.x := by
    simpa [DIMENSION_INPUT_BASE, col0, basisCol0] using initial_entry image basis (le_refl 2) (le_refl 2) 0 0
  have m01 : s0.getMem (word 0x200010) = BitVec.ofInt 64 col1.x := by
    simpa [DIMENSION_INPUT_BASE, col1, basisCol1] using initial_entry image basis (le_refl 2) (le_refl 2) 0 1
  have m10 : s0.getMem (word 0x200018) = BitVec.ofInt 64 col0.y := by
    simpa [DIMENSION_INPUT_BASE, col0, basisCol0] using initial_entry image basis (le_refl 2) (le_refl 2) 1 0
  have m11 : s0.getMem (word 0x200020) = BitVec.ofInt 64 col1.y := by
    simpa [DIMENSION_INPUT_BASE, col1, basisCol1] using initial_entry image basis (le_refl 2) (le_refl 2) 1 1

  have e5_x6 : s5.getReg .x6 = BitVec.ofInt 64 col0.x := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        s2_regs, hs1, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide)]
    exact m00
  have e5_x18 : s5.getReg .x18 = BitVec.ofInt 64 col1.x := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs3, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), x10_2, s2_mem]
    exact m01
  have e5_x7 : s5.getReg .x7 = BitVec.ofInt 64 col0.y := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs4, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), x10_3,
        hs3, execInstrBr, getMem_setPC, getMem_setReg, s2_mem]
    exact m10
  have e5_x19 : s5.getReg .x19 = BitVec.ofInt 64 col1.y := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), x10_4,
        hs4, execInstrBr, getMem_setPC, getMem_setReg,
        hs3, execInstrBr, getMem_setPC, getMem_setReg, s2_mem]
    exact m11
  have hout0 : s0.getReg .x11 = word 0x200028 := by
    have obase : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
    rw [← obase]; rfl
  have e5_x11 : s5.getReg .x11 = word 0x200028 := by
    rw [hs5, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs4, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs3, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        s2_regs, hs1, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), hout0]

  -- Helper: s5..s19 only write x20, x21, x22, x24, x26, x27
  have keep5_19 (r : Reg) (hr : r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x24 ∧ r ≠ .x26 ∧ r ≠ .x27) :
      s19.getReg r = s5.getReg r := by
    rw [hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.2.2,
        hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.2.2,
        hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.2.1,
        hs16, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.2.1,
        hs15, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        hs14, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        hs13, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.1,
        hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs10, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.1,
        hs9,  execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs8,  execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs7,  execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2.1,
        hs6,  execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1]

  have e8_x20 : s8.getReg .x20 = BitVec.ofInt 64 col0.norm := by
    have e6 : s6.getReg .x20 = BitVec.ofInt 64 (col0.x * col0.x) := by
      rw [hs6, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), e5_x6, ← BitVec.ofInt_mul]
    have e7 : s7.getReg .x24 = BitVec.ofInt 64 (col0.y * col0.y) := by
      rw [hs7, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
          hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e5_x7, ← BitVec.ofInt_mul]
    rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), e7,
        hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e6, ← BitVec.ofInt_add]
    apply congrArg (BitVec.ofInt 64); unfold Vec2.norm; ring
  have keep5_8 (r : Reg) (hr : r ≠ .x20 ∧ r ≠ .x24) : s8.getReg r = s5.getReg r := by
    rw [hs8, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1,
        hs7, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2,
        hs6, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.1]
  have e11_x21 : s11.getReg .x21 = BitVec.ofInt 64 col1.norm := by
    have e9 : s9.getReg .x21 = BitVec.ofInt 64 (col1.x * col1.x) := by
      rw [hs9, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
          keep5_8 .x18 (by decide), e5_x18, ← BitVec.ofInt_mul]
    have e10 : s10.getReg .x24 = BitVec.ofInt 64 (col1.y * col1.y) := by
      rw [hs10, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
          hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          keep5_8 .x19 (by decide), e5_x19, ← BitVec.ofInt_mul]
    rw [hs11, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), e10,
        hs10, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e9, ← BitVec.ofInt_add]
    apply congrArg (BitVec.ofInt 64); unfold Vec2.norm; ring
  have keep5_11 (r : Reg) (hr : r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x24) : s11.getReg r = s5.getReg r := by
    rw [hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1,
        hs10, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2,
        hs9, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.1, keep5_8 r ⟨hr.1, hr.2.2⟩]
  have e15_x22 : s15.getReg .x22 = BitVec.ofInt 64 (2 * col0.dot col1) := by
    have e12 : s12.getReg .x22 = BitVec.ofInt 64 (col0.x * col1.x) := by
      rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
          keep5_11 .x6 (by decide), keep5_11 .x18 (by decide), e5_x6, e5_x18, ← BitVec.ofInt_mul]
    have e13 : s13.getReg .x24 = BitVec.ofInt 64 (col0.y * col1.y) := by
      have h12_7 : s12.getReg .x7 = BitVec.ofInt 64 col0.y := by
        rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), keep5_11 .x7 (by decide), e5_x7]
      have h12_19 : s12.getReg .x19 = BitVec.ofInt 64 col1.y := by
        rw [hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), keep5_11 .x19 (by decide), e5_x19]
      rw [hs13, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), h12_7, h12_19, ← BitVec.ofInt_mul]
    have e14 : s14.getReg .x22 = BitVec.ofInt 64 (col0.dot col1) := by
      rw [hs14, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), e13,
          hs13, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e12, ← BitVec.ofInt_add]
      rfl
    rw [hs15, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), e14,
        show (1 : BitVec 6).toNat = 1 by rfl, ofInt_slli1]
  have keep5_15 (r : Reg) (hr : r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x24) : s15.getReg r = s5.getReg r := by
    rw [hs15, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        hs14, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        hs13, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.2,
        hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ hr.2.2.1,
        keep5_11 r ⟨hr.1, hr.2.1, hr.2.2.2⟩]
  have e17_x26 : s17.getReg .x26 = col0.pack := by
    have e16 : s16.getReg .x26 = BitVec.ofInt 64 (col0.x * 2 ^ 32) := by
      rw [hs16, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
          keep5_15 .x6 (by decide), e5_x6, show (32 : BitVec 6).toNat = 32 by rfl, ofInt_slli32]
    rw [hs17, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), e16,
        hs16, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        keep5_15 .x7 (by decide), e5_x7, ← BitVec.ofInt_add]
    rfl
  have e19_x27 : s19.getReg .x27 = col1.pack := by
    have e18 : s18.getReg .x27 = BitVec.ofInt 64 (col1.x * 2 ^ 32) := by
      rw [hs18, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide),
          hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          hs16, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
          keep5_15 .x18 (by decide), e5_x18, show (32 : BitVec 6).toNat = 32 by rfl, ofInt_slli32]
    rw [hs19, execInstrBr, getReg_setPC, getReg_setReg_eq _ (by decide), e18,
        hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs16, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        keep5_15 .x19 (by decide), e5_x19, ← BitVec.ofInt_add]
    rfl
  have e19_x26 : s19.getReg .x26 = col0.pack := by
    rw [hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e17_x26]
  have e19_x20 : s19.getReg .x20 = BitVec.ofInt 64 col0.norm := by
    rw [hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs16, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs15, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs14, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs13, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs11, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs10, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs9,  execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e8_x20]
  have e19_x21 : s19.getReg .x21 = BitVec.ofInt 64 col1.norm := by
    rw [hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs16, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs15, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs14, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs13, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs12, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e11_x21]
  have e19_x22 : s19.getReg .x22 = BitVec.ofInt 64 (2 * col0.dot col1) := by
    rw [hs19, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs18, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs17, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide),
        hs16, execInstrBr, getReg_setPC, getReg_setReg_ne _ (by decide), e15_x22]
  have e19_x11 : s19.getReg .x11 = word 0x200028 :=
    (keep5_19 .x11 (by decide)).trans e5_x11
  have s20_regs (r : Reg) : s20.getReg r = s19.getReg r := by
    rw [hs20]; exact exec_bltu_getReg s19 .x21 .x20 52 r

  -- Initial norm bounds < 2^35 and det ≠ 0
  have hentry (i j : Fin 2) : (basis i j) ^ 2 < 2 ^ 34 := by
    have h := input.2 i j
    change (basis i j).natAbs < 2 ^ 17 at h
    have hsq : (basis i j) ^ 2 = ((basis i j).natAbs : Int) ^ 2 := by
      rw [← sq_abs, ← Int.natCast_natAbs]
    rw [hsq]
    have h' : ((basis i j).natAbs : Int) < 2 ^ 17 := by exact_mod_cast h
    nlinarith
  have hc0_lt : col0.norm < 2 ^ 35 := by
    change (basis 0 0) ^ 2 + (basis 1 0) ^ 2 < 2 ^ 35
    have h1 := hentry 0 0; have h2 := hentry 1 0; omega
  have hc1_lt : col1.norm < 2 ^ 35 := by
    change (basis 0 1) ^ 2 + (basis 1 1) ^ 2 < 2 ^ 35
    have h1 := hentry 0 1; have h2 := hentry 1 1; omega
  have hc0_nn : 0 ≤ col0.norm := col0.norm_nonneg
  have hc1_nn : 0 ≤ col1.norm := col1.norm_nonneg
  have hult_init : BitVec.ult (s19.getReg .x21) (s19.getReg .x20) = decide (col1.norm < col0.norm) := by
    rw [e19_x21, e19_x20]
    exact ofInt_ult_iff hc1_nn (by omega) hc0_nn (by omega)

  -- Pick sorted initial GState and starting phase
  let inA : Bool := decide (col0.norm ≤ col1.norm)
  let g0 : GState := if inA then ⟨col0, col1⟩ else ⟨col1, col0⟩

  have hg0_sorted : g0.u.norm ≤ g0.v.norm := by
    dsimp [g0, inA]; split <;> rename_i h
    · exact of_decide_eq_true h
    · simp only [decide_eq_true_eq, not_le] at h; dsimp only; omega
  have hg0_det_abs : |g0.u.det g0.v| = |basis.det| := by
    dsimp [g0, inA]; split
    · exact congrArg abs (basis_det_eq basis)
    · rw [Vec2.det_swap, abs_neg]; exact congrArg abs (basis_det_eq basis)
  have hg0_det : g0.u.det g0.v ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hg0_det_abs; exact input.1 (abs_eq_zero.mp hg0_det_abs.symm)
  have hg0_u_lt : g0.u.norm < 2 ^ 35 := by dsimp [g0]; split <;> assumption
  have hg0_v_lt : g0.v.norm < 2 ^ 35 := by dsimp [g0]; split <;> assumption
  have hg0_lat_u : InLattice basis g0.u.toVector := by
    dsimp [g0]; split; exact inLattice_col0 basis; exact inLattice_col1 basis
  have hg0_lat_v : InLattice basis g0.v.toVector := by
    dsimp [g0]; split; exact inLattice_col1 basis; exact inLattice_col0 basis

  have hat0 : AtPhase inA (word 0x200028) g0 s20 := by
    dsimp [AtPhase, g0, inA]
    by_cases hle : col0.norm ≤ col1.norm
    · simp only [hle, decide_true, ↓reduceIte]
      have hult_f : BitVec.ult (s19.getReg .x21) (s19.getReg .x20) = false := by
        rw [hult_init]; exact decide_eq_false (by omega)
      have pc20 : s20.pc = 0x1050 := by
        rw [hs20, exec_bltu_pc_not_taken s19 .x21 .x20 52 hult_f, pc19]; rfl
      exact ⟨pc20, (s20_regs .x11).trans e19_x11, (s20_regs .x26).trans e19_x26,
        (s20_regs .x27).trans e19_x27, (s20_regs .x20).trans e19_x20,
        (s20_regs .x21).trans e19_x21, (s20_regs .x22).trans e19_x22⟩
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hult_t : BitVec.ult (s19.getReg .x21) (s19.getReg .x20) = true := by
        rw [hult_init]; exact decide_eq_true (by omega)
      have pc20 : s20.pc = 0x1080 := by
        rw [hs20, exec_bltu_pc_taken s19 .x21 .x20 52 hult_t, pc19]; rfl
      refine ⟨pc20, (s20_regs .x11).trans e19_x11, (s20_regs .x26).trans e19_x26,
        (s20_regs .x27).trans e19_x27, (s20_regs .x20).trans e19_x20,
        (s20_regs .x21).trans e19_x21, ?_⟩
      rw [s20_regs, e19_x22, Vec2.dot_comm]

  obtain ⟨r, hr_lt, hnd, hdone⟩ := terminates_sorted_lt_14 hg0_det hg0_sorted hg0_v_lt
  obtain ⟨sr, run_r, hatr⟩ := pingpong_rounds (regions := regions) inA hat0 hg0_det hg0_u_lt hg0_v_lt r hnd

  set gr := GState.iter r g0
  have hdetr := GState.det_ne_zero_iter (n := r) hg0_det
  have hposr := (Vec2.norm_pos_of_det_ne_zero hdetr).1
  have ⟨hur, hvr⟩ := GState.norms_lt_iter (n := r) hg0_det hg0_u_lt hg0_v_lt
  have hur' : gr.u.norm < 2 ^ 35 := hur
  have ⟨hux_abs, huy_abs⟩ := Vec2.abs_coords_le (B := 2 ^ 18) (by decide) (by omega : gr.u.norm < (2 ^ 18) ^ 2)
  rw [abs_lt] at hux_abs huy_abs

  have ⟨hb_steps, hb_cyc⟩ := pp_budget inA r hr_lt
  -- Run terminal phase + unpack to reach exit_store (0x10c4)
  have hterm_unpack :
      let unpack := if ppEndPhase inA r then 3 else 4
      ∃ sfin, GuardedRuns regions image sr sfin (10 + unpack) (15 + unpack) ∧
        sfin.pc = 0x10c4 ∧ sfin.getReg .x11 = word 0x200028 ∧
        sfin.getReg .x6 = BitVec.ofInt 64 gr.u.x ∧
        sfin.getReg .x7 = BitVec.ofInt 64 gr.u.y := by
    cases hph : ppEndPhase inA r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [AtPhase, hph] at hatr; simp only [Bool.false_eq_true, ↓reduceIte] at hatr
      have hterm := phaseB_step (regions := regions) hatr hposr hur hvr
      rw [hdone] at hterm; simp only [↓reduceIte] at hterm
      obtain ⟨s1, run1, pc1, out1, pack1⟩ := hterm
      obtain ⟨sfin, run2, pcf, outf, uxf, uyf⟩ :=
        exit_unpack_v (regions := regions) pc1 out1 pack1 (by omega) (by omega)
      exact ⟨sfin, run1.thenDo run2, pcf, outf, uxf, uyf⟩
    · simp only [↓reduceIte]
      rw [AtPhase, hph] at hatr; simp only [↓reduceIte] at hatr
      have hterm := phaseA_step (regions := regions) hatr hposr hur hvr
      rw [hdone] at hterm; simp only [↓reduceIte] at hterm
      obtain ⟨s1, run1, pc1, out1, pack1⟩ := hterm
      obtain ⟨sfin, run2, pcf, outf, uxf, uyf⟩ :=
        exit_unpack_u (regions := regions) pc1 out1 pack1 (by omega) (by omega)
      exact ⟨sfin, run1.thenDo run2, pcf, outf, uxf, uyf⟩

  set unpack := if ppEndPhase inA r then 3 else 4
  obtain ⟨sfin, run_term, pc_fin, out_fin, ux_fin, uy_fin⟩ := hterm_unpack
  set extra := 290 - (20 + ppSteps inA r + (10 + unpack) + 5)
  have hexit := exit_store_block (regions := regions) pc_fin out_fin hperm0 hperm1 (by decide) (by decide) extra
  have run_all := run_entry.thenDo run_r |>.thenDo run_term
  have hfull := run_all (4 + (extra + 1))
  rw [hexit] at hfull

  have hfuel : 290 = (20 + ppSteps inA r + (10 + unpack)) + (4 + (extra + 1)) := by omega
  change (execute image 290 s0 (some regions)).exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis
      (riscvDimensionOutput 2 2 gammaNum gammaDen (execute image 290 s0 (some regions)).state) ∧
    (execute image 290 s0 (some regions)).cycles ≤ 290
  rw [hfuel, hfull]
  dsimp only [Execution.charge]
  refine ⟨rfl, ?_, by omega⟩

  -- Prove output equals gr.u.toVector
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
      simp only [hne, ↓reduceIte]
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    · simp only [Nat.mul_one, Vec2.toVector, one_ne_zero, ↓reduceIte]
      have heq : (BitVec.ofNat 64 (0x200028 + 8) = word 0x200028 + 8#64) = True := by decide
      simp only [heq, ↓reduceIte]
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hout_eq]

  have hdet_gr : |gr.u.det gr.v'| = |basis.det| := by
    rw [GState.v', Vec2.det_subMul, GState.det_iter, hg0_det_abs]
  have hlat_gr : InLattice basis gr.u.toVector :=
    (GState.inLattice_iter r g0 hg0_lat_u hg0_lat_v).1
  have hle_gr : gr.u.norm ≤ gr.v'.norm := of_decide_eq_true hdone
  have hdot_gr : |2 * gr.u.dot gr.v'| ≤ gr.u.norm := by
    rw [GState.v', Vec2.dot_subMul]
    exact roundAway_rem_bound hposr
  exact reduced_short hdet_gr input.1 hlat_gr hle_gr hdot_gr

end HermiteSVP.Gauss37
