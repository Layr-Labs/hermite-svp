import Submission.Input
import Submission.Iterations

namespace HermiteSVP.Gauss35

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-- 35-instruction unsorted-entry branchless-quotient 2D Gauss solver (`W = 474, S = 3680`). -/
def image : Image := ⟨[
  0x00853403, --  0: 0x1000 ld   x8,  8(x10)
  0x06d60a63, --  1: 0x1004 beq  x12, x13, +116  (-> 0x1078)
  0x01053483, --  2: 0x1008 ld   x9,  16(x10)
  0x01853903, --  3: 0x100c ld   x18, 24(x10)
  0x02053983, --  4: 0x1010 ld   x19, 32(x10)
  0x02840333, --  5: 0x1014 mul  x6,  x8,  x8
  0x032903b3, --  6: 0x1018 mul  x7,  x18, x18
  0x00730a33, --  7: 0x101c add  x20, x6,  x7
  -- loop (0x1020):
  0x02940333, --  8: 0x1020 mul  x6,  x8,  x9
  0x033903b3, --  9: 0x1024 mul  x7,  x18, x19
  0x00730333, -- 10: 0x1028 add  x6,  x6,  x7
  0x00131313, -- 11: 0x102c slli x6,  x6,  1
  0x03434333, -- 12: 0x1030 div  x6,  x6,  x20
  0x006023b3, -- 13: 0x1034 slt  x7,  x0,  x6
  0x00730333, -- 14: 0x1038 add  x6,  x6,  x7
  0x40135313, -- 15: 0x103c srai x6,  x6,  1
  0x028303b3, -- 16: 0x1040 mul  x7,  x6,  x8
  0x40748e33, -- 17: 0x1044 sub  x28, x9,  x7
  0x032303b3, -- 18: 0x1048 mul  x7,  x6,  x18
  0x40798eb3, -- 19: 0x104c sub  x29, x19, x7
  0x03ce0333, -- 20: 0x1050 mul  x6,  x28, x28
  0x03de83b3, -- 21: 0x1054 mul  x7,  x29, x29
  0x00730ab3, -- 22: 0x1058 add  x21, x6,  x7
  0x014afe63, -- 23: 0x105c bgeu x21, x20, +28   (-> 0x1078)
  0x00040493, -- 24: 0x1060 addi x9,  x8,  0
  0x000e0413, -- 25: 0x1064 addi x8,  x28, 0
  0x00090993, -- 26: 0x1068 addi x19, x18, 0
  0x000e8913, -- 27: 0x106c addi x18, x29, 0
  0x000a8a13, -- 28: 0x1070 addi x20, x21, 0
  0xfadff06f, -- 29: 0x1074 jal  x0,  -84        (-> 0x1020)
  -- exit (0x1078):
  0x0085b023, -- 30: 0x1078 sd   x8,  0(x11)
  0x0125b423, -- 31: 0x107c sd   x18, 8(x11)
  0x00100293, -- 32: 0x1080 addi x5,  x0,  1
  0x00000513, -- 33: 0x1084 addi x10, x0,  0
  0x00000073  -- 34: 0x1088 ecall
], []⟩

private abbrev word := BitVec.ofNat 64

private theorem permits_of_in (regions : MemoryRegions) (addr : Nat) (store : Bool)
    (hlt : addr < 2^64)
    (h : regionContains regions.input addr 8 = true ∨
         regionContains regions.output addr 8 = true ∨
         regionContains regions.scratch addr 8 = true) :
    regions.permits image (word addr).toNat 8 store = true := by
  have hw : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  rw [hw]
  rcases h with h | h | h <;> simp [MemoryRegions.permits, h]

private theorem accessValid_of_nat {addr : Nat} (hlt : addr + 8 ≤ MEMORY_BYTES) (hal : addr % 8 = 0) :
    accessValid (word addr) 8 = true := by
  have h64 : addr < 2^64 := by unfold MEMORY_BYTES at hlt; omega
  have hnat : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, hlt, hal]

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem out_ne (outBase : Nat) (hlt : outBase + 16 ≤ 2^64) :
    word outBase ≠ word (outBase + 8) := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outBase < 2^64),
    Nat.mod_eq_of_lt (by omega : outBase + 8 < 2^64)] at h
  omega

/-- Shared 5-instruction exit block (`0x1078..0x1088`): stores `(ux, uy)` to `0(a1), 8(a1)` and HALTs. -/
private theorem step_exit {regions : MemoryRegions} {s : State} {outBase : Nat} {ux uy : Word}
    (hpc : s.pc = 0x1078) (ha1 : s.getReg .x11 = word outBase)
    (hx8 : s.getReg .x8 = ux) (hx18 : s.getReg .x18 = uy)
    (hout_al : outBase % 8 = 0) (hout_lt : outBase + 16 ≤ MEMORY_BYTES)
    (hst0 : regions.permits image (word outBase).toNat 8 true = true)
    (hst1 : regions.permits image (word (outBase + 8)).toNat 8 true = true) :
    ∃ fin, GuardedRunsLE regions image s fin 4 4 ∧
      fin.pc = 0x1088 ∧ fin.getReg .x5 = 1 ∧ fin.getReg .x10 = 0 ∧
      fin.getMem (word outBase) = ux ∧ fin.getMem (word (outBase + 8)) = uy := by
  let s1 := execInstrBr s (.SD .x11 .x8 0)
  let s2 := execInstrBr s1 (.SD .x11 .x18 8)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.ADDI .x10 .x0 0)
  have pc1 : s1.pc = 0x107c := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1080 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1084 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1088 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have ha1_1 : s1.getReg .x11 = word outBase := ha1
  have haddr1 : s1.getReg .x11 + 8#64 = word (outBase + 8) := by
    rw [ha1_1]; change word outBase + word 8 = _; rw [← BitVec.ofNat_add]
  have hok0 : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [BitVec.add_zero, ha1]; exact accessValid_of_nat (by omega) hout_al
  have hok1 : accessValid (s1.getReg .x11 + 8#64) 8 = true := by
    rw [haddr1]; exact accessValid_of_nat (by omega) (by omega)
  have r : GuardedRunsLE regions image s s4 4 4 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 30 (.base (.SD .x11 .x8 0)) (by decide) hpc rfl)
      (by change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
          rw [BitVec.add_zero, ha1]; exact hst0)
      (by change (if accessValid (s.getReg .x11 + 0#64) 8 then some s1 else none) = _; rw [hok0]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 31 (.base (.SD .x11 .x18 8)) (by decide) pc1 rfl)
      (by change regions.permits image (s1.getReg .x11 + 8#64).toNat 8 true = true
          rw [haddr1]; exact hst1)
      (by change (if accessValid (s1.getReg .x11 + 8#64) 8 then some s2 else none) = _; rw [hok1]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 32 (.base (.ADDI .x5 .x0 1)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 33 (.base (.ADDI .x10 .x0 0)) (by decide) pc3 rfl) rfl rfl)
  refine ⟨s4, r, pc4, rfl, rfl, ?_, ?_⟩
  · change ((s.setMem (s.getReg .x11 + 0#64) (s.getReg .x8)).setMem
      (s1.getReg .x11 + 8#64) (s1.getReg .x18)).getMem (word outBase) = _
    rw [readMem_writeMem, haddr1, if_neg (out_ne outBase (by unfold MEMORY_BYTES at hout_lt; omega)),
      readMem_writeMem, BitVec.add_zero, ha1, if_pos rfl, hx8]
  · change ((s.setMem (s.getReg .x11 + 0#64) (s.getReg .x8)).setMem
      (s1.getReg .x11 + 8#64) (s1.getReg .x18)).getMem (word (outBase + 8)) = _
    rw [readMem_writeMem, haddr1, if_pos rfl]; exact hx18

/-- Instructions 8..10 (`dot = ux*vx + uy*vy`): 3 steps, 5 cycles. -/
private theorem step_dot {regions : MemoryRegions} {s : State} {u v : Vec2}
    (hpc : s.pc = 0x1020)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 u.x) (hx9 : s.getReg .x9 = BitVec.ofInt 64 v.x)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 u.y) (hx19 : s.getReg .x19 = BitVec.ofInt 64 v.y) :
    ∃ s3, GuardedRunsLE regions image s s3 3 5 ∧
      s3.pc = 0x102c ∧ s3.getReg .x6 = BitVec.ofInt 64 (u.dot v) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → s3.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.MUL .x6 .x8 .x9)
  let s2 := execInstrBr s1 (.MUL .x7 .x18 .x19)
  let s3 := execInstrBr s2 (.ADD .x6 .x6 .x7)
  have pc1 : s1.pc = 0x1024 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1028 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x102c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have r : GuardedRunsLE regions image s s3 3 5 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 8 (.base (.MUL .x6 .x8 .x9)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 9 (.base (.MUL .x7 .x18 .x19)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 10 (.base (.ADD .x6 .x6 .x7)) (by decide) pc2 rfl) rfl rfl)
  refine ⟨s3, r, pc3, ?_, ?_⟩
  · change s.getReg .x8 * s.getReg .x9 + s.getReg .x18 * s.getReg .x19 = _
    rw [hx8, hx9, hx18, hx19, ofInt_mul, ofInt_mul, ofInt_add]; rfl
  · intro r h6 h7
    simp [s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h6, h7]

/-- Instructions 11..15 (`q = roundAway dot nu`): 5 steps, 8 cycles. -/
private theorem step_q {regions : MemoryRegions} {s : State} {dot nu : Int}
    (hpc : s.pc = 0x102c)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 dot) (hx20 : s.getReg .x20 = BitVec.ofInt 64 nu)
    (hdot : |2 * dot| < 2^36) (hnu1 : 1 ≤ nu) (hnu2 : nu < 2^35) :
    ∃ s5, GuardedRunsLE regions image s s5 5 8 ∧
      s5.pc = 0x1040 ∧ s5.getReg .x6 = BitVec.ofInt 64 (roundAway dot nu) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → s5.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.SLLI .x6 .x6 1)
  let s2 := execInstrBr s1 (.DIV .x6 .x6 .x20)
  let s3 := execInstrBr s2 (.SLT .x7 .x0 .x6)
  let s4 := execInstrBr s3 (.ADD .x6 .x6 .x7)
  let s5 := execInstrBr s4 (.SRAI .x6 .x6 1)
  have pc1 : s1.pc = 0x1030 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1034 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1038 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x103c := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1040 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have r : GuardedRunsLE regions image s s5 5 8 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 11 (.base (.SLLI .x6 .x6 1)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 12 (.base (.DIV .x6 .x6 .x20)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 13 (.base (.SLT .x7 .x0 .x6)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 14 (.base (.ADD .x6 .x6 .x7)) (by decide) pc3 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s4 15 (.base (.SRAI .x6 .x6 1)) (by decide) pc4 rfl) rfl rfl)
  set m := (2 * dot).tdiv nu
  have h2d_b : -2^63 + 1 ≤ 2 * dot ∧ 2 * dot < 2^63 := by
    rw [abs_lt] at hdot; have : (2^36 : Int) < 2^63 - 1 := by norm_num
    constructor <;> linarith
  have hnu_b : nu < 2^63 := by
    have : (2^35 : Int) < 2^63 := by norm_num
    linarith
  have hm_b : -2^62 ≤ m ∧ m < 2^62 := by
    have hdiv := Int.mul_tdiv_add_tmod (2 * dot) nu
    have hr1 : (2 * dot).tmod nu < nu := Int.tmod_lt_of_pos (2 * dot) (by omega)
    have hr2 : -nu < (2 * dot).tmod nu := by
      by_cases h0 : 0 ≤ 2 * dot
      · have := Int.tmod_nonneg (b := nu) h0; omega
      · have := Int.tmod_lt_of_pos (-(2 * dot)) (by omega : 0 < nu)
        rw [Int.neg_tmod] at this; omega
    have h36 : (2^36 : Int) + 2^35 < 2^62 := by norm_num
    rw [abs_lt] at hdot
    constructor <;> nlinarith
  have hs1_x6 : s1.getReg .x6 = BitVec.ofInt 64 (2 * dot) := by
    change s.getReg .x6 <<< (1 : Nat) = _; rw [hx6, ofInt_slli1]
  have hs2_x6 : s2.getReg .x6 = BitVec.ofInt 64 m := by
    change (if s1.getReg .x20 == 0#64 then _ else (s1.getReg .x6).sdiv (s1.getReg .x20)) = _
    have h20 : s1.getReg .x20 = BitVec.ofInt 64 nu := hx20
    have hnz : (BitVec.ofInt 64 nu == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have h1 := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) hnu_b] at h1
      have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
      rw [h0] at h1; omega
    rw [h20, hnz, hs1_x6]
    exact ofInt_sdiv h2d_b.1 h2d_b.2 hnu1 hnu_b
  have hs3_x7 : s3.getReg .x7 = BitVec.ofInt 64 (if 0 < m then 1 else 0) := by
    change (if (0#64 : BitVec 64).slt (s2.getReg .x6) then 1#64 else 0#64) = _
    rw [hs2_x6]
    exact ofInt_slt_zero (by linarith [show (2^62 : Int) < 2^63 by norm_num])
      (by linarith [show (2^62 : Int) < 2^63 by norm_num])
  have hs4_x6 : s4.getReg .x6 = BitVec.ofInt 64 (m + if 0 < m then 1 else 0) := by
    change s2.getReg .x6 + s3.getReg .x7 = _
    rw [hs2_x6, hs3_x7, ofInt_add]
  refine ⟨s5, r, pc5, ?_, ?_⟩
  · change (s4.getReg .x6).sshiftRight 1 = _
    rw [hs4_x6]
    have h62 : (2^62 : Int) + 1 < 2^63 := by norm_num
    have hlo : -(2^63 : Int) ≤ m + if 0 < m then 1 else 0 := by split <;> linarith
    have hhi : m + (if 0 < m then 1 else 0) < 2^63 := by split <;> linarith
    exact ofInt_srai1 hlo hhi
  · intro r h6 h7
    simp [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h6, h7]

/-- Instructions 16..19 (`v' = v - q*u`): 4 steps, 6 cycles. -/
private theorem step_vnew {regions : MemoryRegions} {s : State} {u v : Vec2} {q : Int}
    (hpc : s.pc = 0x1040)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 q)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 u.x) (hx9 : s.getReg .x9 = BitVec.ofInt 64 v.x)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 u.y) (hx19 : s.getReg .x19 = BitVec.ofInt 64 v.y) :
    ∃ s4, GuardedRunsLE regions image s s4 4 6 ∧
      s4.pc = 0x1050 ∧
      s4.getReg .x28 = BitVec.ofInt 64 (v.subMul q u).x ∧
      s4.getReg .x29 = BitVec.ofInt 64 (v.subMul q u).y ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s4.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.MUL .x7 .x6 .x8)
  let s2 := execInstrBr s1 (.SUB .x28 .x9 .x7)
  let s3 := execInstrBr s2 (.MUL .x7 .x6 .x18)
  let s4 := execInstrBr s3 (.SUB .x29 .x19 .x7)
  have pc1 : s1.pc = 0x1044 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1048 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x104c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1050 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have r : GuardedRunsLE regions image s s4 4 6 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 16 (.base (.MUL .x7 .x6 .x8)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 17 (.base (.SUB .x28 .x9 .x7)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 18 (.base (.MUL .x7 .x6 .x18)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 19 (.base (.SUB .x29 .x19 .x7)) (by decide) pc3 rfl) rfl rfl)
  refine ⟨s4, r, pc4, ?_, ?_, ?_⟩
  · change s.getReg .x9 - s.getReg .x6 * s.getReg .x8 = _
    rw [hx9, hx6, hx8, ofInt_mul, ofInt_sub]; rfl
  · change s.getReg .x19 - s.getReg .x6 * s.getReg .x18 = _
    rw [hx19, hx6, hx18, ofInt_mul, ofInt_sub]; rfl
  · intro r h7 h28 h29
    simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h28, h29]

/-- Instructions 20..22 (`nv' = vx'^2 + vy'^2`): 3 steps, 5 cycles. -/
private theorem step_nv {regions : MemoryRegions} {s : State} {w : Vec2}
    (hpc : s.pc = 0x1050)
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 w.x) (hx29 : s.getReg .x29 = BitVec.ofInt 64 w.y) :
    ∃ s3, GuardedRunsLE regions image s s3 3 5 ∧
      s3.pc = 0x105c ∧ s3.getReg .x21 = BitVec.ofInt 64 w.norm ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x21 → s3.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.MUL .x6 .x28 .x28)
  let s2 := execInstrBr s1 (.MUL .x7 .x29 .x29)
  let s3 := execInstrBr s2 (.ADD .x21 .x6 .x7)
  have pc1 : s1.pc = 0x1054 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1058 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x105c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have r : GuardedRunsLE regions image s s3 3 5 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 20 (.base (.MUL .x6 .x28 .x28)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 21 (.base (.MUL .x7 .x29 .x29)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 22 (.base (.ADD .x21 .x6 .x7)) (by decide) pc2 rfl) rfl rfl)
  refine ⟨s3, r, pc3, ?_, ?_⟩
  · change s.getReg .x28 * s.getReg .x28 + s.getReg .x29 * s.getReg .x29 = _
    rw [hx28, hx29, ofInt_mul, ofInt_mul, ofInt_add]; unfold Vec2.norm; congr 1; ring
  · intro r h6 h7 h21
    simp [s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h6, h7, h21]

/-- Instructions 24..29 (swap + jump back to `0x1020`): 6 steps, 6 cycles. -/
private theorem step_swap {regions : MemoryRegions} {s : State} {u w : Vec2} {outBase : Nat}
    (hpc : s.pc = 0x1060)
    (ha1 : s.getReg .x11 = word outBase)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 u.x) (hx18 : s.getReg .x18 = BitVec.ofInt 64 u.y)
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 w.x) (hx29 : s.getReg .x29 = BitVec.ofInt 64 w.y)
    (hx21 : s.getReg .x21 = BitVec.ofInt 64 w.norm) :
    ∃ s6, GuardedRunsLE regions image s s6 6 6 ∧
      s6.pc = 0x1020 ∧ s6.getReg .x11 = word outBase ∧
      s6.getReg .x8 = BitVec.ofInt 64 w.x ∧ s6.getReg .x9 = BitVec.ofInt 64 u.x ∧
      s6.getReg .x18 = BitVec.ofInt 64 w.y ∧ s6.getReg .x19 = BitVec.ofInt 64 u.y ∧
      s6.getReg .x20 = BitVec.ofInt 64 w.norm := by
  let s1 := execInstrBr s (.ADDI .x9 .x8 0)
  let s2 := execInstrBr s1 (.ADDI .x8 .x28 0)
  let s3 := execInstrBr s2 (.ADDI .x19 .x18 0)
  let s4 := execInstrBr s3 (.ADDI .x18 .x29 0)
  let s5 := execInstrBr s4 (.ADDI .x20 .x21 0)
  let s6 := execInstrBr s5 (.JAL .x0 (-84))
  have pc1 : s1.pc = 0x1064 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1068 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x106c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1070 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1074 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have pc6 : s6.pc = 0x1020 := by change s5.pc + signExtend21 (-84#21) = _; rw [pc5]; rfl
  have r : GuardedRunsLE regions image s s6 6 6 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 24 (.base (.ADDI .x9 .x8 0)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 25 (.base (.ADDI .x8 .x28 0)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 26 (.base (.ADDI .x19 .x18 0)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 27 (.base (.ADDI .x18 .x29 0)) (by decide) pc3 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s4 28 (.base (.ADDI .x20 .x21 0)) (by decide) pc4 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s5 29 (.base (.JAL .x0 (-84))) (by decide) pc5 rfl) rfl rfl)
  refine ⟨s6, r, pc6, ha1, ?_, ?_, ?_, ?_, ?_⟩
  · change s.getReg .x28 + 0#64 = _; rw [BitVec.add_zero, hx28]
  · change s.getReg .x8 + 0#64 = _; rw [BitVec.add_zero, hx8]
  · change s.getReg .x29 + 0#64 = _; rw [BitVec.add_zero, hx29]
  · change s.getReg .x18 + 0#64 = _; rw [BitVec.add_zero, hx18]
  · change s.getReg .x21 + 0#64 = _; rw [BitVec.add_zero, hx21]

private structure LoopState (gs : GState) (outBase : Nat) (s : State) : Prop where
  pc : s.pc = 0x1020
  a1 : s.getReg .x11 = word outBase
  rux : s.getReg .x8 = BitVec.ofInt 64 gs.u.x
  rvx : s.getReg .x9 = BitVec.ofInt 64 gs.v.x
  ruy : s.getReg .x18 = BitVec.ofInt 64 gs.u.y
  rvy : s.getReg .x19 = BitVec.ofInt 64 gs.v.y
  rnu : s.getReg .x20 = BitVec.ofInt 64 gs.u.norm

private theorem dot_bound {u v : Vec2} (hu : u.norm < 2^35) (hv : v.norm < 2^35) :
    |2 * u.dot v| < 2^36 := by
  have h1 : 2 * u.dot v ≤ u.norm + v.norm := by
    unfold Vec2.dot Vec2.norm
    have hx : 0 ≤ (u.x - v.x)^2 := sq_nonneg _
    have hy : 0 ≤ (u.y - v.y)^2 := sq_nonneg _
    linarith
  have h2 : -(u.norm + v.norm) ≤ 2 * u.dot v := by
    unfold Vec2.dot Vec2.norm
    have hx : 0 ≤ (u.x + v.x)^2 := sq_nonneg _
    have hy : 0 ≤ (u.y + v.y)^2 := sq_nonneg _
    linarith
  rw [abs_lt]
  have h36 : (2^35 : Int) + 2^35 = 2^36 := by norm_num
  constructor <;> linarith

/-- One round of the 35-instruction loop:
- If `¬ gs.done`: 22 steps, 31 cycles, reaches `LoopState gs.next`.
- If `gs.done`: 16 steps, 25 cycles, reaches exit `0x1078` with `x8 = gs.u.x, x18 = gs.u.y`. -/
private theorem loop_round {regions : MemoryRegions} {gs : GState} {outBase : Nat} {s : State}
    (hs : LoopState gs outBase s)
    (hnu1 : 1 ≤ gs.u.norm) (hu : gs.u.norm < 2^35) (hv : gs.v.norm < 2^35) :
    (¬ gs.done → ∃ s', GuardedRunsLE regions image s s' 22 31 ∧ LoopState gs.next outBase s') ∧
    (gs.done → ∃ s', GuardedRunsLE regions image s s' 16 25 ∧
      s'.pc = 0x1078 ∧ s'.getReg .x11 = word outBase ∧
      s'.getReg .x8 = BitVec.ofInt 64 gs.u.x ∧ s'.getReg .x18 = BitVec.ofInt 64 gs.u.y) := by
  obtain ⟨s1, r1, pc1, hx6_1, hreg1⟩ := step_dot hs.pc hs.rux hs.rvx hs.ruy hs.rvy
  obtain ⟨s2, r2, pc2, hx6_2, hreg2⟩ := step_q pc1 hx6_1
    (by rw [hreg1 .x20 (by decide) (by decide)]; exact hs.rnu)
    (dot_bound hu hv) hnu1 hu
  obtain ⟨s3, r3, pc3, hx28_3, hx29_3, hreg3⟩ := step_vnew pc2 hx6_2
    (by rw [hreg2 .x8 (by decide) (by decide), hreg1 .x8 (by decide) (by decide)]; exact hs.rux)
    (by rw [hreg2 .x9 (by decide) (by decide), hreg1 .x9 (by decide) (by decide)]; exact hs.rvx)
    (by rw [hreg2 .x18 (by decide) (by decide), hreg1 .x18 (by decide) (by decide)]; exact hs.ruy)
    (by rw [hreg2 .x19 (by decide) (by decide), hreg1 .x19 (by decide) (by decide)]; exact hs.rvy)
  obtain ⟨s4, r4, pc4, hx21_4, hreg4⟩ := step_nv pc3 hx28_3 hx29_3
  have hs4_a1 : s4.getReg .x11 = word outBase := by
    rw [hreg4 .x11 (by decide) (by decide) (by decide), hreg3 .x11 (by decide) (by decide) (by decide),
      hreg2 .x11 (by decide) (by decide), hreg1 .x11 (by decide) (by decide)]; exact hs.a1
  have hs4_x8 : s4.getReg .x8 = BitVec.ofInt 64 gs.u.x := by
    rw [hreg4 .x8 (by decide) (by decide) (by decide), hreg3 .x8 (by decide) (by decide) (by decide),
      hreg2 .x8 (by decide) (by decide), hreg1 .x8 (by decide) (by decide)]; exact hs.rux
  have hs4_x18 : s4.getReg .x18 = BitVec.ofInt 64 gs.u.y := by
    rw [hreg4 .x18 (by decide) (by decide) (by decide), hreg3 .x18 (by decide) (by decide) (by decide),
      hreg2 .x18 (by decide) (by decide), hreg1 .x18 (by decide) (by decide)]; exact hs.ruy
  have hs4_x20 : s4.getReg .x20 = BitVec.ofInt 64 gs.u.norm := by
    rw [hreg4 .x20 (by decide) (by decide) (by decide), hreg3 .x20 (by decide) (by decide) (by decide),
      hreg2 .x20 (by decide) (by decide), hreg1 .x20 (by decide) (by decide)]; exact hs.rnu
  have hs4_x28 : s4.getReg .x28 = BitVec.ofInt 64 gs.vNext.x := by
    rw [hreg4 .x28 (by decide) (by decide) (by decide)]; exact hx28_3
  have hs4_x29 : s4.getReg .x29 = BitVec.ofInt 64 gs.vNext.y := by
    rw [hreg4 .x29 (by decide) (by decide) (by decide)]; exact hx29_3
  let s5 := execInstrBr s4 (.BGEU .x21 .x20 28)
  have r_pre : GuardedRunsLE regions image s s5 16 25 :=
    r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo
      (GuardedRunsLE.ordinary (fetch_of_code image s4 23 (.base (.BGEU .x21 .x20 28)) (by decide) pc4 rfl) rfl rfl)
  have hs5_reg : ∀ r, s5.getReg r = s4.getReg r := fun r => by
    dsimp [s5, execInstrBr]; split <;> simp
  have hnv_le : gs.vNext.norm ≤ gs.v.norm := norm_subMul_le gs.u gs.v (by omega)
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_iff : (s4.getReg .x21).ult (s4.getReg .x20) = true ↔ gs.vNext.norm < gs.u.norm := by
    rw [hx21_4, hs4_x20]
    exact ofInt_ult_iff gs.vNext.norm_nonneg (by dsimp only [GState.vNext, GState.q] at hnv_le; linarith) (by omega) (by linarith)
  constructor
  · intro hnd
    have hlt : gs.vNext.norm < gs.u.norm := not_le.mp hnd
    have hult : (s4.getReg .x21).ult (s4.getReg .x20) = true := hult_iff.mpr hlt
    have pc5 : s5.pc = 0x1060 := by
      dsimp [s5, execInstrBr]
      rw [if_neg (by simp [hult]), MachineState.setPC, pc4]; rfl
    obtain ⟨s6, r6, pc6, ha1, hx8, hx9, hx18, hx19, hx20⟩ := step_swap pc5
      (by rw [hs5_reg]; exact hs4_a1) (by rw [hs5_reg]; exact hs4_x8)
      (by rw [hs5_reg]; exact hs4_x18) (by rw [hs5_reg]; exact hs4_x28)
      (by rw [hs5_reg]; exact hs4_x29) (by rw [hs5_reg]; exact hx21_4)
    exact ⟨s6, r_pre.thenDo r6, ⟨pc6, ha1, hx8, hx9, hx18, hx19, hx20⟩⟩
  · intro hdone
    have hnot : ¬ (s4.getReg .x21).ult (s4.getReg .x20) = true := by
      rw [hult_iff]; exact not_lt.mpr hdone
    have pc5 : s5.pc = 0x1078 := by
      dsimp [s5, execInstrBr]
      rw [if_pos hnot, MachineState.setPC, pc4]; rfl
    exact ⟨s5, r_pre, pc5, by rw [hs5_reg]; exact hs4_a1,
      by rw [hs5_reg]; exact hs4_x8, by rw [hs5_reg]; exact hs4_x18⟩

/-- Compose `r` nonterminal rounds starting from `s0`. -/
private theorem loop_rounds {regions : MemoryRegions} {gs0 : GState} {outBase : Nat} {s : State}
    (hdet : gs0.u.det gs0.v ≠ 0) (hu0 : gs0.u.norm < 2^35) (hv0 : gs0.v.norm < 2^35)
    (hs : LoopState gs0 outBase s) :
    ∀ r, (∀ i < r, ¬ (iterState gs0 i).done) →
      ∃ st, GuardedRunsLE regions image s st (22 * r) (31 * r) ∧
        LoopState (iterState gs0 r) outBase st ∧
        (iterState gs0 r).u.norm < 2^35 ∧ (iterState gs0 r).v.norm < 2^35 := by
  intro r
  induction r with
  | zero => intro _; exact ⟨s, GuardedRunsLE.zero _ _ _, hs, hu0, hv0⟩
  | succ r ih =>
    intro hall
    obtain ⟨sm, hm, hsm, hum, hvm⟩ := ih (fun i hi => hall i (by omega))
    have hnd : ¬ (iterState gs0 r).done := hall r (by omega)
    have hnu1 : 1 ≤ (iterState gs0 r).u.norm := iterState_u_norm_pos hdet r
    obtain ⟨sn, hn, hsn⟩ := (loop_round hsm hnu1 hum hvm).1 hnd
    have hun' : (iterState gs0 (r + 1)).u.norm < 2^35 := by
      have : (iterState gs0 r).vNext.norm < (iterState gs0 r).u.norm := not_le.mp hnd
      exact this.trans hum
    exact ⟨sn, by simpa only [Nat.mul_succ] using hm.thenDo hn, hsn, hun', hum⟩

/-- Lattice preservation: every iterate `(u, v)` stays in the column lattice of `basis`. -/
private theorem iterState_inLattice (basis : Basis 2) :
    let gs0 : GState := ⟨⟨basis 0 0, basis 1 0⟩, ⟨basis 0 1, basis 1 1⟩⟩
    ∀ n, InLattice basis (fun i => match i with | ⟨0, _⟩ => (iterState gs0 n).u.x | ⟨1, _⟩ => (iterState gs0 n).u.y) ∧
         InLattice basis (fun i => match i with | ⟨0, _⟩ => (iterState gs0 n).v.x | ⟨1, _⟩ => (iterState gs0 n).v.y) := by
  intro gs0 n
  induction n with
  | zero =>
    constructor
    · refine ⟨fun j => if j = 0 then 1 else 0, fun i => ?_⟩
      fin_cases i <;> simp [iterState, gs0, Fin.sum_univ_two]
    · refine ⟨fun j => if j = 1 then 1 else 0, fun i => ?_⟩
      fin_cases i <;> simp [iterState, gs0, Fin.sum_univ_two]
  | succ n ih =>
    obtain ⟨⟨cu, hcu⟩, ⟨cv, hcv⟩⟩ := ih
    set st := iterState gs0 n
    constructor
    · refine ⟨fun j => cv j - st.q * cu j, fun i => ?_⟩
      have hu := hcu i; have hv := hcv i
      fin_cases i <;> simp only [iterState, GState.next, GState.vNext, Vec2.subMul, Fin.sum_univ_two] at hu hv ⊢ <;>
        linear_combination hv - st.q * hu
    · exact ⟨cu, hcu⟩

/-- `k = 1`, `p ∈ {1, 2}` certificate run (`7` cycles ≤ `474`). -/
theorem run_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let W := 474
    let S := 3680
    let result := execute image W (riscvDimensionInitial p image basis S 87967528 81863009)
      (some (dimensionRegions p 1 image S 87967528 81863009))
    result.exit = .success ∧
      HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput p 1 87967528 81863009 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have ow : outputLimbs p 87967528 81863009 = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p = 17 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  rw [hbits] at hfit
  have hregs : dimensionRegions p 1 image S 87967528 81863009 =
      { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 32) } := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
      Image.byteSize, image, DIMENSION_INPUT_BASE, WORD_BITS, iw, ow, S]
  have hout : riscvDimensionOutputBase p 1 = 0x200010 := by
    simp [riscvDimensionOutputBase, inputBytes, DIMENSION_INPUT_BASE, iw]
  set s0 := riscvDimensionInitial p image basis S 87967528 81863009
  set regs := dimensionRegions p 1 image S 87967528 81863009
  let s1 := execInstrBr s0 (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.BEQ .x12 .x13 116)
  have hload0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [show regs = _ from hregs]
    exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hst0 : regs.permits image (word 0x200010).toNat 8 true = true := by
    rw [show regs = _ from hregs]
    exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200010 + 8)).toNat 8 true = true := by
    rw [show regs = _ from hregs]
    exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inr (by decide)))
  have ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have r01 : GuardedRunsLE regs image s0 s2 2 2 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s0 0 (.base (.LD .x8 .x10 8)) (by decide) rfl rfl)
      (by change regs.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0]; exact hload0)
      (by change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _
          rw [ha0, show word DIMENSION_INPUT_BASE + 8#64 = word (DIMENSION_INPUT_BASE + 8) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 1 (.base (.BEQ .x12 .x13 116)) (by decide) rfl rfl) rfl rfl)
  have hs1_12 : s1.getReg .x12 = 1#64 := rfl
  have hs1_13 : s1.getReg .x13 = 1#64 := by
    change BitVec.ofNat 64 (inputLimbs p) = 1#64; rw [iw]
  have pc2 : s2.pc = 0x1078 := by
    dsimp [s2, execInstrBr]; rw [hs1_12, hs1_13]; rfl
  have hs2_reg : ∀ r, s2.getReg r = s1.getReg r := fun r => by
    dsimp [s2, execInstrBr]; rw [hs1_12, hs1_13]; rfl
  have ha1_2 : s2.getReg .x11 = word 0x200010 := by
    rw [hs2_reg]; change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; rw [hout]
  have hx8_2 : s2.getReg .x8 = BitVec.ofInt 64 (basis 0 0) := by
    rw [hs2_reg]; exact initial_entry_k1 hp image basis S 87967528 81863009
  have hx18_2 : s2.getReg .x18 = 0#64 := by rw [hs2_reg]; rfl
  obtain ⟨fin, rexit, fpc, fx5, fx10, fm0, _⟩ := step_exit pc2 ha1_2 hx8_2 hx18_2
    (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  obtain ⟨hexit, hstate, hcyc⟩ := (r01.thenDo rexit).halt_success (fuel := W)
    (fetch_of_code image fin 34 (.base .ECALL) (by decide) fpc rfl) fx5 fx10 (by omega)
  refine ⟨hexit, ?_, by omega⟩
  have hdec : riscvDimensionOutput p 1 87967528 81863009 (execute image W s0 (some regs)).state =
      fun _ => basis 0 0 := by
    funext i; fin_cases i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
      hout, hstate]
    rw [fm0]
    have h0 := hfit 0 0
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hdec]
  have hnz : basis 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hdet
  refine ⟨fun h => hnz (congrFun h 0), ⟨fun _ => 1, fun i => by fin_cases i; simp⟩, ?_⟩
  unfold HermiteLengthBound
  have hsq : squaredNorm (fun _ : Fin 1 => basis 0 0) = (basis 0 0)^2 := by simp [squaredNorm]
  rw [hsq, show ((1 : Nat) : ℝ) = 1 by norm_num, inv_one, Real.rpow_one, Matrix.det_fin_one,
    Int.cast_pow, Real.sqrt_sq_eq_abs, ← Int.cast_abs]
  have habs_nn : (0 : ℝ) ≤ ((|basis 0 0| : Int) : ℝ) := by exact_mod_cast abs_nonneg (basis 0 0)
  have hratio : (1 : ℝ) ≤ (87967528 : ℝ) / (81863009 : ℝ) := by norm_num
  norm_num only [Nat.cast_ofNat]
  nlinarith

/-- Entry body for `k = 2` (insns 2..7: 3 loads + `nu = ux^2 + uy^2`, 6 steps / 8 cycles). -/
private theorem step_k2_loads {regs : MemoryRegions} {s2 : State} {ux vx uy vy : Int} {outBase : Nat}
    (hpc : s2.pc = 0x1008)
    (ha0 : s2.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s2.getReg .x11 = word outBase)
    (hx8 : s2.getReg .x8 = BitVec.ofInt 64 ux)
    (hm1 : s2.getMem (word DIMENSION_INPUT_BASE + 16#64) = BitVec.ofInt 64 vx)
    (hm2 : s2.getMem (word DIMENSION_INPUT_BASE + 24#64) = BitVec.ofInt 64 uy)
    (hm3 : s2.getMem (word DIMENSION_INPUT_BASE + 32#64) = BitVec.ofInt 64 vy)
    (hld1 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true)
    (hld2 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true)
    (hld3 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true) :
    ∃ s8, GuardedRunsLE regs image s2 s8 6 8 ∧
      LoopState ⟨⟨ux, uy⟩, ⟨vx, vy⟩⟩ outBase s8 := by
  let s3 := execInstrBr s2 (.LD .x9 .x10 16)
  let s4 := execInstrBr s3 (.LD .x18 .x10 24)
  let s5 := execInstrBr s4 (.LD .x19 .x10 32)
  let s6 := execInstrBr s5 (.MUL .x6 .x8 .x8)
  let s7 := execInstrBr s6 (.MUL .x7 .x18 .x18)
  let s8 := execInstrBr s7 (.ADD .x20 .x6 .x7)
  have pc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [hpc]; rfl
  have pc4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have pc6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have pc7 : s7.pc = 0x101c := by change s6.pc + 4 = _; rw [pc6]; rfl
  have pc8 : s8.pc = 0x1020 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have ha0_3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have ha0_4 : s4.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have r : GuardedRunsLE regs image s2 s8 6 8 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s2 2 (.base (.LD .x9 .x10 16)) (by decide) hpc rfl)
      (by change regs.permits image (s2.getReg .x10 + 16#64).toNat 8 false = true; rw [ha0]; exact hld1)
      (by change (if accessValid (s2.getReg .x10 + 16#64) 8 then some s3 else none) = _
          rw [ha0, show word DIMENSION_INPUT_BASE + 16#64 = word (DIMENSION_INPUT_BASE + 16) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 3 (.base (.LD .x18 .x10 24)) (by decide) pc3 rfl)
      (by change regs.permits image (s3.getReg .x10 + 24#64).toNat 8 false = true; rw [ha0_3]; exact hld2)
      (by change (if accessValid (s3.getReg .x10 + 24#64) 8 then some s4 else none) = _
          rw [ha0_3, show word DIMENSION_INPUT_BASE + 24#64 = word (DIMENSION_INPUT_BASE + 24) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s4 4 (.base (.LD .x19 .x10 32)) (by decide) pc4 rfl)
      (by change regs.permits image (s4.getReg .x10 + 32#64).toNat 8 false = true; rw [ha0_4]; exact hld3)
      (by change (if accessValid (s4.getReg .x10 + 32#64) 8 then some s5 else none) = _
          rw [ha0_4, show word DIMENSION_INPUT_BASE + 32#64 = word (DIMENSION_INPUT_BASE + 32) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s5 5 (.base (.MUL .x6 .x8 .x8)) (by decide) pc5 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s6 6 (.base (.MUL .x7 .x18 .x18)) (by decide) pc6 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s7 7 (.base (.ADD .x20 .x6 .x7)) (by decide) pc7 rfl) rfl rfl)
  refine ⟨s8, r, pc8, ha1, hx8, ?_, ?_, ?_, ?_⟩
  · change s2.getMem (s2.getReg .x10 + 16#64) = _; rw [ha0, hm1]
  · change s2.getMem (s2.getReg .x10 + 24#64) = _; rw [ha0, hm2]
  · change s2.getMem (s2.getReg .x10 + 32#64) = _; rw [ha0, hm3]
  · change s2.getReg .x8 * s2.getReg .x8 + s2.getMem (s2.getReg .x10 + 24#64) * s2.getMem (s2.getReg .x10 + 24#64) = _
    rw [hx8, ha0, hm2, ofInt_mul, ofInt_mul, ofInt_add]; unfold Vec2.norm; congr 1; ring

/-- `k = 2`, `p = 2` certificate run (`W = 474` cycles, `S = 3680` bits). -/
theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let W := 474
    let S := 3680
    let result := execute image W (riscvDimensionInitial 2 image basis S 87967528 81863009)
      (some (dimensionRegions 2 2 image S 87967528 81863009))
    result.exit = .success ∧
      HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput 2 2 87967528 81863009 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs 2 = 1 := by decide
  have ow : outputLimbs 2 87967528 81863009 = 1 := by decide
  have hbits : riscvDimensionEntryBits 2 = 17 := by decide
  rw [hbits] at hfit
  have hregs : dimensionRegions 2 2 image S 87967528 81863009 =
      { input := (0x200000, 40), output := (0x200028, 16), scratch := (0x200038, 0) } := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
      Image.byteSize, image, DIMENSION_INPUT_BASE, WORD_BITS, iw, ow, S]
  have hout : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
  set s0 := riscvDimensionInitial 2 image basis S 87967528 81863009
  set regs := dimensionRegions 2 2 image S 87967528 81863009
  let s1 := execInstrBr s0 (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.BEQ .x12 .x13 116)
  have hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld1 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld2 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld3 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hst0 : regs.permits image (word 0x200028).toNat 8 true = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200028 + 8)).toNat 8 true = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hs1_12 : s1.getReg .x12 = 2#64 := rfl
  have hs1_13 : s1.getReg .x13 = 1#64 := by change BitVec.ofNat 64 (inputLimbs 2) = 1#64; rw [iw]
  have pc2 : s2.pc = 0x1008 := by dsimp [s2, execInstrBr]; rw [hs1_12, hs1_13]; rfl
  have hs2_eq : ∀ r, s2.getReg r = s1.getReg r := fun r => by dsimp [s2, execInstrBr]; rw [hs1_12, hs1_13]; rfl
  have hs2_mem : ∀ a, s2.getMem a = s0.getMem a := fun a => by dsimp [s2, execInstrBr]; rw [hs1_12, hs1_13]; rfl
  have ha0_0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have r01 : GuardedRunsLE regs image s0 s2 2 2 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s0 0 (.base (.LD .x8 .x10 8)) (by decide) rfl rfl)
      (by change regs.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0_0]; exact hld0)
      (by change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _
          rw [ha0_0, show word DIMENSION_INPUT_BASE + 8#64 = word (DIMENSION_INPUT_BASE + 8) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 1 (.base (.BEQ .x12 .x13 116)) (by decide) rfl rfl) rfl rfl)
  let gs0 : GState := ⟨⟨basis 0 0, basis 1 0⟩, ⟨basis 0 1, basis 1 1⟩⟩
  have hmem0 : s0.getMem (word DIMENSION_INPUT_BASE + 8#64) = BitVec.ofInt 64 (basis 0 0) :=
    initial_entry_k2 image basis S 87967528 81863009 0 0
  have hmem1 : s0.getMem (word DIMENSION_INPUT_BASE + 16#64) = BitVec.ofInt 64 (basis 0 1) :=
    initial_entry_k2 image basis S 87967528 81863009 0 1
  have hmem2 : s0.getMem (word DIMENSION_INPUT_BASE + 24#64) = BitVec.ofInt 64 (basis 1 0) :=
    initial_entry_k2 image basis S 87967528 81863009 1 0
  have hmem3 : s0.getMem (word DIMENSION_INPUT_BASE + 32#64) = BitVec.ofInt 64 (basis 1 1) :=
    initial_entry_k2 image basis S 87967528 81863009 1 1
  have ha1_0 : s0.getReg .x11 = word 0x200028 := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase 2 2) = _; rw [hout]
  have ha1_1 : s1.getReg .x11 = word 0x200028 := by
    simp only [s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    exact ha1_0
  have ha0_1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by
    simp only [s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    exact ha0_0
  have hx8_1 : s1.getReg .x8 = BitVec.ofInt 64 (basis 0 0) := by
    change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [ha0_0]; exact hmem0
  obtain ⟨s8, r28, hls0⟩ := step_k2_loads pc2
    (by rw [hs2_eq]; exact ha0_1)
    (by rw [hs2_eq]; exact ha1_1)
    (by rw [hs2_eq]; exact hx8_1)
    (by rw [hs2_mem]; exact hmem1)
    (by rw [hs2_mem]; exact hmem2)
    (by rw [hs2_mem]; exact hmem3)
    hld1 hld2 hld3
  have r_entry : GuardedRunsLE regs image s0 s8 8 10 := r01.thenDo r28
  have hdet0 : gs0.u.det gs0.v ≠ 0 := by
    have hd : gs0.u.det gs0.v = basis.det := by simp only [gs0, Vec2.det, Matrix.det_fin_two]; ring
    rwa [hd]
  have hnorm_lt : ∀ j : Fin 2, (basis 0 j)^2 + (basis 1 j)^2 < 2^35 := fun j => by
    have h0 := hfit 0 j; have h1 := hfit 1 j
    have ha0 : |basis 0 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have ha1 : |basis 1 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have hs0 : (basis 0 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
    have hs1 : (basis 1 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    have hlim : 2 * (131071 : Int)^2 < 2^35 := by norm_num
    linarith
  have hu0 : gs0.u.norm < 2^35 := hnorm_lt 0
  have hv0 : gs0.v.norm < 2^35 := hnorm_lt 1
  obtain ⟨r, hr15, hdone, hprev_nd⟩ := terminates_lt_15 hdet0 hu0
  obtain ⟨sr, rloop, hlsr, hur, hvr⟩ := loop_rounds hdet0 hu0 hv0 hls0 r hprev_nd
  have hnur1 : 1 ≤ (iterState gs0 r).u.norm := iterState_u_norm_pos hdet0 r
  obtain ⟨sterm, rterm, tpc, ta1, tx8, tx18⟩ := (loop_round hlsr hnur1 hur hvr).2 hdone
  obtain ⟨fin, rexit, fpc, fx5, fx10, fm0, fm1⟩ := step_exit tpc ta1 tx8 tx18
    (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  have htotal := r_entry.thenDo rloop |>.thenDo rterm |>.thenDo rexit
  obtain ⟨hexit, hstate, hcyc⟩ := htotal.halt_success (fuel := W)
    (fetch_of_code image fin 34 (.base .ECALL) (by decide) fpc rfl) fx5 fx10 (by omega)
  refine ⟨hexit, ?_, by omega⟩
  set u := (iterState gs0 r).u
  set v' := (iterState gs0 r).vNext
  have hux_b : -2^63 ≤ u.x ∧ u.x < 2^63 := by
    have h1 : u.x^2 < 2^35 := by have := sq_nonneg u.y; unfold Vec2.norm at hur; linarith
    have h2 : (2^35 : Int) < (2^18)^2 := by norm_num
    have h3 : |u.x| < 2^18 := by nlinarith [sq_abs u.x, abs_nonneg u.x]
    rw [abs_lt] at h3
    have h4 : (2^18 : Int) < 2^63 := by norm_num
    constructor <;> linarith
  have huy_b : -2^63 ≤ u.y ∧ u.y < 2^63 := by
    have h1 : u.y^2 < 2^35 := by have := sq_nonneg u.x; unfold Vec2.norm at hur; linarith
    have h2 : (2^35 : Int) < (2^18)^2 := by norm_num
    have h3 : |u.y| < 2^18 := by nlinarith [sq_abs u.y, abs_nonneg u.y]
    rw [abs_lt] at h3
    have h4 : (2^18 : Int) < 2^63 := by norm_num
    constructor <;> linarith
  have hdec : riscvDimensionOutput 2 2 87967528 81863009 (execute image W s0 (some regs)).state =
      fun i => match i with | ⟨0, _⟩ => u.x | ⟨1, _⟩ => u.y := by
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
        hout, hstate]
      rw [fm0]; exact BitVec.toInt_ofInt_eq_self (by decide) hux_b.1 hux_b.2
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero,
        hout, hstate]
      rw [fm1]; exact BitVec.toInt_ofInt_eq_self (by decide) huy_b.1 huy_b.2
  rw [hdec]
  have hdet_eq : |u.det v'| = |basis.det| := by
    have h1 : u.det v' = (iterState gs0 r).u.det (iterState gs0 r).v := Vec2.det_subMul _ _ _
    have h2 : |(iterState gs0 r).u.det (iterState gs0 r).v| = |gs0.u.det gs0.v| := iterState_det_abs gs0 r
    have h3 : gs0.u.det gs0.v = basis.det := by simp only [gs0, Vec2.det, Matrix.det_fin_two]; ring
    rw [h1, h2, h3]
  have hred : |2 * u.dot v'| ≤ u.norm := by
    change |2 * u.dot ((iterState gs0 r).v.subMul (roundAway (u.dot (iterState gs0 r).v) u.norm) u)| ≤ u.norm
    rw [Vec2.dot_subMul]
    exact roundAway_rem_bound hnur1
  exact reduced_short basis u v' hdet_eq hdet (iterState_inLattice basis r).1 hdone hred

end HermiteSVP.Gauss35
