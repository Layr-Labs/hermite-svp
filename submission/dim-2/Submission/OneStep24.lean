import Submission.Input
import Submission.Gauss

namespace HermiteSVP.OneStep24

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

/-- 24-instruction zero-branch, zero-loop 1-step orthogonal-projection RV64IM SVP solver
(`W = 33, S = 3328, γ = 463406/5 = 92681.2`). -/
def image : Image := ⟨[
  0x00853483, --  0: 0x1000 ld   x9,  8(x10)
  0x01053403, --  1: 0x1004 ld   x8,  16(x10)
  0x01853983, --  2: 0x1008 ld   x19, 24(x10)
  0x02053903, --  3: 0x100c ld   x18, 32(x10)
  0x02840333, --  4: 0x1010 mul  x6,  x8,  x8
  0x032903b3, --  5: 0x1014 mul  x7,  x18, x18
  0x00730a33, --  6: 0x1018 add  x20, x6,  x7
  0x02940333, --  7: 0x101c mul  x6,  x8,  x9
  0x033903b3, --  8: 0x1020 mul  x7,  x18, x19
  0x00730333, --  9: 0x1024 add  x6,  x6,  x7
  0x00131313, -- 10: 0x1028 slli x6,  x6,  1
  0x03434333, -- 11: 0x102c div  x6,  x6,  x20
  0x006023b3, -- 12: 0x1030 slt  x7,  x0,  x6
  0x00730333, -- 13: 0x1034 add  x6,  x6,  x7
  0x40135313, -- 14: 0x1038 srai x6,  x6,  1
  0x028303b3, -- 15: 0x103c mul  x7,  x6,  x8
  0x407484b3, -- 16: 0x1040 sub  x9,  x9,  x7
  0x032303b3, -- 17: 0x1044 mul  x7,  x6,  x18
  0x407989b3, -- 18: 0x1048 sub  x19, x19, x7
  0x0095b023, -- 19: 0x104c sd   x9,  0(x11)
  0x0135b423, -- 20: 0x1050 sd   x19, 8(x11)
  0x00100293, -- 21: 0x1054 addi x5,  x0,  1
  0x00000513, -- 22: 0x1058 addi x10, x0,  0
  0x00000073  -- 23: 0x105c ecall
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

private theorem initial_zero_above_input_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1)
    (S a b : Nat) (offset : Nat) (hoff : offset = 16 ∨ offset = 24 ∨ offset = 32)
    (hdata : DIMENSION_INPUT_BASE + 40 ≤ Riscv.dataBase image) :
    (riscvDimensionInitial p image basis S a b).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + offset)) = 0 := by
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hout : riscvDimensionOutputBase p 1 = DIMENSION_INPUT_BASE + 16 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hlt : DIMENSION_INPUT_BASE + offset < 2^64 := by unfold DIMENSION_INPUT_BASE; omega
  dsimp only [riscvDimensionInitial, MachineState.getMem, MachineState.setReg]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hout]
  rw [if_neg (by omega), if_neg (by omega)]

/-- Straight-line 4 loads (insns 0..3): 4 steps / 4 cycles. -/
private theorem step_loads {regs : MemoryRegions} {s0 : State} {vx ux vy uy : Int} {outBase : Nat}
    (hpc : s0.pc = 0x1000)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word outBase)
    (hm0 : s0.getMem (word DIMENSION_INPUT_BASE + 8#64) = BitVec.ofInt 64 vx)
    (hm1 : s0.getMem (word DIMENSION_INPUT_BASE + 16#64) = BitVec.ofInt 64 ux)
    (hm2 : s0.getMem (word DIMENSION_INPUT_BASE + 24#64) = BitVec.ofInt 64 vy)
    (hm3 : s0.getMem (word DIMENSION_INPUT_BASE + 32#64) = BitVec.ofInt 64 uy)
    (hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true)
    (hld1 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true)
    (hld2 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true)
    (hld3 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true) :
    ∃ s4, GuardedRunsLE regs image s0 s4 4 4 ∧
      s4.pc = 0x1010 ∧
      s4.getReg .x11 = word outBase ∧
      s4.getReg .x8 = BitVec.ofInt 64 ux ∧
      s4.getReg .x9 = BitVec.ofInt 64 vx ∧
      s4.getReg .x18 = BitVec.ofInt 64 uy ∧
      s4.getReg .x19 = BitVec.ofInt 64 vy := by
  let s1 := execInstrBr s0 (.LD .x9 .x10 8)
  let s2 := execInstrBr s1 (.LD .x8 .x10 16)
  let s3 := execInstrBr s2 (.LD .x19 .x10 24)
  let s4 := execInstrBr s3 (.LD .x18 .x10 32)
  have pc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have ha0_1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have ha0_2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have ha0_3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := ha0
  have r : GuardedRunsLE regs image s0 s4 4 4 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s0 0 (.base (.LD .x9 .x10 8)) (by decide) hpc rfl)
      (by change regs.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0]; exact hld0)
      (by change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _
          rw [ha0, show word DIMENSION_INPUT_BASE + 8#64 = word (DIMENSION_INPUT_BASE + 8) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 1 (.base (.LD .x8 .x10 16)) (by decide) pc1 rfl)
      (by change regs.permits image (s1.getReg .x10 + 16#64).toNat 8 false = true; rw [ha0_1]; exact hld1)
      (by change (if accessValid (s1.getReg .x10 + 16#64) 8 then some s2 else none) = _
          rw [ha0_1, show word DIMENSION_INPUT_BASE + 16#64 = word (DIMENSION_INPUT_BASE + 16) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 2 (.base (.LD .x19 .x10 24)) (by decide) pc2 rfl)
      (by change regs.permits image (s2.getReg .x10 + 24#64).toNat 8 false = true; rw [ha0_2]; exact hld2)
      (by change (if accessValid (s2.getReg .x10 + 24#64) 8 then some s3 else none) = _
          rw [ha0_2, show word DIMENSION_INPUT_BASE + 24#64 = word (DIMENSION_INPUT_BASE + 24) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 3 (.base (.LD .x18 .x10 32)) (by decide) pc3 rfl)
      (by change regs.permits image (s3.getReg .x10 + 32#64).toNat 8 false = true; rw [ha0_3]; exact hld3)
      (by change (if accessValid (s3.getReg .x10 + 32#64) 8 then some s4 else none) = _
          rw [ha0_3, show word DIMENSION_INPUT_BASE + 32#64 = word (DIMENSION_INPUT_BASE + 32) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
  refine ⟨s4, r, pc4, ha1, ?_, ?_, ?_, ?_⟩
  · change s0.getMem (s0.getReg .x10 + 16#64) = _; rw [ha0, hm1]
  · change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [ha0, hm0]
  · change s0.getMem (s0.getReg .x10 + 32#64) = _; rw [ha0, hm3]
  · change s0.getMem (s0.getReg .x10 + 24#64) = _; rw [ha0, hm2]

/-- Compute `nu` and `dot` (insns 4..9): 6 steps / 10 cycles. -/
private theorem step_nu_dot {regs : MemoryRegions} {s : State} {u v : Vec2}
    (hpc : s.pc = 0x1010)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 u.x)
    (hx9 : s.getReg .x9 = BitVec.ofInt 64 v.x)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 u.y)
    (hx19 : s.getReg .x19 = BitVec.ofInt 64 v.y) :
    ∃ s1, GuardedRunsLE regs image s s1 6 10 ∧
      s1.pc = 0x1028 ∧
      s1.getReg .x20 = BitVec.ofInt 64 u.norm ∧
      s1.getReg .x6 = BitVec.ofInt 64 (u.dot v) ∧
      ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → s1.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.MUL .x6 .x8 .x8)
  let s2 := execInstrBr s1 (.MUL .x7 .x18 .x18)
  let s3 := execInstrBr s2 (.ADD .x20 .x6 .x7)
  let s4 := execInstrBr s3 (.MUL .x6 .x8 .x9)
  let s5 := execInstrBr s4 (.MUL .x7 .x18 .x19)
  let s6 := execInstrBr s5 (.ADD .x6 .x6 .x7)
  have pc1 : s1.pc = 0x1014 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1018 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x101c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1020 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1024 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have pc6 : s6.pc = 0x1028 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have r : GuardedRunsLE regs image s s6 6 10 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 4 (.base (.MUL .x6 .x8 .x8)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 5 (.base (.MUL .x7 .x18 .x18)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 6 (.base (.ADD .x20 .x6 .x7)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 7 (.base (.MUL .x6 .x8 .x9)) (by decide) pc3 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s4 8 (.base (.MUL .x7 .x18 .x19)) (by decide) pc4 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s5 9 (.base (.ADD .x6 .x6 .x7)) (by decide) pc5 rfl) rfl rfl)
  refine ⟨s6, r, pc6, ?_, ?_, ?_⟩
  · change s.getReg .x8 * s.getReg .x8 + s.getReg .x18 * s.getReg .x18 = _
    rw [hx8, hx18, ofInt_mul, ofInt_mul, ofInt_add]; unfold Vec2.norm; congr 1; ring
  · change s.getReg .x8 * s.getReg .x9 + s.getReg .x18 * s.getReg .x19 = _
    rw [hx8, hx9, hx18, hx19, ofInt_mul, ofInt_mul, ofInt_add]; rfl
  · intro reg h6 h7 h20
    simp [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h6, h7, h20]

/-- Compute `q` (insns 10..14): 5 steps / 8 cycles. Handles both `nu > 0` (`q = roundAway dot nu`) and `nu = 0` (`q = -1`). -/
private theorem step_q_general {regs : MemoryRegions} {s : State} {dot nu : Int}
    (hpc : s.pc = 0x1028)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 dot)
    (hx20 : s.getReg .x20 = BitVec.ofInt 64 nu)
    (hcase : (dot = 0 ∧ nu = 0) ∨ (|2 * dot| < 2^36 ∧ 1 ≤ nu ∧ nu < 2^35)) :
    ∃ s1, GuardedRunsLE regs image s s1 5 8 ∧
      s1.pc = 0x103c ∧
      s1.getReg .x6 = BitVec.ofInt 64 (if nu = 0 then -1 else roundAway dot nu) ∧
      ∀ r, r ≠ .x6 → r ≠ .x7 → s1.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.SLLI .x6 .x6 1)
  let s2 := execInstrBr s1 (.DIV .x6 .x6 .x20)
  let s3 := execInstrBr s2 (.SLT .x7 .x0 .x6)
  let s4 := execInstrBr s3 (.ADD .x6 .x6 .x7)
  let s5 := execInstrBr s4 (.SRAI .x6 .x6 1)
  have pc1 : s1.pc = 0x102c := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1030 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1034 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1038 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x103c := by change s4.pc + 4 = _; rw [pc4]; rfl
  have r : GuardedRunsLE regs image s s5 5 8 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 10 (.base (.SLLI .x6 .x6 1)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 11 (.base (.DIV .x6 .x6 .x20)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 12 (.base (.SLT .x7 .x0 .x6)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 13 (.base (.ADD .x6 .x6 .x7)) (by decide) pc3 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s4 14 (.base (.SRAI .x6 .x6 1)) (by decide) pc4 rfl) rfl rfl)
  refine ⟨s5, r, pc5, ?_, fun reg h6 h7 => by
    simp [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h6, h7]⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hdot, hnu1, hnu2⟩
  · simp only [↓reduceIte]
    have h20 : s1.getReg .x20 = 0#64 := hx20
    have h6_1 : s1.getReg .x6 = 0#64 := by change s.getReg .x6 <<< (1 : Nat) = _; rw [hx6]; decide
    have h6_2 : s2.getReg .x6 = BitVec.ofInt 64 (-1) := by
      change (if s1.getReg .x20 == 0#64 then BitVec.allOnes 64 else _) = _
      rw [h20]; rfl
    have h7_3 : s3.getReg .x7 = 0#64 := by
      change (if (0#64 : BitVec 64).slt (s2.getReg .x6) then 1#64 else 0#64) = _
      rw [h6_2]; decide
    have h6_4 : s4.getReg .x6 = BitVec.ofInt 64 (-1) := by
      change s2.getReg .x6 + s3.getReg .x7 = _; rw [h6_2, h7_3]; decide
    change (s4.getReg .x6).sshiftRight 1 = _
    rw [h6_4]; decide
  · rw [if_neg (by omega : nu ≠ 0)]
    set m := (2 * dot).tdiv nu
    have h2d_b : -2^63 + 1 ≤ 2 * dot ∧ 2 * dot < 2^63 := by
      have h36 : (2^36 : Int) < 2^63 - 1 := by norm_num
      rw [abs_lt] at hdot; constructor <;> linarith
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
      rw [abs_lt] at hdot; constructor <;> nlinarith
    have hs1_x6 : s1.getReg .x6 = BitVec.ofInt 64 (2 * dot) := by
      change s.getReg .x6 <<< (1 : Nat) = _; rw [hx6, ofInt_slli1]
    have hs2_x6 : s2.getReg .x6 = BitVec.ofInt 64 m := by
      change (if s1.getReg .x20 == 0#64 then _ else (s1.getReg .x6).sdiv (s1.getReg .x20)) = _
      have h20 : s1.getReg .x20 = BitVec.ofInt 64 nu := hx20
      have hnz : (BitVec.ofInt 64 nu == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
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
      change s2.getReg .x6 + s3.getReg .x7 = _; rw [hs2_x6, hs3_x7, ofInt_add]
    change (s4.getReg .x6).sshiftRight 1 = _
    rw [hs4_x6]
    have h62 : (2^62 : Int) + 1 < 2^63 := by norm_num
    have hlo : -(2^63 : Int) ≤ m + if 0 < m then 1 else 0 := by split <;> linarith
    have hhi : m + (if 0 < m then 1 else 0) < 2^63 := by split <;> linarith
    exact ofInt_srai1 hlo hhi

/-- Compute `v' = v - q*u` (insns 15..18): 4 steps / 6 cycles. -/
private theorem step_sub {regs : MemoryRegions} {s : State} {u v : Vec2} {q : Int}
    (hpc : s.pc = 0x103c)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 q)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 u.x)
    (hx9 : s.getReg .x9 = BitVec.ofInt 64 v.x)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 u.y)
    (hx19 : s.getReg .x19 = BitVec.ofInt 64 v.y) :
    ∃ s1, GuardedRunsLE regs image s s1 4 6 ∧
      s1.pc = 0x104c ∧
      s1.getReg .x9 = BitVec.ofInt 64 (v.subMul q u).x ∧
      s1.getReg .x19 = BitVec.ofInt 64 (v.subMul q u).y ∧
      ∀ r, r ≠ .x7 → r ≠ .x9 → r ≠ .x19 → s1.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.MUL .x7 .x6 .x8)
  let s2 := execInstrBr s1 (.SUB .x9 .x9 .x7)
  let s3 := execInstrBr s2 (.MUL .x7 .x6 .x18)
  let s4 := execInstrBr s3 (.SUB .x19 .x19 .x7)
  have pc1 : s1.pc = 0x1040 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1044 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1048 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x104c := by change s3.pc + 4 = _; rw [pc3]; rfl
  have r : GuardedRunsLE regs image s s4 4 6 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 15 (.base (.MUL .x7 .x6 .x8)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 16 (.base (.SUB .x9 .x9 .x7)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 17 (.base (.MUL .x7 .x6 .x18)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 18 (.base (.SUB .x19 .x19 .x7)) (by decide) pc3 rfl) rfl rfl)
  refine ⟨s4, r, pc4, ?_, ?_, ?_⟩
  · change s.getReg .x9 - s.getReg .x6 * s.getReg .x8 = _
    rw [hx9, hx6, hx8, ofInt_mul, ofInt_sub]; rfl
  · change s.getReg .x19 - s.getReg .x6 * s.getReg .x18 = _
    rw [hx19, hx6, hx18, ofInt_mul, ofInt_sub]; rfl
  · intro reg h7 h9 h19
    simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h9, h19]

/-- Exit store + halt setup (insns 19..22): 4 steps / 4 cycles. -/
private theorem step_exit {regs : MemoryRegions} {s : State} {outBase : Nat} {w0 w1 : BitVec 64}
    (hpc : s.pc = 0x104c)
    (ha1 : s.getReg .x11 = word outBase)
    (hx9 : s.getReg .x9 = w0)
    (hx19 : s.getReg .x19 = w1)
    (halign : outBase % 8 = 0)
    (hhi : outBase + 16 ≤ MEMORY_BYTES)
    (hp0 : regs.permits image (word outBase).toNat 8 true = true)
    (hp1 : regs.permits image (word (outBase + 8)).toNat 8 true = true) :
    ∃ fin, GuardedRunsLE regs image s fin 4 4 ∧
      fin.pc = 0x105c ∧
      fin.getReg .x5 = 1 ∧ fin.getReg .x10 = 0 ∧
      fin.getMem (word outBase) = w0 ∧
      fin.getMem (word (outBase + 8)) = w1 := by
  let s1 := execInstrBr s (.SD .x11 .x9 0)
  let s2 := execInstrBr s1 (.SD .x11 .x19 8)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.ADDI .x10 .x0 0)
  have hbound : outBase + 8 < 2^64 := by unfold MEMORY_BYTES at hhi; omega
  have haddr0 : s.getReg .x11 + 0#64 = word outBase := by rw [ha1]; simp
  have haddr1 : s1.getReg .x11 + 8#64 = word (outBase + 8) := by
    change s.getReg .x11 + 8#64 = word (outBase + 8)
    rw [ha1]; apply BitVec.eq_of_toNat_eq
    simp [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hav0 : accessValid (word outBase) 8 = true := accessValid_of_nat (by omega) halign
  have hav1 : accessValid (word (outBase + 8)) 8 = true := accessValid_of_nat (by omega) (by omega)
  have pc1 : s1.pc = 0x1050 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1054 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1058 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x105c := by change s3.pc + 4 = _; rw [pc3]; rfl
  have r : GuardedRunsLE regs image s s4 4 4 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 19 (.base (.SD .x11 .x9 0)) (by decide) hpc rfl)
      (by change regs.permits image (s.getReg .x11 + 0#64).toNat 8 true = true; rw [haddr0]; exact hp0)
      (by change (if accessValid (s.getReg .x11 + 0#64) 8 then some s1 else none) = some s1
          rw [haddr0, hav0]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 20 (.base (.SD .x11 .x19 8)) (by decide) pc1 rfl)
      (by change regs.permits image (s1.getReg .x11 + 8#64).toNat 8 true = true; rw [haddr1]; exact hp1)
      (by change (if accessValid (s1.getReg .x11 + 8#64) 8 then some s2 else none) = some s2
          rw [haddr1, hav1]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 21 (.base (.ADDI .x5 .x0 1)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 22 (.base (.ADDI .x10 .x0 0)) (by decide) pc3 rfl) rfl rfl)
  have hne : word (outBase + 8) ≠ word outBase := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound,
      Nat.mod_eq_of_lt (by omega : outBase < 2^64)] at this
    omega
  refine ⟨s4, r, pc4, rfl, rfl, ?_, ?_⟩
  · change (s1.setMem (s1.getReg .x11 + 8#64) (s1.getReg .x19)).getMem (word outBase) = w0
    rw [haddr1]
    simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, hne.symm, ↓reduceIte]
    change (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x9)).getMem (word outBase) = w0
    rw [haddr0]
    simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte, hx9]
  · change (s1.setMem (s1.getReg .x11 + 8#64) (s1.getReg .x19)).getMem (word (outBase + 8)) = w1
    rw [haddr1]
    simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte]
    exact hx19

/-- Mathematical Hermite bound for 1-step reduction `v' = v - roundAway(u·v, ||u||^2) * u`:
`||v'||^2 ≤ (463406/5)^2 * |det(u, v)|` whenever `||u||^2, ||v||^2 ≤ 2 * 131071^2` and `det ≠ 0`. -/
private theorem oneStep_short (basis : Basis 2) (u v' : Vec2)
    (hu_pos : 1 ≤ u.norm) (hu_le : u.norm ≤ 2 * 131071^2) (hv_le : v'.norm ≤ 2 * 131071^2)
    (hdet_eq : |u.det v'| = |basis.det|) (hdet : basis.det ≠ 0)
    (hlat : InLattice basis (fun i => match i with | ⟨0, _⟩ => v'.x | ⟨1, _⟩ => v'.y))
    (hred : |2 * u.dot v'| ≤ u.norm) :
    HermiteShortVector 463406 5 basis (fun i => match i with | ⟨0, _⟩ => v'.x | ⟨1, _⟩ => v'.y) := by
  have hdet_pos : (1 : Int) ≤ |basis.det| := Int.one_le_abs hdet
  have hdv'_pos : (1 : Int) ≤ |u.det v'| := hdet_eq ▸ hdet_pos
  have hv'_ne : (fun i : Fin 2 => match i with | ⟨0, _⟩ => v'.x | ⟨1, _⟩ => v'.y) ≠ 0 := by
    intro h
    have hx : v'.x = 0 := congrFun h 0
    have hy : v'.y = 0 := congrFun h 1
    have hd : u.det v' = 0 := by simp [Vec2.det, hx, hy]
    rw [hd, abs_zero] at hdv'_pos; omega
  refine ⟨hv'_ne, hlat, ?_⟩
  unfold HermiteLengthBound
  have hsq : squaredNorm (fun i : Fin 2 => match i with | ⟨0, _⟩ => v'.x | ⟨1, _⟩ => v'.y) = v'.norm := by
    simp [squaredNorm, Vec2.norm, Fin.sum_univ_two]
  rw [hsq]
  -- Algebraic bound: 4 * u.norm * v'.norm = (2 * u.dot v')^2 + 4 * det^2 ≤ u.norm^2 + 4 * det^2
  have hlag := Vec2.lagrange u v'
  have hdot_sq : (2 * u.dot v')^2 ≤ u.norm^2 := by
    rw [← sq_abs (2 * u.dot v')]
    exact pow_le_pow_left₀ (abs_nonneg _) hred 2
  have hdet_sq : (u.det v')^2 = |basis.det|^2 := by
    rw [← sq_abs (u.det v'), hdet_eq]
  have hkey : 4 * u.norm * v'.norm ≤ u.norm^2 + 4 * |basis.det|^2 := by nlinarith
  have hd_le_prod : |basis.det|^2 ≤ u.norm * v'.norm := by
    have : (u.dot v')^2 ≥ 0 := sq_nonneg _
    nlinarith
  -- Show 25 * v'.norm ≤ 463406^2 * |basis.det| (exact integer inequality!)
  have hint : 25 * v'.norm ≤ 463406^2 * |basis.det| := by
    by_cases hbig : 4 * |basis.det| ≤ u.norm
    · -- Since 4 * |det| ≤ u.norm ≤ 2 * 131071^2:
      -- 4 * u.norm * v'.norm ≤ u.norm^2 + 4 * |det|^2 ≤ u.norm * (2 * 131071^2 + |det|)
      -- Wait: 4 * |det|^2 ≤ u.norm * |det|, so 4 * v'.norm ≤ u.norm + |det| ≤ (2*131071^2 + 1) * |det|?
      -- Even sharper: 4 * v'.norm ≤ u.norm + |det| ≤ 2 * 131071^2 * |det| + |det| = (2*131071^2 + 1) * |det|!
      -- Check: 25 * (2*131071^2 + 1) = 858,980,352,075 ≤ 4 * 463406^2 = 858,980,483,344!
      have h1 : 4 * |basis.det|^2 ≤ u.norm * |basis.det| := by nlinarith
      have h2 : 4 * u.norm * v'.norm ≤ u.norm * (u.norm + |basis.det|) := by nlinarith
      have h3 : 4 * v'.norm ≤ u.norm + |basis.det| := by nlinarith
      have h4 : u.norm ≤ 2 * 131071^2 * |basis.det| := by nlinarith
      have h5 : (25 : Int) * (2 * 131071^2 + 1) ≤ 4 * 463406^2 := by norm_num
      nlinarith
    · -- 4 * |det| > u.norm, AND |det|^2 ≤ u.norm * v'.norm ≤ u.norm * (2 * 131071^2)
      -- Wait: even simpler, v'.norm ≤ 2 * 131071^2 < 463406^2 / 25 * 1 = 8,589,804,833!
      -- Wait: 25 * (2 * 131071^2) = 858,980,352,050, while 463406^2 = 214,745,120,836 (4x smaller!)
      -- So when u.norm < 4 * |det|: |det| ≥ 1; if |det| ≥ 4: 25 * v'.norm ≤ 25 * 2*131071^2 ≤ 4 * 463406^2 ≤ 463406^2 * |det|!
      -- If |det| ≤ 3: then u.norm < 12, so u.norm ≤ 11, and 4 * u.norm * v'.norm ≤ 11^2 + 4 * 9 = 157 => v'.norm ≤ 39!
      by_cases hd4 : 4 ≤ |basis.det|
      · have h5 : (25 : Int) * (2 * 131071^2) ≤ 4 * 463406^2 := by norm_num
        nlinarith
      · have hu11 : u.norm ≤ 11 := by omega
        have hd3 : |basis.det| ≤ 3 := by omega
        have : 4 * v'.norm ≤ 4 * u.norm * v'.norm := by nlinarith [v'.norm_nonneg]
        nlinarith
  have hd_r : (0 : ℝ) < ((|basis.det| : Int) : ℝ) := by exact_mod_cast (by omega : (0 : Int) < |basis.det|)
  have hsqrt_pow : ((|basis.det| : Int) : ℝ) ^ ((2 : Nat) : ℝ)⁻¹ = Real.sqrt ((|basis.det| : Int) : ℝ) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [← Int.cast_abs, hsqrt_pow]
  have hreal : (v'.norm : ℝ) ≤ ((463406 : ℝ) / 5)^2 * ((|basis.det| : Int) : ℝ) := by
    have hq : (25 : ℝ) * (v'.norm : ℝ) ≤ (463406 : ℝ)^2 * ((|basis.det| : Int) : ℝ) := by
      exact_mod_cast hint
    linarith
  have hmul_sq : (v'.norm : ℝ) ≤ (((463406 : ℝ) / 5) * Real.sqrt ((|basis.det| : Int) : ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hd_r)]; exact hreal
  have hsr : Real.sqrt (v'.norm : ℝ) ≤ ((463406 : ℝ) / 5) * Real.sqrt ((|basis.det| : Int) : ℝ) := by
    calc Real.sqrt (v'.norm : ℝ)
        ≤ Real.sqrt ((((463406 : ℝ) / 5) * Real.sqrt ((|basis.det| : Int) : ℝ))^2) := Real.sqrt_le_sqrt hmul_sq
      _ = ((463406 : ℝ) / 5) * Real.sqrt ((|basis.det| : Int) : ℝ) :=
          Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  simpa only [Nat.cast_ofNat] using hsr

/-- `k = 1` certificate run (`p ∈ {1, 2}`, 33 cycles, `S = 3328`). -/
theorem run_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1) (input : RiscvDimensionInput p basis) :
    let W := 33
    let S := 3328
    let result := execute image W (riscvDimensionInitial p image basis S 463406 5)
      (some (dimensionRegions p 1 image S 463406 5))
    result.exit = .success ∧
      HermiteShortVector 463406 5 basis (riscvDimensionOutput p 1 463406 5 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have ow : outputLimbs p 463406 5 = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p = 17 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  rw [hbits] at hfit
  have hout : riscvDimensionOutputBase p 1 = 0x200010 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  set s0 := riscvDimensionInitial p image basis S 463406 5
  set regs := dimensionRegions p 1 image S 463406 5
  have hregs : regs = { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 32) } := by
    change dimensionRegions p 1 image S 463406 5 = _
    rcases hp with ⟨h1, h2⟩
    interval_cases p <;>
      simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
        Image.byteSize, image, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  have hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld1 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inr (Or.inl (by decide)))
  have hld2 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inr (Or.inr (by decide)))
  have hld3 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inr (Or.inr (by decide)))
  have hst0 : regs.permits image (word 0x200010).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200010 + 8)).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inr (by decide)))
  have hdata : DIMENSION_INPUT_BASE + 40 ≤ Riscv.dataBase image := by
    unfold DIMENSION_INPUT_BASE Riscv.dataBase MEMORY_BYTES image; norm_num
  have ha1_0 : s0.getReg .x11 = word 0x200010 := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; rw [hout]
  let u0 : Vec2 := ⟨0, 0⟩
  let v0 : Vec2 := ⟨basis 0 0, 0⟩
  obtain ⟨s4, r1, pc4, ha1_4, hx8_4, hx9_4, hx18_4, hx19_4⟩ :=
    step_loads (regs := regs) (vx := basis 0 0) (ux := 0) (vy := 0) (uy := 0) rfl rfl ha1_0
      (initial_entry_k1 hp image basis S 463406 5)
      (initial_zero_above_input_k1 hp basis S 463406 5 16 (Or.inl rfl) hdata)
      (initial_zero_above_input_k1 hp basis S 463406 5 24 (Or.inr (Or.inl rfl)) hdata)
      (initial_zero_above_input_k1 hp basis S 463406 5 32 (Or.inr (Or.inr rfl)) hdata)
      hld0 hld1 hld2 hld3
  obtain ⟨s10, r2, pc10, hx20_10, hx6_10, reg10⟩ := step_nu_dot (regs := regs) (u := u0) (v := v0) pc4 hx8_4 hx9_4 hx18_4 hx19_4
  obtain ⟨s15, r3, pc15, hx6_15, reg15⟩ := step_q_general (regs := regs) (dot := u0.dot v0) (nu := u0.norm) pc10 hx6_10 hx20_10
    (Or.inl ⟨by simp [u0, v0, Vec2.dot], by simp [u0, Vec2.norm]⟩)
  have hq15 : s15.getReg .x6 = BitVec.ofInt 64 (-1) := by simpa [u0, Vec2.norm] using hx6_15
  obtain ⟨s19, r4, pc19, hx9_19, hx19_19, reg19⟩ := step_sub (regs := regs) (u := u0) (v := v0) (q := -1) pc15 hq15
    (by rw [reg15 .x8 (by decide) (by decide), reg10 .x8 (by decide) (by decide) (by decide)]; exact hx8_4)
    (by rw [reg15 .x9 (by decide) (by decide), reg10 .x9 (by decide) (by decide) (by decide)]; exact hx9_4)
    (by rw [reg15 .x18 (by decide) (by decide), reg10 .x18 (by decide) (by decide) (by decide)]; exact hx18_4)
    (by rw [reg15 .x19 (by decide) (by decide), reg10 .x19 (by decide) (by decide) (by decide)]; exact hx19_4)
  have ha1_19 : s19.getReg .x11 = word 0x200010 := by
    rw [reg19 .x11 (by decide) (by decide) (by decide), reg15 .x11 (by decide) (by decide),
        reg10 .x11 (by decide) (by decide) (by decide)]; exact ha1_4
  obtain ⟨fin, r5, fpc, fx5, fx10, fm0, _⟩ := step_exit (regs := regs) pc19 ha1_19 hx9_19 hx19_19
    (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  have htot := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5
  obtain ⟨hexit, hstate, hcyc⟩ := htot.halt_success (fuel := W)
    (fetch_of_code image fin 23 (.base .ECALL) (by decide) fpc rfl) fx5 fx10 (by omega)
  refine ⟨hexit, ?_, by omega⟩
  have hdec : riscvDimensionOutput p 1 463406 5 (execute image W s0 (some regs)).state =
      fun _ => basis 0 0 := by
    funext i; fin_cases i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
      hout, hstate]
    rw [fm0]
    have hv_eq : (v0.subMul (-1) u0).x = basis 0 0 := by simp [v0, u0, Vec2.subMul]
    rw [hv_eq]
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
  have hratio : (1 : ℝ) ≤ (463406 : ℝ) / (5 : ℝ) := by norm_num
  norm_num only [Nat.cast_ofNat]
  nlinarith

/-- `k = 2`, `p = 2` certificate run (`W = 33` cycles, `S = 3328` bits, `γ = 463406/5`). -/
theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let W := 33
    let S := 3328
    let result := execute image W (riscvDimensionInitial 2 image basis S 463406 5)
      (some (dimensionRegions 2 2 image S 463406 5))
    result.exit = .success ∧
      HermiteShortVector 463406 5 basis (riscvDimensionOutput 2 2 463406 5 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs 2 = 1 := by decide
  have ow : outputLimbs 2 463406 5 = 1 := by decide
  have hbits : riscvDimensionEntryBits 2 = 17 := by decide
  rw [hbits] at hfit
  have hregs : dimensionRegions 2 2 image S 463406 5 =
      { input := (0x200000, 40), output := (0x200028, 16), scratch := (0x200038, 0) } := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
      Image.byteSize, image, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  have hout : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
  set s0 := riscvDimensionInitial 2 image basis S 463406 5
  set regs := dimensionRegions 2 2 image S 463406 5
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
  have ha1_0 : s0.getReg .x11 = word 0x200028 := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase 2 2) = _; rw [hout]
  let u : Vec2 := ⟨basis 0 1, basis 1 1⟩
  let v : Vec2 := ⟨basis 0 0, basis 1 0⟩
  have hdet_uv : u.det v = -basis.det := by simp [u, v, Vec2.det, Matrix.det_fin_two]; ring
  have hu_pos : 1 ≤ u.norm := by
    have hnz : u.x ≠ 0 ∨ u.y ≠ 0 := by
      by_contra h; push_neg at h
      have : u.det v = 0 := by simp [Vec2.det, h.1, h.2]
      rw [hdet_uv] at this; exact hdet (by omega)
    unfold Vec2.norm
    rcases hnz with hx | hy
    · have : 1 ≤ u.x^2 := by nlinarith [sq_abs u.x, Int.one_le_abs hx]
      nlinarith [sq_nonneg u.y]
    · have : 1 ≤ u.y^2 := by nlinarith [sq_abs u.y, Int.one_le_abs hy]
      nlinarith [sq_nonneg u.x]
  have hnorm_le : ∀ j : Fin 2, (basis 0 j)^2 + (basis 1 j)^2 ≤ 2 * 131071^2 := fun j => by
    have h0 := hfit 0 j; have h1 := hfit 1 j
    have ha0 : |basis 0 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have ha1 : |basis 1 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have hs0 : (basis 0 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
    have hs1 : (basis 1 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    linarith
  have hu_le : u.norm ≤ 2 * 131071^2 := hnorm_le 1
  have hv_le : v.norm ≤ 2 * 131071^2 := hnorm_le 0
  have hu35 : u.norm < 2^35 := by
    have : 2 * (131071 : Int)^2 < 2^35 := by norm_num
    linarith
  have hv35 : v.norm < 2^35 := by
    have : 2 * (131071 : Int)^2 < 2^35 := by norm_num
    linarith
  have hdot_b : |2 * u.dot v| < 2^36 := by
    have hlag := Vec2.lagrange u v
    have hdet2 : 0 ≤ (u.det v)^2 := sq_nonneg _
    have hmul : u.norm * v.norm < (2^35 : Int) * 2^35 := by nlinarith [v.norm_nonneg]
    have hsq : (2 * u.dot v)^2 < (2^36 : Int)^2 := by
      have : (2^35 : Int) * 2^35 * 4 = (2^36)^2 := by norm_num
      nlinarith
    have habs_sq : |2 * u.dot v|^2 < (2^36 : Int)^2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (2 * u.dot v)]
  obtain ⟨s4, r1, pc4, ha1_4, hx8_4, hx9_4, hx18_4, hx19_4⟩ := step_loads (regs := regs) rfl rfl ha1_0
    (initial_entry_k2 image basis S 463406 5 0 0)
    (initial_entry_k2 image basis S 463406 5 0 1)
    (initial_entry_k2 image basis S 463406 5 1 0)
    (initial_entry_k2 image basis S 463406 5 1 1)
    hld0 hld1 hld2 hld3
  obtain ⟨s10, r2, pc10, hx20_10, hx6_10, reg10⟩ := step_nu_dot (regs := regs) (u := u) (v := v) pc4 hx8_4 hx9_4 hx18_4 hx19_4
  obtain ⟨s15, r3, pc15, hx6_15, reg15⟩ := step_q_general (regs := regs) (dot := u.dot v) (nu := u.norm) pc10 hx6_10 hx20_10
    (Or.inr ⟨hdot_b, hu_pos, hu35⟩)
  have hq15 : s15.getReg .x6 = BitVec.ofInt 64 (roundAway (u.dot v) u.norm) := by
    rw [hx6_15, if_neg (by omega)]
  set q := roundAway (u.dot v) u.norm
  set v' := v.subMul q u
  obtain ⟨s19, r4, pc19, hx9_19, hx19_19, reg19⟩ := step_sub (regs := regs) (u := u) (v := v) (q := q) pc15 hq15
    (by rw [reg15 .x8 (by decide) (by decide), reg10 .x8 (by decide) (by decide) (by decide)]; exact hx8_4)
    (by rw [reg15 .x9 (by decide) (by decide), reg10 .x9 (by decide) (by decide) (by decide)]; exact hx9_4)
    (by rw [reg15 .x18 (by decide) (by decide), reg10 .x18 (by decide) (by decide) (by decide)]; exact hx18_4)
    (by rw [reg15 .x19 (by decide) (by decide), reg10 .x19 (by decide) (by decide) (by decide)]; exact hx19_4)
  have ha1_19 : s19.getReg .x11 = word 0x200028 := by
    rw [reg19 .x11 (by decide) (by decide) (by decide), reg15 .x11 (by decide) (by decide),
        reg10 .x11 (by decide) (by decide) (by decide)]; exact ha1_4
  obtain ⟨fin, r5, fpc, fx5, fx10, fm0, fm1⟩ := step_exit (regs := regs) pc19 ha1_19 hx9_19 hx19_19
    (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  have htot := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5
  obtain ⟨hexit, hstate, hcyc⟩ := htot.halt_success (fuel := W)
    (fetch_of_code image fin 23 (.base .ECALL) (by decide) fpc rfl) fx5 fx10 (by omega)
  refine ⟨hexit, ?_, by omega⟩
  have hv'_le : v'.norm ≤ 2 * 131071^2 := by
    have hle := norm_subMul_le u v hu_pos
    dsimp only [v', q]; linarith
  have hv'35 : v'.norm < 2^35 := by
    have : 2 * (131071 : Int)^2 < 2^35 := by norm_num
    linarith
  have hvx_b : -2^63 ≤ v'.x ∧ v'.x < 2^63 := by
    have h1 : v'.x^2 < 2^35 := by have := sq_nonneg v'.y; unfold Vec2.norm at hv'35; linarith
    have h2 : (2^35 : Int) < (2^18)^2 := by norm_num
    have h3 : |v'.x| < 2^18 := by nlinarith [sq_abs v'.x, abs_nonneg v'.x]
    rw [abs_lt] at h3
    have h4 : (2^18 : Int) < 2^63 := by norm_num
    constructor <;> linarith
  have hvy_b : -2^63 ≤ v'.y ∧ v'.y < 2^63 := by
    have h1 : v'.y^2 < 2^35 := by have := sq_nonneg v'.x; unfold Vec2.norm at hv'35; linarith
    have h2 : (2^35 : Int) < (2^18)^2 := by norm_num
    have h3 : |v'.y| < 2^18 := by nlinarith [sq_abs v'.y, abs_nonneg v'.y]
    rw [abs_lt] at h3
    have h4 : (2^18 : Int) < 2^63 := by norm_num
    constructor <;> linarith
  have hdec : riscvDimensionOutput 2 2 463406 5 (execute image W s0 (some regs)).state =
      fun i => match i with | ⟨0, _⟩ => v'.x | ⟨1, _⟩ => v'.y := by
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero, hout, hstate]
      rw [fm0]; exact BitVec.toInt_ofInt_eq_self (by decide) hvx_b.1 hvx_b.2
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, hout, hstate]
      rw [fm1]; exact BitVec.toInt_ofInt_eq_self (by decide) hvy_b.1 hvy_b.2
  rw [hdec]
  have hdet_eq : |u.det v'| = |basis.det| := by
    rw [show u.det v' = u.det v from Vec2.det_subMul u v q, hdet_uv, abs_neg]
  have hlat : InLattice basis (fun i => match i with | ⟨0, _⟩ => v'.x | ⟨1, _⟩ => v'.y) := by
    refine ⟨fun j => match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -q, fun i => ?_⟩
    fin_cases i <;> simp [v', u, v, Vec2.subMul, Fin.sum_univ_two] <;> ring
  have hred : |2 * u.dot v'| ≤ u.norm := by
    dsimp only [v', q]; rw [Vec2.dot_subMul]; exact roundAway_rem_bound hu_pos
  exact oneStep_short basis u v' hu_pos hu_le hv'_le hdet_eq hdet hlat hred

end HermiteSVP.OneStep24
